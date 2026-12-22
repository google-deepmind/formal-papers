module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Combinatorics.Words.Period
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import TauCeti.Combinatorics.TraceWord.Counting

/-!
# Palindrome Complexity, Topological Entropy, and Reversal-Closure Bounds

This module develops palindromic subword complexity, complexity topological entropy via Fekete's
lemma, the Allouche–Baake–Cassaigne–Damanik (2003) subword-complexity bound on palindrome
complexity, and the Baláži–Masáková–Pelantová (2007) theorem characterizing palindrome complexity
through reversal closure and Rauzy-graph reversal orbits for one-sided infinite words `w : ℕ → α`.

## Main declarations

* `InfiniteWord.oneSidedPalindromicLanguageOfLength`,
  `InfiniteWord.oneSidedPalindromicLanguageOfLength_finite`,
  `InfiniteWord.oneSidedPalindromeComplexity`,
  `InfiniteWord.oneSidedPalindromeComplexity_le_oneSidedComplexity`,
  `InfiniteWord.oneSidedPalindromeComplexity_le_oneSidedComplexity_half`,
  `InfiniteWord.oneSidedPalindromeComplexity_le_card_pow_half`:
  length-`n` palindromic factor language, palindrome complexity $P_w(n)$, and the half-length bound
  $P_w(n) \le p_w(\lceil n / 2 \rceil) \le |\alpha|^{\lceil n / 2 \rceil}$.
* `InfiniteWord.IsClosedUnderReversalOneSided`,
  `InfiniteWord.isClosedUnderReversalOneSided_iff_languageOfLength`:
  closure of the factor language under word reversal.
* `InfiniteWord.oneSidedEntropy`, `InfiniteWord.subadditive_log_oneSidedComplexity`,
  `InfiniteWord.oneSidedEntropy_nonneg`, `InfiniteWord.tendsto_log_oneSidedComplexity_div`,
  `InfiniteWord.oneSidedEntropy_le_log_card`:
  topological complexity entropy $h(w) = \inf_{n \ge 1} \frac{1}{n} \log p_w(n)$ and Fekete
  convergence $\frac{1}{n} \log p_w(n) \to h(w)$.
* `InfiniteWord.oneSidedPalindromeComplexity_lt_sixteen_div_mul`:
  Allouche–Baake–Cassaigne–Damanik (2003) Theorem 12: for a non-eventually-periodic word over a
  finite alphabet and $n \ge 1$, $P_w(n) < \frac{16}{n} p_w(n + \lfloor n / 4 \rfloor)$.
* `InfiniteWord.oneSidedPalindromeComplexity_eq_zero_eventually_of_not_closedUnderReversal`,
  `InfiniteWord.oneSidedPalindromeComplexity_add_succ_add_le_of_closedUnderReversal`,
  `InfiniteWord.oneSidedPalindromeComplexity_add_succ_le_of_closedUnderReversal`:
  Baláži–Masáková–Pelantová (2007) Theorem 1.2: uniformly recurrent words not closed under
  reversal have $P_w(n) = 0$ eventually, while reversal-closed words satisfy
  $P_w(n) + P_w(n + 1) \le p_w(n + 1) - p_w(n) + 2$.
* Concrete witnesses (`const_false`, `alternating`, `impulse`, `mod_three`, `pow_two`) verifying
  non-vacuity, BMP equality attainment, and hypothesis sharpness.

## References

* Jeffrey Shallit, *Palindrome complexity versus factor complexity*, arXiv:2606.08127 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter

namespace InfiniteWord

/-! ### 1. Palindromic Language, Complexity, and Reversal Closure -/

section PalindromeLanguage

variable {α : Type*}

private lemma getElem_eq_of_take_eq {u₁ u₂ : List α} {m k : ℕ}
    (hk₁ : k < u₁.length) (hk₂ : k < u₂.length) (hkm : k < m)
    (htake : u₁.take m = u₂.take m) : u₁[k] = u₂[k] := by
  have ht₁ : k < (u₁.take m).length := by simp only [List.length_take]; exact lt_min hkm hk₁
  have ht₂ : k < (u₂.take m).length := by simp only [List.length_take]; exact lt_min hkm hk₂
  have hget := congrArg (fun l : List α ↦ l[k]?) htake
  rw [List.getElem?_eq_getElem ht₁, List.getElem?_eq_getElem ht₂, Option.some.injEq,
    List.getElem_take, List.getElem_take] at hget
  exact hget

/-- The set of length-`n` palindromic factors of a one-sided infinite word `w : ℕ → α`. -/
def oneSidedPalindromicLanguageOfLength (w : ℕ → α) (n : ℕ) : Set (List α) :=
  {u ∈ oneSidedLanguageOfLength w n | u.Palindrome}

theorem oneSidedPalindromicLanguageOfLength_def (w : ℕ → α) (n : ℕ) :
    oneSidedPalindromicLanguageOfLength w n =
      {u ∈ oneSidedLanguageOfLength w n | u.Palindrome} :=
  rfl

@[simp, grind =] theorem mem_oneSidedPalindromicLanguageOfLength_iff {w : ℕ → α} {n : ℕ}
    {u : List α} :
    u ∈ oneSidedPalindromicLanguageOfLength w n ↔
      u ∈ oneSidedLanguageOfLength w n ∧ u.Palindrome :=
  Iff.rfl

/-- The palindromic language of length `n` is a subset of `oneSidedLanguageOfLength w n`. -/
theorem oneSidedPalindromicLanguageOfLength_subset (w : ℕ → α) (n : ℕ) :
    oneSidedPalindromicLanguageOfLength w n ⊆ oneSidedLanguageOfLength w n :=
  fun _ hu ↦ hu.1

/-- `oneSidedPalindromicLanguageOfLength w n` is finite over any finite alphabet. -/
theorem oneSidedPalindromicLanguageOfLength_finite [Finite α] (w : ℕ → α) (n : ℕ) :
    (oneSidedPalindromicLanguageOfLength w n).Finite :=
  (oneSidedLanguageOfLength_finite w n).subset (oneSidedPalindromicLanguageOfLength_subset w n)

/-- At length `0`, the palindromic factor language consists solely of `[]`. -/
@[simp] theorem oneSidedPalindromicLanguageOfLength_zero (w : ℕ → α) :
    oneSidedPalindromicLanguageOfLength w 0 = {[]} := by
  ext u
  simp only [mem_oneSidedPalindromicLanguageOfLength_iff, oneSidedLanguageOfLength_zero,
    Set.mem_singleton_iff, and_iff_left_iff_imp]
  rintro rfl
  exact List.Palindrome.nil

/-- At length `1`, every factor is a palindrome, so the palindromic language equals
`oneSidedLanguageOfLength w 1`. -/
theorem oneSidedPalindromicLanguageOfLength_one (w : ℕ → α) :
    oneSidedPalindromicLanguageOfLength w 1 = oneSidedLanguageOfLength w 1 := by
  ext u
  refine ⟨fun hu ↦ hu.1, fun hu ↦ ⟨hu, ?_⟩⟩
  exact List.palindrome_of_length_le_one (length_eq_of_mem_oneSidedLanguageOfLength hu).le

/-- Palindrome complexity `P_w(n)` of a one-sided infinite word `w : ℕ → α`. -/
noncomputable def oneSidedPalindromeComplexity (w : ℕ → α) (n : ℕ) : ℕ :=
  (oneSidedPalindromicLanguageOfLength w n).ncard

theorem oneSidedPalindromeComplexity_def (w : ℕ → α) (n : ℕ) :
    oneSidedPalindromeComplexity w n = (oneSidedPalindromicLanguageOfLength w n).ncard :=
  rfl

/-- Palindrome complexity at length `0` is `1`. -/
@[simp] theorem oneSidedPalindromeComplexity_zero (w : ℕ → α) :
    oneSidedPalindromeComplexity w 0 = 1 := by
  rw [oneSidedPalindromeComplexity_def, oneSidedPalindromicLanguageOfLength_zero,
    Set.ncard_singleton]

/-- Palindrome complexity at length `1` equals subword complexity at length `1`. -/
theorem oneSidedPalindromeComplexity_one (w : ℕ → α) :
    oneSidedPalindromeComplexity w 1 = oneSidedComplexity w 1 := by
  rw [oneSidedPalindromeComplexity_def, oneSidedPalindromicLanguageOfLength_one,
    oneSidedComplexity_def]

/-- Over a finite alphabet, `oneSidedPalindromeComplexity w n ≤ oneSidedComplexity w n`. -/
theorem oneSidedPalindromeComplexity_le_oneSidedComplexity [Finite α] (w : ℕ → α) (n : ℕ) :
    oneSidedPalindromeComplexity w n ≤ oneSidedComplexity w n :=
  Set.ncard_le_ncard (oneSidedPalindromicLanguageOfLength_subset w n)
    (oneSidedLanguageOfLength_finite w n)

private lemma take_half_injOn_palindromicLanguage (w : ℕ → α) (n : ℕ) :
    (oneSidedPalindromicLanguageOfLength w n).InjOn (List.take ((n + 1) / 2)) := by
  intro u₁ hu₁ u₂ hu₂ htake
  rw [mem_oneSidedPalindromicLanguageOfLength_iff] at hu₁ hu₂
  have hlen₁ := length_eq_of_mem_oneSidedLanguageOfLength hu₁.1
  have hlen₂ := length_eq_of_mem_oneSidedLanguageOfLength hu₂.1
  refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun j hj₁ hj₂ ↦ ?_
  have hjn : j < n := hlen₁ ▸ hj₁
  by_cases hjh : j < (n + 1) / 2
  · exact getElem_eq_of_take_eq hj₁ hj₂ hjh htake
  · have hmir : n - 1 - j < (n + 1) / 2 := by omega
    have hget := getElem_eq_of_take_eq (hlen₁ ▸ by omega) (hlen₂ ▸ by omega) hmir htake
    have hp₁ := hu₁.2.getElem_eq_sub hj₁
    have hp₂ := hu₂.2.getElem_eq_sub hj₂
    simp only [hlen₁] at hp₁
    simp only [hlen₂] at hp₂
    exact hp₁.trans (hget.trans hp₂.symm)

/-- A length-`n` palindrome is uniquely determined by its length-`(n + 1) / 2` prefix, yielding
`oneSidedPalindromeComplexity w n ≤ oneSidedComplexity w ((n + 1) / 2)`. -/
theorem oneSidedPalindromeComplexity_le_oneSidedComplexity_half [Finite α]
    (w : ℕ → α) (n : ℕ) :
    oneSidedPalindromeComplexity w n ≤ oneSidedComplexity w ((n + 1) / 2) := by
  have himg : List.take ((n + 1) / 2) '' oneSidedPalindromicLanguageOfLength w n ⊆
      oneSidedLanguageOfLength w ((n + 1) / 2) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_oneSidedPalindromicLanguageOfLength_iff, mem_oneSidedLanguageOfLength_iff] at hu
    obtain ⟨i, hi⟩ := hu.1
    refine ⟨i, ?_⟩
    rw [← hi, infSlice_take, Nat.min_eq_left (by omega)]
  rw [oneSidedPalindromeComplexity_def, oneSidedComplexity_def,
    ← (take_half_injOn_palindromicLanguage w n).ncard_image]
  exact Set.ncard_le_ncard himg (oneSidedLanguageOfLength_finite w ((n + 1) / 2))

/-- Over a finite alphabet `α`,
`oneSidedPalindromeComplexity w n ≤ (Fintype.card α) ^ ((n + 1) / 2)`. -/
theorem oneSidedPalindromeComplexity_le_card_pow_half [Fintype α] (w : ℕ → α) (n : ℕ) :
    oneSidedPalindromeComplexity w n ≤ Fintype.card α ^ ((n + 1) / 2) :=
  (oneSidedPalindromeComplexity_le_oneSidedComplexity_half w n).trans
    (oneSidedComplexity_le_card_pow w ((n + 1) / 2))

/-- A one-sided infinite word `w : ℕ → α` is closed under reversal if the reversal of every factor
of `w` is again a factor of `w`. -/
def IsClosedUnderReversalOneSided (w : ℕ → α) : Prop :=
  ∀ u ∈ oneSidedWordFactors w, u.reverse ∈ oneSidedWordFactors w

theorem isClosedUnderReversalOneSided_def (w : ℕ → α) :
    IsClosedUnderReversalOneSided w =
      (∀ u ∈ oneSidedWordFactors w, u.reverse ∈ oneSidedWordFactors w) :=
  rfl

@[simp, grind =] theorem isClosedUnderReversalOneSided_iff {w : ℕ → α} :
    IsClosedUnderReversalOneSided w ↔
      ∀ u ∈ oneSidedWordFactors w, u.reverse ∈ oneSidedWordFactors w :=
  Iff.rfl

/-- Closure under reversal is equivalent to invariance of `oneSidedLanguageOfLength w n` under
`List.reverse` for every `n : ℕ`. -/
theorem isClosedUnderReversalOneSided_iff_languageOfLength {w : ℕ → α} :
    IsClosedUnderReversalOneSided w ↔
      ∀ n : ℕ, ∀ u ∈ oneSidedLanguageOfLength w n, u.reverse ∈ oneSidedLanguageOfLength w n := by
  refine ⟨fun hw n u hu ↦ ?_, fun hw u hu ↦ ?_⟩
  · have hlen := length_eq_of_mem_oneSidedLanguageOfLength hu
    rw [mem_oneSidedLanguageOfLength_iff] at hu
    have hrev := hw u (mem_oneSidedWordFactors_iff.mpr (by simpa only [hlen] using hu))
    rw [mem_oneSidedWordFactors_iff, List.length_reverse, hlen] at hrev
    exact hrev
  · rw [mem_oneSidedWordFactors_iff] at hu
    have hrev := hw u.length u (mem_oneSidedLanguageOfLength_iff.mpr hu)
    rw [mem_oneSidedWordFactors_iff, List.length_reverse]
    exact hrev

/-- Reversal of a length-`n` factor of a reversal-closed word remains a length-`n` factor. -/
theorem IsClosedUnderReversalOneSided.reverse_mem_languageOfLength {w : ℕ → α}
    (hw : IsClosedUnderReversalOneSided w) {n : ℕ} {u : List α}
    (hu : u ∈ oneSidedLanguageOfLength w n) : u.reverse ∈ oneSidedLanguageOfLength w n :=
  isClosedUnderReversalOneSided_iff_languageOfLength.mp hw n u hu

end PalindromeLanguage

/-! ### 2. Topological Complexity Entropy (Fekete's Lemma) -/

section Entropy

variable {α : Type*}

/-- Topological complexity entropy `h(w) = sInf { log (p_w(n)) / n | n ≥ 1 }` of a one-sided
infinite word `w : ℕ → α`. -/
noncomputable def oneSidedEntropy (w : ℕ → α) : ℝ :=
  sInf ((fun n : ℕ ↦ Real.log (oneSidedComplexity w n : ℝ) / (n : ℝ)) '' Set.Ici 1)

theorem oneSidedEntropy_def (w : ℕ → α) :
    oneSidedEntropy w =
      sInf ((fun n : ℕ ↦ Real.log (oneSidedComplexity w n : ℝ) / (n : ℝ)) '' Set.Ici 1) :=
  rfl

private lemma log_oneSidedComplexity_div_nonneg [Finite α] (w : ℕ → α) (n : ℕ) :
    0 ≤ Real.log (oneSidedComplexity w n : ℝ) / (n : ℝ) := by
  have hpos : (1 : ℝ) ≤ (oneSidedComplexity w n : ℝ) := by
    exact_mod_cast oneSidedComplexity_pos w n
  have hlog : 0 ≤ Real.log (oneSidedComplexity w n : ℝ) := Real.log_nonneg hpos
  positivity

/-- Over a finite alphabet, `n ↦ Real.log (oneSidedComplexity w n)` is subadditive. -/
theorem subadditive_log_oneSidedComplexity [Finite α] (w : ℕ → α) :
    Subadditive (fun n : ℕ ↦ Real.log (oneSidedComplexity w n : ℝ)) := by
  intro m n
  have hm : (0 : ℝ) < (oneSidedComplexity w m : ℝ) := by
    exact_mod_cast oneSidedComplexity_pos w m
  have hn : (0 : ℝ) < (oneSidedComplexity w n : ℝ) := by
    exact_mod_cast oneSidedComplexity_pos w n
  have hmn : (0 : ℝ) < (oneSidedComplexity w (m + n) : ℝ) := by
    exact_mod_cast oneSidedComplexity_pos w (m + n)
  have hmul : (oneSidedComplexity w (m + n) : ℝ) ≤
      (oneSidedComplexity w m : ℝ) * (oneSidedComplexity w n : ℝ) := by
    exact_mod_cast oneSidedComplexity_add_le w m n
  calc Real.log (oneSidedComplexity w (m + n) : ℝ)
      ≤ Real.log ((oneSidedComplexity w m : ℝ) * (oneSidedComplexity w n : ℝ)) :=
        Real.log_le_log hmn hmul
    _ = Real.log (oneSidedComplexity w m : ℝ) + Real.log (oneSidedComplexity w n : ℝ) :=
        Real.log_mul hm.ne' hn.ne'

/-- Topological complexity entropy of a word over a finite alphabet is nonnegative. -/
theorem oneSidedEntropy_nonneg [Finite α] (w : ℕ → α) : 0 ≤ oneSidedEntropy w := by
  rw [oneSidedEntropy_def]
  refine le_csInf ⟨_, 1, Set.mem_Ici.2 le_rfl, rfl⟩ ?_
  rintro _ ⟨n, _, rfl⟩
  exact log_oneSidedComplexity_div_nonneg w n

/-- Fekete's lemma for subword complexity: `(Real.log (oneSidedComplexity w n)) / n` converges to
`oneSidedEntropy w` as `n → ∞`. -/
theorem tendsto_log_oneSidedComplexity_div [Finite α] (w : ℕ → α) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (oneSidedComplexity w n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (oneSidedEntropy w)) := by
  let u : ℕ → ℝ := fun n ↦ Real.log (oneSidedComplexity w n : ℝ)
  have hu : Subadditive u := subadditive_log_oneSidedComplexity w
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ u n / (n : ℝ)) :=
    ⟨0, Set.forall_mem_range.2 (log_oneSidedComplexity_div_nonneg w)⟩
  have htend := hu.tendsto_lim hbdd
  have hbdd_img : BddBelow ((fun n : ℕ ↦ u n / (n : ℝ)) '' Set.Ici 1) :=
    hbdd.mono (Set.image_subset_range _ _)
  have hlim_le : hu.lim ≤ oneSidedEntropy w := by
    rw [oneSidedEntropy_def]
    refine le_csInf ⟨_, 1, Set.mem_Ici.2 le_rfl, rfl⟩ ?_
    rintro _ ⟨n, hn, rfl⟩
    rw [Set.mem_Ici] at hn
    exact hu.lim_le_div hbdd (by omega)
  have hent_le : oneSidedEntropy w ≤ hu.lim := by
    refine ge_of_tendsto htend ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    exact csInf_le hbdd_img ⟨n, Set.mem_Ici.2 hn, rfl⟩
  rwa [le_antisymm hlim_le hent_le] at htend

/-- Complexity entropy over a finite alphabet `α` is bounded above by
`Real.log (Fintype.card α)`. -/
theorem oneSidedEntropy_le_log_card [Fintype α] (w : ℕ → α) :
    oneSidedEntropy w ≤ Real.log (Fintype.card α : ℝ) := by
  have hne : Nonempty α := ⟨w 0⟩
  have hbdd_img : BddBelow ((fun n : ℕ ↦
      Real.log (oneSidedComplexity w n : ℝ) / (n : ℝ)) '' Set.Ici 1) :=
    ⟨0, by rintro _ ⟨n, _, rfl⟩; exact log_oneSidedComplexity_div_nonneg w n⟩
  have hs : oneSidedEntropy w ≤ Real.log (oneSidedComplexity w 1 : ℝ) := by
    rw [oneSidedEntropy_def]
    simpa only [Nat.cast_one, div_one] using csInf_le hbdd_img ⟨1, Set.mem_Ici.2 le_rfl, rfl⟩
  have h1_pos : (0 : ℝ) < (oneSidedComplexity w 1 : ℝ) := by
    exact_mod_cast oneSidedComplexity_pos w 1
  have h1_le : oneSidedComplexity w 1 ≤ Fintype.card α := by
    simpa only [pow_one] using oneSidedComplexity_le_card_pow w 1
  exact hs.trans (Real.log_le_log h1_pos (by exact_mod_cast h1_le))

end Entropy

/-! ### 3. Allouche–Baake–Cassaigne–Damanik (2003), Theorem 12 -/

section AbcdBound

variable {α : Type*}

private lemma infSlice_infix_of_le {w : ℕ → α} {a b m n : ℕ}
    (hab : a ≤ b) (hbm : b + m ≤ a + n) : infSlice w b m <:+: infSlice w a n := by
  refine ⟨infSlice w a (b - a), infSlice w (b + m) (a + n - (b + m)), ?_⟩
  have h1 : infSlice w b m = infSlice w (a + (b - a)) m := by congr 1; omega
  have h2 : infSlice w (b + m) (a + n - (b + m)) =
      infSlice w (a + ((b - a) + m)) (a + n - (b + m)) := by congr 1; omega
  rw [h1, ← infSlice_add, h2, ← infSlice_add]
  congr 1
  omega

private lemma take_drop_infix (z : List α) (d n : ℕ) : (z.drop d).take n <:+: z :=
  ⟨z.take d, (z.drop d).drop n, by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]⟩

private lemma take_drop_infSlice_add {w : ℕ → α} {i d n k : ℕ} (hdk : d ≤ k) :
    ((infSlice w i (n + k)).drop d).take n = infSlice w (i + d) n := by
  rw [infSlice_drop, infSlice_take, Nat.min_eq_left (by omega)]

private lemma finite_setOf_length_eq [Finite α] (P : List α → Prop) (n : ℕ) :
    {u : List α | u.length = n ∧ P u}.Finite :=
  (Set.finite_range (List.ofFn : (Fin n → α) → List α)).subset fun u ⟨hlen, _⟩ ↦
    ⟨fun i ↦ u[i.val]'(hlen ▸ i.isLt), List.ext_getElem (by simp [hlen]) fun j hj₁ hj₂ ↦ by
      simp [List.getElem_ofFn]⟩

private lemma abcd_fiber_injOn [DecidableEq α] (w : ℕ → α) (n k : ℕ)
    (Lfin : Finset (List α))
    (firstOcc : List α → ℕ)
    (hfirst_spec : ∀ u ∈ Lfin, infSlice w (firstOcc u) n = u)
    (hfirst_min : ∀ u ∈ Lfin, ∀ j < firstOcc u, infSlice w j n ≠ u)
    (hfirst_ge : ∀ u ∈ Lfin, k ≤ firstOcc u) (z : List α) :
    let S := Lfin ×ˢ Finset.Iic k
    let f : List α × ℕ → List α := fun p ↦ infSlice w (firstOcc p.1 - p.2) (n + k)
    Set.InjOn Prod.fst ((S.filter fun p ↦ f p = z : Finset (List α × ℕ)) :
      Set (List α × ℕ)) := by
  intro S f p₁ hp₁ p₂ hp₂ hfst
  rcases p₁ with ⟨u₁, d₁⟩
  rcases p₂ with ⟨u₂, d₂⟩
  dsimp only at hfst
  subst hfst
  simp only [S, f, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
    at hp₁ hp₂
  rcases hp₁ with ⟨⟨hu₁, hd₁k⟩, hf₁⟩
  rcases hp₂ with ⟨⟨_, hd₂k⟩, hf₂⟩
  have hge := hfirst_ge u₁ hu₁
  have hmin := hfirst_min u₁ hu₁
  have hspec := hfirst_spec u₁ hu₁
  have hlt_absurd : ∀ a b : ℕ, a < b → b ≤ k →
      infSlice w (firstOcc u₁ - a) (n + k) = infSlice w (firstOcc u₁ - b) (n + k) → False := by
    intro a b hab hbk heq
    have hdrop := congrArg (fun l : List α ↦ (l.drop a).take n) heq
    rw [take_drop_infSlice_add (hab.le.trans hbk), take_drop_infSlice_add (hab.le.trans hbk),
      Nat.sub_add_cancel ((hab.le.trans hbk).trans hge), hspec] at hdrop
    exact hmin (firstOcc u₁ - b + a) (by omega) hdrop.symm
  rcases lt_trichotomy d₁ d₂ with h12 | rfl | h21
  · exact False.elim (hlt_absurd d₁ d₂ h12 hd₂k (hf₁.trans hf₂.symm))
  · rfl
  · exact False.elim (hlt_absurd d₂ d₁ h21 hd₁k (hf₂.trans hf₁.symm))

/-- **Allouche–Baake–Cassaigne–Damanik (2003), Theorem 12**: if `w : ℕ → α` over a finite
alphabet is not eventually periodic, then for every `n ≥ 1`,
`oneSidedPalindromeComplexity w n < (16 / n) * oneSidedComplexity w (n + n / 4)`. -/
theorem oneSidedPalindromeComplexity_lt_sixteen_div_mul [Finite α] (w : ℕ → α)
    (hw : ¬ IsEventuallyPeriodicOneSided w) {n : ℕ} (hn : 1 ≤ n) :
    (oneSidedPalindromeComplexity w n : ℝ) <
      (16 / (n : ℝ)) * (oneSidedComplexity w (n + n / 4) : ℝ) := by
  by_cases hn16 : n < 16
  · have hpal_le : oneSidedPalindromeComplexity w n ≤ oneSidedComplexity w (n + n / 4) :=
      (oneSidedPalindromeComplexity_le_oneSidedComplexity w n).trans
        (oneSidedComplexity_mono w (Nat.le_add_right n (n / 4)))
    have hpos : (0 : ℝ) < (oneSidedComplexity w (n + n / 4) : ℝ) := by
      exact_mod_cast oneSidedComplexity_pos w (n + n / 4)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlt : (1 : ℝ) < 16 / (n : ℝ) := (one_lt_div hn_pos).2 (by exact_mod_cast hn16)
    calc (oneSidedPalindromeComplexity w n : ℝ)
        ≤ 1 * (oneSidedComplexity w (n + n / 4) : ℝ) := by
          rw [one_mul]; exact_mod_cast hpal_le
      _ < (16 / (n : ℝ)) * (oneSidedComplexity w (n + n / 4) : ℝ) :=
          mul_lt_mul_of_pos_right hlt hpos
  · classical
    set k : ℕ := n / 4
    have hk4 : 4 ≤ k := by omega
    let P : Set (List α) := oneSidedPalindromicLanguageOfLength w n
    let Psmall : Set (List α) := {u ∈ P | ∃ i < k, infSlice w i n = u}
    let Plarge : Set (List α) := P \ Psmall
    have hP_fin : P.Finite := oneSidedPalindromicLanguageOfLength_finite w n
    have hPlarge_fin : Plarge.Finite := hP_fin.sdiff
    have hP_sub : Psmall ⊆ P := fun _ hu ↦ hu.1
    have hP_card : P.ncard = Psmall.ncard + Plarge.ncard := by
      rw [← Set.ncard_sdiff_add_ncard_of_subset hP_sub hP_fin, add_comm]
    let z₀ : List α := infSlice w 0 (n + k)
    have hz₀_len : z₀.length = n + k := length_infSlice w 0 (n + k)
    have hPsmall_sub : Psmall ⊆ {u : List α | u.length = n ∧ u <:+: z₀ ∧ u.Palindrome} := by
      intro u ⟨huP, i, hik, hiu⟩
      rw [mem_oneSidedPalindromicLanguageOfLength_iff] at huP
      refine ⟨length_eq_of_mem_oneSidedLanguageOfLength huP.1, ?_, huP.2⟩
      have hinf := infSlice_infix_of_le (w := w) (m := n) (n := n + k) (Nat.zero_le i) (by omega)
      simpa only [hiu] using hinf
    have hPsmall_le : Psmall.ncard ≤ 2 :=
      (Set.ncard_le_ncard hPsmall_sub (finite_setOf_length_eq _ n)).trans
        (List.ncard_palindromic_factors_le_two z₀ n (by rw [hz₀_len]; omega))
    let firstOcc : List α → ℕ := fun u ↦
      if hu : u ∈ oneSidedLanguageOfLength w n then
        Nat.find ((mem_oneSidedLanguageOfLength_iff).1 hu)
      else 0
    have hfirst_spec : ∀ u ∈ P, infSlice w (firstOcc u) n = u := by
      intro u hu
      have huL : u ∈ oneSidedLanguageOfLength w n :=
        oneSidedPalindromicLanguageOfLength_subset w n hu
      dsimp only [firstOcc]
      split_ifs
      exact Nat.find_spec ((mem_oneSidedLanguageOfLength_iff).1 huL)
    have hfirst_min : ∀ u ∈ P, ∀ j < firstOcc u, infSlice w j n ≠ u := by
      intro u hu j hj
      have huL : u ∈ oneSidedLanguageOfLength w n :=
        oneSidedPalindromicLanguageOfLength_subset w n hu
      dsimp only [firstOcc] at hj
      split_ifs at hj
      exact Nat.find_min ((mem_oneSidedLanguageOfLength_iff).1 huL) hj
    have hfirst_ge : ∀ u ∈ Plarge, k ≤ firstOcc u := by
      intro u ⟨huP, huNot⟩
      by_contra! hlt
      exact huNot ⟨huP, firstOcc u, hlt, hfirst_spec u huP⟩
    let Lfin : Finset (List α) := hPlarge_fin.toFinset
    let T : Finset (List α) := (oneSidedLanguageOfLength_finite w (n + k)).toFinset
    let S : Finset (List α × ℕ) := Lfin ×ˢ Finset.Iic k
    let f : List α × ℕ → List α := fun p ↦ infSlice w (firstOcc p.1 - p.2) (n + k)
    have hf_maps : ∀ p ∈ S, f p ∈ T := fun p _ ↦
      (oneSidedLanguageOfLength_finite w (n + k)).mem_toFinset.2 ⟨_, rfl⟩
    have hfib : ∀ z ∈ T, (S.filter fun p ↦ f p = z).card ≤ 2 := by
      intro z hz
      let Fz : Finset (List α × ℕ) := S.filter fun p ↦ f p = z
      have hLfin_spec : ∀ u ∈ Lfin, infSlice w (firstOcc u) n = u := fun u hu ↦
        hfirst_spec u (hPlarge_fin.mem_toFinset.1 hu).1
      have hLfin_min : ∀ u ∈ Lfin, ∀ j < firstOcc u, infSlice w j n ≠ u := fun u hu ↦
        hfirst_min u (hPlarge_fin.mem_toFinset.1 hu).1
      have hLfin_ge : ∀ u ∈ Lfin, k ≤ firstOcc u := fun u hu ↦
        hfirst_ge u (hPlarge_fin.mem_toFinset.1 hu)
      have hinj : Set.InjOn Prod.fst (Fz : Set (List α × ℕ)) :=
        abcd_fiber_injOn w n k Lfin firstOcc hLfin_spec hLfin_min hLfin_ge z
      have hcard_eq : Fz.card = (Fz.image Prod.fst).card :=
        (Finset.card_image_of_injOn hinj).symm
      have himg_sub : (Fz.image Prod.fst : Set (List α)) ⊆
          {u : List α | u.length = n ∧ u <:+: z ∧ u.Palindrome} := by
        intro u hu
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_product, Set.Finite.mem_toFinset, Finset.mem_Iic, Prod.exists,
          Fz, S, Lfin] at hu
        rcases hu with ⟨u', d, ⟨⟨hu', hdk⟩, hfz⟩, rfl⟩
        have huP : u' ∈ P := hu'.1
        rw [mem_oneSidedPalindromicLanguageOfLength_iff] at huP
        refine ⟨length_eq_of_mem_oneSidedLanguageOfLength huP.1, ?_, huP.2⟩
        have hdrop : (z.drop d).take n = u' := by
          rw [← hfz]
          dsimp only [f]
          rw [take_drop_infSlice_add hdk, Nat.sub_add_cancel (hdk.trans (hfirst_ge u' hu')),
            hfirst_spec u' hu'.1]
        rw [← hdrop]
        exact take_drop_infix z d n
      have hz_len : z.length = n + k := by
        rw [Set.Finite.mem_toFinset] at hz
        exact length_eq_of_mem_oneSidedLanguageOfLength hz
      have hpal2 := List.ncard_palindromic_factors_le_two z n (by rw [hz_len]; omega)
      rw [hcard_eq, ← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard himg_sub (finite_setOf_length_eq _ n)).trans hpal2
    have hS_le : (k + 1) * Plarge.ncard ≤ 2 * oneSidedComplexity w (n + k) := by
      have hsum := Finset.card_eq_sum_card_fiberwise hf_maps
      have hsum_le : S.card ≤ ∑ _z ∈ T, 2 := by
        rw [hsum]
        exact Finset.sum_le_sum fun z hz ↦ hfib z hz
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum_le
      have hS_card : S.card = Plarge.ncard * (k + 1) := by
        rw [Finset.card_product, Nat.card_Iic, Set.ncard_eq_toFinset_card Plarge hPlarge_fin]
      have hT_card : T.card = oneSidedComplexity w (n + k) := by
        rw [oneSidedComplexity_def, Set.ncard_eq_toFinset_card _
          (oneSidedLanguageOfLength_finite w (n + k))]
      linarith
    have hmh := add_one_le_oneSidedComplexity_of_not_eventually_periodic w hw (n + k)
    have hmul1 : n * P.ncard ≤ 4 * (k + 1) * P.ncard :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul2 : 4 * (k + 1) * P.ncard ≤ 8 * (k + 1) + 8 * oneSidedComplexity w (n + k) := by
      have hP_le : P.ncard ≤ 2 + Plarge.ncard := by omega
      nlinarith
    have hnat : n * P.ncard < 16 * oneSidedComplexity w (n + k) := by omega
    have hreal : (n : ℝ) * (oneSidedPalindromeComplexity w n : ℝ) <
        16 * (oneSidedComplexity w (n + k) : ℝ) := by
      rw [oneSidedPalindromeComplexity_def]
      exact_mod_cast hnat
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_mul_eq_mul_div, lt_div_iff₀ hn_pos, mul_comm]
    exact hreal

end AbcdBound

/-! ### 4. Baláži–Masáková–Pelantová (2007), Theorem 1.2 -/

section BmpTheorem

variable {α : Type*}

private lemma reverse_infix_of_infix {u v : List α} (h : u <:+: v) : u.reverse <:+: v.reverse := by
  rcases h with ⟨s, t, rfl⟩
  exact ⟨t.reverse, s.reverse, by simp only [List.reverse_append, List.append_assoc]⟩

private lemma mem_oneSidedWordFactors_of_infix {w : ℕ → α} {u : List α} {i n : ℕ}
    (h : u <:+: infSlice w i n) : u ∈ oneSidedWordFactors w := by
  rcases h with ⟨s, t, hst⟩
  have hlen : s.length + u.length ≤ n := by
    have := congrArg List.length hst
    simp only [List.length_append, length_infSlice] at this
    omega
  refine ⟨i + s.length, ?_⟩
  have hdrop := congrArg (fun l ↦ (l.drop s.length).take u.length) hst.symm
  simpa only [infSlice_drop, infSlice_take, Nat.min_eq_left (by omega : u.length ≤ n - s.length),
    List.append_assoc, List.drop_left, List.take_left] using hdrop

/-- **Baláži–Masáková–Pelantová (2007), Theorem 1.2(a)**: if `w : ℕ → α` is uniformly
recurrent and not closed under reversal, then `oneSidedPalindromeComplexity w n = 0` for all
sufficiently large `n`. -/
theorem oneSidedPalindromeComplexity_eq_zero_eventually_of_not_closedUnderReversal
    {w : ℕ → α} (hur : IsUniformlyRecurrentOneSided w)
    (hnot : ¬ IsClosedUnderReversalOneSided w) :
    ∀ᶠ n : ℕ in Filter.atTop, oneSidedPalindromeComplexity w n = 0 := by
  rw [isClosedUnderReversalOneSided_iff] at hnot
  push Not at hnot
  obtain ⟨u, hu, hurev⟩ := hnot
  obtain ⟨R, hR⟩ := hur u hu
  refine Filter.eventually_atTop.2 ⟨R, fun n hn ↦ ?_⟩
  have hemp : oneSidedPalindromicLanguageOfLength w n = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
    rw [mem_oneSidedPalindromicLanguageOfLength_iff, mem_oneSidedLanguageOfLength_iff] at hp
    rcases hp with ⟨⟨j, hjp⟩, hpal⟩
    obtain ⟨i, hji, hir, hiu⟩ := hR j
    have hij : i + u.length ≤ j + n := hir.trans (Nat.add_le_add_left hn j)
    have hup : u <:+: p := by
      have hinf := infSlice_infix_of_le (w := w) (m := u.length) (n := n) hji hij
      simpa only [hjp, hiu] using hinf
    have hurev_p : u.reverse <:+: p := hpal.reverse_eq ▸ reverse_infix_of_infix hup
    exact hurev (mem_oneSidedWordFactors_of_infix (hjp ▸ hurev_p))
  rw [oneSidedPalindromeComplexity_def, hemp, Set.ncard_empty]

private lemma reverse_take_of_length_succ {e : List α} {n : ℕ} (he : e.length = n + 1) :
    e.reverse.take n = (e.drop 1).reverse := by
  have hrev := congrArg List.reverse (List.take_append_drop 1 e)
  rw [List.reverse_append] at hrev
  have hlen : (e.drop 1).reverse.length = n := by
    simp only [List.length_reverse, List.length_drop, he]; omega
  calc e.reverse.take n = ((e.drop 1).reverse ++ (e.take 1).reverse).take n := by rw [hrev]
    _ = (e.drop 1).reverse := List.take_left' hlen

private lemma reverse_drop_one_of_length_succ {e : List α} {n : ℕ} (he : e.length = n + 1) :
    e.reverse.drop 1 = (e.take n).reverse := by
  have hrev := congrArg List.reverse (List.take_append_drop n e)
  rw [List.reverse_append] at hrev
  have hlen : (e.drop n).reverse.length = 1 := by
    simp only [List.length_reverse, List.length_drop, he]; omega
  calc e.reverse.drop 1 = ((e.drop n).reverse ++ (e.take n).reverse).drop 1 := by rw [hrev]
    _ = (e.take n).reverse := List.drop_left' hlen

private lemma ext_of_take_eq_drop_eq {e₁ e₂ : List α} {n : ℕ} (hn : 1 ≤ n)
    (he₁ : e₁.length = n + 1) (he₂ : e₂.length = n + 1)
    (ht : e₁.take n = e₂.take n) (hd : e₁.drop 1 = e₂.drop 1) : e₁ = e₂ := by
  refine List.ext_getElem (he₁.trans he₂.symm) fun i hi₁ hi₂ ↦ ?_
  by_cases hin : i < n
  · exact getElem_eq_of_take_eq hi₁ hi₂ hin ht
  · have hi_eq : i = n := by omega
    have hd₁ : n - 1 < (e₁.drop 1).length := by simp only [List.length_drop, he₁]; omega
    have hd₂ : n - 1 < (e₂.drop 1).length := by simp only [List.length_drop, he₂]; omega
    have hget := congrArg (fun l : List α ↦ l[n - 1]?) hd
    rw [List.getElem?_eq_getElem hd₁, List.getElem?_eq_getElem hd₂, Option.some.injEq,
      List.getElem_drop, List.getElem_drop] at hget
    have hidx : 1 + (n - 1) = i := by omega
    simpa only [hidx] using hget

private lemma palindrome_of_take_eq_reverse_drop {x : List α} {n : ℕ} (hn : 1 ≤ n)
    (hx : x.length = n) (h : x.take (n - 1) = (x.drop 1).reverse) : x.Palindrome := by
  rw [List.palindrome_iff_forall_getElem]
  intro i hi
  by_cases hn1 : n = 1
  · have hi0 : i = 0 := by omega
    congr 1
    omega
  · have hstep : ∀ (j : ℕ) (hj : j < n - 1),
        x[j]'(by rw [hx]; omega) = x[n - 1 - j]'(by rw [hx]; omega) := by
      intro j hj
      have ht₁ : j < (x.take (n - 1)).length := by simp only [List.length_take, hx]; omega
      have ht₂ : j < ((x.drop 1).reverse).length := by
        simp only [List.length_reverse, List.length_drop, hx]; omega
      have hget := congrArg (fun l : List α ↦ l[j]?) h
      rw [List.getElem?_eq_getElem ht₁, List.getElem?_eq_getElem ht₂, Option.some.injEq,
        List.getElem_take, List.getElem_reverse, List.getElem_drop] at hget
      simp only [List.length_drop, hx] at hget
      simpa only [show 1 + (n - 1 - 1 - j) = n - 1 - j by omega] using hget
    by_cases hij : i < n - 1
    · simpa only [hx] using hstep i hij
    · have hi_eq : i = n - 1 := by omega
      have h0 := (hstep 0 (by omega)).symm
      simpa only [hx, hi_eq, Nat.sub_self, Nat.sub_zero] using h0

private lemma getElem_eq_mod_two_of_step {u v : List α} {n : ℕ}
    (hu : u.length = n) (hv : v.length = n)
    (huv : u.take (n - 1) = v.drop 1) (hvu : u.drop 1 = v.take (n - 1)) :
    (∀ (i : ℕ) (hi : i + 1 < n),
      u[i]'(by rw [hu]; omega) = v[i + 1]'(by rw [hv]; omega)) ∧
      (∀ (i : ℕ) (hi : i + 1 < n),
        v[i]'(by rw [hv]; omega) = u[i + 1]'(by rw [hu]; omega)) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have ht₁ : i < (u.take (n - 1)).length := by simp only [List.length_take, hu]; omega
    have ht₂ : i < (v.drop 1).length := by simp only [List.length_drop, hv]; omega
    have hget := congrArg (fun l : List α ↦ l[i]?) huv
    rw [List.getElem?_eq_getElem ht₁, List.getElem?_eq_getElem ht₂, Option.some.injEq,
      List.getElem_take, List.getElem_drop] at hget
    simpa only [Nat.add_comm 1 i] using hget
  · have ht₁ : i < (u.drop 1).length := by simp only [List.length_drop, hu]; omega
    have ht₂ : i < (v.take (n - 1)).length := by simp only [List.length_take, hv]; omega
    have hget := congrArg (fun l : List α ↦ l[i]?) hvu
    rw [List.getElem?_eq_getElem ht₁, List.getElem?_eq_getElem ht₂, Option.some.injEq,
      List.getElem_drop, List.getElem_take] at hget
    simpa only [Nat.add_comm 1 i] using hget.symm

private lemma getElem_eq_mod_two {u : List α} {n : ℕ} (hu : u.length = n)
    (h2 : ∀ (i : ℕ) (hi : i + 2 < n),
      u[i]'(by rw [hu]; omega) = u[i + 2]'(by rw [hu]; omega)) :
    ∀ i (hi : i < n), u[i]'(hu ▸ hi) = u[i % 2]'(by rw [hu]; omega) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hi2 : i < 2
    · have hm : i % 2 = i := Nat.mod_eq_of_lt hi2
      simp only [hm]
    · have hprev := ih (i - 2) (by omega) (by omega)
      have hstep := h2 (i - 2) (by omega)
      have hm : (i - 2) % 2 = i % 2 := by omega
      simp only [show i - 2 + 2 = i by omega] at hstep
      rw [← hstep, hprev]
      congr 1

private lemma palindrome_or_reverse_eq_of_cross_eq {u v : List α} {n : ℕ} (hn : 1 ≤ n)
    (hu : u.length = n) (hv : v.length = n)
    (huv : u.take (n - 1) = v.drop 1) (hvu : u.drop 1 = v.take (n - 1)) :
    u.Palindrome ∨ u.reverse = v := by
  by_cases hn1 : n = 1
  · exact Or.inl (List.palindrome_of_length_le_one (by omega))
  · obtain ⟨h_uv, h_vu⟩ := getElem_eq_mod_two_of_step hu hv huv hvu
    have hu2 : ∀ (i : ℕ) (hi : i + 2 < n),
        u[i]'(by rw [hu]; omega) = u[i + 2]'(by rw [hu]; omega) := fun i hi ↦
      (h_uv i (by omega)).trans (h_vu (i + 1) (by omega))
    have hv2 : ∀ (i : ℕ) (hi : i + 2 < n),
        v[i]'(by rw [hv]; omega) = v[i + 2]'(by rw [hv]; omega) := fun i hi ↦
      (h_vu i (by omega)).trans (h_uv (i + 1) (by omega))
    have hum := getElem_eq_mod_two hu hu2
    have hvm := getElem_eq_mod_two hv hv2
    rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1'
    · right
      refine List.ext_getElem (by simp only [List.length_reverse, hu, hv]) fun i hi₁ hi₂ ↦ ?_
      rw [List.getElem_reverse]
      simp only [hu]
      have hin : i < n := hv ▸ hi₂
      rw [hum (n - 1 - i) (by omega), hvm i hin]
      rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
      · have hmir : (n - 1 - i) % 2 = 1 := by omega
        simp only [hi0, hmir]
        exact (h_vu 0 (by omega)).symm
      · have hmir : (n - 1 - i) % 2 = 0 := by omega
        simp only [hi1, hmir]
        exact h_uv 0 (by omega)
    · left
      rw [List.palindrome_iff_forall_getElem]
      intro i hi
      have hin : i < n := hu ▸ hi
      simp only [hu]
      rw [hum i hin, hum (n - 1 - i) (by omega)]
      congr 1
      omega

private lemma orb_take_eq_orb_drop_iff_palindrome {e : List α} {n : ℕ} (he : e.length = n + 1) :
    s(e.take n, (e.take n).reverse) = s(e.drop 1, (e.drop 1).reverse) ↔ e.Palindrome := by
  constructor
  · intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h, _⟩ | ⟨h, _⟩
    · by_cases hn0 : n = 0
      · exact List.palindrome_of_length_le_one (by omega)
      · have hstep : ∀ (i : ℕ) (hi : i + 1 < n + 1),
            e[i]'(by rw [he]; omega) = e[i + 1]'(by rw [he]; omega) := by
          intro i hi
          have ht₁ : i < (e.take n).length := by simp only [List.length_take, he]; omega
          have ht₂ : i < (e.drop 1).length := by simp only [List.length_drop, he]; omega
          have hget := congrArg (fun l : List α ↦ l[i]?) h
          rw [List.getElem?_eq_getElem ht₁, List.getElem?_eq_getElem ht₂, Option.some.injEq,
            List.getElem_take, List.getElem_drop] at hget
          simpa only [Nat.add_comm 1 i] using hget
        have hconst : ∀ i (hi : i < n + 1), e[i]'(he ▸ hi) = e[0]'(by rw [he]; omega) := by
          intro i
          induction i with
          | zero => intro _; rfl
          | succ i ih => intro hi; exact (hstep i hi).symm.trans (ih (by omega))
        rw [List.palindrome_iff_forall_getElem]
        intro i hi
        have hin : i < n + 1 := he ▸ hi
        simp only [he]
        exact (hconst i hin).trans (hconst (n - i) (by omega)).symm
    · exact palindrome_of_take_eq_reverse_drop (by omega) he h
  · intro hp
    have htake : e.take n = (e.drop 1).reverse := by
      have hr := reverse_take_of_length_succ he
      rwa [hp.reverse_eq] at hr
    rw [htake, List.reverse_reverse, Sym2.eq_swap]

private lemma edgeOrb_eq_iff_of_nonloop {e₁ e₂ : List α} {n : ℕ}
    (he₁ : e₁.length = n + 1) (he₂ : e₂.length = n + 1)
    (hne : s(e₁.take n, (e₁.take n).reverse) ≠ s(e₁.drop 1, (e₁.drop 1).reverse))
    (heq : s(s(e₂.take n, (e₂.take n).reverse), s(e₂.drop 1, (e₂.drop 1).reverse)) =
      s(s(e₁.take n, (e₁.take n).reverse), s(e₁.drop 1, (e₁.drop 1).reverse))) :
    e₂ = e₁ ∨ e₂ = e₁.reverse := by
  have hn : 1 ≤ n := by
    by_contra! hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    exact hne ((orb_take_eq_orb_drop_iff_palindrome he₁).2
      (List.palindrome_of_length_le_one (by omega)))
  have h_aligned : ∀ {e' : List α}, e'.length = n + 1 →
      s(e'.take n, (e'.take n).reverse) = s(e₁.take n, (e₁.take n).reverse) →
      s(e'.drop 1, (e'.drop 1).reverse) = s(e₁.drop 1, (e₁.drop 1).reverse) → e' = e₁ := by
    intro e' he' htu hdv
    set u := e₁.take n
    set v := e₁.drop 1
    set u' := e'.take n
    set v' := e'.drop 1
    have hu_len : u.length = n := by simp only [u, List.length_take, he₁]; omega
    have hv_len : v.length = n := by simp only [v, List.length_drop, he₁]; omega
    have huv : u.drop 1 = v.take (n - 1) := by
      simp only [u, v, List.drop_take]
    have hu'v' : u'.drop 1 = v'.take (n - 1) := by
      simp only [u', v', List.drop_take]
    rw [Sym2.eq_iff] at htu hdv
    have hu_cases : u' = u ∨ u' = u.reverse := htu.imp (fun h ↦ h.1) (fun h ↦ h.1)
    have hv_cases : v' = v ∨ v' = v.reverse := hdv.imp (fun h ↦ h.1) (fun h ↦ h.1)
    have h_vpal : u' = u → v' = v.reverse → e' = e₁ := by
      intro hu_eq hv_eq
      have hcross : v.take (n - 1) = (v.drop 1).reverse := by
        calc v.take (n - 1) = u.drop 1 := huv.symm
          _ = u'.drop 1 := by rw [hu_eq]
          _ = v'.take (n - 1) := hu'v'
          _ = v.reverse.take (n - 1) := by rw [hv_eq]
          _ = (v.drop 1).reverse := reverse_take_of_length_succ (by omega)
      have hv_pal := palindrome_of_take_eq_reverse_drop hn hv_len hcross
      exact ext_of_take_eq_drop_eq hn he' he₁ hu_eq (hv_eq.trans hv_pal.reverse_eq)
    rcases hu_cases with hu_eq | hu_rev
    · rcases hv_cases with hv_eq | hv_rev
      · exact ext_of_take_eq_drop_eq hn he' he₁ hu_eq hv_eq
      · exact h_vpal hu_eq hv_rev
    · rcases hv_cases with hv_eq | hv_rev
      · have hcross : (u.take (n - 1)).reverse = u.drop 1 := by
          calc (u.take (n - 1)).reverse = u.reverse.drop 1 :=
                (reverse_drop_one_of_length_succ (by omega)).symm
            _ = u'.drop 1 := by rw [hu_rev]
            _ = v'.take (n - 1) := hu'v'
            _ = v.take (n - 1) := by rw [hv_eq]
            _ = u.drop 1 := huv.symm
        have hcross' : u.take (n - 1) = (u.drop 1).reverse := by
          simpa only [List.reverse_reverse] using congrArg List.reverse hcross
        have hu_pal := palindrome_of_take_eq_reverse_drop hn hu_len hcross'
        exact ext_of_take_eq_drop_eq hn he' he₁ (hu_rev.trans hu_pal.reverse_eq) hv_eq
      · have hcross : (u.take (n - 1)).reverse = (v.drop 1).reverse := by
          calc (u.take (n - 1)).reverse = u.reverse.drop 1 :=
                (reverse_drop_one_of_length_succ (by omega)).symm
            _ = u'.drop 1 := by rw [hu_rev]
            _ = v'.take (n - 1) := hu'v'
            _ = v.reverse.take (n - 1) := by rw [hv_rev]
            _ = (v.drop 1).reverse := reverse_take_of_length_succ (by omega)
        have hcross' : u.take (n - 1) = v.drop 1 := by
          simpa only [List.reverse_reverse] using congrArg List.reverse hcross
        rcases palindrome_or_reverse_eq_of_cross_eq hn hu_len hv_len hcross' huv with
            hu_pal | huv_rev
        · exact h_vpal (hu_rev.trans hu_pal.reverse_eq) hv_rev
        · exfalso; apply hne
          rw [← huv_rev, List.reverse_reverse, Sym2.eq_swap]
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨ht, hd⟩ | ⟨ht, hd⟩
  · exact Or.inl (h_aligned he₂ ht hd)
  · right
    have he₂_rev : e₂.reverse.length = n + 1 := by simp only [List.length_reverse, he₂]
    have hrev_eq := h_aligned he₂_rev
      (by rw [reverse_take_of_length_succ he₂, List.reverse_reverse, Sym2.eq_swap]; exact hd)
      (by rw [reverse_drop_one_of_length_succ he₂, List.reverse_reverse, Sym2.eq_swap]; exact ht)
    simpa only [List.reverse_reverse] using congrArg List.reverse hrev_eq

private lemma bmp_vertex_orbit_sum [DecidableEq α] {w : ℕ → α} {n : ℕ}
    (hw : IsClosedUnderReversalOneSided w) (Lₙ : Finset (List α))
    (hLₙ : ∀ u, u ∈ Lₙ ↔ u ∈ oneSidedLanguageOfLength w n) :
    let orb : List α → Sym2 (List α) := fun u ↦ s(u, u.reverse)
    Lₙ.card + (Lₙ.filter List.Palindrome).card = 2 * (Lₙ.image orb).card := by
  classical
  intro orb
  let Pₙ := Lₙ.filter List.Palindrome
  let V := Lₙ.image orb
  have h1 := Finset.card_eq_sum_card_fiberwise (f := orb) (s := Lₙ) (t := V)
    (fun u hu ↦ Finset.mem_image_of_mem orb hu)
  have h2 := Finset.card_eq_sum_card_fiberwise (f := orb) (s := Pₙ) (t := V)
    (fun u hu ↦ Finset.mem_image_of_mem orb (Finset.filter_subset _ _ hu))
  have hfib : ∀ o ∈ V,
      (Lₙ.filter fun u ↦ orb u = o).card + (Pₙ.filter fun u ↦ orb u = o).card = 2 := by
    intro o ho
    rcases Finset.mem_image.1 ho with ⟨u, hu, rfl⟩
    have hurev : u.reverse ∈ Lₙ :=
      (hLₙ u.reverse).2 (hw.reverse_mem_languageOfLength ((hLₙ u).1 hu))
    have horb_mem : ∀ {v : List α}, orb v = orb u ↔ v = u ∨ v = u.reverse := by
      intro v
      simp only [orb, Sym2.eq_iff]
      refine ⟨fun h ↦ h.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1), ?_⟩
      rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, List.reverse_reverse u⟩
    by_cases hpal : u.Palindrome
    · have hfL : (Lₙ.filter fun v ↦ orb v = orb u) = {u} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_singleton, horb_mem, hpal.reverse_eq, or_self]
        exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨hu, rfl⟩⟩
      have hfP : (Pₙ.filter fun v ↦ orb v = orb u) = {u} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_singleton, horb_mem, hpal.reverse_eq, or_self, Pₙ]
        exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨⟨hu, hpal⟩, rfl⟩⟩
      rw [hfL, hfP, Finset.card_singleton]
    · have hne : u.reverse ≠ u := fun h ↦ hpal (List.Palindrome.of_reverse_eq h)
      have hfL : (Lₙ.filter fun v ↦ orb v = orb u) = {u, u.reverse} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, horb_mem]
        refine ⟨fun h ↦ h.2, ?_⟩
        rintro (rfl | rfl)
        · exact ⟨hu, Or.inl rfl⟩
        · exact ⟨hurev, Or.inr rfl⟩
      have hfP : (Pₙ.filter fun v ↦ orb v = orb u) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, horb_mem, Pₙ]
        rintro ⟨_, hv_pal⟩ (rfl | rfl)
        · exact hpal hv_pal
        · exact hne (List.reverse_reverse u ▸ congrArg List.reverse hv_pal.reverse_eq)
      rw [hfL, hfP, Finset.card_pair hne.symm, Finset.card_empty]
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_congr rfl hfib, Finset.sum_const,
    smul_eq_mul, mul_comm]

private lemma bmp_nonloop_edge_sum [DecidableEq α] {w : ℕ → α} (n : ℕ)
    (hw : IsClosedUnderReversalOneSided w) (Lₙ₁ : Finset (List α))
    (hLₙ₁ : ∀ e, e ∈ Lₙ₁ ↔ e ∈ oneSidedLanguageOfLength w (n + 1)) :
    let orb : List α → Sym2 (List α) := fun u ↦ s(u, u.reverse)
    let edgeOrb : List α → Sym2 (Sym2 (List α)) := fun e ↦ s(orb (e.take n), orb (e.drop 1))
    let E := Lₙ₁.filter fun e ↦ orb (e.take n) ≠ orb (e.drop 1)
    E.card = 2 * (E.image edgeOrb).card := by
  classical
  intro orb edgeOrb E
  let GE := E.image edgeOrb
  have h1 := Finset.card_eq_sum_card_fiberwise (f := edgeOrb) (s := E) (t := GE)
    (fun e he ↦ Finset.mem_image_of_mem edgeOrb he)
  have hfib : ∀ g ∈ GE, (E.filter fun e ↦ edgeOrb e = g).card = 2 := by
    intro g hg
    rcases Finset.mem_image.1 hg with ⟨e, he, rfl⟩
    have he' := Finset.mem_filter.1 he
    have heL := (hLₙ₁ e).1 he'.1
    have helen : e.length = n + 1 := length_eq_of_mem_oneSidedLanguageOfLength heL
    have hnpal : ¬ e.Palindrome := fun hp ↦ he'.2 ((orb_take_eq_orb_drop_iff_palindrome helen).2 hp)
    have herev_ne : e.reverse ≠ e := fun h ↦ hnpal (List.Palindrome.of_reverse_eq h)
    have herev_L : e.reverse ∈ Lₙ₁ := (hLₙ₁ e.reverse).2 (hw.reverse_mem_languageOfLength heL)
    have herev_orb : edgeOrb e.reverse = edgeOrb e := by
      simp only [edgeOrb, reverse_take_of_length_succ helen, reverse_drop_one_of_length_succ helen]
      have hswap1 : orb (e.drop 1).reverse = orb (e.drop 1) := by
        simp only [orb, List.reverse_reverse, Sym2.eq_swap]
      have hswap2 : orb (e.take n).reverse = orb (e.take n) := by
        simp only [orb, List.reverse_reverse, Sym2.eq_swap]
      rw [hswap1, hswap2, Sym2.eq_swap]
    have herev_E : e.reverse ∈ E := Finset.mem_filter.2 ⟨herev_L, fun h ↦ by
      apply he'.2
      have helen_rev : e.reverse.length = n + 1 := by simp only [List.length_reverse, helen]
      have hp_rev := (orb_take_eq_orb_drop_iff_palindrome helen_rev).1 h
      have : e.Palindrome := List.Palindrome.of_reverse_eq (by
        simpa only [List.reverse_reverse] using congrArg List.reverse hp_rev.reverse_eq)
      exact (orb_take_eq_orb_drop_iff_palindrome helen).2 this⟩
    have hfE : (E.filter fun e' ↦ edgeOrb e' = edgeOrb e) = {e, e.reverse} := by
      ext e'
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, ?_⟩
      · have he'L := (hLₙ₁ e').1 (Finset.mem_filter.1 h.1).1
        exact edgeOrb_eq_iff_of_nonloop helen (length_eq_of_mem_oneSidedLanguageOfLength he'L)
          he'.2 h.2
      · rintro (rfl | rfl)
        · exact ⟨he, rfl⟩
        · exact ⟨herev_E, herev_orb⟩
    rw [hfE, Finset.card_pair herev_ne.symm]
  rw [h1, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Baláži–Masáková–Pelantová (2007), Theorem 1.2(b)** (additive form): if `w : ℕ → α`
over a finite alphabet is closed under reversal, then for every `n : ℕ`,
`oneSidedPalindromeComplexity w n + oneSidedPalindromeComplexity w (n + 1) + oneSidedComplexity w n`
`≤ oneSidedComplexity w (n + 1) + 2`. -/
theorem oneSidedPalindromeComplexity_add_succ_add_le_of_closedUnderReversal [Finite α]
    (w : ℕ → α) (hw : IsClosedUnderReversalOneSided w) (n : ℕ) :
    oneSidedPalindromeComplexity w n + oneSidedPalindromeComplexity w (n + 1) +
        oneSidedComplexity w n ≤
      oneSidedComplexity w (n + 1) + 2 := by
  classical
  let orb : List α → Sym2 (List α) := fun u ↦ s(u, u.reverse)
  let edgeOrb : List α → Sym2 (Sym2 (List α)) := fun e ↦ s(orb (e.take n), orb (e.drop 1))
  let Lₙ : Finset (List α) := (oneSidedLanguageOfLength_finite w n).toFinset
  let Lₙ₁ : Finset (List α) := (oneSidedLanguageOfLength_finite w (n + 1)).toFinset
  let Pₙ : Finset (List α) := Lₙ.filter List.Palindrome
  let Pₙ₁ : Finset (List α) := Lₙ₁.filter List.Palindrome
  let E : Finset (List α) := Lₙ₁.filter fun e ↦ orb (e.take n) ≠ orb (e.drop 1)
  let V : Finset (Sym2 (List α)) := Lₙ.image orb
  let GE : Finset (Sym2 (Sym2 (List α))) := E.image edgeOrb
  have hLₙ_mem : ∀ u, u ∈ Lₙ ↔ u ∈ oneSidedLanguageOfLength w n := fun u ↦
    (oneSidedLanguageOfLength_finite w n).mem_toFinset
  have hLₙ₁_mem : ∀ e, e ∈ Lₙ₁ ↔ e ∈ oneSidedLanguageOfLength w (n + 1) := fun e ↦
    (oneSidedLanguageOfLength_finite w (n + 1)).mem_toFinset
  have hLₙ_card : Lₙ.card = oneSidedComplexity w n := by
    rw [oneSidedComplexity_def, Set.ncard_eq_toFinset_card _ (oneSidedLanguageOfLength_finite w n)]
  have hLₙ₁_card : Lₙ₁.card = oneSidedComplexity w (n + 1) := by
    rw [oneSidedComplexity_def,
      Set.ncard_eq_toFinset_card _ (oneSidedLanguageOfLength_finite w (n + 1))]
  have hPₙ_card : Pₙ.card = oneSidedPalindromeComplexity w n := by
    rw [oneSidedPalindromeComplexity_def,
      Set.ncard_eq_toFinset_card _ (oneSidedPalindromicLanguageOfLength_finite w n)]
    congr 1; ext u
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset,
      mem_oneSidedPalindromicLanguageOfLength_iff, Lₙ, Pₙ]
  have hPₙ₁_card : Pₙ₁.card = oneSidedPalindromeComplexity w (n + 1) := by
    rw [oneSidedPalindromeComplexity_def,
      Set.ncard_eq_toFinset_card _ (oneSidedPalindromicLanguageOfLength_finite w (n + 1))]
    congr 1; ext u
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset,
      mem_oneSidedPalindromicLanguageOfLength_iff, Lₙ₁, Pₙ₁]
  have hV_sum : Lₙ.card + Pₙ.card = 2 * V.card := bmp_vertex_orbit_sum hw Lₙ hLₙ_mem
  have hE_part : Pₙ₁.card + E.card = Lₙ₁.card := by
    have hE_eq : E = Lₙ₁.filter fun e ↦ ¬ e.Palindrome := by
      ext e
      simp only [Finset.mem_filter, E]
      refine and_congr_right fun he ↦ ?_
      exact not_congr (orb_take_eq_orb_drop_iff_palindrome
        (length_eq_of_mem_oneSidedLanguageOfLength ((hLₙ₁_mem e).1 he)))
    rw [hE_eq]
    exact Finset.card_filter_add_card_filter_not _
  have hE_sum : E.card = 2 * GE.card := bmp_nonloop_edge_sum n hw Lₙ₁ hLₙ₁_mem
  let firstIdx : List α → ℕ := fun u ↦
    if hu : u ∈ oneSidedLanguageOfLength w n then
      Nat.find ((mem_oneSidedLanguageOfLength_iff).1 hu)
    else 0
  let M : ℕ := Lₙ.sup firstIdx
  let v : ℕ → Sym2 (List α) := fun i ↦ orb (infSlice w i n)
  have hV_sub : V ⊆ (Finset.range (M + 1)).image v := by
    intro o ho
    rcases Finset.mem_image.1 ho with ⟨u, hu, rfl⟩
    have huL := (hLₙ_mem u).1 hu
    have hle : firstIdx u ≤ M := Finset.le_sup hu
    have hspec : infSlice w (firstIdx u) n = u := by
      dsimp only [firstIdx]; split_ifs
      exact Nat.find_spec ((mem_oneSidedLanguageOfLength_iff).1 huL)
    exact Finset.mem_image.2 ⟨firstIdx u, Finset.mem_range.2 (by omega), by simp only [v, hspec]⟩
  have hG_sub : ((Finset.range M).filter fun i ↦ v i ≠ v (i + 1)).image
      (fun i ↦ s(v i, v (i + 1))) ⊆ GE := by
    intro g hg
    rcases Finset.mem_image.1 hg with ⟨i, hi, rfl⟩
    have hne : v i ≠ v (i + 1) := (Finset.mem_filter.1 hi).2
    let e := infSlice w i (n + 1)
    have heL : e ∈ Lₙ₁ := (hLₙ₁_mem e).2 ⟨i, rfl⟩
    have htake : e.take n = infSlice w i n := by
      simp only [e, infSlice_take, Nat.min_eq_left (Nat.le_succ n)]
    have hdrop : e.drop 1 = infSlice w (i + 1) n := by
      simp only [e, infSlice_drop, Nat.add_sub_cancel]
    have heE : e ∈ E := Finset.mem_filter.2 ⟨heL, by simpa only [htake, hdrop] using hne⟩
    exact Finset.mem_image.2 ⟨e, heE, by simp only [edgeOrb, htake, hdrop, v]⟩
  have hpath := TauCeti.card_image_range_le_card_nonloop_edges_add_one v M
  have hV_le : V.card ≤ GE.card + 1 :=
    (Finset.card_le_card hV_sub).trans
      (hpath.trans (Nat.add_le_add_right (Finset.card_le_card hG_sub) 1))
  omega

/-- **Baláži–Masáková–Pelantová (2007), Theorem 1.2(b)** (difference form): if `w : ℕ → α`
over a finite alphabet is closed under reversal, then for every `n : ℕ`,
`oneSidedPalindromeComplexity w n + oneSidedPalindromeComplexity w (n + 1) ≤`
`oneSidedComplexity w (n + 1) - oneSidedComplexity w n + 2`. -/
theorem oneSidedPalindromeComplexity_add_succ_le_of_closedUnderReversal [Finite α]
    (w : ℕ → α) (hw : IsClosedUnderReversalOneSided w) (n : ℕ) :
    oneSidedPalindromeComplexity w n + oneSidedPalindromeComplexity w (n + 1) ≤
      oneSidedComplexity w (n + 1) - oneSidedComplexity w n + 2 := by
  have hadd := oneSidedPalindromeComplexity_add_succ_add_le_of_closedUnderReversal w hw n
  have hmono := oneSidedComplexity_mono w (Nat.le_succ n)
  omega

end BmpTheorem

/-! ### 5. Concrete Witnesses and Sharpness -/

section Witnesses

private lemma infSlice_const_false (i n : ℕ) :
    infSlice (fun _ : ℕ ↦ false) i n = List.replicate n false :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp only [getElem_infSlice, List.getElem_replicate]

private lemma oneSidedLanguageOfLength_const_false (n : ℕ) :
    oneSidedLanguageOfLength (fun _ : ℕ ↦ false) n = {List.replicate n false} := by
  ext u
  simp only [mem_oneSidedLanguageOfLength_iff, infSlice_const_false, exists_const,
    Set.mem_singleton_iff, eq_comm]

/-- The palindromic language of length `n` of `fun _ ↦ false` is `{List.replicate n false}`. -/
theorem oneSidedPalindromicLanguageOfLength_const_false (n : ℕ) :
    oneSidedPalindromicLanguageOfLength (fun _ : ℕ ↦ false) n = {List.replicate n false} := by
  ext u
  simp only [mem_oneSidedPalindromicLanguageOfLength_iff, oneSidedLanguageOfLength_const_false,
    Set.mem_singleton_iff, and_iff_left_iff_imp]
  rintro rfl
  exact List.Palindrome.of_reverse_eq List.reverse_replicate

/-- The constant word `fun _ ↦ false` has palindrome complexity `1` at every length. -/
theorem oneSidedPalindromeComplexity_const_false (n : ℕ) :
    oneSidedPalindromeComplexity (fun _ : ℕ ↦ false) n = 1 := by
  rw [oneSidedPalindromeComplexity_def, oneSidedPalindromicLanguageOfLength_const_false,
    Set.ncard_singleton]

/-- The constant word `fun _ ↦ false` has topological complexity entropy `0`. -/
theorem oneSidedEntropy_const_false : oneSidedEntropy (fun _ : ℕ ↦ false) = 0 := by
  rw [oneSidedEntropy_def]
  have hset : (fun n : ℕ ↦ Real.log (oneSidedComplexity (fun _ : ℕ ↦ false) n : ℝ) /
      (n : ℝ)) '' Set.Ici 1 = {0} := by
    ext x
    simp only [Set.mem_image, Set.mem_Ici, oneSidedComplexity_const_false, Nat.cast_one,
      Real.log_one, zero_div, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨1, le_rfl, h.symm⟩⟩
  rw [hset, csInf_singleton]

/-- The constant word `fun _ ↦ false` is closed under reversal. -/
theorem isClosedUnderReversalOneSided_const_false :
    IsClosedUnderReversalOneSided (fun _ : ℕ ↦ false) := by
  rw [isClosedUnderReversalOneSided_iff_languageOfLength]
  intro n u hu
  rw [oneSidedLanguageOfLength_const_false, Set.mem_singleton_iff] at hu ⊢
  rw [hu, List.reverse_replicate]

/-- The constant word `fun _ ↦ false` attains equality in the Baláži–Masáková–Pelantová bound. -/
theorem oneSidedPalindromeComplexity_bmp_eq_const_false (n : ℕ) :
    oneSidedPalindromeComplexity (fun _ : ℕ ↦ false) n +
        oneSidedPalindromeComplexity (fun _ : ℕ ↦ false) (n + 1) =
      oneSidedComplexity (fun _ : ℕ ↦ false) (n + 1) -
        oneSidedComplexity (fun _ : ℕ ↦ false) n + 2 := by
  simp only [oneSidedPalindromeComplexity_const_false, oneSidedComplexity_const_false,
    Nat.sub_self, zero_add]

/-- Sharpness of `¬ IsEventuallyPeriodicOneSided` in the ABCD bound: `fun _ ↦ false` fails the
strict bound at `n = 16`. -/
theorem not_abcd_bound_const_false :
    ¬ ((oneSidedPalindromeComplexity (fun _ : ℕ ↦ false) 16 : ℝ) <
      (16 / (16 : ℝ)) * (oneSidedComplexity (fun _ : ℕ ↦ false) (16 + 16 / 4) : ℝ)) := by
  simp only [oneSidedPalindromeComplexity_const_false, oneSidedComplexity_const_false,
    Nat.cast_one, div_self (by norm_num : (16 : ℝ) ≠ 0), mul_one, lt_self_iff_false,
    not_false_eq_true]

private def altOneSided (n : ℕ) : Bool := decide (n % 2 = 0)

private lemma infSlice_altOneSided_emod {i i' : ℕ} (h : i % 2 = i' % 2) (n : ℕ) :
    infSlice altOneSided i n = infSlice altOneSided i' n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    simp only [getElem_infSlice, altOneSided, decide_eq_decide]
    omega

private lemma infSlice_altOneSided_zero_ne_one {n : ℕ} (hn : 1 ≤ n) :
    infSlice altOneSided 0 n ≠ infSlice altOneSided 1 n := fun heq ↦ by
  have hget := congrArg (fun l : List Bool ↦ l[0]?) heq
  rw [List.getElem?_eq_getElem (by rw [length_infSlice]; exact hn),
    List.getElem?_eq_getElem (by rw [length_infSlice]; exact hn),
    getElem_infSlice, getElem_infSlice] at hget
  simp [altOneSided] at hget

private lemma oneSidedLanguageOfLength_altOneSided {n : ℕ} (hn : 1 ≤ n) :
    oneSidedLanguageOfLength altOneSided n =
      {infSlice altOneSided 0 n, infSlice altOneSided 1 n} := by
  have _ := hn
  ext u
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · exact Or.inl (hi.symm.trans (infSlice_altOneSided_emod h0 n))
  · exact Or.inr (hi.symm.trans (infSlice_altOneSided_emod h1 n))

private lemma reverse_infSlice_altOneSided (i n : ℕ) :
    (infSlice altOneSided i n).reverse = infSlice altOneSided (i + n + 1) n := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  have hjn : j < n := by simpa only [length_infSlice] using hj₂
  rw [List.getElem_reverse, getElem_infSlice, getElem_infSlice]
  simp only [length_infSlice, altOneSided, decide_eq_decide]
  omega

/-- For `n ≥ 1`, the period-2 alternating word `fun n ↦ decide (n % 2 = 0)` has complexity `2`. -/
theorem oneSidedComplexity_alternating {n : ℕ} (hn : 1 ≤ n) :
    oneSidedComplexity (fun k : ℕ ↦ decide (k % 2 = 0)) n = 2 := by
  change oneSidedComplexity altOneSided n = 2
  rw [oneSidedComplexity_def, oneSidedLanguageOfLength_altOneSided hn,
    Set.ncard_pair (infSlice_altOneSided_zero_ne_one hn)]

/-- At every odd length `2 * k + 1`, the alternating word has palindrome complexity `2`. -/
theorem oneSidedPalindromeComplexity_alternating_odd (k : ℕ) :
    oneSidedPalindromeComplexity (fun n : ℕ ↦ decide (n % 2 = 0)) (2 * k + 1) = 2 := by
  change oneSidedPalindromeComplexity altOneSided (2 * k + 1) = 2
  have hpal : ∀ i : ℕ, (infSlice altOneSided i (2 * k + 1)).Palindrome := fun i ↦
    List.Palindrome.of_reverse_eq <| by
      rw [reverse_infSlice_altOneSided]
      exact infSlice_altOneSided_emod (by omega) _
  have hset : oneSidedPalindromicLanguageOfLength altOneSided (2 * k + 1) =
      {infSlice altOneSided 0 (2 * k + 1), infSlice altOneSided 1 (2 * k + 1)} := by
    ext u
    rw [mem_oneSidedPalindromicLanguageOfLength_iff,
      oneSidedLanguageOfLength_altOneSided (by omega)]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rcases h with rfl | rfl
    · exact hpal 0
    · exact hpal 1
  rw [oneSidedPalindromeComplexity_def, hset,
    Set.ncard_pair (infSlice_altOneSided_zero_ne_one (by omega))]

/-- At every positive even length `2 * k + 2`, the alternating word has palindrome complexity
`0`. -/
theorem oneSidedPalindromeComplexity_alternating_even (k : ℕ) :
    oneSidedPalindromeComplexity (fun n : ℕ ↦ decide (n % 2 = 0)) (2 * k + 2) = 0 := by
  change oneSidedPalindromeComplexity altOneSided (2 * k + 2) = 0
  have hnpal : ∀ i : ℕ, ¬ (infSlice altOneSided i (2 * k + 2)).Palindrome := fun i hp ↦ by
    have hrev := hp.reverse_eq
    rw [reverse_infSlice_altOneSided] at hrev
    have hget := congrArg (fun l : List Bool ↦ l[0]?) hrev
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
      getElem_infSlice, getElem_infSlice] at hget
    simp only [Option.some.injEq, altOneSided, decide_eq_decide] at hget
    omega
  have hemp : oneSidedPalindromicLanguageOfLength altOneSided (2 * k + 2) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun u hu ↦ ?_
    rw [mem_oneSidedPalindromicLanguageOfLength_iff,
      oneSidedLanguageOfLength_altOneSided (by omega)] at hu
    rcases hu with ⟨rfl | rfl, hp⟩
    · exact hnpal 0 hp
    · exact hnpal 1 hp
  rw [oneSidedPalindromeComplexity_def, hemp, Set.ncard_empty]

/-- The period-2 alternating word `fun n ↦ decide (n % 2 = 0)` is closed under reversal. -/
theorem isClosedUnderReversalOneSided_alternating :
    IsClosedUnderReversalOneSided (fun n : ℕ ↦ decide (n % 2 = 0)) := by
  change IsClosedUnderReversalOneSided altOneSided
  rw [isClosedUnderReversalOneSided_iff_languageOfLength]
  intro n u ⟨i, hi⟩
  refine ⟨i + n + 1, ?_⟩
  rw [← hi, reverse_infSlice_altOneSided]

/-- For every `n ≥ 1`, the alternating word attains equality in the BMP bound. -/
theorem oneSidedPalindromeComplexity_bmp_eq_alternating {n : ℕ} (hn : 1 ≤ n) :
    oneSidedPalindromeComplexity (fun k : ℕ ↦ decide (k % 2 = 0)) n +
        oneSidedPalindromeComplexity (fun k : ℕ ↦ decide (k % 2 = 0)) (n + 1) =
      oneSidedComplexity (fun k : ℕ ↦ decide (k % 2 = 0)) (n + 1) -
        oneSidedComplexity (fun k : ℕ ↦ decide (k % 2 = 0)) n + 2 := by
  rw [oneSidedComplexity_alternating hn, oneSidedComplexity_alternating (by omega),
    Nat.sub_self, zero_add]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨n / 2 - 1, by omega⟩
    rw [oneSidedPalindromeComplexity_alternating_even k,
      show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega,
      oneSidedPalindromeComplexity_alternating_odd (k + 1), zero_add]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [oneSidedPalindromeComplexity_alternating_odd k,
      show 2 * k + 1 + 1 = 2 * k + 2 by omega,
      oneSidedPalindromeComplexity_alternating_even k, add_zero]

/-- The period-2 alternating word `fun n ↦ decide (n % 2 = 0)` has topological complexity entropy
`0`. -/
theorem oneSidedEntropy_alternating :
    oneSidedEntropy (fun n : ℕ ↦ decide (n % 2 = 0)) = 0 := by
  have ht := tendsto_log_oneSidedComplexity_div (fun n : ℕ ↦ decide (n % 2 = 0))
  have ht' : Filter.Tendsto (fun n : ℕ ↦ Real.log (2 : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have heq : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (oneSidedComplexity (fun k : ℕ ↦ decide (k % 2 = 0)) n : ℝ) / (n : ℝ) =
        Real.log (2 : ℝ) / (n : ℝ) :=
    (Filter.eventually_ge_atTop 1).mono fun n hn ↦ by
      rw [oneSidedComplexity_alternating hn]; norm_cast
  exact tendsto_nhds_unique (ht.congr' heq) ht'

/-- The impulse word `fun n ↦ decide (n = 0)` is not closed under reversal. -/
theorem not_isClosedUnderReversalOneSided_impulse :
    ¬ IsClosedUnderReversalOneSided (fun n : ℕ ↦ decide (n = 0)) := by
  intro hw
  have hmem : [true, false] ∈ oneSidedWordFactors (fun n : ℕ ↦ decide (n = 0)) := ⟨0, rfl⟩
  have hrev := hw [true, false] hmem
  rw [mem_oneSidedWordFactors_iff] at hrev
  obtain ⟨i, hi⟩ := hrev
  have hget := congrArg (fun l : List Bool ↦ l[1]?) hi
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
    getElem_infSlice] at hget
  simp at hget

/-- Sharpness of uniform recurrence in BMP part (a): for every `n ≥ 2`, the impulse word has
palindrome complexity `1` despite not being closed under reversal. -/
theorem oneSidedPalindromeComplexity_impulse_ge_two {n : ℕ} (hn : 2 ≤ n) :
    oneSidedPalindromeComplexity (fun k : ℕ ↦ decide (k = 0)) n = 1 := by
  let w : ℕ → Bool := fun k ↦ decide (k = 0)
  have hset : oneSidedPalindromicLanguageOfLength w n = {List.replicate n false} := by
    ext u
    rw [mem_oneSidedPalindromicLanguageOfLength_iff, mem_oneSidedLanguageOfLength_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, hi⟩, hpal⟩
      rcases i with _ | i
      · exfalso
        have hrev := hpal.reverse_eq
        have h0 := congrArg (fun l : List Bool ↦ l[0]?) hrev
        rw [← hi, List.getElem?_eq_getElem (by simp; omega),
          List.getElem?_eq_getElem (by simp; omega),
          List.getElem_reverse, getElem_infSlice, getElem_infSlice] at h0
        simp only [length_infSlice, w, Option.some.injEq, decide_eq_decide, Nat.zero_add,
          iff_true] at h0
        omega
      · rw [Set.mem_singleton_iff, ← hi]
        refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
        simp only [getElem_infSlice, List.getElem_replicate, w]
        simp [Nat.add_eq_zero_iff]
    · rintro rfl
      refine ⟨⟨1, List.ext_getElem (by simp) fun j _ _ ↦ ?_⟩,
        List.Palindrome.of_reverse_eq List.reverse_replicate⟩
      simp only [getElem_infSlice, List.getElem_replicate, w]
      simp [Nat.add_eq_zero_iff]
  rw [oneSidedPalindromeComplexity_def, hset, Set.ncard_singleton]

/-- The period-3 word `fun n : ℕ ↦ Fin.ofNat 3 n` is uniformly recurrent. -/
theorem isUniformlyRecurrentOneSided_mod_three :
    IsUniformlyRecurrentOneSided (fun n : ℕ ↦ Fin.ofNat 3 n) := by
  let w : ℕ → Fin 3 := fun n ↦ Fin.ofNat 3 n
  intro u ⟨i₀, hi₀⟩
  refine ⟨u.length + 3, fun j ↦ ?_⟩
  let r : ℕ := (i₀ + 3 - j % 3) % 3
  refine ⟨j + r, Nat.le_add_right j r, by omega, ?_⟩
  rw [← hi₀]
  refine List.ext_getElem (by simp) fun k _ _ ↦ ?_
  rw [getElem_infSlice, getElem_infSlice]
  simp only [Fin.ext_iff, Fin.val_ofNat]
  omega

/-- The period-3 word `fun n : ℕ ↦ Fin.ofNat 3 n` is not closed under reversal. -/
theorem not_isClosedUnderReversalOneSided_mod_three :
    ¬ IsClosedUnderReversalOneSided (fun n : ℕ ↦ Fin.ofNat 3 n) := by
  let w : ℕ → Fin 3 := fun n ↦ Fin.ofNat 3 n
  intro hw
  have hmem : ([0, 1] : List (Fin 3)) ∈ oneSidedWordFactors w :=
    ⟨0, List.ext_getElem (by simp) fun j _ hj₂ ↦ by
      have hj2 : j < 2 := hj₂
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl⟩
  have hrev := hw [0, 1] hmem
  rw [mem_oneSidedWordFactors_iff] at hrev
  obtain ⟨i, hi⟩ := hrev
  have h0 := congrArg (fun l : List (Fin 3) ↦ l[0]?) hi
  have h1 := congrArg (fun l : List (Fin 3) ↦ l[1]?) hi
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
    getElem_infSlice] at h0
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
    getElem_infSlice] at h1
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.getElem_cons_zero, List.getElem_cons_succ, Option.some.injEq, Fin.ext_iff,
    Fin.val_ofNat, Fin.val_one, Fin.val_zero] at h0 h1
  omega

/-- Joint non-vacuity witness for BMP part (a): the uniformly recurrent period-3 word has
eventually zero palindrome complexity. -/
theorem oneSidedPalindromeComplexity_mod_three_eq_zero :
    ∀ᶠ n : ℕ in Filter.atTop,
      oneSidedPalindromeComplexity (fun k : ℕ ↦ Fin.ofNat 3 k) n = 0 :=
  oneSidedPalindromeComplexity_eq_zero_eventually_of_not_closedUnderReversal
    isUniformlyRecurrentOneSided_mod_three not_isClosedUnderReversalOneSided_mod_three

/-- Joint non-vacuity witness for ABCD Theorem 12: the characteristic word of powers of two
satisfies the strict `16 / n` bound at every `n ≥ 1`. -/
theorem oneSidedPalindromeComplexity_pow_two_lt {n : ℕ} (hn : 1 ≤ n) :
    (oneSidedPalindromeComplexity (fun i : ℕ ↦ decide (∃ k ≤ i, i = 2 ^ k)) n : ℝ) <
      (16 / (n : ℝ)) *
        (oneSidedComplexity (fun i : ℕ ↦ decide (∃ k ≤ i, i = 2 ^ k)) (n + n / 4) : ℝ) :=
  oneSidedPalindromeComplexity_lt_sixteen_div_mul _ not_isEventuallyPeriodicOneSided_pow_two hn

end Witnesses

end InfiniteWord
