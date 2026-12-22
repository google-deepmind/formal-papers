module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.FibonacciWord
public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Dynamics.SymbolicDynamics.WordFrequency

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Factor Avoidance, Fourth-Power-Freeness, and Factor Densities of the Fibonacci Word

This module develops structural factor-avoidance, quasi-fourth-power-freeness, asymptotic factor
densities, and fast recursive finite-prefix occurrence counts for the infinite Fibonacci word
`List.fibonacciWord : ℕ → Bool` (`false` = $0$, `true` = $1$, `false ↦ [false, true]`,
`true ↦ [false]`).

## Main declarations

- **Substitution and local structure**: `List.fibonacciSubst_injective`,
  `List.fibonacciSubst_infPrefix_eq`, `List.fibonacciWord_no_triple_false`,
  `List.fibonacciWord_pred_succ_of_true`, `List.fibonacciWord_pred_succ_of_double_false`.
- **Forbidden factors**: `List.not_isFactorOfInf_11_fibonacciWord`,
  `List.not_isFactorOfInf_000_fibonacciWord`, `List.not_isFactorOfInf_111_fibonacciWord`,
  `List.not_isFactorOfInf_0000_fibonacciWord`, `List.not_isFactorOfInf_0110_fibonacciWord`,
  `List.not_isFactorOfInf_1111_fibonacciWord`, `List.not_isFactorOfInf_10101_fibonacciWord`,
  `List.not_isFactorOfInf_101010_fibonacciWord`.
- **Occurrence bridges**: `List.wordOccurrenceCount_eq_wordOccCountList`,
  `List.wordOccCountSeq_eq_card_filter_infSlice`,
  `List.wordOccCountSeq_eq_wordOccCountList_infPrefix`,
  `List.tendsto_wordFrequency_infPrefix_iff_tendsto_wordOccCountSeq`, `List.listOccCount`.
- **Fourth-power-freeness and sparsity**: `List.fibonacciWord_no_quasi_fourth_power`,
  `List.fibonacciWord_no_fourth_power`, `List.fibonacciWord_occurrence_gap_gt`,
  `List.wordOccCountSeq_fibonacciWord_le_div`,
  `List.tendsto_fibonacciWord_factor_density_upper_zero`.
- **Exact asymptotic densities**: `List.tendsto_wordOccCountSeq_fibonacciWord_false`,
  `List.tendsto_wordOccCountSeq_fibonacciWord_true`,
  `List.tendsto_wordOccCountSeq_fibonacciWord_00`, `List.tendsto_wordOccCountSeq_fibonacciWord_010`,
  `List.tendsto_wordOccCountSeq_fibonacciWord_1001`,
  `List.tendsto_wordOccCountSeq_fibonacciWord_101`,
  `List.tendsto_wordOccCountSeq_fibonacciWord_zero_of_not_isFactorOfInf`.
- **Fast prefix evaluations**: `List.occFibIter`, `List.occFibIter_eq_wordOccCountList`, and exact
  counts at lengths `13`, `21`, and `1000` (including `Bool.not ∘ fibonacciWord`).

## References

* Duaa Abdullah, Jasem Hamoud, *Dynamic and Programmatic Analysis of Fibonacci Word Density*,
  arXiv:2504.04087 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

section SubstitutionAndLocalStructure

private lemma self_lt_fib_add_two (k : ℕ) : k < Nat.fib (k + 2) := by
  induction k with
  | zero => decide
  | succ k _ =>
    have hlt := Nat.fib_add_two_strictMono (Nat.lt_succ_self k)
    change Nat.fib (k + 2) < Nat.fib (k + 1 + 2) at hlt; omega

private lemma getElem_eq_of_list_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {k : ℕ}
    (h1 : k < l₁.length) (h2 : k < l₂.length) : l₁[k]'h1 = l₂[k]'h2 := by subst h; rfl

private lemma getElem_eq_of_list_eq_idx {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {k₁ k₂ : ℕ}
    (hk : k₁ = k₂) (h1 : k₁ < l₁.length) (h2 : k₂ < l₂.length) : l₁[k₁]'h1 = l₂[k₂]'h2 := by
  subst h hk; rfl

private lemma fibonacciSubst_ne_true_cons (ω t : List Bool) : fibonacciSubst ω ≠ true :: t := by
  cases ω with
  | nil => simp [fibonacciSubst_nil]
  | cons b _ => cases b <;> simp [fibonacciSubst_cons]

/-- The Fibonacci substitution morphism `fibonacciSubst` is injective on `List Bool`. -/
theorem fibonacciSubst_injective : Function.Injective fibonacciSubst := by
  intro ω₁ ω₂ h
  induction ω₁ generalizing ω₂ with
  | nil => cases ω₂ with
    | nil => rfl | cons b _ => cases b <;> simp [fibonacciSubst_nil, fibonacciSubst_cons] at h
  | cons b₁ ω₁' ih =>
    cases ω₂ with
    | nil => cases b₁ <;> simp [fibonacciSubst_nil, fibonacciSubst_cons] at h
    | cons b₂ ω₂' =>
      cases b₁ <;> cases b₂
      · simp only [fibonacciSubst_cons, Bool.false_eq_true, ↓reduceIte, cons_append,
          nil_append, cons.injEq, true_and] at h; exact congrArg (false :: ·) (ih h)
      · simp only [fibonacciSubst_cons, Bool.false_eq_true, ↓reduceIte, cons_append,
          nil_append, cons.injEq, true_and] at h
        exact False.elim (fibonacciSubst_ne_true_cons ω₂' (fibonacciSubst ω₁') h.symm)
      · simp only [fibonacciSubst_cons, ↓reduceIte, Bool.false_eq_true, cons_append,
          nil_append, cons.injEq, true_and] at h
        exact False.elim (fibonacciSubst_ne_true_cons ω₁' (fibonacciSubst ω₂') h)
      · simp only [fibonacciSubst_cons, ↓reduceIte, singleton_append, cons.injEq, true_and] at h
        exact congrArg (true :: ·) (ih h)

/-- Fixed-point property of `fibonacciSubst` on any prefix `infPrefix fibonacciWord M`. -/
theorem fibonacciSubst_infPrefix_eq (M : ℕ) :
    fibonacciSubst (infPrefix fibonacciWord M) =
      infPrefix fibonacciWord (M + (infPrefix fibonacciWord M).count false) := by
  have hsub := fibonacciSubst_prefix_of_prefix
    (infPrefix_prefix_of_le (w := fibonacciWord) (self_lt_fib_add_two M).le)
  rw [show (infPrefix fibonacciWord (Nat.fib (M + 2))).fibonacciSubst =
      infPrefix fibonacciWord (Nat.fib (M + 3)) from (infPrefix_eq_ofFn _ _).symm ▸
        (fibonacciSubst_ofFn_fibonacciWord M).trans (infPrefix_eq_ofFn _ _).symm] at hsub
  rcases hsub with ⟨t, ht⟩
  have htake := congrArg (List.take (fibonacciSubst (infPrefix fibonacciWord M)).length) ht
  have hlen : (fibonacciSubst (infPrefix fibonacciWord M)).length =
      M + (infPrefix fibonacciWord M).count false := by rw [length_fibonacciSubst, length_infPrefix]
  have hle_fib : M + (infPrefix fibonacciWord M).count false ≤ Nat.fib (M + 3) := by
    have ht_len := congrArg List.length ht; rw [length_append, hlen, length_infPrefix] at ht_len
    omega
  rwa [take_left, hlen, infPrefix_take, Nat.min_eq_left hle_fib] at htake

private lemma infPrefix_fibonacciWord_no_adj_true (M j : ℕ)
    (hj : j + 1 < (infPrefix fibonacciWord M).length) :
    ¬ ((infPrefix fibonacciWord M)[j]'(by omega) = true ∧
      (infPrefix fibonacciWord M)[j + 1]'hj = true) := by
  rw [length_infPrefix] at hj
  rw [getElem_infPrefix _ _ _ (by rw [length_infPrefix]; omega),
    getElem_infPrefix _ _ _ (by rw [length_infPrefix]; omega)]
  exact fibonacciWord_no_adj_true j

private lemma fibonacciSubst_double_false_props :
    ∀ (ω : List Bool),
      (∀ j (hj : j + 1 < ω.length), ¬ (ω[j]'(by omega) = true ∧ ω[j + 1]'hj = true)) →
      ∀ i (hi : i + 2 < (fibonacciSubst ω).length),
        (fibonacciSubst ω)[i]'(by omega) = false → (fibonacciSubst ω)[i + 1]'(by omega) = false →
        (fibonacciSubst ω)[i + 2]'hi = true ∧
          ∀ (_ : 1 ≤ i), (fibonacciSubst ω)[i - 1]'(by omega) = true
  | [], _, _, hi, _, _ => by simp [fibonacciSubst_nil] at hi
  | [true], _, _, hi, _, _ => by simp [fibonacciSubst_cons, fibonacciSubst_nil] at hi
  | true :: true :: _, hno, _, _, _, _ => by exfalso; exact hno 0 (by simp) ⟨rfl, rfl⟩
  | false :: ω', hno, i, hi, h0, h1 => by
    have hno' : ∀ j (hj : j + 1 < ω'.length), ¬ (ω'[j]'(by omega) = true ∧ ω'[j + 1]'hj = true) :=
      fun j hj ⟨ha, hb⟩ ↦ hno (j + 1) (by simp only [length_cons]; omega) ⟨ha, hb⟩
    rcases i with _ | _ | k
    · simp [fibonacciSubst_cons] at h1
    · simp [fibonacciSubst_cons] at h0
    · simp only [fibonacciSubst_cons, Bool.false_eq_true, ↓reduceIte, cons_append,
        nil_append, length_cons] at hi h0 h1 ⊢
      have hstep := fibonacciSubst_double_false_props ω' hno' k (by omega) h0 h1
      refine ⟨hstep.1, fun _ ↦ ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rfl
      · simpa [show k + 2 - 1 = (k - 1) + 2 by omega] using hstep.2 hk
  | true :: false :: ω', hno, i, hi, h0, h1 => by
    have hno' : ∀ j (hj : j + 1 < ω'.length), ¬ (ω'[j]'(by omega) = true ∧ ω'[j + 1]'hj = true) :=
      fun j hj ⟨ha, hb⟩ ↦ hno (j + 2) (by simp only [length_cons]; omega) ⟨ha, hb⟩
    rcases i with _ | _ | _ | k
    · exact ⟨by simp [fibonacciSubst_cons], fun h ↦ by omega⟩
    · simp [fibonacciSubst_cons] at h1
    · simp [fibonacciSubst_cons] at h0
    · simp only [fibonacciSubst_cons, ↓reduceIte, Bool.false_eq_true, cons_append,
        nil_append, length_cons] at hi h0 h1 ⊢
      have hstep := fibonacciSubst_double_false_props ω' hno' k (by omega) h0 h1
      refine ⟨hstep.1, fun _ ↦ ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rfl
      · simpa [show k + 3 - 1 = (k - 1) + 3 by omega] using hstep.2 hk
termination_by ω => ω.length

/-- Every occurrence of `true` at `1 ≤ i` in `fibonacciWord` is surrounded by `false`. -/
theorem fibonacciWord_pred_succ_of_true {i : ℕ} (hi : 1 ≤ i) (ht : fibonacciWord i = true) :
    fibonacciWord (i - 1) = false ∧ fibonacciWord (i + 1) = false := by
  refine ⟨?_, ?_⟩
  · by_contra h; have hbad := fibonacciWord_no_adj_true (i - 1)
    rw [show i - 1 + 1 = i by omega] at hbad; exact hbad ⟨Bool.eq_true_of_not_eq_false h, ht⟩
  · by_contra h; exact fibonacciWord_no_adj_true i ⟨ht, Bool.eq_true_of_not_eq_false h⟩

/-- Every occurrence of `[false, false]` at `1 ≤ i` in `fibonacciWord` is surrounded by `true`. -/
theorem fibonacciWord_pred_succ_of_double_false {i : ℕ} (hi : 1 ≤ i)
    (h0 : fibonacciWord i = false) (h1 : fibonacciWord (i + 1) = false) :
    fibonacciWord (i - 1) = true ∧ fibonacciWord (i + 2) = true := by
  let M : ℕ := i + 3; let S : List Bool := infPrefix fibonacciWord M
  have hfix : fibonacciSubst S = infPrefix fibonacciWord (M + S.count false) :=
    fibonacciSubst_infPrefix_eq M
  have hlen_lt : i + 2 < (fibonacciSubst S).length := by rw [hfix, length_infPrefix]; omega
  have hget : ∀ j (_ : j ≤ i + 2), (fibonacciSubst S)[j]'(by omega) = fibonacciWord j :=
    fun j hj ↦ (getElem_eq_of_list_eq hfix (by omega) (by rw [length_infPrefix]; omega)).trans
      (getElem_infPrefix fibonacciWord (M + S.count false) j (by rw [length_infPrefix]; omega))
  have hprops := fibonacciSubst_double_false_props S (infPrefix_fibonacciWord_no_adj_true M)
    i hlen_lt ((hget i (by omega)).trans h0) ((hget (i + 1) (by omega)).trans h1)
  exact ⟨(hget (i - 1) (by omega)).symm.trans (hprops.2 hi),
    (hget (i + 2) (by omega)).symm.trans hprops.1⟩

/-- The infinite Fibonacci word contains no three consecutive `false` letters. -/
theorem fibonacciWord_no_triple_false (i : ℕ) :
    ¬ (fibonacciWord i = false ∧ fibonacciWord (i + 1) = false ∧
      fibonacciWord (i + 2) = false) := by
  rintro ⟨h0, h1, h2⟩; rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : fibonacciWord 1 = true := fibonacciWord_one; rw [this] at h1; cases h1
  · have ⟨_, htrue⟩ := fibonacciWord_pred_succ_of_double_false hi h0 h1; rw [htrue] at h2; cases h2

end SubstitutionAndLocalStructure

section ForbiddenFactors

private lemma not_isFactorOfInf_of_infix_forbidden {u v : List Bool}
    (huv : u <:+: v) (hu : ¬ IsFactorOfInf u fibonacciWord) :
    ¬ IsFactorOfInf v fibonacciWord := fun hv ↦ hu (hv.of_infix huv)

private lemma infSlice_getElem_eq {w : ℕ → Bool} {i n k : ℕ} {u : List Bool}
    (h : infSlice w i n = u) (hk : k < u.length) : w (i + k) = u[k] := by
  have hk_len : k < (infSlice w i n).length := by have := congrArg List.length h; omega
  rw [← getElem_infSlice w i n k hk_len]; exact getElem_eq_of_list_eq h hk_len hk

/-- `[true, true]` (`11`) is not a factor of `fibonacciWord`. -/
theorem not_isFactorOfInf_11_fibonacciWord : ¬ IsFactorOfInf [true, true] fibonacciWord := by
  rintro ⟨i, hi⟩; exact fibonacciWord_no_adj_true i
    ⟨infSlice_getElem_eq hi (k := 0) (by decide), infSlice_getElem_eq hi (k := 1) (by decide)⟩

/-- `[false, false, false]` (`000`) is not a factor of `fibonacciWord`. -/
theorem not_isFactorOfInf_000_fibonacciWord :
    ¬ IsFactorOfInf [false, false, false] fibonacciWord := by
  rintro ⟨i, hi⟩
  exact fibonacciWord_no_triple_false i ⟨infSlice_getElem_eq hi (k := 0) (by decide),
    infSlice_getElem_eq hi (k := 1) (by decide), infSlice_getElem_eq hi (k := 2) (by decide)⟩

/-- `[true, true, true]` (`111`) is not a factor of `fibonacciWord`. -/
theorem not_isFactorOfInf_111_fibonacciWord : ¬ IsFactorOfInf [true, true, true] fibonacciWord :=
  not_isFactorOfInf_of_infix_forbidden ⟨[], [true], rfl⟩ not_isFactorOfInf_11_fibonacciWord

/-- `[false, false, false, false]` (`0000`) is not a factor of `fibonacciWord`. -/
theorem not_isFactorOfInf_0000_fibonacciWord :
    ¬ IsFactorOfInf [false, false, false, false] fibonacciWord :=
  not_isFactorOfInf_of_infix_forbidden ⟨[], [false], rfl⟩ not_isFactorOfInf_000_fibonacciWord

/-- `[false, true, true, false]` (`0110`) is not a factor of `fibonacciWord`. -/
theorem not_isFactorOfInf_0110_fibonacciWord :
    ¬ IsFactorOfInf [false, true, true, false] fibonacciWord :=
  not_isFactorOfInf_of_infix_forbidden ⟨[false], [false], rfl⟩ not_isFactorOfInf_11_fibonacciWord

/-- `[true, true, true, true]` (`1111`) is not a factor of `fibonacciWord`. -/
theorem not_isFactorOfInf_1111_fibonacciWord :
    ¬ IsFactorOfInf [true, true, true, true] fibonacciWord :=
  not_isFactorOfInf_of_infix_forbidden ⟨[], [true, true], rfl⟩ not_isFactorOfInf_11_fibonacciWord

private lemma fibonacciSubst_split_at (s : List Bool) (p : ℕ) (hp : p ≤ (fibonacciSubst s).length)
    (hbound : p = (fibonacciSubst s).length ∨
      ∃ h : p < (fibonacciSubst s).length, (fibonacciSubst s)[p]'h = false) :
    ∃ s₁ s₂ : List Bool, s = s₁ ++ s₂ ∧ (fibonacciSubst s₁).length = p := by
  induction s generalizing p with
  | nil =>
    simp only [fibonacciSubst_nil, length_nil] at hp
    have hp0 : p = 0 := by omega
    subst hp0; exact ⟨[], [], rfl, rfl⟩
  | cons b s' ih => cases b with
    | true =>
      rcases p with _ | q
      · exact ⟨[], true :: s', rfl, rfl⟩
      · simp only [fibonacciSubst_cons, ↓reduceIte, singleton_append, length_cons,
          getElem_cons_succ] at hp hbound
        obtain ⟨s₁, s₂, hs', hs₁⟩ := ih q (by omega)
          (hbound.imp (by omega) fun ⟨h, hf⟩ ↦ ⟨by omega, hf⟩)
        exact ⟨true :: s₁, s₂, by rw [hs', cons_append], by simp [fibonacciSubst_cons, hs₁]⟩
    | false =>
      rcases p with _ | _ | q
      · exact ⟨[], false :: s', rfl, rfl⟩
      · exfalso
        simp only [fibonacciSubst_cons, Bool.false_eq_true, ↓reduceIte, cons_append, nil_append,
          length_cons, getElem_cons_succ, getElem_cons_zero] at hbound
        rcases hbound with heq | ⟨_, hf⟩ <;> [omega; cases hf]
      · simp only [fibonacciSubst_cons, Bool.false_eq_true, ↓reduceIte, cons_append, nil_append,
          length_cons, getElem_cons_succ] at hp hbound
        obtain ⟨s₁, s₂, hs', hs₁⟩ := ih q (by omega)
          (hbound.imp (by omega) fun ⟨h, hf⟩ ↦ ⟨by omega, hf⟩)
        exact ⟨false :: s₁, s₂, by rw [hs', cons_append], by simp [fibonacciSubst_cons, hs₁]⟩

private lemma fibonacciSubst_split_infSlice {rest : List Bool} {a K : ℕ} (L : ℕ)
    (hrest : fibonacciSubst rest = infSlice fibonacciWord a K) (hLK : L ≤ K)
    (hb : L = K ∨ fibonacciWord (a + L) = false) :
    ∃ u rest' : List Bool, rest = u ++ rest' ∧ fibonacciSubst u = infSlice fibonacciWord a L ∧
      fibonacciSubst rest' = infSlice fibonacciWord (a + L) (K - L) := by
  have hlen : (fibonacciSubst rest).length = K := by rw [hrest, length_infSlice]
  have hbound : L = (fibonacciSubst rest).length ∨
      ∃ h : L < (fibonacciSubst rest).length, (fibonacciSubst rest)[L]'h = false := by
    rcases eq_or_lt_of_le hLK with rfl | hlt
    · exact Or.inl hlen.symm
    · rcases hb with rfl | hf
      · exact Or.inl hlen.symm
      · have hlt' : L < (fibonacciSubst rest).length := hlt.trans_eq hlen.symm
        exact Or.inr ⟨hlt', (getElem_eq_of_list_eq hrest hlt'
          (by rw [length_infSlice]; exact hlt)).trans (by rw [getElem_infSlice]; exact hf)⟩
  obtain ⟨u, rest', hEq, hu⟩ := fibonacciSubst_split_at rest L (hLK.trans_eq hlen.symm) hbound
  have hsub := congrArg fibonacciSubst hEq; rw [fibonacciSubst_append] at hsub
  refine ⟨u, rest', hEq, ?_, ?_⟩
  · have ht := congrArg (List.take L) (hsub.symm.trans hrest)
    rwa [take_left' hu, infSlice_take, Nat.min_eq_left hLK] at ht
  · have hd := congrArg (List.drop L) (hsub.symm.trans hrest)
    rwa [drop_left' hu, infSlice_drop] at hd

/-- `[true, false, true, false, true]` (`10101`) is not a factor of `fibonacciWord`. -/
theorem not_isFactorOfInf_10101_fibonacciWord :
    ¬ IsFactorOfInf [true, false, true, false, true] fibonacciWord := by
  rintro ⟨i, hi⟩
  have hget : ∀ k (hk : k < 5),
      fibonacciWord (i + k) = ([true, false, true, false, true] : List Bool)[k]'hk :=
    fun k hk ↦ infSlice_getElem_eq hi hk
  have hi0 : fibonacciWord i = true := hget 0 (by decide)
  have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; exact Bool.false_ne_true (fibonacciWord_zero.symm.trans hi0)
  have hpred := (fibonacciWord_pred_succ_of_true hi_pos hi0).1
  have hi5 := (fibonacciWord_pred_succ_of_true (by omega) (hget 4 (by decide))).2
  let M : ℕ := i + 6; let S : List Bool := infPrefix fibonacciWord M; let K : ℕ := M + S.count false
  have hfix : fibonacciSubst S = infSlice fibonacciWord 0 K := by
    rw [infSlice_zero_left]; exact fibonacciSubst_infPrefix_eq M
  obtain ⟨pre, rest₀, hS0, _, hrest₀⟩ := fibonacciSubst_split_infSlice (i - 1) hfix
    (by dsimp [K, M]; omega) (Or.inr (by simpa using hpred))
  rw [zero_add] at hrest₀
  obtain ⟨u₀, rest₁, hR0, hu₀, hrest₁⟩ := fibonacciSubst_split_infSlice 2 hrest₀
    (by dsimp [K, M]; omega)
    (Or.inr (by rw [show i - 1 + 2 = i + 1 by omega]; exact hget 1 (by decide)))
  obtain ⟨u₁, rest₂, hR1, hu₁, hrest₂⟩ := fibonacciSubst_split_infSlice 2 hrest₁
    (by dsimp [K, M]; omega)
    (Or.inr (by rw [show i - 1 + 2 + 2 = i + 3 by omega]; exact hget 3 (by decide)))
  obtain ⟨u₂, rest₃, hR2, hu₂, _⟩ := fibonacciSubst_split_infSlice 2 hrest₂
    (by dsimp [K, M]; omega) (Or.inr (by rw [show i - 1 + 2 + 2 + 2 = i + 5 by omega]; exact hi5))
  have hfalse_of : ∀ a u, fibonacciSubst u = infSlice fibonacciWord a 2 →
      fibonacciWord a = false → fibonacciWord (a + 1) = true → u = [false] := fun a u hu h0 h1 ↦
    fibonacciSubst_injective <| by
      rw [hu, show (2 : ℕ) = 1 + 1 from rfl, infSlice_add, infSlice_one, infSlice_one, h0, h1]; rfl
  have hu₀_eq := hfalse_of _ _ hu₀ hpred (by rw [show i - 1 + 1 = i by omega]; exact hi0)
  have hu₁_eq := hfalse_of _ _ (by rwa [show i - 1 + 2 = i + 1 by omega] at hu₁)
    (hget 1 (by decide)) (hget 2 (by decide))
  have hu₂_eq := hfalse_of _ _ (by rwa [show i - 1 + 2 + 2 = i + 3 by omega] at hu₂)
    (hget 3 (by decide)) (hget 4 (by decide))
  exact not_isFactorOfInf_000_fibonacciWord ((isFactorOfInf_infPrefix fibonacciWord M).of_infix
    ⟨pre, rest₃, by have h := hS0; rw [hR0, hR1, hR2, hu₀_eq, hu₁_eq, hu₂_eq] at h
                    simpa [append_assoc] using h.symm⟩)

/-- `[true, false, true, false, true, false]` (`101010`) is not a factor of `fibonacciWord`. -/
theorem not_isFactorOfInf_101010_fibonacciWord :
    ¬ IsFactorOfInf [true, false, true, false, true, false] fibonacciWord :=
  not_isFactorOfInf_of_infix_forbidden ⟨[], [false], rfl⟩ not_isFactorOfInf_10101_fibonacciWord

end ForbiddenFactors

section OccurrenceBridges

private lemma prefixWord_eq_infPrefix {α : Type*} (w : ℕ → α) (n : ℕ) :
    SymbolicDynamics.FullShift.prefixWord w n = infPrefix w n := by
  rw [SymbolicDynamics.FullShift.prefixWord_def, infPrefix_eq_ofFn]

private lemma prefixWord_shift_eq_infSlice {α : Type*} (w : ℕ → α) (j n : ℕ) :
    SymbolicDynamics.FullShift.prefixWord (SymbolicDynamics.FullShift.shift j w) n =
      infSlice w j n := by
  rw [SymbolicDynamics.FullShift.prefixWord_def, infSlice_eq_ofFn]; congr 1

private lemma card_filter_congr_dec {α : Type*} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) :
    (@Finset.filter α p d₁ s).card = (@Finset.filter α p d₂ s).card := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂; subst h; rfl

/-- `InfiniteWord.wordOccurrenceCount` agrees with `SymbolicDynamics.FullShift.wordOccCountList`. -/
theorem wordOccurrenceCount_eq_wordOccCountList {α : Type*} [DecidableEq α] (u B : List α) :
    InfiniteWord.wordOccurrenceCount u B = SymbolicDynamics.FullShift.wordOccCountList u B := by
  by_cases hu : u = []
  · subst hu
    rw [InfiniteWord.wordOccurrenceCount_nil, SymbolicDynamics.FullShift.wordOccCountList_nil]
  · rw [InfiniteWord.wordOccurrenceCount_def,
      SymbolicDynamics.FullShift.wordOccCountList_eq_of_ne_nil hu,
      card_filter_congr_dec (Finset.range (B.length + 1 - u.length))
        (fun j ↦ (B.drop j).take u.length = u) _ (fun j ↦ inferInstance)]
    refine Finset.card_bij (fun i _ ↦ i) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro i hi; obtain ⟨hir, _, h2⟩ := Finset.mem_filter.mp hi; rw [Finset.mem_range] at hir
      have hu_pos : 1 ≤ u.length := length_pos_of_ne_nil hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2⟩
    · intro i hi; obtain ⟨hir, h2⟩ := Finset.mem_filter.mp hi; rw [Finset.mem_range] at hir
      have hu_pos : 1 ≤ u.length := length_pos_of_ne_nil hu
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, h2⟩, rfl⟩

/-- Characterization of `wordOccCountSeq` via `List.infSlice`. -/
theorem wordOccCountSeq_eq_card_filter_infSlice {α : Type*} [DecidableEq α]
    (u : List α) (w : ℕ → α) (N : ℕ) :
    SymbolicDynamics.FullShift.wordOccCountSeq u w N =
      ((Finset.range N).filter fun j ↦ infSlice w j u.length = u).card := by
  rw [SymbolicDynamics.FullShift.wordOccCountSeq_def, card_filter_congr_dec (Finset.range N)
      (fun j ↦ SymbolicDynamics.FullShift.prefixWord
        (SymbolicDynamics.FullShift.shift j w) u.length = u) _ (fun j ↦ inferInstance)]
  congr 1; exact Finset.filter_congr fun j _ ↦ by rw [prefixWord_shift_eq_infSlice]

/-- For nonempty `u`, `wordOccCountSeq u w N` equals `wordOccCountList u` on the prefix of
length `N + u.length - 1`. -/
theorem wordOccCountSeq_eq_wordOccCountList_infPrefix {α : Type*} (u : List α) (hu : u ≠ [])
    (w : ℕ → α) (N : ℕ) :
    SymbolicDynamics.FullShift.wordOccCountSeq u w N =
      SymbolicDynamics.FullShift.wordOccCountList u (infPrefix w (N + u.length - 1)) := by
  classical
  rw [wordOccCountSeq_eq_card_filter_infSlice,
    SymbolicDynamics.FullShift.wordOccCountList_eq_of_ne_nil hu, length_infPrefix,
    card_filter_congr_dec _ _ _ (fun j ↦ inferInstance)]
  have hu_pos : 1 ≤ u.length := length_pos_of_ne_nil hu
  rw [show N + u.length - 1 + 1 - u.length = N by omega]
  congr 1; refine Finset.filter_congr fun j hj ↦ ?_
  rw [Finset.mem_range] at hj; rw [infPrefix_drop, infSlice_take, Nat.min_eq_left (by omega)]

/-- Equivalence between limiting `InfiniteWord.wordFrequency` along `infPrefix w N` and limiting
`wordOccCountSeq u w N / N`. -/
theorem tendsto_wordFrequency_infPrefix_iff_tendsto_wordOccCountSeq {α : Type*} [DecidableEq α]
    (u : List α) (w : ℕ → α) (r : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ InfiniteWord.wordFrequency u (infPrefix w N))
        Filter.atTop (nhds r) ↔
      Filter.Tendsto (fun N : ℕ ↦ (SymbolicDynamics.FullShift.wordOccCountSeq u w N : ℝ) / (N : ℝ))
        Filter.atTop (nhds r) := by
  have htop : Filter.Tendsto (fun N : ℕ ↦ (u.length : ℝ) * (1 / (N : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (u.length : ℝ)
  have hdiff : Filter.Tendsto (fun N : ℕ ↦
      (SymbolicDynamics.FullShift.wordOccCountSeq u w N : ℝ) / (N : ℝ) -
        InfiniteWord.wordFrequency u (infPrefix w N)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ htop
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; dsimp only [Function.comp_apply]
    rw [InfiniteWord.wordFrequency_def, length_infPrefix,
      wordOccurrenceCount_eq_wordOccCountList, ← sub_div, abs_div, abs_of_pos hN_pos, mul_one_div]
    have hsub := SymbolicDynamics.FullShift.abs_wordOccCountSeq_sub_wordOccCountList_le
      (w := u) (B := infPrefix w N) (x := w) (M := 0)
      (by rw [SymbolicDynamics.FullShift.shift_zero, length_infPrefix, prefixWord_eq_infPrefix])
    rw [SymbolicDynamics.FullShift.shift_zero, length_infPrefix] at hsub
    exact div_le_div_of_nonneg_right hsub hN_pos.le
  exact ⟨fun h ↦ by simpa using h.add hdiff, fun h ↦ by simpa using h.sub hdiff⟩

/-- Computable occurrence counter for `u` as a contiguous subword of `B`. -/
def listOccCount {α : Type*} [DecidableEq α] (u : List α) : List α → ℕ
  | [] => 0
  | b :: bs => if u = [] then (b :: bs).length
      else (if u.isPrefixOf (b :: bs) then 1 else 0) + listOccCount u bs

@[simp, grind =] lemma listOccCount_nil_right {α : Type*} [DecidableEq α] (u : List α) :
    listOccCount u [] = 0 := rfl

@[simp, grind =] lemma listOccCount_nil_left {α : Type*} [DecidableEq α] (B : List α) :
    listOccCount ([] : List α) B = B.length := by cases B <;> simp [listOccCount]

@[simp, grind =] lemma listOccCount_cons_of_ne_nil {α : Type*} [DecidableEq α] {u : List α}
    (hu : u ≠ []) (b : α) (bs : List α) :
    listOccCount u (b :: bs) = (if u.isPrefixOf (b :: bs) then 1 else 0) + listOccCount u bs := by
  simp [listOccCount, hu]

/-- `listOccCount` agrees with `InfiniteWord.wordOccurrenceCount`. -/
theorem listOccCount_eq_wordOccurrenceCount {α : Type*} [DecidableEq α] (u B : List α) :
    listOccCount u B = InfiniteWord.wordOccurrenceCount u B := by
  by_cases hu : u = []
  · subst hu; rw [listOccCount_nil_left, InfiniteWord.wordOccurrenceCount_nil]
  · induction B with
    | nil => simp [InfiniteWord.wordOccurrenceCount_nil_right]
    | cons b bs ih =>
      rw [listOccCount_cons_of_ne_nil hu, ih,
        InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def]
      let S := (Finset.range (b :: bs).length).filter fun i ↦
        i + u.length ≤ (b :: bs).length ∧ ((b :: bs).drop i).take u.length = u
      have h0_mem : 0 ∈ S ↔ u <+: b :: bs := by
        simp only [S, Finset.mem_filter, Finset.mem_range, length_cons, Nat.zero_add,
          Nat.zero_lt_succ, true_and, drop_zero, prefix_iff_eq_take]
        exact ⟨fun ⟨h1, h2⟩ ↦ h2.symm, fun h ↦
          ⟨by rw [h, length_take, ← length_cons]; exact Nat.min_le_right _ _, h.symm⟩⟩
      have h_erase : (S.erase 0).card = ((Finset.range bs.length).filter fun i ↦
          i + u.length ≤ bs.length ∧ (bs.drop i).take u.length = u).card := by
        refine Finset.card_bij (fun i _ ↦ i - 1) (fun i hi ↦ ?_) (fun a ha b' hb' h ↦ by
            have := Finset.ne_of_mem_erase ha; have := Finset.ne_of_mem_erase hb'; omega)
          (fun k hk ↦ ?_)
        · obtain ⟨hr, he, ht⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)
          rw [Finset.mem_range, length_cons] at hr
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.ne_of_mem_erase hi)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by rw [length_cons] at he; omega, by simpa using ht⟩
        · obtain ⟨hr, he, ht⟩ := Finset.mem_filter.mp hk; rw [Finset.mem_range] at hr
          exact ⟨k + 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by rw [length_cons]; omega),
              by rw [length_cons]; omega, by simpa using ht⟩⟩, by omega⟩
      by_cases hp : u <+: b :: bs
      · rw [isPrefixOf_iff_prefix.mpr hp, ite_eq_left rfl,
          ← Finset.card_erase_add_one (h0_mem.mpr hp), h_erase, add_comm]
      · have hnb : ¬ (u.isPrefixOf (b :: bs) = true) := fun h ↦ hp (isPrefixOf_iff_prefix.mp h)
        rw [ite_eq_right hnb, zero_add, ← h_erase, Finset.erase_eq_of_notMem (h0_mem.not.mpr hp)]

/-- `listOccCount` agrees with `SymbolicDynamics.FullShift.wordOccCountList`. -/
theorem listOccCount_eq_wordOccCountList {α : Type*} [DecidableEq α] (u B : List α) :
    listOccCount u B = SymbolicDynamics.FullShift.wordOccCountList u B :=
  (listOccCount_eq_wordOccurrenceCount u B).trans (wordOccurrenceCount_eq_wordOccCountList u B)

end OccurrenceBridges

section FourthPowerFree

private lemma fibonacciSubst_eq_append_false {x y : List Bool}
    (h : fibonacciSubst x = y ++ [false]) :
    ∃ x₀ : List Bool, x = x₀ ++ [true] ∧ fibonacciSubst x₀ = y := by
  have hx : x ≠ [] := by rintro rfl; simp [fibonacciSubst_nil] at h
  have hsplit := (dropLast_append_getLast hx).symm; have hsub := hsplit ▸ h
  rw [fibonacciSubst_append] at hsub
  cases hlast : x.getLast hx
  · rw [hlast] at hsub; simp only [fibonacciSubst_cons, Bool.false_eq_true, ↓reduceIte,
      fibonacciSubst_nil, append_nil] at hsub
    have hget := congrArg (·.getLast?) hsub; simp at hget
  · rw [hlast] at hsub; simp only [fibonacciSubst_cons, ↓reduceIte, fibonacciSubst_nil,
      append_nil] at hsub
    exact ⟨x.dropLast, hlast ▸ hsplit, append_cancel_right hsub⟩

private lemma fibonacciSubst_eq_append_true {x y : List Bool}
    (h : fibonacciSubst x = y ++ [true]) :
    ∃ x₀ z : List Bool, x = x₀ ++ [false] ∧ y = z ++ [false] ∧ fibonacciSubst x₀ = z := by
  have hx : x ≠ [] := by rintro rfl; simp [fibonacciSubst_nil] at h
  have hsplit := (dropLast_append_getLast hx).symm; have hsub := hsplit ▸ h
  rw [fibonacciSubst_append] at hsub
  cases hlast : x.getLast hx
  · rw [hlast] at hsub; simp only [fibonacciSubst_cons, Bool.false_eq_true, ↓reduceIte,
      fibonacciSubst_nil, append_nil] at hsub
    have hy : y ≠ [] := by rintro rfl; have := congrArg List.length hsub; simp at this
    have hy_split := (dropLast_append_getLast hy).symm
    have hsub_a : (fibonacciSubst x.dropLast ++ [false]) ++ [true] =
        (y.dropLast ++ [y.getLast hy]) ++ [true] := by rw [← hy_split, append_assoc]; exact hsub
    have hylast : y.getLast hy = false := by
      simpa using (congrArg (·.getLast?) (append_cancel_right hsub_a)).symm
    rw [hylast] at hsub_a
    exact ⟨x.dropLast, y.dropLast, hlast ▸ hsplit, hylast ▸ hy_split,
      append_cancel_right (append_cancel_right hsub_a)⟩
  · rw [hlast] at hsub; simp only [fibonacciSubst_cons, ↓reduceIte, fibonacciSubst_nil,
      append_nil] at hsub
    have hget := congrArg (·.getLast?) hsub; simp at hget

private lemma count_false_pos_of_infix_infPrefix {u : List Bool} {M : ℕ}
    (hu_inf : u <:+: infPrefix fibonacciWord M) (hu_len : 2 ≤ (fibonacciSubst u).length) :
    1 ≤ u.count false := by
  by_contra h0; have hcnt : u.count false = 0 := by omega
  have hall : ∀ b ∈ u, b = true := fun b hb ↦ by
    cases b with | true => rfl | false => exfalso; have := List.count_pos_iff.mpr hb; omega
  have hu_le : u.length ≤ 1 := by
    by_contra h2; have hlen2 : 2 ≤ u.length := by omega
    have h0t : u[0]'(by omega) = true := hall _ (getElem_mem (by omega))
    have h1t : u[1]'(by omega) = true := hall _ (getElem_mem (by omega))
    have ht : u.take 2 = [true, true] := ext_getElem (by simp; omega) fun k hk _ ↦ by
      rw [length_take, Nat.min_eq_left hlen2] at hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [h0t, h1t]
    have htd := take_append_drop 2 u; rw [ht] at htd
    exact not_isFactorOfInf_11_fibonacciWord ((isFactorOfInf_infPrefix fibonacciWord M).of_infix
      (List.IsInfix.trans ⟨[], u.drop 2, by simpa using htd⟩ hu_inf))
  rw [length_fibonacciSubst, hcnt] at hu_len; omega

private lemma getElem_zero_dropLast {l : List Bool} (hl : 2 ≤ l.length) :
    l.dropLast[0]'(by simp only [length_dropLast]; omega) = l[0]'(by omega) := by
  cases l with
  | nil => simp at hl
  | cons _ l' => cases l' with | nil => simp at hl | cons _ _ => rfl

private lemma not_append_true_true_factor {x : List Bool}
    (hx : IsFactorOfInf (x ++ [true, true]) fibonacciWord) : False :=
  not_isFactorOfInf_11_fibonacciWord (hx.of_infix ⟨x, [], by simp⟩)

private lemma not_double_false_subst_of_append_true {x v₀ : List Bool} (hv₀ : v₀ ≠ [])
    (hsub : fibonacciSubst x = v₀ ++ [false]) (hfac : IsFactorOfInf (v₀ ++ [true]) fibonacciWord)
    (hx : IsFactorOfInf x fibonacciWord) : False := by
  obtain ⟨_, hv₀_eq⟩ : ∃ v₁, v₀ = v₁ ++ [false] := ⟨v₀.dropLast, by
    have hsplit := (dropLast_append_getLast hv₀).symm
    cases hlast : v₀.getLast hv₀
    · exact hlast ▸ hsplit
    · exfalso; have heq : v₀ ++ [true] = v₀.dropLast ++ [true, true] := by
        conv_lhs => rw [hsplit, hlast]; simp
      exact not_append_true_true_factor (heq ▸ hfac)⟩
  obtain ⟨_, rfl, hxpre⟩ := fibonacciSubst_eq_append_false hsub
  obtain ⟨x_pp, rfl, _⟩ := fibonacciSubst_eq_append_false (hxpre.trans hv₀_eq)
  exact not_append_true_true_factor (x := x_pp) (hx.of_infix ⟨[], [], by simp [append_assoc]⟩)

private lemma infSlice_four_split {w : ℕ → Bool} {i L : ℕ} {v₁ v₂ v₃ v₄ : List Bool}
    (hv1 : v₁.length = L) (hv2 : v₂.length = L) (hv3 : v₃.length = L)
    (hi : infSlice w i (4 * L) = v₁ ++ v₂ ++ v₃ ++ v₄) :
    infSlice w i L = v₁ ∧ infSlice w (i + L) L = v₂ ∧
      infSlice w (i + 2 * L) L = v₃ ∧ infSlice w (i + 3 * L) v₄.length = v₄ := by
  have hlen4 : v₄.length = L := by
    have := congrArg List.length hi; simp only [length_infSlice, length_append] at this; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg (List.take L) hi
    rwa [infSlice_take, Nat.min_eq_left (by omega), append_assoc, append_assoc, take_left' hv1] at h
  · have h := congrArg (fun l ↦ (l.drop L).take L) hi
    rwa [infSlice_drop, infSlice_take, Nat.min_eq_left (by omega), append_assoc, append_assoc,
      drop_left' hv1, take_left' hv2] at h
  · have h := congrArg (fun l ↦ (l.drop (2 * L)).take L) hi
    have h12 : (v₁ ++ v₂).length = 2 * L := by simp [hv1, hv2]; omega
    rwa [infSlice_drop, infSlice_take, Nat.min_eq_left (by omega),
      show v₁ ++ v₂ ++ v₃ ++ v₄ = (v₁ ++ v₂) ++ (v₃ ++ v₄) by simp [append_assoc],
      drop_left' h12, take_left' hv3] at h
  · have h := congrArg (List.drop (3 * L)) hi
    have h123 : (v₁ ++ v₂ ++ v₃).length = 3 * L := by simp [hv1, hv2, hv3]; omega
    rwa [infSlice_drop, show 4 * L - 3 * L = v₄.length by omega, drop_left' h123] at h

private lemma fibonacciWord_no_quasi_fourth_power_head_false {v w : List Bool}
    (hv2 : 2 ≤ v.length) (hlen : v.length = w.length) (hdrop : v.dropLast = w.dropLast)
    (hv0 : v[0]'(by omega) = false) (hfac : IsFactorOfInf (v ++ v ++ v ++ w) fibonacciWord) :
    ∃ u u' : List Bool, u ≠ [] ∧ u.length < v.length ∧ u.length = u'.length ∧
      u.dropLast = u'.dropLast ∧ IsFactorOfInf (u ++ u ++ u ++ u') fibonacciWord := by
  rcases hfac with ⟨i, hi⟩; let L : ℕ := v.length
  have hlen4 : (v ++ v ++ v ++ w).length = 4 * L := by simp only [length_append]; omega
  rw [hlen4] at hi; have hv_ne : v ≠ [] := ne_nil_of_length_pos (by omega)
  have hw_ne : w ≠ [] := ne_nil_of_length_pos (by omega)
  have hw0 : w[0]'(by omega) = false := by
    have h0_lt : 0 < v.dropLast.length := by simp only [length_dropLast]; omega
    rw [← getElem_zero_dropLast (by omega : 2 ≤ w.length),
      getElem_eq_of_list_eq hdrop.symm (hdrop ▸ h0_lt) h0_lt, getElem_zero_dropLast hv2]; exact hv0
  obtain ⟨hv1, hv2_sl, hv3, hw4⟩ := infSlice_four_split rfl rfl rfl hi; rw [← hlen] at hw4
  let r : ℕ := if fibonacciWord (i + 4 * L) = true then 1 else 0
  have hb4 : fibonacciWord (i + 4 * L + r) = false := by
    by_cases h4 : fibonacciWord (i + 4 * L) = true
    · simp only [r, h4, ↓reduceIte]; exact (fibonacciWord_pred_succ_of_true (by omega) h4).2
    · simp only [r, ite_eq_right h4, add_zero]; exact Bool.eq_false_iff.mpr h4
  let M : ℕ := i + 4 * L + 2; let S : List Bool := infPrefix fibonacciWord M
  let K : ℕ := M + S.count false
  have hfix : fibonacciSubst S = infSlice fibonacciWord 0 K := by
    rw [infSlice_zero_left]; exact fibonacciSubst_infPrefix_eq M
  have hr_le1 : r ≤ 1 := by dsimp [r]; split_ifs <;> omega
  have hK_ge : i + 4 * L + r ≤ K := by dsimp [K, M]; omega
  obtain ⟨pre, rest₀, hS0, _, hrest₀⟩ := fibonacciSubst_split_infSlice i hfix (by omega)
    (Or.inr (by simpa using (infSlice_getElem_eq hv1 (k := 0) (by omega)).trans hv0))
  rw [zero_add] at hrest₀
  obtain ⟨u₀, rest₁, hR0, hu₀, hrest₁⟩ := fibonacciSubst_split_infSlice L hrest₀ (by omega)
    (Or.inr ((infSlice_getElem_eq hv2_sl (k := 0) (by omega)).trans hv0))
  obtain ⟨u₁, rest₂, hR1, hu₁, hrest₂⟩ := fibonacciSubst_split_infSlice L hrest₁ (by omega)
    (Or.inr (by rw [show i + L + L = i + 2 * L by omega]
                exact (infSlice_getElem_eq hv3 (k := 0) (by omega)).trans hv0))
  obtain ⟨u₂, rest₃, hR2, hu₂, hrest₃⟩ := fibonacciSubst_split_infSlice L hrest₂ (by omega)
    (Or.inr (by rw [show i + L + L + L = i + 3 * L by omega]
                exact (infSlice_getElem_eq hw4 (k := 0) (by omega)).trans hw0))
  obtain ⟨u₃, post, hR3, hu₃, _⟩ := fibonacciSubst_split_infSlice (L + r) hrest₃ (by omega)
    (Or.inr (by rw [show i + L + L + L + (L + r) = i + 4 * L + r by omega]; exact hb4))
  rw [hv1] at hu₀; rw [hv2_sl] at hu₁; rw [show i + L + L = i + 2 * L by omega, hv3] at hu₂
  have hu₁_eq : u₁ = u₀ := fibonacciSubst_injective (hu₁.trans hu₀.symm)
  have hu₂_eq : u₂ = u₀ := fibonacciSubst_injective (hu₂.trans hu₀.symm)
  have hu_ne : u₀ ≠ [] := by
    rintro rfl; rw [fibonacciSubst_nil] at hu₀
    have hlu := congrArg List.length hu₀; simp at hlu; omega
  have hu_cf := count_false_pos_of_infix_infPrefix ⟨pre, rest₁, by
    have h := hS0; rw [hR0] at h; simpa [append_assoc] using h.symm⟩ (by rw [hu₀]; exact hv2)
  have hu_lt : u₀.length < v.length := by
    have := congrArg List.length hu₀; rw [length_fibonacciSubst] at this; omega
  have hu3_inf : IsFactorOfInf (u₀ ++ u₀ ++ u₀ ++ u₃) fibonacciWord :=
    (isFactorOfInf_infPrefix fibonacciWord M).of_infix ⟨pre, post, by
      have h := hS0; rw [hR0, hR1, hR2, hR3, hu₁_eq, hu₂_eq] at h
      simpa [append_assoc] using h.symm⟩
  let v₀ : List Bool := v.dropLast
  have hv₀_ne : v₀ ≠ [] := ne_nil_of_length_pos (by simp only [v₀, length_dropLast]; omega)
  have hv_split : v = v₀ ++ [v.getLast hv_ne] := (dropLast_append_getLast hv_ne).symm
  have hw_split : w = v₀ ++ [w.getLast hw_ne] := by
    dsimp [v₀]; rw [hdrop]; exact (dropLast_append_getLast hw_ne).symm
  by_cases h4 : fibonacciWord (i + 4 * L) = true
  · have hr1 : r = 1 := by simp [r, h4]
    have hu₃_w : fibonacciSubst u₃ = w ++ [true] := by
      rw [hu₃, hr1, show i + L + L + L = i + 3 * L by omega, infSlice_add, hw4,
        show i + 3 * L + L = i + 4 * L by omega, infSlice_one, h4]
    cases hb : w.getLast hw_ne
    · obtain ⟨u3_pre, z, rfl, hz, hu3pre⟩ :=
        fibonacciSubst_eq_append_true (hu₃_w.trans (by rw [hw_split, hb, append_assoc]))
      rw [(append_cancel_right hz).symm] at hu3pre
      cases ha : v.getLast hv_ne
      · obtain ⟨u_pre, rfl, hupre⟩ :=
          fibonacciSubst_eq_append_false (hu₀.trans (by rw [hv_split, ha]))
        rw [fibonacciSubst_injective (hu3pre.trans hupre.symm)] at hu3_inf
        exact ⟨u_pre ++ [true], u_pre ++ [false], by simp, by simpa using hu_lt,
          by simp, by simp, hu3_inf⟩
      · obtain ⟨u_pre, _, rfl, hv₀_eq, hupre⟩ :=
          fibonacciSubst_eq_append_true (hu₀.trans (by rw [hv_split, ha]))
        obtain ⟨u3_pp, rfl, hu3pp⟩ := fibonacciSubst_eq_append_false (hu3pre.trans hv₀_eq)
        rw [fibonacciSubst_injective (hu3pp.trans hupre.symm)] at hu3_inf
        exact ⟨u_pre ++ [false], u_pre ++ [true], by simp, hu_lt, by simp, by simp,
          hu3_inf.of_infix ⟨[], [false], by simp [append_assoc]⟩⟩
    · exfalso; exact not_append_true_true_factor ⟨i + 3 * L, by
        have hlen_w : (v₀ ++ [true, true]).length = L + 1 := by
          have := congrArg List.length hw_split; simp at this ⊢; omega
        rw [hlen_w, infSlice_add, hw4, show i + 3 * L + L = i + 4 * L by omega,
          infSlice_one, h4, hw_split, hb, append_assoc]; rfl⟩
  · have hu₃_w : fibonacciSubst u₃ = w := by
      rw [hu₃, show r = 0 by simp [r, h4], add_zero, show i + L + L + L = i + 3 * L by omega, hw4]
    cases hb : w.getLast hw_ne <;> cases ha : v.getLast hv_ne
    · rw [fibonacciSubst_injective (hu₃_w.trans (by rw [hw_split, hb, ← ha, ← hv_split, ← hu₀]))]
        at hu3_inf; exact ⟨u₀, u₀, hu_ne, hu_lt, rfl, rfl, hu3_inf⟩
    · exfalso; exact not_double_false_subst_of_append_true hv₀_ne
        (hu₃_w.trans (by rw [hw_split, hb]))
        ⟨i, by rw [show (v₀ ++ [true]).length = L by
          have := congrArg List.length hv_split; simp at this ⊢; omega, hv1, hv_split, ha]⟩
        (hu3_inf.of_infix ⟨u₀ ++ u₀ ++ u₀, [], by simp [append_assoc]⟩)
    · exfalso; exact not_double_false_subst_of_append_true hv₀_ne
        (hu₀.trans (by rw [hv_split, ha]))
        ⟨i + 3 * L, by rw [show (v₀ ++ [true]).length = L by
          have := congrArg List.length hw_split; simp at this ⊢; omega, hw4, hw_split, hb]⟩
        (hu3_inf.of_infix ⟨[], u₀ ++ u₀ ++ u₃, by simp [append_assoc]⟩)
    · rw [fibonacciSubst_injective (hu₃_w.trans (by rw [hw_split, hb, ← ha, ← hv_split, ← hu₀]))]
        at hu3_inf; exact ⟨u₀, u₀, hu_ne, hu_lt, rfl, rfl, hu3_inf⟩

/-- The infinite Fibonacci word contains no quasi-fourth-power `v ++ v ++ v ++ w` where
`v ≠ []`, `v.length = w.length`, and `v.dropLast = w.dropLast`. -/
theorem fibonacciWord_no_quasi_fourth_power :
    ∀ (v w : List Bool), v ≠ [] → v.length = w.length → v.dropLast = w.dropLast →
      ¬ IsFactorOfInf (v ++ v ++ v ++ w) fibonacciWord := by
  intro v w hv_ne hlen hdrop
  suffices h : ∀ n (v w : List Bool), v.length ≤ n → v ≠ [] → v.length = w.length →
      v.dropLast = w.dropLast → ¬ IsFactorOfInf (v ++ v ++ v ++ w) fibonacciWord from
    h v.length v w le_rfl hv_ne hlen hdrop
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v w hvn hv_ne hlen hdrop hfac
    rcases (by have := length_pos_of_ne_nil hv_ne; omega : v.length = 1 ∨ 2 ≤ v.length) with
      hv1 | hv2
    · obtain ⟨a, rfl⟩ := length_eq_one_iff.mp hv1; obtain ⟨b, rfl⟩ := length_eq_one_iff.mp hlen.symm
      cases a
      · exact not_isFactorOfInf_000_fibonacciWord (hfac.of_infix ⟨[], [b], rfl⟩)
      · exact not_isFactorOfInf_11_fibonacciWord (hfac.of_infix ⟨[], [true, b], rfl⟩)
    · by_cases hv0 : v[0]'(by omega) = false
      · obtain ⟨u, u', hu_ne, hu_lt, hu_len, hu_drop, hu_fac⟩ :=
          fibonacciWord_no_quasi_fourth_power_head_false hv2 hlen hdrop hv0 hfac
        exact ih u.length (by omega) u u' le_rfl hu_ne hu_len hu_drop hu_fac
      · have hv0_true : v[0]'(by omega) = true := Bool.eq_true_of_not_eq_false hv0
        rcases hfac with ⟨i, hi⟩; let L : ℕ := v.length
        have hlen4 : (v ++ v ++ v ++ w).length = 4 * L := by simp only [length_append]; omega
        rw [hlen4] at hi; obtain ⟨hv1, hv2_sl, hv3, hw4⟩ := infSlice_four_split rfl rfl rfl hi
        have hi0 : fibonacciWord i = true :=
          (infSlice_getElem_eq hv1 (k := 0) (by omega)).trans hv0_true
        have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero fun h0 ↦ by
          subst h0; exact Bool.false_ne_true (fibonacciWord_zero.symm.trans hi0)
        have hpred : fibonacciWord (i - 1) = false := (fibonacciWord_pred_succ_of_true hi_pos hi0).1
        have hiL : fibonacciWord (i + L) = true :=
          (infSlice_getElem_eq hv2_sl (k := 0) (by omega)).trans hv0_true
        have hv_last : v.getLast hv_ne = false := by
          have hget := infSlice_getElem_eq hv1 (k := L - 1) (by omega)
          rw [show i + (L - 1) = i + L - 1 by omega,
            (fibonacciWord_pred_succ_of_true (by omega) hiL).1] at hget
          exact (getLast_eq_getElem hv_ne).trans hget.symm
        have hv_eq : v = v.dropLast ++ [false] :=
          (dropLast_append_getLast hv_ne).symm.trans (by rw [hv_last])
        let v' : List Bool := false :: v.dropLast
        have hv'_len : v'.length = L := by simp only [v', length_cons, length_dropLast]; omega
        have hshift : infSlice fibonacciWord (i - 1) (4 * L) = v' ++ v' ++ v' ++ v' := by
          have hw_dl : infSlice fibonacciWord (i + 3 * L) (L - 1) = v.dropLast := by
            have h1 := congrArg (List.take (L - 1)) hw4
            have hdl : w.take (L - 1) = v.dropLast := by
              rw [show L - 1 = w.length - 1 by dsimp [L]; rw [hlen], ← dropLast_eq_take, ← hdrop]
            rwa [infSlice_take, Nat.min_eq_left (by omega), hdl] at h1
          rw [show 4 * L = 1 + L + L + L + (L - 1) by omega, infSlice_add, infSlice_add,
            infSlice_add, infSlice_add, infSlice_one, hpred, show i - 1 + 1 = i by omega,
            show i - 1 + (1 + L) = i + L by omega, show i - 1 + (1 + L + L) = i + 2 * L by omega,
            show i - 1 + (1 + L + L + L) = i + 3 * L by omega, hv1, hv2_sl, hv3, hw_dl]
          conv_lhs => arg 1; arg 1; arg 1; arg 2; rw [hv_eq]
          conv_lhs => arg 1; arg 1; arg 2; rw [hv_eq]
          conv_lhs => arg 1; arg 2; rw [hv_eq]
          simp [v', append_assoc]
        obtain ⟨u, u', hu_ne, hu_lt, hu_len, hu_drop, hu_fac⟩ :=
          fibonacciWord_no_quasi_fourth_power_head_false (by rw [hv'_len]; exact hv2)
            rfl rfl rfl ⟨i - 1, by rw [show (v' ++ v' ++ v' ++ v').length = 4 * L by
              simp [hv'_len]; omega]; exact hshift⟩
        exact ih u.length (by rw [hv'_len] at hu_lt; omega) u u' le_rfl hu_ne hu_len hu_drop hu_fac

/-- The infinite Fibonacci word is fourth-power-free: `v ++ v ++ v ++ v` is never a factor of
`fibonacciWord` for any nonempty `v : List Bool`. -/
theorem fibonacciWord_no_fourth_power {v : List Bool} (hv : v ≠ []) :
    ¬ IsFactorOfInf (v ++ v ++ v ++ v) fibonacciWord :=
  fibonacciWord_no_quasi_fourth_power v v hv rfl rfl

/-- Consecutive occurrences of any nonempty factor `u` in `fibonacciWord` at `i < j` satisfy
`u.length < 3 * (j - i)` (in particular `u.length / 3 < j - i`). -/
theorem fibonacciWord_occurrence_gap_gt {u : List Bool} (_hu : u ≠ []) {i j : ℕ}
    (hij : i < j) (hi : infSlice fibonacciWord i u.length = u)
    (hj : infSlice fibonacciWord j u.length = u) :
    u.length < 3 * (j - i) := by
  by_contra hle; push Not at hle; let d : ℕ := j - i; have hd : 1 ≤ d := by omega
  let v : List Bool := infSlice fibonacciWord i d
  have hv_ne : v ≠ [] := ne_nil_of_length_pos (by simp [v]; omega)
  have hstep : ∀ m ≤ 2, ∀ r < d,
      fibonacciWord (i + (m + 1) * d + r) = fibonacciWord (i + m * d + r) := fun m hm r hr ↦ by
    have hk : m * d + r < u.length := by nlinarith
    have hmatch := (infSlice_getElem_eq hi hk).trans (infSlice_getElem_eq hj hk).symm
    rw [show i + (m + 1) * d + r = j + (m * d + r) by
      dsimp [d]; rw [show i + (m + 1) * (j - i) + r = (i + (j - i)) + m * (j - i) + r by ring,
        Nat.add_sub_of_le hij.le]; ring, ← hmatch, add_assoc]
  have hslice_eq : ∀ m ≤ 3, infSlice fibonacciWord (i + m * d) d = v := fun m hm ↦ by
    induction m with
    | zero => simp [v]
    | succ m ih =>
      rw [← ih (by omega)]; refine ext_getElem (by simp) fun r hr _ ↦ ?_
      rw [getElem_infSlice, getElem_infSlice]
      exact hstep m (by omega) r (by simpa [length_infSlice] using hr)
  have h4 : infSlice fibonacciWord i (v ++ v ++ v ++ v).length = v ++ v ++ v ++ v := by
    have s0 : infSlice fibonacciWord i d = v := by simpa using hslice_eq 0 (by omega)
    have s1 : infSlice fibonacciWord (i + d) d = v := by simpa using hslice_eq 1 (by omega)
    have s2 : infSlice fibonacciWord (i + (d + d)) d = v := by
      simpa [show 2 * d = d + d by omega] using hslice_eq 2 (by omega)
    have s3 : infSlice fibonacciWord (i + (d + d + d)) d = v := by
      simpa [show 3 * d = d + d + d by omega] using hslice_eq 3 (by omega)
    rw [show (v ++ v ++ v ++ v).length = d + d + d + d by simp [v]; omega,
      infSlice_add, infSlice_add, infSlice_add, s0, s1, s2, s3]
  exact fibonacciWord_no_fourth_power hv_ne ⟨i, h4⟩

private lemma card_mul_le_of_gap_gt_aux :
    ∀ n (S : Finset ℕ) (D : ℕ) (hSne : S.Nonempty),
      S.card = n → (∀ a ∈ S, ∀ b ∈ S, a < b → D < 3 * (b - a)) →
      (n - 1) * D ≤ 3 * (S.max' hSne - S.min' hSne)
  | 0, S, _, hSne, hcard, _ => by exfalso; exact (Finset.card_ne_zero_of_mem hSne.choose_spec) hcard
  | 1, _, _, _, _, _ => by simp
  | k + 2, S, D, hSne, hcard, hgap => by
    let m := S.max' hSne; let S' := S.erase m; have hm_mem := Finset.max'_mem S hSne
    have hS'_card : S'.card = k + 1 := by rw [Finset.card_erase_of_mem hm_mem, hcard]; omega
    have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega); let m' := S'.max' hS'ne
    have hm'_mem := Finset.mem_of_mem_erase (Finset.max'_mem S' hS'ne)
    have hm'_ne := Finset.ne_of_mem_erase (Finset.max'_mem S' hS'ne)
    have hm'_le := Finset.le_max' S m' hm'_mem; have hstep := hgap m' hm'_mem m hm_mem (by omega)
    have hih := card_mul_le_of_gap_gt_aux (k + 1) S' D hS'ne hS'_card
      (fun a ha b hb hab ↦ hgap a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab)
    have hmin_le := Finset.min'_le S _ (Finset.mem_of_mem_erase (Finset.min'_mem S' hS'ne))
    have hmin_le_m' := Finset.min'_le S' m' (Finset.max'_mem S' hS'ne)
    rw [show k + 2 - 1 = (k + 1 - 1) + 1 by omega, Nat.add_one_mul]; omega

/-- For any factor `u : List Bool` with `3 ≤ u.length`, the empirical frequency of `u` in
`fibonacciWord` up to `N` is bounded above by `3 / u.length + 1 / N`. -/
theorem wordOccCountSeq_fibonacciWord_le_div {u : List Bool} (hu : 3 ≤ u.length) (N : ℕ) :
    (SymbolicDynamics.FullShift.wordOccCountSeq u fibonacciWord N : ℝ) / (N : ℝ) ≤
      3 / (u.length : ℝ) + 1 / (N : ℝ) := by
  have hu_ne : u ≠ [] := ne_nil_of_length_pos (by omega)
  let S : Finset ℕ := (Finset.range N).filter fun j ↦ infSlice fibonacciWord j u.length = u
  rw [wordOccCountSeq_eq_card_filter_infSlice]
  change (S.card : ℝ) / (N : ℝ) ≤ 3 / (u.length : ℝ) + 1 / (N : ℝ)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [show S = ∅ by simp [S]]; simp only [Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  · rcases S.eq_empty_or_nonempty with hS_emp | hSne
    · rw [hS_emp]; simp only [Finset.card_empty, Nat.cast_zero, zero_div]; positivity
    · have hbound := card_mul_le_of_gap_gt_aux S.card S u.length hSne rfl fun a ha b hb hab ↦
        fibonacciWord_occurrence_gap_gt hu_ne hab
          (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      have hmax_lt : S.max' hSne < N :=
        Finset.mem_range.mp (Finset.filter_subset _ _ (Finset.max'_mem S hSne))
      have h1 : (S.card - 1) * u.length ≤ 3 * N := hbound.trans (Nat.mul_le_mul_left 3 (by omega))
      have hnat : S.card * u.length ≤ 3 * N + u.length := by
        have h2 := Nat.add_le_add_right h1 u.length
        rwa [← Nat.add_one_mul, Nat.sub_add_cancel (Finset.card_pos.mpr hSne)] at h2
      have hreal : (S.card : ℝ) * (u.length : ℝ) ≤ 3 * (N : ℝ) + (u.length : ℝ) := by
        exact_mod_cast hnat
      have hu_pos : (0 : ℝ) < (u.length : ℝ) := Nat.cast_pos.mpr (by omega)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [div_add_div _ _ hu_pos.ne' hN_pos.ne', div_le_div_iff₀ hN_pos (mul_pos hu_pos hN_pos)]
      nlinarith

/-- Any sequence of words `u k` with `(u k).length → ∞` whose empirical frequencies in
`fibonacciWord` converge to `d k` satisfies `d k → 0`. -/
theorem tendsto_fibonacciWord_factor_density_upper_zero (u : ℕ → List Bool) (d : ℕ → ℝ)
    (hlen : Filter.Tendsto (fun k ↦ (u k).length) Filter.atTop Filter.atTop)
    (hd : ∀ k : ℕ, Filter.Tendsto (fun N : ℕ ↦
        (SymbolicDynamics.FullShift.wordOccCountSeq (u k) fibonacciWord N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (d k))) : Filter.Tendsto d Filter.atTop (nhds 0) := by
  have hle : ∀ᶠ k : ℕ in Filter.atTop, d k ≤ 3 / ((u k).length : ℝ) := by
    filter_upwards [hlen.eventually (Filter.eventually_ge_atTop 3)] with k hk
    have hu : Filter.Tendsto (fun N : ℕ ↦ 3 / ((u k).length : ℝ) + 1 / (N : ℝ))
        Filter.atTop (nhds (3 / ((u k).length : ℝ) + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at hu
    exact le_of_tendsto_of_tendsto (hd k) hu
      (Filter.Eventually.of_forall fun N ↦ wordOccCountSeq_fibonacciWord_le_div hk N)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hlen))
    (Filter.Eventually.of_forall fun k ↦
      ge_of_tendsto (hd k) (Filter.Eventually.of_forall fun _ ↦ by positivity)) hle

end FourthPowerFree

section ExactDensities

/-- Asymptotic density of `true` (`1`) in `fibonacciWord` equals `1 - 1 / Real.goldenRatio`. -/
theorem tendsto_wordOccCountSeq_fibonacciWord_true :
    Filter.Tendsto (fun N : ℕ ↦
      (SymbolicDynamics.FullShift.wordOccCountSeq [true] fibonacciWord N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 - 1 / Real.goldenRatio)) := by
  have hEq : ∀ N : ℕ, SymbolicDynamics.FullShift.wordOccCountSeq [true] fibonacciWord N =
      ((Finset.range N).filter (fun i ↦ fibonacciWord i = true)).card := fun N ↦ by
    rw [wordOccCountSeq_eq_card_filter_infSlice]
    congr 1; exact Finset.filter_congr fun j _ ↦ by simp [infSlice_one]
  simpa only [hEq] using tendsto_fibonacciWord_density

/-- Complementary single-letter count identity in `fibonacciWord`. -/
theorem wordOccCountSeq_false_add_true_fibonacciWord (N : ℕ) :
    SymbolicDynamics.FullShift.wordOccCountSeq [false] fibonacciWord N +
      SymbolicDynamics.FullShift.wordOccCountSeq [true] fibonacciWord N = N := by
  rw [wordOccCountSeq_eq_card_filter_infSlice, wordOccCountSeq_eq_card_filter_infSlice]
  simp_rw [show ∀ j, (infSlice fibonacciWord j [false].length = [false]) ↔
      fibonacciWord j = false from fun j ↦ by simp [infSlice_one],
    show ∀ j, (infSlice fibonacciWord j [true].length = [true]) ↔
      fibonacciWord j = true from fun j ↦ by simp [infSlice_one],
    show ∀ j, fibonacciWord j = true ↔ ¬ (fibonacciWord j = false) from
      fun j ↦ by cases fibonacciWord j <;> simp]
  rw [Finset.card_filter_add_card_filter_not, Finset.card_range]

/-- Asymptotic density of `false` (`0`) in `fibonacciWord` equals `1 / Real.goldenRatio`. -/
theorem tendsto_wordOccCountSeq_fibonacciWord_false :
    Filter.Tendsto (fun N : ℕ ↦
      (SymbolicDynamics.FullShift.wordOccCountSeq [false] fibonacciWord N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / Real.goldenRatio)) := by
  have hlim := tendsto_const_nhds (x := (1 : ℝ)) |>.sub tendsto_wordOccCountSeq_fibonacciWord_true
  rw [show (1 : ℝ) - (1 - 1 / Real.goldenRatio) = 1 / Real.goldenRatio by ring] at hlim
  refine hlim.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (SymbolicDynamics.FullShift.wordOccCountSeq [false] fibonacciWord N : ℝ) +
      (SymbolicDynamics.FullShift.wordOccCountSeq [true] fibonacciWord N : ℝ) = (N : ℝ) := by
    exact_mod_cast wordOccCountSeq_false_add_true_fibonacciWord N
  field_simp [hN_ne]; linarith

private lemma tendsto_div_of_eq_shift_one (f g : ℕ → ℕ) (L : ℝ) (hfg : ∀ N : ℕ, f N = g (N + 1))
    (hg : Filter.Tendsto (fun N : ℕ ↦ (g N : ℝ) / (N : ℝ)) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun N : ℕ ↦ (f N : ℝ) / (N : ℝ)) Filter.atTop (nhds L) := by
  have hratio : Filter.Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (N : ℝ)) Filter.atTop (nhds 1) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h1; refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hN_ne]
  have hmul := ((Filter.tendsto_add_atTop_iff_nat 1).mpr hg).mul hratio; rw [mul_one] at hmul
  refine hmul.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [hfg N, div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Exact occurrence correspondence between `[false, true, false]` (`010`) and `[true]` (`1`) in
`fibonacciWord`. -/
theorem wordOccCountSeq_010_fibonacciWord (N : ℕ) :
    SymbolicDynamics.FullShift.wordOccCountSeq [false, true, false] fibonacciWord N =
      SymbolicDynamics.FullShift.wordOccCountSeq [true] fibonacciWord (N + 1) := by
  rw [wordOccCountSeq_eq_card_filter_infSlice, wordOccCountSeq_eq_card_filter_infSlice]
  refine Finset.card_bij (fun j _ ↦ j + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_
  · intro j hj; obtain ⟨hjN, hjs⟩ := Finset.mem_filter.mp hj; rw [Finset.mem_range] at hjN
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by simpa [infSlice_one] using infSlice_getElem_eq hjs (k := 1) (by decide)⟩
  · intro k hk; obtain ⟨hkN, hks⟩ := Finset.mem_filter.mp hk; rw [Finset.mem_range] at hkN
    have hkt : fibonacciWord k = true := by simpa [infSlice_one] using hks
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; exact Bool.false_ne_true (fibonacciWord_zero.symm.trans hkt)
    obtain ⟨hprev, hnext⟩ := fibonacciWord_pred_succ_of_true hk_pos hkt
    refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    rw [show ([false, true, false] : List Bool).length = 1 + 1 + 1 from rfl,
      infSlice_add, infSlice_add, infSlice_one, infSlice_one, infSlice_one,
      hprev, show k - 1 + 1 = k by omega, hkt, show k - 1 + (1 + 1) = k + 1 by omega, hnext]; rfl

private lemma one_sub_inv_goldenRatio_eq_inv_sq :
    1 - 1 / Real.goldenRatio = 1 / Real.goldenRatio ^ 2 := by
  have hne := Real.goldenRatio_ne_zero; have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  field_simp [hne]; nlinarith [h5]

/-- Asymptotic density of `[false, true, false]` (`010`) in `fibonacciWord` equals
`1 / Real.goldenRatio ^ 2`. -/
theorem tendsto_wordOccCountSeq_fibonacciWord_010 :
    Filter.Tendsto (fun N : ℕ ↦ (SymbolicDynamics.FullShift.wordOccCountSeq [false, true, false]
        fibonacciWord N : ℝ) / (N : ℝ)) Filter.atTop (nhds (1 / Real.goldenRatio ^ 2)) := by
  rw [← one_sub_inv_goldenRatio_eq_inv_sq]
  exact tendsto_div_of_eq_shift_one _ _ _ wordOccCountSeq_010_fibonacciWord
    tendsto_wordOccCountSeq_fibonacciWord_true

/-- Exact count of `[false, false]` (`00`) in `fibonacciSubst ω` for any `ω` with no adjacent
`true` letters. -/
theorem wordOccCountList_00_fibonacciSubst :
    ∀ (ω : List Bool),
      (∀ j (hj : j + 1 < ω.length), ¬ (ω[j]'(by omega) = true ∧ ω[j + 1]'hj = true)) →
      SymbolicDynamics.FullShift.wordOccCountList [false, false] (fibonacciSubst ω) =
        ω.dropLast.count true
  | [], _ => by rw [fibonacciSubst_nil, ← listOccCount_eq_wordOccCountList]; rfl
  | [false], _ => by rw [← listOccCount_eq_wordOccCountList]; decide
  | [true], _ => by rw [← listOccCount_eq_wordOccCountList]; decide
  | false :: a :: ω', hno => by
    rw [← listOccCount_eq_wordOccCountList]
    have hih := wordOccCountList_00_fibonacciSubst (a :: ω') fun j hj ⟨ha, hb⟩ ↦
      hno (j + 1) (by simpa [length_cons] using Nat.add_lt_add_right hj 1) ⟨ha, hb⟩
    rw [← listOccCount_eq_wordOccCountList] at hih
    rw [show fibonacciSubst (false :: a :: ω') = false :: true :: fibonacciSubst (a :: ω') from rfl,
      listOccCount_cons_of_ne_nil (by decide), listOccCount_cons_of_ne_nil (by decide),
      ite_eq_right (by simp [isPrefixOf]), ite_eq_right (by simp [isPrefixOf]),
      zero_add, zero_add, hih, dropLast_cons_cons, count_cons_of_ne (by decide)]
  | true :: true :: _, hno => by exfalso; exact hno 0 (by simp) ⟨rfl, rfl⟩
  | true :: false :: ω', hno => by
    rw [← listOccCount_eq_wordOccCountList]
    have hih := wordOccCountList_00_fibonacciSubst ω' fun j hj ⟨ha, hb⟩ ↦
      hno (j + 2) (by simp only [length_cons]; omega) ⟨ha, hb⟩
    rw [← listOccCount_eq_wordOccCountList] at hih
    rw [show fibonacciSubst (true :: false :: ω') =
        false :: false :: true :: fibonacciSubst ω' from rfl,
      listOccCount_cons_of_ne_nil (by decide), listOccCount_cons_of_ne_nil (by decide),
      listOccCount_cons_of_ne_nil (by decide), ite_eq_left (by simp [isPrefixOf]),
      ite_eq_right (by simp [isPrefixOf]), ite_eq_right (by simp [isPrefixOf]),
      zero_add, zero_add, hih]
    cases ω' with
    | nil => decide
    | cons _ _ =>
      rw [dropLast_cons_cons, dropLast_cons_cons, count_cons_self, count_cons_of_ne (by decide)]
      omega
termination_by ω => ω.length

private lemma wordOccCountSeq_bool_eq_count_infPrefix (b : Bool) (m : ℕ) :
    SymbolicDynamics.FullShift.wordOccCountSeq [b] fibonacciWord m =
      (infPrefix fibonacciWord m).count b := by
  rw [wordOccCountSeq_eq_card_filter_infSlice]
  simp_rw [show ∀ j, (infSlice fibonacciWord j [b].length = [b]) ↔ fibonacciWord j = b from
    fun j ↦ by simp [infSlice_one]]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [infPrefix_succ, count_append, Finset.range_add_one, Finset.filter_insert]
    by_cases hm : fibonacciWord m = b
    · rw [ite_eq_left hm, Finset.card_insert_of_notMem (by simp), ih]; simp [hm]
    · rw [ite_eq_right hm, ih]; simp [hm]

private noncomputable def fibSubstLen (m : ℕ) : ℕ :=
  m + SymbolicDynamics.FullShift.wordOccCountSeq [false] fibonacciWord m

private lemma exists_subst_interval (N : ℕ) :
    ∃ m : ℕ, fibSubstLen m ≤ N ∧ N < fibSubstLen (m + 1) := by
  have hK0 : fibSubstLen 0 = 0 := by simp [fibSubstLen]
  have hK_lt : ∀ m, fibSubstLen m < fibSubstLen (m + 1) := fun m ↦ by
    dsimp [fibSubstLen]; rw [SymbolicDynamics.FullShift.wordOccCountSeq_succ]; omega
  induction N with
  | zero => exact ⟨0, by omega, by rw [← hK0]; exact hK_lt 0⟩
  | succ N ih =>
    obtain ⟨m, hm1, hm2⟩ := ih
    by_cases hlt : N + 1 < fibSubstLen (m + 1)
    · exact ⟨m, by omega, hlt⟩
    · exact ⟨m + 1, by omega, by
        rw [show N + 1 = fibSubstLen (m + 1) by omega]; exact hK_lt (m + 1)⟩

private lemma tendsto_wordOccCountSeq_div_of_subst {u u' : List Bool} {C L : ℝ}
    (hdiff : ∀ M : ℕ, 1 ≤ M →
      |(SymbolicDynamics.FullShift.wordOccCountList u
          (infPrefix fibonacciWord (M + (infPrefix fibonacciWord M).count false)) : ℝ) -
        (SymbolicDynamics.FullShift.wordOccCountList u' (infPrefix fibonacciWord M) : ℝ)| ≤ C)
    (hlim : Filter.Tendsto
      (fun M : ℕ ↦ (SymbolicDynamics.FullShift.wordOccCountSeq u' fibonacciWord M : ℝ) / (M : ℝ))
      Filter.atTop (nhds L)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (SymbolicDynamics.FullShift.wordOccCountSeq u fibonacciWord N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (L / Real.goldenRatio)) := by
  classical
  let M : ℕ → ℕ := fun N ↦ Classical.choose (exists_subst_interval N)
  have hM_spec : ∀ N, fibSubstLen (M N) ≤ N ∧ N < fibSubstLen (M N + 1) :=
    fun N ↦ Classical.choose_spec (exists_subst_interval N)
  have hK_step : ∀ m, fibSubstLen (m + 1) ≤ fibSubstLen m + 2 := fun m ↦ by
    dsimp [fibSubstLen]; rw [SymbolicDynamics.FullShift.wordOccCountSeq_succ]; split_ifs <;> omega
  have hM_tendsto : Filter.Tendsto M Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b + 1, fun N hN ↦ by
      have h1 := (hM_spec N).2; have h2 := hK_step (M N)
      have h3 : fibSubstLen (M N) ≤ 2 * M N := by
        dsimp [fibSubstLen]
        have := SymbolicDynamics.FullShift.wordOccCountSeq_le [false] fibonacciWord (M N); omega
      omega⟩
  have hEv : ∀ᶠ N in Filter.atTop, 1 ≤ M N := hM_tendsto.eventually (Filter.eventually_ge_atTop 1)
  have hKM_div : Filter.Tendsto (fun N : ℕ ↦ (fibSubstLen (M N) : ℝ) / (M N : ℝ))
      Filter.atTop (nhds Real.goldenRatio) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.add tendsto_wordOccCountSeq_fibonacciWord_false
    have hgold : (1 : ℝ) + 1 / Real.goldenRatio = Real.goldenRatio := by
      have hne := Real.goldenRatio_ne_zero; have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      field_simp [hne]; nlinarith [h5]
    rw [hgold] at h1; refine (h1.comp hM_tendsto).congr' ?_; filter_upwards [hEv] with N hMN
    have hMN_ne : (M N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_apply, fibSubstLen]; push_cast; field_simp [hMN_ne]
  have hNM_div : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / (M N : ℝ))
      Filter.atTop (nhds Real.goldenRatio) := by
    have hrem : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) - (fibSubstLen (M N) : ℝ)) / (M N : ℝ))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ (tendsto_one_div_atTop_nhds_zero_nat.comp hM_tendsto)
      · filter_upwards [hEv] with N _
        have : (fibSubstLen (M N) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (hM_spec N).1; positivity
      · filter_upwards [hEv] with N hMN
        have hMN_pos : (0 : ℝ) < (M N : ℝ) := Nat.cast_pos.mpr hMN; have hstep := hK_step (M N)
        have h2r : (N : ℝ) - (fibSubstLen (M N) : ℝ) ≤ 1 := by
          have : (N : ℝ) ≤ (fibSubstLen (M N) : ℝ) + 1 := by
            exact_mod_cast (by have := (hM_spec N).2; omega : N ≤ fibSubstLen (M N) + 1)
          linarith
        exact div_le_div_of_nonneg_right h2r hMN_pos.le
    rw [← add_zero Real.goldenRatio]; exact (hKM_div.add hrem).congr fun N ↦ by ring
  have hseq_lst : ∀ (v : List Bool) (n : ℕ),
      |(SymbolicDynamics.FullShift.wordOccCountSeq v fibonacciWord n : ℝ) -
        (SymbolicDynamics.FullShift.wordOccCountList v (infPrefix fibonacciWord n) : ℝ)| ≤
        (v.length : ℝ) := fun v n ↦ by
    have h := SymbolicDynamics.FullShift.abs_wordOccCountSeq_sub_wordOccCountList_le
      (w := v) (B := infPrefix fibonacciWord n) (x := fibonacciWord) (M := 0)
      (by rw [SymbolicDynamics.FullShift.shift_zero, length_infPrefix, prefixWord_eq_infPrefix])
    rwa [SymbolicDynamics.FullShift.shift_zero, length_infPrefix] at h
  have hnum : Filter.Tendsto (fun N : ℕ ↦
      (SymbolicDynamics.FullShift.wordOccCountSeq u fibonacciWord N : ℝ) / (M N : ℝ))
      Filter.atTop (nhds L) := by
    have htop : Filter.Tendsto
        (fun N : ℕ ↦ (1 + (u.length : ℝ) + C + (u'.length : ℝ)) * (1 / (M N : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat.comp hM_tendsto).const_mul
        (1 + (u.length : ℝ) + C + (u'.length : ℝ))
    have herr : Filter.Tendsto (fun N : ℕ ↦
        ((SymbolicDynamics.FullShift.wordOccCountSeq u fibonacciWord N : ℝ) -
          (SymbolicDynamics.FullShift.wordOccCountSeq u' fibonacciWord (M N) : ℝ)) / (M N : ℝ))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ htop
      filter_upwards [hEv] with N hMN
      have hMN_pos : (0 : ℝ) < (M N : ℝ) := Nat.cast_pos.mpr hMN; have hstep := hK_step (M N)
      have h1 : |(SymbolicDynamics.FullShift.wordOccCountSeq u fibonacciWord N : ℝ) -
          (SymbolicDynamics.FullShift.wordOccCountSeq u fibonacciWord (fibSubstLen (M N)) : ℝ)| ≤
          1 := by
        rcases (by have := hM_spec N; omega :
            N = fibSubstLen (M N) ∨ N = fibSubstLen (M N) + 1) with heq | heq
        · rw [congrArg (SymbolicDynamics.FullShift.wordOccCountSeq u fibonacciWord) heq,
            sub_self, abs_zero]; norm_num
        · rw [congrArg (SymbolicDynamics.FullShift.wordOccCountSeq u fibonacciWord) heq,
            SymbolicDynamics.FullShift.wordOccCountSeq_succ]; split_ifs <;> simp
      have h2 := hseq_lst u (fibSubstLen (M N))
      have hK_eq : fibSubstLen (M N) = M N + (infPrefix fibonacciWord (M N)).count false := by
        dsimp [fibSubstLen]; rw [wordOccCountSeq_bool_eq_count_infPrefix]
      have h3 := hK_eq ▸ hdiff (M N) hMN
      have h4 := hseq_lst u' (M N); rw [abs_sub_comm] at h4
      let a := (SymbolicDynamics.FullShift.wordOccCountSeq u fibonacciWord N : ℝ)
      let b := (SymbolicDynamics.FullShift.wordOccCountSeq u fibonacciWord (fibSubstLen (M N)) : ℝ)
      let c := (SymbolicDynamics.FullShift.wordOccCountList u
        (infPrefix fibonacciWord (fibSubstLen (M N))) : ℝ)
      let d := (SymbolicDynamics.FullShift.wordOccCountList u' (infPrefix fibonacciWord (M N)) : ℝ)
      let e := (SymbolicDynamics.FullShift.wordOccCountSeq u' fibonacciWord (M N) : ℝ)
      have htri : |a - e| ≤ 1 + (u.length : ℝ) + C + (u'.length : ℝ) := by
        linarith [abs_sub_le a b e, abs_sub_le b c e, abs_sub_le c d e]
      dsimp only [Function.comp_apply]; rw [abs_div, abs_of_pos hMN_pos, mul_one_div]
      exact div_le_div_of_nonneg_right htri hMN_pos.le
    rw [← add_zero L]; exact ((hlim.comp hM_tendsto).add herr).congr fun N ↦ by
      dsimp only [Function.comp_apply, Pi.add_apply]; ring
  refine (hnum.div hNM_div Real.goldenRatio_ne_zero).congr' ?_; filter_upwards [hEv] with N hMN
  have hMN_ne : (M N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Pi.div_apply]; field_simp [hMN_ne]

/-- Asymptotic density of `[false, false]` (`00`) in `fibonacciWord` equals
`1 / Real.goldenRatio ^ 3`. -/
theorem tendsto_wordOccCountSeq_fibonacciWord_00 :
    Filter.Tendsto (fun N : ℕ ↦
      (SymbolicDynamics.FullShift.wordOccCountSeq [false, false] fibonacciWord N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / Real.goldenRatio ^ 3)) := by
  have hdiff : ∀ M : ℕ, 1 ≤ M →
      |(SymbolicDynamics.FullShift.wordOccCountList [false, false]
          (infPrefix fibonacciWord (M + (infPrefix fibonacciWord M).count false)) : ℝ) -
        (SymbolicDynamics.FullShift.wordOccCountList [true] (infPrefix fibonacciWord M) : ℝ)| ≤
        1 := by
    intro M hM; let P := infPrefix fibonacciWord M
    rw [← fibonacciSubst_infPrefix_eq M, wordOccCountList_00_fibonacciSubst P
        (infPrefix_fibonacciWord_no_adj_true M),
      show SymbolicDynamics.FullShift.wordOccCountList [true] P = P.count true from by
        rw [← wordOccCountSeq_bool_eq_count_infPrefix true M,
          wordOccCountSeq_eq_wordOccCountList_infPrefix [true] (by decide)]; rfl]
    have hne : P ≠ [] := ne_nil_of_length_pos (by rw [length_infPrefix]; omega)
    have hcnt : P.count true = P.dropLast.count true + ([P.getLast hne]).count true := by
      conv_lhs => rw [← dropLast_append_getLast hne, count_append]
    have hle1 : ([P.getLast hne]).count true ≤ 1 := by cases P.getLast hne <;> decide
    have h1 : (P.count true : ℝ) ≤ (P.dropLast.count true : ℝ) + 1 := by exact_mod_cast (by omega :
      P.count true ≤ P.dropLast.count true + 1)
    have h2 : (P.dropLast.count true : ℝ) ≤ (P.count true : ℝ) := by exact_mod_cast (by omega :
      P.dropLast.count true ≤ P.count true)
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hlim := tendsto_wordOccCountSeq_div_of_subst (u := [false, false]) (u' := [true])
    hdiff tendsto_wordOccCountSeq_fibonacciWord_true
  rw [one_sub_inv_goldenRatio_eq_inv_sq, div_div, ← pow_succ] at hlim; exact hlim

/-- Exact occurrence correspondence between `[true, false, false, true]` (`1001`) and
`[false, false]` (`00`) in `fibonacciWord`. -/
theorem wordOccCountSeq_1001_fibonacciWord (N : ℕ) :
    SymbolicDynamics.FullShift.wordOccCountSeq [true, false, false, true] fibonacciWord N =
      SymbolicDynamics.FullShift.wordOccCountSeq [false, false] fibonacciWord (N + 1) := by
  rw [wordOccCountSeq_eq_card_filter_infSlice, wordOccCountSeq_eq_card_filter_infSlice]
  refine Finset.card_bij (fun j _ ↦ j + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_
  · intro j hj; obtain ⟨hjN, hjs⟩ := Finset.mem_filter.mp hj; rw [Finset.mem_range] at hjN
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [show ([false, false] : List Bool).length = 1 + 1 from rfl, infSlice_add, infSlice_one,
      infSlice_one, infSlice_getElem_eq hjs (k := 1) (by decide), show j + 1 + 1 = j + 2 by omega,
      infSlice_getElem_eq hjs (k := 2) (by decide)]; rfl
  · intro k hk; obtain ⟨hkN, hks⟩ := Finset.mem_filter.mp hk; rw [Finset.mem_range] at hkN
    have hk0 : fibonacciWord k = false := infSlice_getElem_eq hks (k := 0) (by decide)
    have hk1 : fibonacciWord (k + 1) = false := infSlice_getElem_eq hks (k := 1) (by decide)
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; exact Bool.false_ne_true (hk1.symm.trans fibonacciWord_one)
    obtain ⟨hprev, hnext⟩ := fibonacciWord_pred_succ_of_double_false hk_pos hk0 hk1
    refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    rw [show ([true, false, false, true] : List Bool).length = 1 + 1 + 1 + 1 from rfl,
      infSlice_add, infSlice_add, infSlice_add, infSlice_one, infSlice_one, infSlice_one,
      infSlice_one, hprev, show k - 1 + 1 = k by omega, hk0,
      show k - 1 + (1 + 1) = k + 1 by omega, hk1,
      show k - 1 + (1 + 1 + 1) = k + 2 by omega, hnext]; rfl

/-- Asymptotic density of `[true, false, false, true]` (`1001`) in `fibonacciWord` equals
`1 / Real.goldenRatio ^ 3`. -/
theorem tendsto_wordOccCountSeq_fibonacciWord_1001 :
    Filter.Tendsto (fun N : ℕ ↦ (SymbolicDynamics.FullShift.wordOccCountSeq
        [true, false, false, true] fibonacciWord N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / Real.goldenRatio ^ 3)) :=
  tendsto_div_of_eq_shift_one _ _ _ wordOccCountSeq_1001_fibonacciWord
    tendsto_wordOccCountSeq_fibonacciWord_00

private lemma isPrefixOf_true_fibonacciSubst (ω : List Bool) :
    [true].isPrefixOf (fibonacciSubst ω) = false := by
  cases ω with | nil => rfl | cons b _ => cases b <;> rfl

/-- Exact count of `101` in `fibonacciSubst ω` equals the count of `00` in `ω`. -/
theorem wordOccCountList_101_fibonacciSubst (ω : List Bool) :
    SymbolicDynamics.FullShift.wordOccCountList [true, false, true] (fibonacciSubst ω) =
      SymbolicDynamics.FullShift.wordOccCountList [false, false] ω := by
  rw [← listOccCount_eq_wordOccCountList, ← listOccCount_eq_wordOccCountList]
  induction ω with
  | nil => rfl
  | cons b ω' ih => cases b with
    | true =>
      rw [show fibonacciSubst (true :: ω') = false :: fibonacciSubst ω' from rfl,
        listOccCount_cons_of_ne_nil (by decide), listOccCount_cons_of_ne_nil (by decide), ih,
        ite_eq_right (by simp [isPrefixOf]), ite_eq_right (by simp [isPrefixOf])]
    | false =>
      rw [show fibonacciSubst (false :: ω') = false :: true :: fibonacciSubst ω' from rfl,
        listOccCount_cons_of_ne_nil (by decide), listOccCount_cons_of_ne_nil (by decide),
        listOccCount_cons_of_ne_nil (by decide), ih, ite_eq_right (by simp [isPrefixOf]), zero_add,
        show [true, false, true].isPrefixOf (true :: fibonacciSubst ω') =
          [false, false].isPrefixOf (false :: ω') by
            cases ω' with
            | nil => rfl
            | cons c _ =>
              cases c <;> simp [fibonacciSubst_cons, isPrefixOf, isPrefixOf_true_fibonacciSubst]]

/-- Asymptotic density of `[true, false, true]` (`101`) in `fibonacciWord` is
`1 / Real.goldenRatio ^ 4`. -/
theorem tendsto_wordOccCountSeq_fibonacciWord_101 :
    Filter.Tendsto (fun N : ℕ ↦ (SymbolicDynamics.FullShift.wordOccCountSeq [true, false, true]
        fibonacciWord N : ℝ) / (N : ℝ)) Filter.atTop (nhds (1 / Real.goldenRatio ^ 4)) := by
  have hlim := tendsto_wordOccCountSeq_div_of_subst (u := [true, false, true])
    (u' := [false, false]) (C := 0) (fun M _ ↦ by
      rw [← fibonacciSubst_infPrefix_eq M, wordOccCountList_101_fibonacciSubst, sub_self, abs_zero])
    tendsto_wordOccCountSeq_fibonacciWord_00
  rw [div_div, ← pow_succ] at hlim; exact hlim

/-- If `u` is not a factor of `fibonacciWord`, its prefix occurrence count vanishes. -/
theorem wordOccCountSeq_fibonacciWord_eq_zero_of_not_isFactorOfInf {u : List Bool}
    (hu : ¬ IsFactorOfInf u fibonacciWord) (N : ℕ) :
    SymbolicDynamics.FullShift.wordOccCountSeq u fibonacciWord N = 0 := by
  rw [wordOccCountSeq_eq_card_filter_infSlice, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hjs; exact hu ⟨j, hjs⟩

/-- If `u` is not a factor of `fibonacciWord`, its asymptotic density is `0`. -/
theorem tendsto_wordOccCountSeq_fibonacciWord_zero_of_not_isFactorOfInf {u : List Bool}
    (hu : ¬ IsFactorOfInf u fibonacciWord) :
    Filter.Tendsto (fun N : ℕ ↦
      (SymbolicDynamics.FullShift.wordOccCountSeq u fibonacciWord N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_const_nhds.congr fun N ↦ by
    rw [wordOccCountSeq_fibonacciWord_eq_zero_of_not_isFactorOfInf hu N]; simp

end ExactDensities

section FastPrefixEvaluations

private lemma listOccCount_eq_zero_of_length_lt {α : Type*} [DecidableEq α] {u B : List α}
    (h : B.length < u.length) : listOccCount u B = 0 := by
  rw [listOccCount_eq_wordOccCountList, SymbolicDynamics.FullShift.wordOccCountList_eq_zero_of_lt h]

private lemma isPrefixOf_cons_append_take_eq {α : Type*} [DecidableEq α] {u : List α}
    (a : α) (as B : List α) (hA : (a :: as).length < u.length) :
    u.isPrefixOf (a :: (as ++ B)) = u.isPrefixOf (a :: (as ++ B.take (u.length - 1))) := by
  rw [Bool.eq_iff_iff, isPrefixOf_iff_prefix, isPrefixOf_iff_prefix, prefix_iff_eq_take,
    prefix_iff_eq_take, show a :: (as ++ B) = (a :: as) ++ B from rfl,
    show a :: (as ++ B.take (u.length - 1)) = (a :: as) ++ B.take (u.length - 1) from rfl,
    take_append, take_append, take_of_length_le hA.le, take_take,
    Nat.min_eq_left (by simp only [length_cons] at hA ⊢; omega)]

private lemma listOccCount_append_of_length_lt {α : Type*} [DecidableEq α] {u : List α}
    (hu : u ≠ []) (A B : List α) (hA : A.length < u.length) :
    listOccCount u (A ++ B) = listOccCount u B + listOccCount u (A ++ B.take (u.length - 1)) := by
  induction A with
  | nil =>
    have h0 : listOccCount u (B.take (u.length - 1)) = 0 :=
      listOccCount_eq_zero_of_length_lt (by simp; have := length_pos_of_ne_nil hu; omega)
    rw [nil_append, nil_append, h0, add_zero]
  | cons a as ih =>
    rw [cons_append, cons_append, listOccCount_cons_of_ne_nil hu, listOccCount_cons_of_ne_nil hu,
      ih (by simp only [length_cons] at hA; omega), isPrefixOf_cons_append_take_eq a as B hA]; omega

/-- Exact boundary-crossing formula for `listOccCount u (A ++ B)` when `u ≠ []`. -/
theorem listOccCount_append {α : Type*} [DecidableEq α] {u : List α} (hu : u ≠ []) (A B : List α) :
    listOccCount u (A ++ B) = listOccCount u A + listOccCount u B +
      listOccCount u (A.drop (A.length - (u.length - 1)) ++ B.take (u.length - 1)) := by
  induction A with
  | nil =>
    have h0 : listOccCount u (B.take (u.length - 1)) = 0 :=
      listOccCount_eq_zero_of_length_lt (by simp; have := length_pos_of_ne_nil hu; omega)
    rw [nil_append, listOccCount_nil_right, zero_add,
      show ([] : List α).length - (u.length - 1) = 0 from by simp, drop_nil, nil_append,
      h0, add_zero]
  | cons a as ih =>
    by_cases hle : u.length ≤ (a :: as).length
    · have hdrop : (a :: as).drop ((a :: as).length - (u.length - 1)) =
          as.drop (as.length - (u.length - 1)) := by
        rw [show (a :: as).length - (u.length - 1) = (as.length - (u.length - 1)) + 1 by
          rw [length_cons] at hle ⊢; have := length_pos_of_ne_nil hu; omega, drop_succ_cons]
      have hpref : u.isPrefixOf ((a :: as) ++ B) = u.isPrefixOf (a :: as) := by
        rw [Bool.eq_iff_iff, isPrefixOf_iff_prefix, isPrefixOf_iff_prefix,
          prefix_iff_eq_take, prefix_iff_eq_take, take_append_of_le_length hle]
      rw [cons_append, listOccCount_cons_of_ne_nil hu, listOccCount_cons_of_ne_nil hu,
        ← cons_append, hpref, hdrop, ih]; omega
    · have hlt := Nat.lt_of_not_le hle
      rw [listOccCount_eq_zero_of_length_lt hlt, zero_add,
        show (a :: as).length - (u.length - 1) = 0 by omega, drop_zero]
      exact listOccCount_append_of_length_lt hu (a :: as) B hlt

/-- Combines prefix-suffix boundary triples for contiguous factor occurrence counting. -/
def occWindowCombine (u : List Bool) (x y : ℕ × List Bool × List Bool) :
    ℕ × List Bool × List Bool :=
  let k := u.length - 1; let suf := x.2.2 ++ y.2.2
  (x.1 + y.1 + if u = [] then 0 else listOccCount u (x.2.2 ++ y.2.1),
    (x.2.1 ++ y.2.1).take k, suf.drop (suf.length - k))

/-- Occurrence-boundary triple pair for `(fibonacciWordIter (n + 1), fibonacciWordIter n)`. -/
def occFibPair (u : List Bool) : ℕ → (ℕ × List Bool × List Bool) × (ℕ × List Bool × List Bool)
  | 0 => let k := u.length - 1
    ((listOccCount u [false, true], [false, true].take k, [false, true].drop (2 - k)),
      (listOccCount u [false], [false].take k, [false].drop (1 - k)))
  | n + 1 => let p := occFibPair u n; (occWindowCombine u p.1 p.2, p.1)

/-- Fast linear-time recursive counter for `wordOccCountList u (fibonacciWordIter n)`. -/
def occFibIter (u : List Bool) (n : ℕ) : ℕ := (occFibPair u n).2.1

private lemma take_append_take_eq_take {α : Type*} (A B : List α) (k : ℕ) :
    (A.take k ++ B.take k).take k = (A ++ B).take k := by
  refine ext_getElem (by simp; omega) fun r hr₁ _ ↦ ?_
  rw [length_take, length_append, length_take, length_take] at hr₁; rw [getElem_take, getElem_take]
  rcases lt_or_ge r (A.take k).length with hrA | hrA
  · rw [getElem_append_left hrA, getElem_take,
      getElem_append_left (by rw [length_take] at hrA; omega)]
  · have hAk : A.length ≤ r := by rw [length_take] at hrA; omega
    rw [getElem_append_right hrA, getElem_take, getElem_append_right hAk]
    exact getElem_eq_of_list_eq_idx rfl (by rw [length_take]; omega)
      (by rw [length_take] at hrA ⊢; omega) (by omega)

private lemma drop_append_drop_eq_drop {α : Type*} (A B : List α) (k : ℕ) :
    let suf := A.drop (A.length - k) ++ B.drop (B.length - k)
    suf.drop (suf.length - k) = (A ++ B).drop ((A ++ B).length - k) := by
  intro suf
  have hr : ∀ (L : List α), (L.reverse.take k).reverse = L.drop (L.length - k) := fun L ↦ by
    rw [reverse_take, reverse_reverse, length_reverse]
  rw [← hr suf, show suf.reverse = B.reverse.take k ++ A.reverse.take k by
      dsimp [suf]; rw [reverse_append, ← hr B, ← hr A, reverse_reverse, reverse_reverse],
    take_append_take_eq_take B.reverse A.reverse k, ← reverse_append, hr (A ++ B)]

private def listOccTriple (u B : List Bool) : ℕ × List Bool × List Bool :=
  (listOccCount u B, B.take (u.length - 1), B.drop (B.length - (u.length - 1)))

private lemma occWindowCombine_listOccTriple {u : List Bool} (hu : u ≠ []) (A B : List Bool) :
    occWindowCombine u (listOccTriple u A) (listOccTriple u B) = listOccTriple u (A ++ B) := by
  simp only [occWindowCombine, listOccTriple, ite_eq_right hu]
  exact Prod.ext (listOccCount_append hu A B).symm
    (Prod.ext (take_append_take_eq_take A B _) (drop_append_drop_eq_drop A B _))

private lemma occFibPair_spec_ne_nil {u : List Bool} (hu : u ≠ []) (n : ℕ) :
    occFibPair u n = (listOccTriple u (fibonacciWordIter (n + 1)),
      listOccTriple u (fibonacciWordIter n)) := by
  induction n with
  | zero => simp [occFibPair, listOccTriple, fibonacciWordIter_zero, fibonacciWordIter_succ,
      fibonacciSubst_cons, fibonacciSubst_nil]
  | succ n ih =>
    rw [occFibPair, ih]
    dsimp only
    rw [occWindowCombine_listOccTriple hu, fibonacciWordIter_add_two]

/-- `occFibIter u n` equals `wordOccCountList u (fibonacciWordIter n)`. -/
theorem occFibIter_eq_wordOccCountList (u : List Bool) (n : ℕ) :
    occFibIter u n = SymbolicDynamics.FullShift.wordOccCountList u (fibonacciWordIter n) := by
  rw [← listOccCount_eq_wordOccCountList]; dsimp only [occFibIter]
  by_cases hu : u = []
  · subst hu; rw [listOccCount_nil_left, length_fibonacciWordIter]
    suffices h : ∀ m, occFibPair [] m =
        ((Nat.fib (m + 3), [], []), (Nat.fib (m + 2), [], [])) by rw [h n]
    intro m; induction m with
    | zero => decide
    | succ m ih =>
      rw [occFibPair, ih]; dsimp only [occWindowCombine]
      rw [ite_eq_left rfl, add_zero, nil_append, take_nil, drop_nil]
      exact Prod.ext (Prod.ext (by rw [show m + 1 + 3 = (m + 2) + 2 from rfl,
        Nat.fib_add_two (n := m + 2), add_comm]) rfl) rfl
  · rw [occFibPair_spec_ne_nil hu n]; rfl

private lemma infPrefix_fibonacciWord_eq_iter_of_fib {n : ℕ} :
    infPrefix fibonacciWord (Nat.fib (n + 2)) = fibonacciWordIter n :=
  (infPrefix_eq_ofFn _ _).trans (ofFn_fibonacciWord_eq_iter n)

/-- `infPrefix fibonacciWord 13` equals `fibonacciWordIter 5`. -/
theorem infPrefix_fibonacciWord_13 : infPrefix fibonacciWord 13 = fibonacciWordIter 5 :=
  (by norm_num : Nat.fib 7 = 13) ▸ infPrefix_fibonacciWord_eq_iter_of_fib (n := 5)

/-- `infPrefix fibonacciWord 21` equals `fibonacciWordIter 6`. -/
theorem infPrefix_fibonacciWord_21 : infPrefix fibonacciWord 21 = fibonacciWordIter 6 :=
  (by norm_num : Nat.fib 8 = 21) ▸ infPrefix_fibonacciWord_eq_iter_of_fib (n := 6)

private lemma infPrefix_fibonacciWord_split_14 {N : ℕ} (h1 : 987 ≤ N) (h2 : N ≤ 1597) :
    infPrefix fibonacciWord N = fibonacciWordIter 14 ++ (fibonacciWordIter 13).take (N - 987) := by
  have h15 : infPrefix fibonacciWord 1597 = fibonacciWordIter 15 :=
    (by norm_num : Nat.fib 17 = 1597) ▸ infPrefix_fibonacciWord_eq_iter_of_fib (n := 15)
  have hN : infPrefix fibonacciWord N = (infPrefix fibonacciWord 1597).take N := by
    rw [infPrefix_take, Nat.min_eq_left h2]
  have hlen14 : (fibonacciWordIter 14).length = 987 := by rw [length_fibonacciWordIter]; norm_num
  rw [hN, h15, fibonacciWordIter_add_two 13, take_append, show (13 + 1 : ℕ) = 14 from rfl,
    take_of_length_le (by rw [hlen14]; exact h1), hlen14]

/-- `infPrefix fibonacciWord 1000` equals `fibonacciWordIter 14 ++ fibonacciWordIter 5`. -/
theorem infPrefix_fibonacciWord_1000 :
    infPrefix fibonacciWord 1000 = fibonacciWordIter 14 ++ fibonacciWordIter 5 := by
  rw [infPrefix_fibonacciWord_split_14 (by omega) (by omega), show 1000 - 987 = 13 from rfl]
  rcases fibonacciWordIter_prefix_of_le (m := 5) (n := 13) (by omega) with ⟨t, ht⟩
  have hlen5 : (fibonacciWordIter 5).length = 13 := by rw [length_fibonacciWordIter]; norm_num
  rw [← ht, take_append_of_le_length (by rw [hlen5]), ← hlen5, take_length]

/-- `infPrefix fibonacciWord 1002` is `fibonacciWordIter 14 ++ (fibonacciWordIter 6).take 15`. -/
theorem infPrefix_fibonacciWord_1002 :
    infPrefix fibonacciWord 1002 = fibonacciWordIter 14 ++ (fibonacciWordIter 6).take 15 := by
  rw [infPrefix_fibonacciWord_split_14 (by omega) (by omega), show 1002 - 987 = 15 from rfl]
  rcases fibonacciWordIter_prefix_of_le (m := 6) (n := 13) (by omega) with ⟨t, ht⟩
  have hlen6 : (fibonacciWordIter 6).length = 21 := by rw [length_fibonacciWordIter]; norm_num
  rw [← ht, take_append_of_le_length (by rw [hlen6]; omega)]

private lemma wordOccCountList_comp_not_infPrefix (u : List Bool) (w : ℕ → Bool) (N : ℕ) :
    SymbolicDynamics.FullShift.wordOccCountList u (infPrefix (Bool.not ∘ w) N) =
      SymbolicDynamics.FullShift.wordOccCountList (u.map Bool.not) (infPrefix w N) := by
  rw [← listOccCount_eq_wordOccCountList, ← listOccCount_eq_wordOccCountList, infPrefix_comp]
  by_cases hu : u = []
  · subst hu; simp
  · have hu_map : u.map Bool.not ≠ [] := by simpa using hu
    induction (infPrefix w N) with
    | nil => simp [listOccCount]
    | cons b bs ih =>
      rw [map_cons, listOccCount_cons_of_ne_nil hu, listOccCount_cons_of_ne_nil hu_map, ih,
        show u.isPrefixOf ((!b) :: bs.map Bool.not) = (u.map Bool.not).isPrefixOf (b :: bs) by
          rw [Bool.eq_iff_iff, isPrefixOf_iff_prefix, isPrefixOf_iff_prefix]
          refine ⟨fun ⟨t, ht⟩ ↦ ⟨t.map Bool.not, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t.map Bool.not, ?_⟩⟩
          all_goals
            simpa only [map_append, map_cons, map_map, Function.comp_def, Bool.not_not, map_id']
              using congrArg (List.map Bool.not) ht]

/-- Occurrence counts in the length-`13` prefix of `fibonacciWord` (`3, 4, 1, 3`). -/
theorem wordOccCountList_infPrefix_fibonacciWord_13 :
    SymbolicDynamics.FullShift.wordOccCountList [false, false] (infPrefix fibonacciWord 13) = 3 ∧
      SymbolicDynamics.FullShift.wordOccCountList [false, true, false]
        (infPrefix fibonacciWord 13) = 4 ∧
      SymbolicDynamics.FullShift.wordOccCountList [true, false, true]
        (infPrefix fibonacciWord 13) = 1 ∧
      SymbolicDynamics.FullShift.wordOccCountList [true, false, false, true]
        (infPrefix fibonacciWord 13) = 3 := by
  rw [infPrefix_fibonacciWord_13, ← occFibIter_eq_wordOccCountList,
    ← occFibIter_eq_wordOccCountList, ← occFibIter_eq_wordOccCountList,
    ← occFibIter_eq_wordOccCountList]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Occurrence counts in the length-`21` prefix of `fibonacciWord` (`4, 8, 3, 4`). -/
theorem wordOccCountList_infPrefix_fibonacciWord_21 :
    SymbolicDynamics.FullShift.wordOccCountList [false, false] (infPrefix fibonacciWord 21) = 4 ∧
      SymbolicDynamics.FullShift.wordOccCountList [false, true, false]
        (infPrefix fibonacciWord 21) = 8 ∧
      SymbolicDynamics.FullShift.wordOccCountList [true, false, true]
        (infPrefix fibonacciWord 21) = 3 ∧
      SymbolicDynamics.FullShift.wordOccCountList [true, false, false, true]
        (infPrefix fibonacciWord 21) = 4 := by
  rw [infPrefix_fibonacciWord_21, ← occFibIter_eq_wordOccCountList,
    ← occFibIter_eq_wordOccCountList, ← occFibIter_eq_wordOccCountList,
    ← occFibIter_eq_wordOccCountList]; exact ⟨rfl, rfl, rfl, rfl⟩

private lemma wordOccCountList_append_fib14 (u : List Bool) (hu : u ≠ []) (B : List Bool) :
    SymbolicDynamics.FullShift.wordOccCountList u (fibonacciWordIter 14 ++ B) =
      (occWindowCombine u (occFibPair u 13).1 (listOccTriple u B)).1 := by
  rw [← listOccCount_eq_wordOccCountList]
  have h14 : listOccTriple u (fibonacciWordIter 14) = (occFibPair u 13).1 :=
    (congrArg Prod.fst (occFibPair_spec_ne_nil hu 13)).symm
  have hcomb := occWindowCombine_listOccTriple hu (fibonacciWordIter 14) B
  rw [h14] at hcomb; exact congrArg Prod.fst hcomb.symm

/-- Counts of `[true, false, true]` (`101`) in `fibonacciWord` at `N = 1000` (`145` and `146`). -/
theorem wordOccCount_101_fibonacciWord_1000 :
    SymbolicDynamics.FullShift.wordOccCountList [true, false, true]
        (infPrefix fibonacciWord 1000) = 145 ∧
      SymbolicDynamics.FullShift.wordOccCountSeq [true, false, true] fibonacciWord 1000 = 146 := by
  refine ⟨?_, ?_⟩
  · rw [infPrefix_fibonacciWord_1000, wordOccCountList_append_fib14 _ (by decide),
      show listOccTriple [true, false, true] (fibonacciWordIter 5) =
        (occFibPair [true, false, true] 5).2 by
          simpa using (congrArg Prod.snd
            (occFibPair_spec_ne_nil (u := [true, false, true]) (by decide) 5)).symm]; rfl
  · rw [wordOccCountSeq_eq_wordOccCountList_infPrefix [true, false, true] (by decide),
      show 1000 + ([true, false, true] : List Bool).length - 1 = 1002 by rfl,
      infPrefix_fibonacciWord_1002, wordOccCountList_append_fib14 _ (by decide)]; rfl

/-- Counts of `101` in `Bool.not ∘ fibonacciWord` at `N = 1000` (`381` and `382`). -/
theorem wordOccCount_101_not_fibonacciWord_1000 :
    SymbolicDynamics.FullShift.wordOccCountList [true, false, true]
        (infPrefix (Bool.not ∘ fibonacciWord) 1000) = 381 ∧
      SymbolicDynamics.FullShift.wordOccCountSeq [true, false, true]
        (Bool.not ∘ fibonacciWord) 1000 = 382 := by
  refine ⟨?_, ?_⟩
  · rw [wordOccCountList_comp_not_infPrefix,
      show ([true, false, true] : List Bool).map Bool.not = [false, true, false] from rfl,
      infPrefix_fibonacciWord_1000, wordOccCountList_append_fib14 _ (by decide),
      show listOccTriple [false, true, false] (fibonacciWordIter 5) =
        (occFibPair [false, true, false] 5).2 by
          simpa using (congrArg Prod.snd
            (occFibPair_spec_ne_nil (u := [false, true, false]) (by decide) 5)).symm]; rfl
  · rw [wordOccCountSeq_eq_wordOccCountList_infPrefix [true, false, true] (by decide),
      show 1000 + ([true, false, true] : List Bool).length - 1 = 1002 by rfl,
      wordOccCountList_comp_not_infPrefix,
      show ([true, false, true] : List Bool).map Bool.not = [false, true, false] from rfl,
      infPrefix_fibonacciWord_1002, wordOccCountList_append_fib14 _ (by decide)]; rfl

end FastPrefixEvaluations

end List
