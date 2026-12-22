module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.InfiniteWord

/-!
# Normal Infinite Words over Finite Alphabets

This module develops basic occurrence-count bounds on prefixes of right-infinite words
`w : ℕ → α`, Borel normality `InfiniteWord.IsNormal` over finite alphabets, equivalent
characterizations by block length and valid-window denominator, structural consequences (full factor
language, maximal subword complexity, and single-letter asymptotic frequency), invariance under
alphabet bijections, and concrete positive and negative witnesses.

## Main declarations

* `InfiniteWord.wordOccurrenceCount_singleton`,
  `InfiniteWord.wordOccurrenceCount_infPrefix_eq_card_filter`,
  `InfiniteWord.wordOccurrenceCount_infPrefix_le_sub`,
  `InfiniteWord.wordOccurrenceCount_infPrefix_eq_zero_of_lt`,
  `InfiniteWord.wordOccurrenceCount_infPrefix_pos_iff_exists`,
  `InfiniteWord.wordOccurrenceCount_infPrefix_pos_iff_exists_lt`,
  `InfiniteWord.wordOccurrenceCount_map_of_injective`,
  `InfiniteWord.wordFrequency_map_of_injective`:
  prefix occurrence-count and injective-map invariance lemmas.
* `InfiniteWord.IsNormal`, `InfiniteWord.isNormal_def`, `InfiniteWord.isNormal_iff`,
  `InfiniteWord.isNormal_iff_forall_length`, `InfiniteWord.isNormal_iff_windowDenominator`:
  Borel normality predicate and equivalent formulations.
* `InfiniteWord.IsNormal.isFactorOfInf`, `InfiniteWord.IsNormal.tendsto_letter_frequency`,
  `InfiniteWord.IsNormal.oneSidedLanguageOfLength_eq`,
  `InfiniteWord.IsNormal.oneSidedComplexity_eq`, `InfiniteWord.isNormal_comp_equiv`,
  `InfiniteWord.not_isNormal_of_not_isFactorOfInf`,
  `InfiniteWord.not_isNormal_of_oneSidedComplexity_lt`:
  structural consequences, alphabet-equivalence invariance, and refutation criteria.
* `InfiniteWord.isNormal_unit`, `InfiniteWord.not_isNormal_const_false`,
  `InfiniteWord.not_isNormal_alternating_bool`,
  `InfiniteWord.not_isNormal_fin2_castSucc_fin3`:
  concrete normality and non-normality witnesses.

## References

* Shalom Eliahou, Jean-Louis Verger-Gaugry, *The number system in rational base $3/2$ and the
  $3x+1$ problem*, arXiv:2504.13716 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace InfiniteWord

/-! ### 1. Occurrence Counts on Finite Words and Infinite-Word Prefixes -/

section OccurrenceLemmas

/-- `List.infSlice` from `Bifix` agrees pointwise with `InfiniteWord.infSlice`. -/
theorem list_infSlice_eq_infSlice {α : Type*} (w : ℕ → α) (i n : ℕ) :
    List.infSlice w i n = infSlice w i n :=
  List.ext_getElem (by rw [List.length_infSlice, length_infSlice]) fun _ _ _ ↦ by
    rw [List.getElem_infSlice, getElem_infSlice]

private lemma card_filter_getElem?_eq_count {α : Type*} [DecidableEq α] (a : α) (w : List α) :
    ((Finset.range w.length).filter fun i ↦ w[i]? = some a).card = w.count a := by
  induction w with
  | nil => simp
  | cons b ws ih =>
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ', List.getElem?_cons_zero,
      List.count_cons]
    have hsum : ∑ i ∈ Finset.range ws.length, (if (b :: ws)[i + 1]? = some a then 1 else 0) =
        ws.count a := by
      rw [← ih, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [List.getElem?_cons_succ]
    rw [hsum]
    by_cases hab : b = a <;> simp [hab]

/-- The number of occurrences of a singleton word `[a]` in `w` equals `w.count a`. -/
theorem wordOccurrenceCount_singleton {α : Type*} [DecidableEq α] (a : α) (w : List α) :
    wordOccurrenceCount [a] w = w.count a := by
  rw [wordOccurrenceCount_def, ← card_filter_getElem?_eq_count a w]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, List.length_singleton]
  constructor
  · rintro ⟨hi, _, htake⟩
    refine ⟨hi, ?_⟩
    rw [List.getElem?_eq_getElem hi, Option.some.injEq]
    have hdrop : (w.drop i).take 1 = [w[i]'hi] := by
      rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]
    rw [hdrop, List.cons.injEq] at htake
    exact htake.1
  · rintro ⟨hi, hget⟩
    refine ⟨hi, by omega, ?_⟩
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hget
    rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero, hget]

private lemma infPrefix_drop_take_eq_infSlice {α : Type*} (w : ℕ → α) {i k n : ℕ}
    (hik : i + k ≤ n) : ((List.infPrefix w n).drop i).take k = List.infSlice w i k := by
  rw [List.infPrefix_drop, List.infSlice_take, Nat.min_eq_left (by omega)]

/-- For a nonempty word `u` (`1 ≤ u.length`), occurrences of `u` in `List.infPrefix w n` are
indexed by the starting offsets `i < n + 1 - u.length` where `List.infSlice w i u.length = u`. -/
theorem wordOccurrenceCount_infPrefix_eq_card_filter {α : Type*} [DecidableEq α]
    {u : List α} (w : ℕ → α) (n : ℕ) (hu : 1 ≤ u.length) :
    wordOccurrenceCount u (List.infPrefix w n) =
      ((Finset.range (n + 1 - u.length)).filter fun i ↦ List.infSlice w i u.length = u).card := by
  rw [wordOccurrenceCount_def, List.length_infPrefix]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hik, htake⟩
    exact ⟨by omega, (infPrefix_drop_take_eq_infSlice w hik).symm.trans htake⟩
  · rintro ⟨hi, hslice⟩
    have hik : i + u.length ≤ n := by omega
    exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hu) hik, hik,
      (infPrefix_drop_take_eq_infSlice w hik).trans hslice⟩

/-- For a nonempty word `u`, the number of occurrences of `u` in `List.infPrefix w n` is at most
`n + 1 - u.length`. -/
theorem wordOccurrenceCount_infPrefix_le_sub {α : Type*} [DecidableEq α] (u : List α)
    (w : ℕ → α) (n : ℕ) (hu : 1 ≤ u.length) :
    wordOccurrenceCount u (List.infPrefix w n) ≤ n + 1 - u.length := by
  rw [wordOccurrenceCount_infPrefix_eq_card_filter w n hu]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-- If `n < u.length`, then `u` has zero occurrences in `List.infPrefix w n`. -/
theorem wordOccurrenceCount_infPrefix_eq_zero_of_lt {α : Type*} [DecidableEq α] {u : List α}
    (w : ℕ → α) {n : ℕ} (h : n < u.length) :
    wordOccurrenceCount u (List.infPrefix w n) = 0 := by
  have hu : 1 ≤ u.length := by omega
  have hle := wordOccurrenceCount_infPrefix_le_sub u w n hu
  have hzero : n + 1 - u.length = 0 := by omega
  omega

/-- A nonempty word `u` (`1 ≤ u.length`) has a positive occurrence count in `List.infPrefix w n`
if and only if `List.infSlice w i u.length = u` for some `i` with `i + u.length ≤ n`. -/
theorem wordOccurrenceCount_infPrefix_pos_iff_exists {α : Type*} [DecidableEq α] {u : List α}
    {w : ℕ → α} {n : ℕ} (hu : 1 ≤ u.length) :
    0 < wordOccurrenceCount u (List.infPrefix w n) ↔
      ∃ i : ℕ, i + u.length ≤ n ∧ List.infSlice w i u.length = u := by
  rw [wordOccurrenceCount_infPrefix_eq_card_filter w n hu, Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    rw [Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨i, by omega, hi.2⟩
  · rintro ⟨i, hik, hslice⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hslice⟩⟩

/-- Without assuming `1 ≤ u.length`, `wordOccurrenceCount u (List.infPrefix w n) > 0` holds iff
some index `i < n` satisfies `i + u.length ≤ n` and `List.infSlice w i u.length = u`. -/
theorem wordOccurrenceCount_infPrefix_pos_iff_exists_lt {α : Type*} [DecidableEq α] {u : List α}
    {w : ℕ → α} {n : ℕ} :
    0 < wordOccurrenceCount u (List.infPrefix w n) ↔
      ∃ i : ℕ, i < n ∧ i + u.length ≤ n ∧ List.infSlice w i u.length = u := by
  rw [wordOccurrenceCount_def, List.length_infPrefix, Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    rw [Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨i, hi.1, hi.2.1, (infPrefix_drop_take_eq_infSlice w hi.2.1).symm.trans hi.2.2⟩
  · rintro ⟨i, hi, hik, hslice⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hik,
      (infPrefix_drop_take_eq_infSlice w hik).trans hslice⟩⟩

/-- Occurrence counts are invariant under mapping both pattern and ambient word by an injective
function. -/
theorem wordOccurrenceCount_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (u w : List α) :
    wordOccurrenceCount (u.map f) (w.map f) = wordOccurrenceCount u w := by
  rw [wordOccurrenceCount_def, wordOccurrenceCount_def, List.length_map, List.length_map]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  rw [← List.map_drop, ← List.map_take, (List.map_injective_iff.mpr hf).eq_iff]

/-- Empirical frequencies are invariant under mapping both pattern and ambient word by an
injective function. -/
theorem wordFrequency_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (u w : List α) :
    wordFrequency (u.map f) (w.map f) = wordFrequency u w := by
  rw [wordFrequency_def, wordFrequency_def, wordOccurrenceCount_map_of_injective hf,
    List.length_map]

end OccurrenceLemmas

/-! ### 2. Borel Normality and Equivalent Characterizations -/

section NormalityDef

/-- A right-infinite word `w : ℕ → α` over a finite alphabet `α` is (Borel) normal if every
nonempty finite word `u : List α` occurs in prefixes `List.infPrefix w n` with asymptotic
frequency `1 / (Fintype.card α : ℝ) ^ u.length`. -/
def IsNormal {α : Type*} [Fintype α] [DecidableEq α] (w : ℕ → α) : Prop :=
  ∀ u : List α, 1 ≤ u.length →
    Filter.Tendsto (fun n : ℕ ↦ wordFrequency u (List.infPrefix w n)) Filter.atTop
      (nhds (1 / (Fintype.card α : ℝ) ^ u.length))

/-- Definitional unfolding of `InfiniteWord.IsNormal`. -/
theorem isNormal_def {α : Type*} [Fintype α] [DecidableEq α] (w : ℕ → α) :
    IsNormal w = ∀ u : List α, 1 ≤ u.length →
      Filter.Tendsto (fun n : ℕ ↦ wordFrequency u (List.infPrefix w n)) Filter.atTop
        (nhds (1 / (Fintype.card α : ℝ) ^ u.length)) := rfl

/-- Characterization of `InfiniteWord.IsNormal` by pointwise block-frequency limits. -/
@[simp, grind =]
theorem isNormal_iff {α : Type*} [Fintype α] [DecidableEq α] {w : ℕ → α} :
    IsNormal w ↔ ∀ u : List α, 1 ≤ u.length →
      Filter.Tendsto (fun n : ℕ ↦ wordFrequency u (List.infPrefix w n)) Filter.atTop
        (nhds (1 / (Fintype.card α : ℝ) ^ u.length)) := Iff.rfl

/-- Characterization of `InfiniteWord.IsNormal` stratified by positive block length `ℓ ≥ 1`. -/
theorem isNormal_iff_forall_length {α : Type*} [Fintype α] [DecidableEq α] {w : ℕ → α} :
    IsNormal w ↔ ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ u : List α, u.length = ℓ →
      Filter.Tendsto (fun n : ℕ ↦ wordFrequency u (List.infPrefix w n)) Filter.atTop
        (nhds (1 / (Fintype.card α : ℝ) ^ ℓ)) := by
  refine ⟨fun hw ℓ hℓ u hu ↦ hu ▸ hw u (hu ▸ hℓ), fun h u hu ↦ h u.length hu u rfl⟩

private lemma tendsto_sub_div_nat_one (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ ((n + 1 - k : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) - (k : ℝ)) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((1 : ℝ) - (k : ℝ)) / (n : ℝ)) Filter.atTop
      (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add h0
  refine h1.congr' ((Filter.eventually_ge_atTop (max k 1)).mono fun n hn ↦ ?_)
  have hk : k ≤ n := (le_max_left k 1).trans hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + (1 - (k : ℝ)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  dsimp only
  rw [hsub, add_div, div_self hn0]

private lemma tendsto_nat_div_sub_one (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 - k : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
  have h := (tendsto_sub_div_nat_one k).inv₀ one_ne_zero
  rw [inv_one] at h
  exact h.congr fun n ↦ by rw [inv_div]

/-- Normality is equivalent to convergence of occurrence frequencies normalized by the
valid-window count `n + 1 - u.length`. -/
theorem isNormal_iff_windowDenominator {α : Type*} [Fintype α] [DecidableEq α] {w : ℕ → α} :
    IsNormal w ↔ ∀ u : List α, 1 ≤ u.length →
      Filter.Tendsto
        (fun n : ℕ ↦
          (wordOccurrenceCount u (List.infPrefix w n) : ℝ) / ((n + 1 - u.length : ℕ) : ℝ))
        Filter.atTop (nhds (1 / (Fintype.card α : ℝ) ^ u.length)) := by
  rw [isNormal_iff]
  refine forall₂_congr fun u hu ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm : Filter.Tendsto
        (fun n : ℕ ↦ wordFrequency u (List.infPrefix w n) *
          ((n : ℝ) / ((n + 1 - u.length : ℕ) : ℝ)))
        Filter.atTop (nhds (1 / (Fintype.card α : ℝ) ^ u.length)) := by
      simpa only [mul_one] using h.mul (tendsto_nat_div_sub_one u.length)
    refine hm.congr' ((Filter.eventually_ge_atTop u.length).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only
    rw [wordFrequency_def, List.length_infPrefix, div_mul_div_cancel₀ hn0]
  · have hm : Filter.Tendsto
        (fun n : ℕ ↦
          ((wordOccurrenceCount u (List.infPrefix w n) : ℝ) / ((n + 1 - u.length : ℕ) : ℝ)) *
            (((n + 1 - u.length : ℕ) : ℝ) / (n : ℝ)))
        Filter.atTop (nhds (1 / (Fintype.card α : ℝ) ^ u.length)) := by
      simpa only [mul_one] using h.mul (tendsto_sub_div_nat_one u.length)
    refine hm.congr' ((Filter.eventually_ge_atTop u.length).mono fun n hn ↦ ?_)
    have hd0 : ((n + 1 - u.length : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only
    rw [wordFrequency_def, List.length_infPrefix, div_mul_div_cancel₀ hd0]

end NormalityDef

/-! ### 3. Structural Consequences and Invariance -/

section StructuralConsequences

/-- Every finite word `u : List α` occurs as a factor of any normal infinite word `w : ℕ → α`. -/
theorem IsNormal.isFactorOfInf {α : Type*} [Fintype α] [DecidableEq α] {w : ℕ → α}
    (hw : IsNormal w) (u : List α) : List.IsFactorOfInf u w := by
  by_cases hne : u = []
  · exact hne ▸ List.isFactorOfInf_nil w
  · have hu : 1 ≤ u.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne)
    have hnonempty : Nonempty α := ⟨w 0⟩
    have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpos : (0 : ℝ) < 1 / (Fintype.card α : ℝ) ^ u.length := by positivity
    have hev : ∀ᶠ n in Filter.atTop, 0 < wordFrequency u (List.infPrefix w n) :=
      (hw u hu).eventually (lt_mem_nhds hpos)
    obtain ⟨n, hn⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
    have hcnt : 0 < wordOccurrenceCount u (List.infPrefix w n) := by
      by_contra hzero
      have h0 : wordOccurrenceCount u (List.infPrefix w n) = 0 := by omega
      have hfreq0 : wordFrequency u (List.infPrefix w n) = 0 := by
        rw [wordFrequency_def, h0, Nat.cast_zero, zero_div]
      linarith [hn.1]
    obtain ⟨i, _, hi⟩ := (wordOccurrenceCount_infPrefix_pos_iff_exists hu).mp hcnt
    exact List.isFactorOfInf_iff.mpr ⟨i, hi⟩

/-- Every single letter `a : α` has asymptotic frequency `1 / Fintype.card α` in prefixes of a
normal infinite word `w : ℕ → α`. -/
theorem IsNormal.tendsto_letter_frequency {α : Type*} [Fintype α] [DecidableEq α] {w : ℕ → α}
    (hw : IsNormal w) (a : α) :
    Filter.Tendsto (fun n : ℕ ↦ ((List.infPrefix w n).count a : ℝ) / (n : ℝ)) Filter.atTop
      (nhds (1 / (Fintype.card α : ℝ))) := by
  have h := hw [a] (by simp)
  simpa only [wordFrequency_def, wordOccurrenceCount_singleton, List.length_infPrefix,
    List.length_singleton, pow_one] using h

/-- A normal infinite word contains every finite word of length `ℓ` in its length-`ℓ`
language. -/
theorem IsNormal.oneSidedLanguageOfLength_eq {α : Type*} [Fintype α] [DecidableEq α]
    {w : ℕ → α} (hw : IsNormal w) (ℓ : ℕ) :
    oneSidedLanguageOfLength w ℓ = {u : List α | u.length = ℓ} := by
  ext u
  rw [mem_oneSidedLanguageOfLength_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ length_infSlice w i ℓ, fun hu ↦ ?_⟩
  obtain ⟨i, hi⟩ := List.isFactorOfInf_iff.mp (hw.isFactorOfInf u)
  exact ⟨i, by rw [← list_infSlice_eq_infSlice, ← hu, hi]⟩

/-- A normal infinite word has maximal subword complexity `(Fintype.card α) ^ ℓ` at every length
`ℓ`. -/
theorem IsNormal.oneSidedComplexity_eq {α : Type*} [Fintype α] [DecidableEq α] {w : ℕ → α}
    (hw : IsNormal w) (ℓ : ℕ) :
    oneSidedComplexity w ℓ = Fintype.card α ^ ℓ := by
  rw [oneSidedComplexity_def, hw.oneSidedLanguageOfLength_eq ℓ]
  have hset : ({u : List α | u.length = ℓ} : Set (List α)) = ↑(List.wordsOfLength α ℓ) := by
    ext u
    rw [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_wordsOfLength]
  rw [hset, Set.ncard_coe_finset, List.card_wordsOfLength]

/-- Normality is invariant under post-composing by an equivalence of finite alphabets. -/
theorem isNormal_comp_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (w : ℕ → α) :
    IsNormal (e ∘ w) ↔ IsNormal w := by
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr e
  rw [isNormal_iff, isNormal_iff]
  constructor
  · intro hw u hu
    have h := hw (u.map e) (by simpa only [List.length_map] using hu)
    simpa only [List.infPrefix_comp, wordFrequency_map_of_injective e.injective,
      List.length_map, hcard] using h
  · intro hw v hv
    have hu : (v.map e.symm).length = v.length := List.length_map _
    have hmap : (v.map e.symm).map e = v := by
      rw [List.map_map]
      simp [Function.comp_def]
    have heq : (fun n : ℕ ↦ wordFrequency (v.map e.symm) (List.infPrefix w n)) =
        (fun n : ℕ ↦ wordFrequency v (List.infPrefix (e ∘ w) n)) := by
      ext n
      rw [← wordFrequency_map_of_injective e.injective, hmap, ← List.infPrefix_comp]
    rw [← heq, ← hcard, ← hu]
    exact hw (v.map e.symm) (hu ▸ hv)

/-- An infinite word omitting some finite factor `u` is not normal. -/
theorem not_isNormal_of_not_isFactorOfInf {α : Type*} [Fintype α] [DecidableEq α]
    {w : ℕ → α} {u : List α} (hu : ¬ List.IsFactorOfInf u w) : ¬ IsNormal w :=
  fun hw ↦ hu (hw.isFactorOfInf u)

/-- An infinite word whose subword complexity is strictly submaximal at some length `ℓ` is not
normal. -/
theorem not_isNormal_of_oneSidedComplexity_lt {α : Type*} [Fintype α] [DecidableEq α]
    {w : ℕ → α} {ℓ : ℕ} (h : oneSidedComplexity w ℓ < Fintype.card α ^ ℓ) : ¬ IsNormal w :=
  fun hw ↦ Nat.ne_of_lt h (hw.oneSidedComplexity_eq ℓ)

end StructuralConsequences

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Every word over the singleton alphabet `Unit` is normal. -/
theorem isNormal_unit (w : ℕ → Unit) : IsNormal w := by
  rw [isNormal_iff_windowDenominator]
  intro u hu
  have hcard : (Fintype.card Unit : ℝ) = 1 := by simp
  rw [hcard, one_pow, div_one]
  refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop u.length).mono fun n hn ↦ ?_)
  have hslice : ∀ i : ℕ, List.infSlice w i u.length = u := fun i ↦
    List.ext_getElem (List.length_infSlice w i u.length) fun j _ _ ↦ Subsingleton.elim _ _
  have hcnt : wordOccurrenceCount u (List.infPrefix w n) = n + 1 - u.length := by
    rw [wordOccurrenceCount_infPrefix_eq_card_filter w n hu]
    rw [Finset.filter_true_of_mem fun i _ ↦ hslice i, Finset.card_range]
  have hd0 : ((n + 1 - u.length : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only
  rw [hcnt, div_self hd0]

/-- The constant binary word `fun _ ↦ false` is not normal. -/
theorem not_isNormal_const_false : ¬ IsNormal (fun _ : ℕ ↦ false) := by
  refine not_isNormal_of_not_isFactorOfInf (u := [true]) ?_
  rw [List.isFactorOfInf_iff]
  rintro ⟨i, hi⟩
  have h0 := congrArg (fun l : List Bool ↦ l[0]?) hi
  have hget : (List.infSlice (fun _ : ℕ ↦ false) i 1)[0]? = some false := by
    rw [List.getElem?_infSlice]
    simp
  rw [List.length_singleton, hget] at h0
  simp at h0

/-- The non-constant alternating binary word `fun n ↦ decide (Even n)` is not normal because it
omits `[false, false]`. -/
theorem not_isNormal_alternating_bool : ¬ IsNormal (fun n : ℕ ↦ decide (Even n)) := by
  refine not_isNormal_of_not_isFactorOfInf (u := [false, false]) ?_
  rw [List.isFactorOfInf_iff]
  rintro ⟨i, hi⟩
  have h0 := congrArg (fun l : List Bool ↦ l[0]?) hi
  have h1 := congrArg (fun l : List Bool ↦ l[1]?) hi
  have hlen : ([false, false] : List Bool).length = 2 := rfl
  rw [hlen, List.getElem?_infSlice] at h0 h1
  simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_zero, List.getElem?_cons_zero,
    Option.some.injEq, decide_eq_false_iff_not] at h0
  simp only [Nat.one_lt_ofNat, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq, decide_eq_false_iff_not] at h1
  exact h1 (Nat.even_add_one.mpr h0)

/-- No word into `Fin 3` factoring through `Fin.castSucc : Fin 2 → Fin 3` is normal, as it omits
the symbol `2 : Fin 3`. -/
theorem not_isNormal_fin2_castSucc_fin3 (w : ℕ → Fin 2) : ¬ IsNormal (Fin.castSucc ∘ w) := by
  refine not_isNormal_of_not_isFactorOfInf (u := [(2 : Fin 3)]) ?_
  rw [List.isFactorOfInf_iff]
  rintro ⟨i, hi⟩
  have h0 := congrArg (fun l : List (Fin 3) ↦ l[0]?) hi
  rw [List.length_singleton, List.getElem?_infSlice] at h0
  simp only [Nat.zero_lt_one, ↓reduceIte, Function.comp_apply, Nat.add_zero,
    List.getElem?_cons_zero, Option.some.injEq] at h0
  have hlt := (w i).isLt
  have hval := congrArg Fin.val h0
  have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  rw [Fin.val_castSucc, h2] at hval
  omega

end Witnesses

end InfiniteWord
