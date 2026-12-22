module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Combinatorics.Words.Standardization
public import Mathlib.Data.Fin.VecNotation
import PaperLib.Combinatorics.Words.Bifix

/-!
# Abelian Complexity and Balance in Infinite Words

This module develops abelian (Parikh) vector languages and abelian complexity
`InfiniteWord.oneSidedAbelianComplexity` ($\psi_w(n)$) for right-infinite words `w : ℕ → α`,
establishing basic finiteness, subword-complexity dominance, alphabet-equivalence invariance,
count-function and multiset characterizations, the sliding-window discrete intermediate-value
theorem, extremal letter counts `oneSidedMaxLetterCount` and `oneSidedMinLetterCount`, the
interval characterization of factor letter counts, the binary abelian complexity formula
$\psi_w(n) = M_n - L_n + 1$, and concrete positive and sharpness witnesses.

## Main declarations

* `InfiniteWord.oneSidedAbelianVectors`, `InfiniteWord.oneSidedAbelianVectors_def`,
  `InfiniteWord.mem_oneSidedAbelianVectors_iff`, `InfiniteWord.oneSidedAbelianVectors_zero`,
  `InfiniteWord.oneSidedAbelianVectors_finite`, `InfiniteWord.oneSidedAbelianComplexity`,
  `InfiniteWord.oneSidedAbelianComplexity_def`, `InfiniteWord.oneSidedAbelianComplexity_zero`,
  `InfiniteWord.oneSidedAbelianComplexity_pos`,
  `InfiniteWord.oneSidedAbelianComplexity_le_oneSidedComplexity`,
  `InfiniteWord.oneSidedAbelianComplexity_comp_equiv`,
  `InfiniteWord.oneSidedAbelianComplexity_eq_ncard_countFun`,
  `InfiniteWord.oneSidedAbelianComplexity_eq_ncard_multiset`,
  `InfiniteWord.oneSidedAbelianComplexity_const`:
  abelian vector sets, abelian complexity $\psi_w(n)$, elementary bounds, alphabet-bijection
  invariance, and count-function / multiset bridges.
* `InfiniteWord.discrete_intermediate_value`, `InfiniteWord.count_infSlice_succ_le`,
  `InfiniteWord.count_infSlice_le_succ`:
  sliding-window discrete intermediate-value theorem and unit-step letter-count bounds.
* `InfiniteWord.oneSidedMaxLetterCount`, `InfiniteWord.oneSidedMaxLetterCount_def`,
  `InfiniteWord.oneSidedMinLetterCount`, `InfiniteWord.oneSidedMinLetterCount_def`,
  `InfiniteWord.isGreatest_oneSidedMaxLetterCount`,
  `InfiniteWord.isLeast_oneSidedMinLetterCount`,
  `InfiniteWord.oneSidedMinLetterCount_le_oneSidedMaxLetterCount`,
  `InfiniteWord.image_count_oneSidedLanguageOfLength_eq_Icc`:
  maximum and minimum length-`n` letter counts and the closed-interval theorem for factor counts.
* `InfiniteWord.oneSidedAbelianComplexity_eq_max_sub_min_add_one_of_card_eq_two`,
  `InfiniteWord.oneSidedAbelianComplexity_eq_of_isGreatest_isLeast_of_card_eq_two`,
  `InfiniteWord.oneSidedAbelianComplexity_finTwo_eq`,
  `InfiniteWord.oneSidedAbelianComplexity_finTwo_eq_of_isGreatest_isLeast`,
  `InfiniteWord.oneSidedAbelianComplexity_finTwo_eq_ncard_pairs`,
  `InfiniteWord.oneSidedAbelianComplexity_bool_eq`:
  binary abelian complexity formula $\psi_w(n) = M_n - L_n + 1$ over general `2`-letter
  alphabets, `Fin 2`, and `Bool`.
* `InfiniteWord.oneSidedAbelianComplexity_const_finTwo`,
  `InfiniteWord.oneSidedAbelianComplexity_alternating_even`,
  `InfiniteWord.oneSidedAbelianComplexity_alternating_odd`,
  `InfiniteWord.oneSidedAbelianComplexity_zmod3_two`,
  `InfiniteWord.not_oneSidedAbelianComplexity_eq_max_sub_min_add_one_zmod3`:
  concrete evaluation and sharpness witnesses.

## References

* Jean-Paul Allouche, Narad Rampersad, Michel Rigo, Jeffrey Shallit, Manon Stipulanti, *An
  example of an automatic sequence with non-regular abelian complexity*, arXiv:2610.03837 (2026)
  (source licensed under CC0 1.0).
-/

namespace InfiniteWord

@[expose] public section

/-! ### 1. Abelian Vectors and Abelian Complexity -/

section AbelianComplexityBasic

/-- The set of abelian (Parikh) vectors of all length-`n` factors of a one-sided infinite word
`w : ℕ → α`. -/
def oneSidedAbelianVectors {α : Type*} [DecidableEq α] (w : ℕ → α) (n : ℕ) :
    Set (α →₀ ℕ) :=
  List.abelianVector '' oneSidedLanguageOfLength w n

/-- Definitional unfolding of `oneSidedAbelianVectors`. -/
theorem oneSidedAbelianVectors_def {α : Type*} [DecidableEq α] (w : ℕ → α) (n : ℕ) :
    oneSidedAbelianVectors w n = List.abelianVector '' oneSidedLanguageOfLength w n :=
  rfl

/-- Membership in `oneSidedAbelianVectors w n` characterized via contiguous slices
`infSlice w i n`. -/
@[simp, grind =]
theorem mem_oneSidedAbelianVectors_iff {α : Type*} [DecidableEq α]
    {w : ℕ → α} {n : ℕ} {v : α →₀ ℕ} :
    v ∈ oneSidedAbelianVectors w n ↔ ∃ i : ℕ, (infSlice w i n).abelianVector = v := by
  rw [oneSidedAbelianVectors_def, Set.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_oneSidedLanguageOfLength_iff] at hu
    obtain ⟨i, rfl⟩ := hu
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨infSlice w i n, mem_oneSidedLanguageOfLength_iff.mpr ⟨i, rfl⟩, rfl⟩

/-- At length `0`, `oneSidedAbelianVectors w 0` is the singleton `{0}`. -/
@[simp]
theorem oneSidedAbelianVectors_zero {α : Type*} [DecidableEq α] (w : ℕ → α) :
    oneSidedAbelianVectors w 0 = {0} := by
  ext v
  rw [mem_oneSidedAbelianVectors_iff, Set.mem_singleton_iff]
  simp only [infSlice_zero, List.abelianVector_nil, exists_const, eq_comm]

/-- Over any finite alphabet, `oneSidedAbelianVectors w n` is finite. -/
theorem oneSidedAbelianVectors_finite {α : Type*} [DecidableEq α] [Finite α]
    (w : ℕ → α) (n : ℕ) :
    (oneSidedAbelianVectors w n).Finite :=
  (oneSidedLanguageOfLength_finite w n).image List.abelianVector

/-- Abelian complexity `ψ_w(n)` of a one-sided infinite word `w : ℕ → α`, defined as the number
of distinct abelian vectors among all length-`n` factors of `w`. -/
noncomputable def oneSidedAbelianComplexity {α : Type*} [DecidableEq α]
    (w : ℕ → α) (n : ℕ) : ℕ :=
  (oneSidedAbelianVectors w n).ncard

/-- Definitional unfolding of `oneSidedAbelianComplexity`. -/
theorem oneSidedAbelianComplexity_def {α : Type*} [DecidableEq α] (w : ℕ → α) (n : ℕ) :
    oneSidedAbelianComplexity w n = (oneSidedAbelianVectors w n).ncard :=
  rfl

/-- Abelian complexity at length `0` is `1`. -/
@[simp]
theorem oneSidedAbelianComplexity_zero {α : Type*} [DecidableEq α] (w : ℕ → α) :
    oneSidedAbelianComplexity w 0 = 1 := by
  rw [oneSidedAbelianComplexity_def, oneSidedAbelianVectors_zero, Set.ncard_singleton]

/-- Over any finite alphabet, abelian complexity is strictly positive at every length `n`. -/
theorem oneSidedAbelianComplexity_pos {α : Type*} [DecidableEq α] [Finite α]
    (w : ℕ → α) (n : ℕ) :
    0 < oneSidedAbelianComplexity w n :=
  (Set.ncard_pos (oneSidedAbelianVectors_finite w n)).2
    ⟨(infSlice w 0 n).abelianVector, mem_oneSidedAbelianVectors_iff.mpr ⟨0, rfl⟩⟩

/-- Over any finite alphabet, abelian complexity never exceeds subword complexity:
`oneSidedAbelianComplexity w n ≤ oneSidedComplexity w n`. -/
theorem oneSidedAbelianComplexity_le_oneSidedComplexity {α : Type*} [DecidableEq α] [Finite α]
    (w : ℕ → α) (n : ℕ) :
    oneSidedAbelianComplexity w n ≤ oneSidedComplexity w n := by
  rw [oneSidedAbelianComplexity_def, oneSidedAbelianVectors_def, oneSidedComplexity_def]
  exact Set.ncard_image_le (oneSidedLanguageOfLength_finite w n)

private lemma infSlice_comp {α β : Type*} (f : α → β) (w : ℕ → α) (i n : ℕ) :
    infSlice (f ∘ w) i n = (infSlice w i n).map f :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    simp only [getElem_infSlice, List.getElem_map, Function.comp_apply]

private lemma count_map_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (u : List α) (b : β) :
    (u.map e).count b = u.count (e.symm b) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    by_cases ha : a = e.symm b
    · subst ha
      simp
    · have hne : e a ≠ b := fun h ↦ ha (e.injective (h.trans (e.apply_symm_apply b).symm))
      simp [ha, hne]

private lemma abelianVector_map_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (u : List α) :
    (u.map e).abelianVector = u.abelianVector.mapDomain e := by
  ext b
  rw [List.abelianVector_apply, count_map_equiv, Finsupp.mapDomain_equiv_apply,
    List.abelianVector_apply]

/-- Abelian complexity is invariant under post-composing `w` with an equivalence of alphabets. -/
theorem oneSidedAbelianComplexity_comp_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (w : ℕ → α) (n : ℕ) :
    oneSidedAbelianComplexity (e ∘ w) n = oneSidedAbelianComplexity w n := by
  let Φ : (α →₀ ℕ) ≃ (β →₀ ℕ) :=
    { toFun := Finsupp.mapDomain e
      invFun := Finsupp.mapDomain e.symm
      left_inv := fun v ↦ by
        rw [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id]
      right_inv := fun v ↦ by
        rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id] }
  have himg : Φ '' oneSidedAbelianVectors w n = oneSidedAbelianVectors (e ∘ w) n := by
    ext v'
    rw [Set.mem_image, mem_oneSidedAbelianVectors_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mem_oneSidedAbelianVectors_iff] at hv
      obtain ⟨i, rfl⟩ := hv
      exact ⟨i, by rw [infSlice_comp, abelianVector_map_equiv]; rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨(infSlice w i n).abelianVector,
        mem_oneSidedAbelianVectors_iff.mpr ⟨i, rfl⟩, ?_⟩
      rw [infSlice_comp, abelianVector_map_equiv]
      rfl
  rw [oneSidedAbelianComplexity_def, oneSidedAbelianComplexity_def, ← himg,
    Set.ncard_image_of_injective _ Φ.injective]

/-- For any alphabet with decidable equality, `oneSidedAbelianComplexity w n` equals the
cardinality of the image of `oneSidedLanguageOfLength w n` under the count function
`u ↦ (fun a ↦ u.count a)`. -/
theorem oneSidedAbelianComplexity_eq_ncard_countFun {α : Type*} [DecidableEq α]
    (w : ℕ → α) (n : ℕ) :
    oneSidedAbelianComplexity w n =
      ((fun u : List α ↦ fun a : α ↦ u.count a) '' oneSidedLanguageOfLength w n).ncard := by
  have himg : ((fun u : List α ↦ fun a : α ↦ u.count a) '' oneSidedLanguageOfLength w n) =
      (DFunLike.coe : (α →₀ ℕ) → (α → ℕ)) '' oneSidedAbelianVectors w n := by
    ext f
    rw [Set.mem_image, Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u.abelianVector, ⟨u, hu, rfl⟩, ?_⟩
      ext a
      exact List.abelianVector_apply u a
    · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨u, hu, ?_⟩
      ext a
      exact (List.abelianVector_apply u a).symm
  rw [oneSidedAbelianComplexity_def, himg,
    Set.ncard_image_of_injective _ DFunLike.coe_injective]

/-- For any alphabet with decidable equality, `oneSidedAbelianComplexity w n` equals the
cardinality of the image of `oneSidedLanguageOfLength w n` under coercion to `Multiset α`. -/
theorem oneSidedAbelianComplexity_eq_ncard_multiset {α : Type*} [DecidableEq α]
    (w : ℕ → α) (n : ℕ) :
    oneSidedAbelianComplexity w n =
      ((fun u : List α ↦ (u : Multiset α)) '' oneSidedLanguageOfLength w n).ncard := by
  have himg : oneSidedAbelianVectors w n =
      Multiset.toFinsupp '' ((fun u : List α ↦ (u : Multiset α)) ''
        oneSidedLanguageOfLength w n) := by
    ext v
    rw [oneSidedAbelianVectors_def, Set.mem_image, Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(u : Multiset α), ⟨u, hu, rfl⟩, (List.abelianVector_def u).symm⟩
    · rintro ⟨m, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, List.abelianVector_def u⟩
  rw [oneSidedAbelianComplexity_def, himg,
    Set.ncard_image_of_injective _ Multiset.toFinsupp.injective]

/-- Every constant infinite word `fun _ : ℕ ↦ c` has abelian complexity `1` at every length
`n`. -/
theorem oneSidedAbelianComplexity_const {α : Type*} [DecidableEq α] (c : α) (n : ℕ) :
    oneSidedAbelianComplexity (fun _ : ℕ ↦ c) n = 1 := by
  have hslice : ∀ i : ℕ, infSlice (fun _ : ℕ ↦ c) i n = List.replicate n c := fun i ↦
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp only [getElem_infSlice, List.getElem_replicate]
  have hset : oneSidedAbelianVectors (fun _ : ℕ ↦ c) n =
      {(List.replicate n c).abelianVector} := by
    ext v
    rw [mem_oneSidedAbelianVectors_iff, Set.mem_singleton_iff]
    simp only [hslice, exists_const, eq_comm]
  rw [oneSidedAbelianComplexity_def, hset, Set.ncard_singleton]

end AbelianComplexityBasic

/-! ### 2. Sliding-Window Discrete Intermediate Value Theorem -/

section DiscreteIVT

private lemma discrete_ivt_asc {f : ℕ → ℕ} (hup : ∀ i : ℕ, f (i + 1) ≤ f i + 1)
    {i j k : ℕ} (hij : i ≤ j) (hik : f i ≤ k) (hkj : k ≤ f j) :
    ∃ m : ℕ, i ≤ m ∧ m ≤ j ∧ f m = k := by
  induction j, hij using Nat.le_induction with
  | base =>
    exact ⟨i, le_rfl, le_rfl, le_antisymm hik hkj⟩
  | succ j hij ih =>
    by_cases hle : k ≤ f j
    · obtain ⟨m, him, hmj, hmk⟩ := ih hle
      exact ⟨m, him, hmj.trans (Nat.le_succ j), hmk⟩
    · have hstep := hup j
      exact ⟨j + 1, hij.trans (Nat.le_succ j), le_rfl, by omega⟩

private lemma discrete_ivt_desc {f : ℕ → ℕ} (hdown : ∀ i : ℕ, f i ≤ f (i + 1) + 1)
    {i j k : ℕ} (hij : i ≤ j) (hjk : f j ≤ k) (hki : k ≤ f i) :
    ∃ m : ℕ, i ≤ m ∧ m ≤ j ∧ f m = k := by
  induction j, hij using Nat.le_induction with
  | base =>
    exact ⟨i, le_rfl, le_rfl, le_antisymm hjk hki⟩
  | succ j hij ih =>
    by_cases hle : f j ≤ k
    · obtain ⟨m, him, hmj, hmk⟩ := ih hle
      exact ⟨m, him, hmj.trans (Nat.le_succ j), hmk⟩
    · have hstep := hdown j
      exact ⟨j + 1, hij.trans (Nat.le_succ j), le_rfl, by omega⟩

/-- **Discrete intermediate value theorem**: if `f : ℕ → ℕ` changes by at most `1` at each step
(`f (i + 1) ≤ f i + 1` and `f i ≤ f (i + 1) + 1`), then for any indices `i, j : ℕ` and any
value `k : ℕ` between `f i` and `f j`, there exists an index `m` between `i` and `j` with
`f m = k`. -/
theorem discrete_intermediate_value {f : ℕ → ℕ}
    (hup : ∀ i : ℕ, f (i + 1) ≤ f i + 1) (hdown : ∀ i : ℕ, f i ≤ f (i + 1) + 1)
    {i j k : ℕ} (hmin : min (f i) (f j) ≤ k) (hmax : k ≤ max (f i) (f j)) :
    ∃ m : ℕ, min i j ≤ m ∧ m ≤ max i j ∧ f m = k := by
  rcases le_total i j with hij | hji
  · rw [Nat.min_eq_left hij, Nat.max_eq_right hij]
    rcases le_total (f i) (f j) with hfij | hfji
    · rw [Nat.min_eq_left hfij] at hmin
      rw [Nat.max_eq_right hfij] at hmax
      exact discrete_ivt_asc hup hij hmin hmax
    · rw [Nat.min_eq_right hfji] at hmin
      rw [Nat.max_eq_left hfji] at hmax
      exact discrete_ivt_desc hdown hij hmin hmax
  · rw [Nat.min_eq_right hji, Nat.max_eq_left hji]
    rcases le_total (f j) (f i) with hfji | hfij
    · rw [Nat.min_eq_right hfji] at hmin
      rw [Nat.max_eq_left hfji] at hmax
      exact discrete_ivt_asc hup hji hmin hmax
    · rw [Nat.min_eq_left hfij] at hmin
      rw [Nat.max_eq_right hfij] at hmax
      exact discrete_ivt_desc hdown hji hmin hmax

private lemma count_infSlice_step {α : Type*} [DecidableEq α] (w : ℕ → α) (a : α) (i n : ℕ) :
    (infSlice w (i + 1) n).count a + (if w i = a then 1 else 0) =
      (infSlice w i n).count a + (if w (i + n) = a then 1 else 0) := by
  have h1 : infSlice w i (1 + n) = w i :: infSlice w (i + 1) n := by
    rw [infSlice_add, infSlice_one, List.singleton_append]
  have h2 : infSlice w i (n + 1) = infSlice w i n ++ [w (i + n)] := by
    rw [infSlice_add, infSlice_one]
  have heq : w i :: infSlice w (i + 1) n = infSlice w i n ++ [w (i + n)] := by
    rw [← h1, ← h2, Nat.add_comm 1 n]
  have hcnt := congrArg (List.count a) heq
  rw [List.count_cons, List.count_append, List.count_singleton] at hcnt
  simp only [beq_iff_eq] at hcnt
  exact hcnt

/-- Advancing a sliding window of length `n` by one step increases the count of any letter `a` by
at most `1`. -/
theorem count_infSlice_succ_le {α : Type*} [DecidableEq α] (w : ℕ → α) (a : α) (i n : ℕ) :
    (infSlice w (i + 1) n).count a ≤ (infSlice w i n).count a + 1 := by
  have hstep := count_infSlice_step w a i n
  split_ifs at hstep <;> omega

/-- Advancing a sliding window of length `n` by one step decreases the count of any letter `a` by
at most `1`. -/
theorem count_infSlice_le_succ {α : Type*} [DecidableEq α] (w : ℕ → α) (a : α) (i n : ℕ) :
    (infSlice w i n).count a ≤ (infSlice w (i + 1) n).count a + 1 := by
  have hstep := count_infSlice_step w a i n
  split_ifs at hstep <;> omega

end DiscreteIVT

/-! ### 3. Extremal Letter Counts and Factor-Count Intervals -/

section ExtremalLetterCounts

/-- Maximum number of occurrences of letter `a` among all length-`n` factors of `w : ℕ → α`. -/
noncomputable def oneSidedMaxLetterCount {α : Type*} [DecidableEq α]
    (w : ℕ → α) (a : α) (n : ℕ) : ℕ :=
  sSup ((fun u : List α ↦ u.count a) '' oneSidedLanguageOfLength w n)

/-- Definitional unfolding of `oneSidedMaxLetterCount`. -/
theorem oneSidedMaxLetterCount_def {α : Type*} [DecidableEq α] (w : ℕ → α) (a : α) (n : ℕ) :
    oneSidedMaxLetterCount w a n =
      sSup ((fun u : List α ↦ u.count a) '' oneSidedLanguageOfLength w n) :=
  rfl

/-- Minimum number of occurrences of letter `a` among all length-`n` factors of `w : ℕ → α`. -/
noncomputable def oneSidedMinLetterCount {α : Type*} [DecidableEq α]
    (w : ℕ → α) (a : α) (n : ℕ) : ℕ :=
  sInf ((fun u : List α ↦ u.count a) '' oneSidedLanguageOfLength w n)

/-- Definitional unfolding of `oneSidedMinLetterCount`. -/
theorem oneSidedMinLetterCount_def {α : Type*} [DecidableEq α] (w : ℕ → α) (a : α) (n : ℕ) :
    oneSidedMinLetterCount w a n =
      sInf ((fun u : List α ↦ u.count a) '' oneSidedLanguageOfLength w n) :=
  rfl

private lemma image_count_nonempty {α : Type*} [DecidableEq α] (w : ℕ → α) (a : α) (n : ℕ) :
    ((fun u : List α ↦ u.count a) '' oneSidedLanguageOfLength w n).Nonempty :=
  ⟨(infSlice w 0 n).count a, infSlice w 0 n, mem_oneSidedLanguageOfLength_iff.mpr ⟨0, rfl⟩, rfl⟩

private lemma image_count_bddAbove {α : Type*} [DecidableEq α] (w : ℕ → α) (a : α) (n : ℕ) :
    BddAbove ((fun u : List α ↦ u.count a) '' oneSidedLanguageOfLength w n) :=
  ⟨n, by
    rintro _ ⟨u, hu, rfl⟩
    exact List.count_le_length.trans_eq (length_eq_of_mem_oneSidedLanguageOfLength hu)⟩

/-- `oneSidedMaxLetterCount w a n` is the greatest element of the set of `a`-counts of
length-`n` factors of `w`. -/
theorem isGreatest_oneSidedMaxLetterCount {α : Type*} [DecidableEq α]
    (w : ℕ → α) (a : α) (n : ℕ) :
    IsGreatest ((fun u : List α ↦ u.count a) '' oneSidedLanguageOfLength w n)
      (oneSidedMaxLetterCount w a n) := by
  have hne := image_count_nonempty w a n
  have hbdd := image_count_bddAbove w a n
  refine ⟨Nat.sSup_mem hne hbdd, fun k hk ↦ ?_⟩
  rw [oneSidedMaxLetterCount_def]
  exact le_csSup hbdd hk

/-- `oneSidedMinLetterCount w a n` is the least element of the set of `a`-counts of
length-`n` factors of `w`. -/
theorem isLeast_oneSidedMinLetterCount {α : Type*} [DecidableEq α]
    (w : ℕ → α) (a : α) (n : ℕ) :
    IsLeast ((fun u : List α ↦ u.count a) '' oneSidedLanguageOfLength w n)
      (oneSidedMinLetterCount w a n) := by
  have hne := image_count_nonempty w a n
  refine ⟨Nat.sInf_mem hne, fun k hk ↦ ?_⟩
  rw [oneSidedMinLetterCount_def]
  exact Nat.sInf_le hk

/-- For every word `w`, letter `a`, and length `n`,
`oneSidedMinLetterCount w a n ≤ oneSidedMaxLetterCount w a n`. -/
theorem oneSidedMinLetterCount_le_oneSidedMaxLetterCount {α : Type*} [DecidableEq α]
    (w : ℕ → α) (a : α) (n : ℕ) :
    oneSidedMinLetterCount w a n ≤ oneSidedMaxLetterCount w a n :=
  (isLeast_oneSidedMinLetterCount w a n).2 (isGreatest_oneSidedMaxLetterCount w a n).1

/-- **Sliding-window interval theorem**: for every word `w : ℕ → α`, letter `a : α`, and
length `n : ℕ`, the set of `a`-counts of length-`n` factors of `w` is the entire closed integer
interval `Set.Icc (oneSidedMinLetterCount w a n) (oneSidedMaxLetterCount w a n)`. -/
theorem image_count_oneSidedLanguageOfLength_eq_Icc {α : Type*} [DecidableEq α]
    (w : ℕ → α) (a : α) (n : ℕ) :
    (fun u : List α ↦ u.count a) '' oneSidedLanguageOfLength w n =
      Set.Icc (oneSidedMinLetterCount w a n) (oneSidedMaxLetterCount w a n) := by
  have hmin := isLeast_oneSidedMinLetterCount w a n
  have hmax := isGreatest_oneSidedMaxLetterCount w a n
  ext k
  rw [Set.mem_Icc]
  refine ⟨fun hk ↦ ⟨hmin.2 hk, hmax.2 hk⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  obtain ⟨u₁, hu₁, hcnt₁⟩ := hmin.1
  obtain ⟨u₂, hu₂, hcnt₂⟩ := hmax.1
  rw [mem_oneSidedLanguageOfLength_iff] at hu₁ hu₂
  obtain ⟨i, rfl⟩ := hu₁
  obtain ⟨j, rfl⟩ := hu₂
  dsimp only at hcnt₁ hcnt₂
  have hmin' : min ((infSlice w i n).count a) ((infSlice w j n).count a) ≤ k := by
    rw [hcnt₁]
    exact min_le_of_left_le hlo
  have hmax' : k ≤ max ((infSlice w i n).count a) ((infSlice w j n).count a) := by
    rw [hcnt₂]
    exact le_max_of_le_right hhi
  obtain ⟨m, _, _, hm⟩ := discrete_intermediate_value
    (fun t ↦ count_infSlice_succ_le w a t n) (fun t ↦ count_infSlice_le_succ w a t n)
    hmin' hmax'
  exact ⟨infSlice w m n, mem_oneSidedLanguageOfLength_iff.mpr ⟨m, rfl⟩, hm⟩

end ExtremalLetterCounts

/-! ### 4. Binary Abelian Complexity Formula -/

section BinaryAbelianComplexity

private lemma exists_ne_and_univ_eq_pair_of_card_eq_two {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 2) (a : α) :
    ∃ b : α, b ≠ a ∧ (Finset.univ : Finset α) = {a, b} := by
  have herase : (Finset.univ.erase a).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp herase
  have hba : b ≠ a := by
    have hmem : b ∈ Finset.univ.erase a := hb ▸ Finset.mem_singleton_self b
    exact (Finset.mem_erase.mp hmem).1
  refine ⟨b, hba, ?_⟩
  rw [← Finset.insert_erase (Finset.mem_univ a), hb]

private lemma sum_count_eq_length_fintype {α : Type*} [Fintype α] [DecidableEq α] (u : List α) :
    ∑ x : α, u.count x = u.length := by
  have hsum : (u.abelianVector.sum fun _ c ↦ c) = ∑ x : α, u.count x := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact Finset.sum_congr rfl fun x _ ↦ List.abelianVector_apply u x
  rw [← hsum, List.sum_abelianVector_eq_length]

/-- **Binary abelian complexity formula**: over any `2`-letter alphabet `α` (`Fintype.card α = 2`),
for any letter `a : α` and factor length `n : ℕ`, `oneSidedAbelianComplexity w n` equals
`oneSidedMaxLetterCount w a n - oneSidedMinLetterCount w a n + 1`. -/
theorem oneSidedAbelianComplexity_eq_max_sub_min_add_one_of_card_eq_two
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 2)
    (w : ℕ → α) (a : α) (n : ℕ) :
    oneSidedAbelianComplexity w n =
      oneSidedMaxLetterCount w a n - oneSidedMinLetterCount w a n + 1 := by
  obtain ⟨b, hba, huniv⟩ := exists_ne_and_univ_eq_pair_of_card_eq_two hcard a
  have hab : a ∉ ({b} : Finset α) := Finset.notMem_singleton.mpr hba.symm
  have hinj : Set.InjOn (fun v : α →₀ ℕ ↦ v a) (oneSidedAbelianVectors w n) := by
    rintro v₁ hv₁ v₂ hv₂ ha_eq
    rw [oneSidedAbelianVectors_def, Set.mem_image] at hv₁ hv₂
    obtain ⟨u₁, hu₁, rfl⟩ := hv₁
    obtain ⟨u₂, hu₂, rfl⟩ := hv₂
    have hlen₁ := length_eq_of_mem_oneSidedLanguageOfLength hu₁
    have hlen₂ := length_eq_of_mem_oneSidedLanguageOfLength hu₂
    have hsum₁ : u₁.count a + u₁.count b = n := by
      have hs := sum_count_eq_length_fintype u₁
      rw [huniv, Finset.sum_insert hab, Finset.sum_singleton] at hs
      omega
    have hsum₂ : u₂.count a + u₂.count b = n := by
      have hs := sum_count_eq_length_fintype u₂
      rw [huniv, Finset.sum_insert hab, Finset.sum_singleton] at hs
      omega
    dsimp only at ha_eq
    rw [List.abelianVector_apply, List.abelianVector_apply] at ha_eq
    have hb_eq : u₁.count b = u₂.count b := by omega
    ext x
    have hx : x ∈ (Finset.univ : Finset α) := Finset.mem_univ x
    rw [huniv, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [List.abelianVector_apply, List.abelianVector_apply]
    rcases hx with rfl | rfl
    · exact ha_eq
    · exact hb_eq
  have himg : (fun v : α →₀ ℕ ↦ v a) '' oneSidedAbelianVectors w n =
      (fun u : List α ↦ u.count a) '' oneSidedLanguageOfLength w n := by
    ext k
    rw [Set.mem_image, Set.mem_image]
    constructor
    · rintro ⟨v, ⟨u, hu, rfl⟩, hk⟩
      exact ⟨u, hu, (List.abelianVector_apply u a).symm.trans hk⟩
    · rintro ⟨u, hu, hk⟩
      exact ⟨u.abelianVector, ⟨u, hu, rfl⟩, (List.abelianVector_apply u a).trans hk⟩
  have hle : oneSidedMinLetterCount w a n ≤ oneSidedMaxLetterCount w a n :=
    oneSidedMinLetterCount_le_oneSidedMaxLetterCount w a n
  have hcard_icc :
      (Set.Icc (oneSidedMinLetterCount w a n) (oneSidedMaxLetterCount w a n)).ncard =
        oneSidedMaxLetterCount w a n - oneSidedMinLetterCount w a n + 1 := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  rw [oneSidedAbelianComplexity_def, ← hinj.ncard_image, himg,
    image_count_oneSidedLanguageOfLength_eq_Icc, hcard_icc]

/-- Binary abelian complexity formula in terms of explicit greatest and least `a`-counts `M` and
`L` over any `2`-letter alphabet. -/
theorem oneSidedAbelianComplexity_eq_of_isGreatest_isLeast_of_card_eq_two
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 2)
    (w : ℕ → α) (a : α) {n M L : ℕ}
    (hM : IsGreatest ((fun u : List α ↦ u.count a) '' oneSidedLanguageOfLength w n) M)
    (hL : IsLeast ((fun u : List α ↦ u.count a) '' oneSidedLanguageOfLength w n) L) :
    oneSidedAbelianComplexity w n = M - L + 1 := by
  have hM_eq : oneSidedMaxLetterCount w a n = M :=
    (isGreatest_oneSidedMaxLetterCount w a n).unique hM
  have hL_eq : oneSidedMinLetterCount w a n = L :=
    (isLeast_oneSidedMinLetterCount w a n).unique hL
  rw [oneSidedAbelianComplexity_eq_max_sub_min_add_one_of_card_eq_two hcard w a n, hM_eq, hL_eq]

/-- Binary abelian complexity formula for `w : ℕ → Fin 2` counting occurrences of `1`. -/
theorem oneSidedAbelianComplexity_finTwo_eq (w : ℕ → Fin 2) (n : ℕ) :
    oneSidedAbelianComplexity w n =
      oneSidedMaxLetterCount w 1 n - oneSidedMinLetterCount w 1 n + 1 :=
  oneSidedAbelianComplexity_eq_max_sub_min_add_one_of_card_eq_two
    (Fintype.card_fin 2) w 1 n

/-- Binary abelian complexity formula for `w : ℕ → Fin 2` given explicit greatest and least
`1`-counts `M` and `L`. -/
theorem oneSidedAbelianComplexity_finTwo_eq_of_isGreatest_isLeast
    (w : ℕ → Fin 2) {n M L : ℕ}
    (hM : IsGreatest ((fun u : List (Fin 2) ↦ u.count 1) '' oneSidedLanguageOfLength w n) M)
    (hL : IsLeast ((fun u : List (Fin 2) ↦ u.count 1) '' oneSidedLanguageOfLength w n) L) :
    oneSidedAbelianComplexity w n = M - L + 1 :=
  oneSidedAbelianComplexity_eq_of_isGreatest_isLeast_of_card_eq_two
    (Fintype.card_fin 2) w 1 hM hL

/-- For a binary word `w : ℕ → Fin 2`, `oneSidedAbelianComplexity w n` equals the number of
distinct letter-count pairs `(u.count 0, u.count 1)` among length-`n` factors `u` of `w`. -/
theorem oneSidedAbelianComplexity_finTwo_eq_ncard_pairs (w : ℕ → Fin 2) (n : ℕ) :
    oneSidedAbelianComplexity w n =
      ((fun u : List (Fin 2) ↦ (u.count 0, u.count 1)) ''
        oneSidedLanguageOfLength w n).ncard := by
  rw [oneSidedAbelianComplexity_eq_ncard_countFun]
  have hinj : Set.InjOn (fun f : Fin 2 → ℕ ↦ (f 0, f 1))
      ((fun u : List (Fin 2) ↦ fun a : Fin 2 ↦ u.count a) ''
        oneSidedLanguageOfLength w n) := by
    rintro f₁ _ f₂ _ hpair
    ext a
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exact (Prod.ext_iff.mp hpair).1
    · exact (Prod.ext_iff.mp hpair).2
  have himg : (fun f : Fin 2 → ℕ ↦ (f 0, f 1)) ''
      ((fun u : List (Fin 2) ↦ fun a : Fin 2 ↦ u.count a) ''
        oneSidedLanguageOfLength w n) =
      (fun u : List (Fin 2) ↦ (u.count 0, u.count 1)) ''
        oneSidedLanguageOfLength w n := by
    ext p
    simp only [Set.mem_image, exists_exists_and_eq_and]
  rw [← himg, hinj.ncard_image]

/-- Binary abelian complexity formula for `w : ℕ → Bool` counting occurrences of `true`. -/
theorem oneSidedAbelianComplexity_bool_eq (w : ℕ → Bool) (n : ℕ) :
    oneSidedAbelianComplexity w n =
      oneSidedMaxLetterCount w true n - oneSidedMinLetterCount w true n + 1 :=
  oneSidedAbelianComplexity_eq_max_sub_min_add_one_of_card_eq_two
    Fintype.card_bool w true n

end BinaryAbelianComplexity

/-! ### 5. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: every constant word `fun _ : ℕ ↦ c` over `Fin 2` has abelian complexity `1`
at every length `n`. -/
theorem oneSidedAbelianComplexity_const_finTwo (c : Fin 2) (n : ℕ) :
    oneSidedAbelianComplexity (fun _ : ℕ ↦ c) n = 1 :=
  oneSidedAbelianComplexity_const c n

private def altFinTwo (n : ℕ) : Fin 2 := Fin.ofNat 2 n

private lemma count_one_infSlice_altFinTwo_two (i : ℕ) :
    (infSlice altFinTwo i 2).count 1 = 1 := by
  have h2 : infSlice altFinTwo i 2 = [altFinTwo i, altFinTwo (i + 1)] := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    rw [length_infSlice] at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp
  rw [h2, List.count_cons, List.count_singleton]
  simp only [beq_iff_eq, altFinTwo, Fin.ext_iff, Fin.val_ofNat]
  have h1 : ((1 : Fin 2) : ℕ) = 1 := rfl
  rw [h1]
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · simp [h0, Nat.add_mod]
  · simp [h1, Nat.add_mod]

private lemma count_one_infSlice_altFinTwo_add_two (i m : ℕ) :
    (infSlice altFinTwo i (m + 2)).count 1 = (infSlice altFinTwo i m).count 1 + 1 := by
  rw [infSlice_add, List.count_append, count_one_infSlice_altFinTwo_two]

private lemma count_one_infSlice_altFinTwo_even (i k : ℕ) :
    (infSlice altFinTwo i (2 * k)).count 1 = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, count_one_infSlice_altFinTwo_add_two, ih]

private lemma count_one_infSlice_altFinTwo_odd (i k : ℕ) :
    (infSlice altFinTwo i (2 * k + 1)).count 1 = k + if i % 2 = 1 then 1 else 0 := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, infSlice_one, List.count_singleton, beq_iff_eq,
      altFinTwo, Fin.ext_iff, Fin.val_ofNat, Fin.val_one]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, count_one_infSlice_altFinTwo_add_two, ih]
    omega

/-- Positive witness: at every even length `2 * k`, the alternating binary word
`fun n : ℕ ↦ Fin.ofNat 2 n` has abelian complexity `1`. -/
theorem oneSidedAbelianComplexity_alternating_even (k : ℕ) :
    oneSidedAbelianComplexity (fun n : ℕ ↦ Fin.ofNat 2 n) (2 * k) = 1 := by
  change oneSidedAbelianComplexity altFinTwo (2 * k) = 1
  have hM : IsGreatest
      ((fun u : List (Fin 2) ↦ u.count 1) '' oneSidedLanguageOfLength altFinTwo (2 * k)) k :=
    ⟨⟨infSlice altFinTwo 0 (2 * k), mem_oneSidedLanguageOfLength_iff.mpr ⟨0, rfl⟩,
        count_one_infSlice_altFinTwo_even 0 k⟩, by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact (count_one_infSlice_altFinTwo_even i k).le⟩
  have hL : IsLeast
      ((fun u : List (Fin 2) ↦ u.count 1) '' oneSidedLanguageOfLength altFinTwo (2 * k)) k :=
    ⟨⟨infSlice altFinTwo 0 (2 * k), mem_oneSidedLanguageOfLength_iff.mpr ⟨0, rfl⟩,
        count_one_infSlice_altFinTwo_even 0 k⟩, by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact (count_one_infSlice_altFinTwo_even i k).ge⟩
  rw [oneSidedAbelianComplexity_finTwo_eq_of_isGreatest_isLeast altFinTwo hM hL, Nat.sub_self]

/-- Positive witness: at every odd length `2 * k + 1`, the alternating binary word
`fun n : ℕ ↦ Fin.ofNat 2 n` has abelian complexity `2`. -/
theorem oneSidedAbelianComplexity_alternating_odd (k : ℕ) :
    oneSidedAbelianComplexity (fun n : ℕ ↦ Fin.ofNat 2 n) (2 * k + 1) = 2 := by
  change oneSidedAbelianComplexity altFinTwo (2 * k + 1) = 2
  have hM : IsGreatest
      ((fun u : List (Fin 2) ↦ u.count 1) '' oneSidedLanguageOfLength altFinTwo (2 * k + 1))
      (k + 1) :=
    ⟨⟨infSlice altFinTwo 1 (2 * k + 1), mem_oneSidedLanguageOfLength_iff.mpr ⟨1, rfl⟩, by
        simp [count_one_infSlice_altFinTwo_odd]⟩, by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      dsimp only
      rw [count_one_infSlice_altFinTwo_odd]
      split_ifs <;> omega⟩
  have hL : IsLeast
      ((fun u : List (Fin 2) ↦ u.count 1) '' oneSidedLanguageOfLength altFinTwo (2 * k + 1)) k :=
    ⟨⟨infSlice altFinTwo 0 (2 * k + 1), mem_oneSidedLanguageOfLength_iff.mpr ⟨0, rfl⟩, by
        simp [count_one_infSlice_altFinTwo_odd]⟩, by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      dsimp only
      rw [count_one_infSlice_altFinTwo_odd]
      omega⟩
  rw [oneSidedAbelianComplexity_finTwo_eq_of_isGreatest_isLeast altFinTwo hM hL]
  omega

private def modThreeZMod (n : ℕ) : ZMod 3 := (n : ZMod 3)

private lemma infSlice_modThreeZMod_two (i : ℕ) :
    infSlice modThreeZMod i 2 =
      [([0, 1] : List (ZMod 3)), [1, 2], [2, 0]][i % 3]'(by simp; omega) := by
  have hi2 : infSlice modThreeZMod i 2 = [modThreeZMod i, modThreeZMod (i + 1)] := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    rw [length_infSlice] at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp
  have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
  have hper : ∀ m : ℕ, modThreeZMod m = modThreeZMod (m % 3) := fun m ↦ by
    simp only [modThreeZMod]
    have hdiv : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
    conv_lhs => rw [hdiv, Nat.cast_add, Nat.cast_mul, h3, zero_mul, zero_add]
  have hi1 : (i + 1) % 3 = (i % 3 + 1) % 3 := Nat.add_mod i 1 3
  rw [hi2, hper i, hper (i + 1), hi1]
  rcases (show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega) with h | h | h <;>
    simp only [h] <;> rfl

private lemma oneSidedLanguageOfLength_modThreeZMod_two :
    oneSidedLanguageOfLength modThreeZMod 2 = {([0, 1] : List (ZMod 3)), [1, 2], [2, 0]} := by
  ext u
  rw [mem_oneSidedLanguageOfLength_iff]
  constructor
  · rintro ⟨i, rfl⟩
    rw [infSlice_modThreeZMod_two]
    have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hmod with h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, infSlice_modThreeZMod_two 0⟩
    · exact ⟨1, infSlice_modThreeZMod_two 1⟩
    · exact ⟨2, infSlice_modThreeZMod_two 2⟩

/-- Sharpness witness: over `ZMod 3` (`Fintype.card (ZMod 3) = 3 ≠ 2`), the period-`3` word
`fun n : ℕ ↦ (n : ZMod 3)` has length-`2` abelian complexity `3`. -/
theorem oneSidedAbelianComplexity_zmod3_two :
    oneSidedAbelianComplexity (fun n : ℕ ↦ (n : ZMod 3)) 2 = 3 := by
  change oneSidedAbelianComplexity modThreeZMod 2 = 3
  let v₀ : ZMod 3 →₀ ℕ := ([0, 1] : List (ZMod 3)).abelianVector
  let v₁ : ZMod 3 →₀ ℕ := ([1, 2] : List (ZMod 3)).abelianVector
  let v₂ : ZMod 3 →₀ ℕ := ([2, 0] : List (ZMod 3)).abelianVector
  have hset : oneSidedAbelianVectors modThreeZMod 2 = {v₀, v₁, v₂} := by
    rw [oneSidedAbelianVectors_def, oneSidedLanguageOfLength_modThreeZMod_two]
    ext v
    simp [v₀, v₁, v₂]
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have hv01 : v₀ ≠ v₁ := fun h ↦ by
    have hv := congrArg (fun f : ZMod 3 →₀ ℕ ↦ f 2) h
    simp [v₀, v₁, h02, h12] at hv
  have hv02 : v₀ ≠ v₂ := fun h ↦ by
    have hv := congrArg (fun f : ZMod 3 →₀ ℕ ↦ f 2) h
    simp [v₀, v₂, h02, h12] at hv
  have hv12 : v₁ ≠ v₂ := fun h ↦ by
    have hv := congrArg (fun f : ZMod 3 →₀ ℕ ↦ f 0) h
    simp [v₁, v₂, h20] at hv
  have hnot0 : v₀ ∉ ({v₁, v₂} : Set (ZMod 3 →₀ ℕ)) := by
    simp [hv01, hv02]
  have hnot1 : v₁ ∉ ({v₂} : Set (ZMod 3 →₀ ℕ)) := by
    simp [hv12]
  rw [oneSidedAbelianComplexity_def, hset, Set.ncard_insert_of_notMem hnot0,
    Set.ncard_insert_of_notMem hnot1, Set.ncard_singleton]

private lemma image_count_modThreeZMod_two (a : ZMod 3) :
    (fun u : List (ZMod 3) ↦ u.count a) '' oneSidedLanguageOfLength modThreeZMod 2 = {0, 1} := by
  rw [oneSidedLanguageOfLength_modThreeZMod_two]
  ext k
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  have ha : a.val < 3 := ZMod.val_lt a
  have hval : (a.val : ZMod 3) = a := ZMod.natCast_zmod_val a
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by
    rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 by omega) with h | h | h
    · left; rw [← hval, h, Nat.cast_zero]
    · right; left; rw [← hval, h, Nat.cast_one]
    · right; right; rw [← hval, h]; rfl
  constructor
  · rintro ⟨u, rfl | rfl | rfl, rfl⟩ <;> rcases ha_cases with rfl | rfl | rfl <;> decide
  · rintro (rfl | rfl) <;> rcases ha_cases with rfl | rfl | rfl
    · exact ⟨[1, 2], Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨[2, 0], Or.inr (Or.inr rfl), by decide⟩
    · exact ⟨[0, 1], Or.inl rfl, by decide⟩
    · exact ⟨[0, 1], Or.inl rfl, by decide⟩
    · exact ⟨[0, 1], Or.inl rfl, by decide⟩
    · exact ⟨[1, 2], Or.inr (Or.inl rfl), by decide⟩

/-- Explicit refutation of the binary abelian complexity formula over `ZMod 3`: for
`w := fun n : ℕ ↦ (n : ZMod 3)` and every letter `a : ZMod 3`,
`oneSidedMaxLetterCount w a 2 = 1` and `oneSidedMinLetterCount w a 2 = 0`, so
`oneSidedAbelianComplexity w 2 = 3 ≠ 2 = oneSidedMaxLetterCount w a 2 -`
`oneSidedMinLetterCount w a 2 + 1`. -/
theorem not_oneSidedAbelianComplexity_eq_max_sub_min_add_one_zmod3 (a : ZMod 3) :
    oneSidedAbelianComplexity (fun n : ℕ ↦ (n : ZMod 3)) 2 ≠
      oneSidedMaxLetterCount (fun n : ℕ ↦ (n : ZMod 3)) a 2 -
        oneSidedMinLetterCount (fun n : ℕ ↦ (n : ZMod 3)) a 2 + 1 := by
  have h3 : oneSidedAbelianComplexity modThreeZMod 2 = 3 := oneSidedAbelianComplexity_zmod3_two
  change oneSidedAbelianComplexity modThreeZMod 2 ≠
    oneSidedMaxLetterCount modThreeZMod a 2 - oneSidedMinLetterCount modThreeZMod a 2 + 1
  have himg := image_count_modThreeZMod_two a
  have hM_greatest : IsGreatest ({0, 1} : Set ℕ) 1 :=
    ⟨by simp, by rintro x (rfl | rfl) <;> omega⟩
  have hL_least : IsLeast ({0, 1} : Set ℕ) 0 :=
    ⟨by simp, by rintro x (rfl | rfl) <;> omega⟩
  have hM : oneSidedMaxLetterCount modThreeZMod a 2 = 1 := by
    rw [oneSidedMaxLetterCount_def, himg]
    exact hM_greatest.csSup_eq
  have hL : oneSidedMinLetterCount modThreeZMod a 2 = 0 := by
    rw [oneSidedMinLetterCount_def, himg]
    exact hL_least.csInf_eq
  rw [h3, hM, hL]
  decide

end Witnesses

end

end InfiniteWord
