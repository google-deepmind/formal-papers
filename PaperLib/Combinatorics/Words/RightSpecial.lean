module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov

/-!
# Right-Special Factors, Cassaigne's Complexity Difference Formula, and Higher-Block Complexity

This module develops right extensions and right-special factors of one-sided (`ℕ → α`) and
bi-infinite (`ℤ → α`) words, Cassaigne's first-difference formula for subword complexity together
with general lower/upper bounds and exact out-degree-`2` / binary specializations, invariance of
subword complexity and right-special counts under injective alphabet codings, and the exact shift
laws for subword complexity, right-extension cardinalities, and right-special factor counts under
`N`-th higher-block recodings (`SymbolicDynamics.FullShift.higherBlockMap` and
`SymbolicDynamics.FullShift.twoSidedHigherBlockMap`).

## Main declarations

* `InfiniteWord.rightExtensions`, `InfiniteWord.IsRightSpecial`,
  `InfiniteWord.rightSpecialFactorsOfLength`, `InfiniteWord.rightSpecialCount`:
  right-extension sets, right-special factor predicate, length-`n` right-special factor sets, and
  right-special factor counts for `w : ℕ → α`, with suffix heredity
  `InfiniteWord.IsRightSpecial.of_isSuffix`.
* `InfiniteWord.oneSidedComplexity_succ_eq_sum_sub_one`,
  `InfiniteWord.oneSidedComplexity_succ_eq_sum_rightSpecial_sub_one`,
  `InfiniteWord.oneSidedComplexity_add_rightSpecialCount_le`,
  `InfiniteWord.oneSidedComplexity_succ_le_add_mul_rightSpecialCount`,
  `InfiniteWord.oneSidedComplexity_succ_eq_add_rightSpecialCount_of_ncard_le_two`,
  `InfiniteWord.oneSidedComplexity_succ_eq_add_rightSpecialCount_of_card_le_two`,
  `InfiniteWord.oneSidedComplexity_succ_bool`:
  Cassaigne's first-difference formula, general finite-alphabet bounds, exact out-degree-`2` step
  identity, and binary specializations.
* `InfiniteWord.biRightExtensions`, `InfiniteWord.IsBiRightSpecial`,
  `InfiniteWord.biRightSpecialFactorsOfLength`, `InfiniteWord.biRightSpecialCount`,
  `InfiniteWord.biComplexity_succ_eq_add_biRightSpecialCount_of_ncard_le_two`,
  `InfiniteWord.biComplexity_succ_bool`:
  bi-infinite counterparts for `w : ℤ → α`.
* `InfiniteWord.oneSidedComplexity_comp_of_injective`,
  `InfiniteWord.ncard_rightExtensions_map_of_injective`,
  `InfiniteWord.isRightSpecial_map_iff_of_injective`,
  `InfiniteWord.rightSpecialCount_comp_of_injective`:
  unconditional invariance under injective letter codings `f : α → β`.
* `InfiniteWord.higherBlockDecode`, `InfiniteWord.oneSidedComplexity_higherBlockMap`,
  `InfiniteWord.ncard_rightExtensions_higherBlockMap`,
  `InfiniteWord.ncard_rightExtensions_higherBlockMap_le_two`,
  `InfiniteWord.isRightSpecial_higherBlockMap_iff`,
  `InfiniteWord.rightSpecialCount_higherBlockMap`,
  `InfiniteWord.biComplexity_twoSidedHigherBlockMap`,
  `InfiniteWord.biRightSpecialCount_twoSidedHigherBlockMap`:
  explicit higher-block factor decoding and exact `N`-block shift identities for subword complexity,
  right extensions, and right-special counts.
* `InfiniteWord.oneSidedComplexity_higherBlockMap_zero_ne`,
  `InfiniteWord.oneSidedComplexity_higherBlockMap_blockZero_ne`,
  `InfiniteWord.oneSidedComplexity_ternaryBranchWord_two_gt`:
  concrete hypothesis-sharpness and non-vacuity witnesses.

## References

* Natalie Priebe Frank, May Mei, Kitty Yang, *(Don't) Mind the Gap*, arXiv:2504.00184 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace InfiniteWord

/-! ### Shared Private Helpers -/

section Helpers

private lemma append_singleton_inj {α : Type*} {u₁ u₂ : List α} {a₁ a₂ : α}
    (h : u₁ ++ [a₁] = u₂ ++ [a₂]) : u₁ = u₂ ∧ a₁ = a₂ := by
  have hlen : u₁.length = u₂.length := by
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_singleton] at hl; omega
  exact ⟨(List.append_inj h hlen).1, List.singleton_injective (List.append_inj h hlen).2⟩

private lemma list_split_last {α : Type*} {v : List α} {m : ℕ} (hv : v.length = m + 1) :
    ∃ u : List α, ∃ a : α, u.length = m ∧ u ++ [a] = v := by
  refine ⟨v.take m, v[m]'(by omega), by simp [hv], ?_⟩
  have hdrop : v.drop m = [v[m]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  calc v.take m ++ [v[m]'(by omega)] = v.take m ++ v.drop m := by rw [hdrop]
    _ = v := List.take_append_drop m v

private lemma ext_map_of_injective_aux {α β : Type*} {f : α → β} {Fα : Set (List α)}
    {Fβ : Set (List β)} (hF : Fβ = List.map f '' Fα) (hf : Function.Injective f) (u : List α) :
    {b : β | u.map f ++ [b] ∈ Fβ} = f '' {a : α | u ++ [a] ∈ Fα} := by
  ext b
  simp only [Set.mem_ofPred_eq, hF, Set.mem_image]
  constructor
  · rintro ⟨v, hv, hmap⟩
    have hvlen : v.length = u.length + 1 := by simpa using congrArg List.length hmap
    obtain ⟨u', a, _, rfl⟩ := list_split_last hvlen
    rw [List.map_append, List.map_singleton] at hmap
    obtain ⟨hu', hfa⟩ := append_singleton_inj hmap
    have rfl_u : u' = u := (List.map_injective_iff.mpr hf) hu'
    exact ⟨a, rfl_u ▸ hv, hfa⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨u ++ [a], ha, by rw [List.map_append, List.map_singleton]⟩

private lemma exists_ne_mem_iff_of_bijOn {α β : Type*} {f : α → β} {S : Set α} {T : Set β}
    (hbij : Set.BijOn f S T) :
    (∃ x y : α, x ≠ y ∧ x ∈ S ∧ y ∈ S) ↔ ∃ u v : β, u ≠ v ∧ u ∈ T ∧ v ∈ T := by
  simp only [← hbij.image_eq, Set.mem_image]
  exact ⟨fun ⟨x, y, hne, hx, hy⟩ ↦ ⟨f x, f y, fun h ↦ hne (hbij.injOn hx hy h),
      ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩,
    fun ⟨_, _, hne, ⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩ ↦
      ⟨x, y, fun h ↦ hne (hfx ▸ hfy ▸ congrArg f h), hx, hy⟩⟩

private lemma ncard_succ_eq_finset_sum_aux {α : Type*} [Finite α] {L₀ L₁ : Set (List α)}
    {E : List α → Set α} (hL₀ : L₀.Finite) (hL₁ : L₁.Finite)
    (hsplit : ∀ v, v ∈ L₁ ↔ ∃ u ∈ L₀, ∃ a ∈ E u, u ++ [a] = v)
    (hne : ∀ u ∈ L₀, 1 ≤ (E u).ncard) :
    L₁.ncard = L₀.ncard + ∑ u ∈ hL₀.toFinset, ((E u).ncard - 1) := by
  classical
  let fib : List α → Finset (List α) := fun u ↦
    (Set.toFinite (E u)).toFinset.image fun a ↦ u ++ [a]
  have hbi : hL₀.toFinset.biUnion fib = hL₁.toFinset := by
    ext v; simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, fib, Finset.mem_image, hsplit]
  have hdisj : (hL₀.toFinset : Set (List α)).PairwiseDisjoint fib := fun u₁ _ u₂ _ hne_u ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      rcases Finset.mem_image.mp hv₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨a₂, _, heq⟩
      exact hne_u (append_singleton_inj heq.symm).1
  have hcard : ∀ u : List α, (fib u).card = (E u).ncard := fun u ↦ by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (append_singleton_inj h).2,
      ← Set.ncard_eq_toFinset_card (E u) (Set.toFinite (E u))]
  rw [Set.ncard_eq_toFinset_card L₁ hL₁, ← hbi, Finset.card_biUnion hdisj,
    Set.ncard_eq_toFinset_card L₀ hL₀]
  have hsum : ∑ u ∈ hL₀.toFinset, (fib u).card =
      ∑ u ∈ hL₀.toFinset, (1 + ((E u).ncard - 1)) :=
    Finset.sum_congr rfl fun u hu ↦ by
      rw [hcard u]; have := hne u (hL₀.mem_toFinset.mp hu); omega
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]

private lemma finset_sum_sub_one_eq_special_aux {α : Type*} {L₀ RS : Set (List α)}
    {E : List α → Set α} (hL₀ : L₀.Finite) (hRS : RS.Finite)
    (hsub : RS ⊆ L₀) (hnot : ∀ u ∈ L₀, u ∉ RS → (E u).ncard = 1) :
    ∑ u ∈ hL₀.toFinset, ((E u).ncard - 1) = ∑ u ∈ hRS.toFinset, ((E u).ncard - 1) := by
  classical
  refine (Finset.sum_subset (fun u hu ↦ hL₀.mem_toFinset.mpr (hsub (hRS.mem_toFinset.mp hu)))
    fun u hu hnot_mem ↦ ?_).symm
  have := hnot u (hL₀.mem_toFinset.mp hu) fun hrs ↦ hnot_mem (hRS.mem_toFinset.mpr hrs); omega

private lemma finset_sum_eq_tsum_subtype {β : Type*} {S : Set β} (hS : S.Finite) (f : β → ℕ) :
    ∑ u ∈ hS.toFinset, f u = ∑' u : S, f u.val := by
  classical
  let _ : Fintype S := hS.fintype
  rw [tsum_fintype, Finset.sum_subtype hS.toFinset (fun _ ↦ hS.mem_toFinset) f]

private lemma card_le_finset_sum_sub_one {α : Type*} {RS : Set (List α)} {E : List α → Set α}
    (hRS : RS.Finite) (hspec : ∀ u ∈ RS, 2 ≤ (E u).ncard) :
    RS.ncard ≤ ∑ u ∈ hRS.toFinset, ((E u).ncard - 1) := by
  rw [Set.ncard_eq_toFinset_card RS hRS]
  have hle : ∑ _u ∈ hRS.toFinset, 1 ≤ ∑ u ∈ hRS.toFinset, ((E u).ncard - 1) :=
    Finset.sum_le_sum fun u hu ↦ by have := hspec u (hRS.mem_toFinset.mp hu); omega
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using hle

private lemma finset_sum_sub_one_le_mul_card {α : Type*} [Fintype α] {RS : Set (List α)}
    {E : List α → Set α} (hRS : RS.Finite) (hle : ∀ u, (E u).ncard ≤ Fintype.card α) :
    ∑ u ∈ hRS.toFinset, ((E u).ncard - 1) ≤ (Fintype.card α - 1) * RS.ncard := by
  rw [Set.ncard_eq_toFinset_card RS hRS]
  have hsum : ∑ u ∈ hRS.toFinset, ((E u).ncard - 1) ≤ ∑ _u ∈ hRS.toFinset, (Fintype.card α - 1) :=
    Finset.sum_le_sum fun u _ ↦ Nat.sub_le_sub_right (hle u) 1
  simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using hsum

private lemma finset_sum_sub_one_eq_card_of_le_two {α : Type*} {RS : Set (List α)}
    {E : List α → Set α} (hRS : RS.Finite) (hspec : ∀ u ∈ RS, 2 ≤ (E u).ncard)
    (hdeg : ∀ u ∈ RS, (E u).ncard ≤ 2) :
    ∑ u ∈ hRS.toFinset, ((E u).ncard - 1) = RS.ncard := by
  rw [Set.ncard_eq_toFinset_card RS hRS]
  have hsum : ∑ u ∈ hRS.toFinset, ((E u).ncard - 1) = ∑ _u ∈ hRS.toFinset, 1 :=
    Finset.sum_congr rfl fun u hu ↦ by
      have hmem := hRS.mem_toFinset.mp hu
      have := hspec u hmem; have := hdeg u hmem; omega
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using hsum

end Helpers

/-! ### 1. One-Sided Right Extensions and Right-Special Factors -/

section OneSidedRightSpecial

variable {α : Type*}

/-- Every infix of a factor of a one-sided infinite word `w : ℕ → α` is again a factor of `w`. -/
theorem mem_oneSidedWordFactors_of_isInfix {w : ℕ → α} {u v : List α}
    (hinf : v <:+: u) (hu : u ∈ oneSidedWordFactors w) : v ∈ oneSidedWordFactors w := by
  obtain ⟨s, t, rfl⟩ := hinf; obtain ⟨i, hi⟩ := mem_oneSidedWordFactors_iff.mp hu
  rw [mem_oneSidedWordFactors_iff]; refine ⟨i + s.length, ?_⟩
  have hslice : ((infSlice w i (s ++ v ++ t).length).drop s.length).take v.length =
      infSlice w (i + s.length) v.length := by
    rw [infSlice_drop, infSlice_take, Nat.min_eq_left (by simp)]
  have hlist : (((s ++ v ++ t).drop s.length).take v.length) = v := by
    rw [List.append_assoc, List.drop_left, List.take_left]
  exact hslice.symm.trans ((congrArg (fun l ↦ (l.drop s.length).take v.length) hi).trans hlist)

/-- Right extensions `{a : α | u ++ [a] ∈ oneSidedWordFactors w}` of a finite word `u` in a
one-sided infinite word `w : ℕ → α`. -/
def rightExtensions (w : ℕ → α) (u : List α) : Set α :=
  {a : α | u ++ [a] ∈ oneSidedWordFactors w}

theorem rightExtensions_def (w : ℕ → α) (u : List α) :
    rightExtensions w u = {a : α | u ++ [a] ∈ oneSidedWordFactors w} := rfl

@[simp, grind =] theorem mem_rightExtensions_iff {w : ℕ → α} {u : List α} {a : α} :
    a ∈ rightExtensions w u ↔ u ++ [a] ∈ oneSidedWordFactors w := Iff.rfl

/-- Over a finite alphabet, `rightExtensions w u` is finite. -/
theorem rightExtensions_finite [Finite α] (w : ℕ → α) (u : List α) :
    (rightExtensions w u).Finite := Set.toFinite _

/-- A finite word `u` admits at least one right extension in `w : ℕ → α` if and only if `u` is a
factor of `w`. -/
theorem nonempty_rightExtensions_iff {w : ℕ → α} {u : List α} :
    (rightExtensions w u).Nonempty ↔ u ∈ oneSidedWordFactors w := by
  refine ⟨fun ⟨a, ha⟩ ↦ mem_oneSidedWordFactors_of_isInfix ⟨[], [a], by simp⟩
      (mem_rightExtensions_iff.mp ha), fun hu ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_oneSidedWordFactors_iff.mp hu
  refine ⟨w (i + u.length), ?_⟩
  rw [mem_rightExtensions_iff, mem_oneSidedWordFactors_iff]
  exact ⟨i, by rw [List.length_append, List.length_singleton, infSlice_add w i u.length 1, hi,
    infSlice_one]⟩

/-- Every factor `u` of `w : ℕ → α` over a finite alphabet has at least one right extension. -/
theorem one_le_ncard_rightExtensions [Finite α] {w : ℕ → α} {u : List α}
    (hu : u ∈ oneSidedWordFactors w) : 1 ≤ (rightExtensions w u).ncard :=
  Nat.succ_le_of_lt ((Set.ncard_pos (rightExtensions_finite w u)).mpr
    (nonempty_rightExtensions_iff.mpr hu))

/-- Over a `Fintype` alphabet `α`, `rightExtensions w u` has cardinality at most
`Fintype.card α`. -/
theorem ncard_rightExtensions_le_card [Fintype α] (w : ℕ → α) (u : List α) :
    (rightExtensions w u).ncard ≤ Fintype.card α :=
  (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

/-- Right extensions are contravariant with respect to the suffix relation: every right extension
of `u` is also a right extension of any suffix `v <:+ u`. -/
theorem rightExtensions_subset_of_isSuffix (w : ℕ → α) {u v : List α} (hsuf : v <:+ u) :
    rightExtensions w u ⊆ rightExtensions w v := by
  obtain ⟨t, rfl⟩ := hsuf
  exact fun a ha ↦ mem_rightExtensions_iff.mpr <|
    mem_oneSidedWordFactors_of_isInfix ⟨t, [], by simp [List.append_assoc]⟩
      (mem_rightExtensions_iff.mp ha)

/-- A finite word `u` is right-special in `w : ℕ → α` if there exist two distinct letters
`a ≠ b` such that both `u ++ [a]` and `u ++ [b]` occur as factors of `w`. -/
def IsRightSpecial (w : ℕ → α) (u : List α) : Prop :=
  ∃ a b : α, a ≠ b ∧ u ++ [a] ∈ oneSidedWordFactors w ∧ u ++ [b] ∈ oneSidedWordFactors w

theorem isRightSpecial_def (w : ℕ → α) (u : List α) : IsRightSpecial w u =
    ∃ a b : α, a ≠ b ∧ u ++ [a] ∈ oneSidedWordFactors w ∧ u ++ [b] ∈ oneSidedWordFactors w := rfl

@[simp, grind =] theorem isRightSpecial_iff {w : ℕ → α} {u : List α} : IsRightSpecial w u ↔
    ∃ a b : α, a ≠ b ∧ u ++ [a] ∈ oneSidedWordFactors w ∧ u ++ [b] ∈ oneSidedWordFactors w :=
  Iff.rfl

/-- Every right-special word of `w : ℕ → α` is itself a factor of `w`. -/
theorem IsRightSpecial.mem_oneSidedWordFactors {w : ℕ → α} {u : List α}
    (hu : IsRightSpecial w u) : u ∈ oneSidedWordFactors w := by
  obtain ⟨a, _, _, ha, _⟩ := isRightSpecial_iff.mp hu
  exact nonempty_rightExtensions_iff.mp ⟨a, mem_rightExtensions_iff.mpr ha⟩

/-- Over a finite alphabet, `u` is right-special in `w` iff `2 ≤ (rightExtensions w u).ncard`. -/
theorem isRightSpecial_iff_two_le_ncard [Finite α] {w : ℕ → α} {u : List α} :
    IsRightSpecial w u ↔ 2 ≤ (rightExtensions w u).ncard := by
  rw [Nat.succ_le_iff, Set.one_lt_ncard_iff (rightExtensions_finite w u), isRightSpecial_iff]
  exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ⟨a, b, mem_rightExtensions_iff.mpr ha,
      mem_rightExtensions_iff.mpr hb, hab⟩,
    fun ⟨a, b, ha, hb, hab⟩ ↦ ⟨a, b, hab, mem_rightExtensions_iff.mp ha,
      mem_rightExtensions_iff.mp hb⟩⟩

/-- Every suffix of a right-special factor of `w : ℕ → α` is right-special in `w`. -/
theorem IsRightSpecial.of_isSuffix {w : ℕ → α} {u v : List α} (hsuf : v <:+ u)
    (hu : IsRightSpecial w u) : IsRightSpecial w v := by
  obtain ⟨a, b, hab, ha, hb⟩ := isRightSpecial_iff.mp hu
  have hsub := rightExtensions_subset_of_isSuffix w hsuf
  exact isRightSpecial_iff.mpr ⟨a, b, hab,
    mem_rightExtensions_iff.mp (hsub (mem_rightExtensions_iff.mpr ha)),
    mem_rightExtensions_iff.mp (hsub (mem_rightExtensions_iff.mpr hb))⟩

/-- The set of length-`n` right-special factors of `w : ℕ → α`. -/
def rightSpecialFactorsOfLength (w : ℕ → α) (n : ℕ) : Set (List α) :=
  {u ∈ oneSidedLanguageOfLength w n | IsRightSpecial w u}

theorem rightSpecialFactorsOfLength_def (w : ℕ → α) (n : ℕ) :
    rightSpecialFactorsOfLength w n = {u ∈ oneSidedLanguageOfLength w n | IsRightSpecial w u} := rfl

@[simp, grind =] theorem mem_rightSpecialFactorsOfLength_iff {w : ℕ → α} {n : ℕ} {u : List α} :
    u ∈ rightSpecialFactorsOfLength w n ↔ u ∈ oneSidedLanguageOfLength w n ∧ IsRightSpecial w u :=
  Iff.rfl

/-- Characterization of `rightSpecialFactorsOfLength w n` by word length and `IsRightSpecial`. -/
theorem mem_rightSpecialFactorsOfLength_iff_length {w : ℕ → α} {n : ℕ} {u : List α} :
    u ∈ rightSpecialFactorsOfLength w n ↔ u.length = n ∧ IsRightSpecial w u := by
  rw [mem_rightSpecialFactorsOfLength_iff]
  refine ⟨fun ⟨hu, hrs⟩ ↦ ⟨length_eq_of_mem_oneSidedLanguageOfLength hu, hrs⟩, fun ⟨hlen, hrs⟩ ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_oneSidedWordFactors_iff.mp hrs.mem_oneSidedWordFactors
  exact ⟨mem_oneSidedLanguageOfLength_iff.mpr ⟨i, hlen ▸ hi⟩, hrs⟩

/-- Every right-special factor of length `n` lies in `oneSidedLanguageOfLength w n`. -/
theorem rightSpecialFactorsOfLength_subset (w : ℕ → α) (n : ℕ) :
    rightSpecialFactorsOfLength w n ⊆ oneSidedLanguageOfLength w n :=
  fun _ h ↦ (mem_rightSpecialFactorsOfLength_iff.mp h).1

/-- Over a finite alphabet, `rightSpecialFactorsOfLength w n` is finite. -/
theorem rightSpecialFactorsOfLength_finite [Finite α] (w : ℕ → α) (n : ℕ) :
    (rightSpecialFactorsOfLength w n).Finite :=
  (oneSidedLanguageOfLength_finite w n).subset (rightSpecialFactorsOfLength_subset w n)

/-- Number `s_w(n)` of right-special factors of length `n` in `w : ℕ → α`. -/
noncomputable def rightSpecialCount (w : ℕ → α) (n : ℕ) : ℕ :=
  (rightSpecialFactorsOfLength w n).ncard

theorem rightSpecialCount_def (w : ℕ → α) (n : ℕ) :
    rightSpecialCount w n = (rightSpecialFactorsOfLength w n).ncard := rfl

/-- Over a finite alphabet, `rightSpecialCount w n ≤ oneSidedComplexity w n`. -/
theorem rightSpecialCount_le_oneSidedComplexity [Finite α] (w : ℕ → α) (n : ℕ) :
    rightSpecialCount w n ≤ oneSidedComplexity w n := by
  rw [rightSpecialCount_def, oneSidedComplexity_def]
  exact Set.ncard_le_ncard (rightSpecialFactorsOfLength_subset w n)
    (oneSidedLanguageOfLength_finite w n)

end OneSidedRightSpecial

/-! ### 2. Cassaigne's Complexity First-Difference Formula and Bounds -/

section OneSidedCassaigne

variable {α : Type*}

/-- Every length-`(n + 1)` factor of `w : ℕ → α` decomposes uniquely as `u ++ [a]` for a
length-`n` factor `u` and a right extension `a ∈ rightExtensions w u`. -/
theorem mem_oneSidedLanguageOfLength_succ_iff {w : ℕ → α} {n : ℕ} {v : List α} :
    v ∈ oneSidedLanguageOfLength w (n + 1) ↔
      ∃ u ∈ oneSidedLanguageOfLength w n, ∃ a ∈ rightExtensions w u, u ++ [a] = v := by
  constructor
  · intro hv; obtain ⟨i, rfl⟩ := mem_oneSidedLanguageOfLength_iff.mp hv
    have hsplit : infSlice w i (n + 1) = infSlice w i n ++ [w (i + n)] := by
      rw [infSlice_add w i n 1, infSlice_one]
    refine ⟨infSlice w i n, mem_oneSidedLanguageOfLength_iff.mpr ⟨i, rfl⟩, w (i + n), ?_,
      hsplit.symm⟩
    rw [mem_rightExtensions_iff, mem_oneSidedWordFactors_iff]
    exact ⟨i, by rw [List.length_append, length_infSlice, List.length_singleton, hsplit]⟩
  · rintro ⟨u, hu, a, ha, rfl⟩
    have hlen : u.length = n := length_eq_of_mem_oneSidedLanguageOfLength hu
    obtain ⟨i, hi⟩ := mem_oneSidedWordFactors_iff.mp (mem_rightExtensions_iff.mp ha)
    rw [List.length_append, hlen, List.length_singleton] at hi
    exact mem_oneSidedLanguageOfLength_iff.mpr ⟨i, hi⟩

private lemma mem_oneSidedWordFactors_of_mem_language {w : ℕ → α} {n : ℕ} {u : List α}
    (hu : u ∈ oneSidedLanguageOfLength w n) : u ∈ oneSidedWordFactors w := by
  have hlen := length_eq_of_mem_oneSidedLanguageOfLength hu
  obtain ⟨i, hi⟩ := mem_oneSidedLanguageOfLength_iff.mp hu
  exact mem_oneSidedWordFactors_iff.mpr ⟨i, hlen.symm ▸ hi⟩

private lemma oneSidedComplexity_succ_eq_finset_sum_special [Finite α] (w : ℕ → α) (n : ℕ) :
    oneSidedComplexity w (n + 1) = oneSidedComplexity w n +
      ∑ u ∈ (rightSpecialFactorsOfLength_finite w n).toFinset,
        ((rightExtensions w u).ncard - 1) := by
  have hL₀ := oneSidedLanguageOfLength_finite w n
  have hL₁ := oneSidedLanguageOfLength_finite w (n + 1)
  have hRS := rightSpecialFactorsOfLength_finite w n
  rw [oneSidedComplexity_def, oneSidedComplexity_def,
    ncard_succ_eq_finset_sum_aux hL₀ hL₁ (fun _ ↦ mem_oneSidedLanguageOfLength_succ_iff)
      (fun _ hu ↦ one_le_ncard_rightExtensions (mem_oneSidedWordFactors_of_mem_language hu)),
    finset_sum_sub_one_eq_special_aux hL₀ hRS (rightSpecialFactorsOfLength_subset w n)]
  intro u hu hnot
  have h1 := one_le_ncard_rightExtensions (mem_oneSidedWordFactors_of_mem_language hu)
  have hlt : ¬ 2 ≤ (rightExtensions w u).ncard := fun h2 ↦
    hnot (mem_rightSpecialFactorsOfLength_iff.mpr ⟨hu, isRightSpecial_iff_two_le_ncard.mpr h2⟩)
  omega

/-- Cassaigne's complexity step identity over all length-`n` factors:
`p_w(n + 1) = p_w(n) + ∑' u : L_n(w), (|E_w(u)| - 1)`. -/
theorem oneSidedComplexity_succ_eq_sum_sub_one [Finite α] (w : ℕ → α) (n : ℕ) :
    oneSidedComplexity w (n + 1) = oneSidedComplexity w n +
      ∑' u : oneSidedLanguageOfLength w n, ((rightExtensions w u.val).ncard - 1) := by
  have hL₀ := oneSidedLanguageOfLength_finite w n
  rw [oneSidedComplexity_def, oneSidedComplexity_def,
    ncard_succ_eq_finset_sum_aux hL₀ (oneSidedLanguageOfLength_finite w (n + 1))
      (fun _ ↦ mem_oneSidedLanguageOfLength_succ_iff)
      (fun _ hu ↦ one_le_ncard_rightExtensions (mem_oneSidedWordFactors_of_mem_language hu)),
    finset_sum_eq_tsum_subtype hL₀]

/-- Cassaigne's complexity step identity restricted to right-special factors of length `n`:
`p_w(n + 1) = p_w(n) + ∑' u : RS_n(w), (|E_w(u)| - 1)`. -/
theorem oneSidedComplexity_succ_eq_sum_rightSpecial_sub_one [Finite α] (w : ℕ → α) (n : ℕ) :
    oneSidedComplexity w (n + 1) = oneSidedComplexity w n +
      ∑' u : rightSpecialFactorsOfLength w n, ((rightExtensions w u.val).ncard - 1) := by
  rw [oneSidedComplexity_succ_eq_finset_sum_special,
    finset_sum_eq_tsum_subtype (rightSpecialFactorsOfLength_finite w n)]

/-- Forward discrete derivative formulation of Cassaigne's complexity difference formula. -/
theorem discreteDeriv_oneSidedComplexity_eq_sum_rightSpecial [Finite α] (w : ℕ → α) (n : ℕ) :
    discreteDeriv (oneSidedComplexity w) n =
      ∑' u : rightSpecialFactorsOfLength w n, ((rightExtensions w u.val).ncard - 1) := by
  rw [discreteDeriv_apply, oneSidedComplexity_succ_eq_sum_rightSpecial_sub_one,
    Nat.add_sub_cancel_left]

/-- General finite-alphabet lower bound: `p_w(n) + s_w(n) ≤ p_w(n + 1)`. -/
theorem oneSidedComplexity_add_rightSpecialCount_le [Finite α] (w : ℕ → α) (n : ℕ) :
    oneSidedComplexity w n + rightSpecialCount w n ≤ oneSidedComplexity w (n + 1) := by
  rw [oneSidedComplexity_succ_eq_finset_sum_special, rightSpecialCount_def]
  exact Nat.add_le_add_left (card_le_finset_sum_sub_one (rightSpecialFactorsOfLength_finite w n)
    fun _ hu ↦ isRightSpecial_iff_two_le_ncard.mp (mem_rightSpecialFactorsOfLength_iff.mp hu).2) _

/-- General finite-alphabet upper bound: `p_w(n + 1) ≤ p_w(n) + (|α| - 1) * s_w(n)`. -/
theorem oneSidedComplexity_succ_le_add_mul_rightSpecialCount [Fintype α] (w : ℕ → α) (n : ℕ) :
    oneSidedComplexity w (n + 1) ≤
      oneSidedComplexity w n + (Fintype.card α - 1) * rightSpecialCount w n := by
  rw [oneSidedComplexity_succ_eq_finset_sum_special, rightSpecialCount_def]
  exact Nat.add_le_add_left (finset_sum_sub_one_le_mul_card
    (rightSpecialFactorsOfLength_finite w n) (ncard_rightExtensions_le_card w)) _

/-- Exact out-degree-`2` step theorem: whenever every right-special factor of length `n` in `w`
has at most `2` right extensions, `p_w(n + 1) = p_w(n) + s_w(n)`. -/
theorem oneSidedComplexity_succ_eq_add_rightSpecialCount_of_ncard_le_two [Finite α]
    (w : ℕ → α) (n : ℕ)
    (hdeg : ∀ u ∈ rightSpecialFactorsOfLength w n, (rightExtensions w u).ncard ≤ 2) :
    oneSidedComplexity w (n + 1) = oneSidedComplexity w n + rightSpecialCount w n := by
  rw [oneSidedComplexity_succ_eq_finset_sum_special, rightSpecialCount_def,
    finset_sum_sub_one_eq_card_of_le_two (rightSpecialFactorsOfLength_finite w n)
      (fun _ hu ↦ isRightSpecial_iff_two_le_ncard.mp (mem_rightSpecialFactorsOfLength_iff.mp hu).2)
      hdeg]

/-- Exact out-degree-`2` step theorem when every right-special factor of length `n` has
cardinality `2`. -/
theorem oneSidedComplexity_succ_eq_add_rightSpecialCount_of_ncard_eq_two [Finite α]
    (w : ℕ → α) (n : ℕ)
    (hdeg : ∀ u ∈ rightSpecialFactorsOfLength w n, (rightExtensions w u).ncard = 2) :
    oneSidedComplexity w (n + 1) = oneSidedComplexity w n + rightSpecialCount w n :=
  oneSidedComplexity_succ_eq_add_rightSpecialCount_of_ncard_le_two w n fun u hu ↦ (hdeg u hu).le

/-- Binary Cassaigne theorem for alphabets of cardinality at most `2`:
`p_w(n + 1) = p_w(n) + s_w(n)`. -/
theorem oneSidedComplexity_succ_eq_add_rightSpecialCount_of_card_le_two [Fintype α]
    (w : ℕ → α) (n : ℕ) (hα : Fintype.card α ≤ 2) :
    oneSidedComplexity w (n + 1) = oneSidedComplexity w n + rightSpecialCount w n :=
  oneSidedComplexity_succ_eq_add_rightSpecialCount_of_ncard_le_two w n fun u _ ↦
    (ncard_rightExtensions_le_card w u).trans hα

/-- Binary Cassaigne theorem for two-letter alphabets (`Fintype.card α = 2`). -/
theorem oneSidedComplexity_succ_eq_add_rightSpecialCount_of_card_eq_two [Fintype α]
    (w : ℕ → α) (n : ℕ) (hα : Fintype.card α = 2) :
    oneSidedComplexity w (n + 1) = oneSidedComplexity w n + rightSpecialCount w n :=
  oneSidedComplexity_succ_eq_add_rightSpecialCount_of_card_le_two w n hα.le

/-- Binary Cassaigne theorem specialized to `Bool`: `p_w(n + 1) = p_w(n) + s_w(n)`. -/
@[simp]
theorem oneSidedComplexity_succ_bool (w : ℕ → Bool) (n : ℕ) :
    oneSidedComplexity w (n + 1) = oneSidedComplexity w n + rightSpecialCount w n :=
  oneSidedComplexity_succ_eq_add_rightSpecialCount_of_card_eq_two w n Fintype.card_bool

/-- Discrete derivative of binary subword complexity equals `rightSpecialCount`. -/
theorem discreteDeriv_oneSidedComplexity_bool (w : ℕ → Bool) (n : ℕ) :
    discreteDeriv (oneSidedComplexity w) n = rightSpecialCount w n := by
  rw [discreteDeriv_apply, oneSidedComplexity_succ_bool, Nat.add_sub_cancel_left]

end OneSidedCassaigne

/-! ### 3. Bi-Infinite Right Extensions, Right-Special Factors, and Cassaigne's Formula -/

section BiInfiniteRightSpecial

variable {α : Type*}

/-- Every infix of a factor of a bi-infinite word `w : ℤ → α` is again a factor of `w`. -/
theorem mem_biLanguage_of_isInfix {w : ℤ → α} {u v : List α}
    (hinf : v <:+: u) (hu : u ∈ biLanguage w) : v ∈ biLanguage w := by
  obtain ⟨s, t, rfl⟩ := hinf; obtain ⟨i, hi⟩ := mem_biLanguage_iff.mp hu
  rw [mem_biLanguage_iff]; refine ⟨i + (s.length : ℤ), ?_⟩
  have hslice : ((biSlice w i (s ++ v ++ t).length).drop s.length).take v.length =
      biSlice w (i + (s.length : ℤ)) v.length := by
    rw [biSlice_drop, biSlice_take, Nat.min_eq_left (by simp)]
  have hlist : (((s ++ v ++ t).drop s.length).take v.length) = v := by
    rw [List.append_assoc, List.drop_left, List.take_left]
  exact hslice.symm.trans ((congrArg (fun l ↦ (l.drop s.length).take v.length) hi).trans hlist)

/-- Right extensions `{a : α | u ++ [a] ∈ biLanguage w}` of a finite word `u` in a bi-infinite
word `w : ℤ → α`. -/
def biRightExtensions (w : ℤ → α) (u : List α) : Set α := {a : α | u ++ [a] ∈ biLanguage w}

theorem biRightExtensions_def (w : ℤ → α) (u : List α) :
    biRightExtensions w u = {a : α | u ++ [a] ∈ biLanguage w} := rfl

@[simp, grind =] theorem mem_biRightExtensions_iff {w : ℤ → α} {u : List α} {a : α} :
    a ∈ biRightExtensions w u ↔ u ++ [a] ∈ biLanguage w := Iff.rfl

/-- Over a finite alphabet, `biRightExtensions w u` is finite. -/
theorem biRightExtensions_finite [Finite α] (w : ℤ → α) (u : List α) :
    (biRightExtensions w u).Finite := Set.toFinite _

/-- A word `u` has at least one right extension in `w : ℤ → α` iff `u ∈ biLanguage w`. -/
theorem nonempty_biRightExtensions_iff {w : ℤ → α} {u : List α} :
    (biRightExtensions w u).Nonempty ↔ u ∈ biLanguage w := by
  refine ⟨fun ⟨a, ha⟩ ↦ mem_biLanguage_of_isInfix ⟨[], [a], by simp⟩
      (mem_biRightExtensions_iff.mp ha), fun hu ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_biLanguage_iff.mp hu
  refine ⟨w (i + (u.length : ℤ)), ?_⟩
  rw [mem_biRightExtensions_iff, mem_biLanguage_iff]
  exact ⟨i, by rw [List.length_append, List.length_singleton, biSlice_add w i u.length 1, hi,
    biSlice_one]⟩

/-- Every factor `u ∈ biLanguage w` over a finite alphabet has at least one right extension. -/
theorem one_le_ncard_biRightExtensions [Finite α] {w : ℤ → α} {u : List α}
    (hu : u ∈ biLanguage w) : 1 ≤ (biRightExtensions w u).ncard :=
  Nat.succ_le_of_lt ((Set.ncard_pos (biRightExtensions_finite w u)).mpr
    (nonempty_biRightExtensions_iff.mpr hu))

/-- Over a `Fintype` alphabet, `(biRightExtensions w u).ncard ≤ Fintype.card α`. -/
theorem ncard_biRightExtensions_le_card [Fintype α] (w : ℤ → α) (u : List α) :
    (biRightExtensions w u).ncard ≤ Fintype.card α :=
  (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

/-- Contravariance of `biRightExtensions` along suffixes `v <:+ u`. -/
theorem biRightExtensions_subset_of_isSuffix (w : ℤ → α) {u v : List α} (hsuf : v <:+ u) :
    biRightExtensions w u ⊆ biRightExtensions w v := by
  obtain ⟨t, rfl⟩ := hsuf
  exact fun a ha ↦ mem_biRightExtensions_iff.mpr <|
    mem_biLanguage_of_isInfix ⟨t, [], by simp [List.append_assoc]⟩
      (mem_biRightExtensions_iff.mp ha)

/-- A finite word `u` is right-special in `w : ℤ → α` if `u ++ [a]` and `u ++ [b]` belong to
`biLanguage w` for two distinct letters `a ≠ b`. -/
def IsBiRightSpecial (w : ℤ → α) (u : List α) : Prop :=
  ∃ a b : α, a ≠ b ∧ u ++ [a] ∈ biLanguage w ∧ u ++ [b] ∈ biLanguage w

theorem isBiRightSpecial_def (w : ℤ → α) (u : List α) : IsBiRightSpecial w u =
    ∃ a b : α, a ≠ b ∧ u ++ [a] ∈ biLanguage w ∧ u ++ [b] ∈ biLanguage w := rfl

@[simp, grind =] theorem isBiRightSpecial_iff {w : ℤ → α} {u : List α} : IsBiRightSpecial w u ↔
    ∃ a b : α, a ≠ b ∧ u ++ [a] ∈ biLanguage w ∧ u ++ [b] ∈ biLanguage w := Iff.rfl

/-- Every bi-infinite right-special factor belongs to `biLanguage w`. -/
theorem IsBiRightSpecial.mem_biLanguage {w : ℤ → α} {u : List α}
    (hu : IsBiRightSpecial w u) : u ∈ biLanguage w := by
  obtain ⟨a, _, _, ha, _⟩ := isBiRightSpecial_iff.mp hu
  exact nonempty_biRightExtensions_iff.mp ⟨a, mem_biRightExtensions_iff.mpr ha⟩

/-- Over a finite alphabet, `IsBiRightSpecial w u ↔ 2 ≤ (biRightExtensions w u).ncard`. -/
theorem isBiRightSpecial_iff_two_le_ncard [Finite α] {w : ℤ → α} {u : List α} :
    IsBiRightSpecial w u ↔ 2 ≤ (biRightExtensions w u).ncard := by
  rw [Nat.succ_le_iff, Set.one_lt_ncard_iff (biRightExtensions_finite w u), isBiRightSpecial_iff]
  exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ⟨a, b, mem_biRightExtensions_iff.mpr ha,
      mem_biRightExtensions_iff.mpr hb, hab⟩,
    fun ⟨a, b, ha, hb, hab⟩ ↦ ⟨a, b, hab, mem_biRightExtensions_iff.mp ha,
      mem_biRightExtensions_iff.mp hb⟩⟩

/-- Suffix heredity for bi-infinite right-special factors. -/
theorem IsBiRightSpecial.of_isSuffix {w : ℤ → α} {u v : List α} (hsuf : v <:+ u)
    (hu : IsBiRightSpecial w u) : IsBiRightSpecial w v := by
  obtain ⟨a, b, hab, ha, hb⟩ := isBiRightSpecial_iff.mp hu
  have hsub := biRightExtensions_subset_of_isSuffix w hsuf
  exact isBiRightSpecial_iff.mpr ⟨a, b, hab,
    mem_biRightExtensions_iff.mp (hsub (mem_biRightExtensions_iff.mpr ha)),
    mem_biRightExtensions_iff.mp (hsub (mem_biRightExtensions_iff.mpr hb))⟩

/-- The set of length-`n` right-special factors of `w : ℤ → α`. -/
def biRightSpecialFactorsOfLength (w : ℤ → α) (n : ℕ) : Set (List α) :=
  {u ∈ biLanguageOfLength w n | IsBiRightSpecial w u}

theorem biRightSpecialFactorsOfLength_def (w : ℤ → α) (n : ℕ) :
    biRightSpecialFactorsOfLength w n = {u ∈ biLanguageOfLength w n | IsBiRightSpecial w u} := rfl

@[simp, grind =] theorem mem_biRightSpecialFactorsOfLength_iff {w : ℤ → α} {n : ℕ} {u : List α} :
    u ∈ biRightSpecialFactorsOfLength w n ↔ u ∈ biLanguageOfLength w n ∧ IsBiRightSpecial w u :=
  Iff.rfl

/-- Inclusion `biRightSpecialFactorsOfLength w n ⊆ biLanguageOfLength w n`. -/
theorem biRightSpecialFactorsOfLength_subset (w : ℤ → α) (n : ℕ) :
    biRightSpecialFactorsOfLength w n ⊆ biLanguageOfLength w n :=
  fun _ h ↦ (mem_biRightSpecialFactorsOfLength_iff.mp h).1

/-- Over a finite alphabet, `biRightSpecialFactorsOfLength w n` is finite. -/
theorem biRightSpecialFactorsOfLength_finite [Finite α] (w : ℤ → α) (n : ℕ) :
    (biRightSpecialFactorsOfLength w n).Finite :=
  (biLanguageOfLength_finite w n).subset (biRightSpecialFactorsOfLength_subset w n)

/-- Number of length-`n` right-special factors in a bi-infinite word `w : ℤ → α`. -/
noncomputable def biRightSpecialCount (w : ℤ → α) (n : ℕ) : ℕ :=
  (biRightSpecialFactorsOfLength w n).ncard

theorem biRightSpecialCount_def (w : ℤ → α) (n : ℕ) :
    biRightSpecialCount w n = (biRightSpecialFactorsOfLength w n).ncard := rfl

/-- Over a finite alphabet, `biRightSpecialCount w n ≤ biComplexity w n`. -/
theorem biRightSpecialCount_le_biComplexity [Finite α] (w : ℤ → α) (n : ℕ) :
    biRightSpecialCount w n ≤ biComplexity w n := by
  rw [biRightSpecialCount_def, biComplexity_def]
  exact Set.ncard_le_ncard (biRightSpecialFactorsOfLength_subset w n)
    (biLanguageOfLength_finite w n)

/-- Unique prefix-and-letter decomposition of length-`(n + 1)` factors in `w : ℤ → α`. -/
theorem mem_biLanguageOfLength_succ_iff {w : ℤ → α} {n : ℕ} {v : List α} :
    v ∈ biLanguageOfLength w (n + 1) ↔
      ∃ u ∈ biLanguageOfLength w n, ∃ a ∈ biRightExtensions w u, u ++ [a] = v := by
  constructor
  · intro hv; obtain ⟨i, rfl⟩ := mem_biLanguageOfLength_iff.mp hv
    have hsplit : biSlice w i (n + 1) = biSlice w i n ++ [w (i + (n : ℤ))] := by
      rw [biSlice_add w i n 1, biSlice_one]
    refine ⟨biSlice w i n, mem_biLanguageOfLength_iff.mpr ⟨i, rfl⟩, w (i + (n : ℤ)), ?_,
      hsplit.symm⟩
    rw [mem_biRightExtensions_iff, mem_biLanguage_iff]
    exact ⟨i, by rw [List.length_append, length_biSlice, List.length_singleton, hsplit]⟩
  · rintro ⟨u, hu, a, ha, rfl⟩
    have hlen : u.length = n := length_eq_of_mem_biLanguageOfLength hu
    obtain ⟨i, hi⟩ := mem_biLanguage_iff.mp (mem_biRightExtensions_iff.mp ha)
    rw [List.length_append, hlen, List.length_singleton] at hi
    exact mem_biLanguageOfLength_iff.mpr ⟨i, hi⟩

private lemma mem_biLanguage_of_mem_biLanguageOfLength {w : ℤ → α} {n : ℕ} {u : List α}
    (hu : u ∈ biLanguageOfLength w n) : u ∈ biLanguage w := by
  have hlen := length_eq_of_mem_biLanguageOfLength hu
  obtain ⟨i, hi⟩ := mem_biLanguageOfLength_iff.mp hu
  exact mem_biLanguage_iff.mpr ⟨i, hlen.symm ▸ hi⟩

private lemma biComplexity_succ_eq_finset_sum_special [Finite α] (w : ℤ → α) (n : ℕ) :
    biComplexity w (n + 1) = biComplexity w n +
      ∑ u ∈ (biRightSpecialFactorsOfLength_finite w n).toFinset,
        ((biRightExtensions w u).ncard - 1) := by
  have hL₀ := biLanguageOfLength_finite w n
  have hL₁ := biLanguageOfLength_finite w (n + 1)
  have hRS := biRightSpecialFactorsOfLength_finite w n
  rw [biComplexity_def, biComplexity_def,
    ncard_succ_eq_finset_sum_aux hL₀ hL₁ (fun _ ↦ mem_biLanguageOfLength_succ_iff)
      (fun _ hu ↦ one_le_ncard_biRightExtensions (mem_biLanguage_of_mem_biLanguageOfLength hu)),
    finset_sum_sub_one_eq_special_aux hL₀ hRS (biRightSpecialFactorsOfLength_subset w n)]
  intro u hu hnot
  have h1 := one_le_ncard_biRightExtensions (mem_biLanguage_of_mem_biLanguageOfLength hu)
  have hlt : ¬ 2 ≤ (biRightExtensions w u).ncard := fun h2 ↦
    hnot (mem_biRightSpecialFactorsOfLength_iff.mpr ⟨hu, isBiRightSpecial_iff_two_le_ncard.mpr h2⟩)
  omega

/-- Bi-infinite Cassaigne complexity step identity summed over `biLanguageOfLength w n`. -/
theorem biComplexity_succ_eq_sum_sub_one [Finite α] (w : ℤ → α) (n : ℕ) :
    biComplexity w (n + 1) = biComplexity w n +
      ∑' u : biLanguageOfLength w n, ((biRightExtensions w u.val).ncard - 1) := by
  have hL₀ := biLanguageOfLength_finite w n
  rw [biComplexity_def, biComplexity_def,
    ncard_succ_eq_finset_sum_aux hL₀ (biLanguageOfLength_finite w (n + 1))
      (fun _ ↦ mem_biLanguageOfLength_succ_iff)
      (fun _ hu ↦ one_le_ncard_biRightExtensions (mem_biLanguage_of_mem_biLanguageOfLength hu)),
    finset_sum_eq_tsum_subtype hL₀]

/-- Bi-infinite Cassaigne complexity step identity restricted to `biRightSpecialFactorsOfLength`. -/
theorem biComplexity_succ_eq_sum_biRightSpecial_sub_one [Finite α] (w : ℤ → α) (n : ℕ) :
    biComplexity w (n + 1) = biComplexity w n +
      ∑' u : biRightSpecialFactorsOfLength w n, ((biRightExtensions w u.val).ncard - 1) := by
  rw [biComplexity_succ_eq_finset_sum_special,
    finset_sum_eq_tsum_subtype (biRightSpecialFactorsOfLength_finite w n)]

/-- General finite-alphabet lower bound for bi-infinite complexity:
`biComplexity w n + biRightSpecialCount w n ≤ biComplexity w (n + 1)`. -/
theorem biComplexity_add_biRightSpecialCount_le [Finite α] (w : ℤ → α) (n : ℕ) :
    biComplexity w n + biRightSpecialCount w n ≤ biComplexity w (n + 1) := by
  rw [biComplexity_succ_eq_finset_sum_special, biRightSpecialCount_def]
  exact Nat.add_le_add_left (card_le_finset_sum_sub_one (biRightSpecialFactorsOfLength_finite w n)
    fun _ hu ↦ isBiRightSpecial_iff_two_le_ncard.mp
      (mem_biRightSpecialFactorsOfLength_iff.mp hu).2) _

/-- General finite-alphabet upper bound for bi-infinite complexity:
`biComplexity w (n + 1) ≤ biComplexity w n + (Fintype.card α - 1) * biRightSpecialCount w n`. -/
theorem biComplexity_succ_le_add_mul_biRightSpecialCount [Fintype α] (w : ℤ → α) (n : ℕ) :
    biComplexity w (n + 1) ≤
      biComplexity w n + (Fintype.card α - 1) * biRightSpecialCount w n := by
  rw [biComplexity_succ_eq_finset_sum_special, biRightSpecialCount_def]
  exact Nat.add_le_add_left (finset_sum_sub_one_le_mul_card
    (biRightSpecialFactorsOfLength_finite w n) (ncard_biRightExtensions_le_card w)) _

/-- Exact out-degree-`2` step theorem for bi-infinite words. -/
theorem biComplexity_succ_eq_add_biRightSpecialCount_of_ncard_le_two [Finite α]
    (w : ℤ → α) (n : ℕ)
    (hdeg : ∀ u ∈ biRightSpecialFactorsOfLength w n, (biRightExtensions w u).ncard ≤ 2) :
    biComplexity w (n + 1) = biComplexity w n + biRightSpecialCount w n := by
  rw [biComplexity_succ_eq_finset_sum_special, biRightSpecialCount_def,
    finset_sum_sub_one_eq_card_of_le_two (biRightSpecialFactorsOfLength_finite w n)
      (fun _ hu ↦ isBiRightSpecial_iff_two_le_ncard.mp
        (mem_biRightSpecialFactorsOfLength_iff.mp hu).2) hdeg]

/-- Exact out-degree-`2` step theorem for bi-infinite words when every length-`n` right-special
factor has exactly `2` right extensions. -/
theorem biComplexity_succ_eq_add_biRightSpecialCount_of_ncard_eq_two [Finite α]
    (w : ℤ → α) (n : ℕ)
    (hdeg : ∀ u ∈ biRightSpecialFactorsOfLength w n, (biRightExtensions w u).ncard = 2) :
    biComplexity w (n + 1) = biComplexity w n + biRightSpecialCount w n :=
  biComplexity_succ_eq_add_biRightSpecialCount_of_ncard_le_two w n fun u hu ↦ (hdeg u hu).le

/-- Binary Cassaigne theorem for bi-infinite words over alphabets with `Fintype.card α ≤ 2`. -/
theorem biComplexity_succ_eq_add_biRightSpecialCount_of_card_le_two [Fintype α]
    (w : ℤ → α) (n : ℕ) (hα : Fintype.card α ≤ 2) :
    biComplexity w (n + 1) = biComplexity w n + biRightSpecialCount w n :=
  biComplexity_succ_eq_add_biRightSpecialCount_of_ncard_le_two w n fun u _ ↦
    (ncard_biRightExtensions_le_card w u).trans hα

/-- Binary Cassaigne theorem for bi-infinite words over two-letter alphabets. -/
theorem biComplexity_succ_eq_add_biRightSpecialCount_of_card_eq_two [Fintype α]
    (w : ℤ → α) (n : ℕ) (hα : Fintype.card α = 2) :
    biComplexity w (n + 1) = biComplexity w n + biRightSpecialCount w n :=
  biComplexity_succ_eq_add_biRightSpecialCount_of_card_le_two w n hα.le

/-- Binary Cassaigne theorem for bi-infinite Boolean words `w : ℤ → Bool`. -/
@[simp]
theorem biComplexity_succ_bool (w : ℤ → Bool) (n : ℕ) :
    biComplexity w (n + 1) = biComplexity w n + biRightSpecialCount w n :=
  biComplexity_succ_eq_add_biRightSpecialCount_of_card_eq_two w n Fintype.card_bool

end BiInfiniteRightSpecial

/-! ### 4. Injective Letter-Coding Invariance -/

section InjectiveCoding

variable {α β : Type*}

/-- Post-composing a one-sided word `w : ℕ → α` with `f : α → β` maps slices via `List.map f`. -/
theorem infSlice_comp (w : ℕ → α) (f : α → β) (i n : ℕ) :
    infSlice (f ∘ w) i n = (infSlice w i n).map f :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    simp only [getElem_infSlice, List.getElem_map, Function.comp_apply]

/-- Letterwise image formula for `oneSidedLanguageOfLength (f ∘ w) n`. -/
theorem oneSidedLanguageOfLength_comp (w : ℕ → α) (f : α → β) (n : ℕ) :
    oneSidedLanguageOfLength (f ∘ w) n = List.map f '' oneSidedLanguageOfLength w n := by
  ext v; simp only [mem_oneSidedLanguageOfLength_iff, Set.mem_image]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨infSlice w i n, ⟨i, rfl⟩, (infSlice_comp w f i n).symm.trans hi⟩,
    fun ⟨_, ⟨i, hi⟩, hmap⟩ ↦ ⟨i, (infSlice_comp w f i n).trans ((congrArg (List.map f) hi).trans
      hmap)⟩⟩

/-- Letterwise image formula for `oneSidedWordFactors (f ∘ w)`. -/
theorem oneSidedWordFactors_comp (w : ℕ → α) (f : α → β) :
    oneSidedWordFactors (f ∘ w) = List.map f '' oneSidedWordFactors w := by
  ext v; simp only [mem_oneSidedWordFactors_iff, Set.mem_image]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨infSlice w i v.length, ⟨i, by rw [length_infSlice]⟩,
      (infSlice_comp w f i v.length).symm.trans hi⟩,
    fun ⟨u, ⟨i, hi⟩, hmap⟩ ↦ ⟨i, by rw [← hmap, List.length_map, infSlice_comp, hi]⟩⟩

/-- One-sided subword complexity is invariant under post-composition by any injective map
`f : α → β` (with no finiteness assumptions on `α` or `β`). -/
theorem oneSidedComplexity_comp_of_injective (w : ℕ → α) {f : α → β}
    (hf : Function.Injective f) (n : ℕ) :
    oneSidedComplexity (f ∘ w) n = oneSidedComplexity w n := by
  rw [oneSidedComplexity_def, oneSidedComplexity_def, oneSidedLanguageOfLength_comp,
    Set.ncard_image_of_injective _ (List.map_injective_iff.mpr hf)]

/-- Under an injective letter coding `f : α → β`, the right extensions of `u.map f` in `f ∘ w`
are precisely `f '' rightExtensions w u`. -/
theorem rightExtensions_map_of_injective (w : ℕ → α) {f : α → β}
    (hf : Function.Injective f) (u : List α) :
    rightExtensions (f ∘ w) (u.map f) = f '' rightExtensions w u := by
  rw [rightExtensions_def, rightExtensions_def]
  exact ext_map_of_injective_aux (oneSidedWordFactors_comp w f) hf u

/-- Right-extension cardinality is preserved under injective letter codings `f : α → β`. -/
theorem ncard_rightExtensions_map_of_injective (w : ℕ → α) {f : α → β}
    (hf : Function.Injective f) (u : List α) :
    (rightExtensions (f ∘ w) (u.map f)).ncard = (rightExtensions w u).ncard := by
  rw [rightExtensions_map_of_injective w hf u, Set.ncard_image_of_injective _ hf]

/-- `IsRightSpecial` is preserved and reflected under injective letter codings `f : α → β`. -/
theorem isRightSpecial_map_iff_of_injective (w : ℕ → α) {f : α → β}
    (hf : Function.Injective f) (u : List α) :
    IsRightSpecial (f ∘ w) (u.map f) ↔ IsRightSpecial w u := by
  simp only [isRightSpecial_iff, ← mem_rightExtensions_iff]
  exact (exists_ne_mem_iff_of_bijOn
    ⟨fun _ ha ↦ (rightExtensions_map_of_injective w hf u).symm ▸ Set.mem_image_of_mem f ha,
      hf.injOn, fun _ hb ↦ by rwa [rightExtensions_map_of_injective w hf u] at hb⟩).symm

/-- Under an injective letter coding `f : α → β`, `rightSpecialFactorsOfLength (f ∘ w) n` is the
image of `rightSpecialFactorsOfLength w n` under `List.map f`. -/
theorem rightSpecialFactorsOfLength_comp_of_injective (w : ℕ → α) {f : α → β}
    (hf : Function.Injective f) (n : ℕ) :
    rightSpecialFactorsOfLength (f ∘ w) n = List.map f '' rightSpecialFactorsOfLength w n := by
  ext v; simp only [mem_rightSpecialFactorsOfLength_iff, oneSidedLanguageOfLength_comp,
    Set.mem_image]
  exact ⟨fun ⟨⟨u, hu, hmap⟩, hrs⟩ ↦ ⟨u, ⟨hu, (isRightSpecial_map_iff_of_injective w hf u).mp
      (hmap ▸ hrs)⟩, hmap⟩,
    fun ⟨u, ⟨hu, hrs⟩, hmap⟩ ↦ ⟨⟨u, hu, hmap⟩, hmap ▸
      (isRightSpecial_map_iff_of_injective w hf u).mpr hrs⟩⟩

/-- Right-special factor counts are invariant under post-composition by any injective map
`f : α → β` (with no finiteness assumptions on `α` or `β`). -/
theorem rightSpecialCount_comp_of_injective (w : ℕ → α) {f : α → β}
    (hf : Function.Injective f) (n : ℕ) :
    rightSpecialCount (f ∘ w) n = rightSpecialCount w n := by
  rw [rightSpecialCount_def, rightSpecialCount_def,
    rightSpecialFactorsOfLength_comp_of_injective w hf n,
    Set.ncard_image_of_injective _ (List.map_injective_iff.mpr hf)]

/-- Bi-infinite slice functoriality under `f : α → β`. -/
theorem biSlice_comp (w : ℤ → α) (f : α → β) (i : ℤ) (n : ℕ) :
    biSlice (f ∘ w) i n = (biSlice w i n).map f :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    simp only [getElem_biSlice, List.getElem_map, Function.comp_apply]

/-- Letterwise image formula for `biLanguageOfLength (f ∘ w) n`. -/
theorem biLanguageOfLength_comp (w : ℤ → α) (f : α → β) (n : ℕ) :
    biLanguageOfLength (f ∘ w) n = List.map f '' biLanguageOfLength w n := by
  ext v; simp only [mem_biLanguageOfLength_iff, Set.mem_image]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨biSlice w i n, ⟨i, rfl⟩, (biSlice_comp w f i n).symm.trans hi⟩,
    fun ⟨_, ⟨i, hi⟩, hmap⟩ ↦ ⟨i, (biSlice_comp w f i n).trans ((congrArg (List.map f) hi).trans
      hmap)⟩⟩

/-- Bi-infinite subword complexity is invariant under injective letter codings `f : α → β`. -/
theorem biComplexity_comp_of_injective (w : ℤ → α) {f : α → β}
    (hf : Function.Injective f) (n : ℕ) :
    biComplexity (f ∘ w) n = biComplexity w n := by
  rw [biComplexity_def, biComplexity_def, biLanguageOfLength_comp,
    Set.ncard_image_of_injective _ (List.map_injective_iff.mpr hf)]

/-- Bi-infinite right-special factor counts are invariant under injective letter codings
`f : α → β`. -/
theorem biRightSpecialCount_comp_of_injective (w : ℤ → α) {f : α → β}
    (hf : Function.Injective f) (n : ℕ) :
    biRightSpecialCount (f ∘ w) n = biRightSpecialCount w n := by
  have hfactors : biLanguage (f ∘ w) = List.map f '' biLanguage w := by
    ext v; simp only [mem_biLanguage_iff, Set.mem_image]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨biSlice w i v.length, ⟨i, by rw [length_biSlice]⟩,
        (biSlice_comp w f i v.length).symm.trans hi⟩,
      fun ⟨u, ⟨i, hi⟩, hmap⟩ ↦ ⟨i, by rw [← hmap, List.length_map, biSlice_comp, hi]⟩⟩
  have hext : ∀ u : List α, biRightExtensions (f ∘ w) (u.map f) = f '' biRightExtensions w u :=
    fun u ↦ ext_map_of_injective_aux hfactors hf u
  have hrs_iff : ∀ u : List α, IsBiRightSpecial (f ∘ w) (u.map f) ↔ IsBiRightSpecial w u :=
    fun u ↦ by
      simp only [isBiRightSpecial_iff, ← mem_biRightExtensions_iff]
      exact (exists_ne_mem_iff_of_bijOn
        ⟨fun _ ha ↦ (hext u).symm ▸ Set.mem_image_of_mem f ha,
          hf.injOn, fun _ hb ↦ by rwa [hext u] at hb⟩).symm
  have himg : biRightSpecialFactorsOfLength (f ∘ w) n =
      List.map f '' biRightSpecialFactorsOfLength w n := by
    ext v
    simp only [mem_biRightSpecialFactorsOfLength_iff, biLanguageOfLength_comp, Set.mem_image]
    exact ⟨fun ⟨⟨u, hu, hmap⟩, hrs⟩ ↦ ⟨u, ⟨hu, (hrs_iff u).mp (hmap ▸ hrs)⟩, hmap⟩,
      fun ⟨u, ⟨hu, hrs⟩, hmap⟩ ↦ ⟨⟨u, hu, hmap⟩, hmap ▸ (hrs_iff u).mpr hrs⟩⟩
  rw [biRightSpecialCount_def, biRightSpecialCount_def, himg,
    Set.ncard_image_of_injective _ (List.map_injective_iff.mpr hf)]

end InjectiveCoding

/-! ### 5. Higher-Block Complexity and Right-Special Factor Shift Laws -/

section HigherBlockComplexity

variable {α : Type*}

/-- Decode a list of `N`-blocks (`1 ≤ N`) to the underlying finite word over `α` by reading all
`N` coordinates of the initial block followed by the terminal coordinate (`N - 1`) of each
subsequent block (mapping `[]` to `[]`). -/
def higherBlockDecode {N : ℕ} (hN : 1 ≤ N) : List (Fin N → α) → List α
  | [] => []
  | b :: bs => List.ofFn b ++ bs.map fun c ↦ c ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩

theorem higherBlockDecode_def {N : ℕ} (hN : 1 ≤ N) (U : List (Fin N → α)) :
    higherBlockDecode hN U =
      match U with
      | [] => []
      | b :: bs => List.ofFn b ++ bs.map fun c ↦ c ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := rfl

@[simp, grind =] theorem higherBlockDecode_nil {N : ℕ} (hN : 1 ≤ N) :
    higherBlockDecode (α := α) hN [] = [] := rfl

@[simp, grind =] theorem higherBlockDecode_cons {N : ℕ} (hN : 1 ≤ N) (b : Fin N → α)
    (bs : List (Fin N → α)) :
    higherBlockDecode hN (b :: bs) =
      List.ofFn b ++ bs.map fun c ↦ c ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := rfl

/-- Appending a single block `c` to a nonempty block list `U` appends `c ⟨N - 1, _⟩` to
`higherBlockDecode hN U`. -/
theorem higherBlockDecode_append_singleton {N : ℕ} (hN : 1 ≤ N) {U : List (Fin N → α)}
    (hU : U ≠ []) (c : Fin N → α) :
    higherBlockDecode hN (U ++ [c]) =
      higherBlockDecode hN U ++ [c ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩] := by
  cases U with
  | nil => exact absurd rfl hU
  | cons b bs => simp [List.append_assoc]

/-- For a nonempty block list `U` (`U ≠ []`), `(higherBlockDecode hN U).length` equals
`U.length + N - 1`. -/
theorem length_higherBlockDecode {N : ℕ} (hN : 1 ≤ N) {U : List (Fin N → α)} (hU : U ≠ []) :
    (higherBlockDecode hN U).length = U.length + N - 1 := by
  cases U with
  | nil => exact absurd rfl hU
  | cons b bs =>
    simp only [higherBlockDecode_cons, List.length_append, List.length_ofFn, List.length_map,
      List.length_cons]; omega

/-- Decoding the length-`n` slice (`1 ≤ n`) of `SymbolicDynamics.FullShift.higherBlockMap N w`
at offset `i` yields `infSlice w i (n + N - 1)`. -/
theorem higherBlockDecode_infSlice (w : ℕ → α) {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (i : ℕ) :
    higherBlockDecode hN (infSlice (SymbolicDynamics.FullShift.higherBlockMap N w) i n) =
      infSlice w i (n + N - 1) := by
  have hn_eq : n = 1 + (n - 1) := by omega
  have hlen_eq : n + N - 1 = N + (n - 1) := by omega
  conv_lhs => rw [hn_eq]
  rw [infSlice_add, infSlice_one, List.singleton_append, higherBlockDecode_cons, hlen_eq,
    infSlice_add w i N (n - 1)]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [infSlice_def]
    exact congrArg List.ofFn (funext fun k ↦
      SymbolicDynamics.FullShift.higherBlockMap_apply N w i k)
  · refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
    rw [List.getElem_map, getElem_infSlice, getElem_infSlice,
      SymbolicDynamics.FullShift.higherBlockMap_apply]
    dsimp only; congr 1; omega

/-- Decoding the length-`n` slice (`1 ≤ n`) of
`SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w` at offset `i` yields
`biSlice w i (n + N - 1)`. -/
theorem higherBlockDecode_biSlice (w : ℤ → α) {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (i : ℤ) :
    higherBlockDecode hN (biSlice (SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w) i n) =
      biSlice w i (n + N - 1) := by
  have hn_eq : n = 1 + (n - 1) := by omega
  have hlen_eq : n + N - 1 = N + (n - 1) := by omega
  conv_lhs => rw [hn_eq]
  rw [biSlice_add, biSlice_one, List.singleton_append, higherBlockDecode_cons, hlen_eq,
    biSlice_add w i N (n - 1)]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [biSlice_def]
    exact congrArg List.ofFn (funext fun k ↦
      SymbolicDynamics.FullShift.twoSidedHigherBlockMap_apply N w i k)
  · refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
    rw [List.getElem_map, getElem_biSlice, getElem_biSlice,
      SymbolicDynamics.FullShift.twoSidedHigherBlockMap_apply]
    dsimp only; congr 1; omega

private lemma getElem_eq_of_infSlice_eq {w : ℕ → α} {i₁ i₂ m : ℕ}
    (h : infSlice w i₁ m = infSlice w i₂ m) {r : ℕ} (hr : r < m) : w (i₁ + r) = w (i₂ + r) := by
  have hget := congrArg (fun l : List α ↦ l[r]?) h
  rw [List.getElem?_eq_getElem (by rw [length_infSlice]; exact hr),
    List.getElem?_eq_getElem (by rw [length_infSlice]; exact hr),
    getElem_infSlice, getElem_infSlice] at hget
  exact Option.some.inj hget

private lemma getElem_eq_of_biSlice_eq {w : ℤ → α} {i₁ i₂ : ℤ} {m : ℕ}
    (h : biSlice w i₁ m = biSlice w i₂ m) {r : ℕ} (hr : r < m) :
    w (i₁ + (r : ℤ)) = w (i₂ + (r : ℤ)) := by
  have hget := congrArg (fun l : List α ↦ l[r]?) h
  rw [List.getElem?_eq_getElem (by rw [length_biSlice]; exact hr),
    List.getElem?_eq_getElem (by rw [length_biSlice]; exact hr),
    getElem_biSlice, getElem_biSlice] at hget
  exact Option.some.inj hget

private lemma bijOn_last_higherBlockDecode_aux {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {Ln Ln1 : Set (List (Fin N → α))} {Lbn1 : Set (List α)}
    {extU : Set (Fin N → α)} {extu : Set α} {U : List (Fin N → α)}
    (hU : U ∈ Ln) (hlen : ∀ V ∈ Ln, V.length = n)
    (hinj_n : Set.InjOn (higherBlockDecode hN) Ln)
    (hinj_n1 : Set.InjOn (higherBlockDecode hN) Ln1)
    (himg_n1 : higherBlockDecode hN '' Ln1 = Lbn1)
    (hsplit_n1 : ∀ V ∈ Ln1, ∃ U' ∈ Ln, ∃ B, V = U' ++ [B])
    (hextU : ∀ B, B ∈ extU ↔ U ++ [B] ∈ Ln1)
    (hextu : ∀ a, a ∈ extu ↔ higherBlockDecode hN U ++ [a] ∈ Lbn1) :
    Set.BijOn (fun c : Fin N → α ↦ c ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) extU extu := by
  have hUne : U ≠ [] := fun hnil ↦ by
    have hl := hlen U hU; rw [hnil, List.length_nil] at hl; omega
  refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hlast ↦ ?_, fun a ha ↦ ?_⟩
  · rw [hextu, ← himg_n1]
    exact ⟨U ++ [B], (hextU B).mp hB, higherBlockDecode_append_singleton hN hUne B⟩
  · dsimp only at hlast
    have heq : higherBlockDecode hN (U ++ [B₁]) = higherBlockDecode hN (U ++ [B₂]) := by
      rw [higherBlockDecode_append_singleton hN hUne B₁,
        higherBlockDecode_append_singleton hN hUne B₂, hlast]
    exact (append_singleton_inj (hinj_n1 ((hextU B₁).mp hB₁) ((hextU B₂).mp hB₂) heq)).2
  · rw [hextu, ← himg_n1] at ha
    rcases ha with ⟨V, hV, hdecV⟩
    obtain ⟨U', hU', B, rfl⟩ := hsplit_n1 V hV
    have hU'ne : U' ≠ [] := fun hnil ↦ by
      have hl := hlen U' hU'; rw [hnil, List.length_nil] at hl; omega
    rw [higherBlockDecode_append_singleton hN hU'ne B] at hdecV
    obtain ⟨hdecU', hBa⟩ := append_singleton_inj hdecV
    have hU'eq : U' = U := hinj_n hU' hU hdecU'
    exact ⟨B, (hextU B).mpr (hU'eq ▸ hV), hBa⟩

/-- `higherBlockDecode hN` is injective on length-`n` factors (`1 ≤ n`) of
`SymbolicDynamics.FullShift.higherBlockMap N w`. -/
theorem injOn_higherBlockDecode_oneSidedLanguageOfLength (w : ℕ → α) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) :
    Set.InjOn (higherBlockDecode hN)
      (oneSidedLanguageOfLength (SymbolicDynamics.FullShift.higherBlockMap N w) n) := by
  rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hdec
  rw [higherBlockDecode_infSlice w hN hn i₁, higherBlockDecode_infSlice w hN hn i₂] at hdec
  refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
  rw [length_infSlice] at hj₁
  rw [getElem_infSlice, getElem_infSlice]; ext k
  rw [SymbolicDynamics.FullShift.higherBlockMap_apply,
    SymbolicDynamics.FullShift.higherBlockMap_apply, Nat.add_assoc, Nat.add_assoc]
  exact getElem_eq_of_infSlice_eq hdec (by omega)

/-- For `1 ≤ N` and `1 ≤ n`, `higherBlockDecode hN` maps the length-`n` language of
`SymbolicDynamics.FullShift.higherBlockMap N w` onto `oneSidedLanguageOfLength w (n + N - 1)`. -/
theorem image_higherBlockDecode_oneSidedLanguageOfLength (w : ℕ → α) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) :
    higherBlockDecode hN ''
        oneSidedLanguageOfLength (SymbolicDynamics.FullShift.higherBlockMap N w) n =
      oneSidedLanguageOfLength w (n + N - 1) := by
  ext u; simp only [Set.mem_image, mem_oneSidedLanguageOfLength_iff]
  exact ⟨fun ⟨_, ⟨i, hi⟩, h⟩ ↦ ⟨i, (higherBlockDecode_infSlice w hN hn i).symm.trans
      ((congrArg (higherBlockDecode hN) hi).trans h)⟩,
    fun ⟨i, hi⟩ ↦ ⟨infSlice (SymbolicDynamics.FullShift.higherBlockMap N w) i n, ⟨i, rfl⟩,
      (higherBlockDecode_infSlice w hN hn i).trans hi⟩⟩

/-- Higher-block complexity shift (one-sided): for `1 ≤ N` and `1 ≤ n`,
`oneSidedComplexity (SymbolicDynamics.FullShift.higherBlockMap N w) n =
oneSidedComplexity w (n + N - 1)` (unconditionally on `α`). -/
theorem oneSidedComplexity_higherBlockMap (w : ℕ → α) {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    oneSidedComplexity (SymbolicDynamics.FullShift.higherBlockMap N w) n =
      oneSidedComplexity w (n + N - 1) := by
  rw [oneSidedComplexity_def, oneSidedComplexity_def,
    ← image_higherBlockDecode_oneSidedLanguageOfLength w hN hn,
    (injOn_higherBlockDecode_oneSidedLanguageOfLength w hN hn).ncard_image]

private lemma bijOn_last_rightExtensions_higherBlockMap (w : ℕ → α) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) {U : List (Fin N → α)}
    (hU : U ∈ oneSidedLanguageOfLength (SymbolicDynamics.FullShift.higherBlockMap N w) n) :
    Set.BijOn (fun c : Fin N → α ↦ c ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)
      (rightExtensions (SymbolicDynamics.FullShift.higherBlockMap N w) U)
      (rightExtensions w (higherBlockDecode hN U)) := by
  have hlenU : U.length = n := length_eq_of_mem_oneSidedLanguageOfLength hU
  have hUne : U ≠ [] := fun hnil ↦ by rw [hnil, List.length_nil] at hlenU; omega
  have hlen_dec : (higherBlockDecode hN U).length = n + N - 1 := by
    rw [length_higherBlockDecode hN hUne, hlenU]
  exact bijOn_last_higherBlockDecode_aux hN hn hU
    (fun _ hV ↦ length_eq_of_mem_oneSidedLanguageOfLength hV)
    (injOn_higherBlockDecode_oneSidedLanguageOfLength w hN hn)
    (injOn_higherBlockDecode_oneSidedLanguageOfLength w (n := n + 1) hN (by omega))
    (image_higherBlockDecode_oneSidedLanguageOfLength w (n := n + 1) hN (by omega))
    (fun _ hV ↦ by
      obtain ⟨U', hU', B, _, rfl⟩ := mem_oneSidedLanguageOfLength_succ_iff.mp hV
      exact ⟨U', hU', B, rfl⟩)
    (fun B ↦ by
      simp only [mem_rightExtensions_iff, mem_oneSidedWordFactors_iff,
        mem_oneSidedLanguageOfLength_iff, List.length_append, hlenU, List.length_singleton])
    (fun a ↦ by
      simp only [mem_rightExtensions_iff, mem_oneSidedWordFactors_iff,
        mem_oneSidedLanguageOfLength_iff, List.length_append, hlen_dec, List.length_singleton,
        show n + N - 1 + 1 = n + 1 + N - 1 by omega])

/-- For `1 ≤ N`, `1 ≤ n`, and any length-`n` factor `U` of
`SymbolicDynamics.FullShift.higherBlockMap N w`, `U` has the exact same number of right extensions
in the `N`-block word as `higherBlockDecode hN U` has in `w`. -/
theorem ncard_rightExtensions_higherBlockMap (w : ℕ → α) {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {U : List (Fin N → α)}
    (hU : U ∈ oneSidedLanguageOfLength (SymbolicDynamics.FullShift.higherBlockMap N w) n) :
    (rightExtensions (SymbolicDynamics.FullShift.higherBlockMap N w) U).ncard =
      (rightExtensions w (higherBlockDecode hN U)).ncard := by
  have hbij := bijOn_last_rightExtensions_higherBlockMap w hN hn hU
  rw [← hbij.image_eq, hbij.injOn.ncard_image]

/-- Over a `Fintype` alphabet `α`, every length-`n` factor (`1 ≤ n`) of the `N`-block recoding
(`1 ≤ N`) has at most `Fintype.card α` right extensions. -/
theorem ncard_rightExtensions_higherBlockMap_le_card [Fintype α] (w : ℕ → α) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) {U : List (Fin N → α)}
    (hU : U ∈ oneSidedLanguageOfLength (SymbolicDynamics.FullShift.higherBlockMap N w) n) :
    (rightExtensions (SymbolicDynamics.FullShift.higherBlockMap N w) U).ncard ≤ Fintype.card α := by
  rw [ncard_rightExtensions_higherBlockMap w hN hn hU]
  exact ncard_rightExtensions_le_card w (higherBlockDecode hN U)

/-- When `Fintype.card α ≤ 2`, every length-`n` factor (`1 ≤ n`) of the `N`-block recoding
(`1 ≤ N`) has at most `2` right extensions. -/
theorem ncard_rightExtensions_higherBlockMap_le_two [Fintype α] (w : ℕ → α) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) (hα : Fintype.card α ≤ 2) {U : List (Fin N → α)}
    (hU : U ∈ oneSidedLanguageOfLength (SymbolicDynamics.FullShift.higherBlockMap N w) n) :
    (rightExtensions (SymbolicDynamics.FullShift.higherBlockMap N w) U).ncard ≤ 2 :=
  (ncard_rightExtensions_higherBlockMap_le_card w hN hn hU).trans hα

/-- For `1 ≤ N` and `1 ≤ n`, a length-`n` factor `U` of
`SymbolicDynamics.FullShift.higherBlockMap N w` is right-special iff `higherBlockDecode hN U` is
right-special in `w`. -/
theorem isRightSpecial_higherBlockMap_iff (w : ℕ → α) {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {U : List (Fin N → α)}
    (hU : U ∈ oneSidedLanguageOfLength (SymbolicDynamics.FullShift.higherBlockMap N w) n) :
    IsRightSpecial (SymbolicDynamics.FullShift.higherBlockMap N w) U ↔
      IsRightSpecial w (higherBlockDecode hN U) := by
  simp only [isRightSpecial_iff, ← mem_rightExtensions_iff]
  exact exists_ne_mem_iff_of_bijOn (bijOn_last_rightExtensions_higherBlockMap w hN hn hU)

/-- Higher-block right-special shift (one-sided): for `1 ≤ N` and `1 ≤ n`,
`rightSpecialCount (SymbolicDynamics.FullShift.higherBlockMap N w) n =
rightSpecialCount w (n + N - 1)` (unconditionally on `α`). -/
theorem rightSpecialCount_higherBlockMap (w : ℕ → α) {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    rightSpecialCount (SymbolicDynamics.FullShift.higherBlockMap N w) n =
      rightSpecialCount w (n + N - 1) := by
  have himg : higherBlockDecode hN ''
      rightSpecialFactorsOfLength (SymbolicDynamics.FullShift.higherBlockMap N w) n =
        rightSpecialFactorsOfLength w (n + N - 1) := by
    ext u; simp only [Set.mem_image, mem_rightSpecialFactorsOfLength_iff]
    constructor
    · rintro ⟨U, ⟨hU, hrs⟩, rfl⟩
      exact ⟨image_higherBlockDecode_oneSidedLanguageOfLength w hN hn ▸ Set.mem_image_of_mem _ hU,
        (isRightSpecial_higherBlockMap_iff w hN hn hU).mp hrs⟩
    · rintro ⟨hu, hrs⟩
      rw [← image_higherBlockDecode_oneSidedLanguageOfLength w hN hn] at hu
      rcases hu with ⟨U, hU, rfl⟩
      exact ⟨U, ⟨hU, (isRightSpecial_higherBlockMap_iff w hN hn hU).mpr hrs⟩, rfl⟩
  have hinj : Set.InjOn (higherBlockDecode hN)
      (rightSpecialFactorsOfLength (SymbolicDynamics.FullShift.higherBlockMap N w) n) :=
    (injOn_higherBlockDecode_oneSidedLanguageOfLength w hN hn).mono
      (rightSpecialFactorsOfLength_subset _ _)
  rw [rightSpecialCount_def, rightSpecialCount_def, ← himg, hinj.ncard_image]

/-- `higherBlockDecode hN` is injective on length-`n` factors (`1 ≤ n`) of
`SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w`. -/
theorem injOn_higherBlockDecode_biLanguageOfLength (w : ℤ → α) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) :
    Set.InjOn (higherBlockDecode hN)
      (biLanguageOfLength (SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w) n) := by
  rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hdec
  rw [higherBlockDecode_biSlice w hN hn i₁, higherBlockDecode_biSlice w hN hn i₂] at hdec
  refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
  rw [length_biSlice] at hj₁
  rw [getElem_biSlice, getElem_biSlice]; ext k
  rw [SymbolicDynamics.FullShift.twoSidedHigherBlockMap_apply,
    SymbolicDynamics.FullShift.twoSidedHigherBlockMap_apply, add_assoc, add_assoc]
  exact_mod_cast getElem_eq_of_biSlice_eq hdec (r := j + k.val) (by omega)

/-- For `1 ≤ N` and `1 ≤ n`, `higherBlockDecode hN` maps the length-`n` bi-infinite language of
`SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w` onto `biLanguageOfLength w (n + N - 1)`. -/
theorem image_higherBlockDecode_biLanguageOfLength (w : ℤ → α) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) :
    higherBlockDecode hN ''
        biLanguageOfLength (SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w) n =
      biLanguageOfLength w (n + N - 1) := by
  ext u; simp only [Set.mem_image, mem_biLanguageOfLength_iff]
  exact ⟨fun ⟨_, ⟨i, hi⟩, h⟩ ↦ ⟨i, (higherBlockDecode_biSlice w hN hn i).symm.trans
      ((congrArg (higherBlockDecode hN) hi).trans h)⟩,
    fun ⟨i, hi⟩ ↦ ⟨biSlice (SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w) i n, ⟨i, rfl⟩,
      (higherBlockDecode_biSlice w hN hn i).trans hi⟩⟩

/-- Higher-block complexity shift (bi-infinite): for `1 ≤ N` and `1 ≤ n`,
`biComplexity (SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w) n =
biComplexity w (n + N - 1)` (unconditionally on `α`). -/
theorem biComplexity_twoSidedHigherBlockMap (w : ℤ → α) {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    biComplexity (SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w) n =
      biComplexity w (n + N - 1) := by
  rw [biComplexity_def, biComplexity_def,
    ← image_higherBlockDecode_biLanguageOfLength w hN hn,
    (injOn_higherBlockDecode_biLanguageOfLength w hN hn).ncard_image]

private lemma bijOn_last_biRightExtensions_twoSidedHigherBlockMap (w : ℤ → α) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) {U : List (Fin N → α)}
    (hU : U ∈ biLanguageOfLength (SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w) n) :
    Set.BijOn (fun c : Fin N → α ↦ c ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)
      (biRightExtensions (SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w) U)
      (biRightExtensions w (higherBlockDecode hN U)) := by
  have hlenU : U.length = n := length_eq_of_mem_biLanguageOfLength hU
  have hUne : U ≠ [] := fun hnil ↦ by rw [hnil, List.length_nil] at hlenU; omega
  have hlen_dec : (higherBlockDecode hN U).length = n + N - 1 := by
    rw [length_higherBlockDecode hN hUne, hlenU]
  exact bijOn_last_higherBlockDecode_aux hN hn hU
    (fun _ hV ↦ length_eq_of_mem_biLanguageOfLength hV)
    (injOn_higherBlockDecode_biLanguageOfLength w hN hn)
    (injOn_higherBlockDecode_biLanguageOfLength w (n := n + 1) hN (by omega))
    (image_higherBlockDecode_biLanguageOfLength w (n := n + 1) hN (by omega))
    (fun _ hV ↦ by
      obtain ⟨U', hU', B, _, rfl⟩ := mem_biLanguageOfLength_succ_iff.mp hV
      exact ⟨U', hU', B, rfl⟩)
    (fun B ↦ by
      simp only [mem_biRightExtensions_iff, mem_biLanguage_iff,
        mem_biLanguageOfLength_iff, List.length_append, hlenU, List.length_singleton])
    (fun a ↦ by
      simp only [mem_biRightExtensions_iff, mem_biLanguage_iff,
        mem_biLanguageOfLength_iff, List.length_append, hlen_dec, List.length_singleton,
        show n + N - 1 + 1 = n + 1 + N - 1 by omega])

/-- Bi-infinite right-extension cardinality shift under `twoSidedHigherBlockMap N w`. -/
theorem ncard_biRightExtensions_twoSidedHigherBlockMap (w : ℤ → α) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) {U : List (Fin N → α)}
    (hU : U ∈ biLanguageOfLength (SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w) n) :
    (biRightExtensions (SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w) U).ncard =
      (biRightExtensions w (higherBlockDecode hN U)).ncard := by
  have hbij := bijOn_last_biRightExtensions_twoSidedHigherBlockMap w hN hn hU
  rw [← hbij.image_eq, hbij.injOn.ncard_image]

/-- Bi-infinite `IsBiRightSpecial` preservation under `twoSidedHigherBlockMap N w`. -/
theorem isBiRightSpecial_twoSidedHigherBlockMap_iff (w : ℤ → α) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) {U : List (Fin N → α)}
    (hU : U ∈ biLanguageOfLength (SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w) n) :
    IsBiRightSpecial (SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w) U ↔
      IsBiRightSpecial w (higherBlockDecode hN U) := by
  simp only [isBiRightSpecial_iff, ← mem_biRightExtensions_iff]
  exact exists_ne_mem_iff_of_bijOn (bijOn_last_biRightExtensions_twoSidedHigherBlockMap w hN hn hU)

/-- Higher-block right-special shift (bi-infinite): for `1 ≤ N` and `1 ≤ n`,
`biRightSpecialCount (SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w) n =
biRightSpecialCount w (n + N - 1)` (unconditionally on `α`). -/
theorem biRightSpecialCount_twoSidedHigherBlockMap (w : ℤ → α) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) :
    biRightSpecialCount (SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w) n =
      biRightSpecialCount w (n + N - 1) := by
  have himg : higherBlockDecode hN ''
      biRightSpecialFactorsOfLength (SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w) n =
        biRightSpecialFactorsOfLength w (n + N - 1) := by
    ext u; simp only [Set.mem_image, mem_biRightSpecialFactorsOfLength_iff]
    constructor
    · rintro ⟨U, ⟨hU, hrs⟩, rfl⟩
      exact ⟨image_higherBlockDecode_biLanguageOfLength w hN hn ▸ Set.mem_image_of_mem _ hU,
        (isBiRightSpecial_twoSidedHigherBlockMap_iff w hN hn hU).mp hrs⟩
    · rintro ⟨hu, hrs⟩
      rw [← image_higherBlockDecode_biLanguageOfLength w hN hn] at hu
      rcases hu with ⟨U, hU, rfl⟩
      exact ⟨U, ⟨hU, (isBiRightSpecial_twoSidedHigherBlockMap_iff w hN hn hU).mpr hrs⟩, rfl⟩
  have hinj : Set.InjOn (higherBlockDecode hN)
      (biRightSpecialFactorsOfLength (SymbolicDynamics.FullShift.twoSidedHigherBlockMap N w) n) :=
    (injOn_higherBlockDecode_biLanguageOfLength w hN hn).mono
      (biRightSpecialFactorsOfLength_subset _ _)
  rw [biRightSpecialCount_def, biRightSpecialCount_def, ← himg, hinj.ncard_image]

end HigherBlockComplexity

/-! ### 6. Concrete Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Impulse Boolean word `true, false, false, ...` (`k ↦ decide (k = 0)`). -/
def impulseBool (k : ℕ) : Bool := decide (k = 0)

theorem impulseBool_def (k : ℕ) : impulseBool k = decide (k = 0) := rfl

@[simp, grind =] theorem impulseBool_apply (k : ℕ) : impulseBool k = decide (k = 0) := rfl

private lemma oneSidedComplexity_impulseBool_one : oneSidedComplexity impulseBool 1 = 2 := by
  have hset : oneSidedLanguageOfLength impulseBool 1 = {[true], [false]} := by
    ext u; simp only [mem_oneSidedLanguageOfLength_iff, infSlice_one, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨0, by simp [h]⟩) (fun h ↦ ⟨1, by simp [h]⟩)⟩
    subst hi; cases impulseBool i
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [oneSidedComplexity_def, hset, Set.ncard_pair (by decide)]

/-- Sharpness of `1 ≤ n` in `oneSidedComplexity_higherBlockMap`: at `N = 2` (`1 ≤ N`) and `n = 0`,
`oneSidedComplexity (SymbolicDynamics.FullShift.higherBlockMap 2 impulseBool) 0 = 1 ≠ 2 =
oneSidedComplexity impulseBool (0 + 2 - 1)`. -/
theorem oneSidedComplexity_higherBlockMap_zero_ne :
    oneSidedComplexity (SymbolicDynamics.FullShift.higherBlockMap 2 impulseBool) 0 ≠
      oneSidedComplexity impulseBool (0 + 2 - 1) := by
  rw [oneSidedComplexity_zero, show 0 + 2 - 1 = 1 from rfl, oneSidedComplexity_impulseBool_one]
  decide

/-- Sharpness of `1 ≤ N` in `oneSidedComplexity_higherBlockMap`: at `N = 0` and `n = 2` (`1 ≤ n`),
`oneSidedComplexity (SymbolicDynamics.FullShift.higherBlockMap 0 impulseBool) 2 = 1 ≠ 2 =
oneSidedComplexity impulseBool (2 + 0 - 1)`. -/
theorem oneSidedComplexity_higherBlockMap_blockZero_ne :
    oneSidedComplexity (SymbolicDynamics.FullShift.higherBlockMap 0 impulseBool) 2 ≠
      oneSidedComplexity impulseBool (2 + 0 - 1) := by
  have hsub : oneSidedLanguageOfLength
      (SymbolicDynamics.FullShift.higherBlockMap 0 impulseBool) 2 =
        {infSlice (SymbolicDynamics.FullShift.higherBlockMap 0 impulseBool) 0 2} := by
    ext U; simp only [mem_oneSidedLanguageOfLength_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ hi.symm.trans (List.ext_getElem (by simp) fun _ _ _ ↦
        Subsingleton.elim _ _),
      fun h ↦ ⟨0, h.symm⟩⟩
  rw [oneSidedComplexity_def, hsub, Set.ncard_singleton, show 2 + 0 - 1 = 1 from rfl,
    oneSidedComplexity_impulseBool_one]
  decide

/-- Binary word `false, true, false, false, ...` (`k ↦ decide (k = 1)`), providing a concrete
nonempty right-special factor `[false]` of length `1`. -/
def binaryBranchWord (k : ℕ) : Bool := decide (k = 1)

theorem binaryBranchWord_def (k : ℕ) : binaryBranchWord k = decide (k = 1) := rfl

@[simp, grind =] theorem binaryBranchWord_apply (k : ℕ) :
    binaryBranchWord k = decide (k = 1) := rfl

private lemma slice_two {α : Type*} (w : ℕ → α) (i : ℕ) :
    infSlice w i 2 = [w i, w (i + 1)] := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, infSlice_add, infSlice_one, infSlice_one,
    List.singleton_append]

/-- `[false]` is a right-special factor of `binaryBranchWord`. -/
theorem isRightSpecial_binaryBranchWord_false : IsRightSpecial binaryBranchWord [false] := by
  rw [isRightSpecial_iff]
  refine ⟨true, false, by decide, ?_, ?_⟩
  · exact mem_oneSidedWordFactors_iff.mpr ⟨0, by
      rw [show ([false] ++ [true]).length = 2 from rfl, slice_two]; decide⟩
  · exact mem_oneSidedWordFactors_iff.mpr ⟨2, by
      rw [show ([false] ++ [false]).length = 2 from rfl, slice_two]; decide⟩

/-- Ternary word `0, 1, 0, 2, 0, 0, ...` on `Fin 3`, whose factor `[0]` has `3` right extensions
(`0, 1, 2`), witnessing strict inequality in the lower bound and equality in the upper bound. -/
def ternaryBranchWord (k : ℕ) : Fin 3 := if k = 1 then 1 else if k = 3 then 2 else 0

theorem ternaryBranchWord_def (k : ℕ) :
    ternaryBranchWord k = if k = 1 then 1 else if k = 3 then 2 else 0 := rfl

@[simp, grind =] theorem ternaryBranchWord_apply (k : ℕ) :
    ternaryBranchWord k = if k = 1 then 1 else if k = 3 then 2 else 0 := rfl

private lemma rightExtensions_ternaryBranchWord_zero :
    rightExtensions ternaryBranchWord [0] = Set.univ := by
  ext a
  simp only [mem_rightExtensions_iff, mem_oneSidedWordFactors_iff, List.length_append,
    List.length_singleton, Set.mem_univ, iff_true]
  fin_cases a
  · exact ⟨4, by rw [slice_two]; decide⟩
  · exact ⟨0, by rw [slice_two]; decide⟩
  · exact ⟨2, by rw [slice_two]; decide⟩

/-- `[0]` is right-special in `ternaryBranchWord`. -/
theorem isRightSpecial_ternaryBranchWord_zero : IsRightSpecial ternaryBranchWord [0] := by
  rw [isRightSpecial_iff_two_le_ncard, rightExtensions_ternaryBranchWord_zero, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

private lemma not_isRightSpecial_ternaryBranchWord_of_ne_zero {x : Fin 3} (hx : x ≠ 0) :
    ¬ IsRightSpecial ternaryBranchWord [x] := by
  have honly : ∀ a ∈ rightExtensions ternaryBranchWord [x], a = 0 := by
    intro a ha
    obtain ⟨i, hi⟩ := mem_oneSidedWordFactors_iff.mp (mem_rightExtensions_iff.mp ha)
    rw [List.length_append, List.length_singleton, List.length_singleton, slice_two] at hi
    obtain ⟨h0, h1⟩ := List.cons.inj hi
    have ha_eq : ternaryBranchWord (i + 1) = a := List.singleton_injective h1
    rw [ternaryBranchWord_apply] at h0 ha_eq
    split_ifs at h0 with hi1 hi3
    · subst hi1; simpa using ha_eq.symm
    · subst hi3; simpa using ha_eq.symm
    · exact absurd h0.symm hx
  rintro ⟨a, b, hab, ha, hb⟩
  exact hab ((honly a (mem_rightExtensions_iff.mpr ha)).trans
    (honly b (mem_rightExtensions_iff.mpr hb)).symm)

/-- `[1]` is not right-special in `ternaryBranchWord`. -/
theorem not_isRightSpecial_ternaryBranchWord_one : ¬ IsRightSpecial ternaryBranchWord [1] :=
  not_isRightSpecial_ternaryBranchWord_of_ne_zero (by decide)

private lemma oneSidedComplexity_ternaryBranchWord_one :
    oneSidedComplexity ternaryBranchWord 1 = 3 := by
  apply le_antisymm
  · simpa [Fintype.card_fin] using oneSidedComplexity_le_card_pow ternaryBranchWord 1
  · have hsub : ({[0], [1], [2]} : Set (List (Fin 3))) ⊆
        oneSidedLanguageOfLength ternaryBranchWord 1 := by
      rintro u (rfl | rfl | rfl)
      · exact ⟨0, by rw [infSlice_one]; decide⟩
      · exact ⟨1, by rw [infSlice_one]; decide⟩
      · exact ⟨3, by rw [infSlice_one]; decide⟩
    have hcard : ({[0], [1], [2]} : Set (List (Fin 3))).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
    rw [oneSidedComplexity_def]
    exact hcard.symm.le.trans
      (Set.ncard_le_ncard hsub (oneSidedLanguageOfLength_finite ternaryBranchWord 1))

private lemma rightSpecialFactorsOfLength_ternaryBranchWord_one :
    rightSpecialFactorsOfLength ternaryBranchWord 1 = {[0]} := by
  ext u; rw [mem_rightSpecialFactorsOfLength_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨i, hi⟩, hrs⟩ ↦ ?_, fun h ↦ h ▸
    ⟨⟨0, by rw [infSlice_one]; decide⟩, isRightSpecial_ternaryBranchWord_zero⟩⟩
  rw [infSlice_one] at hi; subst hi
  by_contra hne
  exact not_isRightSpecial_ternaryBranchWord_of_ne_zero (fun h0 ↦ hne (congrArg (· :: []) h0)) hrs

/-- Sharpness of the out-degree-`2` / binary hypothesis in Cassaigne's equality on `Fin 3`:
`oneSidedComplexity ternaryBranchWord 1 + rightSpecialCount ternaryBranchWord 1 <
oneSidedComplexity ternaryBranchWord 2`. -/
theorem oneSidedComplexity_ternaryBranchWord_two_gt :
    oneSidedComplexity ternaryBranchWord 1 + rightSpecialCount ternaryBranchWord 1 <
      oneSidedComplexity ternaryBranchWord 2 := by
  have hrs_cnt : rightSpecialCount ternaryBranchWord 1 = 1 := by
    rw [rightSpecialCount_def, rightSpecialFactorsOfLength_ternaryBranchWord_one,
      Set.ncard_singleton]
  have hcomp2 : oneSidedComplexity ternaryBranchWord 2 = 5 := by
    rw [oneSidedComplexity_succ_eq_finset_sum_special ternaryBranchWord 1,
      oneSidedComplexity_ternaryBranchWord_one]
    have hRS := rightSpecialFactorsOfLength_finite ternaryBranchWord 1
    have hfin : hRS.toFinset = {[0]} := by
      ext u; rw [Set.Finite.mem_toFinset, rightSpecialFactorsOfLength_ternaryBranchWord_one,
        Set.mem_singleton_iff, Finset.mem_singleton]
    rw [hfin, Finset.sum_singleton, rightExtensions_ternaryBranchWord_zero, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [oneSidedComplexity_ternaryBranchWord_one, hrs_cnt, hcomp2]
  decide

/-- Tightness of the `(Fintype.card α - 1) * rightSpecialCount` upper bound on `Fin 3`:
`ternaryBranchWord` attains equality in `oneSidedComplexity_succ_le_add_mul_rightSpecialCount`
at `n = 1`. -/
theorem oneSidedComplexity_ternaryBranchWord_two_eq_upper :
    oneSidedComplexity ternaryBranchWord 2 =
      oneSidedComplexity ternaryBranchWord 1 +
        (Fintype.card (Fin 3) - 1) * rightSpecialCount ternaryBranchWord 1 := by
  have hrs_cnt : rightSpecialCount ternaryBranchWord 1 = 1 := by
    rw [rightSpecialCount_def, rightSpecialFactorsOfLength_ternaryBranchWord_one,
      Set.ncard_singleton]
  have hle : oneSidedComplexity ternaryBranchWord 2 ≤
      oneSidedComplexity ternaryBranchWord 1 +
        (Fintype.card (Fin 3) - 1) * rightSpecialCount ternaryBranchWord 1 :=
    oneSidedComplexity_succ_le_add_mul_rightSpecialCount ternaryBranchWord 1
  have hgt := oneSidedComplexity_ternaryBranchWord_two_gt
  rw [oneSidedComplexity_ternaryBranchWord_one, hrs_cnt] at hle hgt ⊢
  rw [Fintype.card_fin] at hle ⊢
  omega

end Witnesses

end InfiniteWord
