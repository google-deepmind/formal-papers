module

public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite-String Prefix Trees and Bushy Trees

Foundational combinatorics of finite-string prefix trees over $\mathbb{N}$, $h$-bounded strings
and infinite sequences, stems, leaves, $k$-bushy trees, $k$-big sets, and $k$-small sets
underlying bushy-tree forcing in computability theory.

To avoid the `Set.ncard = 0` totalization collapse on infinitely branching trees (such as
`Set.univ`), `Computability.IsBushyAbove` measures branching via extended cardinality
`Set.encard` (`(k : ℕ∞) ≤ (immediateChildren T τ).encard`), with the exact `Set.ncard`
equivalence `Computability.isBushyAbove_iff_ncard_of_finite` proved for finite trees.

## Main declarations

- Prefix-order helpers & initial segments: `Computability.isPrefix_antisymm`,
  `Computability.isPrefix_or_isPrefix_of_isPrefix_right`,
  `Computability.isPrefix_append_singleton_iff`, `Computability.seqPrefix`,
  `Computability.IsSeqPrefix`, `Computability.isSeqPrefix_iff_eq_seqPrefix`.
- Bounded strings & sequences: `Computability.boundedStrings`, `Computability.boundedSeqs`,
  `Computability.IsLeBounded`, `Computability.boundedStringsLtLength`,
  `Computability.finite_boundedStringsLtLength`.
- Prefix trees, stems, leaves, & bushy trees: `Computability.IsPrefixTree`,
  `Computability.IsTreePath`, `Computability.prefixes`, `Computability.HasTreeStem`,
  `Computability.immediateChildren`, `Computability.IsTreeLeaf`, `Computability.treeLeaves`,
  `Computability.exists_mem_treeLeaves_of_mem`, `Computability.IsBushyAbove`,
  `Computability.isBushyAbove_iff_ncard_of_finite`,
  `Computability.subset_boundedStrings_of_treeLeaves_subset`, `Computability.heightOneTree`,
  `Computability.boundedExtTree`.
- Big/small sets & core forcing lemmas: `Computability.IsBigAbove`,
  `Computability.IsSmallAbove`, `Computability.IsBigAbove.concat`,
  `Computability.isBigAbove_biUnion`,
  `Computability.exists_subset_isBushyAbove_of_treeLeaves_subset_union`,
  `Computability.exists_subset_isBushyAbove_of_treeLeaves_subset_union_two_mul`,
  `Computability.IsSmallAbove.union`, `Computability.IsSmallAbove.biUnion`,
  `Computability.IsBigAbove.of_union`, `Computability.IsBigAbove.of_union_two_mul`.
-/

@[expose] public section

namespace Computability

/-! ### Prefix-order helpers and initial segments -/

section PrefixAndSeqPrefix

/-- Mutual prefixes of finite lists of natural numbers are equal. -/
theorem isPrefix_antisymm {σ τ : List ℕ} (h₁ : σ <+: τ) (h₂ : τ <+: σ) : σ = τ := by
  rcases h₁ with ⟨s, rfl⟩
  have hlen : (σ ++ s).length ≤ σ.length := h₂.length_le
  simp only [List.length_append] at hlen
  have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [hs]

/-- Two prefixes of a common string of natural numbers are comparable in prefix order. -/
theorem isPrefix_or_isPrefix_of_isPrefix_right {σ ρ τ : List ℕ}
    (h₁ : σ <+: τ) (h₂ : ρ <+: τ) : σ <+: ρ ∨ ρ <+: σ := by
  have h₁' := List.prefix_iff_eq_take.mp h₁
  have h₂' := List.prefix_iff_eq_take.mp h₂
  rcases le_total σ.length ρ.length with hle | hle
  · refine Or.inl (List.prefix_iff_eq_take.mpr ?_)
    conv_rhs => rw [h₂']
    rw [List.take_take, Nat.min_eq_left hle, ← h₁']
  · refine Or.inr (List.prefix_iff_eq_take.mpr ?_)
    conv_rhs => rw [h₁']
    rw [List.take_take, Nat.min_eq_left hle, ← h₂']

private lemma eq_of_isPrefix_of_length_eq {σ ρ τ : List ℕ}
    (h₁ : σ <+: τ) (h₂ : ρ <+: τ) (hlen : σ.length = ρ.length) : σ = ρ := by
  have h₁' := List.prefix_iff_eq_take.mp h₁
  have h₂' := List.prefix_iff_eq_take.mp h₂
  rw [h₁', h₂', hlen]

/-- A string is a prefix of `σ ++ [a]` iff it is a prefix of `σ` or equal to `σ ++ [a]`. -/
theorem isPrefix_append_singleton_iff {ρ σ : List ℕ} {a : ℕ} :
    ρ <+: σ ++ [a] ↔ ρ <+: σ ∨ ρ = σ ++ [a] := by
  constructor
  · intro h
    rcases Nat.eq_or_lt_of_le h.length_le with hlen | hlt
    · exact Or.inr (eq_of_isPrefix_of_length_eq h (List.prefix_refl _) hlen)
    · have hle : ρ.length ≤ σ.length := by
        simp only [List.length_append, List.length_singleton] at hlt
        omega
      refine Or.inl (List.prefix_iff_eq_take.mpr ?_)
      rw [← List.take_append_of_le_length hle, ← List.prefix_iff_eq_take.mp h]
  · rintro (h | rfl)
    · exact h.trans (List.prefix_append σ [a])
    · exact List.prefix_refl _

private lemma exists_append_singleton_isPrefix_of_isPrefix_ne {τ ρ : List ℕ}
    (hpre : τ <+: ρ) (hne : ρ ≠ τ) : ∃ a : ℕ, τ ++ [a] <+: ρ := by
  rcases hpre with ⟨s, rfl⟩
  cases s with
  | nil => exact absurd (by simp) hne
  | cons a s' => exact ⟨a, s', by simp [List.append_assoc]⟩

/-- The finite initial segment `seqPrefix f n` of length `n` of a sequence `f : ℕ → ℕ`. -/
def seqPrefix (f : ℕ → ℕ) (n : ℕ) : List ℕ :=
  List.ofFn fun i : Fin n ↦ f i

lemma seqPrefix_def (f : ℕ → ℕ) (n : ℕ) :
    seqPrefix f n = List.ofFn fun i : Fin n ↦ f i := rfl

@[simp, grind =] lemma length_seqPrefix (f : ℕ → ℕ) (n : ℕ) : (seqPrefix f n).length = n := by
  simp [seqPrefix_def]

@[simp, grind =] lemma getElem_seqPrefix (f : ℕ → ℕ) (n i : ℕ)
    (hi : i < (seqPrefix f n).length) : (seqPrefix f n)[i] = f i := by
  simp [seqPrefix_def]

@[simp, grind =] lemma seqPrefix_zero (f : ℕ → ℕ) : seqPrefix f 0 = [] := by
  simp [seqPrefix_def]

/-- Recurrence appending `f n` when extending `seqPrefix f n` to length `n + 1`. -/
theorem seqPrefix_succ (f : ℕ → ℕ) (n : ℕ) :
    seqPrefix f (n + 1) = seqPrefix f n ++ [f n] := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  by_cases hi : i < n
  · have hi' : i < (seqPrefix f n).length := by simpa using hi
    simp [List.getElem_append_left hi']
  · have hieq : i = n := by simp only [length_seqPrefix] at h₁; omega
    subst hieq
    simp

/-- Shorter initial segments of `f` are prefixes of longer initial segments. -/
theorem seqPrefix_isPrefix_seqPrefix {f : ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n) :
    seqPrefix f m <+: seqPrefix f n := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih => rw [seqPrefix_succ]; exact ih.trans (List.prefix_append _ _)

/-- Predicate asserting that a finite string `σ : List ℕ` is an initial segment of `f : ℕ → ℕ`. -/
def IsSeqPrefix (σ : List ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i (hi : i < σ.length), σ[i] = f i

lemma isSeqPrefix_def (σ : List ℕ) (f : ℕ → ℕ) :
    IsSeqPrefix σ f = ∀ i (hi : i < σ.length), σ[i] = f i := rfl

@[simp, grind =] lemma isSeqPrefix_iff {σ : List ℕ} {f : ℕ → ℕ} :
    IsSeqPrefix σ f ↔ ∀ i (hi : i < σ.length), σ[i] = f i := Iff.rfl

/-- A finite string `σ` is an initial segment of `f` iff `σ = seqPrefix f σ.length`. -/
theorem isSeqPrefix_iff_eq_seqPrefix {σ : List ℕ} {f : ℕ → ℕ} :
    IsSeqPrefix σ f ↔ σ = seqPrefix f σ.length := by
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simpa [getElem_seqPrefix] using h i hi₁
  · intro heq i hi
    have hopt := congrArg (fun l : List ℕ ↦ l[i]?) heq
    simpa [hi] using hopt

@[simp high] lemma isSeqPrefix_nil (f : ℕ → ℕ) : IsSeqPrefix [] f := fun _ hi ↦ by simp at hi

lemma isSeqPrefix_seqPrefix (f : ℕ → ℕ) (n : ℕ) : IsSeqPrefix (seqPrefix f n) f := fun _ _ ↦ by simp

/-- Any prefix of an initial segment of `f` is also an initial segment of `f`. -/
lemma IsSeqPrefix.of_isPrefix {σ τ : List ℕ} {f : ℕ → ℕ}
    (h : IsSeqPrefix τ f) (hpre : σ <+: τ) : IsSeqPrefix σ f := by
  intro i hi
  rw [← h i (lt_of_lt_of_le hi hpre.length_le)]
  rcases hpre with ⟨s, rfl⟩
  simp [List.getElem_append_left hi]

end PrefixAndSeqPrefix

/-! ### Bounded strings and sequences -/

section BoundedStringsAndSeqs

/-- The set $h^{<\omega}$ of finite strings $\sigma$ with $\sigma[i] < h(i)$ at every position. -/
def boundedStrings (h : ℕ → ℕ) : Set (List ℕ) :=
  {σ | ∀ i (hi : i < σ.length), σ[i] < h i}

lemma boundedStrings_def (h : ℕ → ℕ) :
    boundedStrings h = {σ | ∀ i (hi : i < σ.length), σ[i] < h i} := rfl

@[simp, grind =] lemma mem_boundedStrings_iff {h : ℕ → ℕ} {σ : List ℕ} :
    σ ∈ boundedStrings h ↔ ∀ i (hi : i < σ.length), σ[i] < h i := Iff.rfl

@[simp high] lemma nil_mem_boundedStrings (h : ℕ → ℕ) : ([] : List ℕ) ∈ boundedStrings h :=
  fun _ hi ↦ by simp at hi

/-- Extending a string by one element preserves `h`-boundedness iff the string is `h`-bounded
and the appended element lies below `h σ.length`. -/
theorem append_singleton_mem_boundedStrings_iff {h : ℕ → ℕ} {σ : List ℕ} {a : ℕ} :
    σ ++ [a] ∈ boundedStrings h ↔ σ ∈ boundedStrings h ∧ a < h σ.length := by
  constructor
  · intro hmem
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have h1 := hmem i (by simp; omega)
      rwa [List.getElem_append_left hi] at h1
    · simpa using hmem σ.length (by simp)
  · rintro ⟨hσ, ha⟩ i hi
    by_cases hlt : i < σ.length
    · simpa [List.getElem_append_left hlt] using hσ i hlt
    · have hieq : i = σ.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      subst hieq; simpa using ha

lemma mem_boundedStrings_of_isPrefix {h : ℕ → ℕ} {σ τ : List ℕ}
    (hτ : τ ∈ boundedStrings h) (hpre : σ <+: τ) : σ ∈ boundedStrings h := by
  intro i hi
  rcases hpre with ⟨s, rfl⟩
  have h1 := hτ i (by simp; omega)
  rwa [List.getElem_append_left hi] at h1

lemma boundedStrings_mono {h₁ h₂ : ℕ → ℕ} (hle : ∀ i, h₁ i ≤ h₂ i) :
    boundedStrings h₁ ⊆ boundedStrings h₂ :=
  fun _ hσ i hi ↦ lt_of_lt_of_le (hσ i hi) (hle i)

/-- The set $h^\omega$ of infinite sequences $f : \mathbb{N} \to \mathbb{N}$ satisfying
$f(i) < h(i)$ for all $i$. -/
def boundedSeqs (h : ℕ → ℕ) : Set (ℕ → ℕ) :=
  {f | ∀ i, f i < h i}

lemma boundedSeqs_def (h : ℕ → ℕ) : boundedSeqs h = {f | ∀ i, f i < h i} := rfl

@[simp, grind =] lemma mem_boundedSeqs_iff {h : ℕ → ℕ} {f : ℕ → ℕ} :
    f ∈ boundedSeqs h ↔ ∀ i, f i < h i := Iff.rfl

/-- An infinite sequence lies in `boundedSeqs h` iff every finite initial segment of it lies in
`boundedStrings h`. -/
theorem mem_boundedSeqs_iff_forall_isSeqPrefix {h : ℕ → ℕ} {f : ℕ → ℕ} :
    f ∈ boundedSeqs h ↔ ∀ σ, IsSeqPrefix σ f → σ ∈ boundedStrings h := by
  constructor
  · intro hf σ hpre i hi; rw [hpre i hi]; exact hf i
  · intro h i
    have hmem := h (seqPrefix f (i + 1)) (isSeqPrefix_seqPrefix f (i + 1))
    simpa using hmem i (by simp)

lemma mem_boundedSeqs_add_one_iff {h : ℕ → ℕ} {f : ℕ → ℕ} :
    f ∈ boundedSeqs (fun i ↦ h i + 1) ↔ ∀ i, f i ≤ h i := by
  simp only [mem_boundedSeqs_iff, Nat.lt_succ_iff]

/-- Predicate asserting that `f : ℕ → ℕ` is pointwise bounded above by `h` (`f i ≤ h i`). -/
def IsLeBounded (h : ℕ → ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i, f i ≤ h i

lemma isLeBounded_def (h : ℕ → ℕ) (f : ℕ → ℕ) : IsLeBounded h f = ∀ i, f i ≤ h i := rfl

@[simp, grind =] lemma isLeBounded_iff {h : ℕ → ℕ} {f : ℕ → ℕ} :
    IsLeBounded h f ↔ ∀ i, f i ≤ h i := Iff.rfl

lemma IsLeBounded.of_mem_boundedSeqs {h : ℕ → ℕ} {f : ℕ → ℕ}
    (hf : f ∈ boundedSeqs h) : IsLeBounded h f :=
  fun i ↦ Nat.le_of_lt (hf i)

lemma isLeBounded_iff_mem_boundedSeqs_add_one {h : ℕ → ℕ} {f : ℕ → ℕ} :
    IsLeBounded h f ↔ f ∈ boundedSeqs (fun i ↦ h i + 1) :=
  mem_boundedSeqs_add_one_iff.symm

/-- The slice of `h`-bounded strings of length strictly less than `n`. -/
def boundedStringsLtLength (h : ℕ → ℕ) (n : ℕ) : Set (List ℕ) :=
  {σ ∈ boundedStrings h | σ.length < n}

lemma boundedStringsLtLength_def (h : ℕ → ℕ) (n : ℕ) :
    boundedStringsLtLength h n = {σ ∈ boundedStrings h | σ.length < n} := rfl

@[simp, grind =] lemma mem_boundedStringsLtLength_iff {h : ℕ → ℕ} {n : ℕ} {σ : List ℕ} :
    σ ∈ boundedStringsLtLength h n ↔ σ ∈ boundedStrings h ∧ σ.length < n := Iff.rfl

private lemma finite_boundedStrings_eq_length (h : ℕ → ℕ) (k : ℕ) :
    {σ ∈ boundedStrings h | σ.length = k}.Finite := by
  refine (Set.finite_range fun g : (i : Fin k) → Fin (h i) ↦
      List.ofFn fun i : Fin k ↦ (g i).val).subset ?_
  rintro σ ⟨hσ, rfl⟩
  refine ⟨fun i ↦ ⟨σ[i.val], hσ i.val i.isLt⟩, List.ext_getElem (by simp) fun i _ _ ↦ by simp⟩

/-- For every `h : ℕ → ℕ` and `n : ℕ`, `boundedStringsLtLength h n` is finite. -/
theorem finite_boundedStringsLtLength (h : ℕ → ℕ) (n : ℕ) :
    (boundedStringsLtLength h n).Finite := by
  have hsub : boundedStringsLtLength h n ⊆
      ⋃ k : Fin n, {σ ∈ boundedStrings h | σ.length = k.val} := by
    rintro σ ⟨hσ, hlen⟩
    exact Set.mem_iUnion.mpr ⟨⟨σ.length, hlen⟩, hσ, rfl⟩
  exact (Set.finite_iUnion fun k : Fin n ↦ finite_boundedStrings_eq_length h k.val).subset hsub

end BoundedStringsAndSeqs

/-! ### Prefix trees, stems, leaves, and bushy trees -/

section PrefixTreesAndBushiness

/-- A set `T : Set (List ℕ)` is a prefix tree if it is downward closed under prefixes. -/
def IsPrefixTree (T : Set (List ℕ)) : Prop :=
  ∀ ⦃σ τ⦄, τ ∈ T → σ <+: τ → σ ∈ T

lemma isPrefixTree_def (T : Set (List ℕ)) :
    IsPrefixTree T = ∀ ⦃σ τ⦄, τ ∈ T → σ <+: τ → σ ∈ T := rfl

lemma isPrefixTree_iff {T : Set (List ℕ)} :
    IsPrefixTree T ↔ ∀ ⦃σ τ⦄, τ ∈ T → σ <+: τ → σ ∈ T := Iff.rfl

lemma isPrefixTree_boundedStrings (h : ℕ → ℕ) : IsPrefixTree (boundedStrings h) :=
  fun _ _ hτ hpre ↦ mem_boundedStrings_of_isPrefix hτ hpre

lemma IsPrefixTree.union {T₁ T₂ : Set (List ℕ)}
    (h₁ : IsPrefixTree T₁) (h₂ : IsPrefixTree T₂) : IsPrefixTree (T₁ ∪ T₂) := by
  rintro σ τ (hτ | hτ) hpre
  · exact Or.inl (h₁ hτ hpre)
  · exact Or.inr (h₂ hτ hpre)

lemma IsPrefixTree.biUnion {ι : Type*} {s : Set ι} {F : ι → Set (List ℕ)}
    (hF : ∀ i ∈ s, IsPrefixTree (F i)) : IsPrefixTree (⋃ i ∈ s, F i) := by
  intro σ τ hτ hpre
  rcases Set.mem_iUnion₂.mp hτ with ⟨i, hi, hτi⟩
  exact Set.mem_iUnion₂.mpr ⟨i, hi, hF i hi hτi hpre⟩

/-- An infinite sequence `f : ℕ → ℕ` is a path through `T` if `seqPrefix f n ∈ T` for all `n`. -/
def IsTreePath (T : Set (List ℕ)) (f : ℕ → ℕ) : Prop :=
  ∀ n, seqPrefix f n ∈ T

lemma isTreePath_def (T : Set (List ℕ)) (f : ℕ → ℕ) :
    IsTreePath T f = ∀ n, seqPrefix f n ∈ T := rfl

@[simp, grind =] lemma isTreePath_iff {T : Set (List ℕ)} {f : ℕ → ℕ} :
    IsTreePath T f ↔ ∀ n, seqPrefix f n ∈ T := Iff.rfl

lemma isTreePath_boundedStrings_iff {h : ℕ → ℕ} {f : ℕ → ℕ} :
    IsTreePath (boundedStrings h) f ↔ f ∈ boundedSeqs h := by
  constructor
  · intro hp i; simpa using hp (i + 1) i (by simp)
  · intro hf n i hi; simpa using hf i

/-- The finite prefix closure `{τ | τ <+: σ}` of a string `σ`. -/
def prefixes (σ : List ℕ) : Set (List ℕ) :=
  {τ | τ <+: σ}

lemma prefixes_def (σ : List ℕ) : prefixes σ = {τ | τ <+: σ} := rfl

@[simp, grind =] lemma mem_prefixes_iff {σ τ : List ℕ} : τ ∈ prefixes σ ↔ τ <+: σ := Iff.rfl

/-- Every string has finitely many prefixes. -/
theorem finite_prefixes (σ : List ℕ) : (prefixes σ).Finite := by
  refine (Set.finite_range fun k : Fin (σ.length + 1) ↦ σ.take k.val).subset fun τ hτ ↦ ?_
  exact ⟨⟨τ.length, Nat.lt_succ_of_le hτ.length_le⟩, (List.prefix_iff_eq_take.mp hτ).symm⟩

lemma isPrefixTree_prefixes (σ : List ℕ) : IsPrefixTree (prefixes σ) :=
  fun _ _ hτ hpre ↦ hpre.trans hτ

/-- Predicate asserting that `σ` is a stem of `T`: `σ ∈ T` and every node of `T` is comparable
to `σ` in the prefix order. -/
def HasTreeStem (σ : List ℕ) (T : Set (List ℕ)) : Prop :=
  σ ∈ T ∧ ∀ τ ∈ T, σ <+: τ ∨ τ <+: σ

lemma hasTreeStem_def (σ : List ℕ) (T : Set (List ℕ)) :
    HasTreeStem σ T = (σ ∈ T ∧ ∀ τ ∈ T, σ <+: τ ∨ τ <+: σ) := rfl

@[simp, grind =] lemma hasTreeStem_iff {σ : List ℕ} {T : Set (List ℕ)} :
    HasTreeStem σ T ↔ σ ∈ T ∧ ∀ τ ∈ T, σ <+: τ ∨ τ <+: σ := Iff.rfl

lemma hasTreeStem_prefixes_of_isPrefix {σ τ : List ℕ} (hpre : σ <+: τ) :
    HasTreeStem σ (prefixes τ) :=
  ⟨hpre, fun _ hρ ↦ isPrefix_or_isPrefix_of_isPrefix_right hpre hρ⟩

/-- The set of immediate children `{ρ ∈ T | ∃ a, ρ = τ ++ [a]}` of a node `τ` in `T`. -/
def immediateChildren (T : Set (List ℕ)) (τ : List ℕ) : Set (List ℕ) :=
  {ρ ∈ T | ∃ a : ℕ, ρ = τ ++ [a]}

lemma immediateChildren_def (T : Set (List ℕ)) (τ : List ℕ) :
    immediateChildren T τ = {ρ ∈ T | ∃ a : ℕ, ρ = τ ++ [a]} := rfl

@[simp, grind =] lemma mem_immediateChildren_iff {T : Set (List ℕ)} {τ ρ : List ℕ} :
    ρ ∈ immediateChildren T τ ↔ ρ ∈ T ∧ ∃ a : ℕ, ρ = τ ++ [a] := Iff.rfl

lemma immediateChildren_subset (T : Set (List ℕ)) (τ : List ℕ) :
    immediateChildren T τ ⊆ T := fun _ h ↦ h.1

lemma immediateChildren_mono {T₁ T₂ : Set (List ℕ)} (hsub : T₁ ⊆ T₂) (τ : List ℕ) :
    immediateChildren T₁ τ ⊆ immediateChildren T₂ τ := fun _ ⟨hρ, ha⟩ ↦ ⟨hsub hρ, ha⟩

/-- A string `τ` is a leaf of `T` if `τ ∈ T` and `T` contains no strict extension of `τ`. -/
def IsTreeLeaf (T : Set (List ℕ)) (τ : List ℕ) : Prop :=
  τ ∈ T ∧ ∀ ρ ∈ T, τ <+: ρ → ρ = τ

lemma isTreeLeaf_def (T : Set (List ℕ)) (τ : List ℕ) :
    IsTreeLeaf T τ = (τ ∈ T ∧ ∀ ρ ∈ T, τ <+: ρ → ρ = τ) := rfl

@[simp, grind =] lemma isTreeLeaf_iff {T : Set (List ℕ)} {τ : List ℕ} :
    IsTreeLeaf T τ ↔ τ ∈ T ∧ ∀ ρ ∈ T, τ <+: ρ → ρ = τ := Iff.rfl

/-- In a prefix tree, a node `τ ∈ T` is a leaf iff it has no immediate children in `T`. -/
theorem isTreeLeaf_iff_immediateChildren_eq_empty {T : Set (List ℕ)}
    (hpref : IsPrefixTree T) {τ : List ℕ} (hτ : τ ∈ T) :
    IsTreeLeaf T τ ↔ immediateChildren T τ = ∅ := by
  constructor
  · intro hleaf
    ext ρ
    simp only [mem_immediateChildren_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hρ ⟨a, rfl⟩
    have hlen := congrArg List.length (hleaf.2 (τ ++ [a]) hρ (List.prefix_append τ [a]))
    simp at hlen
  · intro hempty
    refine ⟨hτ, fun ρ hρ hpre ↦ ?_⟩
    by_contra hne
    obtain ⟨a, ha⟩ := exists_append_singleton_isPrefix_of_isPrefix_ne hpre hne
    have hmem : τ ++ [a] ∈ immediateChildren T τ := ⟨hpref hρ ha, a, rfl⟩
    rw [hempty] at hmem
    exact hmem

/-- The set of all leaves of a tree `T`. -/
def treeLeaves (T : Set (List ℕ)) : Set (List ℕ) :=
  {τ | IsTreeLeaf T τ}

lemma treeLeaves_def (T : Set (List ℕ)) : treeLeaves T = {τ | IsTreeLeaf T τ} := rfl

@[simp, grind =] lemma mem_treeLeaves_iff {T : Set (List ℕ)} {τ : List ℕ} :
    τ ∈ treeLeaves T ↔ IsTreeLeaf T τ := Iff.rfl

lemma treeLeaves_subset (T : Set (List ℕ)) : treeLeaves T ⊆ T := fun _ h ↦ h.1

lemma HasTreeStem.isPrefix_of_mem_treeLeaves {σ : List ℕ} {T : Set (List ℕ)}
    (hstem : HasTreeStem σ T) {ℓ : List ℕ} (hℓ : ℓ ∈ treeLeaves T) : σ <+: ℓ := by
  rcases hstem.2 ℓ hℓ.1 with h | h
  · exact h
  · rw [hℓ.2 σ hstem.1 h]

/-- Leaves of any set `T` are pairwise prefix-free: comparable leaves are equal. -/
theorem eq_of_isPrefix_of_mem_treeLeaves {T : Set (List ℕ)} {ℓ₁ ℓ₂ : List ℕ}
    (h₁ : ℓ₁ ∈ treeLeaves T) (h₂ : ℓ₂ ∈ treeLeaves T) (hpre : ℓ₁ <+: ℓ₂) : ℓ₁ = ℓ₂ :=
  (h₁.2 ℓ₂ h₂.1 hpre).symm

@[simp] lemma treeLeaves_prefixes (σ : List ℕ) : treeLeaves (prefixes σ) = {σ} := by
  ext τ
  simp only [mem_treeLeaves_iff, isTreeLeaf_iff, mem_prefixes_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hτσ, hmax⟩
    exact (hmax σ (List.prefix_refl σ) hτσ).symm
  · rintro rfl
    exact ⟨List.prefix_refl τ, fun ρ hρ hσρ ↦ isPrefix_antisymm hρ hσρ⟩

/-- Every element of a finite set `T : Set (List ℕ)` extends to a leaf of `T`. -/
theorem exists_mem_treeLeaves_of_mem {T : Set (List ℕ)} (hfin : T.Finite)
    {τ : List ℕ} (hτ : τ ∈ T) : ∃ ℓ ∈ treeLeaves T, τ <+: ℓ := by
  classical
  let S : Set (List ℕ) := {ρ ∈ T | τ <+: ρ}
  have hS_fin : S.Finite := hfin.subset fun _ h ↦ h.1
  have hS_ne : hS_fin.toFinset.Nonempty := ⟨τ, hS_fin.mem_toFinset.mpr ⟨hτ, List.prefix_refl τ⟩⟩
  obtain ⟨ℓ, hℓF, hmax⟩ := Finset.exists_max_image hS_fin.toFinset List.length hS_ne
  obtain ⟨hℓT, hτℓ⟩ := hS_fin.mem_toFinset.mp hℓF
  refine ⟨ℓ, ⟨hℓT, fun ρ hρ hℓρ ↦ ?_⟩, hτℓ⟩
  have hle : ρ.length ≤ ℓ.length := hmax ρ (hS_fin.mem_toFinset.mpr ⟨hρ, hτℓ.trans hℓρ⟩)
  exact (eq_of_isPrefix_of_length_eq hℓρ (List.prefix_refl ρ) (le_antisymm hℓρ.length_le hle)).symm

/-- A tree `T` is `k`-bushy above `σ` if it is a prefix tree with stem `σ` and every non-leaf
extension `τ` of `σ` in `T` has at least `k` immediate children (measured by `Set.encard` so
that infinitely branching trees are `k`-bushy for all `k`). -/
def IsBushyAbove (k : ℕ) (σ : List ℕ) (T : Set (List ℕ)) : Prop :=
  IsPrefixTree T ∧ HasTreeStem σ T ∧
    ∀ τ ∈ T, σ <+: τ → ¬ IsTreeLeaf T τ → (k : ℕ∞) ≤ (immediateChildren T τ).encard

lemma isBushyAbove_def (k : ℕ) (σ : List ℕ) (T : Set (List ℕ)) :
    IsBushyAbove k σ T =
      (IsPrefixTree T ∧ HasTreeStem σ T ∧
        ∀ τ ∈ T, σ <+: τ → ¬ IsTreeLeaf T τ → (k : ℕ∞) ≤ (immediateChildren T τ).encard) := rfl

lemma isBushyAbove_iff {k : ℕ} {σ : List ℕ} {T : Set (List ℕ)} :
    IsBushyAbove k σ T ↔
      IsPrefixTree T ∧ HasTreeStem σ T ∧
        ∀ τ ∈ T, σ <+: τ → ¬ IsTreeLeaf T τ → (k : ℕ∞) ≤ (immediateChildren T τ).encard := Iff.rfl

lemma IsBushyAbove.isPrefixTree {k : ℕ} {σ : List ℕ} {T : Set (List ℕ)}
    (h : IsBushyAbove k σ T) : IsPrefixTree T := h.1

lemma IsBushyAbove.hasTreeStem {k : ℕ} {σ : List ℕ} {T : Set (List ℕ)}
    (h : IsBushyAbove k σ T) : HasTreeStem σ T := h.2.1

/-- For any finite tree `T`, `k`-bushiness above `σ` is equivalently expressed via `Set.ncard`. -/
theorem isBushyAbove_iff_ncard_of_finite {k : ℕ} {σ : List ℕ} {T : Set (List ℕ)}
    (hfin : T.Finite) :
    IsBushyAbove k σ T ↔
      IsPrefixTree T ∧ HasTreeStem σ T ∧
        ∀ τ ∈ T, σ <+: τ → ¬ IsTreeLeaf T τ → k ≤ (immediateChildren T τ).ncard := by
  simp only [isBushyAbove_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun τ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hcfin : (immediateChildren T τ).Finite := hfin.subset (immediateChildren_subset T τ)
  rw [← hcfin.cast_ncard_eq, Nat.cast_le]

lemma isBushyAbove_prefixes (k : ℕ) (σ : List ℕ) : IsBushyAbove k σ (prefixes σ) := by
  refine ⟨isPrefixTree_prefixes σ, hasTreeStem_prefixes_of_isPrefix (List.prefix_refl σ), ?_⟩
  intro τ hτ hστ hnl
  obtain rfl : τ = σ := isPrefix_antisymm hτ hστ
  exact absurd (by rw [← mem_treeLeaves_iff, treeLeaves_prefixes]; rfl) hnl

lemma IsBushyAbove.anti_k {k₁ k₂ : ℕ} {σ : List ℕ} {T : Set (List ℕ)}
    (h : IsBushyAbove k₂ σ T) (hk : k₁ ≤ k₂) : IsBushyAbove k₁ σ T :=
  ⟨h.1, h.2.1, fun τ hτ hστ hnl ↦ le_trans (Nat.cast_le.mpr hk) (h.2.2 τ hτ hστ hnl)⟩

/-- If every leaf of a finite set `T` belongs to `B ⊆ boundedStrings h`, then
`T ⊆ boundedStrings h`. -/
theorem subset_boundedStrings_of_treeLeaves_subset {h : ℕ → ℕ} {B T : Set (List ℕ)}
    (hB : B ⊆ boundedStrings h) (hfin : T.Finite) (hleaves : treeLeaves T ⊆ B) :
    T ⊆ boundedStrings h := by
  intro τ hτ
  obtain ⟨ℓ, hℓ, hτℓ⟩ := exists_mem_treeLeaves_of_mem hfin hτ
  exact mem_boundedStrings_of_isPrefix (hB (hleaves hℓ)) hτℓ

/-- The height-one tree above stem `σ` attaching one-step extensions `σ ++ [a]` for `a ∈ S`. -/
def heightOneTree (σ : List ℕ) (S : Set ℕ) : Set (List ℕ) :=
  prefixes σ ∪ (fun a ↦ σ ++ [a]) '' S

lemma heightOneTree_def (σ : List ℕ) (S : Set ℕ) :
    heightOneTree σ S = prefixes σ ∪ (fun a ↦ σ ++ [a]) '' S := rfl

@[simp, grind =] lemma mem_heightOneTree_iff {σ τ : List ℕ} {S : Set ℕ} :
    τ ∈ heightOneTree σ S ↔ τ <+: σ ∨ ∃ a ∈ S, σ ++ [a] = τ := Iff.rfl

/-- `heightOneTree σ S` is finite whenever `S` is finite. -/
theorem finite_heightOneTree {σ : List ℕ} {S : Set ℕ} (hS : S.Finite) :
    (heightOneTree σ S).Finite :=
  (finite_prefixes σ).union (hS.image fun a ↦ σ ++ [a])

lemma isPrefixTree_heightOneTree (σ : List ℕ) (S : Set ℕ) :
    IsPrefixTree (heightOneTree σ S) := by
  rintro ρ τ (hτ | ⟨a, ha, rfl⟩) hpre
  · exact Or.inl (hpre.trans hτ)
  · rcases isPrefix_append_singleton_iff.mp hpre with hρσ | rfl
    · exact Or.inl hρσ
    · exact Or.inr ⟨a, ha, rfl⟩

lemma hasTreeStem_heightOneTree (σ : List ℕ) (S : Set ℕ) :
    HasTreeStem σ (heightOneTree σ S) := by
  refine ⟨Or.inl (List.prefix_refl σ), ?_⟩
  rintro τ (hτ | ⟨a, _, rfl⟩)
  · exact Or.inr hτ
  · exact Or.inl (List.prefix_append σ [a])

lemma immediateChildren_heightOneTree (σ : List ℕ) (S : Set ℕ) :
    immediateChildren (heightOneTree σ S) σ = (fun a ↦ σ ++ [a]) '' S := by
  ext ρ
  simp only [mem_immediateChildren_iff, mem_heightOneTree_iff, Set.mem_image]
  constructor
  · rintro ⟨hρ | ⟨b, hb, rfl⟩, a, hab⟩
    · have hlen := hρ.length_le; rw [hab] at hlen; simp at hlen
    · exact ⟨b, hb, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Or.inr ⟨a, ha, rfl⟩, a, rfl⟩

private lemma isTreeLeaf_heightOneTree_child {σ : List ℕ} {S : Set ℕ} {a : ℕ} (ha : a ∈ S) :
    IsTreeLeaf (heightOneTree σ S) (σ ++ [a]) := by
  refine ⟨Or.inr ⟨a, ha, rfl⟩, fun ρ hρ hpre ↦ ?_⟩
  rcases hρ with hρ | ⟨b, _, rfl⟩
  · have hlen := hpre.length_le.trans hρ.length_le; simp at hlen
  · exact (eq_of_isPrefix_of_length_eq hpre (List.prefix_refl _) (by simp)).symm

/-- `heightOneTree σ S` is `k`-bushy above `σ` whenever `(k : ℕ∞) ≤ S.encard`. -/
theorem isBushyAbove_heightOneTree {k : ℕ} {σ : List ℕ} {S : Set ℕ}
    (hk : (k : ℕ∞) ≤ S.encard) : IsBushyAbove k σ (heightOneTree σ S) := by
  refine ⟨isPrefixTree_heightOneTree σ S, hasTreeStem_heightOneTree σ S, ?_⟩
  rintro τ (hτ | ⟨a, ha, rfl⟩) hστ hnl
  · obtain rfl : τ = σ := isPrefix_antisymm hτ hστ
    rw [immediateChildren_heightOneTree]
    have hinj : Function.Injective (fun a : ℕ ↦ τ ++ [a]) := fun a b hab ↦ by simpa using hab
    simpa [hinj.encard_image] using hk
  · exact absurd (isTreeLeaf_heightOneTree_child ha) hnl

/-- Finite-set `ncard` specialization of `isBushyAbove_heightOneTree`. -/
theorem isBushyAbove_heightOneTree_of_ncard {k : ℕ} {σ : List ℕ} {S : Set ℕ}
    (hS : S.Finite) (hk : k ≤ S.ncard) : IsBushyAbove k σ (heightOneTree σ S) :=
  isBushyAbove_heightOneTree (by rw [← hS.cast_ncard_eq]; exact Nat.cast_le.mpr hk)

/-- When `S` is nonempty, the leaves of `heightOneTree σ S` are precisely `{σ ++ [a] | a ∈ S}`. -/
theorem treeLeaves_heightOneTree_of_nonempty {σ : List ℕ} {S : Set ℕ} (hS : S.Nonempty) :
    treeLeaves (heightOneTree σ S) = (fun a ↦ σ ++ [a]) '' S := by
  ext τ
  constructor
  · rintro ⟨hτ | ⟨a, ha, rfl⟩, hmax⟩
    · obtain ⟨b, hb⟩ := hS
      have hlen := congrArg List.length
        (hmax (σ ++ [b]) (Or.inr ⟨b, hb, rfl⟩) (hτ.trans (List.prefix_append σ [b])))
      have hle : τ.length ≤ σ.length := hτ.length_le
      simp only [List.length_append, List.length_singleton] at hlen
      omega
    · exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact isTreeLeaf_heightOneTree_child ha

lemma treeLeaves_heightOneTree_subset {σ : List ℕ} {S : Set ℕ} (hS : S.Nonempty) :
    treeLeaves (heightOneTree σ S) ⊆ (fun a ↦ σ ++ [a]) '' S := by
  rw [treeLeaves_heightOneTree_of_nonempty hS]

/-- The tree of `h`-bounded strings comparable with `σ` of length at most `m`. -/
def boundedExtTree (h : ℕ → ℕ) (σ : List ℕ) (m : ℕ) : Set (List ℕ) :=
  {τ ∈ boundedStrings h | (σ <+: τ ∨ τ <+: σ) ∧ τ.length ≤ m}

lemma boundedExtTree_def (h : ℕ → ℕ) (σ : List ℕ) (m : ℕ) :
    boundedExtTree h σ m = {τ ∈ boundedStrings h | (σ <+: τ ∨ τ <+: σ) ∧ τ.length ≤ m} := rfl

@[simp, grind =] lemma mem_boundedExtTree_iff {h : ℕ → ℕ} {σ τ : List ℕ} {m : ℕ} :
    τ ∈ boundedExtTree h σ m ↔ τ ∈ boundedStrings h ∧ (σ <+: τ ∨ τ <+: σ) ∧ τ.length ≤ m := Iff.rfl

/-- `boundedExtTree h σ m` is finite for every `h`, `σ`, and `m`. -/
theorem finite_boundedExtTree (h : ℕ → ℕ) (σ : List ℕ) (m : ℕ) :
    (boundedExtTree h σ m).Finite :=
  (finite_boundedStringsLtLength h (m + 1)).subset fun _ ⟨hτ, _, hlen⟩ ↦
    ⟨hτ, Nat.lt_succ_of_le hlen⟩

lemma isPrefixTree_boundedExtTree (h : ℕ → ℕ) (σ : List ℕ) (m : ℕ) :
    IsPrefixTree (boundedExtTree h σ m) := by
  rintro ρ τ ⟨hτ, hcmp, hlen⟩ hpre
  refine ⟨mem_boundedStrings_of_isPrefix hτ hpre, ?_, hpre.length_le.trans hlen⟩
  rcases hcmp with hστ | hτσ
  · exact isPrefix_or_isPrefix_of_isPrefix_right hστ hpre
  · exact Or.inr (hpre.trans hτσ)

lemma hasTreeStem_boundedExtTree {h : ℕ → ℕ} {σ : List ℕ} {m : ℕ}
    (hσ : σ ∈ boundedStrings h) (hm : σ.length ≤ m) :
    HasTreeStem σ (boundedExtTree h σ m) :=
  ⟨⟨hσ, Or.inl (List.prefix_refl σ), hm⟩, fun _ hτ ↦ hτ.2.1⟩

/-- `boundedExtTree h σ m` is `k`-bushy above `σ` whenever `σ ∈ boundedStrings h`, `σ.length ≤ m`,
and `k ≤ h i` for all `σ.length ≤ i < m`. -/
theorem isBushyAbove_boundedExtTree {h : ℕ → ℕ} {k : ℕ} {σ : List ℕ} {m : ℕ}
    (hσ : σ ∈ boundedStrings h) (hm : σ.length ≤ m)
    (hk : ∀ i, σ.length ≤ i → i < m → k ≤ h i) :
    IsBushyAbove k σ (boundedExtTree h σ m) := by
  refine ⟨isPrefixTree_boundedExtTree h σ m, hasTreeStem_boundedExtTree hσ hm, ?_⟩
  intro τ hτ hστ hnl
  have hlt : τ.length < m := by
    rcases lt_or_eq_of_le hτ.2.2 with h | heq
    · exact h
    · exfalso
      refine hnl ⟨hτ, fun ρ hρ hτρ ↦ ?_⟩
      have hlen : τ.length = ρ.length := le_antisymm hτρ.length_le (hρ.2.2.trans_eq heq.symm)
      exact (eq_of_isPrefix_of_length_eq hτρ (List.prefix_refl ρ) hlen).symm
  have hsub : (fun a : ℕ ↦ τ ++ [a]) '' Set.Iio (h τ.length) ⊆
      immediateChildren (boundedExtTree h σ m) τ := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨append_singleton_mem_boundedStrings_iff.mpr ⟨hτ.1, ha⟩,
      Or.inl (hστ.trans (List.prefix_append τ [a])), by simp; omega⟩, a, rfl⟩
  have hinj : Function.Injective (fun a : ℕ ↦ τ ++ [a]) := fun a b hab ↦ by simpa using hab
  have hcard : ((fun a : ℕ ↦ τ ++ [a]) '' Set.Iio (h τ.length)).encard = (h τ.length : ℕ∞) := by
    have heq : Set.Iio (h τ.length) = (Finset.range (h τ.length) : Set ℕ) := by ext x; simp
    rw [hinj.encard_image, heq, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  exact le_trans (Nat.cast_le.mpr (hk τ.length hστ.length_le hlt))
    (hcard ▸ Set.encard_le_encard hsub)

/-- If `σ ∈ boundedStrings h`, `σ.length ≤ m`, and `0 < h i` for all `σ.length ≤ i < m`, then
the leaves of `boundedExtTree h σ m` are the `h`-bounded extensions of `σ` of length `m`. -/
theorem treeLeaves_boundedExtTree_eq {h : ℕ → ℕ} {σ : List ℕ} {m : ℕ}
    (hσ : σ ∈ boundedStrings h) (hm : σ.length ≤ m)
    (hpos : ∀ i, σ.length ≤ i → i < m → 0 < h i) :
    treeLeaves (boundedExtTree h σ m) = {τ ∈ boundedStrings h | σ <+: τ ∧ τ.length = m} := by
  ext τ
  simp only [mem_treeLeaves_iff, isTreeLeaf_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hτb, hcmp, hlen⟩, hmax⟩
    have hστ : σ <+: τ := by
      rcases hcmp with h | h
      · exact h
      · rw [hmax σ ⟨hσ, Or.inl (List.prefix_refl σ), hm⟩ h]
    have hmeq : τ.length = m := by
      rcases lt_or_eq_of_le hlen with hlt | heq
      · exfalso
        have hchild : τ ++ [0] ∈ boundedExtTree h σ m :=
          ⟨append_singleton_mem_boundedStrings_iff.mpr ⟨hτb, hpos τ.length hστ.length_le hlt⟩,
            Or.inl (hστ.trans (List.prefix_append τ [0])), by simp; omega⟩
        have hclen := congrArg List.length (hmax (τ ++ [0]) hchild (List.prefix_append τ [0]))
        simp at hclen
      · exact heq
    exact ⟨hτb, hστ, hmeq⟩
  · rintro ⟨hτb, hστ, hmeq⟩
    refine ⟨⟨hτb, Or.inl hστ, hmeq.le⟩, fun ρ hρ hτρ ↦ ?_⟩
    have hlen : τ.length = ρ.length := le_antisymm hτρ.length_le (hρ.2.2.trans_eq hmeq.symm)
    exact (eq_of_isPrefix_of_length_eq hτρ (List.prefix_refl ρ) hlen).symm

end PrefixTreesAndBushiness

/-! ### Big sets, small sets, concatenation, leaf splitting, and additivity -/

section BigAndSmallSets

/-- A set `B : Set (List ℕ)` is `k`-big above `σ` if there exists a finite `k`-bushy tree `T`
above `σ` all of whose leaves belong to `B`. -/
def IsBigAbove (k : ℕ) (σ : List ℕ) (B : Set (List ℕ)) : Prop :=
  ∃ T : Set (List ℕ), T.Finite ∧ IsBushyAbove k σ T ∧ treeLeaves T ⊆ B

lemma isBigAbove_def (k : ℕ) (σ : List ℕ) (B : Set (List ℕ)) :
    IsBigAbove k σ B =
      ∃ T : Set (List ℕ), T.Finite ∧ IsBushyAbove k σ T ∧ treeLeaves T ⊆ B := rfl

lemma isBigAbove_iff {k : ℕ} {σ : List ℕ} {B : Set (List ℕ)} :
    IsBigAbove k σ B ↔
      ∃ T : Set (List ℕ), T.Finite ∧ IsBushyAbove k σ T ∧ treeLeaves T ⊆ B := Iff.rfl

/-- Any set containing the stem `σ` is `k`-big above `σ` for every `k : ℕ`. -/
lemma isBigAbove_of_mem (k : ℕ) {σ : List ℕ} {B : Set (List ℕ)} (hσ : σ ∈ B) :
    IsBigAbove k σ B :=
  ⟨prefixes σ, finite_prefixes σ, isBushyAbove_prefixes k σ, by
    rw [treeLeaves_prefixes]; exact Set.singleton_subset_iff.mpr hσ⟩

lemma IsBigAbove.mono_set {k : ℕ} {σ : List ℕ} {B₁ B₂ : Set (List ℕ)}
    (h : IsBigAbove k σ B₁) (hsub : B₁ ⊆ B₂) : IsBigAbove k σ B₂ := by
  rcases h with ⟨T, hfin, hbushy, hleaves⟩
  exact ⟨T, hfin, hbushy, hleaves.trans hsub⟩

lemma IsBigAbove.anti_k {k₁ k₂ : ℕ} {σ : List ℕ} {B : Set (List ℕ)}
    (h : IsBigAbove k₂ σ B) (hk : k₁ ≤ k₂) : IsBigAbove k₁ σ B := by
  rcases h with ⟨T, hfin, hbushy, hleaves⟩
  exact ⟨T, hfin, hbushy.anti_k hk, hleaves⟩

/-- Combined monotonicity in `B` and antitonicity in `k` for `IsBigAbove`. -/
lemma IsBigAbove.mono {k₁ k₂ : ℕ} {σ : List ℕ} {B₁ B₂ : Set (List ℕ)}
    (h : IsBigAbove k₂ σ B₁) (hk : k₁ ≤ k₂) (hsub : B₁ ⊆ B₂) : IsBigAbove k₁ σ B₂ :=
  (h.anti_k hk).mono_set hsub

/-- Characterization of `0`-bigness: `B` is `0`-big above `σ` iff `B` contains an extension of
`σ`. -/
theorem isBigAbove_zero_iff {σ : List ℕ} {B : Set (List ℕ)} :
    IsBigAbove 0 σ B ↔ ∃ τ ∈ B, σ <+: τ := by
  constructor
  · rintro ⟨T, hfin, hbushy, hleaves⟩
    obtain ⟨ℓ, hℓ, hσℓ⟩ := exists_mem_treeLeaves_of_mem hfin hbushy.hasTreeStem.1
    exact ⟨ℓ, hleaves hℓ, hσℓ⟩
  · rintro ⟨τ, hτB, hστ⟩
    exact ⟨prefixes τ, finite_prefixes τ,
      ⟨isPrefixTree_prefixes τ, hasTreeStem_prefixes_of_isPrefix hστ, fun _ _ _ _ ↦ by simp⟩,
      by rw [treeLeaves_prefixes]; exact Set.singleton_subset_iff.mpr hτB⟩

lemma IsBigAbove.mem_boundedStrings {h : ℕ → ℕ} {k : ℕ} {σ : List ℕ} {B : Set (List ℕ)}
    (hbig : IsBigAbove k σ B) (hB : B ⊆ boundedStrings h) : σ ∈ boundedStrings h := by
  rcases hbig with ⟨T, hfin, hbushy, hleaves⟩
  exact subset_boundedStrings_of_treeLeaves_subset hB hfin hleaves hbushy.hasTreeStem.1

/-- `IsBigAbove` above `σ` depends only on the extensions of `σ` inside `B`. -/
theorem isBigAbove_inter_extensions_iff {k : ℕ} {σ : List ℕ} {B : Set (List ℕ)} :
    IsBigAbove k σ (B ∩ {τ | σ <+: τ}) ↔ IsBigAbove k σ B := by
  refine ⟨fun h ↦ h.mono_set Set.inter_subset_left, ?_⟩
  rintro ⟨T, hfin, hbushy, hleaves⟩
  exact ⟨T, hfin, hbushy, fun ℓ hℓ ↦
    ⟨hleaves hℓ, hbushy.hasTreeStem.isPrefix_of_mem_treeLeaves hℓ⟩⟩

/-- A set `B : Set (List ℕ)` is `k`-small above `σ` if it is not `k`-big above `σ`. -/
def IsSmallAbove (k : ℕ) (σ : List ℕ) (B : Set (List ℕ)) : Prop :=
  ¬ IsBigAbove k σ B

lemma isSmallAbove_def (k : ℕ) (σ : List ℕ) (B : Set (List ℕ)) :
    IsSmallAbove k σ B = ¬ IsBigAbove k σ B := rfl

@[simp, grind =] lemma isSmallAbove_iff {k : ℕ} {σ : List ℕ} {B : Set (List ℕ)} :
    IsSmallAbove k σ B ↔ ¬ IsBigAbove k σ B := Iff.rfl

lemma IsSmallAbove.notMem {k : ℕ} {σ : List ℕ} {B : Set (List ℕ)}
    (h : IsSmallAbove k σ B) : σ ∉ B := fun hσ ↦ h (isBigAbove_of_mem k hσ)

/-- The empty set is `k`-small above every string `σ`, including `k = 0`. -/
theorem isSmallAbove_empty (k : ℕ) (σ : List ℕ) : IsSmallAbove k σ ∅ := by
  rintro ⟨T, hfin, hbushy, hleaves⟩
  obtain ⟨ℓ, hℓ, _⟩ := exists_mem_treeLeaves_of_mem hfin hbushy.hasTreeStem.1
  exact hleaves hℓ

lemma IsSmallAbove.anti_set {k : ℕ} {σ : List ℕ} {B₁ B₂ : Set (List ℕ)}
    (h : IsSmallAbove k σ B₂) (hsub : B₁ ⊆ B₂) : IsSmallAbove k σ B₁ :=
  fun hbig ↦ h (hbig.mono_set hsub)

lemma IsSmallAbove.mono_k {k₁ k₂ : ℕ} {σ : List ℕ} {B : Set (List ℕ)}
    (h : IsSmallAbove k₁ σ B) (hk : k₁ ≤ k₂) : IsSmallAbove k₂ σ B :=
  fun hbig ↦ h (hbig.anti_k hk)

/-- Combined monotonicity in `k` and antitonicity in `B` for `IsSmallAbove`. -/
lemma IsSmallAbove.mono {k₁ k₂ : ℕ} {σ : List ℕ} {B₁ B₂ : Set (List ℕ)}
    (h : IsSmallAbove k₁ σ B₂) (hk : k₁ ≤ k₂) (hsub : B₁ ⊆ B₂) : IsSmallAbove k₂ σ B₁ :=
  (h.mono_k hk).anti_set hsub

/-- `IsSmallAbove` above `σ` depends only on the extensions of `σ` inside `B`. -/
theorem isSmallAbove_inter_extensions_iff {k : ℕ} {σ : List ℕ} {B : Set (List ℕ)} :
    IsSmallAbove k σ (B ∩ {τ | σ <+: τ}) ↔ IsSmallAbove k σ B :=
  not_congr isBigAbove_inter_extensions_iff

/-! #### Concatenation Lemma -/

/-- Concatenation Lemma: if `A` is `k`-big above `σ` and `C τ` is `k`-big above `τ` for every
`τ ∈ A`, then `⋃ τ ∈ A, C τ` is `k`-big above `σ`. -/
theorem IsBigAbove.concat {k : ℕ} {σ : List ℕ} {A : Set (List ℕ)}
    {C : List ℕ → Set (List ℕ)}
    (hA : IsBigAbove k σ A) (hC : ∀ τ ∈ A, IsBigAbove k τ (C τ)) :
    IsBigAbove k σ (⋃ τ ∈ A, C τ) := by
  classical
  rcases hA with ⟨T, hT_fin, hT_bushy, hT_leaves⟩
  have hex : ∀ ℓ : List ℕ, ℓ ∈ treeLeaves T →
      ∃ U : Set (List ℕ), U.Finite ∧ IsBushyAbove k ℓ U ∧ treeLeaves U ⊆ C ℓ :=
    fun ℓ hℓ ↦ hC ℓ (hT_leaves hℓ)
  let U : List ℕ → Set (List ℕ) := fun ℓ ↦
    if h : ℓ ∈ treeLeaves T then (hex ℓ h).choose else ∅
  have hU_fin : ∀ ℓ ∈ treeLeaves T, (U ℓ).Finite := fun ℓ hℓ ↦ by
    simp only [U, dite_eq_left hℓ]; exact (hex ℓ hℓ).choose_spec.1
  have hU_bushy : ∀ ℓ ∈ treeLeaves T, IsBushyAbove k ℓ (U ℓ) := fun ℓ hℓ ↦ by
    simp only [U, dite_eq_left hℓ]; exact (hex ℓ hℓ).choose_spec.2.1
  have hU_leaves : ∀ ℓ ∈ treeLeaves T, treeLeaves (U ℓ) ⊆ C ℓ := fun ℓ hℓ ↦ by
    simp only [U, dite_eq_left hℓ]; exact (hex ℓ hℓ).choose_spec.2.2
  let W : Set (List ℕ) := T ∪ ⋃ ℓ ∈ treeLeaves T, U ℓ
  have hU_sub_W : ∀ ℓ ∈ treeLeaves T, U ℓ ⊆ W := fun ℓ hℓ x hx ↦
    Or.inr (Set.mem_iUnion₂.mpr ⟨ℓ, hℓ, hx⟩)
  have hW_fin : W.Finite := hT_fin.union ((hT_fin.subset (treeLeaves_subset T)).biUnion hU_fin)
  have hW_pref : IsPrefixTree W :=
    hT_bushy.isPrefixTree.union (IsPrefixTree.biUnion fun ℓ hℓ ↦ (hU_bushy ℓ hℓ).isPrefixTree)
  have hW_stem : HasTreeStem σ W := by
    refine ⟨Or.inl hT_bushy.hasTreeStem.1, ?_⟩
    rintro τ (hτ | hτ)
    · exact hT_bushy.hasTreeStem.2 τ hτ
    · rcases Set.mem_iUnion₂.mp hτ with ⟨ℓ, hℓ, hτU⟩
      rcases (hU_bushy ℓ hℓ).hasTreeStem.2 τ hτU with hℓτ | hτℓ
      · exact Or.inl ((hT_bushy.hasTreeStem.isPrefix_of_mem_treeLeaves hℓ).trans hℓτ)
      · exact hT_bushy.hasTreeStem.2 τ (hT_bushy.isPrefixTree hℓ.1 hτℓ)
  have hnot_leaf_U : ∀ ℓ ∈ treeLeaves T, ∀ τ ∈ U ℓ, ℓ <+: τ →
      ¬ IsTreeLeaf W τ → ¬ IsTreeLeaf (U ℓ) τ := by
    intro ℓ hℓ τ hτU hℓτ hnl hleafU
    refine hnl ⟨hU_sub_W ℓ hℓ hτU, fun ρ hρ hτρ ↦ ?_⟩
    rcases hρ with hρT | hρU
    · have hρeq : ρ = ℓ := hℓ.2 ρ hρT (hℓτ.trans hτρ)
      subst hρeq; exact isPrefix_antisymm hℓτ hτρ
    · rcases Set.mem_iUnion₂.mp hρU with ⟨ℓ', hℓ', hρU'⟩
      rcases (hU_bushy ℓ' hℓ').hasTreeStem.2 ρ hρU' with hℓ'ρ | hρℓ'
      · have heq : ℓ' = ℓ := by
          rcases isPrefix_or_isPrefix_of_isPrefix_right (hℓτ.trans hτρ) hℓ'ρ with h | h
          · exact hℓ.2 ℓ' hℓ'.1 h
          · exact (hℓ'.2 ℓ hℓ.1 h).symm
        subst heq; exact hleafU.2 ρ hρU' hτρ
      · have hρeq : ρ = ℓ := hℓ.2 ρ (hT_bushy.isPrefixTree hℓ'.1 hρℓ') (hℓτ.trans hτρ)
        subst hρeq; exact isPrefix_antisymm hℓτ hτρ
  have hW_bushy : IsBushyAbove k σ W := by
    refine ⟨hW_pref, hW_stem, fun τ hτ hστ hnl ↦ ?_⟩
    by_cases hτT : τ ∈ T
    · by_cases hleafT : IsTreeLeaf T τ
      · have hτU : τ ∈ U τ := (hU_bushy τ hleafT).hasTreeStem.1
        have hnlU := hnot_leaf_U τ hleafT τ hτU (List.prefix_refl τ) hnl
        exact le_trans ((hU_bushy τ hleafT).2.2 τ hτU (List.prefix_refl τ) hnlU)
          (Set.encard_le_encard (immediateChildren_mono (hU_sub_W τ hleafT) τ))
      · exact le_trans (hT_bushy.2.2 τ hτT hστ hleafT)
          (Set.encard_le_encard (immediateChildren_mono Set.subset_union_left τ))
    · rcases hτ with hτ | hτ
      · exact absurd hτ hτT
      · rcases Set.mem_iUnion₂.mp hτ with ⟨ℓ, hℓ, hτU⟩
        have hℓτ : ℓ <+: τ := by
          rcases (hU_bushy ℓ hℓ).hasTreeStem.2 τ hτU with h | h
          · exact h
          · exact absurd (hT_bushy.isPrefixTree hℓ.1 h) hτT
        have hnlU := hnot_leaf_U ℓ hℓ τ hτU hℓτ hnl
        exact le_trans ((hU_bushy ℓ hℓ).2.2 τ hτU hℓτ hnlU)
          (Set.encard_le_encard (immediateChildren_mono (hU_sub_W ℓ hℓ) τ))
  refine ⟨W, hW_fin, hW_bushy, fun ρ hρ ↦ ?_⟩
  rcases hρ.1 with hρT | hρU
  · obtain ⟨ℓ, hℓ, hρℓ⟩ := exists_mem_treeLeaves_of_mem hT_fin hρT
    obtain rfl : ℓ = ρ := hρ.2 ℓ (Or.inl hℓ.1) hρℓ
    have hρleafU : ℓ ∈ treeLeaves (U ℓ) :=
      ⟨(hU_bushy ℓ hℓ).hasTreeStem.1, fun γ hγ hℓγ ↦ hρ.2 γ (hU_sub_W ℓ hℓ hγ) hℓγ⟩
    exact Set.mem_iUnion₂.mpr ⟨ℓ, hT_leaves hℓ, hU_leaves ℓ hℓ hρleafU⟩
  · rcases Set.mem_iUnion₂.mp hρU with ⟨ℓ, hℓ, hρUℓ⟩
    have hρleafU : ρ ∈ treeLeaves (U ℓ) :=
      ⟨hρUℓ, fun γ hγ hργ ↦ hρ.2 γ (hU_sub_W ℓ hℓ hγ) hργ⟩
    exact Set.mem_iUnion₂.mpr ⟨ℓ, hT_leaves hℓ, hU_leaves ℓ hℓ hρleafU⟩

/-- Standalone form of the Concatenation Lemma (`IsBigAbove.concat`). -/
theorem isBigAbove_biUnion {k : ℕ} {σ : List ℕ} {A : Set (List ℕ)}
    {C : List ℕ → Set (List ℕ)}
    (hA : IsBigAbove k σ A) (hC : ∀ τ ∈ A, IsBigAbove k τ (C τ)) :
    IsBigAbove k σ (⋃ τ ∈ A, C τ) :=
  hA.concat hC

/-! #### Leaf-Splitting Theorem and Smallness Additivity -/

private lemma exists_subtree_of_children_ge {T : Set (List ℕ)} (hT_fin : T.Finite)
    (hT_pref : IsPrefixTree T) {k : ℕ} (hk : 0 < k) {τ : List ℕ} (hτ : τ ∈ T)
    {B : Set (List ℕ)} {C : Set (List ℕ)} (hC_sub : C ⊆ immediateChildren T τ)
    (hC_card : k ≤ C.ncard)
    (hU : ∀ c ∈ C, ∃ U ⊆ T, U.Finite ∧ IsBushyAbove k c U ∧ treeLeaves U ⊆ B) :
    ∃ W ⊆ T, W.Finite ∧ IsBushyAbove k τ W ∧ treeLeaves W ⊆ B := by
  classical
  have hC_fin : C.Finite := hT_fin.subset (hC_sub.trans (immediateChildren_subset T τ))
  have hC_ne : C.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  let U : List ℕ → Set (List ℕ) := fun c ↦ if h : c ∈ C then (hU c h).choose else ∅
  have hU_sub : ∀ c ∈ C, U c ⊆ T := fun c hc ↦ by
    simp only [U, dite_eq_left hc]; exact (hU c hc).choose_spec.1
  have hU_fin : ∀ c ∈ C, (U c).Finite := fun c hc ↦ by
    simp only [U, dite_eq_left hc]; exact (hU c hc).choose_spec.2.1
  have hU_bushy : ∀ c ∈ C, IsBushyAbove k c (U c) := fun c hc ↦ by
    simp only [U, dite_eq_left hc]; exact (hU c hc).choose_spec.2.2.1
  have hU_leaves : ∀ c ∈ C, treeLeaves (U c) ⊆ B := fun c hc ↦ by
    simp only [U, dite_eq_left hc]; exact (hU c hc).choose_spec.2.2.2
  have hc_len : ∀ c ∈ C, c.length = τ.length + 1 := fun c hc ↦ by
    obtain ⟨a, rfl⟩ := (hC_sub hc).2; simp
  have hc_pre : ∀ c ∈ C, τ <+: c := fun c hc ↦ by
    obtain ⟨a, rfl⟩ := (hC_sub hc).2; exact List.prefix_append τ [a]
  let W : Set (List ℕ) := prefixes τ ∪ ⋃ c ∈ C, U c
  have hU_sub_W : ∀ c ∈ C, U c ⊆ W := fun c hc x hx ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨c, hc, hx⟩)
  have hW_sub : W ⊆ T := Set.union_subset (fun _ hρ ↦ hT_pref hτ hρ)
    (Set.iUnion₂_subset fun c hc ↦ hU_sub c hc)
  have hW_fin : W.Finite := (finite_prefixes τ).union (hC_fin.biUnion hU_fin)
  have hW_pref : IsPrefixTree W :=
    (isPrefixTree_prefixes τ).union
      (IsPrefixTree.biUnion fun c hc ↦ (hU_bushy c hc).isPrefixTree)
  have hW_stem : HasTreeStem τ W := by
    refine ⟨Or.inl (List.prefix_refl τ), ?_⟩
    rintro ρ (hρ | hρ)
    · exact Or.inr hρ
    · rcases Set.mem_iUnion₂.mp hρ with ⟨c, hc, hρc⟩
      rcases (hU_bushy c hc).hasTreeStem.2 ρ hρc with hcρ | hρc'
      · exact Or.inl ((hc_pre c hc).trans hcρ)
      · obtain ⟨a, ha⟩ := (hC_sub hc).2; rw [ha] at hρc'
        rcases isPrefix_append_singleton_iff.mp hρc' with hρτ | rfl
        · exact Or.inr hρτ
        · exact Or.inl (List.prefix_append τ [a])
  have hW_bushy : IsBushyAbove k τ W := by
    refine ⟨hW_pref, hW_stem, fun ρ hρ hτρ hnl ↦ ?_⟩
    by_cases hρeq : ρ = τ
    · subst hρeq
      have hC_child : C ⊆ immediateChildren W ρ := fun c hc ↦
        ⟨hU_sub_W c hc (hU_bushy c hc).hasTreeStem.1, (hC_sub hc).2⟩
      exact le_trans (Nat.cast_le.mpr hC_card)
        (by rw [hC_fin.cast_ncard_eq]; exact Set.encard_le_encard hC_child)
    · have hρ_not_pre : ¬ ρ <+: τ := fun h ↦ hρeq (isPrefix_antisymm h hτρ)
      rcases hρ with hρ | hρ
      · exact absurd hρ hρ_not_pre
      · rcases Set.mem_iUnion₂.mp hρ with ⟨c, hc, hρU⟩
        have hcρ : c <+: ρ := by
          rcases (hU_bushy c hc).hasTreeStem.2 ρ hρU with h | h
          · exact h
          · obtain ⟨a, ha⟩ := (hC_sub hc).2; rw [ha] at h
            rcases isPrefix_append_singleton_iff.mp h with hρτ | rfl
            · exact absurd hρτ hρ_not_pre
            · rw [ha]
        have hnlU : ¬ IsTreeLeaf (U c) ρ := by
          intro hleafU
          refine hnl ⟨hU_sub_W c hc hρU, fun γ hγ hργ ↦ ?_⟩
          by_contra hne
          have hρlen : τ.length + 1 ≤ ρ.length := by
            have := hcρ.length_le; have := hc_len c hc; omega
          have hγlen : ρ.length < γ.length := by
            rcases Nat.eq_or_lt_of_le hργ.length_le with heq | hlt
            · exact absurd (eq_of_isPrefix_of_length_eq hργ (List.prefix_refl γ) heq).symm hne
            · exact hlt
          rcases hγ with hγ | hγ
          · have := hγ.length_le; omega
          · rcases Set.mem_iUnion₂.mp hγ with ⟨c', hc', hγU⟩
            have hc'γ : c' <+: γ := by
              rcases (hU_bushy c' hc').hasTreeStem.2 γ hγU with h | h
              · exact h
              · have := h.length_le; have := hc_len c' hc'; omega
            have heqc : c' = c := eq_of_isPrefix_of_length_eq hc'γ (hcρ.trans hργ)
              (by rw [hc_len c' hc', hc_len c hc])
            subst heqc; exact hne (hleafU.2 γ hγU hργ)
        exact le_trans ((hU_bushy c hc).2.2 ρ hρU hcρ hnlU)
          (Set.encard_le_encard (immediateChildren_mono (hU_sub_W c hc) ρ))
  refine ⟨W, hW_sub, hW_fin, hW_bushy, fun ρ hρ ↦ ?_⟩
  rcases hρ.1 with hρτ | hρU
  · exfalso
    obtain ⟨c, hc⟩ := hC_ne
    have hce := congrArg List.length
      (hρ.2 c (hU_sub_W c hc (hU_bushy c hc).hasTreeStem.1) (hρτ.trans (hc_pre c hc)))
    have := hρτ.length_le; have := hc_len c hc; omega
  · rcases Set.mem_iUnion₂.mp hρU with ⟨c, hc, hρc⟩
    exact hU_leaves c hc ⟨hρc, fun γ hγ hργ ↦ hρ.2 γ (hU_sub_W c hc hγ) hργ⟩

private lemma split_zero_left {k : ℕ} {σ : List ℕ} {T B₁ B₂ : Set (List ℕ)}
    (hfin : T.Finite) (hbushy : IsBushyAbove k σ T) (hleaves : treeLeaves T ⊆ B₁ ∪ B₂) :
    (∃ T₁ ⊆ T, T₁.Finite ∧ IsBushyAbove 0 σ T₁ ∧ treeLeaves T₁ ⊆ B₁) ∨
      (∃ T₂ ⊆ T, T₂.Finite ∧ IsBushyAbove k σ T₂ ∧ treeLeaves T₂ ⊆ B₂) := by
  classical
  by_cases hex : ∃ ℓ ∈ treeLeaves T, ℓ ∈ B₁
  · obtain ⟨ℓ, hℓ, hℓB⟩ := hex
    refine Or.inl ⟨prefixes ℓ, fun _ h ↦ hbushy.isPrefixTree hℓ.1 h, finite_prefixes ℓ,
      ⟨isPrefixTree_prefixes ℓ,
        hasTreeStem_prefixes_of_isPrefix (hbushy.hasTreeStem.isPrefix_of_mem_treeLeaves hℓ),
        fun _ _ _ _ ↦ by simp⟩,
      by rw [treeLeaves_prefixes]; exact Set.singleton_subset_iff.mpr hℓB⟩
  · push Not at hex
    refine Or.inr ⟨T, Set.Subset.rfl, hfin, hbushy, fun ℓ hℓ ↦ ?_⟩
    rcases hleaves hℓ with h | h
    · exact absurd h (hex ℓ hℓ)
    · exact h

/-- Leaf-Splitting Theorem: if `T` is a finite `(k₁ + k₂)`-bushy tree above `σ` whose leaves lie
in `B₁ ∪ B₂`, then `T` contains either a finite `k₁`-bushy subtree above `σ` with leaves in `B₁`
or a finite `k₂`-bushy subtree above `σ` with leaves in `B₂`. Handles the boundary cases `k₁ = 0`
and `k₂ = 0` without additional assumptions. -/
theorem exists_subset_isBushyAbove_of_treeLeaves_subset_union
    {k₁ k₂ : ℕ} {σ : List ℕ} {T B₁ B₂ : Set (List ℕ)}
    (hfin : T.Finite) (hbushy : IsBushyAbove (k₁ + k₂) σ T) (hleaves : treeLeaves T ⊆ B₁ ∪ B₂) :
    (∃ T₁ ⊆ T, T₁.Finite ∧ IsBushyAbove k₁ σ T₁ ∧ treeLeaves T₁ ⊆ B₁) ∨
      (∃ T₂ ⊆ T, T₂.Finite ∧ IsBushyAbove k₂ σ T₂ ∧ treeLeaves T₂ ⊆ B₂) := by
  classical
  by_cases hk₁ : k₁ = 0
  · subst hk₁; exact split_zero_left hfin (by simpa using hbushy) hleaves
  by_cases hk₂ : k₂ = 0
  · subst hk₂
    rw [Set.union_comm] at hleaves
    exact (split_zero_left hfin (by simpa using hbushy) hleaves).symm
  have hk₁_pos : 0 < k₁ := Nat.pos_of_ne_zero hk₁
  have hk₂_pos : 0 < k₂ := Nat.pos_of_ne_zero hk₂
  let M : ℕ := hfin.toFinset.sup List.length
  have hleM : ∀ τ ∈ T, τ.length ≤ M := fun τ hτ ↦
    Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hτ)
  have hmain : ∀ d : ℕ, ∀ τ ∈ T, σ <+: τ → M - τ.length ≤ d →
      (∃ T₁ ⊆ T, T₁.Finite ∧ IsBushyAbove k₁ τ T₁ ∧ treeLeaves T₁ ⊆ B₁) ∨
        (∃ T₂ ⊆ T, T₂.Finite ∧ IsBushyAbove k₂ τ T₂ ∧ treeLeaves T₂ ⊆ B₂) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro τ hτ hστ hd
      by_cases hleaf : IsTreeLeaf T τ
      · rcases hleaves hleaf with hτB | hτB
        · exact Or.inl ⟨prefixes τ, fun _ h ↦ hbushy.isPrefixTree hτ h, finite_prefixes τ,
            isBushyAbove_prefixes k₁ τ,
            by rw [treeLeaves_prefixes]; exact Set.singleton_subset_iff.mpr hτB⟩
        · exact Or.inr ⟨prefixes τ, fun _ h ↦ hbushy.isPrefixTree hτ h, finite_prefixes τ,
            isBushyAbove_prefixes k₂ τ,
            by rw [treeLeaves_prefixes]; exact Set.singleton_subset_iff.mpr hτB⟩
      · let C : Set (List ℕ) := immediateChildren T τ
        have hC_fin : C.Finite := hfin.subset (immediateChildren_subset T τ)
        have hC_card : k₁ + k₂ ≤ C.ncard := by
          have hbr := hbushy.2.2 τ hτ hστ hleaf
          rw [← hC_fin.cast_ncard_eq, Nat.cast_le] at hbr
          exact hbr
        have hchild_split : ∀ c ∈ C,
            (∃ T₁ ⊆ T, T₁.Finite ∧ IsBushyAbove k₁ c T₁ ∧ treeLeaves T₁ ⊆ B₁) ∨
              (∃ T₂ ⊆ T, T₂.Finite ∧ IsBushyAbove k₂ c T₂ ∧ treeLeaves T₂ ⊆ B₂) := by
          intro c hc
          obtain ⟨a, ha⟩ := hc.2
          have hc_len : c.length = τ.length + 1 := by simp [ha]
          have hσc : σ <+: c := hστ.trans (by rw [ha]; exact List.prefix_append τ [a])
          have hMτ : τ.length < M := lt_of_lt_of_le (by omega : τ.length < c.length) (hleM c hc.1)
          exact ih (M - c.length) (by omega) c hc.1 hσc le_rfl
        let P₁ : List ℕ → Prop := fun c ↦
          ∃ T₁ ⊆ T, T₁.Finite ∧ IsBushyAbove k₁ c T₁ ∧ treeLeaves T₁ ⊆ B₁
        let C₁ : Set (List ℕ) := {c ∈ C | P₁ c}
        let C₂ : Set (List ℕ) := {c ∈ C | ¬ P₁ c}
        have hC_eq : C = C₁ ∪ C₂ := by
          ext c; simp only [C₁, C₂, Set.mem_union, Set.mem_ofPred_eq]
          by_cases h : P₁ c <;> simp [h]
        have hcard_le : C.ncard ≤ C₁.ncard + C₂.ncard := by
          rw [hC_eq]; exact Set.ncard_union_le C₁ C₂
        by_cases h1 : k₁ ≤ C₁.ncard
        · exact Or.inl (exists_subtree_of_children_ge hfin hbushy.isPrefixTree hk₁_pos hτ
            (show C₁ ⊆ immediateChildren T τ from fun _ h ↦ h.1) h1 fun _ hc ↦ hc.2)
        · have h2 : k₂ ≤ C₂.ncard := by omega
          refine Or.inr (exists_subtree_of_children_ge hfin hbushy.isPrefixTree hk₂_pos hτ
            (show C₂ ⊆ immediateChildren T τ from fun _ h ↦ h.1) h2 fun c hc ↦ ?_)
          rcases hchild_split c hc.1 with hP₁ | hP₂
          · exact absurd hP₁ hc.2
          · exact hP₂
  exact hmain (M - σ.length) σ hbushy.hasTreeStem.1 (List.prefix_refl σ) le_rfl

/-- Leaf-Splitting Theorem specialized to `2 * k` branching. -/
theorem exists_subset_isBushyAbove_of_treeLeaves_subset_union_two_mul
    {k : ℕ} {σ : List ℕ} {T B₁ B₂ : Set (List ℕ)}
    (hfin : T.Finite) (hbushy : IsBushyAbove (2 * k) σ T) (hleaves : treeLeaves T ⊆ B₁ ∪ B₂) :
    (∃ T₁ ⊆ T, T₁.Finite ∧ IsBushyAbove k σ T₁ ∧ treeLeaves T₁ ⊆ B₁) ∨
      (∃ T₂ ⊆ T, T₂.Finite ∧ IsBushyAbove k σ T₂ ∧ treeLeaves T₂ ⊆ B₂) := by
  rw [two_mul] at hbushy
  exact exists_subset_isBushyAbove_of_treeLeaves_subset_union hfin hbushy hleaves

/-- Binary splitting of `IsBigAbove` across a union: if `B₁ ∪ B₂` is `(k₁ + k₂)`-big above `σ`,
then either `B₁` is `k₁`-big above `σ` or `B₂` is `k₂`-big above `σ`. -/
theorem IsBigAbove.of_union {k₁ k₂ : ℕ} {σ : List ℕ} {B₁ B₂ : Set (List ℕ)}
    (h : IsBigAbove (k₁ + k₂) σ (B₁ ∪ B₂)) :
    IsBigAbove k₁ σ B₁ ∨ IsBigAbove k₂ σ B₂ := by
  rcases h with ⟨T, hfin, hbushy, hleaves⟩
  rcases exists_subset_isBushyAbove_of_treeLeaves_subset_union hfin hbushy hleaves with
    ⟨T₁, _, hT₁_fin, hT₁_bushy, hT₁_leaves⟩ | ⟨T₂, _, hT₂_fin, hT₂_bushy, hT₂_leaves⟩
  · exact Or.inl ⟨T₁, hT₁_fin, hT₁_bushy, hT₁_leaves⟩
  · exact Or.inr ⟨T₂, hT₂_fin, hT₂_bushy, hT₂_leaves⟩

/-- If `B₁ ∪ B₂` is `(2 * k)`-big above `σ`, then either `B₁` or `B₂` is `k`-big above `σ`. -/
theorem IsBigAbove.of_union_two_mul {k : ℕ} {σ : List ℕ} {B₁ B₂ : Set (List ℕ)}
    (h : IsBigAbove (2 * k) σ (B₁ ∪ B₂)) :
    IsBigAbove k σ B₁ ∨ IsBigAbove k σ B₂ := by
  rw [two_mul] at h; exact h.of_union

/-- Binary Smallness Additivity: if `B₁` is `k₁`-small above `σ` and `B₂` is `k₂`-small above
`σ`, then `B₁ ∪ B₂` is `(k₁ + k₂)`-small above `σ`. -/
theorem IsSmallAbove.union {k₁ k₂ : ℕ} {σ : List ℕ} {B₁ B₂ : Set (List ℕ)}
    (h₁ : IsSmallAbove k₁ σ B₁) (h₂ : IsSmallAbove k₂ σ B₂) :
    IsSmallAbove (k₁ + k₂) σ (B₁ ∪ B₂) := fun hbig ↦ by
  rcases hbig.of_union with hb₁ | hb₂
  · exact h₁ hb₁
  · exact h₂ hb₂

/-- Finite Smallness Additivity: for any `Finset` `s`, if `B i` is `k i`-small above `σ` for all
`i ∈ s`, then `⋃ i ∈ s, B i` is `(∑ i ∈ s, k i)`-small above `σ`. -/
theorem IsSmallAbove.biUnion {ι : Type*} (s : Finset ι) (k : ι → ℕ) {σ : List ℕ}
    (B : ι → Set (List ℕ)) (hs : ∀ i ∈ s, IsSmallAbove (k i) σ (B i)) :
    IsSmallAbove (∑ i ∈ s, k i) σ (⋃ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmallAbove_empty 0 σ
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ i ∈ insert a t, B i) = B a ∪ ⋃ i ∈ t, B i := by
      ext x; simp [Finset.mem_insert]
    rw [hunion]
    exact IsSmallAbove.union (hs a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))

end BigAndSmallSets

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive witness for `IsPrefixTree`: the universal tree `Set.univ` is a prefix tree. -/
theorem isPrefixTree_univ : IsPrefixTree (Set.univ : Set (List ℕ)) := fun _ _ _ _ ↦ trivial

/-- Negative witness for `IsPrefixTree`: `{[0]}` fails prefix closure because `[] ∉ {[0]}`. -/
theorem not_isPrefixTree_singleton_zero : ¬ IsPrefixTree ({[0]} : Set (List ℕ)) := by
  intro h
  have hmem : ([] : List ℕ) ∈ ({[0]} : Set (List ℕ)) :=
    h (Set.mem_singleton [0]) List.nil_prefix
  simp at hmem

/-- Positive infinite-branching witness for `IsBushyAbove`: `Set.univ` is `k`-bushy above `[]`
for every `k : ℕ`, illustrating faithful `Set.encard` behavior on infinite trees. -/
theorem isBushyAbove_univ (k : ℕ) : IsBushyAbove k [] (Set.univ : Set (List ℕ)) := by
  refine ⟨isPrefixTree_univ, ⟨trivial, fun _ _ ↦ Or.inl List.nil_prefix⟩, ?_⟩
  intro τ _ _ _
  have hinf : (immediateChildren (Set.univ : Set (List ℕ)) τ).Infinite := by
    have hinj : Function.Injective (fun a : ℕ ↦ τ ++ [a]) := fun a b hab ↦ by simpa using hab
    have heq : immediateChildren (Set.univ : Set (List ℕ)) τ =
        Set.range (fun a : ℕ ↦ τ ++ [a]) := by ext ρ; simp [Set.mem_range, eq_comm]
    rw [heq]; exact Set.infinite_range_of_injective hinj
  rw [hinf.encard_eq]; exact le_top

/-- Positive finite witness for `IsBushyAbove`: `heightOneTree [] {0, 1}` is `2`-bushy above `[]`.
-/
theorem isBushyAbove_two_heightOneTree_pair :
    IsBushyAbove 2 [] (heightOneTree [] {0, 1}) :=
  isBushyAbove_heightOneTree (by rw [Set.encard_pair (by decide : (0 : ℕ) ≠ 1)]; rfl)

/-- Negative witness for `IsBushyAbove`: `heightOneTree [] {0}` is not `2`-bushy above `[]`
because `[]` has only one immediate child. -/
theorem not_isBushyAbove_two_heightOneTree_singleton :
    ¬ IsBushyAbove 2 [] (heightOneTree [] {0}) := by
  intro h
  have hnl : ¬ IsTreeLeaf (heightOneTree [] {0}) [] := fun hleaf ↦ by
    have heq := hleaf.2 [0] (Or.inr ⟨0, Set.mem_singleton 0, rfl⟩) List.nil_prefix
    simp at heq
  have hcard := h.2.2 [] (Or.inl (List.prefix_refl [])) (List.prefix_refl []) hnl
  rw [immediateChildren_heightOneTree] at hcard
  have heq : (fun a : ℕ ↦ [] ++ [a]) '' ({0} : Set ℕ) = {[0]} := by simp
  rw [heq, Set.encard_singleton] at hcard
  exact absurd (show (2 : ℕ) ≤ 1 from Nat.cast_le.mp hcard) (by decide)

/-- Positive nontrivial witness for `IsBigAbove`: `{[0], [1]}` is `2`-big above `[]` even though
`[] ∉ {[0], [1]}`. -/
theorem isBigAbove_two_pair_children : IsBigAbove 2 [] ({[0], [1]} : Set (List ℕ)) := by
  refine ⟨heightOneTree [] {0, 1}, finite_heightOneTree ((Set.finite_singleton 1).insert 0),
    isBushyAbove_two_heightOneTree_pair, ?_⟩
  intro τ hτ
  rcases treeLeaves_heightOneTree_subset (⟨0, by simp⟩ : ({0, 1} : Set ℕ).Nonempty) hτ with
    ⟨a, ha, rfl⟩
  rcases ha with rfl | h1
  · simp
  · rw [Set.mem_singleton_iff.mp h1]; simp

/-- Sharpness witness for `IsBigAbove` / `IsSmallAbove`: `{[0]}` is `1`-big above `[]`. -/
theorem isBigAbove_one_singleton_child : IsBigAbove 1 [] ({[0]} : Set (List ℕ)) := by
  refine ⟨heightOneTree [] {0}, finite_heightOneTree (Set.finite_singleton 0),
    isBushyAbove_heightOneTree (by rw [Set.encard_singleton]; rfl), ?_⟩
  intro τ hτ
  rcases treeLeaves_heightOneTree_subset (⟨0, rfl⟩ : ({0} : Set ℕ).Nonempty) hτ with ⟨a, ha, rfl⟩
  rw [Set.mem_singleton_iff.mp ha]; simp

/-- Positive nontrivial witness for `IsSmallAbove` (and negative witness for `IsBigAbove`):
the nonempty set `{[0]}` is `2`-small above `[]`. -/
theorem isSmallAbove_two_singleton_child : IsSmallAbove 2 [] ({[0]} : Set (List ℕ)) := by
  rintro ⟨T, hfin, hbushy, hleaves⟩
  have hnl : ¬ IsTreeLeaf T [] := fun hleaf ↦ by
    have hmem : ([] : List ℕ) ∈ ({[0]} : Set (List ℕ)) := hleaves hleaf
    simp at hmem
  have h1 : (1 : ℕ∞) < (immediateChildren T []).encard :=
    lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2)
      (hbushy.2.2 [] hbushy.hasTreeStem.1 (List.prefix_refl []) hnl)
  obtain ⟨c₁, c₂, hc₁, hc₂, hne⟩ := Set.one_lt_encard_iff.mp h1
  obtain ⟨ℓ₁, hℓ₁, hc₁ℓ₁⟩ := exists_mem_treeLeaves_of_mem hfin hc₁.1
  obtain ⟨ℓ₂, hℓ₂, hc₂ℓ₂⟩ := exists_mem_treeLeaves_of_mem hfin hc₂.1
  have hℓ₁eq : ℓ₁ = [0] := Set.mem_singleton_iff.mp (hleaves hℓ₁)
  have hℓ₂eq : ℓ₂ = [0] := Set.mem_singleton_iff.mp (hleaves hℓ₂)
  subst hℓ₁eq; subst hℓ₂eq
  obtain ⟨a₁, rfl⟩ := hc₁.2
  obtain ⟨a₂, rfl⟩ := hc₂.2
  exact hne (eq_of_isPrefix_of_length_eq hc₁ℓ₁ hc₂ℓ₂ (by simp))

/-- Negative witness for `IsBigAbove`: `{[0]}` is not `2`-big above `[]`. -/
theorem not_isBigAbove_two_singleton_child : ¬ IsBigAbove 2 [] ({[0]} : Set (List ℕ)) :=
  isSmallAbove_two_singleton_child

/-- Negative witness for `IsSmallAbove`: `{[0], [1]}` is not `2`-small above `[]`. -/
theorem not_isSmallAbove_two_pair_children : ¬ IsSmallAbove 2 [] ({[0], [1]} : Set (List ℕ)) :=
  fun h ↦ h isBigAbove_two_pair_children

end Witnesses

end Computability
