module

public import PaperLib.Combinatorics.Words.PrefixOrder
public import PaperLib.Combinatorics.Words.Primitivity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Coding.PrefixFree

/-!
# T-Codes, T-Augmentation, and T-Prescriptions

This module formalizes T-codes and T-prescriptions over finite alphabets, following Titchener
(1984, 1996), Nicolescu and Titchener (1998), and Titchener et al. (2005), on top of
`InformationTheory.IsPrefixFree`, `InformationTheory.IsUniquelyDecodable`, `List.wordPow`, and
`List.StrictPrefix`:

* **T-augmentation** (`InformationTheory.tAugment`): given a finite code `C : Finset (List α)`, a
  copy pattern `p : List α`, and a copy factor `k : ℕ`,
  $$C_{(p)}^{(k)} = \{p^j s : s \in C \setminus \{p\},\ 0 \le j \le k\} \cup \{p^{k+1}\}.$$
* **Prefix-freeness and unique decodability** (`InformationTheory.IsPrefixFree.tAugment`,
  `InformationTheory.IsPrefixFree.isUniquelyDecodable_tAugment`): if `C` is prefix-free and
  `p ∈ C`, then `tAugment C p k` is prefix-free (and uniquely decodable whenever `[] ∉ C`).
* **T-prescriptions, T-complexity, and maximum codeword length**:
  initial alphabet code $C_0 = \mathcal{A}$ (`InformationTheory.initialTCode`), recursive code
  evolution (`InformationTheory.tCodeFrom`, `InformationTheory.finalTCode`), valid and simple
  T-prescriptions (`InformationTheory.IsTPrescriptionFrom`,
  `InformationTheory.IsTPrescription`, `InformationTheory.IsSimpleTPrescription`),
  prescription T-complexity $C_{\mathrm{T}}(P) = \sum_{i=1}^m \log_2(k_i + 1)$
  (`InformationTheory.tComplexity`), and maximum codeword length $\ell_{\max}(P)$
  (`InformationTheory.codeMaxLength`, `InformationTheory.maxCodewordLength`).
* **Maximum codeword length formula** (`InformationTheory.codeMaxLength_tAugment`,
  `InformationTheory.codeMaxLength_tCodeFrom`, `InformationTheory.maxCodewordLength_eq`,
  `InformationTheory.maxCodewordLength_eq_of_isSimpleTPrescription`,
  `InformationTheory.tComplexity_eq_of_isSimpleTPrescription`): $\ell_{\max}(P) =
  1 + \sum_{i=1}^m k_i |p_i|$, reducing to $1 + \sum_{i=1}^m |p_i|$ and $C_{\mathrm{T}}(P) = m$
  for simple prescriptions.
* **No recycling of copy patterns** (`InformationTheory.IsTPrescriptionFrom.nodup_map_fst`,
  `InformationTheory.IsTPrescription.nodup_map_fst`): once selected, a copy pattern remains a
  strict prefix of some codeword in every subsequent code and can never be selected again.

## Main declarations

* `InformationTheory.tAugment`: T-augmentation $C_{(p)}^{(k)}$.
* `InformationTheory.IsPrefixFree.tAugment`,
  `InformationTheory.IsPrefixFree.isUniquelyDecodable_tAugment`: prefix-freeness and unique
  decodability preservation under T-augmentation.
* `InformationTheory.initialTCode`, `InformationTheory.tCodeFrom`, `InformationTheory.finalTCode`:
  initial alphabet code and recursive T-code evolution.
* `InformationTheory.IsTPrescriptionFrom`, `InformationTheory.IsTPrescription`,
  `InformationTheory.IsSimpleTPrescription`: valid and simple T-prescriptions.
* `InformationTheory.tComplexity`, `InformationTheory.codeMaxLength`,
  `InformationTheory.maxCodewordLength`: T-complexity and maximum codeword length.
* `InformationTheory.codeMaxLength_tAugment`, `InformationTheory.maxCodewordLength_eq`,
  `InformationTheory.maxCodewordLength_eq_of_isSimpleTPrescription`,
  `InformationTheory.tComplexity_eq_of_isSimpleTPrescription`: length and simple complexity
  identities.
* `InformationTheory.IsTPrescriptionFrom.nodup_map_fst`,
  `InformationTheory.IsTPrescription.nodup_map_fst`: copy-pattern non-recycling.

## References

* Thomas Schürmann, *Non-Simple T-Prescriptions Yield T-Complexity Gains Infinitely Often*,
  arXiv:2606.13766 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace InformationTheory

section TAugment

variable {α : Type*}

/-- The T-augmentation $C_{(p)}^{(k)}$ of a finite code `C` at copy pattern `p` with copy factor
`k`:
$$C_{(p)}^{(k)} = \{p^j s : s \in C \setminus \{p\},\ 0 \le j \le k\} \cup \{p^{k+1}\}.$$ -/
noncomputable def tAugment (C : Finset (List α)) (p : List α) (k : ℕ) : Finset (List α) := by
  classical
  exact ((Finset.Iic k).biUnion fun j ↦ (C.erase p).image fun s ↦ p.wordPow j ++ s) ∪
    {p.wordPow (k + 1)}

/-- Definitional expansion of `tAugment` when `α` has decidable equality. -/
theorem tAugment_def [DecidableEq α] (C : Finset (List α)) (p : List α) (k : ℕ) :
    tAugment C p k =
      ((Finset.Iic k).biUnion fun j ↦ (C.erase p).image fun s ↦ p.wordPow j ++ s) ∪
        {p.wordPow (k + 1)} := by
  classical
  unfold tAugment
  convert rfl

/-- Membership characterization for `tAugment C p k`. -/
theorem mem_tAugment_iff {C : Finset (List α)} {p w : List α} {k : ℕ} :
    w ∈ tAugment C p k ↔
      (∃ j ≤ k, ∃ s ∈ C, s ≠ p ∧ w = p.wordPow j ++ s) ∨ w = p.wordPow (k + 1) := by
  classical
  simp only [tAugment, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_image,
    Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro (⟨j, hj, s, ⟨hsp, hsC⟩, rfl⟩ | rfl)
    · exact Or.inl ⟨j, hj, s, hsC, hsp, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨j, hj, s, hsC, hsp, rfl⟩ | rfl)
    · exact Or.inl ⟨j, hj, s, ⟨hsp, hsC⟩, rfl⟩
    · exact Or.inr rfl

/-- The terminal codeword `p^(k + 1)` belongs to `tAugment C p k`. -/
theorem wordPow_succ_mem_tAugment (C : Finset (List α)) (p : List α) (k : ℕ) :
    p.wordPow (k + 1) ∈ tAugment C p k :=
  mem_tAugment_iff.mpr (Or.inr rfl)

/-- Every T-augmentation `tAugment C p k` is nonempty because it contains `p^(k + 1)`. -/
theorem tAugment_nonempty (C : Finset (List α)) (p : List α) (k : ℕ) :
    (tAugment C p k).Nonempty :=
  ⟨p.wordPow (k + 1), wordPow_succ_mem_tAugment C p k⟩

/-- Any codeword `s ∈ C` distinct from `p` remains in `tAugment C p k`. -/
theorem mem_tAugment_of_ne {C : Finset (List α)} {p s : List α} (hs : s ∈ C) (hne : s ≠ p)
    (k : ℕ) : s ∈ tAugment C p k :=
  mem_tAugment_iff.mpr (Or.inl ⟨0, Nat.zero_le k, s, hs, hne, by simp⟩)

/-- Boundary identity: T-augmentation with copy factor `0` at `p ∈ C` leaves `C` unchanged. -/
theorem tAugment_zero_eq {C : Finset (List α)} {p : List α} (hp : p ∈ C) :
    tAugment C p 0 = C := by
  ext w
  rw [mem_tAugment_iff]
  constructor
  · rintro (⟨j, hj, s, hsC, -, rfl⟩ | rfl)
    · obtain rfl : j = 0 := Nat.le_zero.mp hj
      simpa using hsC
    · simpa using hp
  · intro hw
    by_cases hwp : w = p
    · subst hwp
      exact Or.inr (by simp)
    · exact Or.inl ⟨0, le_rfl, w, hw, hwp, by simp⟩

/-- If `[] ∉ C` and `p ∈ C`, then `tAugment C p k` does not contain the empty word `[]`. -/
theorem empty_notMem_tAugment {C : Finset (List α)} {p : List α}
    (hε : ([] : List α) ∉ C) (hp : p ∈ C) (k : ℕ) :
    ([] : List α) ∉ tAugment C p k := by
  rw [mem_tAugment_iff]
  rintro (⟨j, -, s, hsC, -, heq⟩ | heq)
  · rw [eq_comm, List.append_eq_nil_iff] at heq
    exact hε (heq.2 ▸ hsC)
  · have hpne : p ≠ [] := fun h ↦ hε (h ▸ hp)
    have heq' := List.wordPow_eq_nil_iff.mp heq.symm
    rcases heq' with h0 | hp0
    · exact Nat.succ_ne_zero k h0
    · exact hpne hp0

private theorem not_prefix_append_of_isPrefixFree {C : Finset (List α)} {p s : List α}
    (hC : IsPrefixFree (C : Set (List α))) (hp : p ∈ C) (hs : s ∈ C) (hne : s ≠ p) (u : List α) :
    ¬ s <+: p ++ u ∧ ¬ p ++ u <+: s := by
  constructor
  · intro hsp
    rcases List.prefix_or_prefix_of_prefix hsp (List.prefix_append p u) with h | h
    · exact hne (hC s hs p hp h)
    · exact hne (hC p hp s hs h).symm
  · intro hps
    exact hne (hC p hp s hs ((List.prefix_append p u).trans hps)).symm

/-- If `C` is prefix-free and `p ∈ C`, then `tAugment C p k` is prefix-free. -/
theorem IsPrefixFree.tAugment {C : Finset (List α)} {p : List α}
    (hC : IsPrefixFree (C : Set (List α))) (hp : p ∈ C) (k : ℕ) :
    IsPrefixFree (tAugment C p k : Set (List α)) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, mem_tAugment_iff] at hx hy
  rcases hx with ⟨j, hj, s, hsC, hsp, rfl⟩ | rfl <;>
    rcases hy with ⟨h, hh, t, htC, htp, rfl⟩ | rfl
  · rcases lt_trichotomy j h with hjh | rfl | hhj
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hjh
      rw [hd, Nat.add_assoc, List.wordPow_add, List.wordPow_succ, List.append_assoc,
        List.append_assoc, List.prefix_append_right_inj] at hxy
      exact False.elim
        ((not_prefix_append_of_isPrefixFree hC hp hsC hsp (p.wordPow d ++ t)).1 hxy)
    · rw [List.prefix_append_right_inj] at hxy
      rw [hC s hsC t htC hxy]
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hhj
      rw [hd, Nat.add_assoc, List.wordPow_add, List.wordPow_succ, List.append_assoc,
        List.append_assoc, List.prefix_append_right_inj] at hxy
      exact False.elim
        ((not_prefix_append_of_isPrefixFree hC hp htC htp (p.wordPow d ++ s)).2 hxy)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    have hk : k + 1 = j + (d + 1) := by omega
    rw [hk, List.wordPow_add, List.wordPow_succ, List.prefix_append_right_inj] at hxy
    exact False.elim ((not_prefix_append_of_isPrefixFree hC hp hsC hsp (p.wordPow d)).1 hxy)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hh
    have hk : k + 1 = h + (d + 1) := by omega
    rw [hk, List.wordPow_add, List.wordPow_succ, List.prefix_append_right_inj] at hxy
    exact False.elim ((not_prefix_append_of_isPrefixFree hC hp htC htp (p.wordPow d)).2 hxy)
  · rfl

/-- If `C` is prefix-free with `[] ∉ C` and `p ∈ C`, then `tAugment C p k` is uniquely decodable. -/
theorem IsPrefixFree.isUniquelyDecodable_tAugment {C : Finset (List α)} {p : List α}
    (hC : IsPrefixFree (C : Set (List α))) (hε : ([] : List α) ∉ C) (hp : p ∈ C) (k : ℕ) :
    IsUniquelyDecodable (InformationTheory.tAugment C p k : Set (List α)) :=
  (hC.tAugment hp k).isUniquelyDecodable (empty_notMem_tAugment hε hp k)

end TAugment

section TPrescription

variable {α : Type*}

/-- The initial T-code $C_0 = \mathcal{A}$ consisting of all singleton words `[a]` over a finite
alphabet `α`. -/
noncomputable def initialTCode (α : Type*) [Fintype α] : Finset (List α) := by
  classical
  exact Finset.univ.image fun a : α ↦ [a]

/-- Definitional expansion of `initialTCode` when `α` has decidable equality. -/
theorem initialTCode_def (α : Type*) [Fintype α] [DecidableEq α] :
    initialTCode α = Finset.univ.image fun a : α ↦ [a] := by
  classical
  unfold initialTCode
  convert rfl

/-- Membership characterization for `initialTCode α`. -/
theorem mem_initialTCode_iff [Fintype α] {w : List α} :
    w ∈ initialTCode α ↔ ∃ a : α, w = [a] := by
  classical
  simp [initialTCode, eq_comm]

/-- Every singleton word `[a]` belongs to `initialTCode α`. -/
theorem singleton_mem_initialTCode [Fintype α] (a : α) : [a] ∈ initialTCode α :=
  mem_initialTCode_iff.mpr ⟨a, rfl⟩

/-- Every codeword in `initialTCode α` has length `1`. -/
theorem length_eq_one_of_mem_initialTCode [Fintype α] {w : List α}
    (hw : w ∈ initialTCode α) : w.length = 1 := by
  rcases mem_initialTCode_iff.mp hw with ⟨a, rfl⟩
  rfl

/-- The empty word `[]` does not belong to `initialTCode α`. -/
theorem empty_notMem_initialTCode (α : Type*) [Fintype α] :
    ([] : List α) ∉ initialTCode α := by
  rw [mem_initialTCode_iff]
  rintro ⟨a, h⟩
  simp at h

/-- The initial T-code `initialTCode α` is prefix-free. -/
theorem isPrefixFree_initialTCode (α : Type*) [Fintype α] :
    IsPrefixFree (initialTCode α : Set (List α)) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, mem_initialTCode_iff] at hx hy
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  rcases hxy with ⟨t, ht⟩
  injection ht with hab
  rw [hab]

/-- The initial T-code `initialTCode α` is uniquely decodable. -/
theorem isUniquelyDecodable_initialTCode (α : Type*) [Fintype α] :
    IsUniquelyDecodable (initialTCode α : Set (List α)) :=
  (isPrefixFree_initialTCode α).isUniquelyDecodable (empty_notMem_initialTCode α)

/-- When `α` is nonempty, `initialTCode α` is nonempty. -/
theorem initialTCode_nonempty (α : Type*) [Fintype α] [Nonempty α] :
    (initialTCode α).Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨[a], singleton_mem_initialTCode a⟩

/-- The cardinality of `initialTCode α` equals `Fintype.card α`. -/
@[simp, grind =]
theorem card_initialTCode (α : Type*) [Fintype α] :
    (initialTCode α).card = Fintype.card α := by
  classical
  rw [initialTCode, Finset.card_image_of_injective _ (fun a b h ↦ by injection h),
    Finset.card_univ]

/-- The T-code obtained by starting from a finite code `C` and applying a sequence of
T-augmentation steps `P : List (List α × ℕ)`. -/
noncomputable def tCodeFrom (C : Finset (List α)) : List (List α × ℕ) → Finset (List α)
  | [] => C
  | (p, k) :: P => tCodeFrom (tAugment C p k) P

/-- Definitional expansion of `tCodeFrom`. -/
theorem tCodeFrom_def (C : Finset (List α)) (P : List (List α × ℕ)) :
    tCodeFrom C P =
      match P with
      | [] => C
      | (p, k) :: P => tCodeFrom (tAugment C p k) P := by
  cases P <;> rfl

@[simp, grind =]
theorem tCodeFrom_nil (C : Finset (List α)) : tCodeFrom C [] = C := by
  rfl

@[simp, grind =]
theorem tCodeFrom_cons (C : Finset (List α)) (step : List α × ℕ) (P : List (List α × ℕ)) :
    tCodeFrom C (step :: P) = tCodeFrom (tAugment C step.1 step.2) P := by
  rfl

@[simp, grind =]
theorem tCodeFrom_append (C : Finset (List α)) (P₁ P₂ : List (List α × ℕ)) :
    tCodeFrom C (P₁ ++ P₂) = tCodeFrom (tCodeFrom C P₁) P₂ := by
  induction P₁ generalizing C with
  | nil => rfl
  | cons step P₁ ih => exact ih (tAugment C step.1 step.2)

/-- Applying any sequence of T-augmentations to a nonempty code yields a nonempty code. -/
theorem tCodeFrom_nonempty {C : Finset (List α)} (hC : C.Nonempty) (P : List (List α × ℕ)) :
    (tCodeFrom C P).Nonempty := by
  induction P generalizing C with
  | nil => exact hC
  | cons step P ih => exact ih (tAugment_nonempty C step.1 step.2)

/-- The final T-code generated by a T-prescription `P` starting from `initialTCode α`. -/
noncomputable def finalTCode [Fintype α] (P : List (List α × ℕ)) : Finset (List α) :=
  tCodeFrom (initialTCode α) P

/-- Definitional expansion of `finalTCode`. -/
theorem finalTCode_def [Fintype α] (P : List (List α × ℕ)) :
    finalTCode P = tCodeFrom (initialTCode α) P := by
  rfl

@[simp, grind =]
theorem finalTCode_nil [Fintype α] : finalTCode ([] : List (List α × ℕ)) = initialTCode α := by
  rfl

theorem finalTCode_append [Fintype α] (P₁ P₂ : List (List α × ℕ)) :
    finalTCode (P₁ ++ P₂) = tCodeFrom (finalTCode P₁) P₂ :=
  tCodeFrom_append (initialTCode α) P₁ P₂

/-- When `α` is nonempty, the final T-code of any prescription `P` is nonempty. -/
theorem finalTCode_nonempty [Fintype α] [Nonempty α] (P : List (List α × ℕ)) :
    (finalTCode P).Nonempty :=
  tCodeFrom_nonempty (initialTCode_nonempty α) P

/-- A sequence of pairs `P = [(p₁, k₁), ..., (pₘ, kₘ)]` is a valid T-prescription starting from
a code `C` if at each step `pᵢ ∈ Cᵢ₋₁` and `kᵢ ≥ 1`, where `Cᵢ = tAugment Cᵢ₋₁ pᵢ kᵢ`. -/
def IsTPrescriptionFrom (C : Finset (List α)) : List (List α × ℕ) → Prop
  | [] => True
  | (p, k) :: P => p ∈ C ∧ 1 ≤ k ∧ IsTPrescriptionFrom (tAugment C p k) P

/-- Definitional expansion of `IsTPrescriptionFrom`. -/
theorem isTPrescriptionFrom_def (C : Finset (List α)) (P : List (List α × ℕ)) :
    IsTPrescriptionFrom C P =
      match P with
      | [] => True
      | (p, k) :: P => p ∈ C ∧ 1 ≤ k ∧ IsTPrescriptionFrom (tAugment C p k) P := by
  cases P <;> rfl

@[simp]
theorem isTPrescriptionFrom_nil (C : Finset (List α)) :
    IsTPrescriptionFrom C [] :=
  trivial

@[simp, grind =]
theorem isTPrescriptionFrom_cons {C : Finset (List α)} {step : List α × ℕ}
    {P : List (List α × ℕ)} :
    IsTPrescriptionFrom C (step :: P) ↔
      step.1 ∈ C ∧ 1 ≤ step.2 ∧ IsTPrescriptionFrom (tAugment C step.1 step.2) P :=
  Iff.rfl

theorem isTPrescriptionFrom_append {C : Finset (List α)} {P₁ P₂ : List (List α × ℕ)} :
    IsTPrescriptionFrom C (P₁ ++ P₂) ↔
      IsTPrescriptionFrom C P₁ ∧ IsTPrescriptionFrom (tCodeFrom C P₁) P₂ := by
  induction P₁ generalizing C with
  | nil => simp
  | cons step P₁ ih =>
    simp only [List.cons_append, isTPrescriptionFrom_cons, tCodeFrom_cons, ih, and_assoc]

/-- Any prefix `P.take n` of a valid T-prescription from `C` is valid from `C`. -/
theorem IsTPrescriptionFrom.take {C : Finset (List α)} {P : List (List α × ℕ)}
    (hP : IsTPrescriptionFrom C P) (n : ℕ) :
    IsTPrescriptionFrom C (P.take n) := by
  rw [← List.take_append_drop n P, isTPrescriptionFrom_append] at hP
  exact hP.1

/-- If `C` is prefix-free and `P` is a valid T-prescription from `C`, then `tCodeFrom C P` is
prefix-free. -/
theorem IsPrefixFree.tCodeFrom {C : Finset (List α)} {P : List (List α × ℕ)}
    (hC : IsPrefixFree (C : Set (List α))) (hP : IsTPrescriptionFrom C P) :
    IsPrefixFree (tCodeFrom C P : Set (List α)) := by
  induction P generalizing C with
  | nil => exact hC
  | cons step P ih =>
    rcases hP with ⟨hp, -, hP'⟩
    exact ih (hC.tAugment hp step.2) hP'

/-- If `[] ∉ C` and `P` is a valid T-prescription from `C`, then `[] ∉ tCodeFrom C P`. -/
theorem empty_notMem_tCodeFrom {C : Finset (List α)} {P : List (List α × ℕ)}
    (hε : ([] : List α) ∉ C) (hP : IsTPrescriptionFrom C P) :
    ([] : List α) ∉ tCodeFrom C P := by
  induction P generalizing C with
  | nil => exact hε
  | cons step P ih =>
    rcases hP with ⟨hp, -, hP'⟩
    exact ih (empty_notMem_tAugment hε hp step.2) hP'

/-- Every step `(p, k)` in a valid T-prescription from `C` satisfies `1 ≤ k`. -/
theorem IsTPrescriptionFrom.pos_of_mem {C : Finset (List α)} {P : List (List α × ℕ)}
    (hP : IsTPrescriptionFrom C P) {step : List α × ℕ} (hstep : step ∈ P) :
    1 ≤ step.2 := by
  induction P generalizing C with
  | nil => cases hstep
  | cons hd tl ih =>
    rcases hP with ⟨-, hk, htl⟩
    rcases List.mem_cons.mp hstep with rfl | hmem
    · exact hk
    · exact ih htl hmem

/-- If `[] ∉ C`, every copy pattern selected in a valid T-prescription from `C` is nonempty. -/
theorem IsTPrescriptionFrom.ne_nil_of_mem {C : Finset (List α)} {P : List (List α × ℕ)}
    (hε : ([] : List α) ∉ C) (hP : IsTPrescriptionFrom C P) {step : List α × ℕ}
    (hstep : step ∈ P) : step.1 ≠ [] := by
  induction P generalizing C with
  | nil => cases hstep
  | cons hd tl ih =>
    rcases hP with ⟨hp, -, htl⟩
    rcases List.mem_cons.mp hstep with rfl | hmem
    · exact fun h ↦ hε (h ▸ hp)
    · exact ih (empty_notMem_tAugment hε hp hd.2) htl hmem

/-- A sequence `P : List (List α × ℕ)` is a valid T-prescription over a finite alphabet `α` if it
is valid starting from `initialTCode α`. -/
def IsTPrescription [Fintype α] (P : List (List α × ℕ)) : Prop :=
  IsTPrescriptionFrom (initialTCode α) P

/-- Definitional expansion of `IsTPrescription`. -/
theorem isTPrescription_def [Fintype α] (P : List (List α × ℕ)) :
    IsTPrescription P = IsTPrescriptionFrom (initialTCode α) P := by
  rfl

theorem isTPrescription_iff [Fintype α] {P : List (List α × ℕ)} :
    IsTPrescription P ↔ IsTPrescriptionFrom (initialTCode α) P := by
  rfl

theorem isTPrescription_nil [Fintype α] :
    IsTPrescription ([] : List (List α × ℕ)) :=
  trivial

theorem isTPrescription_append [Fintype α] {P₁ P₂ : List (List α × ℕ)} :
    IsTPrescription (P₁ ++ P₂) ↔
      IsTPrescription P₁ ∧ IsTPrescriptionFrom (finalTCode P₁) P₂ :=
  isTPrescriptionFrom_append

/-- Any prefix `P.take n` of a valid T-prescription is a valid T-prescription. -/
theorem IsTPrescription.take [Fintype α] {P : List (List α × ℕ)}
    (hP : IsTPrescription P) (n : ℕ) :
    IsTPrescription (P.take n) :=
  IsTPrescriptionFrom.take hP n

/-- Every step `(p, k)` in a valid T-prescription satisfies `1 ≤ k`. -/
theorem IsTPrescription.pos_of_mem [Fintype α] {P : List (List α × ℕ)}
    (hP : IsTPrescription P) {step : List α × ℕ} (hstep : step ∈ P) :
    1 ≤ step.2 :=
  IsTPrescriptionFrom.pos_of_mem hP hstep

/-- Every copy pattern selected in a valid T-prescription is nonempty. -/
theorem IsTPrescription.ne_nil_of_mem [Fintype α] {P : List (List α × ℕ)}
    (hP : IsTPrescription P) {step : List α × ℕ} (hstep : step ∈ P) :
    step.1 ≠ [] :=
  IsTPrescriptionFrom.ne_nil_of_mem (empty_notMem_initialTCode α) hP hstep

/-- The final code generated by a valid T-prescription is prefix-free. -/
theorem isPrefixFree_finalTCode [Fintype α] {P : List (List α × ℕ)}
    (hP : IsTPrescription P) :
    IsPrefixFree (finalTCode P : Set (List α)) :=
  (isPrefixFree_initialTCode α).tCodeFrom hP

/-- The empty word `[]` does not belong to the final code generated by a valid T-prescription. -/
theorem empty_notMem_finalTCode [Fintype α] {P : List (List α × ℕ)}
    (hP : IsTPrescription P) :
    ([] : List α) ∉ finalTCode P :=
  empty_notMem_tCodeFrom (empty_notMem_initialTCode α) hP

/-- The final code generated by a valid T-prescription is uniquely decodable. -/
theorem isUniquelyDecodable_finalTCode [Fintype α] {P : List (List α × ℕ)}
    (hP : IsTPrescription P) :
    IsUniquelyDecodable (finalTCode P : Set (List α)) :=
  (isPrefixFree_finalTCode hP).isUniquelyDecodable (empty_notMem_finalTCode hP)

/-- A T-prescription `P` is simple if it is a valid T-prescription and all copy factors
equal `1`. -/
def IsSimpleTPrescription [Fintype α] (P : List (List α × ℕ)) : Prop :=
  IsTPrescription P ∧ ∀ step ∈ P, step.2 = 1

/-- Definitional expansion of `IsSimpleTPrescription`. -/
theorem isSimpleTPrescription_def [Fintype α] (P : List (List α × ℕ)) :
    IsSimpleTPrescription P = (IsTPrescription P ∧ ∀ step ∈ P, step.2 = 1) := by
  rfl

theorem isSimpleTPrescription_iff [Fintype α] {P : List (List α × ℕ)} :
    IsSimpleTPrescription P ↔ IsTPrescription P ∧ ∀ step ∈ P, step.2 = 1 := by
  rfl

theorem isSimpleTPrescription_nil [Fintype α] :
    IsSimpleTPrescription ([] : List (List α × ℕ)) :=
  ⟨trivial, by simp⟩

/-- A simple T-prescription is a valid T-prescription. -/
theorem IsSimpleTPrescription.isTPrescription [Fintype α] {P : List (List α × ℕ)}
    (hP : IsSimpleTPrescription P) :
    IsTPrescription P :=
  hP.1

/-- Every step in a simple T-prescription has copy factor `1`. -/
theorem IsSimpleTPrescription.snd_eq_one [Fintype α] {P : List (List α × ℕ)}
    (hP : IsSimpleTPrescription P) {step : List α × ℕ} (hstep : step ∈ P) :
    step.2 = 1 :=
  hP.2 step hstep

theorem isSimpleTPrescription_append [Fintype α] {P₁ P₂ : List (List α × ℕ)} :
    IsSimpleTPrescription (P₁ ++ P₂) ↔
      IsSimpleTPrescription P₁ ∧
        IsTPrescriptionFrom (finalTCode P₁) P₂ ∧
        ∀ step ∈ P₂, step.2 = 1 := by
  simp only [isSimpleTPrescription_iff, isTPrescription_append, List.mem_append]
  constructor
  · rintro ⟨⟨h1, h2⟩, hstep⟩
    exact ⟨⟨h1, fun s hs ↦ hstep s (Or.inl hs)⟩, h2, fun s hs ↦ hstep s (Or.inr hs)⟩
  · rintro ⟨⟨h1, hs1⟩, h2, hs2⟩
    refine ⟨⟨h1, h2⟩, fun s hs ↦ ?_⟩
    rcases hs with hs | hs
    · exact hs1 s hs
    · exact hs2 s hs

/-- Any prefix `P.take n` of a simple T-prescription is a simple T-prescription. -/
theorem IsSimpleTPrescription.take [Fintype α] {P : List (List α × ℕ)}
    (hP : IsSimpleTPrescription P) (n : ℕ) :
    IsSimpleTPrescription (P.take n) :=
  ⟨hP.1.take n, fun step hstep ↦ hP.2 step (List.mem_of_mem_take hstep)⟩

end TPrescription

section ComplexityAndLength

variable {α : Type*}

/-- The T-complexity $C_{\mathrm{T}}(P) = \sum_{i=1}^m \log_2(k_i + 1)$ of a T-prescription
`P`. -/
noncomputable def tComplexity (P : List (List α × ℕ)) : ℝ :=
  (P.map fun step ↦ Real.logb 2 ((step.2 : ℝ) + 1)).sum

/-- Definitional expansion of `tComplexity`. -/
theorem tComplexity_def (P : List (List α × ℕ)) :
    tComplexity P = (P.map fun step ↦ Real.logb 2 ((step.2 : ℝ) + 1)).sum := by
  rfl

@[simp, grind =]
theorem tComplexity_nil : tComplexity ([] : List (List α × ℕ)) = 0 := by
  simp [tComplexity_def]

@[simp, grind =]
theorem tComplexity_cons (step : List α × ℕ) (P : List (List α × ℕ)) :
    tComplexity (step :: P) = Real.logb 2 ((step.2 : ℝ) + 1) + tComplexity P := by
  simp [tComplexity_def]

@[simp, grind =]
theorem tComplexity_append (P₁ P₂ : List (List α × ℕ)) :
    tComplexity (P₁ ++ P₂) = tComplexity P₁ + tComplexity P₂ := by
  simp [tComplexity_def]

theorem tComplexity_singleton (step : List α × ℕ) :
    tComplexity [step] = Real.logb 2 ((step.2 : ℝ) + 1) := by
  simp [tComplexity_def]

/-- The T-complexity of any prescription is nonnegative. -/
theorem tComplexity_nonneg (P : List (List α × ℕ)) : 0 ≤ tComplexity P := by
  induction P with
  | nil => simp
  | cons step P ih =>
    rw [tComplexity_cons]
    have hlog : 0 ≤ Real.logb 2 ((step.2 : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) step.2])
    linarith

/-- The maximum codeword length $\max_{w \in C} |w|$ of a finite code `C : Finset (List α)`. -/
def codeMaxLength (C : Finset (List α)) : ℕ :=
  C.sup List.length

/-- Definitional expansion of `codeMaxLength`. -/
theorem codeMaxLength_def (C : Finset (List α)) :
    codeMaxLength C = C.sup List.length := by
  rfl

/-- The length of every codeword in `C` is at most `codeMaxLength C`. -/
theorem length_le_codeMaxLength {C : Finset (List α)} {w : List α} (hw : w ∈ C) :
    w.length ≤ codeMaxLength C :=
  Finset.le_sup (f := List.length) hw

/-- In a nonempty finite code `C`, some codeword attains `codeMaxLength C`. -/
theorem exists_mem_length_eq_codeMaxLength {C : Finset (List α)} (hC : C.Nonempty) :
    ∃ w ∈ C, w.length = codeMaxLength C := by
  obtain ⟨w, hw, hsup⟩ := Finset.exists_mem_eq_sup C hC List.length
  exact ⟨w, hw, hsup.symm⟩

/-- The maximum codeword length $\ell_{\max}(P)$ of the final code generated by a T-prescription
`P`. -/
noncomputable def maxCodewordLength [Fintype α] (P : List (List α × ℕ)) : ℕ :=
  codeMaxLength (finalTCode P)

/-- Definitional expansion of `maxCodewordLength`. -/
theorem maxCodewordLength_def [Fintype α] (P : List (List α × ℕ)) :
    maxCodewordLength P = codeMaxLength (finalTCode P) := by
  rfl

@[simp, grind =]
theorem codeMaxLength_initialTCode (α : Type*) [Fintype α] [Nonempty α] :
    codeMaxLength (initialTCode α) = 1 := by
  rw [codeMaxLength_def]
  apply le_antisymm
  · refine Finset.sup_le fun w hw ↦ ?_
    rw [length_eq_one_of_mem_initialTCode hw]
  · obtain ⟨a⟩ := ‹Nonempty α›
    exact Finset.le_sup (f := List.length) (singleton_mem_initialTCode a)

@[simp, grind =]
theorem maxCodewordLength_nil [Fintype α] [Nonempty α] :
    maxCodewordLength ([] : List (List α × ℕ)) = 1 := by
  simp [maxCodewordLength_def]

/-- One T-augmentation step at `p ∈ C` with copy factor `k` increases `codeMaxLength` by
`k * p.length`. -/
theorem codeMaxLength_tAugment {C : Finset (List α)} {p : List α} (hp : p ∈ C) (k : ℕ) :
    codeMaxLength (tAugment C p k) = codeMaxLength C + k * p.length := by
  apply le_antisymm
  · rw [codeMaxLength_def]
    refine Finset.sup_le fun w hw ↦ ?_
    rw [mem_tAugment_iff] at hw
    rcases hw with ⟨j, hj, s, hsC, -, rfl⟩ | rfl
    · rw [List.length_append, List.length_wordPow]
      have h1 : j * p.length ≤ k * p.length := Nat.mul_le_mul_right p.length hj
      have h2 : s.length ≤ codeMaxLength C := length_le_codeMaxLength hsC
      omega
    · rw [List.length_wordPow, Nat.add_mul, Nat.one_mul]
      have h1 : p.length ≤ codeMaxLength C := length_le_codeMaxLength hp
      omega
  · obtain ⟨s, hsC, hslen⟩ := exists_mem_length_eq_codeMaxLength ⟨p, hp⟩
    by_cases hsp : s = p
    · subst hsp
      have hmem : s.wordPow (k + 1) ∈ tAugment C s k := wordPow_succ_mem_tAugment C s k
      have hle := length_le_codeMaxLength hmem
      rw [List.length_wordPow, Nat.add_mul, Nat.one_mul] at hle
      omega
    · have hmem : p.wordPow k ++ s ∈ tAugment C p k :=
        mem_tAugment_iff.mpr (Or.inl ⟨k, le_rfl, s, hsC, hsp, rfl⟩)
      have hle := length_le_codeMaxLength hmem
      rw [List.length_append, List.length_wordPow, hslen] at hle
      omega

/-- For any valid T-prescription `P` from `C`, `codeMaxLength (tCodeFrom C P)` equals
`codeMaxLength C + ∑ (p, k) ∈ P, k * |p|`. -/
theorem codeMaxLength_tCodeFrom {C : Finset (List α)} {P : List (List α × ℕ)}
    (hP : IsTPrescriptionFrom C P) :
    codeMaxLength (tCodeFrom C P) =
      codeMaxLength C + (P.map fun step ↦ step.2 * step.1.length).sum := by
  induction P generalizing C with
  | nil => simp
  | cons step P ih =>
    rcases hP with ⟨hp, -, hP'⟩
    rw [tCodeFrom_cons, ih hP', codeMaxLength_tAugment hp, List.map_cons, List.sum_cons,
      Nat.add_assoc]

/-- Maximum codeword length formula: for any valid T-prescription `P` over a nonempty finite
alphabet `α`, $\ell_{\max}(P) = 1 + \sum_{i=1}^m k_i |p_i|$. -/
theorem maxCodewordLength_eq [Fintype α] [Nonempty α] {P : List (List α × ℕ)}
    (hP : IsTPrescription P) :
    maxCodewordLength P = 1 + (P.map fun step ↦ step.2 * step.1.length).sum := by
  rw [maxCodewordLength_def, finalTCode_def, codeMaxLength_tCodeFrom hP,
    codeMaxLength_initialTCode]

/-- For a simple T-prescription `P` over a nonempty finite alphabet `α`,
$\ell_{\max}(P) = 1 + \sum_{i=1}^m |p_i|$. -/
theorem maxCodewordLength_eq_of_isSimpleTPrescription [Fintype α] [Nonempty α]
    {P : List (List α × ℕ)} (hP : IsSimpleTPrescription P) :
    maxCodewordLength P = 1 + (P.map fun step ↦ step.1.length).sum := by
  rw [maxCodewordLength_eq hP.isTPrescription]
  congr 1
  congr 1
  refine List.map_congr_left fun step hstep ↦ ?_
  rw [hP.snd_eq_one hstep, Nat.one_mul]

/-- The T-complexity of a simple T-prescription `P` of arity `m` is `tComplexity P = m`. -/
theorem tComplexity_eq_of_isSimpleTPrescription [Fintype α]
    {P : List (List α × ℕ)} (hP : IsSimpleTPrescription P) :
    tComplexity P = (P.length : ℝ) := by
  rcases hP with ⟨-, hones⟩
  induction P with
  | nil => simp
  | cons step P ih =>
    have hstep : step.2 = 1 := hones step List.mem_cons_self
    have hP : ∀ s ∈ P, s.2 = 1 := fun s hs ↦ hones s (List.mem_cons_of_mem _ hs)
    have hlog : Real.logb 2 ((1 : ℝ) + 1) = 1 := by
      norm_num
    rw [tComplexity_cons, hstep, Nat.cast_one, hlog, ih hP, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_comm]

end ComplexityAndLength

section NoRecycling

variable {α : Type*}

private theorem exists_strictPrefix_mem_tAugment_self (C : Finset (List α)) {p : List α}
    (hp_ne : p ≠ []) {k : ℕ} (hk : 1 ≤ k) :
    ∃ w ∈ tAugment C p k, List.StrictPrefix p w := by
  refine ⟨p.wordPow (k + 1), wordPow_succ_mem_tAugment C p k, List.strictPrefix_iff.mpr ⟨?_, ?_⟩⟩
  · rw [List.wordPow_succ]
    exact List.prefix_append p (p.wordPow k)
  · intro heq
    have hlen := congrArg List.length heq
    rw [List.length_wordPow] at hlen
    have hp_pos : 0 < p.length := List.length_pos_iff.mpr hp_ne
    have hlt : 1 * p.length < (k + 1) * p.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hp_pos
    omega

private theorem exists_strictPrefix_mem_tAugment_step {C : Finset (List α)} {p : List α}
    (hw : ∃ w ∈ C, List.StrictPrefix p w) (q : List α) (h : ℕ) :
    ∃ w' ∈ tAugment C q h, List.StrictPrefix p w' := by
  rcases hw with ⟨w, hwC, hpw⟩
  by_cases hwq : w = q
  · subst hwq
    refine ⟨w.wordPow (h + 1), wordPow_succ_mem_tAugment C w h,
      List.strictPrefix_iff.mpr ⟨?_, ?_⟩⟩
    · exact hpw.isPrefix.trans (by rw [List.wordPow_succ]; exact List.prefix_append _ _)
    · intro heq
      have hlen := congrArg List.length heq
      rw [List.length_wordPow, Nat.add_mul, Nat.one_mul] at hlen
      have hlt : p.length < w.length := hpw.length_lt
      omega
  · exact ⟨w, mem_tAugment_of_ne hwC hwq h, hpw⟩

private theorem not_mem_map_fst_of_exists_strictPrefix {C : Finset (List α)}
    {P : List (List α × ℕ)} (hC : IsPrefixFree (C : Set (List α)))
    (hP : IsTPrescriptionFrom C P) {p : List α} (hw : ∃ w ∈ C, List.StrictPrefix p w) :
    p ∉ P.map Prod.fst := by
  induction P generalizing C with
  | nil => simp
  | cons step P ih =>
    rcases hP with ⟨hq, -, hP'⟩
    simp only [List.map_cons, List.mem_cons, not_or]
    refine ⟨?_,
      ih (hC.tAugment hq step.2) hP' (exists_strictPrefix_mem_tAugment_step hw step.1 step.2)⟩
    rintro rfl
    rcases hw with ⟨w, hwC, hpw⟩
    exact hpw.ne (hC step.1 hq w hwC hpw.isPrefix)

/-- No-recycling lemma: in any valid T-prescription starting from a prefix-free code `C` with
`[] ∉ C`, no copy pattern is selected more than once. -/
theorem IsTPrescriptionFrom.nodup_map_fst {C : Finset (List α)} {P : List (List α × ℕ)}
    (hC : IsPrefixFree (C : Set (List α))) (hε : ([] : List α) ∉ C)
    (hP : IsTPrescriptionFrom C P) :
    (P.map Prod.fst).Nodup := by
  induction P generalizing C with
  | nil => exact List.nodup_nil
  | cons step P ih =>
    rcases hP with ⟨hp, hk, hP'⟩
    rw [List.map_cons, List.nodup_cons]
    have hC' : IsPrefixFree (tAugment C step.1 step.2 : Set (List α)) := hC.tAugment hp step.2
    have hε' : ([] : List α) ∉ tAugment C step.1 step.2 := empty_notMem_tAugment hε hp step.2
    have hpne : step.1 ≠ [] := fun h ↦ hε (h ▸ hp)
    have hw : ∃ w ∈ tAugment C step.1 step.2, List.StrictPrefix step.1 w :=
      exists_strictPrefix_mem_tAugment_self C hpne hk
    exact ⟨not_mem_map_fst_of_exists_strictPrefix hC' hP' hw, ih hC' hε' hP'⟩

/-- No-recycling theorem: in a valid T-prescription over a finite alphabet, no copy pattern can
be selected twice. -/
theorem IsTPrescription.nodup_map_fst [Fintype α] {P : List (List α × ℕ)}
    (hP : IsTPrescription P) :
    (P.map Prod.fst).Nodup :=
  IsTPrescriptionFrom.nodup_map_fst
    (isPrefixFree_initialTCode α) (empty_notMem_initialTCode α) hP

end NoRecycling

section Witnesses

/-- Concrete binary witness: augmenting `{[0], [1]}` at `[0]` with copy factor `1` produces the
prefix-free, uniquely decodable code `{[0, 0], [0, 1], [1]}`. -/
theorem isPrefixFree_tAugment_fin_two_example :
    tAugment (initialTCode (Fin 2)) [0] 1 = {[0, 0], [0, 1], [1]} ∧
      IsPrefixFree (tAugment (initialTCode (Fin 2)) [0] 1 : Set (List (Fin 2))) ∧
      IsUniquelyDecodable (tAugment (initialTCode (Fin 2)) [0] 1 : Set (List (Fin 2))) := by
  have heq : tAugment (initialTCode (Fin 2)) [0] 1 = {[0, 0], [0, 1], [1]} := by
    rw [tAugment_def, initialTCode_def]
    decide
  have hp : ([0] : List (Fin 2)) ∈ initialTCode (Fin 2) := singleton_mem_initialTCode 0
  exact ⟨heq, (isPrefixFree_initialTCode (Fin 2)).tAugment hp 1,
    (isPrefixFree_initialTCode (Fin 2)).isUniquelyDecodable_tAugment
      (empty_notMem_initialTCode (Fin 2)) hp 1⟩

/-- Concrete binary T-prescription witness: `[([0], 1), ([1], 2)]` is valid, has maximum
codeword length `4`, and has T-complexity `1 + Real.logb 2 3`. -/
theorem isTPrescription_fin_two_example :
    IsTPrescription ([([0], 1), ([1], 2)] : List (List (Fin 2) × ℕ)) ∧
      maxCodewordLength ([([0], 1), ([1], 2)] : List (List (Fin 2) × ℕ)) = 4 ∧
      tComplexity ([([0], 1), ([1], 2)] : List (List (Fin 2) × ℕ)) = 1 + Real.logb 2 3 := by
  have h1 : ([1] : List (Fin 2)) ∈ tAugment (initialTCode (Fin 2)) [0] 1 := by
    rw [isPrefixFree_tAugment_fin_two_example.1]
    decide
  have hvalid : IsTPrescription ([([0], 1), ([1], 2)] : List (List (Fin 2) × ℕ)) := by
    rw [isTPrescription_iff, isTPrescriptionFrom_cons, isTPrescriptionFrom_cons]
    exact ⟨singleton_mem_initialTCode 0, le_rfl, h1, by decide, isTPrescriptionFrom_nil _⟩
  refine ⟨hvalid, ?_, ?_⟩
  · rw [maxCodewordLength_eq hvalid]
    rfl
  · rw [tComplexity_cons, tComplexity_cons, tComplexity_nil]
    have hlog2 : Real.logb 2 ((1 : ℝ) + 1) = 1 := by norm_num
    have h3 : ((2 : ℝ) + 1) = 3 := by norm_num
    simp [hlog2, h3]

/-- Negative witness for non-recycling: selecting `[0]` twice is not a valid T-prescription. -/
theorem not_isTPrescription_repeat_fin_two :
    ¬ IsTPrescription ([([0], 1), ([0], 1)] : List (List (Fin 2) × ℕ)) := by
  intro hvalid
  have hnd : (([([0], 1), ([0], 1)] : List (List (Fin 2) × ℕ)).map Prod.fst).Nodup :=
    hvalid.nodup_map_fst
  simp at hnd

/-- Negative witness for copy factor positivity: copy factor `0` is not valid. -/
theorem not_isTPrescription_zero_factor_fin_two :
    ¬ IsTPrescription ([([0], 0)] : List (List (Fin 2) × ℕ)) := by
  intro hvalid
  have hk := hvalid.pos_of_mem (by simp : (([0] : List (Fin 2)), 0) ∈ [([0], 0)])
  omega

end Witnesses

end InformationTheory

end
