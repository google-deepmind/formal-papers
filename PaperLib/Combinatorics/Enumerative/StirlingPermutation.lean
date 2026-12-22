module

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Multiset.Basic

/-!
# Stirling Permutations of Multisets and Brenti's Differential Recurrence

This module develops Gessel–Stanley and Brenti's theory of Stirling words and Stirling
permutations of arbitrary finite multisets, together with the multiset Stirling descent
polynomial and Brenti's differential recurrence.

Given a preordered alphabet $\alpha$, a word $\pi = (\pi_0, \dots, \pi_{m-1})$ over $\alpha$ is a
*Stirling word* (`List.IsStirlingWord`) if between any two equal entries $\pi_i = \pi_k$
($i < j < k$) every intermediate entry satisfies $\pi_i \le \pi_j$. For a finite multiset $M$,
`Multiset.stirlingPerms M` is the finite set of permutations of $M$ that are Stirling words, and
for a linearly ordered alphabet $\alpha$, `Multiset.stirlingPoly R M` is the generating
polynomial $\sum_{\pi \in \mathrm{Stirling}(M)} X^{\mathrm{des}(\pi) + 1} \in R[X]$.

When a new strict maximum $a$ (`\forall x \in M, x < a`) is adjoined with multiplicity $k \ge 1$,
all $k$ copies of $a$ in any Stirling permutation of $M + k \cdot \{a\}$ must appear as a single
contiguous block `List.replicate k a`. Establishing this contiguous-block insertion bijection
(`Multiset.stirlingInsertMaxEquiv`) and partitioning the `M.card + 1` insertion slots by whether
they split an existing strict descent yields Brenti's differential recurrence
(`Multiset.stirlingPoly_add_replicate_of_lt`) and specializes on `{1, ..., n}` to
$X \cdot p_n(X)$ for the Hirzebruch–Eulerian polynomial `Polynomial.hirzebruchEulerianPoly`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `Multiset.permutations`, `Multiset.mem_permutations`, `Multiset.permutations_zero`,
  `Multiset.permutations_singleton`, `Multiset.length_of_mem_permutations`,
  `Multiset.permutations_replicate`: finite set of word permutations of a multiset.
* `List.strictDescentCount`, `List.stirlingDes`, `List.strictDescentCount_eq_card_filter`,
  `List.strictDescentCount_le_pred_length`, `List.strictDescentCount_append`,
  `List.strictDescentCount_map_of_lt_iff`: strict descent count and shifted Stirling descent
  statistic on words, concatenation formula, and order-isomorphism invariance.
* `List.IsStirlingWord`, `List.instDecidableIsStirlingWord`, `List.IsStirlingWord.sublist`,
  `List.IsStirlingWord.of_nodup`, `List.isStirlingWord_map_iff_of_le_iff`,
  `Multiset.stirlingPerms`, `Multiset.stirlingPerms_of_nodup`: Stirling words and Stirling
  permutations of a multiset.
* `Multiset.stirlingPoly`, `Multiset.stirlingPoly_eq_sum`, `Multiset.stirlingPoly_zero`,
  `Multiset.stirlingPoly_replicate`, `Multiset.map_stirlingPoly`,
  `Multiset.stirlingPoly_map_of_strictMonoOn`: multiset Stirling polynomial and functoriality.
* `Multiset.stirlingInsertMaxEquiv`, `Multiset.sum_X_pow_stirlingDes_insert_replicate`,
  `Multiset.stirlingPoly_add_replicate_of_lt`,
  `Multiset.stirlingPoly_Icc_eq_X_mul_hirzebruchEulerianPoly`: Brenti's contiguous-maximum
  insertion bijection, descent-slot partition, differential recurrence, and specialization to
  Hirzebruch–Eulerian polynomials, together with concrete witnesses.

## References

* Sherry H. F. Yan, Xue Zhu, *Quasi-Stirling Polynomials on Multisets*, arXiv:2106.04347 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

/-! ### Permutations of a finite multiset -/

namespace Multiset

section Permutations

variable {α : Type*} [DecidableEq α]

/-- The finite set of all list permutations whose underlying multiset equals `M`. -/
def permutations (M : Multiset α) : Finset (List α) :=
  Quotient.liftOn M (fun l ↦ l.permutations.toFinset) fun l₁ l₂ h ↦ by
    ext π
    simp only [List.mem_toFinset, List.mem_permutations]
    exact ⟨fun hπ ↦ hπ.trans h, fun hπ ↦ hπ.trans h.symm⟩

/-- Quotient-lifting characterization of `Multiset.permutations`. -/
theorem permutations_def (M : Multiset α) :
    M.permutations = Quotient.liftOn M (fun l ↦ l.permutations.toFinset) (fun _ _ h ↦ by
      ext π
      simp only [List.mem_toFinset, List.mem_permutations]
      exact ⟨fun hπ ↦ hπ.trans h, fun hπ ↦ hπ.trans h.symm⟩) := by
  rfl

/-- On a coerced list `l`, `Multiset.permutations` agrees with `l.permutations.toFinset`. -/
@[simp, grind =]
theorem permutations_coe (l : List α) :
    (l : Multiset α).permutations = l.permutations.toFinset := by
  rfl

/-- A list `π` belongs to `M.permutations` if and only if `(π : Multiset α) = M`. -/
@[simp, grind =]
theorem mem_permutations {M : Multiset α} {π : List α} :
    π ∈ M.permutations ↔ (π : Multiset α) = M := by
  induction M using Quotient.inductionOn with
  | h l => simp [List.mem_permutations, Multiset.coe_eq_coe]

/-- The only permutation of the empty multiset `0` is the empty word `[]`. -/
@[simp, grind =]
theorem permutations_zero : (0 : Multiset α).permutations = {[]} := by
  ext π
  simp

/-- The only permutation of a singleton multiset `{a}` is `[a]`. -/
@[simp, grind =]
theorem permutations_singleton (a : α) : ({a} : Multiset α).permutations = {[a]} := by
  ext π
  rw [mem_permutations, Finset.mem_singleton, ← coe_singleton, coe_eq_coe, List.perm_singleton]

/-- Every list in `M.permutations` has length equal to `M.card`. -/
theorem length_of_mem_permutations {M : Multiset α} {π : List α} (h : π ∈ M.permutations) :
    π.length = M.card := by
  rw [mem_permutations] at h
  rw [← h, coe_card]

/-- The only permutation of `Multiset.replicate n a` is `List.replicate n a`. -/
@[simp, grind =]
theorem permutations_replicate (n : ℕ) (a : α) :
    (Multiset.replicate n a).permutations = {List.replicate n a} := by
  ext π
  rw [mem_permutations, Finset.mem_singleton, ← coe_replicate, coe_eq_coe, List.perm_replicate]

end Permutations

end Multiset

/-! ### Strict descents and shifted Stirling descent statistic on words -/

namespace List

section Descents

variable {α : Type*} [LT α] [DecidableRel (· < · : α → α → Prop)]

/-- The number of strict descents `π[i + 1] < π[i]` (`i + 1 < π.length`) in a word `π`. -/
def strictDescentCount : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if b < a then 1 else 0) + strictDescentCount (b :: rest)

/-- The shifted Stirling descent statistic `strictDescentCount π + 1` used as the exponent in
Gessel–Stanley and Brenti's Stirling polynomial. -/
def stirlingDes (π : List α) : ℕ :=
  π.strictDescentCount + 1

/-- Unfolding identity for `List.stirlingDes`. -/
theorem stirlingDes_def (π : List α) : π.stirlingDes = π.strictDescentCount + 1 := by
  rfl

@[simp, grind =]
theorem strictDescentCount_nil : ([] : List α).strictDescentCount = 0 := by
  rfl

@[simp, grind =]
theorem strictDescentCount_singleton (a : α) : [a].strictDescentCount = 0 := by
  rfl

@[simp, grind =]
theorem strictDescentCount_cons_cons (a b : α) (rest : List α) :
    (a :: b :: rest).strictDescentCount =
      (if b < a then 1 else 0) + (b :: rest).strictDescentCount := by
  rfl

@[simp, grind =]
theorem stirlingDes_nil : ([] : List α).stirlingDes = 1 := by
  rfl

@[simp, grind =]
theorem stirlingDes_singleton (a : α) : [a].stirlingDes = 1 := by
  rfl

/-- The shifted Stirling descent statistic `π.stirlingDes` is always strictly positive. -/
@[simp]
theorem stirlingDes_pos (π : List α) : 0 < π.stirlingDes :=
  Nat.succ_pos _

/-- `List.strictDescentCount` is independent of the `DecidableRel` instance on `(· < ·)`. -/
theorem strictDescentCount_congr_decidable {β : Type*} [LT β]
    (d₁ d₂ : DecidableRel (· < · : β → β → Prop)) (π : List β) :
    @strictDescentCount β _ d₁ π = @strictDescentCount β _ d₂ π := by
  rw [Subsingleton.elim d₁ d₂]

/-- `List.stirlingDes` is independent of the `DecidableRel` instance on `(· < ·)`. -/
theorem stirlingDes_congr_decidable {β : Type*} [LT β]
    (d₁ d₂ : DecidableRel (· < · : β → β → Prop)) (π : List β) :
    @stirlingDes β _ d₁ π = @stirlingDes β _ d₂ π := by
  rw [Subsingleton.elim d₁ d₂]

/-- `List.strictDescentCount π` equals the cardinality of the set of adjacent indices
`i : Fin (π.length - 1)` where `π[i.val + 1] < π[i.val]`. -/
theorem strictDescentCount_eq_card_filter (π : List α) :
    π.strictDescentCount =
      (Finset.univ.filter fun i : Fin (π.length - 1) ↦ π[i.val + 1] < π[i.val]).card := by
  rw [Finset.card_filter]
  induction π with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      rw [strictDescentCount_cons_cons, ih]
      symm
      refine (Fin.sum_univ_succ (f := fun i : Fin (tail.length + 1) ↦
        if (a :: b :: tail)[i.val + 1]'(by simp; omega) <
            (a :: b :: tail)[i.val]'(by simp)
        then 1 else 0)).trans ?_
      rfl

/-- A word `π` of length `m` has at most `m - 1` strict descents. -/
theorem strictDescentCount_le_pred_length (π : List α) :
    π.strictDescentCount ≤ π.length - 1 := by
  rw [strictDescentCount_eq_card_filter]
  exact (Finset.card_le_univ _).trans (by simp)

/-- Concatenating two nonempty words `u` and `v` adds their strict descent counts plus `1` if and
only if a strict descent occurs across the boundary `v.head hv < u.getLast hu`. -/
theorem strictDescentCount_append {u v : List α} (hu : u ≠ []) (hv : v ≠ []) :
    (u ++ v).strictDescentCount =
      u.strictDescentCount + v.strictDescentCount +
        if v.head hv < u.getLast hu then 1 else 0 := by
  induction u with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases v with
      | nil => contradiction
      | cons b tail =>
        simp only [List.singleton_append, strictDescentCount_cons_cons,
          strictDescentCount_singleton, zero_add, List.head_cons, List.getLast_singleton]
        by_cases hba : b < a <;> simp [hba, Nat.add_comm]
    | cons b tail =>
      have hbt : b :: tail ≠ [] := cons_ne_nil b tail
      have happ : (a :: b :: tail) ++ v = a :: b :: (tail ++ v) := rfl
      rw [happ, strictDescentCount_cons_cons, ← cons_append, ih hbt, strictDescentCount_cons_cons,
        getLast_cons hbt]
      by_cases hba : b < a <;> simp [hba, Nat.add_assoc]

/-- Appending a single letter `a` to a nonempty word `u` increments `strictDescentCount` by `1`
if and only if `a < u.getLast hu`. -/
theorem strictDescentCount_append_singleton {u : List α} (hu : u ≠ []) (a : α) :
    (u ++ [a]).strictDescentCount =
      u.strictDescentCount + if a < u.getLast hu then 1 else 0 := by
  rw [strictDescentCount_append hu (cons_ne_nil a []), strictDescentCount_singleton, head_cons,
    Nat.add_zero]

/-- Any map preserving strict inequalities on the entries of `π` preserves `strictDescentCount`. -/
theorem strictDescentCount_map_of_lt_iff {β : Type*} [LT β]
    [DecidableRel (· < · : β → β → Prop)] {f : α → β} {π : List α}
    (hf : ∀ x ∈ π, ∀ y ∈ π, f x < f y ↔ x < y) :
    (π.map f).strictDescentCount = π.strictDescentCount := by
  induction π with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      have hba : f b < f a ↔ b < a :=
        hf b (mem_cons_of_mem a mem_cons_self) a mem_cons_self
      have htail : ∀ x ∈ b :: tail, ∀ y ∈ b :: tail, f x < f y ↔ x < y :=
        fun x hx y hy ↦ hf x (mem_cons_of_mem a hx) y (mem_cons_of_mem a hy)
      have ih' : (f b :: tail.map f).strictDescentCount = (b :: tail).strictDescentCount :=
        ih htail
      simp only [map_cons, strictDescentCount_cons_cons, hba, ih']

/-- Any map preserving strict inequalities on the entries of `π` preserves `stirlingDes`. -/
theorem stirlingDes_map_of_lt_iff {β : Type*} [LT β]
    [DecidableRel (· < · : β → β → Prop)] {f : α → β} {π : List α}
    (hf : ∀ x ∈ π, ∀ y ∈ π, f x < f y ↔ x < y) :
    (π.map f).stirlingDes = π.stirlingDes := by
  rw [stirlingDes_def, stirlingDes_def, strictDescentCount_map_of_lt_iff hf]

end Descents

/-- Constant words `List.replicate n a` over a preordered type have zero strict descents. -/
@[simp, grind =]
theorem strictDescentCount_replicate {α : Type*} [Preorder α]
    [DecidableRel (· < · : α → α → Prop)] (n : ℕ) (a : α) :
    (List.replicate n a).strictDescentCount = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      simp only [replicate_succ, strictDescentCount_cons_cons, lt_irrefl, ↓reduceIte, zero_add]
      exact ih

/-! ### Stirling words over a preordered alphabet -/

section StirlingWords

/-- A word `π` over a preordered type `α` is a *Stirling word* (Brenti 1989) if between any two
equal entries `π[i] = π[k]` (`i < j < k`) every intermediate entry satisfies `π[i] ≤ π[j]`. -/
def IsStirlingWord {α : Type*} [Preorder α] (π : List α) : Prop :=
  ∀ ⦃i j k : ℕ⦄ (hi : i < π.length) (hj : j < π.length) (hk : k < π.length),
    i < j → j < k → π[i] = π[k] → π[i] ≤ π[j]

/-- Unfolding identity for `List.IsStirlingWord`. -/
theorem isStirlingWord_def {α : Type*} [Preorder α] (π : List α) :
    π.IsStirlingWord =
      ∀ ⦃i j k : ℕ⦄ (hi : i < π.length) (hj : j < π.length) (hk : k < π.length),
        i < j → j < k → π[i] = π[k] → π[i] ≤ π[j] := by
  rfl

/-- Pointwise index characterization of `List.IsStirlingWord`. -/
theorem isStirlingWord_iff {α : Type*} [Preorder α] {π : List α} :
    π.IsStirlingWord ↔
      ∀ ⦃i j k : ℕ⦄ (hi : i < π.length) (hj : j < π.length) (hk : k < π.length),
        i < j → j < k → π[i] = π[k] → π[i] ≤ π[j] := by
  rfl

/-- Decidability of `List.IsStirlingWord` over a preordered alphabet with decidable equality and
order. -/
instance instDecidableIsStirlingWord {α : Type*} [DecidableEq α] [Preorder α]
    [DecidableRel (· ≤ · : α → α → Prop)] (π : List α) : Decidable π.IsStirlingWord :=
  decidable_of_iff
    (∀ i j k : Fin π.length, i.val < j.val → j.val < k.val → π[i] = π[k] → π[i] ≤ π[j])
    (by
      rw [isStirlingWord_iff]
      exact ⟨fun h i j k hi hj hk hij hjk heq ↦ h ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk heq,
        fun h i j k hij hjk heq ↦ h i.isLt j.isLt k.isLt hij hjk heq⟩)

@[simp]
theorem isStirlingWord_nil {α : Type*} [Preorder α] : ([] : List α).IsStirlingWord := by
  intro i _ _ hi
  exact False.elim (Nat.not_lt_zero i hi)

@[simp]
theorem isStirlingWord_singleton {α : Type*} [Preorder α] (a : α) : [a].IsStirlingWord := by
  intro i j k _ _ hk hij hjk
  simp only [length_singleton] at hk
  omega

@[simp]
theorem isStirlingWord_replicate {α : Type*} [Preorder α] (n : ℕ) (a : α) :
    (List.replicate n a).IsStirlingWord := by
  intro i j _ hi hj _ _ _ _
  simp only [getElem_replicate]
  exact le_rfl

private lemma sublist_index_embedding {α : Type*} {u v : List α} (h : u <+ v) :
    ∃ g : Fin u.length → Fin v.length,
      StrictMono g ∧ ∀ i : Fin u.length, v[(g i).val] = u[i.val] := by
  induction h with
  | slnil =>
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | cons b _ ih =>
    obtain ⟨g, hg, heq⟩ := ih
    exact ⟨fun i ↦ (g i).succ, fun i j hij ↦ Fin.succ_lt_succ_iff.mpr (hg hij),
      fun i ↦ heq i⟩
  | cons_cons b _ ih =>
    obtain ⟨g, hg, heq⟩ := ih
    refine ⟨Fin.cases 0 (fun i ↦ (g i).succ), ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact False.elim (lt_irrefl _ hij)
        | succ j' =>
          simp only [Fin.cases_zero, Fin.cases_succ]
          exact Fin.succ_pos _
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact False.elim (Nat.not_lt_zero _ hij)
        | succ j' =>
          simp only [Fin.cases_succ]
          exact Fin.succ_lt_succ_iff.mpr (hg (Fin.succ_lt_succ_iff.mp hij))
    · intro i
      exact Fin.cases rfl (fun i' ↦ heq i') i

/-- Any sublist of a Stirling word is again a Stirling word. -/
theorem IsStirlingWord.sublist {α : Type*} [Preorder α] {u v : List α}
    (hv : v.IsStirlingWord) (hsub : u <+ v) : u.IsStirlingWord := by
  obtain ⟨g, hg, heq⟩ := sublist_index_embedding hsub
  intro i j k hi hj hk hij hjk hik
  let fi : Fin u.length := ⟨i, hi⟩
  let fj : Fin u.length := ⟨j, hj⟩
  let fk : Fin u.length := ⟨k, hk⟩
  have hgi : v[(g fi).val] = u[i] := heq fi
  have hgj : v[(g fj).val] = u[j] := heq fj
  have hgk : v[(g fk).val] = u[k] := heq fk
  rw [← hgi, ← hgj]
  exact hv (g fi).isLt (g fj).isLt (g fk).isLt (hg hij) (hg hjk) (by rw [hgi, hgk, hik])

/-- Every duplicate-free word is vacuously a Stirling word. -/
theorem IsStirlingWord.of_nodup {α : Type*} [Preorder α] {π : List α} (h : π.Nodup) :
    π.IsStirlingWord := by
  intro i j k hi _ hk hij hjk heq
  have hik : i = k := (Nodup.getElem_inj_iff h).mp heq
  omega

/-- Mapping by a function that reflects and preserves `(· ≤ ·)` on the entries of `π` preserves
`List.IsStirlingWord` in both directions. -/
theorem isStirlingWord_map_iff_of_le_iff {α β : Type*} [PartialOrder α] [PartialOrder β]
    {f : α → β} {π : List α} (hf : ∀ x ∈ π, ∀ y ∈ π, f x ≤ f y ↔ x ≤ y) :
    (π.map f).IsStirlingWord ↔ π.IsStirlingWord := by
  have heq_iff : ∀ x ∈ π, ∀ y ∈ π, f x = f y ↔ x = y := fun x hx y hy ↦ by
    rw [le_antisymm_iff, le_antisymm_iff, hf x hx y hy, hf y hy x hx]
  constructor
  · intro h i j k hi hj hk hij hjk heq
    have hi' : i < (π.map f).length := by simpa using hi
    have hj' : j < (π.map f).length := by simpa using hj
    have hk' : k < (π.map f).length := by simpa using hk
    have hle := h hi' hj' hk' hij hjk (by simp [heq])
    simp only [getElem_map] at hle
    exact (hf π[i] (getElem_mem hi) π[j] (getElem_mem hj)).mp hle
  · intro h i j k hi hj hk hij hjk heq
    simp only [length_map] at hi hj hk
    simp only [getElem_map] at heq ⊢
    have hik : π[i] = π[k] := (heq_iff π[i] (getElem_mem hi) π[k] (getElem_mem hk)).mp heq
    exact (hf π[i] (getElem_mem hi) π[j] (getElem_mem hj)).mpr (h hi hj hk hij hjk hik)

end StirlingWords

end List

/-! ### Stirling permutations and Stirling polynomial of a multiset -/

namespace Multiset

section StirlingPerms

variable {α : Type*} [DecidableEq α] [Preorder α] [DecidableRel (· ≤ · : α → α → Prop)]

/-- The finite set of Stirling permutations of a multiset `M`: permutations of `M` satisfying
`List.IsStirlingWord`. -/
def stirlingPerms (M : Multiset α) : Finset (List α) :=
  M.permutations.filter List.IsStirlingWord

/-- Unfolding identity for `Multiset.stirlingPerms`. -/
theorem stirlingPerms_def (M : Multiset α) :
    M.stirlingPerms = M.permutations.filter List.IsStirlingWord := by
  rfl

@[simp, grind =]
theorem mem_stirlingPerms {M : Multiset α} {π : List α} :
    π ∈ M.stirlingPerms ↔ (π : Multiset α) = M ∧ π.IsStirlingWord := by
  rw [stirlingPerms_def, Finset.mem_filter, mem_permutations]

@[simp, grind =]
theorem stirlingPerms_zero : (0 : Multiset α).stirlingPerms = {[]} := by
  ext π
  simp +contextual

@[simp, grind =]
theorem stirlingPerms_replicate (n : ℕ) (a : α) :
    (Multiset.replicate n a).stirlingPerms = {List.replicate n a} := by
  ext π
  simp only [mem_stirlingPerms, Finset.mem_singleton]
  constructor
  · rintro ⟨hπ, _⟩
    exact Finset.mem_singleton.mp (by rw [← permutations_replicate, mem_permutations]; exact hπ)
  · rintro rfl
    exact ⟨coe_replicate n a, List.isStirlingWord_replicate n a⟩

/-- When `M` has no duplicate elements, every permutation of `M` is a Stirling permutation. -/
theorem stirlingPerms_of_nodup {M : Multiset α} (hM : M.Nodup) :
    M.stirlingPerms = M.permutations := by
  ext π
  simp only [mem_stirlingPerms, mem_permutations, and_iff_left_iff_imp]
  intro hπ
  apply List.IsStirlingWord.of_nodup
  rwa [← coe_nodup, hπ]

end StirlingPerms

section StirlingPoly

/-- Brenti's Stirling polynomial of a multiset `M` over a linearly ordered alphabet `α`:
$\sum_{\pi \in \mathrm{Stirling}(M)} X^{\mathrm{stirlingDes}(\pi)} \in R[X]$. -/
noncomputable def stirlingPoly (R : Type*) [Semiring R] {α : Type*} [LinearOrder α]
    (M : Multiset α) : R[X] := by
  classical
  exact ∑ π ∈ M.stirlingPerms, Polynomial.X ^ π.stirlingDes

/-- Unfolding identity for `Multiset.stirlingPoly` using the canonical decidability instances of
`LinearOrder α`. -/
theorem stirlingPoly_def (R : Type*) [Semiring R] {α : Type*} [LinearOrder α]
    (M : Multiset α) :
    M.stirlingPoly R = ∑ π ∈ M.stirlingPerms, Polynomial.X ^ π.stirlingDes := by
  unfold stirlingPoly
  congr 1

/-- Sum expansion of `Multiset.stirlingPoly` with respect to any explicit decidability instances
on `α`. -/
theorem stirlingPoly_eq_sum (R : Type*) [Semiring R] {α : Type*} [LinearOrder α]
    (instDE : DecidableEq α) (instDLE : DecidableRel (· ≤ · : α → α → Prop))
    (instDLT : DecidableRel (· < · : α → α → Prop)) (M : Multiset α) :
    M.stirlingPoly R =
      ∑ π ∈ @stirlingPerms α instDE _ instDLE M,
        Polynomial.X ^ @List.stirlingDes α _ instDLT π := by
  rw [stirlingPoly_def]
  congr 1
  · congr
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
  · funext π
    rw [List.stirlingDes_congr_decidable]

@[simp, grind =]
theorem stirlingPoly_zero (R : Type*) [Semiring R] {α : Type*} [LinearOrder α] :
    (0 : Multiset α).stirlingPoly R = Polynomial.X := by
  rw [stirlingPoly_def, stirlingPerms_zero, Finset.sum_singleton, List.stirlingDes_nil, pow_one]

/-- Every homogeneous multiset `Multiset.replicate k a` has Stirling polynomial `X`. -/
@[simp, grind =]
theorem stirlingPoly_replicate (R : Type*) [Semiring R] {α : Type*} [LinearOrder α]
    (k : ℕ) (a : α) :
    (Multiset.replicate k a).stirlingPoly R = Polynomial.X := by
  rw [stirlingPoly_def, stirlingPerms_replicate, Finset.sum_singleton, List.stirlingDes_def,
    List.strictDescentCount_replicate, zero_add, pow_one]

/-- Ring homomorphisms commute with `Multiset.stirlingPoly`. -/
theorem map_stirlingPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {α : Type*} [LinearOrder α] (M : Multiset α) :
    (M.stirlingPoly R).map f = M.stirlingPoly S := by
  rw [stirlingPoly_def, stirlingPoly_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Polynomial.map_pow, Polynomial.map_X]

private lemma exists_perm_of_perm_map {α β : Type*} (f : α → β) {u v : List β}
    (h : u.Perm v) : ∀ {l : List α}, v = l.map f → ∃ π : List α, π.Perm l ∧ π.map f = u := by
  induction h with
  | nil =>
    intro l hl
    cases l with
    | nil => exact ⟨[], List.Perm.nil, rfl⟩
    | cons _ _ => simp at hl
  | cons b _ ih =>
    intro l hl
    cases l with
    | nil => simp at hl
    | cons a l' =>
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      obtain ⟨π', hπ', rfl⟩ := ih rfl
      exact ⟨a :: π', hπ'.cons a, rfl⟩
  | swap b₁ b₂ _ =>
    intro l hl
    cases l with
    | nil => simp at hl
    | cons a₂ l₁ =>
      cases l₁ with
      | nil => simp at hl
      | cons a₁ l' =>
        simp only [List.map_cons, List.cons.injEq] at hl
        obtain ⟨rfl, rfl, rfl⟩ := hl
        exact ⟨a₁ :: a₂ :: l', List.Perm.swap a₂ a₁ l', rfl⟩
  | trans _ _ ih₁ ih₂ =>
    intro l hl
    obtain ⟨π₂, hπ₂, hmap₂⟩ := ih₂ hl
    obtain ⟨π₁, hπ₁, hmap₁⟩ := ih₁ hmap₂.symm
    exact ⟨π₁, hπ₁.trans hπ₂, hmap₁⟩

/-- Any map preserving and reflecting strict inequalities on the support of `M` preserves
`Multiset.stirlingPoly`. -/
theorem stirlingPoly_map_of_strictMonoOn (R : Type*) [Semiring R] {α β : Type*}
    [LinearOrder α] [LinearOrder β] {M : Multiset α} {f : α → β}
    (hf : ∀ x ∈ M, ∀ y ∈ M, f x < f y ↔ x < y) :
    (M.map f).stirlingPoly R = M.stirlingPoly R := by
  have hle : ∀ x ∈ M, ∀ y ∈ M, f x ≤ f y ↔ x ≤ y := fun x hx y hy ↦ by
    rw [← not_lt, ← not_lt, hf y hy x hx]
  have hinj : ∀ x ∈ M, ∀ y ∈ M, f x = f y → x = y := fun x hx y hy heq ↦ by
    apply le_antisymm
    · exact (hle x hx y hy).mp (le_of_eq heq)
    · exact (hle y hy x hx).mp (le_of_eq heq.symm)
  rw [stirlingPoly_def, stirlingPoly_def]
  symm
  refine Finset.sum_nbij (List.map f) ?_ ?_ ?_ ?_
  · intro π hπ
    rw [mem_stirlingPerms] at hπ ⊢
    obtain ⟨hMπ, hSπ⟩ := hπ
    have hmem : ∀ x ∈ π, x ∈ M := fun x hx ↦ hMπ ▸ mem_coe.mpr hx
    refine ⟨by rw [← map_coe, hMπ], ?_⟩
    exact (List.isStirlingWord_map_iff_of_le_iff
      (fun x hx y hy ↦ hle x (hmem x hx) y (hmem y hy))).mpr hSπ
  · intro π₁ hπ₁ π₂ hπ₂ heq
    rw [Finset.mem_coe, mem_stirlingPerms] at hπ₁ hπ₂
    have hmem₁ : ∀ x ∈ π₁, x ∈ M := fun x hx ↦ hπ₁.1 ▸ mem_coe.mpr hx
    have hmem₂ : ∀ y ∈ π₂, y ∈ M := fun y hy ↦ hπ₂.1 ▸ mem_coe.mpr hy
    clear hπ₁ hπ₂
    induction π₁ generalizing π₂ with
    | nil =>
      cases π₂ with
      | nil => rfl
      | cons _ _ => simp at heq
    | cons a₁ t₁ ih =>
      cases π₂ with
      | nil => simp at heq
      | cons a₂ t₂ =>
        simp only [List.map_cons, List.cons.injEq] at heq
        have ha : a₁ = a₂ := hinj a₁ (hmem₁ a₁ List.mem_cons_self)
          a₂ (hmem₂ a₂ List.mem_cons_self) heq.1
        subst ha
        congr 1
        exact ih heq.2 (fun x hx ↦ hmem₁ x (List.mem_cons_of_mem _ hx))
          (fun y hy ↦ hmem₂ y (List.mem_cons_of_mem _ hy))
  · intro σ hσ
    rw [Finset.mem_coe, mem_stirlingPerms] at hσ
    obtain ⟨hMσ, hSσ⟩ := hσ
    obtain ⟨l, rfl⟩ : ∃ l : List α, (l : Multiset α) = M :=
      Quot.inductionOn M fun l ↦ ⟨l, rfl⟩
    rw [map_coe, coe_eq_coe] at hMσ
    obtain ⟨π, hπl, rfl⟩ := exists_perm_of_perm_map f hMσ rfl
    have hπM : (π : Multiset α) = (l : Multiset α) := coe_eq_coe.mpr hπl
    have hmem : ∀ x ∈ π, x ∈ (l : Multiset α) := fun x hx ↦ hπM ▸ mem_coe.mpr hx
    have hSπ : π.IsStirlingWord :=
      (List.isStirlingWord_map_iff_of_le_iff
        (fun x hx y hy ↦ hle x (hmem x hx) y (hmem y hy))).mp hSσ
    exact ⟨π, Finset.mem_coe.mpr (mem_stirlingPerms.mpr ⟨hπM, hSπ⟩), rfl⟩
  · intro π hπ
    rw [mem_stirlingPerms] at hπ
    have hmem : ∀ x ∈ π, x ∈ M := fun x hx ↦ hπ.1 ▸ mem_coe.mpr hx
    rw [List.stirlingDes_map_of_lt_iff (fun x hx y hy ↦ hf x (hmem x hx) y (hmem y hy))]

/-- Evaluating `M.stirlingPoly R` at `1` yields `(M.stirlingPerms.card : R)`. -/
@[simp, grind =]
theorem eval_one_stirlingPoly (R : Type*) [Semiring R] {α : Type*} [LinearOrder α]
    (M : Multiset α) :
    (M.stirlingPoly R).eval 1 = (M.stirlingPerms.card : R) := by
  classical
  rw [stirlingPoly_def]
  induction M.stirlingPerms using Finset.induction_on with
  | empty => simp
  | insert π s hπ ih =>
    rw [Finset.sum_insert hπ, Finset.card_insert_of_notMem hπ, Polynomial.eval_add, ih,
      Polynomial.eval_X_pow, one_pow, Nat.cast_add, Nat.cast_one]
    ac_rfl

/-- Evaluating `M.stirlingPoly ℕ` at `1` counts the Stirling permutations of `M`. -/
theorem eval_one_stirlingPoly_nat {α : Type*} [LinearOrder α] (M : Multiset α) :
    (M.stirlingPoly ℕ).eval 1 = M.stirlingPerms.card := by
  simp

end StirlingPoly

/-! ### Brenti's contiguous-maximum insertion bijection and differential recurrence -/

section BrentiRecurrence

variable {α : Type*} [LinearOrder α]

omit [LinearOrder α] in
private lemma getElem_insert_replicate_eq {π : List α} {j k : ℕ} (hj : j ≤ π.length) {a : α}
    {t : ℕ} (ht : t < (π.take j ++ List.replicate k a ++ π.drop j).length)
    (hnot : ¬ (j ≤ t ∧ t < j + k)) :
    (π.take j ++ List.replicate k a ++ π.drop j)[t] =
      π[if t < j then t else t - k]'(by
        simp only [List.length_append, List.length_take, List.length_replicate, List.length_drop,
          Nat.min_eq_left hj] at ht
        split_ifs <;> omega) := by
  have hlen₁ : (π.take j).length = j := by simp [hj]
  have hlen₂ : (π.take j ++ List.replicate k a).length = j + k := by simp [hj]
  by_cases htj : t < j
  · simp only [htj, ↓reduceIte]
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.getElem_take]
  · have htk : j + k ≤ t := by omega
    simp only [htj, ↓reduceIte]
    rw [List.getElem_append_right (by rw [hlen₂]; exact htk), List.getElem_drop]
    congr 1
    omega

private lemma isStirlingWord_insert_replicate {π : List α} (hπ : π.IsStirlingWord)
    {a : α} (ha : ∀ x ∈ π, x < a) (j k : ℕ) :
    (π.take j ++ List.replicate k a ++ π.drop j).IsStirlingWord := by
  have hle_case : ∀ {m : ℕ}, m ≤ π.length →
      (π.take m ++ List.replicate k a ++ π.drop m).IsStirlingWord := by
    intro j hj
    set σ := π.take j ++ List.replicate k a ++ π.drop j
    have hlen₁ : (π.take j).length = j := by simp [hj]
    have hlen₂ : (π.take j ++ List.replicate k a).length = j + k := by simp [hj]
    have hmid : ∀ {t : ℕ} (ht : t < σ.length), j ≤ t ∧ t < j + k ↔ σ[t] = a := by
      intro t ht
      constructor
      · rintro ⟨h1, h2⟩
        rw [List.getElem_append_left (by rw [hlen₂]; exact h2),
          List.getElem_append_right (by rw [hlen₁]; exact h1), List.getElem_replicate]
      · intro hta
        by_contra hnot
        have hmem : σ[t] ∈ π := by
          rw [getElem_insert_replicate_eq hj ht hnot]
          exact List.getElem_mem _
        exact (ne_of_lt (ha _ hmem)) hta
    intro i m r hi hm hr him hmr hir
    by_cases hia : σ[i] = a
    · have hra : σ[r] = a := hir.symm.trans hia
      have hi_mid := (hmid hi).mpr hia
      have hr_mid := (hmid hr).mpr hra
      have hm_mid : σ[m] = a := (hmid hm).mp ⟨by omega, by omega⟩
      rw [hia, hm_mid]
    · by_cases hma : σ[m] = a
      · have hi_not : ¬ (j ≤ i ∧ i < j + k) := fun h ↦ hia ((hmid hi).mp h)
        have hmem : σ[i] ∈ π := by
          rw [getElem_insert_replicate_eq hj hi hi_not]
          exact List.getElem_mem _
        rw [hma]
        exact le_of_lt (ha _ hmem)
      · have hi_not : ¬ (j ≤ i ∧ i < j + k) := fun h ↦ hia ((hmid hi).mp h)
        have hm_not : ¬ (j ≤ m ∧ m < j + k) := fun h ↦ hma ((hmid hm).mp h)
        have hr_not : ¬ (j ≤ r ∧ r < j + k) := fun h ↦ hia (hir.trans ((hmid hr).mp h))
        rw [getElem_insert_replicate_eq hj hi hi_not,
          getElem_insert_replicate_eq hj hm hm_not]
        rw [getElem_insert_replicate_eq hj hi hi_not,
          getElem_insert_replicate_eq hj hr hr_not] at hir
        exact hπ _ _ _ (by split_ifs <;> omega) (by split_ifs <;> omega) hir
  by_cases hj : j ≤ π.length
  · exact hle_case hj
  · have h1 := hle_case (le_rfl : π.length ≤ π.length)
    rwa [List.take_length, List.drop_length,
      ← List.take_of_length_le (Nat.le_of_not_le hj),
      ← List.drop_eq_nil_of_le (Nat.le_of_not_le hj)] at h1

private lemma replicate_prefix_of_imp_eq {xs : List α} {a : α}
    (hpref : ∀ ⦃m t : ℕ⦄ (hm : m < xs.length) (ht : t < xs.length),
      m < t → xs[t] = a → xs[m] = a) :
    xs = List.replicate (xs.count a) a ++ xs.filter (· != a) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    by_cases hya : y = a
    · subst hya
      have hys : ∀ ⦃m t : ℕ⦄ (hm : m < ys.length) (ht : t < ys.length),
          m < t → ys[t] = y → ys[m] = y := fun m t hm ht hmt hyt ↦
        hpref (Nat.succ_lt_succ hm) (Nat.succ_lt_succ ht) (Nat.succ_lt_succ hmt) hyt
      rw [List.count_cons_self, List.replicate_succ, List.cons_append, List.filter_cons_of_neg
        (by simp)]
      exact congrArg (y :: ·) (ih hys)
    · have hnotin : y :: ys = (y :: ys).filter (· != a) := by
        symm
        rw [List.filter_eq_self]
        intro z hz
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hz
        by_cases ht0 : t = 0
        · subst ht0
          simpa using hya
        · have hy0 : (y :: ys)[0] = y := rfl
          exact bne_iff_ne.mpr fun hza ↦
            hya (hy0.symm.trans (hpref (Nat.zero_lt_succ _) ht (Nat.pos_of_ne_zero ht0) hza))
      have hcnt : (y :: ys).count a = 0 := List.count_eq_zero.mpr fun hmem ↦ by
        obtain ⟨t, ht, heq⟩ := List.getElem_of_mem hmem
        by_cases ht0 : t = 0
        · subst ht0; exact hya heq
        · exact hya (hpref (Nat.zero_lt_succ _) ht (Nat.pos_of_ne_zero ht0) heq)
      rw [hcnt, List.replicate_zero, List.nil_append]
      exact hnotin

private lemma stirlingWord_decomp_max {σ : List α} (hS : σ.IsStirlingWord) {a : α}
    (hle : ∀ x ∈ σ, x ≤ a) :
    σ = (σ.filter (· != a)).take (σ.takeWhile (· != a)).length ++
      List.replicate (σ.count a) a ++
      (σ.filter (· != a)).drop (σ.takeWhile (· != a)).length := by
  suffices h : ∃ v : List α,
      σ = σ.takeWhile (· != a) ++ List.replicate (σ.count a) a ++ v ∧
        σ.filter (· != a) = σ.takeWhile (· != a) ++ v by
    obtain ⟨v, hσ, hfilt⟩ := h
    have htake : (σ.filter (· != a)).take (σ.takeWhile (· != a)).length =
        σ.takeWhile (· != a) := by
      rw [hfilt, List.take_left]
    have hdrop : (σ.filter (· != a)).drop (σ.takeWhile (· != a)).length = v := by
      rw [hfilt, List.drop_left]
    rw [htake, hdrop]
    exact hσ
  induction σ with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons x xs ih =>
    have hS_xs : xs.IsStirlingWord := hS.sublist (List.sublist_cons_self x xs)
    have hle_xs : ∀ y ∈ xs, y ≤ a := fun y hy ↦ hle y (List.mem_cons_of_mem x hy)
    by_cases hxa : x = a
    · subst hxa
      have hpref : ∀ ⦃m t : ℕ⦄ (hm : m < xs.length) (ht : t < xs.length),
          m < t → xs[t] = x → xs[m] = x := by
        intro m t hm ht hmt hxt
        have h1 : x ≤ xs[m] :=
          hS (Nat.zero_lt_succ _) (Nat.succ_lt_succ hm) (Nat.succ_lt_succ ht)
            (Nat.succ_pos m) (Nat.succ_lt_succ hmt) hxt.symm
        exact le_antisymm (hle_xs xs[m] (List.getElem_mem hm)) h1
      refine ⟨xs.filter (· != x), ?_, ?_⟩
      · rw [List.takeWhile_cons_of_neg (by simp), List.nil_append, List.count_cons_self,
          List.replicate_succ, List.cons_append]
        exact congrArg (x :: ·) (replicate_prefix_of_imp_eq hpref)
      · rw [List.takeWhile_cons_of_neg (by simp), List.nil_append,
          List.filter_cons_of_neg (by simp)]
    · obtain ⟨v, hxs, hfilt⟩ := ih hS_xs hle_xs
      have hxb : (x != a) = true := bne_iff_ne.mpr hxa
      refine ⟨v, ?_, ?_⟩
      · rw [List.takeWhile_cons_of_pos (p := (· != a)) hxb, List.count_cons_of_ne hxa,
          List.cons_append, List.cons_append]
        exact congrArg (x :: ·) hxs
      · rw [List.takeWhile_cons_of_pos (p := (· != a)) hxb,
          List.filter_cons_of_pos (p := (· != a)) hxb, List.cons_append]
        exact congrArg (x :: ·) hfilt

/-- **Brenti's contiguous-maximum insertion equivalence**: for a multiset `M`, an element `a`
strictly greater than every element of `M`, and multiplicity `k ≥ 1`, inserting the contiguous
block `List.replicate k a` at position `j : Fin (M.card + 1)` defines a bijection from
`{π // π ∈ M.stirlingPerms} × Fin (M.card + 1)` onto
`{σ // σ ∈ (M + Multiset.replicate k a).stirlingPerms}`. -/
def stirlingInsertMaxEquiv {M : Multiset α} {a : α} {k : ℕ} (ha : ∀ x ∈ M, x < a)
    (hk : 1 ≤ k) :
    {π // π ∈ M.stirlingPerms} × Fin (M.card + 1) ≃
      {σ // σ ∈ (M + Multiset.replicate k a).stirlingPerms} where
  toFun p :=
    ⟨p.1.val.take p.2.val ++ List.replicate k a ++ p.1.val.drop p.2.val, by
      obtain ⟨⟨π, hπ⟩, j⟩ := p
      rw [mem_stirlingPerms] at hπ ⊢
      refine ⟨?_, isStirlingWord_insert_replicate hπ.2 (fun x hx ↦ ha x (hπ.1 ▸ mem_coe.mpr hx))
        j.val k⟩
      rw [← coe_add, ← coe_add, add_right_comm, coe_add, List.take_append_drop, hπ.1,
        coe_replicate]⟩
  invFun σ :=
    ⟨⟨σ.val.filter (· != a), by
        have hσ := mem_stirlingPerms.mp σ.property
        rw [mem_stirlingPerms]
        refine ⟨?_, hσ.2.sublist List.filter_sublist⟩
        have hcoe : ((σ.val.filter (· != a) : List α) : Multiset α) =
            (σ.val : Multiset α).filter (fun x ↦ x ≠ a) := by
          rw [show (fun x : α ↦ x != a) = (fun x ↦ decide (x ≠ a)) from by
            funext x; by_cases hx : x = a <;> simp [hx]]
          rw [filter_coe]
        rw [hcoe, hσ.1, filter_add, filter_eq_self.mpr (fun x hx ↦ ne_of_lt (ha x hx)),
          filter_eq_nil.mpr]
        · simp
        · intro x hx
          rw [mem_replicate] at hx
          exact not_not.mpr hx.2⟩,
      ⟨(σ.val.takeWhile (· != a)).length, by
        have hσ := (mem_stirlingPerms.mp σ.property).1
        have hsub : (σ.val.takeWhile (· != a)).Sublist (σ.val.filter (· != a)) := by
          have htw := List.takeWhile_append_dropWhile (p := (· != a)) (l := σ.val)
          conv_rhs => rw [← htw, List.filter_append]
          have htw_filt : (σ.val.takeWhile (· != a)).filter (· != a) =
            σ.val.takeWhile (· != a) := by
            induction σ.val with
            | nil => rfl
            | cons b bs ih =>
              simp only [List.takeWhile_cons]
              split_ifs with hb
              · simp only [List.filter_cons_of_pos (p := (· != a)) hb, ih]
              · rfl
          rw [htw_filt]
          exact List.sublist_append_left _ _
        have hfilt_len : (σ.val.filter (· != a)).length = M.card := by
          have hcoe : ((σ.val.filter (· != a) : List α) : Multiset α) = M := by
            have hc : ((σ.val.filter (· != a) : List α) : Multiset α) =
                (σ.val : Multiset α).filter (fun x ↦ x ≠ a) := by
              rw [show (fun x : α ↦ x != a) = (fun x ↦ decide (x ≠ a)) from by
                funext x; by_cases hx : x = a <;> simp [hx]]
              rw [filter_coe]
            rw [hc, hσ, filter_add, filter_eq_self.mpr (fun x hx ↦ ne_of_lt (ha x hx)),
              filter_eq_nil.mpr (fun x hx ↦ not_not.mpr (mem_replicate.mp hx).2), add_zero]
          rw [← coe_card, hcoe]
        exact Nat.lt_succ_of_le (hfilt_len ▸ hsub.length_le)⟩⟩
  left_inv := by
    rintro ⟨⟨π, hπ⟩, j⟩
    have hπM := (mem_stirlingPerms.mp hπ).1
    have hlen : π.length = M.card := by rw [← coe_card, hπM]
    have hj : j.val ≤ π.length := by omega
    have hne : ∀ x ∈ π, (x != a) = true := fun x hx ↦
      bne_iff_ne.mpr (ne_of_lt (ha x (hπM ▸ mem_coe.mpr hx)))
    have hfilt : (π.take j.val ++ List.replicate k a ++ π.drop j.val).filter (· != a) = π := by
      rw [List.filter_append, List.filter_append,
        List.filter_eq_self.mpr (fun x hx ↦ hne x (List.mem_of_mem_take hx)),
        List.filter_eq_self.mpr (fun x hx ↦ hne x (List.mem_of_mem_drop hx)),
        List.filter_replicate]
      simp [List.take_append_drop]
    have htw :
        ((π.take j.val ++ List.replicate k a ++ π.drop j.val).takeWhile (· != a)).length =
          j.val := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [List.append_assoc, List.replicate_succ, List.cons_append,
        List.takeWhile_append_of_pos (fun x hx ↦ hne x (List.mem_of_mem_take hx)),
        List.takeWhile_cons_of_neg (by simp), List.append_nil, List.length_take,
        Nat.min_eq_left hj]
    ext1
    · exact Subtype.ext hfilt
    · exact Fin.ext htw
  right_inv := by
    rintro ⟨σ, hσ⟩
    obtain ⟨hσM, hSσ⟩ := mem_stirlingPerms.mp hσ
    have hle : ∀ x ∈ σ, x ≤ a := by
      intro x hx
      have hxM : x ∈ M + Multiset.replicate k a := hσM ▸ mem_coe.mpr hx
      rcases mem_add.mp hxM with hx1 | hx2
      · exact le_of_lt (ha x hx1)
      · exact le_of_eq (mem_replicate.mp hx2).2
    have hcnt : σ.count a = k := by
      rw [← coe_count, hσM, count_add, count_replicate_self,
        count_eq_zero.mpr (fun haM ↦ lt_irrefl a (ha a haM)), zero_add]
    exact Subtype.ext ((stirlingWord_decomp_max hSσ hle).trans (by rw [hcnt])).symm

@[simp, grind =]
theorem stirlingInsertMaxEquiv_apply_coe {M : Multiset α} {a : α} {k : ℕ}
    (ha : ∀ x ∈ M, x < a) (hk : 1 ≤ k)
    (p : {π // π ∈ M.stirlingPerms} × Fin (M.card + 1)) :
    (stirlingInsertMaxEquiv ha hk p : List α) =
      p.1.val.take p.2.val ++ List.replicate k a ++ p.1.val.drop p.2.val := by
  rfl

@[simp, grind =]
theorem stirlingInsertMaxEquiv_symm_apply_fst_coe {M : Multiset α} {a : α} {k : ℕ}
    (ha : ∀ x ∈ M, x < a) (hk : 1 ≤ k)
    (σ : {σ // σ ∈ (M + Multiset.replicate k a).stirlingPerms}) :
    (((stirlingInsertMaxEquiv ha hk).symm σ).1 : List α) = σ.val.filter (· != a) := by
  rfl

@[simp, grind =]
theorem stirlingInsertMaxEquiv_symm_apply_snd_val {M : Multiset α} {a : α} {k : ℕ}
    (ha : ∀ x ∈ M, x < a) (hk : 1 ≤ k)
    (σ : {σ // σ ∈ (M + Multiset.replicate k a).stirlingPerms}) :
    ((stirlingInsertMaxEquiv ha hk).symm σ).2.val = (σ.val.takeWhile (· != a)).length := by
  rfl

private lemma strictDescentCount_insert_replicate_interior {π : List α} {a : α}
    (ha : ∀ x ∈ π, x < a) {k : ℕ} (hk : 1 ≤ k) (i : Fin (π.length - 1)) :
    (π.take (i.val + 1) ++ List.replicate k a ++ π.drop (i.val + 1)).strictDescentCount =
      if π[i.val + 1] < π[i.val] then π.strictDescentCount else π.strictDescentCount + 1 := by
  have hi_lt : i.val + 1 < π.length := by omega
  set u := π.take (i.val + 1)
  set v := π.drop (i.val + 1)
  have hu : u ≠ [] := by
    have hlen_u : u.length = i.val + 1 := by simp [u, Nat.min_eq_left (le_of_lt hi_lt)]
    intro h
    rw [h] at hlen_u
    simp at hlen_u
  have hv : v ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [v] at this
    omega
  have hrep : List.replicate k a ≠ [] := ne_of_apply_ne List.length (by simp; omega)
  have hu_last : u.getLast hu = π[i.val] := by
    rw [List.getLast_eq_getElem]
    simp [u, show min (i.val + 1) π.length = i.val + 1 by omega]
  have hv_head : v.head hv = π[i.val + 1] := by
    rw [List.head_eq_getElem_zero]
    simp [v]
  have hπ_split : π.strictDescentCount =
      u.strictDescentCount + v.strictDescentCount +
        if π[i.val + 1] < π[i.val] then 1 else 0 := by
    conv_lhs => rw [← List.take_append_drop (i.val + 1) π]
    rw [List.strictDescentCount_append hu hv, hu_last, hv_head]
  have hurep_ne : u ++ List.replicate k a ≠ [] := List.append_ne_nil_of_left_ne_nil hu _
  have hurep_last : (u ++ List.replicate k a).getLast hurep_ne = a := by
    rw [List.getLast_append_of_ne_nil hurep_ne hrep, List.getLast_replicate]
  have hurep_des : (u ++ List.replicate k a).strictDescentCount = u.strictDescentCount := by
    have hnlt : ¬ a < π[i.val] := not_lt_of_gt (ha _ (List.getElem_mem _))
    rw [List.strictDescentCount_append hu hrep, List.strictDescentCount_replicate,
      List.head_replicate, hu_last]
    simp [hnlt]
  have hlt_a : π[i.val + 1] < a := ha _ (List.getElem_mem _)
  rw [List.strictDescentCount_append hurep_ne hv, hurep_des, hurep_last, hv_head]
  simp only [hlt_a, ↓reduceIte]
  split_ifs with hlt <;> simp only [hlt, ↓reduceIte] at hπ_split <;> omega

/-- **Exact descent-slot partition**: for a nonempty word `π` of length `M.card`, an element `a`
strictly greater than every entry of `π`, and `k ≥ 1`, summing `X ^ stirlingDes` over the
`M.card + 1` insertion positions of `List.replicate k a` yields `π.stirlingDes` copies of
`X ^ π.stirlingDes` and `M.card + 1 - π.stirlingDes` copies of `X ^ (π.stirlingDes + 1)`. -/
theorem sum_X_pow_stirlingDes_insert_replicate (R : Type*) [Semiring R] {M : Multiset α}
    (hM : M ≠ 0) {π : List α} (hπM : (π : Multiset α) = M) {a : α} (ha : ∀ x ∈ M, x < a)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑ j : Fin (M.card + 1),
        (Polynomial.X : R[X]) ^
          (π.take j.val ++ List.replicate k a ++ π.drop j.val).stirlingDes) =
      Polynomial.C (π.stirlingDes : R) * Polynomial.X ^ π.stirlingDes +
        Polynomial.C ((M.card + 1 - π.stirlingDes : ℕ) : R) *
          Polynomial.X ^ (π.stirlingDes + 1) := by
  have hlen : π.length = M.card := by rw [← coe_card, hπM]
  have hpos : 1 ≤ M.card := Nat.one_le_iff_ne_zero.mpr (mt card_eq_zero.mp hM)
  have hπ_ne : π ≠ [] := List.ne_nil_of_length_pos (by omega)
  have haπ : ∀ x ∈ π, x < a := fun x hx ↦ ha x (hπM ▸ mem_coe.mpr hx)
  have hrep : List.replicate k a ≠ [] := ne_of_apply_ne List.length (by simp; omega)
  obtain ⟨m, hm⟩ : ∃ m, M.card = m + 1 := ⟨M.card - 1, by omega⟩
  have hm_len : m = π.length - 1 := by omega
  subst hm_len
  rw [hm, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hj0 :
      (π.take (Fin.castSucc (0 : Fin (π.length - 1 + 1))).val ++ List.replicate k a ++
        π.drop (Fin.castSucc (0 : Fin (π.length - 1 + 1))).val).stirlingDes =
          π.stirlingDes + 1 := by
    have hlt0 : π.head hπ_ne < a := haπ _ (List.head_mem hπ_ne)
    simp only [Fin.val_castSucc, Fin.val_zero, List.take_zero, List.nil_append, List.drop_zero,
      List.stirlingDes_def]
    rw [List.strictDescentCount_append hrep hπ_ne, List.strictDescentCount_replicate, zero_add,
      List.getLast_replicate]
    simp only [hlt0, ↓reduceIte]
  have hjlast :
      (π.take (Fin.last (π.length - 1 + 1)).val ++ List.replicate k a ++
        π.drop (Fin.last (π.length - 1 + 1)).val).stirlingDes = π.stirlingDes := by
    have hval : (Fin.last (π.length - 1 + 1)).val = π.length := by simp; omega
    have hnlt : ¬ a < π.getLast hπ_ne := not_lt_of_gt (haπ _ (List.getLast_mem hπ_ne))
    rw [hval, List.take_length, List.drop_length, List.append_nil, List.stirlingDes_def,
      List.stirlingDes_def, List.strictDescentCount_append hπ_ne hrep,
      List.strictDescentCount_replicate, List.head_replicate]
    simp [hnlt]
  rw [hj0, hjlast]
  have hint :
      (∑ i : Fin (π.length - 1),
        (Polynomial.X : R[X]) ^
          (π.take (Fin.castSucc i.succ).val ++ List.replicate k a ++
            π.drop (Fin.castSucc i.succ).val).stirlingDes) =
      ∑ i : Fin (π.length - 1),
        if π[i.val + 1] < π[i.val] then (Polynomial.X : R[X]) ^ π.stirlingDes
        else (Polynomial.X : R[X]) ^ (π.stirlingDes + 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_castSucc, Fin.val_succ, List.stirlingDes_def]
    rw [strictDescentCount_insert_replicate_interior haπ hk i]
    split_ifs <;> rfl
  rw [hint, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  set S := Finset.univ.filter fun i : Fin (π.length - 1) ↦ π[i.val + 1] < π[i.val]
  have hS_card : S.card = π.strictDescentCount := (List.strictDescentCount_eq_card_filter π).symm
  have hSc_card :
      (Finset.univ.filter fun i : Fin (π.length - 1) ↦ ¬ π[i.val + 1] < π[i.val]).card =
        (π.length - 1) - π.strictDescentCount := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (π.length - 1))))
      (p := fun i : Fin (π.length - 1) ↦ π[i.val + 1] < π[i.val])
    rw [Finset.card_univ, Fintype.card_fin] at htot
    change S.card + _ = _ at htot
    rw [hS_card] at htot
    omega
  rw [hS_card, hSc_card, nsmul_eq_mul, nsmul_eq_mul]
  have hle : π.strictDescentCount ≤ π.length - 1 := List.strictDescentCount_le_pred_length π
  have hsub : 1 + ((π.length - 1) - π.strictDescentCount) =
      (π.length - 1 + 1) + 1 - π.stirlingDes := by
    rw [List.stirlingDes_def]
    omega
  have hd : (π.stirlingDes : R[X]) = (π.strictDescentCount : R[X]) + 1 := by
    rw [List.stirlingDes_def, Nat.cast_add, Nat.cast_one]
  have hc : (((π.length - 1 + 1 + 1 - π.stirlingDes : ℕ) : R[X])) =
      1 + (((π.length - 1) - π.strictDescentCount : ℕ) : R[X]) := by
    rw [← hsub, Nat.cast_add, Nat.cast_one]
  simp only [Polynomial.C_eq_natCast]
  rw [hd, hc]
  simp only [add_mul, one_mul]
  ac_rfl

/-- **Brenti's differential recurrence** (Brenti 1989): over any commutative ring `R`, adjoining
`k ≥ 1` copies of an element `a` strictly greater than all elements of a nonempty multiset `M`
transforms `Multiset.stirlingPoly` via
`Q_{M + k · {a}}(X) = X ((1 - X) Q_M'(X) + (|M| + 1) Q_M(X))`. -/
theorem stirlingPoly_add_replicate_of_lt {R : Type*} [CommRing R] {M : Multiset α}
    (hM : M ≠ 0) {a : α} (ha : ∀ x ∈ M, x < a) {k : ℕ} (hk : 1 ≤ k) :
    (M + Multiset.replicate k a).stirlingPoly R =
      Polynomial.X * ((1 - Polynomial.X) * (M.stirlingPoly R).derivative +
        Polynomial.C ((M.card : R) + 1) * M.stirlingPoly R) := by
  rw [stirlingPoly_def, stirlingPoly_def]
  have hsum :
      (∑ σ ∈ (M + Multiset.replicate k a).stirlingPerms,
          (Polynomial.X : R[X]) ^ σ.stirlingDes) =
        ∑ π ∈ M.stirlingPerms, ∑ j : Fin (M.card + 1),
          (Polynomial.X : R[X]) ^
            (π.take j.val ++ List.replicate k a ++ π.drop j.val).stirlingDes := by
    rw [← Finset.sum_coe_sort ((M + Multiset.replicate k a).stirlingPerms),
      ← Equiv.sum_comp (stirlingInsertMaxEquiv ha hk), Fintype.sum_prod_type]
    simp only [stirlingInsertMaxEquiv_apply_coe]
    exact Finset.sum_coe_sort M.stirlingPerms fun π ↦
      ∑ j : Fin (M.card + 1),
        (Polynomial.X : R[X]) ^
          (π.take j.val ++ List.replicate k a ++ π.drop j.val).stirlingDes
  rw [hsum, Polynomial.derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun π hπ ↦ ?_
  have hπM : (π : Multiset α) = M := (mem_stirlingPerms.mp hπ).1
  rw [sum_X_pow_stirlingDes_insert_replicate R hM hπM ha hk, Polynomial.derivative_X_pow]
  have hd_pos : 1 ≤ π.stirlingDes := π.stirlingDes_pos
  have hd_le : π.stirlingDes ≤ M.card := by
    rw [List.stirlingDes_def]
    have h1 := List.strictDescentCount_le_pred_length π
    have h2 : π.length = M.card := by rw [← coe_card, hπM]
    have h3 : 1 ≤ M.card := Nat.one_le_iff_ne_zero.mpr (mt card_eq_zero.mp hM)
    omega
  have hpow : (Polynomial.X : R[X]) * Polynomial.X ^ (π.stirlingDes - 1) =
      Polynomial.X ^ π.stirlingDes := by
    rw [← pow_succ', Nat.sub_add_cancel hd_pos]
  have hcast : (((M.card + 1 - π.stirlingDes : ℕ) : R)) =
      (M.card : R) + 1 - (π.stirlingDes : R) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [hcast]
  simp only [Polynomial.C_sub, Polynomial.C_add, Polynomial.C_1, Polynomial.C_eq_natCast]
  have hrhs_rw :
      Polynomial.X * ((1 - Polynomial.X) * ((π.stirlingDes : R[X]) *
        Polynomial.X ^ (π.stirlingDes - 1)) +
        ((M.card : R[X]) + 1) * Polynomial.X ^ π.stirlingDes) =
      (π.stirlingDes : R[X]) * (Polynomial.X * Polynomial.X ^ (π.stirlingDes - 1)) -
        (π.stirlingDes : R[X]) * Polynomial.X *
          (Polynomial.X * Polynomial.X ^ (π.stirlingDes - 1)) +
        ((M.card : R[X]) + 1) * (Polynomial.X * Polynomial.X ^ π.stirlingDes) := by
    ring
  rw [hrhs_rw, hpow, pow_succ]
  ring

/-- Sharpness witness for `hk : 1 ≤ k` in `Multiset.stirlingPoly_add_replicate_of_lt`: at `k = 0`,
`M = {1}`, and `a = 2`, the differential operator produces `X + X ^ 2 ≠ X`. -/
theorem stirlingPoly_add_replicate_zero_ne :
    (({1} : Multiset ℕ) + Multiset.replicate 0 2).stirlingPoly ℤ ≠
      Polynomial.X * ((1 - Polynomial.X) * (({1} : Multiset ℕ).stirlingPoly ℤ).derivative +
        Polynomial.C ((({1} : Multiset ℕ).card : ℤ) + 1) *
          ({1} : Multiset ℕ).stirlingPoly ℤ) := by
  have h1 : ({1} : Multiset ℕ).stirlingPoly ℤ = Polynomial.X := stirlingPoly_replicate ℤ 1 1
  simp only [Multiset.replicate_zero, add_zero, h1, card_singleton, Nat.cast_one,
    Polynomial.derivative_X, mul_one]
  intro heq
  have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff 2) heq
  have hrhs : (Polynomial.X * (1 - Polynomial.X +
      Polynomial.C (1 + 1 : ℤ) * Polynomial.X) : ℤ[X]) = Polynomial.X + Polynomial.X ^ 2 := by
    rw [show (1 + 1 : ℤ) = 2 from rfl, Polynomial.C_ofNat]
    ring
  rw [hrhs] at hcoeff
  simp [Polynomial.coeff_X, Polynomial.coeff_X_pow] at hcoeff

end BrentiRecurrence

/-! ### Specialization to Hirzebruch–Eulerian polynomials and concrete witnesses -/

/-- On the duplicate-free set `{1, ..., n}` (`1 ≤ n`), `Multiset.stirlingPoly R` equals
`X * Polynomial.hirzebruchEulerianPoly R n`. -/
theorem stirlingPoly_Icc_eq_X_mul_hirzebruchEulerianPoly {R : Type*} [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) :
    (Finset.Icc 1 n).val.stirlingPoly R =
      Polynomial.X * Polynomial.hirzebruchEulerianPoly R n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero =>
    have hIcc : (Finset.Icc 1 1).val = Multiset.replicate 1 1 := by
      rw [Finset.Icc_self, Finset.singleton_val, replicate_one]
    rw [hIcc, stirlingPoly_replicate, Polynomial.hirzebruchEulerianPoly_one, mul_one]
  | succ m ih =>
    set d := m + 1
    have hd : 1 ≤ d := Nat.succ_pos m
    have hsplit : (Finset.Icc 1 (d + 1)).val =
        (Finset.Icc 1 d).val + Multiset.replicate 1 (d + 1) := by
      have hins : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : d + 1 ∉ Finset.Icc 1 d := by simp
      rw [hins, Finset.insert_val_of_notMem hnotmem, replicate_one, ← singleton_add, add_comm]
    have hne : (Finset.Icc 1 d).val ≠ 0 := by
      intro h0
      have hmem : 1 ∈ (Finset.Icc 1 d).val :=
        Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)
      rw [h0] at hmem
      exact notMem_zero 1 hmem
    have hlt : ∀ x ∈ (Finset.Icc 1 d).val, x < d + 1 := by
      intro x hx
      have hx' := Finset.mem_Icc.mp (Finset.mem_val.mp hx)
      omega
    have hcard : (Finset.Icc 1 d).val.card = d := by
      change (Finset.Icc 1 d).card = d
      rw [Nat.card_Icc]
      omega
    rw [hsplit, stirlingPoly_add_replicate_of_lt hne hlt le_rfl, ih, hcard,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.hirzebruchEulerianPoly_succ R hd]
    simp only [Polynomial.C_add, Polynomial.C_1]
    ring

/-- Concrete computation (Gessel–Stanley): the Stirling polynomial of `{1, 1, 2, 2}` is
`X + 2 * X ^ 2`, encoding the `3 = (2 · 2 - 1)!!` Stirling permutations `[1, 1, 2, 2]`,
`[1, 2, 2, 1]`, and `[2, 2, 1, 1]`. -/
theorem stirlingPoly_pair_one_two :
    ({1, 1, 2, 2} : Multiset ℕ).stirlingPoly ℕ = Polynomial.X + 2 * Polynomial.X ^ 2 := by
  apply Polynomial.map_injective Int.ofNatHom Nat.cast_injective
  rw [map_stirlingPoly]
  have hdecomp : ({1, 1, 2, 2} : Multiset ℕ) =
      Multiset.replicate 2 1 + Multiset.replicate 2 2 := by
    decide
  have hne : (Multiset.replicate 2 1 : Multiset ℕ) ≠ 0 := by decide
  have hlt : ∀ x ∈ (Multiset.replicate 2 1 : Multiset ℕ), x < 2 := by simp
  rw [hdecomp, stirlingPoly_add_replicate_of_lt hne hlt (by omega : 1 ≤ 2),
    stirlingPoly_replicate, card_replicate, Polynomial.derivative_X]
  have hc3 : Polynomial.C (((2 : ℕ) : ℤ) + 1) = (3 : ℤ[X]) := by
    rw [show ((2 : ℕ) : ℤ) + 1 = 3 from rfl, Polynomial.C_ofNat]
  rw [hc3]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat]
  ring

end Multiset

namespace List

/-- Concrete witness: `[1, 2, 2, 1]` is a Stirling word over `ℕ`. -/
theorem isStirlingWord_one_two_two_one : ([1, 2, 2, 1] : List ℕ).IsStirlingWord := by
  decide

/-- Concrete witness: `[2, 1, 2]` fails the betweenness condition and is not a Stirling word. -/
theorem not_isStirlingWord_two_one_two : ¬ ([2, 1, 2] : List ℕ).IsStirlingWord := by
  decide

end List
