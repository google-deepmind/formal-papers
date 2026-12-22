module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The First Erdős–Szekeres Monotone Subsequence Theorem

This module formalizes the first Erdős–Szekeres theorem on monotone and antitone subsequences in
linear orders together with its extremal block-reversal sharpness construction:
1. **Decidability-free `Set` and `Finset` helpers**: strict antitonicity on strict right-records
   and one-point monotone, antitone, strictly monotone, and strictly antitone extensions at a
   strict upper bound, plus `@[simp, grind =]` equivalences transporting setwise monotonicity along
   `Finset.orderEmbOfFin`.
2. **Finite-subset and finite-order formulations**: any finite subset `s` of a linear order `β` of
   cardinality at least `(a - 1) * (b - 1) + 1` (with saturating subtraction on `ℕ`) mapped into a
   linear order `α` contains either a subset of cardinality `a` on which `f` is monotone or a
   subset of cardinality `b` on which `f` is strictly antitone (and dually, a strictly monotone
   subset of size `a` or an antitone subset of size `b`), yielding order-embedding theorems on any
   `[Finite β]` linear order via `Nat.card β`.
3. **Sequence and square-threshold specializations**: specializations to `f : Fin N → α` in
   saturating-subtraction `(a - 1) * (b - 1) + 1 ≤ N`, exact-length, subtraction-free
   `a * b + 1 ≤ N`, and symmetric `(n - 1) ^ 2 + 1` and `n ^ 2 + 1` forms.
4. **Extremal sharpness**: via `finProdLexOrderIso : Fin a ×ₗ Fin b ≃o Fin (a * b)`, the injective
   block-reversal sequence `erdosSzekeresExtremalSeq a b : Fin (a * b) → Fin a ×ₗ (Fin b)ᵒᵈ` admits
   neither a monotone `(a + 1)`-subsequence nor an antitone `(b + 1)`-subsequence.

## Main declarations

- `Set.strictAntiOn_sep_forall_gt`, `Set.monotoneOn_insert_of_forall_lt_le`,
  `Set.antitoneOn_insert_of_forall_lt_ge`, `Set.strictMonoOn_insert_of_forall_lt_lt`,
  `Set.strictAntiOn_insert_of_forall_lt_gt`, `Finset.strictAntiOn_filter_forall_gt`,
  `Finset.monotoneOn_insert_of_forall_lt_le`,
  `Finset.exists_insert_subset_monotoneOn_of_subset_filter`: right-record and one-point extension
  lemmas.
- `Finset.monotone_comp_orderEmbOfFin_iff`, `Finset.antitone_comp_orderEmbOfFin_iff`,
  `Finset.strictMono_comp_orderEmbOfFin_iff`, `Finset.strictAnti_comp_orderEmbOfFin_iff`:
  `@[simp, grind =]` equivalences along canonical finite order embeddings.
- `Finset.exists_subset_card_eq_monotoneOn_or_strictAntiOn`,
  `Finset.exists_subset_card_eq_strictMonoOn_or_antitoneOn`,
  `exists_monotone_or_strictAnti_of_le_card`, `exists_strictMono_or_antitone_of_le_card`,
  `exists_monotone_or_antitone_of_le_card`,
  `exists_strictMono_or_strictAnti_of_injective_of_le_card`: `Finset` and `[Finite β]`
  Erdős–Szekeres theorems.
- `exists_monotone_or_strictAnti_of_le`, `exists_strictMono_or_antitone_of_le`,
  `exists_monotone_or_antitone_of_le`, `exists_strictMono_or_strictAnti_of_injective_of_le`,
  `exists_monotone_or_antitone`, `exists_strictMono_or_strictAnti_of_injective`,
  `exists_monotone_or_antitone_succ_of_le`,
  `exists_strictMono_or_strictAnti_succ_of_injective_of_le`,
  `exists_monotone_or_antitone_of_sq_le`,
  `exists_strictMono_or_strictAnti_of_sq_le_of_injective`,
  `exists_monotone_or_antitone_sq`, `exists_strictMono_or_strictAnti_sq_of_injective`,
  `exists_monotone_or_antitone_succ_of_sq_le`,
  `exists_strictMono_or_strictAnti_succ_of_sq_le_of_injective`: sequence and square-threshold
  specializations.
- `strictMono_finProdFinEquiv_ofLex`, `finProdLexOrderIso`, `finProdLexOrderIso_def`,
  `finProdLexOrderIso_apply`, `finProdLexOrderIso_symm_apply`, `erdosSzekeresExtremalSeq`,
  `erdosSzekeresExtremalSeq_def`, `erdosSzekeresExtremalSeq_finProdFinEquiv`,
  `injective_erdosSzekeresExtremalSeq`, `not_exists_monotone_erdosSzekeresExtremalSeq`,
  `not_exists_antitone_erdosSzekeresExtremalSeq`,
  `exists_injective_not_monotone_and_not_antitone_sub`,
  `exists_nontrivial_erdosSzekeresExtremalSeq`: lexicographic product isomorphism, extremal
  block-reversal sequence API, and sharpness theorems.

## References

* J. Robert Johnson, Belinda Wickes, *Shattering $k$-sets with Permutations*, arXiv:2112.01946
  (2021) (source licensed under CC BY 4.0).
-/

public section

section RightRecordInsertion

variable {β α : Type*}

/-- Given any subset `s` of a preorder `β` and a map `f : β → α` into a preorder `α`, `f` is
strictly antitone on the subset of strict right-records
`{x : β | x ∈ s ∧ ∀ y ∈ s, x < y → f y < f x}`. -/
lemma Set.strictAntiOn_sep_forall_gt [Preorder β] [Preorder α] (s : Set β) (f : β → α) :
    StrictAntiOn f {x : β | x ∈ s ∧ ∀ y ∈ s, x < y → f y < f x} :=
  fun x hx y hy hxy ↦ show f y < f x from hx.2 y hy.1 hxy

/-- If `f : β → α` is monotone on `t ⊆ β` in preorders `β, α` and `y ∈ β` satisfies `x < y` and
`f x ≤ f y` for all `x ∈ t`, then `f` is monotone on `insert y t`. -/
lemma Set.monotoneOn_insert_of_forall_lt_le [Preorder β] [Preorder α] {t : Set β} {f : β → α}
    {y : β} (ht : MonotoneOn f t) (hy : ∀ x ∈ t, x < y ∧ f x ≤ f y) :
    MonotoneOn f (insert y t) := by
  rintro u (rfl | hu) v (rfl | hv) huv
  · exact le_rfl
  · exact absurd (hy v hv).1 (not_lt_of_ge huv)
  · exact (hy u hu).2
  · exact ht hu hv huv

/-- If `f : β → α` is antitone on `t ⊆ β` in preorders `β, α` and `y ∈ β` satisfies `x < y` and
`f y ≤ f x` for all `x ∈ t`, then `f` is antitone on `insert y t`. -/
lemma Set.antitoneOn_insert_of_forall_lt_ge [Preorder β] [Preorder α] {t : Set β} {f : β → α}
    {y : β} (ht : AntitoneOn f t) (hy : ∀ x ∈ t, x < y ∧ f y ≤ f x) :
    AntitoneOn f (insert y t) :=
  Set.monotoneOn_insert_of_forall_lt_le (α := αᵒᵈ) ht hy

/-- If `f : β → α` is strictly monotone on `t ⊆ β` in preorders `β, α` and `y ∈ β` satisfies
`x < y` and `f x < f y` for all `x ∈ t`, then `f` is strictly monotone on `insert y t`. -/
lemma Set.strictMonoOn_insert_of_forall_lt_lt [Preorder β] [Preorder α] {t : Set β} {f : β → α}
    {y : β} (ht : StrictMonoOn f t) (hy : ∀ x ∈ t, x < y ∧ f x < f y) :
    StrictMonoOn f (insert y t) := by
  rintro u (rfl | hu) v (rfl | hv) huv
  · exact huv.false.elim
  · exact absurd (hy v hv).1 (lt_asymm huv)
  · exact (hy u hu).2
  · exact ht hu hv huv

/-- If `f : β → α` is strictly antitone on `t ⊆ β` in preorders `β, α` and `y ∈ β` satisfies
`x < y` and `f y < f x` for all `x ∈ t`, then `f` is strictly antitone on `insert y t`. -/
lemma Set.strictAntiOn_insert_of_forall_lt_gt [Preorder β] [Preorder α] {t : Set β} {f : β → α}
    {y : β} (ht : StrictAntiOn f t) (hy : ∀ x ∈ t, x < y ∧ f y < f x) :
    StrictAntiOn f (insert y t) :=
  Set.strictMonoOn_insert_of_forall_lt_lt (α := αᵒᵈ) ht hy

/-- Given a finite subset `s` of a preorder `β` and a map `f : β → α` into a preorder `α`, `f` is
strictly antitone on the filtered subset of strict right-records in `s`. -/
lemma Finset.strictAntiOn_filter_forall_gt [Preorder β] [Preorder α]
    (s : Finset β) (f : β → α) [DecidablePred fun x ↦ ∀ y ∈ s, x < y → f y < f x] :
    StrictAntiOn f (s.filter fun x ↦ ∀ y ∈ s, x < y → f y < f x) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
  exact hx.2 y hy.1 hxy

/-- If `f : β → α` is monotone on a finite set `t` in a preorder `β` and `y` lies strictly above
every element of `t` with `f x ≤ f y` for all `x ∈ t`, then `f` is monotone on `insert y t`. -/
lemma Finset.monotoneOn_insert_of_forall_lt_le [Preorder β] [DecidableEq β] [Preorder α]
    {t : Finset β} {f : β → α} {y : β} (ht : MonotoneOn f t)
    (hy : ∀ x ∈ t, x < y ∧ f x ≤ f y) :
    MonotoneOn f ((insert y t : Finset β) : Set β) := by
  simpa only [Finset.coe_insert] using Set.monotoneOn_insert_of_forall_lt_le ht hy

/-- In linear orders `β, α`, if `f : β → α` is monotone on a finite set `t` of nonzero cardinality
`a` contained in `s.filter (fun x ↦ ¬ ∀ y ∈ s, x < y → f y < f x)`, then `t` extends by one
element of `s` to a subset `t' ⊆ s` of cardinality `a + 1` on which `f` is monotone. -/
lemma Finset.exists_insert_subset_monotoneOn_of_subset_filter [LinearOrder β] [LinearOrder α]
    {s t : Finset β} {f : β → α} {a : ℕ} (ha : a ≠ 0) (ht_card : t.card = a)
    (ht_mono : MonotoneOn f t)
    (ht_sub : t ⊆ s.filter fun x ↦ ¬ ∀ y ∈ s, x < y → f y < f x) :
    ∃ t' ⊆ s, t'.card = a + 1 ∧ MonotoneOn f t' := by
  have ht_ne : t.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero (ht_card ▸ ha))
  have hmax_mem := (Finset.mem_filter.mp (ht_sub (Finset.max'_mem t ht_ne))).2
  push Not at hmax_mem
  obtain ⟨y, hys, hxy, hfxy⟩ := hmax_mem
  have hy_all : ∀ x ∈ t, x < y ∧ f x ≤ f y := fun x hxt ↦
    ⟨lt_of_le_of_lt (Finset.le_max' t x hxt) hxy,
      (ht_mono hxt (Finset.max'_mem t ht_ne) (Finset.le_max' t x hxt)).trans hfxy⟩
  have hy_not_mem : y ∉ t := fun hyt ↦ (hy_all y hyt).1.false
  refine ⟨insert y t, Finset.insert_subset_iff.mpr ⟨hys, ht_sub.trans (Finset.filter_subset _ s)⟩,
    ?_, Finset.monotoneOn_insert_of_forall_lt_le ht_mono hy_all⟩
  rw [Finset.card_insert_of_notMem hy_not_mem, ht_card]

end RightRecordInsertion

section OrderEmbOfFinTransport

variable {β α : Type*}

/-- For any finite subset `t` of cardinality `k` in a linear order `β` and any map `f : β → α`
into a preorder `α`, `f ∘ t.orderEmbOfFin ht` is monotone if and only if `f` is monotone on `t`. -/
@[simp, grind =]
lemma Finset.monotone_comp_orderEmbOfFin_iff [LinearOrder β] [Preorder α] {t : Finset β} {k : ℕ}
    (ht : t.card = k) {f : β → α} :
    Monotone (f ∘ t.orderEmbOfFin ht) ↔ MonotoneOn f t := by
  refine ⟨fun hf x hx y hy hxy ↦ ?_, fun hf i j hij ↦
    hf (t.orderEmbOfFin_mem ht i) (t.orderEmbOfFin_mem ht j) ((t.orderEmbOfFin ht).monotone hij)⟩
  obtain ⟨i, rfl⟩ := (Finset.range_orderEmbOfFin t ht).symm.subset hx
  obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin t ht).symm.subset hy
  exact hf ((t.orderEmbOfFin ht).le_iff_le.mp hxy)

/-- For any finite subset `t` of cardinality `k` in a linear order `β` and any map `f : β → α`
into a preorder `α`, `f ∘ t.orderEmbOfFin ht` is antitone if and only if `f` is antitone on `t`. -/
@[simp, grind =]
lemma Finset.antitone_comp_orderEmbOfFin_iff [LinearOrder β] [Preorder α] {t : Finset β} {k : ℕ}
    (ht : t.card = k) {f : β → α} :
    Antitone (f ∘ t.orderEmbOfFin ht) ↔ AntitoneOn f t :=
  Finset.monotone_comp_orderEmbOfFin_iff (α := αᵒᵈ) ht

/-- For any finite subset `t` of cardinality `k` in a linear order `β` and any map `f : β → α`
into a preorder `α`, `f ∘ t.orderEmbOfFin ht` is strictly monotone if and only if `f` is strictly
monotone on `t`. -/
@[simp, grind =]
lemma Finset.strictMono_comp_orderEmbOfFin_iff [LinearOrder β] [Preorder α] {t : Finset β} {k : ℕ}
    (ht : t.card = k) {f : β → α} :
    StrictMono (f ∘ t.orderEmbOfFin ht) ↔ StrictMonoOn f t := by
  refine ⟨fun hf x hx y hy hxy ↦ ?_, fun hf i j hij ↦
    hf (t.orderEmbOfFin_mem ht i) (t.orderEmbOfFin_mem ht j) ((t.orderEmbOfFin ht).strictMono hij)⟩
  obtain ⟨i, rfl⟩ := (Finset.range_orderEmbOfFin t ht).symm.subset hx
  obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin t ht).symm.subset hy
  exact hf ((t.orderEmbOfFin ht).lt_iff_lt.mp hxy)

/-- For any finite subset `t` of cardinality `k` in a linear order `β` and any map `f : β → α`
into a preorder `α`, `f ∘ t.orderEmbOfFin ht` is strictly antitone if and only if `f` is strictly
antitone on `t`. -/
@[simp, grind =]
lemma Finset.strictAnti_comp_orderEmbOfFin_iff [LinearOrder β] [Preorder α] {t : Finset β} {k : ℕ}
    (ht : t.card = k) {f : β → α} :
    StrictAnti (f ∘ t.orderEmbOfFin ht) ↔ StrictAntiOn f t :=
  Finset.strictMono_comp_orderEmbOfFin_iff (α := αᵒᵈ) ht

end OrderEmbOfFinTransport

section ErdosSzekeresFiniteOrders

variable {β α : Type*}

/-- **First Erdős–Szekeres theorem** for `Finset`s: for any `a, b : ℕ`, any finite subset `s` of a
linear order `β` with `(a - 1) * (b - 1) + 1 ≤ s.card` (where subtraction on `ℕ` is saturating, so
the lower bound equals `1` when `a = 0` or `b = 0`), and any map `f : β → α` into a linear order
`α`, `s` contains either a subset of cardinality `a` on which `f` is monotone, or a subset of
cardinality `b` on which `f` is strictly antitone. -/
theorem Finset.exists_subset_card_eq_monotoneOn_or_strictAntiOn [LinearOrder β] [LinearOrder α]
    (a b : ℕ) {s : Finset β} (hs : (a - 1) * (b - 1) + 1 ≤ s.card) (f : β → α) :
    (∃ t ⊆ s, t.card = a ∧ MonotoneOn f t) ∨
      (∃ t ⊆ s, t.card = b ∧ StrictAntiOn f t) := by
  induction a generalizing s with
  | zero =>
    exact Or.inl ⟨∅, Finset.empty_subset s, Finset.card_empty, by simp [MonotoneOn]⟩
  | succ a ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · obtain ⟨x, hxs⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      exact Or.inl ⟨{x}, Finset.singleton_subset_iff.mpr hxs, Finset.card_singleton x, by simp⟩
    rcases eq_or_ne b 0 with rfl | hb
    · exact Or.inr ⟨∅, Finset.empty_subset s, Finset.card_empty, by simp [StrictAntiOn]⟩
    let p : β → Prop := fun x ↦ ∀ y ∈ s, x < y → f y < f x
    by_cases hcard : b ≤ (s.filter p).card
    · obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hcard
      exact Or.inr ⟨t, hts.trans (Finset.filter_subset p s), htc,
        fun x hx y hy hxy ↦ Finset.strictAntiOn_filter_forall_gt s f (hts hx) (hts hy) hxy⟩
    · have hcard_compl : (a - 1) * (b - 1) + 1 ≤ (s.filter fun x ↦ ¬ p x).card := by
        have hsum := Finset.card_filter_add_card_filter_not p (s := s)
        have hmul : (a + 1 - 1) * (b - 1) = (a - 1) * (b - 1) + (b - 1) := by
          simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha)] using
            Nat.add_mul (a - 1) 1 (b - 1)
        omega
      rcases ih hcard_compl with ⟨t, hts, htc, hmono⟩ | ⟨t, hts, htc, hanti⟩
      · exact Or.inl (Finset.exists_insert_subset_monotoneOn_of_subset_filter ha htc hmono hts)
      · exact Or.inr ⟨t, hts.trans (Finset.filter_subset _ s), htc, hanti⟩

/-- Dual **first Erdős–Szekeres theorem** for `Finset`s: for any `a, b : ℕ`, any finite subset `s`
of a linear order `β` with `(a - 1) * (b - 1) + 1 ≤ s.card` (using saturating subtraction on `ℕ`),
and any map `f : β → α` into a linear order `α`, `s` contains either a subset of cardinality `a` on
which `f` is strictly monotone, or a subset of cardinality `b` on which `f` is antitone. -/
theorem Finset.exists_subset_card_eq_strictMonoOn_or_antitoneOn [LinearOrder β] [LinearOrder α]
    (a b : ℕ) {s : Finset β} (hs : (a - 1) * (b - 1) + 1 ≤ s.card) (f : β → α) :
    (∃ t ⊆ s, t.card = a ∧ StrictMonoOn f t) ∨
      (∃ t ⊆ s, t.card = b ∧ AntitoneOn f t) :=
  (Finset.exists_subset_card_eq_monotoneOn_or_strictAntiOn (α := αᵒᵈ) b a
    (by rwa [Nat.mul_comm]) f).symm

/-- **First Erdős–Szekeres theorem** (monotone or strictly antitone order-embedding form on a
finite linear order): for any finite linear order `β`, any linear order `α`, any `a, b : ℕ` with
`(a - 1) * (b - 1) + 1 ≤ Nat.card β` (using saturating subtraction on `ℕ`), and any map
`f : β → α`, there exists either `g : Fin a ↪o β` with `f ∘ g` monotone or `h : Fin b ↪o β` with
`f ∘ h` strictly antitone. -/
theorem exists_monotone_or_strictAnti_of_le_card [LinearOrder β] [Finite β] [LinearOrder α]
    {a b : ℕ} (hβ : (a - 1) * (b - 1) + 1 ≤ Nat.card β) (f : β → α) :
    (∃ g : Fin a ↪o β, Monotone (f ∘ g)) ∨
      (∃ h : Fin b ↪o β, StrictAnti (f ∘ h)) := by
  cases nonempty_fintype β
  have hcard : (a - 1) * (b - 1) + 1 ≤ (Finset.univ : Finset β).card := by
    simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using hβ
  obtain ⟨t, -, htc, hmono⟩ | ⟨t, -, htc, hanti⟩ :=
    Finset.exists_subset_card_eq_monotoneOn_or_strictAntiOn a b hcard f
  · exact Or.inl ⟨t.orderEmbOfFin htc, (Finset.monotone_comp_orderEmbOfFin_iff htc).mpr hmono⟩
  · exact Or.inr ⟨t.orderEmbOfFin htc, (Finset.strictAnti_comp_orderEmbOfFin_iff htc).mpr hanti⟩

/-- **First Erdős–Szekeres theorem** (strictly monotone or antitone order-embedding form on a
finite linear order): for any finite linear order `β`, any linear order `α`, any `a, b : ℕ` with
`(a - 1) * (b - 1) + 1 ≤ Nat.card β` (using saturating subtraction on `ℕ`), and any map
`f : β → α`, there exists either `g : Fin a ↪o β` with `f ∘ g` strictly monotone or
`h : Fin b ↪o β` with `f ∘ h` antitone. -/
theorem exists_strictMono_or_antitone_of_le_card [LinearOrder β] [Finite β] [LinearOrder α]
    {a b : ℕ} (hβ : (a - 1) * (b - 1) + 1 ≤ Nat.card β) (f : β → α) :
    (∃ g : Fin a ↪o β, StrictMono (f ∘ g)) ∨
      (∃ h : Fin b ↪o β, Antitone (f ∘ h)) :=
  (exists_monotone_or_strictAnti_of_le_card (α := αᵒᵈ) (a := b) (b := a)
    (by rwa [Nat.mul_comm]) f).symm

/-- **First Erdős–Szekeres theorem** (monotone or antitone order-embedding form on a finite linear
order): for any finite linear order `β`, any linear order `α`, any `a, b : ℕ` with
`(a - 1) * (b - 1) + 1 ≤ Nat.card β` (using saturating subtraction on `ℕ`), and any map
`f : β → α`, there exists either `g : Fin a ↪o β` with `f ∘ g` monotone or `h : Fin b ↪o β` with
`f ∘ h` antitone. -/
theorem exists_monotone_or_antitone_of_le_card [LinearOrder β] [Finite β] [LinearOrder α]
    {a b : ℕ} (hβ : (a - 1) * (b - 1) + 1 ≤ Nat.card β) (f : β → α) :
    (∃ g : Fin a ↪o β, Monotone (f ∘ g)) ∨
      (∃ h : Fin b ↪o β, Antitone (f ∘ h)) :=
  (exists_monotone_or_strictAnti_of_le_card hβ f).imp_right fun ⟨h, hh⟩ ↦ ⟨h, hh.antitone⟩

/-- **First Erdős–Szekeres theorem** for injective maps on a finite linear order: for any finite
linear order `β`, any linear order `α`, any `a, b : ℕ` with `(a - 1) * (b - 1) + 1 ≤ Nat.card β`
(using saturating subtraction on `ℕ`), and any injective map `f : β → α`, there exists either
`g : Fin a ↪o β` with `f ∘ g` strictly monotone or `h : Fin b ↪o β` with `f ∘ h` strictly
antitone. -/
theorem exists_strictMono_or_strictAnti_of_injective_of_le_card [LinearOrder β] [Finite β]
    [LinearOrder α] {a b : ℕ} (hβ : (a - 1) * (b - 1) + 1 ≤ Nat.card β) {f : β → α}
    (hf : Function.Injective f) :
    (∃ g : Fin a ↪o β, StrictMono (f ∘ g)) ∨
      (∃ h : Fin b ↪o β, StrictAnti (f ∘ h)) :=
  (exists_monotone_or_strictAnti_of_le_card hβ f).imp_left
    fun ⟨g, hg⟩ ↦ ⟨g, hg.strictMono_of_injective (hf.comp g.injective)⟩

end ErdosSzekeresFiniteOrders

section ErdosSzekeresSequences

variable {α : Type*} [LinearOrder α]

/-- **First Erdős–Szekeres theorem** (monotone or strictly antitone sequence form): for any linear
order `α`, any `a, b, N : ℕ` with `(a - 1) * (b - 1) + 1 ≤ N` (using saturating subtraction on
`ℕ`), and any `f : Fin N → α`, there exists either `g : Fin a ↪o Fin N` with `f ∘ g` monotone or
`h : Fin b ↪o Fin N` with `f ∘ h` strictly antitone. -/
theorem exists_monotone_or_strictAnti_of_le {a b N : ℕ}
    (hN : (a - 1) * (b - 1) + 1 ≤ N) (f : Fin N → α) :
    (∃ g : Fin a ↪o Fin N, Monotone (f ∘ g)) ∨
      (∃ h : Fin b ↪o Fin N, StrictAnti (f ∘ h)) :=
  exists_monotone_or_strictAnti_of_le_card (by simpa only [Nat.card_fin] using hN) f

/-- **First Erdős–Szekeres theorem** (strictly monotone or antitone sequence form): for any linear
order `α`, any `a, b, N : ℕ` with `(a - 1) * (b - 1) + 1 ≤ N` (using saturating subtraction on
`ℕ`), and any `f : Fin N → α`, there exists either `g : Fin a ↪o Fin N` with `f ∘ g` strictly
monotone or `h : Fin b ↪o Fin N` with `f ∘ h` antitone. -/
theorem exists_strictMono_or_antitone_of_le {a b N : ℕ}
    (hN : (a - 1) * (b - 1) + 1 ≤ N) (f : Fin N → α) :
    (∃ g : Fin a ↪o Fin N, StrictMono (f ∘ g)) ∨
      (∃ h : Fin b ↪o Fin N, Antitone (f ∘ h)) :=
  exists_strictMono_or_antitone_of_le_card (by simpa only [Nat.card_fin] using hN) f

/-- **First Erdős–Szekeres theorem** (monotone or antitone sequence form): for any linear order
`α`, any `a, b, N : ℕ` with `(a - 1) * (b - 1) + 1 ≤ N` (using saturating subtraction on `ℕ`), and
any `f : Fin N → α`, there exists either `g : Fin a ↪o Fin N` with `f ∘ g` monotone or
`h : Fin b ↪o Fin N` with `f ∘ h` antitone. -/
theorem exists_monotone_or_antitone_of_le {a b N : ℕ}
    (hN : (a - 1) * (b - 1) + 1 ≤ N) (f : Fin N → α) :
    (∃ g : Fin a ↪o Fin N, Monotone (f ∘ g)) ∨
      (∃ h : Fin b ↪o Fin N, Antitone (f ∘ h)) :=
  exists_monotone_or_antitone_of_le_card (by simpa only [Nat.card_fin] using hN) f

/-- **First Erdős–Szekeres theorem** for injective sequences: for any linear order `α`, any
`a, b, N : ℕ` with `(a - 1) * (b - 1) + 1 ≤ N` (using saturating subtraction on `ℕ`), and any
injective `f : Fin N → α`, there exists either `g : Fin a ↪o Fin N` with `f ∘ g` strictly monotone
or `h : Fin b ↪o Fin N` with `f ∘ h` strictly antitone. -/
theorem exists_strictMono_or_strictAnti_of_injective_of_le {a b N : ℕ}
    (hN : (a - 1) * (b - 1) + 1 ≤ N) {f : Fin N → α} (hf : Function.Injective f) :
    (∃ g : Fin a ↪o Fin N, StrictMono (f ∘ g)) ∨
      (∃ h : Fin b ↪o Fin N, StrictAnti (f ∘ h)) :=
  exists_strictMono_or_strictAnti_of_injective_of_le_card
    (by simpa only [Nat.card_fin] using hN) hf

/-- **First Erdős–Szekeres theorem** at exact length `(a - 1) * (b - 1) + 1` (with saturating
subtraction on `ℕ`, giving length `1` when `a = 0` or `b = 0`): any sequence
`f : Fin ((a - 1) * (b - 1) + 1) → α` in a linear order `α` admits either a monotone subsequence of
length `a` or an antitone subsequence of length `b`. -/
theorem exists_monotone_or_antitone (a b : ℕ)
    (f : Fin ((a - 1) * (b - 1) + 1) → α) :
    (∃ g : Fin a ↪o Fin ((a - 1) * (b - 1) + 1), Monotone (f ∘ g)) ∨
      (∃ h : Fin b ↪o Fin ((a - 1) * (b - 1) + 1), Antitone (f ∘ h)) :=
  exists_monotone_or_antitone_of_le le_rfl f

/-- **First Erdős–Szekeres theorem** for injective sequences of exact length
`(a - 1) * (b - 1) + 1` (with saturating subtraction on `ℕ`): any injective sequence
`f : Fin ((a - 1) * (b - 1) + 1) → α` in a linear order `α` admits either a strictly monotone
subsequence of length `a` or a strictly antitone subsequence of length `b`. -/
theorem exists_strictMono_or_strictAnti_of_injective (a b : ℕ)
    {f : Fin ((a - 1) * (b - 1) + 1) → α} (hf : Function.Injective f) :
    (∃ g : Fin a ↪o Fin ((a - 1) * (b - 1) + 1), StrictMono (f ∘ g)) ∨
      (∃ h : Fin b ↪o Fin ((a - 1) * (b - 1) + 1), StrictAnti (f ∘ h)) :=
  exists_strictMono_or_strictAnti_of_injective_of_le le_rfl hf

/-- Subtraction-free **first Erdős–Szekeres theorem**: for any linear order `α`, any `a, b, N : ℕ`
with `a * b + 1 ≤ N`, and any sequence `f : Fin N → α`, there exists either a monotone subsequence
of length `a + 1` or an antitone subsequence of length `b + 1`. -/
theorem exists_monotone_or_antitone_succ_of_le {a b N : ℕ}
    (hN : a * b + 1 ≤ N) (f : Fin N → α) :
    (∃ g : Fin (a + 1) ↪o Fin N, Monotone (f ∘ g)) ∨
      (∃ h : Fin (b + 1) ↪o Fin N, Antitone (f ∘ h)) :=
  exists_monotone_or_antitone_of_le hN f

/-- Subtraction-free **first Erdős–Szekeres theorem** for injective sequences: for any linear order
`α`, any `a, b, N : ℕ` with `a * b + 1 ≤ N`, and any injective sequence `f : Fin N → α`, there
exists either a strictly monotone subsequence of length `a + 1` or a strictly antitone subsequence
of length `b + 1`. -/
theorem exists_strictMono_or_strictAnti_succ_of_injective_of_le {a b N : ℕ}
    (hN : a * b + 1 ≤ N) {f : Fin N → α} (hf : Function.Injective f) :
    (∃ g : Fin (a + 1) ↪o Fin N, StrictMono (f ∘ g)) ∨
      (∃ h : Fin (b + 1) ↪o Fin N, StrictAnti (f ∘ h)) :=
  exists_strictMono_or_strictAnti_of_injective_of_le hN hf

/-- Symmetric **first Erdős–Szekeres theorem** for sequences of length at least `(n - 1) ^ 2 + 1`
(with saturating subtraction on `ℕ`, giving lower bound `1` when `n = 0`): any `f : Fin N → α` in a
linear order `α` with `(n - 1) ^ 2 + 1 ≤ N` contains either a monotone subsequence of length `n` or
an antitone subsequence of length `n`. -/
theorem exists_monotone_or_antitone_of_sq_le {n N : ℕ}
    (hN : (n - 1) ^ 2 + 1 ≤ N) (f : Fin N → α) :
    (∃ g : Fin n ↪o Fin N, Monotone (f ∘ g)) ∨
      (∃ h : Fin n ↪o Fin N, Antitone (f ∘ h)) := by
  rw [sq] at hN
  exact exists_monotone_or_antitone_of_le hN f

/-- Symmetric **first Erdős–Szekeres theorem** for injective sequences of length at least
`(n - 1) ^ 2 + 1` (with saturating subtraction on `ℕ`): any injective `f : Fin N → α` in a linear
order `α` with `(n - 1) ^ 2 + 1 ≤ N` contains either a strictly monotone subsequence of length `n`
or a strictly antitone subsequence of length `n`. -/
theorem exists_strictMono_or_strictAnti_of_sq_le_of_injective {n N : ℕ}
    (hN : (n - 1) ^ 2 + 1 ≤ N) {f : Fin N → α} (hf : Function.Injective f) :
    (∃ g : Fin n ↪o Fin N, StrictMono (f ∘ g)) ∨
      (∃ h : Fin n ↪o Fin N, StrictAnti (f ∘ h)) := by
  rw [sq] at hN
  exact exists_strictMono_or_strictAnti_of_injective_of_le hN hf

/-- Symmetric **first Erdős–Szekeres theorem** at exact length `(n - 1) ^ 2 + 1` (with saturating
subtraction on `ℕ`, giving length `1` when `n = 0`): any `f : Fin ((n - 1) ^ 2 + 1) → α` in a
linear order `α` contains either a monotone subsequence of length `n` or an antitone subsequence of
length `n`. -/
theorem exists_monotone_or_antitone_sq (n : ℕ)
    (f : Fin ((n - 1) ^ 2 + 1) → α) :
    (∃ g : Fin n ↪o Fin ((n - 1) ^ 2 + 1), Monotone (f ∘ g)) ∨
      (∃ h : Fin n ↪o Fin ((n - 1) ^ 2 + 1), Antitone (f ∘ h)) :=
  exists_monotone_or_antitone_of_sq_le le_rfl f

/-- Symmetric **first Erdős–Szekeres theorem** for injective sequences of exact length
`(n - 1) ^ 2 + 1` (with saturating subtraction on `ℕ`): any injective
`f : Fin ((n - 1) ^ 2 + 1) → α` in a linear order `α` contains either a strictly monotone
subsequence of length `n` or a strictly antitone subsequence of length `n`. -/
theorem exists_strictMono_or_strictAnti_sq_of_injective (n : ℕ)
    {f : Fin ((n - 1) ^ 2 + 1) → α} (hf : Function.Injective f) :
    (∃ g : Fin n ↪o Fin ((n - 1) ^ 2 + 1), StrictMono (f ∘ g)) ∨
      (∃ h : Fin n ↪o Fin ((n - 1) ^ 2 + 1), StrictAnti (f ∘ h)) :=
  exists_strictMono_or_strictAnti_of_sq_le_of_injective le_rfl hf

/-- Subtraction-free symmetric **first Erdős–Szekeres theorem**: for any linear order `α`, any
`n, N : ℕ` with `n ^ 2 + 1 ≤ N`, and any `f : Fin N → α`, there exists either a monotone
subsequence of length `n + 1` or an antitone subsequence of length `n + 1`. -/
theorem exists_monotone_or_antitone_succ_of_sq_le {n N : ℕ}
    (hN : n ^ 2 + 1 ≤ N) (f : Fin N → α) :
    (∃ g : Fin (n + 1) ↪o Fin N, Monotone (f ∘ g)) ∨
      (∃ h : Fin (n + 1) ↪o Fin N, Antitone (f ∘ h)) := by
  rw [sq] at hN
  exact exists_monotone_or_antitone_succ_of_le hN f

/-- Subtraction-free symmetric **first Erdős–Szekeres theorem** for injective sequences: for any
linear order `α`, any `n, N : ℕ` with `n ^ 2 + 1 ≤ N`, and any injective `f : Fin N → α`, there
exists either a strictly monotone subsequence of length `n + 1` or a strictly antitone subsequence
of length `n + 1`. -/
theorem exists_strictMono_or_strictAnti_succ_of_sq_le_of_injective {n N : ℕ}
    (hN : n ^ 2 + 1 ≤ N) {f : Fin N → α} (hf : Function.Injective f) :
    (∃ g : Fin (n + 1) ↪o Fin N, StrictMono (f ∘ g)) ∨
      (∃ h : Fin (n + 1) ↪o Fin N, StrictAnti (f ∘ h)) := by
  rw [sq] at hN
  exact exists_strictMono_or_strictAnti_succ_of_injective_of_le hN hf

end ErdosSzekeresSequences

section ExtremalSharpness

/-- Strict monotonicity of `p ↦ finProdFinEquiv (ofLex p)` on the lexicographic product
`Fin a ×ₗ Fin b`. -/
lemma strictMono_finProdFinEquiv_ofLex (a b : ℕ) :
    StrictMono (fun p : Fin a ×ₗ Fin b ↦ finProdFinEquiv (ofLex p)) := by
  intro p q hpq
  rw [Prod.Lex.lt_iff] at hpq
  simp only [Fin.lt_def, finProdFinEquiv_apply_val]
  rcases hpq with h1 | ⟨h1, h2⟩
  · calc
      (ofLex p).2.val + b * (ofLex p).1.val < b + b * (ofLex p).1.val :=
        Nat.add_lt_add_right (ofLex p).2.isLt _
      _ = b * ((ofLex p).1.val + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ b * (ofLex q).1.val := Nat.mul_le_mul_left b h1
      _ ≤ (ofLex q).2.val + b * (ofLex q).1.val := Nat.le_add_left _ _
  · rw [h1]
    exact Nat.add_lt_add_right h2 _

/-- Canonical computable order isomorphism between the lexicographic product `Fin a ×ₗ Fin b` and
`Fin (a * b)`. -/
@[expose]
def finProdLexOrderIso (a b : ℕ) : Fin a ×ₗ Fin b ≃o Fin (a * b) where
  __ := ofLex.trans finProdFinEquiv
  map_rel_iff' := (strictMono_finProdFinEquiv_ofLex a b).le_iff_le

/-- Definitional unfolding lemma for `finProdLexOrderIso`. -/
lemma finProdLexOrderIso_def (a b : ℕ) :
    finProdLexOrderIso a b =
      { toEquiv := ofLex.trans finProdFinEquiv
        map_rel_iff' := (strictMono_finProdFinEquiv_ofLex a b).le_iff_le } := rfl

/-- Evaluation of `finProdLexOrderIso a b` via `finProdFinEquiv`. -/
@[simp, grind =]
lemma finProdLexOrderIso_apply (a b : ℕ) (p : Fin a ×ₗ Fin b) :
    finProdLexOrderIso a b p = finProdFinEquiv (ofLex p) := rfl

/-- Evaluation of `(finProdLexOrderIso a b).symm` via `finProdFinEquiv.symm`. -/
@[simp, grind =]
lemma finProdLexOrderIso_symm_apply (a b : ℕ) (k : Fin (a * b)) :
    (finProdLexOrderIso a b).symm k = toLex (finProdFinEquiv.symm k) := rfl

/-- Extremal Erdős–Szekeres block-reversal sequence of length `a * b` valued in
`Fin a ×ₗ (Fin b)ᵒᵈ`, reversing the second coordinate within each block of size `b`. -/
@[expose]
def erdosSzekeresExtremalSeq (a b : ℕ) (k : Fin (a * b)) : Fin a ×ₗ (Fin b)ᵒᵈ :=
  let p := ofLex ((finProdLexOrderIso a b).symm k)
  toLex (p.1, OrderDual.toDual p.2)

/-- Definitional unfolding of `erdosSzekeresExtremalSeq` in terms of `finProdFinEquiv.symm`. -/
lemma erdosSzekeresExtremalSeq_def (a b : ℕ) (k : Fin (a * b)) :
    erdosSzekeresExtremalSeq a b k =
      toLex ((finProdFinEquiv.symm k).1, OrderDual.toDual (finProdFinEquiv.symm k).2) := rfl

/-- Evaluation of `erdosSzekeresExtremalSeq a b` at `finProdFinEquiv (i, j)`. -/
@[simp, grind =]
lemma erdosSzekeresExtremalSeq_finProdFinEquiv (a b : ℕ) (i : Fin a) (j : Fin b) :
    erdosSzekeresExtremalSeq a b (finProdFinEquiv (i, j)) = toLex (i, OrderDual.toDual j) := by
  simp only [erdosSzekeresExtremalSeq_def, Equiv.symm_apply_apply]

/-- The extremal block-reversal sequence `erdosSzekeresExtremalSeq a b` is injective for all
`a, b : ℕ`. -/
theorem injective_erdosSzekeresExtremalSeq (a b : ℕ) :
    Function.Injective (erdosSzekeresExtremalSeq a b) := by
  intro k₁ k₂ h
  have hp := congrArg ofLex h
  simp only [erdosSzekeresExtremalSeq_def, ofLex_toLex, Prod.ext_iff] at hp
  exact finProdFinEquiv.symm.injective (Prod.ext hp.1 (OrderDual.toDual.injective hp.2))

private lemma not_strictMono_fin_succ {m : ℕ} {φ : Fin (m + 1) → Fin m} (hφ : StrictMono φ) :
    False := by
  have hcard := Fintype.card_le_of_injective φ hφ.injective
  simp only [Fintype.card_fin] at hcard
  omega

private lemma fst_lt_of_lt_of_erdosSzekeresExtremalSeq_le {a b : ℕ} {k₁ k₂ : Fin (a * b)}
    (hlt : k₁ < k₂) (hle : erdosSzekeresExtremalSeq a b k₁ ≤ erdosSzekeresExtremalSeq a b k₂) :
    (finProdFinEquiv.symm k₁).1 < (finProdFinEquiv.symm k₂).1 := by
  have hlex := Prod.Lex.lt_iff.mp ((finProdLexOrderIso a b).symm.strictMono hlt)
  have hseq := Prod.Lex.le_iff.mp hle
  simp only [finProdLexOrderIso_symm_apply, ofLex_toLex] at hlex
  simp only [erdosSzekeresExtremalSeq_def, ofLex_toLex, OrderDual.toDual_le_toDual] at hseq
  rcases hlex with h1 | ⟨h1, h2⟩
  · exact h1
  · rcases hseq with h1' | ⟨-, h2'⟩
    · exact absurd h1 h1'.ne
    · exact absurd h2' h2.not_ge

private lemma snd_lt_of_lt_of_erdosSzekeresExtremalSeq_ge {a b : ℕ} {k₁ k₂ : Fin (a * b)}
    (hlt : k₁ < k₂) (hge : erdosSzekeresExtremalSeq a b k₂ ≤ erdosSzekeresExtremalSeq a b k₁) :
    (finProdFinEquiv.symm k₁).2 < (finProdFinEquiv.symm k₂).2 := by
  have hlex := Prod.Lex.lt_iff.mp ((finProdLexOrderIso a b).symm.strictMono hlt)
  have hseq := Prod.Lex.le_iff.mp hge
  simp only [finProdLexOrderIso_symm_apply, ofLex_toLex] at hlex
  simp only [erdosSzekeresExtremalSeq_def, ofLex_toLex, OrderDual.toDual_le_toDual] at hseq
  rcases hlex with h1 | ⟨-, h2⟩
  · rcases hseq with h1' | ⟨h1', -⟩
    · exact False.elim ((lt_trans h1 h1').false)
    · exact absurd h1'.symm h1.ne
  · exact h2

/-- **Extremal sharpness (monotone direction)**: `erdosSzekeresExtremalSeq a b` admits no order
embedding `g : Fin (a + 1) ↪o Fin (a * b)` along which it is monotone. -/
theorem not_exists_monotone_erdosSzekeresExtremalSeq (a b : ℕ) :
    ¬ ∃ g : Fin (a + 1) ↪o Fin (a * b), Monotone (erdosSzekeresExtremalSeq a b ∘ g) := by
  rintro ⟨g, hg⟩
  exact not_strictMono_fin_succ fun u v huv ↦
    fst_lt_of_lt_of_erdosSzekeresExtremalSeq_le (g.strictMono huv) (hg huv.le)

/-- **Extremal sharpness (antitone direction)**: `erdosSzekeresExtremalSeq a b` admits no order
embedding `h : Fin (b + 1) ↪o Fin (a * b)` along which it is antitone. -/
theorem not_exists_antitone_erdosSzekeresExtremalSeq (a b : ℕ) :
    ¬ ∃ h : Fin (b + 1) ↪o Fin (a * b), Antitone (erdosSzekeresExtremalSeq a b ∘ h) := by
  rintro ⟨h, hh⟩
  exact not_strictMono_fin_succ fun u v huv ↦
    snd_lt_of_lt_of_erdosSzekeresExtremalSeq_ge (h.strictMono huv) (hh huv.le)

/-- **Sharpness of the `(a - 1) * (b - 1) + 1` threshold**: for all `1 ≤ a` and `1 ≤ b`, there
exists an injective sequence of length `(a - 1) * (b - 1)` into the finite linear order
`Fin (a - 1) ×ₗ (Fin (b - 1))ᵒᵈ` admitting neither a monotone subsequence of length `a` nor an
antitone subsequence of length `b`. -/
theorem exists_injective_not_monotone_and_not_antitone_sub {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ f : Fin ((a - 1) * (b - 1)) → Fin (a - 1) ×ₗ (Fin (b - 1))ᵒᵈ,
      Function.Injective f ∧
        (¬ ∃ g : Fin a ↪o Fin ((a - 1) * (b - 1)), Monotone (f ∘ g)) ∧
        (¬ ∃ h : Fin b ↪o Fin ((a - 1) * (b - 1)), Antitone (f ∘ h)) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  exact ⟨erdosSzekeresExtremalSeq a' b', injective_erdosSzekeresExtremalSeq a' b',
    not_exists_monotone_erdosSzekeresExtremalSeq a' b',
    not_exists_antitone_erdosSzekeresExtremalSeq a' b'⟩

/-- Concrete nontrivial sharpness witness at `a = b = 2`: on the nontrivial carrier `Fin 4` valued
in the nontrivial linear order `Fin 2 ×ₗ (Fin 2)ᵒᵈ`, `erdosSzekeresExtremalSeq 2 2` is injective
and admits neither a monotone subsequence of length `3` nor an antitone subsequence of length
`3`. -/
theorem exists_nontrivial_erdosSzekeresExtremalSeq :
    Nontrivial (Fin 4) ∧ Nontrivial (Fin 2 ×ₗ (Fin 2)ᵒᵈ) ∧
      Function.Injective (erdosSzekeresExtremalSeq 2 2) ∧
      (¬ ∃ g : Fin 3 ↪o Fin 4, Monotone (erdosSzekeresExtremalSeq 2 2 ∘ g)) ∧
      (¬ ∃ h : Fin 3 ↪o Fin 4, Antitone (erdosSzekeresExtremalSeq 2 2 ∘ h)) :=
  ⟨inferInstance,
    ⟨toLex (0, OrderDual.toDual 0), toLex (1, OrderDual.toDual 0),
      fun h ↦ Fin.zero_ne_one (congrArg (Prod.fst ∘ ofLex) h)⟩,
    injective_erdosSzekeresExtremalSeq 2 2,
    not_exists_monotone_erdosSzekeresExtremalSeq 2 2,
    not_exists_antitone_erdosSzekeresExtremalSeq 2 2⟩

end ExtremalSharpness

end
