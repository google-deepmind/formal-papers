module

public import Mathlib.Order.Sigma
public import Mathlib.Order.Sum.Order
public import Mathlib.Order.WellQuasiOrder

import PaperLib.SetTheory.Cardinal.PartitionCalculus

/-!
# Good and Bad Sequences, Closure Operations, and Nash-Williams Minimal Bad Sequences

This module develops foundational sequence characterizations, functorial and finite-index closure
operations, Ramsey chain extraction for arbitrary binary relations, and Nash-Williams minimal bad
sequence extraction on top of `WellQuasiOrdered` and `WellQuasiOrderedLE` from
`Mathlib.Order.WellQuasiOrder`:

1. **Good and bad sequences**: `Order.IsGoodSeq` for `≤`-equipped types and `Order.IsBadSeq` for
   arbitrary binary relations, their characterizations of `WellQuasiOrderedLE` and
   `WellQuasiOrdered`, behavior along strictly monotone reindexings, monotone maps, and order
   embeddings/isomorphisms, together with `[Nontrivial]` positive and negative witnesses on `ℕ`
   and `ℕᵒᵈ`.
2. **Functorial, Ramsey, product, and disjoint-union closure**: coarsening
   (`WellQuasiOrdered.mono`), relational pullbacks (`WellQuasiOrdered.onFun`,
   `RelEmbedding.wellQuasiOrdered`,
   `OrderEmbedding.wellQuasiOrderedLE`, `Subtype.instWellQuasiOrderedLE`), Ramsey strictly monotone
   chain extraction (`WellQuasiOrdered.exists_strictMono_subseq`) without reflexivity or
   transitivity assumptions, unconditional product and disjoint-sum closure
   (`WellQuasiOrdered.prod_rel`, `WellQuasiOrdered.sumLiftRel`), and `WellQuasiOrderedLE` closure
   for finite-factor products, `Sum`, and finite `Sigma` families.
3. **Nash-Williams minimal bad sequences**: `Order.exists_minimal_isBadSeq` along any well-founded
   comparison relation and its `ℕ`-valued measure specialization
   `Order.exists_minimal_measure_isBadSeq`.

## Main declarations

- `Order.IsGoodSeq`, `Order.isGoodSeq_iff`, `Order.isGoodSeq_const`,
  `Order.IsGoodSeq.of_comp_strictMono`, `Monotone.isGoodSeq_comp`,
  `OrderEmbedding.isGoodSeq_comp_iff`, `OrderIso.isGoodSeq_comp_iff`,
  `Order.wellQuasiOrderedLE_iff_forall_isGoodSeq`, `Order.IsGoodSeq.of_wellQuasiOrderedLE`,
  `Order.IsGoodSeq.of_finite`, `Nat.isGoodSeq`, `Order.IsGoodSeq.of_monotone_surjective`,
  `Order.isGoodSeq_id_nat`, `Order.exists_nontrivial_isGoodSeq`,
  `Order.not_isGoodSeq_toDual_nat`, `Order.exists_nontrivial_not_isGoodSeq`,
  `Order.not_wellQuasiOrderedLE_orderDual_nat`: good sequences and `[Nontrivial]` witnesses.
- `Order.IsBadSeq`, `Order.isBadSeq_iff`, `Order.isBadSeq_le_iff_not_isGoodSeq`,
  `Order.IsBadSeq.comp_strictMono`, `Order.wellQuasiOrdered_iff_not_exists_isBadSeq`,
  `Order.isBadSeq_gt_id_nat`, `Order.exists_nontrivial_isBadSeq`, `Order.not_isBadSeq_le_id_nat`,
  `Order.exists_nontrivial_not_isBadSeq`: bad sequences and `[Nontrivial]` witnesses.
- `OrderEmbedding.wellQuasiOrderedLE`, `Subtype.instWellQuasiOrderedLE`, `WellQuasiOrdered.mono`,
  `WellQuasiOrdered.onFun`, `RelEmbedding.wellQuasiOrdered`: functorial and pullback closure.
- `WellQuasiOrdered.exists_strictMono_subseq`, `WellQuasiOrdered.prod_rel`,
  `WellQuasiOrdered.sumLiftRel`, `Order.exists_lt_fst_eq_and_snd_le_of_finite`,
  `Prod.isGoodSeq_of_finite_left`, `Prod.wellQuasiOrderedLE_of_finite_left`,
  `Prod.wellQuasiOrderedLE_of_finite_right`, `Sum.instWellQuasiOrderedLE`,
  `Sigma.instWellQuasiOrderedLE`: Ramsey chain extraction and product/sum/sigma closure.
- `Order.exists_minimal_isBadSeq`, `Order.exists_minimal_measure_isBadSeq`: Nash-Williams minimal
  bad sequence lemmas.

## References

* Iosif Petrakis, *Constructive Combinatorics of Dickson's Lemma*, arXiv:2204.11298 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

section GoodSequences

variable {P Q : Type*}

/-- An infinite sequence `f : ℕ → Q` in a type equipped with `≤` is *good* if there exist indices
`i < j` in `ℕ` such that `f i ≤ f j`. -/
def IsGoodSeq [LE Q] (f : ℕ → Q) : Prop :=
  ∃ i j : ℕ, i < j ∧ f i ≤ f j

/-- Definitional characterization of `Order.IsGoodSeq`. -/
@[simp, grind =]
theorem isGoodSeq_iff [LE Q] {f : ℕ → Q} :
    IsGoodSeq f ↔ ∃ i j : ℕ, i < j ∧ f i ≤ f j :=
  Iff.rfl

/-- Every constant sequence in a preordered type is good. -/
theorem isGoodSeq_const [Preorder Q] (q : Q) : IsGoodSeq (fun _ : ℕ ↦ q) :=
  ⟨0, 1, Nat.zero_lt_one, le_rfl⟩

/-- If a subsequence of `f : ℕ → Q` along a strictly monotone index map `g : ℕ → ℕ` is good, then
`f` itself is good. -/
theorem IsGoodSeq.of_comp_strictMono [LE Q] {f : ℕ → Q} {g : ℕ → ℕ}
    (hg : StrictMono g) (hf : IsGoodSeq (f ∘ g)) : IsGoodSeq f := by
  rcases hf with ⟨i, j, hij, hle⟩
  exact ⟨g i, g j, hg hij, hle⟩

/-- Post-composing a good sequence with a monotone map preserves `Order.IsGoodSeq`. -/
theorem _root_.Monotone.isGoodSeq_comp [Preorder P] [Preorder Q] {φ : P → Q} (hφ : Monotone φ)
    {f : ℕ → P} (hf : IsGoodSeq f) : IsGoodSeq (φ ∘ f) := by
  rcases hf with ⟨i, j, hij, hle⟩
  exact ⟨i, j, hij, hφ hle⟩

/-- Post-composing a sequence with an order embedding preserves and reflects `Order.IsGoodSeq`. -/
@[grind =]
theorem _root_.OrderEmbedding.isGoodSeq_comp_iff [LE P] [LE Q] (e : P ↪o Q) {f : ℕ → P} :
    IsGoodSeq (e ∘ f) ↔ IsGoodSeq f := by
  simp only [isGoodSeq_iff, Function.comp_apply, e.map_rel_iff]

/-- Post-composing a sequence with an order isomorphism preserves and reflects
`Order.IsGoodSeq`. -/
@[grind =]
theorem _root_.OrderIso.isGoodSeq_comp_iff [LE P] [LE Q] (e : P ≃o Q) {f : ℕ → P} :
    IsGoodSeq (e ∘ f) ↔ IsGoodSeq f :=
  e.toOrderEmbedding.isGoodSeq_comp_iff

variable (Q) in
/-- A type `Q` equipped with `≤` satisfies `WellQuasiOrderedLE Q` if and only if every sequence
`f : ℕ → Q` is good (`Order.IsGoodSeq f`). -/
theorem wellQuasiOrderedLE_iff_forall_isGoodSeq [LE Q] :
    WellQuasiOrderedLE Q ↔ ∀ f : ℕ → Q, IsGoodSeq f :=
  wellQuasiOrderedLE_def Q

/-- In a type `Q` satisfying `WellQuasiOrderedLE Q`, every sequence `f : ℕ → Q` is good. -/
theorem IsGoodSeq.of_wellQuasiOrderedLE [LE Q] [WellQuasiOrderedLE Q] (f : ℕ → Q) :
    IsGoodSeq f :=
  wellQuasiOrdered_le f

/-- Every sequence `f : ℕ → Q` in a finite preordered type `Q` is good. -/
theorem IsGoodSeq.of_finite [Preorder Q] [Finite Q] (f : ℕ → Q) : IsGoodSeq f :=
  (Finite.to_wellQuasiOrderedLE (α := Q)).wqo f

/-- Every sequence `f : ℕ → ℕ` of natural numbers is good. -/
theorem _root_.Nat.isGoodSeq (f : ℕ → ℕ) : IsGoodSeq f :=
  IsGoodSeq.of_wellQuasiOrderedLE f

/-- If `P` satisfies `WellQuasiOrderedLE P` and `φ : P → Q` is monotone and surjective, then every
sequence `g : ℕ → Q` is good. -/
theorem IsGoodSeq.of_monotone_surjective [Preorder P] [Preorder Q] [WellQuasiOrderedLE P]
    {φ : P → Q} (hφ : Monotone φ) (hsurj : Function.Surjective φ) (g : ℕ → Q) :
    IsGoodSeq g :=
  (hφ.wellQuasiOrderedLE_of_wellQuasiOrderedLE_of_surjective hsurj).wqo g

/-- Pulling back `WellQuasiOrderedLE` along an order embedding `e : P ↪o Q`. -/
theorem _root_.OrderEmbedding.wellQuasiOrderedLE [LE P] [LE Q] [WellQuasiOrderedLE Q]
    (e : P ↪o Q) : WellQuasiOrderedLE P := by
  rw [wellQuasiOrderedLE_iff_forall_isGoodSeq]
  exact fun f ↦ e.isGoodSeq_comp_iff.mp (IsGoodSeq.of_wellQuasiOrderedLE (e ∘ f))

/-- Concrete positive witness: the identity sequence `id : ℕ → ℕ` is good. -/
theorem isGoodSeq_id_nat : IsGoodSeq (id : ℕ → ℕ) :=
  ⟨0, 1, Nat.zero_lt_one, Nat.zero_le 1⟩

/-- Non-vacuity witness on a nontrivial partial order for `Order.IsGoodSeq`. -/
theorem exists_nontrivial_isGoodSeq :
    ∃ (Q : Type) (_ : PartialOrder Q), Nontrivial Q ∧ ∃ f : ℕ → Q, IsGoodSeq f :=
  ⟨ℕ, inferInstance, inferInstance, id, isGoodSeq_id_nat⟩

/-- Concrete negative witness: the strictly descending sequence `OrderDual.toDual : ℕ → ℕᵒᵈ` is
not good. -/
theorem not_isGoodSeq_toDual_nat : ¬ IsGoodSeq (OrderDual.toDual : ℕ → ℕᵒᵈ) := by
  rintro ⟨i, j, hij, hle⟩
  exact hij.not_ge hle

/-- Non-tautology witness on a nontrivial partial order for `Order.IsGoodSeq`. -/
theorem exists_nontrivial_not_isGoodSeq :
    ∃ (Q : Type) (_ : PartialOrder Q), Nontrivial Q ∧ ∃ f : ℕ → Q, ¬ IsGoodSeq f :=
  ⟨ℕᵒᵈ, inferInstance, inferInstance, OrderDual.toDual, not_isGoodSeq_toDual_nat⟩

/-- Non-tautology witness: the dual natural numbers `ℕᵒᵈ` do not satisfy `WellQuasiOrderedLE`. -/
theorem not_wellQuasiOrderedLE_orderDual_nat : ¬ WellQuasiOrderedLE ℕᵒᵈ := by
  rw [wellQuasiOrderedLE_iff_forall_isGoodSeq]
  exact fun h ↦ not_isGoodSeq_toDual_nat (h OrderDual.toDual)

end GoodSequences

section BadSequences

variable {α β : Type*}

/-- Given a binary relation `r` on `α`, an infinite sequence `f : ℕ → α` is *`r`-bad* if
`¬ r (f m) (f n)` holds for all indices `m < n` in `ℕ`. -/
def IsBadSeq (r : α → α → Prop) (f : ℕ → α) : Prop :=
  ∀ ⦃m n : ℕ⦄, m < n → ¬ r (f m) (f n)

/-- Definitional characterization of `Order.IsBadSeq`. -/
@[simp, grind =]
theorem isBadSeq_iff {r : α → α → Prop} {f : ℕ → α} :
    IsBadSeq r f ↔ ∀ ⦃m n : ℕ⦄, m < n → ¬ r (f m) (f n) :=
  Iff.rfl

/-- In a type `α` equipped with `≤`, a sequence `f : ℕ → α` is `(· ≤ ·)`-bad if and only if it is
not good (`¬ Order.IsGoodSeq f`). -/
theorem isBadSeq_le_iff_not_isGoodSeq [LE α] {f : ℕ → α} :
    IsBadSeq (· ≤ ·) f ↔ ¬ IsGoodSeq f := by
  simp only [isBadSeq_iff, isGoodSeq_iff, not_exists, not_and]

/-- Every subsequence of an `r`-bad sequence along a strictly monotone index map is `r`-bad. -/
theorem IsBadSeq.comp_strictMono {r : α → α → Prop} {f : ℕ → α} {g : ℕ → ℕ}
    (hg : StrictMono g) (hf : IsBadSeq r f) : IsBadSeq r (f ∘ g) :=
  fun _ _ hmn ↦ hf (hg hmn)

/-- A binary relation `r` on `α` satisfies `WellQuasiOrdered r` if and only if there exists no
`r`-bad sequence `f : ℕ → α`. -/
theorem wellQuasiOrdered_iff_not_exists_isBadSeq {r : α → α → Prop} :
    WellQuasiOrdered r ↔ ¬ ∃ f : ℕ → α, IsBadSeq r f := by
  simp only [WellQuasiOrdered, isBadSeq_iff]
  push Not
  rfl

/-- Concrete positive witness: on `ℕ`, the identity sequence `id : ℕ → ℕ` is bad for `(· > ·)`. -/
theorem isBadSeq_gt_id_nat : IsBadSeq (· > · : ℕ → ℕ → Prop) id :=
  fun _ _ hmn hgt ↦ Nat.lt_asymm hmn hgt

/-- Non-vacuity witness on a nontrivial carrier for `Order.IsBadSeq`. -/
theorem exists_nontrivial_isBadSeq :
    ∃ (α : Type) (r : α → α → Prop), Nontrivial α ∧ ∃ f : ℕ → α, IsBadSeq r f :=
  ⟨ℕ, (· > ·), inferInstance, id, isBadSeq_gt_id_nat⟩

/-- Concrete negative witness: on `ℕ`, the identity sequence `id : ℕ → ℕ` is not bad for
`(· ≤ ·)`. -/
theorem not_isBadSeq_le_id_nat : ¬ IsBadSeq (· ≤ · : ℕ → ℕ → Prop) id :=
  fun h ↦ h Nat.zero_lt_one (Nat.zero_le 1)

/-- Non-tautology witness on a nontrivial carrier for `Order.IsBadSeq`. -/
theorem exists_nontrivial_not_isBadSeq :
    ∃ (α : Type) (r : α → α → Prop), Nontrivial α ∧ ∃ f : ℕ → α, ¬ IsBadSeq r f :=
  ⟨ℕ, (· ≤ ·), inferInstance, id, not_isBadSeq_le_id_nat⟩

/-- Coarsening a well-quasi-ordered binary relation preserves `WellQuasiOrdered`. -/
theorem _root_.WellQuasiOrdered.mono {r s : α → α → Prop} (hr : WellQuasiOrdered r)
    (hrs : ∀ ⦃a b : α⦄, r a b → s a b) : WellQuasiOrdered s :=
  fun f ↦ let ⟨m, n, hmn, hrel⟩ := hr f; ⟨m, n, hmn, hrs hrel⟩

/-- Pulling back a well-quasi-ordered relation `r` along any map `φ : β → α` that reflects `r`
into `s` yields a well-quasi-ordered relation `s`. -/
theorem _root_.WellQuasiOrdered.onFun {r : α → α → Prop} {s : β → β → Prop}
    (hr : WellQuasiOrdered r) (φ : β → α) (hφ : ∀ ⦃x y : β⦄, r (φ x) (φ y) → s x y) :
    WellQuasiOrdered s :=
  fun f ↦ let ⟨m, n, hmn, hrel⟩ := hr (φ ∘ f); ⟨m, n, hmn, hφ hrel⟩

/-- Pulling back a well-quasi-ordered relation along a relation embedding `e : s ↪r r` yields a
well-quasi-ordered relation `s`. -/
theorem _root_.RelEmbedding.wellQuasiOrdered {r : α → α → Prop} {s : β → β → Prop}
    (e : s ↪r r) (hr : WellQuasiOrdered r) : WellQuasiOrdered s :=
  hr.onFun e fun _ _ h ↦ e.map_rel_iff.mp h

/-- **Ramsey Chain Extraction for Arbitrary WQO Relations**: For any well-quasi-ordered binary
relation `r` on `α` (without assuming reflexivity or transitivity), every sequence `f : ℕ → α`
admits an order embedding `g : ℕ ↪o ℕ` such that `r (f (g m)) (f (g n))` holds for all `m < n`. -/
theorem _root_.WellQuasiOrdered.exists_strictMono_subseq {r : α → α → Prop}
    (hr : WellQuasiOrdered r) (f : ℕ → α) :
    ∃ g : ℕ ↪o ℕ, ∀ ⦃m n : ℕ⦄, m < n → r (f (g m)) (f (g n)) := by
  classical
  obtain ⟨b, φ, hφ_mono, hφ_color⟩ :=
    Set.exists_strictMono_tuple_color (α := Bool) (n := 2)
      (fun v ↦ decide (r (f (v 0)) (f (v 1))))
  have hpair {m n : ℕ} (hmn : m < n) : decide (r (f (φ m)) (f (φ n))) = b := by
    let v : Fin 2 → ℕ := fun k ↦ if k.val = 0 then m else n
    have hv : StrictMono v := fun i j hij ↦ by
      have hij' : i.val < j.val := hij
      have hj2 : j.val < 2 := j.isLt
      have hi0 : i.val = 0 := by omega
      have hj1 : j.val ≠ 0 := by omega
      simpa only [v, hi0, hj1, ↓reduceIte] using hmn
    exact hφ_color v hv
  let g : ℕ ↪o ℕ := OrderEmbedding.ofStrictMono φ hφ_mono
  cases b
  · obtain ⟨m, n, hmn, hrel⟩ := hr (f ∘ g)
    exact absurd hrel (of_decide_eq_false (hpair hmn))
  · exact ⟨g, fun _ _ hmn ↦ of_decide_eq_true (hpair hmn)⟩

/-- Unconditional product closure for `WellQuasiOrdered` without reflexivity or transitivity
assumptions on either factor relation. -/
theorem _root_.WellQuasiOrdered.prod_rel {r : α → α → Prop} {s : β → β → Prop}
    (hr : WellQuasiOrdered r) (hs : WellQuasiOrdered s) :
    WellQuasiOrdered fun a b : α × β ↦ r a.1 b.1 ∧ s a.2 b.2 := by
  intro f
  obtain ⟨g, h₁⟩ := hr.exists_strictMono_subseq (Prod.fst ∘ f)
  obtain ⟨m, n, hmn, h₂⟩ := hs (Prod.snd ∘ f ∘ g)
  exact ⟨g m, g n, g.strictMono hmn, h₁ hmn, h₂⟩

/-- Unconditional disjoint-sum closure for `WellQuasiOrdered`: if `r` on `α` and `s` on `β` are
well-quasi-ordered, then `Sum.LiftRel r s` is well-quasi-ordered on `α ⊕ β`. -/
theorem _root_.WellQuasiOrdered.sumLiftRel {r : α → α → Prop} {s : β → β → Prop}
    (hr : WellQuasiOrdered r) (hs : WellQuasiOrdered s) :
    WellQuasiOrdered (Sum.LiftRel r s) := by
  intro f
  obtain ⟨g, hg | hg⟩ := Nat.exists_subseq_of_forall_mem_union (s := Set.range Sum.inl)
      (t := Set.range Sum.inr) f fun n ↦ by
    rcases f n with x | y
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
  · choose seq hseq using hg
    obtain ⟨a, b, hab, hrel⟩ := hr seq
    exact ⟨g a, g b, g.strictMono hab, hseq a ▸ hseq b ▸ Sum.LiftRel.inl hrel⟩
  · choose seq hseq using hg
    obtain ⟨a, b, hab, hrel⟩ := hs seq
    exact ⟨g a, g b, g.strictMono hab, hseq a ▸ hseq b ▸ Sum.LiftRel.inr hrel⟩

end BadSequences

section ProductAndSumClosure

variable {P Q : Type*}

/-- For a finite type `P` and a type `Q` satisfying `WellQuasiOrderedLE Q`, every sequence
`f : ℕ → P × Q` admits indices `i < j` with `(f i).1 = (f j).1` and `(f i).2 ≤ (f j).2`. -/
theorem exists_lt_fst_eq_and_snd_le_of_finite [Finite P] [LE Q] [WellQuasiOrderedLE Q]
    (f : ℕ → P × Q) : ∃ i j : ℕ, i < j ∧ (f i).1 = (f j).1 ∧ (f i).2 ≤ (f j).2 :=
  ((Finite.wellQuasiOrdered (· = · : P → P → Prop)).prod wellQuasiOrdered_le) f

/-- If `P` is a finite preordered type and `Q` satisfies `WellQuasiOrderedLE Q`, every sequence
`f : ℕ → P × Q` is good. -/
theorem _root_.Prod.isGoodSeq_of_finite_left [Preorder P] [Finite P] [LE Q]
    [WellQuasiOrderedLE Q] (f : ℕ → P × Q) : IsGoodSeq f := by
  obtain ⟨i, j, hij, heq, hle⟩ := exists_lt_fst_eq_and_snd_le_of_finite f
  exact ⟨i, j, hij, heq.le, hle⟩

/-- If `P` is a finite preordered type and `Q` satisfies `WellQuasiOrderedLE Q`, then the product
`P × Q` satisfies `WellQuasiOrderedLE (P × Q)`. -/
theorem _root_.Prod.wellQuasiOrderedLE_of_finite_left [Preorder P] [Finite P] [LE Q]
    [WellQuasiOrderedLE Q] : WellQuasiOrderedLE (P × Q) :=
  (wellQuasiOrderedLE_iff_forall_isGoodSeq (P × Q)).mpr Prod.isGoodSeq_of_finite_left

/-- If `P` satisfies `WellQuasiOrderedLE P` and `Q` is a finite preordered type, then the product
`P × Q` satisfies `WellQuasiOrderedLE (P × Q)`. -/
theorem _root_.Prod.wellQuasiOrderedLE_of_finite_right [LE P] [WellQuasiOrderedLE P]
    [Preorder Q] [Finite Q] : WellQuasiOrderedLE (P × Q) :=
  (OrderIso.wellQuasiOrderedLE_iff ⟨Equiv.prodComm Q P, and_comm⟩).mp
    Prod.wellQuasiOrderedLE_of_finite_left

end ProductAndSumClosure

section NashWilliams

variable {β : Type*}

/-- **Nash-Williams Minimal Bad Sequence Lemma**: Let `s` and `lt` be binary relations on `β` with
`lt` well-founded. If `β` admits an `s`-bad sequence, then `β` admits an `s`-bad sequence
`f : ℕ → β` minimal with respect to `lt` after every finite prefix: no `s`-bad sequence
`h : ℕ → β` satisfies `h k = f k` for all `k < n` together with `lt (h n) (f n)`. -/
theorem exists_minimal_isBadSeq {s lt : β → β → Prop} (hwf : WellFounded lt)
    (hbad : ∃ f : ℕ → β, IsBadSeq s f) :
    ∃ f : ℕ → β, IsBadSeq s f ∧
      ∀ (n : ℕ) (h : ℕ → β), (∀ k < n, h k = f k) → lt (h n) (f n) → ¬ IsBadSeq s h := by
  let Bad := {g : ℕ → β // IsBadSeq s g}
  let cand (n : ℕ) (g : ℕ → β) : Set β :=
    {x : β | ∃ h : ℕ → β, IsBadSeq s h ∧ (∀ k < n, h k = g k) ∧ h n = x}
  have hcand (n : ℕ) (g : Bad) : (cand n g.val).Nonempty :=
    ⟨g.val n, g.val, g.property, fun _ _ ↦ rfl, rfl⟩
  have hmin_mem (n : ℕ) (g : Bad) : hwf.min (cand n g.val) (hcand n g) ∈ cand n g.val :=
    hwf.min_mem (cand n g.val) (hcand n g)
  let step (n : ℕ) (g : Bad) : Bad :=
    ⟨Classical.choose (hmin_mem n g), (Classical.choose_spec (hmin_mem n g)).1⟩
  have hstep_lt (n : ℕ) (g : Bad) {k : ℕ} (hk : k < n) : (step n g).val k = g.val k :=
    (Classical.choose_spec (hmin_mem n g)).2.1 k hk
  have hstep_eq (n : ℕ) (g : Bad) : (step n g).val n = hwf.min (cand n g.val) (hcand n g) :=
    (Classical.choose_spec (hmin_mem n g)).2.2
  let g₀ : Bad := ⟨Classical.choose hbad, Classical.choose_spec hbad⟩
  let G : ℕ → Bad := Nat.rec g₀ step
  let f (n : ℕ) : β := (G (n + 1)).val n
  have hG {k m : ℕ} (hkm : k < m) : (G m).val k = f k := by
    induction m with
    | zero => exact absurd hkm (Nat.not_lt_zero k)
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
      · exact (hstep_lt m (G m) hlt).trans (ih hlt)
      · rfl
  refine ⟨f, fun m n hmn hs ↦ ?_, fun n h hpre hlt hhbad ↦ ?_⟩
  · rw [← hG (Nat.lt_succ_of_lt hmn), ← hG (Nat.lt_succ_self n)] at hs
    exact (G (n + 1)).property hmn hs
  · have hmem : h n ∈ cand n (G n).val :=
      ⟨h, hhbad, fun k hk ↦ (hpre k hk).trans (hG hk).symm, rfl⟩
    have hfn : f n = hwf.min (cand n (G n).val) (hcand n (G n)) := hstep_eq n (G n)
    rw [hfn] at hlt
    exact hwf.notMem_of_lt_min hlt hmem

/-- Specialization of `Order.exists_minimal_isBadSeq` to an `ℕ`-valued measure `μ : β → ℕ`. -/
theorem exists_minimal_measure_isBadSeq {s : β → β → Prop} (μ : β → ℕ)
    (hbad : ∃ f : ℕ → β, IsBadSeq s f) :
    ∃ f : ℕ → β, IsBadSeq s f ∧
      ∀ (n : ℕ) (h : ℕ → β), (∀ k < n, h k = f k) → μ (h n) < μ (f n) → ¬ IsBadSeq s h :=
  exists_minimal_isBadSeq (measure μ).wf hbad

end NashWilliams

end Order

namespace Subtype

/-- Any subtype of a `WellQuasiOrderedLE` type inherits `WellQuasiOrderedLE` under the induced
relation `≤`. -/
instance instWellQuasiOrderedLE {Q : Type*} [LE Q] [WellQuasiOrderedLE Q] {p : Q → Prop} :
    WellQuasiOrderedLE {x : Q // p x} :=
  OrderEmbedding.wellQuasiOrderedLE ⟨Function.Embedding.subtype p, Iff.rfl⟩

end Subtype

namespace Sum

/-- The disjoint sum `P ⊕ Q` of two `WellQuasiOrderedLE` types, equipped with the disjoint sum
order, satisfies `WellQuasiOrderedLE (P ⊕ Q)`. -/
instance instWellQuasiOrderedLE {P Q : Type*} [LE P] [LE Q] [WellQuasiOrderedLE P]
    [WellQuasiOrderedLE Q] : WellQuasiOrderedLE (P ⊕ Q) :=
  ⟨wellQuasiOrdered_le.sumLiftRel wellQuasiOrdered_le⟩

end Sum

namespace Sigma

/-- Any finite indexed disjoint union `Σ i, X i` of `WellQuasiOrderedLE` types, equipped with the
fiberwise disjoint order, satisfies `WellQuasiOrderedLE (Σ i, X i)`. -/
instance instWellQuasiOrderedLE {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, LE (X i)] [∀ i, WellQuasiOrderedLE (X i)] : WellQuasiOrderedLE (Σ i, X i) := by
  refine ⟨fun f ↦ ?_⟩
  have hι : WellQuasiOrdered (α := ι) (· = ·) := Finite.wellQuasiOrdered (· = ·)
  obtain ⟨g, hg⟩ := hι.exists_monotone_subseq (Sigma.fst ∘ f)
  let i₀ : ι := (f (g 0)).1
  have hex (n : ℕ) : ∃ x : X i₀, f (g n) = ⟨i₀, x⟩ := by
    rcases hfg : f (g n) with ⟨i, x⟩
    have hn : i = i₀ := by
      simpa only [Function.comp_apply, hfg] using (hg 0 n (Nat.zero_le n)).symm
    subst hn
    exact ⟨x, rfl⟩
  choose seq hseq using hex
  obtain ⟨a, b, hab, hle⟩ := Order.IsGoodSeq.of_wellQuasiOrderedLE seq
  refine ⟨g a, g b, g.strictMono hab, ?_⟩
  rw [hseq a, hseq b]
  exact Sigma.mk_le_mk_iff.mpr hle

end Sigma
