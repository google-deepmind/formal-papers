module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Subtype Cardinality Calculus for `Nat.card`

Decidability-free `Nat.card` formulas and inequalities for subtypes of finite types and predicates
with finite support, including monotonicity, complementation, modular law for binary unions and
intersections, disjoint binary and indexed unions, and finite union and intersection bounds.

## Main declarations

- `Nat.card_subtype_false`
- `Finite.card_subtype_mono`
- `Finite.card_subtype_lt_of_imp`
- `Finite.card_subtype_eq_iff`
- `Finite.card_subtype_add_card_subtype_not`
- `Finite.card_subtype_not`
- `Finite.card_subtype_or_add_card_subtype_and`
- `Finite.card_subtype_or_le`
- `Finite.card_subtype_or_disjoint`
- `Finite.card_subtype_exists_le`
- `Finite.card_subtype_exists_eq_sum_of_pairwise_disjoint`
- `Finite.card_le_card_subtype_forall_add_sum_not`
- `Finite.sub_sum_card_subtype_not_le_card_subtype_forall`
- `Finite.card_subtype_or_and_zmod4_witness`
-/

public section

namespace Nat

/-- The subtype `{x : α // False}` defined by the false predicate on any type `α` has `Nat.card`
equal to zero. -/
@[grind =]
theorem card_subtype_false {α : Type*} : Nat.card (Subtype (α := α) fun _ ↦ False) = 0 :=
  Nat.card_of_isEmpty

end Nat

namespace Finite

/-- If `p` implies `q` pointwise and `{x : α // q x}` is finite, then `Nat.card {x : α // p x}` is
at most `Nat.card {x : α // q x}`. -/
theorem card_subtype_mono {α : Type*} {p q : α → Prop} [Finite {x : α // q x}]
    (h : ∀ x, p x → q x) :
    Nat.card {x : α // p x} ≤ Nat.card {x : α // q x} :=
  card_le_of_embedding (Subtype.impEmbedding p q h)

/-- If `p` implies `q` pointwise, `{x : α // q x}` is finite, and `x₀` satisfies `q x₀` but not
`p x₀`, then `Nat.card {x : α // p x}` is strictly less than `Nat.card {x : α // q x}`. -/
theorem card_subtype_lt_of_imp {α : Type*} {p q : α → Prop} [Finite {x : α // q x}]
    (h : ∀ x, p x → q x) {x₀ : α} (hq : q x₀) (hp : ¬ p x₀) :
    Nat.card {x : α // p x} < Nat.card {x : α // q x} := by
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype (p := q) (q := p) @h)]
  exact card_subtype_lt (x := ⟨x₀, hq⟩) hp

/-- On a finite type `α`, the subtype `{x : α // p x}` has `Nat.card` equal to `Nat.card α` if and
only if `p` holds for every element of `α`. -/
theorem card_subtype_eq_iff {α : Type*} [Finite α] {p : α → Prop} :
    Nat.card {x : α // p x} = Nat.card α ↔ ∀ x, p x :=
  ⟨fun hcard x ↦ by
    by_contra hx
    exact (card_subtype_lt hx).ne hcard,
   fun hp ↦ Nat.card_congr (Equiv.subtypeUnivEquiv hp)⟩

/-- On a finite type `α`, the cardinalities `Nat.card {x : α // p x}` and
`Nat.card {x : α // ¬ p x}` sum to `Nat.card α`. -/
theorem card_subtype_add_card_subtype_not {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card {x : α // p x} + Nat.card {x : α // ¬ p x} = Nat.card α := by
  classical
  rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl p)]

/-- On a finite type `α`, `Nat.card {x : α // ¬ p x}` equals
`Nat.card α - Nat.card {x : α // p x}`. -/
theorem card_subtype_not {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card {x : α // ¬ p x} = Nat.card α - Nat.card {x : α // p x} :=
  Nat.eq_sub_of_add_eq' (card_subtype_add_card_subtype_not p)

/-- Explicit bijection between `{x : α // p x ∨ q x} ⊕ {x : α // p x ∧ q x}` and
`{x : α // p x} ⊕ {x : α // q x}` when `p` is decidable. -/
private def subtypeOrSumAndEquiv {α : Type*} (p q : α → Prop) [DecidablePred p] :
    {x : α // p x ∨ q x} ⊕ {x : α // p x ∧ q x} ≃ {x : α // p x} ⊕ {x : α // q x} where
  toFun
    | .inl x => if hp : p x.val then .inl ⟨x.val, hp⟩ else .inr ⟨x.val, x.property.resolve_left hp⟩
    | .inr x => .inr ⟨x.val, x.property.2⟩
  invFun
    | .inl x => .inl ⟨x.val, .inl x.property⟩
    | .inr x => if hp : p x.val then .inr ⟨x.val, ⟨hp, x.property⟩⟩ else .inl ⟨x.val,
      .inr x.property⟩
  left_inv
    | .inl ⟨x, hpq⟩ => by
      dsimp only
      split_ifs with hp
      · rfl
      · simp only [hp, dite_false]
    | .inr ⟨x, hp, hq⟩ => by
      simp only [hp, dite_true]
  right_inv
    | .inl ⟨x, hp⟩ => by
      simp only [hp, dite_true]
    | .inr ⟨x, hq⟩ => by
      dsimp only
      split_ifs with hp <;> simp only [hp, dite_false]

/-- Modular law for `Nat.card` of subtypes: when `{x : α // p x}` and `{x : α // q x}` are finite,
`Nat.card {x : α // p x ∨ q x} + Nat.card {x : α // p x ∧ q x}` equals
`Nat.card {x : α // p x} + Nat.card {x : α // q x}`. -/
theorem card_subtype_or_add_card_subtype_and {α : Type*} (p q : α → Prop)
    [Finite {x : α // p x}] [Finite {x : α // q x}] :
    Nat.card {x : α // p x ∨ q x} + Nat.card {x : α // p x ∧ q x} =
      Nat.card {x : α // p x} + Nat.card {x : α // q x} := by
  classical
  let e := subtypeOrSumAndEquiv p q
  have : Finite ({x : α // p x ∨ q x} ⊕ {x : α // p x ∧ q x}) := of_equiv _ e.symm
  have : Finite {x : α // p x ∨ q x} := sum_left {x : α // p x ∧ q x}
  have : Finite {x : α // p x ∧ q x} := sum_right {x : α // p x ∨ q x}
  rw [← Nat.card_sum, ← Nat.card_sum, Nat.card_congr e]

/-- Subadditivity of `Nat.card` for binary disjunctions of predicates with finite subtypes. -/
theorem card_subtype_or_le {α : Type*} (p q : α → Prop)
    [Finite {x : α // p x}] [Finite {x : α // q x}] :
    Nat.card {x : α // p x ∨ q x} ≤ Nat.card {x : α // p x} + Nat.card {x : α // q x} :=
  Nat.le.intro (card_subtype_or_add_card_subtype_and p q)

/-- Additivity of `Nat.card` for disjoint predicates `p` and `q` with finite subtypes. -/
theorem card_subtype_or_disjoint {α : Type*} {p q : α → Prop}
    [Finite {x : α // p x}] [Finite {x : α // q x}] (h : Disjoint p q) :
    Nat.card {x : α // p x ∨ q x} = Nat.card {x : α // p x} + Nat.card {x : α // q x} := by
  have hempty : IsEmpty {x : α // p x ∧ q x} := ⟨fun x ↦ h.le_bot x.val x.property⟩
  have hzero : Nat.card {x : α // p x ∧ q x} = 0 := @Nat.card_of_isEmpty _ hempty
  simpa only [hzero, add_zero] using card_subtype_or_add_card_subtype_and p q

/-- Finite union bound for `Nat.card` of subtypes: over a `Fintype` index type `ι`,
`Nat.card {x : α // ∃ i, P i x}` is at most `∑ i, Nat.card {x : α // P i x}` when each
`{x : α // P i x}` is finite. -/
theorem card_subtype_exists_le {α ι : Type*} [Fintype ι] (P : ι → α → Prop)
    [∀ i, Finite {x : α // P i x}] :
    Nat.card {x : α // ∃ i, P i x} ≤ ∑ i, Nat.card {x : α // P i x} :=
  calc Nat.card {x : α // ∃ i, P i x}
      ≤ Nat.card (Σ i, {x : α // P i x}) :=
        Nat.card_le_card_of_surjective (fun s ↦ ⟨s.2.val, s.1, s.2.property⟩)
          fun ⟨x, i, hx⟩ ↦ ⟨⟨i, x, hx⟩, rfl⟩
    _ = ∑ i, Nat.card {x : α // P i x} := Nat.card_sigma

/-- Over a `Fintype` index type `ι`, `Nat.card {x : α // ∃ i, P i x}` for a pairwise disjoint
family of predicates with finite subtypes equals `∑ i, Nat.card {x : α // P i x}`. -/
theorem card_subtype_exists_eq_sum_of_pairwise_disjoint {α ι : Type*} [Fintype ι]
    {P : ι → α → Prop} [∀ i, Finite {x : α // P i x}]
    (h : Pairwise fun i j ↦ Disjoint (P i) (P j)) :
    Nat.card {x : α // ∃ i, P i x} = ∑ i, Nat.card {x : α // P i x} := by
  refine (Nat.card_eq_of_bijective (fun s : Σ i, {x : α // P i x} ↦ (⟨s.2.val, s.1, s.2.property⟩ :
      {x : α // ∃ i, P i x})) ⟨?_, fun ⟨x, i, hx⟩ ↦ ⟨⟨i, x, hx⟩, rfl⟩⟩).symm.trans Nat.card_sigma
  rintro ⟨i, x, hxi⟩ ⟨j, y, hyj⟩ hxy
  obtain rfl : x = y := congrArg Subtype.val hxy
  obtain rfl : i = j := by_contra fun hij ↦ (h hij).le_bot x ⟨hxi, hyj⟩
  rfl

/-- On a finite type `α` and a `Fintype` index type `ι`, `Nat.card α` is at most
`Nat.card {x : α // ∀ i, P i x}` plus `∑ i, Nat.card {x : α // ¬ P i x}`. -/
theorem card_le_card_subtype_forall_add_sum_not {α ι : Type*} [Finite α] [Fintype ι]
    (P : ι → α → Prop) :
    Nat.card α ≤ Nat.card {x : α // ∀ i, P i x} + ∑ i, Nat.card {x : α // ¬ P i x} := by
  calc Nat.card α
      = Nat.card {x : α // ∀ i, P i x} + Nat.card {x : α // ¬ ∀ i, P i x} :=
        (card_subtype_add_card_subtype_not fun x ↦ ∀ i, P i x).symm
    _ = Nat.card {x : α // ∀ i, P i x} + Nat.card {x : α // ∃ i, ¬ P i x} := by
        rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_forall)]
    _ ≤ Nat.card {x : α // ∀ i, P i x} + ∑ i, Nat.card {x : α // ¬ P i x} :=
        Nat.add_le_add_left (card_subtype_exists_le fun i x ↦ ¬ P i x) _

/-- Complement union bound for finite intersections: on a finite type `α` and a `Fintype` index
type `ι`, `Nat.card α - ∑ i, Nat.card {x : α // ¬ P i x}` is at most
`Nat.card {x : α // ∀ i, P i x}`. -/
theorem sub_sum_card_subtype_not_le_card_subtype_forall {α ι : Type*} [Finite α] [Fintype ι]
    (P : ι → α → Prop) :
    Nat.card α - ∑ i, Nat.card {x : α // ¬ P i x} ≤ Nat.card {x : α // ∀ i, P i x} :=
  Nat.sub_le_iff_le_add.mpr (card_le_card_subtype_forall_add_sum_not P)

/-- Concrete non-vacuity and strict-subadditivity witness on `ZMod 4`: for `p x := x = 0 ∨ x = 1`
and `q x := x = 0 ∨ x = 2`, the modular law gives `3 + 1 = 2 + 2` while failure of disjointness
creates the strict gap `3 < 2 + 2`. -/
theorem card_subtype_or_and_zmod4_witness :
    let p : ZMod 4 → Prop := fun x ↦ x = 0 ∨ x = 1
    let q : ZMod 4 → Prop := fun x ↦ x = 0 ∨ x = 2
    Nat.card {x : ZMod 4 // p x} = 2 ∧
    Nat.card {x : ZMod 4 // q x} = 2 ∧
    Nat.card {x : ZMod 4 // p x ∧ q x} = 1 ∧
    Nat.card {x : ZMod 4 // p x ∨ q x} = 3 ∧
    Nat.card {x : ZMod 4 // p x ∨ q x} + Nat.card {x : ZMod 4 // p x ∧ q x} =
      Nat.card {x : ZMod 4 // p x} + Nat.card {x : ZMod 4 // q x} ∧
    Nat.card {x : ZMod 4 // p x ∨ q x} <
      Nat.card {x : ZMod 4 // p x} + Nat.card {x : ZMod 4 // q x} := by
  dsimp only
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

end Finite
