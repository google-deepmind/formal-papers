module

public import PaperLib.Algebra.Semiring.Flat

/-!
# Commutative Word Flat Semirings `S_c(W)` and the Eight-Element Semiring `S_c(abc)`

This module develops commutative word flat semirings `S_c(W)`
(`AddIdempSemiring.FlatCommWordSemiring W`) built over nonempty multisets
(`AddIdempSemiring.CommWord α`, realizing the free commutative semigroup on `α`) and multiset
inclusion subwords (`AddIdempSemiring.CommWord.IsSubword`, `AddIdempSemiring.commWordSubwords`).
We establish `0`-cancellation, canonical `SemigroupWithZero`, `CommSemigroup`, `AddIdempSemiring`,
and `IsFlatSemiring` instances, root elements of singleton commutative word flat semirings
`AddIdempSemiring.FlatCommWordSemiring {w}`, subword quotient projections and subdirect
decomposition, and specialize to the eight-element commutative flat semiring `S_c(abc)`
(`AddIdempSemiring.ScABC`), proving its cardinality (`8`), subset-product law, root property,
`4`-nilpotence, square-zero law, and equational separation from the noncommutative word flat
semiring `S(ab)`.

## Main declarations

- `AddIdempSemiring.CommWord`, `AddIdempSemiring.CommWord.of`,
  `AddIdempSemiring.CommWord.IsSubword`, `AddIdempSemiring.commWordSubwords`: nonempty commutative
  words over `α` (as nonempty multisets), cancellative `CommSemigroup` structure, multiset subword
  order, and downward subword closure `W^≤`.
- `AddIdempSemiring.FlatCommWordSemiring`, `AddIdempSemiring.FlatCommWordSemiring.mulOp`,
  `AddIdempSemiring.FlatCommWordSemiring.mul_left_cancel_of_ne_zero`,
  `AddIdempSemiring.FlatCommWordSemiring.mul_right_cancel_of_ne_zero`,
  `AddIdempSemiring.FlatCommWordSemiring.isFlatSemiring`,
  `AddIdempSemiring.FlatCommWordSemiring.isRoot_word_singleton`,
  `AddIdempSemiring.FlatCommWordSemiring.projOfSubset`,
  `AddIdempSemiring.FlatCommWordSemiring.subdirectEmbedding`: commutative word flat semirings
  `S_c(W) = W^≤ ∪ {0}`, `0`-cancellation, flat ai-semiring and `CommSemigroup` structures, singleton
  root property, and subdirect decomposition.
- `AddIdempSemiring.abcCommWord`, `AddIdempSemiring.ScABC`, `AddIdempSemiring.scABCEquivOption`,
  `AddIdempSemiring.card_scABC`, `AddIdempSemiring.ScABC.ofFinset`,
  `AddIdempSemiring.ScABC.ofFinset_mul_ofFinset`, `AddIdempSemiring.ScABC.abc`,
  `AddIdempSemiring.ScABC.isRoot_abc`, `AddIdempSemiring.ScABC.mul_four_eq_zero`,
  `AddIdempSemiring.ScABC.mul_self_eq_zero`: the eight-element flat semiring `S_c(abc)` and its
  combinatorial and algebraic properties.
- `AddIdempSemiring.satisfiesEquation_scABC_mul_comm`,
  `AddIdempSemiring.not_satisfiesEquation_flatWordSemiring_ab_mul_comm`,
  `AddIdempSemiring.scABC_satisfiesEquation_mul_comm_and_not_flatWordSemiring_ab`: equational
  separation witness showing `S_c(abc)` satisfies `x * y ≈ y * x` whereas `S(ab)` does not.

## References

* Jun Jiao, Miaomiao Ren, *The finite basis problem for matrix semirings $\mathbf{M}_n(S_7)$*,
  arXiv:2607.09677 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language

namespace AddIdempSemiring

/-! ### Nonempty Commutative Words (`CommWord α`) and Subword Closure -/

/-- A nonempty commutative word over an alphabet `α`, represented as a nonempty multiset in
`Multiset α` (realizing the free commutative semigroup on `α`). -/
@[ext]
structure CommWord (α : Type u) where
  /-- Underlying multiset of letters with multiplicities. -/
  toMultiset : Multiset α
  /-- The underlying multiset of a commutative word is nonempty. -/
  ne_zero : toMultiset ≠ 0

namespace CommWord

section Basic

variable {α : Type u}

/-- The underlying multiset of any commutative word is nonzero. -/
@[simp] theorem toMultiset_ne_zero (u : CommWord α) : u.toMultiset ≠ 0 := u.ne_zero

/-- `CommWord.toMultiset` is injective. -/
theorem toMultiset_injective : Function.Injective (toMultiset (α := α)) :=
  fun _ _ ↦ CommWord.ext

/-- Two commutative words have equal underlying multisets iff they are equal. -/
@[simp, grind =] theorem toMultiset_inj {u v : CommWord α} :
    u.toMultiset = v.toMultiset ↔ u = v := toMultiset_injective.eq_iff

/-- Decidable equality on `CommWord α` induced by `Multiset α`. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (CommWord α) :=
  fun u v ↦ decidable_of_iff (u.toMultiset = v.toMultiset) CommWord.ext_iff.symm

/-- Single-letter commutative word `{a}` associated to `a : α`. -/
def of (a : α) : CommWord α where
  toMultiset := {a}
  ne_zero := Multiset.singleton_ne_zero a

/-- Definitional equality for `CommWord.of`. -/
theorem of_def (a : α) : of a = ⟨{a}, Multiset.singleton_ne_zero a⟩ := rfl

/-- Underlying multiset of `CommWord.of a` is the singleton `{a}`. -/
@[simp, grind =] theorem toMultiset_of (a : α) : (of a).toMultiset = {a} := rfl

/-- `CommWord.of` is injective. -/
theorem of_injective : Function.Injective (of (α := α)) := fun _ _ h ↦
  Multiset.singleton_inj.mp (congrArg toMultiset h)

/-- Single-letter commutative words are equal iff their letters are equal. -/
@[simp, grind =] theorem of_inj {a b : α} : of a = of b ↔ a = b := of_injective.eq_iff

/-- Multiplication of commutative words, given by multiset addition `+`. -/
instance instMul : Mul (CommWord α) where
  mul u v := ⟨u.toMultiset + v.toMultiset,
    fun h ↦ u.ne_zero (le_antisymm (h ▸ Multiset.le_add_right _ _) (Multiset.zero_le _))⟩

/-- Underlying multiset of a product `u * v` is `u.toMultiset + v.toMultiset`. -/
@[simp, grind =] theorem toMultiset_mul (u v : CommWord α) :
    (u * v).toMultiset = u.toMultiset + v.toMultiset := rfl

/-- `Semigroup` instance on `CommWord α`. -/
instance instSemigroup : Semigroup (CommWord α) where
  mul_assoc u v w := CommWord.ext (add_assoc u.toMultiset v.toMultiset w.toMultiset)

/-- `CommSemigroup` instance on `CommWord α` (the free commutative semigroup on `α`). -/
instance instCommSemigroup : CommSemigroup (CommWord α) where
  mul_comm u v := CommWord.ext (add_comm u.toMultiset v.toMultiset)

/-- Left multiplicative cancellation on `CommWord α`. -/
instance instIsLeftCancelMul : IsLeftCancelMul (CommWord α) where
  mul_left_cancel _ _ _ h := CommWord.ext (add_left_cancel (congrArg toMultiset h))

/-- Right multiplicative cancellation on `CommWord α`. -/
instance instIsRightCancelMul : IsRightCancelMul (CommWord α) where
  mul_right_cancel _ _ _ h := CommWord.ext (add_right_cancel (congrArg toMultiset h))

/-- Every commutative word has positive multiset cardinality. -/
theorem card_toMultiset_pos (u : CommWord α) : 0 < Multiset.card u.toMultiset :=
  Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp u.ne_zero)

/-- Commutative subword relation: `u.IsSubword w` holds when `u.toMultiset ≤ w.toMultiset` in
the multiset inclusion order. -/
def IsSubword (u w : CommWord α) : Prop := u.toMultiset ≤ w.toMultiset

/-- Definitional equality for `CommWord.IsSubword`. -/
theorem isSubword_def (u w : CommWord α) : u.IsSubword w = (u.toMultiset ≤ w.toMultiset) := rfl

/-- `u.IsSubword w` holds iff `u.toMultiset ≤ w.toMultiset`. -/
@[simp, grind =] theorem isSubword_iff (u w : CommWord α) :
    u.IsSubword w ↔ u.toMultiset ≤ w.toMultiset := Iff.rfl

/-- Reflexivity of the commutative subword relation. -/
theorem IsSubword.refl (w : CommWord α) : w.IsSubword w := le_rfl

/-- Transitivity of the commutative subword relation. -/
theorem IsSubword.trans {u v w : CommWord α} (h₁ : u.IsSubword v) (h₂ : v.IsSubword w) :
    u.IsSubword w := le_trans h₁ h₂

/-- Antisymmetry of the commutative subword relation. -/
theorem IsSubword.antisymm {u v : CommWord α} (h₁ : u.IsSubword v) (h₂ : v.IsSubword u) :
    u = v := CommWord.ext (le_antisymm h₁ h₂)

/-- A left factor `u` is a commutative subword of `u * v`. -/
theorem IsSubword.left_of_mul (u v : CommWord α) : u.IsSubword (u * v) := by
  rw [isSubword_iff, toMultiset_mul]
  exact Multiset.le_add_right u.toMultiset v.toMultiset

/-- A right factor `v` is a commutative subword of `u * v`. -/
theorem IsSubword.right_of_mul (u v : CommWord α) : v.IsSubword (u * v) := by
  rw [isSubword_iff, toMultiset_mul]
  exact Multiset.le_add_left v.toMultiset u.toMultiset

/-- If `u` is a commutative subword of `w`, then either `u = w` or `u * v = w` for some
commutative word `v : CommWord α`. -/
theorem IsSubword.eq_or_exists_mul_right {u w : CommWord α} (h : u.IsSubword w) :
    u = w ∨ ∃ v : CommWord α, u * v = w := by
  obtain ⟨m, hm⟩ := Multiset.le_iff_exists_add.mp h
  by_cases hm0 : m = 0
  · left; apply CommWord.ext; rw [hm, hm0, add_zero]
  · exact Or.inr ⟨⟨m, hm0⟩, CommWord.ext hm.symm⟩

end Basic

end CommWord

/-- The set `W^≤` of all nonempty commutative subwords of commutative words in
`W : Set (CommWord α)`. -/
def commWordSubwords {α : Type u} (W : Set (CommWord α)) : Set (CommWord α) :=
  {u | ∃ w ∈ W, u.IsSubword w}

/-- Definitional equality for `commWordSubwords`. -/
theorem commWordSubwords_def {α : Type u} (W : Set (CommWord α)) :
    commWordSubwords W = {u | ∃ w ∈ W, u.IsSubword w} := rfl

/-- Membership characterization of `commWordSubwords W`. -/
@[simp, grind =] theorem mem_commWordSubwords_iff {α : Type u} {W : Set (CommWord α)}
    {u : CommWord α} : u ∈ commWordSubwords W ↔ ∃ w ∈ W, u.IsSubword w := Iff.rfl

/-- Every commutative word in `W` belongs to its subword closure `commWordSubwords W`. -/
theorem subset_commWordSubwords {α : Type u} (W : Set (CommWord α)) :
    W ⊆ commWordSubwords W :=
  fun w hw ↦ ⟨w, hw, CommWord.IsSubword.refl w⟩

/-- `commWordSubwords` is monotone with respect to set inclusion. -/
theorem commWordSubwords_mono {α : Type u} {W₁ W₂ : Set (CommWord α)} (h : W₁ ⊆ W₂) :
    commWordSubwords W₁ ⊆ commWordSubwords W₂ :=
  fun _ ⟨w, hw, huw⟩ ↦ ⟨w, h hw, huw⟩

/-- `commWordSubwords` is an idempotent closure operator. -/
theorem commWordSubwords_idem {α : Type u} (W : Set (CommWord α)) :
    commWordSubwords (commWordSubwords W) = commWordSubwords W :=
  Set.Subset.antisymm (fun _ ⟨_, ⟨w, hw, hvw⟩, huv⟩ ↦ ⟨w, hw, huv.trans hvw⟩)
    (subset_commWordSubwords _)

/-! ### Commutative Word Flat Semirings `S_c(W)` -/

/-- The commutative word flat semiring `S_c(W) = W^≤ ∪ {0}` associated to a set
`W : Set (CommWord α)`. -/
inductive FlatCommWordSemiring {α : Type u} (W : Set (CommWord α)) : Type u
  /-- The multiplicatively absorbing zero / additive top element `0`. -/
  | zero : FlatCommWordSemiring W
  /-- A nonempty commutative subword `u ∈ commWordSubwords W`. -/
  | word (u : CommWord α) (hu : u ∈ commWordSubwords W) : FlatCommWordSemiring W

namespace FlatCommWordSemiring

variable {α : Type u} {W : Set (CommWord α)}

/-- `Zero` instance on `FlatCommWordSemiring W`, given by `FlatCommWordSemiring.zero`. -/
instance instZero : Zero (FlatCommWordSemiring W) := ⟨FlatCommWordSemiring.zero⟩

/-- `FlatCommWordSemiring.zero` coincides with `0`. -/
theorem zero_eq : (FlatCommWordSemiring.zero : FlatCommWordSemiring W) = 0 := rfl

/-- No `word` element equals `0 : FlatCommWordSemiring W`. -/
@[simp] theorem word_ne_zero (u : CommWord α) (hu : u ∈ commWordSubwords W) :
    word u hu ≠ (0 : FlatCommWordSemiring W) := fun h ↦ by cases h

/-- `0 : FlatCommWordSemiring W` never equals a `word` element. -/
@[simp] theorem zero_ne_word (u : CommWord α) (hu : u ∈ commWordSubwords W) :
    (0 : FlatCommWordSemiring W) ≠ word u hu := fun h ↦ by cases h

/-- Injectivity of the `word` constructor on `FlatCommWordSemiring W`. -/
@[grind =]
theorem word_inj {u v : CommWord α} {hu : u ∈ commWordSubwords W}
    {hv : v ∈ commWordSubwords W} :
    word u hu = word v hv ↔ u = v :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ by subst h; rfl⟩

/-- Noncomputable multiplication on `FlatCommWordSemiring W`: `u * v` if it remains in
`commWordSubwords W`, and `0` otherwise. -/
noncomputable def mulOp : FlatCommWordSemiring W → FlatCommWordSemiring W → FlatCommWordSemiring W
  | .zero, _ => .zero
  | _, .zero => .zero
  | .word u _, .word v _ =>
      @dite _ (u * v ∈ commWordSubwords W) (Classical.propDecidable _)
        (fun huv ↦ .word (u * v) huv) (fun _ ↦ .zero)

/-- Noncomputable `SemigroupWithZero` instance on `FlatCommWordSemiring W`. -/
noncomputable instance instSemigroupWithZero : SemigroupWithZero (FlatCommWordSemiring W) where
  zero := .zero
  mul := mulOp
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by
    classical
    cases a with
    | zero => rfl
    | word u hu =>
      cases b with
      | zero => rfl
      | word v hv =>
        cases c with
        | zero =>
          change mulOp (mulOp (word u hu) (word v hv)) .zero =
            mulOp (word u hu) (mulOp (word v hv) .zero)
          simp only [mulOp]; split_ifs <;> rfl
        | word w hw =>
          change mulOp (mulOp (word u hu) (word v hv)) (word w hw) =
            mulOp (word u hu) (mulOp (word v hv) (word w hw))
          simp only [mulOp]
          by_cases huv : u * v ∈ commWordSubwords W <;> by_cases hvw : v * w ∈ commWordSubwords W
          · simp only [huv, hvw, ↓reduceDIte, mul_assoc]
          · simp only [huv, hvw, ↓reduceDIte]
            split_ifs with huvw
            · exfalso
              obtain ⟨x, hxW, hx⟩ := huvw
              have hsub : (v * w).IsSubword ((u * v) * w) := by
                rw [mul_assoc]; exact CommWord.IsSubword.right_of_mul u (v * w)
              exact hvw ⟨x, hxW, hsub.trans hx⟩
            · rfl
          · simp only [huv, hvw, ↓reduceDIte]
            split_ifs with huvw
            · exfalso
              obtain ⟨x, hxW, hx⟩ := huvw
              have hsub : (u * v).IsSubword (u * (v * w)) := by
                rw [← mul_assoc]; exact CommWord.IsSubword.left_of_mul (u * v) w
              exact huv ⟨x, hxW, hsub.trans hx⟩
            · rfl
          · simp [huv, hvw]

/-- Explicit formula for the product of two word elements in `FlatCommWordSemiring W`. -/
theorem mul_word_word (u v : CommWord α) (hu : u ∈ commWordSubwords W)
    (hv : v ∈ commWordSubwords W) :
    word u hu * word v hv =
      @dite _ (u * v ∈ commWordSubwords W) (Classical.propDecidable _)
        (fun huv ↦ word (u * v) huv) (fun _ ↦ 0) := rfl

/-- When `u * v ∈ commWordSubwords W`, multiplying `word u hu` and `word v hv` yields
`word (u * v) huv`. -/
theorem mul_word_word_of_mem {u v : CommWord α} (hu : u ∈ commWordSubwords W)
    (hv : v ∈ commWordSubwords W) (huv : u * v ∈ commWordSubwords W) :
    word u hu * word v hv = word (u * v) huv := by
  classical simp [mul_word_word, huv]

/-- When `u * v ∉ commWordSubwords W`, multiplying `word u hu` and `word v hv` yields `0`. -/
theorem mul_word_word_of_notMem {u v : CommWord α} (hu : u ∈ commWordSubwords W)
    (hv : v ∈ commWordSubwords W) (huv : u * v ∉ commWordSubwords W) :
    word u hu * word v hv = 0 := by
  classical simp [mul_word_word, huv]

/-- Noncomputable `CommSemigroup` instance on `FlatCommWordSemiring W`. -/
noncomputable instance instCommSemigroup : CommSemigroup (FlatCommWordSemiring W) where
  mul := mulOp
  mul_assoc := mul_assoc
  mul_comm a b := by
    cases a with
    | zero => exact (zero_mul b).trans (mul_zero b).symm
    | word u hu =>
      cases b with
      | zero => exact (mul_zero _).trans (zero_mul _).symm
      | word v hv =>
        by_cases huv : u * v ∈ commWordSubwords W
        · have hvu : v * u ∈ commWordSubwords W := mul_comm u v ▸ huv
          rw [mul_word_word_of_mem hu hv huv, mul_word_word_of_mem hv hu hvu, word_inj]
          exact mul_comm u v
        · have hvu : v * u ∉ commWordSubwords W := fun h ↦ huv (mul_comm v u ▸ h)
          rw [mul_word_word_of_notMem hu hv huv, mul_word_word_of_notMem hv hu hvu]

/-- Left `0`-cancellation for multiplication in `FlatCommWordSemiring W`. -/
theorem mul_left_cancel_of_ne_zero {a b c : FlatCommWordSemiring W}
    (heq : a * b = a * c) (hne : a * b ≠ 0) : b = c := by
  classical
  cases a with
  | zero => exact (hne (zero_mul b)).elim
  | word u hu =>
    cases b with
    | zero => exact (hne (mul_zero _)).elim
    | word v hv =>
      cases c with
      | zero => exact (hne (heq.trans (mul_zero _))).elim
      | word w hw =>
        simp only [mul_word_word] at heq hne
        split_ifs at heq hne with huv huw
        · exact word_inj.mpr (mul_left_cancel (word_inj.mp heq))
        · exact (hne heq).elim

/-- Right `0`-cancellation for multiplication in `FlatCommWordSemiring W`. -/
theorem mul_right_cancel_of_ne_zero {a b c : FlatCommWordSemiring W}
    (heq : a * b = c * b) (hne : a * b ≠ 0) : a = c :=
  mul_left_cancel_of_ne_zero ((mul_comm b a).trans (heq.trans (mul_comm c b)))
    ((mul_comm b a).symm ▸ hne)

/-- Canonical `AddIdempSemiring` instance on `FlatCommWordSemiring W`. -/
noncomputable instance instAddIdempSemiring : AddIdempSemiring (FlatCommWordSemiring W) :=
  @AddIdempSemiring.ofZeroCancellative (FlatCommWordSemiring W) _ (Classical.decEq _)
    (fun _ _ _ ↦ mul_left_cancel_of_ne_zero)
    (fun _ _ _ ↦ mul_right_cancel_of_ne_zero)

/-- In `FlatCommWordSemiring W`, the sum of any two distinct elements equals `0`. -/
theorem add_eq_of_ne {a b : FlatCommWordSemiring W} (hab : a ≠ b) : a + b = 0 :=
  @ite_eq_right_of_eq_false _ _ (Classical.decEq _ a b) a 0 (eq_false hab)

/-- Adding `0` on the right in `FlatCommWordSemiring W` yields `0`. -/
@[simp] theorem add_zero_eq (a : FlatCommWordSemiring W) : a + 0 = 0 := by
  by_cases ha : a = 0
  · rw [ha, AddIdempSemiring.add_self]
  · exact add_eq_of_ne ha

/-- Adding `0` on the left in `FlatCommWordSemiring W` yields `0`. -/
@[simp] theorem zero_add_eq (a : FlatCommWordSemiring W) : 0 + a = 0 := by
  rw [add_comm, add_zero_eq]

/-- `FlatCommWordSemiring W` is nontrivial whenever `W` is nonempty. -/
theorem nontrivial_of_nonempty (hW : W.Nonempty) : Nontrivial (FlatCommWordSemiring W) := by
  obtain ⟨w, hw⟩ := hW
  exact ⟨⟨word w (subset_commWordSubwords W hw), 0, word_ne_zero w _⟩⟩

/-- `FlatCommWordSemiring W` is a flat semiring whenever `W` is nonempty. -/
theorem isFlatSemiring (hW : W.Nonempty) : IsFlatSemiring (FlatCommWordSemiring W) := by
  have _ : Nontrivial (FlatCommWordSemiring W) := nontrivial_of_nonempty hW
  exact @AddIdempSemiring.isFlatSemiring_ofZeroCancellative (FlatCommWordSemiring W) _
    (Classical.decEq _) _
    (fun _ _ _ ↦ mul_left_cancel_of_ne_zero)
    (fun _ _ _ ↦ mul_right_cancel_of_ne_zero)

/-- The `flatZero` of `FlatCommWordSemiring W` (for nonempty `W`) equals `0`. -/
theorem flatZero_eq (hW : W.Nonempty) :
    @AddIdempSemiring.flatZero (FlatCommWordSemiring W) _ (isFlatSemiring hW) = 0 := by
  have _ : Nontrivial (FlatCommWordSemiring W) := nontrivial_of_nonempty hW
  exact @AddIdempSemiring.flatZero_ofZeroCancellative (FlatCommWordSemiring W) _
    (Classical.decEq _) _
    (fun _ _ _ ↦ mul_left_cancel_of_ne_zero)
    (fun _ _ _ ↦ mul_right_cancel_of_ne_zero)

/-- Every singleton commutative word flat semiring `FlatCommWordSemiring {w}` is nontrivial. -/
instance instNontrivialSingleton (w : CommWord α) :
    Nontrivial (FlatCommWordSemiring ({w} : Set (CommWord α))) :=
  nontrivial_of_nonempty (Set.singleton_nonempty w)

/-- Every singleton commutative word flat semiring `FlatCommWordSemiring {w}` is a flat semiring. -/
instance instIsFlatSemiringSingleton (w : CommWord α) :
    IsFlatSemiring (FlatCommWordSemiring ({w} : Set (CommWord α))) :=
  isFlatSemiring (Set.singleton_nonempty w)

/-- On `FlatCommWordSemiring {w}`, `AddIdempSemiring.flatZero` equals `0`. -/
@[simp] theorem flatZero_singleton (w : CommWord α) :
    AddIdempSemiring.flatZero (FlatCommWordSemiring ({w} : Set (CommWord α))) = 0 :=
  flatZero_eq (Set.singleton_nonempty w)

/-- For any commutative word `w : CommWord α`, the element `word w _` is a root of the singleton
commutative word flat semiring `FlatCommWordSemiring {w}`. -/
theorem isRoot_word_singleton (w : CommWord α) :
    AddIdempSemiring.IsRoot
      (word w (subset_commWordSubwords ({w} : Set (CommWord α)) rfl)) := by
  rw [AddIdempSemiring.isRoot_def, flatZero_singleton]
  refine ⟨word_ne_zero w _, fun s hs ↦ ?_⟩
  cases s with
  | zero => exact (hs rfl).elim
  | word u hu =>
    have huw : u.IsSubword w := by
      obtain ⟨w', hw', hsub⟩ := hu
      rwa [Set.mem_singleton_iff.mp hw'] at hsub
    rw [AddIdempSemiring.divides_def]
    rcases huw.eq_or_exists_mul_right with rfl | ⟨v, huv⟩
    · exact Or.inl rfl
    · have hv : v ∈ commWordSubwords ({w} : Set (CommWord α)) :=
        ⟨w, rfl, huv ▸ CommWord.IsSubword.right_of_mul u v⟩
      have hmem : u * v ∈ commWordSubwords ({w} : Set (CommWord α)) :=
        huv ▸ subset_commWordSubwords _ rfl
      refine Or.inr (Or.inr (Or.inl ⟨word v hv, ?_⟩))
      rw [mul_word_word_of_mem hu hv hmem, word_inj]
      exact huv

/-- Every commutative word flat semiring `FlatCommWordSemiring W` satisfies the multiplicative
commutativity identity `x₀ * x₁ ≈ x₁ * x₀`. -/
theorem satisfiesEquation_mul_comm (W : Set (CommWord α)) :
    SatisfiesEquation (FlatCommWordSemiring W)
      (AddIdempSemiring.mulTerm (.var (0 : Fin 2)) (.var (1 : Fin 2)))
      (AddIdempSemiring.mulTerm (.var (1 : Fin 2)) (.var (0 : Fin 2))) := by
  rw [satisfiesEquation_iff]
  intro v
  simp only [AddIdempSemiring.realize_mulTerm, Term.realize_var]
  exact mul_comm (v 0) (v 1)

/-- For any `W' ⊆ commWordSubwords W`, there is a surjective `addIdempSemiring`-homomorphism
`S_c(W) → S_c(W')` collapsing commutative subwords outside `commWordSubwords W'` to `0`. -/
noncomputable def projOfSubset {W' : Set (CommWord α)} (hsub : W' ⊆ commWordSubwords W) :
    FlatCommWordSemiring W →[addIdempSemiring] FlatCommWordSemiring W' := by
  classical
  let f : FlatCommWordSemiring W → FlatCommWordSemiring W'
    | .zero => .zero
    | .word u _ => if hu' : u ∈ commWordSubwords W' then .word u hu' else .zero
  refine AddIdempSemiring.mkHom f ?_ ?_
  · intro a b
    by_cases hab : a = b
    · subst hab; rw [AddIdempSemiring.add_self, AddIdempSemiring.add_self]
    · rw [add_eq_of_ne hab]
      change (0 : FlatCommWordSemiring W') = f a + f b
      cases a with
      | zero =>
        cases b with
        | zero => exact (hab rfl).elim
        | word v _ =>
          simp only [f]
          split_ifs with hv'
          · exact (add_eq_of_ne (zero_ne_word v hv')).symm
          · exact (AddIdempSemiring.add_self (0 : FlatCommWordSemiring W')).symm
      | word u _ =>
        cases b with
        | zero =>
          simp only [f]
          split_ifs with hu'
          · exact (add_eq_of_ne (word_ne_zero u hu')).symm
          · exact (AddIdempSemiring.add_self (0 : FlatCommWordSemiring W')).symm
        | word v _ =>
          have huv : u ≠ v := fun h ↦ hab (word_inj.mpr h)
          simp only [f]
          by_cases hu' : u ∈ commWordSubwords W' <;> by_cases hv' : v ∈ commWordSubwords W'
          · simp only [hu', hv', ↓reduceDIte]
            exact (add_eq_of_ne fun h ↦ huv (word_inj.mp h)).symm
          · simp only [hu', hv', ↓reduceDIte]
            exact (add_eq_of_ne (word_ne_zero u hu')).symm
          · simp only [hu', hv', ↓reduceDIte]
            exact (add_eq_of_ne (zero_ne_word v hv')).symm
          · simp only [hu', hv', ↓reduceDIte]
            exact (AddIdempSemiring.add_self (0 : FlatCommWordSemiring W')).symm
  · intro a b
    have hsub' : commWordSubwords W' ⊆ commWordSubwords W := by
      rw [← commWordSubwords_idem W]
      exact commWordSubwords_mono hsub
    cases a with
    | zero => cases b <;> rfl
    | word u hu =>
      cases b with
      | zero =>
        change (0 : FlatCommWordSemiring W') = f (word u hu) * 0
        rw [mul_zero]
      | word v hv =>
        by_cases huv' : u * v ∈ commWordSubwords W'
        · have huv : u * v ∈ commWordSubwords W := hsub' huv'
          obtain ⟨w, hw, hx⟩ := huv'
          have hu' : u ∈ commWordSubwords W' :=
            ⟨w, hw, (CommWord.IsSubword.left_of_mul u v).trans hx⟩
          have hv' : v ∈ commWordSubwords W' :=
            ⟨w, hw, (CommWord.IsSubword.right_of_mul u v).trans hx⟩
          have huv'_mem : u * v ∈ commWordSubwords W' := ⟨w, hw, hx⟩
          rw [mul_word_word_of_mem hu hv huv]
          change (if h : u * v ∈ commWordSubwords W' then word (u * v) h else 0) =
            (if h : u ∈ commWordSubwords W' then word u h else 0) *
              (if h : v ∈ commWordSubwords W' then word v h else 0)
          simp only [huv'_mem, hu', hv', ↓reduceDIte]
          exact (mul_word_word_of_mem hu' hv' huv'_mem).symm
        · by_cases huv : u * v ∈ commWordSubwords W
          · rw [mul_word_word_of_mem hu hv huv]
            change (if h : u * v ∈ commWordSubwords W' then word (u * v) h else 0) =
              (if h : u ∈ commWordSubwords W' then word u h else 0) *
                (if h : v ∈ commWordSubwords W' then word v h else 0)
            simp only [huv', ↓reduceDIte]
            split_ifs with hu' hv'
            · exact (mul_word_word_of_notMem hu' hv' huv').symm
            · exact (mul_zero _).symm
            · exact (zero_mul _).symm
            · exact (zero_mul _).symm
          · rw [mul_word_word_of_notMem hu hv huv]
            change (0 : FlatCommWordSemiring W') =
              (if h : u ∈ commWordSubwords W' then word u h else 0) *
                (if h : v ∈ commWordSubwords W' then word v h else 0)
            split_ifs with hu' hv'
            · exact (mul_word_word_of_notMem hu' hv' huv').symm
            · exact (mul_zero _).symm
            · exact (zero_mul _).symm
            · exact (zero_mul _).symm

/-- The canonical projection `projOfSubset hsub : S_c(W) → S_c(W')` is surjective. -/
theorem projOfSubset_surjective {W' : Set (CommWord α)} (hsub : W' ⊆ commWordSubwords W) :
    Function.Surjective (projOfSubset hsub) := by
  classical
  have hsub' : commWordSubwords W' ⊆ commWordSubwords W := by
    rw [← commWordSubwords_idem W]
    exact commWordSubwords_mono hsub
  intro y
  cases y with
  | zero => exact ⟨0, rfl⟩
  | word u hu =>
    refine ⟨word u (hsub' hu), ?_⟩
    change (if h : u ∈ commWordSubwords W' then word u h else 0) = word u hu
    simp [hu]

/-- Subdirect embedding of `S_c(W)` into `∏ w ∈ W, S_c({w})`. -/
noncomputable def subdirectEmbedding (W : Set (CommWord α)) :
    FlatCommWordSemiring W ↪[addIdempSemiring]
      ∀ w : W, FlatCommWordSemiring ({w.val} : Set (CommWord α)) :=
  { toFun := fun a w ↦ projOfSubset (Set.singleton_subset_iff.mpr
      (subset_commWordSubwords W w.property)) a
    inj' := by
      classical
      intro a b hab
      cases a with
      | zero =>
        cases b with
        | zero => rfl
        | word v hv =>
          obtain ⟨w, hw, hvw⟩ := hv
          have h := congrFun hab ⟨w, hw⟩
          have hmem : v ∈ commWordSubwords ({w} : Set (CommWord α)) := ⟨w, rfl, hvw⟩
          change (0 : FlatCommWordSemiring ({w} : Set (CommWord α))) =
            (if h : v ∈ commWordSubwords ({w} : Set (CommWord α)) then word v h else 0) at h
          simp [hmem] at h
      | word u hu =>
        cases b with
        | zero =>
          obtain ⟨w, hw, huw⟩ := hu
          have h := congrFun hab ⟨w, hw⟩
          have hmem : u ∈ commWordSubwords ({w} : Set (CommWord α)) := ⟨w, rfl, huw⟩
          change (if h : u ∈ commWordSubwords ({w} : Set (CommWord α)) then word u h else 0) =
            (0 : FlatCommWordSemiring ({w} : Set (CommWord α))) at h
          simp [hmem] at h
        | word v _ =>
          obtain ⟨w, hw, huw⟩ := hu
          have h := congrFun hab ⟨w, hw⟩
          have hmem : u ∈ commWordSubwords ({w} : Set (CommWord α)) := ⟨w, rfl, huw⟩
          change (if h : u ∈ commWordSubwords ({w} : Set (CommWord α)) then word u h else 0) =
            (if h : v ∈ commWordSubwords ({w} : Set (CommWord α)) then word v h else 0) at h
          simp only [hmem, ↓reduceDIte] at h
          split_ifs at h
          exact word_inj.mpr (word_inj.mp h)
    map_fun' := fun {_} f xs ↦ funext fun w ↦
      (projOfSubset (Set.singleton_subset_iff.mpr
          (subset_commWordSubwords W w.property))).map_fun f xs
    map_rel' := fun {_} r _ ↦ Empty.elim r }

end FlatCommWordSemiring

/-! ### The Eight-Element Commutative Flat Semiring `S_c(abc)` (`AddIdempSemiring.ScABC`) -/

/-- The three-letter commutative word `abc` over `Fin 3`, namely `{0, 1, 2}`. -/
def abcCommWord : CommWord (Fin 3) :=
  CommWord.of 0 * CommWord.of 1 * CommWord.of 2

/-- Definitional equality for `abcCommWord`. -/
theorem abcCommWord_def :
    abcCommWord = CommWord.of 0 * CommWord.of 1 * CommWord.of 2 := rfl

/-- The underlying multiset of `abcCommWord` coincides with `(Finset.univ : Finset (Fin 3)).val`. -/
theorem toMultiset_abcCommWord :
    abcCommWord.toMultiset = (Finset.univ : Finset (Fin 3)).val := by
  ext x
  fin_cases x <;> decide

/-- The multiset of `abcCommWord` is duplicate-free. -/
theorem nodup_toMultiset_abcCommWord : abcCommWord.toMultiset.Nodup := by
  rw [toMultiset_abcCommWord]
  exact Finset.nodup _

/-- The multiset cardinality of `abcCommWord` is `3`. -/
@[simp] theorem card_toMultiset_abcCommWord : Multiset.card abcCommWord.toMultiset = 3 := by
  rw [toMultiset_abcCommWord]; decide

/-- The eight-element commutative word flat semiring `S_c(abc)` generated by `abcCommWord`. -/
def ScABC : Type :=
  FlatCommWordSemiring ({abcCommWord} : Set (CommWord (Fin 3)))

/-- Definitional equality for `ScABC`. -/
theorem scABC_def :
    ScABC = FlatCommWordSemiring ({abcCommWord} : Set (CommWord (Fin 3))) := rfl

namespace ScABC

/-- `Zero` instance on `ScABC`. -/
instance instZero : Zero ScABC := FlatCommWordSemiring.instZero

/-- Noncomputable `SemigroupWithZero` instance on `ScABC`. -/
noncomputable instance instSemigroupWithZero : SemigroupWithZero ScABC :=
  FlatCommWordSemiring.instSemigroupWithZero

/-- Noncomputable `CommSemigroup` instance on `ScABC`. -/
noncomputable instance instCommSemigroup : CommSemigroup ScABC :=
  FlatCommWordSemiring.instCommSemigroup

/-- Noncomputable `AddIdempSemiring` instance on `ScABC`. -/
noncomputable instance instAddIdempSemiring : AddIdempSemiring ScABC :=
  FlatCommWordSemiring.instAddIdempSemiring

/-- `Nontrivial` instance on `ScABC`. -/
instance instNontrivial : Nontrivial ScABC :=
  FlatCommWordSemiring.instNontrivialSingleton abcCommWord

/-- `IsFlatSemiring` instance on `ScABC`. -/
instance instIsFlatSemiring : IsFlatSemiring ScABC :=
  FlatCommWordSemiring.instIsFlatSemiringSingleton abcCommWord

/-- On `ScABC`, `AddIdempSemiring.flatZero` coincides with `0`. -/
@[simp] theorem flatZero_eq : flatZero ScABC = (0 : ScABC) :=
  FlatCommWordSemiring.flatZero_singleton abcCommWord

/-- Distinct elements of `ScABC` add to `0`. -/
theorem add_eq_zero_of_ne {x y : ScABC} (hxy : x ≠ y) : x + y = 0 :=
  FlatCommWordSemiring.add_eq_of_ne hxy

/-- Adding `0` on the right in `ScABC` yields `0`. -/
@[simp] theorem add_zero_eq (x : ScABC) : x + 0 = 0 := FlatCommWordSemiring.add_zero_eq x

/-- Adding `0` on the left in `ScABC` yields `0`. -/
@[simp] theorem zero_add_eq (x : ScABC) : 0 + x = 0 := FlatCommWordSemiring.zero_add_eq x

/-- Construct the nonzero element of `ScABC` corresponding to a nonempty subset
`s : Finset (Fin 3)`. -/
def ofFinset (s : Finset (Fin 3)) (hs : s.Nonempty) : ScABC :=
  FlatCommWordSemiring.word
    ⟨s.val, by
      obtain ⟨a, ha⟩ := hs
      intro h
      exact Multiset.notMem_zero a (h ▸ Finset.mem_val.mpr ha)⟩
    ⟨abcCommWord, rfl, by
      rw [CommWord.isSubword_iff, toMultiset_abcCommWord]
      exact Finset.val_le_iff.mpr (Finset.subset_univ s)⟩

/-- Definitional characterization of `ScABC.ofFinset`. -/
theorem ofFinset_def (s : Finset (Fin 3)) (hs : s.Nonempty) :
    ∃ (hne : s.val ≠ 0)
      (hmem : (⟨s.val, hne⟩ : CommWord (Fin 3)) ∈
        commWordSubwords ({abcCommWord} : Set (CommWord (Fin 3)))),
      ofFinset s hs = FlatCommWordSemiring.word ⟨s.val, hne⟩ hmem :=
  ⟨_, _, rfl⟩

/-- `ScABC.ofFinset s hs` is nonzero. -/
@[simp] theorem ofFinset_ne_zero (s : Finset (Fin 3)) (hs : s.Nonempty) : ofFinset s hs ≠ 0 :=
  FlatCommWordSemiring.word_ne_zero _ _

/-- `0` never equals `ScABC.ofFinset s hs`. -/
@[simp] theorem zero_ne_ofFinset (s : Finset (Fin 3)) (hs : s.Nonempty) : 0 ≠ ofFinset s hs :=
  FlatCommWordSemiring.zero_ne_word _ _

/-- `ScABC.ofFinset` is injective in its subset argument. -/
@[simp, grind =] theorem ofFinset_inj {s t : Finset (Fin 3)} {hs : s.Nonempty} {ht : t.Nonempty} :
    ofFinset s hs = ofFinset t ht ↔ s = t :=
  FlatCommWordSemiring.word_inj.trans (CommWord.ext_iff.trans Finset.val_inj)

/-- The full three-letter word element `abc` in `ScABC`. -/
def abc : ScABC :=
  FlatCommWordSemiring.word abcCommWord
    (subset_commWordSubwords ({abcCommWord} : Set (CommWord (Fin 3))) rfl)

/-- Definitional equality for `ScABC.abc`. -/
theorem abc_def :
    abc = FlatCommWordSemiring.word abcCommWord
      (subset_commWordSubwords ({abcCommWord} : Set (CommWord (Fin 3))) rfl) := rfl

/-- `ScABC.abc` coincides with `ScABC.ofFinset Finset.univ _`. -/
theorem abc_eq_ofFinset_univ : abc = ofFinset Finset.univ Finset.univ_nonempty :=
  FlatCommWordSemiring.word_inj.mpr (CommWord.ext toMultiset_abcCommWord)

/-- The element `ScABC.abc` is a root of the flat semiring `ScABC`. -/
theorem isRoot_abc : IsRoot abc :=
  FlatCommWordSemiring.isRoot_word_singleton abcCommWord

end ScABC

/-- Explicit equivalence between `ScABC` and `Option {s : Finset (Fin 3) // s.Nonempty}`, sending
`0` to `none` and each nonempty commutative subword of `abc` to its underlying subset of
`Fin 3`. -/
noncomputable def scABCEquivOption : ScABC ≃ Option {s : Finset (Fin 3) // s.Nonempty} where
  toFun x :=
    match x with
    | .zero => none
    | .word u _ =>
        some ⟨u.toMultiset.toFinset, by
          obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero u.ne_zero
          exact ⟨a, Multiset.mem_toFinset.mpr ha⟩⟩
  invFun o :=
    match o with
    | none => 0
    | some p => ScABC.ofFinset p.val p.property
  left_inv x :=
    match x with
    | .zero => rfl
    | .word u hu => by
      have ⟨w, hw, hsub⟩ := hu
      rw [Set.mem_singleton_iff.mp hw] at hsub
      have hnodup : u.toMultiset.Nodup :=
        Multiset.nodup_of_le hsub nodup_toMultiset_abcCommWord
      obtain ⟨hne, hmem, heq⟩ := ScABC.ofFinset_def u.toMultiset.toFinset
        (by
          obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero u.ne_zero
          exact ⟨a, Multiset.mem_toFinset.mpr ha⟩)
      exact heq.trans <| FlatCommWordSemiring.word_inj.mpr <| CommWord.ext <|
        (Multiset.toFinset_val u.toMultiset).trans (Multiset.dedup_eq_self.mpr hnodup)
  right_inv o :=
    match o with
    | none => rfl
    | some ⟨s, hs⟩ => by
      dsimp only [ScABC.ofFinset]
      congr 1
      apply Subtype.ext
      ext a
      simp

/-- Definitional characterization of `scABCEquivOption.symm`. -/
theorem scABCEquivOption_symm_def (o : Option {s : Finset (Fin 3) // s.Nonempty}) :
    scABCEquivOption.symm o =
      match o with
      | none => 0
      | some p => ScABC.ofFinset p.val p.property := rfl

/-- `scABCEquivOption` sends `0` to `none`. -/
@[simp, grind =] theorem scABCEquivOption_zero : scABCEquivOption (0 : ScABC) = none := rfl

/-- `scABCEquivOption.symm` sends `none` to `0`. -/
@[simp, grind =] theorem scABCEquivOption_symm_none : scABCEquivOption.symm none = (0 : ScABC) :=
  rfl

/-- `scABCEquivOption.symm` sends `some p` to `ScABC.ofFinset p.1 p.2`. -/
@[simp, grind =] theorem scABCEquivOption_symm_some (p : {s : Finset (Fin 3) // s.Nonempty}) :
    scABCEquivOption.symm (some p) = ScABC.ofFinset p.val p.property := rfl

/-- `scABCEquivOption` sends `ScABC.ofFinset s hs` to `some ⟨s, hs⟩`. -/
@[simp, grind =] theorem scABCEquivOption_ofFinset (s : Finset (Fin 3)) (hs : s.Nonempty) :
    scABCEquivOption (ScABC.ofFinset s hs) = some ⟨s, hs⟩ :=
  scABCEquivOption.apply_symm_apply (some ⟨s, hs⟩)

namespace ScABC

/-- `DecidableEq` instance on `ScABC` transported along `scABCEquivOption`. -/
noncomputable instance instDecidableEq : DecidableEq ScABC := scABCEquivOption.decidableEq

/-- `Fintype` instance on `ScABC` transported along `scABCEquivOption`. -/
noncomputable instance instFintype : Fintype ScABC := Fintype.ofEquiv _ scABCEquivOption.symm

/-- Every element of `ScABC` is either `0` or `ScABC.ofFinset s hs` for a nonempty subset
`s : Finset (Fin 3)`. -/
theorem eq_zero_or_exists_ofFinset (x : ScABC) :
    x = 0 ∨ ∃ (s : Finset (Fin 3)) (hs : s.Nonempty), x = ofFinset s hs := by
  rcases h : scABCEquivOption x with _ | ⟨s, hs⟩
  · exact Or.inl (scABCEquivOption.injective (h.trans scABCEquivOption_zero.symm))
  · exact Or.inr ⟨s, hs, scABCEquivOption.injective (h.trans (scABCEquivOption_ofFinset s hs).symm)⟩

/-- Product of two nonempty-subset elements in `ScABC`: if `s` and `t` are disjoint, their product
is `ofFinset (s ∪ t) _`; otherwise it equals `0`. -/
@[simp, grind =]
theorem ofFinset_mul_ofFinset (s t : Finset (Fin 3)) (hs : s.Nonempty) (ht : t.Nonempty) :
    ofFinset s hs * ofFinset t ht =
      if Disjoint s t then ofFinset (s ∪ t) (hs.mono Finset.subset_union_left) else 0 := by
  obtain ⟨hnes, hu, heqs⟩ := ofFinset_def s hs
  obtain ⟨hnet, hv, heqt⟩ := ofFinset_def t ht
  let u : CommWord (Fin 3) := ⟨s.val, hnes⟩
  let v : CommWord (Fin 3) := ⟨t.val, hnet⟩
  by_cases hdisj : Disjoint s t
  · simp only [hdisj, ↓reduceIte]
    have hval_union : (s ∪ t).val = s.val + t.val := by
      have hnd : (s.val + t.val).Nodup :=
        Multiset.nodup_add.mpr ⟨s.nodup, t.nodup, Finset.disjoint_val.mpr hdisj⟩
      refine (Multiset.Nodup.ext (s ∪ t).nodup hnd).mpr fun x ↦ ?_
      simp [Finset.mem_val]
    have huv : u * v ∈ commWordSubwords ({abcCommWord} : Set (CommWord (Fin 3))) :=
      ⟨abcCommWord, rfl, by
        rw [CommWord.isSubword_iff, CommWord.toMultiset_mul, toMultiset_abcCommWord, ← hval_union]
        exact Finset.val_le_iff.mpr (Finset.subset_univ _)⟩
    obtain ⟨_, _, hequ⟩ := ofFinset_def (s ∪ t) (hs.mono Finset.subset_union_left)
    rw [heqs, heqt, hequ]
    change FlatCommWordSemiring.word u hu * FlatCommWordSemiring.word v hv = _
    rw [FlatCommWordSemiring.mul_word_word_of_mem hu hv huv, FlatCommWordSemiring.word_inj]
    exact CommWord.ext hval_union.symm
  · simp only [hdisj, ↓reduceIte]
    have huv : u * v ∉ commWordSubwords ({abcCommWord} : Set (CommWord (Fin 3))) := by
      rintro ⟨w, hw, hsub⟩
      rw [Set.mem_singleton_iff.mp hw, CommWord.isSubword_iff, CommWord.toMultiset_mul,
        toMultiset_abcCommWord] at hsub
      obtain ⟨x, hxs, hxt⟩ := Finset.not_disjoint_iff.mp hdisj
      have hcnt_le : Multiset.count x (s.val + t.val) ≤
          Multiset.count x (Finset.univ : Finset (Fin 3)).val :=
        Multiset.le_iff_count.mp hsub x
      have hcnt_univ : Multiset.count x (Finset.univ : Finset (Fin 3)).val ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp (Finset.nodup _) x
      have hxs1 : 1 ≤ Multiset.count x s.val := Multiset.one_le_count_iff_mem.mpr hxs
      have hxt1 : 1 ≤ Multiset.count x t.val := Multiset.one_le_count_iff_mem.mpr hxt
      rw [Multiset.count_add] at hcnt_le
      omega
    rw [heqs, heqt]
    exact FlatCommWordSemiring.mul_word_word_of_notMem hu hv huv

/-- Product of `ofFinset s hs` and `ofFinset t ht` when `Disjoint s t`. -/
theorem ofFinset_mul_ofFinset_of_disjoint {s t : Finset (Fin 3)} (hs : s.Nonempty)
    (ht : t.Nonempty) (h : Disjoint s t) :
    ofFinset s hs * ofFinset t ht = ofFinset (s ∪ t) (hs.mono Finset.subset_union_left) := by
  simp only [ofFinset_mul_ofFinset, h, ↓reduceIte]

/-- Product of `ofFinset s hs` and `ofFinset t ht` when `¬ Disjoint s t`. -/
theorem ofFinset_mul_ofFinset_of_not_disjoint {s t : Finset (Fin 3)} (hs : s.Nonempty)
    (ht : t.Nonempty) (h : ¬ Disjoint s t) :
    ofFinset s hs * ofFinset t ht = 0 := by
  simp only [ofFinset_mul_ofFinset, h, ↓reduceIte]

/-- Every element of `ScABC` squares to `0` (`S_c(abc)` satisfies `x^2 ≈ 0`). -/
@[simp]
theorem mul_self_eq_zero (x : ScABC) : x * x = 0 := by
  rcases eq_zero_or_exists_ofFinset x with rfl | ⟨s, hs, rfl⟩
  · exact zero_mul 0
  · refine ofFinset_mul_ofFinset_of_not_disjoint hs hs fun hd ↦ ?_
    obtain ⟨a, ha⟩ := hs
    exact Finset.disjoint_left.mp hd ha ha

/-- Every product of four elements in `ScABC` equals `0` (`S_c(abc)` is `4`-nilpotent). -/
@[simp]
theorem mul_four_eq_zero (x₁ x₂ x₃ x₄ : ScABC) : x₁ * x₂ * x₃ * x₄ = 0 := by
  rcases eq_zero_or_exists_ofFinset x₁ with rfl | ⟨s₁, hs₁, rfl⟩
  · simp only [zero_mul]
  rcases eq_zero_or_exists_ofFinset x₂ with rfl | ⟨s₂, hs₂, rfl⟩
  · simp only [mul_zero, zero_mul]
  rcases eq_zero_or_exists_ofFinset x₃ with rfl | ⟨s₃, hs₃, rfl⟩
  · simp only [mul_zero, zero_mul]
  rcases eq_zero_or_exists_ofFinset x₄ with rfl | ⟨s₄, hs₄, rfl⟩
  · simp only [mul_zero]
  by_cases h12 : Disjoint s₁ s₂
  · rw [ofFinset_mul_ofFinset_of_disjoint hs₁ hs₂ h12]
    by_cases h123 : Disjoint (s₁ ∪ s₂) s₃
    · rw [ofFinset_mul_ofFinset_of_disjoint _ hs₃ h123]
      by_cases h1234 : Disjoint (s₁ ∪ s₂ ∪ s₃) s₄
      · exfalso
        have hc1 : 1 ≤ s₁.card := Finset.card_pos.mpr hs₁
        have hc2 : 1 ≤ s₂.card := Finset.card_pos.mpr hs₂
        have hc3 : 1 ≤ s₃.card := Finset.card_pos.mpr hs₃
        have hc4 : 1 ≤ s₄.card := Finset.card_pos.mpr hs₄
        have hu12 : (s₁ ∪ s₂).card = s₁.card + s₂.card := Finset.card_union_of_disjoint h12
        have hu123 : (s₁ ∪ s₂ ∪ s₃).card = (s₁ ∪ s₂).card + s₃.card :=
          Finset.card_union_of_disjoint h123
        have hu1234 : (s₁ ∪ s₂ ∪ s₃ ∪ s₄).card = (s₁ ∪ s₂ ∪ s₃).card + s₄.card :=
          Finset.card_union_of_disjoint h1234
        have hle : (s₁ ∪ s₂ ∪ s₃ ∪ s₄).card ≤ 3 := by
          simpa using Finset.card_le_univ (s₁ ∪ s₂ ∪ s₃ ∪ s₄)
        omega
      · exact ofFinset_mul_ofFinset_of_not_disjoint _ hs₄ h1234
    · rw [ofFinset_mul_ofFinset_of_not_disjoint _ hs₃ h123, zero_mul]
  · rw [ofFinset_mul_ofFinset_of_not_disjoint hs₁ hs₂ h12, zero_mul, zero_mul]

/-- `ScABC` is `4`-nilpotent in the sense of `AddIdempSemiring.IsNilpotentOf`. -/
theorem isNilpotentOf_four : IsNilpotentOf ScABC 4 := by
  rw [isNilpotentOf_def]
  refine ⟨by omega, fun l hl hlen ↦ ?_⟩
  rcases l with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | _⟩⟩⟩⟩
  · exact (hl rfl).elim
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · rw [listProd_cons_cons, listProd_cons_cons, listProd_cons_cons, listProd_singleton,
      flatZero_eq, ← mul_assoc, ← mul_assoc]
    exact mul_four_eq_zero x₁ x₂ x₃ x₄
  · simp at hlen

/-- `ScABC` is a nilpotent flat semiring. -/
theorem isNilpotent : IsNilpotent ScABC := ⟨4, isNilpotentOf_four⟩

end ScABC

/-- The eight-element commutative word flat semiring `ScABC` has cardinality `8`
(the `7` nonempty subsets of `Fin 3` together with `0`). -/
@[simp]
theorem card_scABC : Fintype.card ScABC = 8 := by
  rw [Fintype.card_congr scABCEquivOption]
  decide

/-! ### Equational Separation Witness (`S_c(abc)` vs `S(ab)`) -/

/-- `ScABC` satisfies the multiplicative commutativity identity `x₀ * x₁ ≈ x₁ * x₀`. -/
theorem satisfiesEquation_scABC_mul_comm :
    SatisfiesEquation ScABC
      (mulTerm (.var (0 : Fin 2)) (.var (1 : Fin 2)))
      (mulTerm (.var (1 : Fin 2)) (.var (0 : Fin 2))) :=
  FlatCommWordSemiring.satisfiesEquation_mul_comm ({abcCommWord} : Set (CommWord (Fin 3)))

/-- The noncommutative word flat semiring `S(ab)` over `Fin 2` refutes `x₀ * x₁ ≈ x₁ * x₀`
(since `a * b = ab ≠ 0` while `b * a = 0`). -/
theorem not_satisfiesEquation_flatWordSemiring_ab_mul_comm :
    ¬ SatisfiesEquation
        (FlatWordSemiring
          ({FreeSemigroup.of (0 : Fin 2) * FreeSemigroup.of 1} : Set (FreeSemigroup (Fin 2))))
        (mulTerm (.var (0 : Fin 2)) (.var (1 : Fin 2)))
        (mulTerm (.var (1 : Fin 2)) (.var (0 : Fin 2))) := by
  intro hcomm
  let ab : FreeSemigroup (Fin 2) := FreeSemigroup.of 0 * FreeSemigroup.of 1
  let W : Set (FreeSemigroup (Fin 2)) := {ab}
  have ha : FreeSemigroup.of 0 ∈ wordSubwords W :=
    ⟨ab, rfl, FreeSemigroup.IsSubword.left_of_mul _ _⟩
  have hb : FreeSemigroup.of 1 ∈ wordSubwords W :=
    ⟨ab, rfl, FreeSemigroup.IsSubword.right_of_mul _ _⟩
  have hab : FreeSemigroup.of 0 * FreeSemigroup.of 1 ∈ wordSubwords W :=
    subset_wordSubwords W rfl
  have hba : FreeSemigroup.of 1 * FreeSemigroup.of 0 ∉ wordSubwords W := by
    rintro ⟨w, hw, hsub⟩
    rw [Set.mem_singleton_iff.mp hw, FreeSemigroup.isSubword_iff] at hsub
    have hsub' : [(1 : Fin 2), 0] <:+: [(0 : Fin 2), 1] := by
      simpa [ab, FreeSemigroup.toList_mul, FreeSemigroup.toList_of] using hsub
    revert hsub'
    decide
  let v : Fin 2 → FlatWordSemiring W :=
    ![FlatWordSemiring.word (FreeSemigroup.of 0) ha, FlatWordSemiring.word (FreeSemigroup.of 1) hb]
  have heval := satisfiesEquation_iff.mp hcomm v
  simp only [realize_mulTerm, Term.realize_var] at heval
  have hv0 : v 0 = FlatWordSemiring.word (FreeSemigroup.of 0) ha := rfl
  have hv1 : v 1 = FlatWordSemiring.word (FreeSemigroup.of 1) hb := rfl
  rw [hv0, hv1, FlatWordSemiring.mul_word_word_of_mem ha hb hab,
    FlatWordSemiring.mul_word_word_of_notMem hb ha hba] at heval
  exact FlatWordSemiring.word_ne_zero _ hab heval

/-- Nontrivial separation witness: `ScABC` satisfies `x₀ * x₁ ≈ x₁ * x₀`, whereas
`FlatWordSemiring {FreeSemigroup.of 0 * FreeSemigroup.of 1}` does not. -/
theorem scABC_satisfiesEquation_mul_comm_and_not_flatWordSemiring_ab :
    SatisfiesEquation ScABC
      (mulTerm (.var (0 : Fin 2)) (.var (1 : Fin 2)))
      (mulTerm (.var (1 : Fin 2)) (.var (0 : Fin 2))) ∧
    ¬ SatisfiesEquation
        (FlatWordSemiring
          ({FreeSemigroup.of (0 : Fin 2) * FreeSemigroup.of 1} : Set (FreeSemigroup (Fin 2))))
        (mulTerm (.var (0 : Fin 2)) (.var (1 : Fin 2)))
        (mulTerm (.var (1 : Fin 2)) (.var (0 : Fin 2))) :=
  ⟨satisfiesEquation_scABC_mul_comm, not_satisfiesEquation_flatWordSemiring_ab_mul_comm⟩

end AddIdempSemiring
