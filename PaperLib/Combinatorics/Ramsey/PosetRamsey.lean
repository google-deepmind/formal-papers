module

public import PaperLib.Order.Hom.PatternAvoidance
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Lattice.Nat

import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.DeriveFintype

/-!
# Induced Poset Ramsey Numbers in Boolean Lattices, Fan Posets, and Diamond Posets

Foundational infrastructure for induced poset Ramsey theory in Boolean lattices
$B_n = \mathrm{Finset}\,(\mathrm{Fin}\,n)$ and nonempty Boolean lattices
$B_n^+ = \{A \in \mathrm{Finset}\,(\mathrm{Fin}\,n) \mid A \neq \emptyset\}$, together with the
canonical fan posets $F_j$ (`Order.FanPoset j`), diamond posets $D_j$ (`Order.DiamondPoset j`),
finiteness via the multidimensional Hales–Jewett theorem, Boolean interval isomorphisms, and the
general bounded-order level-block coloring lower bound.

## Main declarations

- `Order.FanPoset`, `Order.FanPoset.le_iff`, `Order.FanPoset.lt_iff`, `Order.FanPoset.card`,
  `Order.FanPoset.isAntichain_leaves`, `Order.FanPoset.nonempty_orderEmbedding_iff`,
  `Order.FanPoset.hasPosetPattern_iff`, `Order.FanPoset.castLE`,
  `Order.FanPoset.toDiamondPoset`: canonical fan poset $F_j$ and its antichain embedding
  characterization.
- `Order.DiamondPoset`, `Order.DiamondPoset.le_iff`, `Order.DiamondPoset.lt_iff`,
  `Order.DiamondPoset.card`, `Order.DiamondPoset.isAntichain_mids`,
  `Order.DiamondPoset.nonempty_orderEmbedding_iff`, `Order.DiamondPoset.hasPosetPattern_iff`,
  `Order.DiamondPoset.castLE`, `Order.DiamondPoset.orderIsoFinsetFinTwo`,
  `Order.DiamondPoset.hasPosetPattern_two_iff_hasB2Pattern`: canonical diamond poset $D_j$,
  antichain characterization, and exact isomorphism $D_2 \simeq_o B_2$.
- `Order.HasMonoPosetCopy`, `Order.hasMonoPosetCopy_iff_hasPosetPattern`,
  `Order.IsPosetRamseyOn`, `Order.IsPosetRamsey`, `Order.IsNonemptyPosetRamsey`,
  `Order.posetRamsey`, `Order.nonemptyPosetRamsey`, `Order.posetRamseyDiag`,
  `Order.nonemptyPosetRamseyDiag`: monochromatic induced poset copies and multicolor / diagonal
  Boolean-lattice poset Ramsey predicates and numbers, with full functoriality and invariance APIs.
- `Order.principalIdealEmbedding`, `Order.nonemptyPrincipalIdealEmbedding`,
  `Order.exists_isNonemptyPosetRamsey`, `Order.exists_isPosetRamsey`,
  `Order.isPosetRamsey_posetRamsey`, `Order.posetRamsey_le_iff`, `Order.le_posetRamsey_iff`,
  `Order.isNonemptyPosetRamsey_nonemptyPosetRamsey`, `Order.nonemptyPosetRamsey_le_iff`,
  `Order.le_nonemptyPosetRamsey_iff`, `Order.posetRamsey_le_nonemptyPosetRamsey`,
  `Order.posetRamsey_of_isEmpty`, `Order.nonemptyPosetRamsey_of_isEmpty`,
  `Order.isPosetRamsey_fin_one_iff`, `Order.isNonemptyPosetRamsey_fin_one_iff`,
  `Order.posetRamsey_one_le`, `Order.nonemptyPosetRamsey_one_le`: universal Boolean embeddings,
  Hales–Jewett finiteness, threshold characterizations, and degenerate/singleton palette formulas.
- `Order.booleanIccOrderIso`, `Order.booleanIccOrderIsoFin`, `Order.booleanIccOrderEmbeddingFin`,
  `Order.not_isPosetRamsey_of_boundedOrder_patternFree`,
  `Order.mul_le_posetRamseyDiag_of_boundedOrder_patternFree`,
  `Order.mul_le_posetRamseyDiag_finset_fin`: Boolean interval isomorphism and bounded-order
  level-block coloring lower bound.
- Concrete nontrivial positive and negative witnesses, including
  `Order.posetRamseyDiag_two_fanPoset_one`, `Order.nonemptyPosetRamseyDiag_two_fanPoset_one`, and
  `Order.four_le_posetRamseyDiag_two_diamondPoset_two`.

## References

* Maria Axenovich, Christian Winter, *Poset Ramsey numbers: large Boolean lattice versus a fixed
  poset*, arXiv:2110.07648 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Order

/-! ### 1. Canonical Fan Poset and Diamond Poset -/

section FanAndDiamondPosets

/-- The canonical fan poset $F_j$ on `j + 1` elements: a `j`-element antichain of leaves
`FanPoset.leaf i` (`i : Fin j`) strictly below a unique top element `FanPoset.top`. -/
inductive FanPoset (j : ℕ) : Type
  | leaf (i : Fin j)
  | top
  deriving DecidableEq, Fintype

namespace FanPoset

/-- Partial order on `FanPoset j`: `x ≤ y ↔ x = y ∨ y = .top`. -/
instance instPartialOrder (j : ℕ) : PartialOrder (FanPoset j) where
  le x y := x = y ∨ y = .top
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | rfl
    · exact hyz
    · rcases hyz with rfl | rfl <;> exact Or.inr rfl
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | rfl
    · rfl
    · rcases hyx with rfl | rfl <;> rfl

/-- Decidability of `(· ≤ ·)` on `FanPoset j`. -/
instance instDecidableLE (j : ℕ) :
    DecidableRel (· ≤ · : FanPoset j → FanPoset j → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ y = .top))

/-- Unique top element `FanPoset.top` on `FanPoset j`. -/
instance instOrderTop (j : ℕ) : OrderTop (FanPoset j) where
  top := .top
  le_top _ := Or.inr rfl

@[grind =] lemma le_iff {j : ℕ} {x y : FanPoset j} : x ≤ y ↔ x = y ∨ y = .top := Iff.rfl

@[grind =]
lemma lt_iff {j : ℕ} {x y : FanPoset j} : x < y ↔ x ≠ .top ∧ y = .top := by
  rw [lt_iff_le_and_ne, le_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ h.elim (fun e ↦ (hne e).elim) (fun e ↦ ⟨e ▸ hne, e⟩),
    fun ⟨hx, hy⟩ ↦ ⟨Or.inr hy, hy ▸ hx⟩⟩

@[simp] lemma le_top_ctor {j : ℕ} (x : FanPoset j) : x ≤ .top := Or.inr rfl

@[simp] lemma top_le_iff {j : ℕ} {x : FanPoset j} : (.top : FanPoset j) ≤ x ↔ x = .top := by
  rw [le_iff]; exact ⟨fun h ↦ h.elim Eq.symm id, Or.inr⟩

@[simp] lemma leaf_le_leaf_iff {j : ℕ} {i k : Fin j} :
    FanPoset.leaf i ≤ FanPoset.leaf k ↔ i = k := by simp [le_iff]

lemma not_top_le_leaf {j : ℕ} (i : Fin j) :
    ¬ (FanPoset.top : FanPoset j) ≤ .leaf i := by simp [le_iff]

@[simp] lemma leaf_lt_top {j : ℕ} (i : Fin j) : FanPoset.leaf i < .top :=
  lt_iff.mpr ⟨by simp, rfl⟩

@[simp] lemma not_leaf_lt_leaf {j : ℕ} (i k : Fin j) : ¬ FanPoset.leaf i < .leaf k := by
  simp [lt_iff]

/-- Equivalence identifying `FanPoset j` with `Option (Fin j)`. -/
@[expose] def equivOption (j : ℕ) : FanPoset j ≃ Option (Fin j) where
  toFun | .leaf i => some i | .top => none
  invFun | some i => .leaf i | none => .top
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- The fan poset `FanPoset j` has cardinality `j + 1`. -/
@[simp]
theorem card (j : ℕ) : Fintype.card (FanPoset j) = j + 1 := by
  rw [Fintype.card_congr (equivOption j), Fintype.card_option, Fintype.card_fin]

/-- The leaves of `FanPoset j` form an antichain. -/
theorem isAntichain_leaves (j : ℕ) :
    IsAntichain (· ≤ ·) (Set.range (FanPoset.leaf : Fin j → FanPoset j)) := by
  rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ hne hle
  exact hne (congrArg FanPoset.leaf (leaf_le_leaf_iff.mp hle))

/-- Monotonicity order embedding `FanPoset j₁ ↪o FanPoset j₂` for `j₁ ≤ j₂`. -/
@[expose] def castLE {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : FanPoset j₁ ↪o FanPoset j₂ :=
  OrderEmbedding.ofMapLEIff (fun | .leaf i => .leaf (Fin.castLE h i) | .top => .top)
    (fun x y ↦ by cases x <;> cases y <;> simp [Fin.ext_iff])

@[simp, grind =] lemma castLE_leaf {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) (i : Fin j₁) :
    castLE h (.leaf i) = .leaf (Fin.castLE h i) := rfl

@[simp, grind =] lemma castLE_top {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : castLE h .top = .top := rfl

/-- Order embeddings `FanPoset j ↪o P` into a partial order `P` correspond to a top element `t : P`
strictly above a `j`-element antichain `A : Finset P`. -/
theorem nonempty_orderEmbedding_iff {j : ℕ} {P : Type*} [PartialOrder P] :
    Nonempty (FanPoset j ↪o P) ↔
      ∃ (t : P) (A : Finset P),
        A.card = j ∧ IsAntichain (· ≤ ·) (A : Set P) ∧ ∀ a ∈ A, a < t := by
  classical
  constructor
  · rintro ⟨f⟩
    refine ⟨f .top, Finset.univ.image (fun i : Fin j ↦ f (.leaf i)), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
        have := f.injective h; cases this; rfl), Finset.card_univ, Fintype.card_fin]
    · rintro a ha b hb hne hle
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨i, rfl⟩ := ha; obtain ⟨k, rfl⟩ := hb
      exact hne (congrArg (fun u ↦ f (.leaf u)) (leaf_le_leaf_iff.mp (f.le_iff_le.mp hle)))
    · intro a ha
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
      obtain ⟨i, rfl⟩ := ha; exact f.lt_iff_lt.mpr (leaf_lt_top i)
  · rintro ⟨t, A, hcard, hanti, hlt⟩
    let e : Fin j ≃ A := (A.equivFinOfCardEq hcard).symm
    refine ⟨OrderEmbedding.ofMapLEIff (fun | .leaf i => (e i : P) | .top => t) fun x y ↦ ?_⟩
    cases x with
    | leaf i =>
      cases y with
      | leaf k =>
        simp only [leaf_le_leaf_iff]
        refine ⟨fun hle ↦ by_contra fun hik ↦ hanti (e i).property (e k).property
          (fun h ↦ hik (e.injective (Subtype.ext h))) hle, fun h ↦ h ▸ le_rfl⟩
      | top => exact iff_of_true (hlt _ (e i).property).le (le_top_ctor _)
    | top =>
      cases y with
      | leaf k => exact iff_of_false (hlt _ (e k).property).not_ge (not_top_le_leaf k)
      | top => exact iff_of_true le_rfl le_rfl

/-- A partial order `P` contains an induced `FanPoset j`-pattern iff some element `t : P` lies
strictly above a `j`-element antichain in `P`. -/
theorem hasPosetPattern_iff {j : ℕ} {P : Type*} [PartialOrder P] :
    HasPosetPattern (FanPoset j) P ↔
      ∃ (t : P) (A : Finset P),
        A.card = j ∧ IsAntichain (· ≤ ·) (A : Set P) ∧ ∀ a ∈ A, a < t :=
  hasPosetPattern_iff_nonempty_orderEmbedding.trans nonempty_orderEmbedding_iff

end FanPoset

/-- The canonical diamond poset $D_j$ on `j + 2` elements: a `j`-element antichain
`DiamondPoset.mid i` (`i : Fin j`) strictly between a unique bottom element `DiamondPoset.bot` and
a unique top element `DiamondPoset.top`. -/
inductive DiamondPoset (j : ℕ) : Type
  | bot
  | mid (i : Fin j)
  | top
  deriving DecidableEq, Fintype

namespace DiamondPoset

/-- Partial order on `DiamondPoset j`: `x ≤ y ↔ x = y ∨ x = .bot ∨ y = .top`. -/
instance instPartialOrder (j : ℕ) : PartialOrder (DiamondPoset j) where
  le x y := x = y ∨ x = .bot ∨ y = .top
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | rfl | rfl
    · exact hyz
    · exact Or.inr (Or.inl rfl)
    · rcases hyz with rfl | h | rfl
      · exact Or.inr (Or.inr rfl)
      · cases h
      · exact Or.inr (Or.inr rfl)
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | rfl | rfl
    · rfl
    · rcases hyx with rfl | rfl | h
      · rfl
      · rfl
      · cases h
    · rcases hyx with rfl | h | h
      · rfl
      · cases h
      · exact h

/-- Decidability of `(· ≤ ·)` on `DiamondPoset j`. -/
instance instDecidableLE (j : ℕ) :
    DecidableRel (· ≤ · : DiamondPoset j → DiamondPoset j → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ x = .bot ∨ y = .top))

/-- Bounded order on `DiamondPoset j` with bottom `DiamondPoset.bot` and top `DiamondPoset.top`. -/
instance instBoundedOrder (j : ℕ) : BoundedOrder (DiamondPoset j) where
  top := .top
  le_top _ := Or.inr (Or.inr rfl)
  bot := .bot
  bot_le _ := Or.inr (Or.inl rfl)

@[grind =] lemma le_iff {j : ℕ} {x y : DiamondPoset j} :
    x ≤ y ↔ x = y ∨ x = .bot ∨ y = .top := Iff.rfl

@[grind =]
lemma lt_iff {j : ℕ} {x y : DiamondPoset j} :
    x < y ↔ x ≠ y ∧ (x = .bot ∨ y = .top) := by
  rw [lt_iff_le_and_ne, le_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ h.elim (fun e ↦ (hne e).elim) (fun h' ↦ ⟨hne, h'⟩),
    fun ⟨hne, h⟩ ↦ ⟨Or.inr h, hne⟩⟩

@[simp] lemma bot_le_ctor {j : ℕ} (x : DiamondPoset j) : .bot ≤ x := Or.inr (Or.inl rfl)

@[simp] lemma le_top_ctor {j : ℕ} (x : DiamondPoset j) : x ≤ .top := Or.inr (Or.inr rfl)

@[simp] lemma le_bot_iff {j : ℕ} {x : DiamondPoset j} :
    x ≤ (.bot : DiamondPoset j) ↔ x = .bot := by simp [le_iff]

@[simp] lemma top_le_iff {j : ℕ} {x : DiamondPoset j} :
    (.top : DiamondPoset j) ≤ x ↔ x = .top := by simp [le_iff, eq_comm]

@[simp] lemma mid_le_mid_iff {j : ℕ} {i k : Fin j} :
    DiamondPoset.mid i ≤ DiamondPoset.mid k ↔ i = k := by simp [le_iff]

@[simp] lemma bot_lt_mid {j : ℕ} (i : Fin j) : DiamondPoset.bot < .mid i :=
  lt_iff.mpr ⟨by simp, Or.inl rfl⟩

@[simp] lemma mid_lt_top {j : ℕ} (i : Fin j) : DiamondPoset.mid i < .top :=
  lt_iff.mpr ⟨by simp, Or.inr rfl⟩

@[simp] lemma bot_lt_top (j : ℕ) : (DiamondPoset.bot : DiamondPoset j) < .top :=
  lt_iff.mpr ⟨by simp, Or.inl rfl⟩

lemma not_mid_le_bot {j : ℕ} (i : Fin j) : ¬ DiamondPoset.mid i ≤ .bot := by simp [le_iff]

lemma not_top_le_mid {j : ℕ} (i : Fin j) :
    ¬ (DiamondPoset.top : DiamondPoset j) ≤ .mid i := by simp [le_iff]

lemma not_top_le_bot (j : ℕ) : ¬ (DiamondPoset.top : DiamondPoset j) ≤ .bot := by
  simp [le_iff]

/-- Equivalence identifying `DiamondPoset j` with `Fin j ⊕ Bool`. -/
@[expose] def equivSumBool (j : ℕ) : DiamondPoset j ≃ Fin j ⊕ Bool where
  toFun | .bot => Sum.inr false | .mid i => Sum.inl i | .top => Sum.inr true
  invFun | Sum.inl i => .mid i | Sum.inr false => .bot | Sum.inr true => .top
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | (_ | _) <;> rfl

/-- The diamond poset `DiamondPoset j` has cardinality `j + 2`. -/
@[simp]
theorem card (j : ℕ) : Fintype.card (DiamondPoset j) = j + 2 := by
  rw [Fintype.card_congr (equivSumBool j), Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]

/-- The middle elements of `DiamondPoset j` form an antichain. -/
theorem isAntichain_mids (j : ℕ) :
    IsAntichain (· ≤ ·) (Set.range (DiamondPoset.mid : Fin j → DiamondPoset j)) := by
  rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ hne hle
  exact hne (congrArg DiamondPoset.mid (mid_le_mid_iff.mp hle))

/-- Monotonicity order embedding `DiamondPoset j₁ ↪o DiamondPoset j₂` for `j₁ ≤ j₂`. -/
@[expose] def castLE {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : DiamondPoset j₁ ↪o DiamondPoset j₂ :=
  OrderEmbedding.ofMapLEIff
    (fun | .bot => .bot | .mid i => .mid (Fin.castLE h i) | .top => .top)
    (fun x y ↦ by cases x <;> cases y <;> simp [Fin.ext_iff])

@[simp, grind =] lemma castLE_bot {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : castLE h .bot = .bot := rfl

@[simp, grind =] lemma castLE_mid {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) (i : Fin j₁) :
    castLE h (.mid i) = .mid (Fin.castLE h i) := rfl

@[simp, grind =] lemma castLE_top {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : castLE h .top = .top := rfl

/-- Order embeddings `DiamondPoset j ↪o P` into a partial order `P` correspond to elements `b < t`
bracketing a `j`-element antichain `A : Finset P`. -/
theorem nonempty_orderEmbedding_iff {j : ℕ} {P : Type*} [PartialOrder P] :
    Nonempty (DiamondPoset j ↪o P) ↔
      ∃ (b t : P) (A : Finset P),
        b < t ∧ A.card = j ∧ IsAntichain (· ≤ ·) (A : Set P) ∧ ∀ a ∈ A, b < a ∧ a < t := by
  classical
  constructor
  · rintro ⟨f⟩
    refine ⟨f .bot, f .top, Finset.univ.image (fun i : Fin j ↦ f (.mid i)),
      f.lt_iff_lt.mpr (bot_lt_top j), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
        have := f.injective h; cases this; rfl), Finset.card_univ, Fintype.card_fin]
    · rintro a ha b hb hne hle
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨i, rfl⟩ := ha; obtain ⟨k, rfl⟩ := hb
      exact hne (congrArg (fun u ↦ f (.mid u)) (mid_le_mid_iff.mp (f.le_iff_le.mp hle)))
    · intro a ha
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
      obtain ⟨i, rfl⟩ := ha
      exact ⟨f.lt_iff_lt.mpr (bot_lt_mid i), f.lt_iff_lt.mpr (mid_lt_top i)⟩
  · rintro ⟨b, t, A, hbt, hcard, hanti, hmid⟩
    let e : Fin j ≃ A := (A.equivFinOfCardEq hcard).symm
    refine ⟨OrderEmbedding.ofMapLEIff
      (fun | .bot => b | .mid i => (e i : P) | .top => t) fun x y ↦ ?_⟩
    cases x with
    | bot =>
      cases y with
      | bot => exact iff_of_true le_rfl le_rfl
      | mid k => exact iff_of_true (hmid _ (e k).property).1.le (bot_le_ctor _)
      | top => exact iff_of_true hbt.le (bot_le_ctor _)
    | mid i =>
      cases y with
      | bot => exact iff_of_false (hmid _ (e i).property).1.not_ge (not_mid_le_bot i)
      | mid k =>
        simp only [mid_le_mid_iff]
        refine ⟨fun hle ↦ by_contra fun hik ↦ hanti (e i).property (e k).property
          (fun h ↦ hik (e.injective (Subtype.ext h))) hle, fun h ↦ h ▸ le_rfl⟩
      | top => exact iff_of_true (hmid _ (e i).property).2.le (le_top_ctor _)
    | top =>
      cases y with
      | bot => exact iff_of_false hbt.not_ge (not_top_le_bot j)
      | mid k => exact iff_of_false (hmid _ (e k).property).2.not_ge (not_top_le_mid k)
      | top => exact iff_of_true le_rfl le_rfl

/-- A partial order `P` contains an induced `DiamondPoset j`-pattern iff some pair `b < t` in `P`
strictly brackets a `j`-element antichain. -/
theorem hasPosetPattern_iff {j : ℕ} {P : Type*} [PartialOrder P] :
    HasPosetPattern (DiamondPoset j) P ↔
      ∃ (b t : P) (A : Finset P),
        b < t ∧ A.card = j ∧ IsAntichain (· ≤ ·) (A : Set P) ∧ ∀ a ∈ A, b < a ∧ a < t :=
  hasPosetPattern_iff_nonempty_orderEmbedding.trans nonempty_orderEmbedding_iff

private lemma finset_fin_two_cases (s : Finset (Fin 2)) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
  · right; right; right; ext ⟨i, hi⟩; match i, hi with | 0, _ => simp [h0] | 1, _ => simp [h1]
  · right; left; ext ⟨i, hi⟩; match i, hi with | 0, _ => simp [h0] | 1, _ => simp [h1]
  · right; right; left; ext ⟨i, hi⟩; match i, hi with | 0, _ => simp [h0] | 1, _ => simp [h1]
  · left; ext ⟨i, hi⟩; match i, hi with | 0, _ => simp [h0] | 1, _ => simp [h1]

private lemma diamond_two_cases (x : DiamondPoset 2) :
    x = .bot ∨ x = .mid 0 ∨ x = .mid 1 ∨ x = .top := by
  match x with
  | .bot => exact Or.inl rfl
  | .mid ⟨0, _⟩ => exact Or.inr (Or.inl rfl)
  | .mid ⟨1, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
  | .top => exact Or.inr (Or.inr (Or.inr rfl))

/-- Exact order isomorphism `DiamondPoset 2 ≃o Finset (Fin 2)` sending `bot ↦ ∅`, `mid 0 ↦ {0}`,
`mid 1 ↦ {1}`, and `top ↦ {0, 1}`. -/
@[expose] def orderIsoFinsetFinTwo : DiamondPoset 2 ≃o Finset (Fin 2) where
  toFun
    | .bot => ∅
    | .mid ⟨0, _⟩ => {0}
    | .mid ⟨1, _⟩ => {1}
    | .top => {0, 1}
  invFun s :=
    if (0 : Fin 2) ∈ s then (if (1 : Fin 2) ∈ s then .top else .mid 0)
    else (if (1 : Fin 2) ∈ s then .mid 1 else .bot)
  left_inv x := by rcases diamond_two_cases x with rfl | rfl | rfl | rfl <;> decide
  right_inv s := by rcases finset_fin_two_cases s with rfl | rfl | rfl | rfl <;> decide
  map_rel_iff' := by
    intro x y
    rcases diamond_two_cases x with rfl | rfl | rfl | rfl <;>
      rcases diamond_two_cases y with rfl | rfl | rfl | rfl <;> decide

@[simp] lemma orderIsoFinsetFinTwo_bot : orderIsoFinsetFinTwo .bot = ∅ := rfl

@[simp] lemma orderIsoFinsetFinTwo_mid_zero : orderIsoFinsetFinTwo (.mid 0) = {0} := rfl

@[simp] lemma orderIsoFinsetFinTwo_mid_one : orderIsoFinsetFinTwo (.mid 1) = {1} := rfl

@[simp] lemma orderIsoFinsetFinTwo_top : orderIsoFinsetFinTwo .top = {0, 1} := rfl

@[simp] lemma orderIsoFinsetFinTwo_symm_empty : orderIsoFinsetFinTwo.symm ∅ = .bot := by decide

@[simp] lemma orderIsoFinsetFinTwo_symm_zero : orderIsoFinsetFinTwo.symm {0} = .mid 0 := by decide

@[simp] lemma orderIsoFinsetFinTwo_symm_one : orderIsoFinsetFinTwo.symm {1} = .mid 1 := by decide

@[simp] lemma orderIsoFinsetFinTwo_symm_pair :
    orderIsoFinsetFinTwo.symm {0, 1} = .top := by decide

/-- Containing an induced `DiamondPoset 2`-pattern is equivalent to containing a $B_2$-pattern. -/
theorem hasPosetPattern_two_iff_hasB2Pattern {P : Type*} [LE P] :
    HasPosetPattern (DiamondPoset 2) P ↔ HasB2Pattern P :=
  orderIsoFinsetFinTwo.hasPosetPattern_left_iff.trans hasB2Pattern_def.symm

end DiamondPoset

/-- Canonical order embedding of `FanPoset j` into the upper part of `DiamondPoset j`, sending
`leaf i ↦ mid i` and `top ↦ top`. -/
@[expose] def FanPoset.toDiamondPoset (j : ℕ) : FanPoset j ↪o DiamondPoset j :=
  OrderEmbedding.ofMapLEIff (fun | .leaf i => .mid i | .top => .top)
    (fun x y ↦ by cases x <;> cases y <;> simp)

@[simp, grind =] lemma FanPoset.toDiamondPoset_leaf (j : ℕ) (i : Fin j) :
    FanPoset.toDiamondPoset j (.leaf i) = .mid i := rfl

@[simp, grind =] lemma FanPoset.toDiamondPoset_top (j : ℕ) :
    FanPoset.toDiamondPoset j .top = .top := rfl

end FanAndDiamondPosets

/-! ### 2. Monochromatic Induced Poset Copies and Multicolor Poset Ramsey Numbers -/

section PosetRamseyDefs

/-- A coloring `χ : Q → κ` contains a monochromatic induced copy of `P` in color `c : κ` if there
exists an order embedding `f : P ↪o Q` whose image is constantly colored `c`. -/
@[expose] def HasMonoPosetCopy (P : Type*) [LE P] {Q κ : Type*} [LE Q] (χ : Q → κ) (c : κ) :
    Prop :=
  ∃ f : P ↪o Q, ∀ x, χ (f x) = c

/-- Definitional equality for `Order.HasMonoPosetCopy`. -/
lemma hasMonoPosetCopy_def (P : Type*) [LE P] {Q κ : Type*} [LE Q] (χ : Q → κ) (c : κ) :
    HasMonoPosetCopy P χ c = (∃ f : P ↪o Q, ∀ x, χ (f x) = c) := rfl

@[grind =] lemma hasMonoPosetCopy_iff {P Q κ : Type*} [LE P] [LE Q] {χ : Q → κ} {c : κ} :
    HasMonoPosetCopy P χ c ↔ ∃ f : P ↪o Q, ∀ x, χ (f x) = c := Iff.rfl

/-- Having a monochromatic induced copy of `P` in color `c` under `χ : Q → κ` is equivalent to
the color fiber `{q : Q // χ q = c}` containing an induced `P`-pattern. -/
theorem hasMonoPosetCopy_iff_hasPosetPattern {P Q κ : Type*} [LE P] [LE Q]
    {χ : Q → κ} {c : κ} :
    HasMonoPosetCopy P χ c ↔ HasPosetPattern P {q : Q // χ q = c} := by
  rw [hasMonoPosetCopy_iff, hasPosetPattern_iff_nonempty_orderEmbedding]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨⟨⟨fun x ↦ ⟨f x, hf x⟩,
      fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩, fun {_ _} ↦ f.map_rel_iff⟩⟩,
    fun ⟨g⟩ ↦ ⟨⟨⟨fun x ↦ (g x : Q), fun _ _ h ↦ g.injective (Subtype.ext h)⟩,
      fun {_ _} ↦ g.map_rel_iff⟩, fun x ↦ (g x).property⟩⟩

/-- Pullback of `HasMonoPosetCopy` along an order embedding on the pattern poset. -/
theorem HasMonoPosetCopy.of_orderEmbedding_left {P₁ P₂ Q κ : Type*} [LE P₁] [LE P₂] [LE Q]
    {χ : Q → κ} {c : κ} (g : P₁ ↪o P₂) (h : HasMonoPosetCopy P₂ χ c) :
    HasMonoPosetCopy P₁ χ c :=
  let ⟨f, hf⟩ := h; ⟨g.trans f, fun x ↦ hf (g x)⟩

/-- Pushforward of `HasMonoPosetCopy` along an order embedding on the host poset. -/
theorem HasMonoPosetCopy.of_orderEmbedding_right {P Q₁ Q₂ κ : Type*} [LE P] [LE Q₁] [LE Q₂]
    {χ : Q₂ → κ} {c : κ} (g : Q₁ ↪o Q₂) (h : HasMonoPosetCopy P (χ ∘ g) c) :
    HasMonoPosetCopy P χ c :=
  let ⟨f, hf⟩ := h; ⟨f.trans g, hf⟩

/-- Invariance of `HasMonoPosetCopy` under order isomorphism of the pattern poset. -/
theorem HasMonoPosetCopy.congr_left {P₁ P₂ Q κ : Type*} [LE P₁] [LE P₂] [LE Q]
    {χ : Q → κ} {c : κ} (e : P₁ ≃o P₂) :
    HasMonoPosetCopy P₁ χ c ↔ HasMonoPosetCopy P₂ χ c :=
  ⟨fun h ↦ h.of_orderEmbedding_left e.symm.toOrderEmbedding,
   fun h ↦ h.of_orderEmbedding_left e.toOrderEmbedding⟩

/-- Invariance of `HasMonoPosetCopy` under order isomorphism of the host poset. -/
theorem HasMonoPosetCopy.congr_right {P Q₁ Q₂ κ : Type*} [LE P] [LE Q₁] [LE Q₂]
    (e : Q₁ ≃o Q₂) (χ : Q₂ → κ) (c : κ) :
    HasMonoPosetCopy P (χ ∘ e) c ↔ HasMonoPosetCopy P χ c :=
  ⟨fun h ↦ h.of_orderEmbedding_right e.toOrderEmbedding,
   fun ⟨f, hf⟩ ↦ ⟨f.trans e.symm.toOrderEmbedding, fun x ↦ by
     simpa [Function.comp_apply] using hf x⟩⟩

/-- Invariance of `HasMonoPosetCopy` under reindexing the color palette by an equivalence. -/
theorem HasMonoPosetCopy.comp_equiv {P Q κ κ' : Type*} [LE P] [LE Q]
    (σ : κ ≃ κ') {χ : Q → κ} {c : κ} :
    HasMonoPosetCopy P (σ ∘ χ) (σ c) ↔ HasMonoPosetCopy P χ c := by
  simp only [hasMonoPosetCopy_iff, Function.comp_apply, σ.apply_eq_iff_eq]

/-- A host relational type `Q` is poset-Ramsey for a `κ`-indexed family of target posets `P` if
every coloring `χ : Q → κ` yields a color `c : κ` with a monochromatic induced copy of `P c`. -/
@[expose] def IsPosetRamseyOn (Q : Type*) [LE Q] {κ : Type*} (P : κ → Type*) [∀ c, LE (P c)] :
    Prop :=
  ∀ χ : Q → κ, ∃ c : κ, HasMonoPosetCopy (P c) χ c

/-- Definitional equality for `Order.IsPosetRamseyOn`. -/
lemma isPosetRamseyOn_def (Q : Type*) [LE Q] {κ : Type*} (P : κ → Type*) [∀ c, LE (P c)] :
    IsPosetRamseyOn Q P = (∀ χ : Q → κ, ∃ c : κ, HasMonoPosetCopy (P c) χ c) := rfl

@[grind =] lemma isPosetRamseyOn_iff {Q : Type*} [LE Q] {κ : Type*} {P : κ → Type*}
    [∀ c, LE (P c)] :
    IsPosetRamseyOn Q P ↔ ∀ χ : Q → κ, ∃ c : κ, HasMonoPosetCopy (P c) χ c := Iff.rfl

/-- The `n`-dimensional Boolean lattice `Finset (Fin n)` is poset-Ramsey for the family `P`. -/
@[expose] def IsPosetRamsey (n : ℕ) {κ : Type*} (P : κ → Type*) [∀ c, LE (P c)] : Prop :=
  IsPosetRamseyOn (Finset (Fin n)) P

/-- Definitional equality for `Order.IsPosetRamsey`. -/
lemma isPosetRamsey_def (n : ℕ) {κ : Type*} (P : κ → Type*) [∀ c, LE (P c)] :
    IsPosetRamsey n P = IsPosetRamseyOn (Finset (Fin n)) P := rfl

@[grind =] lemma isPosetRamsey_iff {n : ℕ} {κ : Type*} {P : κ → Type*} [∀ c, LE (P c)] :
    IsPosetRamsey n P ↔ ∀ χ : Finset (Fin n) → κ, ∃ c : κ, HasMonoPosetCopy (P c) χ c := Iff.rfl

/-- The nonempty `n`-dimensional Boolean lattice `{A : Finset (Fin n) // A ≠ ∅}` is poset-Ramsey
for the family `P`. -/
@[expose] def IsNonemptyPosetRamsey (n : ℕ) {κ : Type*} (P : κ → Type*) [∀ c, LE (P c)] : Prop :=
  IsPosetRamseyOn {A : Finset (Fin n) // A ≠ ∅} P

/-- Definitional equality for `Order.IsNonemptyPosetRamsey`. -/
lemma isNonemptyPosetRamsey_def (n : ℕ) {κ : Type*} (P : κ → Type*) [∀ c, LE (P c)] :
    IsNonemptyPosetRamsey n P = IsPosetRamseyOn {A : Finset (Fin n) // A ≠ ∅} P := rfl

@[grind =] lemma isNonemptyPosetRamsey_iff {n : ℕ} {κ : Type*} {P : κ → Type*} [∀ c, LE (P c)] :
    IsNonemptyPosetRamsey n P ↔
      ∀ χ : {A : Finset (Fin n) // A ≠ ∅} → κ, ∃ c : κ, HasMonoPosetCopy (P c) χ c := Iff.rfl

/-- The multicolor Boolean-lattice poset Ramsey number `posetRamsey P`: the least `n : ℕ` such that
`Finset (Fin n)` is poset-Ramsey for `P`. -/
@[expose] noncomputable def posetRamsey {κ : Type*} (P : κ → Type*) [∀ c, LE (P c)] : ℕ :=
  sInf {n : ℕ | IsPosetRamsey n P}

/-- Definitional equality for `Order.posetRamsey`. -/
lemma posetRamsey_def {κ : Type*} (P : κ → Type*) [∀ c, LE (P c)] :
    posetRamsey P = sInf {n : ℕ | IsPosetRamsey n P} := rfl

/-- The multicolor nonempty-Boolean-lattice poset Ramsey number `nonemptyPosetRamsey P`: the least
`n : ℕ` such that `{A : Finset (Fin n) // A ≠ ∅}` is poset-Ramsey for `P`. -/
@[expose] noncomputable def nonemptyPosetRamsey {κ : Type*} (P : κ → Type*) [∀ c, LE (P c)] : ℕ :=
  sInf {n : ℕ | IsNonemptyPosetRamsey n P}

/-- Definitional equality for `Order.nonemptyPosetRamsey`. -/
lemma nonemptyPosetRamsey_def {κ : Type*} (P : κ → Type*) [∀ c, LE (P c)] :
    nonemptyPosetRamsey P = sInf {n : ℕ | IsNonemptyPosetRamsey n P} := rfl

/-- The `k`-color diagonal Boolean-lattice poset Ramsey number of `P`. -/
@[expose] noncomputable def posetRamseyDiag (k : ℕ) (P : Type*) [LE P] : ℕ :=
  posetRamsey (fun _ : Fin k ↦ P)

/-- Definitional equality for `Order.posetRamseyDiag`. -/
lemma posetRamseyDiag_def (k : ℕ) (P : Type*) [LE P] :
    posetRamseyDiag k P = posetRamsey (fun _ : Fin k ↦ P) := rfl

/-- The `k`-color diagonal nonempty-Boolean-lattice poset Ramsey number of `P`. -/
@[expose] noncomputable def nonemptyPosetRamseyDiag (k : ℕ) (P : Type*) [LE P] : ℕ :=
  nonemptyPosetRamsey (fun _ : Fin k ↦ P)

/-- Definitional equality for `Order.nonemptyPosetRamseyDiag`. -/
lemma nonemptyPosetRamseyDiag_def (k : ℕ) (P : Type*) [LE P] :
    nonemptyPosetRamseyDiag k P = nonemptyPosetRamsey (fun _ : Fin k ↦ P) := rfl

end PosetRamseyDefs

section PosetRamseyFunctoriality

/-- Covariance of `IsPosetRamseyOn` under order embeddings of the host poset. -/
theorem IsPosetRamseyOn.of_orderEmbedding {Q₁ Q₂ κ : Type*} [LE Q₁] [LE Q₂]
    {P : κ → Type*} [∀ c, LE (P c)] (g : Q₁ ↪o Q₂) (h : IsPosetRamseyOn Q₁ P) :
    IsPosetRamseyOn Q₂ P := fun χ ↦
  let ⟨c, hc⟩ := h (χ ∘ g); ⟨c, hc.of_orderEmbedding_right g⟩

/-- Invariance of `IsPosetRamseyOn` under order isomorphism of the host poset. -/
theorem _root_.OrderIso.isPosetRamseyOn_iff {Q₁ Q₂ κ : Type*} [LE Q₁] [LE Q₂]
    {P : κ → Type*} [∀ c, LE (P c)] (e : Q₁ ≃o Q₂) :
    IsPosetRamseyOn Q₁ P ↔ IsPosetRamseyOn Q₂ P :=
  ⟨fun h ↦ h.of_orderEmbedding e.toOrderEmbedding,
   fun h ↦ h.of_orderEmbedding e.symm.toOrderEmbedding⟩

/-- Invariance of `IsPosetRamseyOn` under reindexing colors by an equivalence `σ : κ' ≃ κ`. -/
theorem isPosetRamseyOn_comp_equiv {Q κ κ' : Type*} [LE Q]
    {P : κ → Type*} [∀ c, LE (P c)] (σ : κ' ≃ κ) :
    IsPosetRamseyOn Q (fun c' ↦ P (σ c')) ↔ IsPosetRamseyOn Q P := by
  constructor
  · intro h χ
    obtain ⟨c', f, hf⟩ := h (σ.symm ∘ χ)
    exact ⟨σ c', f, fun x ↦ σ.symm_apply_eq.mp (hf x)⟩
  · intro h χ
    obtain ⟨c, f, hf⟩ := h (σ ∘ χ)
    obtain ⟨c', rfl⟩ := σ.surjective c
    exact ⟨c', f, fun x ↦ σ.injective (hf x)⟩

/-- Contravariance of `IsPosetRamseyOn` under target poset embeddings. -/
theorem isPosetRamseyOn_of_orderEmbedding_poset {Q κ : Type*} [LE Q]
    {P₁ P₂ : κ → Type*} [∀ c, LE (P₁ c)] [∀ c, LE (P₂ c)]
    (f : ∀ c, P₁ c ↪o P₂ c) (h : IsPosetRamseyOn Q P₂) :
    IsPosetRamseyOn Q P₁ := fun χ ↦
  let ⟨c, hc⟩ := h χ; ⟨c, hc.of_orderEmbedding_left (f c)⟩

/-- Invariance of `IsPosetRamseyOn` under fiberwise order isomorphisms of the target posets. -/
theorem isPosetRamseyOn_congr_poset {Q κ : Type*} [LE Q]
    {P₁ P₂ : κ → Type*} [∀ c, LE (P₁ c)] [∀ c, LE (P₂ c)]
    (e : ∀ c, P₁ c ≃o P₂ c) :
    IsPosetRamseyOn Q P₁ ↔ IsPosetRamseyOn Q P₂ :=
  ⟨isPosetRamseyOn_of_orderEmbedding_poset (fun c ↦ (e c).symm.toOrderEmbedding),
   isPosetRamseyOn_of_orderEmbedding_poset (fun c ↦ (e c).toOrderEmbedding)⟩

/-- Canonical order isomorphism `Finset α ≃o Finset β` induced by an equivalence `α ≃ β`. -/
@[expose] def finsetOrderIsoOfEquiv {α β : Type*} (e : α ≃ β) : Finset α ≃o Finset β where
  toFun s := s.map e.toEmbedding
  invFun t := t.map e.symm.toEmbedding
  left_inv s := by ext x; simp
  right_inv t := by ext y; simp
  map_rel_iff' := Finset.map_subset_map

@[simp, grind =] lemma finsetOrderIsoOfEquiv_apply {α β : Type*} (e : α ≃ β) (s : Finset α) :
    finsetOrderIsoOfEquiv e s = s.map e.toEmbedding := rfl

@[simp, grind =] lemma finsetOrderIsoOfEquiv_symm_apply {α β : Type*} (e : α ≃ β) (t : Finset β) :
    (finsetOrderIsoOfEquiv e).symm t = t.map e.symm.toEmbedding := rfl

/-- Canonical order isomorphism `{A : Finset α // A ≠ ∅} ≃o {B : Finset β // B ≠ ∅}` induced by
an equivalence `α ≃ β`. -/
@[expose] def nonemptyFinsetOrderIsoOfEquiv {α β : Type*} (e : α ≃ β) :
    {A : Finset α // A ≠ ∅} ≃o {B : Finset β // B ≠ ∅} where
  toFun A := ⟨A.val.map e.toEmbedding, by simpa using A.property⟩
  invFun B := ⟨B.val.map e.symm.toEmbedding, by simpa using B.property⟩
  left_inv A := by apply Subtype.ext; ext x; simp
  right_inv B := by apply Subtype.ext; ext y; simp
  map_rel_iff' := Finset.map_subset_map

/-- Any finite Boolean lattice `Finset α` of dimension `Fintype.card α = n` has the same poset
Ramsey property as `Finset (Fin n)`. -/
theorem isPosetRamsey_iff_finset_card {α κ : Type*} [Fintype α] {n : ℕ}
    (h : Fintype.card α = n) {P : κ → Type*} [∀ c, LE (P c)] :
    IsPosetRamseyOn (Finset α) P ↔ IsPosetRamsey n P :=
  (finsetOrderIsoOfEquiv (Fintype.equivFinOfCardEq h)).isPosetRamseyOn_iff

/-- Any nonempty finite Boolean lattice `{A : Finset α // A ≠ ∅}` of dimension `Fintype.card α = n`
has the same poset Ramsey property as `{A : Finset (Fin n) // A ≠ ∅}`. -/
theorem isNonemptyPosetRamsey_iff_finset_card {α κ : Type*} [Fintype α] {n : ℕ}
    (h : Fintype.card α = n) {P : κ → Type*} [∀ c, LE (P c)] :
    IsPosetRamseyOn {A : Finset α // A ≠ ∅} P ↔ IsNonemptyPosetRamsey n P :=
  (nonemptyFinsetOrderIsoOfEquiv (Fintype.equivFinOfCardEq h)).isPosetRamseyOn_iff

/-- Canonical order embedding `Finset (Fin m) ↪o Finset (Fin n)` induced by `m ≤ n`. -/
@[expose] def finsetFinCastLE {m n : ℕ} (hmn : m ≤ n) : Finset (Fin m) ↪o Finset (Fin n) where
  toFun s := s.map (Fin.castLEEmb hmn)
  inj' _ _ h := Finset.map_injective (Fin.castLEEmb hmn) h
  map_rel_iff' := Finset.map_subset_map

@[simp, grind =] lemma finsetFinCastLE_apply {m n : ℕ} (hmn : m ≤ n) (s : Finset (Fin m)) :
    finsetFinCastLE hmn s = s.map (Fin.castLEEmb hmn) := rfl

/-- Upward monotonicity of `IsPosetRamsey` in the Boolean lattice dimension `n`. -/
theorem IsPosetRamsey.mono {m n : ℕ} {κ : Type*} {P : κ → Type*} [∀ c, LE (P c)]
    (hmn : m ≤ n) (h : IsPosetRamsey m P) : IsPosetRamsey n P :=
  IsPosetRamseyOn.of_orderEmbedding (finsetFinCastLE hmn) h

/-- Upward monotonicity of `IsNonemptyPosetRamsey` in the Boolean lattice dimension `n`. -/
theorem IsNonemptyPosetRamsey.mono {m n : ℕ} {κ : Type*} {P : κ → Type*} [∀ c, LE (P c)]
    (hmn : m ≤ n) (h : IsNonemptyPosetRamsey m P) : IsNonemptyPosetRamsey n P := by
  let g : {A : Finset (Fin m) // A ≠ ∅} ↪o {B : Finset (Fin n) // B ≠ ∅} :=
    ⟨⟨fun A ↦ ⟨A.val.map (Fin.castLEEmb hmn), by simpa using A.property⟩,
      fun _ _ heq ↦ Subtype.ext (Finset.map_injective _ (congrArg Subtype.val heq))⟩,
      fun {_ _} ↦ Finset.map_subset_map⟩
  exact IsPosetRamseyOn.of_orderEmbedding g h

/-- If `{A : Finset (Fin n) // A ≠ ∅}` is poset-Ramsey for `P`, then so is `Finset (Fin n)`. -/
theorem isPosetRamsey_of_isNonemptyPosetRamsey {n : ℕ} {κ : Type*}
    {P : κ → Type*} [∀ c, LE (P c)] (h : IsNonemptyPosetRamsey n P) :
    IsPosetRamsey n P :=
  IsPosetRamseyOn.of_orderEmbedding (OrderEmbedding.subtype (fun A : Finset (Fin n) ↦ A ≠ ∅)) h

/-- Color-bijection invariance of `Order.posetRamsey`. -/
theorem posetRamsey_comp_equiv {κ κ' : Type*} {P : κ → Type*} [∀ c, LE (P c)] (σ : κ' ≃ κ) :
    posetRamsey (fun c' ↦ P (σ c')) = posetRamsey P := by
  simp only [posetRamsey_def]; congr 1; ext n; exact isPosetRamseyOn_comp_equiv σ

/-- Color-bijection invariance of `Order.nonemptyPosetRamsey`. -/
theorem nonemptyPosetRamsey_comp_equiv {κ κ' : Type*} {P : κ → Type*} [∀ c, LE (P c)]
    (σ : κ' ≃ κ) : nonemptyPosetRamsey (fun c' ↦ P (σ c')) = nonemptyPosetRamsey P := by
  simp only [nonemptyPosetRamsey_def]; congr 1; ext n; exact isPosetRamseyOn_comp_equiv σ

/-- Fiberwise order-isomorphism invariance of `Order.posetRamsey`. -/
theorem posetRamsey_congr_poset {κ : Type*} {P₁ P₂ : κ → Type*}
    [∀ c, LE (P₁ c)] [∀ c, LE (P₂ c)] (e : ∀ c, P₁ c ≃o P₂ c) :
    posetRamsey P₁ = posetRamsey P₂ := by
  simp only [posetRamsey_def]; congr 1; ext n; exact isPosetRamseyOn_congr_poset e

/-- Fiberwise order-isomorphism invariance of `Order.nonemptyPosetRamsey`. -/
theorem nonemptyPosetRamsey_congr_poset {κ : Type*} {P₁ P₂ : κ → Type*}
    [∀ c, LE (P₁ c)] [∀ c, LE (P₂ c)] (e : ∀ c, P₁ c ≃o P₂ c) :
    nonemptyPosetRamsey P₁ = nonemptyPosetRamsey P₂ := by
  simp only [nonemptyPosetRamsey_def]; congr 1; ext n; exact isPosetRamseyOn_congr_poset e

/-- Order-isomorphism invariance of `Order.posetRamseyDiag`. -/
theorem posetRamseyDiag_congr (k : ℕ) {P₁ P₂ : Type*} [LE P₁] [LE P₂] (e : P₁ ≃o P₂) :
    posetRamseyDiag k P₁ = posetRamseyDiag k P₂ :=
  posetRamsey_congr_poset (fun _ : Fin k ↦ e)

/-- Order-isomorphism invariance of `Order.nonemptyPosetRamseyDiag`. -/
theorem nonemptyPosetRamseyDiag_congr (k : ℕ) {P₁ P₂ : Type*} [LE P₁] [LE P₂] (e : P₁ ≃o P₂) :
    nonemptyPosetRamseyDiag k P₁ = nonemptyPosetRamseyDiag k P₂ :=
  nonemptyPosetRamsey_congr_poset (fun _ : Fin k ↦ e)

/-- Diagonal poset Ramsey numbers of `DiamondPoset 2` coincide with those of `Finset (Fin 2)`. -/
theorem posetRamseyDiag_diamondPoset_two (k : ℕ) :
    posetRamseyDiag k (DiamondPoset 2) = posetRamseyDiag k (Finset (Fin 2)) :=
  posetRamseyDiag_congr k DiamondPoset.orderIsoFinsetFinTwo

/-- Nonempty diagonal poset Ramsey numbers of `DiamondPoset 2` coincide with those of
`Finset (Fin 2)`. -/
theorem nonemptyPosetRamseyDiag_diamondPoset_two (k : ℕ) :
    nonemptyPosetRamseyDiag k (DiamondPoset 2) = nonemptyPosetRamseyDiag k (Finset (Fin 2)) :=
  nonemptyPosetRamseyDiag_congr k DiamondPoset.orderIsoFinsetFinTwo

/-- On an empty color palette `κ`, `Finset (Fin 0)` is already nonempty, so `posetRamsey P = 0`. -/
theorem posetRamsey_of_isEmpty {κ : Type*} [IsEmpty κ]
    (P : κ → Type*) [∀ c, LE (P c)] : posetRamsey P = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (fun χ ↦ (IsEmpty.false (χ ∅)).elim))

/-- On an empty color palette `κ`, `{A : Finset (Fin 0) // A ≠ ∅}` is empty whereas
`{A : Finset (Fin 1) // A ≠ ∅}` contains `{0}`, so `nonemptyPosetRamsey P = 1`. -/
theorem nonemptyPosetRamsey_of_isEmpty {κ : Type*} [IsEmpty κ]
    (P : κ → Type*) [∀ c, LE (P c)] : nonemptyPosetRamsey P = 1 := by
  have h1 : IsNonemptyPosetRamsey 1 P := fun χ ↦ (IsEmpty.false (χ ⟨{0}, by simp⟩)).elim
  have hnot0 : ¬ IsNonemptyPosetRamsey 0 P := fun h ↦ by
    obtain ⟨c, -⟩ := h (fun A ↦ (A.property (Finset.eq_empty_of_isEmpty A.val)).elim)
    exact IsEmpty.false c
  apply le_antisymm (Nat.sInf_le h1)
  have hmem : IsNonemptyPosetRamsey (nonemptyPosetRamsey P) P :=
    Nat.sInf_mem (s := {n : ℕ | IsNonemptyPosetRamsey n P}) ⟨1, h1⟩
  rcases Nat.eq_zero_or_pos (nonemptyPosetRamsey P) with hzero | hpos
  · rw [hzero] at hmem; exact (hnot0 hmem).elim
  · exact hpos

/-- For a single color `Fin 1`, `IsPosetRamsey n P` holds iff `Finset (Fin n)` contains an induced
copy of `P 0`. -/
theorem isPosetRamsey_fin_one_iff {n : ℕ} {P : Fin 1 → Type*} [∀ c, LE (P c)] :
    IsPosetRamsey n P ↔ HasPosetPattern (P 0) (Finset (Fin n)) := by
  rw [isPosetRamsey_iff, hasPosetPattern_iff_nonempty_orderEmbedding]
  refine ⟨fun h ↦ ?_, fun ⟨f⟩ χ ↦ ⟨0, f, fun x ↦ Subsingleton.elim (χ (f x)) 0⟩⟩
  obtain ⟨c, f, -⟩ := h (fun _ ↦ 0)
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc; exact ⟨f⟩

/-- For a single color `Fin 1`, `IsNonemptyPosetRamsey n P` holds iff
`{A : Finset (Fin n) // A ≠ ∅}` contains an induced copy of `P 0`. -/
theorem isNonemptyPosetRamsey_fin_one_iff {n : ℕ} {P : Fin 1 → Type*} [∀ c, LE (P c)] :
    IsNonemptyPosetRamsey n P ↔ HasPosetPattern (P 0) {A : Finset (Fin n) // A ≠ ∅} := by
  rw [isNonemptyPosetRamsey_iff, hasPosetPattern_iff_nonempty_orderEmbedding]
  refine ⟨fun h ↦ ?_, fun ⟨f⟩ χ ↦ ⟨0, f, fun x ↦ Subsingleton.elim (χ (f x)) 0⟩⟩
  obtain ⟨c, f, -⟩ := h (fun _ ↦ 0)
  have hc : c = 0 := Subsingleton.elim c 0
  subst hc; exact ⟨f⟩

/-- If `Finset (Fin n)` contains an induced copy of `P 0`, then `posetRamsey P ≤ n`. -/
theorem posetRamsey_one_le {n : ℕ} {P : Fin 1 → Type*} [∀ c, LE (P c)]
    (h : HasPosetPattern (P 0) (Finset (Fin n))) : posetRamsey P ≤ n :=
  Nat.sInf_le (isPosetRamsey_fin_one_iff.mpr h)

/-- If `{A : Finset (Fin n) // A ≠ ∅}` contains an induced copy of `P 0`, then
`nonemptyPosetRamsey P ≤ n`. -/
theorem nonemptyPosetRamsey_one_le {n : ℕ} {P : Fin 1 → Type*} [∀ c, LE (P c)]
    (h : HasPosetPattern (P 0) {A : Finset (Fin n) // A ≠ ∅}) : nonemptyPosetRamsey P ≤ n :=
  Nat.sInf_le (isNonemptyPosetRamsey_fin_one_iff.mpr h)

end PosetRamseyFunctoriality

/-! ### 3. Universal Boolean Embeddings and Hales–Jewett Finiteness -/

section UniversalEmbeddingAndFiniteness

/-- Universal principal-ideal embedding `P ↪o Finset P` sending `x ↦ {y : P | y ≤ x}`. -/
noncomputable def principalIdealEmbedding (P : Type*) [PartialOrder P] [Fintype P] :
    P ↪o Finset P := by
  classical
  refine OrderEmbedding.ofMapLEIff (fun x : P ↦ Finset.univ.filter (· ≤ x)) fun x y ↦ ?_
  exact ⟨fun h ↦ (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl⟩))).2,
    fun hxy z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.trans hxy⟩⟩

@[simp, grind =]
lemma mem_principalIdealEmbedding_iff {P : Type*} [PartialOrder P] [Fintype P] {x y : P} :
    y ∈ principalIdealEmbedding P x ↔ y ≤ x := by
  classical
  change y ∈ Finset.univ.filter (· ≤ x) ↔ y ≤ x
  simp

/-- Nonempty universal principal-ideal embedding `P ↪o {A : Finset (Option P) // A ≠ ∅}` sending
`x ↦ insert none ((principalIdealEmbedding P x).map some)`. -/
@[expose] noncomputable def nonemptyPrincipalIdealEmbedding (P : Type*) [PartialOrder P]
    [Fintype P] : P ↪o {A : Finset (Option P) // A ≠ ∅} := by
  classical
  refine OrderEmbedding.ofMapLEIff (fun x : P ↦
    ⟨insert none ((principalIdealEmbedding P x).map ⟨some, Option.some_injective P⟩),
      (Finset.insert_nonempty _ _).ne_empty⟩) fun x y ↦ ?_
  change insert none ((principalIdealEmbedding P x).map ⟨some, Option.some_injective P⟩) ⊆
      insert none ((principalIdealEmbedding P y).map ⟨some, Option.some_injective P⟩) ↔ x ≤ y
  constructor
  · intro h
    have hy := h (by simp : some x ∈ insert none
      ((principalIdealEmbedding P x).map ⟨some, Option.some_injective P⟩))
    simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
      mem_principalIdealEmbedding_iff, reduceCtorEq, false_or] at hy
    obtain ⟨z, hzy, hzx⟩ := hy
    exact Option.some_injective P hzx ▸ hzy
  · intro hxy u hu
    simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
      mem_principalIdealEmbedding_iff] at hu ⊢
    rcases hu with rfl | ⟨z, hzx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨z, hzx.trans hxy, rfl⟩

@[simp]
lemma none_mem_nonemptyPrincipalIdealEmbedding (P : Type*) [PartialOrder P] [Fintype P] (x : P) :
    none ∈ (nonemptyPrincipalIdealEmbedding P x).val := by
  classical
  change none ∈ insert none _
  simp

@[simp, grind =]
lemma some_mem_nonemptyPrincipalIdealEmbedding_iff {P : Type*} [PartialOrder P] [Fintype P]
    {x y : P} :
    some y ∈ (nonemptyPrincipalIdealEmbedding P x).val ↔ y ≤ x := by
  classical
  change some y ∈ insert none
    ((principalIdealEmbedding P x).map ⟨some, Option.some_injective P⟩) ↔ y ≤ x
  simp

private def subspaceToFinsetEmbedding {η : Type*} [DecidableEq η] {n : ℕ}
    (l : Combinatorics.Subspace η Bool (Fin n)) : Finset η ↪o Finset (Fin n) :=
  OrderEmbedding.ofMapLEIff
    (fun s : Finset η ↦ Finset.univ.filter fun i : Fin n ↦ l (fun e ↦ decide (e ∈ s)) i = true)
    fun s t ↦ by
      constructor
      · intro h e he
        obtain ⟨i, hi⟩ := l.proper e
        have his : i ∈ Finset.univ.filter fun j : Fin n ↦ l (fun u ↦ decide (u ∈ s)) j = true :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [l.apply_inr hi, decide_eq_true he]⟩
        have hit := (Finset.mem_filter.mp (h his)).2
        rwa [l.apply_inr hi, decide_eq_true_iff] at hit
      · intro hst i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ i, ?_⟩
        cases hidx : l.idxFun i with
        | inl b => simpa [l.apply_inl hidx] using hi.2
        | inr e =>
          have hes : e ∈ s := by simpa [l.apply_inr hidx] using hi.2
          rw [l.apply_inr hidx, decide_eq_true (hst hes)]

private lemma subspaceToFinsetEmbedding_ne_empty {η : Type*} [DecidableEq η] {n : ℕ}
    (l : Combinatorics.Subspace η Bool (Fin n)) {s : Finset η} (hs : s ≠ ∅) :
    subspaceToFinsetEmbedding l s ≠ ∅ := by
  obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hs
  obtain ⟨i, hi⟩ := l.proper e
  exact Finset.ne_empty_iff_nonempty.mpr ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ i, by rw [l.apply_inr hi, decide_eq_true he]⟩⟩

/-- General finiteness of multicolor nonempty-Boolean-lattice poset Ramsey numbers via the
multidimensional Hales–Jewett theorem. -/
theorem exists_isNonemptyPosetRamsey {κ : Type*} [Finite κ]
    (P : κ → Type*) [∀ c, PartialOrder (P c)] [∀ c, Finite (P c)] :
    ∃ n : ℕ, IsNonemptyPosetRamsey n P := by
  classical
  by_cases hκ : Nonempty κ
  · cases nonempty_fintype κ
    have : ∀ c, Fintype (P c) := fun c ↦ Fintype.ofFinite (P c)
    let c₀ : κ := Classical.choice hκ
    let η := Option (Σ c : κ, P c)
    obtain ⟨n, hn⟩ := Combinatorics.Subspace.exists_mono_in_high_dimension_fin Bool κ η
    refine ⟨n, fun χ ↦ ?_⟩
    let C : (Fin n → Bool) → κ := fun v ↦
      if h : (Finset.univ.filter fun i : Fin n ↦ v i = true) ≠ ∅ then χ ⟨_, h⟩ else c₀
    obtain ⟨l, c, hl⟩ := hn C
    let liftOpt : Option (P c) ↪ η :=
      ⟨Option.map (Sigma.mk c), Option.map_injective (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)⟩
    let embOpt : {A : Finset (Option (P c)) // A ≠ ∅} ↪o {A : Finset η // A ≠ ∅} :=
      ⟨⟨fun A ↦ ⟨A.val.map liftOpt, by simpa using A.property⟩,
        fun _ _ heq ↦ Subtype.ext (Finset.map_injective liftOpt (congrArg Subtype.val heq))⟩,
        fun {_ _} ↦ Finset.map_subset_map⟩
    let embSub : {s : Finset η // s ≠ ∅} ↪o {A : Finset (Fin n) // A ≠ ∅} :=
      ⟨⟨fun s ↦ ⟨subspaceToFinsetEmbedding l s.val, subspaceToFinsetEmbedding_ne_empty l
          s.property⟩,
        fun _ _ heq ↦ Subtype.ext ((subspaceToFinsetEmbedding l).injective
          (congrArg Subtype.val heq))⟩,
        fun {_ _} ↦ (subspaceToFinsetEmbedding l).map_rel_iff⟩
    let f : P c ↪o {A : Finset (Fin n) // A ≠ ∅} :=
      ((nonemptyPrincipalIdealEmbedding (P c)).trans embOpt).trans embSub
    refine ⟨c, f, fun x ↦ ?_⟩
    let s : Finset η := (embOpt (nonemptyPrincipalIdealEmbedding (P c) x)).val
    have hsne : s ≠ ∅ := (embOpt (nonemptyPrincipalIdealEmbedding (P c) x)).property
    let v : η → Bool := fun e ↦ decide (e ∈ s)
    have hne : (Finset.univ.filter fun i : Fin n ↦ l v i = true) ≠ ∅ :=
      subspaceToFinsetEmbedding_ne_empty l hsne
    have hval : C (l v) = χ (f x) := by
      simp only [C]; rw [dite_eq_left_of_eq_true (eq_true hne)]; rfl
    exact hval.symm.trans (hl v)
  · exact ⟨1, fun χ ↦ (hκ ⟨χ ⟨{0}, by simp⟩⟩).elim⟩

/-- General finiteness of multicolor Boolean-lattice poset Ramsey numbers. -/
theorem exists_isPosetRamsey {κ : Type*} [Finite κ]
    (P : κ → Type*) [∀ c, PartialOrder (P c)] [∀ c, Finite (P c)] :
    ∃ n : ℕ, IsPosetRamsey n P :=
  let ⟨n, hn⟩ := exists_isNonemptyPosetRamsey P
  ⟨n, isPosetRamsey_of_isNonemptyPosetRamsey hn⟩

section Thresholds

variable {κ : Type*} [Finite κ] (P : κ → Type*) [∀ c, PartialOrder (P c)] [∀ c, Finite (P c)]

/-- Attainment: `Finset (Fin (posetRamsey P))` is poset-Ramsey for `P`. -/
theorem isPosetRamsey_posetRamsey : IsPosetRamsey (posetRamsey P) P :=
  Nat.sInf_mem (s := {n : ℕ | IsPosetRamsey n P}) (exists_isPosetRamsey P)

/-- Threshold characterization of `Order.posetRamsey`. -/
theorem posetRamsey_le_iff {n : ℕ} : posetRamsey P ≤ n ↔ IsPosetRamsey n P :=
  ⟨fun h ↦ (isPosetRamsey_posetRamsey P).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Lower-bound threshold characterization of `Order.posetRamsey`. -/
theorem le_posetRamsey_iff {n : ℕ} : n ≤ posetRamsey P ↔ ∀ m < n, ¬ IsPosetRamsey m P :=
  ⟨fun h _ hm hRam ↦ (Nat.not_lt_of_ge h) (lt_of_le_of_lt ((posetRamsey_le_iff P).mpr hRam) hm),
   fun h ↦ by_contra fun hlt ↦
     h (posetRamsey P) (Nat.lt_of_not_ge hlt) (isPosetRamsey_posetRamsey P)⟩

/-- Any dimension `n` failing `IsPosetRamsey n P` lies strictly below `posetRamsey P`. -/
theorem lt_posetRamsey_of_not_isPosetRamsey {n : ℕ} (h : ¬ IsPosetRamsey n P) :
    n < posetRamsey P :=
  lt_of_not_ge fun hle ↦ h ((posetRamsey_le_iff P).mp hle)

/-- Attainment: `{A : Finset (Fin (nonemptyPosetRamsey P)) // A ≠ ∅}` is poset-Ramsey for `P`. -/
theorem isNonemptyPosetRamsey_nonemptyPosetRamsey :
    IsNonemptyPosetRamsey (nonemptyPosetRamsey P) P :=
  Nat.sInf_mem (s := {n : ℕ | IsNonemptyPosetRamsey n P}) (exists_isNonemptyPosetRamsey P)

/-- Threshold characterization of `Order.nonemptyPosetRamsey`. -/
theorem nonemptyPosetRamsey_le_iff {n : ℕ} :
    nonemptyPosetRamsey P ≤ n ↔ IsNonemptyPosetRamsey n P :=
  ⟨fun h ↦ (isNonemptyPosetRamsey_nonemptyPosetRamsey P).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Lower-bound threshold characterization of `Order.nonemptyPosetRamsey`. -/
theorem le_nonemptyPosetRamsey_iff {n : ℕ} :
    n ≤ nonemptyPosetRamsey P ↔ ∀ m < n, ¬ IsNonemptyPosetRamsey m P :=
  ⟨fun h _ hm hRam ↦
      (Nat.not_lt_of_ge h) (lt_of_le_of_lt ((nonemptyPosetRamsey_le_iff P).mpr hRam) hm),
   fun h ↦ by_contra fun hlt ↦
      h (nonemptyPosetRamsey P) (Nat.lt_of_not_ge hlt)
        (isNonemptyPosetRamsey_nonemptyPosetRamsey P)⟩

/-- Any dimension `n` failing `IsNonemptyPosetRamsey n P` lies strictly below
`nonemptyPosetRamsey P`. -/
theorem lt_nonemptyPosetRamsey_of_not_isNonemptyPosetRamsey {n : ℕ}
    (h : ¬ IsNonemptyPosetRamsey n P) : n < nonemptyPosetRamsey P :=
  lt_of_not_ge fun hle ↦ h ((nonemptyPosetRamsey_le_iff P).mp hle)

/-- The full Boolean-lattice poset Ramsey number never exceeds the nonempty-lattice variant. -/
theorem posetRamsey_le_nonemptyPosetRamsey : posetRamsey P ≤ nonemptyPosetRamsey P :=
  (posetRamsey_le_iff P).mpr
    (isPosetRamsey_of_isNonemptyPosetRamsey (isNonemptyPosetRamsey_nonemptyPosetRamsey P))

end Thresholds

/-- Monotonicity of `Order.posetRamsey` under fiberwise target poset embeddings. -/
theorem posetRamsey_le_of_orderEmbedding {κ : Type*} [Finite κ]
    {P₁ P₂ : κ → Type*} [∀ c, LE (P₁ c)] [∀ c, PartialOrder (P₂ c)] [∀ c, Finite (P₂ c)]
    (f : ∀ c, P₁ c ↪o P₂ c) : posetRamsey P₁ ≤ posetRamsey P₂ :=
  Nat.sInf_le (isPosetRamseyOn_of_orderEmbedding_poset f (isPosetRamsey_posetRamsey P₂))

/-- Monotonicity of `Order.nonemptyPosetRamsey` under fiberwise target poset embeddings. -/
theorem nonemptyPosetRamsey_le_of_orderEmbedding {κ : Type*} [Finite κ]
    {P₁ P₂ : κ → Type*} [∀ c, LE (P₁ c)] [∀ c, PartialOrder (P₂ c)] [∀ c, Finite (P₂ c)]
    (f : ∀ c, P₁ c ↪o P₂ c) : nonemptyPosetRamsey P₁ ≤ nonemptyPosetRamsey P₂ :=
  Nat.sInf_le
    (isPosetRamseyOn_of_orderEmbedding_poset f (isNonemptyPosetRamsey_nonemptyPosetRamsey P₂))

/-- Single-color threshold equivalence for `Order.posetRamseyDiag 1`. -/
theorem posetRamseyDiag_one_le_iff {P : Type*} [PartialOrder P] [Finite P] {n : ℕ} :
    posetRamseyDiag 1 P ≤ n ↔ HasPosetPattern P (Finset (Fin n)) :=
  (posetRamsey_le_iff (fun _ : Fin 1 ↦ P)).trans isPosetRamsey_fin_one_iff

/-- Single-color threshold equivalence for `Order.nonemptyPosetRamseyDiag 1`. -/
theorem nonemptyPosetRamseyDiag_one_le_iff {P : Type*} [PartialOrder P] [Finite P] {n : ℕ} :
    nonemptyPosetRamseyDiag 1 P ≤ n ↔ HasPosetPattern P {A : Finset (Fin n) // A ≠ ∅} :=
  (nonemptyPosetRamsey_le_iff (fun _ : Fin 1 ↦ P)).trans isNonemptyPosetRamsey_fin_one_iff

end UniversalEmbeddingAndFiniteness

/-! ### 4. Boolean Interval Isomorphism and Bounded-Order Level-Coloring Lower Bound -/

section BooleanIntervalAndLevelLowerBound

/-- Canonical order isomorphism identifying a closed Boolean interval `Set.Icc A B` (for `A ⊆ B`
in `Finset α`) with the powerset lattice `Finset {x : α // x ∈ B \ A}`. -/
@[expose] def booleanIccOrderIso {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : A ⊆ B) :
    Set.Icc A B ≃o Finset {x : α // x ∈ B \ A} where
  toFun C := (B \ A).attach.filter fun x ↦ x.val ∈ C.val
  invFun S := ⟨A ∪ S.image Subtype.val, Finset.subset_union_left,
    Finset.union_subset hAB fun y hy ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_sdiff.mp x.property).1⟩
  left_inv C := by
    apply Subtype.ext; ext y
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    refine ⟨fun h ↦ h.elim (fun hy ↦ C.property.1 hy) (fun ⟨_, hxC, hxy⟩ ↦ hxy ▸ hxC), fun hyC ↦ ?_⟩
    by_cases hyA : y ∈ A
    · exact Or.inl hyA
    · exact Or.inr ⟨⟨y, Finset.mem_sdiff.mpr ⟨C.property.2 hyC, hyA⟩⟩, hyC, rfl⟩
  right_inv S := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_union, Finset.mem_image]
    have hxA : x.val ∉ A := (Finset.mem_sdiff.mp x.property).2
    exact ⟨fun h ↦ h.elim (fun hx ↦ (hxA hx).elim) (fun ⟨_, hyS, hyx⟩ ↦ Subtype.ext hyx ▸ hyS),
      fun hxS ↦ Or.inr ⟨x, hxS, rfl⟩⟩
  map_rel_iff' := by
    intro C₁ C₂
    change (B \ A).attach.filter (fun x ↦ x.val ∈ C₁.val) ⊆
        (B \ A).attach.filter (fun x ↦ x.val ∈ C₂.val) ↔ C₁.val ⊆ C₂.val
    refine ⟨fun h y hy₁ ↦ ?_, fun h x hx ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h (Finset.mem_filter.mp hx).2⟩⟩
    by_cases hyA : y ∈ A
    · exact C₂.property.1 hyA
    · exact (Finset.mem_filter.mp (h (by
        simp [hy₁] :
          ⟨y, Finset.mem_sdiff.mpr ⟨C₁.property.2 hy₁, hyA⟩⟩ ∈
            (B \ A).attach.filter (fun x ↦ x.val ∈ C₁.val)))).2

@[simp, grind =]
lemma mem_booleanIccOrderIso_iff {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : A ⊆ B)
    (C : Set.Icc A B) (x : {x : α // x ∈ B \ A}) :
    x ∈ booleanIccOrderIso hAB C ↔ x.val ∈ C.val := by
  simp [booleanIccOrderIso]

@[simp, grind =]
lemma booleanIccOrderIso_symm_apply_coe {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : A ⊆ B) (S : Finset {x : α // x ∈ B \ A}) :
    ((booleanIccOrderIso hAB).symm S : Finset α) = A ∪ S.image Subtype.val := rfl

/-- Order isomorphism identifying `Set.Icc A B` (for `A ⊆ B`) with the canonical Boolean lattice
`Finset (Fin (B.card - A.card))`. -/
@[expose] noncomputable def booleanIccOrderIsoFin {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : A ⊆ B) : Set.Icc A B ≃o Finset (Fin (B.card - A.card)) :=
  (booleanIccOrderIso hAB).trans
    (finsetOrderIsoOfEquiv (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset hAB])))

/-- Order embedding of a closed Boolean interval `Set.Icc A B` (with `A ⊆ B` and
`B.card - A.card ≤ r`) into `Finset (Fin r)`. -/
@[expose] noncomputable def booleanIccOrderEmbeddingFin {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : A ⊆ B) {r : ℕ} (hr : B.card - A.card ≤ r) : Set.Icc A B ↪o Finset (Fin r) :=
  (booleanIccOrderIsoFin hAB).toOrderEmbedding.trans (finsetFinCastLE hr)

/-- General bounded-order level-block coloring lower bound: if `P` is a bounded partial order that
does not embed into `Finset (Fin r)`, then for any `k` and `n < (r + 1) * k`, `Finset (Fin n)` is
not `k`-color poset-Ramsey for `P`. -/
theorem not_isPosetRamsey_of_boundedOrder_patternFree
    {P : Type*} [PartialOrder P] [BoundedOrder P] {r k n : ℕ}
    (hfree : IsPosetPatternFree P (Finset (Fin r))) (hn : n < (r + 1) * k) :
    ¬ IsPosetRamsey n (fun _ : Fin k ↦ P) := by
  intro hRam
  let χ : Finset (Fin n) → Fin k := fun A ↦
    ⟨A.card / (r + 1), Nat.div_lt_of_lt_mul (lt_of_le_of_lt (by simpa using Finset.card_le_univ A)
      hn)⟩
  obtain ⟨c, f, hf⟩ := hRam χ
  let A : Finset (Fin n) := f ⊥
  let B : Finset (Fin n) := f ⊤
  have hAB : A ⊆ B := f.monotone bot_le
  have hAdiv : A.card / (r + 1) = c.val := congrArg Fin.val (hf ⊥)
  have hBdiv : B.card / (r + 1) = c.val := congrArg Fin.val (hf ⊤)
  have hdiff : B.card - A.card ≤ r := by
    have h1 := Nat.div_add_mod A.card (r + 1)
    have h2 := Nat.div_add_mod B.card (r + 1)
    have h3 : B.card % (r + 1) < r + 1 := Nat.mod_lt B.card (Nat.succ_pos r)
    rw [hAdiv] at h1; rw [hBdiv] at h2; omega
  let fIcc : P ↪o Set.Icc A B :=
    ⟨⟨fun x ↦ ⟨f x, f.monotone bot_le, f.monotone le_top⟩,
      fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩,
      fun {_ _} ↦ f.map_rel_iff⟩
  exact hfree (hasPosetPattern_iff_nonempty_orderEmbedding.mpr
    ⟨fIcc.trans (booleanIccOrderEmbeddingFin hAB hdiff)⟩)

/-- General bounded-order level-block lower bound on diagonal poset Ramsey numbers: if `P` is a
finite bounded partial order with `IsPosetPatternFree P (Finset (Fin r))`, then
`(r + 1) * k ≤ posetRamseyDiag k P` for every `k : ℕ`. -/
theorem mul_le_posetRamseyDiag_of_boundedOrder_patternFree
    {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P] {r : ℕ}
    (hfree : IsPosetPatternFree P (Finset (Fin r))) (k : ℕ) :
    (r + 1) * k ≤ posetRamseyDiag k P := by
  by_contra hlt
  exact not_isPosetRamsey_of_boundedOrder_patternFree hfree (Nat.lt_of_not_ge hlt)
    (isPosetRamsey_posetRamsey (fun _ : Fin k ↦ P))

/-- Axenovich–Walzer level-coloring lower bound for Boolean lattices:
`(r + 1) * k ≤ posetRamseyDiag k (Finset (Fin (r + 1)))` for all `r, k : ℕ`. -/
theorem mul_le_posetRamseyDiag_finset_fin (r k : ℕ) :
    (r + 1) * k ≤ posetRamseyDiag k (Finset (Fin (r + 1))) := by
  apply mul_le_posetRamseyDiag_of_boundedOrder_patternFree
  rw [isPosetPatternFree_iff_isEmpty_orderEmbedding]
  refine ⟨fun f ↦ ?_⟩
  have hle := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_finset, Fintype.card_fin] at hle
  have hlt : 2 ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self r)
  omega

end BooleanIntervalAndLevelLowerBound

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Every linear order is `FanPoset j`-free for `j ≥ 2`. -/
theorem isPosetPatternFree_fanPoset_of_linearOrder {P : Type*} [LinearOrder P] {j : ℕ}
    (hj : 2 ≤ j) : IsPosetPatternFree (FanPoset j) P := by
  rw [isPosetPatternFree_iff, FanPoset.hasPosetPattern_iff]
  rintro ⟨_, A, hcard, hanti, -⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  rcases le_total a b with hle | hle
  · exact hanti ha hb hab hle
  · exact hanti hb ha hab.symm hle

/-- Positive witness: `Finset (Fin 2)` contains an induced `FanPoset 2`-pattern. -/
theorem hasPosetPattern_fanPoset_two_finset_fin_two :
    HasPosetPattern (FanPoset 2) (Finset (Fin 2)) :=
  hasPosetPattern_iff_nonempty_orderEmbedding.mpr
    ⟨(FanPoset.toDiamondPoset 2).trans DiamondPoset.orderIsoFinsetFinTwo.toOrderEmbedding⟩

/-- Negative witness: the nontrivial linear order `Fin 3` is `FanPoset 2`-free. -/
theorem isPosetPatternFree_fanPoset_two_fin_three :
    IsPosetPatternFree (FanPoset 2) (Fin 3) :=
  isPosetPatternFree_fanPoset_of_linearOrder (by decide)

/-- Positive witness: `Finset (Fin 2)` contains an induced `DiamondPoset 2`-pattern. -/
theorem hasPosetPattern_diamondPoset_two_finset_fin_two :
    HasPosetPattern (DiamondPoset 2) (Finset (Fin 2)) :=
  DiamondPoset.hasPosetPattern_two_iff_hasB2Pattern.mpr hasB2Pattern_finset_fin_two

/-- Negative witness: `Finset (Fin 1)` is `DiamondPoset 2`-free (only `2 < 4` elements). -/
theorem isPosetPatternFree_diamondPoset_two_finset_fin_one :
    IsPosetPatternFree (DiamondPoset 2) (Finset (Fin 1)) := by
  rw [isPosetPatternFree_iff, DiamondPoset.hasPosetPattern_two_iff_hasB2Pattern]
  exact isB2FreePoset_of_card_lt_four (by decide)

/-- Positive witness for `HasMonoPosetCopy`: the constant coloring on `Finset (Fin 2)` contains a
monochromatic induced `DiamondPoset 2` in color `0 : Fin 2`. -/
theorem exists_hasMonoPosetCopy_diamondPoset_two :
    HasMonoPosetCopy (DiamondPoset 2) (fun _ : Finset (Fin 2) ↦ (0 : Fin 2)) 0 :=
  ⟨DiamondPoset.orderIsoFinsetFinTwo.toOrderEmbedding, fun _ ↦ rfl⟩

/-- Negative witness for `HasMonoPosetCopy`: under the cardinality-parity coloring of
`Finset (Fin 2)`, neither color class contains an induced `DiamondPoset 2`. -/
theorem not_hasMonoPosetCopy_diamondPoset_two_parity (c : Fin 2) :
    ¬ HasMonoPosetCopy (DiamondPoset 2)
      (fun A : Finset (Fin 2) ↦ (⟨A.card % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) c := by
  rintro ⟨f, hf⟩
  have hc1 := Finset.card_lt_card (f.lt_iff_lt.mpr (DiamondPoset.bot_lt_mid 0))
  have hc2 := Finset.card_lt_card (f.lt_iff_lt.mpr (DiamondPoset.mid_lt_top 0))
  have htop : (f .top).card ≤ 2 := by simpa using Finset.card_le_univ (f .top)
  have heq : (f .bot).card % 2 = (f (.mid 0)).card % 2 :=
    (congrArg Fin.val (hf .bot)).trans (congrArg Fin.val (hf (.mid 0))).symm
  omega

private lemma hasMonoPosetCopy_fanPoset_one_of_lt {Q κ : Type*} [PartialOrder Q]
    {χ : Q → κ} {x y : Q} (hxy : x < y) (hcol : χ x = χ y) :
    HasMonoPosetCopy (FanPoset 1) χ (χ x) := by
  refine ⟨OrderEmbedding.ofMapLEIff (fun | .leaf _ => x | .top => y) fun u v ↦ ?_,
    fun u ↦ by cases u <;> simp [hcol]⟩
  cases u with
  | leaf i =>
    cases v with
    | leaf k => have : i = k := Subsingleton.elim i k; subst this; simp
    | top => exact iff_of_true hxy.le (FanPoset.le_top_ctor _)
  | top =>
    cases v with
    | leaf k => exact iff_of_false hxy.not_ge (FanPoset.not_top_le_leaf k)
    | top => simp

/-- Positive witness for `IsPosetRamsey`: `Finset (Fin 2)` is 2-color poset-Ramsey for
`FanPoset 1` (the 2-element chain). -/
theorem isPosetRamsey_two_fin_two_fanPoset_one :
    IsPosetRamsey 2 (fun _ : Fin 2 ↦ FanPoset 1) := fun χ ↦ by
  let a : Finset (Fin 2) := ∅; let b : Finset (Fin 2) := {0}; let d : Finset (Fin 2) := {0, 1}
  by_cases hab : χ a = χ b
  · exact ⟨χ a, hasMonoPosetCopy_fanPoset_one_of_lt (by decide : a < b) hab⟩
  · by_cases hbd : χ b = χ d
    · exact ⟨χ b, hasMonoPosetCopy_fanPoset_one_of_lt (by decide : b < d) hbd⟩
    · exact ⟨χ a, hasMonoPosetCopy_fanPoset_one_of_lt (by decide : a < d) (by omega)⟩

/-- Negative witness for `IsPosetRamsey`: `Finset (Fin 1)` is not 2-color poset-Ramsey for
`FanPoset 1`. -/
theorem not_isPosetRamsey_one_fin_two_fanPoset_one :
    ¬ IsPosetRamsey 1 (fun _ : Fin 2 ↦ FanPoset 1) := by
  intro h
  obtain ⟨c, f, hf⟩ := h (fun A : Finset (Fin 1) ↦ if A = ∅ then 0 else 1)
  have hcard := Finset.card_lt_card (f.lt_iff_lt.mpr (FanPoset.leaf_lt_top 0))
  have hle : (f .top).card ≤ 1 := by simpa using Finset.card_le_univ (f .top)
  have h0 : f (.leaf 0) = ∅ := Finset.card_eq_zero.mp (by omega)
  have h1 : f .top ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by omega))
  have hcol := (hf (.leaf 0)).trans (hf .top).symm
  simp [h0, h1] at hcol

/-- Exact evaluation: the 2-color diagonal poset Ramsey number of `FanPoset 1` equals `2`. -/
theorem posetRamseyDiag_two_fanPoset_one : posetRamseyDiag 2 (FanPoset 1) = 2 :=
  le_antisymm ((posetRamsey_le_iff _).mpr isPosetRamsey_two_fin_two_fanPoset_one)
    (lt_posetRamsey_of_not_isPosetRamsey _ not_isPosetRamsey_one_fin_two_fanPoset_one)

/-- Positive witness for `IsNonemptyPosetRamsey`: `{A : Finset (Fin 3) // A ≠ ∅}` is 2-color
poset-Ramsey for `FanPoset 1`. -/
theorem isNonemptyPosetRamsey_three_fin_two_fanPoset_one :
    IsNonemptyPosetRamsey 3 (fun _ : Fin 2 ↦ FanPoset 1) := fun χ ↦ by
  let a : {A : Finset (Fin 3) // A ≠ ∅} := ⟨{0}, by decide⟩
  let b : {A : Finset (Fin 3) // A ≠ ∅} := ⟨{0, 1}, by decide⟩
  let d : {A : Finset (Fin 3) // A ≠ ∅} := ⟨{0, 1, 2}, by decide⟩
  by_cases hab : χ a = χ b
  · exact ⟨χ a, hasMonoPosetCopy_fanPoset_one_of_lt (by decide : a.val < b.val) hab⟩
  · by_cases hbd : χ b = χ d
    · exact ⟨χ b, hasMonoPosetCopy_fanPoset_one_of_lt (by decide : b.val < d.val) hbd⟩
    · exact ⟨χ a, hasMonoPosetCopy_fanPoset_one_of_lt (by decide : a.val < d.val) (by omega)⟩

/-- Negative witness for `IsNonemptyPosetRamsey`: `{A : Finset (Fin 2) // A ≠ ∅}` is not 2-color
poset-Ramsey for `FanPoset 1`. -/
theorem not_isNonemptyPosetRamsey_two_fin_two_fanPoset_one :
    ¬ IsNonemptyPosetRamsey 2 (fun _ : Fin 2 ↦ FanPoset 1) := by
  intro h
  obtain ⟨c, f, hf⟩ := h (fun A : {A : Finset (Fin 2) // A ≠ ∅} ↦ if A.val.card = 1 then 0 else 1)
  have hcard := Finset.card_lt_card (f.lt_iff_lt.mpr (FanPoset.leaf_lt_top 0))
  have hpos : 0 < (f (.leaf 0)).val.card :=
    Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp (f (.leaf 0)).property)
  have hle : (f .top).val.card ≤ 2 := by simpa using Finset.card_le_univ (f .top).val
  have h1 : (f (.leaf 0)).val.card = 1 := by omega
  have h2 : (f .top).val.card = 2 := by omega
  have hcol := (hf (.leaf 0)).trans (hf .top).symm
  simp [h1, h2] at hcol

/-- Exact evaluation demonstrating strict separation from `posetRamseyDiag 2 (FanPoset 1) = 2`:
`nonemptyPosetRamseyDiag 2 (FanPoset 1) = 3`. -/
theorem nonemptyPosetRamseyDiag_two_fanPoset_one :
    nonemptyPosetRamseyDiag 2 (FanPoset 1) = 3 :=
  le_antisymm ((nonemptyPosetRamsey_le_iff _).mpr isNonemptyPosetRamsey_three_fin_two_fanPoset_one)
    (lt_nonemptyPosetRamsey_of_not_isNonemptyPosetRamsey _
      not_isNonemptyPosetRamsey_two_fin_two_fanPoset_one)

/-- Lower bound witness via level-block coloring: `4 ≤ posetRamseyDiag 2 (DiamondPoset 2)`. -/
theorem four_le_posetRamseyDiag_two_diamondPoset_two :
    4 ≤ posetRamseyDiag 2 (DiamondPoset 2) :=
  mul_le_posetRamseyDiag_of_boundedOrder_patternFree
    isPosetPatternFree_diamondPoset_two_finset_fin_one 2

end Witnesses

end Order
