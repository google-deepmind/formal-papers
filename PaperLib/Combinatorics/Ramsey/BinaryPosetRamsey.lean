module

public import PaperLib.Combinatorics.Ramsey.PosetRamsey

import Mathlib.Tactic.DeriveFintype

/-!
# Canonical Co-Fan Posets and Binary Off-Diagonal Induced Poset Ramsey Numbers

This module develops canonical infrastructure for the co-fan ($n$-fork) poset and binary
off-diagonal induced poset Ramsey numbers in Boolean lattices under standard Lean axioms:

1. **Canonical co-fan ($n$-fork) poset (`Order.CoFanPoset n`)**: an `n`-element antichain of leaves
   strictly above a unique bottom element, with order isomorphism to `(Order.FanPoset n)ᵒᵈ`,
   canonical order embedding into `Order.DiamondPoset n`, self-duality `CoFanPoset 1 ≃o FanPoset 1`,
   and antichain embedding characterization.
2. **Binary off-diagonal induced poset Ramsey numbers (`Order.posetRamsey2 P Q`)**: blue/red
   (`false`/`true`) coloring predicates `Order.IsPosetRamsey2On` and `Order.IsPosetRamsey2`,
   symmetry, functoriality, bridges to `Order.posetRamsey` and `Order.posetRamseyDiag 2`,
   finiteness across arbitrary universes via Hales–Jewett, threshold characterizations, positivity,
   and the exact evaluation $R(V_1, V_1) = 2$.

## Main declarations

* `Order.CoFanPoset`, `Order.CoFanPoset.orderIsoFanPosetDual`,
  `Order.CoFanPoset.orderIsoFanPosetOne`, `Order.CoFanPoset.toDiamondPoset`,
  `Order.CoFanPoset.nonempty_orderEmbedding_iff`, `Order.CoFanPoset.hasPosetPattern_iff`.
* `Order.IsPosetRamsey2On`, `Order.IsPosetRamsey2`, `Order.posetRamsey2`,
  `Order.posetRamsey2_symm`, `Order.posetRamsey2_congr`, `Order.posetRamsey2_eq_posetRamsey`,
  `Order.posetRamsey2_self`, `Order.exists_isPosetRamsey2`, `Order.isPosetRamsey2_posetRamsey2`,
  `Order.posetRamsey2_le_iff`, `Order.le_posetRamsey2_iff`, `Order.one_le_posetRamsey2`,
  `Order.posetRamsey2_coFanPoset_one`.

## References

* Maria Axenovich, Christian Winter, *Diagonal poset Ramsey numbers*, arXiv:2402.13423 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace Order

universe u

/-! ### 1. Canonical Co-Fan ($n$-Fork) Poset `Order.CoFanPoset` -/

section CoFanPoset

/-- The canonical co-fan ($n$-fork) poset $V_n$ on `n + 1` elements: a unique bottom element
`CoFanPoset.bot` strictly below an `n`-element antichain of leaves `CoFanPoset.leaf i`
(`i : Fin n`). Dual to `Order.FanPoset n`. -/
inductive CoFanPoset (n : ℕ) : Type
  | bot
  | leaf (i : Fin n)
  deriving DecidableEq, Fintype

namespace CoFanPoset

/-- Partial order on `CoFanPoset n`: `x ≤ y ↔ x = y ∨ x = .bot`. -/
instance instPartialOrder (n : ℕ) : PartialOrder (CoFanPoset n) where
  le x y := x = y ∨ x = .bot
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by rcases hxy with rfl | rfl; exacts [hyz, Or.inr rfl]
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | rfl
    · rfl
    · rcases hyx with rfl | rfl <;> rfl

/-- Decidability of `(· ≤ ·)` on `CoFanPoset n`. -/
instance instDecidableLE (n : ℕ) : DecidableRel (· ≤ · : CoFanPoset n → CoFanPoset n → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ x = .bot))

/-- Unique bottom element `CoFanPoset.bot` on `CoFanPoset n`. -/
instance instOrderBot (n : ℕ) : OrderBot (CoFanPoset n) where
  bot := .bot
  bot_le _ := Or.inr rfl

@[grind =] lemma le_iff {n : ℕ} {x y : CoFanPoset n} : x ≤ y ↔ x = y ∨ x = .bot := by rfl

@[grind =] lemma lt_iff {n : ℕ} {x y : CoFanPoset n} : x < y ↔ x = .bot ∧ y ≠ .bot := by
  rw [lt_iff_le_and_ne, le_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ h.elim (fun e ↦ (hne e).elim)
      (fun e ↦ ⟨e, fun hy ↦ hne (e.trans hy.symm)⟩),
    fun ⟨hx, hy⟩ ↦ ⟨Or.inr hx, fun hxy ↦ hy (hxy ▸ hx)⟩⟩

@[simp] lemma bot_le_ctor {n : ℕ} (x : CoFanPoset n) : .bot ≤ x := Or.inr rfl

@[simp] lemma le_bot_iff {n : ℕ} {x : CoFanPoset n} : x ≤ (.bot : CoFanPoset n) ↔ x = .bot := by
  simp [le_iff]

@[simp] lemma leaf_le_leaf_iff {n : ℕ} {i k : Fin n} :
    CoFanPoset.leaf i ≤ CoFanPoset.leaf k ↔ i = k := by simp [le_iff]

lemma not_leaf_le_bot {n : ℕ} (i : Fin n) : ¬ CoFanPoset.leaf i ≤ .bot := by simp

@[simp] lemma bot_lt_leaf {n : ℕ} (i : Fin n) : CoFanPoset.bot < .leaf i :=
  lt_iff.mpr ⟨rfl, by simp⟩

@[simp] lemma not_leaf_lt_leaf {n : ℕ} (i k : Fin n) : ¬ CoFanPoset.leaf i < .leaf k := by
  simp [lt_iff]

/-- Equivalence identifying `CoFanPoset n` with `Option (Fin n)`. -/
def equivOption (n : ℕ) : CoFanPoset n ≃ Option (Fin n) where
  toFun | .bot => none | .leaf i => some i
  invFun | none => .bot | some i => .leaf i
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

@[simp] lemma equivOption_bot (n : ℕ) : equivOption n .bot = none := by rfl

@[simp] lemma equivOption_leaf (n : ℕ) (i : Fin n) : equivOption n (.leaf i) = some i := by rfl

@[simp] lemma equivOption_symm_none (n : ℕ) : (equivOption n).symm none = .bot := by rfl

@[simp] lemma equivOption_symm_some (n : ℕ) (i : Fin n) :
    (equivOption n).symm (some i) = .leaf i := by rfl

/-- The co-fan poset `CoFanPoset n` has cardinality `n + 1`. -/
@[simp] theorem card (n : ℕ) : Fintype.card (CoFanPoset n) = n + 1 := by
  rw [Fintype.card_congr (equivOption n), Fintype.card_option, Fintype.card_fin]

/-- The leaves of `CoFanPoset n` form an antichain. -/
theorem isAntichain_leaves (n : ℕ) :
    IsAntichain (· ≤ ·) (Set.range (CoFanPoset.leaf : Fin n → CoFanPoset n)) := by
  rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ hne hle
  exact hne (congrArg CoFanPoset.leaf (leaf_le_leaf_iff.mp hle))

/-- Monotonicity order embedding `CoFanPoset n₁ ↪o CoFanPoset n₂` for `n₁ ≤ n₂`. -/
def castLE {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : CoFanPoset n₁ ↪o CoFanPoset n₂ :=
  OrderEmbedding.ofMapLEIff (fun | .bot => .bot | .leaf i => .leaf (Fin.castLE h i))
    (fun x y ↦ by cases x <;> cases y <;> simp [Fin.ext_iff])

@[simp, grind =] lemma castLE_bot {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : castLE h .bot = .bot := by rfl

@[simp, grind =] lemma castLE_leaf {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (i : Fin n₁) :
    castLE h (.leaf i) = .leaf (Fin.castLE h i) := by rfl

/-- Canonical order embedding of `CoFanPoset n` into the lower part of `DiamondPoset n`, sending
`bot ↦ bot` and `leaf i ↦ mid i`. -/
def toDiamondPoset (n : ℕ) : CoFanPoset n ↪o DiamondPoset n :=
  OrderEmbedding.ofMapLEIff (fun | .bot => .bot | .leaf i => .mid i)
    (fun x y ↦ by cases x <;> cases y <;> simp)

@[simp, grind =] lemma toDiamondPoset_bot (n : ℕ) : toDiamondPoset n .bot = .bot := by rfl

@[simp, grind =] lemma toDiamondPoset_leaf (n : ℕ) (i : Fin n) :
    toDiamondPoset n (.leaf i) = .mid i := by rfl

/-- Canonical order isomorphism identifying `CoFanPoset n` with the order dual `(FanPoset n)ᵒᵈ`,
sending `bot ↦ toDual top` and `leaf i ↦ toDual (leaf i)`. -/
def orderIsoFanPosetDual (n : ℕ) : CoFanPoset n ≃o (FanPoset n)ᵒᵈ where
  toFun | .bot => OrderDual.toDual .top | .leaf i => OrderDual.toDual (.leaf i)
  invFun x := match OrderDual.ofDual x with | .top => .bot | .leaf i => .leaf i
  left_inv x := by cases x <;> rfl
  right_inv x := by obtain ⟨y, rfl⟩ := OrderDual.toDual.surjective x; cases y <;> rfl
  map_rel_iff' := by intro x y; cases x <;> cases y <;> simp [OrderDual.toDual_le_toDual, eq_comm]

@[simp, grind =] lemma orderIsoFanPosetDual_bot (n : ℕ) :
    orderIsoFanPosetDual n .bot = OrderDual.toDual .top := by rfl

@[simp, grind =] lemma orderIsoFanPosetDual_leaf (n : ℕ) (i : Fin n) :
    orderIsoFanPosetDual n (.leaf i) = OrderDual.toDual (.leaf i) := by rfl

@[simp, grind =] lemma orderIsoFanPosetDual_symm_toDual_top (n : ℕ) :
    (orderIsoFanPosetDual n).symm (OrderDual.toDual .top) = .bot := by rfl

@[simp, grind =] lemma orderIsoFanPosetDual_symm_toDual_leaf (n : ℕ) (i : Fin n) :
    (orderIsoFanPosetDual n).symm (OrderDual.toDual (.leaf i)) = .leaf i := by rfl

/-- Canonical order isomorphism `CoFanPoset 1 ≃o FanPoset 1` between the two $2$-element chains,
sending `bot ↦ leaf 0` and `leaf 0 ↦ top`. -/
@[expose] def orderIsoFanPosetOne : CoFanPoset 1 ≃o FanPoset 1 where
  toFun | .bot => .leaf 0 | .leaf _ => .top
  invFun | .leaf _ => .bot | .top => .leaf 0
  left_inv x := by
    cases x with | bot => rfl | leaf i => exact congrArg leaf (Subsingleton.elim _ i)
  right_inv x := by
    cases x with | leaf i => exact congrArg FanPoset.leaf (Subsingleton.elim _ i) | top => rfl
  map_rel_iff' := by
    intro x y
    cases x with
    | bot => cases y <;> simp [FanPoset.le_iff]
    | leaf i => cases y with
      | bot => simp [FanPoset.le_iff]
      | leaf k => simp [Subsingleton.elim i k]

/-- Order embeddings `CoFanPoset n ↪o P` into a partial order `P` correspond to a bottom element
`b : P` strictly below an `n`-element antichain `A : Finset P`. -/
theorem nonempty_orderEmbedding_iff {n : ℕ} {P : Type*} [PartialOrder P] :
    Nonempty (CoFanPoset n ↪o P) ↔ ∃ (b : P) (A : Finset P),
      A.card = n ∧ IsAntichain (· ≤ ·) (A : Set P) ∧ ∀ a ∈ A, b < a := by
  classical
  constructor
  · rintro ⟨f⟩
    refine ⟨f .bot, Finset.univ.image (fun i : Fin n ↦ f (.leaf i)), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
        have hinj := f.injective h; cases hinj; rfl), Finset.card_univ, Fintype.card_fin]
    · rintro a ha c hc hne hle
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hc
      obtain ⟨i, rfl⟩ := ha; obtain ⟨k, rfl⟩ := hc
      exact hne (congrArg (fun u ↦ f (.leaf u)) (leaf_le_leaf_iff.mp (f.le_iff_le.mp hle)))
    · intro a ha
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
      obtain ⟨i, rfl⟩ := ha; exact f.lt_iff_lt.mpr (bot_lt_leaf i)
  · rintro ⟨b, A, hcard, hanti, hlt⟩
    let e : Fin n ≃ A := (A.equivFinOfCardEq hcard).symm
    refine ⟨OrderEmbedding.ofMapLEIff (fun | .bot => b | .leaf i => (e i : P)) fun x y ↦ ?_⟩
    cases x with
    | bot =>
      cases y with
      | bot => exact iff_of_true le_rfl le_rfl
      | leaf k => exact iff_of_true (hlt _ (e k).property).le (bot_le_ctor _)
    | leaf i =>
      cases y with
      | bot => exact iff_of_false (hlt _ (e i).property).not_ge (not_leaf_le_bot i)
      | leaf k =>
        simp only [leaf_le_leaf_iff]
        exact ⟨fun hle ↦ by_contra fun hik ↦ hanti (e i).property (e k).property
          (fun h ↦ hik (e.injective (Subtype.ext h))) hle, fun h ↦ h ▸ le_rfl⟩

/-- A partial order `P` contains an induced `CoFanPoset n`-pattern iff some element `b : P` lies
strictly below an `n`-element antichain in `P`. -/
theorem hasPosetPattern_iff {n : ℕ} {P : Type*} [PartialOrder P] :
    HasPosetPattern (CoFanPoset n) P ↔ ∃ (b : P) (A : Finset P),
      A.card = n ∧ IsAntichain (· ≤ ·) (A : Set P) ∧ ∀ a ∈ A, b < a :=
  hasPosetPattern_iff_nonempty_orderEmbedding.trans nonempty_orderEmbedding_iff

end CoFanPoset
end CoFanPoset

/-! ### 2. Binary Off-Diagonal Induced Poset Ramsey Numbers $R(P, Q)$ -/

section PosetRamsey2

/-- Pointwise `LE` instance on `Bool`-indexed two-poset families `fun b ↦ cond b Q P`. -/
scoped instance instLEBoolCond {P Q : Type u} [LE P] [LE Q] : ∀ b : Bool, LE (cond b Q P)
  | false => ‹LE P›
  | true => ‹LE Q›

/-- A host relational type `H` is binary poset-Ramsey for `(P, Q)` if every blue/red coloring
`χ : H → Bool` (`false` = blue, `true` = red) yields either a blue (`false`) induced copy of `P`
or a red (`true`) induced copy of `Q`. -/
def IsPosetRamsey2On (H P Q : Type*) [LE H] [LE P] [LE Q] : Prop :=
  ∀ χ : H → Bool, HasMonoPosetCopy P χ false ∨ HasMonoPosetCopy Q χ true

lemma isPosetRamsey2On_def (H P Q : Type*) [LE H] [LE P] [LE Q] :
    IsPosetRamsey2On H P Q =
      (∀ χ : H → Bool, HasMonoPosetCopy P χ false ∨ HasMonoPosetCopy Q χ true) := by rfl

@[grind =] lemma isPosetRamsey2On_iff {H P Q : Type*} [LE H] [LE P] [LE Q] :
    IsPosetRamsey2On H P Q ↔
      ∀ χ : H → Bool, HasMonoPosetCopy P χ false ∨ HasMonoPosetCopy Q χ true := by rfl

/-- Covariance of `IsPosetRamsey2On` under order embeddings of the host poset. -/
theorem IsPosetRamsey2On.of_orderEmbedding {H₁ H₂ P Q : Type*} [LE H₁] [LE H₂] [LE P] [LE Q]
    (g : H₁ ↪o H₂) (h : IsPosetRamsey2On H₁ P Q) : IsPosetRamsey2On H₂ P Q := fun χ ↦
  (h (χ ∘ g)).imp (fun hc ↦ hc.of_orderEmbedding_right g) (fun hc ↦ hc.of_orderEmbedding_right g)

/-- Contravariance of `IsPosetRamsey2On` under order embeddings of the target posets. -/
theorem IsPosetRamsey2On.of_orderEmbedding_poset {H P₁ P₂ Q₁ Q₂ : Type*}
    [LE H] [LE P₁] [LE P₂] [LE Q₁] [LE Q₂]
    (fP : P₁ ↪o P₂) (fQ : Q₁ ↪o Q₂) (h : IsPosetRamsey2On H P₂ Q₂) :
    IsPosetRamsey2On H P₁ Q₁ := fun χ ↦
  (h χ).imp (fun hc ↦ hc.of_orderEmbedding_left fP) (fun hc ↦ hc.of_orderEmbedding_left fQ)

/-- Invariance of `IsPosetRamsey2On` under order isomorphism of the host poset. -/
theorem isPosetRamsey2On_congr_host {H₁ H₂ P Q : Type*} [LE H₁] [LE H₂] [LE P] [LE Q]
    (e : H₁ ≃o H₂) : IsPosetRamsey2On H₁ P Q ↔ IsPosetRamsey2On H₂ P Q :=
  ⟨fun h ↦ h.of_orderEmbedding e.toOrderEmbedding,
   fun h ↦ h.of_orderEmbedding e.symm.toOrderEmbedding⟩

/-- Invariance of `IsPosetRamsey2On` under order isomorphisms of the target posets. -/
theorem isPosetRamsey2On_congr_poset {H P₁ P₂ Q₁ Q₂ : Type*}
    [LE H] [LE P₁] [LE P₂] [LE Q₁] [LE Q₂] (eP : P₁ ≃o P₂) (eQ : Q₁ ≃o Q₂) :
    IsPosetRamsey2On H P₁ Q₁ ↔ IsPosetRamsey2On H P₂ Q₂ :=
  ⟨fun h ↦ h.of_orderEmbedding_poset eP.symm.toOrderEmbedding eQ.symm.toOrderEmbedding,
   fun h ↦ h.of_orderEmbedding_poset eP.toOrderEmbedding eQ.toOrderEmbedding⟩

private lemma isPosetRamsey2On_symm_aux {H P Q : Type*} [LE H] [LE P] [LE Q]
    (h : IsPosetRamsey2On H P Q) : IsPosetRamsey2On H Q P := fun χ ↦ by
  rcases h (fun x ↦ !χ x) with ⟨f, hf⟩ | ⟨f, hf⟩
  · exact Or.inr ⟨f, fun x ↦ by simpa using hf x⟩
  · exact Or.inl ⟨f, fun x ↦ by simpa using hf x⟩

/-- Symmetry of `IsPosetRamsey2On` in `(P, Q)` via swapping blue and red colors. -/
theorem isPosetRamsey2On_symm {H P Q : Type*} [LE H] [LE P] [LE Q] :
    IsPosetRamsey2On H P Q ↔ IsPosetRamsey2On H Q P :=
  ⟨isPosetRamsey2On_symm_aux, isPosetRamsey2On_symm_aux⟩

/-- The `N`-dimensional Boolean lattice `Finset (Fin N)` is binary poset-Ramsey for `(P, Q)`. -/
def IsPosetRamsey2 (N : ℕ) (P Q : Type*) [LE P] [LE Q] : Prop :=
  IsPosetRamsey2On (Finset (Fin N)) P Q

lemma isPosetRamsey2_def (N : ℕ) (P Q : Type*) [LE P] [LE Q] :
    IsPosetRamsey2 N P Q = IsPosetRamsey2On (Finset (Fin N)) P Q := by rfl

@[grind =] lemma isPosetRamsey2_iff {N : ℕ} {P Q : Type*} [LE P] [LE Q] :
    IsPosetRamsey2 N P Q ↔
      ∀ χ : Finset (Fin N) → Bool, HasMonoPosetCopy P χ false ∨ HasMonoPosetCopy Q χ true := by rfl

/-- Any finite Boolean lattice `Finset α` of dimension `Fintype.card α = N` has the same binary
poset Ramsey property as `Finset (Fin N)`. -/
theorem isPosetRamsey2_iff_finset_card {α : Type*} [Fintype α] {N : ℕ}
    (h : Fintype.card α = N) {P Q : Type*} [LE P] [LE Q] :
    IsPosetRamsey2On (Finset α) P Q ↔ IsPosetRamsey2 N P Q :=
  isPosetRamsey2On_congr_host (finsetOrderIsoOfEquiv (Fintype.equivFinOfCardEq h))

/-- Upward monotonicity of `IsPosetRamsey2` in the Boolean lattice dimension `N`. -/
theorem IsPosetRamsey2.mono {M N : ℕ} {P Q : Type*} [LE P] [LE Q]
    (hMN : M ≤ N) (h : IsPosetRamsey2 M P Q) : IsPosetRamsey2 N P Q :=
  IsPosetRamsey2On.of_orderEmbedding (finsetFinCastLE hMN) h

/-- Symmetry of `IsPosetRamsey2` in `(P, Q)`. -/
theorem isPosetRamsey2_symm {N : ℕ} {P Q : Type*} [LE P] [LE Q] :
    IsPosetRamsey2 N P Q ↔ IsPosetRamsey2 N Q P := isPosetRamsey2On_symm

/-- The binary off-diagonal induced poset Ramsey number $R(P, Q)$: the least `N : ℕ` such that
every blue/red coloring of `Finset (Fin N)` contains a blue induced copy of `P` or a red induced
copy of `Q`. -/
noncomputable def posetRamsey2 (P Q : Type*) [LE P] [LE Q] : ℕ :=
  sInf {N : ℕ | IsPosetRamsey2 N P Q}

lemma posetRamsey2_def (P Q : Type*) [LE P] [LE Q] :
    posetRamsey2 P Q = sInf {N : ℕ | IsPosetRamsey2 N P Q} := by rfl

/-- Symmetry $R(P, Q) = R(Q, P)$ of `Order.posetRamsey2`. -/
theorem posetRamsey2_symm (P Q : Type*) [LE P] [LE Q] : posetRamsey2 P Q = posetRamsey2 Q P := by
  rw [posetRamsey2_def, posetRamsey2_def]; congr 1; ext N; exact isPosetRamsey2_symm

/-- Order-isomorphism invariance of `Order.posetRamsey2`. -/
theorem posetRamsey2_congr {P₁ P₂ Q₁ Q₂ : Type*} [LE P₁] [LE P₂] [LE Q₁] [LE Q₂]
    (eP : P₁ ≃o P₂) (eQ : Q₁ ≃o Q₂) : posetRamsey2 P₁ Q₁ = posetRamsey2 P₂ Q₂ := by
  rw [posetRamsey2_def, posetRamsey2_def]; congr 1; ext N; exact isPosetRamsey2On_congr_poset eP eQ

/-- Equivalence between `IsPosetRamsey2 N P Q` (for `P, Q` in a common universe) and multicolor
`IsPosetRamsey N (fun b : Bool ↦ cond b Q P)`. -/
theorem isPosetRamsey2_iff_isPosetRamsey {N : ℕ} (P Q : Type u) [LE P] [LE Q] :
    IsPosetRamsey2 N P Q ↔ IsPosetRamsey N (fun b : Bool ↦ cond b Q P) := by
  rw [isPosetRamsey2_iff, isPosetRamsey_iff]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ h.elim (fun h0 ↦ ⟨false, h0⟩) (fun h1 ↦ ⟨true, h1⟩),
    fun ⟨b, hb⟩ ↦ by cases b; exacts [Or.inl hb, Or.inr hb]⟩

/-- Equality between `posetRamsey2 P Q` (for `P, Q` in a common universe) and multicolor
`posetRamsey (fun b : Bool ↦ cond b Q P)`. -/
theorem posetRamsey2_eq_posetRamsey (P Q : Type u) [LE P] [LE Q] :
    posetRamsey2 P Q = posetRamsey (fun b : Bool ↦ cond b Q P) := by
  rw [posetRamsey2_def, posetRamsey_def]
  congr 1; ext N; exact isPosetRamsey2_iff_isPosetRamsey P Q

private def finTwoEquivBool : Fin 2 ≃ Bool where
  toFun i := i.val == 1
  invFun b := cond b 1 0
  left_inv := fun ⟨i, hi⟩ ↦ by rcases i with _ | _ | i <;> first | rfl | omega
  right_inv b := by cases b <;> rfl

/-- Diagonal binary `IsPosetRamsey2 N P P` coincides with `Fin 2`-colored `IsPosetRamsey`. -/
theorem isPosetRamsey2_self_iff {N : ℕ} (P : Type*) [LE P] :
    IsPosetRamsey2 N P P ↔ IsPosetRamsey N (fun _ : Fin 2 ↦ P) := by
  rw [isPosetRamsey2_iff, isPosetRamsey_def,
    ← isPosetRamseyOn_comp_equiv finTwoEquivBool.symm, isPosetRamseyOn_iff]
  exact forall_congr' fun _ ↦ Bool.exists_bool.symm

/-- Diagonal binary `posetRamsey2 P P` equals `posetRamseyDiag 2 P`. -/
@[simp] theorem posetRamsey2_self (P : Type*) [LE P] :
    posetRamsey2 P P = posetRamseyDiag 2 P := by
  rw [posetRamsey2_def, posetRamseyDiag_def, posetRamsey_def]
  congr 1; ext N; exact isPosetRamsey2_self_iff P

/-- Finiteness of binary off-diagonal induced poset Ramsey numbers across arbitrary universes. -/
theorem exists_isPosetRamsey2 (P : Type*) [PartialOrder P] [Finite P]
    (Q : Type*) [PartialOrder Q] [Finite Q] : ∃ N : ℕ, IsPosetRamsey2 N P Q := by
  obtain ⟨nP, hnP⟩ := exists_isPosetRamsey (fun _ : PUnit ↦ P)
  obtain ⟨⟨⟩, fP, _⟩ := hnP (fun _ ↦ ())
  obtain ⟨nQ, hnQ⟩ := exists_isPosetRamsey (fun _ : PUnit ↦ Q)
  obtain ⟨⟨⟩, fQ, _⟩ := hnQ (fun _ ↦ ())
  obtain ⟨N, hN⟩ := exists_isPosetRamsey (fun _ : Fin 2 ↦ Finset (Fin (max nP nQ)))
  exact ⟨N, ((isPosetRamsey2_self_iff _).mpr hN).of_orderEmbedding_poset
    (fP.trans (finsetFinCastLE (le_max_left nP nQ)))
    (fQ.trans (finsetFinCastLE (le_max_right nP nQ)))⟩

/-- Attainment: `Finset (Fin (posetRamsey2 P Q))` is binary poset-Ramsey for `(P, Q)`. -/
theorem isPosetRamsey2_posetRamsey2 (P Q : Type*) [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] : IsPosetRamsey2 (posetRamsey2 P Q) P Q :=
  Nat.sInf_mem (s := {N : ℕ | IsPosetRamsey2 N P Q}) (exists_isPosetRamsey2 P Q)

/-- Upper-bound threshold characterization of `Order.posetRamsey2`. -/
theorem posetRamsey2_le_iff {P Q : Type*} [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] {N : ℕ} :
    posetRamsey2 P Q ≤ N ↔ IsPosetRamsey2 N P Q :=
  ⟨fun h ↦ (isPosetRamsey2_posetRamsey2 P Q).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Lower-bound threshold characterization of `Order.posetRamsey2`. -/
theorem le_posetRamsey2_iff {P Q : Type*} [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] {N : ℕ} :
    N ≤ posetRamsey2 P Q ↔ ∀ M < N, ¬ IsPosetRamsey2 M P Q :=
  ⟨fun h _ hM hRam ↦ (Nat.not_lt_of_ge h) (lt_of_le_of_lt (posetRamsey2_le_iff.mpr hRam) hM),
   fun h ↦ by_contra fun hlt ↦
     h (posetRamsey2 P Q) (Nat.lt_of_not_ge hlt) (isPosetRamsey2_posetRamsey2 P Q)⟩

/-- Any dimension `N` failing `IsPosetRamsey2 N P Q` lies strictly below `posetRamsey2 P Q`. -/
theorem lt_posetRamsey2_of_not_isPosetRamsey2 {P Q : Type*} [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] {N : ℕ} (h : ¬ IsPosetRamsey2 N P Q) :
    N < posetRamsey2 P Q :=
  lt_of_not_ge fun hle ↦ h (posetRamsey2_le_iff.mp hle)

/-- Monotonicity of `Order.posetRamsey2` under target poset order embeddings. -/
theorem posetRamsey2_le_of_orderEmbedding {P₁ P₂ Q₁ Q₂ : Type*}
    [LE P₁] [PartialOrder P₂] [Finite P₂] [LE Q₁] [PartialOrder Q₂] [Finite Q₂]
    (fP : P₁ ↪o P₂) (fQ : Q₁ ↪o Q₂) : posetRamsey2 P₁ Q₁ ≤ posetRamsey2 P₂ Q₂ :=
  Nat.sInf_le ((isPosetRamsey2_posetRamsey2 P₂ Q₂).of_orderEmbedding_poset fP fQ)

/-- Positivity `1 ≤ posetRamsey2 P Q` whenever both `P` and `Q` are nonempty and at least one of
`P` or `Q` is nontrivial. -/
theorem one_le_posetRamsey2 {P Q : Type*} [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q] (h : Nontrivial P ∨ Nontrivial Q) :
    1 ≤ posetRamsey2 P Q := by
  refine lt_posetRamsey2_of_not_isPosetRamsey2 fun h0 ↦ ?_
  rcases h with ⟨x₁, x₂, hne⟩ | ⟨y₁, y₂, hne⟩
  · rcases h0 (fun _ ↦ false) with ⟨f, _⟩ | ⟨g, hg⟩
    · exact hne (f.injective (Subsingleton.elim (f x₁) (f x₂)))
    · obtain ⟨q₀⟩ := ‹Nonempty Q›; exact Bool.false_ne_true (hg q₀)
  · rcases h0 (fun _ ↦ true) with ⟨f, hf⟩ | ⟨g, _⟩
    · obtain ⟨p₀⟩ := ‹Nonempty P›; exact Bool.false_ne_true (hf p₀).symm
    · exact hne (g.injective (Subsingleton.elim (g y₁) (g y₂)))

/-- Exact evaluation $R(V_1, V_1) = 2$ for the $2$-element co-fan poset `CoFanPoset 1`. -/
theorem posetRamsey2_coFanPoset_one : posetRamsey2 (CoFanPoset 1) (CoFanPoset 1) = 2 := by
  rw [posetRamsey2_congr CoFanPoset.orderIsoFanPosetOne CoFanPoset.orderIsoFanPosetOne,
    posetRamsey2_self, posetRamseyDiag_two_fanPoset_one]

end PosetRamsey2

end Order
