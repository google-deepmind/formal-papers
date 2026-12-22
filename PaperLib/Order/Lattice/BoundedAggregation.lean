/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Comparable
public import Mathlib.Order.LatticeIntervals

/-!
# Bounded Lattice Triangular Norms, Subnorms, Conorms, and Uninorms

This module develops foundational aggregation operations on lattices and bounded lattices:
$t$-subnorms (`Order.IsTSubnorm`), $t$-subconorms (`Order.IsTSubconorm`), lattice triangular norms
(`Order.IsLatticeTNorm`), lattice triangular conorms (`Order.IsLatticeTConorm`), and uninorms
(`Order.IsUninorm`), together with order duality, interval restriction to $[0, e]$ and $[e, 1]$
(Karaçal–Mesiar), incomparability-set closure under lattice and subnorm/subconorm operations
(Çaylı), and Ji's partition associativity criterion via alternating associativity.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `Order.incompSet`: the set $I_e = \{x \in L \mid x \parallel e\}$ of elements incomparable with
  $e$, characterized via Mathlib's `IncompRel (· ≤ ·)`.
- `Order.IsTSubnorm`, `Order.IsTSubconorm`, `Order.IsLatticeTNorm`, `Order.IsLatticeTConorm`,
  `Order.IsUninorm`: aggregation-operation predicates on lattices and bounded orders.
- `Order.dualOp`: order-dual binary operation on `Lᵒᵈ`.
- `Order.IsUninorm.restrictIic`, `Order.IsUninorm.restrictIci`: restrictions of a uninorm with
  neutral element $e$ to the lower and upper intervals `Set.Iic e` and `Set.Ici e`.
- `Order.IsAltAssoc`: alternating associativity of a binary operation on an ordered triple of
  subsets.

## Main results

- `Order.IsLatticeTNorm.isTSubnorm`, `Order.IsLatticeTConorm.isTSubconorm`,
  `Order.isUninorm_top_iff`, `Order.isUninorm_bot_iff`, `Order.inf_isLatticeTNorm`,
  `Order.sup_isLatticeTConorm`: basic hierarchy and canonical lattice aggregation operations.
- `Order.isTSubconorm_dualOp_iff`, `Order.isTSubnorm_dualOp_iff`,
  `Order.isLatticeTConorm_dualOp_iff`, `Order.isLatticeTNorm_dualOp_iff`,
  `Order.isUninorm_dualOp_iff`: `OrderDual` duality equivalences.
- `Order.IsUninorm.isLatticeTNorm_restrictIic`, `Order.IsUninorm.isLatticeTConorm_restrictIci`:
  Karaçal–Mesiar restriction of a uninorm with neutral element $e$ to `Set.Iic e` and `Set.Ici e`.
- `Order.sup_mem_incompSet_or_eq_top`, `Order.inf_mem_incompSet_or_eq_bot`,
  `Order.IsTSubconorm.mem_incompSet_or_eq_top`, `Order.IsTSubnorm.mem_incompSet_or_eq_bot`:
  Çaylı's incomparability-set closure lemmas.
- `Order.IsAltAssoc.assoc_all_perms`, `Order.associative_of_isAltAssoc`,
  `Order.associative_of_isAltAssoc_blocks`: partition associativity criteria from alternating
  associativity.

## References

- B. De Baets and R. Mesiar, *Triangular norms on product lattices*, Fuzzy Sets and Systems 104
  (1999), 61–75, doi:10.1016/s0165-0114(98)00259-0.
- E. P. Klement, R. Mesiar, and E. Pap, *Triangular Norms*, Kluwer Academic Publishers (2000),
  doi:10.1007/978-94-015-9540-7.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press (2002), doi:10.1017/cbo9780511809088.
- C. Alsina, M. J. Frank, and B. Schweizer, *Associative Functions: Triangular Norms and Copulas*,
  World Scientific (2006), doi:10.1142/6036.
- F. Karaçal and R. Mesiar, *Uninorms on bounded lattices*, Fuzzy Sets and Systems 261 (2015),
  33–43, doi:10.1016/j.fss.2014.05.001.
- G. D. Çaylı, *On the structure of uninorms on bounded lattices*, Fuzzy Sets and Systems 357
  (2019), 2–26, doi:10.1016/j.fss.2018.07.012.

## Tags

bounded lattice, triangular norm, triangular conorm, t-subnorm, t-subconorm, uninorm,
incomparability set, alternating associativity
-/

public section

namespace Order

section IncompSet

variable {L : Type*}

/-- The set $I_e = \{x \in L \mid x \parallel e\}$ of elements incomparable with $e$ under `≤`. -/
@[expose] def incompSet [LE L] (e : L) : Set L :=
  {x | IncompRel (· ≤ ·) x e}

/-- Definitional expansion of `Order.incompSet`. -/
lemma incompSet_def [LE L] (e : L) :
    incompSet e = {x : L | ¬ x ≤ e ∧ ¬ e ≤ x} := rfl

/-- Membership characterization for `Order.incompSet`. -/
@[simp, grind =]
lemma mem_incompSet_iff [LE L] {e x : L} :
    x ∈ incompSet e ↔ ¬ x ≤ e ∧ ¬ e ≤ x := Iff.rfl

/-- Membership in `Order.incompSet` via `IncompRel`. -/
lemma mem_incompSet_iff_incompRel [LE L] {e x : L} :
    x ∈ incompSet e ↔ IncompRel (· ≤ ·) x e := Iff.rfl

/-- `e` is not incomparable with itself when `≤` is reflexive. -/
lemma not_mem_incompSet_self [Preorder L] (e : L) : e ∉ incompSet e :=
  fun h ↦ h.1 le_rfl

/-- The bottom element is never in `incompSet e`. -/
lemma not_bot_mem_incompSet [Preorder L] [OrderBot L] (e : L) : (⊥ : L) ∉ incompSet e :=
  fun h ↦ h.1 bot_le

/-- The top element is never in `incompSet e`. -/
lemma not_top_mem_incompSet [Preorder L] [OrderTop L] (e : L) : (⊤ : L) ∉ incompSet e :=
  fun h ↦ h.2 le_top

/-- Every element of `incompSet e` is strictly above `⊥` and strictly below `⊤`. -/
lemma mem_incompSet_bounds [PartialOrder L] [BoundedOrder L] {e x : L} (hx : x ∈ incompSet e) :
    ⊥ < x ∧ x < ⊤ :=
  ⟨bot_lt_iff_ne_bot.mpr (fun h ↦ not_bot_mem_incompSet e (h ▸ hx)),
   lt_top_iff_ne_top.mpr (fun h ↦ not_top_mem_incompSet e (h ▸ hx))⟩

/-- `incompSet` in `Lᵒᵈ` is the image/preimage of `incompSet` in `L` under `OrderDual.ofDual`. -/
lemma mem_incompSet_toDual_iff [LE L] {e x : L} :
    OrderDual.toDual x ∈ incompSet (OrderDual.toDual e) ↔ x ∈ incompSet e := by
  simp only [mem_incompSet_iff, OrderDual.toDual_le_toDual, and_comm]

/-- Partition of a partial order `L` relative to `e : L` into `Set.Iic e`, `Set.Ioi e`, and
`incompSet e`. -/
lemma eq_or_lt_or_mem_incompSet [Preorder L] (e x : L) :
    x ≤ e ∨ e < x ∨ x ∈ incompSet e := by
  by_cases hxe : x ≤ e
  · exact Or.inl hxe
  · by_cases hex : e ≤ x
    · exact Or.inr (Or.inl (lt_of_le_not_ge hex hxe))
    · exact Or.inr (Or.inr ⟨hxe, hex⟩)

end IncompSet

section AggregationPredicates

variable {L : Type*}

/-- A binary operation $F : L^2 \to L$ on a lattice is a $t$-subnorm if it is associative,
commutative, monotone in both variables, and satisfies $F(x, y) \le x \sqcap y$ for all
$x, y \in L$. -/
@[expose] def IsTSubnorm [Lattice L] (F : L → L → L) : Prop :=
  (∀ x y z, F (F x y) z = F x (F y z)) ∧
  (∀ x y, F x y = F y x) ∧
  (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → F x₁ y₁ ≤ F x₂ y₂) ∧
  (∀ x y, F x y ≤ x ⊓ y)

/-- Definitional expansion of `Order.IsTSubnorm`. -/
lemma isTSubnorm_def [Lattice L] (F : L → L → L) :
    IsTSubnorm F =
      ((∀ x y z, F (F x y) z = F x (F y z)) ∧
      (∀ x y, F x y = F y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → F x₁ y₁ ≤ F x₂ y₂) ∧
      (∀ x y, F x y ≤ x ⊓ y)) := rfl

/-- Definitional unfolding of `Order.IsTSubnorm`. -/
@[simp, grind =]
lemma isTSubnorm_iff [Lattice L] {F : L → L → L} :
    IsTSubnorm F ↔
      (∀ x y z, F (F x y) z = F x (F y z)) ∧
      (∀ x y, F x y = F y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → F x₁ y₁ ≤ F x₂ y₂) ∧
      (∀ x y, F x y ≤ x ⊓ y) := Iff.rfl

/-- A binary operation $R : L^2 \to L$ on a lattice is a $t$-subconorm if it is associative,
commutative, monotone in both variables, and satisfies $x \sqcup y \le R(x, y)$ for all
$x, y \in L$. -/
@[expose] def IsTSubconorm [Lattice L] (R : L → L → L) : Prop :=
  (∀ x y z, R (R x y) z = R x (R y z)) ∧
  (∀ x y, R x y = R y x) ∧
  (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → R x₁ y₁ ≤ R x₂ y₂) ∧
  (∀ x y, x ⊔ y ≤ R x y)

/-- Definitional expansion of `Order.IsTSubconorm`. -/
lemma isTSubconorm_def [Lattice L] (R : L → L → L) :
    IsTSubconorm R =
      ((∀ x y z, R (R x y) z = R x (R y z)) ∧
      (∀ x y, R x y = R y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → R x₁ y₁ ≤ R x₂ y₂) ∧
      (∀ x y, x ⊔ y ≤ R x y)) := rfl

/-- Definitional unfolding of `Order.IsTSubconorm`. -/
@[simp, grind =]
lemma isTSubconorm_iff [Lattice L] {R : L → L → L} :
    IsTSubconorm R ↔
      (∀ x y z, R (R x y) z = R x (R y z)) ∧
      (∀ x y, R x y = R y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → R x₁ y₁ ≤ R x₂ y₂) ∧
      (∀ x y, x ⊔ y ≤ R x y) := Iff.rfl

/-- A binary operation $T : L^2 \to L$ on a lattice with top is a $t$-norm if it is associative,
commutative, monotone in both variables, and has $\top$ as neutral element. -/
@[expose] def IsLatticeTNorm [LE L] [OrderTop L] (T : L → L → L) : Prop :=
  (∀ x y z, T (T x y) z = T x (T y z)) ∧
  (∀ x y, T x y = T y x) ∧
  (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → T x₁ y₁ ≤ T x₂ y₂) ∧
  (∀ x, T ⊤ x = x)

/-- Definitional expansion of `Order.IsLatticeTNorm`. -/
lemma isLatticeTNorm_def [LE L] [OrderTop L] (T : L → L → L) :
    IsLatticeTNorm T =
      ((∀ x y z, T (T x y) z = T x (T y z)) ∧
      (∀ x y, T x y = T y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → T x₁ y₁ ≤ T x₂ y₂) ∧
      (∀ x, T ⊤ x = x)) := rfl

/-- Definitional unfolding of `Order.IsLatticeTNorm`. -/
@[simp, grind =]
lemma isLatticeTNorm_iff [LE L] [OrderTop L] {T : L → L → L} :
    IsLatticeTNorm T ↔
      (∀ x y z, T (T x y) z = T x (T y z)) ∧
      (∀ x y, T x y = T y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → T x₁ y₁ ≤ T x₂ y₂) ∧
      (∀ x, T ⊤ x = x) := Iff.rfl

/-- A binary operation $S : L^2 \to L$ on a lattice with bottom is a $t$-conorm if it is
associative, commutative, monotone in both variables, and has $\bot$ as neutral element. -/
@[expose] def IsLatticeTConorm [LE L] [OrderBot L] (S : L → L → L) : Prop :=
  (∀ x y z, S (S x y) z = S x (S y z)) ∧
  (∀ x y, S x y = S y x) ∧
  (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → S x₁ y₁ ≤ S x₂ y₂) ∧
  (∀ x, S ⊥ x = x)

/-- Definitional expansion of `Order.IsLatticeTConorm`. -/
lemma isLatticeTConorm_def [LE L] [OrderBot L] (S : L → L → L) :
    IsLatticeTConorm S =
      ((∀ x y z, S (S x y) z = S x (S y z)) ∧
      (∀ x y, S x y = S y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → S x₁ y₁ ≤ S x₂ y₂) ∧
      (∀ x, S ⊥ x = x)) := rfl

/-- Definitional unfolding of `Order.IsLatticeTConorm`. -/
@[simp, grind =]
lemma isLatticeTConorm_iff [LE L] [OrderBot L] {S : L → L → L} :
    IsLatticeTConorm S ↔
      (∀ x y z, S (S x y) z = S x (S y z)) ∧
      (∀ x y, S x y = S y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → S x₁ y₁ ≤ S x₂ y₂) ∧
      (∀ x, S ⊥ x = x) := Iff.rfl

/-- A binary operation $U : L^2 \to L$ on an ordered set is a uninorm with neutral element $e$ if
it is associative, commutative, monotone in both variables, and satisfies $U(e, x) = x$ for all
$x \in L$. -/
@[expose] def IsUninorm [LE L] (e : L) (U : L → L → L) : Prop :=
  (∀ x y z, U (U x y) z = U x (U y z)) ∧
  (∀ x y, U x y = U y x) ∧
  (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → U x₁ y₁ ≤ U x₂ y₂) ∧
  (∀ x, U e x = x)

/-- Definitional expansion of `Order.IsUninorm`. -/
lemma isUninorm_def [LE L] (e : L) (U : L → L → L) :
    IsUninorm e U =
      ((∀ x y z, U (U x y) z = U x (U y z)) ∧
      (∀ x y, U x y = U y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → U x₁ y₁ ≤ U x₂ y₂) ∧
      (∀ x, U e x = x)) := rfl

/-- Definitional unfolding of `Order.IsUninorm`. -/
@[simp, grind =]
lemma isUninorm_iff [LE L] {e : L} {U : L → L → L} :
    IsUninorm e U ↔
      (∀ x y z, U (U x y) z = U x (U y z)) ∧
      (∀ x y, U x y = U y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → U x₁ y₁ ≤ U x₂ y₂) ∧
      (∀ x, U e x = x) := Iff.rfl

end AggregationPredicates

section BasicProperties

variable {L : Type*}

lemma IsTSubnorm.assoc [Lattice L] {F : L → L → L} (hF : IsTSubnorm F) (x y z : L) :
    F (F x y) z = F x (F y z) := hF.1 x y z

lemma IsTSubnorm.comm [Lattice L] {F : L → L → L} (hF : IsTSubnorm F) (x y : L) :
    F x y = F y x := hF.2.1 x y

lemma IsTSubnorm.mono [Lattice L] {F : L → L → L} (hF : IsTSubnorm F)
    {x₁ x₂ y₁ y₂ : L} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : F x₁ y₁ ≤ F x₂ y₂ :=
  hF.2.2.1 hx hy

lemma IsTSubnorm.le_inf [Lattice L] {F : L → L → L} (hF : IsTSubnorm F) (x y : L) :
    F x y ≤ x ⊓ y := hF.2.2.2 x y

lemma IsTSubnorm.le_left [Lattice L] {F : L → L → L} (hF : IsTSubnorm F) (x y : L) :
    F x y ≤ x := (hF.le_inf x y).trans inf_le_left

lemma IsTSubnorm.le_right [Lattice L] {F : L → L → L} (hF : IsTSubnorm F) (x y : L) :
    F x y ≤ y := (hF.le_inf x y).trans inf_le_right

lemma IsTSubnorm.bot_left [Lattice L] [OrderBot L] {F : L → L → L} (hF : IsTSubnorm F) (x : L) :
    F ⊥ x = ⊥ := le_antisymm (hF.le_left ⊥ x) bot_le

lemma IsTSubnorm.bot_right [Lattice L] [OrderBot L] {F : L → L → L} (hF : IsTSubnorm F) (x : L) :
    F x ⊥ = ⊥ := le_antisymm (hF.le_right x ⊥) bot_le

lemma IsTSubconorm.assoc [Lattice L] {R : L → L → L} (hR : IsTSubconorm R) (x y z : L) :
    R (R x y) z = R x (R y z) := hR.1 x y z

lemma IsTSubconorm.comm [Lattice L] {R : L → L → L} (hR : IsTSubconorm R) (x y : L) :
    R x y = R y x := hR.2.1 x y

lemma IsTSubconorm.mono [Lattice L] {R : L → L → L} (hR : IsTSubconorm R)
    {x₁ x₂ y₁ y₂ : L} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : R x₁ y₁ ≤ R x₂ y₂ :=
  hR.2.2.1 hx hy

lemma IsTSubconorm.sup_le [Lattice L] {R : L → L → L} (hR : IsTSubconorm R) (x y : L) :
    x ⊔ y ≤ R x y := hR.2.2.2 x y

lemma IsTSubconorm.left_le [Lattice L] {R : L → L → L} (hR : IsTSubconorm R) (x y : L) :
    x ≤ R x y := le_sup_left.trans (hR.sup_le x y)

lemma IsTSubconorm.right_le [Lattice L] {R : L → L → L} (hR : IsTSubconorm R) (x y : L) :
    y ≤ R x y := le_sup_right.trans (hR.sup_le x y)

lemma IsTSubconorm.top_left [Lattice L] [OrderTop L] {R : L → L → L} (hR : IsTSubconorm R)
    (x : L) : R ⊤ x = ⊤ := le_antisymm le_top (hR.left_le ⊤ x)

lemma IsTSubconorm.top_right [Lattice L] [OrderTop L] {R : L → L → L} (hR : IsTSubconorm R)
    (x : L) : R x ⊤ = ⊤ := le_antisymm le_top (hR.right_le x ⊤)

lemma IsLatticeTNorm.assoc [LE L] [OrderTop L] {T : L → L → L} (hT : IsLatticeTNorm T) (x y z : L) :
    T (T x y) z = T x (T y z) := hT.1 x y z

lemma IsLatticeTNorm.comm [LE L] [OrderTop L] {T : L → L → L} (hT : IsLatticeTNorm T) (x y : L) :
    T x y = T y x := hT.2.1 x y

lemma IsLatticeTNorm.mono [LE L] [OrderTop L] {T : L → L → L} (hT : IsLatticeTNorm T)
    {x₁ x₂ y₁ y₂ : L} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : T x₁ y₁ ≤ T x₂ y₂ :=
  hT.2.2.1 hx hy

lemma IsLatticeTNorm.top_left [LE L] [OrderTop L] {T : L → L → L} (hT : IsLatticeTNorm T) (x : L) :
    T ⊤ x = x := hT.2.2.2 x

lemma IsLatticeTNorm.top_right [LE L] [OrderTop L] {T : L → L → L} (hT : IsLatticeTNorm T) (x : L) :
    T x ⊤ = x := by rw [hT.comm, hT.top_left]

lemma IsLatticeTNorm.le_left [Preorder L] [OrderTop L] {T : L → L → L} (hT : IsLatticeTNorm T)
    (x y : L) : T x y ≤ x :=
  (hT.mono le_rfl le_top).trans_eq (hT.top_right x)

lemma IsLatticeTNorm.le_right [Preorder L] [OrderTop L] {T : L → L → L} (hT : IsLatticeTNorm T)
    (x y : L) : T x y ≤ y :=
  (hT.mono le_top le_rfl).trans_eq (hT.top_left y)

lemma IsLatticeTNorm.le_inf [Lattice L] [OrderTop L] {T : L → L → L} (hT : IsLatticeTNorm T)
    (x y : L) : T x y ≤ x ⊓ y :=
  _root_.le_inf (hT.le_left x y) (hT.le_right x y)

lemma IsLatticeTNorm.bot_left [PartialOrder L] [BoundedOrder L] {T : L → L → L}
    (hT : IsLatticeTNorm T) (x : L) : T ⊥ x = ⊥ :=
  le_antisymm (hT.le_left ⊥ x) bot_le

lemma IsLatticeTNorm.bot_right [PartialOrder L] [BoundedOrder L] {T : L → L → L}
    (hT : IsLatticeTNorm T) (x : L) : T x ⊥ = ⊥ :=
  le_antisymm (hT.le_right x ⊥) bot_le

lemma IsLatticeTNorm.isTSubnorm [Lattice L] [OrderTop L] {T : L → L → L} (hT : IsLatticeTNorm T) :
    IsTSubnorm T :=
  ⟨hT.assoc, hT.comm, fun _ _ _ _ hx hy ↦ hT.mono hx hy, hT.le_inf⟩

lemma IsLatticeTConorm.assoc [LE L] [OrderBot L] {S : L → L → L} (hS : IsLatticeTConorm S)
    (x y z : L) : S (S x y) z = S x (S y z) := hS.1 x y z

lemma IsLatticeTConorm.comm [LE L] [OrderBot L] {S : L → L → L} (hS : IsLatticeTConorm S)
    (x y : L) : S x y = S y x := hS.2.1 x y

lemma IsLatticeTConorm.mono [LE L] [OrderBot L] {S : L → L → L} (hS : IsLatticeTConorm S)
    {x₁ x₂ y₁ y₂ : L} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : S x₁ y₁ ≤ S x₂ y₂ :=
  hS.2.2.1 hx hy

lemma IsLatticeTConorm.bot_left [LE L] [OrderBot L] {S : L → L → L} (hS : IsLatticeTConorm S)
    (x : L) : S ⊥ x = x := hS.2.2.2 x

lemma IsLatticeTConorm.bot_right [LE L] [OrderBot L] {S : L → L → L} (hS : IsLatticeTConorm S)
    (x : L) : S x ⊥ = x := by rw [hS.comm, hS.bot_left]

lemma IsLatticeTConorm.left_le [Preorder L] [OrderBot L] {S : L → L → L} (hS : IsLatticeTConorm S)
    (x y : L) : x ≤ S x y :=
  (hS.bot_right x).symm.trans_le (hS.mono le_rfl bot_le)

lemma IsLatticeTConorm.right_le [Preorder L] [OrderBot L] {S : L → L → L} (hS : IsLatticeTConorm S)
    (x y : L) : y ≤ S x y :=
  (hS.bot_left y).symm.trans_le (hS.mono bot_le le_rfl)

lemma IsLatticeTConorm.sup_le [Lattice L] [OrderBot L] {S : L → L → L} (hS : IsLatticeTConorm S)
    (x y : L) : x ⊔ y ≤ S x y :=
  _root_.sup_le (hS.left_le x y) (hS.right_le x y)

lemma IsLatticeTConorm.top_left [PartialOrder L] [BoundedOrder L] {S : L → L → L}
    (hS : IsLatticeTConorm S) (x : L) : S ⊤ x = ⊤ :=
  le_antisymm le_top (hS.left_le ⊤ x)

lemma IsLatticeTConorm.top_right [PartialOrder L] [BoundedOrder L] {S : L → L → L}
    (hS : IsLatticeTConorm S) (x : L) : S x ⊤ = ⊤ :=
  le_antisymm le_top (hS.right_le x ⊤)

lemma IsLatticeTConorm.isTSubconorm [Lattice L] [OrderBot L] {S : L → L → L}
    (hS : IsLatticeTConorm S) : IsTSubconorm S :=
  ⟨hS.assoc, hS.comm, fun _ _ _ _ hx hy ↦ hS.mono hx hy, hS.sup_le⟩

lemma IsUninorm.assoc [LE L] {e : L} {U : L → L → L} (hU : IsUninorm e U) (x y z : L) :
    U (U x y) z = U x (U y z) := hU.1 x y z

lemma IsUninorm.comm [LE L] {e : L} {U : L → L → L} (hU : IsUninorm e U) (x y : L) :
    U x y = U y x := hU.2.1 x y

lemma IsUninorm.mono [LE L] {e : L} {U : L → L → L} (hU : IsUninorm e U)
    {x₁ x₂ y₁ y₂ : L} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : U x₁ y₁ ≤ U x₂ y₂ :=
  hU.2.2.1 hx hy

lemma IsUninorm.neut_left [LE L] {e : L} {U : L → L → L} (hU : IsUninorm e U) (x : L) :
    U e x = x := hU.2.2.2 x

lemma IsUninorm.neut_right [LE L] {e : L} {U : L → L → L} (hU : IsUninorm e U) (x : L) :
    U x e = x := by rw [hU.comm, hU.neut_left]

lemma isUninorm_top_iff [LE L] [OrderTop L] {U : L → L → L} :
    IsUninorm (⊤ : L) U ↔ IsLatticeTNorm U := Iff.rfl

lemma isUninorm_bot_iff [LE L] [OrderBot L] {U : L → L → L} :
    IsUninorm (⊥ : L) U ↔ IsLatticeTConorm U := Iff.rfl

lemma inf_isLatticeTNorm [Lattice L] [OrderTop L] :
    IsLatticeTNorm (fun x y : L ↦ x ⊓ y) :=
  ⟨inf_assoc, inf_comm, fun _ _ _ _ hx hy ↦ inf_le_inf hx hy, fun _ ↦ inf_of_le_right le_top⟩

lemma sup_isLatticeTConorm [Lattice L] [OrderBot L] :
    IsLatticeTConorm (fun x y : L ↦ x ⊔ y) :=
  ⟨sup_assoc, sup_comm, fun _ _ _ _ hx hy ↦ sup_le_sup hx hy, fun _ ↦ sup_of_le_right bot_le⟩

lemma const_bot_isTSubnorm [Lattice L] [OrderBot L] :
    IsTSubnorm (fun _ _ : L ↦ (⊥ : L)) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ bot_le⟩

lemma const_top_isTSubconorm [Lattice L] [OrderTop L] :
    IsTSubconorm (fun _ _ : L ↦ (⊤ : L)) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ le_top⟩

end BasicProperties

section OrderDuality

open OrderDual

variable {L : Type*}

/-- Dualizing a binary operation on `L` via `OrderDual`. -/
@[expose] def dualOp (f : L → L → L) (x y : Lᵒᵈ) : Lᵒᵈ :=
  toDual (f (ofDual x) (ofDual y))

/-- Definitional expansion of `Order.dualOp`. -/
lemma dualOp_def (f : L → L → L) :
    dualOp f = fun x y : Lᵒᵈ ↦ toDual (f (ofDual x) (ofDual y)) := rfl

/-- Evaluation of `Order.dualOp`. -/
@[simp, grind =]
lemma dualOp_apply (f : L → L → L) (x y : Lᵒᵈ) :
    dualOp f x y = toDual (f (ofDual x) (ofDual y)) := rfl

/-- Double dualization returns the original binary operation. -/
@[simp, grind =]
lemma dualOp_dualOp (f : L → L → L) : dualOp (dualOp f) = f := rfl

private lemma dualOp_assoc_comm_mono_iff [LE L] {f : L → L → L} :
    ((∀ x y z, dualOp f (dualOp f x y) z = dualOp f x (dualOp f y z)) ∧
      (∀ x y, dualOp f x y = dualOp f y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → dualOp f x₁ y₁ ≤ dualOp f x₂ y₂)) ↔
    ((∀ x y z, f (f x y) z = f x (f y z)) ∧
      (∀ x y, f x y = f y x) ∧
      (∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₁ ≤ f x₂ y₂)) := by
  simp only [dualOp_apply, ofDual_toDual, toDual_le_toDual]
  constructor
  · rintro ⟨hass, hcomm, hmono⟩
    exact ⟨fun x y z ↦ congrArg ofDual (hass (toDual x) (toDual y) (toDual z)),
      fun x y ↦ congrArg ofDual (hcomm (toDual x) (toDual y)),
      fun _ _ _ _ hx hy ↦ hmono hx hy⟩
  · rintro ⟨hass, hcomm, hmono⟩
    exact ⟨fun x y z ↦ congrArg toDual (hass (ofDual x) (ofDual y) (ofDual z)),
      fun x y ↦ congrArg toDual (hcomm (ofDual x) (ofDual y)),
      fun _ _ _ _ hx hy ↦ hmono hx hy⟩

private lemma dualOp_neut_iff {e : L} {f : L → L → L} :
    (∀ x, dualOp f (toDual e) x = x) ↔ (∀ x, f e x = x) := by
  constructor
  · intro he x
    exact congrArg ofDual (he (toDual x))
  · intro he x
    exact congrArg toDual (he (ofDual x))

/-- A binary operation `F` on `L` is a $t$-subnorm iff `dualOp F` on `Lᵒᵈ` is a $t$-subconorm. -/
@[grind =]
lemma isTSubconorm_dualOp_iff [Lattice L] {F : L → L → L} :
    IsTSubconorm (dualOp F) ↔ IsTSubnorm F := by
  have hcore := dualOp_assoc_comm_mono_iff (f := F)
  have hbound : (∀ x y : Lᵒᵈ, x ⊔ y ≤ dualOp F x y) ↔ (∀ x y : L, F x y ≤ x ⊓ y) :=
    ⟨fun h x y ↦ h (toDual x) (toDual y), fun h x y ↦ h (ofDual x) (ofDual y)⟩
  constructor
  · rintro ⟨hass, hcomm, hmono, hb⟩
    obtain ⟨hass', hcomm', hmono'⟩ := hcore.mp ⟨hass, hcomm, hmono⟩
    exact ⟨hass', hcomm', hmono', hbound.mp hb⟩
  · rintro ⟨hass, hcomm, hmono, hb⟩
    obtain ⟨hass', hcomm', hmono'⟩ := hcore.mpr ⟨hass, hcomm, hmono⟩
    exact ⟨hass', hcomm', hmono', hbound.mpr hb⟩

/-- A binary operation `R` on `L` is a $t$-subconorm iff `dualOp R` on `Lᵒᵈ` is a $t$-subnorm. -/
@[grind =]
lemma isTSubnorm_dualOp_iff [Lattice L] {R : L → L → L} :
    IsTSubnorm (dualOp R) ↔ IsTSubconorm R := by
  rw [← isTSubconorm_dualOp_iff]
  rfl

/-- A binary operation `U` on `L` is a uninorm with neutral `e` iff `dualOp U` on `Lᵒᵈ` is a
uninorm with neutral `toDual e`. -/
@[grind =]
lemma isUninorm_dualOp_iff [LE L] {e : L} {U : L → L → L} :
    IsUninorm (toDual e) (dualOp U) ↔ IsUninorm e U := by
  have hcore := dualOp_assoc_comm_mono_iff (f := U)
  have hneut := dualOp_neut_iff (e := e) (f := U)
  constructor
  · rintro ⟨hass, hcomm, hmono, he⟩
    obtain ⟨hass', hcomm', hmono'⟩ := hcore.mp ⟨hass, hcomm, hmono⟩
    exact ⟨hass', hcomm', hmono', hneut.mp he⟩
  · rintro ⟨hass, hcomm, hmono, he⟩
    obtain ⟨hass', hcomm', hmono'⟩ := hcore.mpr ⟨hass, hcomm, hmono⟩
    exact ⟨hass', hcomm', hmono', hneut.mpr he⟩

/-- A binary operation `T` on `L` is a $t$-norm iff `dualOp T` on `Lᵒᵈ` is a $t$-conorm. -/
@[grind =]
lemma isLatticeTConorm_dualOp_iff [LE L] [OrderTop L] {T : L → L → L} :
    IsLatticeTConorm (dualOp T) ↔ IsLatticeTNorm T :=
  isUninorm_dualOp_iff (e := (⊤ : L))

/-- A binary operation `S` on `L` is a $t$-conorm iff `dualOp S` on `Lᵒᵈ` is a $t$-norm. -/
@[grind =]
lemma isLatticeTNorm_dualOp_iff [LE L] [OrderBot L] {S : L → L → L} :
    IsLatticeTNorm (dualOp S) ↔ IsLatticeTConorm S :=
  isUninorm_dualOp_iff (e := (⊥ : L))

end OrderDuality

section IntervalRestrictions

variable {L : Type*}

/-- For a uninorm $U$ with neutral element $e$ on a preorder, the interval $[0, e]$ (`Set.Iic e`)
is closed under $U$, and in fact $U(x, y) \le x \sqcap y$ on $[0, e]^2$. -/
lemma IsUninorm.mem_Iic_of_mem_Iic [Preorder L] {e : L} {U : L → L → L} (hU : IsUninorm e U)
    {x y : L} (hx : x ∈ Set.Iic e) (hy : y ∈ Set.Iic e) : U x y ∈ Set.Iic e :=
  (hU.mono hx hy).trans_eq (hU.neut_left e)

/-- On $[0, e]^2$, a uninorm $U$ with neutral element $e$ satisfies $U(x, y) \le x$ and
$U(x, y) \le y$. -/
lemma IsUninorm.le_of_mem_Iic [Preorder L] {e : L} {U : L → L → L} (hU : IsUninorm e U)
    {x y : L} (hx : x ≤ e) (hy : y ≤ e) : U x y ≤ x ∧ U x y ≤ y :=
  ⟨(hU.mono le_rfl hy).trans_eq (hU.neut_right x),
   (hU.mono hx le_rfl).trans_eq (hU.neut_left y)⟩

/-- Restriction of a uninorm $U$ to the lower interval `Set.Iic e` (`[⊥, e]`). -/
@[expose] def IsUninorm.restrictIic [Preorder L] {e : L} {U : L → L → L} (hU : IsUninorm e U)
    (x y : Set.Iic e) : Set.Iic e :=
  ⟨U x y, hU.mem_Iic_of_mem_Iic x.property y.property⟩

/-- Coercion formula for `Order.IsUninorm.restrictIic`. -/
@[simp, grind =]
lemma IsUninorm.coe_restrictIic [Preorder L] {e : L} {U : L → L → L} (hU : IsUninorm e U)
    (x y : Set.Iic e) : (hU.restrictIic x y : L) = U x y := rfl

/-- Karaçal–Mesiar restriction (part i): restricting a uninorm $U$ with neutral element $e$ on a
lattice to `Set.Iic e` yields a triangular norm on `Set.Iic e`. -/
theorem IsUninorm.isLatticeTNorm_restrictIic [Lattice L] {e : L} {U : L → L → L}
    (hU : IsUninorm e U) : IsLatticeTNorm hU.restrictIic := by
  refine ⟨fun x y z ↦ Subtype.ext (hU.assoc x y z), fun x y ↦ Subtype.ext (hU.comm x y),
    fun _ _ _ _ hx hy ↦ hU.mono hx hy, fun x ↦ Subtype.ext ?_⟩
  simp only [coe_restrictIic, Set.Iic.coe_top, hU.neut_left]

/-- For a uninorm $U$ with neutral element $e$ on a preorder, the interval $[e, 1]$ (`Set.Ici e`)
is closed under $U$. -/
lemma IsUninorm.mem_Ici_of_mem_Ici [Preorder L] {e : L} {U : L → L → L} (hU : IsUninorm e U)
    {x y : L} (hx : x ∈ Set.Ici e) (hy : y ∈ Set.Ici e) : U x y ∈ Set.Ici e :=
  (hU.neut_left e).symm.trans_le (hU.mono hx hy)

/-- On $[e, 1]^2$, a uninorm $U$ with neutral element $e$ satisfies $x \le U(x, y)$ and
$y \le U(x, y)$. -/
lemma IsUninorm.le_of_mem_Ici [Preorder L] {e : L} {U : L → L → L} (hU : IsUninorm e U)
    {x y : L} (hx : e ≤ x) (hy : e ≤ y) : x ≤ U x y ∧ y ≤ U x y :=
  ⟨(hU.neut_right x).symm.trans_le (hU.mono le_rfl hy),
   (hU.neut_left y).symm.trans_le (hU.mono hx le_rfl)⟩

/-- Restriction of a uninorm $U$ to the upper interval `Set.Ici e` (`[e, ⊤]`). -/
@[expose] def IsUninorm.restrictIci [Preorder L] {e : L} {U : L → L → L} (hU : IsUninorm e U)
    (x y : Set.Ici e) : Set.Ici e :=
  ⟨U x y, hU.mem_Ici_of_mem_Ici x.property y.property⟩

/-- Coercion formula for `Order.IsUninorm.restrictIci`. -/
@[simp, grind =]
lemma IsUninorm.coe_restrictIci [Preorder L] {e : L} {U : L → L → L} (hU : IsUninorm e U)
    (x y : Set.Ici e) : (hU.restrictIci x y : L) = U x y := rfl

/-- Karaçal–Mesiar restriction (part ii): restricting a uninorm $U$ with neutral element $e$ on a
lattice to `Set.Ici e` yields a triangular conorm on `Set.Ici e`. -/
theorem IsUninorm.isLatticeTConorm_restrictIci [Lattice L] {e : L} {U : L → L → L}
    (hU : IsUninorm e U) : IsLatticeTConorm hU.restrictIci := by
  refine ⟨fun x y z ↦ Subtype.ext (hU.assoc x y z), fun x y ↦ Subtype.ext (hU.comm x y),
    fun _ _ _ _ hx hy ↦ hU.mono hx hy, fun x ↦ Subtype.ext ?_⟩
  simp only [coe_restrictIci, Set.Ici.coe_bot, hU.neut_left]

end IntervalRestrictions

section IncompClosure

variable {L : Type*} [Lattice L] [BoundedOrder L]

private lemma mem_incompSet_or_eq_top_of_le {e z w : L}
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x)
    (hz : z ∈ incompSet e) (hzw : z ≤ w) :
    w ∈ incompSet e ∨ w = ⊤ := by
  by_cases htop : w = ⊤
  · exact Or.inr htop
  · left
    refine ⟨fun hle ↦ hz.1 (hzw.trans hle), fun hge ↦ ?_⟩
    exact (h_incomp z hz w ⟨hge, lt_top_iff_ne_top.mpr htop⟩).1 hzw

private lemma mem_incompSet_or_eq_bot_of_le {e z w : L}
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x)
    (hz : z ∈ incompSet e) (hwz : w ≤ z) :
    w ∈ incompSet e ∨ w = ⊥ := by
  by_cases hbot : w = ⊥
  · exact Or.inr hbot
  · left
    refine ⟨fun hle ↦ ?_, fun hge ↦ hz.2 (hge.trans hwz)⟩
    exact (h_incomp z hz w ⟨bot_lt_iff_ne_bot.mpr hbot, hle⟩).2 hwz

/-- Çaylı's upper incomparability closure lemma: if every element of $I_e$ is incomparable with
every element of $[e, \top)$, then for all $z, t \in I_e$, either $z \sqcup t \in I_e$ or
$z \sqcup t = \top$. -/
theorem sup_mem_incompSet_or_eq_top {e : L}
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x)
    {z t : L} (hz : z ∈ incompSet e) (_ht : t ∈ incompSet e) :
    z ⊔ t ∈ incompSet e ∨ z ⊔ t = ⊤ :=
  mem_incompSet_or_eq_top_of_le h_incomp hz le_sup_left

/-- Çaylı's lower incomparability closure lemma: if every element of $I_e$ is incomparable with
every element of $(\bot, e]$, then for all $z, t \in I_e$, either $z \sqcap t \in I_e$ or
$z \sqcap t = \bot$. -/
theorem inf_mem_incompSet_or_eq_bot {e : L}
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x)
    {z t : L} (hz : z ∈ incompSet e) (_ht : t ∈ incompSet e) :
    z ⊓ t ∈ incompSet e ∨ z ⊓ t = ⊥ :=
  mem_incompSet_or_eq_bot_of_le h_incomp hz inf_le_left

/-- If every element of $I_e$ is incomparable with every element of $[e, \top)$, then for any
$t$-subconorm $R$ on $L$ and $z, t \in I_e$, either $R(z, t) \in I_e$ or $R(z, t) = \top$. -/
theorem IsTSubconorm.mem_incompSet_or_eq_top {e : L} {R : L → L → L} (hR : IsTSubconorm R)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ico e ⊤, ¬ x ≤ y ∧ ¬ y ≤ x)
    {z t : L} (hz : z ∈ incompSet e) (_ht : t ∈ incompSet e) :
    R z t ∈ incompSet e ∨ R z t = ⊤ :=
  mem_incompSet_or_eq_top_of_le h_incomp hz (hR.left_le z t)

/-- If every element of $I_e$ is incomparable with every element of $(\bot, e]$, then for any
$t$-subnorm $F$ on $L$ and $z, t \in I_e$, either $F(z, t) \in I_e$ or $F(z, t) = \bot$. -/
theorem IsTSubnorm.mem_incompSet_or_eq_bot {e : L} {F : L → L → L} (hF : IsTSubnorm F)
    (h_incomp : ∀ x ∈ incompSet e, ∀ y ∈ Set.Ioc ⊥ e, ¬ x ≤ y ∧ ¬ y ≤ x)
    {z t : L} (hz : z ∈ incompSet e) (_ht : t ∈ incompSet e) :
    F z t ∈ incompSet e ∨ F z t = ⊥ :=
  mem_incompSet_or_eq_bot_of_le h_incomp hz (hF.le_left z t)

end IncompClosure

section PartitionAssociativity

variable {α ι : Type*}

/-- Alternating associativity of a binary operation $H$ on an ordered triple $(A, B, C)$ of subsets:
for all $x \in A$, $y \in B$, $z \in C$, we have $H(x, H(y, z)) = H(H(x, y), z) = H(y, H(x, z))$. -/
@[expose] def IsAltAssoc (H : α → α → α) (A B C : Set α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, H x (H y z) = H (H x y) z ∧ H (H x y) z = H y (H x z)

/-- Definitional expansion of `Order.IsAltAssoc`. -/
lemma isAltAssoc_def (H : α → α → α) (A B C : Set α) :
    IsAltAssoc H A B C =
      (∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, H x (H y z) = H (H x y) z ∧ H (H x y) z = H y (H x z)) := rfl

/-- Definitional unfolding of `Order.IsAltAssoc`. -/
@[simp, grind =]
lemma isAltAssoc_iff {H : α → α → α} {A B C : Set α} :
    IsAltAssoc H A B C ↔
      ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, H x (H y z) = H (H x y) z ∧ H (H x y) z = H y (H x z) :=
  Iff.rfl

/-- Under commutativity of $H$, alternating associativity on $(A, B, C)$ implies all six
permutations of $(x, y, z) \in A \times B \times C$ associate. -/
lemma IsAltAssoc.assoc_all_perms {H : α → α → α} (hcomm : ∀ a b, H a b = H b a)
    {A B C : Set α} (halt : IsAltAssoc H A B C)
    {x y z : α} (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ C) :
    H (H x y) z = H x (H y z) ∧
    H (H x z) y = H x (H z y) ∧
    H (H y x) z = H y (H x z) ∧
    H (H y z) x = H y (H z x) ∧
    H (H z x) y = H z (H x y) ∧
    H (H z y) x = H z (H y x) := by
  obtain ⟨h₁, h₂⟩ := halt x hx y hy z hz
  have hc1 : H (H x y) z = H x (H y z) := h₁.symm
  have hc2 : H (H x y) z = H y (H x z) := h₂
  refine ⟨hc1, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      H (H x z) y = H y (H x z) := hcomm _ _
      _ = H x (H y z) := hc2.symm.trans hc1
      _ = H x (H z y) := by rw [hcomm y z]
  · calc
      H (H y x) z = H (H x y) z := by rw [hcomm y x]
      _ = H y (H x z) := hc2
  · calc
      H (H y z) x = H x (H y z) := hcomm _ _
      _ = H y (H x z) := hc1.symm.trans hc2
      _ = H y (H z x) := by rw [hcomm x z]
  · calc
      H (H z x) y = H y (H x z) := by rw [hcomm (H z x) y, hcomm z x]
      _ = H (H x y) z := hc2.symm
      _ = H z (H x y) := hcomm _ _
  · calc
      H (H z y) x = H x (H y z) := by rw [hcomm (H z y) x, hcomm z y]
      _ = H (H x y) z := hc1.symm
      _ = H z (H y x) := by rw [hcomm _ z, hcomm x y]

/-- Ji's partition associativity criterion on a linearly ordered index type $\iota$: if $H$ is
commutative and alternating associative on $(A_i, A_j, A_k)$ whenever $i \le j \le k$, then $H$ is
associative on $\bigcup_{i \in \iota} A_i$. -/
theorem associative_of_isAltAssoc [LinearOrder ι] {H : α → α → α} (hcomm : ∀ a b, H a b = H b a)
    (A : ι → Set α)
    (halt : ∀ ⦃i j k : ι⦄, i ≤ j → j ≤ k → IsAltAssoc H (A i) (A j) (A k)) :
    ∀ x ∈ ⋃ i, A i, ∀ y ∈ ⋃ i, A i, ∀ z ∈ ⋃ i, A i, H (H x y) z = H x (H y z) := by
  intro x hx y hy z hz
  rw [Set.mem_iUnion] at hx hy hz
  rcases hx with ⟨i, hxi⟩
  rcases hy with ⟨j, hyj⟩
  rcases hz with ⟨k, hzk⟩
  rcases le_total i j with hij | hji
  · rcases le_total j k with hjk | hkj
    · exact (halt hij hjk).assoc_all_perms hcomm hxi hyj hzk |>.1
    · rcases le_total i k with hik | hki
      · exact (halt hik hkj).assoc_all_perms hcomm hxi hzk hyj |>.2.1
      · exact (halt hki hij).assoc_all_perms hcomm hzk hxi hyj |>.2.2.2.1
  · rcases le_total i k with hik | hki
    · exact (halt hji hik).assoc_all_perms hcomm hyj hxi hzk |>.2.2.1
    · rcases le_total j k with hjk | hkj
      · exact (halt hjk hki).assoc_all_perms hcomm hyj hzk hxi |>.2.2.2.2.1
      · exact (halt hkj hji).assoc_all_perms hcomm hzk hyj hxi |>.2.2.2.2.2

/-- Explicit four-case form of Ji's partition associativity criterion (Proposition 2.2 of Ji 2021):
if $H$ is commutative and alternating associative on:
(i) $(A_i, A_j, A_k)$ for $i < j < k$,
(ii) $(A_i, A_i, A_j)$ for $i < j$,
(iii) $(A_i, A_j, A_j)$ for $i < j$, and
(iv) $(A_i, A_i, A_i)$ for all $i$,
then $H$ is associative on $\bigcup_{i \in \iota} A_i$. -/
theorem associative_of_isAltAssoc_blocks [LinearOrder ι] {H : α → α → α}
    (hcomm : ∀ a b, H a b = H b a) (A : ι → Set α)
    (h_iii : ∀ ⦃i j k : ι⦄, i < j → j < k → IsAltAssoc H (A i) (A j) (A k))
    (h_iij : ∀ ⦃i j : ι⦄, i < j → IsAltAssoc H (A i) (A i) (A j))
    (h_ijj : ∀ ⦃i j : ι⦄, i < j → IsAltAssoc H (A i) (A j) (A j))
    (h_diag : ∀ i : ι, IsAltAssoc H (A i) (A i) (A i)) :
    ∀ x ∈ ⋃ i, A i, ∀ y ∈ ⋃ i, A i, ∀ z ∈ ⋃ i, A i, H (H x y) z = H x (H y z) := by
  refine associative_of_isAltAssoc hcomm A ?_
  intro i j k hij hjk
  rcases eq_or_lt_of_le hij with rfl | hij' <;> rcases eq_or_lt_of_le hjk with rfl | hjk'
  · exact h_diag i
  · exact h_iij hjk'
  · exact h_ijj hij'
  · exact h_iii hij' hjk'

end PartitionAssociativity

section Witnesses

/-- On any nontrivial bounded lattice, the constant `⊥` operation is a $t$-subnorm that is not a
$t$-norm. -/
lemma exists_isTSubnorm_not_isLatticeTNorm {L : Type*} [Lattice L] [BoundedOrder L]
    [Nontrivial L] : ∃ F : L → L → L, IsTSubnorm F ∧ ¬ IsLatticeTNorm F := by
  refine ⟨fun _ _ ↦ ⊥, const_bot_isTSubnorm, fun h ↦ ?_⟩
  exact bot_ne_top (h.top_left ⊤)

/-- On any nontrivial bounded lattice, the constant `⊤` operation is a $t$-subconorm that is not a
$t$-conorm. -/
lemma exists_isTSubconorm_not_isLatticeTConorm {L : Type*} [Lattice L] [BoundedOrder L]
    [Nontrivial L] : ∃ R : L → L → L, IsTSubconorm R ∧ ¬ IsLatticeTConorm R := by
  refine ⟨fun _ _ ↦ ⊤, const_top_isTSubconorm, fun h ↦ ?_⟩
  exact bot_ne_top (h.bot_left ⊥).symm

/-- Positive non-vacuity witness on `Fin 3` (`0 < 1 < 2`): `min` is a uninorm with neutral `2`,
and the constant `0` fails to be a uninorm at `1`. -/
lemma exists_isUninorm_and_not_isUninorm_fin_three :
    (∃ U : Fin 3 → Fin 3 → Fin 3, IsUninorm (2 : Fin 3) U) ∧
    (∃ U : Fin 3 → Fin 3 → Fin 3, ¬ IsUninorm (1 : Fin 3) U) := by
  refine ⟨⟨min, isUninorm_iff.mpr ⟨fun x y z ↦ by revert x y z; decide,
    fun x y ↦ by revert x y; decide,
    fun x₁ x₂ y₁ y₂ hx hy ↦ by revert x₁ x₂ y₁ y₂ hx hy; decide,
    fun x ↦ by revert x; decide⟩⟩, ⟨fun _ _ ↦ 0, fun h ↦ absurd (h.neut_left 1) (by decide)⟩⟩

end Witnesses

end Order
