module

public import Mathlib.Order.Closure
public import Mathlib.Order.FixedPoints

/-!
# Inflationary and Deflationary Operators, Poset Monads, and Fixed-Point Complete Lattices

This module develops inflationary (extensive) and deflationary (contractive) monotone operators on
preordered sets, semilattices, and complete lattices, idempotent poset monads (closure operators)
and comonads (interior operators), their order-dual symmetries and algebraic closure properties,
the Knaster–Tarski least fixed-point closure operator $S^\infty$ (`Order.closureFixedPoint`) and
greatest fixed-point interior operator $K_\infty$ (`Order.interiorFixedPoint`) with bridges to
`OrderHom.nextFixed`, `OrderHom.prevFixed`, `OrderHom.lfp`, and `OrderHom.gfp`, relativized
subfiber induction principles, and the induced complete lattice structures on
`Function.fixedPoints`.

## Main declarations

- `Order.IsInflationaryOperator`, `Order.IsDeflationaryOperator`,
  `Order.IsIdempotentPosetMonad`, `Order.IsIdempotentPosetComonad`: inflationary and deflationary
  monotone operators and idempotent poset monads and comonads on preorders, with order-dual
  equivalences, algebraic closure under identity, composition, iteration, binary joins, and binary
  meets, power-set fixed-point invariance laws, and bridges to `ClosureOperator`.
- `Order.closureFixedPoint`, `Order.interiorFixedPoint`,
  `Order.IsInflationaryOperator.closureOperator`,
  `Order.IsDeflationaryOperator.toDualClosureOperator`: least fixed-point closure operator
  $S^\infty$ and greatest fixed-point interior operator $K_\infty$ on a complete lattice, bridged
  to `OrderHom.nextFixed`, `OrderHom.prevFixed`, `OrderHom.lfp`, and `OrderHom.gfp`.
- `Order.closureFixedPoint_prop_of_sSup`, `Order.closureFixedPoint_prop_of_sInf`,
  `Order.interiorFixedPoint_prop_of_sInf`, `Order.interiorFixedPoint_prop_of_sSup`: relativized
  subfiber invariance principles for `Order.closureFixedPoint` and `Order.interiorFixedPoint`.
- `Order.IsInflationaryOperator.completeLatticeFixedPoints`,
  `Order.IsDeflationaryOperator.completeLatticeFixedPoints`: complete lattice structures directly on
  `Function.fixedPoints` with `@[simp]` coercion projections.

## References

* Loïc Paulevé, Sylvain Sené, *Non-deterministic updates of Boolean networks*, arXiv:2106.15372
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

section PosetOperatorsPreorder

variable {α : Type*} [Preorder α]

/-- An operator $T : \alpha \to \alpha$ on a preordered set is *inflationary* (extensive) if it is
monotone and satisfies $x \le T(x)$ for all $x \in \alpha$. -/
def IsInflationaryOperator (T : α → α) : Prop :=
  Monotone T ∧ ∀ x : α, x ≤ T x

/-- Definitional characterization of `Order.IsInflationaryOperator`. -/
theorem isInflationaryOperator_def (T : α → α) :
    IsInflationaryOperator T ↔ Monotone T ∧ ∀ x, x ≤ T x := Iff.rfl

/-- Unfolding characterization of `Order.IsInflationaryOperator`. -/
@[simp, grind =]
lemma isInflationaryOperator_iff (T : α → α) :
    IsInflationaryOperator T ↔ Monotone T ∧ ∀ x : α, x ≤ T x := Iff.rfl

/-- An inflationary operator on a preorder is monotone. -/
lemma IsInflationaryOperator.monotone {T : α → α} (hT : IsInflationaryOperator T) : Monotone T :=
  hT.1

/-- An inflationary operator on a preorder bounds its argument from above. -/
lemma IsInflationaryOperator.le_apply {T : α → α} (hT : IsInflationaryOperator T) (x : α) :
    x ≤ T x := hT.2 x

/-- The bundled `OrderHom` underlying an inflationary operator $T : \alpha \to \alpha$. -/
def IsInflationaryOperator.toOrderHom {T : α → α} (hT : IsInflationaryOperator T) : α →o α :=
  ⟨T, hT.1⟩

/-- Coercing `IsInflationaryOperator.toOrderHom` recovers the underlying function $T$. -/
@[simp, grind =]
lemma IsInflationaryOperator.coe_toOrderHom {T : α → α} (hT : IsInflationaryOperator T) :
    (hT.toOrderHom : α → α) = T := rfl

/-- An operator $T : \alpha \to \alpha$ on a preordered set is *deflationary* (contractive or
intensive) if it is monotone and satisfies $T(x) \le x$ for all $x \in \alpha$. -/
def IsDeflationaryOperator (T : α → α) : Prop :=
  Monotone T ∧ ∀ x : α, T x ≤ x

/-- Definitional characterization of `Order.IsDeflationaryOperator`. -/
theorem isDeflationaryOperator_def (T : α → α) :
    IsDeflationaryOperator T ↔ Monotone T ∧ ∀ x, T x ≤ x := Iff.rfl

/-- Unfolding characterization of `Order.IsDeflationaryOperator`. -/
@[simp, grind =]
lemma isDeflationaryOperator_iff (T : α → α) :
    IsDeflationaryOperator T ↔ Monotone T ∧ ∀ x : α, T x ≤ x := Iff.rfl

/-- A deflationary operator on a preorder is monotone. -/
lemma IsDeflationaryOperator.monotone {T : α → α} (hT : IsDeflationaryOperator T) : Monotone T :=
  hT.1

/-- A deflationary operator on a preorder bounds its argument from below. -/
lemma IsDeflationaryOperator.apply_le {T : α → α} (hT : IsDeflationaryOperator T) (x : α) :
    T x ≤ x := hT.2 x

/-- The bundled `OrderHom` underlying a deflationary operator $T : \alpha \to \alpha$. -/
def IsDeflationaryOperator.toOrderHom {T : α → α} (hT : IsDeflationaryOperator T) : α →o α :=
  ⟨T, hT.1⟩

/-- Coercing `IsDeflationaryOperator.toOrderHom` recovers the underlying function $T$. -/
@[simp, grind =]
lemma IsDeflationaryOperator.coe_toOrderHom {T : α → α} (hT : IsDeflationaryOperator T) :
    (hT.toOrderHom : α → α) = T := rfl

/-- An operator $M : \alpha \to \alpha$ on a preordered set is an *idempotent poset monad*
(closure operator) if it is monotone, inflationary ($x \le M(x)$), and idempotent
($M(M(x)) = M(x)$). -/
def IsIdempotentPosetMonad (M : α → α) : Prop :=
  Monotone M ∧ (∀ x : α, x ≤ M x) ∧ ∀ x : α, M (M x) = M x

/-- Definitional characterization of `Order.IsIdempotentPosetMonad`. -/
theorem isIdempotentPosetMonad_def (M : α → α) :
    IsIdempotentPosetMonad M ↔ Monotone M ∧ (∀ x, x ≤ M x) ∧ ∀ x, M (M x) = M x := Iff.rfl

/-- Unfolding characterization of `Order.IsIdempotentPosetMonad`. -/
@[simp, grind =]
lemma isIdempotentPosetMonad_iff (M : α → α) :
    IsIdempotentPosetMonad M ↔ Monotone M ∧ (∀ x : α, x ≤ M x) ∧ ∀ x : α, M (M x) = M x := Iff.rfl

/-- An idempotent poset monad on a preorder is inflationary. -/
lemma IsIdempotentPosetMonad.isInflationaryOperator {M : α → α} (hM : IsIdempotentPosetMonad M) :
    IsInflationaryOperator M := ⟨hM.1, hM.2.1⟩

/-- An idempotent poset monad on a preorder is idempotent. -/
lemma IsIdempotentPosetMonad.idem {M : α → α} (hM : IsIdempotentPosetMonad M) (x : α) :
    M (M x) = M x := hM.2.2 x

/-- For an idempotent poset monad $M : \alpha \to \alpha$, an element $x \in \alpha$ is fixed by $M$
if and only if $x$ lies in the image of $M$. -/
lemma IsIdempotentPosetMonad.fixed_iff {M : α → α} (hM : IsIdempotentPosetMonad M) (x : α) :
    M x = x ↔ ∃ y : α, x = M y :=
  ⟨fun hx ↦ ⟨x, hx.symm⟩, fun ⟨y, hy⟩ ↦ by rw [hy, hM.idem]⟩

/-- Any idempotent poset monad $M : \alpha \to \alpha$ on a preorder defines a
`ClosureOperator α`. -/
def IsIdempotentPosetMonad.toClosureOperator {M : α → α} (hM : IsIdempotentPosetMonad M) :
    ClosureOperator α where
  toFun := M
  monotone' := hM.1
  le_closure' := hM.2.1
  idempotent' := hM.2.2

/-- Evaluation of `IsIdempotentPosetMonad.toClosureOperator` at $x$ equals $M(x)$. -/
@[simp, grind =]
lemma IsIdempotentPosetMonad.toClosureOperator_apply {M : α → α} (hM : IsIdempotentPosetMonad M)
    (x : α) : hM.toClosureOperator x = M x := rfl

/-- Every `ClosureOperator α` on a preorder satisfies `Order.IsIdempotentPosetMonad`. -/
theorem _root_.ClosureOperator.isIdempotentPosetMonad (c : ClosureOperator α) :
    IsIdempotentPosetMonad c :=
  ⟨c.monotone, c.le_closure, c.idempotent⟩

/-- An operator $K : \alpha \to \alpha$ on a preordered set is an *idempotent poset comonad*
(interior or kernel operator) if it is monotone, deflationary ($K(x) \le x$), and idempotent
($K(K(x)) = K(x)$). -/
def IsIdempotentPosetComonad (K : α → α) : Prop :=
  Monotone K ∧ (∀ x : α, K x ≤ x) ∧ ∀ x : α, K (K x) = K x

/-- Definitional characterization of `Order.IsIdempotentPosetComonad`. -/
theorem isIdempotentPosetComonad_def (K : α → α) :
    IsIdempotentPosetComonad K ↔ Monotone K ∧ (∀ x, K x ≤ x) ∧ ∀ x, K (K x) = K x := Iff.rfl

/-- Unfolding characterization of `Order.IsIdempotentPosetComonad`. -/
@[simp, grind =]
lemma isIdempotentPosetComonad_iff (K : α → α) :
    IsIdempotentPosetComonad K ↔ Monotone K ∧ (∀ x : α, K x ≤ x) ∧ ∀ x : α, K (K x) = K x := Iff.rfl

/-- An idempotent poset comonad on a preorder is deflationary. -/
lemma IsIdempotentPosetComonad.isDeflationaryOperator {K : α → α}
    (hK : IsIdempotentPosetComonad K) : IsDeflationaryOperator K := ⟨hK.1, hK.2.1⟩

/-- An idempotent poset comonad on a preorder is idempotent. -/
lemma IsIdempotentPosetComonad.idem {K : α → α} (hK : IsIdempotentPosetComonad K) (x : α) :
    K (K x) = K x := hK.2.2 x

/-- For an idempotent poset comonad $K : \alpha \to \alpha$, an element $x \in \alpha$ is fixed by
$K$ if and only if $x$ lies in the image of $K$. -/
lemma IsIdempotentPosetComonad.fixed_iff {K : α → α} (hK : IsIdempotentPosetComonad K) (x : α) :
    K x = x ↔ ∃ y : α, x = K y :=
  ⟨fun hx ↦ ⟨x, hx.symm⟩, fun ⟨y, hy⟩ ↦ by rw [hy, hK.idem]⟩

/-- Conjugating an operator $T : \alpha \to \alpha$ to $\alpha^{\mathrm{op}}$ is inflationary if
and only if $T$ is deflationary. -/
@[grind =]
lemma isInflationaryOperator_toDual_iff (T : α → α) :
    IsInflationaryOperator (OrderDual.toDual ∘ T ∘ OrderDual.ofDual) ↔
      IsDeflationaryOperator T := by
  refine ⟨fun ⟨hmono, hle⟩ ↦ ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩,
    fun ⟨hmono, hle⟩ ↦ ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩⟩
  · exact OrderDual.toDual_le_toDual.mp (hmono (OrderDual.toDual_le_toDual.mpr hxy))
  · exact OrderDual.toDual_le_toDual.mp (hle (OrderDual.toDual x))
  · exact OrderDual.toDual_le_toDual.mpr (hmono (OrderDual.ofDual_le_ofDual.mpr hxy))
  · exact OrderDual.ofDual_le_ofDual.mp (hle (OrderDual.ofDual x))

/-- Conjugating an operator $T : \alpha \to \alpha$ to $\alpha^{\mathrm{op}}$ is deflationary if
and only if $T$ is inflationary. -/
@[grind =]
lemma isDeflationaryOperator_toDual_iff (T : α → α) :
    IsDeflationaryOperator (OrderDual.toDual ∘ T ∘ OrderDual.ofDual) ↔
      IsInflationaryOperator T := by
  refine ⟨fun ⟨hmono, hle⟩ ↦ ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩,
    fun ⟨hmono, hle⟩ ↦ ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩⟩
  · exact OrderDual.toDual_le_toDual.mp (hmono (OrderDual.toDual_le_toDual.mpr hxy))
  · exact OrderDual.toDual_le_toDual.mp (hle (OrderDual.toDual x))
  · exact OrderDual.toDual_le_toDual.mpr (hmono (OrderDual.ofDual_le_ofDual.mpr hxy))
  · exact OrderDual.ofDual_le_ofDual.mp (hle (OrderDual.ofDual x))

/-- An inflationary operator on $\alpha$ induces a deflationary operator on
$\alpha^{\mathrm{op}}$. -/
lemma IsInflationaryOperator.dual {T : α → α} (hT : IsInflationaryOperator T) :
    IsDeflationaryOperator (OrderDual.toDual ∘ T ∘ OrderDual.ofDual) :=
  (isDeflationaryOperator_toDual_iff T).mpr hT

/-- A deflationary operator on $\alpha$ induces an inflationary operator on
$\alpha^{\mathrm{op}}$. -/
lemma IsDeflationaryOperator.dual {T : α → α} (hT : IsDeflationaryOperator T) :
    IsInflationaryOperator (OrderDual.toDual ∘ T ∘ OrderDual.ofDual) :=
  (isInflationaryOperator_toDual_iff T).mpr hT

/-- Conjugating an operator $T : \alpha \to \alpha$ to $\alpha^{\mathrm{op}}$ is an idempotent poset
monad if and only if $T$ is an idempotent poset comonad. -/
@[grind =]
lemma isIdempotentPosetMonad_toDual_iff (T : α → α) :
    IsIdempotentPosetMonad (OrderDual.toDual ∘ T ∘ OrderDual.ofDual) ↔
      IsIdempotentPosetComonad T := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hmono, hle⟩ := (isInflationaryOperator_toDual_iff T).mp h.isInflationaryOperator
    exact ⟨hmono, hle, fun x ↦ congrArg OrderDual.ofDual (h.idem (OrderDual.toDual x))⟩
  · obtain ⟨hmono, hle⟩ := h.isDeflationaryOperator.dual
    refine ⟨hmono, hle, fun x ↦ ?_⟩
    simp only [Function.comp_apply, OrderDual.ofDual_toDual, h.idem]

/-- Conjugating an operator $T : \alpha \to \alpha$ to $\alpha^{\mathrm{op}}$ is an idempotent poset
comonad if and only if $T$ is an idempotent poset monad. -/
@[grind =]
lemma isIdempotentPosetComonad_toDual_iff (T : α → α) :
    IsIdempotentPosetComonad (OrderDual.toDual ∘ T ∘ OrderDual.ofDual) ↔
      IsIdempotentPosetMonad T := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hmono, hle⟩ := (isDeflationaryOperator_toDual_iff T).mp h.isDeflationaryOperator
    exact ⟨hmono, hle, fun x ↦ congrArg OrderDual.ofDual (h.idem (OrderDual.toDual x))⟩
  · obtain ⟨hmono, hle⟩ := h.isInflationaryOperator.dual
    refine ⟨hmono, hle, fun x ↦ ?_⟩
    simp only [Function.comp_apply, OrderDual.ofDual_toDual, h.idem]

/-- An idempotent poset monad on $\alpha$ induces an idempotent poset comonad on
$\alpha^{\mathrm{op}}$. -/
lemma IsIdempotentPosetMonad.dual {M : α → α} (hM : IsIdempotentPosetMonad M) :
    IsIdempotentPosetComonad (OrderDual.toDual ∘ M ∘ OrderDual.ofDual) :=
  (isIdempotentPosetComonad_toDual_iff M).mpr hM

/-- An idempotent poset comonad on $\alpha$ induces an idempotent poset monad on
$\alpha^{\mathrm{op}}$. -/
lemma IsIdempotentPosetComonad.dual {K : α → α} (hK : IsIdempotentPosetComonad K) :
    IsIdempotentPosetMonad (OrderDual.toDual ∘ K ∘ OrderDual.ofDual) :=
  (isIdempotentPosetMonad_toDual_iff K).mpr hK

/-- Any idempotent poset comonad $K : \alpha \to \alpha$ defines a `ClosureOperator αᵒᵈ` on the
order dual $\alpha^{\mathrm{op}}$. -/
def IsIdempotentPosetComonad.toDualClosureOperator {K : α → α}
    (hK : IsIdempotentPosetComonad K) : ClosureOperator αᵒᵈ :=
  hK.dual.toClosureOperator

/-- Evaluation of `IsIdempotentPosetComonad.toDualClosureOperator` on $\alpha^{\mathrm{op}}$. -/
@[simp, grind =]
lemma IsIdempotentPosetComonad.toDualClosureOperator_apply {K : α → α}
    (hK : IsIdempotentPosetComonad K) (x : αᵒᵈ) :
    hK.toDualClosureOperator x = OrderDual.toDual (K (OrderDual.ofDual x)) := rfl

end PosetOperatorsPreorder

section PosetOperatorClosure

/-- The identity map on any preorder is an idempotent poset monad. -/
lemma IsIdempotentPosetMonad.id {α : Type*} [Preorder α] :
    IsIdempotentPosetMonad (_root_.id : α → α) :=
  ⟨monotone_id, fun _ ↦ le_rfl, fun _ ↦ rfl⟩

/-- The identity map on any preorder is an idempotent poset comonad. -/
lemma IsIdempotentPosetComonad.id {α : Type*} [Preorder α] :
    IsIdempotentPosetComonad (_root_.id : α → α) :=
  ⟨monotone_id, fun _ ↦ le_rfl, fun _ ↦ rfl⟩

/-- The identity map on any preorder is an inflationary operator. -/
lemma IsInflationaryOperator.id {α : Type*} [Preorder α] :
    IsInflationaryOperator (_root_.id : α → α) :=
  IsIdempotentPosetMonad.id.isInflationaryOperator

/-- The identity map on any preorder is a deflationary operator. -/
lemma IsDeflationaryOperator.id {α : Type*} [Preorder α] :
    IsDeflationaryOperator (_root_.id : α → α) :=
  IsIdempotentPosetComonad.id.isDeflationaryOperator

/-- The composition $T_2 \circ T_1$ of two inflationary operators on a preorder is inflationary. -/
lemma IsInflationaryOperator.comp {α : Type*} [Preorder α] {T₂ T₁ : α → α}
    (h₂ : IsInflationaryOperator T₂) (h₁ : IsInflationaryOperator T₁) :
    IsInflationaryOperator (T₂ ∘ T₁) :=
  ⟨h₂.monotone.comp h₁.monotone, fun x ↦ (h₁.le_apply x).trans (h₂.le_apply (T₁ x))⟩

/-- The composition $T_2 \circ T_1$ of two deflationary operators on a preorder is deflationary. -/
lemma IsDeflationaryOperator.comp {α : Type*} [Preorder α] {T₂ T₁ : α → α}
    (h₂ : IsDeflationaryOperator T₂) (h₁ : IsDeflationaryOperator T₁) :
    IsDeflationaryOperator (T₂ ∘ T₁) :=
  ⟨h₂.monotone.comp h₁.monotone, fun x ↦ (h₂.apply_le (T₁ x)).trans (h₁.apply_le x)⟩

/-- Every finite iterate $T^{[n]}$ of an inflationary operator $T$ on a preorder is inflationary. -/
lemma IsInflationaryOperator.iterate {α : Type*} [Preorder α] {T : α → α}
    (hT : IsInflationaryOperator T) (n : ℕ) :
    IsInflationaryOperator (T^[n]) := by
  induction n with
  | zero => exact IsInflationaryOperator.id
  | succ n ih => simpa only [Function.iterate_succ'] using hT.comp ih

/-- Every finite iterate $T^{[n]}$ of a deflationary operator $T$ on a preorder is deflationary. -/
lemma IsDeflationaryOperator.iterate {α : Type*} [Preorder α] {T : α → α}
    (hT : IsDeflationaryOperator T) (n : ℕ) :
    IsDeflationaryOperator (T^[n]) := by
  induction n with
  | zero => exact IsDeflationaryOperator.id
  | succ n ih => simpa only [Function.iterate_succ'] using hT.comp ih

/-- Pointwise binary join $T_1 \sqcup T_2$ of inflationary operators in a join-semilattice is
inflationary. -/
lemma IsInflationaryOperator.sup {α : Type*} [SemilatticeSup α] {T₁ T₂ : α → α}
    (h₁ : IsInflationaryOperator T₁) (h₂ : IsInflationaryOperator T₂) :
    IsInflationaryOperator (T₁ ⊔ T₂) :=
  ⟨h₁.monotone.sup h₂.monotone, fun x ↦ (h₁.le_apply x).trans le_sup_left⟩

/-- Pointwise binary join $T_1 \sqcup T_2$ of deflationary operators in a join-semilattice is
deflationary. -/
lemma IsDeflationaryOperator.sup {α : Type*} [SemilatticeSup α] {T₁ T₂ : α → α}
    (h₁ : IsDeflationaryOperator T₁) (h₂ : IsDeflationaryOperator T₂) :
    IsDeflationaryOperator (T₁ ⊔ T₂) :=
  ⟨h₁.monotone.sup h₂.monotone, fun x ↦ sup_le (h₁.apply_le x) (h₂.apply_le x)⟩

/-- Pointwise binary meet $T_1 \sqcap T_2$ of inflationary operators in a meet-semilattice is
inflationary. -/
lemma IsInflationaryOperator.inf {α : Type*} [SemilatticeInf α] {T₁ T₂ : α → α}
    (h₁ : IsInflationaryOperator T₁) (h₂ : IsInflationaryOperator T₂) :
    IsInflationaryOperator (T₁ ⊓ T₂) :=
  ⟨h₁.monotone.inf h₂.monotone, fun x ↦ le_inf (h₁.le_apply x) (h₂.le_apply x)⟩

/-- Pointwise binary meet $T_1 \sqcap T_2$ of deflationary operators in a meet-semilattice is
deflationary. -/
lemma IsDeflationaryOperator.inf {α : Type*} [SemilatticeInf α] {T₁ T₂ : α → α}
    (h₁ : IsDeflationaryOperator T₁) (h₂ : IsDeflationaryOperator T₂) :
    IsDeflationaryOperator (T₁ ⊓ T₂) :=
  ⟨h₁.monotone.inf h₂.monotone, fun x ↦ inf_le_left.trans (h₁.apply_le x)⟩

/-- If $M(p) = p$ for an idempotent poset monad $M$ on a preorder $\alpha$ and $s \le p$, then
$M(s) \le p$. -/
theorem IsIdempotentPosetMonad.apply_le_of_fixed {α : Type*} [Preorder α] {M : α → α}
    (hM : IsIdempotentPosetMonad M) {p s : α} (hp : M p = p) (hs : s ≤ p) :
    M s ≤ p :=
  hp ▸ hM.isInflationaryOperator.monotone hs

/-- If $p$ is fixed by an idempotent poset comonad $K$ on a preorder $\alpha$ and $p \le s$, then
$p \le K(s)$. -/
theorem IsIdempotentPosetComonad.le_apply_of_fixed {α : Type*} [Preorder α] {K : α → α}
    (hK : IsIdempotentPosetComonad K) {p s : α} (hp : K p = p) (hs : p ≤ s) : p ≤ K s :=
  hp ▸ hK.isDeflationaryOperator.monotone hs

/-- If $M(P) = P$ for an idempotent poset monad $M$ on $\mathcal{P}(\alpha)$ (`Set α`) and
$S_0 \subseteq P$, then $M(S_0) \subseteq P$. -/
theorem IsIdempotentPosetMonad.subset_of_fixed {α : Type*} {M : Set α → Set α}
    (hM : IsIdempotentPosetMonad M) {P S₀ : Set α} (hP : M P = P) (hS₀ : S₀ ⊆ P) :
    M S₀ ⊆ P :=
  hM.apply_le_of_fixed hP hS₀

/-- Outside an $M$-fixed superset $P$ of $S_0$ for an idempotent poset monad $M$ on `Set α`,
membership in $M(S_0)$ coincides with membership in $S_0$. -/
theorem IsIdempotentPosetMonad.mem_iff_of_fixed_of_notMem {α : Type*} {M : Set α → Set α}
    (hM : IsIdempotentPosetMonad M) {P S₀ : Set α} (hP : M P = P) (hS₀ : S₀ ⊆ P) {y : α}
    (hy : y ∉ P) : y ∈ M S₀ ↔ y ∈ S₀ :=
  ⟨fun hm ↦ False.elim (hy (hM.subset_of_fixed hP hS₀ hm)),
    fun h₀ ↦ hM.isInflationaryOperator.le_apply S₀ h₀⟩

end PosetOperatorClosure

section PosetOperatorsCompleteLattice

variable {α : Type*} [CompleteLattice α]

/-- Given an operator $T : \alpha \to \alpha$ on a complete lattice, the *Knaster–Tarski closure
fixed-point operator* $\mathrm{closureFixedPoint}(T)(s) := \inf \{ t \in \alpha \mid s \le t
\wedge T(t) \le t \}$ is the least $T$-prefixed point above $s$. -/
def closureFixedPoint (T : α → α) (s : α) : α := sInf {t : α | s ≤ t ∧ T t ≤ t}

/-- Definitional formula for `Order.closureFixedPoint`. -/
theorem closureFixedPoint_def (T : α → α) (s : α) :
    closureFixedPoint T s = sInf {t | s ≤ t ∧ T t ≤ t} := rfl

/-- Explicit `sInf` representation of `Order.closureFixedPoint`. -/
lemma closureFixedPoint_eq_sInf (T : α → α) (s : α) :
    closureFixedPoint T s = sInf {t : α | s ≤ t ∧ T t ≤ t} := rfl

/-- Every element $s \in \alpha$ lies below $\mathrm{closureFixedPoint}(T)(s)$. -/
lemma le_closureFixedPoint (T : α → α) (s : α) : s ≤ closureFixedPoint T s :=
  le_sInf fun _ ht ↦ ht.1

/-- Any $T$-prefixed point $t \ge s$ bounds $\mathrm{closureFixedPoint}(T)(s)$ from above. -/
lemma closureFixedPoint_le {T : α → α} {s t : α} (hst : s ≤ t) (ht : T t ≤ t) :
    closureFixedPoint T s ≤ t := sInf_le ⟨hst, ht⟩

/-- Greatest-lower-bound universal property of `Order.closureFixedPoint`: an element $a$ lies below
$\mathrm{closureFixedPoint}(T)(s)$ if and only if $a \le t$ for every $T$-prefixed point $t$ above
$s$. -/
lemma le_closureFixedPoint_iff {T : α → α} {a s : α} :
    a ≤ closureFixedPoint T s ↔ ∀ t, s ≤ t → T t ≤ t → a ≤ t :=
  ⟨fun h _ hst ht ↦ h.trans (closureFixedPoint_le hst ht),
    fun h ↦ le_sInf fun t ⟨hst, ht⟩ ↦ h t hst ht⟩

/-- Any fixed point $t \ge s$ of $T$ bounds $\mathrm{closureFixedPoint}(T)(s)$ from above. -/
lemma closureFixedPoint_le_of_fixed {T : α → α} {s t : α} (hst : s ≤ t) (ht : T t = t) :
    closureFixedPoint T s ≤ t := closureFixedPoint_le hst ht.le

/-- The closure fixed-point operator $\mathrm{closureFixedPoint}(T)$ is monotone. -/
@[mono]
lemma closureFixedPoint_mono (T : α → α) : Monotone (closureFixedPoint T) :=
  fun _ _ h ↦ le_sInf fun _ ⟨ht₁, ht₂⟩ ↦ closureFixedPoint_le (h.trans ht₁) ht₂

/-- `Order.closureFixedPoint` preserves inequalities. -/
@[gcongr]
lemma closureFixedPoint_le_closureFixedPoint {T : α → α} {s₁ s₂ : α} (h : s₁ ≤ s₂) :
    closureFixedPoint T s₁ ≤ closureFixedPoint T s₂ :=
  closureFixedPoint_mono T h

/-- For any operator $T$ on a complete lattice, $\mathrm{closureFixedPoint}(T)(\top) = \top$. -/
@[simp, grind =]
lemma closureFixedPoint_top (T : α → α) : closureFixedPoint T ⊤ = ⊤ :=
  top_unique (le_closureFixedPoint T ⊤)

/-- For an inflationary operator $T : \alpha \to \alpha$ on a complete lattice, the infimum of
$T$-prefixed points above $s$ equals the infimum of $T$-fixed points above $s$. -/
theorem IsInflationaryOperator.closureFixedPoint_eq_sInf_fixed {T : α → α}
    (hT : IsInflationaryOperator T) (s : α) :
    closureFixedPoint T s = sInf {t : α | s ≤ t ∧ T t = t} := by
  rw [closureFixedPoint_eq_sInf]
  congr 1
  ext t
  exact ⟨fun ⟨hst, ht⟩ ↦ ⟨hst, le_antisymm ht (hT.le_apply t)⟩,
    fun ⟨hst, ht⟩ ↦ ⟨hst, ht.le⟩⟩

/-- *Knaster–Tarski Fixed-Point Theorem, Inflationary / Closure Form*: For any inflationary
operator $T$ on a complete lattice, $\mathrm{closureFixedPoint}(T)(s)$ is a fixed point of $T$. -/
theorem IsInflationaryOperator.closureFixedPoint_fixed {T : α → α}
    (hT : IsInflationaryOperator T) (s : α) :
    T (closureFixedPoint T s) = closureFixedPoint T s := by
  have hle : T (closureFixedPoint T s) ≤ closureFixedPoint T s :=
    le_closureFixedPoint_iff.mpr fun t hst ht ↦ (hT.monotone (closureFixedPoint_le hst ht)).trans ht
  exact le_antisymm hle (hT.le_apply _)

/-- For an inflationary operator $T$ on a complete lattice, $\mathrm{closureFixedPoint}(T)(s) = s$
if and only if $T(s) = s$. -/
lemma IsInflationaryOperator.closureFixedPoint_eq_self_iff {T : α → α}
    (hT : IsInflationaryOperator T) (s : α) :
    closureFixedPoint T s = s ↔ T s = s :=
  ⟨fun h ↦ h ▸ hT.closureFixedPoint_fixed s,
    fun h ↦ le_antisymm (closureFixedPoint_le_of_fixed le_rfl h) (le_closureFixedPoint T s)⟩

/-- Idempotence of $\mathrm{closureFixedPoint}(T)$ for any inflationary operator $T$. -/
@[grind =]
lemma IsInflationaryOperator.closureFixedPoint_idem {T : α → α}
    (hT : IsInflationaryOperator T) (s : α) :
    closureFixedPoint T (closureFixedPoint T s) = closureFixedPoint T s :=
  (hT.closureFixedPoint_eq_self_iff _).mpr (hT.closureFixedPoint_fixed s)

/-- For any inflationary operator $T$ on a complete lattice, $\mathrm{closureFixedPoint}(T)$ is an
idempotent poset monad (closure operator). -/
theorem IsInflationaryOperator.isIdempotentPosetMonad_closureFixedPoint {T : α → α}
    (hT : IsInflationaryOperator T) : IsIdempotentPosetMonad (closureFixedPoint T) :=
  ⟨closureFixedPoint_mono T, le_closureFixedPoint T, hT.closureFixedPoint_idem⟩

/-- The Knaster–Tarski closure fixed-point operator of an inflationary operator $T$ packaged as a
`ClosureOperator α`. -/
def IsInflationaryOperator.closureOperator {T : α → α}
    (hT : IsInflationaryOperator T) : ClosureOperator α :=
  hT.isIdempotentPosetMonad_closureFixedPoint.toClosureOperator

/-- Evaluation of `IsInflationaryOperator.closureOperator` at $s$ equals
`Order.closureFixedPoint`. -/
@[simp, grind =]
lemma IsInflationaryOperator.closureOperator_apply {T : α → α}
    (hT : IsInflationaryOperator T) (s : α) :
    hT.closureOperator s = closureFixedPoint T s := rfl

/-- For an inflationary operator $T$, $\mathrm{closureFixedPoint}(T)(s)$ agrees with
`OrderHom.nextFixed` applied to $s$. -/
theorem IsInflationaryOperator.closureFixedPoint_eq_nextFixed {T : α → α}
    (hT : IsInflationaryOperator T) (s : α) :
    closureFixedPoint T s = hT.toOrderHom.nextFixed s (hT.le_apply s) :=
  le_antisymm
    (closureFixedPoint_le (hT.toOrderHom.le_nextFixed (hT.le_apply s))
      (hT.toOrderHom.nextFixed s (hT.le_apply s)).property.le)
    (Subtype.coe_le_coe.mpr <|
      hT.toOrderHom.nextFixed_le (hT.le_apply s) (y := ⟨_, hT.closureFixedPoint_fixed s⟩)
        (le_closureFixedPoint T s))

/-- For an inflationary operator $T$, $\mathrm{closureFixedPoint}(T)(\bot)$ agrees with the least
fixed point `OrderHom.lfp` of $T$. -/
theorem IsInflationaryOperator.closureFixedPoint_bot_eq_lfp {T : α → α}
    (hT : IsInflationaryOperator T) :
    closureFixedPoint T ⊥ = hT.toOrderHom.lfp :=
  le_antisymm (closureFixedPoint_le bot_le hT.toOrderHom.map_lfp.le)
    (hT.toOrderHom.lfp_le (hT.closureFixedPoint_fixed ⊥).le)

/-- Given an operator $T : \alpha \to \alpha$ on a complete lattice, the *Knaster–Tarski interior
fixed-point operator* $\mathrm{interiorFixedPoint}(T)(s) := \sup \{ t \in \alpha \mid t \le s
\wedge t \le T(t) \}$ is the greatest $T$-postfixed point below $s$. -/
def interiorFixedPoint (T : α → α) (s : α) : α := sSup {t : α | t ≤ s ∧ t ≤ T t}

/-- Definitional formula for `Order.interiorFixedPoint`. -/
theorem interiorFixedPoint_def (T : α → α) (s : α) :
    interiorFixedPoint T s = sSup {t | t ≤ s ∧ t ≤ T t} := rfl

/-- Explicit `sSup` representation of `Order.interiorFixedPoint`. -/
lemma interiorFixedPoint_eq_sSup (T : α → α) (s : α) :
    interiorFixedPoint T s = sSup {t : α | t ≤ s ∧ t ≤ T t} := rfl

/-- Every element $s \in \alpha$ bounds $\mathrm{interiorFixedPoint}(T)(s)$ from above. -/
lemma interiorFixedPoint_le (T : α → α) (s : α) : interiorFixedPoint T s ≤ s :=
  sSup_le fun _ ht ↦ ht.1

/-- Any $T$-postfixed point $t \le s$ lies below $\mathrm{interiorFixedPoint}(T)(s)$. -/
lemma le_interiorFixedPoint {T : α → α} {s t : α} (hts : t ≤ s) (ht : t ≤ T t) :
    t ≤ interiorFixedPoint T s := le_sSup ⟨hts, ht⟩

/-- Least-upper-bound universal property of `Order.interiorFixedPoint`:
$\mathrm{interiorFixedPoint}(T)(s) \le a$ if and only if $t \le a$ for every $T$-postfixed point $t$
below $s$. -/
lemma interiorFixedPoint_le_iff {T : α → α} {s a : α} :
    interiorFixedPoint T s ≤ a ↔ ∀ t, t ≤ s → t ≤ T t → t ≤ a :=
  ⟨fun h _ hts ht ↦ (le_interiorFixedPoint hts ht).trans h,
    fun h ↦ sSup_le fun t ⟨hts, ht⟩ ↦ h t hts ht⟩

/-- Any fixed point $t \le s$ of $T$ lies below $\mathrm{interiorFixedPoint}(T)(s)$. -/
lemma le_interiorFixedPoint_of_fixed {T : α → α} {s t : α} (hts : t ≤ s) (ht : T t = t) :
    t ≤ interiorFixedPoint T s := le_interiorFixedPoint hts ht.symm.le

/-- The interior fixed-point operator $\mathrm{interiorFixedPoint}(T)$ is monotone. -/
@[mono]
lemma interiorFixedPoint_mono (T : α → α) : Monotone (interiorFixedPoint T) :=
  fun _ _ h ↦ sSup_le fun _ ⟨ht₁, ht₂⟩ ↦ le_interiorFixedPoint (ht₁.trans h) ht₂

/-- `Order.interiorFixedPoint` preserves inequalities. -/
@[gcongr]
lemma interiorFixedPoint_le_interiorFixedPoint {T : α → α} {s₁ s₂ : α} (h : s₁ ≤ s₂) :
    interiorFixedPoint T s₁ ≤ interiorFixedPoint T s₂ :=
  interiorFixedPoint_mono T h

/-- For any operator $T$ on a complete lattice, $\mathrm{interiorFixedPoint}(T)(\bot) = \bot$. -/
@[simp, grind =]
lemma interiorFixedPoint_bot (T : α → α) : interiorFixedPoint T ⊥ = ⊥ :=
  bot_unique (interiorFixedPoint_le T ⊥)

/-- Order-dual representation of $\mathrm{interiorFixedPoint}(T)$ via
$\mathrm{closureFixedPoint}$ on $\alpha^{\mathrm{op}}$. -/
theorem interiorFixedPoint_eq_ofDual (T : α → α) (s : α) :
    interiorFixedPoint T s =
      OrderDual.ofDual
        (closureFixedPoint (OrderDual.toDual ∘ T ∘ OrderDual.ofDual) (OrderDual.toDual s)) := by
  refine le_antisymm ?_ ?_
  · refine interiorFixedPoint_le_iff.mpr fun t hts ht ↦ OrderDual.toDual_le_toDual.mp ?_
    rw [OrderDual.toDual_ofDual]
    exact closureFixedPoint_le (OrderDual.toDual_le_toDual.mpr hts)
      (OrderDual.toDual_le_toDual.mpr ht)
  · refine OrderDual.toDual_le_toDual.mp ?_
    rw [← OrderDual.ofDual_toDual
      (closureFixedPoint (OrderDual.toDual ∘ T ∘ OrderDual.ofDual) (OrderDual.toDual s))]
    exact le_closureFixedPoint_iff.mpr fun t hst ht ↦ OrderDual.toDual_le_toDual.mpr
      (le_interiorFixedPoint (OrderDual.toDual_le_toDual.mp hst)
        (OrderDual.toDual_le_toDual.mp ht))

/-- For a deflationary operator $T : \alpha \to \alpha$ on a complete lattice, the supremum of
$T$-postfixed points below $s$ equals the supremum of $T$-fixed points below $s$. -/
theorem IsDeflationaryOperator.interiorFixedPoint_eq_sSup_fixed {T : α → α}
    (hT : IsDeflationaryOperator T) (s : α) :
    interiorFixedPoint T s = sSup {t : α | t ≤ s ∧ T t = t} := by
  rw [interiorFixedPoint_eq_sSup]
  congr 1
  ext t
  exact ⟨fun ⟨hts, ht⟩ ↦ ⟨hts, le_antisymm (hT.apply_le t) ht⟩,
    fun ⟨hts, ht⟩ ↦ ⟨hts, ht.symm.le⟩⟩

/-- *Knaster–Tarski Fixed-Point Theorem, Deflationary / Interior Form*: For any deflationary
operator $T$ on a complete lattice, $\mathrm{interiorFixedPoint}(T)(s)$ is a fixed point of $T$. -/
theorem IsDeflationaryOperator.interiorFixedPoint_fixed {T : α → α}
    (hT : IsDeflationaryOperator T) (s : α) :
    T (interiorFixedPoint T s) = interiorFixedPoint T s := by
  have hge : interiorFixedPoint T s ≤ T (interiorFixedPoint T s) :=
    interiorFixedPoint_le_iff.mpr fun t hts ht ↦
      ht.trans (hT.monotone (le_interiorFixedPoint hts ht))
  exact le_antisymm (hT.apply_le _) hge

/-- For a deflationary operator $T$ on a complete lattice, $\mathrm{interiorFixedPoint}(T)(s) = s$
if and only if $T(s) = s$. -/
lemma IsDeflationaryOperator.interiorFixedPoint_eq_self_iff {T : α → α}
    (hT : IsDeflationaryOperator T) (s : α) :
    interiorFixedPoint T s = s ↔ T s = s :=
  ⟨fun h ↦ h ▸ hT.interiorFixedPoint_fixed s,
    fun h ↦ le_antisymm (interiorFixedPoint_le T s) (le_interiorFixedPoint_of_fixed le_rfl h)⟩

/-- Idempotence of $\mathrm{interiorFixedPoint}(T)$ for any deflationary operator $T$. -/
@[grind =]
lemma IsDeflationaryOperator.interiorFixedPoint_idem {T : α → α}
    (hT : IsDeflationaryOperator T) (s : α) :
    interiorFixedPoint T (interiorFixedPoint T s) = interiorFixedPoint T s :=
  (hT.interiorFixedPoint_eq_self_iff _).mpr (hT.interiorFixedPoint_fixed s)

/-- For any deflationary operator $T$ on a complete lattice, $\mathrm{interiorFixedPoint}(T)$ is an
idempotent poset comonad (interior operator). -/
theorem IsDeflationaryOperator.isIdempotentPosetComonad_interiorFixedPoint {T : α → α}
    (hT : IsDeflationaryOperator T) : IsIdempotentPosetComonad (interiorFixedPoint T) :=
  ⟨interiorFixedPoint_mono T, interiorFixedPoint_le T, hT.interiorFixedPoint_idem⟩

/-- The Knaster–Tarski interior fixed-point operator of a deflationary operator $T$ packaged as a
`ClosureOperator αᵒᵈ` on the order dual $\alpha^{\mathrm{op}}$. -/
def IsDeflationaryOperator.toDualClosureOperator {T : α → α}
    (hT : IsDeflationaryOperator T) : ClosureOperator αᵒᵈ :=
  hT.isIdempotentPosetComonad_interiorFixedPoint.toDualClosureOperator

/-- Evaluation of `IsDeflationaryOperator.toDualClosureOperator` on $\alpha^{\mathrm{op}}$ via
`Order.interiorFixedPoint`. -/
@[simp, grind =]
lemma IsDeflationaryOperator.toDualClosureOperator_apply {T : α → α}
    (hT : IsDeflationaryOperator T) (s : αᵒᵈ) :
    hT.toDualClosureOperator s =
      OrderDual.toDual (interiorFixedPoint T (OrderDual.ofDual s)) := rfl

/-- For a deflationary operator $T$, $\mathrm{interiorFixedPoint}(T)(s)$ agrees with
`OrderHom.prevFixed` applied to $s$. -/
theorem IsDeflationaryOperator.interiorFixedPoint_eq_prevFixed {T : α → α}
    (hT : IsDeflationaryOperator T) (s : α) :
    interiorFixedPoint T s = hT.toOrderHom.prevFixed s (hT.apply_le s) :=
  le_antisymm
    (Subtype.coe_le_coe.mpr <|
      hT.toOrderHom.le_prevFixed (hT.apply_le s) (y := ⟨_, hT.interiorFixedPoint_fixed s⟩)
        (interiorFixedPoint_le T s))
    (le_interiorFixedPoint (hT.toOrderHom.prevFixed_le (hT.apply_le s))
      (hT.toOrderHom.prevFixed s (hT.apply_le s)).property.symm.le)

/-- For a deflationary operator $T$, $\mathrm{interiorFixedPoint}(T)(\top)$ agrees with the
greatest fixed point `OrderHom.gfp` of $T$. -/
theorem IsDeflationaryOperator.interiorFixedPoint_top_eq_gfp {T : α → α}
    (hT : IsDeflationaryOperator T) :
    interiorFixedPoint T ⊤ = hT.toOrderHom.gfp :=
  le_antisymm (hT.toOrderHom.le_gfp (hT.interiorFixedPoint_fixed ⊤).symm.le)
    (le_interiorFixedPoint le_top hT.toOrderHom.map_gfp.symm.le)

/-- *Relativized Subfiber Induction Principle for `Order.closureFixedPoint` (via `sSup`)*: If a
predicate $P$ on a complete lattice holds at $s$, is preserved by an inflationary operator $T$ on
elements above $s$, and is closed under arbitrary suprema, then $P$ holds at
$\mathrm{closureFixedPoint}(T)(s)$. -/
theorem closureFixedPoint_prop_of_sSup {T : α → α} (hT : IsInflationaryOperator T)
    {P : α → Prop} {s : α} (hs : P s) (hTP : ∀ t : α, s ≤ t → P t → P (T t))
    (hSup : ∀ A : Set α, (∀ a ∈ A, P a) → P (sSup A)) :
    P (closureFixedPoint T s) := by
  let A : Set α := {a : α | s ≤ a ∧ a ≤ closureFixedPoint T s ∧ P a}
  let u : α := sSup A
  have hsA : s ∈ A := ⟨le_rfl, le_closureFixedPoint T s, hs⟩
  have hsu : s ≤ u := le_sSup hsA
  have hud : u ≤ closureFixedPoint T s := sSup_le fun _ ha ↦ ha.2.1
  have hPu : P u := hSup A fun _ ha ↦ ha.2.2
  have hTuA : T u ∈ A := ⟨hsu.trans (hT.le_apply u),
    (hT.monotone hud).trans (hT.closureFixedPoint_fixed s).le, hTP u hsu hPu⟩
  have hdu : closureFixedPoint T s ≤ u := closureFixedPoint_le hsu (le_sSup hTuA)
  exact le_antisymm hud hdu ▸ hPu

/-- *Infimum Subfiber Induction Principle for `Order.closureFixedPoint` (via `sInf`)*: If $P$ holds
on all $T$-prefixed points above $s$ and is closed under arbitrary infima, then $P$ holds at
$\mathrm{closureFixedPoint}(T)(s)$. -/
theorem closureFixedPoint_prop_of_sInf (T : α → α) {P : α → Prop} (s : α)
    (hPref : ∀ t : α, s ≤ t → T t ≤ t → P t)
    (hInf : ∀ A : Set α, (∀ a ∈ A, P a) → P (sInf A)) :
    P (closureFixedPoint T s) :=
  hInf {t : α | s ≤ t ∧ T t ≤ t} fun _ ht ↦ hPref _ ht.1 ht.2

/-- *Dual Relativized Subfiber Induction Principle for `Order.interiorFixedPoint` (via `sInf`)*: If
a predicate $P$ on a complete lattice holds at $s$, is preserved by a deflationary operator $T$ on
elements below $s$, and is closed under arbitrary infima, then $P$ holds at
$\mathrm{interiorFixedPoint}(T)(s)$. -/
theorem interiorFixedPoint_prop_of_sInf {T : α → α} (hT : IsDeflationaryOperator T)
    {P : α → Prop} {s : α} (hs : P s) (hTP : ∀ t : α, t ≤ s → P t → P (T t))
    (hInf : ∀ A : Set α, (∀ a ∈ A, P a) → P (sInf A)) :
    P (interiorFixedPoint T s) := by
  let B : Set α := {b : α | interiorFixedPoint T s ≤ b ∧ b ≤ s ∧ P b}
  let u : α := sInf B
  have hsB : s ∈ B := ⟨interiorFixedPoint_le T s, le_rfl, hs⟩
  have hus : u ≤ s := sInf_le hsB
  have hdu : interiorFixedPoint T s ≤ u := le_sInf fun _ hb ↦ hb.1
  have hPu : P u := hInf B fun _ hb ↦ hb.2.2
  have hTuB : T u ∈ B := ⟨(hT.interiorFixedPoint_fixed s).symm.le.trans (hT.monotone hdu),
    (hT.apply_le u).trans hus, hTP u hus hPu⟩
  have hud : u ≤ interiorFixedPoint T s := le_interiorFixedPoint hus (sInf_le hTuB)
  exact le_antisymm hdu hud ▸ hPu

/-- *Supremum Subfiber Induction Principle for `Order.interiorFixedPoint` (via `sSup`)*: If $P$
holds on all $T$-postfixed points below $s$ and is closed under arbitrary suprema, then $P$ holds at
$\mathrm{interiorFixedPoint}(T)(s)$. -/
theorem interiorFixedPoint_prop_of_sSup (T : α → α) {P : α → Prop} (s : α)
    (hPost : ∀ t : α, t ≤ s → t ≤ T t → P t)
    (hSup : ∀ A : Set α, (∀ a ∈ A, P a) → P (sSup A)) :
    P (interiorFixedPoint T s) :=
  hSup {t : α | t ≤ s ∧ t ≤ T t} fun _ ht ↦ hPost _ ht.1 ht.2

/-- The infimum in $\alpha$ of any set of fixed points of an inflationary operator $T$ is a fixed
point of $T$. -/
lemma IsInflationaryOperator.sInf_mem_fixedPoints {T : α → α} (hT : IsInflationaryOperator T)
    (A : Set (Function.fixedPoints T)) :
    sInf (Subtype.val '' A) ∈ Function.fixedPoints T := by
  refine le_antisymm (le_sInf ?_) (hT.le_apply _)
  rintro _ ⟨x, hx, rfl⟩
  exact (hT.monotone (sInf_le (Set.mem_image_of_mem Subtype.val hx))).trans x.property.le

/-- The supremum in $\alpha$ of any set of fixed points of a deflationary operator $T$ is a fixed
point of $T$. -/
lemma IsDeflationaryOperator.sSup_mem_fixedPoints {T : α → α} (hT : IsDeflationaryOperator T)
    (A : Set (Function.fixedPoints T)) :
    sSup (Subtype.val '' A) ∈ Function.fixedPoints T := by
  refine le_antisymm (hT.apply_le _) (sSup_le ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact x.property.symm.le.trans (hT.monotone (le_sSup (Set.mem_image_of_mem Subtype.val hx)))

/-- The complete lattice structure on `Function.fixedPoints T` for an inflationary operator
$T : \alpha \to \alpha$, where infima, binary meets, and $\top$ are computed directly in $\alpha$,
while suprema, binary joins, and $\bot$ are computed by applying $\mathrm{closureFixedPoint}(T)$. -/
@[instance_reducible]
noncomputable def IsInflationaryOperator.completeLatticeFixedPoints {T : α → α}
    (hT : IsInflationaryOperator T) : CompleteLattice (Function.fixedPoints T) where
  sup x y := ⟨closureFixedPoint T (x.val ⊔ y.val), hT.closureFixedPoint_fixed _⟩
  le_sup_left _ _ := Subtype.coe_le_coe.mp <| le_sup_left.trans (le_closureFixedPoint T _)
  le_sup_right _ _ := Subtype.coe_le_coe.mp <| le_sup_right.trans (le_closureFixedPoint T _)
  sup_le _ _ z hxz hyz := closureFixedPoint_le (sup_le hxz hyz) z.property.le
  inf x y := ⟨x.val ⊓ y.val, le_antisymm
    (le_inf ((hT.monotone inf_le_left).trans x.property.le)
      ((hT.monotone inf_le_right).trans y.property.le))
    (hT.le_apply _)⟩
  inf_le_left _ _ := Subtype.coe_le_coe.mp inf_le_left
  inf_le_right _ _ := Subtype.coe_le_coe.mp inf_le_right
  le_inf _ _ _ hxy hxz := Subtype.coe_le_coe.mp (le_inf hxy hxz)
  sSup A := ⟨closureFixedPoint T (sSup (Subtype.val '' A)), hT.closureFixedPoint_fixed _⟩
  isLUB_sSup A := ⟨fun _ hx ↦ Subtype.coe_le_coe.mp <|
      (le_sSup (Set.mem_image_of_mem Subtype.val hx)).trans (le_closureFixedPoint T _),
    fun z hz ↦ closureFixedPoint_le (sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hz hx)) z.property.le⟩
  sInf A := ⟨sInf (Subtype.val '' A), hT.sInf_mem_fixedPoints A⟩
  isGLB_sInf A := ⟨fun _ hx ↦ Subtype.coe_le_coe.mp <|
      sInf_le (Set.mem_image_of_mem Subtype.val hx),
    fun _ hz ↦ Subtype.coe_le_coe.mp <| le_sInf (by rintro _ ⟨x, hx, rfl⟩; exact hz hx)⟩
  top := ⟨⊤, top_unique (hT.le_apply ⊤)⟩
  le_top _ := Subtype.coe_le_coe.mp le_top
  bot := ⟨closureFixedPoint T ⊥, hT.closureFixedPoint_fixed ⊥⟩
  bot_le x := closureFixedPoint_le bot_le x.property.le

/-- For inflationary $T$ on a complete lattice, fixed-point `sInf` coerces to ambient `sInf`. -/
@[simp]
lemma IsInflationaryOperator.coe_sInf_completeLatticeFixedPoints {T : α → α}
    (hT : IsInflationaryOperator T) (A : Set (Function.fixedPoints T)) :
    ((@sInf (Function.fixedPoints T) hT.completeLatticeFixedPoints.toInfSet A) : α) =
      sInf (Subtype.val '' A) := rfl

/-- For inflationary $T$ on a complete lattice, fixed-point meet coerces to ambient `⊓`. -/
@[simp]
lemma IsInflationaryOperator.coe_inf_completeLatticeFixedPoints {T : α → α}
    (hT : IsInflationaryOperator T) (x y : Function.fixedPoints T) :
    ((@Min.min (Function.fixedPoints T) hT.completeLatticeFixedPoints.toMin x y) : α) =
      (x : α) ⊓ (y : α) := rfl

/-- For inflationary $T$ on a complete lattice, fixed-point `⊤` coerces to ambient `⊤`. -/
@[simp]
lemma IsInflationaryOperator.coe_top_completeLatticeFixedPoints {T : α → α}
    (hT : IsInflationaryOperator T) :
    ((@Top.top (Function.fixedPoints T) hT.completeLatticeFixedPoints.toTop) : α) = ⊤ := rfl

/-- For inflationary $T$ on a complete lattice, fixed-point `sSup` applies `closureFixedPoint`. -/
@[simp]
lemma IsInflationaryOperator.coe_sSup_completeLatticeFixedPoints {T : α → α}
    (hT : IsInflationaryOperator T) (A : Set (Function.fixedPoints T)) :
    ((@sSup (Function.fixedPoints T) hT.completeLatticeFixedPoints.toSupSet A) : α) =
      closureFixedPoint T (sSup (Subtype.val '' A)) := rfl

/-- For inflationary $T$ on a complete lattice, fixed-point join applies `closureFixedPoint`. -/
@[simp]
lemma IsInflationaryOperator.coe_sup_completeLatticeFixedPoints {T : α → α}
    (hT : IsInflationaryOperator T) (x y : Function.fixedPoints T) :
    ((@Max.max (Function.fixedPoints T) hT.completeLatticeFixedPoints.toMax x y) : α) =
      closureFixedPoint T ((x : α) ⊔ (y : α)) := rfl

/-- For inflationary $T$ on a complete lattice, fixed-point `⊥` is `closureFixedPoint T ⊥`. -/
@[simp]
lemma IsInflationaryOperator.coe_bot_completeLatticeFixedPoints {T : α → α}
    (hT : IsInflationaryOperator T) :
    ((@Bot.bot (Function.fixedPoints T) hT.completeLatticeFixedPoints.toBot) : α) =
      closureFixedPoint T ⊥ := rfl

/-- The complete lattice structure on `Function.fixedPoints T` for a deflationary operator
$T : \alpha \to \alpha$, where suprema, binary joins, and $\bot$ are computed directly in $\alpha$,
while infima, binary meets, and $\top$ are computed by applying
$\mathrm{interiorFixedPoint}(T)$. -/
@[instance_reducible]
noncomputable def IsDeflationaryOperator.completeLatticeFixedPoints {T : α → α}
    (hT : IsDeflationaryOperator T) : CompleteLattice (Function.fixedPoints T) where
  sup x y := ⟨x.val ⊔ y.val, le_antisymm (hT.apply_le _)
    (sup_le (x.property.symm.le.trans (hT.monotone le_sup_left))
      (y.property.symm.le.trans (hT.monotone le_sup_right)))⟩
  le_sup_left _ _ := Subtype.coe_le_coe.mp le_sup_left
  le_sup_right _ _ := Subtype.coe_le_coe.mp le_sup_right
  sup_le _ _ _ hxz hyz := Subtype.coe_le_coe.mp (sup_le hxz hyz)
  inf x y := ⟨interiorFixedPoint T (x.val ⊓ y.val), hT.interiorFixedPoint_fixed _⟩
  inf_le_left _ _ := Subtype.coe_le_coe.mp <| (interiorFixedPoint_le T _).trans inf_le_left
  inf_le_right _ _ := Subtype.coe_le_coe.mp <| (interiorFixedPoint_le T _).trans inf_le_right
  le_inf x _ _ hxy hxz := le_interiorFixedPoint (le_inf hxy hxz) x.property.symm.le
  sSup A := ⟨sSup (Subtype.val '' A), hT.sSup_mem_fixedPoints A⟩
  isLUB_sSup A := ⟨fun _ hx ↦ Subtype.coe_le_coe.mp <|
      le_sSup (Set.mem_image_of_mem Subtype.val hx),
    fun _ hz ↦ Subtype.coe_le_coe.mp <| sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hz hx)⟩
  sInf A := ⟨interiorFixedPoint T (sInf (Subtype.val '' A)), hT.interiorFixedPoint_fixed _⟩
  isGLB_sInf A := ⟨fun _ hx ↦ Subtype.coe_le_coe.mp <|
      (interiorFixedPoint_le T _).trans (sInf_le (Set.mem_image_of_mem Subtype.val hx)),
    fun z hz ↦ le_interiorFixedPoint
      (le_sInf (by rintro _ ⟨x, hx, rfl⟩; exact hz hx)) z.property.symm.le⟩
  top := ⟨interiorFixedPoint T ⊤, hT.interiorFixedPoint_fixed ⊤⟩
  le_top x := le_interiorFixedPoint le_top x.property.symm.le
  bot := ⟨⊥, bot_unique (hT.apply_le ⊥)⟩
  bot_le _ := Subtype.coe_le_coe.mp bot_le

/-- For deflationary $T$ on a complete lattice, fixed-point `sSup` coerces to ambient `sSup`. -/
@[simp]
lemma IsDeflationaryOperator.coe_sSup_completeLatticeFixedPoints {T : α → α}
    (hT : IsDeflationaryOperator T) (A : Set (Function.fixedPoints T)) :
    ((@sSup (Function.fixedPoints T) hT.completeLatticeFixedPoints.toSupSet A) : α) =
      sSup (Subtype.val '' A) := rfl

/-- For deflationary $T$ on a complete lattice, fixed-point join coerces to ambient `⊔`. -/
@[simp]
lemma IsDeflationaryOperator.coe_sup_completeLatticeFixedPoints {T : α → α}
    (hT : IsDeflationaryOperator T) (x y : Function.fixedPoints T) :
    ((@Max.max (Function.fixedPoints T) hT.completeLatticeFixedPoints.toMax x y) : α) =
      (x : α) ⊔ (y : α) := rfl

/-- For deflationary $T$ on a complete lattice, fixed-point `⊥` coerces to ambient `⊥`. -/
@[simp]
lemma IsDeflationaryOperator.coe_bot_completeLatticeFixedPoints {T : α → α}
    (hT : IsDeflationaryOperator T) :
    ((@Bot.bot (Function.fixedPoints T) hT.completeLatticeFixedPoints.toBot) : α) = ⊥ := rfl

/-- For deflationary $T$ on a complete lattice, fixed-point `sInf` applies `interiorFixedPoint`. -/
@[simp]
lemma IsDeflationaryOperator.coe_sInf_completeLatticeFixedPoints {T : α → α}
    (hT : IsDeflationaryOperator T) (A : Set (Function.fixedPoints T)) :
    ((@sInf (Function.fixedPoints T) hT.completeLatticeFixedPoints.toInfSet A) : α) =
      interiorFixedPoint T (sInf (Subtype.val '' A)) := rfl

/-- For deflationary $T$ on a complete lattice, fixed-point meet applies `interiorFixedPoint`. -/
@[simp]
lemma IsDeflationaryOperator.coe_inf_completeLatticeFixedPoints {T : α → α}
    (hT : IsDeflationaryOperator T) (x y : Function.fixedPoints T) :
    ((@Min.min (Function.fixedPoints T) hT.completeLatticeFixedPoints.toMin x y) : α) =
      interiorFixedPoint T ((x : α) ⊓ (y : α)) := rfl

/-- For deflationary $T$ on a complete lattice, fixed-point `⊤` is `interiorFixedPoint T ⊤`. -/
@[simp]
lemma IsDeflationaryOperator.coe_top_completeLatticeFixedPoints {T : α → α}
    (hT : IsDeflationaryOperator T) :
    ((@Top.top (Function.fixedPoints T) hT.completeLatticeFixedPoints.toTop) : α) =
      interiorFixedPoint T ⊤ := rfl

end PosetOperatorsCompleteLattice

section SeparatingExamples

/-- The successor map $n \mapsto n + 1$ on $\mathbb{N}$ is an inflationary operator. -/
theorem isInflationaryOperator_succ : IsInflationaryOperator (fun n : ℕ ↦ n + 1) :=
  ⟨fun _ _ h ↦ Nat.add_le_add_right h 1, Nat.le_succ⟩

/-- The constant zero map on $\mathbb{N}$ is not an inflationary operator. -/
theorem not_isInflationaryOperator_bot : ¬ IsInflationaryOperator (fun _ ↦ (0 : ℕ)) :=
  fun h ↦ Nat.not_succ_le_zero 0 (h.2 1)

/-- The truncated predecessor map $n \mapsto n - 1$ on $\mathbb{N}$ is a deflationary operator. -/
theorem isDeflationaryOperator_pred : IsDeflationaryOperator (fun n : ℕ ↦ n - 1) :=
  ⟨fun _ _ h ↦ Nat.sub_le_sub_right h 1, fun n ↦ Nat.sub_le n 1⟩

/-- The successor map $n \mapsto n + 1$ on $\mathbb{N}$ is not a deflationary operator. -/
theorem not_isDeflationaryOperator_succ : ¬ IsDeflationaryOperator (fun n : ℕ ↦ n + 1) :=
  fun h ↦ Nat.not_succ_le_self 0 (h.2 0)

/-- The operator $n \mapsto \max(n, 1)$ on $\mathbb{N}$ is an idempotent poset monad. -/
theorem isIdempotentPosetMonad_max_one : IsIdempotentPosetMonad (fun n : ℕ ↦ max n 1) :=
  ⟨fun _ _ h ↦ sup_le_sup_right h 1, fun n ↦ le_max_left n 1,
    fun n ↦ max_eq_left (le_max_right n 1)⟩

/-- The successor map $n \mapsto n + 1$ on $\mathbb{N}$ is not an idempotent poset monad. -/
theorem not_isIdempotentPosetMonad_succ : ¬ IsIdempotentPosetMonad (fun n : ℕ ↦ n + 1) :=
  fun h ↦ Nat.succ_ne_self 1 (h.2.2 0)

/-- The operator $n \mapsto \min(n, 1)$ on $\mathbb{N}$ is an idempotent poset comonad. -/
theorem isIdempotentPosetComonad_min_one : IsIdempotentPosetComonad (fun n : ℕ ↦ min n 1) :=
  ⟨fun _ _ h ↦ inf_le_inf_right 1 h, fun n ↦ min_le_left n 1,
    fun n ↦ min_eq_left (min_le_right n 1)⟩

/-- The truncated predecessor map $n \mapsto n - 1$ on $\mathbb{N}$ is not an idempotent poset
comonad. -/
theorem not_isIdempotentPosetComonad_pred : ¬ IsIdempotentPosetComonad (fun n : ℕ ↦ n - 1) :=
  fun h ↦ absurd (h.idem 2) (by decide)

end SeparatingExamples

end Order
