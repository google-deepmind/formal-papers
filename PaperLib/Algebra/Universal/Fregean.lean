/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Universal.Modularity.Maltsev
public import Mathlib.Data.ZMod.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic

/-!
# Pointed Congruence Orderability, $1$-Regularity, Subtractivity, and Fregean Algebras

Universal-algebraic theory of pointed congruence-orderable, $1$-regular, subtractive, and Fregean
structures and varieties over `FirstOrder.Language`, under standard Lean axioms:

- **Core pointed and Maltsev notions**: pointed constant evaluation `oneVal`, congruence
  quasi-order `congLe` (`congPreorder`, `congPartialOrder`), congruence orderability
  (`IsCongruenceOrderableOn`, `IsCongruenceOrderable`), congruence $1$-regularity
  (`IsOneRegularOn`, `IsOneRegular`) with order and principal-join characterizations, Fregean
  structures and classes (`IsFregeanOn`, `IsFregean`), subtractive binary terms and classes
  (`IsPointedSubtractiveTermOn`, `IsPointedSubtractiveTerm`, `IsPointedSubtractive`), and
  congruence permutability (`IsCongrPermutable`, `IsCongrPermutableClass`, `IsMalcevTermOnPointed`).
- **$1$-permutability and congruence modularity**: $1$-permutability from a subtractive term
  (`IsPointedSubtractiveTermOn.sup_one_rel_iff`) and congruence modularity of $1$-regular
  subtractive structures and classes (`IsOneRegularOn.isCongruenceModular_of_isPointedSubtractive`,
  `IsOneRegular.isCongruenceModular_of_isPointedSubtractive`).
- **Subdirectly irreducible monoliths, oprema, and Heyting embedding**: monolith structure of
  congruence-orderable structures and varieties (`IsCongruenceOrderableOn.monolith_card`,
  `isCongruenceOrderable_variety_iff_monolith_card`), sharp opremum characterization of subdirectly
  irreducible Fregean algebras (`IsFregeanOn.isSubdirectlyIrreducible_iff_exists_isOpremum`,
  `IsFregean.isSubdirectlyIrreducible_iff_exists_isOpremum`), and the canonical order-reflecting
  embedding `heytingEmbeddingFromCm` into the Heyting algebra of upward-closed sets of completely
  meet-irreducible congruences (`IsCongruenceOrderableOn.injective_heytingEmbeddingFromCm`).
- **Non-vacuity and separation models**: congruence permutability of `classHSP {BoolXor}` versus
  failure on `classHSP {BoolAnd}` over `binLanguage`, Fregean and subtractive witnesses on
  `ZMod 2` over `Language.ring`, and failure of congruence orderability on the $1$-regular
  subtractive ring `ZMod 3`.

## Main definitions

- `FirstOrder.Language.oneVal`, `FirstOrder.Language.congLe`, `FirstOrder.Language.congPreorder`,
  `FirstOrder.Language.congPartialOrder`, `FirstOrder.Language.IsCongruenceOrderableOn`,
  `FirstOrder.Language.IsCongruenceOrderable`.
- `FirstOrder.Language.IsOneRegularOn`, `FirstOrder.Language.IsOneRegular`,
  `FirstOrder.Language.IsFregeanOn`, `FirstOrder.Language.IsFregean`.
- `FirstOrder.Language.IsPointedSubtractiveTermOn`,
  `FirstOrder.Language.IsPointedSubtractiveTerm`, `FirstOrder.Language.IsPointedSubtractive`.
- `FirstOrder.Language.IsCongrPermutable`, `FirstOrder.Language.IsCongrPermutableClass`,
  `FirstOrder.Language.IsMalcevTermOnPointed`.
- `FirstOrder.Language.heytingEmbeddingFromCm`, `FirstOrder.Language.fregeanBoolXorMalcevTerm`.

## Main results

- `FirstOrder.Language.HomClass.map_oneVal`, `FirstOrder.Language.HomClass.realize_term_fin2`,
  `FirstOrder.Language.HomClass.map_congLe`, `FirstOrder.Language.congLe_oneVal`.
- `FirstOrder.Language.isOneRegularOn_iff_le`,
  `FirstOrder.Language.isOneRegularOn_iff_eq_biSup_principal`,
  `FirstOrder.Language.IsPointedSubtractiveTermOn.congLe_of_eq_one`,
  `FirstOrder.Language.IsPointedSubtractiveTermOn.quotient`,
  `FirstOrder.Language.IsMalcevTermOnPointed.isCongrPermutable`.
- `FirstOrder.Language.IsPointedSubtractiveTermOn.sup_one_rel_iff`,
  `FirstOrder.Language.IsOneRegularOn.isCongruenceModular_of_isPointedSubtractive`,
  `FirstOrder.Language.IsOneRegular.isCongruenceModular_of_isPointedSubtractive`.
- `FirstOrder.Language.IsCongruenceOrderableOn.monolith_card`,
  `FirstOrder.Language.isCongruenceOrderable_variety_iff_monolith_card`,
  `FirstOrder.Language.IsFregeanOn.isSubdirectlyIrreducible_iff_exists_isOpremum`,
  `FirstOrder.Language.IsFregean.isSubdirectlyIrreducible_iff_exists_isOpremum`.
- `FirstOrder.Language.heytingEmbeddingFromCm_oneVal`,
  `FirstOrder.Language.heytingEmbeddingFromCm_le_iff`,
  `FirstOrder.Language.IsCongruenceOrderableOn.injective_heytingEmbeddingFromCm`.
- `FirstOrder.Language.isMalcevTermOnPointed_boolXor`,
  `FirstOrder.Language.isCongrPermutableClass_classHSP_boolXor`,
  `FirstOrder.Language.not_isCongrPermutableClass_classHSP_boolAnd`,
  `FirstOrder.Language.isFregeanOn_zmod2`,
  `FirstOrder.Language.isPointedSubtractiveTermOn_zmod2`,
  `FirstOrder.Language.isOneRegularOn_zmod3`,
  `FirstOrder.Language.isPointedSubtractiveTermOn_zmod3`,
  `FirstOrder.Language.not_isCongruenceOrderableOn_zmod3`.

## References

- R. Freese and R. McKenzie, *Commutator Theory for Congruence Modular Varieties*, London
  Mathematical Society Lecture Note Series 125, Cambridge University Press, 1987.
- A. Ursini, *On subtractive varieties, I*, Algebra Universalis, 1994.
- P. M. Idziak, K. Słomczyńska, and A. Wroński, *Equivalential Algebras: A Study of Fregean
  Varieties*, Memoirs of the American Mathematical Society, 2009.
* Tomasz Kowalski, Katarzyna Słomczyńska, *A generic construction of free algebras in varieties
  of Hilbert algebras and Brouwerian semilattices*, arXiv:2607.18852 (2026) (source licensed
  under CC BY 4.0).
-/

public section

universe u v w w'

open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### Pointed Structures, Congruence Orderability, $1$-Regularity, Fregean, and Subtractive -/

section CoreDefinitions

/-- Evaluation of a closed constant term `one : L.Term Empty` in an `L`-structure `M`. -/
@[expose] def oneVal {L : Language.{u, v}} (one : L.Term Empty) (M : Type w) [L.Structure M] :
    M :=
  one.realize Empty.elim

/-- Definitional unfolding of `oneVal one M`. -/
theorem oneVal_def {L : Language.{u, v}} (one : L.Term Empty) (M : Type w) [L.Structure M] :
    oneVal one M = one.realize Empty.elim := rfl

/-- Any `L`-homomorphism preserves the pointed element `oneVal one`. -/
@[simp] theorem HomClass.map_oneVal {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {F : Type*} [FunLike F M N] [HomClass L F M N]
    (φ : F) (one : L.Term Empty) : φ (oneVal one M) = oneVal one N := by
  rw [oneVal_def, oneVal_def, ← HomClass.realize_term φ]
  exact congrArg one.realize (funext fun e ↦ e.elim)

/-- Pushing an `L`-homomorphism through binary term evaluation on `![a, b]`. -/
theorem HomClass.realize_term_fin2 {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {F : Type*} [FunLike F M N] [HomClass L F M N]
    (φ : F) (t : L.Term (Fin 2)) (a b : M) :
    t.realize ![φ a, φ b] = φ (t.realize ![a, b]) := by
  have h : (![φ a, φ b] : Fin 2 → N) = φ ∘ ![a, b] := funext fun i ↦ by fin_cases i <;> rfl
  rw [h, HomClass.realize_term]

/-- Congruence quasi-order `a ≤ b` on `M` pointed by `one`: `Cg_M(1, b) ≤ Cg_M(1, a)`. -/
@[expose] def congLe (L : Language.{u, v}) (one : L.Term Empty) {M : Type w} [L.Structure M]
    (a b : M) : Prop :=
  Congruence.principal (L := L) (oneVal one M) b ≤ Congruence.principal (L := L) (oneVal one M) a

/-- Definitional unfolding of `congLe L one a b`. -/
theorem congLe_def (L : Language.{u, v}) (one : L.Term Empty) {M : Type w} [L.Structure M]
    (a b : M) : congLe L one a b = (Congruence.principal (L := L) (oneVal one M) b ≤
      Congruence.principal (L := L) (oneVal one M) a) := rfl

@[simp, grind =] theorem congLe_iff {L : Language.{u, v}} {one : L.Term Empty} {M : Type w}
    [L.Structure M] {a b : M} : congLe L one a b ↔
      Congruence.principal (L := L) (oneVal one M) b ≤
        Congruence.principal (L := L) (oneVal one M) a := Iff.rfl

/-- Relational form: `congLe L one a b` iff `Cg_M(1, a)` relates `1` and `b`. -/
theorem congLe_iff_rel {L : Language.{u, v}} {one : L.Term Empty} {M : Type w}
    [L.Structure M] {a b : M} :
    congLe L one a b ↔ Congruence.principal (L := L) (oneVal one M) a (oneVal one M) b :=
  Congruence.principal_le_iff

/-- Every element sits below `oneVal one M` in `congLe`. -/
theorem congLe_oneVal {L : Language.{u, v}} (one : L.Term Empty) {M : Type w}
    [L.Structure M] (a : M) : congLe L one a (oneVal one M) := by
  rw [congLe_iff, Congruence.principal_self]
  exact bot_le

/-- Preorder on `M` induced by `congLe L one`. -/
@[expose, instance_reducible]
def congPreorder (L : Language.{u, v}) (one : L.Term Empty) (M : Type w) [L.Structure M] :
    Preorder M where
  le := congLe L one
  le_refl _ := le_rfl
  le_trans _ _ _ hab hbc := hbc.trans hab

/-- `L`-homomorphisms are monotone for the congruence quasi-order `congLe`. -/
theorem HomClass.map_congLe {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {F : Type*} [FunLike F M N] [HomClass L F M N]
    (φ : F) (one : L.Term Empty) {a b : M} (h : congLe L one a b) :
    congLe L one (φ a) (φ b) := by
  rw [congLe_iff, ← HomClass.map_oneVal φ one]
  change Congruence.principal (L := L) (HomClass.toHom φ (oneVal one M)) (HomClass.toHom φ b) ≤
    Congruence.principal (L := L) (HomClass.toHom φ (oneVal one M)) (HomClass.toHom φ a)
  rw [← Congruence.map_principal, ← Congruence.map_principal]
  exact Congruence.map_mono (HomClass.toHom φ) h

/-- `M` is *congruence orderable* with respect to `one` if `Cg_M(1, a) = Cg_M(1, b)` implies
`a = b` for all `a, b : M`. -/
@[expose] def IsCongruenceOrderableOn (L : Language.{u, v}) (one : L.Term Empty) (M : Type w)
    [L.Structure M] : Prop := ∀ a b : M,
  Congruence.principal (L := L) (oneVal one M) a = Congruence.principal (oneVal one M) b → a = b

/-- Definitional unfolding of `IsCongruenceOrderableOn L one M`. -/
theorem isCongruenceOrderableOn_def (L : Language.{u, v}) (one : L.Term Empty) (M : Type w)
    [L.Structure M] : IsCongruenceOrderableOn L one M = (∀ a b : M,
      Congruence.principal (L := L) (oneVal one M) a =
        Congruence.principal (oneVal one M) b → a = b) := rfl

theorem isCongruenceOrderableOn_iff {L : Language.{u, v}}
    {one : L.Term Empty} {M : Type w} [L.Structure M] : IsCongruenceOrderableOn L one M ↔
      ∀ a b : M, Congruence.principal (L := L) (oneVal one M) a =
        Congruence.principal (oneVal one M) b → a = b := Iff.rfl

/-- Partial order on `M` induced by `congLe` when `M` is congruence orderable. -/
@[expose, instance_reducible]
def congPartialOrder {L : Language.{u, v}} {one : L.Term Empty} {M : Type w} [L.Structure M]
    (h : IsCongruenceOrderableOn L one M) : PartialOrder M where
  __ := congPreorder L one M
  le_antisymm _ _ hab hba := h _ _ (le_antisymm hba hab)

/-- A class `K` is *congruence orderable* with respect to `one` if every `M ∈ K` is congruence
orderable. -/
@[expose] def IsCongruenceOrderable (L : Language.{u, v}) (one : L.Term Empty)
    (K : Set (Bundled.{w} L.Structure)) : Prop := ∀ M ∈ K, IsCongruenceOrderableOn L one M

/-- Definitional unfolding of `IsCongruenceOrderable L one K`. -/
theorem isCongruenceOrderable_def (L : Language.{u, v}) (one : L.Term Empty)
    (K : Set (Bundled.{w} L.Structure)) :
    IsCongruenceOrderable L one K = ∀ M ∈ K, IsCongruenceOrderableOn L one M := rfl

theorem isCongruenceOrderable_iff {L : Language.{u, v}} {one : L.Term Empty}
    {K : Set (Bundled.{w} L.Structure)} :
    IsCongruenceOrderable L one K ↔ ∀ M ∈ K, IsCongruenceOrderableOn L one M := Iff.rfl

/-- `M` is *congruence $1$-regular* with respect to `one` if every congruence is uniquely
determined by its `1`-class. -/
@[expose] def IsOneRegularOn (L : Language.{u, v}) (one : L.Term Empty) (M : Type w)
    [L.Structure M] : Prop :=
  ∀ θ₁ θ₂ : L.Congruence M, (∀ x : M, θ₁ (oneVal one M) x ↔ θ₂ (oneVal one M) x) → θ₁ = θ₂

/-- Definitional unfolding of `IsOneRegularOn L one M`. -/
theorem isOneRegularOn_def (L : Language.{u, v}) (one : L.Term Empty) (M : Type w)
    [L.Structure M] : IsOneRegularOn L one M = (∀ θ₁ θ₂ : L.Congruence M,
      (∀ x : M, θ₁ (oneVal one M) x ↔ θ₂ (oneVal one M) x) → θ₁ = θ₂) := rfl

theorem isOneRegularOn_iff {L : Language.{u, v}} {one : L.Term Empty}
    {M : Type w} [L.Structure M] : IsOneRegularOn L one M ↔ ∀ θ₁ θ₂ : L.Congruence M,
      (∀ x : M, θ₁ (oneVal one M) x ↔ θ₂ (oneVal one M) x) → θ₁ = θ₂ := Iff.rfl

/-- Order characterization of $1$-regularity: `[1]_{θ₁} ⊆ [1]_{θ₂}` implies `θ₁ ≤ θ₂`. -/
theorem isOneRegularOn_iff_le {L : Language.{u, v}} {one : L.Term Empty} {M : Type w}
    [L.Structure M] : IsOneRegularOn L one M ↔ ∀ θ₁ θ₂ : L.Congruence M,
      (∀ x : M, θ₁ (oneVal one M) x → θ₂ (oneVal one M) x) → θ₁ ≤ θ₂ :=
  ⟨fun hreg θ₁ θ₂ hsub ↦
    (hreg (θ₁ ⊓ θ₂) θ₁ fun x ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsub x h⟩⟩) ▸ inf_le_right,
   fun hle θ₁ θ₂ heq ↦
     le_antisymm (hle θ₁ θ₂ fun x h ↦ (heq x).mp h) (hle θ₂ θ₁ fun x h ↦ (heq x).mpr h)⟩

/-- Principal-join characterization of $1$-regularity: every congruence `θ` is the supremum of
`Cg_M(1, x)` over `(1, x) ∈ θ`. -/
theorem isOneRegularOn_iff_eq_biSup_principal {L : Language.{u, v}} {one : L.Term Empty}
    {M : Type w} [L.Structure M] : IsOneRegularOn L one M ↔ ∀ θ : L.Congruence M,
      θ = ⨆ (x : M) (_ : θ (oneVal one M) x), Congruence.principal (L := L) (oneVal one M) x := by
  refine ⟨fun hreg θ ↦ ?_, fun hsup θ₁ θ₂ heq ↦ ?_⟩
  · let θ' : L.Congruence M :=
      ⨆ (x : M) (_ : θ (oneVal one M) x), Congruence.principal (L := L) (oneVal one M) x
    have hle : θ' ≤ θ := iSup₂_le fun _ hx ↦ Congruence.principal_le_iff.mpr hx
    exact (hreg θ' θ fun x ↦ ⟨fun hx ↦ hle hx, fun hx ↦
      (le_iSup₂ (f := fun y (_ : θ (oneVal one M) y) ↦
        Congruence.principal (L := L) (oneVal one M) y) x hx)
        (Congruence.self_principal _ _)⟩).symm
  · rw [hsup θ₁, hsup θ₂]
    refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
    · exact le_iSup₂ (f := fun y (_ : θ₂ (oneVal one M) y) ↦
        Congruence.principal (L := L) (oneVal one M) y) x ((heq x).mp hx)
    · exact le_iSup₂ (f := fun y (_ : θ₁ (oneVal one M) y) ↦
        Congruence.principal (L := L) (oneVal one M) y) x ((heq x).mpr hx)

/-- A class `K` is *congruence $1$-regular* with respect to `one` if every `M ∈ K` is
$1$-regular. -/
@[expose] def IsOneRegular (L : Language.{u, v}) (one : L.Term Empty)
    (K : Set (Bundled.{w} L.Structure)) : Prop := ∀ M ∈ K, IsOneRegularOn L one M

/-- Definitional unfolding of `IsOneRegular L one K`. -/
theorem isOneRegular_def (L : Language.{u, v}) (one : L.Term Empty)
    (K : Set (Bundled.{w} L.Structure)) :
    IsOneRegular L one K = ∀ M ∈ K, IsOneRegularOn L one M := rfl

theorem isOneRegular_iff {L : Language.{u, v}} {one : L.Term Empty}
    {K : Set (Bundled.{w} L.Structure)} :
    IsOneRegular L one K ↔ ∀ M ∈ K, IsOneRegularOn L one M := Iff.rfl

/-- `M` is *Fregean* with respect to `one` if it is both congruence $1$-regular and congruence
orderable. -/
@[expose] def IsFregeanOn (L : Language.{u, v}) (one : L.Term Empty) (M : Type w)
    [L.Structure M] : Prop :=
  IsOneRegularOn L one M ∧ IsCongruenceOrderableOn L one M

/-- Definitional unfolding of `IsFregeanOn L one M`. -/
theorem isFregeanOn_def (L : Language.{u, v}) (one : L.Term Empty) (M : Type w) [L.Structure M] :
    IsFregeanOn L one M = (IsOneRegularOn L one M ∧ IsCongruenceOrderableOn L one M) := rfl

@[simp, grind =] theorem isFregeanOn_iff {L : Language.{u, v}} {one : L.Term Empty} {M : Type w}
    [L.Structure M] :
    IsFregeanOn L one M ↔ IsOneRegularOn L one M ∧ IsCongruenceOrderableOn L one M := Iff.rfl

/-- A Fregean structure is congruence $1$-regular. -/
theorem IsFregeanOn.isOneRegularOn {L : Language.{u, v}} {one : L.Term Empty} {M : Type w}
    [L.Structure M] (h : IsFregeanOn L one M) : IsOneRegularOn L one M := h.1

/-- A Fregean structure is congruence orderable. -/
theorem IsFregeanOn.isCongruenceOrderableOn {L : Language.{u, v}} {one : L.Term Empty}
    {M : Type w} [L.Structure M] (h : IsFregeanOn L one M) : IsCongruenceOrderableOn L one M := h.2

/-- A class `K` is *Fregean* with respect to `one` if every `M ∈ K` is Fregean. -/
@[expose] def IsFregean (L : Language.{u, v}) (one : L.Term Empty)
    (K : Set (Bundled.{w} L.Structure)) : Prop := ∀ M ∈ K, IsFregeanOn L one M

/-- Definitional unfolding of `IsFregean L one K`. -/
theorem isFregean_def (L : Language.{u, v}) (one : L.Term Empty)
    (K : Set (Bundled.{w} L.Structure)) : IsFregean L one K = ∀ M ∈ K, IsFregeanOn L one M := rfl

theorem isFregean_iff {L : Language.{u, v}} {one : L.Term Empty}
    {K : Set (Bundled.{w} L.Structure)} :
    IsFregean L one K ↔ ∀ M ∈ K, IsFregeanOn L one M := Iff.rfl

/-- A Fregean class is congruence $1$-regular. -/
theorem IsFregean.isOneRegular {L : Language.{u, v}} {one : L.Term Empty}
    {K : Set (Bundled.{w} L.Structure)} (h : IsFregean L one K) : IsOneRegular L one K :=
  fun M hM ↦ (h M hM).1

/-- A Fregean class is congruence orderable. -/
theorem IsFregean.isCongruenceOrderable {L : Language.{u, v}} {one : L.Term Empty}
    {K : Set (Bundled.{w} L.Structure)} (h : IsFregean L one K) :
    IsCongruenceOrderable L one K := fun M hM ↦ (h M hM).2

/-- `s : L.Term (Fin 2)` is *subtractive* on `M` with respect to `one` if `s(x, x) = 1` and
`s(1, x) = x` for all `x : M`. -/
@[expose] def IsPointedSubtractiveTermOn (L : Language.{u, v}) (one : L.Term Empty)
    (s : L.Term (Fin 2)) (M : Type w) [L.Structure M] : Prop :=
  (∀ x : M, s.realize ![x, x] = oneVal one M) ∧ (∀ x : M, s.realize ![oneVal one M, x] = x)

/-- Definitional unfolding of `IsPointedSubtractiveTermOn L one s M`. -/
theorem isPointedSubtractiveTermOn_def (L : Language.{u, v}) (one : L.Term Empty)
    (s : L.Term (Fin 2)) (M : Type w) [L.Structure M] : IsPointedSubtractiveTermOn L one s M =
      ((∀ x : M, s.realize ![x, x] = oneVal one M) ∧
        (∀ x : M, s.realize ![oneVal one M, x] = x)) := rfl

theorem isPointedSubtractiveTermOn_iff {L : Language.{u, v}}
    {one : L.Term Empty} {s : L.Term (Fin 2)} {M : Type w} [L.Structure M] :
    IsPointedSubtractiveTermOn L one s M ↔
      (∀ x : M, s.realize ![x, x] = oneVal one M) ∧
        (∀ x : M, s.realize ![oneVal one M, x] = x) := Iff.rfl

/-- Diagonal identity `s(x, x) = 1` of a subtractive term. -/
theorem IsPointedSubtractiveTermOn.diag {L : Language.{u, v}} {one : L.Term Empty}
    {s : L.Term (Fin 2)} {M : Type w} [L.Structure M] (hs : IsPointedSubtractiveTermOn L one s M)
    (x : M) : s.realize ![x, x] = oneVal one M := hs.1 x

/-- Left-unit identity `s(1, x) = x` of a subtractive term. -/
theorem IsPointedSubtractiveTermOn.one_left {L : Language.{u, v}} {one : L.Term Empty}
    {s : L.Term (Fin 2)} {M : Type w} [L.Structure M] (hs : IsPointedSubtractiveTermOn L one s M)
    (x : M) : s.realize ![oneVal one M, x] = x := hs.2 x

/-- If `s` is subtractive on `M` with respect to `one` and `s(a, b) = 1`, then `congLe L one a b`.
-/
theorem IsPointedSubtractiveTermOn.congLe_of_eq_one {L : Language.{u, v}} {one : L.Term Empty}
    {s : L.Term (Fin 2)} {M : Type w} [L.Structure M] (hs : IsPointedSubtractiveTermOn L one s M)
    {a b : M} (hab : s.realize ![a, b] = oneVal one M) : congLe L one a b := by
  rw [congLe_iff_rel]
  have h := (Congruence.principal (L := L) (oneVal one M) a).realize_term_equiv s
    (v₁ := ![oneVal one M, b]) (v₂ := ![a, b]) fun i ↦ by
    fin_cases i
    exacts [Congruence.self_principal _ _, (Congruence.principal _ _).refl b]
  rw [hs.one_left b, hab] at h
  exact (Congruence.principal _ _).symm h

/-- Every quotient `θ.Quotient` of `M` inherits any subtractive term `s` on `M`. -/
theorem IsPointedSubtractiveTermOn.quotient {L : Language.{u, v}} {one : L.Term Empty}
    {s : L.Term (Fin 2)} {M : Type w} [L.Structure M] (hs : IsPointedSubtractiveTermOn L one s M)
    (θ : L.Congruence M) : IsPointedSubtractiveTermOn L one s θ.Quotient := by
  refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩ <;>
  · obtain ⟨x, rfl⟩ := θ.quotMk_surjective q
    rw [← HomClass.map_oneVal θ.quotMk one, HomClass.realize_term_fin2 θ.quotMk]
    first | rw [hs.diag x] | rw [hs.one_left x]

/-- `s` is a *subtractive term* for `K` if it is subtractive on every `M ∈ K`. -/
@[expose] def IsPointedSubtractiveTerm (L : Language.{u, v}) (one : L.Term Empty)
    (s : L.Term (Fin 2)) (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ M ∈ K, IsPointedSubtractiveTermOn L one s M

/-- Definitional unfolding of `IsPointedSubtractiveTerm L one s K`. -/
theorem isPointedSubtractiveTerm_def (L : Language.{u, v}) (one : L.Term Empty)
    (s : L.Term (Fin 2)) (K : Set (Bundled.{w} L.Structure)) :
    IsPointedSubtractiveTerm L one s K = ∀ M ∈ K, IsPointedSubtractiveTermOn L one s M := rfl

theorem isPointedSubtractiveTerm_iff {L : Language.{u, v}}
    {one : L.Term Empty} {s : L.Term (Fin 2)} {K : Set (Bundled.{w} L.Structure)} :
    IsPointedSubtractiveTerm L one s K ↔ ∀ M ∈ K, IsPointedSubtractiveTermOn L one s M := Iff.rfl

/-- A class `K` is *subtractive* with respect to `one` if it admits a subtractive binary term. -/
@[expose] def IsPointedSubtractive (L : Language.{u, v}) (one : L.Term Empty)
    (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ s : L.Term (Fin 2), IsPointedSubtractiveTerm L one s K

/-- Definitional unfolding of `IsPointedSubtractive L one K`. -/
theorem isPointedSubtractive_def (L : Language.{u, v}) (one : L.Term Empty)
    (K : Set (Bundled.{w} L.Structure)) :
    IsPointedSubtractive L one K =
      ∃ s : L.Term (Fin 2), IsPointedSubtractiveTerm L one s K := rfl

theorem isPointedSubtractive_iff {L : Language.{u, v}} {one : L.Term Empty}
    {K : Set (Bundled.{w} L.Structure)} :
    IsPointedSubtractive L one K ↔
      ∃ s : L.Term (Fin 2), IsPointedSubtractiveTerm L one s K := Iff.rfl

/-- An `L`-structure `M` is *congruence-permutable* if every two congruences on `M` permute. -/
@[expose] def IsCongrPermutable (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ α β : L.Congruence M, α.Permutes β

/-- Definitional unfolding of `IsCongrPermutable L M`. -/
theorem isCongrPermutable_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsCongrPermutable L M = ∀ α β : L.Congruence M, α.Permutes β := rfl

theorem isCongrPermutable_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] : IsCongrPermutable L M ↔ ∀ α β : L.Congruence M, α.Permutes β := Iff.rfl

/-- A class `K` is *congruence-permutable* if every `M ∈ K` is congruence-permutable. -/
@[expose] def IsCongrPermutableClass {L : Language.{u, v}}
    (K : Set (Bundled.{w} L.Structure)) : Prop := ∀ M ∈ K, IsCongrPermutable L M

/-- Definitional unfolding of `IsCongrPermutableClass K`. -/
theorem isCongrPermutableClass_def {L : Language.{u, v}}
    (K : Set (Bundled.{w} L.Structure)) :
    IsCongrPermutableClass K = ∀ M ∈ K, IsCongrPermutable L M := rfl

theorem isCongrPermutableClass_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} :
    IsCongrPermutableClass K ↔ ∀ M ∈ K, IsCongrPermutable L M := Iff.rfl

/-- `p : L.Term (Fin 3)` is a *Mal'cev term* on `M` if `p(x, x, z) = z` and `p(x, z, z) = x`. -/
@[expose] def IsMalcevTermOnPointed (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (p : L.Term (Fin 3)) :
    Prop := (∀ x z : M, p.realize ![x, x, z] = z) ∧ (∀ x z : M, p.realize ![x, z, z] = x)

/-- Definitional unfolding of `IsMalcevTermOnPointed L M p`. -/
theorem isMalcevTermOnPointed_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (p : L.Term (Fin 3)) : IsMalcevTermOnPointed L M p =
      ((∀ x z : M, p.realize ![x, x, z] = z) ∧ (∀ x z : M, p.realize ![x, z, z] = x)) := rfl

theorem isMalcevTermOnPointed_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {p : L.Term (Fin 3)} : IsMalcevTermOnPointed L M p ↔
      (∀ x z : M, p.realize ![x, x, z] = z) ∧ (∀ x z : M, p.realize ![x, z, z] = x) := Iff.rfl

/-- Every `L`-structure admitting a Mal'cev term is congruence-permutable. -/
theorem IsMalcevTermOnPointed.isCongrPermutable {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {p : L.Term (Fin 3)} (hp : IsMalcevTermOnPointed L M p) : IsCongrPermutable L M := by
  intro α β
  rw [Congruence.permutes_iff_sup_eq_relComp]
  intro x z
  refine ⟨fun hxz ↦ ?_, fun ⟨y, hxy, hyz⟩ ↦
    (α ⊔ β).trans ((le_sup_left : α ≤ α ⊔ β) hxy) ((le_sup_right : β ≤ α ⊔ β) hyz)⟩
  have hswap : ∀ {θ₁ θ₂ : L.Congruence M} {a c : M},
      θ₁.relComp θ₂ a c → θ₂.relComp θ₁ a c := fun {θ₁ θ₂ a c} ⟨b, hab, hbc⟩ ↦ by
    refine ⟨p.realize ![a, b, c], ?_, ?_⟩
    · have h := θ₂.realize_term_equiv p (v₁ := ![a, b, b]) (v₂ := ![a, b, c]) fun i ↦ by
        fin_cases i
        exacts [θ₂.refl a, θ₂.refl b, hbc]
      rwa [hp.2 a b] at h
    · have h := θ₁.realize_term_equiv p (v₁ := ![a, b, c]) (v₂ := ![b, b, c]) fun i ↦ by
        fin_cases i
        exacts [hab, θ₁.refl b, θ₁.refl c]
      rwa [hp.1 b c] at h
  replace hxz := Congruence.sup_rel_iff_reflTransGen.mp hxz
  induction hxz with
  | refl => exact ⟨x, α.refl x, β.refl x⟩
  | tail _ hs ih =>
    rcases ih with ⟨y, hxy, hyu⟩
    rcases hs with hα | hβ
    · obtain ⟨w, hyw, hwz⟩ := hswap ⟨_, hyu, hα⟩
      exact ⟨w, α.trans hxy hyw, hwz⟩
    · exact ⟨y, hxy, β.trans hyu hβ⟩

end CoreDefinitions

/-! ### $1$-Permutability and Congruence Modularity from Subtractivity -/

section OnePermAndModularity

private lemma one_relComp_swap {L : Language.{u, v}} {one : L.Term Empty} {s : L.Term (Fin 2)}
    {M : Type w} [L.Structure M] (hs : IsPointedSubtractiveTermOn L one s M)
    {θ₁ θ₂ : L.Congruence M} {y x : M} (h1 : θ₁ (oneVal one M) y) (h2 : θ₂ y x) :
    ∃ w : M, θ₂ (oneVal one M) w ∧ θ₁ w x := by
  refine ⟨s.realize ![y, x], ?_, ?_⟩
  · have h := θ₂.realize_term_equiv s (v₁ := ![y, y]) (v₂ := ![y, x]) fun i ↦ by
      fin_cases i
      exacts [θ₂.refl y, h2]
    rwa [hs.diag y] at h
  · have h := θ₁.realize_term_equiv s (v₁ := ![y, x]) (v₂ := ![oneVal one M, x]) fun i ↦ by
      fin_cases i
      exacts [θ₁.symm h1, θ₁.refl x]
    rwa [hs.one_left x] at h

/-- **$1$-Permutability from Subtractivity**: in any `L`-structure with a subtractive term `s`
for `one`, `(α ⊔ β) (oneVal one M) x ↔ ∃ w : M, β (oneVal one M) w ∧ α w x`. -/
theorem IsPointedSubtractiveTermOn.sup_one_rel_iff {L : Language.{u, v}} {one : L.Term Empty}
    {s : L.Term (Fin 2)} {M : Type w} [L.Structure M] (hs : IsPointedSubtractiveTermOn L one s M)
    (α β : L.Congruence M) (x : M) :
    (α ⊔ β) (oneVal one M) x ↔ ∃ w : M, β (oneVal one M) w ∧ α w x := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hβ, hα⟩ ↦
    (α ⊔ β).trans ((le_sup_right : β ≤ α ⊔ β) hβ) ((le_sup_left : α ≤ α ⊔ β) hα)⟩
  obtain ⟨k, hk⟩ := Congruence.sup_rel_iff_exists_altChain.mp h
  suffices key : ∀ n y, Congruence.AltChain (α : M → M → Prop) (β : M → M → Prop)
      n (oneVal one M) y → ∃ w : M, β (oneVal one M) w ∧ α w y from key k x hk
  intro n
  induction n with
  | zero =>
    intro y hy
    rw [Congruence.altChain_zero] at hy
    exact ⟨y, hy ▸ β.refl _, α.refl y⟩
  | succ k ih =>
    intro y ⟨z, hkz, hzy⟩
    obtain ⟨w₀, hβw₀, hαw₀⟩ := ih z hkz
    by_cases he : Even k
    · simp only [he, ↓reduceIte] at hzy
      exact ⟨w₀, hβw₀, α.trans hαw₀ hzy⟩
    · simp only [he, ↓reduceIte] at hzy
      have hαu : α (oneVal one M) (s.realize ![w₀, z]) := by
        simpa [hs.diag w₀] using α.realize_term_equiv s (v₁ := ![w₀, w₀]) (v₂ := ![w₀, z])
          fun i ↦ by fin_cases i; exacts [α.refl w₀, hαw₀]
      have hβu : β (s.realize ![w₀, z]) y := by
        simpa [hs.one_left y] using β.realize_term_equiv s (v₁ := ![w₀, z])
          (v₂ := ![oneVal one M, y]) fun i ↦ by fin_cases i; exacts [β.symm hβw₀, hzy]
      exact one_relComp_swap hs hαu hβu

/-- **Congruence Modularity from $1$-Regularity and Subtractivity** (structure level). -/
theorem IsOneRegularOn.isCongruenceModular_of_isPointedSubtractive {L : Language.{u, v}}
    {one : L.Term Empty} {s : L.Term (Fin 2)} {M : Type w} [L.Structure M]
    (hreg : IsOneRegularOn L one M) (hs : IsPointedSubtractiveTermOn L one s M) :
    IsCongruenceModular L M := by
  refine ⟨fun {γ} α {β} hγβ ↦ isOneRegularOn_iff_le.mp hreg _ _ fun x ⟨hsup, hβx⟩ ↦ ?_⟩
  rw [sup_comm] at hsup
  obtain ⟨w, hγw, hαwx⟩ := (hs.sup_one_rel_iff α γ x).mp hsup
  exact (γ ⊔ α ⊓ β).trans ((le_sup_left : γ ≤ γ ⊔ α ⊓ β) hγw)
    ((le_sup_right : α ⊓ β ≤ γ ⊔ α ⊓ β) ⟨hαwx, β.trans (β.symm (hγβ hγw)) hβx⟩)

/-- **Congruence Modularity from $1$-Regularity and Subtractivity** (class level). -/
theorem IsOneRegular.isCongruenceModular_of_isPointedSubtractive {L : Language.{u, v}}
    {one : L.Term Empty} {K : Set (Bundled.{w} L.Structure)}
    (hreg : IsOneRegular L one K) (hsub : IsPointedSubtractive L one K) :
    IsCongruenceModularClass K :=
  let ⟨_, hs⟩ := hsub
  fun M hM ↦ (hreg M hM).isCongruenceModular_of_isPointedSubtractive (hs M hM)

end OnePermAndModularity

/-! ### Subdirectly Irreducible Structure and Heyting Embedding -/

section SubdirectlyIrreducibleAndHeyting

/-- **Monolith Structure of a Congruence-Orderable Structure**: for any congruence-orderable
`L`-structure `M` and monolith `μ` on `M`, `[1]_μ = {1, op}` for a unique `op ≠ 1` and all other
`μ`-classes are singletons. -/
theorem IsCongruenceOrderableOn.monolith_card {L : Language.{u, v}}
    {one : L.Term Empty} {M : Type w} [L.Structure M]
    (hOrd : IsCongruenceOrderableOn L one M) {μ : L.Congruence M} (hμ : μ.IsMonolith) :
    (∃! op : M, op ≠ oneVal one M ∧
      ∀ x : M, μ (oneVal one M) x ↔ x = oneVal one M ∨ x = op) ∧
    (∀ a : M, ¬ μ (oneVal one M) a → ∀ b : M, μ a b → a = b) := by
  have hne_le : ∀ x : M, x ≠ oneVal one M → μ ≤ Congruence.principal (L := L) (oneVal one M) x :=
    fun x hx ↦ hμ.le_of_ne_bot fun hb ↦
      hx (Congruence.bot_rel.mp (hb ▸ Congruence.self_principal _ _)).symm
  have hsing : ∀ a : M, ¬ μ (oneVal one M) a → ∀ b : M, μ a b → a = b := fun a ha b hab ↦
    hOrd a b (le_antisymm
      (Congruence.principal_le_iff.mpr ((Congruence.principal _ _).trans
        (Congruence.self_principal _ _)
        (hne_le b (fun h ↦ ha (μ.symm (h ▸ hab))) (μ.symm hab))))
      (Congruence.principal_le_iff.mpr ((Congruence.principal _ _).trans
        (Congruence.self_principal _ _) (hne_le a (fun h ↦ ha (h ▸ μ.refl _)) hab))))
  refine ⟨?_, hsing⟩
  have hex_ne : ∃ op : M, op ≠ oneVal one M ∧ μ (oneVal one M) op := by
    by_contra hno
    push Not at hno
    apply hμ.ne_bot
    refine Congruence.ext fun a b ↦ ⟨fun hab ↦ ?_, fun hab ↦ hab ▸ μ.refl a⟩
    by_cases ha : μ (oneVal one M) a
    · exact Congruence.bot_rel.mpr ((by_contra fun h ↦ hno a h ha).trans
        (by_contra fun h ↦ hno b h (μ.trans ha hab)).symm)
    · exact Congruence.bot_rel.mpr (hsing a ha b hab)
  obtain ⟨op, hop_ne, hop_rel⟩ := hex_ne
  have hop_eq : ∀ x : M, x ≠ oneVal one M → μ (oneVal one M) x → x = op := fun x hx_ne hx_rel ↦
    hOrd x op ((le_antisymm (hne_le x hx_ne) (Congruence.principal_le_iff.mpr hx_rel)).symm.trans
      (le_antisymm (hne_le op hop_ne) (Congruence.principal_le_iff.mpr hop_rel)))
  refine ⟨op, ⟨hop_ne, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩, fun op' ⟨_, hop'_iff⟩ ↦
    ((hop'_iff op).mp hop_rel).resolve_left hop_ne |>.symm⟩
  · by_cases hx1 : x = oneVal one M
    · exact Or.inl hx1
    · exact Or.inr (hop_eq x hx1 hx)
  · rintro (rfl | rfl)
    · exact μ.refl _
    · exact hop_rel

/-- **Monolith Characterization of Congruence-Orderable Varieties**: an equational variety `V`
is congruence orderable with respect to `one` iff in every subdirectly irreducible `M ∈ V` with
monolith `μ`, `[1]_μ = {1, op}` for a unique `op ≠ 1` and all other `μ`-classes are singletons. -/
theorem isCongruenceOrderable_variety_iff_monolith_card {L : Language.{u, v}}
    (one : L.Term Empty) {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) :
    IsCongruenceOrderable L one V ↔
      ∀ M ∈ V, IsSubdirectlyIrreducible L M →
        ∀ μ : L.Congruence M, μ.IsMonolith →
          (∃! op : M, op ≠ oneVal one M ∧
            ∀ x : M, μ (oneVal one M) x ↔ x = oneVal one M ∨ x = op) ∧
          (∀ a : M, ¬ μ (oneVal one M) a → ∀ b : M, μ a b → a = b) := by
  refine ⟨fun hOrd M hM _ μ hμ ↦ (hOrd M hM).monolith_card hμ,
    fun hSI M hM a b hpri ↦ by_contra fun hab ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := Congruence.exists_maximal_not_rel (L := L) hab
  let μ : L.Congruence ψ.Quotient :=
    ψ.correspondence ⟨ψ ⊔ Congruence.principal (L := L) a b, le_sup_left⟩
  obtain ⟨⟨op, ⟨hop_ne, hop_iff⟩, _⟩, hsing⟩ := hSI (Bundled.of (c := L.Structure) ψ.Quotient)
    (hV.quotient_mem hM ψ) (Congruence.isSubdirectlyIrreducible_quotient_of_maximal_not_rel hψ) μ
    (Congruence.isMonolith_correspondence_sup_principal_of_maximal_not_rel hψ)
  have hμab : μ (ψ.quotMk a) (ψ.quotMk b) :=
    (Congruence.quotCongruence_toQuotient le_sup_left a b).mpr
      ((le_sup_right : Congruence.principal (L := L) a b ≤ ψ ⊔ _) (Congruence.self_principal a b))
  have hne_q : ψ.quotMk a ≠ ψ.quotMk b := fun h ↦ hψ.prop (ψ.quotMk_eq_iff.mp h)
  have h1a : μ (oneVal one ψ.Quotient) (ψ.quotMk a) := by
    by_contra hnot
    exact hne_q (hsing (ψ.quotMk a) hnot (ψ.quotMk b) hμab)
  have h1b : μ (oneVal one ψ.Quotient) (ψ.quotMk b) := μ.trans h1a hμab
  have hstep : ∀ {x y : M},
      Congruence.principal (L := L) (oneVal one M) x =
        Congruence.principal (L := L) (oneVal one M) y →
      ψ.quotMk x = oneVal one ψ.Quotient → ψ.quotMk y = op → False := fun {x y} hxy hx1 hyop ↦ by
    have hx_rel : ψ (oneVal one M) x :=
      ψ.quotMk_eq_iff.mp ((HomClass.map_oneVal ψ.quotMk one).trans hx1.symm)
    have hy_rel : ψ (oneVal one M) y :=
      Congruence.principal_le_iff.mp (hxy ▸ Congruence.principal_le_iff.mpr hx_rel)
    exact hop_ne (hyop ▸ ((HomClass.map_oneVal ψ.quotMk one).symm.trans
      (ψ.quotMk_eq_iff.mpr hy_rel)).symm)
  rcases (hop_iff (ψ.quotMk a)).mp h1a with ha1 | haop <;>
    rcases (hop_iff (ψ.quotMk b)).mp h1b with hb1 | hbop
  · exact hne_q (ha1.trans hb1.symm)
  · exact hstep hpri ha1 hbop
  · exact hstep hpri.symm hb1 haop
  · exact hne_q (haop.trans hbop.symm)

/-- **Sharp Opremum Characterization of Subdirectly Irreducible Fregean Algebras (structure
level)**: `M` is subdirectly irreducible iff `{x : M | x ≠ 1}` has a greatest element under
`congPreorder`. -/
theorem IsFregeanOn.isSubdirectlyIrreducible_iff_exists_isOpremum {L : Language.{u, v}}
    {one : L.Term Empty} {M : Type w} [L.Structure M] (hF : IsFregeanOn L one M) :
    IsSubdirectlyIrreducible L M ↔
      ∃ op : M, @IsGreatest M (congPreorder L one M).toLE {x : M | x ≠ oneVal one M} op := by
  refine ⟨fun hSI ↦ ?_, fun ⟨op, hop_ne, hop_max⟩ ↦ ?_⟩
  · obtain ⟨μ, hμ⟩ := isSubdirectlyIrreducible_iff_exists_monolith.mp hSI
    obtain ⟨⟨op, ⟨hop_ne, hop_iff⟩, _⟩, _⟩ := hF.isCongruenceOrderableOn.monolith_card hμ
    have hμop : μ = Congruence.principal (L := L) (oneVal one M) op := le_antisymm
      (hμ.le_of_ne_bot fun hbot ↦ hop_ne (Congruence.bot_rel.mp
        (hbot ▸ Congruence.self_principal _ _)).symm)
      (Congruence.principal_le_iff.mpr ((hop_iff op).mpr (Or.inr rfl)))
    refine ⟨op, hop_ne, fun x (hx : x ≠ oneVal one M) ↦ ?_⟩
    change congLe L one x op
    rw [congLe_def, ← hμop]
    exact hμ.le_of_ne_bot fun hbot ↦ hx (Congruence.bot_rel.mp
      (hbot ▸ Congruence.self_principal _ _)).symm
  · refine isSubdirectlyIrreducible_iff_exists_monolith.mpr
      ⟨Congruence.principal (L := L) (oneVal one M) op, fun hbot ↦ hop_ne ?_, fun θ hθ ↦ ?_⟩
    · exact (Congruence.bot_rel.mp (hbot ▸ Congruence.self_principal _ _)).symm
    · have hex : ∃ x : M, x ≠ oneVal one M ∧ θ (oneVal one M) x := by
        by_contra hno
        push Not at hno
        exact hθ (hF.isOneRegularOn θ ⊥ fun x ↦
          ⟨fun hx ↦ Congruence.bot_rel.mpr (by_contra fun h ↦ hno x h hx).symm,
           fun hx ↦ (Congruence.bot_rel.mp hx) ▸ θ.refl _⟩)
      obtain ⟨x, hx_ne, hx_rel⟩ := hex
      exact (congLe_iff.mp (hop_max hx_ne)).trans (Congruence.principal_le_iff.mpr hx_rel)

/-- **Sharp Opremum Characterization of Subdirectly Irreducible Fregean Algebras**: in a
Fregean class `V`, `M ∈ V` is subdirectly irreducible iff `M` has a greatest proper element
`op` in the congruence ordering. -/
theorem IsFregean.isSubdirectlyIrreducible_iff_exists_isOpremum {L : Language.{u, v}}
    {one : L.Term Empty} {V : Set (Bundled.{w} L.Structure)} (hF : IsFregean L one V)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V) :
    IsSubdirectlyIrreducible L M ↔
      ∃ op : M, @IsGreatest M (congPreorder L one M).toLE {x : M | x ≠ oneVal one M} op :=
  (hF M hM).isSubdirectlyIrreducible_iff_exists_isOpremum

/-- Canonical embedding of `M` into `OrderDual (UpperSet {μ : L.Congruence M //
IsCompletelyMeetIrred μ})` sending `a` to `{μ | μ (oneVal one M) a}`. -/
@[expose] def heytingEmbeddingFromCm {L : Language.{u, v}} (one : L.Term Empty) (M : Type w)
    [L.Structure M] :
    M → OrderDual (UpperSet {μ : L.Congruence M // IsCompletelyMeetIrred μ}) :=
  fun a ↦ OrderDual.toDual ⟨{μ | μ.val (oneVal one M) a}, fun _ _ hle ha ↦ hle ha⟩

/-- Definitional unfolding of `heytingEmbeddingFromCm one M a`. -/
theorem heytingEmbeddingFromCm_def {L : Language.{u, v}} (one : L.Term Empty) (M : Type w)
    [L.Structure M] (a : M) : heytingEmbeddingFromCm one M a =
      OrderDual.toDual ⟨{μ | μ.val (oneVal one M) a}, fun _ _ hle ha ↦ hle ha⟩ := rfl

@[simp, grind =] theorem mem_ofDual_heytingEmbeddingFromCm {L : Language.{u, v}}
    {one : L.Term Empty} {M : Type w} [L.Structure M] {a : M}
    {μ : {μ : L.Congruence M // IsCompletelyMeetIrred μ}} :
    μ ∈ (OrderDual.ofDual (heytingEmbeddingFromCm one M a) :
      UpperSet {μ : L.Congruence M // IsCompletelyMeetIrred μ}) ↔ μ.val (oneVal one M) a := Iff.rfl

/-- `heytingEmbeddingFromCm` maps `oneVal one M` to `⊤`. -/
@[simp] theorem heytingEmbeddingFromCm_oneVal {L : Language.{u, v}} (one : L.Term Empty)
    (M : Type w) [L.Structure M] : heytingEmbeddingFromCm one M (oneVal one M) = ⊤ := by
  apply OrderDual.ofDual.injective
  ext μ
  simp [(μ.val).refl (oneVal one M)]

/-- `heytingEmbeddingFromCm one M a ≤ heytingEmbeddingFromCm one M b ↔ congLe L one a b`. -/
theorem heytingEmbeddingFromCm_le_iff {L : Language.{u, v}} (one : L.Term Empty) (M : Type w)
    [L.Structure M] (a b : M) :
    heytingEmbeddingFromCm one M a ≤ heytingEmbeddingFromCm one M b ↔ congLe L one a b := by
  change (↑(OrderDual.ofDual (heytingEmbeddingFromCm one M a)) :
    Set {μ : L.Congruence M // IsCompletelyMeetIrred μ}) ⊆
    (↑(OrderDual.ofDual (heytingEmbeddingFromCm one M b)) :
      Set {μ : L.Congruence M // IsCompletelyMeetIrred μ}) ↔ _
  refine ⟨fun hsub ↦ ?_, fun hle μ hμa ↦
    (hle.trans (Congruence.principal_le_iff.mpr hμa)) (Congruence.self_principal _ b)⟩
  rw [congLe_iff, Congruence.eq_sInf_isCompletelyMeetIrred
    (Congruence.principal (L := L) (oneVal one M) a)]
  exact le_sInf fun μ ⟨hμa, hcm⟩ ↦ Congruence.principal_le_iff.mpr
    (hsub (show (⟨μ, hcm⟩ : {ν : L.Congruence M // IsCompletelyMeetIrred ν}) ∈
      (OrderDual.ofDual (heytingEmbeddingFromCm one M a) : UpperSet _) from
      hμa (Congruence.self_principal _ _)))

/-- **Injectivity of `heytingEmbeddingFromCm`**: for congruence-orderable `M`,
`heytingEmbeddingFromCm one M` is injective. -/
theorem IsCongruenceOrderableOn.injective_heytingEmbeddingFromCm {L : Language.{u, v}}
    {one : L.Term Empty} {M : Type w} [L.Structure M] (hOrd : IsCongruenceOrderableOn L one M) :
    Function.Injective (heytingEmbeddingFromCm one M) := fun a b hab ↦ hOrd a b (le_antisymm
  ((heytingEmbeddingFromCm_le_iff one M b a).mp hab.ge)
  ((heytingEmbeddingFromCm_le_iff one M a b).mp hab.le))

end SubdirectlyIrreducibleAndHeyting

/-! ### Non-Vacuity and Separation Witnesses -/

section SeparationWitnesses

/-- Mal'cev term `(x₀ * x₁) * x₂` for `BoolXor` over `binLanguage`. -/
@[expose] def fregeanBoolXorMalcevTerm : binLanguage.Term (Fin 3) :=
  binMulTerm (binMulTerm (Term.var 0) (Term.var 1)) (Term.var 2)

/-- Definitional unfolding of `fregeanBoolXorMalcevTerm`. -/
theorem fregeanBoolXorMalcevTerm_def :
    fregeanBoolXorMalcevTerm =
      binMulTerm (binMulTerm (Term.var 0) (Term.var 1)) (Term.var 2) := rfl

/-- `fregeanBoolXorMalcevTerm` is a Mal'cev term on `BoolXor` over `binLanguage`. -/
theorem isMalcevTermOnPointed_boolXor :
    IsMalcevTermOnPointed binLanguage BoolXor fregeanBoolXorMalcevTerm :=
  ⟨fun ⟨x⟩ ⟨z⟩ ↦ BoolXor.ext <| (by decide : ∀ a b : Bool, ((a != a) != b) = b) x z,
   fun ⟨x⟩ ⟨z⟩ ↦ BoolXor.ext <| (by decide : ∀ a b : Bool, ((a != b) != b) = a) x z⟩

/-- Positive witness: `classHSP {Bundled.of BoolXor}` over `binLanguage` is congruence-permutable.
-/
theorem isCongrPermutableClass_classHSP_boolXor :
    IsCongrPermutableClass (classHSP {Bundled.of (c := binLanguage.Structure) BoolXor}) := by
  intro M hM
  let fL : Fin 3 → Fin 2 := ![0, 0, 1]
  let fR : Fin 3 → Fin 2 := ![0, 1, 1]
  have ht := mem_modelsFinEquations_iff.mp (classHSP_subset_modelsFinEquations_finEquationalTheory
    {Bundled.of (c := binLanguage.Structure) BoolXor} hM)
  have h1 : SatisfiesEquation M (fregeanBoolXorMalcevTerm.relabel fL) (Term.var 1) :=
    ht ⟨2, fregeanBoolXorMalcevTerm.relabel fL, Term.var 1⟩ fun A hA ↦ by
      rw [Set.mem_singleton_iff] at hA
      subst hA
      intro v
      have h0 := isMalcevTermOnPointed_boolXor.1 (v 0) (v 1)
      rwa [Term.realize_relabel, show v ∘ fL = ![v 0, v 0, v 1] from
        funext fun i ↦ by fin_cases i <;> rfl]
  have h2 : SatisfiesEquation M (fregeanBoolXorMalcevTerm.relabel fR) (Term.var 0) :=
    ht ⟨2, fregeanBoolXorMalcevTerm.relabel fR, Term.var 0⟩ fun A hA ↦ by
      rw [Set.mem_singleton_iff] at hA
      subst hA
      intro v
      have h0 := isMalcevTermOnPointed_boolXor.2 (v 0) (v 1)
      rwa [Term.realize_relabel, show v ∘ fR = ![v 0, v 1, v 1] from
        funext fun i ↦ by fin_cases i <;> rfl]
  refine IsMalcevTermOnPointed.isCongrPermutable (p := fregeanBoolXorMalcevTerm)
    ⟨fun x z ↦ ?_, fun x z ↦ ?_⟩
  · have h := h1 ![x, z]
    rwa [Term.realize_relabel, show ![x, z] ∘ fL = ![x, x, z] from
      funext fun i ↦ by fin_cases i <;> rfl] at h
  · have h := h2 ![x, z]
    rwa [Term.realize_relabel, show ![x, z] ∘ fR = ![x, z, z] from
      funext fun i ↦ by fin_cases i <;> rfl] at h

/-- Negative witness: `classHSP {Bundled.of BoolAnd}` over `binLanguage` is not
congruence-permutable, witnessed by the 3-element chain subalgebra of `BoolAnd × BoolAnd`. -/
theorem not_isCongrPermutableClass_classHSP_boolAnd :
    ¬ IsCongrPermutableClass (classHSP {Bundled.of (c := binLanguage.Structure) BoolAnd}) := by
  intro hcp
  have hmemAnd : ∀ a b c d : Bool, a ≤ b → c ≤ d → (a && c) ≤ (b && d) := by decide
  let S : binLanguage.Substructure (BoolAnd × BoolAnd) :=
    { carrier := {p : BoolAnd × BoolAnd | p.1.toBool ≤ p.2.toBool}
      fun_mem := fun {n} f x hx ↦ match n, f with
        | 2, PUnit.unit => hmemAnd _ _ _ _ (hx 0) (hx 1) }
  have hS_mem : Bundled.of (c := binLanguage.Structure) S ∈
      classHSP {Bundled.of (c := binLanguage.Structure) BoolAnd} := by
    have hmem := subset_classHSP _
      (Set.mem_singleton (Bundled.of (c := binLanguage.Structure) BoolAnd))
    exact classS_classHSP _ ▸ mem_classS_iff_exists_substructure.mpr
      ⟨_, prod_mem_classHSP hmem hmem, S, ⟨Equiv.refl _ _⟩⟩
  let a : S := ⟨(⟨false⟩, ⟨false⟩), show (false : Bool) ≤ false by decide⟩
  let b : S := ⟨(⟨false⟩, ⟨true⟩), show (false : Bool) ≤ true by decide⟩
  let c : S := ⟨(⟨true⟩, ⟨true⟩), show (true : Bool) ≤ true by decide⟩
  let α := Congruence.principal (L := binLanguage) a b
  let β := Congruence.principal (L := binLanguage) b c
  have hp := hcp _ hS_mem α β
  rw [Congruence.permutes_iff] at hp
  obtain ⟨w, hwa, hwb⟩ :=
    (hp a c).mp ⟨b, Congruence.self_principal a b, Congruence.self_principal b c⟩
  have hα : α ≤ Congruence.ker ((Hom.fst binLanguage BoolAnd BoolAnd).comp S.subtype.toHom) :=
    Congruence.principal_le_iff.mpr rfl
  have hβ : β ≤ Congruence.ker ((Hom.snd binLanguage BoolAnd BoolAnd).comp S.subtype.toHom) :=
    Congruence.principal_le_iff.mpr rfl
  have hw1 : w.val.1.toBool = true := congrArg BoolAnd.toBool ((Congruence.ker_rel _).mp (hα hwb))
  have hw2 : w.val.2.toBool = false :=
    congrArg BoolAnd.toBool ((Congruence.ker_rel _).mp (hβ hwa)).symm
  have hle : w.val.1.toBool ≤ w.val.2.toBool := w.property
  rw [hw1, hw2] at hle
  revert hle
  decide

/-- Local `Language.ring` structure compatibility instance on `ZMod 2`. -/
@[instance_reducible] local instance instCompatibleRingZMod2Fregean :
    Ring.CompatibleRing (ZMod 2) :=
  Ring.compatibleRingOfRing (ZMod 2)

/-- Local `Language.ring` structure compatibility instance on `ZMod 3`. -/
@[instance_reducible] local instance instCompatibleRingZMod3Fregean :
    Ring.CompatibleRing (ZMod 3) :=
  Ring.compatibleRingOfRing (ZMod 3)

/-- Positive witness: over `Language.ring` pointed by `0`, `ZMod 2` is congruence-orderable and
congruence $1$-regular, hence Fregean. -/
theorem isFregeanOn_zmod2 :
    IsFregeanOn Language.ring (0 : Language.ring.Term Empty) (ZMod 2) := by
  have h0 : oneVal (0 : Language.ring.Term Empty) (ZMod 2) = 0 := by simp [oneVal_def]
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hOrd : IsCongruenceOrderableOn Language.ring (0 : Language.ring.Term Empty) (ZMod 2) :=
    fun a b h ↦ by
      rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
      · rfl
      · have hrel := Congruence.ext_iff.mp h 0 1
        rw [h0, Congruence.principal_self, Congruence.bot_rel] at hrel
        exact absurd (hrel.mpr (Congruence.self_principal 0 1)) (by decide)
      · have hrel := Congruence.ext_iff.mp h 0 1
        rw [h0, Congruence.principal_self, Congruence.bot_rel] at hrel
        exact absurd (hrel.mp (Congruence.self_principal 0 1)) (by decide)
      · rfl
  refine ⟨fun θ₁ θ₂ h12 ↦ Congruence.ext fun a b ↦ ?_, hOrd⟩
  rw [h0] at h12
  rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
  · exact ⟨fun _ ↦ θ₂.refl _, fun _ ↦ θ₁.refl _⟩
  · exact h12 1
  · exact ⟨fun h ↦ θ₂.symm ((h12 1).mp (θ₁.symm h)),
      fun h ↦ θ₁.symm ((h12 1).mpr (θ₂.symm h))⟩
  · exact ⟨fun _ ↦ θ₂.refl _, fun _ ↦ θ₁.refl _⟩

/-- Positive witness: over `Language.ring` pointed by `0`, `x₁ + (-x₀)` is a subtractive binary
term on `ZMod 2`. -/
theorem isPointedSubtractiveTermOn_zmod2 :
    IsPointedSubtractiveTermOn Language.ring (0 : Language.ring.Term Empty)
      (Term.var 1 + -Term.var 0) (ZMod 2) :=
  ⟨fun x ↦ by simpa [oneVal_def] using (by decide : ∀ z : ZMod 2, z + z = 0) x,
   fun _ ↦ by simp [oneVal_def]⟩

/-- Positive witness: over `Language.ring` pointed by `0`, `x₁ + (-x₀)` is a subtractive binary
term on `ZMod 3`. -/
theorem isPointedSubtractiveTermOn_zmod3 :
    IsPointedSubtractiveTermOn Language.ring (0 : Language.ring.Term Empty)
      (Term.var 1 + -Term.var 0) (ZMod 3) :=
  ⟨fun _ ↦ by simp [oneVal_def], fun _ ↦ by simp [oneVal_def]⟩

/-- Positive witness: over `Language.ring` pointed by `0`, `ZMod 3` is congruence $1$-regular. -/
theorem isOneRegularOn_zmod3 :
    IsOneRegularOn Language.ring (0 : Language.ring.Term Empty) (ZMod 3) := by
  refine isOneRegularOn_iff_le.mpr fun θ₁ θ₂ h12 a b hab ↦ ?_
  let s : Language.ring.Term (Fin 2) := Term.var 1 + -Term.var 0
  have hdiag := θ₁.realize_term_equiv s (v₁ := ![a, a]) (v₂ := ![a, b]) fun i ↦ by
    fin_cases i
    exacts [θ₁.refl a, hab]
  rw [isPointedSubtractiveTermOn_zmod3.diag a] at hdiag
  have h2 := h12 _ hdiag
  let addTerm : Language.ring.Term (Fin 2) := Term.var 0 + Term.var 1
  have h3 := θ₂.realize_term_equiv addTerm
    (v₁ := ![oneVal (0 : Language.ring.Term Empty) (ZMod 3), a])
    (v₂ := ![s.realize ![a, b], a]) fun i ↦ by
      fin_cases i
      exacts [h2, θ₂.refl a]
  have hlhs : addTerm.realize ![oneVal (0 : Language.ring.Term Empty) (ZMod 3), a] = a := by
    simp [addTerm, oneVal_def]
  have hrhs : addTerm.realize ![s.realize ![a, b], a] = b := by
    simp [addTerm, s]
  rwa [hlhs, hrhs] at h3

/-- Negative separation witness: over `Language.ring` pointed by `0`, `ZMod 3` is not congruence
orderable. -/
theorem not_isCongruenceOrderableOn_zmod3 :
    ¬ IsCongruenceOrderableOn Language.ring (0 : Language.ring.Term Empty) (ZMod 3) := by
  intro hOrd
  have hneg : ∀ a b : ZMod 3, -a = b →
      Congruence.principal (L := Language.ring)
        (oneVal (0 : Language.ring.Term Empty) (ZMod 3)) b ≤
        Congruence.principal (L := Language.ring)
        (oneVal (0 : Language.ring.Term Empty) (ZMod 3)) a := fun a b hab ↦
    Congruence.principal_le_iff.mpr (by
      have h := (Congruence.principal (L := Language.ring)
          (oneVal (0 : Language.ring.Term Empty) (ZMod 3)) a).realize_term_equiv
        (-Term.var 0 : Language.ring.Term (Fin 1)) (v₁ := ![0]) (v₂ := ![a]) fun i ↦ by
          fin_cases i
          simpa [oneVal_def] using
            Congruence.self_principal (L := Language.ring)
              (oneVal (0 : Language.ring.Term Empty) (ZMod 3)) a
      have h0 : (-Term.var 0 : Language.ring.Term (Fin 1)).realize ![(0 : ZMod 3)] =
          oneVal (0 : Language.ring.Term Empty) (ZMod 3) := by simp [oneVal_def]
      have ha : (-Term.var 0 : Language.ring.Term (Fin 1)).realize ![a] = b := by simp [hab]
      rwa [h0, ha] at h)
  exact absurd (hOrd 1 2 (le_antisymm (hneg 2 1 (by decide)) (hneg 1 2 (by decide)))) (by decide)

end SeparationWitnesses

end FirstOrder.Language
