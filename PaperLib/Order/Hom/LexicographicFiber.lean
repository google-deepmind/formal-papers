module

public import PaperLib.Order.Hom.SigmaLex
public import PaperLib.Order.Hom.SumLex
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Sort

/-!
# Order-Preserving Fibers, Lexicographic Decompositions, and Finite Fiber Rigidity

This module develops the order-theoretic structure of fibers of bundled monotone maps `φ : S →o T`,
canonical lexicographic fiber decompositions over partially ordered targets, and finite
fiber-cardinality rigidity:

1. **Equal-cardinality chain isomorphism (`OrderIso.nonempty_iff_natCard_eq`)**: two finite linear
   orders are order-isomorphic if and only if their `Nat.card`s agree, complementing Mathlib's
   well-founded rigidity instances `OrderIso.subsingleton_of_wellFoundedLT` and
   `OrderIso.unique_of_wellFoundedLT`.
2. **Order-preserving fibers and convexity (`OrderHom.fiber`, `OrderHom.fiberEmb`)**: subtype
   fibers `{s : S // φ s = t}` with their canonical subtype order embeddings, singleton fibers of
   `OrderHom.id` and coerced `OrderIso`s (`OrderHom.instUniqueFiberId`,
   `OrderHom.uniqueFiberOfOrderIso`), order-connectedness of fibers over partially ordered targets
   (`OrderHom.ordConnected_preimage_singleton`, `OrderHom.ordConnected_setOf_apply_eq`), and
   commuting-square congruence of fibers (`OrderHom.fiberCongrOrderIso`).
3. **Canonical lexicographic fiber decompositions (`OrderHom.fiberSigmaOrderIso`,
   `OrderHom.compFiberOrderIso`)**: for `[LinearOrder S] [PartialOrder T]`, `S` is canonically
   order-isomorphic to `Σₗ t : T, φ.fiber t` compatibly with `OrderHom.sigmaLexFst`; for
   composable monotone maps across `[LinearOrder S] [PartialOrder T] [Preorder W]`,
   `(ψ.comp φ).fiber w ≃o Σₗ t : ψ.fiber w, φ.fiber t.1`; together with explicit fiber
   identifications for `OrderHom.sumLexMap`, `OrderHom.sigmaLexMap`, and `OrderHom.sigmaLexFst`.
4. **Finite fiber-cardinality rigidity (`OrderHom.eq_iff_forall_natCard_fiber_eq`)**: two monotone
   maps from a finite linear order into a partial order are equal if and only if all of their
   fibers have equal `Nat.card`.
5. **Sharpness and non-vacuity witnesses**: indiscrete-preorder counterexamples showing sharpness
   of `[PartialOrder T]` in both fiber convexity and `fiberSigmaOrderIso`, a `Bool × Bool`
   counterexample showing sharpness of `[LinearOrder S]` in `fiberSigmaOrderIso`, an infinite-chain
   shift counterexample on `ℤ →o Bool` showing sharpness of `[Finite S]` in fiber rigidity even up
   to fiberwise order isomorphism, and a positive multi-element fiber witness on `Fin 4 →o Fin 2`.

## Main declarations

- `OrderIso.nonempty_iff_natCard_eq`: equal-cardinality criterion for `Nonempty (L₁ ≃o L₂)` on
  finite linear orders.
- `OrderHom.fiber`, `OrderHom.fiberEmb`: order-preserving fiber `{s : S // φ s = t}` and its
  canonical `OrderEmbedding` into `S`.
- `OrderHom.instUniqueFiberId`, `OrderHom.uniqueFiberOfOrderIso`: `Unique` structures on fibers of
  identity maps and order isomorphisms.
- `OrderHom.ordConnected_preimage_singleton`, `OrderHom.ordConnected_setOf_apply_eq`:
  order-connectedness of fibers over partially ordered targets.
- `OrderHom.fiberCongrOrderIso`: order isomorphism between fibers across a commuting square of
  order isomorphisms.
- `OrderHom.fiberSigmaOrderIso`, `OrderHom.compFiberOrderIso`: canonical lexicographic fiber
  decompositions of a linear order over a poset and along compositions.
- `OrderHom.sumLexMapInlFiberOrderIso`, `OrderHom.sumLexMapInrFiberOrderIso`,
  `OrderHom.sigmaLexMapFiberOrderIso`, `OrderHom.sigmaLexFstFiberOrderIso`: fiber order
  isomorphisms for binary and indexed lexicographic sum maps and first projection.
- `OrderHom.eq_iff_forall_natCard_fiber_eq`: finite fiber-cardinality rigidity for `S →o T`.
- `OrderHom.exists_preorder_orderHom_not_ordConnected_fiber`,
  `OrderHom.isEmpty_boolProd_fiberSigmaOrderIso`,
  `OrderHom.exists_preorder_isEmpty_finTwo_fiberSigmaOrderIso`,
  `OrderHom.intStepZero`, `OrderHom.intStepOne`, `OrderHom.intStepFiberOrderIso`,
  `OrderHom.exists_ne_orderHom_int_bool_forall_fiber_orderIso`,
  `OrderHom.finFourDivTwo`, `OrderHom.exists_finFour_lt_fiberSigmaOrderIso_fst_eq`: sharpness and
  non-vacuity witnesses.
-/

@[expose] public section

namespace OrderIso

/-- Two finite linear orders admit an order isomorphism if and only if their `Nat.card`s are
equal. -/
theorem nonempty_iff_natCard_eq {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    [Finite L₁] [Finite L₂] :
    Nonempty (L₁ ≃o L₂) ↔ Nat.card L₁ = Nat.card L₂ := by
  refine ⟨fun ⟨e⟩ ↦ Nat.card_congr e.toEquiv, fun h ↦ ?_⟩
  cases nonempty_fintype L₁
  cases nonempty_fintype L₂
  have hcard : Fintype.card L₁ = Fintype.card L₂ := by
    simpa only [Nat.card_eq_fintype_card] using h
  exact ⟨(Fintype.orderIsoFinOfCardEq L₁ rfl).symm.trans
    (Fintype.orderIsoFinOfCardEq L₂ hcard.symm)⟩

end OrderIso

namespace OrderHom

section FiberDefs

variable {S T : Type*} [Preorder S] [Preorder T]

/-- Order-preserving fiber `{s : S // φ s = t}` of a bundled monotone map `φ : S →o T` over
`t : T`, inheriting its `Preorder` (or `PartialOrder` / `LinearOrder`) from `S`. -/
abbrev fiber (φ : S →o T) (t : T) : Type _ :=
  {s : S // φ s = t}

/-- Canonical subtype order embedding of `φ.fiber t` into the domain `S`. -/
def fiberEmb (φ : S →o T) (t : T) : fiber φ t ↪o S :=
  OrderEmbedding.subtype fun s ↦ φ s = t

/-- Definitional expansion of `OrderHom.fiberEmb` as `OrderEmbedding.subtype`. -/
lemma fiberEmb_def (φ : S →o T) (t : T) :
    fiberEmb φ t = OrderEmbedding.subtype (fun s ↦ φ s = t) :=
  rfl

/-- Evaluating `fiberEmb φ t` at `x` returns the underlying element `x.1` in `S`. -/
@[simp, grind =]
lemma fiberEmb_apply (φ : S →o T) (t : T) (x : fiber φ t) :
    fiberEmb φ t x = x.val :=
  rfl

/-- Applying `φ` to the image of any `x : φ.fiber t` under `fiberEmb φ t` yields `t`. -/
lemma apply_fiberEmb (φ : S →o T) (t : T) (x : fiber φ t) :
    φ (fiberEmb φ t x) = t :=
  x.property

/-- Transporting an element of `fiber φ t₁` along `h : t₁ = t₂` preserves its underlying value in
`S`. -/
@[simp, grind =]
lemma fiber_eq_rec_val (φ : S →o T) {t₁ t₂ : T} (h : t₁ = t₂) (x : fiber φ t₁) :
    (h ▸ x : fiber φ t₂).val = x.val := by
  subst h
  rfl

end FiberDefs

section FiberProperties

/-- Over any `s : S`, the fiber of `OrderHom.id : S →o S` has unique element `⟨s, rfl⟩`. -/
instance instUniqueFiberId {S : Type*} [Preorder S] (s : S) :
    Unique {x : S // (OrderHom.id : S →o S) x = s} where
  default := ⟨s, rfl⟩
  uniq x := Subtype.ext x.property

/-- Over any `t : T`, the fiber of an order isomorphism `e : S ≃o T` (viewed as `S →o T`) has
unique element `⟨e.symm t, e.apply_symm_apply t⟩`. -/
@[instance_reducible]
def uniqueFiberOfOrderIso {S T : Type*} [Preorder S] [Preorder T] (e : S ≃o T) (t : T) :
    Unique (fiber e.toOrderHom t) where
  default := ⟨e.symm t, e.apply_symm_apply t⟩
  uniq x := Subtype.ext (e.injective (x.property.trans (e.apply_symm_apply t).symm))

/-- The unique element of `fiber e.toOrderHom t` under `uniqueFiberOfOrderIso e t` is
`⟨e.symm t, e.apply_symm_apply t⟩`. -/
@[simp]
lemma uniqueFiberOfOrderIso_default {S T : Type*} [Preorder S] [Preorder T] (e : S ≃o T) (t : T) :
    (uniqueFiberOfOrderIso e t).default = ⟨e.symm t, e.apply_symm_apply t⟩ :=
  rfl

/-- For any monotone map `φ : S →o T` from a preorder into a partial order and any `t : T`, the
singleton preimage `φ ⁻¹' {t}` is order-connected (`Set.OrdConnected`). -/
theorem ordConnected_preimage_singleton {S T : Type*} [Preorder S] [PartialOrder T]
    (φ : S →o T) (t : T) :
    Set.OrdConnected (φ ⁻¹' ({t} : Set T)) :=
  ⟨fun _ hs₁ _ hs₂ _ hx ↦ le_antisymm (hs₂ ▸ φ.monotone hx.2) (hs₁ ▸ φ.monotone hx.1)⟩

/-- For any monotone map `φ : S →o T` from a preorder into a partial order and any `t : T`, the
fiber `{s : S | φ s = t}` is order-connected (`Set.OrdConnected`). -/
theorem ordConnected_setOf_apply_eq {S T : Type*} [Preorder S] [PartialOrder T]
    (φ : S →o T) (t : T) :
    Set.OrdConnected {s : S | φ s = t} :=
  ordConnected_preimage_singleton φ t

/-- Commuting-square congruence of fibers: given monotone maps `f : α₁ →o β₁` and `g : α₂ →o β₂`
intertwined by order isomorphisms `eα : α₁ ≃o α₂` and `eβ : β₁ ≃o β₂` via
`∀ a, g (eα a) = eβ (f a)`, restriction of `eα` induces an order isomorphism
`fiber f b₁ ≃o fiber g (eβ b₁)`. -/
def fiberCongrOrderIso {α₁ α₂ β₁ β₂ : Type*} [Preorder α₁] [Preorder α₂] [Preorder β₁]
    [Preorder β₂] (f : α₁ →o β₁) (g : α₂ →o β₂) (eα : α₁ ≃o α₂) (eβ : β₁ ≃o β₂)
    (hcomm : ∀ a, g (eα a) = eβ (f a)) (b₁ : β₁) :
    fiber f b₁ ≃o fiber g (eβ b₁) where
  toFun x := ⟨eα x.val, by rw [hcomm, x.property]⟩
  invFun y := ⟨eα.symm y.val, eβ.injective (by rw [← hcomm, eα.apply_symm_apply, y.property])⟩
  left_inv x := Subtype.ext (eα.symm_apply_apply x.val)
  right_inv y := Subtype.ext (eα.apply_symm_apply y.val)
  map_rel_iff' := eα.map_rel_iff

/-- Underlying value of `fiberCongrOrderIso f g eα eβ hcomm b₁ x` in `α₂`. -/
@[simp, grind =]
lemma fiberCongrOrderIso_apply {α₁ α₂ β₁ β₂ : Type*} [Preorder α₁] [Preorder α₂] [Preorder β₁]
    [Preorder β₂] (f : α₁ →o β₁) (g : α₂ →o β₂) (eα : α₁ ≃o α₂) (eβ : β₁ ≃o β₂)
    (hcomm : ∀ a, g (eα a) = eβ (f a)) (b₁ : β₁) (x : fiber f b₁) :
    (fiberCongrOrderIso f g eα eβ hcomm b₁ x).val = eα x.val :=
  rfl

/-- Underlying value of `(fiberCongrOrderIso f g eα eβ hcomm b₁).symm y` in `α₁`. -/
@[simp, grind =]
lemma fiberCongrOrderIso_symm_apply {α₁ α₂ β₁ β₂ : Type*} [Preorder α₁] [Preorder α₂]
    [Preorder β₁] [Preorder β₂] (f : α₁ →o β₁) (g : α₂ →o β₂) (eα : α₁ ≃o α₂) (eβ : β₁ ≃o β₂)
    (hcomm : ∀ a, g (eα a) = eβ (f a)) (b₁ : β₁) (y : fiber g (eβ b₁)) :
    ((fiberCongrOrderIso f g eα eβ hcomm b₁).symm y).val = eα.symm y.val :=
  rfl

end FiberProperties

section FiberDecompositions

/-- Canonical lexicographic fiber decomposition: every monotone map `φ : S →o T` from a linear
order `S` into a partial order `T` induces an order isomorphism
`S ≃o (Σₗ t : T, fiber φ t)` sending `s ↦ toLex ⟨φ s, ⟨s, rfl⟩⟩`. -/
def fiberSigmaOrderIso {S T : Type*} [LinearOrder S] [PartialOrder T] (φ : S →o T) :
    S ≃o (Σₗ t : T, fiber φ t) where
  toFun s := toLex (⟨φ s, ⟨s, rfl⟩⟩ : Σ t : T, fiber φ t)
  invFun p := (ofLex p).2.val
  left_inv _ := rfl
  right_inv p := by
    induction p using Lex.rec with | h p =>
    obtain ⟨t, s, rfl⟩ := p
    rfl
  map_rel_iff' {s₁ s₂} := by
    have hiff :
        toLex (⟨φ s₁, ⟨s₁, rfl⟩⟩ : Σ t : T, fiber φ t) ≤
          toLex (⟨φ s₂, ⟨s₂, rfl⟩⟩ : Σ t : T, fiber φ t) ↔
          φ s₁ < φ s₂ ∨ ∃ heq : φ s₁ = φ s₂, heq ▸ (⟨s₁, rfl⟩ : fiber φ (φ s₁)) ≤ ⟨s₂, rfl⟩ :=
      Sigma.lex_iff
    refine hiff.trans ⟨?_, fun hle ↦ ?_⟩
    · rintro (hlt | ⟨heq, hle⟩)
      · by_contra! hgt
        exact not_le_of_gt hlt (φ.monotone hgt.le)
      · rwa [← Subtype.coe_le_coe, fiber_eq_rec_val] at hle
    · by_cases heq : φ s₁ = φ s₂
      · refine Or.inr ⟨heq, ?_⟩
        rwa [← Subtype.coe_le_coe, fiber_eq_rec_val]
      · exact Or.inl (lt_of_le_of_ne (φ.monotone hle) heq)

/-- Evaluating `fiberSigmaOrderIso φ` at `s : S` yields `toLex ⟨φ s, ⟨s, rfl⟩⟩`. -/
@[simp, grind =]
lemma fiberSigmaOrderIso_apply {S T : Type*} [LinearOrder S] [PartialOrder T] (φ : S →o T)
    (s : S) :
    fiberSigmaOrderIso φ s = toLex (⟨φ s, ⟨s, rfl⟩⟩ : Σ t : T, fiber φ t) :=
  rfl

/-- Evaluating `(fiberSigmaOrderIso φ).symm` at `p` extracts `(ofLex p).2.1`. -/
@[simp, grind =]
lemma fiberSigmaOrderIso_symm_apply {S T : Type*} [LinearOrder S] [PartialOrder T] (φ : S →o T)
    (p : Σₗ t : T, fiber φ t) :
    (fiberSigmaOrderIso φ).symm p = (ofLex p).2.val :=
  rfl

/-- Applying `sigmaLexFst (fiber φ)` to `fiberSigmaOrderIso φ s` recovers `φ s`. -/
@[grind =]
theorem sigmaLexFst_comp_fiberSigmaOrderIso {S T : Type*} [LinearOrder S] [PartialOrder T]
    (φ : S →o T) (s : S) :
    sigmaLexFst (fiber φ) (fiberSigmaOrderIso φ s) = φ s :=
  rfl

/-- Post-composing `fiberSigmaOrderIso φ` (as an `OrderHom`) with `sigmaLexFst (fiber φ)`
recovers `φ`. -/
@[simp]
theorem sigmaLexFst_comp_toOrderHom_fiberSigmaOrderIso {S T : Type*} [LinearOrder S]
    [PartialOrder T] (φ : S →o T) :
    (sigmaLexFst (fiber φ)).comp (fiberSigmaOrderIso φ).toOrderHom = φ :=
  rfl

/-- Transporting an element of `fiber φ t₁.1` along `h : t₁ = t₂` in `fiber ψ w` preserves its
underlying value in `S`. -/
@[simp, grind =]
lemma comp_fiber_eq_rec_val {S T W : Type*} [Preorder S] [Preorder T] [Preorder W]
    (ψ : T →o W) (φ : S →o T) (w : W) {t₁ t₂ : fiber ψ w}
    (h : t₁ = t₂) (x : fiber φ t₁.val) :
    (h ▸ x : fiber φ t₂.val).val = x.val := by
  subst h
  rfl

/-- Iterated lexicographic fiber decomposition along composable monotone maps `φ : S →o T` and
`ψ : T →o W` with `[LinearOrder S]`, `[PartialOrder T]`, and `[Preorder W]`: over every `w : W`,
`fiber (ψ.comp φ) w` is canonically order-isomorphic to `Σₗ t : fiber ψ w, fiber φ t.1`. -/
def compFiberOrderIso {S T W : Type*} [LinearOrder S] [PartialOrder T] [Preorder W]
    (ψ : T →o W) (φ : S →o T) (w : W) :
    fiber (ψ.comp φ) w ≃o (Σₗ t : fiber ψ w, fiber φ t.val) where
  toFun s := toLex (⟨⟨φ s.val, s.property⟩, ⟨s.val, rfl⟩⟩ : Σ t : fiber ψ w, fiber φ t.val)
  invFun p := ⟨(ofLex p).2.val, (congrArg ψ (ofLex p).2.property).trans (ofLex p).1.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    induction p using Lex.rec with | h p =>
    obtain ⟨⟨t, ht⟩, s, hs⟩ := p
    dsimp at hs
    subst hs
    rfl
  map_rel_iff' {s₁ s₂} := by
    let t₁ : fiber ψ w := ⟨φ s₁.val, s₁.property⟩
    let t₂ : fiber ψ w := ⟨φ s₂.val, s₂.property⟩
    rw [Sigma.Lex.le_def]
    refine ⟨?_, fun hle ↦ ?_⟩
    · rintro (hlt | ⟨heq, hle⟩)
      · by_contra! hgt
        exact not_le_of_gt (Subtype.mk_lt_mk.mp hlt) (φ.monotone hgt.le)
      · rwa [← Subtype.coe_le_coe, comp_fiber_eq_rec_val] at hle
    · by_cases heq : φ s₁.val = φ s₂.val
      · refine Or.inr ⟨Subtype.ext heq, ?_⟩
        rwa [← Subtype.coe_le_coe, comp_fiber_eq_rec_val]
      · exact Or.inl (Subtype.mk_lt_mk.mpr (lt_of_le_of_ne (φ.monotone hle) heq))

/-- Evaluating `compFiberOrderIso ψ φ w` at `s` yields `toLex ⟨⟨φ s.1, s.2⟩, ⟨s.1, rfl⟩⟩`. -/
@[simp, grind =]
lemma compFiberOrderIso_apply {S T W : Type*} [LinearOrder S] [PartialOrder T] [Preorder W]
    (ψ : T →o W) (φ : S →o T) (w : W) (s : fiber (ψ.comp φ) w) :
    compFiberOrderIso ψ φ w s =
      toLex (⟨⟨φ s.val, s.property⟩, ⟨s.val, rfl⟩⟩ : Σ t : fiber ψ w, fiber φ t.val) :=
  rfl

/-- Underlying value in `S` of `(compFiberOrderIso ψ φ w).symm p`. -/
@[simp, grind =]
lemma compFiberOrderIso_symm_coe {S T W : Type*} [LinearOrder S] [PartialOrder T] [Preorder W]
    (ψ : T →o W) (φ : S →o T) (w : W) (p : Σₗ t : fiber ψ w, fiber φ t.val) :
    ((compFiberOrderIso ψ φ w).symm p).val = (ofLex p).2.val :=
  rfl

/-- Canonical order isomorphism identifying `fiber f s₂` with the fiber of `sumLexMap f g` over the
left summand element `toLex (Sum.inl s₂)`. -/
def sumLexMapInlFiberOrderIso {S₁ S₂ T₁ T₂ : Type*} [Preorder S₁] [Preorder S₂]
    [Preorder T₁] [Preorder T₂] (f : S₁ →o S₂) (g : T₁ →o T₂) (s₂ : S₂) :
    fiber f s₂ ≃o fiber (sumLexMap f g) (toLex (Sum.inl s₂)) where
  toFun s₁ := ⟨toLex (Sum.inl s₁.val), congrArg toLex (congrArg Sum.inl s₁.property)⟩
  invFun x :=
    match hx : ofLex x.val with
    | Sum.inl s₁ =>
      ⟨s₁, by
        have hx2 : sumLexMap f g (toLex (Sum.inl s₁)) = toLex (Sum.inl s₂) := by
          rw [← hx, toLex_ofLex]
          exact x.property
        exact Sum.inl.inj (toLex.injective ((sumLexMap_inl f g s₁).symm.trans hx2))⟩
    | Sum.inr t₁ =>
      False.elim (by
        have hx2 : sumLexMap f g (toLex (Sum.inr t₁)) = toLex (Sum.inl s₂) := by
          rw [← hx, toLex_ofLex]
          exact x.property
        exact Sum.inl_ne_inr (toLex.injective ((sumLexMap_inr f g t₁).symm.trans hx2)).symm)
  left_inv _ := Subtype.ext rfl
  right_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (by
    induction u using Lex.rec with | h u =>
    rcases u with s₁ | t₁
    · rfl
    · exact False.elim
        (Sum.inl_ne_inr (toLex.injective ((sumLexMap_inr f g t₁).symm.trans hu)).symm))
  map_rel_iff' := Sum.Lex.inl_le_inl_iff

/-- Evaluating `sumLexMapInlFiberOrderIso f g s₂` at `s₁` embeds `s₁` into the left summand. -/
@[simp, grind =]
lemma sumLexMapInlFiberOrderIso_apply {S₁ S₂ T₁ T₂ : Type*} [Preorder S₁] [Preorder S₂]
    [Preorder T₁] [Preorder T₂] (f : S₁ →o S₂) (g : T₁ →o T₂) (s₂ : S₂) (s₁ : fiber f s₂) :
    sumLexMapInlFiberOrderIso f g s₂ s₁ =
      ⟨toLex (Sum.inl s₁.val), congrArg toLex (congrArg Sum.inl s₁.property)⟩ :=
  rfl

/-- Evaluating `(sumLexMapInlFiberOrderIso f g s₂).symm` on `⟨toLex (Sum.inl s₁), h⟩` extracts
`s₁` in `fiber f s₂`. -/
@[simp, grind =]
lemma sumLexMapInlFiberOrderIso_symm_apply {S₁ S₂ T₁ T₂ : Type*} [Preorder S₁] [Preorder S₂]
    [Preorder T₁] [Preorder T₂] (f : S₁ →o S₂) (g : T₁ →o T₂) (s₂ : S₂) (s₁ : S₁)
    (h : sumLexMap f g (toLex (Sum.inl s₁)) = toLex (Sum.inl s₂)) :
    (sumLexMapInlFiberOrderIso f g s₂).symm ⟨toLex (Sum.inl s₁), h⟩ =
      ⟨s₁, Sum.inl.inj (toLex.injective ((sumLexMap_inl f g s₁).symm.trans h))⟩ :=
  Subtype.ext rfl

/-- Canonical order isomorphism identifying `fiber g t₂` with the fiber of `sumLexMap f g` over the
right summand element `toLex (Sum.inr t₂)`. -/
def sumLexMapInrFiberOrderIso {S₁ S₂ T₁ T₂ : Type*} [Preorder S₁] [Preorder S₂]
    [Preorder T₁] [Preorder T₂] (f : S₁ →o S₂) (g : T₁ →o T₂) (t₂ : T₂) :
    fiber g t₂ ≃o fiber (sumLexMap f g) (toLex (Sum.inr t₂)) where
  toFun t₁ := ⟨toLex (Sum.inr t₁.val), congrArg toLex (congrArg Sum.inr t₁.property)⟩
  invFun x :=
    match hx : ofLex x.val with
    | Sum.inl s₁ =>
      False.elim (by
        have hx2 : sumLexMap f g (toLex (Sum.inl s₁)) = toLex (Sum.inr t₂) := by
          rw [← hx, toLex_ofLex]
          exact x.property
        exact Sum.inl_ne_inr (toLex.injective ((sumLexMap_inl f g s₁).symm.trans hx2)))
    | Sum.inr t₁ =>
      ⟨t₁, by
        have hx2 : sumLexMap f g (toLex (Sum.inr t₁)) = toLex (Sum.inr t₂) := by
          rw [← hx, toLex_ofLex]
          exact x.property
        exact Sum.inr.inj (toLex.injective ((sumLexMap_inr f g t₁).symm.trans hx2))⟩
  left_inv _ := Subtype.ext rfl
  right_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (by
    induction u using Lex.rec with | h u =>
    rcases u with s₁ | t₁
    · exact False.elim
        (Sum.inl_ne_inr (toLex.injective ((sumLexMap_inl f g s₁).symm.trans hu)))
    · rfl)
  map_rel_iff' := Sum.Lex.inr_le_inr_iff

/-- Evaluating `sumLexMapInrFiberOrderIso f g t₂` at `t₁` embeds `t₁` into the right summand. -/
@[simp, grind =]
lemma sumLexMapInrFiberOrderIso_apply {S₁ S₂ T₁ T₂ : Type*} [Preorder S₁] [Preorder S₂]
    [Preorder T₁] [Preorder T₂] (f : S₁ →o S₂) (g : T₁ →o T₂) (t₂ : T₂) (t₁ : fiber g t₂) :
    sumLexMapInrFiberOrderIso f g t₂ t₁ =
      ⟨toLex (Sum.inr t₁.val), congrArg toLex (congrArg Sum.inr t₁.property)⟩ :=
  rfl

/-- Evaluating `(sumLexMapInrFiberOrderIso f g t₂).symm` on `⟨toLex (Sum.inr t₁), h⟩` extracts
`t₁` in `fiber g t₂`. -/
@[simp, grind =]
lemma sumLexMapInrFiberOrderIso_symm_apply {S₁ S₂ T₁ T₂ : Type*} [Preorder S₁] [Preorder S₂]
    [Preorder T₁] [Preorder T₂] (f : S₁ →o S₂) (g : T₁ →o T₂) (t₂ : T₂) (t₁ : T₁)
    (h : sumLexMap f g (toLex (Sum.inr t₁)) = toLex (Sum.inr t₂)) :
    (sumLexMapInrFiberOrderIso f g t₂).symm ⟨toLex (Sum.inr t₁), h⟩ =
      ⟨t₁, Sum.inr.inj (toLex.injective ((sumLexMap_inr f g t₁).symm.trans h))⟩ :=
  Subtype.ext rfl

private lemma toLex_sigma_same_le_iff {S : Type*} [Preorder S] {V : S → Type*}
    [∀ s, Preorder (V s)] {s : S} {v₁ v₂ : V s} :
    (toLex ⟨s, v₁⟩ : Σₗ s', V s') ≤ toLex ⟨s, v₂⟩ ↔ v₁ ≤ v₂ := by
  rw [Sigma.Lex.le_def]
  refine ⟨?_, fun hle ↦ Or.inr ⟨rfl, hle⟩⟩
  rintro (hlt | ⟨heq, hle⟩)
  · exact (lt_irrefl s hlt).elim
  · rwa [Subsingleton.elim heq rfl] at hle

/-- Canonical order isomorphism identifying `fiber (f s) w` with the fiber of `sigmaLexMap f` over
`toLex ⟨s, w⟩`. -/
def sigmaLexMapFiberOrderIso {S : Type*} [Preorder S] {V W : S → Type*}
    [∀ s, Preorder (V s)] [∀ s, Preorder (W s)] (f : ∀ s, V s →o W s) (s : S) (w : W s) :
    fiber (f s) w ≃o fiber (sigmaLexMap f) (toLex ⟨s, w⟩) where
  toFun v := ⟨toLex ⟨s, v.val⟩, congrArg toLex (Sigma.ext rfl (heq_of_eq v.property))⟩
  invFun x :=
    let hs : (ofLex x.val).1 = s :=
      congrArg Sigma.fst (toLex.injective ((sigmaLexMap_def f x.val).symm.trans x.property))
    ⟨hs ▸ (ofLex x.val).2, by
      rcases x with ⟨p, hx⟩
      induction p using Lex.rec with | h p =>
      obtain ⟨s', v'⟩ := p
      rw [sigmaLexMap_apply] at hx
      have hp : (⟨s', f s' v'⟩ : Σ s'', W s'') = ⟨s, w⟩ := toLex.injective hx
      have hs' : s' = s := congrArg Sigma.fst hp
      subst hs'
      exact eq_of_heq (Sigma.ext_iff.mp hp).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv := by
    rintro ⟨p, hx⟩
    induction p using Lex.rec with | h p =>
    obtain ⟨s', v'⟩ := p
    have hs : s' = s :=
      congrArg Sigma.fst (toLex.injective ((sigmaLexMap_apply f s' v').symm.trans hx))
    subst hs
    rfl
  map_rel_iff' := by exact toLex_sigma_same_le_iff

/-- Evaluating `sigmaLexMapFiberOrderIso f s w` at `v` embeds `v` into the `s`-th fiber. -/
@[simp, grind =]
lemma sigmaLexMapFiberOrderIso_apply {S : Type*} [Preorder S] {V W : S → Type*}
    [∀ s, Preorder (V s)] [∀ s, Preorder (W s)] (f : ∀ s, V s →o W s) (s : S) (w : W s)
    (v : fiber (f s) w) :
    sigmaLexMapFiberOrderIso f s w v =
      ⟨toLex ⟨s, v.val⟩, congrArg toLex (Sigma.ext rfl (heq_of_eq v.property))⟩ :=
  rfl

/-- Evaluating `(sigmaLexMapFiberOrderIso f s w).symm` on `⟨toLex ⟨s, v⟩, h⟩` extracts `v` in
`fiber (f s) w`. -/
@[simp, grind =]
lemma sigmaLexMapFiberOrderIso_symm_apply {S : Type*} [Preorder S] {V W : S → Type*}
    [∀ s, Preorder (V s)] [∀ s, Preorder (W s)] (f : ∀ s, V s →o W s) (s : S) (w : W s) (v : V s)
    (h : sigmaLexMap f (toLex ⟨s, v⟩) = toLex ⟨s, w⟩) :
    (sigmaLexMapFiberOrderIso f s w).symm ⟨toLex ⟨s, v⟩, h⟩ =
      ⟨v, eq_of_heq (Sigma.ext_iff.mp
        (toLex.injective ((sigmaLexMap_apply f s v).symm.trans h))).2⟩ :=
  Subtype.ext rfl

/-- Canonical order isomorphism identifying the `s`-th summand `V s` with the fiber of
`sigmaLexFst V` over `s : S`. -/
def sigmaLexFstFiberOrderIso {S : Type*} [Preorder S] (V : S → Type*)
    [∀ s, Preorder (V s)] (s : S) :
    V s ≃o fiber (sigmaLexFst V) s where
  toFun v := ⟨toLex ⟨s, v⟩, rfl⟩
  invFun x := ((sigmaLexFst_def V x.val).symm.trans x.property) ▸ (ofLex x.val).2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨p, rfl⟩
    induction p using Lex.rec with | h p =>
    obtain ⟨s', v'⟩ := p
    rfl
  map_rel_iff' := by exact toLex_sigma_same_le_iff

/-- Evaluating `sigmaLexFstFiberOrderIso V s` at `v` yields `⟨toLex ⟨s, v⟩, rfl⟩`. -/
@[simp, grind =]
lemma sigmaLexFstFiberOrderIso_apply {S : Type*} [Preorder S] (V : S → Type*)
    [∀ s, Preorder (V s)] (s : S) (v : V s) :
    sigmaLexFstFiberOrderIso V s v = ⟨toLex ⟨s, v⟩, rfl⟩ :=
  rfl

/-- Evaluating `(sigmaLexFstFiberOrderIso V s).symm` at `x` transports `(ofLex x.1).2` along the
fiber equality. -/
@[simp, grind =]
lemma sigmaLexFstFiberOrderIso_symm_apply {S : Type*} [Preorder S] (V : S → Type*)
    [∀ s, Preorder (V s)] (s : S) (x : fiber (sigmaLexFst V) s) :
    (sigmaLexFstFiberOrderIso V s).symm x =
      ((sigmaLexFst_def V x.val).symm.trans x.property) ▸ (ofLex x.val).2 :=
  rfl

end FiberDecompositions

section FiniteFiberRigidity

/-- Finite fiber-cardinality rigidity: two bundled monotone maps `φ, ψ : S →o T` from a finite
linear order `S` into a partial order `T` are equal if and only if their fibers over every `t : T`
have equal `Nat.card`. -/
theorem eq_iff_forall_natCard_fiber_eq {S T : Type*} [LinearOrder S] [Finite S] [PartialOrder T]
    {φ ψ : S →o T} :
    φ = ψ ↔ ∀ t : T, Nat.card (φ.fiber t) = Nat.card (ψ.fiber t) := by
  refine ⟨fun h t ↦ h ▸ rfl, fun hcard ↦ ?_⟩
  let e : ∀ t : T, φ.fiber t ≃o ψ.fiber (OrderIso.refl T t) :=
    fun t ↦ Classical.choice (OrderIso.nonempty_iff_natCard_eq.mpr (hcard t))
  let E : (Σₗ t : T, φ.fiber t) ≃o (Σₗ t : T, ψ.fiber t) :=
    OrderIso.sigmaLexCongr (OrderIso.refl T) e
  let α : S ≃o S := ((fiberSigmaOrderIso φ).trans E).trans (fiberSigmaOrderIso ψ).symm
  have hα : α = OrderIso.refl S := Subsingleton.elim α (OrderIso.refl S)
  ext s
  have hs : (fiberSigmaOrderIso ψ).symm (E (fiberSigmaOrderIso φ s)) = s :=
    DFunLike.congr_fun hα s
  have hE : OrderIso.sigmaLexCongr (OrderIso.refl T) e (fiberSigmaOrderIso φ s) =
      fiberSigmaOrderIso ψ s :=
    (fiberSigmaOrderIso ψ).symm_apply_eq.mp hs
  have hproj := congrArg (sigmaLexFst ψ.fiber) hE
  rwa [fiberSigmaOrderIso_apply, OrderIso.sigmaLexCongr_apply, sigmaLexFst_apply,
    OrderIso.refl_apply, sigmaLexFst_comp_fiberSigmaOrderIso] at hproj

end FiniteFiberRigidity

end OrderHom

section Witnesses

namespace OrderHom

/-- Sharpness witness for `[PartialOrder T]` in `OrderHom.ordConnected_setOf_apply_eq`: there
exists a nontrivial `Preorder` `T`, a monotone map `φ : Fin 3 →o T`, and `t : T` whose fiber
`{s : Fin 3 | φ s = t}` is not order-connected (`0 ↦ false, 1 ↦ true, 2 ↦ false`). -/
theorem exists_preorder_orderHom_not_ordConnected_fiber :
    ∃ (T : Type) (inst : Preorder T),
      Nontrivial T ∧ ∃ (φ : @OrderHom (Fin 3) T _ inst) (t : T),
        ¬ Set.OrdConnected {s : Fin 3 | φ s = t} := by
  let inst : Preorder Bool := Preorder.lift fun _ : Bool ↦ ()
  let φ : @OrderHom (Fin 3) Bool _ inst :=
    { toFun := fun i ↦ i == 1
      monotone' := fun _ _ _ ↦ show (() : Unit) ≤ () from le_rfl }
  refine ⟨Bool, inst, inferInstance, φ, false, fun hconn ↦ ?_⟩
  have h0 : (0 : Fin 3) ∈ {s : Fin 3 | φ s = false} := rfl
  have h2 : (2 : Fin 3) ∈ {s : Fin 3 | φ s = false} := rfl
  have h1 : (1 : Fin 3) ∈ Set.Icc (0 : Fin 3) 2 := ⟨by decide, by decide⟩
  have hmem : φ 1 = false := hconn.out h0 h2 h1
  exact Bool.false_ne_true hmem.symm

/-- Sharpness witness for `[LinearOrder S]` in `OrderHom.fiberSigmaOrderIso`: for the first
projection `OrderHom.fst : Bool × Bool →o Bool` on the product partial order `Bool × Bool`, there
is no order isomorphism `(Bool × Bool) ≃o (Σₗ b : Bool, OrderHom.fst.fiber b)`. -/
theorem isEmpty_boolProd_fiberSigmaOrderIso :
    IsEmpty ((Bool × Bool) ≃o (Σₗ b : Bool, (OrderHom.fst : Bool × Bool →o Bool).fiber b)) := by
  refine ⟨fun e ↦ ?_⟩
  have hxy : ¬ ((false, true) : Bool × Bool) ≤ (true, false) := by decide
  have hyx : ¬ ((true, false) : Bool × Bool) ≤ (false, true) := by decide
  obtain ⟨⟨b₁, ⟨⟨u₁, v₁⟩, hu₁⟩⟩, hp₁⟩ := toLex.surjective (e (false, true))
  obtain ⟨⟨b₂, ⟨⟨u₂, v₂⟩, hu₂⟩⟩, hp₂⟩ := toLex.surjective (e (true, false))
  change u₁ = b₁ at hu₁
  change u₂ = b₂ at hu₂
  subst u₁
  subst u₂
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · have hle : e (false, true) ≤ e (true, false) := by
      rw [← hp₁, ← hp₂, Sigma.Lex.le_def]
      exact Or.inl hlt
    exact hxy (e.le_iff_le.mp hle)
  · rcases le_total v₁ v₂ with hv | hv
    · have hle : e (false, true) ≤ e (true, false) := by
        rw [← hp₁, ← hp₂, Sigma.Lex.le_def]
        exact Or.inr ⟨rfl, ⟨le_rfl, hv⟩⟩
      exact hxy (e.le_iff_le.mp hle)
    · have hle : e (true, false) ≤ e (false, true) := by
        rw [← hp₂, ← hp₁, Sigma.Lex.le_def]
        exact Or.inr ⟨rfl, ⟨le_rfl, hv⟩⟩
      exact hyx (e.le_iff_le.mp hle)
  · have hle : e (true, false) ≤ e (false, true) := by
      rw [← hp₂, ← hp₁, Sigma.Lex.le_def]
      exact Or.inl hgt
    exact hyx (e.le_iff_le.mp hle)

/-- Sharpness witness for `[PartialOrder T]` in `OrderHom.fiberSigmaOrderIso`: there exists a
nontrivial `Preorder` `T` and a monotone bijection `φ : Fin 2 →o T` such that `Fin 2` admits no
order isomorphism to the lexicographic fiber sum over `T`. -/
theorem exists_preorder_isEmpty_finTwo_fiberSigmaOrderIso :
    ∃ (T : Type) (inst : Preorder T),
      Nontrivial T ∧ ∃ φ : @OrderHom (Fin 2) T _ inst,
        IsEmpty (@OrderIso (Fin 2) (Lex (Σ t : T, {s : Fin 2 // φ s = t})) _
          (@Sigma.Lex.LE T (fun t ↦ {s : Fin 2 // φ s = t}) inst.toLT _)) := by
  let inst : Preorder Bool := Preorder.lift fun _ : Bool ↦ ()
  let φ : @OrderHom (Fin 2) Bool _ inst :=
    { toFun := fun i ↦ i == 1
      monotone' := fun _ _ _ ↦ show (() : Unit) ≤ () from le_rfl }
  refine ⟨Bool, inst, inferInstance, φ, ⟨fun e ↦ ?_⟩⟩
  have hle : (@Sigma.Lex.LE Bool (fun t ↦ {s : Fin 2 // φ s = t}) inst.toLT _).le (e 0) (e 1) :=
    e.map_rel_iff'.mpr (by decide)
  have hne : e 0 ≠ e 1 := e.toEquiv.injective.ne (by decide)
  obtain ⟨⟨t₀, ⟨s₀, hs₀⟩⟩, he0⟩ := toLex.surjective (e 0)
  obtain ⟨⟨t₁, ⟨s₁, hs₁⟩⟩, he1⟩ := toLex.surjective (e 1)
  rw [← he0, ← he1] at hle
  cases hle with
  | left _ _ hlt => exact PUnit.not_lt () () hlt
  | right _ _ =>
    have hs01 : s₀ = s₁ :=
      (by decide : ∀ i j : Fin 2, (i == 1) = (j == 1) → i = j)
        s₀ s₁ (hs₀.trans hs₁.symm)
    subst hs01
    exact hne (he0.symm.trans he1)

/-- Monotone threshold map `ℤ →o Bool` sending `n ↦ decide (1 ≤ n)` (`n ≤ 0 ↦ false`,
`1 ≤ n ↦ true`). -/
def intStepZero : ℤ →o Bool where
  toFun n := decide (1 ≤ n)
  monotone' _ _ hmn := by
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    omega

/-- Definitional expansion of `OrderHom.intStepZero`. -/
lemma intStepZero_def :
    intStepZero =
      ⟨fun n : ℤ ↦ decide (1 ≤ n), fun _ _ hmn ↦ by
        simp only [Bool.le_iff_imp, decide_eq_true_eq]; omega⟩ :=
  rfl

/-- Evaluating `OrderHom.intStepZero` at `n : ℤ` yields `decide (1 ≤ n)`. -/
@[simp, grind =]
lemma intStepZero_apply (n : ℤ) : intStepZero n = decide (1 ≤ n) :=
  rfl

/-- Shifted monotone threshold map `ℤ →o Bool` sending `n ↦ decide (2 ≤ n)` (`n ≤ 1 ↦ false`,
`2 ≤ n ↦ true`). -/
def intStepOne : ℤ →o Bool where
  toFun n := decide (2 ≤ n)
  monotone' _ _ hmn := by
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    omega

/-- Definitional expansion of `OrderHom.intStepOne`. -/
lemma intStepOne_def :
    intStepOne =
      ⟨fun n : ℤ ↦ decide (2 ≤ n), fun _ _ hmn ↦ by
        simp only [Bool.le_iff_imp, decide_eq_true_eq]; omega⟩ :=
  rfl

/-- Evaluating `OrderHom.intStepOne` at `n : ℤ` yields `decide (2 ≤ n)`. -/
@[simp, grind =]
lemma intStepOne_apply (n : ℤ) : intStepOne n = decide (2 ≤ n) :=
  rfl

/-- The threshold maps `intStepZero` and `intStepOne` are distinct (`1 ↦ true` vs `1 ↦ false`). -/
theorem intStepZero_ne_intStepOne : intStepZero ≠ intStepOne := by
  intro h
  have h1 : intStepZero 1 = intStepOne 1 := DFunLike.congr_fun h 1
  simp at h1

/-- Explicit shift order isomorphism `n ↦ n + 1` between the `b`-fibers of `intStepZero` and
`intStepOne` over each `b : Bool`. -/
def intStepFiberOrderIso (b : Bool) : intStepZero.fiber b ≃o intStepOne.fiber b where
  toFun x := ⟨x.val + 1, by
    have hx : decide (1 ≤ x.val) = b := x.property
    have hiff : (2 ≤ x.val + 1) ↔ (1 ≤ x.val) := by omega
    simpa only [intStepOne_apply, hiff] using hx⟩
  invFun y := ⟨y.val - 1, by
    have hy : decide (2 ≤ y.val) = b := y.property
    have hiff : (1 ≤ y.val - 1) ↔ (2 ≤ y.val) := by omega
    simpa only [intStepZero_apply, hiff] using hy⟩
  left_inv x := Subtype.ext (add_sub_cancel_right x.val 1)
  right_inv y := Subtype.ext (sub_add_cancel y.val 1)
  map_rel_iff' := by intro _ _; exact Int.add_le_add_iff_right 1

/-- Evaluating `OrderHom.intStepFiberOrderIso b` adds `1` to the underlying integer. -/
@[simp, grind =]
lemma intStepFiberOrderIso_apply (b : Bool) (x : intStepZero.fiber b) :
    (intStepFiberOrderIso b x).val = x.val + 1 :=
  rfl

/-- Evaluating `(OrderHom.intStepFiberOrderIso b).symm` subtracts `1` from the underlying
integer. -/
@[simp, grind =]
lemma intStepFiberOrderIso_symm_apply (b : Bool) (y : intStepOne.fiber b) :
    ((intStepFiberOrderIso b).symm y).val = y.val - 1 :=
  rfl

/-- Over every `b : Bool`, the fibers `intStepZero.fiber b` and `intStepOne.fiber b` are
order-isomorphic. -/
theorem nonempty_intStepFiberOrderIso (b : Bool) :
    Nonempty (intStepZero.fiber b ≃o intStepOne.fiber b) :=
  ⟨intStepFiberOrderIso b⟩

/-- Infinite non-rigidity witness: on the infinite linear order `ℤ`, there exist distinct monotone
maps `φ, ψ : ℤ →o Bool` whose fibers over every `b : Bool` are order-isomorphic (hence equipotent),
showing that `[Finite S]` cannot be dropped in `OrderHom.eq_iff_forall_natCard_fiber_eq`. -/
theorem exists_ne_orderHom_int_bool_forall_fiber_orderIso :
    ∃ φ ψ : ℤ →o Bool, φ ≠ ψ ∧ ∀ b : Bool, Nonempty (φ.fiber b ≃o ψ.fiber b) :=
  ⟨intStepZero, intStepOne, intStepZero_ne_intStepOne, nonempty_intStepFiberOrderIso⟩

/-- Explicit monotone quotient map `Fin 4 →o Fin 2` sending `i ↦ i / 2` with two-element fibers
`{0, 1}` and `{2, 3}`. -/
def finFourDivTwo : Fin 4 →o Fin 2 where
  toFun i := ⟨i.val / 2, by omega⟩
  monotone' _ _ hij := Nat.div_le_div_right hij

/-- Definitional expansion of `OrderHom.finFourDivTwo`. -/
lemma finFourDivTwo_def :
    finFourDivTwo =
      ⟨fun i : Fin 4 ↦ ⟨i.val / 2, by omega⟩, fun _ _ hij ↦ Nat.div_le_div_right hij⟩ :=
  rfl

/-- Evaluating `OrderHom.finFourDivTwo` at `i : Fin 4` yields `⟨i.val / 2, _⟩`. -/
@[simp, grind =]
lemma finFourDivTwo_apply (i : Fin 4) : finFourDivTwo i = ⟨i.val / 2, by omega⟩ :=
  rfl

/-- Positive non-vacuity witness on `Fin 4 →o Fin 2`: `OrderHom.fiberSigmaOrderIso` maps distinct
strictly ordered elements `0 < 1` in the same fiber to lexicographic pairs with equal first
coordinate while preserving strict inequality. -/
theorem exists_finFour_lt_fiberSigmaOrderIso_fst_eq :
    ∃ (φ : Fin 4 →o Fin 2) (a b : Fin 4),
      a < b ∧
        (ofLex (fiberSigmaOrderIso φ a)).1 = (ofLex (fiberSigmaOrderIso φ b)).1 ∧
        fiberSigmaOrderIso φ a < fiberSigmaOrderIso φ b :=
  ⟨finFourDivTwo, 0, 1, by decide, by decide,
    (fiberSigmaOrderIso finFourDivTwo).lt_iff_lt.mpr (by decide)⟩

end OrderHom

end Witnesses
