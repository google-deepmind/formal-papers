module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sigma
public import Mathlib.Order.Sum.Order

/-!
# Disjoint and Indexed Lexicographic Dependent Sums

This module develops the order-isomorphism, order-embedding, and monotone-map theory of disjoint
dependent sums `Σ a, β a` and indexed lexicographic (ordinal) dependent sums `Σₗ a, β a`:

1. **Order isomorphisms (`OrderIso`)**: fiber-family transport (`OrderIso.castFiber`),
   base-and-fiber congruences and inverse formulas for disjoint sums (`OrderIso.sigmaCongr`,
   `OrderIso.sigmaCongrRight`, `OrderIso.sigmaCongr_symm`) and indexed lexicographic sums
   (`OrderIso.sigmaLexCongr`, `OrderIso.sigmaLexCongr_symm`), associativity of nested lexicographic
   dependent sums (`OrderIso.sigmaLexAssoc`), bridges to binary lexicographic products and binary
   linear sums (`OrderIso.sigmaLexProdLex`, `OrderIso.boolSigmaLexSumLex`), and unit-index /
   unit-fiber collapses (`OrderIso.uniqueSigmaLex`, `OrderIso.sigmaLexUnique`).
2. **Order embeddings (`OrderEmbedding`)**: fiber inclusion `OrderEmbedding.sigmaLexMk` and
   base-and-fiber functoriality `OrderEmbedding.sigmaLexMap`.
3. **Order homomorphisms (`OrderHom`)**: fiberwise functoriality `OrderHom.sigmaLexMap`, first
   projection `OrderHom.sigmaLexFst`, universal descender `OrderHom.sigmaLexDesc`, uniqueness
   characterization `OrderHom.eq_sigmaLexDesc_iff`, and bundled universal order isomorphism
   `OrderHom.sigmaLexDescOrderIso`.
4. **Sharpness and non-vacuity witnesses**: an indiscrete-preorder counterexample showing that
   `[PartialOrder α]` in `OrderIso.sigmaLexUnique` cannot be weakened to `[Preorder α]`
   (`OrderIso.exists_preorder_nontrivial_isEmpty_sigmaLex_punit`), and an explicit nontrivial
   witness for `OrderHom.sigmaLexDesc` over `Fin 2` into `ℤ`
   (`OrderHom.finTwoBoolSigmaLexDesc_witness`).

## Main declarations

- `OrderIso.castFiber`: transport of a fiber `β a₁` along an index equality `a₁ = a₂`.
- `OrderIso.sigmaCongr`, `OrderIso.sigmaCongr_symm`, `OrderIso.sigmaCongrRight`: congruences and
  morphism-level inverse identity for disjoint dependent sums.
- `OrderIso.sigmaLexCongr`, `OrderIso.sigmaLexCongr_symm`: base-and-fiber congruence and
  morphism-level inverse identity for indexed lexicographic sums `Σₗ a, β a`.
- `OrderIso.sigmaLexAssoc`: associativity of nested indexed lexicographic sums.
- `OrderIso.sigmaLexProdLex`: constant-fiber bridge `(Σₗ _ : α, β) ≃o α ×ₗ β`.
- `OrderIso.boolSigmaLexSumLex`: two-element index bridge `(Σₗ b : Bool, β b) ≃o β false ⊕ₗ β true`.
- `OrderIso.uniqueSigmaLex`, `OrderIso.sigmaLexUnique`: unit-index and unit-fiber collapses.
- `OrderEmbedding.sigmaLexMk`, `OrderEmbedding.sigmaLexMap`: fiber embedding and functorial map of
  order embeddings on `Σₗ`.
- `OrderHom.sigmaLexMap`, `OrderHom.sigmaLexFst`, `OrderHom.sigmaLexDesc`,
  `OrderHom.eq_sigmaLexDesc_iff`, `OrderHom.sigmaLexDescOrderIso`: fiberwise functoriality, first
  projection, universal monotone descender, uniqueness characterization, and bundled universal
  order isomorphism out of `Σₗ`.
- `OrderIso.exists_preorder_nontrivial_isEmpty_sigmaLex_punit`,
  `OrderHom.finTwoBoolSigmaLexDesc`, `OrderHom.finTwoBoolSigmaLexDesc_witness`: sharpness and
  non-vacuity witnesses on nontrivial carriers.

## References

* Jennifer Brown, Ricardo Suárez, *Algebraic structures arising from the finite condensation on
  linear orders*, arXiv:2505.01936 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

section SigmaLexHelpers

private lemma sigmaLex_mk_le_mk_iff {α : Type*} {β : α → Type*} [Preorder α] [∀ a, LE (β a)]
    {a : α} {b₁ b₂ : β a} :
    (toLex ⟨a, b₁⟩ : Σₗ a', β a') ≤ toLex ⟨a, b₂⟩ ↔ b₁ ≤ b₂ := by
  rw [Sigma.Lex.le_def]
  refine ⟨?_, fun h ↦ Or.inr ⟨rfl, h⟩⟩
  rintro (hlt | ⟨heq, hle⟩)
  · exact (lt_irrefl a hlt).elim
  · have hrfl : heq = rfl := rfl
    rwa [hrfl] at hle

private lemma sigmaLex_mk_le_mk_iff_of_ne {α : Type*} {β : α → Type*} [LT α] [∀ a, LE (β a)]
    {a₁ a₂ : α} (ha : a₁ ≠ a₂) {b₁ : β a₁} {b₂ : β a₂} :
    (toLex ⟨a₁, b₁⟩ : Σₗ a', β a') ≤ toLex ⟨a₂, b₂⟩ ↔ a₁ < a₂ := by
  rw [Sigma.Lex.le_def]
  exact ⟨fun h ↦ h.resolve_right fun ⟨heq, _⟩ ↦ ha heq, Or.inl⟩

private lemma sigmaLex_mk_lt_mk_iff {α : Type*} {β : α → Type*} [Preorder α] [∀ a, LT (β a)]
    {a : α} {b₁ b₂ : β a} :
    (toLex ⟨a, b₁⟩ : Σₗ a', β a') < toLex ⟨a, b₂⟩ ↔ b₁ < b₂ := by
  rw [Sigma.Lex.lt_def]
  refine ⟨?_, fun h ↦ Or.inr ⟨rfl, h⟩⟩
  rintro (hlt | ⟨heq, hlt⟩)
  · exact (lt_irrefl a hlt).elim
  · have hrfl : heq = rfl := rfl
    rwa [hrfl] at hlt

private lemma sigmaLex_mk_lt_mk_iff_of_ne {α : Type*} {β : α → Type*} [LT α] [∀ a, LT (β a)]
    {a₁ a₂ : α} (ha : a₁ ≠ a₂) {b₁ : β a₁} {b₂ : β a₂} :
    (toLex ⟨a₁, b₁⟩ : Σₗ a', β a') < toLex ⟨a₂, b₂⟩ ↔ a₁ < a₂ := by
  rw [Sigma.Lex.lt_def]
  exact ⟨fun h ↦ h.resolve_right fun ⟨heq, _⟩ ↦ ha heq, Or.inl⟩

end SigmaLexHelpers

namespace OrderIso

section CastFiber

/-- Order isomorphism transporting a relational fiber `β a₁` to `β a₂` along an index equality
`h : a₁ = a₂`. -/
def castFiber {α : Type*} (β : α → Type*) [∀ a, LE (β a)] {a₁ a₂ : α} (h : a₁ = a₂) :
    β a₁ ≃o β a₂ :=
  h ▸ OrderIso.refl (β a₁)

/-- Definitional formula for `OrderIso.castFiber`. -/
theorem castFiber_def {α : Type*} (β : α → Type*) [∀ a, LE (β a)] {a₁ a₂ : α} (h : a₁ = a₂) :
    castFiber β h = (h ▸ OrderIso.refl (β a₁)) :=
  rfl

/-- Transporting a fiber along `rfl` is the identity order isomorphism. -/
@[simp, grind =]
theorem castFiber_refl {α : Type*} (β : α → Type*) [∀ a, LE (β a)] (a : α) :
    castFiber β (rfl : a = a) = OrderIso.refl (β a) :=
  rfl

/-- Applying `OrderIso.castFiber β rfl` returns its argument unchanged. -/
@[simp, grind =]
theorem castFiber_rfl_apply {α : Type*} (β : α → Type*) [∀ a, LE (β a)] (a : α) (b : β a) :
    castFiber β (rfl : a = a) b = b :=
  rfl

/-- Inverse of `OrderIso.castFiber` transports along the symmetric index equality `h.symm`. -/
@[simp, grind =]
theorem castFiber_symm {α : Type*} (β : α → Type*) [∀ a, LE (β a)] {a₁ a₂ : α} (h : a₁ = a₂) :
    (castFiber β h).symm = castFiber β h.symm := by
  subst h
  rfl

/-- Composition of `OrderIso.castFiber` along composable index equalities. -/
theorem castFiber_trans {α : Type*} (β : α → Type*) [∀ a, LE (β a)] {a₁ a₂ a₃ : α}
    (h₁ : a₁ = a₂) (h₂ : a₂ = a₃) :
    (castFiber β h₁).trans (castFiber β h₂) = castFiber β (h₁.trans h₂) := by
  subst h₁
  subst h₂
  rfl

/-- Transporting a fiber element forward along `h₁` and back along `h₂` recovers the element. -/
@[simp, grind =]
theorem castFiber_castFiber_apply {α : Type*} (β : α → Type*) [∀ a, LE (β a)] {a₁ a₂ : α}
    (h₁ : a₁ = a₂) (h₂ : a₂ = a₁) (b : β a₁) :
    castFiber β h₂ (castFiber β h₁ b) = b := by
  subst h₁
  rfl

end CastFiber

section SigmaCongr

variable {α α₁ α₂ α₃ : Type*}
  {β β₁' β₂' β₃' : α → Type*}
  {β₁ : α₁ → Type*} {β₂ : α₂ → Type*} {β₃ : α₃ → Type*}

/-- Base equivalence `eα : α₁ ≃ α₂` and fiberwise order isomorphisms `eβ a : β₁ a ≃o β₂ (eα a)`
induce an order isomorphism `(Σ a, β₁ a) ≃o (Σ a, β₂ a)` on disjoint dependent sums without any
order assumption on the index types. -/
def sigmaCongr [∀ a, LE (β₁ a)] [∀ a, LE (β₂ a)]
    (eα : α₁ ≃ α₂) (eβ : ∀ a, β₁ a ≃o β₂ (eα a)) :
    (Σ a, β₁ a) ≃o (Σ a, β₂ a) where
  toEquiv := Equiv.sigmaCongr eα fun a ↦ (eβ a).toEquiv
  map_rel_iff' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Equiv.sigmaCongr, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
      Equiv.sigmaCongrLeft_apply, OrderIso.coe_toEquiv]
    by_cases ha : a₁ = a₂
    · subst ha
      simp
    · refine iff_of_false ?_ ?_
      · exact fun h ↦ ha (eα.injective (Sigma.le_def.mp h).1)
      · exact fun h ↦ ha (Sigma.le_def.mp h).1

/-- Underlying equivalence of `OrderIso.sigmaCongr`. -/
theorem sigmaCongr_toEquiv [∀ a, LE (β₁ a)] [∀ a, LE (β₂ a)]
    (eα : α₁ ≃ α₂) (eβ : ∀ a, β₁ a ≃o β₂ (eα a)) :
    (sigmaCongr eα eβ).toEquiv = Equiv.sigmaCongr eα fun a ↦ (eβ a).toEquiv :=
  rfl

/-- Evaluating `OrderIso.sigmaCongr eα eβ` at `⟨a, b⟩` yields `⟨eα a, eβ a b⟩`. -/
@[simp, grind =]
theorem sigmaCongr_apply [∀ a, LE (β₁ a)] [∀ a, LE (β₂ a)]
    (eα : α₁ ≃ α₂) (eβ : ∀ a, β₁ a ≃o β₂ (eα a)) (a : α₁) (b : β₁ a) :
    sigmaCongr eα eβ ⟨a, b⟩ = ⟨eα a, eβ a b⟩ :=
  rfl

/-- Evaluating `(OrderIso.sigmaCongr eα eβ).symm` at `⟨eα a, b⟩` yields `⟨a, (eβ a).symm b⟩`. -/
@[simp, grind =]
theorem sigmaCongr_symm_apply [∀ a, LE (β₁ a)] [∀ a, LE (β₂ a)]
    (eα : α₁ ≃ α₂) (eβ : ∀ a, β₁ a ≃o β₂ (eα a)) (a : α₁) (b : β₂ (eα a)) :
    (sigmaCongr eα eβ).symm ⟨eα a, b⟩ = ⟨a, (eβ a).symm b⟩ := by
  rw [OrderIso.symm_apply_eq, sigmaCongr_apply, OrderIso.apply_symm_apply]

/-- Pointwise evaluation of `(OrderIso.sigmaCongr eα eβ).symm` at an arbitrary dependent pair
`⟨a', b'⟩`, transporting `b'` across `eα (eα.symm a') = a'` via `OrderIso.castFiber`. -/
theorem sigmaCongr_symm_apply' [∀ a, LE (β₁ a)] [∀ a, LE (β₂ a)]
    (eα : α₁ ≃ α₂) (eβ : ∀ a, β₁ a ≃o β₂ (eα a)) (a' : α₂) (b' : β₂ a') :
    (sigmaCongr eα eβ).symm ⟨a', b'⟩ =
      ⟨eα.symm a',
        (eβ (eα.symm a')).symm (castFiber β₂ (eα.apply_symm_apply a').symm b')⟩ := by
  obtain ⟨a, rfl⟩ := eα.surjective a'
  have ha : eα.symm (eα a) = a := eα.symm_apply_apply a
  have hpair : ∀ {x : α₁} (h₁ : a = x) (h₂ : eα x = eα a) (b : β₂ (eα a)),
      (⟨a, (eβ a).symm b⟩ : Σ a, β₁ a) =
        ⟨x, (eβ x).symm (castFiber β₂ h₂.symm b)⟩ := by
    rintro _ rfl h₂ b
    have hrfl : h₂.symm = rfl := rfl
    rw [hrfl, castFiber_rfl_apply]
  rw [sigmaCongr_symm_apply]
  exact hpair ha.symm (eα.apply_symm_apply (eα a)) b'

/-- Morphism-level inverse formula for `OrderIso.sigmaCongr`. -/
theorem sigmaCongr_symm [∀ a, LE (β₁ a)] [∀ a, LE (β₂ a)]
    (eα : α₁ ≃ α₂) (eβ : ∀ a, β₁ a ≃o β₂ (eα a)) :
    (sigmaCongr eα eβ).symm =
      sigmaCongr eα.symm
        (fun a' ↦ (castFiber β₂ (eα.apply_symm_apply a').symm).trans (eβ (eα.symm a')).symm) :=
  DFunLike.ext _ _ fun ⟨a', b'⟩ ↦ sigmaCongr_symm_apply' eα eβ a' b'

/-- Reflexivity of `OrderIso.sigmaCongr`: identity base and fiber isomorphisms induce the identity
order isomorphism on `Σ a, β a`. -/
@[simp]
theorem sigmaCongr_refl [∀ a, LE (β a)] :
    sigmaCongr (Equiv.refl α) (fun a ↦ OrderIso.refl (β a)) = OrderIso.refl (Σ a, β a) :=
  DFunLike.ext _ _ fun ⟨_, _⟩ ↦ rfl

/-- Transitivity of `OrderIso.sigmaCongr` across composable base equivalences and fiberwise order
isomorphisms. -/
theorem sigmaCongr_trans [∀ a, LE (β₁ a)] [∀ a, LE (β₂ a)] [∀ a, LE (β₃ a)]
    (eα₁ : α₁ ≃ α₂) (eβ₁ : ∀ a, β₁ a ≃o β₂ (eα₁ a))
    (eα₂ : α₂ ≃ α₃) (eβ₂ : ∀ a, β₂ a ≃o β₃ (eα₂ a)) :
    (sigmaCongr eα₁ eβ₁).trans (sigmaCongr eα₂ eβ₂) =
      sigmaCongr (eα₁.trans eα₂) (fun a ↦ (eβ₁ a).trans (eβ₂ (eα₁ a))) :=
  DFunLike.ext _ _ fun ⟨_, _⟩ ↦ rfl

/-- Fiberwise order isomorphism `(Σ a, β₁' a) ≃o (Σ a, β₂' a)` on disjoint dependent sums over a
fixed index type `α`. -/
def sigmaCongrRight [∀ a, LE (β₁' a)] [∀ a, LE (β₂' a)]
    (eβ : ∀ a, β₁' a ≃o β₂' a) :
    (Σ a, β₁' a) ≃o (Σ a, β₂' a) :=
  sigmaCongr (Equiv.refl α) eβ

/-- Definitional formula for `OrderIso.sigmaCongrRight` as `OrderIso.sigmaCongr` over
`Equiv.refl`. -/
theorem sigmaCongrRight_def [∀ a, LE (β₁' a)] [∀ a, LE (β₂' a)]
    (eβ : ∀ a, β₁' a ≃o β₂' a) :
    sigmaCongrRight eβ = sigmaCongr (Equiv.refl α) eβ :=
  rfl

/-- Evaluating `OrderIso.sigmaCongrRight eβ` at `⟨a, b⟩` yields `⟨a, eβ a b⟩`. -/
@[simp, grind =]
theorem sigmaCongrRight_apply [∀ a, LE (β₁' a)] [∀ a, LE (β₂' a)]
    (eβ : ∀ a, β₁' a ≃o β₂' a) (a : α) (b : β₁' a) :
    sigmaCongrRight eβ ⟨a, b⟩ = ⟨a, eβ a b⟩ :=
  rfl

/-- Inverting `OrderIso.sigmaCongrRight eβ` inverts each fiberwise order isomorphism `eβ a`. -/
@[simp, grind =]
theorem sigmaCongrRight_symm [∀ a, LE (β₁' a)] [∀ a, LE (β₂' a)]
    (eβ : ∀ a, β₁' a ≃o β₂' a) :
    (sigmaCongrRight eβ).symm = sigmaCongrRight fun a ↦ (eβ a).symm :=
  DFunLike.ext _ _ fun ⟨a, b⟩ ↦ sigmaCongr_symm_apply (Equiv.refl α) eβ a b

/-- Reflexivity of `OrderIso.sigmaCongrRight`: identity fiber isomorphisms induce the identity
order isomorphism on `Σ a, β a`. -/
@[simp]
theorem sigmaCongrRight_refl [∀ a, LE (β a)] :
    sigmaCongrRight (fun a ↦ OrderIso.refl (β a)) = OrderIso.refl (Σ a, β a) :=
  sigmaCongr_refl

/-- Transitivity of `OrderIso.sigmaCongrRight` under fiberwise composition. -/
theorem sigmaCongrRight_trans [∀ a, LE (β₁' a)] [∀ a, LE (β₂' a)] [∀ a, LE (β₃' a)]
    (e₁ : ∀ a, β₁' a ≃o β₂' a) (e₂ : ∀ a, β₂' a ≃o β₃' a) :
    (sigmaCongrRight e₁).trans (sigmaCongrRight e₂) =
      sigmaCongrRight fun a ↦ (e₁ a).trans (e₂ a) :=
  DFunLike.ext _ _ fun ⟨_, _⟩ ↦ rfl

end SigmaCongr

section SigmaLexCongr

variable {α α₁ α₂ α₃ : Type*}
  {β : α → Type*} {β₁ : α₁ → Type*} {β₂ : α₂ → Type*} {β₃ : α₃ → Type*}

/-- Base order isomorphism `eα : α₁ ≃o α₂` and fiberwise order isomorphisms
`eβ a : β₁ a ≃o β₂ (eα a)` induce an order isomorphism on indexed lexicographic dependent sums
`(Σₗ a : α₁, β₁ a) ≃o (Σₗ a : α₂, β₂ a)`. -/
def sigmaLexCongr [Preorder α₁] [Preorder α₂] [∀ a, Preorder (β₁ a)] [∀ a, Preorder (β₂ a)]
    (eα : α₁ ≃o α₂) (eβ : ∀ a, β₁ a ≃o β₂ (eα a)) :
    (Σₗ a : α₁, β₁ a) ≃o (Σₗ a : α₂, β₂ a) where
  toEquiv := ofLex.trans ((Equiv.sigmaCongr eα.toEquiv fun a ↦ (eβ a).toEquiv).trans toLex)
  map_rel_iff' := by
    intro p₁ p₂
    induction p₁ using Lex.rec with | h p₁ =>
    induction p₂ using Lex.rec with | h p₂ =>
    obtain ⟨a₁, b₁⟩ := p₁
    obtain ⟨a₂, b₂⟩ := p₂
    simp only [Equiv.trans_apply, ofLex_toLex, Equiv.sigmaCongr, Equiv.sigmaCongrRight_apply,
      Equiv.sigmaCongrLeft_apply, OrderIso.coe_toEquiv]
    by_cases ha : a₁ = a₂
    · subst ha
      rw [sigmaLex_mk_le_mk_iff, sigmaLex_mk_le_mk_iff, (eβ a₁).le_iff_le]
    · rw [sigmaLex_mk_le_mk_iff_of_ne (eα.injective.ne ha), sigmaLex_mk_le_mk_iff_of_ne ha,
        eα.lt_iff_lt]

/-- Underlying equivalence of `OrderIso.sigmaLexCongr`. -/
theorem sigmaLexCongr_toEquiv [Preorder α₁] [Preorder α₂]
    [∀ a, Preorder (β₁ a)] [∀ a, Preorder (β₂ a)]
    (eα : α₁ ≃o α₂) (eβ : ∀ a, β₁ a ≃o β₂ (eα a)) :
    (sigmaLexCongr eα eβ).toEquiv =
      ofLex.trans ((Equiv.sigmaCongr eα.toEquiv fun a ↦ (eβ a).toEquiv).trans toLex) :=
  rfl

/-- Evaluating `OrderIso.sigmaLexCongr eα eβ` at `toLex ⟨a, b⟩` yields
`toLex ⟨eα a, eβ a b⟩`. -/
@[simp, grind =]
theorem sigmaLexCongr_apply [Preorder α₁] [Preorder α₂]
    [∀ a, Preorder (β₁ a)] [∀ a, Preorder (β₂ a)]
    (eα : α₁ ≃o α₂) (eβ : ∀ a, β₁ a ≃o β₂ (eα a)) (a : α₁) (b : β₁ a) :
    sigmaLexCongr eα eβ (toLex ⟨a, b⟩) = toLex ⟨eα a, eβ a b⟩ :=
  rfl

/-- Evaluating `(OrderIso.sigmaLexCongr eα eβ).symm` at `toLex ⟨eα a, b⟩` yields
`toLex ⟨a, (eβ a).symm b⟩`. -/
@[simp, grind =]
theorem sigmaLexCongr_symm_apply [Preorder α₁] [Preorder α₂]
    [∀ a, Preorder (β₁ a)] [∀ a, Preorder (β₂ a)]
    (eα : α₁ ≃o α₂) (eβ : ∀ a, β₁ a ≃o β₂ (eα a)) (a : α₁) (b : β₂ (eα a)) :
    (sigmaLexCongr eα eβ).symm (toLex ⟨eα a, b⟩) = toLex ⟨a, (eβ a).symm b⟩ := by
  rw [OrderIso.symm_apply_eq, sigmaLexCongr_apply, OrderIso.apply_symm_apply]

/-- Pointwise evaluation of `(OrderIso.sigmaLexCongr eα eβ).symm` at an arbitrary element
`toLex ⟨a', b'⟩`, transporting `b'` across `eα (eα.symm a') = a'` via `OrderIso.castFiber`. -/
theorem sigmaLexCongr_symm_apply' [Preorder α₁] [Preorder α₂]
    [∀ a, Preorder (β₁ a)] [∀ a, Preorder (β₂ a)]
    (eα : α₁ ≃o α₂) (eβ : ∀ a, β₁ a ≃o β₂ (eα a)) (a' : α₂) (b' : β₂ a') :
    (sigmaLexCongr eα eβ).symm (toLex ⟨a', b'⟩) =
      toLex ⟨eα.symm a',
        (eβ (eα.symm a')).symm (castFiber β₂ (eα.apply_symm_apply a').symm b')⟩ := by
  obtain ⟨a, rfl⟩ := eα.surjective a'
  have ha : eα.symm (eα a) = a := eα.symm_apply_apply a
  have hpair : ∀ {x : α₁} (h₁ : a = x) (h₂ : eα x = eα a) (b : β₂ (eα a)),
      (toLex ⟨a, (eβ a).symm b⟩ : Σₗ a, β₁ a) =
        toLex ⟨x, (eβ x).symm (castFiber β₂ h₂.symm b)⟩ := by
    rintro _ rfl h₂ b
    have hrfl : h₂.symm = rfl := rfl
    rw [hrfl, castFiber_rfl_apply]
  rw [sigmaLexCongr_symm_apply]
  exact hpair ha.symm (eα.apply_symm_apply (eα a)) b'

/-- Morphism-level inverse formula for `OrderIso.sigmaLexCongr`. -/
theorem sigmaLexCongr_symm [Preorder α₁] [Preorder α₂]
    [∀ a, Preorder (β₁ a)] [∀ a, Preorder (β₂ a)]
    (eα : α₁ ≃o α₂) (eβ : ∀ a, β₁ a ≃o β₂ (eα a)) :
    (sigmaLexCongr eα eβ).symm =
      sigmaLexCongr eα.symm
        (fun a' ↦ (castFiber β₂ (eα.apply_symm_apply a').symm).trans (eβ (eα.symm a')).symm) :=
  DFunLike.ext _ _ fun p ↦ Lex.rec (fun ⟨a', b'⟩ ↦ sigmaLexCongr_symm_apply' eα eβ a' b') p

/-- Reflexivity of `OrderIso.sigmaLexCongr`: identity base and fiber order isomorphisms induce the
identity order isomorphism on `Σₗ a, β a`. -/
@[simp]
theorem sigmaLexCongr_refl [Preorder α] [∀ a, Preorder (β a)] :
    sigmaLexCongr (OrderIso.refl α) (fun a ↦ OrderIso.refl (β a)) =
      OrderIso.refl (Σₗ a, β a) :=
  DFunLike.ext _ _ fun p ↦ Lex.rec (fun ⟨_, _⟩ ↦ rfl) p

/-- Transitivity of `OrderIso.sigmaLexCongr` across composable base and fiber order isomorphisms. -/
theorem sigmaLexCongr_trans [Preorder α₁] [Preorder α₂] [Preorder α₃]
    [∀ a, Preorder (β₁ a)] [∀ a, Preorder (β₂ a)] [∀ a, Preorder (β₃ a)]
    (eα₁ : α₁ ≃o α₂) (eβ₁ : ∀ a, β₁ a ≃o β₂ (eα₁ a))
    (eα₂ : α₂ ≃o α₃) (eβ₂ : ∀ a, β₂ a ≃o β₃ (eα₂ a)) :
    (sigmaLexCongr eα₁ eβ₁).trans (sigmaLexCongr eα₂ eβ₂) =
      sigmaLexCongr (eα₁.trans eα₂) (fun a ↦ (eβ₁ a).trans (eβ₂ (eα₁ a))) :=
  DFunLike.ext _ _ fun p ↦ Lex.rec (fun ⟨_, _⟩ ↦ rfl) p

end SigmaLexCongr

section StructuralIsos

/-- Associativity order isomorphism for nested indexed lexicographic dependent sums:
`(Σₗ ab : (Σₗ a : α, β a), γ (ofLex ab).1 (ofLex ab).2) ≃o (Σₗ a : α, Σₗ b : β a, γ a b)`. -/
def sigmaLexAssoc {α : Type*} {β : α → Type*} {γ : ∀ a, β a → Type*}
    [Preorder α] [∀ a, Preorder (β a)] [∀ a b, Preorder (γ a b)] :
    (Σₗ ab : (Σₗ a : α, β a), γ (ofLex ab).1 (ofLex ab).2) ≃o
      (Σₗ a : α, Σₗ b : β a, γ a b) where
  toFun p := toLex ⟨(ofLex (ofLex p).1).1, toLex ⟨(ofLex (ofLex p).1).2, (ofLex p).2⟩⟩
  invFun q := toLex ⟨toLex ⟨(ofLex q).1, (ofLex (ofLex q).2).1⟩, (ofLex (ofLex q).2).2⟩
  left_inv p := by
    induction p using Lex.rec with | h p =>
    obtain ⟨ab, c⟩ := p
    revert c
    induction ab using Lex.rec with | h ab =>
    obtain ⟨a, b⟩ := ab
    intro c
    rfl
  right_inv q := by
    induction q using Lex.rec with | h q =>
    obtain ⟨a, bc⟩ := q
    induction bc using Lex.rec with | h bc =>
    obtain ⟨b, c⟩ := bc
    rfl
  map_rel_iff' := by
    intro p₁ p₂
    induction p₁ using Lex.rec with | h p₁ =>
    induction p₂ using Lex.rec with | h p₂ =>
    obtain ⟨ab₁, c₁⟩ := p₁
    obtain ⟨ab₂, c₂⟩ := p₂
    revert c₁ c₂
    induction ab₁ using Lex.rec with | h ab₁ =>
    induction ab₂ using Lex.rec with | h ab₂ =>
    obtain ⟨a₁, b₁⟩ := ab₁
    obtain ⟨a₂, b₂⟩ := ab₂
    intro c₁ c₂
    let γ' : (Σₗ a : α, β a) → Type _ := fun ab ↦ γ (ofLex ab).1 (ofLex ab).2
    change (toLex ⟨a₁, toLex ⟨b₁, c₁⟩⟩ : Σₗ a : α, Σₗ b : β a, γ a b) ≤
        toLex ⟨a₂, toLex ⟨b₂, c₂⟩⟩ ↔ _
    by_cases ha : a₁ = a₂
    · subst ha
      by_cases hb : b₁ = b₂
      · subst hb
        exact ((sigmaLex_mk_le_mk_iff (β := fun a ↦ Σₗ b : β a, γ a b)).trans
          (sigmaLex_mk_le_mk_iff (β := γ a₁))).trans
          (sigmaLex_mk_le_mk_iff (β := γ') (a := toLex ⟨a₁, b₁⟩)).symm
      · have hab : (toLex ⟨a₁, b₁⟩ : Σₗ a, β a) ≠ toLex ⟨a₁, b₂⟩ :=
          fun h ↦ hb (sigma_mk_injective (toLex_inj.mp h))
        exact (((sigmaLex_mk_le_mk_iff (β := fun a ↦ Σₗ b : β a, γ a b)).trans
          (sigmaLex_mk_le_mk_iff_of_ne (β := γ a₁) hb)).trans
          sigmaLex_mk_lt_mk_iff.symm).trans
          (sigmaLex_mk_le_mk_iff_of_ne (β := γ') hab).symm
    · have hab : (toLex ⟨a₁, b₁⟩ : Σₗ a, β a) ≠ toLex ⟨a₂, b₂⟩ :=
        fun h ↦ ha (Sigma.mk.inj_iff.mp (toLex_inj.mp h)).1
      exact ((sigmaLex_mk_le_mk_iff_of_ne ha).trans
        (sigmaLex_mk_lt_mk_iff_of_ne ha).symm).trans
        (sigmaLex_mk_le_mk_iff_of_ne (β := γ') hab).symm

/-- Evaluating `OrderIso.sigmaLexAssoc` reassociates `toLex ⟨toLex ⟨a, b⟩, c⟩` to
`toLex ⟨a, toLex ⟨b, c⟩⟩`. -/
@[simp, grind =]
theorem sigmaLexAssoc_apply {α : Type*} {β : α → Type*} {γ : ∀ a, β a → Type*}
    [Preorder α] [∀ a, Preorder (β a)] [∀ a b, Preorder (γ a b)]
    (a : α) (b : β a) (c : γ a b) :
    sigmaLexAssoc (γ := γ) (toLex ⟨toLex ⟨a, b⟩, c⟩) = toLex ⟨a, toLex ⟨b, c⟩⟩ :=
  rfl

/-- Evaluating `OrderIso.sigmaLexAssoc.symm` reassociates `toLex ⟨a, toLex ⟨b, c⟩⟩` to
`toLex ⟨toLex ⟨a, b⟩, c⟩`. -/
@[simp, grind =]
theorem sigmaLexAssoc_symm_apply {α : Type*} {β : α → Type*} {γ : ∀ a, β a → Type*}
    [Preorder α] [∀ a, Preorder (β a)] [∀ a b, Preorder (γ a b)]
    (a : α) (b : β a) (c : γ a b) :
    (sigmaLexAssoc (γ := γ)).symm (toLex ⟨a, toLex ⟨b, c⟩⟩) = toLex ⟨toLex ⟨a, b⟩, c⟩ :=
  rfl

/-- An indexed lexicographic dependent sum with constant fiber `β` is order-isomorphic to the
binary lexicographic product `α ×ₗ β`. -/
def sigmaLexProdLex (α β : Type*) [Preorder α] [Preorder β] :
    (Σₗ _ : α, β) ≃o α ×ₗ β where
  toEquiv := ofLex.trans ((Equiv.sigmaEquivProd α β).trans toLex)
  map_rel_iff' := by
    intro p₁ p₂
    induction p₁ using Lex.rec with | h p₁ =>
    induction p₂ using Lex.rec with | h p₂ =>
    obtain ⟨a₁, b₁⟩ := p₁
    obtain ⟨a₂, b₂⟩ := p₂
    simp only [Equiv.trans_apply, ofLex_toLex, Equiv.sigmaEquivProd_apply, Prod.Lex.toLex_le_toLex]
    by_cases ha : a₁ = a₂
    · subst ha
      simp [sigmaLex_mk_le_mk_iff]
    · simp [ha, sigmaLex_mk_le_mk_iff_of_ne ha]

/-- Underlying equivalence of `OrderIso.sigmaLexProdLex`. -/
theorem sigmaLexProdLex_toEquiv (α β : Type*) [Preorder α] [Preorder β] :
    (sigmaLexProdLex α β).toEquiv = ofLex.trans ((Equiv.sigmaEquivProd α β).trans toLex) :=
  rfl

/-- Evaluating `OrderIso.sigmaLexProdLex α β` at `toLex ⟨a, b⟩` yields `toLex (a, b)`. -/
@[simp, grind =]
theorem sigmaLexProdLex_apply (α β : Type*) [Preorder α] [Preorder β] (a : α) (b : β) :
    sigmaLexProdLex α β (toLex ⟨a, b⟩) = toLex (a, b) :=
  rfl

/-- Evaluating `(OrderIso.sigmaLexProdLex α β).symm` at `toLex (a, b)` yields `toLex ⟨a, b⟩`. -/
@[simp, grind =]
theorem sigmaLexProdLex_symm_apply (α β : Type*) [Preorder α] [Preorder β] (a : α) (b : β) :
    (sigmaLexProdLex α β).symm (toLex (a, b)) = toLex ⟨a, b⟩ :=
  rfl

/-- An indexed lexicographic dependent sum over `Bool` (ordered by `false < true`) is
order-isomorphic to the binary lexicographic sum `β false ⊕ₗ β true`. -/
def boolSigmaLexSumLex (β : Bool → Type*) [∀ b, Preorder (β b)] :
    (Σₗ b : Bool, β b) ≃o β false ⊕ₗ β true where
  toFun p := match ofLex p with
    | ⟨false, x⟩ => toLex (Sum.inl x)
    | ⟨true, y⟩ => toLex (Sum.inr y)
  invFun s := match ofLex s with
    | Sum.inl x => toLex ⟨false, x⟩
    | Sum.inr y => toLex ⟨true, y⟩
  left_inv p := by
    induction p using Lex.rec with | h p =>
    rcases p with ⟨_ | _, x⟩ <;> rfl
  right_inv s := by
    induction s using Lex.rec with | h s =>
    rcases s with x | y <;> rfl
  map_rel_iff' := by
    intro p₁ p₂
    induction p₁ using Lex.rec with | h p₁ =>
    induction p₂ using Lex.rec with | h p₂ =>
    rcases p₁ with ⟨_ | _, x₁⟩ <;> rcases p₂ with ⟨_ | _, x₂⟩
    · simp only [Equiv.coe_fn_mk, ofLex_toLex, Sum.Lex.inl_le_inl_iff, sigmaLex_mk_le_mk_iff]
    · exact iff_of_true (Sum.Lex.inl_le_inr x₁ x₂)
        ((sigmaLex_mk_le_mk_iff_of_ne Bool.false_ne_true).mpr Bool.false_lt_true)
    · exact iff_of_false Sum.Lex.not_inr_le_inl
        (mt (sigmaLex_mk_le_mk_iff_of_ne Bool.false_ne_true.symm).mp
          (not_lt_of_gt Bool.false_lt_true))
    · simp only [Equiv.coe_fn_mk, ofLex_toLex, Sum.Lex.inr_le_inr_iff, sigmaLex_mk_le_mk_iff]

/-- Evaluating `OrderIso.boolSigmaLexSumLex β` on the `false` fiber yields `toLex (Sum.inl x)`. -/
@[simp, grind =]
theorem boolSigmaLexSumLex_apply_false (β : Bool → Type*) [∀ b, Preorder (β b)] (x : β false) :
    boolSigmaLexSumLex β (toLex ⟨false, x⟩) = toLex (Sum.inl x) :=
  rfl

/-- Evaluating `OrderIso.boolSigmaLexSumLex β` on the `true` fiber yields `toLex (Sum.inr y)`. -/
@[simp, grind =]
theorem boolSigmaLexSumLex_apply_true (β : Bool → Type*) [∀ b, Preorder (β b)] (y : β true) :
    boolSigmaLexSumLex β (toLex ⟨true, y⟩) = toLex (Sum.inr y) :=
  rfl

/-- Evaluating `(OrderIso.boolSigmaLexSumLex β).symm` on `toLex (Sum.inl x)` yields
`toLex ⟨false, x⟩`. -/
@[simp, grind =]
theorem boolSigmaLexSumLex_symm_apply_inl (β : Bool → Type*) [∀ b, Preorder (β b)] (x : β false) :
    (boolSigmaLexSumLex β).symm (toLex (Sum.inl x)) = toLex ⟨false, x⟩ :=
  rfl

/-- Evaluating `(OrderIso.boolSigmaLexSumLex β).symm` on `toLex (Sum.inr y)` yields
`toLex ⟨true, y⟩`. -/
@[simp, grind =]
theorem boolSigmaLexSumLex_symm_apply_inr (β : Bool → Type*) [∀ b, Preorder (β b)] (y : β true) :
    (boolSigmaLexSumLex β).symm (toLex (Sum.inr y)) = toLex ⟨true, y⟩ :=
  rfl

/-- An indexed lexicographic dependent sum over a `Unique` index preorder collapses to its single
fiber `β default`. -/
def uniqueSigmaLex {α : Type*} (β : α → Type*) [Preorder α] [Unique α] [∀ a, LE (β a)] :
    (Σₗ a : α, β a) ≃o β default where
  toEquiv := ofLex.trans (Equiv.uniqueSigma β)
  map_rel_iff' := by
    let e : (Σₗ a : α, β a) ≃ β default := ofLex.trans (Equiv.uniqueSigma β)
    have hsymm : ∀ b : β default, e.symm b = toLex ⟨default, b⟩ := fun _ ↦ rfl
    intro p₁ p₂
    induction p₁ using Lex.rec with | h p₁ =>
    induction p₂ using Lex.rec with | h p₂ =>
    obtain ⟨a₁, b₁⟩ := p₁
    obtain ⟨a₂, b₂⟩ := p₂
    obtain rfl : a₁ = default := Unique.eq_default a₁
    obtain rfl : a₂ = default := Unique.eq_default a₂
    change e (toLex ⟨default, b₁⟩) ≤ e (toLex ⟨default, b₂⟩) ↔ _
    rw [← hsymm b₁, ← hsymm b₂, e.apply_symm_apply, e.apply_symm_apply, hsymm b₁, hsymm b₂,
      sigmaLex_mk_le_mk_iff]

/-- Evaluating `(OrderIso.uniqueSigmaLex β).symm` at `b` embeds `b` into the `default` fiber. -/
@[simp, grind =]
theorem uniqueSigmaLex_symm_apply {α : Type*} (β : α → Type*)
    [Preorder α] [Unique α] [∀ a, LE (β a)] (b : β default) :
    (uniqueSigmaLex β).symm b = toLex ⟨default, b⟩ :=
  rfl

/-- Evaluating `OrderIso.uniqueSigmaLex β` at `toLex ⟨default, b⟩` yields `b`. -/
@[simp, grind =]
theorem uniqueSigmaLex_apply {α : Type*} (β : α → Type*)
    [Preorder α] [Unique α] [∀ a, LE (β a)] (b : β default) :
    uniqueSigmaLex β (toLex ⟨default, b⟩) = b :=
  OrderIso.apply_symm_apply (uniqueSigmaLex β) b

/-- An indexed lexicographic dependent sum over a `PartialOrder` `α` with `Unique` preordered
fibers collapses to the base order `α`. -/
def sigmaLexUnique (α : Type*) (β : α → Type*)
    [PartialOrder α] [∀ a, Preorder (β a)] [∀ a, Unique (β a)] :
    (Σₗ a : α, β a) ≃o α where
  toEquiv := ofLex.trans (Equiv.sigmaUnique α β)
  map_rel_iff' := by
    intro p₁ p₂
    induction p₁ using Lex.rec with | h p₁ =>
    induction p₂ using Lex.rec with | h p₂ =>
    obtain ⟨a₁, b₁⟩ := p₁
    obtain ⟨a₂, b₂⟩ := p₂
    simp only [Equiv.trans_apply, ofLex_toLex, Equiv.sigmaUnique_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      exact iff_of_true le_rfl (sigmaLex_mk_le_mk_iff.mpr (Subsingleton.elim b₁ b₂ ▸ le_rfl))
    · rw [sigmaLex_mk_le_mk_iff_of_ne ha]
      exact ⟨fun h ↦ lt_of_le_of_ne h ha, le_of_lt⟩

/-- Evaluating `OrderIso.sigmaLexUnique α β` at `p` extracts the base coordinate `(ofLex p).1`. -/
@[simp, grind =]
theorem sigmaLexUnique_apply (α : Type*) (β : α → Type*)
    [PartialOrder α] [∀ a, Preorder (β a)] [∀ a, Unique (β a)] (p : Σₗ a : α, β a) :
    sigmaLexUnique α β p = (ofLex p).1 :=
  rfl

/-- Evaluating `(OrderIso.sigmaLexUnique α β).symm` at `a` yields `toLex ⟨a, default⟩`. -/
@[simp, grind =]
theorem sigmaLexUnique_symm_apply (α : Type*) (β : α → Type*)
    [PartialOrder α] [∀ a, Preorder (β a)] [∀ a, Unique (β a)] (a : α) :
    (sigmaLexUnique α β).symm a = toLex ⟨a, default⟩ :=
  rfl

end StructuralIsos

end OrderIso

namespace OrderEmbedding

section SigmaLex

/-- Inclusion of the `s`-th fiber `V s` into the indexed lexicographic dependent sum
`Σₗ s' : S, V s'` as an order embedding `v ↦ toLex ⟨s, v⟩`. -/
def sigmaLexMk {S : Type*} [Preorder S] {V : S → Type*} [∀ s, Preorder (V s)] (s : S) :
    V s ↪o (Σₗ s' : S, V s') where
  toFun v := toLex ⟨s, v⟩
  inj' _ _ h := sigma_mk_injective (toLex_inj.mp h)
  map_rel_iff' := by exact sigmaLex_mk_le_mk_iff

/-- Underlying function of `OrderEmbedding.sigmaLexMk`. -/
theorem sigmaLexMk_def {S : Type*} [Preorder S] {V : S → Type*} [∀ s, Preorder (V s)] (s : S) :
    ⇑(sigmaLexMk (V := V) s) = fun v ↦ toLex ⟨s, v⟩ :=
  rfl

/-- Evaluating `OrderEmbedding.sigmaLexMk s` at `v` yields `toLex ⟨s, v⟩`. -/
@[simp, grind =]
theorem sigmaLexMk_apply {S : Type*} [Preorder S] {V : S → Type*} [∀ s, Preorder (V s)]
    (s : S) (v : V s) :
    sigmaLexMk s v = toLex ⟨s, v⟩ :=
  rfl

/-- Base order embedding `e : S₁ ↪o S₂` and fiberwise order embeddings `f s : V s ↪o W (e s)`
induce an order embedding `(Σₗ s : S₁, V s) ↪o (Σₗ s : S₂, W s)`. -/
def sigmaLexMap {S₁ S₂ : Type*} [Preorder S₁] [Preorder S₂]
    {V : S₁ → Type*} {W : S₂ → Type*} [∀ s, Preorder (V s)] [∀ s, Preorder (W s)]
    (e : S₁ ↪o S₂) (f : ∀ s, V s ↪o W (e s)) :
    (Σₗ s : S₁, V s) ↪o (Σₗ s : S₂, W s) where
  toFun p := toLex (Sigma.map e (fun s ↦ f s) (ofLex p))
  inj' := toLex.injective.comp
    ((e.injective.sigma_map fun s ↦ (f s).injective).comp ofLex.injective)
  map_rel_iff' := by
    intro p₁ p₂
    induction p₁ using Lex.rec with | h p₁ =>
    induction p₂ using Lex.rec with | h p₂ =>
    obtain ⟨s₁, v₁⟩ := p₁
    obtain ⟨s₂, v₂⟩ := p₂
    simp only [Function.Embedding.coeFn_mk, ofLex_toLex, Sigma.map_mk]
    by_cases hs : s₁ = s₂
    · subst hs
      rw [sigmaLex_mk_le_mk_iff, sigmaLex_mk_le_mk_iff, (f s₁).le_iff_le]
    · rw [sigmaLex_mk_le_mk_iff_of_ne (e.injective.ne hs), sigmaLex_mk_le_mk_iff_of_ne hs,
        e.lt_iff_lt]

/-- Underlying function of `OrderEmbedding.sigmaLexMap`. -/
theorem sigmaLexMap_def {S₁ S₂ : Type*} [Preorder S₁] [Preorder S₂]
    {V : S₁ → Type*} {W : S₂ → Type*} [∀ s, Preorder (V s)] [∀ s, Preorder (W s)]
    (e : S₁ ↪o S₂) (f : ∀ s, V s ↪o W (e s)) :
    ⇑(sigmaLexMap e f) = fun p ↦ toLex ⟨e (ofLex p).1, f (ofLex p).1 (ofLex p).2⟩ :=
  rfl

/-- Evaluating `OrderEmbedding.sigmaLexMap e f` at `toLex ⟨s, v⟩` yields
`toLex ⟨e s, f s v⟩`. -/
@[simp, grind =]
theorem sigmaLexMap_apply {S₁ S₂ : Type*} [Preorder S₁] [Preorder S₂]
    {V : S₁ → Type*} {W : S₂ → Type*} [∀ s, Preorder (V s)] [∀ s, Preorder (W s)]
    (e : S₁ ↪o S₂) (f : ∀ s, V s ↪o W (e s)) (s : S₁) (v : V s) :
    sigmaLexMap e f (toLex ⟨s, v⟩) = toLex ⟨e s, f s v⟩ :=
  rfl

/-- Mapping identity order embeddings on base and fibers yields `OrderEmbedding.id` on
`Σₗ s, V s`. -/
@[simp]
theorem sigmaLexMap_id {S : Type*} [Preorder S] {V : S → Type*} [∀ s, Preorder (V s)] :
    sigmaLexMap (OrderEmbedding.id S) (fun s ↦ OrderEmbedding.id (V s)) =
      OrderEmbedding.id (Σₗ s, V s) :=
  DFunLike.ext _ _ fun p ↦ Lex.rec (fun ⟨_, _⟩ ↦ rfl) p

end SigmaLex

end OrderEmbedding

namespace OrderHom

section SigmaLex

/-- Fiberwise family of monotone maps `f : ∀ s, V s →o W s` lifted to an `OrderHom` on indexed
lexicographic dependent sums `(Σₗ s : S, V s) →o (Σₗ s : S, W s)`. -/
def sigmaLexMap {S : Type*} [Preorder S] {V W : S → Type*}
    [∀ s, Preorder (V s)] [∀ s, Preorder (W s)] (f : ∀ s, V s →o W s) :
    (Σₗ s : S, V s) →o (Σₗ s : S, W s) where
  toFun p := toLex ⟨(ofLex p).1, f (ofLex p).1 (ofLex p).2⟩
  monotone' := by
    intro p₁ p₂ h
    induction p₁ using Lex.rec with | h p₁ =>
    induction p₂ using Lex.rec with | h p₂ =>
    obtain ⟨s₁, v₁⟩ := p₁
    obtain ⟨s₂, v₂⟩ := p₂
    by_cases hs : s₁ = s₂
    · subst hs
      exact sigmaLex_mk_le_mk_iff.mpr ((f s₁).monotone (sigmaLex_mk_le_mk_iff.mp h))
    · exact (sigmaLex_mk_le_mk_iff_of_ne hs).mpr ((sigmaLex_mk_le_mk_iff_of_ne hs).mp h)

/-- Pointwise definitional formula for `OrderHom.sigmaLexMap`. -/
theorem sigmaLexMap_def {S : Type*} [Preorder S] {V W : S → Type*}
    [∀ s, Preorder (V s)] [∀ s, Preorder (W s)] (f : ∀ s, V s →o W s) (p : Σₗ s : S, V s) :
    sigmaLexMap f p = toLex ⟨(ofLex p).1, f (ofLex p).1 (ofLex p).2⟩ :=
  rfl

/-- Evaluating `OrderHom.sigmaLexMap f` at `toLex ⟨s, v⟩` yields `toLex ⟨s, f s v⟩`. -/
@[simp, grind =]
theorem sigmaLexMap_apply {S : Type*} [Preorder S] {V W : S → Type*}
    [∀ s, Preorder (V s)] [∀ s, Preorder (W s)] (f : ∀ s, V s →o W s) (s : S) (v : V s) :
    sigmaLexMap f (toLex ⟨s, v⟩) = toLex ⟨s, f s v⟩ :=
  rfl

/-- Lifting identity monotone maps on every fiber yields `OrderHom.id` on `Σₗ s, V s`. -/
@[simp, grind =]
theorem sigmaLexMap_id {S : Type*} [Preorder S] (V : S → Type*) [∀ s, Preorder (V s)] :
    sigmaLexMap (fun s : S ↦ (OrderHom.id : V s →o V s)) = OrderHom.id :=
  DFunLike.ext _ _ fun p ↦ Lex.rec (fun ⟨_, _⟩ ↦ rfl) p

/-- `OrderHom.sigmaLexMap` preserves fiberwise composition of bundled monotone maps. -/
@[simp]
theorem sigmaLexMap_comp {S : Type*} [Preorder S] {U V W : S → Type*}
    [∀ s, Preorder (U s)] [∀ s, Preorder (V s)] [∀ s, Preorder (W s)]
    (g : ∀ s, V s →o W s) (f : ∀ s, U s →o V s) :
    sigmaLexMap (fun s ↦ (g s).comp (f s)) = (sigmaLexMap g).comp (sigmaLexMap f) :=
  DFunLike.ext _ _ fun p ↦ Lex.rec (fun ⟨_, _⟩ ↦ rfl) p

/-- Pointwise monotonicity of `OrderHom.sigmaLexMap` with respect to the fiberwise order on
families of `OrderHom`s. -/
theorem sigmaLexMap_mono {S : Type*} [Preorder S] {V W : S → Type*}
    [∀ s, Preorder (V s)] [∀ s, Preorder (W s)] :
    Monotone (sigmaLexMap (S := S) (V := V) (W := W)) :=
  fun _ _ h p ↦ Lex.rec (fun ⟨s, v⟩ ↦ sigmaLex_mk_le_mk_iff.mpr (h s v)) p

/-- First-coordinate projection `(Σₗ s : S, V s) →o S` as a bundled `OrderHom`. -/
def sigmaLexFst {S : Type*} [Preorder S] (V : S → Type*) [∀ s, Preorder (V s)] :
    (Σₗ s : S, V s) →o S where
  toFun p := (ofLex p).1
  monotone' := by
    intro p₁ p₂ h
    induction p₁ using Lex.rec with | h p₁ =>
    induction p₂ using Lex.rec with | h p₂ =>
    obtain ⟨s₁, v₁⟩ := p₁
    obtain ⟨s₂, v₂⟩ := p₂
    by_cases hs : s₁ = s₂
    · subst hs
      exact le_rfl
    · exact le_of_lt ((sigmaLex_mk_le_mk_iff_of_ne hs).mp h)

/-- Pointwise definitional formula for `OrderHom.sigmaLexFst`. -/
theorem sigmaLexFst_def {S : Type*} [Preorder S] (V : S → Type*) [∀ s, Preorder (V s)]
    (p : Σₗ s : S, V s) :
    sigmaLexFst V p = (ofLex p).1 :=
  rfl

/-- Evaluating `OrderHom.sigmaLexFst V` at `toLex ⟨s, v⟩` yields `s`. -/
@[simp, grind =]
theorem sigmaLexFst_apply {S : Type*} [Preorder S] (V : S → Type*) [∀ s, Preorder (V s)]
    (s : S) (v : V s) :
    sigmaLexFst V (toLex ⟨s, v⟩) = s :=
  rfl

/-- Post-composing `OrderHom.sigmaLexMap f` with the first projection `OrderHom.sigmaLexFst W`
recovers `OrderHom.sigmaLexFst V`. -/
@[simp]
theorem sigmaLexFst_comp_sigmaLexMap {S : Type*} [Preorder S] {V W : S → Type*}
    [∀ s, Preorder (V s)] [∀ s, Preorder (W s)] (f : ∀ s, V s →o W s) :
    (sigmaLexFst W).comp (sigmaLexMap f) = sigmaLexFst V :=
  DFunLike.ext _ _ fun p ↦ Lex.rec (fun ⟨_, _⟩ ↦ rfl) p

/-- Universal monotone descender out of an indexed lexicographic dependent sum `Σₗ s : S, V s`
into a preorder `T`, assembled from fiberwise monotone maps `f : ∀ s, V s →o T` satisfying the
cross-fiber dominance condition `s₁ < s₂ → f s₁ v₁ ≤ f s₂ v₂`. -/
def sigmaLexDesc {S T : Type*} [Preorder S] [Preorder T] {V : S → Type*} [∀ s, Preorder (V s)]
    (f : ∀ s, V s →o T)
    (h : ∀ ⦃s₁ s₂ : S⦄, s₁ < s₂ → ∀ (v₁ : V s₁) (v₂ : V s₂), f s₁ v₁ ≤ f s₂ v₂) :
    (Σₗ s : S, V s) →o T where
  toFun p := f (ofLex p).1 (ofLex p).2
  monotone' := by
    intro p₁ p₂ hp
    induction p₁ using Lex.rec with | h p₁ =>
    induction p₂ using Lex.rec with | h p₂ =>
    obtain ⟨s₁, v₁⟩ := p₁
    obtain ⟨s₂, v₂⟩ := p₂
    by_cases hs : s₁ = s₂
    · subst hs
      exact (f s₁).monotone (sigmaLex_mk_le_mk_iff.mp hp)
    · exact h ((sigmaLex_mk_le_mk_iff_of_ne hs).mp hp) v₁ v₂

/-- Pointwise definitional formula for `OrderHom.sigmaLexDesc`. -/
theorem sigmaLexDesc_def {S T : Type*} [Preorder S] [Preorder T]
    {V : S → Type*} [∀ s, Preorder (V s)] (f : ∀ s, V s →o T)
    (h : ∀ ⦃s₁ s₂ : S⦄, s₁ < s₂ → ∀ (v₁ : V s₁) (v₂ : V s₂), f s₁ v₁ ≤ f s₂ v₂)
    (p : Σₗ s : S, V s) :
    sigmaLexDesc f h p = f (ofLex p).1 (ofLex p).2 :=
  rfl

/-- Evaluating `OrderHom.sigmaLexDesc f h` at `toLex ⟨s, v⟩` yields `f s v`. -/
@[simp, grind =]
theorem sigmaLexDesc_apply {S T : Type*} [Preorder S] [Preorder T]
    {V : S → Type*} [∀ s, Preorder (V s)] (f : ∀ s, V s →o T)
    (h : ∀ ⦃s₁ s₂ : S⦄, s₁ < s₂ → ∀ (v₁ : V s₁) (v₂ : V s₂), f s₁ v₁ ≤ f s₂ v₂)
    (s : S) (v : V s) :
    sigmaLexDesc f h (toLex ⟨s, v⟩) = f s v :=
  rfl

/-- Restricting `OrderHom.sigmaLexDesc f h` along the `s`-th fiber inclusion
`OrderEmbedding.sigmaLexMk s` recovers `f s`. -/
@[simp, grind =]
theorem sigmaLexDesc_comp_sigmaLexMk {S T : Type*} [Preorder S] [Preorder T]
    {V : S → Type*} [∀ s, Preorder (V s)] (f : ∀ s, V s →o T)
    (h : ∀ ⦃s₁ s₂ : S⦄, s₁ < s₂ → ∀ (v₁ : V s₁) (v₂ : V s₂), f s₁ v₁ ≤ f s₂ v₂) (s : S) :
    (sigmaLexDesc f h).comp (OrderEmbedding.sigmaLexMk s).toOrderHom = f s :=
  rfl

/-- Universal uniqueness characterization of `OrderHom.sigmaLexDesc`: a monotone map
`F : (Σₗ s : S, V s) →o T` equals `sigmaLexDesc f h` if and only if its restriction along every
fiber inclusion `OrderEmbedding.sigmaLexMk s` equals `f s`. -/
theorem eq_sigmaLexDesc_iff {S T : Type*} [Preorder S] [Preorder T]
    {V : S → Type*} [∀ s, Preorder (V s)] (F : (Σₗ s : S, V s) →o T) (f : ∀ s, V s →o T)
    (h : ∀ ⦃s₁ s₂ : S⦄, s₁ < s₂ → ∀ (v₁ : V s₁) (v₂ : V s₂), f s₁ v₁ ≤ f s₂ v₂) :
    F = sigmaLexDesc f h ↔
      ∀ s, F.comp (OrderEmbedding.sigmaLexMk s).toOrderHom = f s := by
  refine ⟨fun hF s ↦ hF ▸ rfl, fun hF ↦ ?_⟩
  ext p
  induction p using Lex.rec with | h p =>
  obtain ⟨s, v⟩ := p
  exact DFunLike.congr_fun (hF s) v

/-- Bundled universal property of the indexed lexicographic dependent sum: `(Σₗ s : S, V s) →o T`
is order-isomorphic to the pointwise-ordered subtype of fiberwise monotone families
`f : ∀ s : S, V s →o T` satisfying `s₁ < s₂ → f s₁ v₁ ≤ f s₂ v₂`. -/
def sigmaLexDescOrderIso (S T : Type*) [Preorder S] [Preorder T]
    (V : S → Type*) [∀ s, Preorder (V s)] :
    ((Σₗ s : S, V s) →o T) ≃o
      {f : ∀ s : S, V s →o T //
        ∀ ⦃s₁ s₂ : S⦄, s₁ < s₂ → ∀ (v₁ : V s₁) (v₂ : V s₂), f s₁ v₁ ≤ f s₂ v₂} where
  toFun F :=
    ⟨fun s ↦ F.comp (OrderEmbedding.sigmaLexMk s).toOrderHom,
      fun s₁ s₂ hlt v₁ v₂ ↦
        @OrderHom.monotone _ _ _ _ F
          (toLex ⟨s₁, v₁⟩) (toLex ⟨s₂, v₂⟩) (Sigma.Lex.le_def.mpr (Or.inl hlt))⟩
  invFun p := sigmaLexDesc p.val p.property
  left_inv F := ((eq_sigmaLexDesc_iff F _ _).mpr fun _ ↦ rfl).symm
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  map_rel_iff' :=
    ⟨fun h p ↦ Lex.rec (fun ⟨s, v⟩ ↦ h s v) p,
      fun h s v ↦ h (toLex ⟨s, v⟩)⟩

/-- Underlying function of `OrderHom.sigmaLexDescOrderIso`. -/
@[simp, grind =]
theorem sigmaLexDescOrderIso_apply {S T : Type*} [Preorder S] [Preorder T]
    {V : S → Type*} [∀ s, Preorder (V s)] (F : (Σₗ s : S, V s) →o T) :
    sigmaLexDescOrderIso S T V F =
      ⟨fun s ↦ F.comp (OrderEmbedding.sigmaLexMk s).toOrderHom,
        fun s₁ s₂ hlt v₁ v₂ ↦
          @OrderHom.monotone _ _ _ _ F
            (toLex ⟨s₁, v₁⟩) (toLex ⟨s₂, v₂⟩) (Sigma.Lex.le_def.mpr (Or.inl hlt))⟩ :=
  rfl

/-- Inverse evaluation of `OrderHom.sigmaLexDescOrderIso` as `OrderHom.sigmaLexDesc`. -/
@[simp, grind =]
theorem sigmaLexDescOrderIso_symm_apply {S T : Type*} [Preorder S] [Preorder T]
    {V : S → Type*} [∀ s, Preorder (V s)]
    (p : {f : ∀ s : S, V s →o T //
      ∀ ⦃s₁ s₂ : S⦄, s₁ < s₂ → ∀ (v₁ : V s₁) (v₂ : V s₂), f s₁ v₁ ≤ f s₂ v₂}) :
    (sigmaLexDescOrderIso S T V).symm p = sigmaLexDesc p.val p.property :=
  rfl

end SigmaLex

end OrderHom

section Witnesses

namespace OrderIso

/-- Sharpness witness for `OrderIso.sigmaLexUnique`: there exists a nontrivial `Preorder` `α`
for which `(Σₗ _ : α, PUnit)` is not order-isomorphic to `α`, showing that `[PartialOrder α]`
cannot be weakened to `[Preorder α]`. -/
theorem exists_preorder_nontrivial_isEmpty_sigmaLex_punit :
    ∃ (α : Type) (inst : Preorder α),
      Nontrivial α ∧ IsEmpty (@OrderIso (Σₗ _ : α, PUnit) α Sigma.Lex.LE inst.toLE) := by
  let inst : Preorder Bool := Preorder.lift fun _ : Bool ↦ ()
  refine ⟨Bool, inst, inferInstance, ⟨fun e ↦ ?_⟩⟩
  have he : inst.le (e (toLex ⟨false, PUnit.unit⟩)) (e (toLex ⟨true, PUnit.unit⟩)) :=
    show (() : Unit) ≤ () from le_rfl
  have hp : (@Sigma.Lex.LE Bool (fun _ ↦ PUnit) inst.toLT _).le
      (toLex ⟨false, PUnit.unit⟩) (toLex ⟨true, PUnit.unit⟩) :=
    e.map_rel_iff'.mp he
  cases hp with
  | left _ _ hlt => exact PUnit.not_lt () () hlt

end OrderIso

namespace OrderHom

/-- Explicit fiberwise `OrderHom` family `(s : Fin 2) → Bool →o ℤ` sending `(s, b)` to
`2 * s + (1 if b else 0)`. -/
def finTwoBoolToInt (s : Fin 2) : Bool →o ℤ where
  toFun b := 2 * (s.val : ℤ) + if b then 1 else 0
  monotone' b₁ b₂ hb := by
    cases b₁ <;> cases b₂
    · exact le_rfl
    · dsimp
      omega
    · exact (Bool.false_lt_true.not_ge hb).elim
    · exact le_rfl

/-- Underlying function of `OrderHom.finTwoBoolToInt`. -/
theorem finTwoBoolToInt_def (s : Fin 2) :
    ⇑(finTwoBoolToInt s) = fun b ↦ 2 * (s.val : ℤ) + if b then 1 else 0 :=
  rfl

/-- Evaluating `OrderHom.finTwoBoolToInt s` at `b` yields `2 * (s.val : ℤ) + if b then 1 else 0`. -/
@[simp, grind =]
theorem finTwoBoolToInt_apply (s : Fin 2) (b : Bool) :
    finTwoBoolToInt s b = 2 * (s.val : ℤ) + if b then 1 else 0 :=
  rfl

/-- Explicit nontrivial monotone descender `(Σₗ _ : Fin 2, Bool) →o ℤ` constructed via
`OrderHom.sigmaLexDesc`. -/
def finTwoBoolSigmaLexDesc : (Σₗ _ : Fin 2, Bool) →o ℤ :=
  sigmaLexDesc finTwoBoolToInt fun s₁ s₂ hlt b₁ b₂ ↦ by
    have hs : (s₁.val : ℤ) + 1 ≤ s₂.val := by exact_mod_cast Nat.succ_le_of_lt hlt
    cases b₁ <;> cases b₂ <;> simp only [finTwoBoolToInt_apply, ↓reduceIte] <;> omega

/-- Pointwise definitional formula for `OrderHom.finTwoBoolSigmaLexDesc`. -/
theorem finTwoBoolSigmaLexDesc_def (p : Σₗ _ : Fin 2, Bool) :
    finTwoBoolSigmaLexDesc p = finTwoBoolToInt (ofLex p).1 (ofLex p).2 :=
  rfl

/-- Evaluating `OrderHom.finTwoBoolSigmaLexDesc` at `toLex ⟨s, b⟩` yields
`2 * (s.val : ℤ) + if b then 1 else 0`. -/
@[simp, grind =]
theorem finTwoBoolSigmaLexDesc_apply (s : Fin 2) (b : Bool) :
    finTwoBoolSigmaLexDesc (toLex ⟨s, b⟩) = 2 * (s.val : ℤ) + if b then 1 else 0 :=
  rfl

/-- Positive non-vacuity witness for `OrderHom.sigmaLexDesc` over `Fin 2` with `Bool` fibers into
`ℤ`, separating all four lexicographic states strictly in `ℤ`. -/
theorem finTwoBoolSigmaLexDesc_witness :
    finTwoBoolSigmaLexDesc (toLex ⟨0, false⟩) = 0 ∧
      finTwoBoolSigmaLexDesc (toLex ⟨0, true⟩) = 1 ∧
      finTwoBoolSigmaLexDesc (toLex ⟨1, false⟩) = 2 ∧
      finTwoBoolSigmaLexDesc (toLex ⟨1, true⟩) = 3 := by
  simp

end OrderHom

end Witnesses
