module

public import PaperLib.Logic.MatrixLogic.Consequence

/-!
# Functional Completeness, Słupecki's Criterion, Definitional Completeness, and Post Completeness

This module formalizes term definability, functional completeness, Słupecki's criterion for algebras
of cardinality at least `3`, the bounded `0-1` algebra functional completeness criterion,
definitional completeness, structural axiom extensions, Post completeness, Tokarz's theorem,
isomorphism invariance for logical matrices, and concrete positive and sharpness witnesses:

1. **Definability and functional completeness**: `IsDefinable`, `IsUnaryDefinable`,
   `IsBinaryDefinable`, equivalence with unary/binary `Fin`-indexed operations, clone closure
   under projections, function symbols, and term substitution, `IsFunctionallyComplete`, and
   `LogicalMatrix.IsFunctionallyComplete`.
2. **Unary reducibility and Słupecki's criterion**: `IsUnaryReducible`, `IsEssentiallyBinary`, the
   `2 × 2` three-value extraction lemma, Boolean subalgebra simulation, inductive range-expansion,
   `slupecki_isFunctionallyComplete_iff`, and `LogicalMatrix.isFunctionallyComplete_iff_slupecki`.
3. **Bounded `0-1` functional completeness**: `isFunctionallyComplete_iff_delta_const` via
   explicit disjunctive normal form over `andOp` and `orOp`.
4. **Definitional completeness, structural extensions, Post completeness, and Tokarz's theorem**:
   `IsDefinitionallyComplete`, `extendAxiom`, `isSetFmlaLogic_extendAxiom`, `extendAxiom_minimal`,
   `IsPostComplete`, `isPostComplete_iff_forall_ctx`, and `IsDefinitionallyComplete.isPostComplete`.
5. **Matrix isomorphism invariance**: `LogicalMatrix.setFmlaRel_eq_of_equiv`,
   `LogicalMatrix.setSetRel_eq_of_equiv`, and `isFunctionallyComplete_iff_of_equiv`.
6. **Witnesses and sharpness**: `boolXor_isEssentiallyBinary_and_not_isFunctionallyComplete`
   (showing sharpness of `3 ≤ Fintype.card A` in Słupecki's criterion),
   `emptyLang_not_isPostComplete`, `threeValNonPost_not_isPostComplete`, and
   `boolCompleteMatrix_isPostComplete` (under standard Lean axioms).

## Main declarations

- `MatrixLogic.IsDefinable`, `MatrixLogic.IsUnaryDefinable`, `MatrixLogic.IsBinaryDefinable`,
  `MatrixLogic.IsFunctionallyComplete`, `MatrixLogic.LogicalMatrix.IsFunctionallyComplete`.
- `MatrixLogic.IsUnaryReducible`, `MatrixLogic.IsEssentiallyBinary`,
  `MatrixLogic.slupecki_isFunctionallyComplete_iff`,
  `MatrixLogic.LogicalMatrix.isFunctionallyComplete_iff_slupecki`.
- `MatrixLogic.isFunctionallyComplete_iff_delta_const`.
- `MatrixLogic.IsDefinitionallyComplete`, `MatrixLogic.extendAxiom`,
  `MatrixLogic.isSetFmlaLogic_extendAxiom`, `MatrixLogic.extendAxiom_minimal`,
  `MatrixLogic.IsPostComplete`, `MatrixLogic.isPostComplete_iff_forall_ctx`,
  `MatrixLogic.IsDefinitionallyComplete.isPostComplete`.
- `MatrixLogic.LogicalMatrix.setFmlaRel_eq_of_equiv`,
  `MatrixLogic.LogicalMatrix.setSetRel_eq_of_equiv`,
  `MatrixLogic.isFunctionallyComplete_iff_of_equiv`.
- `MatrixLogic.boolXor_isEssentiallyBinary_and_not_isFunctionallyComplete`,
  `MatrixLogic.emptyLang_not_isPostComplete`, `MatrixLogic.threeValNonPost_not_isPostComplete`,
  `MatrixLogic.boolCompleteMatrix_isFunctionallyComplete`,
  `MatrixLogic.boolCompleteMatrix_isPostComplete`.

## References

* Jerzy Slupecki (1939), Kryterium pelnosci wielowartosciowych systemow logiki zdan, Comptes
  Rendus Soc. Sci. Lett. Varsovie Cl. III 32:102-109 — missing classical reference for
  Slupecki's criterion in docstring and JSONL annotations.
* Emil L. Post (1921), Introduction to a general theory of elementary propositions, Amer. J.
  Math. 43(3):163-185 — missing classical reference for Post completeness and two-valued
  functional completeness.
* Marek Tokarz (1974/1977), Definitional completeness / connections between definitional and
  Post completeness (e.g. Studia Logica) — missing classical reference for Tokarz's theorem
  (IsDefinitionallyComplete.isPostComplete)
* Ryszard Wojcicki (1988), Theory of Logical Calculi: Basic Theory of Consequence Operations,
  Kluwer — missing canonical textbook reference for structural matrix consequence, definitional
  completeness, and Post completeness.
* Hitoshi Omori, Jonas R. B. Arenhart, *A note on Grigoriev and Zaitsev's system CNL$^2_4$*,
  arXiv:2501.00500 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language

namespace MatrixLogic

/-! ### Term Definability, Clone Closure, and Functional Completeness -/

section Definability

/-- An `m`-ary operation `f : (Fin m → A) → A` is term-definable in `(L, A)` if some `L`-term
over `Fin m` evaluates to `f` under every valuation. -/
def IsDefinable (L : Language.{u, v}) (A : Type w) [L.Structure A] {m : ℕ}
    (f : (Fin m → A) → A) : Prop :=
  ∃ t : L.Term (Fin m), ∀ v : Fin m → A, t.realize v = f v

/-- A unary operation `g : A → A` is term-definable in `(L, A)` if some `L`-term over `Unit`
evaluates to `g a` for every `a : A`. -/
def IsUnaryDefinable (L : Language.{u, v}) (A : Type w) [L.Structure A] (g : A → A) : Prop :=
  ∃ θ : L.Term Unit, ∀ a : A, θ.realize (fun _ ↦ a) = g a

/-- A binary operation `f : A → A → A` is term-definable in `(L, A)` if some binary `L`-term over
`Fin 2` evaluates to `f a b` for all `a b : A`. -/
def IsBinaryDefinable (L : Language.{u, v}) (A : Type w) [L.Structure A]
    (f : A → A → A) : Prop :=
  ∃ t : L.Term (Fin 2), ∀ a b : A, t.realize (fun i : Fin 2 ↦ if i = 0 then a else b) = f a b

/-- An `L`-algebra `A` is functionally complete if every operation `(Fin m → A) → A` of positive
arity `1 ≤ m` is term-definable. -/
def IsFunctionallyComplete (L : Language.{u, v}) (A : Type w) [L.Structure A] : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ f : (Fin m → A) → A, IsDefinable L A f

/-- A logical matrix `M` over `(L, A)` is functionally complete if its underlying `L`-algebra `A`
is functionally complete. -/
def LogicalMatrix.IsFunctionallyComplete {L : Language.{u, v}} {A : Type w}
    [L.Structure A] [Nonempty A] (_M : LogicalMatrix L A) : Prop :=
  MatrixLogic.IsFunctionallyComplete L A

section DefinabilityLemmas

variable {L : Language.{u, v}} {A : Type w} [L.Structure A]

/-- Definitional expansion of `IsDefinable`. -/
theorem isDefinable_def {m : ℕ} (f : (Fin m → A) → A) :
    IsDefinable L A f ↔ ∃ t : L.Term (Fin m), ∀ v : Fin m → A, t.realize v = f v :=
  Iff.rfl

/-- Characterization of `IsDefinable` by term realization. -/
@[simp, grind =]
theorem isDefinable_iff {m : ℕ} (f : (Fin m → A) → A) :
    IsDefinable L A f ↔ ∃ t : L.Term (Fin m), ∀ v : Fin m → A, t.realize v = f v :=
  Iff.rfl

/-- Definitional expansion of `IsUnaryDefinable`. -/
theorem isUnaryDefinable_def (g : A → A) :
    IsUnaryDefinable L A g ↔ ∃ θ : L.Term Unit, ∀ a : A, θ.realize (fun _ ↦ a) = g a :=
  Iff.rfl

/-- Characterization of `IsUnaryDefinable` by unary term realization. -/
@[simp, grind =]
theorem isUnaryDefinable_iff (g : A → A) :
    IsUnaryDefinable L A g ↔ ∃ θ : L.Term Unit, ∀ a : A, θ.realize (fun _ ↦ a) = g a :=
  Iff.rfl

/-- Definitional expansion of `IsBinaryDefinable`. -/
theorem isBinaryDefinable_def (f : A → A → A) :
    IsBinaryDefinable L A f ↔
      ∃ t : L.Term (Fin 2),
        ∀ a b : A, t.realize (fun i : Fin 2 ↦ if i = 0 then a else b) = f a b :=
  Iff.rfl

/-- Characterization of `IsBinaryDefinable`. -/
@[simp, grind =]
theorem isBinaryDefinable_iff (f : A → A → A) :
    IsBinaryDefinable L A f ↔
      ∃ t : L.Term (Fin 2),
        ∀ a b : A, t.realize (fun i : Fin 2 ↦ if i = 0 then a else b) = f a b :=
  Iff.rfl

private theorem pairFn_eq_vecCons (a b : A) :
    (fun i : Fin 2 ↦ if i = 0 then a else b) = ![a, b] := by
  funext i
  fin_cases i <;> rfl

/-- Characterization of `IsBinaryDefinable` using two-element vector notation `![a, b]`. -/
theorem isBinaryDefinable_iff_vec (f : A → A → A) :
    IsBinaryDefinable L A f ↔ ∃ t : L.Term (Fin 2), ∀ a b : A, t.realize ![a, b] = f a b := by
  simp only [isBinaryDefinable_iff, pairFn_eq_vecCons]

/-- Unary definability is equivalent to 1-ary definability on `Fin 1 → A`. -/
theorem isUnaryDefinable_iff_isDefinable (g : A → A) :
    IsUnaryDefinable L A g ↔ IsDefinable L A (fun v : Fin 1 → A ↦ g (v 0)) := by
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨θ.relabel (fun _ ↦ (0 : Fin 1)), fun v ↦ ?_⟩
    rw [Term.realize_relabel]
    exact hθ (v 0)
  · rintro ⟨t, ht⟩
    refine ⟨t.relabel (fun _ ↦ ()), fun a ↦ ?_⟩
    rw [Term.realize_relabel]
    have hfun : (fun _ : Unit ↦ a) ∘ (fun _ : Fin 1 ↦ ()) = (fun _ : Fin 1 ↦ a) := rfl
    rw [hfun]
    exact ht (fun _ ↦ a)

/-- Binary definability is equivalent to 2-ary definability on `Fin 2 → A`. -/
theorem isBinaryDefinable_iff_isDefinable (f : A → A → A) :
    IsBinaryDefinable L A f ↔ IsDefinable L A (fun v : Fin 2 → A ↦ f (v 0) (v 1)) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, fun v ↦ ?_⟩
    have hv : v = (fun i : Fin 2 ↦ if i = 0 then v 0 else v 1) := by
      funext i
      fin_cases i <;> rfl
    conv_lhs => rw [hv]
    exact ht (v 0) (v 1)
  · rintro ⟨t, ht⟩
    exact ⟨t, fun a b ↦ ht (fun i : Fin 2 ↦ if i = 0 then a else b)⟩

/-- Every coordinate projection `fun v ↦ v i` is definable. -/
theorem isDefinable_proj {m : ℕ} (i : Fin m) :
    IsDefinable L A (fun v : Fin m → A ↦ v i) :=
  ⟨Term.var i, fun _ ↦ rfl⟩

/-- Every interpreted function symbol `Structure.funMap fn` of `L` is definable. -/
theorem isDefinable_funMap {n : ℕ} (fn : L.Functions n) :
    IsDefinable L A (Structure.funMap (L := L) (M := A) fn) :=
  ⟨fn.term, fun v ↦ Term.realize_function_term v fn⟩

/-- Term-definable operations are closed under composition via term substitution. -/
theorem isDefinable_comp {k m : ℕ} {g : (Fin k → A) → A} {fs : Fin k → (Fin m → A) → A}
    (hg : IsDefinable L A g) (hfs : ∀ i : Fin k, IsDefinable L A (fs i)) :
    IsDefinable L A (fun v : Fin m → A ↦ g (fun i ↦ fs i v)) := by
  classical
  rcases hg with ⟨tg, htg⟩
  choose tf htf using hfs
  refine ⟨tg.subst tf, fun v ↦ ?_⟩
  rw [Term.realize_subst]
  have harg : (fun i ↦ (tf i).realize v) = (fun i ↦ fs i v) := funext fun i ↦ htf i v
  rw [harg, htg]

/-- The identity function `id : A → A` is unary definable. -/
theorem isUnaryDefinable_id : IsUnaryDefinable L A id :=
  ⟨Term.var (), fun _ ↦ rfl⟩

/-- Unary definable functions are closed under composition. -/
theorem isUnaryDefinable_comp {g₁ g₂ : A → A}
    (h₁ : IsUnaryDefinable L A g₁) (h₂ : IsUnaryDefinable L A g₂) :
    IsUnaryDefinable L A (g₁ ∘ g₂) := by
  rcases h₁ with ⟨θ₁, hθ₁⟩
  rcases h₂ with ⟨θ₂, hθ₂⟩
  refine ⟨θ₁.applyUnary θ₂, fun a ↦ ?_⟩
  rw [Term.realize_applyUnary, hθ₂ a, hθ₁]
  rfl

/-- Composing a unary definable function on the outside of an `m`-ary definable function preserves
definability. -/
theorem isDefinable_comp_unary {m : ℕ} {g : A → A} {h : (Fin m → A) → A}
    (hg : IsUnaryDefinable L A g) (hh : IsDefinable L A h) :
    IsDefinable L A (fun v ↦ g (h v)) := by
  rcases hg with ⟨θ, hθ⟩
  rcases hh with ⟨t, ht⟩
  refine ⟨θ.applyUnary t, fun v ↦ ?_⟩
  rw [Term.realize_applyUnary, ht v, hθ]

/-- Composing a binary definable function with two `m`-ary definable functions preserves
definability. -/
theorem isDefinable_comp_binary {m : ℕ} {f : A → A → A} {h₁ h₂ : (Fin m → A) → A}
    (hf : IsBinaryDefinable L A f) (h₁d : IsDefinable L A h₁) (h₂d : IsDefinable L A h₂) :
    IsDefinable L A (fun v ↦ f (h₁ v) (h₂ v)) := by
  rcases (isBinaryDefinable_iff_vec (L := L) (A := A) f).mp hf with ⟨tf, htf⟩
  rcases h₁d with ⟨t₁, ht₁⟩
  rcases h₂d with ⟨t₂, ht₂⟩
  refine ⟨tf.applyBin t₁ t₂, fun v ↦ ?_⟩
  rw [Term.realize_applyBin, ht₁ v, ht₂ v, htf]

/-- Postcomposing a binary definable operation with a unary definable operation yields a binary
definable operation. -/
theorem isBinaryDefinable_comp_unary {g : A → A} {f : A → A → A}
    (hg : IsUnaryDefinable L A g) (hf : IsBinaryDefinable L A f) :
    IsBinaryDefinable L A (fun a b ↦ g (f a b)) := by
  rw [isBinaryDefinable_iff_isDefinable] at hf ⊢
  exact isDefinable_comp_unary hg hf

/-- Precomposing the left and right arguments of a binary definable operation by unary definable
functions yields a binary definable operation. -/
theorem isBinaryDefinable_comp_left_right {f : A → A → A} {g₁ g₂ : A → A}
    (hf : IsBinaryDefinable L A f)
    (h₁ : IsUnaryDefinable L A g₁) (h₂ : IsUnaryDefinable L A g₂) :
    IsBinaryDefinable L A (fun a b ↦ f (g₁ a) (g₂ b)) := by
  rw [isBinaryDefinable_iff_isDefinable]
  exact isDefinable_comp_binary hf
    (isDefinable_comp_unary h₁ (isDefinable_proj 0))
    (isDefinable_comp_unary h₂ (isDefinable_proj 1))

/-- Composing a binary definable operation with two binary definable operations yields a binary
definable operation. -/
theorem isBinaryDefinable_comp {f h₁ h₂ : A → A → A}
    (hf : IsBinaryDefinable L A f)
    (h₁d : IsBinaryDefinable L A h₁) (h₂d : IsBinaryDefinable L A h₂) :
    IsBinaryDefinable L A (fun a b ↦ f (h₁ a b) (h₂ a b)) := by
  rw [isBinaryDefinable_iff_isDefinable] at h₁d h₂d ⊢
  exact isDefinable_comp_binary hf h₁d h₂d

/-- Definitional expansion of `IsFunctionallyComplete`. -/
theorem isFunctionallyComplete_def :
    IsFunctionallyComplete L A ↔
      ∀ m : ℕ, 1 ≤ m → ∀ f : (Fin m → A) → A, IsDefinable L A f :=
  Iff.rfl

/-- Characterization of `IsFunctionallyComplete`. -/
@[simp, grind =]
theorem isFunctionallyComplete_iff :
    IsFunctionallyComplete L A ↔
      ∀ m : ℕ, 1 ≤ m → ∀ f : (Fin m → A) → A, IsDefinable L A f :=
  Iff.rfl

/-- Definitional expansion of `LogicalMatrix.IsFunctionallyComplete`. -/
theorem LogicalMatrix.isFunctionallyComplete_def [Nonempty A] (M : LogicalMatrix L A) :
    M.IsFunctionallyComplete ↔ MatrixLogic.IsFunctionallyComplete L A :=
  Iff.rfl

/-- Characterization of `LogicalMatrix.IsFunctionallyComplete`. -/
@[simp, grind =]
theorem LogicalMatrix.isFunctionallyComplete_iff [Nonempty A] (M : LogicalMatrix L A) :
    M.IsFunctionallyComplete ↔
      ∀ m : ℕ, 1 ≤ m → ∀ f : (Fin m → A) → A, IsDefinable L A f :=
  Iff.rfl

/-- Every unary operation on a functionally complete algebra is unary definable. -/
theorem IsFunctionallyComplete.isUnaryDefinable (hfc : IsFunctionallyComplete L A) (g : A → A) :
    IsUnaryDefinable L A g :=
  (isUnaryDefinable_iff_isDefinable g).mpr (hfc 1 (le_refl 1) (fun v ↦ g (v 0)))

/-- Every binary operation on a functionally complete algebra is binary definable. -/
theorem IsFunctionallyComplete.isBinaryDefinable (hfc : IsFunctionallyComplete L A)
    (f : A → A → A) : IsBinaryDefinable L A f :=
  (isBinaryDefinable_iff_isDefinable f).mpr (hfc 2 (by decide) (fun v ↦ f (v 0) (v 1)))

end DefinabilityLemmas

end Definability

/-! ### Unary Reducibility and Słupecki's Criterion -/

section Slupecki

/-- A binary operation `f : A → A → A` is unary reducible in `(L, A)` if it factors through a
unary definable function of either its first or its second argument. -/
def IsUnaryReducible (L : Language.{u, v}) (A : Type w) [L.Structure A]
    (f : A → A → A) : Prop :=
  ∃ g : A → A, IsUnaryDefinable L A g ∧ ((∀ x y : A, f x y = g x) ∨ (∀ x y : A, f x y = g y))

/-- A binary operation `f : A → A → A` is essentially binary in `(L, A)` if it is not unary
reducible. -/
def IsEssentiallyBinary (L : Language.{u, v}) (A : Type w) [L.Structure A]
    (f : A → A → A) : Prop :=
  ¬ IsUnaryReducible L A f

section SlupeckiLemmas

variable {L : Language.{u, v}} {A : Type w} [L.Structure A]

/-- Definitional expansion of `IsUnaryReducible`. -/
theorem isUnaryReducible_def (f : A → A → A) :
    IsUnaryReducible L A f ↔
      ∃ g : A → A,
        IsUnaryDefinable L A g ∧ ((∀ x y : A, f x y = g x) ∨ (∀ x y : A, f x y = g y)) :=
  Iff.rfl

/-- Characterization of `IsUnaryReducible`. -/
@[simp, grind =]
theorem isUnaryReducible_iff (f : A → A → A) :
    IsUnaryReducible L A f ↔
      ∃ g : A → A,
        IsUnaryDefinable L A g ∧ ((∀ x y : A, f x y = g x) ∨ (∀ x y : A, f x y = g y)) :=
  Iff.rfl

/-- Definitional expansion of `IsEssentiallyBinary`. -/
theorem isEssentiallyBinary_def (f : A → A → A) :
    IsEssentiallyBinary L A f ↔ ¬ IsUnaryReducible L A f :=
  Iff.rfl

/-- Characterization of `IsEssentiallyBinary`. -/
@[simp, grind =]
theorem isEssentiallyBinary_iff (f : A → A → A) :
    IsEssentiallyBinary L A f ↔ ¬ IsUnaryReducible L A f :=
  Iff.rfl

/-- When `f` is binary definable, `IsUnaryReducible L A f` holds iff `f` depends only on one
argument. -/
theorem isUnaryReducible_iff_exists_fun {f : A → A → A} (hf : IsBinaryDefinable L A f) :
    IsUnaryReducible L A f ↔
      ∃ g : A → A, (∀ x y : A, f x y = g x) ∨ (∀ x y : A, f x y = g y) := by
  constructor
  · rintro ⟨g, _, h⟩; exact ⟨g, h⟩
  · rintro ⟨g, hg⟩
    rcases (isBinaryDefinable_iff_vec (L := L) (A := A) f).mp hf with ⟨t, ht⟩
    have hdiag : IsUnaryDefinable L A (fun a ↦ f a a) := by
      refine ⟨t.subst (fun _ ↦ Term.var ()), fun a ↦ ?_⟩
      simp only [Term.realize_subst, Term.realize_var]
      have hvec : (fun _ : Fin 2 ↦ a) = ![a, a] := by funext i; fin_cases i <;> rfl
      rw [hvec, ht a a]
    refine ⟨g, ?_, hg⟩
    rcases hdiag with ⟨θ, hθ⟩
    refine ⟨θ, fun a ↦ ?_⟩
    rw [hθ a]
    rcases hg with hleft | hright
    · exact hleft a a
    · exact hright a a

/-- When `f` is binary definable, `IsEssentiallyBinary L A f` is equivalent to `f` varying in both
arguments. -/
theorem isEssentiallyBinary_iff_of_isBinaryDefinable {f : A → A → A}
    (hf : IsBinaryDefinable L A f) :
    IsEssentiallyBinary L A f ↔
      (∃ x y₁ y₂ : A, f x y₁ ≠ f x y₂) ∧ (∃ x₁ x₂ y : A, f x₁ y ≠ f x₂ y) := by
  rw [isEssentiallyBinary_iff, isUnaryReducible_iff_exists_fun hf]
  constructor
  · intro hnot
    constructor
    · by_contra h1; push Not at h1; exact hnot ⟨fun x ↦ f x x, Or.inl fun x y ↦ h1 x y x⟩
    · by_contra h2; push Not at h2; exact hnot ⟨fun y ↦ f y y, Or.inr fun x y ↦ h2 x y y⟩
  · rintro ⟨⟨x, y₁, y₂, hy⟩, ⟨x₁, x₂, y, hx⟩⟩ ⟨g, hleft | hright⟩
    · exact hy (by rw [hleft x y₁, hleft x y₂])
    · exact hx (by rw [hright x₁ y, hright x₂ y])

private theorem exists_three_distinct_of_card_ge_three [Fintype A]
    (hcard : 3 ≤ Fintype.card A) :
    ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  let e := Fintype.equivFin A
  refine ⟨e.symm ⟨0, by omega⟩, e.symm ⟨1, by omega⟩, e.symm ⟨2, by omega⟩, ?_, ?_, ?_⟩
  · intro h; have := congrArg Fin.val (e.symm.injective h); dsimp at this; omega
  · intro h; have := congrArg Fin.val (e.symm.injective h); dsimp at this; omega
  · intro h; have := congrArg Fin.val (e.symm.injective h); dsimp at this; omega

private theorem card_ge_three_of_three_mem {S : Finset A} {c₀ c₁ c₂ : A}
    (h0 : c₀ ∈ S) (h1 : c₁ ∈ S) (h2 : c₂ ∈ S)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂) : 3 ≤ S.card := by
  classical
  have hsub : ({c₀, c₁, c₂} : Finset A) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard3 : ({c₀, c₁, c₂} : Finset A).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact h12
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> contradiction
  exact hcard3 ▸ Finset.card_le_card hsub

private theorem submatrix_mem [DecidableEq A] (f : A → A → A) (a₁ a₂ b₁ b₂ : A) (p1 p2 : Bool) :
    f (if p1 then a₁ else a₂) (if p2 then b₁ else b₂) ∈ Finset.image
      (fun p : Bool × Bool ↦ f (if p.1 then a₁ else a₂) (if p.2 then b₁ else b₂))
      Finset.univ :=
  Finset.mem_image.mpr ⟨(p1, p2), Finset.mem_univ _, rfl⟩

private theorem exists_submatrix_three_values [Fintype A] [DecidableEq A]
    (hcard : 3 ≤ Fintype.card A) {f : A → A → A}
    (hsurj : Function.Surjective (Function.uncurry f))
    (hess1 : ∃ x y₁ y₂ : A, f x y₁ ≠ f x y₂)
    (hess2 : ∃ x₁ x₂ y : A, f x₁ y ≠ f x₂ y) :
    ∃ a₁ a₂ b₁ b₂ : A,
      3 ≤ (Finset.image
        (fun p : Bool × Bool ↦ f (if p.1 then a₁ else a₂) (if p.2 then b₁ else b₂))
        Finset.univ).card := by
  by_cases hrow : ∃ x₀ : A, 3 ≤ (Finset.image (fun y ↦ f x₀ y) Finset.univ).card
  · rcases hrow with ⟨x₀, hx₀⟩
    rcases hess2 with ⟨x₁, x₂, y₀, hne⟩
    have hx' : ∃ x₃ : A, f x₃ y₀ ≠ f x₀ y₀ := by
      by_cases h1 : f x₁ y₀ = f x₀ y₀
      · exact ⟨x₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
      · exact ⟨x₁, h1⟩
    rcases hx' with ⟨x₃, hx₃⟩
    let S := Finset.image (fun y ↦ f x₀ y) Finset.univ
    have hS3 : 3 ≤ S.card := hx₀
    have hdiff : (S \ {f x₀ y₀, f x₃ y₀}).Nonempty := by
      rw [← Finset.card_pos]
      have hle : (S ∩ {f x₀ y₀, f x₃ y₀}).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
      have hs := (Finset.card_sdiff_add_card_inter S {f x₀ y₀, f x₃ y₀}).symm
      omega
    rcases hdiff with ⟨c₂, hc₂⟩
    rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hc₂
    rcases hc₂ with ⟨⟨y₁, _, hy₁⟩, hnot⟩
    push Not at hnot
    refine ⟨x₀, x₃, y₀, y₁, card_ge_three_of_three_mem
      (submatrix_mem f x₀ x₃ y₀ y₁ true true)
      (submatrix_mem f x₀ x₃ y₀ y₁ false true)
      (submatrix_mem f x₀ x₃ y₀ y₁ true false)
      hx₃.symm (hy₁ ▸ hnot.1.symm) (hy₁ ▸ fun h ↦ hnot.2 h.symm)⟩
  · push Not at hrow
    by_cases hcol : ∃ y₀ : A, 3 ≤ (Finset.image (fun x ↦ f x y₀) Finset.univ).card
    · rcases hcol with ⟨y₀, hy₀⟩
      rcases hess1 with ⟨x₀, y₁, y₂, hne⟩
      have hy' : ∃ y₃ : A, f x₀ y₃ ≠ f x₀ y₀ := by
        by_cases h1 : f x₀ y₁ = f x₀ y₀
        · exact ⟨y₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
        · exact ⟨y₁, h1⟩
      rcases hy' with ⟨y₃, hy₃⟩
      let T := Finset.image (fun x ↦ f x y₀) Finset.univ
      have hT3 : 3 ≤ T.card := hy₀
      have hdiff : (T \ {f x₀ y₀, f x₀ y₃}).Nonempty := by
        rw [← Finset.card_pos]
        have hle : (T ∩ {f x₀ y₀, f x₀ y₃}).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
        have ht := (Finset.card_sdiff_add_card_inter T {f x₀ y₀, f x₀ y₃}).symm
        omega
      rcases hdiff with ⟨c₂, hc₂⟩
      rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hc₂
      rcases hc₂ with ⟨⟨x₁, _, hx₁⟩, hnot⟩
      push Not at hnot
      refine ⟨x₀, x₁, y₀, y₃, card_ge_three_of_three_mem
        (submatrix_mem f x₀ x₁ y₀ y₃ true true)
        (submatrix_mem f x₀ x₁ y₀ y₃ true false)
        (submatrix_mem f x₀ x₁ y₀ y₃ false true)
        hy₃.symm (hx₁ ▸ hnot.1.symm) (hx₁ ▸ fun h ↦ hnot.2 h.symm)⟩
    · push Not at hcol
      obtain ⟨c₀, c₁, c₂, h01, h02, h12⟩ := exists_three_distinct_of_card_ge_three hcard
      obtain ⟨⟨x₀, y₀⟩, hxy0⟩ := hsurj c₀
      obtain ⟨⟨x₁, y₁⟩, hxy1⟩ := hsurj c₁
      obtain ⟨⟨x₂, y₂⟩, hxy2⟩ := hsurj c₂
      change f x₀ y₀ = c₀ at hxy0
      change f x₁ y₁ = c₁ at hxy1
      change f x₂ y₂ = c₂ at hxy2
      by_cases h01_out : f x₀ y₁ ≠ c₀ ∧ f x₀ y₁ ≠ c₁
      · exact ⟨x₀, x₁, y₀, y₁, card_ge_three_of_three_mem
          (hxy0 ▸ submatrix_mem f x₀ x₁ y₀ y₁ true true)
          (hxy1 ▸ submatrix_mem f x₀ x₁ y₀ y₁ false false)
          (submatrix_mem f x₀ x₁ y₀ y₁ true false) h01 h01_out.1.symm h01_out.2.symm⟩
      · by_cases h02_out : f x₀ y₂ ≠ c₀ ∧ f x₀ y₂ ≠ c₂
        · exact ⟨x₀, x₂, y₀, y₂, card_ge_three_of_three_mem
            (hxy0 ▸ submatrix_mem f x₀ x₂ y₀ y₂ true true)
            (hxy2 ▸ submatrix_mem f x₀ x₂ y₀ y₂ false false)
            (submatrix_mem f x₀ x₂ y₀ y₂ true false) h02 h02_out.1.symm h02_out.2.symm⟩
        · push Not at h01_out h02_out
          have h01_mem : f x₀ y₁ = c₀ ∨ f x₀ y₁ = c₁ := by tauto
          have h02_mem : f x₀ y₂ = c₀ ∨ f x₀ y₂ = c₂ := by tauto
          rcases h01_mem with h01_eq | h01_eq <;> rcases h02_mem with h02_eq | h02_eq
          · by_cases h12_out : f x₁ y₂ ≠ c₀ ∧ f x₁ y₂ ≠ c₁
            · exact ⟨x₀, x₁, y₁, y₂, card_ge_three_of_three_mem
                (h01_eq ▸ submatrix_mem f x₀ x₁ y₁ y₂ true true)
                (hxy1 ▸ submatrix_mem f x₀ x₁ y₁ y₂ false true)
                (submatrix_mem f x₀ x₁ y₁ y₂ false false) h01 h12_out.1.symm h12_out.2.symm⟩
            · by_cases h21_out : f x₂ y₁ ≠ c₀ ∧ f x₂ y₁ ≠ c₂
              · exact ⟨x₀, x₂, y₁, y₂, card_ge_three_of_three_mem
                  (h02_eq ▸ submatrix_mem f x₀ x₂ y₁ y₂ true false)
                  (hxy2 ▸ submatrix_mem f x₀ x₂ y₁ y₂ false false)
                  (submatrix_mem f x₀ x₂ y₁ y₂ false true) h02 h21_out.1.symm h21_out.2.symm⟩
              · push Not at h12_out h21_out
                have h12_mem : f x₁ y₂ = c₀ ∨ f x₁ y₂ = c₁ := by tauto
                have h21_mem : f x₂ y₁ = c₀ ∨ f x₂ y₁ = c₂ := by tauto
                rcases h12_mem with h12_eq | h12_eq <;> rcases h21_mem with h21_eq | h21_eq
                · exact ⟨x₁, x₂, y₁, y₂, card_ge_three_of_three_mem
                    (h12_eq ▸ submatrix_mem f x₁ x₂ y₁ y₂ true false)
                    (hxy1 ▸ submatrix_mem f x₁ x₂ y₁ y₂ true true)
                    (hxy2 ▸ submatrix_mem f x₁ x₂ y₁ y₂ false false) h01 h02 h12⟩
                · exact ⟨x₁, x₂, y₁, y₂, card_ge_three_of_three_mem
                    (h12_eq ▸ submatrix_mem f x₁ x₂ y₁ y₂ true false)
                    (hxy1 ▸ submatrix_mem f x₁ x₂ y₁ y₂ true true)
                    (h21_eq ▸ submatrix_mem f x₁ x₂ y₁ y₂ false true) h01 h02 h12⟩
                · exact ⟨x₁, x₂, y₁, y₂, card_ge_three_of_three_mem
                    (h21_eq ▸ submatrix_mem f x₁ x₂ y₁ y₂ false true)
                    (h12_eq ▸ submatrix_mem f x₁ x₂ y₁ y₂ true false)
                    (hxy2 ▸ submatrix_mem f x₁ x₂ y₁ y₂ false false) h01 h02 h12⟩
                · exfalso
                  have hge := card_ge_three_of_three_mem
                    (S := Finset.image (fun x ↦ f x y₁) Finset.univ)
                    (Finset.mem_image.mpr ⟨x₀, Finset.mem_univ _, h01_eq⟩)
                    (Finset.mem_image.mpr ⟨x₁, Finset.mem_univ _, hxy1⟩)
                    (Finset.mem_image.mpr ⟨x₂, Finset.mem_univ _, h21_eq⟩) h01 h02 h12
                  have hcol_y1 : (Finset.image (fun x ↦ f x y₁) Finset.univ).card < 3 := hcol y₁
                  omega
          · exact ⟨x₀, x₁, y₁, y₂, card_ge_three_of_three_mem
              (h01_eq ▸ submatrix_mem f x₀ x₁ y₁ y₂ true true)
              (hxy1 ▸ submatrix_mem f x₀ x₁ y₁ y₂ false true)
              (h02_eq ▸ submatrix_mem f x₀ x₁ y₁ y₂ true false) h01 h02 h12⟩
          · exact ⟨x₀, x₂, y₁, y₂, card_ge_three_of_three_mem
              (h02_eq ▸ submatrix_mem f x₀ x₂ y₁ y₂ true false)
              (h01_eq ▸ submatrix_mem f x₀ x₂ y₁ y₂ true true)
              (hxy2 ▸ submatrix_mem f x₀ x₂ y₁ y₂ false false) h01 h02 h12⟩
          · exfalso
            have hge := card_ge_three_of_three_mem
              (S := Finset.image (fun y ↦ f x₀ y) Finset.univ)
              (Finset.mem_image.mpr ⟨y₀, Finset.mem_univ _, hxy0⟩)
              (Finset.mem_image.mpr ⟨y₁, Finset.mem_univ _, h01_eq⟩)
              (Finset.mem_image.mpr ⟨y₂, Finset.mem_univ _, h02_eq⟩) h01 h02 h12
            have hrow_x0 : (Finset.image (fun y ↦ f x₀ y) Finset.univ).card < 3 := hrow x₀
            omega

private theorem exists_unique_cell_in_submatrix [DecidableEq A] {f : A → A → A}
    {a₁ a₂ b₁ b₂ : A}
    (h3 : 3 ≤ (Finset.image
      (fun p : Bool × Bool ↦ f (if p.1 then a₁ else a₂) (if p.2 then b₁ else b₂))
      Finset.univ).card) :
    ∃ a₁' a₂' b₁' b₂' : A,
      f a₁' b₁' ≠ f a₁' b₂' ∧ f a₁' b₁' ≠ f a₂' b₁' ∧ f a₁' b₁' ≠ f a₂' b₂' := by
  let g : Bool × Bool → A := fun p ↦ f (if p.1 then a₁ else a₂) (if p.2 then b₁ else b₂)
  have hex : ∃ p : Bool × Bool, ∀ q : Bool × Bool, q ≠ p → g q ≠ g p := by
    by_contra hnot
    push Not at hnot
    have hcard_le : ∀ z ∈ Finset.image g Finset.univ,
        2 ≤ (Finset.univ.filter fun p ↦ g p = z).card := by
      intro z hz
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨q, hqp, hgq⟩ := hnot p
      have hsub : ({p, q} : Finset (Bool × Bool)) ⊆ Finset.univ.filter (fun r ↦ g r = g p) := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hr with rfl | rfl <;> [rfl; exact hgq]
      have h2 : ({p, q} : Finset (Bool × Bool)).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hqp.symm]), Finset.card_singleton]
      exact h2 ▸ Finset.card_le_card hsub
    have hsum : (Finset.univ : Finset (Bool × Bool)).card =
        ∑ z ∈ Finset.image g Finset.univ, (Finset.univ.filter fun p ↦ g p = z).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          true_and, true_iff]
        exact ⟨g p, ⟨p, rfl⟩, rfl⟩
      · intro z₁ _ z₂ _ hne
        exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          exact hne (hp1.symm.trans hp2)
    have hge := Finset.sum_le_sum hcard_le
    rw [Finset.sum_const, smul_eq_mul, ← hsum] at hge
    have h4 : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
    change 3 ≤ (Finset.image g Finset.univ).card at h3
    omega
  rcases hex with ⟨⟨p1, p2⟩, hp⟩
  refine ⟨if p1 then a₁ else a₂, if !p1 then a₁ else a₂,
    if p2 then b₁ else b₂, if !p2 then b₁ else b₂, ?_, ?_, ?_⟩
  · have hq := hp (p1, !p2) (by cases p1 <;> cases p2 <;> decide)
    exact fun heq ↦ hq (by simpa [g] using heq.symm)
  · have hq := hp (!p1, p2) (by cases p1 <;> cases p2 <;> decide)
    exact fun heq ↦ hq (by simpa [g] using heq.symm)
  · have hq := hp (!p1, !p2) (by cases p1 <;> cases p2 <;> decide)
    exact fun heq ↦ hq (by simpa [g] using heq.symm)

private theorem isDefinable_eq_indicator [DecidableEq A]
    {andOp : A → A → A} (hand : IsBinaryDefinable L A andOp)
    {e₀ e₁ : A}
    (hand_11 : andOp e₁ e₁ = e₁) (hand_10 : andOp e₁ e₀ = e₀)
    (hand_01 : ∀ x, x = e₀ ∨ x = e₁ → andOp e₀ x = e₀)
    (hdelta : ∀ a : A, IsUnaryDefinable L A (fun b ↦ if a = b then e₁ else e₀))
    (hconst1 : IsUnaryDefinable L A (fun _ ↦ e₁))
    {m : ℕ} (hm : 1 ≤ m) (w : Fin m → A) :
    IsDefinable L A (fun v : Fin m → A ↦ if w = v then e₁ else e₀) := by
  let δ : Fin m → A → A := fun i x ↦ if w i = x then e₁ else e₀
  let foldFn : List (Fin m) → (Fin m → A) → A :=
    fun l v ↦ l.foldr (fun i acc ↦ andOp (δ i (v i)) acc) e₁
  have hfold_def : ∀ l : List (Fin m), IsDefinable L A (foldFn l) := by
    intro l
    induction l with
    | nil => exact isDefinable_comp_unary hconst1 (isDefinable_proj ⟨0, hm⟩)
    | cons i tl ih =>
      exact isDefinable_comp_binary hand (isDefinable_comp_unary (hdelta (w i))
        (isDefinable_proj i)) ih
  have hfold_val : ∀ (l : List (Fin m)) (v : Fin m → A),
      foldFn l v = if ∀ i ∈ l, w i = v i then e₁ else e₀ := by
    intro l v
    induction l with
    | nil => simp [foldFn]
    | cons i tl ih =>
      change andOp (δ i (v i)) (foldFn tl v) = _
      rw [ih]
      by_cases hi : w i = v i
      · have hδ' : δ i (v i) = e₁ := by simp [δ, hi]
        rw [hδ']
        by_cases htl : ∀ j ∈ tl, w j = v j
        · have hall : ∀ j ∈ i :: tl, w j = v j := fun j hj ↦
            (List.mem_cons.mp hj).elim (fun h ↦ h ▸ hi) (htl j)
          rw [ite_eq_left_of_eq_true _ _ (eq_true htl),
            ite_eq_left_of_eq_true _ _ (eq_true hall), hand_11]
        · have hnall : ¬ ∀ j ∈ i :: tl, w j = v j :=
            fun h ↦ htl fun j hj ↦ h j (List.mem_cons_of_mem i hj)
          rw [ite_eq_right_of_eq_false _ _ (eq_false htl),
            ite_eq_right_of_eq_false _ _ (eq_false hnall), hand_10]
      · have hδ' : δ i (v i) = e₀ := by simp [δ, hi]
        rw [hδ']
        have hnall : ¬ ∀ j ∈ i :: tl, w j = v j := fun h ↦ hi (h i List.mem_cons_self)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnall)]
        split_ifs
        · exact hand_01 _ (Or.inr rfl)
        · exact hand_01 _ (Or.inl rfl)
  have heq : (fun v : Fin m → A ↦ if w = v then e₁ else e₀) = foldFn (List.finRange m) := by
    funext v
    rw [hfold_val]
    have hiff : (∀ i ∈ List.finRange m, w i = v i) ↔ w = v := by
      constructor
      · intro h; funext i; exact h i (List.mem_finRange i)
      · intro h i _; rw [h]
    by_cases hwv : w = v
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hwv),
        ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hwv))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hwv),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hwv (hiff.mp h))]
  rw [heq]
  exact hfold_def (List.finRange m)

private theorem isDefinable_foldr_or [DecidableEq A]
    {orOp : A → A → A} (hor : IsBinaryDefinable L A orOp)
    {bot : A} (hconst_bot : IsUnaryDefinable L A (fun _ ↦ bot))
    {m : ℕ} (hm : 1 ≤ m) {f : (Fin m → A) → A}
    {P : A → Prop} (hP_bot : P bot) (hP_f : ∀ v, P (f v))
    (hor_bot : ∀ x, P x → orOp x bot = x ∧ orOp bot x = x)
    {term : (Fin m → A) → (Fin m → A) → A}
    (hterm_def : ∀ w : Fin m → A, IsDefinable L A (term w))
    (hterm_hit : ∀ v : Fin m → A, term v v = f v)
    (hterm_miss : ∀ w v : Fin m → A, w ≠ v → term w v = bot)
    (l : List (Fin m → A)) (hnd : l.Nodup) :
    IsDefinable L A (fun v : Fin m → A ↦ l.foldr (fun w acc ↦ orOp (term w v) acc) bot) ∧
      ∀ v : Fin m → A,
        l.foldr (fun w acc ↦ orOp (term w v) acc) bot = if v ∈ l then f v else bot := by
  induction l with
  | nil =>
    refine ⟨isDefinable_comp_unary hconst_bot (isDefinable_proj ⟨0, hm⟩), fun v ↦ by simp⟩
  | cons w tl ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨ih_def, ih_val⟩ := ih hnd.2
    refine ⟨isDefinable_comp_binary hor (hterm_def w) ih_def, fun v ↦ ?_⟩
    simp only [List.foldr_cons, ih_val]
    by_cases hvw : v = w
    · subst hvw
      have hvtl : v ∉ tl := hnd.1
      have hmem : v ∈ v :: tl := List.mem_cons_self
      simp only [hterm_hit v, hvtl, hmem, ↓reduceIte, (hor_bot (f v) (hP_f v)).1]
    · have hwv : w ≠ v := Ne.symm hvw
      rw [hterm_miss w v hwv]
      by_cases hvtl : v ∈ tl
      · have hmem : v ∈ w :: tl := List.mem_cons_of_mem w hvtl
        simp only [hvtl, hmem, ↓reduceIte, (hor_bot (f v) (hP_f v)).2]
      · have hnmem : v ∉ w :: tl := fun h ↦ (List.mem_cons.mp h).elim hvw hvtl
        simp only [hvtl, hnmem, ↓reduceIte, (hor_bot bot hP_bot).2]

private theorem slupecki_base_two [Fintype A] [DecidableEq A]
    (hcard : 3 ≤ Fintype.card A)
    (hunary : ∀ g : A → A, IsUnaryDefinable L A g)
    {f : A → A → A} (hf_bin : IsBinaryDefinable L A f)
    {a₁ a₂ b₁ b₂ : A}
    (h3 : 3 ≤ (Finset.image
      (fun p : Bool × Bool ↦ f (if p.1 then a₁ else a₂) (if p.2 then b₁ else b₂))
      Finset.univ).card)
    {m : ℕ} (hm : 1 ≤ m) {h : (Fin m → A) → A}
    (hcard_im : (Finset.univ.image h).card ≤ 2) :
    IsDefinable L A h := by
  obtain ⟨a₁', a₂', b₁', b₂', hne1, hne2, hne3⟩ := exists_unique_cell_in_submatrix h3
  have hneA : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have him_ne : (Finset.univ.image h).Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  have hcov : ∃ c₀ c₁ : A, ∀ v : Fin m → A, h v = c₀ ∨ h v = c₁ := by
    rcases Nat.lt_or_eq_of_le hcard_im with hlt | heq2
    · have h1 : (Finset.univ.image h).card = 1 := by
        have hpos := Finset.card_pos.mpr him_ne; omega
      obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp h1
      refine ⟨c₀, c₀, fun v ↦ Or.inl ?_⟩
      have hv : h v ∈ Finset.univ.image h := Finset.mem_image_of_mem h (Finset.mem_univ v)
      rw [hc₀, Finset.mem_singleton] at hv
      exact hv
    · obtain ⟨c₀, c₁, _, hc⟩ := Finset.card_eq_two.mp heq2
      refine ⟨c₀, c₁, fun v ↦ ?_⟩
      have hv : h v ∈ Finset.univ.image h := Finset.mem_image_of_mem h (Finset.mem_univ v)
      rw [hc, Finset.mem_insert, Finset.mem_singleton] at hv
      exact hv
  rcases hcov with ⟨c₀, c₁, hc⟩
  by_cases hc_eq : c₀ = c₁
  · have hconst : h = fun _ ↦ c₀ := by
      funext v
      rcases hc v with h0 | h1
      · exact h0
      · exact h1.trans hc_eq.symm
    rw [hconst]
    exact isDefinable_comp_unary (hunary (fun _ ↦ c₀)) (isDefinable_proj ⟨0, hm⟩)
  · let g₁ : A → A := fun x ↦ if x = c₁ then a₁' else a₂'
    let g₂ : A → A := fun y ↦ if y = c₁ then b₁' else b₂'
    let z₁ := f a₁' b₁'
    let u : A → A := fun z ↦ if z = z₁ then c₁ else c₀
    let andOp : A → A → A := fun x y ↦ u (f (g₁ x) (g₂ y))
    have hand_def : IsBinaryDefinable L A andOp :=
      isBinaryDefinable_comp_unary (hunary u)
        (isBinaryDefinable_comp_left_right hf_bin (hunary g₁) (hunary g₂))
    have h11 : andOp c₁ c₁ = c₁ := by simp [andOp, g₁, g₂, u, z₁]
    have h10 : andOp c₁ c₀ = c₀ := by simp [andOp, g₁, g₂, u, hc_eq, z₁, hne1.symm]
    have h01 : andOp c₀ c₁ = c₀ := by simp [andOp, g₁, g₂, u, hc_eq, z₁, hne2.symm]
    have h00 : andOp c₀ c₀ = c₀ := by simp [andOp, g₁, g₂, u, hc_eq, z₁, hne3.symm]
    let neg : A → A := fun x ↦ if x = c₁ then c₀ else c₁
    let orOp : A → A → A := fun x y ↦ neg (andOp (neg x) (neg y))
    have hor_def : IsBinaryDefinable L A orOp :=
      isBinaryDefinable_comp_unary (hunary neg)
        (isBinaryDefinable_comp_left_right hand_def (hunary neg) (hunary neg))
    have hneg1 : neg c₁ = c₀ := by simp [neg]
    have hneg0 : neg c₀ = c₁ := by simp [neg, hc_eq]
    have hor11 : orOp c₁ c₁ = c₁ := by simp [orOp, hneg1, h00, hneg0]
    have hor10 : orOp c₁ c₀ = c₁ := by simp [orOp, hneg1, hneg0, h01]
    have hor01 : orOp c₀ c₁ = c₁ := by simp [orOp, hneg1, hneg0, h10]
    have hor00 : orOp c₀ c₀ = c₀ := by simp [orOp, hneg0, h11, hneg1]
    let ind : (Fin m → A) → (Fin m → A) → A := fun w v ↦ if w = v then c₁ else c₀
    have hind_def : ∀ w : Fin m → A, IsDefinable L A (ind w) := fun w ↦
      isDefinable_eq_indicator hand_def h11 h10
        (fun x hx ↦ by rcases hx with rfl | rfl <;> assumption)
        (fun a ↦ hunary _) (hunary _) hm w
    let S : Finset (Fin m → A) := Finset.univ.filter fun w ↦ h w = c₁
    have hd := isDefinable_foldr_or hor_def (hunary _) hm (f := fun _ ↦ c₁)
      (P := fun x ↦ x = c₀ ∨ x = c₁) (Or.inl rfl) (fun _ ↦ Or.inr rfl)
      (fun x hx ↦ by
        rcases hx with rfl | rfl
        · exact ⟨hor00, hor00⟩
        · exact ⟨hor10, hor01⟩)
      hind_def (fun v ↦ by simp [ind]) (fun w v hwv ↦ by simp [ind, hwv])
      S.toList (Finset.nodup_toList S)
    have heq_h : h = fun v ↦ S.toList.foldr (fun w acc ↦ orOp (ind w v) acc) c₀ := by
      funext v
      rw [hd.2 v]
      simp only [Finset.mem_toList, S, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hv
      · exact hv
      · rcases hc v with hv0 | hv1
        · exact hv0
        · exact absurd hv1 hv
    rw [heq_h]
    exact hd.1

private theorem slupecki_induction_claim [Fintype A] [DecidableEq A]
    (hcard : 3 ≤ Fintype.card A)
    (hunary : ∀ g : A → A, IsUnaryDefinable L A g)
    {f : A → A → A} (hf_bin : IsBinaryDefinable L A f)
    (hf_surj : Function.Surjective (Function.uncurry f))
    {a₁ a₂ b₁ b₂ : A}
    (h3 : 3 ≤ (Finset.image
      (fun p : Bool × Bool ↦ f (if p.1 then a₁ else a₂) (if p.2 then b₁ else b₂))
      Finset.univ).card) :
    ∀ k : ℕ, 2 ≤ k → k ≤ Fintype.card A →
      (∀ {m : ℕ}, 1 ≤ m → ∀ h : (Fin m → A) → A,
        (Finset.univ.image h).card ≤ k → IsDefinable L A h) ∧
      (k < Fintype.card A →
        ∃ Ak Bk : Finset A, Ak.card ≤ k ∧ Bk.card ≤ k ∧
          k + 1 ≤ (Finset.image (Function.uncurry f) (Ak ×ˢ Bk)).card) := by
  intro k hk2 hk_le
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk2 with heq2 | hgt2
    · have hk1 : k = 1 := by omega
      subst hk1
      constructor
      · intro m hm h hcard_im
        exact slupecki_base_two hcard hunary hf_bin h3 hm hcard_im
      · intro _
        refine ⟨{a₁, a₂}, {b₁, b₂}, Finset.card_le_two, Finset.card_le_two, ?_⟩
        refine h3.trans (Finset.card_le_card ?_)
        intro z hz
        obtain ⟨⟨p1, p2⟩, _, rfl⟩ := Finset.mem_image.mp hz
        refine Finset.mem_image.mpr ⟨(if p1 then a₁ else a₂, if p2 then b₁ else b₂), ?_, rfl⟩
        rw [Finset.mem_product]
        constructor <;> split_ifs <;> simp
    · have hk_ge2 : 2 ≤ k := by omega
      have hk_lt : k < Fintype.card A := by omega
      obtain ⟨ih_def, ih_sets⟩ := ih hk_ge2 (Nat.le_of_lt hk_lt)
      obtain ⟨Ak, Bk, hAk, hBk, hIk⟩ := ih_sets hk_lt
      let I := Finset.image (Function.uncurry f) (Ak ×ˢ Bk)
      constructor
      · intro m hm h hcard_im
        let H := Finset.univ.image h
        have hHI : H.card ≤ I.card := hcard_im.trans hIk
        let eH := Fintype.equivFin {x // x ∈ H}
        let eI := Fintype.equivFin {y // y ∈ I}
        let ι : {x // x ∈ H} → {y // y ∈ I} := fun x ↦
          eI.symm (Fin.castLE (by simpa only [Fintype.card_coe] using hHI) (eH x))
        have hι_inj : Function.Injective ι := by
          intro x₁ x₂ hx
          apply eH.injective
          apply Fin.castLE_injective
          exact eI.symm.injective hx
        have hI_ex : ∀ y : {z // z ∈ I}, ∃ p : A × A, p ∈ Ak ×ˢ Bk ∧ f p.1 p.2 = y.val := by
          rintro ⟨z, hz⟩
          obtain ⟨⟨a, b⟩, hab, hfab⟩ := Finset.mem_image.mp hz
          exact ⟨(a, b), hab, hfab⟩
        let pick : {z // z ∈ I} → A × A := fun y ↦ Classical.choose (hI_ex y)
        have hpick_mem : ∀ y, pick y ∈ Ak ×ˢ Bk := fun y ↦ (Classical.choose_spec (hI_ex y)).1
        have hpick_eq : ∀ y, f (pick y).1 (pick y).2 = y.val :=
          fun y ↦ (Classical.choose_spec (hI_ex y)).2
        let h₁ : (Fin m → A) → A :=
          fun v ↦ (pick (ι ⟨h v, Finset.mem_image_of_mem h (Finset.mem_univ v)⟩)).1
        let h₂ : (Fin m → A) → A :=
          fun v ↦ (pick (ι ⟨h v, Finset.mem_image_of_mem h (Finset.mem_univ v)⟩)).2
        have hh1_sub : Finset.univ.image h₁ ⊆ Ak := by
          intro z hz
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
          exact (Finset.mem_product.mp (hpick_mem _)).1
        have hh2_sub : Finset.univ.image h₂ ⊆ Bk := by
          intro z hz
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
          exact (Finset.mem_product.mp (hpick_mem _)).2
        have hh1_def := ih_def hm h₁ ((Finset.card_le_card hh1_sub).trans hAk)
        have hh2_def := ih_def hm h₂ ((Finset.card_le_card hh2_sub).trans hBk)
        let u : A → A := fun z ↦
          if hz : ∃ x : {x // x ∈ H}, (ι x).val = z then (Classical.choose hz).val else z
        have heq_h : h = fun v ↦ u (f (h₁ v) (h₂ v)) := by
          funext v
          let xv : {x // x ∈ H} := ⟨h v, Finset.mem_image_of_mem h (Finset.mem_univ v)⟩
          have hf12 : f (h₁ v) (h₂ v) = (ι xv).val := hpick_eq (ι xv)
          rw [hf12]
          have hex : ∃ x : {x // x ∈ H}, (ι x).val = (ι xv).val := ⟨xv, rfl⟩
          have hu : u (ι xv).val = (Classical.choose hex).val := by
            simp only [u, hex, ↓reduceDIte]
          rw [hu]
          have hspec : (ι (Classical.choose hex)).val = (ι xv).val := Classical.choose_spec hex
          exact (congrArg Subtype.val (hι_inj (Subtype.ext hspec))).symm
        rw [heq_h]
        exact isDefinable_comp_unary (hunary u) (isDefinable_comp_binary hf_bin hh1_def hh2_def)
      · intro hk1_lt
        by_cases hI2 : k + 2 ≤ I.card
        · exact ⟨Ak, Bk, hAk.trans (Nat.le_succ k), hBk.trans (Nat.le_succ k), hI2⟩
        · have hnot_sub : ¬ (Finset.univ ⊆ I) := by
            intro hsub
            have hle_univ : Fintype.card A ≤ I.card := by
              simpa only [Finset.card_univ] using Finset.card_le_card hsub
            have hI_lt : I.card < k + 2 := by omega
            omega
          obtain ⟨c, _, hcI⟩ := Finset.not_subset.mp hnot_sub
          obtain ⟨⟨a', b'⟩, hfab⟩ := hf_surj c
          change f a' b' = c at hfab
          refine ⟨insert a' Ak, insert b' Bk, ?_, ?_, ?_⟩
          · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hAk)
          · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hBk)
          · have hsub_ins : insert c I ⊆
                Finset.image (Function.uncurry f) (insert a' Ak ×ˢ insert b' Bk) := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hzI
              · exact Finset.mem_image.mpr ⟨(a', b'),
                  Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩,
                  hfab⟩
              · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hzI
                rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
                exact Finset.mem_image.mpr ⟨(a, b),
                  Finset.mem_product.mpr
                    ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb⟩, rfl⟩
            have hle_ins : (insert c I).card ≤
                (Finset.image (Function.uncurry f) (insert a' Ak ×ˢ insert b' Bk)).card :=
              Finset.card_le_card hsub_ins
            have hcard_ins : (insert c I).card = I.card + 1 := Finset.card_insert_of_notMem hcI
            have hIk' : k + 1 ≤ I.card := hIk
            change k + 1 + 1 ≤
              (Finset.image (Function.uncurry f) (insert a' Ak ×ˢ insert b' Bk)).card
            omega

/-- **Słupecki's Criterion**: Over a finite carrier `A` with `3 ≤ Fintype.card A`, an
`L`-structure `A` is functionally complete iff every unary function `A → A` is term-definable
and there exists a binary definable, surjective, essentially binary operation `f : A → A → A`. -/
theorem slupecki_isFunctionallyComplete_iff [Fintype A] (hcard : 3 ≤ Fintype.card A) :
    IsFunctionallyComplete L A ↔
      (∀ g : A → A, IsUnaryDefinable L A g) ∧
        ∃ f : A → A → A,
          IsBinaryDefinable L A f ∧ Function.Surjective (Function.uncurry f) ∧
            IsEssentiallyBinary L A f := by
  classical
  constructor
  · intro hfc
    refine ⟨fun g ↦ hfc.isUnaryDefinable g, ?_⟩
    obtain ⟨e₀, e₁, e₂, h01, h02, h12⟩ := exists_three_distinct_of_card_ge_three hcard
    let f : A → A → A := fun x y ↦ if x = e₀ then y else x
    refine ⟨f, hfc.isBinaryDefinable f, ?_, ?_⟩
    · intro z
      exact ⟨(e₀, z), by simp [f]⟩
    · intro hred
      rcases hred with ⟨g, _, hleft | hright⟩
      · have he0 : e₀ = f e₀ e₀ := by simp [f]
        have he1 : e₁ = f e₀ e₁ := by simp [f]
        have heq : e₀ = e₁ := by rw [he0, hleft e₀ e₀, ← hleft e₀ e₁, ← he1]
        exact h01 heq
      · have he1 : e₁ = f e₁ e₀ := by simp [f, h01.symm]
        have he2 : e₂ = f e₂ e₀ := by simp [f, h02.symm]
        have heq : e₁ = e₂ := by rw [he1, hright e₁ e₀, ← hright e₂ e₀, ← he2]
        exact h12 heq
  · rintro ⟨hunary, f, hf_bin, hf_surj, hf_ess⟩
    have hess := (isEssentiallyBinary_iff_of_isBinaryDefinable hf_bin).mp hf_ess
    obtain ⟨a₁, a₂, b₁, b₂, h3⟩ := exists_submatrix_three_values hcard hf_surj hess.1 hess.2
    intro m hm h
    exact (slupecki_induction_claim hcard hunary hf_bin hf_surj h3
      (Fintype.card A) (by omega) (le_refl _)).1 hm h (Finset.card_le_univ _)

/-- Słupecki's criterion restated for a finite logical matrix `M` with `3 ≤ Fintype.card A`. -/
theorem LogicalMatrix.isFunctionallyComplete_iff_slupecki [Fintype A] [Nonempty A]
    (M : LogicalMatrix L A) (hcard : 3 ≤ Fintype.card A) :
    M.IsFunctionallyComplete ↔
      (∀ g : A → A, IsUnaryDefinable L A g) ∧
        ∃ f : A → A → A,
          IsBinaryDefinable L A f ∧ Function.Surjective (Function.uncurry f) ∧
            IsEssentiallyBinary L A f :=
  (M.isFunctionallyComplete_def).trans (slupecki_isFunctionallyComplete_iff hcard)

end SlupeckiLemmas

end Slupecki

/-! ### Bounded `0-1` Algebra Functional Completeness Criterion -/

section BoundedAlgebra

variable {L : Language.{u, v}} {A : Type w} [L.Structure A]

/-- **Bounded `0-1` Algebra Functional Completeness Criterion**: Over a finite carrier `A` equipped
with elements `top, bot : A` and binary definable operations `andOp`, `orOp` where `top` is a
two-sided identity for `andOp`, `bot` is a two-sided zero for `andOp`, and `bot` is a two-sided
identity for `orOp`, `(L, A)` is functionally complete iff every singleton indicator
`fun b ↦ if a = b then top else bot` and every constant function `fun _ ↦ a` is unary
definable (automatically covering the degenerate one-element case `top = bot`). -/
theorem isFunctionallyComplete_iff_delta_const [Finite A] [DecidableEq A]
    (top bot : A) (andOp orOp : A → A → A)
    (hand : IsBinaryDefinable L A andOp) (hor : IsBinaryDefinable L A orOp)
    (hand_top : ∀ x : A, andOp x top = x ∧ andOp top x = x)
    (hand_bot : ∀ x : A, andOp x bot = bot ∧ andOp bot x = bot)
    (hor_bot : ∀ x : A, orOp x bot = x ∧ orOp bot x = x) :
    IsFunctionallyComplete L A ↔
      (∀ a : A, IsUnaryDefinable L A (fun b ↦ if a = b then top else bot)) ∧
        (∀ a : A, IsUnaryDefinable L A (fun _ ↦ a)) := by
  have hft : Fintype A := Fintype.ofFinite A
  constructor
  · intro hfc
    exact ⟨fun a ↦ hfc.isUnaryDefinable _, fun a ↦ hfc.isUnaryDefinable _⟩
  · rintro ⟨hdelta, hconst⟩ m hm f
    let term : (Fin m → A) → (Fin m → A) → A :=
      fun w v ↦ andOp (f w) (if w = v then top else bot)
    have hterm_def : ∀ w : Fin m → A, IsDefinable L A (term w) := fun w ↦ by
      have hind := isDefinable_eq_indicator hand (hand_top top).1 (hand_bot top).1
        (fun x _ ↦ (hand_bot x).2) hdelta (hconst top) hm w
      exact isDefinable_comp_binary hand
        (isDefinable_comp_unary (hconst (f w)) (isDefinable_proj ⟨0, hm⟩)) hind
    have hd := isDefinable_foldr_or hor (hconst bot) hm (f := f)
      (P := fun _ ↦ True) trivial (fun _ ↦ trivial) (fun x _ ↦ hor_bot x)
      hterm_def (fun v ↦ by simp [term, (hand_top _).1])
      (fun w v hwv ↦ by simp [term, hwv, (hand_bot _).1])
      (Finset.univ : Finset (Fin m → A)).toList (Finset.nodup_toList _)
    have heq : f = fun v ↦
        (Finset.univ : Finset (Fin m → A)).toList.foldr
          (fun w acc ↦ orOp (term w v) acc) bot := by
      funext v
      rw [hd.2 v]
      simp only [Finset.mem_toList, Finset.mem_univ, ite_true]
    rw [heq]
    exact hd.1

end BoundedAlgebra

/-! ### Definitional Completeness, Structural Extensions, Post Completeness, and Tokarz's Theorem -/

section PostCompleteness

/-- A `SetFmlaRelation L P` is definitionally complete if it coincides with the semantic
consequence relation of some functionally complete logical matrix over `L`. -/
def IsDefinitionallyComplete {L : Language.{u, v}} {P : Type w}
    (R : SetFmlaRelation L P) : Prop :=
  ∃ (A : Type w') (_ : L.Structure A) (_ : Nonempty A) (M : LogicalMatrix L A),
    M.IsFunctionallyComplete ∧ ∀ Γ φ, R Γ φ ↔ M.setFmlaRel P Γ φ

/-- Definitional expansion of `IsDefinitionallyComplete`. -/
theorem isDefinitionallyComplete_def {L : Language.{u, v}} {P : Type w}
    (R : SetFmlaRelation L P) :
    IsDefinitionallyComplete.{u, v, w, w'} R ↔
      ∃ (A : Type w') (_ : L.Structure A) (_ : Nonempty A) (M : LogicalMatrix L A),
        M.IsFunctionallyComplete ∧ ∀ Γ φ, R Γ φ ↔ M.setFmlaRel P Γ φ :=
  Iff.rfl

/-- Characterization of `IsDefinitionallyComplete`. -/
@[simp, grind =]
theorem isDefinitionallyComplete_iff {L : Language.{u, v}} {P : Type w}
    (R : SetFmlaRelation L P) :
    IsDefinitionallyComplete.{u, v, w, w'} R ↔
      ∃ (A : Type w') (_ : L.Structure A) (_ : Nonempty A) (M : LogicalMatrix L A),
        M.IsFunctionallyComplete ∧ ∀ Γ φ, R Γ φ ↔ M.setFmlaRel P Γ φ :=
  Iff.rfl

/-- The structural extension `extendAxiom R A` obtained by adjoining all substitution instances
`Set.range A.subst` of a schema formula `A : L.Term P` to the premises of `R`. -/
def extendAxiom {L : Language.{u, v}} {P : Type w} (R : SetFmlaRelation L P)
    (A : L.Term P) : SetFmlaRelation L P :=
  fun Γ φ ↦ R (Γ ∪ Set.range A.subst) φ

/-- Definitional expansion of `extendAxiom`. -/
theorem extendAxiom_def {L : Language.{u, v}} {P : Type w} (R : SetFmlaRelation L P)
    (A : L.Term P) (Γ : Set (L.Term P)) (φ : L.Term P) :
    extendAxiom R A Γ φ ↔ R (Γ ∪ Set.range A.subst) φ :=
  Iff.rfl

/-- Characterization of `extendAxiom`. -/
@[simp, grind =]
theorem extendAxiom_iff {L : Language.{u, v}} {P : Type w} (R : SetFmlaRelation L P)
    (A : L.Term P) (Γ : Set (L.Term P)) (φ : L.Term P) :
    extendAxiom R A Γ φ ↔ R (Γ ∪ Set.range A.subst) φ :=
  Iff.rfl

/-- Extending a Tarskian `SetFmlaLogic` by a substitution-closed axiom schema `A` yields a
Tarskian `SetFmlaLogic`. -/
instance isSetFmlaLogic_extendAxiom {L : Language.{u, v}} {P : Type w}
    (R : SetFmlaRelation L P) [IsSetFmlaLogic R] (A : L.Term P) :
    IsSetFmlaLogic (extendAxiom R A) where
  refl _ _ h := IsSetFmlaLogic.refl (R := R) (Or.inl h)
  mono _ _ _ h hsub := IsSetFmlaLogic.mono (R := R) h (Set.union_subset_union_left _ hsub)
  trans {Γ Δ φ} hΔ hΓ := by
    refine IsSetFmlaLogic.trans (R := R) hΔ fun ψ hψ ↦ ?_
    rcases hψ with hψΔ | hψA
    · exact hΓ ψ hψΔ
    · exact IsSetFmlaLogic.refl (R := R) (Or.inr hψA)
  subst_invariance Γ φ σ h := by
    have hs := IsSetFmlaLogic.subst_invariance (R := R) σ h
    refine IsSetFmlaLogic.mono (R := R) hs ?_
    rintro _ ⟨ψ, hψΓ | ⟨τ, rfl⟩, rfl⟩
    · exact Or.inl ⟨ψ, hψΓ, rfl⟩
    · refine Or.inr ⟨fun p ↦ (τ p).subst σ, ?_⟩
      simp only [Term.subst_subst]
  finitary Γ φ h := by
    classical
    obtain ⟨Δ₀, hΔ₀, hR⟩ := IsSetFmlaLogic.finitary (R := R) h
    refine ⟨Δ₀.filter (· ∈ Γ), fun ψ hψ ↦ ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter] at hψ
      exact hψ.2
    · refine IsSetFmlaLogic.mono (R := R) hR fun ψ hψ ↦ ?_
      rcases hΔ₀ hψ with hΓ | hA
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hψ, hΓ⟩))
      · exact Or.inr hA

/-- `extendAxiom R A` is the least `SetFmlaLogic` extending `R` and validating `A`. -/
theorem extendAxiom_minimal {L : Language.{u, v}} {P : Type w}
    {R R' : SetFmlaRelation L P} [IsSetFmlaLogic R'] {A : L.Term P}
    (hsub : R ≤ R') (hA : R' ∅ A) : extendAxiom R A ≤ R' := by
  intro Γ φ h
  have h' : R' (Γ ∪ Set.range A.subst) φ := hsub (Γ ∪ Set.range A.subst) φ h
  refine IsSetFmlaLogic.trans h' fun ψ hψ ↦ ?_
  rcases hψ with hψΓ | ⟨σ, rfl⟩
  · exact IsSetFmlaLogic.refl hψΓ
  · have hσ := IsSetFmlaLogic.subst_invariance σ hA
    rw [Set.image_empty] at hσ
    exact IsSetFmlaLogic.mono hσ (Set.empty_subset _)

/-- A `SetFmlaRelation` `R` is Post complete (structurally maximal) if adjoining any non-theorem
`A` as an axiom schema makes every formula `B` derivable from the empty premise set. -/
def IsPostComplete {L : Language.{u, v}} {P : Type w} (R : SetFmlaRelation L P) : Prop :=
  ∀ A : L.Term P, ¬ R ∅ A → ∀ B : L.Term P, extendAxiom R A ∅ B

/-- Definitional expansion of `IsPostComplete`. -/
theorem isPostComplete_def {L : Language.{u, v}} {P : Type w} (R : SetFmlaRelation L P) :
    IsPostComplete R ↔ ∀ A : L.Term P, ¬ R ∅ A → ∀ B : L.Term P, extendAxiom R A ∅ B :=
  Iff.rfl

/-- Characterization of `IsPostComplete`. -/
@[simp, grind =]
theorem isPostComplete_iff {L : Language.{u, v}} {P : Type w} (R : SetFmlaRelation L P) :
    IsPostComplete R ↔ ∀ A : L.Term P, ¬ R ∅ A → ∀ B : L.Term P, extendAxiom R A ∅ B :=
  Iff.rfl

/-- For a Tarskian `SetFmlaLogic` `R`, Post completeness is equivalent to `extendAxiom R A` being
explosive under every context `Γ` whenever `¬ R ∅ A`. -/
theorem isPostComplete_iff_forall_ctx {L : Language.{u, v}} {P : Type w}
    (R : SetFmlaRelation L P) [IsSetFmlaLogic R] :
    IsPostComplete R ↔ ∀ A : L.Term P, ¬ R ∅ A → ∀ Γ B, extendAxiom R A Γ B := by
  constructor
  · intro hpost A hnot Γ B
    exact IsSetFmlaLogic.mono (hpost A hnot B) (Set.empty_subset _)
  · intro h A hnot B
    exact h A hnot ∅ B

/-- **Tokarz's Theorem**: Every definitionally complete `SetFmlaRelation` is Post complete. -/
theorem IsDefinitionallyComplete.isPostComplete {L : Language.{u, v}} {P : Type w}
    {R : SetFmlaRelation L P} (h : IsDefinitionallyComplete.{u, v, w, w'} R) :
    IsPostComplete R := by
  rcases h with ⟨A, _, _, M, hfc, hiff⟩
  intro φ hnot ψ
  rw [extendAxiom_iff, hiff, LogicalMatrix.setFmlaRel_iff]
  intro v hv
  have hnotM : ¬ M.setFmlaRel P ∅ φ := fun hM ↦ hnot ((hiff ∅ φ).mpr hM)
  rw [LogicalMatrix.setFmlaRel_iff] at hnotM
  push Not at hnotM
  obtain ⟨v₀, _, hv₀⟩ := hnotM
  by_cases hP : IsEmpty P
  · have hv_eq : v = v₀ := funext fun p ↦ (hP.false p).elim
    have hmem := hv (φ.subst Term.var) (Or.inr ⟨Term.var, rfl⟩)
    rw [Term.subst_var, hv_eq] at hmem
    exact False.elim (hv₀ hmem)
  · rw [not_isEmpty_iff] at hP
    obtain ⟨p₀⟩ := hP
    have hconst : ∀ p : P, ∃ θ : L.Term Unit, ∀ a : A, θ.realize (fun _ ↦ a) = v₀ p :=
      fun p ↦ hfc.isUnaryDefinable (fun _ ↦ v₀ p)
    choose θ hθ using hconst
    let σ : P → L.Term P := fun p ↦ (θ p).applyUnary (Term.var p₀)
    have hmem := hv (φ.subst σ) (Or.inr ⟨σ, rfl⟩)
    rw [Term.realize_subst] at hmem
    have hval : (fun p ↦ (σ p).realize v) = v₀ := by
      funext p
      simp only [σ, Term.realize_applyUnary, Term.realize_var]
      exact hθ p (v p₀)
    rw [hval] at hmem
    exact False.elim (hv₀ hmem)

/-- Contextual explosion corollary of Tokarz's theorem for a Tarskian `SetFmlaLogic`. -/
theorem IsDefinitionallyComplete.isPostComplete_ctx {L : Language.{u, v}} {P : Type w}
    {R : SetFmlaRelation L P} [IsSetFmlaLogic R]
    (h : IsDefinitionallyComplete.{u, v, w, w'} R) :
    ∀ A : L.Term P, ¬ R ∅ A → ∀ Γ B, extendAxiom R A Γ B :=
  (isPostComplete_iff_forall_ctx R).mp h.isPostComplete

end PostCompleteness

/-! ### Matrix Isomorphism Invariance -/

section Isomorphism

/-- Isomorphic logical matrices with matching designated truth-value sets induce identical
`SetSetRelation`s. -/
theorem LogicalMatrix.setSetRel_eq_of_equiv {L : Language.{u, v}}
    {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] [Nonempty A] [Nonempty B]
    (M₁ : LogicalMatrix L A) (M₂ : LogicalMatrix L B) (e : A ≃[L] B)
    (he : ∀ a : A, a ∈ M₁.designated ↔ e a ∈ M₂.designated) (P : Type*) :
    M₁.setSetRel P = M₂.setSetRel P := by
  ext Γ Δ
  simp only [LogicalMatrix.setSetRel_iff]
  constructor
  · intro h₁ w hw
    have hcomp : w = e ∘ (e.symm ∘ w) := funext fun p ↦ (e.apply_symm_apply (w p)).symm
    have hw' : ∀ γ ∈ Γ, γ.realize (e.symm ∘ w) ∈ M₁.designated := by
      intro γ hγ
      have hreal : γ.realize w = e (γ.realize (e.symm ∘ w)) := by
        conv_lhs => rw [hcomp]
        exact HomClass.realize_term e
      rw [he, ← hreal]
      exact hw γ hγ
    obtain ⟨δ, hδΔ, hδD⟩ := h₁ (e.symm ∘ w) hw'
    have hδ2 : δ.realize w = e (δ.realize (e.symm ∘ w)) := by
      conv_lhs => rw [hcomp]
      exact HomClass.realize_term e
    exact ⟨δ, hδΔ, by rw [hδ2]; exact (he _).mp hδD⟩
  · intro h₂ v hv
    have hv' : ∀ γ ∈ Γ, γ.realize (e ∘ v) ∈ M₂.designated := by
      intro γ hγ
      rw [HomClass.realize_term]
      exact (he _).mp (hv γ hγ)
    obtain ⟨δ, hδΔ, hδD⟩ := h₂ (e ∘ v) hv'
    rw [HomClass.realize_term] at hδD
    exact ⟨δ, hδΔ, (he _).mpr hδD⟩

/-- Isomorphic logical matrices with matching designated truth-value sets induce identical
`SetFmlaRelation`s. -/
theorem LogicalMatrix.setFmlaRel_eq_of_equiv {L : Language.{u, v}}
    {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] [Nonempty A] [Nonempty B]
    (M₁ : LogicalMatrix L A) (M₂ : LogicalMatrix L B) (e : A ≃[L] B)
    (he : ∀ a : A, a ∈ M₁.designated ↔ e a ∈ M₂.designated) (P : Type*) :
    M₁.setFmlaRel P = M₂.setFmlaRel P := by
  rw [← M₁.setSetCompanion_setSetRel, ← M₂.setSetCompanion_setSetRel,
    M₁.setSetRel_eq_of_equiv M₂ e he P]

private theorem isFunctionallyComplete_of_equiv {L : Language.{u, v}}
    {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    (e : A ≃[L] B) (hfc : IsFunctionallyComplete L A) : IsFunctionallyComplete L B := by
  intro m hm f
  obtain ⟨t, ht⟩ := hfc m hm (fun v ↦ e.symm (f (fun i ↦ e (v i))))
  refine ⟨t, fun w ↦ ?_⟩
  have hw : w = e ∘ (e.symm ∘ w) := funext fun i ↦ (e.apply_symm_apply (w i)).symm
  conv_lhs => rw [hw, HomClass.realize_term]
  rw [ht (e.symm ∘ w)]
  have harg : (fun i ↦ e ((e.symm ∘ w) i)) = w := funext fun i ↦ e.apply_symm_apply (w i)
  dsimp only
  rw [harg, e.apply_symm_apply]

/-- Functional completeness is invariant under `L`-structure isomorphism. -/
theorem isFunctionallyComplete_iff_of_equiv {L : Language.{u, v}}
    {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    IsFunctionallyComplete L A ↔ IsFunctionallyComplete L B :=
  ⟨isFunctionallyComplete_of_equiv e, isFunctionallyComplete_of_equiv e.symm⟩

end Isomorphism

/-! ### Nontrivial Positive and Sharpness Witnesses -/

section Examples

/-- Signature for `<Bool, !, const_true, xor>`: two unary operations (`false` for `!`, `true` for
`const_true`) and one binary operation (`xor`). -/
def boolXorLanguage : Language.{0, 0} where
  Functions
    | 1 => Bool
    | 2 => Unit
    | _ => Empty
  Relations _ := Empty

/-- `boolXorLanguage`-structure on `Bool` interpreting `!`, `const_true`, and `xor`. -/
instance instStructureBoolXorLanguage : boolXorLanguage.Structure Bool where
  funMap := fun {n} f x ↦ match n, f with
    | 1, false => !(x 0)
    | 1, true => true
    | 2, () => xor (x 0) (x 1)
    | 0, f => Empty.elim f
    | _ + 3, f => Empty.elim f
  RelMap := fun {_} r _ ↦ Empty.elim r

private theorem boolXor_realize_affine {m : ℕ} (t : boolXorLanguage.Term (Fin m))
    (u v w : Fin m → Bool) :
    t.realize (fun i ↦ xor (xor (u i) (v i)) (w i)) =
      xor (xor (t.realize u) (t.realize v)) (t.realize w) := by
  induction t with
  | var i => rfl
  | @func n f ts ih =>
    cases n with
    | zero => exact Empty.elim f
    | succ n =>
      cases n with
      | zero =>
        cases f
        · have hnot : ∀ v' : Fin m → Bool,
              (Term.func (L := boolXorLanguage) (l := 1) false ts).realize v' =
                !(Term.realize v' (ts 0)) := fun _ ↦ rfl
          rw [hnot, hnot, hnot, hnot, ih 0]
          cases (ts 0).realize u <;> cases (ts 0).realize v <;> cases (ts 0).realize w <;> rfl
        · rfl
      | succ n =>
        cases n with
        | zero =>
          cases f
          have hxor : ∀ v' : Fin m → Bool,
              (Term.func (L := boolXorLanguage) (l := 2) () ts).realize v' =
                xor ((ts 0).realize v') ((ts 1).realize v') := fun _ ↦ rfl
          rw [hxor, hxor, hxor, hxor, ih 0, ih 1]
          cases (ts 0).realize u <;> cases (ts 0).realize v <;> cases (ts 0).realize w <;>
            cases (ts 1).realize u <;> cases (ts 1).realize v <;> cases (ts 1).realize w <;> rfl
        | succ _ => exact Empty.elim f

/-- **Sharpness witness for Słupecki's theorem**: on `Bool` (`Fintype.card Bool = 2`),
`<Bool, !, const_true, xor>` defines every unary function and the surjective essentially binary
function `xor`, yet is not functionally complete because every definable function is affine and
cannot represent conjunction `&&`. -/
theorem boolXor_isEssentiallyBinary_and_not_isFunctionallyComplete :
    Fintype.card Bool = 2 ∧
      (∀ g : Bool → Bool, IsUnaryDefinable boolXorLanguage Bool g) ∧
        IsBinaryDefinable boolXorLanguage Bool xor ∧
          Function.Surjective (Function.uncurry xor) ∧
            IsEssentiallyBinary boolXorLanguage Bool xor ∧
              ¬ IsFunctionallyComplete boolXorLanguage Bool := by
  refine ⟨Fintype.card_bool, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    cases h0 : g false <;> cases h1 : g true
    · refine ⟨Term.func (L := boolXorLanguage) (l := 1) false
        (fun _ ↦ Term.func (L := boolXorLanguage) (l := 1) true (fun _ ↦ Term.var ())),
        fun a ↦ ?_⟩
      cases a <;> [exact h0.symm; exact h1.symm]
    · refine ⟨Term.var (), fun a ↦ ?_⟩
      cases a <;> [exact h0.symm; exact h1.symm]
    · refine ⟨Term.func (L := boolXorLanguage) (l := 1) false (fun _ ↦ Term.var ()),
        fun a ↦ ?_⟩
      cases a <;> [exact h0.symm; exact h1.symm]
    · refine ⟨Term.func (L := boolXorLanguage) (l := 1) true (fun _ ↦ Term.var ()),
        fun a ↦ ?_⟩
      cases a <;> [exact h0.symm; exact h1.symm]
  · exact ⟨Term.func (L := boolXorLanguage) (l := 2) () ![Term.var 0, Term.var 1], fun _ _ ↦ rfl⟩
  · intro b
    exact ⟨(false, b), by cases b <;> rfl⟩
  · intro hred
    rcases hred with ⟨g, _, hleft | hright⟩
    · have h0 := hleft false false
      have h1 := hleft false true
      rw [← h1] at h0
      cases h0
    · have h0 := hright false false
      have h1 := hright true false
      rw [← h1] at h0
      cases h0
  · intro hfc
    obtain ⟨t, ht⟩ := hfc 2 (by decide) (fun v : Fin 2 → Bool ↦ v 0 && v 1)
    let u : Fin 2 → Bool := ![true, false]
    let v : Fin 2 → Bool := ![false, true]
    let w : Fin 2 → Bool := ![false, false]
    have haff := boolXor_realize_affine t u v w
    rw [ht u, ht v, ht w] at haff
    have huvw : (fun i ↦ xor (xor (u i) (v i)) (w i)) = fun _ ↦ true := by
      funext i
      fin_cases i <;> rfl
    rw [huvw, ht (fun _ ↦ true)] at haff
    revert haff
    decide

/-- Over `Language.empty` with `P := Bool`, the everywhere-false relation `fun _ _ ↦ False` is not
Post complete. -/
theorem emptyLang_not_isPostComplete :
    ¬ IsPostComplete (fun _ _ ↦ False : SetFmlaRelation Language.empty Bool) := by
  intro hpost
  exact hpost (Term.var true) id (Term.var false)

/-- Unary language for a 3-valued matrix whose Tarskian logic is not Post complete. -/
def threeValNonPostLanguage : Language.{0, 0} where
  Functions
    | 1 => Unit
    | _ => Empty
  Relations _ := Empty

/-- `threeValNonPostLanguage`-structure on `Fin 3` interpreting `u : 0 ↦ 0, 1 ↦ 2, 2 ↦ 2`. -/
instance instStructureThreeValNonPost : threeValNonPostLanguage.Structure (Fin 3) where
  funMap := fun {n} f x ↦ match n, f with
    | 1, () => if x 0 = 0 then 0 else 2
    | 0, f => Empty.elim f
    | _ + 2, f => Empty.elim f
  RelMap := fun {_} r _ ↦ Empty.elim r

/-- Three-valued matrix over `threeValNonPostLanguage` with designated singleton `{2}`. -/
def threeValNonPostMatrix : LogicalMatrix threeValNonPostLanguage (Fin 3) where
  designated := {2}

private theorem threeValNonPost_realize_ne_zero (t : threeValNonPostLanguage.Term Bool) :
    t.realize (fun _ ↦ (1 : Fin 3)) ≠ 0 := by
  induction t with
  | var _ => simp only [Term.realize_var]; decide
  | @func n f ts ih =>
    cases n with
    | zero => exact Empty.elim f
    | succ n =>
      cases n with
      | zero =>
        cases f
        change (if (ts 0).realize (fun _ ↦ (1 : Fin 3)) = 0 then (0 : Fin 3) else 2) ≠ 0
        simp only [ih 0, ↓reduceIte]
        decide
      | succ _ => exact Empty.elim f

/-- Negative witness: `threeValNonPostMatrix.setFmlaRel Bool` is a genuine Tarskian `SetFmlaLogic`
that fails Post completeness (`u (var true)` is a non-theorem whose substitution instances all hold
under the valuation `fun _ ↦ 1`, yet `var false` takes the undesignated value `1`). -/
theorem threeValNonPost_not_isPostComplete :
    ¬ IsPostComplete (threeValNonPostMatrix.setFmlaRel Bool) := by
  intro hpost
  let A : threeValNonPostLanguage.Term Bool :=
    Term.func (L := threeValNonPostLanguage) (l := 1) () (fun _ ↦ Term.var true)
  have hnot : ¬ threeValNonPostMatrix.setFmlaRel Bool ∅ A := by
    intro hA
    have h0 := hA (fun _ ↦ 0) (fun _ h ↦ False.elim h)
    simp only [A, threeValNonPostMatrix, Set.mem_singleton_iff] at h0
    revert h0
    decide
  have hB := hpost A hnot (Term.var false)
  rw [extendAxiom_iff, LogicalMatrix.setFmlaRel_iff] at hB
  have hval : (Term.var false : threeValNonPostLanguage.Term Bool).realize (fun _ ↦ 1) ∈
      threeValNonPostMatrix.designated := by
    refine hB (fun _ ↦ 1) ?_
    rintro _ (h | ⟨σ, rfl⟩)
    · exact False.elim h
    · simp only [threeValNonPostMatrix, Set.mem_singleton_iff]
      change (if (σ true).realize (fun _ ↦ (1 : Fin 3)) = 0 then (0 : Fin 3) else 2) = 2
      simp only [threeValNonPost_realize_ne_zero (σ true), ↓reduceIte]
  simp only [Term.realize_var, threeValNonPostMatrix, Set.mem_singleton_iff] at hval
  revert hval
  decide

/-- Signature for classical Boolean logic `<Bool, !, &&>`: one unary symbol `!` and one binary
symbol `&&`. -/
def boolCompleteLanguage : Language.{0, 0} where
  Functions
    | 1 => Unit
    | 2 => Unit
    | _ => Empty
  Relations _ := Empty

/-- `boolCompleteLanguage`-structure on `Bool` interpreting `!` and `&&`. -/
instance instStructureBoolComplete : boolCompleteLanguage.Structure Bool where
  funMap := fun {n} f x ↦ match n, f with
    | 1, () => !(x 0)
    | 2, () => x 0 && x 1
    | 0, f => Empty.elim f
    | _ + 3, f => Empty.elim f
  RelMap := fun {_} r _ ↦ Empty.elim r

/-- Classical two-valued Boolean matrix over `boolCompleteLanguage` with designated `{true}`. -/
def boolCompleteMatrix : LogicalMatrix boolCompleteLanguage Bool where
  designated := {true}

/-- Positive witness: `boolCompleteMatrix` is functionally complete (in Lean with standard
axioms), proved via `isFunctionallyComplete_iff_delta_const`. -/
theorem boolCompleteMatrix_isFunctionallyComplete :
    boolCompleteMatrix.IsFunctionallyComplete := by
  rw [LogicalMatrix.isFunctionallyComplete_def]
  have hnot : IsUnaryDefinable boolCompleteLanguage Bool not :=
    ⟨Term.func (L := boolCompleteLanguage) (l := 1) () (fun _ ↦ Term.var ()), fun _ ↦ rfl⟩
  have hand : IsBinaryDefinable boolCompleteLanguage Bool and :=
    ⟨Term.func (L := boolCompleteLanguage) (l := 2) () ![Term.var 0, Term.var 1], fun _ _ ↦ rfl⟩
  have hor : IsBinaryDefinable boolCompleteLanguage Bool or := by
    have heq : or = fun a b ↦ !((!a) && (!b)) := by funext a b; cases a <;> cases b <;> rfl
    rw [heq]
    exact isBinaryDefinable_comp_unary hnot (isBinaryDefinable_comp_left_right hand hnot hnot)
  refine (isFunctionallyComplete_iff_delta_const true false and or hand hor
    (fun x ↦ by cases x <;> exact ⟨rfl, rfl⟩)
    (fun x ↦ by cases x <;> exact ⟨rfl, rfl⟩)
    (fun x ↦ by cases x <;> exact ⟨rfl, rfl⟩)).mpr ⟨?_, ?_⟩
  · intro a
    cases a
    · exact ⟨Term.func (L := boolCompleteLanguage) (l := 1) () (fun _ ↦ Term.var ()),
        fun b ↦ by cases b <;> rfl⟩
    · exact ⟨Term.var (), fun b ↦ by cases b <;> rfl⟩
  · intro a
    have hbot : IsUnaryDefinable boolCompleteLanguage Bool (fun _ ↦ false) := by
      have heq : (fun _ : Bool ↦ false) = fun x ↦ x && !x := by funext x; cases x <;> rfl
      rw [heq, isUnaryDefinable_iff_isDefinable]
      exact isDefinable_comp_binary hand (isDefinable_proj 0)
        (isDefinable_comp_unary hnot (isDefinable_proj 0))
    cases a
    · exact hbot
    · exact isUnaryDefinable_comp hnot hbot

/-- `boolCompleteMatrix.setFmlaRel Bool` is definitionally complete. -/
theorem boolCompleteMatrix_isDefinitionallyComplete :
    IsDefinitionallyComplete.{0, 0, 0, 0} (boolCompleteMatrix.setFmlaRel Bool) :=
  ⟨Bool, instStructureBoolComplete, ⟨true⟩, boolCompleteMatrix,
    boolCompleteMatrix_isFunctionallyComplete, fun _ _ ↦ Iff.rfl⟩

/-- Positive witness: `boolCompleteMatrix.setFmlaRel Bool` is Post complete by Tokarz's
theorem. -/
theorem boolCompleteMatrix_isPostComplete :
    IsPostComplete (boolCompleteMatrix.setFmlaRel Bool) :=
  boolCompleteMatrix_isDefinitionallyComplete.isPostComplete

end Examples

end MatrixLogic
