module

public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Heyting.Hom

import Mathlib.Data.Set.Basic

/-!
# Paraconsistent Propositional Syntax, Fidel Structures, and Valuations

This module develops the propositional syntax (`Paraconsistent.ComegaFormula`) over the signature
`{∧, ∨, →, ¬}` (without a primitive falsum constant), syntactic complexity invariants (`depth`,
`varSet`, `negCount`, `unneg`), functorial renaming and substitution (`ComegaFormula.map`,
`ComegaFormula.bind`), the finite-chain Gödel disjunction schemas (`ComegaFormula.godelSchema`),
generalized Heyting algebra homomorphisms (`Paraconsistent.GeneralizedHeytingHom`), prelinear and
$n$-chain bounded generalized Heyting algebras (`GeneralizedHeytingAlgebra.IsPrelinear`,
`GeneralizedHeytingAlgebra.IsChainBounded`), algebraic-relational **Fidel structures**
(`Paraconsistent.FidelStructure`) and substructures, canonical saturated, Boolean, and
three-valued $\mathcal{M}_3$ examples, and **Fidel valuations** (`Paraconsistent.FidelValuation`)
including recursive extensions from arbitrary atomic assignments and standard parity valuations.

## Main declarations

- `Paraconsistent.ComegaFormula`, `Paraconsistent.ComegaFormula.biimp`,
  `Paraconsistent.ComegaFormula.defaultVar`, `Paraconsistent.ComegaFormula.depth`,
  `Paraconsistent.ComegaFormula.varSet`, `Paraconsistent.ComegaFormula.negCount`,
  `Paraconsistent.ComegaFormula.unneg`, `Paraconsistent.ComegaFormula.negPow`,
  `Paraconsistent.ComegaFormula.negPow_unneg`, `Paraconsistent.ComegaFormula.map`,
  `Paraconsistent.ComegaFormula.bind`, `Paraconsistent.ComegaFormula.foldOrFin`,
  `Paraconsistent.ComegaFormula.godelSchema`.
- `Paraconsistent.GeneralizedHeytingHom`, `Paraconsistent.GeneralizedHeytingHom.ofHeytingHom`,
  `GeneralizedHeytingAlgebra.supFin`, `GeneralizedHeytingAlgebra.IsPrelinear`,
  `GeneralizedHeytingAlgebra.IsChainBounded`,
  `GeneralizedHeytingAlgebra.isPrelinear_of_linearOrder`,
  `GeneralizedHeytingAlgebra.isChainBounded_fin_of_lt`.
- `Paraconsistent.FidelStructure`, `Paraconsistent.FidelStructure.IsSubstructure`,
  `Paraconsistent.FidelStructure.saturated`, `Paraconsistent.FidelStructure.boolean`,
  `Paraconsistent.FidelStructure.m3`, `Paraconsistent.FidelStructure.comapOrderIso`,
  `Paraconsistent.FidelStructure.negSet_bot_eq_singleton_top`,
  `Paraconsistent.FidelStructure.bot_mem_negSet_top`,
  `Paraconsistent.FidelStructure.boolSubstructure`.
- `Paraconsistent.FidelValuation`, `Paraconsistent.FidelValuation.ModelsTheory`,
  `Paraconsistent.FidelValuation.postcomp`, `Paraconsistent.FidelValuation.postcompOrderIso`,
  `Paraconsistent.FidelValuation.ofFun`, `Paraconsistent.FidelValuation.standard`.

## References

* Aldo Figallo-Orellano and Juan Sebastián Slagter (2022), Paraconsistent models of
  Zermelo-Fraenkel set theory, arXiv:2210.08070 (originating paper omitted from all three
  modules and JSONL annotations)
* N. C. A. da Costa (1974), On the theory of inconsistent formal systems, Notre Dame J. Formal
  Logic 15, 497-510 (omitted from Syntax.lean, Calculus.lean, and JSONL annotations)
* M. M. Fidel (1977), The decidability of the calculi C_n, Rep. Math. Logic 8, 31-40 (omitted
  from Syntax.lean, Calculus.lean, and JSONL annotations)
-/

universe u v w

@[expose] public section

namespace Paraconsistent

/-! ### Propositional Syntax in `{∧, ∨, →, ¬}` -/

/-- Propositional formulas over variables `P : Type u` in the $C_\omega$ signature
`{∧, ∨, →, ¬}` without a primitive falsum constant. -/
inductive ComegaFormula (P : Type u) : Type u where
  /-- Atomic propositional variable `p : P`. -/
  | var (p : P) : ComegaFormula P
  /-- Binary conjunction `φ ∧ ψ`. -/
  | and (φ ψ : ComegaFormula P) : ComegaFormula P
  /-- Binary disjunction `φ ∨ ψ`. -/
  | or (φ ψ : ComegaFormula P) : ComegaFormula P
  /-- Binary implication `φ → ψ`. -/
  | imp (φ ψ : ComegaFormula P) : ComegaFormula P
  /-- Unary paraconsistent negation `¬φ`. -/
  | neg (φ : ComegaFormula P) : ComegaFormula P
  deriving DecidableEq

namespace ComegaFormula

section Syntax

variable {P : Type u} {Q : Type v} {R : Type w}

/-- Syntactic bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def biimp (φ ψ : ComegaFormula P) : ComegaFormula P :=
  and (imp φ ψ) (imp ψ φ)

/-- Definitional unfolding of `ComegaFormula.biimp`. -/
lemma biimp_def (φ ψ : ComegaFormula P) : φ.biimp ψ = and (imp φ ψ) (imp ψ φ) := rfl

/-- Syntactic negation is injective. -/
@[grind =] lemma neg_inj {φ ψ : ComegaFormula P} : φ.neg = ψ.neg ↔ φ = ψ :=
  ⟨fun h ↦ neg.inj h, congrArg neg⟩

/-- Extract a canonical variable occurring in `φ : ComegaFormula P`. -/
def defaultVar : ComegaFormula P → P
  | var p => p
  | and φ _ | or φ _ | imp φ _ | neg φ => φ.defaultVar

/-- Nonempty witness of `ComegaFormula P` when `P` is nonempty. -/
instance instNonempty [Nonempty P] : Nonempty (ComegaFormula P) :=
  ⟨var (Classical.arbitrary P)⟩

/-- Syntactic operator complexity (depth/size) of a formula `φ : ComegaFormula P`. -/
def depth : ComegaFormula P → ℕ
  | var _ => 1
  | neg φ => φ.depth + 1
  | and φ ψ | or φ ψ | imp φ ψ => φ.depth + ψ.depth + 1

/-- Every formula has strictly positive syntactic complexity `depth`. -/
@[simp] theorem depth_pos (φ : ComegaFormula P) : 0 < φ.depth := by
  cases φ <;> simp [depth]

/-- Complexity of `var p` is `1`. -/
@[simp, grind =] lemma depth_var (p : P) : (var p).depth = 1 := rfl

/-- Complexity of `φ.and ψ` is `φ.depth + ψ.depth + 1`. -/
@[simp, grind =] lemma depth_and (φ ψ : ComegaFormula P) :
    (φ.and ψ).depth = φ.depth + ψ.depth + 1 := rfl

/-- Complexity of `φ.or ψ` is `φ.depth + ψ.depth + 1`. -/
@[simp, grind =] lemma depth_or (φ ψ : ComegaFormula P) :
    (φ.or ψ).depth = φ.depth + ψ.depth + 1 := rfl

/-- Complexity of `φ.imp ψ` is `φ.depth + ψ.depth + 1`. -/
@[simp, grind =] lemma depth_imp (φ ψ : ComegaFormula P) :
    (φ.imp ψ).depth = φ.depth + ψ.depth + 1 := rfl

/-- Complexity of `φ.neg` is `φ.depth + 1`. -/
@[simp, grind =] lemma depth_neg (φ : ComegaFormula P) : φ.neg.depth = φ.depth + 1 := rfl

/-- Set of propositional variables occurring in `φ : ComegaFormula P`. -/
def varSet : ComegaFormula P → Set P
  | var p => {p}
  | neg φ => φ.varSet
  | and φ ψ | or φ ψ | imp φ ψ => φ.varSet ∪ ψ.varSet

/-- Variable set of `var p` is `{p}`. -/
@[simp, grind =] lemma varSet_var (p : P) : (var p).varSet = {p} := rfl

/-- Variable set of `φ.and ψ` is `φ.varSet ∪ ψ.varSet`. -/
@[simp, grind =] lemma varSet_and (φ ψ : ComegaFormula P) :
    (φ.and ψ).varSet = φ.varSet ∪ ψ.varSet := rfl

/-- Variable set of `φ.or ψ` is `φ.varSet ∪ ψ.varSet`. -/
@[simp, grind =] lemma varSet_or (φ ψ : ComegaFormula P) :
    (φ.or ψ).varSet = φ.varSet ∪ ψ.varSet := rfl

/-- Variable set of `φ.imp ψ` is `φ.varSet ∪ ψ.varSet`. -/
@[simp, grind =] lemma varSet_imp (φ ψ : ComegaFormula P) :
    (φ.imp ψ).varSet = φ.varSet ∪ ψ.varSet := rfl

/-- Variable set of `φ.neg` coincides with `φ.varSet`. -/
@[simp, grind =] lemma varSet_neg (φ : ComegaFormula P) : φ.neg.varSet = φ.varSet := rfl

/-- Variable set of `φ.biimp ψ` is `φ.varSet ∪ ψ.varSet`. -/
@[simp, grind =] lemma varSet_biimp (φ ψ : ComegaFormula P) :
    (φ.biimp ψ).varSet = φ.varSet ∪ ψ.varSet := by
  simp [biimp_def, Set.union_comm]

/-- The extracted `φ.defaultVar` belongs to `φ.varSet`. -/
theorem defaultVar_mem_varSet (φ : ComegaFormula P) : φ.defaultVar ∈ φ.varSet := by
  induction φ with
  | var p => simp [defaultVar]
  | neg _ ih => simpa [defaultVar] using ih
  | and _ _ ih _ | or _ _ ih _ | imp _ _ ih _ => exact Set.mem_union_left _ ih

/-- Number of leading negation constructors on `φ : ComegaFormula P`. -/
def negCount : ComegaFormula P → ℕ
  | neg φ => φ.negCount + 1
  | _ => 0

/-- Leading negation count of an atomic variable is `0`. -/
@[simp, grind =] lemma negCount_var (p : P) : (var p).negCount = 0 := rfl

/-- Leading negation count of a conjunction is `0`. -/
@[simp, grind =] lemma negCount_and (φ ψ : ComegaFormula P) : (φ.and ψ).negCount = 0 := rfl

/-- Leading negation count of a disjunction is `0`. -/
@[simp, grind =] lemma negCount_or (φ ψ : ComegaFormula P) : (φ.or ψ).negCount = 0 := rfl

/-- Leading negation count of an implication is `0`. -/
@[simp, grind =] lemma negCount_imp (φ ψ : ComegaFormula P) : (φ.imp ψ).negCount = 0 := rfl

/-- Leading negation count of `φ.neg` is `φ.negCount + 1`. -/
@[simp, grind =] lemma negCount_neg (φ : ComegaFormula P) : φ.neg.negCount = φ.negCount + 1 := rfl

/-- Unnegated core of `φ : ComegaFormula P` after stripping all leading `.neg` constructors. -/
def unneg : ComegaFormula P → ComegaFormula P
  | neg φ => φ.unneg
  | φ => φ

/-- Unnegated core of `var p` is `var p`. -/
@[simp, grind =] lemma unneg_var (p : P) : (var p).unneg = var p := rfl

/-- Unnegated core of `φ.and ψ` is `φ.and ψ`. -/
@[simp, grind =] lemma unneg_and (φ ψ : ComegaFormula P) : (φ.and ψ).unneg = φ.and ψ := rfl

/-- Unnegated core of `φ.or ψ` is `φ.or ψ`. -/
@[simp, grind =] lemma unneg_or (φ ψ : ComegaFormula P) : (φ.or ψ).unneg = φ.or ψ := rfl

/-- Unnegated core of `φ.imp ψ` is `φ.imp ψ`. -/
@[simp, grind =] lemma unneg_imp (φ ψ : ComegaFormula P) : (φ.imp ψ).unneg = φ.imp ψ := rfl

/-- Unnegated core of `φ.neg` coincides with `φ.unneg`. -/
@[simp, grind =] lemma unneg_neg (φ : ComegaFormula P) : φ.neg.unneg = φ.unneg := rfl

/-- The unnegated core `φ.unneg` never begins with a negation constructor. -/
theorem unneg_ne_neg (φ ψ : ComegaFormula P) : φ.unneg ≠ ψ.neg := by
  induction φ with
  | neg _ ih => simpa using ih
  | var _ | and _ _ | or _ _ | imp _ _ => simp

/-- Iterated prefix negation `¬^n φ`. -/
def negPow : ℕ → ComegaFormula P → ComegaFormula P
  | 0, φ => φ
  | n + 1, φ => (negPow n φ).neg

/-- Zero iterated negations leave `φ` unchanged. -/
@[simp, grind =] lemma negPow_zero (φ : ComegaFormula P) : negPow 0 φ = φ := rfl

/-- Successor step for iterated negation: `negPow (n + 1) φ = (negPow n φ).neg`. -/
@[simp, grind =] lemma negPow_succ (n : ℕ) (φ : ComegaFormula P) :
    negPow (n + 1) φ = (negPow n φ).neg := rfl

/-- Decomposition of any formula into iterated negations of its unnegated core:
`¬^(φ.negCount) φ.unneg = φ`. -/
@[simp] theorem negPow_unneg (φ : ComegaFormula P) : negPow φ.negCount φ.unneg = φ := by
  induction φ <;> simp [*]

/-- Functorial variable renaming along `f : P → Q`. -/
def map (f : P → Q) : ComegaFormula P → ComegaFormula Q
  | var p => var (f p)
  | and φ ψ => and (map f φ) (map f ψ)
  | or φ ψ => or (map f φ) (map f ψ)
  | imp φ ψ => imp (map f φ) (map f ψ)
  | neg φ => neg (map f φ)

/-- Variable renaming on `var p`. -/
@[simp, grind =] lemma map_var (f : P → Q) (p : P) : (var p).map f = var (f p) := rfl

/-- Variable renaming distributes over conjunction. -/
@[simp, grind =] lemma map_and (f : P → Q) (φ ψ : ComegaFormula P) :
    (φ.and ψ).map f = (φ.map f).and (ψ.map f) := rfl

/-- Variable renaming distributes over disjunction. -/
@[simp, grind =] lemma map_or (f : P → Q) (φ ψ : ComegaFormula P) :
    (φ.or ψ).map f = (φ.map f).or (ψ.map f) := rfl

/-- Variable renaming distributes over implication. -/
@[simp, grind =] lemma map_imp (f : P → Q) (φ ψ : ComegaFormula P) :
    (φ.imp ψ).map f = (φ.map f).imp (ψ.map f) := rfl

/-- Variable renaming distributes over negation. -/
@[simp, grind =] lemma map_neg (f : P → Q) (φ : ComegaFormula P) :
    φ.neg.map f = (φ.map f).neg := rfl

/-- Variable renaming distributes over bi-implication. -/
@[simp, grind =] lemma map_biimp (f : P → Q) (φ ψ : ComegaFormula P) :
    (φ.biimp ψ).map f = (φ.map f).biimp (ψ.map f) := rfl

/-- Renaming along `id` is the identity. -/
@[simp] theorem map_id (φ : ComegaFormula P) : φ.map id = φ := by
  induction φ <;> simp [*]

/-- Functoriality of variable renaming under composition `g ∘ f`. -/
theorem map_comp (g : Q → R) (f : P → Q) (φ : ComegaFormula P) :
    φ.map (g ∘ f) = (φ.map f).map g := by
  induction φ <;> simp [*]

/-- Simultaneous substitution along `σ : P → ComegaFormula Q`. -/
def bind (σ : P → ComegaFormula Q) : ComegaFormula P → ComegaFormula Q
  | var p => σ p
  | and φ ψ => and (bind σ φ) (bind σ ψ)
  | or φ ψ => or (bind σ φ) (bind σ ψ)
  | imp φ ψ => imp (bind σ φ) (bind σ ψ)
  | neg φ => neg (bind σ φ)

/-- Substitution on an atomic variable `var p` yields `σ p`. -/
@[simp, grind =] lemma bind_var (σ : P → ComegaFormula Q) (p : P) : (var p).bind σ = σ p := rfl

/-- Substitution distributes over conjunction. -/
@[simp, grind =] lemma bind_and (σ : P → ComegaFormula Q) (φ ψ : ComegaFormula P) :
    (φ.and ψ).bind σ = (φ.bind σ).and (ψ.bind σ) := rfl

/-- Substitution distributes over disjunction. -/
@[simp, grind =] lemma bind_or (σ : P → ComegaFormula Q) (φ ψ : ComegaFormula P) :
    (φ.or ψ).bind σ = (φ.bind σ).or (ψ.bind σ) := rfl

/-- Substitution distributes over implication. -/
@[simp, grind =] lemma bind_imp (σ : P → ComegaFormula Q) (φ ψ : ComegaFormula P) :
    (φ.imp ψ).bind σ = (φ.bind σ).imp (ψ.bind σ) := rfl

/-- Substitution distributes over negation. -/
@[simp, grind =] lemma bind_neg (σ : P → ComegaFormula Q) (φ : ComegaFormula P) :
    φ.neg.bind σ = (φ.bind σ).neg := rfl

/-- Substitution distributes over bi-implication. -/
@[simp, grind =] lemma bind_biimp (σ : P → ComegaFormula Q) (φ ψ : ComegaFormula P) :
    (φ.biimp ψ).bind σ = (φ.bind σ).biimp (ψ.bind σ) := rfl

/-- Left identity law for simultaneous substitution (`bind var φ = φ`). -/
@[simp] theorem bind_pure (φ : ComegaFormula P) : φ.bind var = φ := by
  induction φ <;> simp [*]

/-- Associativity law for simultaneous substitution. -/
theorem bind_bind (σ : P → ComegaFormula Q) (τ : Q → ComegaFormula R) (φ : ComegaFormula P) :
    (φ.bind σ).bind τ = φ.bind (fun p ↦ (σ p).bind τ) := by
  induction φ <;> simp [*]

/-- Variable renaming is a special case of simultaneous substitution via `var ∘ f`. -/
theorem map_eq_bind (f : P → Q) (φ : ComegaFormula P) : φ.map f = φ.bind (var ∘ f) := by
  induction φ <;> simp [*]

/-- Right-nested disjunction over a nonempty finite family `f : Fin (k + 1) → ComegaFormula P`. -/
def foldOrFin : ∀ {k : ℕ}, (Fin (k + 1) → ComegaFormula P) → ComegaFormula P
  | 0, f => f 0
  | _ + 1, f => (f 0).or (foldOrFin fun i ↦ f i.succ)

/-- Singleton finite disjunction reduces to `f 0`. -/
@[simp, grind =] lemma foldOrFin_zero (f : Fin 1 → ComegaFormula P) : foldOrFin f = f 0 := rfl

/-- Recursive unfolding of `foldOrFin` on `Fin (k + 2)`. -/
@[simp, grind =] lemma foldOrFin_succ {k : ℕ} (f : Fin (k + 2) → ComegaFormula P) :
    foldOrFin f = (f 0).or (foldOrFin fun i ↦ f i.succ) := rfl

/-- The `(m + 1)`-chain Gödel disjunction schema
`(g 0 → g 1) ∨ (g 1 → g 2) ∨ ... ∨ (g m → g (m + 1))`. -/
def godelSchema {m : ℕ} (g : Fin (m + 2) → ComegaFormula P) : ComegaFormula P :=
  foldOrFin fun i : Fin (m + 1) ↦ (g i.castSucc).imp (g i.succ)

/-- Definitional unfolding of `ComegaFormula.godelSchema`. -/
lemma godelSchema_def {m : ℕ} (g : Fin (m + 2) → ComegaFormula P) :
    godelSchema g = foldOrFin fun i : Fin (m + 1) ↦ (g i.castSucc).imp (g i.succ) := rfl

end Syntax

end ComegaFormula

/-! ### Generalized Heyting Homomorphisms, Prelinearity, and Finite-Chain Boundedness -/

/-- Morphisms of generalized Heyting algebras preserving `⊔`, `⊓`, `⊤`, and `⇨`. -/
structure GeneralizedHeytingHom (A B : Type*) [GeneralizedHeytingAlgebra A]
    [GeneralizedHeytingAlgebra B] extends LatticeHom A B where
  /-- A generalized Heyting homomorphism preserves `⊤`. -/
  protected map_top' : toFun ⊤ = ⊤
  /-- A generalized Heyting homomorphism preserves Heyting implication `⇨`. -/
  protected map_himp' : ∀ a b, toFun (a ⇨ b) = toFun a ⇨ toFun b

namespace GeneralizedHeytingHom

/-- The identity generalized Heyting homomorphism. -/
def id (A : Type*) [GeneralizedHeytingAlgebra A] : GeneralizedHeytingHom A A where
  toLatticeHom := LatticeHom.id A
  map_top' := rfl
  map_himp' _ _ := rfl

section Basic

variable {A B C : Type*} [GeneralizedHeytingAlgebra A] [GeneralizedHeytingAlgebra B]
  [GeneralizedHeytingAlgebra C]

instance instFunLike : FunLike (GeneralizedHeytingHom A B) A B where
  coe f := f.toLatticeHom
  coe_injective f g h := by
    obtain ⟨f', _, _⟩ := f
    obtain ⟨g', _, _⟩ := g
    congr
    exact DFunLike.coe_injective h

instance instLatticeHomClass : LatticeHomClass (GeneralizedHeytingHom A B) A B where
  map_sup f := f.toLatticeHom.map_sup'
  map_inf f := f.toLatticeHom.map_inf'

/-- Extensionality for generalized Heyting algebra homomorphisms. -/
@[ext] theorem ext {f g : GeneralizedHeytingHom A B} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of the underlying `LatticeHom` agrees with coercion of `GeneralizedHeytingHom`. -/
@[simp, grind =] lemma toLatticeHom_coe (f : GeneralizedHeytingHom A B) (a : A) :
    f.toLatticeHom a = f a := rfl

/-- Generalized Heyting homomorphisms preserve `⊤`. -/
@[simp, grind =] theorem map_top (f : GeneralizedHeytingHom A B) : f ⊤ = ⊤ := f.map_top'

/-- Generalized Heyting homomorphisms preserve `⇨`. -/
@[simp, grind =] theorem map_himp (f : GeneralizedHeytingHom A B) (a b : A) :
    f (a ⇨ b) = f a ⇨ f b := f.map_himp' a b

/-- The identity generalized Heyting homomorphism acts as the identity map. -/
@[simp] theorem id_apply (a : A) : GeneralizedHeytingHom.id A a = a := rfl

/-- Composition of generalized Heyting homomorphisms. -/
def comp (g : GeneralizedHeytingHom B C) (f : GeneralizedHeytingHom A B) :
    GeneralizedHeytingHom A C where
  toLatticeHom := g.toLatticeHom.comp f.toLatticeHom
  map_top' := by simp [map_top]
  map_himp' a b := by simp [map_himp]

/-- Evaluation of composed generalized Heyting homomorphisms. -/
@[simp] theorem comp_apply (g : GeneralizedHeytingHom B C) (f : GeneralizedHeytingHom A B)
    (a : A) : g.comp f a = g (f a) := rfl

/-- Promote a Mathlib `HeytingHom` to a `GeneralizedHeytingHom`. -/
def ofHeytingHom {H₁ H₂ : Type*} [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    (f : HeytingHom H₁ H₂) : GeneralizedHeytingHom H₁ H₂ where
  toLatticeHom := f.toLatticeHom
  map_top' := BoundedLatticeHomClass.map_top f
  map_himp' := HeytingHomClass.map_himp f

/-- `ofHeytingHom` agrees pointwise with the underlying `HeytingHom`. -/
@[simp, grind =] theorem ofHeytingHom_apply {H₁ H₂ : Type*} [HeytingAlgebra H₁]
    [HeytingAlgebra H₂] (f : HeytingHom H₁ H₂) (a : H₁) : ofHeytingHom f a = f a := rfl

/-- A `GeneralizedHeytingHom` induces a monotone map. -/
theorem monotone (f : GeneralizedHeytingHom A B) : Monotone f :=
  OrderHomClass.mono f

end Basic

end GeneralizedHeytingHom

end Paraconsistent

namespace GeneralizedHeytingAlgebra

/-- Right-nested supremum over a nonempty finite family `f : Fin (k + 1) → A` in any
join-semilattice (requiring no bottom element `⊥`). -/
def supFin {A : Type*} [SemilatticeSup A] : ∀ {k : ℕ}, (Fin (k + 1) → A) → A
  | 0, f => f 0
  | _ + 1, f => f 0 ⊔ supFin fun i ↦ f i.succ

/-- Singleton finite join `supFin` reduces to `f 0`. -/
@[simp, grind =] lemma supFin_zero {A : Type*} [SemilatticeSup A] (f : Fin 1 → A) :
    supFin f = f 0 := rfl

/-- Recursive unfolding of `supFin` on `Fin (k + 2)`. -/
@[simp, grind =] lemma supFin_succ {A : Type*} [SemilatticeSup A] {k : ℕ}
    (f : Fin (k + 2) → A) : supFin f = f 0 ⊔ supFin fun i ↦ f i.succ := rfl

/-- Every term `f i` lies below `supFin f`. -/
theorem le_supFin {A : Type*} [SemilatticeSup A] :
    ∀ {k : ℕ} (f : Fin (k + 1) → A) (i : Fin (k + 1)), f i ≤ supFin f
  | 0, f, i => by rw [Fin.eq_zero i, supFin_zero]
  | _ + 1, f, i => by
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    simpa using le_sup_of_le_right (le_supFin (fun t ↦ f t.succ) j)

/-- Upper bound criterion for `supFin f`: `supFin f ≤ b` iff `∀ i, f i ≤ b`. -/
theorem supFin_le_iff {A : Type*} [SemilatticeSup A] :
    ∀ {k : ℕ} {f : Fin (k + 1) → A} {b : A}, supFin f ≤ b ↔ ∀ i, f i ≤ b
  | 0, f, b => ⟨fun h i ↦ by rw [Fin.eq_zero i]; exact h, fun h ↦ h 0⟩
  | _ + 1, f, b => by
    rw [supFin_succ, sup_le_iff, supFin_le_iff (f := fun i ↦ f i.succ)]
    exact ⟨fun ⟨h₀, hs⟩ ↦ Fin.forall_fin_succ.mpr ⟨h₀, hs⟩,
      fun h ↦ Fin.forall_fin_succ.mp h⟩

private lemma sup_eq_top_iff_of_linear {A : Type*} [LinearOrder A] [OrderTop A] {a b : A} :
    a ⊔ b = ⊤ ↔ a = ⊤ ∨ b = ⊤ := by
  rcases le_total a b with h | h
  · rw [sup_eq_right.mpr h]
    exact ⟨Or.inr, fun ha ↦ ha.elim (fun ha ↦ top_le_iff.mp (ha ▸ h)) id⟩
  · rw [sup_eq_left.mpr h]
    exact ⟨Or.inl, fun hb ↦ hb.elim id (fun hb ↦ top_le_iff.mp (hb ▸ h))⟩

/-- In a linear order with top element, `supFin f = ⊤` holds if and only if some term equals `⊤`.
-/
theorem supFin_eq_top_iff_of_linearOrder {A : Type*} [LinearOrder A] [OrderTop A] :
    ∀ {k : ℕ} {f : Fin (k + 1) → A}, supFin f = ⊤ ↔ ∃ i, f i = ⊤
  | 0, f => ⟨fun h ↦ ⟨0, h⟩, fun ⟨i, hi⟩ ↦ by rwa [Fin.eq_zero i] at hi⟩
  | _ + 1, f => by
    rw [supFin_succ, sup_eq_top_iff_of_linear,
      supFin_eq_top_iff_of_linearOrder (f := fun i ↦ f i.succ)]
    constructor
    · rintro (h₀ | ⟨j, hj⟩)
      · exact ⟨0, h₀⟩
      · exact ⟨j.succ, hj⟩
    · rintro ⟨i, hi⟩
      exact Fin.cases (fun h₀ ↦ Or.inl h₀) (fun j hj ↦ Or.inr ⟨j, hj⟩) i hi

/-- Dummett prelinearity condition on a generalized Heyting algebra:
`(b ⇨ a) ⊔ (a ⇨ b) = ⊤` for all `a, b : A`. -/
def IsPrelinear (A : Type*) [GeneralizedHeytingAlgebra A] : Prop :=
  ∀ a b : A, (b ⇨ a) ⊔ (a ⇨ b) = ⊤

/-- Definitional unfolding of `GeneralizedHeytingAlgebra.IsPrelinear`. -/
lemma isPrelinear_def (A : Type*) [GeneralizedHeytingAlgebra A] :
    IsPrelinear A = ∀ a b : A, (b ⇨ a) ⊔ (a ⇨ b) = ⊤ := rfl

/-- Characterization of `GeneralizedHeytingAlgebra.IsPrelinear`. -/
@[simp, grind =] lemma isPrelinear_iff (A : Type*) [GeneralizedHeytingAlgebra A] :
    IsPrelinear A ↔ ∀ a b : A, (b ⇨ a) ⊔ (a ⇨ b) = ⊤ := Iff.rfl

/-- Finite $n$-chain boundedness condition on a generalized Heyting algebra: every sequence
`a : Fin (m + 2) → A` with `m + 1 = n` satisfies `supFin (fun i ↦ a i.castSucc ⇨ a i.succ) = ⊤`. -/
def IsChainBounded (A : Type*) [GeneralizedHeytingAlgebra A] (n : ℕ) : Prop :=
  ∀ {m : ℕ}, m + 1 = n → ∀ a : Fin (m + 2) → A,
    supFin (fun i : Fin (m + 1) ↦ a i.castSucc ⇨ a i.succ) = ⊤

/-- Definitional unfolding of `GeneralizedHeytingAlgebra.IsChainBounded`. -/
lemma isChainBounded_def (A : Type*) [GeneralizedHeytingAlgebra A] (n : ℕ) :
    IsChainBounded A n =
      ∀ {m : ℕ}, m + 1 = n → ∀ a : Fin (m + 2) → A,
        supFin (fun i : Fin (m + 1) ↦ a i.castSucc ⇨ a i.succ) = ⊤ := rfl

/-- Characterization of `GeneralizedHeytingAlgebra.IsChainBounded`. -/
@[grind =] lemma isChainBounded_iff (A : Type*) [GeneralizedHeytingAlgebra A] (n : ℕ) :
    IsChainBounded A n ↔
      ∀ {m : ℕ}, m + 1 = n → ∀ a : Fin (m + 2) → A,
        supFin (fun i : Fin (m + 1) ↦ a i.castSucc ⇨ a i.succ) = ⊤ := Iff.rfl

/-- Every linearly ordered bounded lattice with Heyting implication satisfies `IsPrelinear`. -/
theorem isPrelinear_of_linearOrder (A : Type*) [LinearOrder A] [BoundedOrder A] :
    @IsPrelinear A
      (LinearOrder.toBiheytingAlgebra A).toHeytingAlgebra.toGeneralizedHeytingAlgebra :=
  fun a b ↦ by
    let inst := LinearOrder.toBiheytingAlgebra A
    change (b ⇨ a) ⊔ (a ⇨ b) = ⊤
    rcases le_total a b with hab | hba
    · simp [himp_eq_top_iff.mpr hab]
    · simp [himp_eq_top_iff.mpr hba]

/-- The `(k + 1)`-element Gödel chain `Fin (k + 1)` is `n`-chain bounded whenever `k < n`. -/
theorem isChainBounded_fin_of_lt {k n : ℕ} (hkn : k < n) : IsChainBounded (Fin (k + 1)) n := by
  intro m hm a
  rw [supFin_eq_top_iff_of_linearOrder]
  by_contra hnone
  push Not at hnone
  have hdec : ∀ i : Fin (m + 1), a i.succ < a i.castSucc := fun i ↦ by
    have hne : a i.castSucc ⇨ a i.succ ≠ ⊤ := hnone i
    rw [ne_eq, himp_eq_top_iff, not_le] at hne
    exact hne
  have hdrop : ∀ j : ℕ, (hj : j ≤ m + 1) →
      (a ⟨j, by omega⟩).val + j ≤ (a ⟨0, Nat.zero_lt_succ _⟩).val := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ m + 1 := Nat.le_of_succ_le hj
      have hi : j < m + 1 := hj
      have hstep : a ⟨j + 1, by omega⟩ < a ⟨j, by omega⟩ := by
        simpa [Fin.castSucc, Fin.succ] using hdec ⟨j, hi⟩
      have hval : (a ⟨j + 1, by omega⟩).val + 1 ≤ (a ⟨j, by omega⟩).val :=
        Nat.succ_le_of_lt (Fin.lt_def.mp hstep)
      have := ih hj'
      omega
  have hfin := hdrop (m + 1) le_rfl
  have hbound : (a ⟨0, Nat.zero_lt_succ _⟩).val ≤ k := Nat.le_of_lt_succ (a _).isLt
  omega

/-- Negative chain-boundedness witness: `Fin 3` is not `2`-chain bounded (`[2, 1, 0]` fails). -/
theorem not_isChainBounded_fin_three_two : ¬ IsChainBounded (Fin 3) 2 := by
  intro h
  have h2 := h (m := 1) rfl fun i : Fin 3 ↦ match i with | 0 => 2 | 1 => 1 | 2 => 0
  exact absurd h2 (by decide)

end GeneralizedHeytingAlgebra

namespace Paraconsistent

/-! ### Fidel Structures, Substructures, Canonical Examples, and Valuations -/

/-- A **Fidel structure** (or $C_\omega$-structure) over a generalized Heyting algebra `A`
equips each element `x : A` with a nonempty set `negSet x : Set A` of admissible negation values
satisfying `x ⊔ y = ⊤` for every `y ∈ negSet x` and `∃ z ∈ negSet y, z ≤ x`. -/
@[ext] structure FidelStructure (A : Type u) [GeneralizedHeytingAlgebra A] : Type u where
  /-- Set of admissible negation values at `x : A`. -/
  negSet : A → Set A
  /-- Every element admits at least one admissible negation value. -/
  nonempty_negSet : ∀ x : A, (negSet x).Nonempty
  /-- Every admissible negation `y ∈ negSet x` validates `x ⊔ y = ⊤`. -/
  sup_eq_top_of_mem : ∀ ⦃x y : A⦄, y ∈ negSet x → x ⊔ y = ⊤
  /-- Every `y ∈ negSet x` admits a double-negation witness `z ∈ negSet y` below `x`. -/
  exists_le_of_mem : ∀ ⦃x y : A⦄, y ∈ negSet x → ∃ z ∈ negSet y, z ≤ x

namespace FidelStructure

/-- The **saturated Fidel structure** on a generalized Heyting algebra `A`, with
`negSet x := {y : A | x ⊔ y = ⊤}`. -/
def saturated (A : Type u) [GeneralizedHeytingAlgebra A] : FidelStructure A where
  negSet x := {y : A | x ⊔ y = ⊤}
  nonempty_negSet _ := ⟨⊤, by simp⟩
  sup_eq_top_of_mem {_ _} h := h
  exists_le_of_mem {x y} hy := ⟨x, by simpa [sup_comm] using hy, le_rfl⟩

/-- The canonical Boolean Fidel structure on any `BooleanAlgebra B` with singleton negation sets
`negSet x = {xᶜ}`. -/
def boolean (B : Type u) [BooleanAlgebra B] : FidelStructure B where
  negSet x := {xᶜ}
  nonempty_negSet x := ⟨xᶜ, by simp⟩
  sup_eq_top_of_mem {_ _} hy := by subst hy; exact sup_compl_eq_top
  exists_le_of_mem {x _} hy := by subst hy; exact ⟨x, by simp, le_rfl⟩

/-- Membership characterization in the canonical Boolean Fidel structure `boolean B`. -/
@[simp, grind =] theorem mem_boolean_negSet_iff {B : Type u} [BooleanAlgebra B] {x y : B} :
    y ∈ (boolean B).negSet x ↔ y = xᶜ := Iff.rfl

section Basic

variable {A : Type u} {B : Type v} [GeneralizedHeytingAlgebra A] [GeneralizedHeytingAlgebra B]

/-- Membership characterization in the saturated Fidel structure `saturated A`. -/
@[simp, grind =] theorem mem_saturated_negSet_iff {x y : A} :
    y ∈ (saturated A).negSet x ↔ x ⊔ y = ⊤ := Iff.rfl

/-- Top `⊤` belongs to `(saturated A).negSet x` for every `x : A`. -/
theorem top_mem_saturated_negSet (x : A) : (⊤ : A) ∈ (saturated A).negSet x := by
  simp

/-- Every element belongs to `(saturated A).negSet ⊤`. -/
@[simp] theorem saturated_negSet_top : (saturated A).negSet ⊤ = Set.univ := by
  ext y; simp

/-- The three-element Fidel structure $\mathcal{M}_3 = \mathrm{saturated}(\mathrm{Fin}\, 3)$ used to
demonstrate paraconsistency of $C_\omega$ and $C_{\omega, 3}$. -/
def m3 : FidelStructure (Fin 3) := saturated (Fin 3)

private lemma fin3_cases (y : Fin 3) : y = 0 ∨ y = 1 ∨ y = 2 := by
  rcases y with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

/-- Explicit negation set at `0 : Fin 3` in `m3`: `m3.negSet 0 = {2}` (representing `{1}`). -/
@[simp] theorem m3_negSet_zero : m3.negSet 0 = {(2 : Fin 3)} := by
  ext y
  rw [m3, mem_saturated_negSet_iff, Set.mem_singleton_iff]
  rcases fin3_cases y with rfl | rfl | rfl <;> decide

/-- Explicit negation set at `1 : Fin 3` in `m3`: `m3.negSet 1 = {2}` (representing `{1}`). -/
@[simp] theorem m3_negSet_one : m3.negSet 1 = {(2 : Fin 3)} := by
  ext y
  rw [m3, mem_saturated_negSet_iff, Set.mem_singleton_iff]
  rcases fin3_cases y with rfl | rfl | rfl <;> decide

/-- Explicit negation set at `2 : Fin 3` in `m3`: `m3.negSet 2 = Set.univ`. -/
@[simp] theorem m3_negSet_two : m3.negSet 2 = Set.univ := by
  have htop : (2 : Fin 3) = ⊤ := rfl
  rw [m3, htop, saturated_negSet_top]

/-- Substructure relation between Fidel structures along a generalized Heyting homomorphism `ι`:
`ι` is injective and maps `S₁.negSet x` into `S₂.negSet (ι x)` for all `x : A`. -/
def IsSubstructure (S₁ : FidelStructure A) (S₂ : FidelStructure B)
    (ι : GeneralizedHeytingHom A B) : Prop :=
  Function.Injective ι ∧ ∀ ⦃x y : A⦄, y ∈ S₁.negSet x → ι y ∈ S₂.negSet (ι x)

/-- Definitional unfolding of `FidelStructure.IsSubstructure`. -/
lemma isSubstructure_def (S₁ : FidelStructure A) (S₂ : FidelStructure B)
    (ι : GeneralizedHeytingHom A B) :
    S₁.IsSubstructure S₂ ι =
      (Function.Injective ι ∧ ∀ ⦃x y : A⦄, y ∈ S₁.negSet x → ι y ∈ S₂.negSet (ι x)) := rfl

/-- Characterization of `FidelStructure.IsSubstructure`. -/
@[grind =] lemma isSubstructure_iff {S₁ : FidelStructure A} {S₂ : FidelStructure B}
    {ι : GeneralizedHeytingHom A B} :
    S₁.IsSubstructure S₂ ι ↔
      Function.Injective ι ∧ ∀ ⦃x y : A⦄, y ∈ S₁.negSet x → ι y ∈ S₂.negSet (ι x) := Iff.rfl

/-- Every Fidel structure on `A` is a same-carrier substructure of `saturated A`. -/
theorem substructure_saturated (S : FidelStructure A) :
    S.IsSubstructure (saturated A) (GeneralizedHeytingHom.id A) :=
  ⟨Function.injective_id, fun _ _ hy ↦ S.sup_eq_top_of_mem hy⟩

/-- Pullback of a Fidel structure along an order isomorphism `e : B ≃o A` between generalized
Heyting algebras. -/
def comapOrderIso (e : B ≃o A) (S : FidelStructure A) : FidelStructure B where
  negSet x := e ⁻¹' S.negSet (e x)
  nonempty_negSet x := by
    obtain ⟨y, hy⟩ := S.nonempty_negSet (e x)
    exact ⟨e.symm y, by simpa using hy⟩
  sup_eq_top_of_mem {x y} hy := by
    apply e.injective
    simpa [map_sup, map_top] using S.sup_eq_top_of_mem hy
  exists_le_of_mem {x y} hy := by
    obtain ⟨z, hzy, hzx⟩ := S.exists_le_of_mem hy
    exact ⟨e.symm z, by simpa using hzy, by simpa using e.symm.monotone hzx⟩

/-- Membership characterization for `FidelStructure.comapOrderIso e S`. -/
@[simp, grind =] theorem mem_comapOrderIso_negSet_iff (e : B ≃o A) (S : FidelStructure A)
    {x y : B} : y ∈ (S.comapOrderIso e).negSet x ↔ e y ∈ S.negSet (e x) := Iff.rfl

end Basic

section Complete

/-- The canonical Boolean generalized Heyting homomorphism `Bool → A` sending `false ↦ ⊥` and
`true ↦ ⊤`. -/
def boolHom (A : Type u) [Order.Frame A] : GeneralizedHeytingHom Bool A where
  toFun b := cond b ⊤ ⊥
  map_sup' a b := by cases a <;> cases b <;> simp
  map_inf' a b := by cases a <;> cases b <;> simp
  map_top' := rfl
  map_himp' a b := by cases a <;> cases b <;> simp

variable {A : Type u} [Order.Frame A]

/-- In any complete Fidel structure (over a frame `A`), the bottom element has unique negation
set `negSet ⊥ = {⊤}`. -/
@[simp] theorem negSet_bot_eq_singleton_top (S : FidelStructure A) : S.negSet ⊥ = {⊤} := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have h := S.sup_eq_top_of_mem hy
    simpa [bot_sup_eq] using h
  · rw [Set.mem_singleton_iff] at hy
    subst hy
    obtain ⟨y₀, hy₀⟩ := S.nonempty_negSet ⊥
    have hy₀_top : y₀ = ⊤ := by simpa [bot_sup_eq] using S.sup_eq_top_of_mem hy₀
    rwa [← hy₀_top]

/-- In any complete Fidel structure, `⊥ ∈ negSet ⊤`. -/
@[simp] theorem bot_mem_negSet_top (S : FidelStructure A) : (⊥ : A) ∈ S.negSet ⊤ := by
  obtain ⟨z, hz, hle⟩ := S.exists_le_of_mem (x := (⊥ : A)) (y := (⊤ : A)) (by simp)
  simpa [le_bot_iff.mp hle] using hz

/-- Action of `FidelStructure.boolHom A` on `Bool`. -/
@[simp, grind =] theorem boolHom_apply (b : Bool) : boolHom A b = cond b ⊤ ⊥ := rfl

/-- The two-element Boolean Fidel structure `FidelStructure.boolean Bool` embeds as a
substructure of any complete Fidel structure `S` (provided `A` is nontrivial). -/
theorem boolSubstructure [Nontrivial A] (S : FidelStructure A) :
    (boolean Bool).IsSubstructure S (boolHom A) := by
  refine ⟨fun a b h ↦ ?_, fun x y hy ↦ ?_⟩
  · cases a <;> cases b
    · rfl
    · simp only [boolHom_apply, Bool.cond_false, Bool.cond_true] at h
      exact absurd h bot_ne_top
    · simp only [boolHom_apply, Bool.cond_false, Bool.cond_true] at h
      exact absurd h.symm bot_ne_top
    · rfl
  · rw [mem_boolean_negSet_iff] at hy
    subst hy
    cases x <;> simp

end Complete

end FidelStructure

/-! ### Fidel Valuations and Recursive Constructions -/

/-- A **Fidel valuation** (`C_ω`-valuation) into a Fidel structure `S` over a generalized Heyting
algebra `A` respects conjunction, disjunction, implication, chooses `v (¬φ) ∈ S.negSet (v φ)`,
and satisfies double-negation contraction `v (¬¬φ) ≤ v φ`. -/
structure FidelValuation (P : Type u) {A : Type v} [GeneralizedHeytingAlgebra A]
    (S : FidelStructure A) : Type (max u v) where
  /-- Underlying truth assignment on formulas. -/
  toFun : ComegaFormula P → A
  /-- Preservation of binary conjunction. -/
  map_and' : ∀ φ ψ, toFun (φ.and ψ) = toFun φ ⊓ toFun ψ
  /-- Preservation of binary disjunction. -/
  map_or' : ∀ φ ψ, toFun (φ.or ψ) = toFun φ ⊔ toFun ψ
  /-- Preservation of binary implication. -/
  map_imp' : ∀ φ ψ, toFun (φ.imp ψ) = toFun φ ⇨ toFun ψ
  /-- Fidel admissibility of negated formula values. -/
  map_neg_mem' : ∀ φ, toFun φ.neg ∈ S.negSet (toFun φ)
  /-- Double-negation contraction law. -/
  map_neg_neg_le' : ∀ φ, toFun φ.neg.neg ≤ toFun φ

end Paraconsistent

end

namespace Paraconsistent

namespace FidelValuation

section Basic

@[expose] public section

variable {P : Type u} {A : Type v} {B : Type w} [GeneralizedHeytingAlgebra A]
  [GeneralizedHeytingAlgebra B] {S : FidelStructure A} {S' : FidelStructure B}

instance instDFunLike : DFunLike (FidelValuation P S) (ComegaFormula P) (fun _ ↦ A) where
  coe v := v.toFun
  coe_injective v₁ v₂ h := by
    cases v₁; cases v₂; congr

/-- Underlying function `v.toFun` agrees with function coercion `⇑v`. -/
@[simp, grind =] lemma toFun_eq_coe (v : FidelValuation P S) : v.toFun = ⇑v := rfl

/-- Extensionality for Fidel valuations. -/
@[ext] theorem ext {v₁ v₂ : FidelValuation P S} (h : ∀ φ, v₁ φ = v₂ φ) : v₁ = v₂ :=
  DFunLike.ext v₁ v₂ h

/-- Fidel valuations map conjunction `φ ∧ ψ` to `v φ ⊓ v ψ`. -/
@[simp, grind =] theorem map_and (v : FidelValuation P S) (φ ψ : ComegaFormula P) :
    v (φ.and ψ) = v φ ⊓ v ψ := v.map_and' φ ψ

/-- Fidel valuations map disjunction `φ ∨ ψ` to `v φ ⊔ v ψ`. -/
@[simp, grind =] theorem map_or (v : FidelValuation P S) (φ ψ : ComegaFormula P) :
    v (φ.or ψ) = v φ ⊔ v ψ := v.map_or' φ ψ

/-- Fidel valuations map implication `φ → ψ` to `v φ ⇨ v ψ`. -/
@[simp, grind =] theorem map_imp (v : FidelValuation P S) (φ ψ : ComegaFormula P) :
    v (φ.imp ψ) = v φ ⇨ v ψ := v.map_imp' φ ψ

/-- Fidel valuations map bi-implication `φ ↔ ψ` to `(v φ ⇨ v ψ) ⊓ (v ψ ⇨ v φ)`. -/
@[simp, grind =] theorem map_biimp (v : FidelValuation P S) (φ ψ : ComegaFormula P) :
    v (φ.biimp ψ) = (v φ ⇨ v ψ) ⊓ (v ψ ⇨ v φ) := by
  simp [ComegaFormula.biimp_def]

/-- `v (¬φ)` lies in `S.negSet (v φ)`. -/
theorem map_neg_mem (v : FidelValuation P S) (φ : ComegaFormula P) :
    v φ.neg ∈ S.negSet (v φ) := v.map_neg_mem' φ

/-- Double-negation contraction `v (¬¬φ) ≤ v φ`. -/
theorem map_neg_neg_le (v : FidelValuation P S) (φ : ComegaFormula P) :
    v φ.neg.neg ≤ v φ := v.map_neg_neg_le' φ

/-- `v (φ ∨ ¬φ) = ⊤` for every Fidel valuation `v` and formula `φ`. -/
theorem map_or_neg (v : FidelValuation P S) (φ : ComegaFormula P) :
    v (φ.or φ.neg) = ⊤ := by
  rw [map_or]
  exact S.sup_eq_top_of_mem (v.map_neg_mem φ)

/-- `v (¬¬φ → φ) = ⊤` for every Fidel valuation `v` and formula `φ`. -/
theorem map_neg_neg_imp (v : FidelValuation P S) (φ : ComegaFormula P) :
    v (φ.neg.neg.imp φ) = ⊤ := by
  rw [map_imp, himp_eq_top_iff]
  exact v.map_neg_neg_le φ

/-- Finite-disjunction evaluation `v (foldOrFin f) = supFin (fun i ↦ v (f i))`. -/
@[simp] theorem map_foldOrFin (v : FidelValuation P S) :
    ∀ {k : ℕ} (f : Fin (k + 1) → ComegaFormula P),
      v (ComegaFormula.foldOrFin f) = GeneralizedHeytingAlgebra.supFin fun i ↦ v (f i)
  | 0, _ => rfl
  | _ + 1, f => by
    simp [ComegaFormula.foldOrFin_succ, GeneralizedHeytingAlgebra.supFin_succ,
      map_foldOrFin v (fun i ↦ f i.succ)]

/-- Gödel finite-chain schema evaluation. -/
@[simp] theorem map_godelSchema (v : FidelValuation P S) {m : ℕ}
    (g : Fin (m + 2) → ComegaFormula P) :
    v (ComegaFormula.godelSchema g) =
      GeneralizedHeytingAlgebra.supFin fun i : Fin (m + 1) ↦ v (g i.castSucc) ⇨ v (g i.succ) := by
  simp [ComegaFormula.godelSchema_def]

/-- Satisfaction of a theory `Γ : Set (ComegaFormula P)` by a Fidel valuation `v`:
`v ψ = ⊤` for every `ψ ∈ Γ`. -/
def ModelsTheory (v : FidelValuation P S) (Γ : Set (ComegaFormula P)) : Prop :=
  ∀ ψ ∈ Γ, v ψ = ⊤

/-- Definitional unfolding of `FidelValuation.ModelsTheory`. -/
lemma modelsTheory_def (v : FidelValuation P S) (Γ : Set (ComegaFormula P)) :
    v.ModelsTheory Γ = ∀ ψ ∈ Γ, v ψ = ⊤ := rfl

/-- Characterization of `FidelValuation.ModelsTheory`. -/
@[grind =] lemma modelsTheory_iff {v : FidelValuation P S} {Γ : Set (ComegaFormula P)} :
    v.ModelsTheory Γ ↔ ∀ ψ ∈ Γ, v ψ = ⊤ := Iff.rfl

/-- Every Fidel valuation models the empty theory. -/
@[simp] theorem modelsTheory_empty (v : FidelValuation P S) : v.ModelsTheory ∅ :=
  fun _ h ↦ False.elim h

/-- Pushforward of a Fidel valuation along a morphism of Fidel structures
`ι : GeneralizedHeytingHom A B` preserving `negSet`. -/
def postcomp (v : FidelValuation P S) (ι : GeneralizedHeytingHom A B)
    (hι : ∀ ⦃x y : A⦄, y ∈ S.negSet x → ι y ∈ S'.negSet (ι x)) : FidelValuation P S' where
  toFun φ := ι (v φ)
  map_and' φ ψ := by simp
  map_or' φ ψ := by simp
  map_imp' φ ψ := by simp
  map_neg_mem' φ := hι (v.map_neg_mem φ)
  map_neg_neg_le' φ := ι.monotone (v.map_neg_neg_le φ)

/-- Pointwise evaluation of `FidelValuation.postcomp`. -/
@[simp, grind =] theorem postcomp_apply (v : FidelValuation P S) (ι : GeneralizedHeytingHom A B)
    (hι : ∀ ⦃x y : A⦄, y ∈ S.negSet x → ι y ∈ S'.negSet (ι x)) (φ : ComegaFormula P) :
    v.postcomp ι hι φ = ι (v φ) := rfl

/-- Along a substructure embedding `S.IsSubstructure S' ι`, the pushforward valuation evaluates `φ`
to `⊤` if and only if `v φ = ⊤`. -/
theorem postcomp_eq_top_iff (v : FidelValuation P S) {ι : GeneralizedHeytingHom A B}
    (hsub : S.IsSubstructure S' ι) (φ : ComegaFormula P) :
    v.postcomp ι hsub.2 φ = ⊤ ↔ v φ = ⊤ := by
  rw [postcomp_apply, ← ι.map_top]
  exact hsub.1.eq_iff

/-- Pullback of a Fidel valuation `v` on `A` along an order isomorphism `e : B ≃o A`. -/
def postcompOrderIso (e : B ≃o A) (v : FidelValuation P S) :
    FidelValuation P (S.comapOrderIso e) where
  toFun φ := e.symm (v φ)
  map_and' φ ψ := by
    apply e.injective
    simp
  map_or' φ ψ := by
    apply e.injective
    simp
  map_imp' φ ψ := by
    apply eq_of_forall_le_iff
    intro c
    rw [e.le_symm_apply, map_imp, le_himp_iff]
    symm
    rw [le_himp_iff, e.le_symm_apply, map_inf, e.apply_symm_apply]
  map_neg_mem' φ := by
    rw [FidelStructure.mem_comapOrderIso_negSet_iff]
    simpa using v.map_neg_mem φ
  map_neg_neg_le' φ := e.symm.monotone (v.map_neg_neg_le φ)

/-- Pointwise evaluation of `FidelValuation.postcompOrderIso`. -/
@[simp, grind =] theorem postcompOrderIso_apply (e : B ≃o A) (v : FidelValuation P S)
    (φ : ComegaFormula P) : v.postcompOrderIso e φ = e.symm (v φ) := rfl

/-- Evaluation under `postcompOrderIso` reaches `⊤` iff `v φ = ⊤`. -/
theorem postcompOrderIso_eq_top_iff (e : B ≃o A) (v : FidelValuation P S)
    (φ : ComegaFormula P) : v.postcompOrderIso e φ = ⊤ ↔ v φ = ⊤ := by
  rw [postcompOrderIso_apply, OrderIso.symm_apply_eq, map_top]

end

end Basic

section Constructors

public section

variable {P : Type u} {A : Type v} [GeneralizedHeytingAlgebra A]

private noncomputable def ofFunPair (S : FidelStructure A) (v₀ : P → A) :
    ComegaFormula P → {p : A × A // p.2 ∈ S.negSet p.1}
  | .var p => ⟨(v₀ p, (S.nonempty_negSet (v₀ p)).choose), (S.nonempty_negSet (v₀ p)).choose_spec⟩
  | .and φ ψ =>
      let a := (ofFunPair S v₀ φ).val.1 ⊓ (ofFunPair S v₀ ψ).val.1
      ⟨(a, (S.nonempty_negSet a).choose), (S.nonempty_negSet a).choose_spec⟩
  | .or φ ψ =>
      let a := (ofFunPair S v₀ φ).val.1 ⊔ (ofFunPair S v₀ ψ).val.1
      ⟨(a, (S.nonempty_negSet a).choose), (S.nonempty_negSet a).choose_spec⟩
  | .imp φ ψ =>
      let a := (ofFunPair S v₀ φ).val.1 ⇨ (ofFunPair S v₀ ψ).val.1
      ⟨(a, (S.nonempty_negSet a).choose), (S.nonempty_negSet a).choose_spec⟩
  | .neg φ =>
      let r := ofFunPair S v₀ φ
      let w := S.exists_le_of_mem r.property
      ⟨(r.val.2, Exists.choose w), (Exists.choose_spec w).1⟩

/-- Extend any atomic assignment `v₀ : P → A` to a Fidel valuation into an arbitrary Fidel
structure `S : FidelStructure A`. -/
noncomputable def ofFun (S : FidelStructure A) (v₀ : P → A) : FidelValuation P S where
  toFun φ := (ofFunPair S v₀ φ).val.1
  map_and' _ _ := rfl
  map_or' _ _ := rfl
  map_imp' _ _ := rfl
  map_neg_mem' φ := (ofFunPair S v₀ φ).property
  map_neg_neg_le' φ := (Exists.choose_spec (S.exists_le_of_mem (ofFunPair S v₀ φ).property)).2

/-- `FidelValuation.ofFun S v₀` extends `v₀` on atomic variables. -/
@[simp] theorem ofFun_var (S : FidelStructure A) (v₀ : P → A) (p : P) :
    ofFun S v₀ (.var p) = v₀ p := by
  change (ofFunPair S v₀ (.var p)).val.1 = v₀ p
  rfl

private def standardFun (v₀ : P → A) : ComegaFormula P → A
  | .var p => v₀ p
  | .and φ ψ => standardFun v₀ φ ⊓ standardFun v₀ ψ
  | .or φ ψ => standardFun v₀ φ ⊔ standardFun v₀ ψ
  | .imp φ ψ => standardFun v₀ φ ⇨ standardFun v₀ ψ
  | .neg (.neg φ) => standardFun v₀ φ
  | .neg _ => ⊤

private lemma standardFun_neg_of_ne_neg (v₀ : P → A) {φ : ComegaFormula P}
    (hne : ∀ ψ : ComegaFormula P, φ ≠ ψ.neg) : standardFun v₀ φ.neg = ⊤ := by
  cases φ with
  | neg ψ => exact absurd rfl (hne ψ)
  | var _ | and _ _ | or _ _ | imp _ _ => rfl

private lemma standardFun_negPow (v₀ : P → A) {χ : ComegaFormula P}
    (hne : ∀ ψ : ComegaFormula P, χ ≠ ψ.neg) :
    ∀ n : ℕ, standardFun v₀ (ComegaFormula.negPow n χ) =
      if n % 2 = 0 then standardFun v₀ χ else ⊤
  | 0 => by simp
  | 1 => by simp [standardFun_neg_of_ne_neg v₀ hne]
  | n + 2 => by
    rw [ComegaFormula.negPow_succ, ComegaFormula.negPow_succ]
    change standardFun v₀ (ComegaFormula.negPow n χ) =
      if (n + 2) % 2 = 0 then standardFun v₀ χ else ⊤
    rw [standardFun_negPow v₀ hne n]
    simp

/-- The **standard parity Fidel valuation** into any Fidel structure `S` satisfying
`∀ x, ⊤ ∈ S.negSet x` and `S.negSet ⊤ = Set.univ` (in particular, any saturated structure). It
satisfies `v (¬¬φ) = v φ` everywhere and `v (¬φ) = ⊤` when `φ` is not negated. -/
def standard (S : FidelStructure A) (htop : ∀ x : A, ⊤ ∈ S.negSet x)
    (huniv : S.negSet ⊤ = Set.univ) (v₀ : P → A) : FidelValuation P S where
  toFun := standardFun v₀
  map_and' _ _ := rfl
  map_or' _ _ := rfl
  map_imp' _ _ := rfl
  map_neg_mem' φ := by
    let k := φ.negCount
    let χ := φ.unneg
    have hne : ∀ ψ : ComegaFormula P, χ ≠ ψ.neg := ComegaFormula.unneg_ne_neg φ
    have hde : φ = ComegaFormula.negPow k χ := (ComegaFormula.negPow_unneg φ).symm
    have hs1 := standardFun_negPow v₀ hne k
    have hs2 := standardFun_negPow v₀ hne (k + 1)
    rw [← hde] at hs1
    rw [ComegaFormula.negPow_succ, ← hde] at hs2
    rw [hs1, hs2]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp [hk, hk1, htop]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1, huniv]
  map_neg_neg_le' _ := le_rfl

/-- `FidelValuation.standard` extends `v₀` on atomic variables. -/
@[simp] theorem standard_var (S : FidelStructure A) (htop : ∀ x : A, ⊤ ∈ S.negSet x)
    (huniv : S.negSet ⊤ = Set.univ) (v₀ : P → A) (p : P) :
    standard S htop huniv v₀ (.var p) = v₀ p := by
  change standardFun v₀ (.var p) = v₀ p
  rfl

/-- `FidelValuation.standard` preserves truth values under double negation:
`v (¬¬φ) = v φ`. -/
@[simp] theorem standard_neg_neg (S : FidelStructure A) (htop : ∀ x : A, ⊤ ∈ S.negSet x)
    (huniv : S.negSet ⊤ = Set.univ) (v₀ : P → A) (φ : ComegaFormula P) :
    standard S htop huniv v₀ φ.neg.neg = standard S htop huniv v₀ φ := by
  change standardFun v₀ φ.neg.neg = standardFun v₀ φ
  rfl

/-- On any formula `φ` that does not start with a negation constructor,
`FidelValuation.standard` assigns `v (¬φ) = ⊤`. -/
theorem standard_neg_of_ne_neg (S : FidelStructure A) (htop : ∀ x : A, ⊤ ∈ S.negSet x)
    (huniv : S.negSet ⊤ = Set.univ) (v₀ : P → A) {φ : ComegaFormula P}
    (hne : ∀ ψ : ComegaFormula P, φ ≠ ψ.neg) :
    standard S htop huniv v₀ φ.neg = ⊤ :=
  standardFun_neg_of_ne_neg v₀ hne

/-- Parity formula for iterated negations of a non-negated core `χ` under
`FidelValuation.standard`: even powers evaluate to `v χ` and odd powers to `⊤`. -/
@[simp] theorem standard_negPow (S : FidelStructure A) (htop : ∀ x : A, ⊤ ∈ S.negSet x)
    (huniv : S.negSet ⊤ = Set.univ) (v₀ : P → A) {χ : ComegaFormula P}
    (hne : ∀ ψ : ComegaFormula P, χ ≠ ψ.neg) (n : ℕ) :
    standard S htop huniv v₀ (ComegaFormula.negPow n χ) =
      if n % 2 = 0 then standard S htop huniv v₀ χ else ⊤ :=
  standardFun_negPow v₀ hne n

end

end Constructors

end FidelValuation

end Paraconsistent
