module

public import PaperLib.Logic.Intuitionistic.Predicate.Syntax

/-!
# Intuitionistic First-Order Hilbert Calculus

Hilbert-style deductive calculus (`IntBoundedFormula.Provable`) for intuitionistic first-order logic
over an arbitrary language `L : Language.{u, v}` and free-variable type `α : Type u'`, together with
propositional combinators, propositional-tautology lifting (`IntFormula.provable_toFirstOrder`),
syntactic compactness (`Provable.exists_finset_subset`), the closed-formula deduction theorem
(`provable_imp_iff_provable_insert`, `provable_imp_of_finset_closed`), universal-closure
equivalences (`provable_alls_iff`, `provable_univCloseList_iff`), `.alls`-closed canonical
intermediate predicate schema sets (`linSchemas`, `cdSchemas`, `gdmSchemas`, `dneSchemas`) with
`[Infinite α]` depth-`0` reductions, deductive provability predicates (`IntFOProvable`,
`LinFOProvable`, `GdFOProvable`, `ClFOProvable`), and derived intermediate principles (Frobenius,
generalized De Morgan, and classical double-negation elimination).

## Main declarations

- `FirstOrder.Language.IntBoundedFormula.liftSentence`,
  `FirstOrder.Language.IntBoundedFormula.bigAnd`: lifting `0`-bound formulas past `n` bound
  quantifiers and finite-list conjunctions.
- `FirstOrder.Language.IntBoundedFormula.Provable`,
  `FirstOrder.Language.IntBoundedFormula.Provable.mono`,
  `FirstOrder.Language.IntBoundedFormula.Provable.of_forall_provable`,
  `FirstOrder.Language.IntBoundedFormula.Provable.exists_finset_subset`: intuitionistic first-order
  Hilbert provability, monotonicity, cut admissibility, and syntactic compactness.
- `FirstOrder.Language.IntBoundedFormula.Provable.imp_refl`,
  `FirstOrder.Language.IntBoundedFormula.Provable.imp_trans`,
  `FirstOrder.Language.IntBoundedFormula.Provable.top`,
  `FirstOrder.Language.IntBoundedFormula.Provable.and_intro`,
  `FirstOrder.Language.IntBoundedFormula.Provable.and_elim_left`,
  `FirstOrder.Language.IntBoundedFormula.Provable.and_elim_right`,
  `FirstOrder.Language.IntBoundedFormula.Provable.or_elim`,
  `FirstOrder.Language.IntBoundedFormula.Provable.or_imp_iff`,
  `FirstOrder.Language.IntBoundedFormula.Provable.imp_and_iff`,
  `FirstOrder.Language.IntBoundedFormula.Provable.and_imp_iff`,
  `FirstOrder.Language.IntBoundedFormula.Provable.liftSentence_of_provable`,
  `IntFormula.provable_toFirstOrder_of_intProvable`,
  `IntFormula.provable_toFirstOrder`: Hilbert combinators at arbitrary bound depth `n` and
  propositional embedding lifting.
- `FirstOrder.Language.IntBoundedFormula.provable_imp_liftSentence_of_insert`,
  `FirstOrder.Language.IntBoundedFormula.provable_imp_iff_provable_insert`,
  `FirstOrder.Language.IntBoundedFormula.provable_imp_of_finset_closed`,
  `FirstOrder.Language.IntBoundedFormula.provable_alls_iff`,
  `FirstOrder.Language.IntBoundedFormula.provable_univCloseList_iff`,
  `FirstOrder.Language.IntBoundedFormula.provable_all_openVar_imp`: closed-formula deduction
  theorem, finite-theory implication reduction, and universal-closure equivalences.
- `FirstOrder.Language.linSchemas`, `FirstOrder.Language.cdSchemas`,
  `FirstOrder.Language.gdmSchemas`, `FirstOrder.Language.dneSchemas`,
  `FirstOrder.Language.provable_linSchemas_of_depthZero`,
  `FirstOrder.Language.provable_cdSchemas_of_depthZero`,
  `FirstOrder.Language.provable_gdmSchemas_of_depthZero`,
  `FirstOrder.Language.provable_dneSchemas_of_depthZero`,
  `FirstOrder.Language.IntFOProvable`, `FirstOrder.Language.LinFOProvable`,
  `FirstOrder.Language.GdFOProvable`, `FirstOrder.Language.ClFOProvable`: `.alls`-closed
  intermediate and classical predicate axiom schemas, `[Infinite α]` depth-`0` reductions, and
  deductive provability predicates.
- `FirstOrder.Language.IntBoundedFormula.provable_frobenius`,
  `FirstOrder.Language.IntBoundedFormula.provable_gdmFormula_of_lin`,
  `FirstOrder.Language.IntBoundedFormula.provable_lin_of_gdm`,
  `FirstOrder.Language.IntBoundedFormula.provable_all_imp_substFree`,
  `FirstOrder.Language.IntBoundedFormula.provable_substFree_imp_ex`,
  `FirstOrder.Language.IntBoundedFormula.provable_cdFormulaVar_of_cd`: textbook quantifier and
  intermediate predicate derivations.

## References

* A. Avron (1987, 1991, 1996), hypersequent calculi HLK/HLJ/HLJ'/(com) papers (e.g.
  'Hypersequents, logical consequence and intermediate logics for concurrency', Ann. Math.
  Artif. Intell. 4, 1991) — mentioned inline in Hypersequent.lean but lacking a '## References'
  docstring.
* M. Dummett (1959), 'A propositional calculus with denumerable matrix', J. Symbolic Logic
  24(2), 97-106 — classical reference for Gödel-Dummett logic (GDProvable) missing in
  Hypersequent.lean.
* Takuma Imamura, Shuya Matsumoto, Shin Quawai, *Hypersequent Calculi for Intermediate Predicate
  Logics*, arXiv:2109.09591 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u u' v w

namespace FirstOrder.Language

open FirstOrder

namespace IntBoundedFormula

/-! ### 1. Sentence Lifting and Finite Conjunctions -/

section LiftSentenceAndBigAnd

variable {L : Language.{u, v}} {α : Type u'}

/-- Lifts a `0`-bound formula `σ : L.IntFormula α` to bound level `n` by iterated `liftAt 1`. -/
@[expose] def liftSentence : ∀ (n : ℕ), L.IntFormula α → L.IntBoundedFormula α n
  | 0, σ => σ
  | n + 1, σ => (liftSentence n σ).liftAt 1 n

@[simp, grind =] lemma liftSentence_zero (σ : L.IntFormula α) :
    liftSentence 0 σ = σ := rfl

@[simp, grind =] lemma liftSentence_succ (n : ℕ) (σ : L.IntFormula α) :
    liftSentence (n + 1) σ = (liftSentence n σ).liftAt 1 n := rfl

/-- Lifts a `0`-bound formula `σ` to bound level `1` via `liftAt 1 0`. -/
lemma liftSentence_one (σ : L.IntFormula α) :
    liftSentence 1 σ = σ.liftAt 1 0 := rfl

@[simp, grind =] theorem freeVarFinset_liftSentence [DecidableEq α] (n : ℕ)
    (σ : L.IntFormula α) :
    (liftSentence n σ).freeVarFinset = σ.freeVarFinset := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp, grind =] theorem liftSentence_falsum (n : ℕ) :
    liftSentence n (falsum : L.IntFormula α) = falsum := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp, grind =] theorem liftSentence_and (n : ℕ) (φ ψ : L.IntFormula α) :
    liftSentence n (φ.and ψ) = (liftSentence n φ).and (liftSentence n ψ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp, grind =] theorem liftSentence_or (n : ℕ) (φ ψ : L.IntFormula α) :
    liftSentence n (φ.or ψ) = (liftSentence n φ).or (liftSentence n ψ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp, grind =] theorem liftSentence_imp (n : ℕ) (φ ψ : L.IntFormula α) :
    liftSentence n (φ.imp ψ) = (liftSentence n φ).imp (liftSentence n ψ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp, grind =] theorem liftSentence_top (n : ℕ) :
    liftSentence n (top : L.IntFormula α) = top := by
  simp [top_def]

@[simp, grind =] theorem liftSentence_neg (n : ℕ) (φ : L.IntFormula α) :
    liftSentence n φ.neg = (liftSentence n φ).neg := by
  simp [neg_def]

@[simp, grind =] theorem liftSentence_biimp (n : ℕ) (φ ψ : L.IntFormula α) :
    liftSentence n (φ.biimp ψ) = (liftSentence n φ).biimp (liftSentence n ψ) := by
  simp [biimp_def]

/-- Right-associated finite conjunction `φ₁ ∧ (φ₂ ∧ ... ∧ ⊤)` of a list of bounded formulas. -/
@[expose] def bigAnd {n : ℕ} : List (L.IntBoundedFormula α n) → L.IntBoundedFormula α n
  | [] => top
  | φ :: fs => φ.and (bigAnd fs)

@[simp, grind =] lemma bigAnd_nil {n : ℕ} :
    bigAnd ([] : List (L.IntBoundedFormula α n)) = top := rfl

@[simp, grind =] lemma bigAnd_cons {n : ℕ} (φ : L.IntBoundedFormula α n)
    (fs : List (L.IntBoundedFormula α n)) :
    bigAnd (φ :: fs) = φ.and (bigAnd fs) := rfl

@[simp, grind =] theorem liftSentence_bigAnd (n : ℕ) (fs : List (L.IntFormula α)) :
    liftSentence n (bigAnd fs) = bigAnd (fs.map (liftSentence n)) := by
  induction fs with
  | nil => simp
  | cons φ fs ih => simp [ih]

@[grind =] theorem mem_freeVarFinset_bigAnd [DecidableEq α] {n : ℕ}
    {fs : List (L.IntBoundedFormula α n)} {x : α} :
    x ∈ (bigAnd fs).freeVarFinset ↔ ∃ φ ∈ fs, x ∈ φ.freeVarFinset := by
  induction fs with
  | nil => simp
  | cons φ fs ih =>
    simp only [bigAnd_cons, freeVarFinset_and, Finset.mem_union, ih, List.mem_cons]
    exact ⟨by rintro (hx | ⟨ψ, hψ, hx⟩); exacts [⟨φ, .inl rfl, hx⟩, ⟨ψ, .inr hψ, hx⟩],
      by rintro ⟨ψ, rfl | hψ, hx⟩; exacts [.inl hx, .inr ⟨ψ, hψ, hx⟩]⟩

end LiftSentenceAndBigAnd

/-! ### 2. Intuitionistic First-Order Hilbert Calculus -/

/-- Intuitionistic first-order Hilbert provability `Provable Ax φ` from an axiom set
`Ax : Set (L.IntFormula α)`. -/
inductive Provable {L : Language.{u, v}} {α : Type u'} (Ax : Set (L.IntFormula α)) :
    ∀ {n : ℕ}, L.IntBoundedFormula α n → Prop
  /-- Axiom / hypothesis lookup at bound level `0`. -/
  | hyp {φ : L.IntFormula α} (h : φ ∈ Ax) : Provable Ax φ
  /-- Modus ponens at arbitrary bound depth `n`. -/
  | mp {n : ℕ} {φ ψ : L.IntBoundedFormula α n} :
      Provable Ax (φ.imp ψ) → Provable Ax φ → Provable Ax ψ
  /-- Universal generalization over the outermost bound variable. -/
  | gen {n : ℕ} {φ : L.IntBoundedFormula α (n + 1)} :
      Provable Ax φ → Provable Ax φ.all
  /-- Free-variable universal generalization at bound level `0`. -/
  | genFree [DecidableEq α] (x : α) {φ : L.IntFormula α} :
      Provable Ax φ → Provable Ax (φ.abstractVar x).all
  /-- Weakening by introducing a vacuous bound variable at index `n`. -/
  | weaken {n : ℕ} {φ : L.IntBoundedFormula α n} :
      Provable Ax φ → Provable Ax (φ.liftAt 1 n)
  /-- Propositional implication axiom `(I1)`: `φ → (ψ → φ)`. -/
  | propI1 {n : ℕ} (φ ψ : L.IntBoundedFormula α n) : Provable Ax (φ.imp (ψ.imp φ))
  /-- Propositional implication distribution axiom `(I2)`:
  `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | propI2 {n : ℕ} (φ ψ χ : L.IntBoundedFormula α n) :
      Provable Ax ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Propositional conjunction left elimination `(C1)`: `(φ ∧ ψ) → φ`. -/
  | propC1 {n : ℕ} (φ ψ : L.IntBoundedFormula α n) : Provable Ax ((φ.and ψ).imp φ)
  /-- Propositional conjunction right elimination `(C2)`: `(φ ∧ ψ) → ψ`. -/
  | propC2 {n : ℕ} (φ ψ : L.IntBoundedFormula α n) : Provable Ax ((φ.and ψ).imp ψ)
  /-- Propositional conjunction introduction `(C3)`: `φ → (ψ → (φ ∧ ψ))`. -/
  | propC3 {n : ℕ} (φ ψ : L.IntBoundedFormula α n) :
      Provable Ax (φ.imp (ψ.imp (φ.and ψ)))
  /-- Propositional disjunction left introduction `(D1)`: `φ → (φ ∨ ψ)`. -/
  | propD1 {n : ℕ} (φ ψ : L.IntBoundedFormula α n) : Provable Ax (φ.imp (φ.or ψ))
  /-- Propositional disjunction right introduction `(D2)`: `ψ → (φ ∨ ψ)`. -/
  | propD2 {n : ℕ} (φ ψ : L.IntBoundedFormula α n) : Provable Ax (ψ.imp (φ.or ψ))
  /-- Propositional disjunction elimination `(D3)`:
  `(φ → χ) → ((ψ → χ) → ((φ ∨ ψ) → χ))`. -/
  | propD3 {n : ℕ} (φ ψ χ : L.IntBoundedFormula α n) :
      Provable Ax ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Ex falso quodlibet `(EFQ)`: `⊥ → φ`. -/
  | propEFQ {n : ℕ} (φ : L.IntBoundedFormula α n) : Provable Ax (falsum.imp φ)
  /-- Universal instantiation: `(∀ x, φ(x)) → φ(t)`. -/
  | allInst {n : ℕ} (φ : L.IntBoundedFormula α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
      Provable Ax (φ.all.imp (φ.substLast t))
  /-- Universal distribution across implication:
  `(∀ x, (φ → ψ)) → ((∀ x, φ) → (∀ x, ψ))`. -/
  | allDist {n : ℕ} (φ ψ : L.IntBoundedFormula α (n + 1)) :
      Provable Ax ((φ.imp ψ).all.imp (φ.all.imp ψ.all))
  /-- Vacuous universal introduction: `φ → (∀ x, φ)` when `x` is fresh. -/
  | allVac {n : ℕ} (φ : L.IntBoundedFormula α n) :
      Provable Ax (φ.imp (φ.liftAt 1 n).all)
  /-- Nonempty-domain axiom: `(∀ x, φ) → φ` when `x` does not occur in `φ`. -/
  | allNonempty {n : ℕ} (φ : L.IntBoundedFormula α n) :
      Provable Ax ((φ.liftAt 1 n).all.imp φ)
  /-- Existential introduction: `φ(t) → ∃ x, φ(x)`. -/
  | exIntro {n : ℕ} (φ : L.IntBoundedFormula α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
      Provable Ax ((φ.substLast t).imp φ.ex)
  /-- Existential elimination: `(∀ x, (φ(x) → ψ)) → ((∃ x, φ(x)) → ψ)` when `x` is fresh
  in `ψ`. -/
  | exElim {n : ℕ} (φ : L.IntBoundedFormula α (n + 1)) (ψ : L.IntBoundedFormula α n) :
      Provable Ax ((φ.imp (ψ.liftAt 1 n)).all.imp (φ.ex.imp ψ))

namespace Provable

section Structural

variable {L : Language.{u, v}} {α : Type u'}

/-- Cut admissibility: if `Ax ⊢ φ` and `Ax'` proves every axiom in `Ax`, then `Ax' ⊢ φ`. -/
theorem of_forall_provable {Ax Ax' : Set (L.IntFormula α)} {n : ℕ}
    {φ : L.IntBoundedFormula α n} (h : Provable Ax φ)
    (hAx : ∀ ψ ∈ Ax, Provable Ax' ψ) : Provable Ax' φ := by
  induction h with
  | hyp hmem => exact hAx _ hmem
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | gen _ ih => exact .gen ih
  | genFree x _ ih => exact .genFree x ih
  | weaken _ ih => exact .weaken ih
  | propI1 a b => exact .propI1 a b
  | propI2 a b c => exact .propI2 a b c
  | propC1 a b => exact .propC1 a b
  | propC2 a b => exact .propC2 a b
  | propC3 a b => exact .propC3 a b
  | propD1 a b => exact .propD1 a b
  | propD2 a b => exact .propD2 a b
  | propD3 a b c => exact .propD3 a b c
  | propEFQ a => exact .propEFQ a
  | allInst a t => exact .allInst a t
  | allDist a b => exact .allDist a b
  | allVac a => exact .allVac a
  | allNonempty a => exact .allNonempty a
  | exIntro a t => exact .exIntro a t
  | exElim a b => exact .exElim a b

/-- Monotonicity of `Provable` under axiom-set inclusion `Ax ⊆ Ax'`. -/
theorem mono {Ax Ax' : Set (L.IntFormula α)} (hsub : Ax ⊆ Ax') {n : ℕ}
    {φ : L.IntBoundedFormula α n} (h : Provable Ax φ) : Provable Ax' φ :=
  h.of_forall_provable fun _ hm ↦ .hyp (hsub hm)

/-- Syntactic compactness: every derivation from `Ax` uses only finitely many axioms of `Ax`. -/
theorem exists_finset_subset {Ax : Set (L.IntFormula α)} {n : ℕ}
    {φ : L.IntBoundedFormula α n} (h : Provable Ax φ) :
    ∃ F : Finset (L.IntFormula α), (↑F : Set (L.IntFormula α)) ⊆ Ax ∧ Provable (↑F) φ := by
  classical
  have hE : ((∅ : Finset (L.IntFormula α)) : Set (L.IntFormula α)) ⊆ Ax := by simp
  induction h with
  | @hyp θ hmem =>
    exact ⟨{θ}, by simpa using hmem, .hyp (Finset.mem_coe.mpr (Finset.mem_singleton_self θ))⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨F₁, hsub₁, h₁⟩
    rcases ih₂ with ⟨F₂, hsub₂, h₂⟩
    refine ⟨F₁ ∪ F₂, ?_, .mp (h₁.mono ?_) (h₂.mono ?_)⟩ <;> rw [Finset.coe_union]
    · exact Set.union_subset hsub₁ hsub₂
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  | gen _ ih => rcases ih with ⟨F, hsub, hF⟩; exact ⟨F, hsub, .gen hF⟩
  | genFree x _ ih => rcases ih with ⟨F, hsub, hF⟩; exact ⟨F, hsub, .genFree x hF⟩
  | weaken _ ih => rcases ih with ⟨F, hsub, hF⟩; exact ⟨F, hsub, .weaken hF⟩
  | propI1 a b => exact ⟨∅, hE, .propI1 a b⟩
  | propI2 a b c => exact ⟨∅, hE, .propI2 a b c⟩
  | propC1 a b => exact ⟨∅, hE, .propC1 a b⟩
  | propC2 a b => exact ⟨∅, hE, .propC2 a b⟩
  | propC3 a b => exact ⟨∅, hE, .propC3 a b⟩
  | propD1 a b => exact ⟨∅, hE, .propD1 a b⟩
  | propD2 a b => exact ⟨∅, hE, .propD2 a b⟩
  | propD3 a b c => exact ⟨∅, hE, .propD3 a b c⟩
  | propEFQ a => exact ⟨∅, hE, .propEFQ a⟩
  | allInst a t => exact ⟨∅, hE, .allInst a t⟩
  | allDist a b => exact ⟨∅, hE, .allDist a b⟩
  | allVac a => exact ⟨∅, hE, .allVac a⟩
  | allNonempty a => exact ⟨∅, hE, .allNonempty a⟩
  | exIntro a t => exact ⟨∅, hE, .exIntro a t⟩
  | exElim a b => exact ⟨∅, hE, .exElim a b⟩

/-- Compactness equivalence for `Provable Ax φ`. -/
theorem iff_exists_finset_subset {Ax : Set (L.IntFormula α)} {n : ℕ}
    {φ : L.IntBoundedFormula α n} :
    Provable Ax φ ↔
      ∃ F : Finset (L.IntFormula α), (↑F : Set (L.IntFormula α)) ⊆ Ax ∧ Provable (↑F) φ :=
  ⟨exists_finset_subset, fun ⟨_, hsub, hF⟩ ↦ hF.mono hsub⟩

end Structural

/-! ### 3. Basic Hilbert Combinators -/

section Combinators

variable {L : Language.{u, v}} {α : Type u'}

/-- Reflexivity of provable implication `Ax ⊢ φ → φ` at arbitrary bound depth `n`. -/
theorem imp_refl {Ax : Set (L.IntFormula α)} {n : ℕ} (φ : L.IntBoundedFormula α n) :
    Provable Ax (φ.imp φ) :=
  .mp (.mp (.propI2 φ (φ.imp φ) φ) (.propI1 φ (φ.imp φ))) (.propI1 φ φ)

/-- Transitivity of provable implication at arbitrary bound depth `n`. -/
theorem imp_trans {Ax : Set (L.IntFormula α)} {n : ℕ} {φ ψ χ : L.IntBoundedFormula α n}
    (h₁ : Provable Ax (φ.imp ψ)) (h₂ : Provable Ax (ψ.imp χ)) :
    Provable Ax (φ.imp χ) :=
  .mp (.mp (.propI2 φ ψ χ) (.mp (.propI1 (ψ.imp χ) φ) h₂)) h₁

/-- Syntactic verum `⊤` is provable from any `Ax` at arbitrary bound depth `n`. -/
theorem top {Ax : Set (L.IntFormula α)} {n : ℕ} :
    Provable Ax (IntBoundedFormula.top : L.IntBoundedFormula α n) := by
  rw [top_def]; exact imp_refl falsum

/-- Conjunction introduction at arbitrary bound depth `n`. -/
theorem and_intro {Ax : Set (L.IntFormula α)} {n : ℕ} {φ ψ : L.IntBoundedFormula α n}
    (h₁ : Provable Ax φ) (h₂ : Provable Ax ψ) : Provable Ax (φ.and ψ) :=
  .mp (.mp (.propC3 φ ψ) h₁) h₂

/-- Conjunction left elimination at arbitrary bound depth `n`. -/
theorem and_elim_left {Ax : Set (L.IntFormula α)} {n : ℕ} {φ ψ : L.IntBoundedFormula α n}
    (h : Provable Ax (φ.and ψ)) : Provable Ax φ :=
  .mp (.propC1 φ ψ) h

/-- Conjunction right elimination at arbitrary bound depth `n`. -/
theorem and_elim_right {Ax : Set (L.IntFormula α)} {n : ℕ} {φ ψ : L.IntBoundedFormula α n}
    (h : Provable Ax (φ.and ψ)) : Provable Ax ψ :=
  .mp (.propC2 φ ψ) h

/-- Disjunction elimination at arbitrary bound depth `n`. -/
theorem or_elim {Ax : Set (L.IntFormula α)} {n : ℕ} {φ ψ χ : L.IntBoundedFormula α n}
    (h₁ : Provable Ax (φ.imp χ)) (h₂ : Provable Ax (ψ.imp χ))
    (h₃ : Provable Ax (φ.or ψ)) : Provable Ax χ :=
  .mp (.mp (.mp (.propD3 φ ψ χ) h₁) h₂) h₃

/-- Least-upper-bound universal property of disjunction in `Provable`. -/
theorem or_imp_iff {Ax : Set (L.IntFormula α)} {n : ℕ} {φ ψ χ : L.IntBoundedFormula α n} :
    Provable Ax ((φ.or ψ).imp χ) ↔ Provable Ax (φ.imp χ) ∧ Provable Ax (ψ.imp χ) :=
  ⟨fun h ↦ ⟨imp_trans (.propD1 φ ψ) h, imp_trans (.propD2 φ ψ) h⟩,
    fun ⟨h₁, h₂⟩ ↦ .mp (.mp (.propD3 φ ψ χ) h₁) h₂⟩

/-- Lifts any theorem `σ` at bound level `0` to `liftSentence n σ` at bound level `n`. -/
theorem liftSentence_of_provable {Ax : Set (L.IntFormula α)} {σ : L.IntFormula α}
    (h : Provable Ax σ) : ∀ n : ℕ, Provable Ax (liftSentence n σ)
  | 0 => h
  | n + 1 => weaken (liftSentence_of_provable h n)

/-- Universal monotonicity: `Ax ⊢ φ → ψ` at level `n + 1` lifts to `Ax ⊢ (∀ x, φ) → (∀ x, ψ)`. -/
theorem all_imp_all {Ax : Set (L.IntFormula α)} {n : ℕ}
    {φ ψ : L.IntBoundedFormula α (n + 1)} (h : Provable Ax (φ.imp ψ)) :
    Provable Ax (φ.all.imp ψ.all) :=
  .mp (.allDist φ ψ) (.gen h)

/-- A finite-list conjunction `bigAnd fs` is provable iff every conjunct in `fs` is provable. -/
theorem bigAnd_iff {Ax : Set (L.IntFormula α)} {n : ℕ}
    {fs : List (L.IntBoundedFormula α n)} :
    Provable Ax (bigAnd fs) ↔ ∀ φ ∈ fs, Provable Ax φ := by
  induction fs with
  | nil => simp [top]
  | cons φ fs ih =>
    simp only [bigAnd_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun h ↦ ⟨and_elim_left h, ih.mp (and_elim_right h)⟩,
      fun ⟨h₁, h₂⟩ ↦ and_intro h₁ (ih.mpr h₂)⟩

end Combinators

end Provable

end IntBoundedFormula

end FirstOrder.Language

/-! ### Propositional Lifting and Heyting Combinators -/

section PropositionalLifting

open FirstOrder
open FirstOrder.Language (IntBoundedFormula)
open FirstOrder.Language.IntBoundedFormula

variable {L : Language.{u, v}} {α : Type u'}

/-- Lifts a propositional intuitionistic derivation from `Γ` into `IntBoundedFormula.Provable` at
arbitrary bound depth `n` along `v : P → L.IntBoundedFormula α n`. -/
theorem IntFormula.provable_toFirstOrder_of_intProvable
    {P : Type w} {n : ℕ} {Ax : Set (L.IntFormula α)}
    (v : P → L.IntBoundedFormula α n) {Γ : Set (IntFormula P)}
    {θ : IntFormula P} (h : IntProvable Γ θ)
    (hΓ : ∀ ψ ∈ Γ, Provable Ax (ψ.toFirstOrder v)) :
    Provable Ax (θ.toFirstOrder v) := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axI1 a b => exact .propI1 (a.toFirstOrder v) (b.toFirstOrder v)
  | axI2 a b c => exact .propI2 (a.toFirstOrder v) (b.toFirstOrder v) (c.toFirstOrder v)
  | axC1 a b => exact .propC1 (a.toFirstOrder v) (b.toFirstOrder v)
  | axC2 a b => exact .propC2 (a.toFirstOrder v) (b.toFirstOrder v)
  | axC3 a b => exact .propC3 (a.toFirstOrder v) (b.toFirstOrder v)
  | axD1 a b => exact .propD1 (a.toFirstOrder v) (b.toFirstOrder v)
  | axD2 a b => exact .propD2 (a.toFirstOrder v) (b.toFirstOrder v)
  | axD3 a b c => exact .propD3 (a.toFirstOrder v) (b.toFirstOrder v) (c.toFirstOrder v)
  | axEFQ a => exact .propEFQ (a.toFirstOrder v)

/-- Lifts a pure intuitionistic propositional theorem `∅ ⊢_IPC θ` into
`IntBoundedFormula.Provable` at arbitrary bound depth `n` along `v`. -/
theorem IntFormula.provable_toFirstOrder
    {P : Type w} {n : ℕ} {Ax : Set (L.IntFormula α)}
    (v : P → L.IntBoundedFormula α n) {θ : IntFormula P}
    (h : IntProvable (∅ : Set (IntFormula P)) θ) :
    Provable Ax (θ.toFirstOrder v) :=
  IntFormula.provable_toFirstOrder_of_intProvable v h fun _ hmem ↦ hmem.elim

private lemma provable_of_heyting {k : ℕ} {Ax : Set (L.IntFormula α)} {n : ℕ}
    (v : Fin k → L.IntBoundedFormula α n) (θ : IntFormula (Fin k))
    (h : ∀ (H : Type) [HeytingAlgebra H] (w : Fin k → H), θ.eval w = ⊤) :
    Provable Ax (θ.toFirstOrder v) :=
  IntFormula.provable_toFirstOrder v
    (IntProvable.iff_forall_eval_eq_top.mpr fun H _ w _ ↦ h H w)

/-- Greatest-lower-bound universal property of conjunction in `Provable`. -/
theorem FirstOrder.Language.IntBoundedFormula.Provable.imp_and_iff
    {Ax : Set (L.IntFormula α)} {n : ℕ} {χ φ ψ : L.IntBoundedFormula α n} :
    Provable Ax (χ.imp (φ.and ψ)) ↔ Provable Ax (χ.imp φ) ∧ Provable Ax (χ.imp ψ) := by
  refine ⟨fun h ↦ ⟨Provable.imp_trans h (.propC1 φ ψ), Provable.imp_trans h (.propC2 φ ψ)⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have ht := provable_of_heyting (Ax := Ax) ![χ, φ, ψ]
    (((IntFormula.var 0).imp (IntFormula.var 1)).imp
      (((IntFormula.var 0).imp (IntFormula.var 2)).imp
        ((IntFormula.var 0).imp ((IntFormula.var 1).and (IntFormula.var 2)))))
    fun H _ w ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_and, IntFormula.eval_var,
        himp_eq_top_iff, le_himp_iff]
      exact le_inf ((inf_le_inf_right _ inf_le_left).trans himp_inf_le)
        ((inf_le_inf_right _ inf_le_right).trans himp_inf_le)
  exact .mp (.mp ht h₁) h₂

private lemma provable_curry_imp {Ax : Set (L.IntFormula α)} {n : ℕ}
    (χ φ ψ : L.IntBoundedFormula α n) :
    Provable Ax (((χ.and φ).imp ψ).imp (χ.imp (φ.imp ψ))) :=
  provable_of_heyting ![χ, φ, ψ]
    ((((IntFormula.var 0).and (IntFormula.var 1)).imp (IntFormula.var 2)).imp
      ((IntFormula.var 0).imp ((IntFormula.var 1).imp (IntFormula.var 2))))
    fun H _ w ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_and, IntFormula.eval_var, himp_eq_top_iff]
      rw [le_himp_iff, le_himp_iff, inf_assoc]
      exact himp_inf_le

private lemma provable_uncurry_imp {Ax : Set (L.IntFormula α)} {n : ℕ}
    (χ φ ψ : L.IntBoundedFormula α n) :
    Provable Ax ((χ.imp (φ.imp ψ)).imp ((χ.and φ).imp ψ)) :=
  provable_of_heyting ![χ, φ, ψ]
    (((IntFormula.var 0).imp ((IntFormula.var 1).imp (IntFormula.var 2))).imp
      (((IntFormula.var 0).and (IntFormula.var 1)).imp (IntFormula.var 2)))
    fun H _ w ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_and, IntFormula.eval_var, himp_eq_top_iff]
      rw [le_himp_iff, ← inf_assoc]
      exact (inf_le_inf_right _ himp_inf_le).trans himp_inf_le

/-- Residuation adjunction `(χ ∧ φ) → ψ ↔ χ → (φ → ψ)` in `Provable`. -/
theorem FirstOrder.Language.IntBoundedFormula.Provable.and_imp_iff
    {Ax : Set (L.IntFormula α)} {n : ℕ} {χ φ ψ : L.IntBoundedFormula α n} :
    Provable Ax ((χ.and φ).imp ψ) ↔ Provable Ax (χ.imp (φ.imp ψ)) :=
  ⟨fun h ↦ .mp (provable_curry_imp χ φ ψ) h, fun h ↦ .mp (provable_uncurry_imp χ φ ψ) h⟩

private lemma provable_and_comm_imp {Ax : Set (L.IntFormula α)} {n : ℕ}
    (φ ψ : L.IntBoundedFormula α n) :
    Provable Ax ((φ.and ψ).imp (ψ.and φ)) :=
  provable_of_heyting ![φ, ψ]
    (((IntFormula.var 0).and (IntFormula.var 1)).imp
      ((IntFormula.var 1).and (IntFormula.var 0)))
    fun H _ w ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_and, IntFormula.eval_var,
        himp_eq_top_iff, inf_comm]
      exact le_rfl

private lemma provable_gdm_from_dummett {Ax : Set (L.IntFormula α)} {n : ℕ}
    {γ₁ γ₂ δ : L.IntBoundedFormula α n}
    (hlin : Provable Ax (dummettFormula γ₁ γ₂)) :
    Provable Ax (gdmFormula γ₁ γ₂ δ) := by
  have hdum : Provable Ax ((IntFormula.dummett (.var 0) (.var 1)).toFirstOrder ![γ₁, γ₂, δ]) := by
    simpa [dummettFormula_def] using hlin
  have ht := provable_of_heyting (Ax := Ax) ![γ₁, γ₂, δ]
    ((IntFormula.dummett (.var 0) (.var 1)).imp
      ((((IntFormula.var 0).and (IntFormula.var 1)).imp (IntFormula.var 2)).imp
        (((IntFormula.var 0).imp (IntFormula.var 2)).or
          ((IntFormula.var 1).imp (IntFormula.var 2)))))
    fun H _ w ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_and, IntFormula.eval_or,
        IntFormula.eval_var, IntFormula.dummett_def, himp_eq_top_iff]
      rw [le_himp_iff, inf_sup_right]
      refine sup_le ?_ ?_
      · refine le_sup_of_le_left (le_himp_iff.mpr ?_)
        calc
          ((w 0 ⇨ w 1) ⊓ ((w 0 ⊓ w 1) ⇨ w 2)) ⊓ w 0
            = ((w 0 ⇨ w 1) ⊓ w 0) ⊓ ((w 0 ⊓ w 1) ⇨ w 2) := by ac_rfl
          _ ≤ (w 0 ⊓ w 1) ⊓ ((w 0 ⊓ w 1) ⇨ w 2) :=
            inf_le_inf_right _ (le_inf inf_le_right himp_inf_le)
          _ ≤ w 2 := inf_himp_le
      · refine le_sup_of_le_right (le_himp_iff.mpr ?_)
        calc
          ((w 1 ⇨ w 0) ⊓ ((w 0 ⊓ w 1) ⇨ w 2)) ⊓ w 1
            = ((w 1 ⇨ w 0) ⊓ w 1) ⊓ ((w 0 ⊓ w 1) ⇨ w 2) := by ac_rfl
          _ ≤ (w 0 ⊓ w 1) ⊓ ((w 0 ⊓ w 1) ⇨ w 2) :=
            inf_le_inf_right _ (le_inf himp_inf_le inf_le_right)
          _ ≤ w 2 := inf_himp_le
  simpa [gdmFormula_def] using Provable.mp ht hdum

private lemma provable_dummett_from_gdm {Ax : Set (L.IntFormula α)} {n : ℕ}
    {φ ψ : L.IntBoundedFormula α n}
    (hgdm : Provable Ax (gdmFormula φ ψ (φ.and ψ))) :
    Provable Ax (dummettFormula φ ψ) := by
  rw [gdmFormula_def] at hgdm
  have hor : Provable Ax ((φ.imp (φ.and ψ)).or (ψ.imp (φ.and ψ))) :=
    Provable.mp hgdm (Provable.imp_refl (φ.and ψ))
  have h₁ : Provable Ax ((φ.imp (φ.and ψ)).imp (φ.imp ψ)) :=
    provable_of_heyting ![φ, ψ]
      (((IntFormula.var 0).imp ((IntFormula.var 0).and (IntFormula.var 1))).imp
        ((IntFormula.var 0).imp (IntFormula.var 1)))
      fun H _ w ↦ by
        simp only [IntFormula.eval_imp, IntFormula.eval_and, IntFormula.eval_var,
          himp_eq_top_iff, le_himp_iff]
        exact himp_inf_le.trans inf_le_right
  have h₂ : Provable Ax ((ψ.imp (φ.and ψ)).imp (ψ.imp φ)) :=
    provable_of_heyting ![φ, ψ]
      (((IntFormula.var 1).imp ((IntFormula.var 0).and (IntFormula.var 1))).imp
        ((IntFormula.var 1).imp (IntFormula.var 0)))
      fun H _ w ↦ by
        simp only [IntFormula.eval_imp, IntFormula.eval_and, IntFormula.eval_var,
          himp_eq_top_iff, le_himp_iff]
        exact himp_inf_le.trans inf_le_left
  rw [dummettFormula_def]
  exact Provable.or_elim (Provable.imp_trans h₁ (.propD1 _ _))
    (Provable.imp_trans h₂ (.propD2 _ _)) hor

private lemma provable_not_not_em {Ax : Set (L.IntFormula α)} {n : ℕ}
    (θ : L.IntBoundedFormula α n) :
    Provable Ax (θ.or θ.neg).neg.neg :=
  provable_of_heyting ![θ]
    ((IntFormula.var 0).or (IntFormula.var 0).neg).neg.neg
    fun H _ w ↦ by
      simp only [IntFormula.eval_neg, IntFormula.eval_or, IntFormula.eval_var, compl_sup,
        inf_compl_self, compl_bot]

private lemma provable_em_of_dne_self {Ax : Set (L.IntFormula α)} {n : ℕ}
    {θ : L.IntBoundedFormula α n}
    (hdne : Provable Ax ((θ.or θ.neg).neg.neg.imp (θ.or θ.neg))) :
    Provable Ax (θ.or θ.neg) :=
  .mp hdne (provable_not_not_em θ)

private lemma provable_dummett_of_em {Ax : Set (L.IntFormula α)} {n : ℕ}
    {φ ψ : L.IntBoundedFormula α n} (hem : Provable Ax (φ.or φ.neg)) :
    Provable Ax (dummettFormula φ ψ) := by
  have ht := provable_of_heyting (Ax := Ax) ![φ, ψ]
    (((IntFormula.var 0).or (IntFormula.var 0).neg).imp
      (IntFormula.dummett (.var 0) (.var 1)))
    fun H _ w ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_or, IntFormula.eval_neg,
        IntFormula.eval_var, IntFormula.dummett_def, himp_eq_top_iff]
      refine sup_le (le_sup_of_le_right (le_himp_iff.mpr inf_le_left)) ?_
      refine le_sup_of_le_left (le_himp_iff.mpr ?_)
      rw [compl_inf_self]
      exact bot_le
  simpa [dummettFormula_def] using Provable.mp ht hem

private lemma provable_cdFormula_of_em {Ax : Set (L.IntFormula α)} {n : ℕ}
    {φ : L.IntBoundedFormula α n} (ψ : L.IntBoundedFormula α (n + 1))
    (hem : Provable Ax (φ.or φ.neg)) :
    Provable Ax (cdFormula φ ψ) := by
  have hneg : Provable Ax
      (φ.neg.imp (((φ.liftAt 1 n).or ψ).all.imp (φ.or ψ.all))) := by
    have helim : Provable Ax
        ((φ.liftAt 1 n).neg.imp (((φ.liftAt 1 n).or ψ).imp ψ)) :=
      provable_of_heyting ![φ.liftAt 1 n, ψ]
        ((IntFormula.var 0).neg.imp
          (((IntFormula.var 0).or (IntFormula.var 1)).imp (IntFormula.var 1)))
        fun H _ w ↦ by
          simp only [IntFormula.eval_imp, IntFormula.eval_neg, IntFormula.eval_or,
            IntFormula.eval_var, himp_eq_top_iff, le_himp_iff, inf_sup_left,
            compl_inf_self, bot_sup_eq]
          exact inf_le_right
    have hall : Provable Ax
        ((φ.neg.liftAt 1 n).all.imp (((φ.liftAt 1 n).or ψ).all.imp ψ.all)) :=
      Provable.imp_trans (Provable.all_imp_all helim) (.allDist _ _)
    have h₁ : Provable Ax (φ.neg.imp (((φ.liftAt 1 n).or ψ).all.imp ψ.all)) :=
      Provable.imp_trans (.allVac φ.neg) hall
    have hpost : Provable Ax
        ((((φ.liftAt 1 n).or ψ).all.imp ψ.all).imp
          (((φ.liftAt 1 n).or ψ).all.imp (φ.or ψ.all))) :=
      provable_of_heyting ![((φ.liftAt 1 n).or ψ).all, φ, ψ.all]
        (((IntFormula.var 0).imp (IntFormula.var 2)).imp
          ((IntFormula.var 0).imp ((IntFormula.var 1).or (IntFormula.var 2))))
        fun H _ w ↦ by
          simp only [IntFormula.eval_imp, IntFormula.eval_or, IntFormula.eval_var,
            himp_eq_top_iff, le_himp_iff]
          exact himp_inf_le.trans le_sup_right
    exact Provable.imp_trans h₁ hpost
  have hpos : Provable Ax (φ.imp (((φ.liftAt 1 n).or ψ).all.imp (φ.or ψ.all))) :=
    Provable.imp_trans (.propD1 φ ψ.all) (.propI1 (φ.or ψ.all) _)
  rw [cdFormula_def]
  exact Provable.or_elim hpos hneg hem

end PropositionalLifting

namespace FirstOrder.Language

open FirstOrder

namespace IntBoundedFormula

/-! ### 4. Closed-Formula Deduction Theorem and Universal Closure Equivalences -/

section DeductionAndClosure

variable {L : Language.{u, v}} {α : Type u'}

/-- Deduction theorem for closed hypotheses at arbitrary quantifier depth: if `σ` has no free
variables and `insert σ Ax ⊢ φ`, then `Ax ⊢ liftSentence n σ → φ`. -/
theorem provable_imp_liftSentence_of_insert [inst₀ : DecidableEq α] {Ax : Set (L.IntFormula α)}
    {σ : L.IntFormula α} (hσ : σ.freeVarFinset = ∅) {n : ℕ} {φ : L.IntBoundedFormula α n}
    (h : Provable (insert σ Ax) φ) :
    Provable Ax ((liftSentence n σ).imp φ) := by
  induction h with
  | @hyp θ hmem =>
    rcases Set.mem_insert_iff.mp hmem with hEq | hAx
    · rw [hEq]; exact Provable.imp_refl σ
    · exact .mp (.propI1 θ σ) (.hyp hAx)
  | @mp k φ₁ φ₂ _ _ ih₁ ih₂ =>
    exact .mp (.mp (.propI2 (liftSentence k σ) φ₁ φ₂) ih₁) ih₂
  | @gen k φ₁ _ ih =>
    exact Provable.imp_trans (.allVac (liftSentence k σ)) (Provable.all_imp_all ih)
  | @genFree inst₁ x φ₁ _ ih =>
    obtain rfl := Subsingleton.elim inst₀ inst₁
    have hgen : Provable Ax ((σ.imp φ₁).abstractVar x).all := .genFree x ih
    have hx : x ∉ σ.freeVarFinset := by simp [hσ]
    rw [abstractVar_imp, abstractVar_liftAt_one_zero x σ hx] at hgen
    exact Provable.imp_trans (.allVac σ) (.mp (.allDist (σ.liftAt 1 0) (φ₁.abstractVar x)) hgen)
  | @weaken k φ₁ _ ih =>
    rw [liftSentence_succ, ← liftAt_imp]
    exact Provable.weaken ih
  | @propI1 k a b => exact .mp (.propI1 _ (liftSentence k σ)) (.propI1 a b)
  | @propI2 k a b c => exact .mp (.propI1 _ (liftSentence k σ)) (.propI2 a b c)
  | @propC1 k a b => exact .mp (.propI1 _ (liftSentence k σ)) (.propC1 a b)
  | @propC2 k a b => exact .mp (.propI1 _ (liftSentence k σ)) (.propC2 a b)
  | @propC3 k a b => exact .mp (.propI1 _ (liftSentence k σ)) (.propC3 a b)
  | @propD1 k a b => exact .mp (.propI1 _ (liftSentence k σ)) (.propD1 a b)
  | @propD2 k a b => exact .mp (.propI1 _ (liftSentence k σ)) (.propD2 a b)
  | @propD3 k a b c => exact .mp (.propI1 _ (liftSentence k σ)) (.propD3 a b c)
  | @propEFQ k a => exact .mp (.propI1 _ (liftSentence k σ)) (.propEFQ a)
  | @allInst k a t => exact .mp (.propI1 _ (liftSentence k σ)) (.allInst a t)
  | @allDist k a b => exact .mp (.propI1 _ (liftSentence k σ)) (.allDist a b)
  | @allVac k a => exact .mp (.propI1 _ (liftSentence k σ)) (.allVac a)
  | @allNonempty k a => exact .mp (.propI1 _ (liftSentence k σ)) (.allNonempty a)
  | @exIntro k a t => exact .mp (.propI1 _ (liftSentence k σ)) (.exIntro a t)
  | @exElim k a b => exact .mp (.propI1 _ (liftSentence k σ)) (.exElim a b)

/-- Closed-formula deduction theorem at bound level `0`: if `σ.freeVarFinset = ∅`, then
`Ax ⊢ σ → τ` if and only if `insert σ Ax ⊢ τ`. -/
theorem provable_imp_iff_provable_insert [DecidableEq α] {Ax : Set (L.IntFormula α)}
    {σ : L.IntFormula α} (hσ : σ.freeVarFinset = ∅) (τ : L.IntFormula α) :
    Provable Ax (σ.imp τ) ↔ Provable (insert σ Ax) τ :=
  ⟨fun h ↦ .mp (h.mono (Set.subset_insert σ Ax)) (.hyp (Set.mem_insert σ Ax)),
    fun h ↦ provable_imp_liftSentence_of_insert hσ h⟩

private lemma provable_imp_bigAnd_list [DecidableEq α] {Ax : Set (L.IntFormula α)}
    {fs : List (L.IntFormula α)} (hclosed : ∀ σ ∈ fs, σ.freeVarFinset = ∅)
    {τ : L.IntFormula α} (h : Provable (Ax ∪ {σ | σ ∈ fs}) τ) :
    Provable Ax ((bigAnd fs).imp τ) := by
  induction fs generalizing τ with
  | nil =>
    rw [bigAnd_nil]
    exact .mp (.propI1 τ IntBoundedFormula.top) (h.mono (by simp))
  | cons σ fs ih =>
    have hsub : Ax ∪ {ψ | ψ ∈ σ :: fs} ⊆ insert σ (Ax ∪ {ψ | ψ ∈ fs}) := by
      intro ψ hψ
      rcases hψ with hAx | hmem
      · exact Set.mem_insert_of_mem _ (Or.inl hAx)
      · rcases List.mem_cons.mp hmem with rfl | hfs
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Or.inr hfs)
    have hins : Provable (insert σ (Ax ∪ {ψ | ψ ∈ fs})) τ := h.mono hsub
    have himp : Provable (Ax ∪ {ψ | ψ ∈ fs}) (σ.imp τ) :=
      (provable_imp_iff_provable_insert (hclosed σ List.mem_cons_self) τ).mpr hins
    have hih := ih (fun ψ hψ ↦ hclosed ψ (List.mem_cons_of_mem σ hψ)) himp
    exact Provable.imp_trans (provable_and_comm_imp σ (bigAnd fs)) (Provable.and_imp_iff.mpr hih)

/-- Closed finite-theory deduction: if every formula in `F : Finset (L.IntFormula α)` has no free
variables and `Ax ∪ ↑F ⊢ τ`, then `Ax ⊢ bigAnd F.toList → τ`. -/
theorem provable_imp_of_finset_closed [DecidableEq α] {Ax : Set (L.IntFormula α)}
    {F : Finset (L.IntFormula α)} (hclosed : ∀ σ ∈ F, σ.freeVarFinset = ∅)
    {τ : L.IntFormula α} (h : Provable (Ax ∪ (↑F : Set (L.IntFormula α))) τ) :
    Provable Ax ((bigAnd F.toList).imp τ) := by
  refine provable_imp_bigAnd_list (fun σ hσ ↦ hclosed σ (Finset.mem_toList.mp hσ)) ?_
  refine h.mono ?_
  intro ψ hψ
  rcases hψ with hAx | hF
  · exact Or.inl hAx
  · exact Or.inr (Finset.mem_toList.mpr hF)

/-- Closed finite-theory deduction equivalence: if every formula in `F` is closed, then
`Ax ⊢ bigAnd F.toList → τ` if and only if `Ax ∪ ↑F ⊢ τ`. -/
theorem provable_imp_iff_provable_union_finset [DecidableEq α] {Ax : Set (L.IntFormula α)}
    {F : Finset (L.IntFormula α)} (hclosed : ∀ σ ∈ F, σ.freeVarFinset = ∅)
    (τ : L.IntFormula α) :
    Provable Ax ((bigAnd F.toList).imp τ) ↔ Provable (Ax ∪ (↑F : Set (L.IntFormula α))) τ := by
  refine ⟨fun h ↦ .mp (h.mono Set.subset_union_left) ?_, provable_imp_of_finset_closed hclosed⟩
  exact Provable.bigAnd_iff.mpr fun σ hσ ↦ .hyp (Or.inr (Finset.mem_toList.mp hσ))

/-- Bound universal closure `θ.alls` is provable from `Ax` if and only if `θ` is provable from
`Ax` at bound depth `n`. -/
theorem provable_alls_iff {Ax : Set (L.IntFormula α)} :
    ∀ {n : ℕ} (θ : L.IntBoundedFormula α n), Provable Ax θ.alls ↔ Provable Ax θ
  | 0, _ => Iff.rfl
  | n + 1, θ => by
    rw [alls_succ, provable_alls_iff θ.all]
    refine ⟨fun hall ↦ ?_, .gen⟩
    have hw : Provable Ax ((θ.liftAt 1 n).all) := by
      simpa only [liftAt_one_all] using Provable.weaken hall
    have hinst := Provable.mp (.allInst (θ.liftAt 1 n) (Term.var (.inr (Fin.last n)))) hw
    rwa [substLast_liftAt_one_top] at hinst

/-- Universal closure over any list of free variables preserves and reflects provability:
`Ax ⊢ φ.univCloseList xs ↔ Ax ⊢ φ`. -/
theorem provable_univCloseList_iff [DecidableEq α] (Ax : Set (L.IntFormula α))
    (φ : L.IntFormula α) (xs : List α) :
    Provable Ax (φ.univCloseList xs) ↔ Provable Ax φ := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [univCloseList_cons]
    refine ⟨fun h ↦ ih.mp ?_, fun h ↦ .genFree x (ih.mpr h)⟩
    have hinst := Provable.mp (.allInst ((φ.univCloseList xs).abstractVar x) (Term.var (.inl x))) h
    rwa [← openVar_def, openVar_abstractVar] at hinst

/-- Universal generalization from a free-variable witness `φ.openVar x` when `x` is fresh in
`φ`. -/
theorem provable_all_openVar_imp [DecidableEq α] {Ax : Set (L.IntFormula α)} (x : α)
    {φ : L.IntBoundedFormula α 1} (hx : x ∉ φ.freeVarFinset)
    (h : Provable Ax (φ.openVar x)) : Provable Ax φ.all := by
  have hgen := Provable.genFree x h
  rwa [abstractVar_openVar x φ hx] at hgen

/-- Universal instantiation at a free variable `x`: `Ax ⊢ (∀ x, φ) → φ.openVar x`. -/
theorem provable_all_imp_openVar {Ax : Set (L.IntFormula α)} {n : ℕ}
    (φ : L.IntBoundedFormula α (n + 1)) (x : α) :
    Provable Ax (φ.all.imp (φ.openVar x)) := by
  rw [openVar_def]; exact .allInst φ (Term.var (.inl x))

/-- Existential introduction from a free variable `x`: `Ax ⊢ φ.openVar x → ∃ x, φ`. -/
theorem provable_openVar_imp_ex {Ax : Set (L.IntFormula α)} {n : ℕ}
    (φ : L.IntBoundedFormula α (n + 1)) (x : α) :
    Provable Ax ((φ.openVar x).imp φ.ex) := by
  rw [openVar_def]; exact .exIntro φ (Term.var (.inl x))

end DeductionAndClosure

end IntBoundedFormula

/-! ### 5. `.alls`-Closed Intermediate Predicate Schemas, Depth-`0` Reductions, and Logics -/

section SchemasAndProvability

open IntBoundedFormula

/-- Set of all universally closed Gödel–Dummett prelinearity instances
`((φ → ψ) ∨ (ψ → φ)).alls` across all bound depths `n : ℕ`. -/
@[expose] def linSchemas (L : Language.{u, v}) (α : Type u') : Set (L.IntFormula α) :=
  {θ | ∃ (n : ℕ) (φ ψ : L.IntBoundedFormula α n), θ = (dummettFormula φ ψ).alls}

lemma linSchemas_def (L : Language.{u, v}) (α : Type u') :
    linSchemas L α =
      {θ | ∃ (n : ℕ) (φ ψ : L.IntBoundedFormula α n), θ = (dummettFormula φ ψ).alls} := rfl

@[simp, grind =] lemma mem_linSchemas_iff {L : Language.{u, v}} {α : Type u'}
    {θ : L.IntFormula α} :
    θ ∈ linSchemas L α ↔
      ∃ (n : ℕ) (φ ψ : L.IntBoundedFormula α n), θ = (dummettFormula φ ψ).alls := Iff.rfl

/-- Depth-`0` prelinearity instances belong directly to `linSchemas L α`. -/
theorem dummettFormula_mem_linSchemas {L : Language.{u, v}} {α : Type u'}
    (φ ψ : L.IntFormula α) : dummettFormula φ ψ ∈ linSchemas L α :=
  ⟨0, φ, ψ, rfl⟩

/-- Set of all universally closed constant-domain axiom instances
`((∀ x, (φ ∨ ψ(x))) → (φ ∨ ∀ x, ψ(x))).alls` across all bound depths `n : ℕ`. -/
@[expose] def cdSchemas (L : Language.{u, v}) (α : Type u') : Set (L.IntFormula α) :=
  {θ | ∃ (n : ℕ) (φ : L.IntBoundedFormula α n) (ψ : L.IntBoundedFormula α (n + 1)),
    θ = (cdFormula φ ψ).alls}

lemma cdSchemas_def (L : Language.{u, v}) (α : Type u') :
    cdSchemas L α =
      {θ | ∃ (n : ℕ) (φ : L.IntBoundedFormula α n) (ψ : L.IntBoundedFormula α (n + 1)),
        θ = (cdFormula φ ψ).alls} := rfl

@[simp, grind =] lemma mem_cdSchemas_iff {L : Language.{u, v}} {α : Type u'}
    {θ : L.IntFormula α} :
    θ ∈ cdSchemas L α ↔
      ∃ (n : ℕ) (φ : L.IntBoundedFormula α n) (ψ : L.IntBoundedFormula α (n + 1)),
        θ = (cdFormula φ ψ).alls := Iff.rfl

/-- Depth-`0` constant-domain instances belong directly to `cdSchemas L α`. -/
theorem cdFormula_mem_cdSchemas {L : Language.{u, v}} {α : Type u'}
    (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1) :
    cdFormula φ ψ ∈ cdSchemas L α :=
  ⟨0, φ, ψ, rfl⟩

/-- Set of all universally closed generalized De Morgan instances
`(((γ₁ ∧ γ₂) → δ) → ((γ₁ → δ) ∨ (γ₂ → δ))).alls` across all bound depths `n : ℕ`. -/
@[expose] def gdmSchemas (L : Language.{u, v}) (α : Type u') : Set (L.IntFormula α) :=
  {θ | ∃ (n : ℕ) (γ₁ γ₂ δ : L.IntBoundedFormula α n), θ = (gdmFormula γ₁ γ₂ δ).alls}

lemma gdmSchemas_def (L : Language.{u, v}) (α : Type u') :
    gdmSchemas L α =
      {θ | ∃ (n : ℕ) (γ₁ γ₂ δ : L.IntBoundedFormula α n), θ = (gdmFormula γ₁ γ₂ δ).alls} := rfl

@[simp, grind =] lemma mem_gdmSchemas_iff {L : Language.{u, v}} {α : Type u'}
    {θ : L.IntFormula α} :
    θ ∈ gdmSchemas L α ↔
      ∃ (n : ℕ) (γ₁ γ₂ δ : L.IntBoundedFormula α n), θ = (gdmFormula γ₁ γ₂ δ).alls := Iff.rfl

/-- Depth-`0` generalized De Morgan instances belong directly to `gdmSchemas L α`. -/
theorem gdmFormula_mem_gdmSchemas {L : Language.{u, v}} {α : Type u'}
    (γ₁ γ₂ δ : L.IntFormula α) : gdmFormula γ₁ γ₂ δ ∈ gdmSchemas L α :=
  ⟨0, γ₁, γ₂, δ, rfl⟩

/-- Set of all universally closed double-negation elimination instances `(¬¬φ → φ).alls` across
all bound depths `n : ℕ`. -/
@[expose] def dneSchemas (L : Language.{u, v}) (α : Type u') : Set (L.IntFormula α) :=
  {θ | ∃ (n : ℕ) (φ : L.IntBoundedFormula α n), θ = (φ.neg.neg.imp φ).alls}

lemma dneSchemas_def (L : Language.{u, v}) (α : Type u') :
    dneSchemas L α =
      {θ | ∃ (n : ℕ) (φ : L.IntBoundedFormula α n), θ = (φ.neg.neg.imp φ).alls} := rfl

@[simp, grind =] lemma mem_dneSchemas_iff {L : Language.{u, v}} {α : Type u'}
    {θ : L.IntFormula α} :
    θ ∈ dneSchemas L α ↔
      ∃ (n : ℕ) (φ : L.IntBoundedFormula α n), θ = (φ.neg.neg.imp φ).alls := Iff.rfl

/-- Depth-`0` double-negation elimination instances belong directly to `dneSchemas L α`. -/
theorem dne_mem_dneSchemas {L : Language.{u, v}} {α : Type u'}
    (φ : L.IntFormula α) : φ.neg.neg.imp φ ∈ dneSchemas L α :=
  ⟨0, φ, rfl⟩

private def alls1 {L : Language.{u, v}} {α : Type u'} :
    ∀ {n : ℕ}, L.IntBoundedFormula α (n + 1) → L.IntBoundedFormula α 1
  | 0, θ => θ
  | _ + 1, θ => alls1 θ.all

private lemma alls1_all_eq_alls {L : Language.{u, v}} {α : Type u'} :
    ∀ {n : ℕ} (θ : L.IntBoundedFormula α (n + 1)), (alls1 θ).all = θ.alls
  | 0, _ => rfl
  | _ + 1, θ => alls1_all_eq_alls θ.all

private lemma freeVarFinset_alls1 {L : Language.{u, v}} {α : Type u'} [DecidableEq α] :
    ∀ {n : ℕ} (θ : L.IntBoundedFormula α (n + 1)), (alls1 θ).freeVarFinset = θ.freeVarFinset
  | 0, _ => rfl
  | _ + 1, θ => freeVarFinset_alls1 θ.all

private lemma openVar_alls1 {L : Language.{u, v}} {α : Type u'} (x : α) :
    ∀ {n : ℕ} (θ : L.IntBoundedFormula α (n + 1)),
      (alls1 θ).openVar x = (θ.substIdx (Nat.zero_le n) (Term.var (.inl x))).alls
  | 0, _ => rfl
  | _ + 1, θ => by
    change (alls1 θ.all).openVar x = (θ.substIdx (Nat.zero_le _) (Term.var (.inl x))).all.alls
    rw [openVar_alls1 x θ.all, substIdx_all]

private lemma provable_alls_step {L : Language.{u, v}} {α : Type u'} [Infinite α]
    {Ax : Set (L.IntFormula α)} {n : ℕ} (θ : L.IntBoundedFormula α (n + 1))
    (hstep : ∀ x : α, Provable Ax (θ.substIdx (Nat.zero_le n) (Term.var (.inl x))).alls) :
    Provable Ax θ.alls := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset θ.freeVarFinset
  have hfresh : x ∉ (alls1 θ).freeVarFinset := by rwa [freeVarFinset_alls1]
  have hopen : Provable Ax ((alls1 θ).openVar x) := by
    rw [openVar_alls1]; exact hstep x
  rw [← alls1_all_eq_alls]
  exact provable_all_openVar_imp x hfresh hopen

/-- Over an infinite free-variable supply `[Infinite α]`, provability of all depth-`0` Dummett
prelinearity instances implies provability of the full `.alls`-closed `linSchemas L α`. -/
theorem provable_linSchemas_of_depthZero {L : Language.{u, v}} {α : Type u'} [Infinite α]
    {Ax : Set (L.IntFormula α)}
    (h0 : ∀ φ ψ : L.IntFormula α, Provable Ax (dummettFormula φ ψ)) :
    ∀ θ ∈ linSchemas L α, Provable Ax θ := by
  suffices hall : ∀ (n : ℕ) (φ ψ : L.IntBoundedFormula α n),
      Provable Ax (dummettFormula φ ψ).alls by
    rintro _ ⟨n, φ, ψ, rfl⟩; exact hall n φ ψ
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro φ ψ
    refine provable_alls_step (dummettFormula φ ψ) fun x ↦ ?_
    rw [substIdx_dummettFormula]; exact ih _ _

/-- Over an infinite free-variable supply `[Infinite α]`, provability of all depth-`0`
constant-domain instances implies provability of the full `.alls`-closed `cdSchemas L α`. -/
theorem provable_cdSchemas_of_depthZero {L : Language.{u, v}} {α : Type u'} [Infinite α]
    {Ax : Set (L.IntFormula α)}
    (h0 : ∀ (φ : L.IntFormula α) (ψ : L.IntBoundedFormula α 1), Provable Ax (cdFormula φ ψ)) :
    ∀ θ ∈ cdSchemas L α, Provable Ax θ := by
  suffices hall : ∀ (n : ℕ) (φ : L.IntBoundedFormula α n) (ψ : L.IntBoundedFormula α (n + 1)),
      Provable Ax (cdFormula φ ψ).alls by
    rintro _ ⟨n, φ, ψ, rfl⟩; exact hall n φ ψ
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro φ ψ
    refine provable_alls_step (cdFormula φ ψ) fun x ↦ ?_
    rw [substIdx_cdFormula]; exact ih _ _

/-- Over an infinite free-variable supply `[Infinite α]`, provability of all depth-`0`
generalized De Morgan instances implies provability of the full `.alls`-closed `gdmSchemas L α`. -/
theorem provable_gdmSchemas_of_depthZero {L : Language.{u, v}} {α : Type u'} [Infinite α]
    {Ax : Set (L.IntFormula α)}
    (h0 : ∀ γ₁ γ₂ δ : L.IntFormula α, Provable Ax (gdmFormula γ₁ γ₂ δ)) :
    ∀ θ ∈ gdmSchemas L α, Provable Ax θ := by
  suffices hall : ∀ (n : ℕ) (γ₁ γ₂ δ : L.IntBoundedFormula α n),
      Provable Ax (gdmFormula γ₁ γ₂ δ).alls by
    rintro _ ⟨n, γ₁, γ₂, δ, rfl⟩; exact hall n γ₁ γ₂ δ
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro γ₁ γ₂ δ
    refine provable_alls_step (gdmFormula γ₁ γ₂ δ) fun x ↦ ?_
    rw [substIdx_gdmFormula]; exact ih _ _ _

/-- Over an infinite free-variable supply `[Infinite α]`, provability of all depth-`0`
double-negation elimination instances implies provability of the full `.alls`-closed
`dneSchemas L α`. -/
theorem provable_dneSchemas_of_depthZero {L : Language.{u, v}} {α : Type u'} [Infinite α]
    {Ax : Set (L.IntFormula α)}
    (h0 : ∀ φ : L.IntFormula α, Provable Ax (φ.neg.neg.imp φ)) :
    ∀ θ ∈ dneSchemas L α, Provable Ax θ := by
  suffices hall : ∀ (n : ℕ) (φ : L.IntBoundedFormula α n),
      Provable Ax (φ.neg.neg.imp φ).alls by
    rintro _ ⟨n, φ, rfl⟩; exact hall n φ
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro φ
    refine provable_alls_step (φ.neg.neg.imp φ) fun x ↦ ?_
    simp only [substIdx_imp, substIdx_neg]
    exact ih _

/-- Deductive provability in intuitionistic first-order logic (`∀INT`). -/
@[expose] def IntFOProvable (L : Language.{u, v}) (α : Type u') (φ : L.IntFormula α) : Prop :=
  Provable (∅ : Set (L.IntFormula α)) φ

lemma intFOProvable_def (L : Language.{u, v}) (α : Type u') (φ : L.IntFormula α) :
    IntFOProvable L α φ = Provable (∅ : Set (L.IntFormula α)) φ := rfl

@[simp, grind =] lemma intFOProvable_iff {L : Language.{u, v}} {α : Type u'}
    {φ : L.IntFormula α} :
    IntFOProvable L α φ ↔ Provable (∅ : Set (L.IntFormula α)) φ := Iff.rfl

/-- Deductive provability in intuitionistic first-order logic extended with prelinearity
(`∀INT + LIN`). -/
@[expose] def LinFOProvable (L : Language.{u, v}) (α : Type u') (φ : L.IntFormula α) : Prop :=
  Provable (linSchemas L α) φ

lemma linFOProvable_def (L : Language.{u, v}) (α : Type u') (φ : L.IntFormula α) :
    LinFOProvable L α φ = Provable (linSchemas L α) φ := rfl

@[simp, grind =] lemma linFOProvable_iff {L : Language.{u, v}} {α : Type u'}
    {φ : L.IntFormula α} :
    LinFOProvable L α φ ↔ Provable (linSchemas L α) φ := Iff.rfl

/-- Deductive provability in Gödel–Dummett first-order logic (`∀GD := ∀INT + LIN + CD`). -/
@[expose] def GdFOProvable (L : Language.{u, v}) (α : Type u') (φ : L.IntFormula α) : Prop :=
  Provable (linSchemas L α ∪ cdSchemas L α) φ

lemma gdFOProvable_def (L : Language.{u, v}) (α : Type u') (φ : L.IntFormula α) :
    GdFOProvable L α φ = Provable (linSchemas L α ∪ cdSchemas L α) φ := rfl

@[simp, grind =] lemma gdFOProvable_iff {L : Language.{u, v}} {α : Type u'}
    {φ : L.IntFormula α} :
    GdFOProvable L α φ ↔ Provable (linSchemas L α ∪ cdSchemas L α) φ := Iff.rfl

/-- Deductive provability in classical first-order logic (`∀CL := ∀INT + DNE`). -/
@[expose] def ClFOProvable (L : Language.{u, v}) (α : Type u') (φ : L.IntFormula α) : Prop :=
  Provable (dneSchemas L α) φ

lemma clFOProvable_def (L : Language.{u, v}) (α : Type u') (φ : L.IntFormula α) :
    ClFOProvable L α φ = Provable (dneSchemas L α) φ := rfl

@[simp, grind =] lemma clFOProvable_iff {L : Language.{u, v}} {α : Type u'}
    {φ : L.IntFormula α} :
    ClFOProvable L α φ ↔ Provable (dneSchemas L α) φ := Iff.rfl

/-- Every double-negation elimination instance `¬¬φ → φ` at arbitrary bound depth `n` is
provable from `dneSchemas L α`. -/
theorem provable_dne_of_dneSchemas {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ : L.IntBoundedFormula α n) :
    Provable (dneSchemas L α) (φ.neg.neg.imp φ) :=
  (provable_alls_iff _).mp (.hyp ⟨n, φ, rfl⟩)

/-- Every excluded-middle instance `φ ∨ ¬φ` at arbitrary bound depth `n` is provable from
`dneSchemas L α`. -/
theorem provable_em_of_dneSchemas {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ : L.IntBoundedFormula α n) :
    Provable (dneSchemas L α) (φ.or φ.neg) :=
  provable_em_of_dne_self (provable_dne_of_dneSchemas (φ.or φ.neg))

/-- Inclusion `∀INT ⊆ ∀INT + LIN`. -/
theorem IntFOProvable.linFOProvable {L : Language.{u, v}} {α : Type u'} {φ : L.IntFormula α}
    (h : IntFOProvable L α φ) : LinFOProvable L α φ :=
  h.mono (Set.empty_subset _)

/-- Inclusion `∀INT + LIN ⊆ ∀GD`. -/
theorem LinFOProvable.gdFOProvable {L : Language.{u, v}} {α : Type u'} {φ : L.IntFormula α}
    (h : LinFOProvable L α φ) : GdFOProvable L α φ :=
  h.mono Set.subset_union_left

/-- Inclusion `∀INT ⊆ ∀GD`. -/
theorem IntFOProvable.gdFOProvable {L : Language.{u, v}} {α : Type u'} {φ : L.IntFormula α}
    (h : IntFOProvable L α φ) : GdFOProvable L α φ :=
  h.linFOProvable.gdFOProvable

/-- Inclusion `∀INT ⊆ ∀CL`. -/
theorem IntFOProvable.clFOProvable {L : Language.{u, v}} {α : Type u'} {φ : L.IntFormula α}
    (h : IntFOProvable L α φ) : ClFOProvable L α φ :=
  h.mono (Set.empty_subset _)

/-- Inclusion `∀GD ⊆ ∀CL`: every theorem of Gödel–Dummett predicate logic is classically
provable. -/
theorem GdFOProvable.clFOProvable {L : Language.{u, v}} {α : Type u'} {φ : L.IntFormula α}
    (h : GdFOProvable L α φ) : ClFOProvable L α φ := by
  refine h.of_forall_provable ?_
  rintro _ (⟨n, ψ₁, ψ₂, rfl⟩ | ⟨n, ψ₁, ψ₂, rfl⟩)
  · exact (provable_alls_iff _).mpr (provable_dummett_of_em (provable_em_of_dneSchemas ψ₁))
  · exact (provable_alls_iff _).mpr (provable_cdFormula_of_em ψ₂ (provable_em_of_dneSchemas ψ₁))

/-- Inclusion `∀INT + LIN ⊆ ∀CL`. -/
theorem LinFOProvable.clFOProvable {L : Language.{u, v}} {α : Type u'} {φ : L.IntFormula α}
    (h : LinFOProvable L α φ) : ClFOProvable L α φ :=
  h.gdFOProvable.clFOProvable

end SchemasAndProvability

/-! ### 6. Derived Textbook Quantifier and Intermediate Principles -/

namespace IntBoundedFormula

section DerivedPrinciples

variable {L : Language.{u, v}} {α : Type u'}

private lemma provable_imp_ex_liftAt_one {Ax : Set (L.IntFormula α)} {n : ℕ}
    (θ : L.IntBoundedFormula α (n + 1)) :
    Provable Ax (θ.imp (θ.ex.liftAt 1 n)) := by
  have h := Provable.exIntro (Ax := Ax) (θ.liftAt 1 n) (Term.var (.inr (Fin.last n)))
  rwa [substLast_liftAt_one_top, ← liftAt_one_ex n θ] at h

/-- The Frobenius principle `(φ ∧ ∃ x, ψ(x)) → ∃ x, (φ ∧ ψ(x))` at arbitrary bound depth `n` is
provable in `∀INT` (and every extension `Ax`). -/
theorem provable_frobenius {Ax : Set (L.IntFormula α)} {n : ℕ}
    (φ : L.IntBoundedFormula α n) (ψ : L.IntBoundedFormula α (n + 1)) :
    Provable Ax (frobeniusFormula φ ψ) := by
  let χ : L.IntBoundedFormula α n := ((φ.liftAt 1 n).and ψ).ex
  have h₁ : Provable Ax (((φ.liftAt 1 n).and ψ).imp (χ.liftAt 1 n)) :=
    provable_imp_ex_liftAt_one ((φ.liftAt 1 n).and ψ)
  have h₂ : Provable Ax ((φ.liftAt 1 n).imp (ψ.imp (χ.liftAt 1 n))) :=
    Provable.and_imp_iff.mp h₁
  have h₃ : Provable Ax (φ.imp (ψ.imp (χ.liftAt 1 n)).all) :=
    Provable.imp_trans (.allVac φ)
      (.mp (.allDist (φ.liftAt 1 n) (ψ.imp (χ.liftAt 1 n))) (.gen h₂))
  have h₄ : Provable Ax (φ.imp (ψ.ex.imp χ)) :=
    Provable.imp_trans h₃ (.exElim ψ χ)
  rw [frobeniusFormula_def]
  exact Provable.and_imp_iff.mpr h₄

/-- Generalized De Morgan law `((γ₁ ∧ γ₂) → δ) → ((γ₁ → δ) ∨ (γ₂ → δ))` at arbitrary bound
depth `n` is provable from prelinearity `linSchemas L α`. -/
theorem provable_gdmFormula_of_lin {n : ℕ} (γ₁ γ₂ δ : L.IntBoundedFormula α n) :
    Provable (linSchemas L α) (gdmFormula γ₁ γ₂ δ) :=
  provable_gdm_from_dummett ((provable_alls_iff _).mp (.hyp ⟨n, γ₁, γ₂, rfl⟩))

/-- Dummett prelinearity `(φ → ψ) ∨ (ψ → φ)` at arbitrary bound depth `n` is provable from
generalized De Morgan axioms `gdmSchemas L α`. -/
theorem provable_lin_of_gdm {n : ℕ} (φ ψ : L.IntBoundedFormula α n) :
    Provable (gdmSchemas L α) (dummettFormula φ ψ) :=
  provable_dummett_from_gdm ((provable_alls_iff _).mp (.hyp ⟨n, φ, ψ, φ.and ψ, rfl⟩))

/-- Deductive equivalence of `linSchemas L α` and `gdmSchemas L α`. -/
theorem provable_linSchemas_iff_provable_gdmSchemas {n : ℕ}
    (θ : L.IntBoundedFormula α n) :
    Provable (linSchemas L α) θ ↔ Provable (gdmSchemas L α) θ := by
  refine ⟨fun h ↦ h.of_forall_provable ?_, fun h ↦ h.of_forall_provable ?_⟩
  · rintro _ ⟨m, φ, ψ, rfl⟩
    exact (provable_alls_iff _).mpr (provable_lin_of_gdm φ ψ)
  · rintro _ ⟨m, γ₁, γ₂, δ, rfl⟩
    exact (provable_alls_iff _).mpr (provable_gdmFormula_of_lin γ₁ γ₂ δ)

/-- Universal instantiation onto free-variable substitution: `Ax ⊢ (∀ x, φ) → φ[t/x]`. -/
theorem provable_all_imp_substFree [DecidableEq α] {Ax : Set (L.IntFormula α)} (x : α)
    (t : L.Term α) (φ : L.IntFormula α) :
    Provable Ax ((φ.abstractVar x).all.imp (φ.substFree x t)) := by
  rw [← substLast_abstractVar_eq_substFree x t φ]
  exact .allInst (φ.abstractVar x) (t.relabel Sum.inl)

/-- Existential introduction from free-variable substitution: `Ax ⊢ φ[t/x] → ∃ x, φ`. -/
theorem provable_substFree_imp_ex [DecidableEq α] {Ax : Set (L.IntFormula α)} (x : α)
    (t : L.Term α) (φ : L.IntFormula α) :
    Provable Ax ((φ.substFree x t).imp (φ.abstractVar x).ex) := by
  rw [← substLast_abstractVar_eq_substFree x t φ]
  exact .exIntro (φ.abstractVar x) (t.relabel Sum.inl)

/-- Variable-abstracted constant-domain formula `cdFormulaVar x φ ψ` is provable from
`cdSchemas L α ⊆ Ax` whenever `x ∉ φ.freeVarFinset`. -/
theorem provable_cdFormulaVar_of_cd [DecidableEq α] {Ax : Set (L.IntFormula α)}
    (hcd : cdSchemas L α ⊆ Ax) {x : α} {φ ψ : L.IntFormula α}
    (hx : x ∉ φ.freeVarFinset) :
    Provable Ax (cdFormulaVar x φ ψ) := by
  rw [cdFormulaVar_eq_cdFormula hx]
  exact .hyp (hcd (cdFormula_mem_cdSchemas φ (ψ.abstractVar x)))

end DerivedPrinciples

end IntBoundedFormula

end FirstOrder.Language
