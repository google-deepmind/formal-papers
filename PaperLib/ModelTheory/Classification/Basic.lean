module

public import Mathlib.ModelTheory.Types

/-!
# Partitioned Formulas, Parameter Types, and Order-Indiscernible Sequences

This module develops foundational model-theoretic infrastructure for classification theory on
canonical `FirstOrder.Language` carriers:

- Partitioned formulas `φ : L.Formula (α ⊕ β)`, their parameter fibers `Formula.fiber`,
  variable-swap duals `Formula.opp`, Boolean algebra compatibility, and parameter definability over
  `A : Set M` (`Formula.definable_fiber_of_mem`, `Formula.definable_fiber`).
- Pointwise stabilizers `Equiv.FixesPointwise` of `L`-automorphisms, syntactic type equality
  `SameTupleTypeOver` over parameter sets (bridged to `Theory.typeOf` via
  `sameTupleTypeOver_iff_typeOf_eq`), partial elementary maps `IsPartialElementaryMap`,
  `κ`-saturation `IsTypeSaturated` (`IsTypeSaturated.realize_finite`), and strong `κ`-homogeneity
  `IsStronglyHomogeneous` (with the Galois orbit characterization
  `sameTupleTypeOver_iff_exists_equiv_of_range_lt`, `sameTupleTypeOver_iff_exists_equiv`, and
  `sameTupleTypeOver_iff_exists_equiv_of_finite`).
- Order-indiscernible sequences `IsIndiscernibleSeq`, parameter monotonicity, strictly monotone
  reindexing, automorphism equivariance, the constancy-or-injectivity dichotomy
  (`IsIndiscernibleSeq.const_or_injective`), pure-set indiscernibility of injective sequences in
  `Language.empty` (`isIndiscernibleSeq_empty_of_injective`), and `[Nontrivial]` separation
  witnesses on `ℤ`.

## Main declarations

- `FirstOrder.Language.Formula.fiber`, `FirstOrder.Language.Formula.opp`: parameter fibers and
  opposite partitioned formulas.
- `FirstOrder.Language.Equiv.FixesPointwise`: pointwise parameter-set stabilizer predicate for
  `M ≃[L] M`.
- `FirstOrder.Language.SameTupleTypeOver`: syntactic type equality of tuples over `A : Set M`.
- `FirstOrder.Language.IsPartialElementaryMap`: partial elementary maps `D → N` for `D : Set M`.
- `FirstOrder.Language.IsTypeSaturated`, `FirstOrder.Language.IsTypeSaturated.realize_finite`:
  `κ`-saturation and finite-tuple realization.
- `FirstOrder.Language.IsStronglyHomogeneous`,
  `FirstOrder.Language.sameTupleTypeOver_iff_exists_equiv_of_range_lt`,
  `FirstOrder.Language.sameTupleTypeOver_iff_exists_equiv`: strong `κ`-homogeneity and Galois orbit
  characterization of syntactic types.
- `FirstOrder.Language.IsIndiscernibleSeq`,
  `FirstOrder.Language.IsIndiscernibleSeq.const_or_injective`,
  `FirstOrder.Language.isIndiscernibleSeq_empty_of_injective`: order-indiscernible sequences,
  dichotomy, and pure-set witnesses.
-/

@[expose] public section

universe u v w w' u₁ u₂ u₃

open FirstOrder Cardinal

namespace FirstOrder.Language

namespace Formula

section Partitioned

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

private theorem sumMap_castLE_comp_relabelAux {γ δ : Type*} (f : γ → δ) (k : ℕ) :
    Sum.map id (Fin.castLE (Nat.zero_add k).le) ∘
      BoundedFormula.relabelAux (Sum.inl ∘ f) k = Sum.map f id := by
  ext (x | i)
  · rfl
  · simp [BoundedFormula.relabelAux, Fin.ext_iff]

private theorem boundedFormula_relabel_castLE {γ δ : Type*} (f : γ → δ) :
    ∀ {k : ℕ} (ψ : L.BoundedFormula γ k),
      (@BoundedFormula.relabel L γ δ 0 (Sum.inl ∘ f) k ψ).castLE (Nat.zero_add k).le =
        ψ.mapTermRel (fun _ t ↦ t.relabel (Sum.map f id)) (fun _ ↦ id) (fun _ ↦ id)
  | _, .falsum => rfl
  | k, .equal t₁ t₂ => by
      simp [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.castLE,
        sumMap_castLE_comp_relabelAux]
  | k, .rel R ts => by
      simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.castLE, id_eq]
      congr 1
      ext i
      simp [sumMap_castLE_comp_relabelAux]
  | _, .imp ψ₁ ψ₂ => by
      simp [BoundedFormula.relabel_imp, BoundedFormula.castLE, BoundedFormula.mapTermRel,
        boundedFormula_relabel_castLE f ψ₁, boundedFormula_relabel_castLE f ψ₂]
  | k, .all ψ => by
      simp [BoundedFormula.relabel_all, BoundedFormula.castLE, BoundedFormula.mapTermRel,
        boundedFormula_relabel_castLE f ψ]

private theorem relabel_eq_mapTermRel {γ δ : Type*} (f : γ → δ) (ψ : L.Formula γ) :
    ψ.relabel f = ψ.mapTermRel (fun _ t ↦ t.relabel (Sum.map f id)) (fun _ ↦ id) (fun _ ↦ id) :=
  (BoundedFormula.castLE_rfl (Nat.zero_add 0).le _).symm.trans (boundedFormula_relabel_castLE f ψ)

private theorem formula_relabel_relabel {γ δ ε : Type*} (f : γ → δ) (g : δ → ε) (ψ : L.Formula γ) :
    (ψ.relabel f).relabel g = ψ.relabel (g ∘ f) := by
  rw [relabel_eq_mapTermRel, relabel_eq_mapTermRel, relabel_eq_mapTermRel,
    BoundedFormula.mapTermRel_mapTermRel]
  congr 1
  ext n t
  simp only [Function.comp_apply, Term.relabel_relabel]
  congr 1
  ext (x | i) <;> rfl

private theorem formula_relabel_id {γ : Type*} (ψ : L.Formula γ) : ψ.relabel id = ψ := by
  rw [relabel_eq_mapTermRel]
  have hterm : (fun (n : ℕ) (t : L.Term (γ ⊕ Fin n)) ↦ t.relabel (Sum.map id id)) =
      fun _ ↦ id := by
    ext n t
    have hmap : Sum.map (@id γ) (@id (Fin n)) = id := by ext (x | i) <;> rfl
    rw [hmap, Term.relabel_id, id_eq]
  rw [hterm, BoundedFormula.mapTermRel_id_id_id]

/-- The parameter fiber `{a : α → M | M ⊨ φ(a, b)}` cut out by a partitioned formula
`φ : L.Formula (α ⊕ β)` at a parameter tuple `b : β → M`. -/
def fiber (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (b : β → M) : Set (α → M) :=
  {a | φ.Realize (Sum.elim a b)}

/-- Definitional equality for `Formula.fiber`. -/
theorem fiber_def (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (b : β → M) :
    φ.fiber M b = {a | φ.Realize (Sum.elim a b)} :=
  rfl

/-- Membership characterization for `Formula.fiber`. -/
@[simp, grind =]
theorem mem_fiber_iff {M : Type w} [L.Structure M] (φ : L.Formula (α ⊕ β)) (b : β → M)
    {a : α → M} : a ∈ φ.fiber M b ↔ φ.Realize (Sum.elim a b) :=
  Iff.rfl

/-- The parameter fiber of `⊤` is `Set.univ`. -/
@[simp]
theorem fiber_top (M : Type w) [L.Structure M] (b : β → M) :
    (⊤ : L.Formula (α ⊕ β)).fiber M b = Set.univ := by
  ext a
  simp

/-- The parameter fiber of `⊥` is `∅`. -/
@[simp]
theorem fiber_bot (M : Type w) [L.Structure M] (b : β → M) :
    (⊥ : L.Formula (α ⊕ β)).fiber M b = ∅ := by
  ext a
  simp

/-- The parameter fiber of `∼φ` is the complement of the fiber of `φ`. -/
@[simp]
theorem fiber_not {M : Type w} [L.Structure M] (φ : L.Formula (α ⊕ β)) (b : β → M) :
    Formula.fiber (∼φ) M b = (φ.fiber M b)ᶜ := by
  ext a
  simp [Formula.fiber]

/-- The parameter fiber of `φ ⊓ ψ` is the intersection of the fibers of `φ` and `ψ`. -/
@[simp]
theorem fiber_inf {M : Type w} [L.Structure M] (φ ψ : L.Formula (α ⊕ β)) (b : β → M) :
    (φ ⊓ ψ).fiber M b = φ.fiber M b ∩ ψ.fiber M b := by
  ext a
  simp

/-- The parameter fiber of `φ ⊔ ψ` is the union of the fibers of `φ` and `ψ`. -/
@[simp]
theorem fiber_sup {M : Type w} [L.Structure M] (φ ψ : L.Formula (α ⊕ β)) (b : β → M) :
    (φ ⊔ ψ).fiber M b = φ.fiber M b ∪ ψ.fiber M b := by
  ext a
  simp

/-- If every coordinate of `b : β → M` lies in `A : Set M`, then the fiber `φ.fiber M b` is
`A`-definable in `M`. -/
theorem definable_fiber_of_mem {M : Type w} [L.Structure M] (φ : L.Formula (α ⊕ β))
    {A : Set M} {b : β → M} (hb : ∀ j, b j ∈ A) :
    A.Definable L (φ.fiber M b) := by
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨φ.relabel (Sum.elim Sum.inr fun j ↦ Sum.inl ⟨b j, hb j⟩), ?_⟩
  ext a
  simp only [mem_fiber_iff, Set.mem_ofPred_eq, realize_relabel]
  refine Eq.to_iff (congrArg φ.Realize ?_)
  ext (i | j) <;> rfl

/-- Every fiber `φ.fiber M b` is definable with parameters from `Set.univ : Set M`. -/
theorem definable_fiber {M : Type w} [L.Structure M] (φ : L.Formula (α ⊕ β)) (b : β → M) :
    (Set.univ : Set M).Definable L (φ.fiber M b) :=
  φ.definable_fiber_of_mem fun _ ↦ Set.mem_univ _

/-- The opposite partitioned formula obtained by swapping object and parameter variables. -/
def opp (φ : L.Formula (α ⊕ β)) : L.Formula (β ⊕ α) :=
  φ.relabel Sum.swap

/-- Definitional equality for `Formula.opp`. -/
theorem opp_def (φ : L.Formula (α ⊕ β)) : φ.opp = φ.relabel Sum.swap :=
  rfl

/-- Realization of the opposite partitioned formula `φ.opp` swaps object and parameter tuples. -/
@[simp, grind =]
theorem realize_opp {M : Type w} [L.Structure M] (φ : L.Formula (α ⊕ β))
    {b : β → M} {a : α → M} :
    φ.opp.Realize (Sum.elim b a) ↔ φ.Realize (Sum.elim a b) := by
  rw [opp, realize_relabel]
  refine Eq.to_iff (congrArg φ.Realize ?_)
  ext (j | i) <;> rfl

/-- Taking the opposite partitioned formula twice is involutive. -/
@[simp, grind =]
theorem opp_opp (φ : L.Formula (α ⊕ β)) : φ.opp.opp = φ := by
  rw [opp, opp, formula_relabel_relabel]
  have hswap : (@Sum.swap β α) ∘ (@Sum.swap α β) = id := funext Sum.swap_swap
  rw [hswap, formula_relabel_id]

/-- The opposite partitioned formula of `⊤` is `⊤`. -/
@[simp]
theorem opp_top : (⊤ : L.Formula (α ⊕ β)).opp = ⊤ :=
  rfl

/-- The opposite partitioned formula of `⊥` is `⊥`. -/
@[simp]
theorem opp_bot : (⊥ : L.Formula (α ⊕ β)).opp = ⊥ :=
  rfl

/-- Taking the opposite partitioned formula commutes with negation. -/
@[simp]
theorem opp_not (φ : L.Formula (α ⊕ β)) : Formula.opp (∼φ) = ∼φ.opp :=
  rfl

/-- Taking the opposite partitioned formula commutes with conjunction. -/
@[simp]
theorem opp_inf (φ ψ : L.Formula (α ⊕ β)) : (φ ⊓ ψ).opp = φ.opp ⊓ ψ.opp :=
  rfl

/-- Taking the opposite partitioned formula commutes with disjunction. -/
@[simp]
theorem opp_sup (φ ψ : L.Formula (α ⊕ β)) : (φ ⊔ ψ).opp = φ.opp ⊔ ψ.opp :=
  rfl

/-- Membership in the opposite fiber `φ.opp.fiber M a` at `b` is equivalent to membership in
`φ.fiber M b` at `a`. -/
@[grind =]
theorem mem_fiber_opp_iff {M : Type w} [L.Structure M] (φ : L.Formula (α ⊕ β))
    {a : α → M} {b : β → M} :
    b ∈ φ.opp.fiber M a ↔ a ∈ φ.fiber M b := by
  simp

end Partitioned

end Formula

namespace Equiv

section Stabilizer

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- An `L`-automorphism `σ : M ≃[L] M` fixes a subset `A ⊆ M` pointwise when `σ a = a` for every
`a ∈ A`. -/
def FixesPointwise (σ : M ≃[L] M) (A : Set M) : Prop :=
  ∀ a ∈ A, σ a = a

/-- Definitional equality for `Equiv.FixesPointwise`. -/
theorem fixesPointwise_def (σ : M ≃[L] M) (A : Set M) :
    σ.FixesPointwise A = (∀ a ∈ A, σ a = a) :=
  rfl

/-- Unfolding equivalence for `Equiv.FixesPointwise`. -/
@[simp, grind =]
theorem fixesPointwise_iff {σ : M ≃[L] M} {A : Set M} :
    σ.FixesPointwise A ↔ ∀ a ∈ A, σ a = a :=
  Iff.rfl

/-- Every `L`-automorphism fixes the empty set pointwise. -/
theorem fixesPointwise_empty (σ : M ≃[L] M) : σ.FixesPointwise ∅ := by
  simp

/-- The identity `L`-automorphism fixes every subset pointwise. -/
theorem FixesPointwise.refl (A : Set M) : (Equiv.refl L M).FixesPointwise A :=
  fun _ _ ↦ rfl

/-- If `σ` fixes `A` pointwise, then `σ.symm` also fixes `A` pointwise. -/
theorem FixesPointwise.symm {σ : M ≃[L] M} {A : Set M} (hσ : σ.FixesPointwise A) :
    σ.symm.FixesPointwise A :=
  fun a ha ↦ by simpa using congrArg σ.symm (hσ a ha).symm

/-- Pointwise stabilizers are closed under composition of `L`-automorphisms. -/
theorem FixesPointwise.trans {σ₁ σ₂ : M ≃[L] M} {A : Set M}
    (h₁ : σ₁.FixesPointwise A) (h₂ : σ₂.FixesPointwise A) :
    (σ₁.comp σ₂).FixesPointwise A := by
  intro a ha
  rw [comp_apply, h₂ a ha, h₁ a ha]

/-- Pointwise fixing is antitonic in the parameter set. -/
theorem FixesPointwise.mono {σ : M ≃[L] M} {A₀ A : Set M} (hA : A₀ ⊆ A)
    (hσ : σ.FixesPointwise A) : σ.FixesPointwise A₀ :=
  fun a ha ↦ hσ a (hA ha)

/-- Any `L`-automorphism fixing `A` pointwise preserves and reflects satisfaction of all
`L[[A]]`-formulas. -/
theorem FixesPointwise.realize_formula_iff {σ : M ≃[L] M} {A : Set M}
    (hσ : σ.FixesPointwise A) {γ : Type*} (ψ : L[[A]].Formula γ) (v : γ → M) :
    ψ.Realize (σ ∘ v) ↔ ψ.Realize v := by
  rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
    Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
  change Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)
      (Sum.elim (fun a : A ↦ (L.con a : M)) (σ ∘ v)) ↔
    Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)
      (Sum.elim (fun a : A ↦ (L.con a : M)) v)
  have hsum : Sum.elim (fun a : A ↦ (L.con a : M)) (σ ∘ v) =
      σ ∘ Sum.elim (fun a : A ↦ (L.con a : M)) v := by
    ext (a | c)
    · simp [hσ a.val a.property]
    · rfl
  rw [hsum, StrongHomClass.realize_formula]

end Stabilizer

end Equiv

/-- Two tuples `b, b' : β → M` have the same syntactic type over `A : Set M` when they satisfy the
same `L[[A]]`-formulas. -/
def SameTupleTypeOver (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M) {β : Type u₂}
    (b b' : β → M) : Prop :=
  ∀ ψ : L[[A]].Formula β, ψ.Realize b ↔ ψ.Realize b'

/-- Definitional equality for `SameTupleTypeOver`. -/
theorem sameTupleTypeOver_def (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M)
    {β : Type u₂} (b b' : β → M) :
    L.SameTupleTypeOver A b b' = (∀ ψ : L[[A]].Formula β, ψ.Realize b ↔ ψ.Realize b') :=
  rfl

/-- Syntactic type equality over `A` is reflexive. -/
@[refl]
theorem SameTupleTypeOver.refl (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M)
    {β : Type u₂} (b : β → M) : L.SameTupleTypeOver A b b :=
  fun _ ↦ Iff.rfl

section SameTypeOverLemmas

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Unfolding equivalence for `SameTupleTypeOver`. -/
@[simp, grind =]
theorem sameTupleTypeOver_iff {A : Set M} {β : Type u₂} {b b' : β → M} :
    L.SameTupleTypeOver A b b' ↔ ∀ ψ : L[[A]].Formula β, ψ.Realize b ↔ ψ.Realize b' :=
  Iff.rfl

/-- Syntactic type equality over `A` is symmetric. -/
@[symm]
theorem SameTupleTypeOver.symm {A : Set M} {β : Type u₂} {b b' : β → M}
    (h : L.SameTupleTypeOver A b b') : L.SameTupleTypeOver A b' b :=
  fun ψ ↦ (h ψ).symm

/-- Syntactic type equality over `A` is transitive. -/
@[trans]
theorem SameTupleTypeOver.trans {A : Set M} {β : Type u₂} {b₁ b₂ b₃ : β → M}
    (h₁₂ : L.SameTupleTypeOver A b₁ b₂) (h₂₃ : L.SameTupleTypeOver A b₂ b₃) :
    L.SameTupleTypeOver A b₁ b₃ :=
  fun ψ ↦ (h₁₂ ψ).trans (h₂₃ ψ)

/-- Syntactic type equality over `A` restricts to any subset `A₀ ⊆ A`. -/
theorem SameTupleTypeOver.mono {A₀ A : Set M} {β : Type u₂} {b b' : β → M} (hA : A₀ ⊆ A)
    (h : L.SameTupleTypeOver A b b') : L.SameTupleTypeOver A₀ b b' :=
  fun ψ ↦ by simpa using h ((L.lhomWithConstantsMap (Set.inclusion hA)).onFormula ψ)

/-- Reindexing coordinates preserves syntactic type equality over `A`. -/
theorem SameTupleTypeOver.comp {A : Set M} {β : Type u₂} {γ : Type*} {b b' : β → M}
    (h : L.SameTupleTypeOver A b b') (f : γ → β) : L.SameTupleTypeOver A (b ∘ f) (b' ∘ f) :=
  fun ψ ↦ by simpa using h (ψ.relabel f)

/-- Tuples with the same type over `A` satisfy the same coordinate equalities. -/
theorem SameTupleTypeOver.eq_iff {A : Set M} {β : Type u₂} {b b' : β → M}
    (h : L.SameTupleTypeOver A b b') (i j : β) : b i = b j ↔ b' i = b' j := by
  simpa using h ((Term.var i).equal (Term.var j))

/-- Tuples with the same type over `A` agree on equality with every parameter `a ∈ A`. -/
theorem SameTupleTypeOver.eq_mem_iff {A : Set M} {β : Type u₂} {b b' : β → M}
    (h : L.SameTupleTypeOver A b b') {i : β} {a : M} (ha : a ∈ A) :
    b i = a ↔ b' i = a := by
  simpa using h ((Term.var i).equal (L.con (⟨a, ha⟩ : A)).term)

/-- An `L`-automorphism fixing `A` pointwise sends every tuple `b` to a tuple `σ ∘ b` of the same
syntactic type over `A`. -/
theorem Equiv.FixesPointwise.sameTupleTypeOver {σ : M ≃[L] M} {A : Set M}
    (hσ : σ.FixesPointwise A) {β : Type u₂} (b : β → M) :
    L.SameTupleTypeOver A b (σ ∘ b) :=
  fun ψ ↦ (hσ.realize_formula_iff ψ b).symm

/-- In a nonempty `L`-structure `M`, two tuples have the same syntactic type over `A` if and only
if their complete types `(L[[A]].completeTheory M).typeOf` coincide. -/
theorem sameTupleTypeOver_iff_typeOf_eq [Nonempty M] {A : Set M} {β : Type u₂} {b b' : β → M} :
    L.SameTupleTypeOver A b b' ↔
      (L[[A]].completeTheory M).typeOf b = (L[[A]].completeTheory M).typeOf b' := by
  constructor
  · intro h
    refine SetLike.ext fun φ ↦ ?_
    simpa using h (Formula.equivSentence.symm φ)
  · intro h ψ
    have hφ := SetLike.ext_iff.mp h (Formula.equivSentence ψ)
    simpa using hφ

end SameTypeOverLemmas

/-- A map `f : D → N` defined on a subset `D : Set M` is a partial elementary map when it preserves
and reflects satisfaction of all `L`-formulas in `Fin n` variables. -/
def IsPartialElementaryMap (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {D : Set M} (f : D → N) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin n)) (x : Fin n → D),
    φ.Realize (Subtype.val ∘ x) ↔ φ.Realize (f ∘ x)

/-- Definitional equality for `IsPartialElementaryMap`. -/
theorem isPartialElementaryMap_def (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {D : Set M} (f : D → N) :
    L.IsPartialElementaryMap f =
      (∀ (n : ℕ) (φ : L.Formula (Fin n)) (x : Fin n → D),
        φ.Realize (Subtype.val ∘ x) ↔ φ.Realize (f ∘ x)) :=
  rfl

section PartialElementary

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Unfolding equivalence for `IsPartialElementaryMap`. -/
@[simp, grind =]
theorem isPartialElementaryMap_iff {N : Type w'} [L.Structure N] {D : Set M} {f : D → N} :
    L.IsPartialElementaryMap f ↔
      ∀ (n : ℕ) (φ : L.Formula (Fin n)) (x : Fin n → D),
        φ.Realize (Subtype.val ∘ x) ↔ φ.Realize (f ∘ x) :=
  Iff.rfl

/-- Every partial elementary map is injective. -/
theorem IsPartialElementaryMap.injective {N : Type w'} [L.Structure N] {D : Set M} {f : D → N}
    (hf : L.IsPartialElementaryMap f) : Function.Injective f := by
  intro x y hxy
  have h := (hf 2 ((Term.var 0).equal (Term.var 1)) ![x, y]).mpr
  simpa using Subtype.ext (h (by simpa using hxy))

end PartialElementary

/-- An `L`-structure `M` is `κ`-saturated when every finitely satisfiable set of unary formulas
with fewer than `κ` parameters from `M` is realized in `M`. -/
def IsTypeSaturated (L : Language.{u, v}) (M : Type w) [L.Structure M] (κ : Cardinal.{w}) : Prop :=
  ∀ (A : Set M), #A < κ → ∀ (Φ : Set (L[[A]].Formula Unit)),
    (∀ Δ : Finset (L[[A]].Formula Unit), (Δ : Set (L[[A]].Formula Unit)) ⊆ Φ →
      ∃ d : M, ∀ ψ ∈ Δ, ψ.Realize (fun _ ↦ d)) →
    ∃ d : M, ∀ ψ ∈ Φ, ψ.Realize (fun _ ↦ d)

/-- Definitional equality for `IsTypeSaturated`. -/
theorem isTypeSaturated_def (L : Language.{u, v}) (M : Type w) [L.Structure M] (κ : Cardinal.{w}) :
    L.IsTypeSaturated M κ =
      (∀ (A : Set M), #A < κ → ∀ (Φ : Set (L[[A]].Formula Unit)),
        (∀ Δ : Finset (L[[A]].Formula Unit), (Δ : Set (L[[A]].Formula Unit)) ⊆ Φ →
          ∃ d : M, ∀ ψ ∈ Δ, ψ.Realize (fun _ ↦ d)) →
        ∃ d : M, ∀ ψ ∈ Φ, ψ.Realize (fun _ ↦ d)) :=
  rfl

section Saturated

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Unfolding equivalence for `IsTypeSaturated`. -/
@[simp, grind =]
theorem isTypeSaturated_iff {κ : Cardinal.{w}} :
    L.IsTypeSaturated M κ ↔
      ∀ (A : Set M), #A < κ → ∀ (Φ : Set (L[[A]].Formula Unit)),
        (∀ Δ : Finset (L[[A]].Formula Unit), (Δ : Set (L[[A]].Formula Unit)) ⊆ Φ →
          ∃ d : M, ∀ ψ ∈ Δ, ψ.Realize (fun _ ↦ d)) →
        ∃ d : M, ∀ ψ ∈ Φ, ψ.Realize (fun _ ↦ d) :=
  Iff.rfl

private theorem IsTypeSaturated.realize_fin {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (hM : L.IsTypeSaturated M κ) :
    ∀ (n : ℕ) {A : Set M}, #A < κ → ∀ {Φ : Set (L[[A]].Formula (Fin n))},
      (∀ Δ : Finset (L[[A]].Formula (Fin n)), (Δ : Set (L[[A]].Formula (Fin n))) ⊆ Φ →
        ∃ a : Fin n → M, ∀ ψ ∈ Δ, ψ.Realize a) →
      ∃ a : Fin n → M, ∀ ψ ∈ Φ, ψ.Realize a
  | 0, _, _, Φ, hΦ => by
      refine ⟨Fin.elim0, fun ψ hψ ↦ ?_⟩
      obtain ⟨a, ha⟩ := hΦ {ψ} (by simpa using hψ)
      simpa [Subsingleton.elim a Fin.elim0] using ha ψ (Finset.mem_singleton_self ψ)
  | n + 1, A, hA, Φ, hΦ => by
      classical
      let splitFin : Fin (n + 1) → Unit ⊕ Fin n := Fin.cases (Sum.inl ()) Sum.inr
      let proj : Finset (L[[A]].Formula (Fin (n + 1))) → L[[A]].Formula Unit :=
        fun Δ ↦ ((Formula.iInf fun ψ : Δ ↦ ψ.val).relabel splitFin).iExs (Fin n)
      have hproj : ∀ (Δ : Finset (L[[A]].Formula (Fin (n + 1)))) (d : M),
          (proj Δ).Realize (fun _ ↦ d) ↔
            ∃ tail : Fin n → M, ∀ ψ ∈ Δ, ψ.Realize (Fin.cons d tail) := by
        intro Δ d
        simp only [proj, Formula.realize_iExs, Formula.realize_relabel, Formula.realize_iInf,
          Subtype.forall]
        refine exists_congr fun tail ↦ forall₂_congr fun ψ _ ↦ ?_
        have hcons : Sum.elim (fun _ : Unit ↦ d) tail ∘ splitFin = Fin.cons d tail := by
          ext i
          exact Fin.cases rfl (fun _ ↦ rfl) i
        rw [hcons]
      let Φ₁ : Set (L[[A]].Formula Unit) :=
        {θ | ∃ Δ : Finset (L[[A]].Formula (Fin (n + 1))), (Δ : Set _) ⊆ Φ ∧ θ = proj Δ}
      have hΦ₁ : ∀ Γ : Finset (L[[A]].Formula Unit), (Γ : Set _) ⊆ Φ₁ →
          ∃ d : M, ∀ θ ∈ Γ, θ.Realize (fun _ ↦ d) := by
        intro Γ hΓ
        let chooseΔ : Γ → Finset (L[[A]].Formula (Fin (n + 1))) :=
          fun θ ↦ Classical.choose (hΓ θ.property)
        have hchoose_sub : ∀ θ : Γ, (chooseΔ θ : Set _) ⊆ Φ :=
          fun θ ↦ (Classical.choose_spec (hΓ θ.property)).1
        have hchoose_eq : ∀ θ : Γ, θ.val = proj (chooseΔ θ) :=
          fun θ ↦ (Classical.choose_spec (hΓ θ.property)).2
        let Δ_all : Finset (L[[A]].Formula (Fin (n + 1))) := Finset.univ.biUnion chooseΔ
        have hΔ_all : (Δ_all : Set _) ⊆ Φ := by
          intro ψ hψ
          rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hψ) with ⟨θ, -, hψθ⟩
          exact hchoose_sub θ hψθ
        obtain ⟨a, ha⟩ := hΦ Δ_all hΔ_all
        refine ⟨a 0, fun θ hθ ↦ ?_⟩
        rw [show θ = proj (chooseΔ ⟨θ, hθ⟩) from hchoose_eq ⟨θ, hθ⟩, hproj]
        refine ⟨Fin.tail a, fun ψ hψ ↦ ?_⟩
        rw [Fin.cons_self_tail]
        exact ha ψ (Finset.mem_biUnion.mpr ⟨⟨θ, hθ⟩, Finset.mem_univ _, hψ⟩)
      obtain ⟨d₀, hd₀⟩ := hM A hA Φ₁ hΦ₁
      let A' : Set M := insert d₀ A
      have hA' : #A' < κ :=
        Cardinal.mk_insert_le.trans_lt (Cardinal.add_one_lt_of_lt hκ hA)
      let tf : Fin (n + 1) → L[[A']].Term (Fin n) :=
        Fin.cases (L.con ⟨d₀, Set.mem_insert d₀ A⟩).term Term.var
      let substHead : L[[A]].Formula (Fin (n + 1)) → L[[A']].Formula (Fin n) :=
        fun ψ ↦ ((L.lhomWithConstantsMap (Set.inclusion (Set.subset_insert d₀ A))).onFormula
          ψ).subst tf
      have hsubst : ∀ (ψ : L[[A]].Formula (Fin (n + 1))) (tail : Fin n → M),
          (substHead ψ).Realize tail ↔ ψ.Realize (Fin.cons d₀ tail) := by
        intro ψ tail
        rw [Formula.Realize, BoundedFormula.realize_subst]
        change (((L.lhomWithConstantsMap
          (Set.inclusion (Set.subset_insert d₀ A))).onFormula ψ).Realize
            (fun i ↦ (tf i).realize tail)) ↔ ψ.Realize (Fin.cons d₀ tail)
        rw [LHom.realize_onFormula]
        have htf : (fun i : Fin (n + 1) ↦ (tf i).realize tail) = Fin.cons d₀ tail := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [tf]
          · intro k
            rfl
        rw [htf]
      let Φ₂ : Set (L[[A']].Formula (Fin n)) := substHead '' Φ
      have hΦ₂ : ∀ Δ₂ : Finset (L[[A']].Formula (Fin n)), (Δ₂ : Set _) ⊆ Φ₂ →
          ∃ tail : Fin n → M, ∀ φ ∈ Δ₂, φ.Realize tail := by
        intro Δ₂ hΔ₂
        let chooseΨ : Δ₂ → L[[A]].Formula (Fin (n + 1)) :=
          fun φ ↦ Classical.choose (hΔ₂ φ.property)
        have hchoose_mem : ∀ φ : Δ₂, chooseΨ φ ∈ Φ :=
          fun φ ↦ (Classical.choose_spec (hΔ₂ φ.property)).1
        have hchoose_subst : ∀ φ : Δ₂, substHead (chooseΨ φ) = φ.val :=
          fun φ ↦ (Classical.choose_spec (hΔ₂ φ.property)).2
        let Δ₀ : Finset (L[[A]].Formula (Fin (n + 1))) := Finset.univ.image chooseΨ
        have hΔ₀ : (Δ₀ : Set _) ⊆ Φ := by
          intro ψ hψ
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hψ) with ⟨φ, -, rfl⟩
          exact hchoose_mem φ
        have hproj_mem : proj Δ₀ ∈ Φ₁ := ⟨Δ₀, hΔ₀, rfl⟩
        obtain ⟨tail, htail⟩ := (hproj Δ₀ d₀).mp (hd₀ (proj Δ₀) hproj_mem)
        refine ⟨tail, fun φ hφ ↦ ?_⟩
        rw [show φ = substHead (chooseΨ ⟨φ, hφ⟩) from (hchoose_subst ⟨φ, hφ⟩).symm, hsubst]
        exact htail (chooseΨ ⟨φ, hφ⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      obtain ⟨tail, htail⟩ := IsTypeSaturated.realize_fin hκ hM n hA' hΦ₂
      exact ⟨Fin.cons d₀ tail, fun ψ hψ ↦
        (hsubst ψ tail).mp (htail (substHead ψ) ⟨ψ, hψ, rfl⟩)⟩

/-- In a `κ`-saturated structure with `ℵ₀ ≤ κ`, every finitely satisfiable set of formulas in
finitely many free variables over a parameter set `A` with `#A < κ` is realized. -/
theorem IsTypeSaturated.realize_finite {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hM : L.IsTypeSaturated M κ)
    {α : Type u₁} [Finite α] {A : Set M} (hA : #A < κ) {Φ : Set (L[[A]].Formula α)}
    (hΦ : ∀ Δ : Finset (L[[A]].Formula α), (Δ : Set (L[[A]].Formula α)) ⊆ Φ →
      ∃ a : α → M, ∀ ψ ∈ Δ, ψ.Realize a) :
    ∃ a : α → M, ∀ ψ ∈ Φ, ψ.Realize a := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let Φ' : Set (L[[A]].Formula (Fin n)) := Formula.relabel e '' Φ
  have hΦ' : ∀ Δ' : Finset (L[[A]].Formula (Fin n)), (Δ' : Set _) ⊆ Φ' →
      ∃ a₀ : Fin n → M, ∀ φ ∈ Δ', φ.Realize a₀ := by
    intro Δ' hΔ'
    let chooseΨ : Δ' → L[[A]].Formula α := fun φ ↦ Classical.choose (hΔ' φ.property)
    have hmem : ∀ φ : Δ', chooseΨ φ ∈ Φ := fun φ ↦ (Classical.choose_spec (hΔ' φ.property)).1
    have heq : ∀ φ : Δ', (chooseΨ φ).relabel e = φ.val :=
      fun φ ↦ (Classical.choose_spec (hΔ' φ.property)).2
    let Δ : Finset (L[[A]].Formula α) := Finset.univ.image chooseΨ
    have hΔ : (Δ : Set _) ⊆ Φ := by
      intro ψ hψ
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hψ) with ⟨φ, -, rfl⟩
      exact hmem φ
    obtain ⟨a, ha⟩ := hΦ Δ hΔ
    refine ⟨a ∘ e.symm, fun φ hφ ↦ ?_⟩
    rw [show φ = (chooseΨ ⟨φ, hφ⟩).relabel e from (heq ⟨φ, hφ⟩).symm, Formula.realize_relabel]
    have hcomp : (a ∘ e.symm) ∘ e = a := by
      ext x
      simp
    rw [hcomp]
    exact ha (chooseΨ ⟨φ, hφ⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨a₀, ha₀⟩ := hM.realize_fin hκ n hA hΦ'
  refine ⟨a₀ ∘ e, fun ψ hψ ↦ ?_⟩
  simpa using ha₀ (ψ.relabel e) ⟨ψ, hψ, rfl⟩

end Saturated

/-- An `L`-structure `M` is strongly `κ`-homogeneous when every partial elementary map into `M`
defined on a subset of cardinality `< κ` extends to an `L`-automorphism of `M`. -/
def IsStronglyHomogeneous (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (κ : Cardinal.{w}) : Prop :=
  ∀ (D : Set M), #D < κ → ∀ (f : D → M), L.IsPartialElementaryMap f →
    ∃ σ : M ≃[L] M, ∀ x : D, σ x.val = f x

/-- Definitional equality for `IsStronglyHomogeneous`. -/
theorem isStronglyHomogeneous_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (κ : Cardinal.{w}) :
    L.IsStronglyHomogeneous M κ =
      (∀ (D : Set M), #D < κ → ∀ (f : D → M), L.IsPartialElementaryMap f →
        ∃ σ : M ≃[L] M, ∀ x : D, σ x.val = f x) :=
  rfl

section StronglyHomogeneous

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Unfolding equivalence for `IsStronglyHomogeneous`. -/
@[simp, grind =]
theorem isStronglyHomogeneous_iff {κ : Cardinal.{w}} :
    L.IsStronglyHomogeneous M κ ↔
      ∀ (D : Set M), #D < κ → ∀ (f : D → M), L.IsPartialElementaryMap f →
        ∃ σ : M ≃[L] M, ∀ x : D, σ x.val = f x :=
  Iff.rfl

/-- **Galois Orbit Characterization of Syntactic Types**: in a strongly `κ`-homogeneous structure
with `ℵ₀ ≤ κ`, two tuples `b, b' : β → M` with `#A < κ` and `#(Set.range b) < κ` have the same
syntactic type over `A` if and only if some `L`-automorphism fixing `A` pointwise sends `b` to
`b'`. -/
theorem sameTupleTypeOver_iff_exists_equiv_of_range_lt {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (hM : L.IsStronglyHomogeneous M κ) {A : Set M} (hA : #A < κ) {β : Type u₂}
    {b b' : β → M} (hb : #(Set.range b) < κ) :
    L.SameTupleTypeOver A b b' ↔ ∃ σ : M ≃[L] M, σ.FixesPointwise A ∧ σ ∘ b = b' := by
  refine ⟨fun htp ↦ ?_, ?_⟩
  · classical
    let D : Set M := A ∪ Set.range b
    have hD : #D < κ :=
      (Cardinal.mk_union_le A (Set.range b)).trans_lt (Cardinal.add_lt_of_lt hκ hA hb)
    let f : D → M := fun x ↦
      if hx : x.val ∈ A then x.val else b' (Classical.choose (x.property.resolve_left hx))
    have hf_A : ∀ {a : M} (ha : a ∈ A), f ⟨a, Set.mem_union_left _ ha⟩ = a :=
      fun ha ↦ by simp [f, ha]
    have hf_b : ∀ j : β, f ⟨b j, Set.mem_union_right _ ⟨j, rfl⟩⟩ = b' j := by
      intro j
      dsimp only [f]
      split_ifs with hj
      · exact ((htp.eq_mem_iff hj).mp rfl).symm
      · have hmem : b j ∈ Set.range b :=
          (Set.mem_union_right A (⟨j, rfl⟩ : b j ∈ Set.range b)).resolve_left hj
        exact (htp.eq_iff _ j).mp (Classical.choose_spec hmem)
    have hf_elem : L.IsPartialElementaryMap f := by
      intro n φ x
      let t : Fin n → L[[A]].Term β := fun i ↦
        if hi : (x i).val ∈ A then (L.con ⟨(x i).val, hi⟩).term
        else Term.var (Classical.choose ((x i).property.resolve_left hi))
      let ψ : L[[A]].Formula β := ((L.lhomWithConstants A).onFormula φ).subst t
      have hψ_realize : ∀ v : β → M, ψ.Realize v ↔ φ.Realize (fun i ↦ (t i).realize v) := by
        intro v
        rw [Formula.Realize, BoundedFormula.realize_subst]
        exact LHom.realize_onFormula (L.lhomWithConstants A) φ
      have hψb : ψ.Realize b ↔ φ.Realize (Subtype.val ∘ x) := by
        rw [hψ_realize]
        refine Eq.to_iff (congrArg φ.Realize ?_)
        ext i
        dsimp only [t, Function.comp_apply]
        split_ifs with hi
        · simp
        · exact Classical.choose_spec ((x i).property.resolve_left hi)
      have hψb' : ψ.Realize b' ↔ φ.Realize (f ∘ x) := by
        rw [hψ_realize]
        refine Eq.to_iff (congrArg φ.Realize ?_)
        ext i
        dsimp only [t, f, Function.comp_apply]
        split_ifs with hi
        · simp
        · rfl
      exact hψb.symm.trans ((htp ψ).trans hψb')
    obtain ⟨σ, hσ⟩ := hM D hD f hf_elem
    refine ⟨σ, fun a ha ↦ ?_, ?_⟩
    · rw [hσ ⟨a, Set.mem_union_left _ ha⟩, hf_A ha]
    · ext j
      rw [Function.comp_apply, hσ ⟨b j, Set.mem_union_right _ ⟨j, rfl⟩⟩, hf_b j]
  · rintro ⟨σ, hσ, rfl⟩
    exact hσ.sameTupleTypeOver b

/-- In a strongly `κ`-homogeneous structure with `ℵ₀ ≤ κ`, two `β`-tuples (`β : Type w`, `#β < κ`)
have the same syntactic type over `A` (`#A < κ`) if and only if they lie in the same orbit of the
pointwise stabilizer of `A`. -/
theorem sameTupleTypeOver_iff_exists_equiv {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (hM : L.IsStronglyHomogeneous M κ) {A : Set M} (hA : #A < κ) {β : Type w} (hβ : #β < κ)
    {b b' : β → M} :
    L.SameTupleTypeOver A b b' ↔ ∃ σ : M ≃[L] M, σ.FixesPointwise A ∧ σ ∘ b = b' :=
  sameTupleTypeOver_iff_exists_equiv_of_range_lt hκ hM hA (Cardinal.mk_range_le.trans_lt hβ)

/-- Finite-tuple specialization of the Galois orbit characterization of syntactic types over `A`. -/
theorem sameTupleTypeOver_iff_exists_equiv_of_finite {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (hM : L.IsStronglyHomogeneous M κ) {A : Set M} (hA : #A < κ) {β : Type u₂} [Finite β]
    {b b' : β → M} :
    L.SameTupleTypeOver A b b' ↔ ∃ σ : M ≃[L] M, σ.FixesPointwise A ∧ σ ∘ b = b' :=
  have : Finite (Set.range b) :=
    Finite.of_surjective (fun j : β ↦ (⟨b j, j, rfl⟩ : Set.range b))
      fun ⟨_, j, hj⟩ ↦ ⟨j, Subtype.ext hj⟩
  sameTupleTypeOver_iff_exists_equiv_of_range_lt hκ hM hA
    ((mk_lt_aleph0 (Set.range b)).trans_le hκ)

end StronglyHomogeneous

/-- An `I`-indexed sequence of `α`-tuples `a : I → α → M` is order-indiscernible over `A : Set M`
when strictly increasing `n`-tuples of indices realize the same `L[[A]]`-formulas. -/
def IsIndiscernibleSeq (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M)
    {I : Type u₃} [LinearOrder I] {α : Type u₁} (a : I → α → M) : Prop :=
  ∀ (n : ℕ) (f g : Fin n → I), StrictMono f → StrictMono g →
    ∀ (ψ : L[[A]].Formula (Fin n × α)),
      ψ.Realize (fun p ↦ a (f p.1) p.2) ↔ ψ.Realize (fun p ↦ a (g p.1) p.2)

/-- Definitional equality for `IsIndiscernibleSeq`. -/
theorem isIndiscernibleSeq_def (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M)
    {I : Type u₃} [LinearOrder I] {α : Type u₁} (a : I → α → M) :
    L.IsIndiscernibleSeq A a =
      (∀ (n : ℕ) (f g : Fin n → I), StrictMono f → StrictMono g →
        ∀ (ψ : L[[A]].Formula (Fin n × α)),
          ψ.Realize (fun p ↦ a (f p.1) p.2) ↔ ψ.Realize (fun p ↦ a (g p.1) p.2)) :=
  rfl

/-- Every constant sequence is order-indiscernible over any parameter set `A`. -/
theorem IsIndiscernibleSeq.const (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M)
    (I : Type u₃) [LinearOrder I] {α : Type u₁} (c : α → M) :
    L.IsIndiscernibleSeq A (fun _ : I ↦ c) :=
  fun _ _ _ _ _ _ ↦ Iff.rfl

section Indiscernibles

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Unfolding equivalence for `IsIndiscernibleSeq`. -/
@[simp, grind =]
theorem isIndiscernibleSeq_iff {A : Set M} {I : Type u₃} [LinearOrder I] {α : Type u₁}
    {a : I → α → M} :
    L.IsIndiscernibleSeq A a ↔
      ∀ (n : ℕ) (f g : Fin n → I), StrictMono f → StrictMono g →
        ∀ (ψ : L[[A]].Formula (Fin n × α)),
          ψ.Realize (fun p ↦ a (f p.1) p.2) ↔ ψ.Realize (fun p ↦ a (g p.1) p.2) :=
  Iff.rfl

/-- Any two terms of an `A`-indiscernible sequence have the same syntactic type over `A`. -/
theorem IsIndiscernibleSeq.sameTupleTypeOver {A : Set M} {I : Type u₃} [LinearOrder I] {α : Type u₁}
    {a : I → α → M} (h : L.IsIndiscernibleSeq A a) (i j : I) :
    L.SameTupleTypeOver A (a i) (a j) := by
  intro ψ
  have hmono₁ : StrictMono (fun _ : Fin 1 ↦ i) :=
    fun x y hxy ↦ absurd (Subsingleton.elim x y) hxy.ne
  have hmono₂ : StrictMono (fun _ : Fin 1 ↦ j) :=
    fun x y hxy ↦ absurd (Subsingleton.elim x y) hxy.ne
  simpa [Function.comp_def] using
    h 1 (fun _ ↦ i) (fun _ ↦ j) hmono₁ hmono₂ (ψ.relabel fun x ↦ ((0 : Fin 1), x))

/-- Order-indiscernibility over `A` restricts to any parameter subset `A₀ ⊆ A`. -/
theorem IsIndiscernibleSeq.mono_params {A₀ A : Set M} {I : Type u₃} [LinearOrder I]
    {α : Type u₁} {a : I → α → M} (hA : A₀ ⊆ A) (h : L.IsIndiscernibleSeq A a) :
    L.IsIndiscernibleSeq A₀ a :=
  fun n f g hf hg ψ ↦ by
    simpa using h n f g hf hg ((L.lhomWithConstantsMap (Set.inclusion hA)).onFormula ψ)

/-- Precomposing an order-indiscernible sequence with a strictly monotone map preserves
order-indiscernibility. -/
theorem IsIndiscernibleSeq.comp_strictMono {A : Set M} {I : Type u₃} [LinearOrder I]
    {J : Type*} [LinearOrder J] {α : Type u₁} {a : I → α → M} {e : J → I} (he : StrictMono e)
    (h : L.IsIndiscernibleSeq A a) :
    L.IsIndiscernibleSeq A (a ∘ e) :=
  fun n f g hf hg ψ ↦ h n (e ∘ f) (e ∘ g) (he.comp hf) (he.comp hg) ψ

/-- Applying an `L`-automorphism fixing `A` pointwise preserves `A`-indiscernibility. -/
theorem Equiv.FixesPointwise.isIndiscernibleSeq {σ : M ≃[L] M} {A : Set M}
    (hσ : σ.FixesPointwise A) {I : Type u₃} [LinearOrder I] {α : Type u₁} {a : I → α → M}
    (h : L.IsIndiscernibleSeq A a) :
    L.IsIndiscernibleSeq A (fun i v ↦ σ (a i v)) := by
  intro n f g hf hg ψ
  change ψ.Realize (σ ∘ fun p : Fin n × α ↦ a (f p.1) p.2) ↔
    ψ.Realize (σ ∘ fun p : Fin n × α ↦ a (g p.1) p.2)
  rw [hσ.realize_formula_iff, hσ.realize_formula_iff]
  exact h n f g hf hg ψ

/-- Applying an `L`-automorphism `σ : M ≃[L] M` transports `A`-indiscernibility to
`(σ '' A)`-indiscernibility. -/
theorem IsIndiscernibleSeq.congr_equiv {A : Set M} {I : Type u₃} [LinearOrder I] {α : Type u₁}
    {a : I → α → M} (σ : M ≃[L] M) (h : L.IsIndiscernibleSeq A a) :
    L.IsIndiscernibleSeq (σ '' A) (fun i v ↦ σ (a i v)) := by
  intro n f g hf hg ψ
  let eA : ↥(σ '' A) → A := fun x ↦
    ⟨σ.symm x.val, by
      obtain ⟨a₀, ha₀, hEq⟩ := x.property
      simpa [← hEq] using ha₀⟩
  let ψ₀ : L[[A]].Formula (Fin n × α) :=
    BoundedFormula.constantsVarsEquiv.symm
      (Formula.relabel (Sum.map eA id) (BoundedFormula.constantsVarsEquiv ψ))
  have htr : ∀ w : Fin n × α → M, ψ.Realize (σ ∘ w) ↔ ψ₀.Realize w := by
    intro w
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
      Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
    change Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)
        (Sum.elim (fun x : ↥(σ '' A) ↦ (L.con x : M)) (σ ∘ w)) ↔
      Formula.Realize (BoundedFormula.constantsVarsEquiv ψ₀)
        (Sum.elim (fun x : A ↦ (L.con x : M)) w)
    simp only [ψ₀, _root_.Equiv.apply_symm_apply, Formula.realize_relabel]
    have hsum : Sum.elim (fun x : ↥(σ '' A) ↦ (L.con x : M)) (σ ∘ w) =
        σ ∘ (Sum.elim (fun x : A ↦ (L.con x : M)) w ∘ Sum.map eA id) := by
      ext (x | p)
      · simp [eA]
      · rfl
    rw [hsum, StrongHomClass.realize_formula]
  change ψ.Realize (σ ∘ fun p : Fin n × α ↦ a (f p.1) p.2) ↔
    ψ.Realize (σ ∘ fun p : Fin n × α ↦ a (g p.1) p.2)
  rw [htr, htr]
  exact h n f g hf hg ψ₀

/-- **Constancy / Injectivity Dichotomy**: every order-indiscernible sequence is either constant
or injective. -/
theorem IsIndiscernibleSeq.const_or_injective {A : Set M} {I : Type u₃} [LinearOrder I]
    {α : Type u₁} {a : I → α → M} (h : L.IsIndiscernibleSeq A a) :
    (∀ i j : I, a i = a j) ∨ Function.Injective a := by
  by_cases hinj : Function.Injective a
  · exact Or.inr hinj
  · refine Or.inl ?_
    obtain ⟨i₀, j₀, haij, hne⟩ : ∃ i₀ j₀ : I, a i₀ = a j₀ ∧ i₀ ≠ j₀ := by
      simpa [Function.Injective] using hinj
    obtain ⟨u₀, v₀, huv₀, hauv₀⟩ : ∃ u₀ v₀ : I, u₀ < v₀ ∧ a u₀ = a v₀ := by
      rcases lt_trichotomy i₀ j₀ with hlt | rfl | hgt
      · exact ⟨i₀, j₀, hlt, haij⟩
      · exact absurd rfl hne
      · exact ⟨j₀, i₀, hgt, haij.symm⟩
    have pairMono : ∀ {u v : I}, u < v → StrictMono (![u, v] : Fin 2 → I) := by
      intro u v huv ⟨k, hk⟩ ⟨m, hm⟩ hkm
      simp only [Fin.mk_lt_mk] at hkm
      match k, m with
      | 0, 1 => exact huv
      | 0, 0 | 1, 0 | 1, 1 | _ + 2, _ | _, _ + 2 => omega
    have hlt_eq : ∀ {u v : I}, u < v → a u = a v := by
      intro u v huv
      ext x
      let ψ : L[[A]].Formula (Fin 2 × α) := (Term.var (0, x)).equal (Term.var (1, x))
      have hψ := h 2 ![u₀, v₀] ![u, v] (pairMono huv₀) (pairMono huv) ψ
      simpa [ψ] using hψ.mp (by simpa [ψ] using congrFun hauv₀ x)
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlt_eq hij
    · rfl
    · exact (hlt_eq hji).symm

end Indiscernibles

/-- In the empty language `Language.empty`, every injective sequence `d : I → M` is
order-indiscernible over `∅`. -/
theorem isIndiscernibleSeq_empty_of_injective {M : Type w} [Language.empty.Structure M]
    {I : Type u₃} [LinearOrder I] {d : I → M} (hd : Function.Injective d) :
    Language.empty.IsIndiscernibleSeq (∅ : Set M) (fun i (_ : Unit) ↦ d i) := by
  classical
  intro n f g hf hg ψ
  have hfinj : Function.Injective (d ∘ f) := hd.comp hf.injective
  have hginj : Function.Injective (d ∘ g) := hd.comp hg.injective
  let S : Finset M := Finset.univ.image (d ∘ f)
  let T : Finset M := Finset.univ.image (d ∘ g)
  let U : Finset M := S ∪ T
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
  have hTcard : T.card = n := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_fin]
  have hdiff_card : (U \ S).card = (U \ T).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_left (s₁ := S) (s₂ := T))
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_right (s₁ := S) (s₂ := T))
    exact Nat.add_right_cancel (by rw [h1, ← h2, hScard, hTcard])
  let eS : Fin n ≃ ↥S := _root_.Equiv.ofBijective
    (fun k ↦ ⟨d (f k), Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
    ⟨fun k₁ k₂ hk ↦ hfinj (Subtype.ext_iff.mp hk), fun x ↦ by
      rcases Finset.mem_image.mp x.property with ⟨k, -, hk⟩
      exact ⟨k, Subtype.ext hk⟩⟩
  let eT : Fin n ≃ ↥T := _root_.Equiv.ofBijective
    (fun k ↦ ⟨d (g k), Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
    ⟨fun k₁ k₂ hk ↦ hginj (Subtype.ext_iff.mp hk), fun x ↦ by
      rcases Finset.mem_image.mp x.property with ⟨k, -, hk⟩
      exact ⟨k, Subtype.ext hk⟩⟩
  let e₁ : ↥S ≃ ↥T := eS.symm.trans eT
  have he₂_card : Fintype.card ↥(U \ S) = Fintype.card ↥(U \ T) := by
    rw [Fintype.card_coe, Fintype.card_coe, hdiff_card]
  let e₂ : ↥(U \ S) ≃ ↥(U \ T) := Fintype.equivOfCardEq he₂_card
  let toFun : M → M := fun x ↦
    if hxS : x ∈ S then (e₁ ⟨x, hxS⟩).val
    else if hxU : x ∈ U then (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxS⟩⟩).val
    else x
  let invFun : M → M := fun y ↦
    if hyT : y ∈ T then (e₁.symm ⟨y, hyT⟩).val
    else if hyU : y ∈ U then (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyU, hyT⟩⟩).val
    else y
  let e₀ : M ≃ M :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        by_cases hxS : x ∈ S
        · have hyT : (e₁ ⟨x, hxS⟩).val ∈ T := (e₁ ⟨x, hxS⟩).property
          simp only [toFun, invFun, hxS, hyT, ↓reduceDIte]
          exact congrArg Subtype.val (e₁.symm_apply_apply ⟨x, hxS⟩)
        · by_cases hxU : x ∈ U
          · have hmem := Finset.mem_sdiff.mp (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxS⟩⟩).property
            simp only [toFun, invFun, hxS, hxU, hmem.1, hmem.2, ↓reduceDIte]
            exact congrArg Subtype.val (e₂.symm_apply_apply ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxS⟩⟩)
          · have hxT : x ∉ T := fun hT ↦ hxU (Finset.subset_union_right hT)
            simp [toFun, invFun, hxS, hxU, hxT]
      right_inv := fun y ↦ by
        by_cases hyT : y ∈ T
        · have hxS : (e₁.symm ⟨y, hyT⟩).val ∈ S := (e₁.symm ⟨y, hyT⟩).property
          simp only [toFun, invFun, hyT, hxS, ↓reduceDIte]
          exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hyT⟩)
        · by_cases hyU : y ∈ U
          · have hmem := Finset.mem_sdiff.mp (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyU, hyT⟩⟩).property
            simp only [toFun, invFun, hyT, hyU, hmem.1, hmem.2, ↓reduceDIte]
            exact congrArg Subtype.val
              (e₂.apply_symm_apply ⟨y, Finset.mem_sdiff.mpr ⟨hyU, hyT⟩⟩)
          · have hyS : y ∉ S := fun hS ↦ hyU (Finset.subset_union_left hS)
            simp [toFun, invFun, hyT, hyU, hyS] }
  let σ : M ≃[Language.empty] M :=
    { toEquiv := e₀
      map_fun' := fun f ↦ Empty.elim f
      map_rel' := fun r ↦ Empty.elim r }
  have hσ_map : ∀ k : Fin n, σ (d (f k)) = d (g k) := by
    intro k
    have hkS : d (f k) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ k)
    change toFun (d (f k)) = d (g k)
    simp only [toFun, hkS, ↓reduceDIte]
    exact congrArg (fun j ↦ (eT j).val) (eS.symm_apply_apply k)
  have hcomp : (fun p : Fin n × Unit ↦ d (g p.1)) = σ ∘ fun p : Fin n × Unit ↦ d (f p.1) := by
    ext p
    exact (hσ_map p.1).symm
  rw [hcomp]
  exact (Equiv.fixesPointwise_empty σ |>.realize_formula_iff ψ _).symm

section Witnesses

attribute [local instance] Language.emptyStructure

/-- Positive `[Nontrivial]` witness: the standard inclusion `ℕ → ℤ` is order-indiscernible over
`∅` in `Language.empty`. -/
theorem isIndiscernibleSeq_empty_int_natCast :
    Language.empty.IsIndiscernibleSeq (∅ : Set ℤ) (fun (n : ℕ) (_ : Unit) ↦ (n : ℤ)) :=
  isIndiscernibleSeq_empty_of_injective Nat.cast_injective

/-- Negative `[Nontrivial]` witness: the non-constant, non-injective 3-element sequence `(0, 0, 1)`
in `ℤ` is not order-indiscernible over `∅` in `Language.empty`. -/
theorem not_isIndiscernibleSeq_empty_int_three :
    ¬ Language.empty.IsIndiscernibleSeq (∅ : Set ℤ)
        (![fun _ : Unit ↦ (0 : ℤ), fun _ ↦ 0, fun _ ↦ 1] : Fin 3 → Unit → ℤ) := by
  intro h
  rcases h.const_or_injective with hconst | hinj
  · have h02 : (0 : ℤ) = 1 := congrFun (hconst 0 2) ()
    exact Int.zero_ne_one h02
  · have h01 : (0 : Fin 3) = 1 := hinj rfl
    exact Fin.zero_ne_one h01

/-- Existential non-vacuity witness for `IsIndiscernibleSeq` on a nontrivial carrier (`ℤ`) and
nontrivial index order (`ℕ`) with an injective sequence. -/
theorem exists_nontrivial_isIndiscernibleSeq :
    ∃ (L : Language.{0, 0}) (_ : L.Structure ℤ) (a : ℕ → Unit → ℤ),
      Nontrivial ℤ ∧ Function.Injective a ∧ L.IsIndiscernibleSeq ∅ a := by
  refine ⟨Language.empty, inferInstance, fun n _ ↦ (n : ℤ), inferInstance, ?_,
    isIndiscernibleSeq_empty_int_natCast⟩
  intro m n hmn
  exact Nat.cast_injective (congrFun hmn ())

/-- Existential non-tautology witness for `IsIndiscernibleSeq` on a nontrivial carrier (`ℤ`) and
nontrivial finite linear order (`Fin 3`). -/
theorem exists_nontrivial_not_isIndiscernibleSeq :
    ∃ (L : Language.{0, 0}) (_ : L.Structure ℤ) (a : Fin 3 → Unit → ℤ),
      Nontrivial ℤ ∧ Nontrivial (Fin 3) ∧ ¬ L.IsIndiscernibleSeq ∅ a :=
  ⟨Language.empty, inferInstance, ![fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1],
    inferInstance, inferInstance, not_isIndiscernibleSeq_empty_int_three⟩

end Witnesses

end FirstOrder.Language
