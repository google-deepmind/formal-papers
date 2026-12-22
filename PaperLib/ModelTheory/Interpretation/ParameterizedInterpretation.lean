module

public import Mathlib.ModelTheory.Graph
public import Mathlib.ModelTheory.Order

/-!
# Parameterized First-Order Interpretations and Recursive Formula Translation

This module formalizes $d$-dimensional parameterized model-theoretic interpretations between
first-order structures, unpartitioned formula and sentence translation, definable domains and
quotient bijections, interpretability predicates, and recursive translation of terms and bounded
formulas from atomic function-graph and relation formulas, together with atomic and graph
interpretation constructors and positive and negative non-vacuity witnesses on ordered structures.

## Main declarations

- `FirstOrder.Language.Interpretation`: a $d$-dimensional first-order interpretation of an
  `L₁`-structure `N` in an `L₂`-structure `M` over a parameter set `A : Set M`.
- `FirstOrder.Language.Interpretation.translateUnaryFormula`,
  `FirstOrder.Language.Interpretation.translateSentence`: unpartitioned formula and sentence
  translations along an interpretation.
- `FirstOrder.Language.Interpretation.domain`, `FirstOrder.Language.Interpretation.equivSetoid`,
  `FirstOrder.Language.Interpretation.quotientEquiv`: definable domain, kernel setoid, and
  canonical quotient bijection onto `N`.
- `FirstOrder.Language.IsInterpretableIn`, `FirstOrder.Language.EmptyInterpretable`,
  `FirstOrder.Language.Interpretable`: interpretability over `A`, without parameters, and with
  parameters.
- `FirstOrder.Language.translateTerm`, `FirstOrder.Language.translateBoundedFormula`,
  `FirstOrder.Language.Interpretation.ofAtomic`, `FirstOrder.Language.Interpretation.ofGraph`:
  recursive term and bounded-formula translation and atomic and graph constructors.

## References

* J K Truss, *Interpreting the weak monadic second order theory of the ordered rationals*,
  arXiv:2108.09790 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section FirstOrderInterpretations

/- Explicit universes `u₁, v₁, u₂, v₂, w₁, w₂` allow `L₁`, `L₂`, `N`, and `M` to vary freely. -/
universe u₁ v₁ u₂ v₂ w₁ w₂

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language

/-- A *first-order interpretation* (`Interpretation L₁ N L₂ M A`) of an `L₁`-structure `N` in an
`L₂`-structure `M` with parameters in `A : Set M`, consisting of a tuple dimension `dim`, a domain
formula `domainFormula`, a kernel equivalence formula `equivFormula`, a surjective coordinate map
`coord`, and a partitioned formula translation map `translateFormula` compatible with `coord`. -/
@[ext]
structure Interpretation (L₁ : Language.{u₁, v₁}) (N : Type w₁) [L₁.Structure N]
    (L₂ : Language.{u₂, v₂}) (M : Type w₂) [L₂.Structure M] (A : Set M) where
  /-- Tuple dimension of the interpretation in `M`. -/
  dim : ℕ
  /-- Domain formula defining the subset of `Fin dim → M` representing elements of `N`. -/
  domainFormula : L₂[[A]].Formula (Fin dim)
  /-- Formula defining the kernel equivalence relation of `coord` on the domain. -/
  equivFormula : L₂[[A]].Formula (Fin dim ⊕ Fin dim)
  /-- Surjective coordinate map from the interpreted domain in `Fin dim → M` onto `N`. -/
  coord : {x : Fin dim → M // domainFormula.Realize x} → N
  /-- The coordinate map `coord` is surjective onto `N`. -/
  surjective_coord : Function.Surjective coord
  /-- Two domain tuples have the same `coord`-image iff they satisfy `equivFormula` in `M`. -/
  realize_equivFormula_iff : ∀ x y : {x : Fin dim → M // domainFormula.Realize x},
    equivFormula.Realize (Sum.elim x.val y.val) ↔ coord x = coord y
  /-- Translation of partitioned `L₁`-formulas to partitioned `L₂[[A]]`-formulas. -/
  translateFormula : ∀ {m k : ℕ}, L₁.Formula (Fin m ⊕ Fin k) →
    L₂[[A]].Formula ((Fin m × Fin dim) ⊕ (Fin k × Fin dim))
  /-- Realization of `translateFormula φ` on domain tuples in `M` agrees with realization of `φ` on
  their `coord`-images in `N`. -/
  realize_translateFormula_iff : ∀ {m k : ℕ} (φ : L₁.Formula (Fin m ⊕ Fin k))
    (x : Fin m → {v : Fin dim → M // domainFormula.Realize v})
    (y : Fin k → {v : Fin dim → M // domainFormula.Realize v}),
    (translateFormula φ).Realize
      (Sum.elim (fun p : Fin m × Fin dim ↦ (x p.1).val p.2)
        (fun q : Fin k × Fin dim ↦ (y q.1).val q.2)) ↔
      φ.Realize (Sum.elim (fun i : Fin m ↦ coord (x i)) (fun j : Fin k ↦ coord (y j)))

section InterpretationAPI

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
variable {N : Type w₁} {M : Type w₂} [L₁.Structure N] [L₂.Structure M] {A : Set M}

/-- Translates an unpartitioned $n$-ary formula `φ : L₁.Formula (Fin n)` along `I` into
`L₂[[A]].Formula (Fin n × Fin I.dim)`. -/
def Interpretation.translateUnaryFormula (I : Interpretation L₁ N L₂ M A) {n : ℕ}
    (φ : L₁.Formula (Fin n)) : L₂[[A]].Formula (Fin n × Fin I.dim) :=
  (I.translateFormula (m := n) (k := 0) (φ.relabel Sum.inl)).relabel
    (Sum.elim id (fun q : Fin 0 × Fin I.dim ↦ Fin.elim0 q.1))

/-- Definitional unfolding of `I.translateUnaryFormula φ`. -/
theorem Interpretation.translateUnaryFormula_def (I : Interpretation L₁ N L₂ M A) {n : ℕ}
    (φ : L₁.Formula (Fin n)) :
    I.translateUnaryFormula φ = (I.translateFormula (m := n) (k := 0) (φ.relabel Sum.inl)).relabel
      (Sum.elim id (fun q : Fin 0 × Fin I.dim ↦ Fin.elim0 q.1)) := rfl

/-- Realization of `I.translateUnaryFormula φ` on domain tuples agrees with realization of `φ` on
their `coord`-images. -/
theorem Interpretation.realize_translateUnaryFormula_iff (I : Interpretation L₁ N L₂ M A) {n : ℕ}
    (φ : L₁.Formula (Fin n)) (x : Fin n → {v : Fin I.dim → M // I.domainFormula.Realize v}) :
    (I.translateUnaryFormula φ).Realize (fun p : Fin n × Fin I.dim ↦ (x p.1).val p.2) ↔
      φ.Realize (fun i : Fin n ↦ I.coord (x i)) := by
  simp only [Interpretation.translateUnaryFormula, Formula.realize_relabel]
  rw [show (fun p : Fin n × Fin I.dim ↦ (x p.1).val p.2) ∘
        Sum.elim id (fun q : Fin 0 × Fin I.dim ↦ Fin.elim0 q.1) =
      Sum.elim (fun p : Fin n × Fin I.dim ↦ (x p.1).val p.2)
        (fun q : Fin 0 × Fin I.dim ↦ (Fin.elim0 q.1 :
          {v : Fin I.dim → M // I.domainFormula.Realize v}).val q.2) by
    ext (p | ⟨q, _⟩); · rfl
    exact Fin.elim0 q, I.realize_translateFormula_iff, Formula.realize_relabel]
  rfl

/-- Translates a sentence `σ : L₁.Sentence` along `I` into a sentence in `L₂[[A]].Sentence`. -/
def Interpretation.translateSentence (I : Interpretation L₁ N L₂ M A)
    (σ : L₁.Sentence) : L₂[[A]].Sentence :=
  (I.translateUnaryFormula (n := 0) (σ.relabel Empty.elim)).relabel
    (fun p : Fin 0 × Fin I.dim ↦ Fin.elim0 p.1)

/-- Definitional unfolding of `I.translateSentence σ`. -/
theorem Interpretation.translateSentence_def (I : Interpretation L₁ N L₂ M A) (σ : L₁.Sentence) :
    I.translateSentence σ = (I.translateUnaryFormula (n := 0) (σ.relabel Empty.elim)).relabel
      (fun p : Fin 0 × Fin I.dim ↦ Fin.elim0 p.1) := rfl

/-- Realization of `I.translateSentence σ` in `M` agrees with realization of `σ` in `N`. -/
@[simp, grind =]
theorem Interpretation.realize_translateSentence_iff (I : Interpretation L₁ N L₂ M A)
    (σ : L₁.Sentence) : (I.translateSentence σ).Realize M ↔ σ.Realize N := by
  simp only [Sentence.Realize, Interpretation.translateSentence, Formula.realize_relabel]
  rw [show (default : Empty → M) ∘ (fun p : Fin 0 × Fin I.dim ↦ Fin.elim0 p.1) =
      fun p : Fin 0 × Fin I.dim ↦ (Fin.elim0 p.1 :
        {v : Fin I.dim → M // I.domainFormula.Realize v}).val p.2 by ext ⟨i, _⟩; exact Fin.elim0 i,
    I.realize_translateUnaryFormula_iff, Formula.realize_relabel,
    show (fun i : Fin 0 ↦ I.coord (Fin.elim0 i)) ∘ Empty.elim = (default : Empty → N) by
      ext e; exact Empty.elim e]

/-- The definable domain subset of `Fin I.dim → M` cut out by `I.domainFormula`. -/
def Interpretation.domain (I : Interpretation L₁ N L₂ M A) : Set (Fin I.dim → M) :=
  {x | I.domainFormula.Realize x}

/-- Definitional unfolding of `I.domain`. -/
theorem Interpretation.domain_def (I : Interpretation L₁ N L₂ M A) :
    I.domain = {x | I.domainFormula.Realize x} := rfl

/-- Membership in `I.domain` is realization of `I.domainFormula`. -/
@[simp, grind =]
theorem Interpretation.mem_domain_iff (I : Interpretation L₁ N L₂ M A) (x : Fin I.dim → M) :
    x ∈ I.domain ↔ I.domainFormula.Realize x := Iff.rfl

/-- If the interpreted structure `N` is nonempty, then the domain subtype of `I` is nonempty. -/
theorem Interpretation.nonempty_domain (I : Interpretation L₁ N L₂ M A) [Nonempty N] :
    Nonempty {x : Fin I.dim → M // I.domainFormula.Realize x} :=
  let ⟨z⟩ := ‹Nonempty N›; let ⟨u, _⟩ := I.surjective_coord z; ⟨u⟩

/-- The definable equivalence relation on the domain subtype of `I` induced by `I.equivFormula`. -/
@[instance_reducible]
def Interpretation.equivSetoid (I : Interpretation L₁ N L₂ M A) :
    Setoid {x : Fin I.dim → M // I.domainFormula.Realize x} where
  r x y := I.equivFormula.Realize (Sum.elim x.val y.val)
  iseqv := {
    refl x := (I.realize_equivFormula_iff x x).mpr rfl
    symm h := (I.realize_equivFormula_iff _ _).mpr ((I.realize_equivFormula_iff _ _).mp h).symm
    trans h₁ h₂ := (I.realize_equivFormula_iff _ _).mpr
      (((I.realize_equivFormula_iff _ _).mp h₁).trans ((I.realize_equivFormula_iff _ _).mp h₂))
  }

/-- Two domain tuples are related by `I.equivSetoid` iff they have the same coordinate in `N`. -/
@[simp, grind =]
theorem Interpretation.equivSetoid_rel_iff (I : Interpretation L₁ N L₂ M A)
    (x y : {x : Fin I.dim → M // I.domainFormula.Realize x}) :
    (I.equivSetoid).r x y ↔ I.coord x = I.coord y := I.realize_equivFormula_iff x y

/-- The canonical bijection from `Quotient I.equivSetoid` onto `N` induced by `I.coord`. -/
noncomputable def Interpretation.quotientEquiv (I : Interpretation L₁ N L₂ M A) :
    Quotient I.equivSetoid ≃ N :=
  Quotient.congrRight (fun x y ↦ I.realize_equivFormula_iff x y) |>.trans
    (Setoid.quotientKerEquivOfSurjective I.coord I.surjective_coord)

/-- Definitional unfolding of `I.quotientEquiv`. -/
theorem Interpretation.quotientEquiv_def (I : Interpretation L₁ N L₂ M A) :
    I.quotientEquiv = (Quotient.congrRight (fun x y ↦ I.realize_equivFormula_iff x y)).trans
      (Setoid.quotientKerEquivOfSurjective I.coord I.surjective_coord) := rfl

/-- Evaluating `I.quotientEquiv` on the equivalence class of `x` recovers `I.coord x`. -/
@[simp, grind =]
theorem Interpretation.quotientEquiv_mk (I : Interpretation L₁ N L₂ M A)
    (x : {x : Fin I.dim → M // I.domainFormula.Realize x}) :
    I.quotientEquiv (Quotient.mk I.equivSetoid x) = I.coord x := rfl

/-- Applying `I.quotientEquiv.symm` to `I.coord x` recovers the equivalence class of `x`. -/
@[simp, grind =]
theorem Interpretation.quotientEquiv_symm_coord (I : Interpretation L₁ N L₂ M A)
    (x : {x : Fin I.dim → M // I.domainFormula.Realize x}) :
    I.quotientEquiv.symm (I.coord x) = Quotient.mk I.equivSetoid x :=
  I.quotientEquiv.symm_apply_apply (Quotient.mk I.equivSetoid x)

/-- For any `z : N`, the representative `(I.quotientEquiv.symm z).out` maps to `z` under `coord`. -/
@[simp, grind =]
theorem Interpretation.coord_quotientEquiv_symm (I : Interpretation L₁ N L₂ M A) (z : N) :
    I.coord (Quotient.out (s := I.equivSetoid) (I.quotientEquiv.symm z)) = z := by
  rw [← I.quotientEquiv_mk, Quotient.out_eq, _root_.Equiv.apply_symm_apply]

end InterpretationAPI

/-- An `L₁`-structure `N` is *interpretable in `(L₂, M)` over `A : Set M`* if there exists a
first-order interpretation of `N` in `M` with parameters in `A`. -/
def IsInterpretableIn (L₁ : Language.{u₁, v₁}) (N : Type w₁) [L₁.Structure N]
    (L₂ : Language.{u₂, v₂}) (M : Type w₂) [L₂.Structure M] (A : Set M) : Prop :=
  Nonempty (Interpretation L₁ N L₂ M A)

/-- Definitional characterization of `IsInterpretableIn`. -/
@[simp, grind =]
theorem isInterpretableIn_iff (L₁ : Language.{u₁, v₁}) (N : Type w₁) [L₁.Structure N]
    (L₂ : Language.{u₂, v₂}) (M : Type w₂) [L₂.Structure M] (A : Set M) :
    IsInterpretableIn L₁ N L₂ M A ↔ Nonempty (Interpretation L₁ N L₂ M A) := Iff.rfl

/-- An `L₁`-structure `N` is *$\emptyset$-interpretable* in `(L₂, M)` if there exists a first-order
interpretation of `N` in `M` over `∅ : Set M`. -/
def EmptyInterpretable (L₁ : Language.{u₁, v₁}) (N : Type w₁) [L₁.Structure N]
    (L₂ : Language.{u₂, v₂}) (M : Type w₂) [L₂.Structure M] : Prop :=
  Nonempty (Interpretation L₁ N L₂ M (∅ : Set M))

/-- Definitional characterization of `EmptyInterpretable`. -/
@[simp, grind =]
theorem emptyInterpretable_iff (L₁ : Language.{u₁, v₁}) (N : Type w₁) [L₁.Structure N]
    (L₂ : Language.{u₂, v₂}) (M : Type w₂) [L₂.Structure M] :
    EmptyInterpretable L₁ N L₂ M ↔ Nonempty (Interpretation L₁ N L₂ M (∅ : Set M)) := Iff.rfl

/-- Parameter-free interpretability is equivalent to interpretability over `∅ : Set M`. -/
theorem emptyInterpretable_iff_isInterpretableIn (L₁ : Language.{u₁, v₁}) (N : Type w₁)
    [L₁.Structure N] (L₂ : Language.{u₂, v₂}) (M : Type w₂) [L₂.Structure M] :
    EmptyInterpretable L₁ N L₂ M ↔ IsInterpretableIn L₁ N L₂ M (∅ : Set M) := Iff.rfl

/-- An `L₁`-structure `N` is *interpretable* (with parameters) in `(L₂, M)` if there exist a
parameter set `A : Set M` and a first-order interpretation of `N` in `M` over `A`. -/
def Interpretable (L₁ : Language.{u₁, v₁}) (N : Type w₁) [L₁.Structure N]
    (L₂ : Language.{u₂, v₂}) (M : Type w₂) [L₂.Structure M] : Prop :=
  ∃ A : Set M, Nonempty (Interpretation L₁ N L₂ M A)

/-- Definitional characterization of `Interpretable`. -/
@[grind =]
theorem interpretable_iff (L₁ : Language.{u₁, v₁}) (N : Type w₁) [L₁.Structure N]
    (L₂ : Language.{u₂, v₂}) (M : Type w₂) [L₂.Structure M] :
    Interpretable L₁ N L₂ M ↔ ∃ A : Set M, Nonempty (Interpretation L₁ N L₂ M A) := Iff.rfl

/-- Interpretability with parameters is equivalent to interpretability over some `A : Set M`. -/
theorem interpretable_iff_exists_isInterpretableIn (L₁ : Language.{u₁, v₁}) (N : Type w₁)
    [L₁.Structure N] (L₂ : Language.{u₂, v₂}) (M : Type w₂) [L₂.Structure M] :
    Interpretable L₁ N L₂ M ↔ ∃ A : Set M, IsInterpretableIn L₁ N L₂ M A := Iff.rfl

end FirstOrder.Language

end FirstOrderInterpretations

section NonTautologyOfInterpretability

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language

attribute [local instance] Language.orderStructure

/-- Over `Language.order`, `(ℕ, ≤)` is not interpretable in `(Fin 2, ≤)` over any `A`. -/
theorem not_isInterpretableIn_nat_fin_two (A : Set (Fin 2)) :
    ¬ IsInterpretableIn Language.order ℕ Language.order (Fin 2) A := fun ⟨I⟩ ↦
  let _ : Finite ℕ := Finite.of_surjective I.coord I.surjective_coord; not_finite ℕ

/-- In `Language.order`, `(ℕ, ≤)` is not $\emptyset$-interpretable in `(Fin 2, ≤)`. -/
theorem not_emptyInterpretable_nat_fin_two :
    ¬ EmptyInterpretable Language.order ℕ Language.order (Fin 2) :=
  not_isInterpretableIn_nat_fin_two ∅

/-- In `Language.order`, `(ℕ, ≤)` is not interpretable with parameters in `(Fin 2, ≤)`. -/
theorem not_interpretable_nat_fin_two :
    ¬ Interpretable Language.order ℕ Language.order (Fin 2) :=
  fun ⟨A, hA⟩ ↦ not_isInterpretableIn_nat_fin_two A hA

/-- Negative non-tautology witness for `Interpretable` on nontrivial ordered structures. -/
theorem Interpretable.exists_nontrivial_not :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.order.Structure N) (_ : Language.order.Structure M),
      ¬ Interpretable Language.order N Language.order M :=
  ⟨ℕ, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    not_interpretable_nat_fin_two⟩

/-- Negative non-tautology witness for `IsInterpretableIn` on nontrivial ordered structures. -/
theorem IsInterpretableIn.exists_nontrivial_not :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.order.Structure N) (_ : Language.order.Structure M) (A : Set M),
      ¬ IsInterpretableIn Language.order N Language.order M A :=
  ⟨ℕ, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, ∅,
    not_isInterpretableIn_nat_fin_two ∅⟩

/-- Negative non-tautology witness for `EmptyInterpretable` on nontrivial ordered structures. -/
theorem EmptyInterpretable.exists_nontrivial_not :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.order.Structure N) (_ : Language.order.Structure M),
      ¬ EmptyInterpretable Language.order N Language.order M :=
  ⟨ℕ, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    not_emptyInterpretable_nat_fin_two⟩

end FirstOrder.Language

end NonTautologyOfInterpretability

section AtomicTranslationSyntax

/- Explicit universes `u₁, v₁, u₂, v₂, w₂` allow `L₁`, `L₂`, and `M` to vary independently. -/
universe u₁ v₁ u₂ v₂ w₂

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language

/-- Variable-reindexing map splitting off the last bound variable in a $d$-dimensional coordinate
translation of a bounded formula. -/
def snocCoordVar {α : Type*} {k d : ℕ} :
    (α ⊕ Fin (k + 1)) × Fin d → ((α ⊕ Fin k) × Fin d) ⊕ Fin d
  | (Sum.inl a, j) => Sum.inl (Sum.inl a, j)
  | (Sum.inr i, j) => Fin.lastCases (Sum.inr j) (fun i₀ ↦ Sum.inl (Sum.inr i₀, j)) i

/-- Applying `snocCoordVar` to a free variable `(Sum.inl a, j)` keeps it in the left summand. -/
@[simp, grind =]
theorem snocCoordVar_inl {α : Type*} {k d : ℕ} (a : α) (j : Fin d) :
    snocCoordVar (k := k) (Sum.inl a, j) = Sum.inl (Sum.inl a, j) := rfl

/-- Applying `snocCoordVar` to the last bound variable `(Sum.inr (Fin.last k), j)` sends it to the
new right summand `Sum.inr j`. -/
@[simp]
theorem snocCoordVar_inr_last {α : Type*} {k d : ℕ} (j : Fin d) :
    snocCoordVar (α := α) (Sum.inr (Fin.last k), j) = Sum.inr j := by simp [snocCoordVar]

/-- Applying `snocCoordVar` to a prior bound variable `(Sum.inr i₀.castSucc, j)` keeps it in the
left summand. -/
@[simp]
theorem snocCoordVar_inr_castSucc {α : Type*} {k d : ℕ} (i₀ : Fin k) (j : Fin d) :
    snocCoordVar (α := α) (Sum.inr i₀.castSucc, j) = Sum.inl (Sum.inr i₀, j) := by
  simp [snocCoordVar]

/-- Composing a coordinate evaluation with `snocCoordVar` corresponds to evaluating at the
`Fin.snoc`-extended bound assignment. -/
theorem snocCoordVar_comp {α β D : Type*} {k d : ℕ} (val : D → Fin d → β)
    (x : α → D) (xs : Fin k → D) (u : D) :
    Sum.elim (fun p : (α ⊕ Fin k) × Fin d ↦ val (Sum.elim x xs p.1) p.2) (val u) ∘ snocCoordVar =
      fun p : (α ⊕ Fin (k + 1)) × Fin d ↦
        val (Sum.elim x (Fin.snoc (α := fun _ ↦ D) xs u) p.1) p.2 := by
  ext ⟨a | i, j⟩; · rfl
  exact Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Variable-reindexing map eliminating the empty bound-variable summand `Fin 0` in the atomic
interpretation formula translation. -/
def ofAtomicRelabel {m k d : ℕ} :
    ((Fin m ⊕ Fin k) ⊕ Fin 0) × Fin d → (Fin m × Fin d) ⊕ (Fin k × Fin d)
  | (Sum.inl (Sum.inl i), j) => Sum.inl (i, j)
  | (Sum.inl (Sum.inr r), j) => Sum.inr (r, j)
  | (Sum.inr z, _) => Fin.elim0 z

/-- `ofAtomicRelabel` sends left free-variable coordinates `(Sum.inl (Sum.inl i), j)` to
`Sum.inl (i, j)`. -/
@[simp, grind =]
theorem ofAtomicRelabel_inl_inl {m k d : ℕ} (i : Fin m) (j : Fin d) :
    ofAtomicRelabel (k := k) (Sum.inl (Sum.inl i), j) = Sum.inl (i, j) := rfl

/-- `ofAtomicRelabel` sends right free-variable coordinates `(Sum.inl (Sum.inr r), j)` to
`Sum.inr (r, j)`. -/
@[simp, grind =]
theorem ofAtomicRelabel_inl_inr {m k d : ℕ} (r : Fin k) (j : Fin d) :
    ofAtomicRelabel (m := m) (Sum.inl (Sum.inr r), j) = Sum.inr (r, j) := rfl

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {M : Type w₂} {A : Set M}

/-- Recursively translates an `L₁`-term `t : L₁.Term γ` into a formula in
`L₂[[A]].Formula ((γ × Fin d) ⊕ Fin d)` expressing that the coordinate value of `t` on the left
tuple equals the coordinate value of the right tuple. -/
noncomputable def translateTerm {d : ℕ} (domainFormula : L₂[[A]].Formula (Fin d))
    (equivFormula : L₂[[A]].Formula (Fin d ⊕ Fin d))
    (funFormula : ∀ {l : ℕ}, L₁.Functions l → L₂[[A]].Formula ((Fin l × Fin d) ⊕ Fin d))
    {γ : Type*} : L₁.Term γ → L₂[[A]].Formula ((γ × Fin d) ⊕ Fin d)
  | .var i => equivFormula.relabel (Sum.map (fun j : Fin d ↦ (i, j)) id)
  | .func (l := l) f ts =>
    ((Formula.iInf fun r : Fin l ↦
        domainFormula.relabel (fun j : Fin d ↦ Sum.inr (r, j)) ⊓
          (translateTerm domainFormula equivFormula funFormula (ts r)).relabel
            (Sum.elim (Sum.inl ∘ Sum.inl) (fun j : Fin d ↦ Sum.inr (r, j)))) ⊓
      (funFormula f).relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))).iExs (Fin l × Fin d)

/-- Recursively translates a bounded formula `φ : L₁.BoundedFormula α k` into an `L₂[[A]]`-formula
on `(α ⊕ Fin k) × Fin d` using atomic function-graph and relation formulas. -/
noncomputable def translateBoundedFormula {d : ℕ} (domainFormula : L₂[[A]].Formula (Fin d))
    (equivFormula : L₂[[A]].Formula (Fin d ⊕ Fin d))
    (funFormula : ∀ {l : ℕ}, L₁.Functions l → L₂[[A]].Formula ((Fin l × Fin d) ⊕ Fin d))
    (relFormula : ∀ {l : ℕ}, L₁.Relations l → L₂[[A]].Formula (Fin l × Fin d))
    {α : Type*} : ∀ {k : ℕ}, L₁.BoundedFormula α k → L₂[[A]].Formula ((α ⊕ Fin k) × Fin d)
  | _, .falsum => ⊥
  | _, .equal t₁ t₂ =>
    (domainFormula.relabel Sum.inr ⊓
      (translateTerm domainFormula equivFormula funFormula t₁ ⊓
       translateTerm domainFormula equivFormula funFormula t₂)).iExs (Fin d)
  | _, .rel (l := l) R ts =>
    ((Formula.iInf fun r : Fin l ↦
        domainFormula.relabel (fun j : Fin d ↦ Sum.inr (r, j)) ⊓
          (translateTerm domainFormula equivFormula funFormula (ts r)).relabel
            (Sum.elim Sum.inl (fun j : Fin d ↦ Sum.inr (r, j)))) ⊓
      (relFormula R).relabel Sum.inr).iExs (Fin l × Fin d)
  | _, .imp φ₁ φ₂ =>
    (translateBoundedFormula domainFormula equivFormula funFormula relFormula φ₁).imp
      (translateBoundedFormula domainFormula equivFormula funFormula relFormula φ₂)
  | _, .all φ =>
    ((domainFormula.relabel Sum.inr).imp
      ((translateBoundedFormula domainFormula equivFormula funFormula relFormula φ).relabel
        snocCoordVar)).iAlls (Fin d)

section ConstructorSimp

variable {d : ℕ} (domainFormula : L₂[[A]].Formula (Fin d))
  (equivFormula : L₂[[A]].Formula (Fin d ⊕ Fin d))
  (funFormula : ∀ {l : ℕ}, L₁.Functions l → L₂[[A]].Formula ((Fin l × Fin d) ⊕ Fin d))
  (relFormula : ∀ {l : ℕ}, L₁.Relations l → L₂[[A]].Formula (Fin l × Fin d))

/-- Unfolds `translateTerm` on a variable `Term.var i` to a relabeled `equivFormula`. -/
@[simp, grind =] theorem translateTerm_var {γ : Type*} (i : γ) :
    translateTerm domainFormula equivFormula funFormula (Term.var i) =
      equivFormula.relabel (Sum.map (fun j : Fin d ↦ (i, j)) id) := rfl

/-- Unfolds `translateTerm` on a function application `Term.func f ts`. -/
@[simp, grind =] theorem translateTerm_func {γ : Type*} {l : ℕ} (f : L₁.Functions l)
    (ts : Fin l → L₁.Term γ) :
    translateTerm domainFormula equivFormula funFormula (Term.func f ts) =
      ((Formula.iInf fun r : Fin l ↦
          domainFormula.relabel (fun j : Fin d ↦ Sum.inr (r, j)) ⊓
            (translateTerm domainFormula equivFormula funFormula (ts r)).relabel
              (Sum.elim (Sum.inl ∘ Sum.inl) (fun j : Fin d ↦ Sum.inr (r, j)))) ⊓
        (funFormula f).relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))).iExs (Fin l × Fin d) := rfl

/-- Unfolds `translateBoundedFormula` on `BoundedFormula.falsum` to `⊥`. -/
@[simp, grind =] theorem translateBoundedFormula_falsum {α : Type*} {k : ℕ} :
    translateBoundedFormula domainFormula equivFormula funFormula relFormula
      (BoundedFormula.falsum : L₁.BoundedFormula α k) = ⊥ := rfl

/-- Unfolds `translateBoundedFormula` on `⊥` to `⊥`. -/
@[simp, grind =] theorem translateBoundedFormula_bot {α : Type*} {k : ℕ} :
    translateBoundedFormula domainFormula equivFormula funFormula relFormula
      (⊥ : L₁.BoundedFormula α k) = ⊥ := rfl

/-- Unfolds `translateBoundedFormula` on an equality atom `BoundedFormula.equal t₁ t₂`. -/
@[simp, grind =] theorem translateBoundedFormula_equal {α : Type*} {k : ℕ}
    (t₁ t₂ : L₁.Term (α ⊕ Fin k)) :
    translateBoundedFormula domainFormula equivFormula funFormula relFormula
      (BoundedFormula.equal t₁ t₂) =
      (domainFormula.relabel Sum.inr ⊓
        (translateTerm domainFormula equivFormula funFormula t₁ ⊓
         translateTerm domainFormula equivFormula funFormula t₂)).iExs (Fin d) := rfl

/-- Unfolds `translateBoundedFormula` on a relation atom `BoundedFormula.rel R ts`. -/
@[simp, grind =] theorem translateBoundedFormula_rel {α : Type*} {k l : ℕ} (R : L₁.Relations l)
    (ts : Fin l → L₁.Term (α ⊕ Fin k)) :
    translateBoundedFormula domainFormula equivFormula funFormula relFormula
      (BoundedFormula.rel R ts) =
      ((Formula.iInf fun r : Fin l ↦
          domainFormula.relabel (fun j : Fin d ↦ Sum.inr (r, j)) ⊓
            (translateTerm domainFormula equivFormula funFormula (ts r)).relabel
              (Sum.elim Sum.inl (fun j : Fin d ↦ Sum.inr (r, j)))) ⊓
        (relFormula R).relabel Sum.inr).iExs (Fin l × Fin d) := rfl

/-- Unfolds `translateBoundedFormula` on an implication `φ₁.imp φ₂`. -/
@[simp, grind =] theorem translateBoundedFormula_imp {α : Type*} {k : ℕ}
    (φ₁ φ₂ : L₁.BoundedFormula α k) :
    translateBoundedFormula domainFormula equivFormula funFormula relFormula (φ₁.imp φ₂) =
      (translateBoundedFormula domainFormula equivFormula funFormula relFormula φ₁).imp
        (translateBoundedFormula domainFormula equivFormula funFormula relFormula φ₂) := rfl

/-- Unfolds `translateBoundedFormula` on a universal quantification `φ.all`. -/
@[simp, grind =] theorem translateBoundedFormula_all {α : Type*} {k : ℕ}
    (φ : L₁.BoundedFormula α (k + 1)) :
    translateBoundedFormula domainFormula equivFormula funFormula relFormula φ.all =
      ((domainFormula.relabel Sum.inr).imp
        ((translateBoundedFormula domainFormula equivFormula funFormula relFormula φ).relabel
          snocCoordVar)).iAlls (Fin d) := rfl

end ConstructorSimp

/-- Relation-formula family for `Language.graph` induced by a binary adjacency formula
`adjFormula : L₂[[A]].Formula (Fin d ⊕ Fin d)`. -/
def ofGraphRelFormula {d : ℕ} (adjFormula : L₂[[A]].Formula (Fin d ⊕ Fin d)) :
    ∀ {l : ℕ}, Language.graph.Relations l → L₂[[A]].Formula (Fin l × Fin d)
  | 2, .adj => adjFormula.relabel (Sum.elim (fun j ↦ (0, j)) (fun j ↦ (1, j)))

/-- Evaluating `ofGraphRelFormula adjFormula` on `Language.adj` relabels `adjFormula` to
`Fin 2 × Fin d`. -/
@[simp, grind =] theorem ofGraphRelFormula_adj {d : ℕ}
    (adjFormula : L₂[[A]].Formula (Fin d ⊕ Fin d)) :
    ofGraphRelFormula adjFormula Language.adj =
      adjFormula.relabel (Sum.elim (fun j ↦ (0, j)) (fun j ↦ (1, j))) := rfl

end FirstOrder.Language

end AtomicTranslationSyntax

section AtomicTranslationSemantics

/- Explicit universes `u₁, v₁, u₂, v₂, w₁, w₂` allow `L₁`, `L₂`, `N`, and `M` to vary freely. -/
universe u₁ v₁ u₂ v₂ w₁ w₂

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
variable {N : Type w₁} {M : Type w₂} [L₁.Structure N] [L₂.Structure M] {A : Set M}
variable {d : ℕ} (domainFormula : L₂[[A]].Formula (Fin d))
  (equivFormula : L₂[[A]].Formula (Fin d ⊕ Fin d))
  (coord : {x : Fin d → M // domainFormula.Realize x} → N)
  (funFormula : ∀ {l : ℕ}, L₁.Functions l → L₂[[A]].Formula ((Fin l × Fin d) ⊕ Fin d))
  (relFormula : ∀ {l : ℕ}, L₁.Relations l → L₂[[A]].Formula (Fin l × Fin d))
  (hsurj : Function.Surjective coord)
  (hequiv : ∀ x y : {x : Fin d → M // domainFormula.Realize x},
    equivFormula.Realize (Sum.elim x.val y.val) ↔ coord x = coord y)
  (hfun : ∀ {l : ℕ} (f : L₁.Functions l)
    (x : Fin l → {v : Fin d → M // domainFormula.Realize v})
    (y : {v : Fin d → M // domainFormula.Realize v}),
    (funFormula f).Realize (Sum.elim (fun p : Fin l × Fin d ↦ (x p.1).val p.2) y.val) ↔
      Structure.funMap f (fun i ↦ coord (x i)) = coord y)
  (hrel : ∀ {l : ℕ} (R : L₁.Relations l)
    (x : Fin l → {v : Fin d → M // domainFormula.Realize v}),
    (relFormula R).Realize (fun p : Fin l × Fin d ↦ (x p.1).val p.2) ↔
      Structure.RelMap R (fun i ↦ coord (x i)))

include hsurj hequiv hfun in
/-- Realization of `translateTerm` on domain tuples in `M` characterizes term evaluation in `N`
via `coord`. -/
theorem realize_translateTerm_iff {γ : Type*} (t : L₁.Term γ)
    (x : γ → {v : Fin d → M // domainFormula.Realize v})
    (y : {v : Fin d → M // domainFormula.Realize v}) :
    (translateTerm domainFormula equivFormula funFormula t).Realize
      (Sum.elim (fun p : γ × Fin d ↦ (x p.1).val p.2) y.val) ↔
      t.realize (fun a ↦ coord (x a)) = coord y := by
  induction t generalizing y with
  | var i =>
    simp only [translateTerm_var, Formula.realize_relabel, Term.realize_var]
    rw [show Sum.elim (fun p : γ × Fin d ↦ (x p.1).val p.2) y.val ∘
          Sum.map (fun j : Fin d ↦ (i, j)) id =
            Sum.elim (x i).val y.val by ext (_ | _) <;> rfl, hequiv]
  | @func l f ts ih =>
    simp only [translateTerm_func, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
      Formula.realize_relabel, Term.realize_func]
    have hcomp1 (w : Fin l × Fin d → M) (r : Fin l) :
        Sum.elim (Sum.elim (fun p : γ × Fin d ↦ (x p.1).val p.2) y.val) w ∘
          Sum.elim (Sum.inl ∘ Sum.inl) (fun j : Fin d ↦ Sum.inr (r, j)) =
        Sum.elim (fun p : γ × Fin d ↦ (x p.1).val p.2) (fun j ↦ w (r, j)) := by ext (_ | _) <;> rfl
    have hcomp2 (w : Fin l × Fin d → M) :
        Sum.elim (Sum.elim (fun p : γ × Fin d ↦ (x p.1).val p.2) y.val) w ∘
          Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) = Sum.elim w y.val := by ext (_ | _) <;> rfl
    simp only [hcomp1, hcomp2]
    refine ⟨fun ⟨w, hw1, hw2⟩ ↦ ?_, fun h ↦ ?_⟩
    · let w' : Fin l → {v : Fin d → M // domainFormula.Realize v} :=
        fun r ↦ ⟨fun j ↦ w (r, j), (hw1 r).1⟩
      have hts (r : Fin l) : (ts r).realize (fun a ↦ coord (x a)) = coord (w' r) :=
        (ih r (w' r)).mp (hw1 r).2
      simpa only [hts] using (hfun f w' y).mp hw2
    · choose w' hw' using fun r : Fin l ↦ hsurj ((ts r).realize (fun a ↦ coord (x a)))
      refine ⟨fun p : Fin l × Fin d ↦ (w' p.1).val p.2,
        fun r ↦ ⟨(w' r).property, (ih r (w' r)).mpr (hw' r).symm⟩, ?_⟩
      rw [hfun f w' y]; simpa only [hw'] using h

include hsurj hequiv hfun hrel in
/-- Realization of `translateBoundedFormula` on domain tuples in `M` agrees with realization of the
bounded formula on their `coord`-images in `N`. -/
theorem realize_translateBoundedFormula_iff {α : Type*} {k : ℕ} (φ : L₁.BoundedFormula α k)
    (x : α → {v : Fin d → M // domainFormula.Realize v})
    (xs : Fin k → {v : Fin d → M // domainFormula.Realize v}) :
    (translateBoundedFormula domainFormula equivFormula funFormula relFormula φ).Realize
      (fun p : (α ⊕ Fin k) × Fin d ↦ (Sum.elim x xs p.1).val p.2) ↔
      φ.Realize (fun a ↦ coord (x a)) (fun i ↦ coord (xs i)) := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    have hterm := realize_translateTerm_iff domainFormula equivFormula coord funFormula
      hsurj hequiv hfun (x := Sum.elim x xs)
    have hsum : Sum.elim (fun a ↦ coord (x a)) (fun i ↦ coord (xs i)) =
        fun z : α ⊕ Fin _ ↦ coord (Sum.elim x xs z) := by ext (_ | _) <;> rfl
    simp only [translateBoundedFormula_equal, Formula.realize_iExs, Formula.realize_inf,
      Formula.realize_relabel, BoundedFormula.Realize, hsum]
    refine ⟨fun ⟨w, hw, ht₁, ht₂⟩ ↦ ((hterm t₁ ⟨w, hw⟩).mp ht₁).trans
      ((hterm t₂ ⟨w, hw⟩).mp ht₂).symm, fun h ↦ ?_⟩
    obtain ⟨u, hu⟩ := hsurj (t₁.realize (fun z ↦ coord (Sum.elim x xs z)))
    exact ⟨u.val, u.property, (hterm t₁ u).mpr hu.symm, (hterm t₂ u).mpr (h.symm.trans hu.symm)⟩
  | @rel _ l R ts =>
    have hterm := realize_translateTerm_iff domainFormula equivFormula coord funFormula
      hsurj hequiv hfun (x := Sum.elim x xs)
    have hsum : Sum.elim (fun a ↦ coord (x a)) (fun i ↦ coord (xs i)) =
        fun z : α ⊕ Fin _ ↦ coord (Sum.elim x xs z) := by ext (_ | _) <;> rfl
    have hcomp (w : Fin l × Fin d → M) (r : Fin l) :
        Sum.elim (fun p : (α ⊕ Fin _) × Fin d ↦ (Sum.elim x xs p.1).val p.2) w ∘
          Sum.elim Sum.inl (fun j : Fin d ↦ Sum.inr (r, j)) =
        Sum.elim (fun p : (α ⊕ Fin _) × Fin d ↦ (Sum.elim x xs p.1).val p.2) (fun j ↦ w (r,
          j)) := by
      ext (_ | _) <;> rfl
    simp only [translateBoundedFormula_rel, Formula.realize_iExs, Formula.realize_inf,
      Formula.realize_iInf, Formula.realize_relabel, BoundedFormula.Realize, hsum, hcomp,
      Sum.elim_comp_inr]
    refine ⟨fun ⟨w, hw1, hw2⟩ ↦ ?_, fun h ↦ ?_⟩
    · let w' : Fin l → {v : Fin d → M // domainFormula.Realize v} :=
        fun r ↦ ⟨fun j ↦ w (r, j), (hw1 r).1⟩
      have hts (r : Fin l) : (ts r).realize (fun z ↦ coord (Sum.elim x xs z)) = coord (w' r) :=
        (hterm (ts r) (w' r)).mp (hw1 r).2
      simpa only [hts] using (hrel R w').mp hw2
    · choose w' hw' using fun r : Fin l ↦ hsurj ((ts r).realize (fun z ↦ coord (Sum.elim x xs z)))
      refine ⟨fun p : Fin l × Fin d ↦ (w' p.1).val p.2,
        fun r ↦ ⟨(w' r).property, (hterm (ts r) (w' r)).mpr (hw' r).symm⟩, ?_⟩
      rw [hrel R w']; simpa only [hw'] using h
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [translateBoundedFormula_imp, Formula.realize_imp, BoundedFormula.realize_imp,
      ih₁ xs, ih₂ xs]
  | @all k φ ih =>
    simp only [translateBoundedFormula_all, Formula.realize_iAlls, Formula.realize_imp,
      Formula.realize_relabel, BoundedFormula.realize_all]
    have hsnoc (u : {v : Fin d → M // domainFormula.Realize v}) :
        (fun i : Fin (k + 1) ↦
          coord (Fin.snoc (α := fun _ ↦ {v : Fin d → M // domainFormula.Realize v}) xs u i)) =
        Fin.snoc (α := fun _ ↦ N) (fun i : Fin k ↦ coord (xs i)) (coord u) := by
      ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
    refine ⟨fun h z ↦ ?_, fun h w hw ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := hsurj z
      have hu := h u.val u.property
      rwa [snocCoordVar_comp Subtype.val x xs u,
        ih (Fin.snoc (α := fun _ ↦ {v : Fin d → M // domainFormula.Realize v}) xs u),
        hsnoc u] at hu
    · let u : {v : Fin d → M // domainFormula.Realize v} := ⟨w, hw⟩
      have hu := h (coord u)
      rwa [← hsnoc u,
        ← ih (Fin.snoc (α := fun _ ↦ {v : Fin d → M // domainFormula.Realize v}) xs u),
        ← snocCoordVar_comp Subtype.val x xs u] at hu

include hsurj hequiv hfun hrel in
/-- Partitioned formula-translation compatibility for the atomic interpretation constructor. -/
theorem realize_ofAtomic_translateFormula_iff {m k : ℕ} (φ : L₁.Formula (Fin m ⊕ Fin k))
    (x : Fin m → {v : Fin d → M // domainFormula.Realize v})
    (y : Fin k → {v : Fin d → M // domainFormula.Realize v}) :
    ((translateBoundedFormula domainFormula equivFormula funFormula relFormula φ).relabel
      ofAtomicRelabel).Realize
        (Sum.elim (fun p : Fin m × Fin d ↦ (x p.1).val p.2)
          (fun q : Fin k × Fin d ↦ (y q.1).val q.2)) ↔
      φ.Realize (Sum.elim (fun i : Fin m ↦ coord (x i)) (fun j : Fin k ↦ coord (y j))) := by
  simp only [Formula.realize_relabel]
  have hcomp :
      (Sum.elim (fun p : Fin m × Fin d ↦ (x p.1).val p.2)
        (fun q : Fin k × Fin d ↦ (y q.1).val q.2)) ∘ ofAtomicRelabel =
      fun p : ((Fin m ⊕ Fin k) ⊕ Fin 0) × Fin d ↦
        (Sum.elim (Sum.elim x y) Fin.elim0 p.1).val p.2 := by
    ext ⟨(_ | _) | z, _⟩; · rfl
    · rfl
    · exact Fin.elim0 z
  rw [hcomp, realize_translateBoundedFormula_iff domainFormula equivFormula coord
    funFormula relFormula hsurj hequiv hfun hrel φ (Sum.elim x y) Fin.elim0,
    Formula.Realize, iff_iff_eq]
  congr 1
  · ext (_ | _) <;> rfl
  · ext z; exact Fin.elim0 z

end FirstOrder.Language

end AtomicTranslationSemantics

section AtomicConstructors

/- Explicit universes `u₁, v₁, u₂, v₂, w₁, w₂` allow `L₁`, `L₂`, `N`, and `M` to vary freely. -/
universe u₁ v₁ u₂ v₂ w₁ w₂

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
variable {N : Type w₁} {M : Type w₂} [L₁.Structure N] [L₂.Structure M] {A : Set M}

/-- Constructs a first-order `Interpretation` from a domain formula, an equivalence formula, a
surjective coordinate map, and atomic function-graph and relation formulas. -/
noncomputable def Interpretation.ofAtomic (d : ℕ) (domainFormula : L₂[[A]].Formula (Fin d))
    (equivFormula : L₂[[A]].Formula (Fin d ⊕ Fin d))
    (coord : {x : Fin d → M // domainFormula.Realize x} → N) (hsurj : Function.Surjective coord)
    (hequiv : ∀ x y : {x : Fin d → M // domainFormula.Realize x},
      equivFormula.Realize (Sum.elim x.val y.val) ↔ coord x = coord y)
    (funFormula : ∀ {l : ℕ}, L₁.Functions l → L₂[[A]].Formula ((Fin l × Fin d) ⊕ Fin d))
    (hfun : ∀ {l : ℕ} (f : L₁.Functions l)
      (x : Fin l → {v : Fin d → M // domainFormula.Realize v})
      (y : {v : Fin d → M // domainFormula.Realize v}),
      (funFormula f).Realize (Sum.elim (fun p : Fin l × Fin d ↦ (x p.1).val p.2) y.val) ↔
        Structure.funMap f (fun i ↦ coord (x i)) = coord y)
    (relFormula : ∀ {l : ℕ}, L₁.Relations l → L₂[[A]].Formula (Fin l × Fin d))
    (hrel : ∀ {l : ℕ} (R : L₁.Relations l)
      (x : Fin l → {v : Fin d → M // domainFormula.Realize v}),
      (relFormula R).Realize (fun p : Fin l × Fin d ↦ (x p.1).val p.2) ↔
        Structure.RelMap R (fun i ↦ coord (x i))) :
    Interpretation L₁ N L₂ M A where
  dim := d
  domainFormula := domainFormula
  equivFormula := equivFormula
  coord := coord
  surjective_coord := hsurj
  realize_equivFormula_iff := hequiv
  translateFormula φ :=
    (translateBoundedFormula domainFormula equivFormula funFormula relFormula φ).relabel
      ofAtomicRelabel
  realize_translateFormula_iff φ x y :=
    realize_ofAtomic_translateFormula_iff domainFormula equivFormula coord funFormula relFormula
      hsurj hequiv hfun hrel φ x y

variable (d : ℕ) (domainFormula : L₂[[A]].Formula (Fin d))
  (equivFormula : L₂[[A]].Formula (Fin d ⊕ Fin d))
  (coord : {x : Fin d → M // domainFormula.Realize x} → N) (hsurj : Function.Surjective coord)
  (hequiv : ∀ x y : {x : Fin d → M // domainFormula.Realize x},
    equivFormula.Realize (Sum.elim x.val y.val) ↔ coord x = coord y)
  (funFormula : ∀ {l : ℕ}, L₁.Functions l → L₂[[A]].Formula ((Fin l × Fin d) ⊕ Fin d))
  (hfun : ∀ {l : ℕ} (f : L₁.Functions l)
    (x : Fin l → {v : Fin d → M // domainFormula.Realize v})
    (y : {v : Fin d → M // domainFormula.Realize v}),
    (funFormula f).Realize (Sum.elim (fun p : Fin l × Fin d ↦ (x p.1).val p.2) y.val) ↔
      Structure.funMap f (fun i ↦ coord (x i)) = coord y)
  (relFormula : ∀ {l : ℕ}, L₁.Relations l → L₂[[A]].Formula (Fin l × Fin d))
  (hrel : ∀ {l : ℕ} (R : L₁.Relations l)
    (x : Fin l → {v : Fin d → M // domainFormula.Realize v}),
    (relFormula R).Realize (fun p : Fin l × Fin d ↦ (x p.1).val p.2) ↔
      Structure.RelMap R (fun i ↦ coord (x i)))

/-- The tuple dimension of `Interpretation.ofAtomic` is `d`. -/
@[simp, grind =] theorem Interpretation.ofAtomic_dim :
    (Interpretation.ofAtomic d domainFormula equivFormula coord hsurj hequiv
      funFormula hfun relFormula hrel).dim = d := rfl

/-- The domain formula of `Interpretation.ofAtomic` is `domainFormula`. -/
@[simp, grind =] theorem Interpretation.ofAtomic_domainFormula :
    (Interpretation.ofAtomic d domainFormula equivFormula coord hsurj hequiv
      funFormula hfun relFormula hrel).domainFormula = domainFormula := rfl

/-- The equivalence formula of `Interpretation.ofAtomic` is `equivFormula`. -/
@[simp, grind =] theorem Interpretation.ofAtomic_equivFormula :
    (Interpretation.ofAtomic d domainFormula equivFormula coord hsurj hequiv
      funFormula hfun relFormula hrel).equivFormula = equivFormula := rfl

/-- The coordinate map of `Interpretation.ofAtomic` is `coord`. -/
@[simp, grind =] theorem Interpretation.ofAtomic_coord :
    (Interpretation.ofAtomic d domainFormula equivFormula coord hsurj hequiv
      funFormula hfun relFormula hrel).coord = coord := rfl

/-- The partitioned formula translation of `Interpretation.ofAtomic` relabels
`translateBoundedFormula` via `ofAtomicRelabel`. -/
@[simp, grind =] theorem Interpretation.ofAtomic_translateFormula {m k : ℕ}
    (φ : L₁.Formula (Fin m ⊕ Fin k)) :
    (Interpretation.ofAtomic d domainFormula equivFormula coord hsurj hequiv
      funFormula hfun relFormula hrel).translateFormula φ =
      (translateBoundedFormula domainFormula equivFormula funFormula relFormula φ).relabel
        ofAtomicRelabel := rfl

end FirstOrder.Language

end AtomicConstructors

section GraphTranslationSemantics

/- Explicit universes `u₂, v₂, w₂` allow `L₂` and `M` to vary alongside `V`. -/
universe u₂ v₂ w₂

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language

variable {L₂ : Language.{u₂, v₂}} {M : Type w₂} [L₂.Structure M] {A : Set M}
variable {V : Type*} [Language.graph.Structure V]

/-- Atomic relation-formula compatibility for `ofGraphRelFormula`. -/
theorem realize_ofGraphRelFormula_iff {d : ℕ} (domainFormula : L₂[[A]].Formula (Fin d))
    (coord : {x : Fin d → M // domainFormula.Realize x} → V)
    (adjFormula : L₂[[A]].Formula (Fin d ⊕ Fin d))
    (hadj : ∀ x y : {x : Fin d → M // domainFormula.Realize x},
      adjFormula.Realize (Sum.elim x.val y.val) ↔
        Structure.RelMap Language.adj ![coord x, coord y])
    {l : ℕ} (R : Language.graph.Relations l)
    (x : Fin l → {v : Fin d → M // domainFormula.Realize v}) :
    (ofGraphRelFormula adjFormula R).Realize (fun p : Fin l × Fin d ↦ (x p.1).val p.2) ↔
      Structure.RelMap R (fun i ↦ coord (x i)) := by
  rcases R with _ | _
  simp only [ofGraphRelFormula_adj, Formula.realize_relabel]
  have hcomp : (fun p : Fin 2 × Fin d ↦ (x p.1).val p.2) ∘
      Sum.elim (fun j : Fin d ↦ (0, j)) (fun j : Fin d ↦ (1, j)) =
        Sum.elim (x 0).val (x 1).val := by
    ext (_ | _) <;> rfl
  rw [hcomp, show (fun i : Fin 2 ↦ coord (x i)) = ![coord (x 0), coord (x 1)] from
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩), hadj]

/-- Constructs a first-order `Interpretation` of a `Language.graph`-structure `V` in `(L₂, M)` over
`A` from a domain formula, an equivalence formula, a surjective coordinate map, and a binary
adjacency formula `adjFormula : L₂[[A]].Formula (Fin d ⊕ Fin d)`. -/
noncomputable def Interpretation.ofGraph (d : ℕ) (domainFormula : L₂[[A]].Formula (Fin d))
    (equivFormula : L₂[[A]].Formula (Fin d ⊕ Fin d))
    (coord : {x : Fin d → M // domainFormula.Realize x} → V) (hsurj : Function.Surjective coord)
    (hequiv : ∀ x y : {x : Fin d → M // domainFormula.Realize x},
      equivFormula.Realize (Sum.elim x.val y.val) ↔ coord x = coord y)
    (adjFormula : L₂[[A]].Formula (Fin d ⊕ Fin d))
    (hadj : ∀ x y : {x : Fin d → M // domainFormula.Realize x},
      adjFormula.Realize (Sum.elim x.val y.val) ↔
        Structure.RelMap Language.adj ![coord x, coord y]) :
    Interpretation Language.graph V L₂ M A :=
  Interpretation.ofAtomic d domainFormula equivFormula coord hsurj hequiv
    (fun f ↦ Empty.elim f) (fun f ↦ Empty.elim f) (ofGraphRelFormula adjFormula)
    (realize_ofGraphRelFormula_iff domainFormula coord adjFormula hadj)

variable (d : ℕ) (domainFormula : L₂[[A]].Formula (Fin d))
  (equivFormula : L₂[[A]].Formula (Fin d ⊕ Fin d))
  (coord : {x : Fin d → M // domainFormula.Realize x} → V) (hsurj : Function.Surjective coord)
  (hequiv : ∀ x y : {x : Fin d → M // domainFormula.Realize x},
    equivFormula.Realize (Sum.elim x.val y.val) ↔ coord x = coord y)
  (adjFormula : L₂[[A]].Formula (Fin d ⊕ Fin d))
  (hadj : ∀ x y : {x : Fin d → M // domainFormula.Realize x},
    adjFormula.Realize (Sum.elim x.val y.val) ↔
      Structure.RelMap Language.adj ![coord x, coord y])

/-- Definitional unfolding of `Interpretation.ofGraph` in terms of `Interpretation.ofAtomic`. -/
theorem Interpretation.ofGraph_def :
    Interpretation.ofGraph d domainFormula equivFormula coord hsurj hequiv adjFormula hadj =
      Interpretation.ofAtomic d domainFormula equivFormula coord hsurj hequiv
        (fun f ↦ Empty.elim f) (fun f ↦ Empty.elim f) (ofGraphRelFormula adjFormula)
        (realize_ofGraphRelFormula_iff domainFormula coord adjFormula hadj) := rfl

/-- The tuple dimension of `Interpretation.ofGraph` is `d`. -/
@[simp, grind =] theorem Interpretation.ofGraph_dim :
    (Interpretation.ofGraph d domainFormula equivFormula coord hsurj hequiv
      adjFormula hadj).dim = d := rfl

/-- The domain formula of `Interpretation.ofGraph` is `domainFormula`. -/
@[simp, grind =] theorem Interpretation.ofGraph_domainFormula :
    (Interpretation.ofGraph d domainFormula equivFormula coord hsurj hequiv
      adjFormula hadj).domainFormula = domainFormula := rfl

/-- The equivalence formula of `Interpretation.ofGraph` is `equivFormula`. -/
@[simp, grind =] theorem Interpretation.ofGraph_equivFormula :
    (Interpretation.ofGraph d domainFormula equivFormula coord hsurj hequiv
      adjFormula hadj).equivFormula = equivFormula := rfl

/-- The coordinate map of `Interpretation.ofGraph` is `coord`. -/
@[simp, grind =] theorem Interpretation.ofGraph_coord :
    (Interpretation.ofGraph d domainFormula equivFormula coord hsurj hequiv
      adjFormula hadj).coord = coord := rfl

end FirstOrder.Language

end GraphTranslationSemantics

section OrderPositiveWitnesses

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language

attribute [local instance] Language.orderStructure

/-- Unary `Language.order`-formula `∀ w, x₀ ≤ w` defining `0` in `(ℕ, ≤)` without parameters. -/
noncomputable def natZeroOrderFormula : Language.order.Formula (Fin 1) :=
  (Relations.formula₂ Language.orderRel.le
    (Term.var (Sum.inl (0 : Fin 1))) (Term.var (Sum.inr (0 : Fin 1)))).iAlls (Fin 1)

/-- In `(ℕ, ≤)`, `natZeroOrderFormula` defines the singleton `{0}`. -/
@[simp] theorem realize_natZeroOrderFormula_iff (x : Fin 1 → ℕ) :
    natZeroOrderFormula.Realize x ↔ x 0 = 0 := by
  rw [natZeroOrderFormula, Formula.realize_iAlls]
  change (∀ i : Fin 1 → ℕ, x 0 ≤ i 0) ↔ x 0 = 0
  exact ⟨fun h ↦ Nat.eq_zero_of_le_zero (h (fun _ ↦ 0)), fun h i ↦ h.le.trans (Nat.zero_le (i 0))⟩

/-- Explicit $1$-dimensional quotient interpretation of `(Fin 2, ≤)` in `(ℕ, ≤)` over any parameter
set `A : Set ℕ`, identifying `0 : ℕ` with `0 : Fin 2` and all positive naturals with `1 : Fin 2`
via `Interpretation.ofAtomic`. -/
noncomputable def finTwoNatInterpretation (A : Set ℕ) :
    Interpretation Language.order (Fin 2) Language.order ℕ A :=
  Interpretation.ofAtomic 1 ⊤
    ((Language.order.lhomWithConstants A).onFormula
      ((natZeroOrderFormula.relabel (fun _ ↦ Sum.inl (0 : Fin 1))).iff
        (natZeroOrderFormula.relabel (fun _ ↦ Sum.inr (0 : Fin 1)))))
    (fun x ↦ if x.val 0 = 0 then 0 else 1)
    (fun ⟨b, hb⟩ ↦ ⟨⟨fun _ ↦ b, Formula.realize_top.mpr trivial⟩,
      by rcases b with _ | _ | _ <;> [rfl; rfl; omega]⟩)
    (fun x y ↦ by
      simp only [LHom.realize_onFormula, Formula.realize_iff, Formula.realize_relabel,
        realize_natZeroOrderFormula_iff]
      by_cases hx : x.val 0 = 0 <;> by_cases hy : y.val 0 = 0 <;> simp [hx, hy])
    (fun f ↦ Empty.elim f) (fun f ↦ Empty.elim f)
    (fun | .le => (Language.order.lhomWithConstants A).onFormula
          ((natZeroOrderFormula.relabel (fun _ ↦ ((1 : Fin 2), (0 : Fin 1)))).imp
            (natZeroOrderFormula.relabel (fun _ ↦ ((0 : Fin 2), (0 : Fin 1))))))
    (fun R x ↦ by
      rcases R with _ | _
      simp only [LHom.realize_onFormula, Formula.realize_imp, Formula.realize_relabel,
        realize_natZeroOrderFormula_iff]
      change ((x 1).val 0 = 0 → (x 0).val 0 = 0) ↔
        (if (x 0).val 0 = 0 then (0 : Fin 2) else 1) ≤ (if (x 1).val 0 = 0 then 0 else 1)
      by_cases h0 : (x 0).val 0 = 0 <;> by_cases h1 : (x 1).val 0 = 0 <;> simp [h0, h1])

/-- The tuple dimension of `finTwoNatInterpretation A` is `1`. -/
@[simp, grind =] theorem finTwoNatInterpretation_dim (A : Set ℕ) :
    (finTwoNatInterpretation A).dim = 1 := rfl

/-- The domain formula of `finTwoNatInterpretation A` is `⊤`. -/
@[simp, grind =] theorem finTwoNatInterpretation_domainFormula (A : Set ℕ) :
    (finTwoNatInterpretation A).domainFormula = ⊤ := rfl

/-- The coordinate map of `finTwoNatInterpretation A` sends `0` to `0` and positive naturals to
`1`. -/
@[simp, grind =] theorem finTwoNatInterpretation_coord (A : Set ℕ)
    (x : {v : Fin 1 → ℕ // (⊤ : Language.order[[A]].Formula (Fin 1)).Realize v}) :
    (finTwoNatInterpretation A).coord x = if x.val 0 = 0 then 0 else 1 := rfl

/-- The coordinate map of `finTwoNatInterpretation A` is non-injective (`1` and `2` lie in the same
equivalence class over `1 : Fin 2`). -/
theorem not_injective_finTwoNatInterpretation_coord (A : Set ℕ) :
    ¬ Function.Injective (finTwoNatInterpretation A).coord := by
  intro hinj
  have h12 :
      (finTwoNatInterpretation A).coord ⟨fun _ ↦ 1, Formula.realize_top.mpr trivial⟩ =
        (finTwoNatInterpretation A).coord ⟨fun _ ↦ 2, Formula.realize_top.mpr trivial⟩ := rfl
  have heq := congrArg (fun u ↦ u.val ⟨0, by simp⟩) (hinj h12)
  dsimp at heq; omega

/-- Over `Language.order`, `(Fin 2, ≤)` is interpretable in `(ℕ, ≤)` over every `A : Set ℕ`. -/
theorem isInterpretableIn_fin_two_nat (A : Set ℕ) :
    IsInterpretableIn Language.order (Fin 2) Language.order ℕ A :=
  ⟨finTwoNatInterpretation A⟩

/-- Over `Language.order`, `(Fin 2, ≤)` is $\emptyset$-interpretable in `(ℕ, ≤)`. -/
theorem emptyInterpretable_fin_two_nat :
    EmptyInterpretable Language.order (Fin 2) Language.order ℕ :=
  isInterpretableIn_fin_two_nat ∅

/-- Over `Language.order`, `(Fin 2, ≤)` is interpretable with parameters in `(ℕ, ≤)`. -/
theorem interpretable_fin_two_nat :
    Interpretable Language.order (Fin 2) Language.order ℕ :=
  ⟨∅, isInterpretableIn_fin_two_nat ∅⟩

/-- Positive non-vacuity witness for `Interpretation` on distinct nontrivial ordered structures
with a non-injective coordinate map. -/
theorem Interpretation.exists_nontrivial_order :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.order.Structure N) (_ : Language.order.Structure M)
      (A : Set M) (I : Interpretation Language.order N Language.order M A),
      ¬ Function.Injective I.coord :=
  ⟨Fin 2, ℕ, inferInstance, inferInstance, inferInstance, inferInstance, ∅,
    finTwoNatInterpretation ∅, not_injective_finTwoNatInterpretation_coord ∅⟩

/-- Positive non-vacuity witness for `IsInterpretableIn` on nontrivial ordered structures. -/
theorem IsInterpretableIn.exists_nontrivial_order :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.order.Structure N) (_ : Language.order.Structure M) (A : Set M),
      IsInterpretableIn Language.order N Language.order M A :=
  ⟨Fin 2, ℕ, inferInstance, inferInstance, inferInstance, inferInstance, ∅,
    isInterpretableIn_fin_two_nat ∅⟩

/-- Positive non-vacuity witness for `EmptyInterpretable` on nontrivial ordered structures. -/
theorem EmptyInterpretable.exists_nontrivial_order :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.order.Structure N) (_ : Language.order.Structure M),
      EmptyInterpretable Language.order N Language.order M :=
  ⟨Fin 2, ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
    emptyInterpretable_fin_two_nat⟩

/-- Positive non-vacuity witness for `Interpretable` on nontrivial ordered structures. -/
theorem Interpretable.exists_nontrivial_order :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.order.Structure N) (_ : Language.order.Structure M),
      Interpretable Language.order N Language.order M :=
  ⟨Fin 2, ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
    interpretable_fin_two_nat⟩

end FirstOrder.Language

end OrderPositiveWitnesses
