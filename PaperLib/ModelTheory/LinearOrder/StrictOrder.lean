module

public import TauCeti.ModelTheory.Order

import Mathlib.GroupTheory.ArchimedeanDensely

/-!
# The First-Order Language of Strict Order and Linear Order Axioms

This module develops the relational strict-order language `FirstOrder.Language.strictOrder` (`{<}`),
strict-ordered languages (`FirstOrder.Language.IsStrictOrdered`) with canonical injective language
morphisms (`FirstOrder.Language.strictOrderLHom`), compatible strictly ordered structures
(`FirstOrder.Language.StrictOrderedStructure`), strict-order embeddings and quantifier-free
invariance, and the finite axiom systems `FirstOrder.Language.strictLinearOrderTheory` and
`FirstOrder.Language.strictDLO` together with their semantic characterizations, `LinearOrder`
recovery, and `(ℤ, <)` separating witness.

## Main declarations

- `FirstOrder.Language.StrictOrderRel`, `FirstOrder.Language.strictOrder`,
  `FirstOrder.Language.IsStrictOrdered`, `FirstOrder.Language.strictOrderLHom`,
  `FirstOrder.Language.StrictOrderedStructure`: the relational strict-order signature `{<}`,
  strict-ordered languages, canonical injective language morphisms, and strictly ordered structures.
- `FirstOrder.Language.Term.bdLt`, `FirstOrder.Language.Term.bdLe`,
  `FirstOrder.Language.strictOrder.embeddingOfStrictOrderMap`,
  `FirstOrder.Language.strictOrder.embeddingOfOrderEmbedding`,
  `FirstOrder.Language.BoundedFormula.IsQF.realize_strictOrder_iff_of_lt_iff_lt`,
  `FirstOrder.Language.BoundedFormula.IsQF.realize_strictOrder_iff_of_orderEmbedding`: strict and
  weak inequality bounded formulas, strict-order embeddings, and quantifier-free invariance.
- `FirstOrder.Language.axiomO1`..`FirstOrder.Language.axiomO6`,
  `FirstOrder.Language.strictLinearOrderTheory`, `FirstOrder.Language.strictDLO`,
  `FirstOrder.Language.onTheory_strictOrderLHom_strictLinearOrderTheory`,
  `FirstOrder.Language.onTheory_strictOrderLHom_strictDLO`,
  `FirstOrder.Language.model_strictLinearOrderTheory_iff`,
  `FirstOrder.Language.linearOrderOfModelStrictLinearOrder`,
  `FirstOrder.Language.model_strictDLO_iff`, `FirstOrder.Language.model_strictDLO_iff_model_dlo`,
  `Int.model_strictLinearOrderTheory_strictOrder`, `Int.not_model_strictDLO_strictOrder`:
  axioms, theory pushforwards, semantic characterizations, canonical `LinearOrder` recovery, and `ℤ`
  separating witness.

## References

* J K Truss, *Interpreting the weak monadic second order theory of the ordered rationals*,
  arXiv:2108.09790 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w w'

namespace FirstOrder.Language

open FirstOrder Structure BoundedFormula

section Signature

/-- Relation symbols of the strict-order language `{<}`: a single binary symbol `lt`. -/
inductive StrictOrderRel : ℕ → Type
  /-- The unique binary relation symbol representing strict inequality `<`. -/
  | lt : StrictOrderRel 2

namespace StrictOrderRel

/-- Decidable equality on `StrictOrderRel`. -/
instance instDecidableEq {n : ℕ} : DecidableEq (StrictOrderRel n) :=
  fun a b ↦ match a, b with | .lt, .lt => isTrue rfl

/-- `StrictOrderRel n` has at most one element in each arity `n`. -/
instance instSubsingleton {n : ℕ} : Subsingleton (StrictOrderRel n) :=
  ⟨by rintro ⟨⟩ ⟨⟩; rfl⟩

/-- `StrictOrderRel n` is finite in each arity `n`. -/
instance instFintype : ∀ n : ℕ, Fintype (StrictOrderRel n)
  | 0 => ⟨∅, fun x ↦ nomatch x⟩
  | 1 => ⟨∅, fun x ↦ nomatch x⟩
  | 2 => ⟨{.lt}, fun x ↦ by cases x; exact Finset.mem_singleton_self _⟩
  | _ + 3 => ⟨∅, fun x ↦ nomatch x⟩

end StrictOrderRel

/-- The relational first-order language `{<}` with a single binary relation symbol `<`. -/
def strictOrder : Language := ⟨fun _ ↦ Empty, StrictOrderRel⟩

/-- Definitional expansion of `Language.strictOrder`. -/
lemma strictOrder_def : Language.strictOrder = ⟨fun _ ↦ Empty, StrictOrderRel⟩ := rfl

namespace strictOrder

/-- `Language.strictOrder` has no function symbols and is therefore relational. -/
instance instIsRelational : IsRelational Language.strictOrder :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- For every arity `n`, `Language.strictOrder.Functions n` is finite. -/
instance instFintypeFunctions (n : ℕ) : Fintype (Language.strictOrder.Functions n) :=
  inferInstanceAs (Fintype Empty)

/-- Decidable equality on relation symbols of `Language.strictOrder`. -/
instance instDecidableEqRelations {n : ℕ} : DecidableEq (Language.strictOrder.Relations n) :=
  StrictOrderRel.instDecidableEq

/-- Universal quantification over relation symbols of `Language.strictOrder` reduces to `lt`. -/
@[simp] theorem forall_relations {P : ∀ (n) (_ : Language.strictOrder.Relations n), Prop} :
    (∀ {n} (R), P n R) ↔ P 2 .lt :=
  ⟨fun h ↦ h _, fun h n R ↦ match n, R with | 2, .lt => h⟩

/-- `Language.strictOrder.Relations n` has at most one element in each arity `n`. -/
instance instSubsingletonRelations {n : ℕ} : Subsingleton (Language.strictOrder.Relations n) :=
  StrictOrderRel.instSubsingleton

/-- `Language.strictOrder` has no nullary relation symbols. -/
instance instIsEmptyRelationsZero : IsEmpty (Language.strictOrder.Relations 0) :=
  ⟨fun x ↦ by cases x⟩

/-- `Language.strictOrder` has no unary relation symbols. -/
instance instIsEmptyRelationsOne : IsEmpty (Language.strictOrder.Relations 1) :=
  ⟨fun x ↦ by cases x⟩

/-- `Language.strictOrder` has no `(k + 3)`-ary relation symbols for any `k : ℕ`. -/
instance instIsEmptyRelationsAddThree (k : ℕ) : IsEmpty (Language.strictOrder.Relations (k + 3)) :=
  ⟨fun x ↦ nomatch x⟩

/-- `Language.strictOrder` has a unique binary relation symbol `StrictOrderRel.lt`. -/
instance instUniqueRelationsTwo : Unique (Language.strictOrder.Relations 2) :=
  ⟨⟨.lt⟩, fun | .lt => rfl⟩

/-- For every arity `n`, `Language.strictOrder.Relations n` is finite. -/
instance instFintypeRelations (n : ℕ) : Fintype (Language.strictOrder.Relations n) :=
  StrictOrderRel.instFintype n

/-- The indexed sum of all relation symbols of `Language.strictOrder` has a unique element. -/
instance instUniqueSigmaRelations : Unique (Σ n, Language.strictOrder.Relations n) :=
  ⟨⟨⟨2, .lt⟩⟩, fun ⟨n, R⟩ ↦ match n, R with | 2, .lt => rfl⟩

/-- The symbol type `Language.strictOrder.Symbols` has a unique element. -/
instance instUniqueSymbols : Unique Language.strictOrder.Symbols :=
  ⟨⟨Sum.inr default⟩, by
    simp only [Symbols, Sum.forall, reduceCtorEq, Sum.inr.injEq, IsEmpty.forall_iff, true_and]
    exact Unique.eq_default⟩

/-- The cardinality of the symbol type of `Language.strictOrder` is `1`. -/
@[simp, grind =] theorem card_eq_one : Language.strictOrder.card = 1 := by simp [card]

/-- Extracts the underlying variable from a term in `Language.strictOrder`. -/
def Term.toVar {β : Type w} : Language.strictOrder.Term β → β
  | .var v => v
  | .func f _ => Empty.elim f

/-- Extracting the variable from `Term.var v` in `Language.strictOrder` returns `v`. -/
@[simp, grind =] theorem Term.toVar_var {β : Type w} (v : β) :
    Term.toVar (Term.var v : Language.strictOrder.Term β) = v := rfl

/-- Every term `t` in `Language.strictOrder` equals `Term.var (toVar t)`. -/
@[simp] theorem Term.var_toVar {β : Type w} (t : Language.strictOrder.Term β) :
    Term.var (Term.toVar t) = t := by
  cases t with | var _ => rfl | func f _ => exact Empty.elim f

end strictOrder

/-- A language `L` is strict-ordered if it has a distinguished binary symbol `ltSymb` for `<`. -/
class IsStrictOrdered (L : Language.{u, v}) where
  /-- The binary relation symbol representing `<`. -/
  ltSymb : L.Relations 2

export IsStrictOrdered (ltSymb)

/-- `Language.strictOrder` is canonically a strict-ordered language with `ltSymb := .lt`. -/
instance instIsStrictOrderedStrictOrder : IsStrictOrdered Language.strictOrder := ⟨.lt⟩

/-- The empty language `Language.empty` has no binary relation symbols and therefore admits no
`IsStrictOrdered` instance. -/
theorem isEmpty_isStrictOrdered_empty : IsEmpty (IsStrictOrdered Language.empty) :=
  ⟨fun h ↦ Empty.elim h.ltSymb⟩

/-- Every relation symbol of `Language.strictOrder` has arity `2` and equals `ltSymb`. -/
theorem strictOrder.rel_eq_ltSymb :
    ∀ ⦃k : ℕ⦄ (R : Language.strictOrder.Relations k),
      k = 2 ∧ HEq R (ltSymb : Language.strictOrder.Relations 2)
  | 2, .lt => ⟨rfl, HEq.rfl⟩

namespace sum

/-- Disjoint sum of any language `L` with `Language.strictOrder` is strict-ordered via `Sum.inr`. -/
instance instIsStrictOrdered {L : Language.{u, v}} :
    IsStrictOrdered (L.sum Language.strictOrder) := ⟨Sum.inr IsStrictOrdered.ltSymb⟩

end sum

/-- Language homomorphism sending `.lt` of `Language.strictOrder` to `ltSymb` in `L`. -/
def strictOrderLHom (L : Language.{u, v}) [IsStrictOrdered L] : Language.strictOrder →ᴸ L where
  onRelation | _, .lt => ltSymb

/-- Definitional expansion of `strictOrderLHom`. -/
lemma strictOrderLHom_def (L : Language.{u, v}) [IsStrictOrdered L] :
    strictOrderLHom L = { onRelation := fun | _, .lt => ltSymb } := rfl

/-- `strictOrderLHom L` maps `ltSymb` in `Language.strictOrder` to `ltSymb` in `L`. -/
@[simp, grind =] theorem strictOrderLHom_ltSymb (L : Language.{u, v}) [IsStrictOrdered L] :
    (strictOrderLHom L).onRelation ltSymb = (ltSymb : L.Relations 2) := rfl

/-- On `Language.strictOrder`, `strictOrderLHom` is the identity language morphism. -/
@[simp, grind =] theorem strictOrderLHom_strictOrder :
    strictOrderLHom Language.strictOrder = LHom.id Language.strictOrder :=
  LHom.funext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- For any strict-ordered language `L`, `strictOrderLHom L` is injective on symbols. -/
theorem strictOrderLHom_injective (L : Language.{u, v}) [IsStrictOrdered L] :
    (strictOrderLHom L).Injective where
  onFunction {_} f₁ _ _ := Empty.elim f₁
  onRelation {_} R₁ R₂ _ := Subsingleton.elim R₁ R₂

end Signature

section StrictOrderedStructures

variable {L : Language.{u, v}} {α : Type w} {M : Type w'} {n : ℕ}

section InequalityFormulas

variable [IsStrictOrdered L]

/-- The atomic bounded formula $t_1 < t_2$ in a strict-ordered language `L`. -/
def Term.bdLt (t₁ t₂ : L.Term (α ⊕ Fin n)) : L.BoundedFormula α n := ltSymb.boundedFormula₂ t₁ t₂

/-- Definitional expansion of `Term.bdLt`. -/
lemma Term.bdLt_def (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    t₁.bdLt t₂ = ltSymb.boundedFormula₂ t₁ t₂ := rfl

/-- The bounded formula $t_1 \le t_2$, abbreviating $(t_1 < t_2) \vee (t_1 = t_2)$. -/
def Term.bdLe (t₁ t₂ : L.Term (α ⊕ Fin n)) : L.BoundedFormula α n := t₁.bdLt t₂ ⊔ t₁.bdEqual t₂

/-- Definitional expansion of `Term.bdLe`. -/
lemma Term.bdLe_def (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    t₁.bdLe t₂ = t₁.bdLt t₂ ⊔ t₁.bdEqual t₂ := rfl

/-- Pushing `t₁.bdLt t₂` forward along `strictOrderLHom L` sends it to
`((strictOrderLHom L).onTerm t₁).bdLt ((strictOrderLHom L).onTerm t₂)`. -/
theorem onBoundedFormula_strictOrderLHom_bdLt
    (t₁ t₂ : Language.strictOrder.Term (α ⊕ Fin n)) :
    (strictOrderLHom L).onBoundedFormula (t₁.bdLt t₂) =
      ((strictOrderLHom L).onTerm t₁).bdLt ((strictOrderLHom L).onTerm t₂) := by
  simp only [Term.bdLt, Relations.boundedFormula₂, Relations.boundedFormula,
    LHom.onBoundedFormula, strictOrderLHom_ltSymb]
  congr 1
  ext ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]

/-- Pushing `t₁.bdLe t₂` forward along `strictOrderLHom L` sends it to
`((strictOrderLHom L).onTerm t₁).bdLe ((strictOrderLHom L).onTerm t₂)`. -/
theorem onBoundedFormula_strictOrderLHom_bdLe
    (t₁ t₂ : Language.strictOrder.Term (α ⊕ Fin n)) :
    (strictOrderLHom L).onBoundedFormula (t₁.bdLe t₂) =
      ((strictOrderLHom L).onTerm t₁).bdLe ((strictOrderLHom L).onTerm t₂) := by
  change (strictOrderLHom L).onBoundedFormula ((t₁.bdLt t₂).not.imp (t₁.bdEqual t₂)) =
    (((strictOrderLHom L).onTerm t₁).bdLt ((strictOrderLHom L).onTerm t₂)).not.imp
      (((strictOrderLHom L).onTerm t₁).bdEqual ((strictOrderLHom L).onTerm t₂))
  simp only [BoundedFormula.not, LHom.onBoundedFormula, onBoundedFormula_strictOrderLHom_bdLt]
  rfl

/-- The formula `t₁.bdLt t₂` is atomic. -/
theorem Term.isAtomic_bdLt (t₁ t₂ : L.Term (α ⊕ Fin n)) : (t₁.bdLt t₂).IsAtomic :=
  Relations.isAtomic ltSymb ![t₁, t₂]

/-- The formula `t₁.bdLt t₂` is quantifier-free. -/
theorem Term.isQF_bdLt (t₁ t₂ : L.Term (α ⊕ Fin n)) : (t₁.bdLt t₂).IsQF :=
  (Term.isAtomic_bdLt t₁ t₂).isQF

/-- The formula `t₁.bdLe t₂` is quantifier-free. -/
theorem Term.isQF_bdLe (t₁ t₂ : L.Term (α ⊕ Fin n)) : (t₁.bdLe t₂).IsQF :=
  (Term.isQF_bdLt t₁ t₂).sup (BoundedFormula.IsAtomic.equal t₁ t₂).isQF

end InequalityFormulas

/-- Any type equipped with `LT` is canonically a structure in `Language.strictOrder`. -/
@[instance_reducible]
def strictOrderStructure (M : Type*) [LT M] : Language.strictOrder.Structure M where
  RelMap | .lt => fun x ↦ x 0 < x 1

/-- A structure `M` in a strict-ordered language `L` is a `StrictOrderedStructure` if `ltSymb`
is interpreted as the strict order `<` on `M`. -/
class StrictOrderedStructure (L : Language.{u, v}) (M : Type w') [IsStrictOrdered L] [LT M]
    [L.Structure M] : Prop where
  /-- The interpretation of `ltSymb` on a pair `x` agrees with `x 0 < x 1`. -/
  relMap_ltSymb : ∀ (x : Fin 2 → M), RelMap (ltSymb : L.Relations 2) x ↔ x 0 < x 1

export StrictOrderedStructure (relMap_ltSymb)
attribute [simp] relMap_ltSymb

/-- Characterization of `L.StrictOrderedStructure M` in terms of `relMap_ltSymb`. -/
@[grind =] theorem strictOrderedStructure_iff (L : Language.{u, v}) (M : Type w')
    [IsStrictOrdered L] [LT M] [L.Structure M] :
    L.StrictOrderedStructure M ↔
      ∀ (x : Fin 2 → M), RelMap (ltSymb : L.Relations 2) x ↔ x 0 < x 1 :=
  ⟨fun h ↦ h.relMap_ltSymb, fun h ↦ ⟨h⟩⟩

/-- The canonical strict-order structure of `M` interprets `ltSymb` as `<` on `M`. -/
instance strictOrderedStructure_strictOrderStructure (M : Type*) [LT M] :
    @StrictOrderedStructure Language.strictOrder M _ _ (strictOrderStructure M) :=
  @StrictOrderedStructure.mk _ _ _ _ (strictOrderStructure M) fun _ ↦ Iff.rfl

/-- For any strictly ordered `L`-structure `M`, the `Language.strictOrder`-reduct along
`strictOrderLHom L` coincides with `strictOrderStructure M`. -/
@[simp] theorem reduct_strictOrderLHom_eq_strictOrderStructure [IsStrictOrdered L] [LT M]
    [L.Structure M] [L.StrictOrderedStructure M] :
    (strictOrderLHom L).reduct M = strictOrderStructure M := by
  change ({ funMap := fun {k} f xs ↦ funMap ((strictOrderLHom L).onFunction f) xs
            RelMap := fun {k} r xs ↦ RelMap ((strictOrderLHom L).onRelation r) xs } :
          Language.strictOrder.Structure M) =
        { funMap := (strictOrderStructure M).funMap
          RelMap := (strictOrderStructure M).RelMap }
  congr 1
  · funext k f x
    exact Empty.elim f
  · funext k R x
    cases R
    exact propext (relMap_ltSymb x)

/-- Any strictly ordered `L`-structure `M` is an expansion of any compatible
`Language.strictOrder`-structure on `M` along `strictOrderLHom L`. -/
instance instIsExpansionOnStrictOrderLHom [IsStrictOrdered L] [LT M] [L.Structure M]
    [L.StrictOrderedStructure M] [Language.Structure Language.strictOrder M]
    [StrictOrderedStructure Language.strictOrder M] :
    LHom.IsExpansionOn (strictOrderLHom L) M where
  map_onFunction {_} f _ := Empty.elim f
  map_onRelation {k} R x := match k, R with
    | 2, .lt => propext ((relMap_ltSymb (L := L) x).trans
        (relMap_ltSymb (L := Language.strictOrder) x).symm)

/-- Expanding `L` by `Language.strictOrder` preserves the interpretation of `<`. -/
instance strictOrderedStructure_sum [Language.Structure L M] [LT M]
    [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M] :
    (L.sum Language.strictOrder).StrictOrderedStructure M :=
  ⟨fun x ↦ (congrFun (relMap_sumInr (L₁ := L) ltSymb) x).to_iff.trans (relMap_ltSymb x)⟩

/-- Any substructure of a `StrictOrderedStructure` is a `StrictOrderedStructure`. -/
instance instStrictOrderedStructureSubstructure [IsStrictOrdered L] [LT M] [L.Structure M]
    [L.StrictOrderedStructure M] (S : L.Substructure M) : L.StrictOrderedStructure S :=
  ⟨fun x ↦ relMap_ltSymb (S.subtype ∘ x)⟩

/-- Canonical `LT` instance on `N` induced by `ltSymb` in an `L`-structure `N`. -/
@[instance_reducible]
def ltOfStructure (L : Language.{u, v}) [IsStrictOrdered L] (N : Type w') [L.Structure N] :
    LT N where lt a b := RelMap (ltSymb : L.Relations 2) ![a, b]

/-- The canonical `ltOfStructure` makes `N` a `StrictOrderedStructure`. -/
instance strictOrderedStructure_ltOfStructure (L : Language.{u, v}) [IsStrictOrdered L]
    (N : Type w') [L.Structure N] :
    @StrictOrderedStructure L N _ (ltOfStructure L N) _ := by
  refine @StrictOrderedStructure.mk L N _ (ltOfStructure L N) _ fun x ↦ ?_
  have hx : ![x 0, x 1] = x := by ext ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]
  exact iff_of_eq (congrArg (RelMap (ltSymb : L.Relations 2)) hx.symm)

/-- The reverse strict-order structure on `M`, interpreting `<` as `x 1 < x 0`. -/
@[instance_reducible]
def reverseStrictOrderStructure (M : Type*) [LT M] : Language.strictOrder.Structure M where
  RelMap | .lt => fun x ↦ x 1 < x 0

/-- Equipping `ℚ` with the reverse strict order `x 1 < x 0` is not a `StrictOrderedStructure`. -/
theorem not_strictOrderedStructure_reverse_rat :
    ¬ @StrictOrderedStructure Language.strictOrder ℚ _ _ (reverseStrictOrderStructure ℚ) := by
  let _ : Language.strictOrder.Structure ℚ := reverseStrictOrderStructure ℚ
  intro h; have h01 : ((1 : ℚ) < 0 ↔ (0 : ℚ) < 1) := h.relMap_ltSymb ![0, 1]; norm_num at h01

/-- Positive non-vacuity witness for `StrictOrderedStructure` on a nontrivial carrier (`ℚ`). -/
theorem exists_nontrivial_strictOrderedStructure :
    ∃ (M : Type) (_ : Nontrivial M) (_ : LT M) (_ : Language.strictOrder.Structure M),
      Language.strictOrder.StrictOrderedStructure M :=
  ⟨ℚ, inferInstance, inferInstance, strictOrderStructure ℚ,
    strictOrderedStructure_strictOrderStructure ℚ⟩

/-- Negative non-tautology witness for `StrictOrderedStructure` on a nontrivial carrier (`ℚ`). -/
theorem exists_nontrivial_not_strictOrderedStructure :
    ∃ (M : Type) (_ : Nontrivial M) (_ : LT M) (_ : Language.strictOrder.Structure M),
      ¬ Language.strictOrder.StrictOrderedStructure M :=
  ⟨ℚ, inferInstance, inferInstance, reverseStrictOrderStructure ℚ,
    not_strictOrderedStructure_reverse_rat⟩

/-- Realizing `t₁.bdLt t₂` in a `StrictOrderedStructure` evaluates to `<` on the realized terms. -/
@[simp, grind =] theorem Term.realize_bdLt [IsStrictOrdered L] [LT M] [L.Structure M]
    [L.StrictOrderedStructure M] {t₁ t₂ : L.Term (α ⊕ Fin n)} {v : α → M} {xs : Fin n → M} :
    (t₁.bdLt t₂).Realize v xs ↔ t₁.realize (Sum.elim v xs) < t₂.realize (Sum.elim v xs) := by
  simp [Term.bdLt]

/-- Realizing `t₁.bdLe t₂` in a `StrictOrderedStructure` evaluates to `≤` in any partial order. -/
@[simp, grind =] theorem Term.realize_bdLe [IsStrictOrdered L] [PartialOrder M] [L.Structure M]
    [L.StrictOrderedStructure M] {t₁ t₂ : L.Term (α ⊕ Fin n)} {v : α → M} {xs : Fin n → M} :
    (t₁.bdLe t₂).Realize v xs ↔ t₁.realize (Sum.elim v xs) ≤ t₂.realize (Sum.elim v xs) := by
  simp [Term.bdLe, le_iff_lt_or_eq]

/-- Any map `e : M → N` commutes with term realization in `Language.strictOrder`. -/
theorem strictOrder.realize_term_comp {M N : Type*}
    [Language.Structure Language.strictOrder M] [Language.Structure Language.strictOrder N]
    (e : M → N) {β : Type*} (t : Language.strictOrder.Term β) (env : β → M) :
    t.realize (e ∘ env) = e (t.realize env) := by
  rw [← strictOrder.Term.var_toVar t]; rfl

/-- Any order embedding `e : M ↪o N` commutes with term realization in `Language.strictOrder`. -/
theorem strictOrder.realize_term_orderEmbedding {M N : Type*} [LE M] [LE N]
    [Language.Structure Language.strictOrder M] [Language.Structure Language.strictOrder N]
    (e : M ↪o N) {β : Type*} (t : Language.strictOrder.Term β) (env : β → M) :
    t.realize (e ∘ env) = e (t.realize env) :=
  strictOrder.realize_term_comp e t env

/-- Canonical `Language.strictOrder`-embedding induced by any injective map `e : M → N` between
`LT` carriers that preserves and reflects `<`. -/
def strictOrder.embeddingOfStrictOrderMap {M N : Type*} [LT M] [LT N]
    [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M]
    [Language.Structure Language.strictOrder N] [StrictOrderedStructure Language.strictOrder N]
    (e : M → N) (hinj : Function.Injective e) (hlt : ∀ {a b : M}, e a < e b ↔ a < b) :
    M ↪[Language.strictOrder] N where
  toFun := e
  inj' := hinj
  map_fun' {_} f _ := isEmptyElim f
  map_rel' {k} R x := match k, R with
    | 2, .lt => by
      have hN := relMap_ltSymb (L := Language.strictOrder) (M := N) (e ∘ x)
      have hM := relMap_ltSymb (L := Language.strictOrder) (M := M) x
      exact hN.trans (hlt.trans hM.symm)

/-- Coercing `strictOrder.embeddingOfStrictOrderMap e hinj hlt` to a function recovers `e`. -/
@[simp, grind =]
theorem strictOrder.coe_embeddingOfStrictOrderMap {M N : Type*} [LT M] [LT N]
    [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M]
    [Language.Structure Language.strictOrder N] [StrictOrderedStructure Language.strictOrder N]
    (e : M → N) (hinj : Function.Injective e) (hlt : ∀ {a b : M}, e a < e b ↔ a < b) :
    ((strictOrder.embeddingOfStrictOrderMap e hinj hlt : M ↪[Language.strictOrder] N) : M → N) =
      e :=
  rfl

/-- Canonical `Language.strictOrder`-embedding induced by an order embedding `e : M ↪o N` between
preorders equipped with compatible `StrictOrderedStructure`s. -/
def strictOrder.embeddingOfOrderEmbedding {M N : Type*} [Preorder M] [Preorder N]
    [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M]
    [Language.Structure Language.strictOrder N] [StrictOrderedStructure Language.strictOrder N]
    (e : M ↪o N) : M ↪[Language.strictOrder] N :=
  strictOrder.embeddingOfStrictOrderMap e e.injective e.lt_iff_lt

/-- Coercing `strictOrder.embeddingOfOrderEmbedding e` to a function recovers `e`. -/
@[simp, grind =]
theorem strictOrder.coe_embeddingOfOrderEmbedding {M N : Type*} [Preorder M] [Preorder N]
    [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M]
    [Language.Structure Language.strictOrder N] [StrictOrderedStructure Language.strictOrder N]
    (e : M ↪o N) : ((strictOrder.embeddingOfOrderEmbedding e : M ↪[Language.strictOrder] N) :
      M → N) = e :=
  rfl

/-- Any injective strict-order-preserving-and-reflecting map `e : M → N` between `LT` structures
(in particular any strict order embedding between preorders) preserves and reflects realization of
quantifier-free bounded formulas in `Language.strictOrder`. -/
theorem BoundedFormula.IsQF.realize_strictOrder_iff_of_lt_iff_lt
    {M N : Type*} [LT M] [LT N]
    [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M]
    [Language.Structure Language.strictOrder N] [StrictOrderedStructure Language.strictOrder N]
    {e : M → N} (hinj : Function.Injective e) (hlt : ∀ {a b : M}, e a < e b ↔ a < b)
    {α : Type*} {n : ℕ} {ψ : Language.strictOrder.BoundedFormula α n} (hψ : ψ.IsQF)
    (v : α → M) (xs : Fin n → M) :
    ψ.Realize (e ∘ v) (e ∘ xs) ↔ ψ.Realize v xs :=
  hψ.realize_embedding (strictOrder.embeddingOfStrictOrderMap e hinj hlt)

/-- Any order embedding `e : M ↪o N` between preorders with compatible `StrictOrderedStructure`s
preserves and reflects realization of quantifier-free formulas in `Language.strictOrder`. -/
theorem BoundedFormula.IsQF.realize_strictOrder_iff_of_orderEmbedding
    {M N : Type*} [Preorder M] [Preorder N]
    [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M]
    [Language.Structure Language.strictOrder N] [StrictOrderedStructure Language.strictOrder N]
    (e : M ↪o N) {α : Type*} {n : ℕ} {ψ : Language.strictOrder.BoundedFormula α n} (hψ : ψ.IsQF)
    (v : α → M) (xs : Fin n → M) :
    ψ.Realize (e ∘ v) (e ∘ xs) ↔ ψ.Realize v xs :=
  hψ.realize_strictOrder_iff_of_lt_iff_lt e.injective e.lt_iff_lt v xs

end StrictOrderedStructures

section AxiomsAndTheories

section Definitions

variable (L : Language.{u, v}) [IsStrictOrdered L]

/-- Axiom ($\mathrm{O}_1$): $\forall x_0\,\forall x_1\,(x_0 < x_1 \to \neg(x_1 < x_0))$. -/
def axiomO1 : L.Sentence := ∀' ∀' ((&0).bdLt &1 ⟹ ∼((&1).bdLt &0))

/-- Definitional expansion of `axiomO1`. -/
lemma axiomO1_def : axiomO1 L = ∀' ∀' ((&0).bdLt &1 ⟹ ∼((&1).bdLt &0)) := rfl

/-- Axiom ($\mathrm{O}_2$): $\forall x_0\,\forall x_1\,\forall x_2\,((x_0 < x_1 \wedge x_1 < x_2)
\to x_0 < x_2)$. -/
def axiomO2 : L.Sentence := ∀' ∀' ∀' (((&0).bdLt &1 ⊓ (&1).bdLt &2) ⟹ (&0).bdLt &2)

/-- Definitional expansion of `axiomO2`. -/
lemma axiomO2_def :
    axiomO2 L = ∀' ∀' ∀' (((&0).bdLt &1 ⊓ (&1).bdLt &2) ⟹ (&0).bdLt &2) := rfl

/-- Axiom ($\mathrm{O}_3$): $\forall x_0\,\forall x_1\,((x_0 < x_1 \vee x_0 = x_1) \vee x_1 < x_0)$.
-/
def axiomO3 : L.Sentence := ∀' ∀' (((&0).bdLt &1 ⊔ (&0).bdEqual &1) ⊔ (&1).bdLt &0)

/-- Definitional expansion of `axiomO3`. -/
lemma axiomO3_def :
    axiomO3 L = ∀' ∀' (((&0).bdLt &1 ⊔ (&0).bdEqual &1) ⊔ (&1).bdLt &0) := rfl

/-- The finite theory $\{\mathrm{O}_1, \mathrm{O}_2, \mathrm{O}_3\}$ of strict linear orders. -/
def strictLinearOrderTheory : L.Theory := {axiomO1 L, axiomO2 L, axiomO3 L}

/-- Definitional expansion of `strictLinearOrderTheory`. -/
lemma strictLinearOrderTheory_def :
    strictLinearOrderTheory L = {axiomO1 L, axiomO2 L, axiomO3 L} := rfl

/-- Axiom ($\mathrm{O}_4$): $\forall x_0\,\forall x_1\,(x_0 < x_1 \to \exists x_2\,(x_0 < x_2
\wedge x_2 < x_1))$. -/
def axiomO4 : L.Sentence := ∀' ∀' ((&0).bdLt &1 ⟹ ∃' ((&0).bdLt &2 ⊓ (&2).bdLt &1))

/-- Definitional expansion of `axiomO4`. -/
lemma axiomO4_def :
    axiomO4 L = ∀' ∀' ((&0).bdLt &1 ⟹ ∃' ((&0).bdLt &2 ⊓ (&2).bdLt &1)) := rfl

/-- Axiom ($\mathrm{O}_5$): $\forall x_0\,\exists x_1\,(x_0 < x_1)$ (no upper endpoint). -/
def axiomO5 : L.Sentence := ∀' ∃' ((&0).bdLt &1)

/-- Definitional expansion of `axiomO5`. -/
lemma axiomO5_def : axiomO5 L = ∀' ∃' ((&0).bdLt &1) := rfl

/-- Axiom ($\mathrm{O}_6$): $\forall x_0\,\exists x_1\,(x_1 < x_0)$ (no lower endpoint). -/
def axiomO6 : L.Sentence := ∀' ∃' ((&1).bdLt &0)

/-- Definitional expansion of `axiomO6`. -/
lemma axiomO6_def : axiomO6 L = ∀' ∃' ((&1).bdLt &0) := rfl

/-- The theory $\{\mathrm{O}_1, \dots, \mathrm{O}_6\}$ of dense linear orders without endpoints. -/
def strictDLO : L.Theory := strictLinearOrderTheory L ∪ {axiomO4 L, axiomO5 L, axiomO6 L}

/-- Definitional expansion of `strictDLO`. -/
lemma strictDLO_def :
    strictDLO L = strictLinearOrderTheory L ∪ {axiomO4 L, axiomO5 L, axiomO6 L} := rfl

/-- Every model of `strictDLO L` models `strictLinearOrderTheory L`. -/
instance model_strictLinearOrderTheory_of_strictDLO {M : Type w'} [L.Structure M]
    [h : M ⊨ strictDLO L] : M ⊨ strictLinearOrderTheory L := h.mono Set.subset_union_left

private lemma onBoundedFormula_bdLt_inr {n : ℕ} (i j : Fin n) :
    (strictOrderLHom L).onBoundedFormula
        ((&i : Language.strictOrder.Term (Empty ⊕ Fin n)).bdLt &j) =
      (&i : L.Term (Empty ⊕ Fin n)).bdLt &j :=
  onBoundedFormula_strictOrderLHom_bdLt _ _

private lemma onBoundedFormula_bdEqual_inr {n : ℕ} (i j : Fin n) :
    (strictOrderLHom L).onBoundedFormula
        ((&i : Language.strictOrder.Term (Empty ⊕ Fin n)).bdEqual &j) =
      (&i : L.Term (Empty ⊕ Fin n)).bdEqual &j := rfl

private lemma onBoundedFormula_inf {α : Type w} {n : ℕ}
    (φ ψ : Language.strictOrder.BoundedFormula α n) :
    (strictOrderLHom L).onBoundedFormula (φ ⊓ ψ) =
      (strictOrderLHom L).onBoundedFormula φ ⊓ (strictOrderLHom L).onBoundedFormula ψ := rfl

private lemma onBoundedFormula_sup {α : Type w} {n : ℕ}
    (φ ψ : Language.strictOrder.BoundedFormula α n) :
    (strictOrderLHom L).onBoundedFormula (φ ⊔ ψ) =
      (strictOrderLHom L).onBoundedFormula φ ⊔ (strictOrderLHom L).onBoundedFormula ψ := rfl

/-- `strictOrderLHom L` maps `axiomO1 Language.strictOrder` to `axiomO1 L`. -/
@[simp, grind =] theorem onSentence_strictOrderLHom_axiomO1 :
    (strictOrderLHom L).onSentence (axiomO1 Language.strictOrder) = axiomO1 L := by
  simp only [LHom.onSentence, LHom.onFormula, axiomO1, BoundedFormula.not, LHom.onBoundedFormula,
    onBoundedFormula_bdLt_inr]
  rfl

/-- `strictOrderLHom L` maps `axiomO2 Language.strictOrder` to `axiomO2 L`. -/
@[simp, grind =] theorem onSentence_strictOrderLHom_axiomO2 :
    (strictOrderLHom L).onSentence (axiomO2 Language.strictOrder) = axiomO2 L := by
  simp only [LHom.onSentence, LHom.onFormula, axiomO2, LHom.onBoundedFormula, onBoundedFormula_inf,
    onBoundedFormula_bdLt_inr]

/-- `strictOrderLHom L` maps `axiomO3 Language.strictOrder` to `axiomO3 L`. -/
@[simp, grind =] theorem onSentence_strictOrderLHom_axiomO3 :
    (strictOrderLHom L).onSentence (axiomO3 Language.strictOrder) = axiomO3 L := by
  simp only [LHom.onSentence, LHom.onFormula, axiomO3, LHom.onBoundedFormula, onBoundedFormula_sup,
    onBoundedFormula_bdLt_inr, onBoundedFormula_bdEqual_inr]

/-- `strictOrderLHom L` maps `axiomO4 Language.strictOrder` to `axiomO4 L`. -/
@[simp, grind =] theorem onSentence_strictOrderLHom_axiomO4 :
    (strictOrderLHom L).onSentence (axiomO4 Language.strictOrder) = axiomO4 L := by
  simp only [LHom.onSentence, LHom.onFormula, axiomO4, BoundedFormula.ex, BoundedFormula.not,
    LHom.onBoundedFormula, onBoundedFormula_inf, onBoundedFormula_bdLt_inr]
  rfl

/-- `strictOrderLHom L` maps `axiomO5 Language.strictOrder` to `axiomO5 L`. -/
@[simp, grind =] theorem onSentence_strictOrderLHom_axiomO5 :
    (strictOrderLHom L).onSentence (axiomO5 Language.strictOrder) = axiomO5 L := by
  simp only [LHom.onSentence, LHom.onFormula, axiomO5, BoundedFormula.ex, BoundedFormula.not,
    LHom.onBoundedFormula, onBoundedFormula_bdLt_inr]
  rfl

/-- `strictOrderLHom L` maps `axiomO6 Language.strictOrder` to `axiomO6 L`. -/
@[simp, grind =] theorem onSentence_strictOrderLHom_axiomO6 :
    (strictOrderLHom L).onSentence (axiomO6 Language.strictOrder) = axiomO6 L := by
  simp only [LHom.onSentence, LHom.onFormula, axiomO6, BoundedFormula.ex, BoundedFormula.not,
    LHom.onBoundedFormula, onBoundedFormula_bdLt_inr]
  rfl

/-- `strictLinearOrderTheory L` coincides with the pushforward of
`strictLinearOrderTheory Language.strictOrder` along `strictOrderLHom L`. -/
@[simp, grind =] theorem onTheory_strictOrderLHom_strictLinearOrderTheory :
    (strictOrderLHom L).onTheory (strictLinearOrderTheory Language.strictOrder) =
      strictLinearOrderTheory L := by
  simp [LHom.onTheory, strictLinearOrderTheory]

/-- `strictDLO L` coincides with the pushforward of `strictDLO Language.strictOrder` along
`strictOrderLHom L`. -/
@[simp, grind =] theorem onTheory_strictOrderLHom_strictDLO :
    (strictOrderLHom L).onTheory (strictDLO Language.strictOrder) = strictDLO L := by
  simp [LHom.onTheory, strictDLO, strictLinearOrderTheory]

end Definitions

section RealizeAxioms

variable {L : Language.{u, v}} [IsStrictOrdered L] {M : Type w'}
  [LT M] [L.Structure M] [L.StrictOrderedStructure M]

/-- A strictly ordered structure `M` models `axiomO1 L` iff `<` is asymmetric on `M`. -/
@[grind =] theorem realize_axiomO1_iff : M ⊨ axiomO1 L ↔ ∀ x y : M, x < y → ¬ y < x := by
  simp only [axiomO1, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, Term.realize_bdLt,
    Function.comp_apply, Term.realize_var, Sum.elim_inr]; rfl

/-- A strictly ordered structure `M` models `axiomO2 L` iff `<` is transitive on `M`. -/
@[grind =] theorem realize_axiomO2_iff :
    M ⊨ axiomO2 L ↔ ∀ x y z : M, x < y → y < z → x < z := by
  simp only [axiomO2, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, Term.realize_bdLt,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, and_imp]; rfl

/-- A strictly ordered structure `M` models `axiomO3 L` iff `<` is trichotomous on `M`. -/
@[grind =] theorem realize_axiomO3_iff :
    M ⊨ axiomO3 L ↔ ∀ x y : M, (x < y ∨ x = y) ∨ y < x := by
  simp only [axiomO3, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, Term.realize_bdLt,
    Function.comp_apply, Term.realize_var, Sum.elim_inr]; rfl

/-- A strictly ordered structure `M` models `strictLinearOrderTheory L` iff `(· < ·)` is a strict
total order on `M`. -/
theorem model_strictLinearOrderTheory_iff :
    M ⊨ strictLinearOrderTheory L ↔ IsStrictTotalOrder M (· < ·) := by
  simp only [strictLinearOrderTheory, Theory.model_insert_iff, Theory.model_singleton_iff,
    realize_axiomO1_iff, realize_axiomO2_iff, realize_axiomO3_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦
    { irrefl := fun x hx ↦ h1 x x hx hx
      trans := h2
      trichotomous := fun x y hxy hyx ↦ by
        rcases h3 x y with (hlt | heq) | hgt
        · exact False.elim (hxy hlt)
        · exact heq
        · exact False.elim (hyx hgt) }, fun h ↦ ?_⟩
  refine ⟨fun x y hxy hyx ↦ h.irrefl x (h.trans x y x hxy hyx), h.trans, fun x y ↦ ?_⟩
  by_cases hlt : x < y
  · exact Or.inl (Or.inl hlt)
  · by_cases hgt : y < x
    · exact Or.inr hgt
    · exact Or.inl (Or.inr (h.trichotomous x y hlt hgt))

/-- A strictly ordered structure `M` models `axiomO4 L` iff `DenselyOrdered M` holds. -/
@[simp, grind =] theorem realize_axiomO4_iff : M ⊨ axiomO4 L ↔ DenselyOrdered M := by
  simp only [axiomO4, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    Term.realize_bdLt]
  exact ⟨fun h ↦ ⟨fun a b hab ↦ h a b hab⟩, fun _ a b hab ↦ exists_between hab⟩

/-- A strictly ordered structure `M` models `axiomO5 L` iff `NoMaxOrder M` holds. -/
@[simp, grind =] theorem realize_axiomO5_iff : M ⊨ axiomO5 L ↔ NoMaxOrder M := by
  simp only [axiomO5, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, Term.realize_bdLt]
  exact ⟨fun h ↦ ⟨fun a ↦ h a⟩, fun _ a ↦ exists_gt a⟩

/-- A strictly ordered structure `M` models `axiomO6 L` iff `NoMinOrder M` holds. -/
@[simp, grind =] theorem realize_axiomO6_iff : M ⊨ axiomO6 L ↔ NoMinOrder M := by
  simp only [axiomO6, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, Term.realize_bdLt]
  exact ⟨fun h ↦ ⟨fun a ↦ h a⟩, fun _ a ↦ exists_lt a⟩

/-- `M` models `strictDLO L` iff `<` is a dense strict total order without endpoints. -/
theorem model_strictDLO_iff :
    M ⊨ strictDLO L ↔
      IsStrictTotalOrder M (· < ·) ∧ DenselyOrdered M ∧ NoMaxOrder M ∧ NoMinOrder M := by
  rw [strictDLO, Theory.model_union_iff, model_strictLinearOrderTheory_iff,
    Theory.model_insert_iff, Theory.model_insert_iff, Theory.model_singleton_iff,
    realize_axiomO4_iff, realize_axiomO5_iff, realize_axiomO6_iff]

end RealizeAxioms

section LinearOrderModels

/-- Every `LinearOrder` with a compatible `StrictOrderedStructure` models
`strictLinearOrderTheory L`. -/
instance model_strictLinearOrderTheory {L : Language.{u, v}} [IsStrictOrdered L] {N : Type w'}
    [LinearOrder N] [L.Structure N] [L.StrictOrderedStructure N] :
    N ⊨ strictLinearOrderTheory L :=
  model_strictLinearOrderTheory_iff.mpr inferInstance

/-- Constructs a `LinearOrder` from a strict total order `<` via `linearOrderOfSTO`. -/
@[instance_reducible]
noncomputable def linearOrderOfStrictTotalOrder {N : Type w'} [LT N]
    (h : IsStrictTotalOrder N (· < ·)) : LinearOrder N :=
  @linearOrderOfSTO N (· < ·) h (Classical.decRel _)

/-- Canonical `LinearOrder` on any model of `strictLinearOrderTheory L`. -/
@[instance_reducible]
noncomputable def linearOrderOfModelStrictLinearOrder (L : Language.{u, v}) [IsStrictOrdered L]
    (N : Type w') [L.Structure N] [hN : N ⊨ strictLinearOrderTheory L] : LinearOrder N :=
  let _ : LT N := ltOfStructure L N
  linearOrderOfStrictTotalOrder (model_strictLinearOrderTheory_iff.mp hN)

/-- Every dense linear order without endpoints models `strictDLO L`. -/
instance model_strictDLO {L : Language.{u, v}} [IsStrictOrdered L] {N : Type w'} [LinearOrder N]
    [L.Structure N] [L.StrictOrderedStructure N] [DenselyOrdered N] [NoMaxOrder N]
    [NoMinOrder N] : N ⊨ strictDLO L :=
  model_strictDLO_iff.mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Equivalence between `strictDLO L` and `Language.dlo` on any `LinearOrder` interpreting both
`<` and `≤`. -/
theorem model_strictDLO_iff_model_dlo {L : Language.{u, v}} [IsStrictOrdered L] {N : Type w'}
    [LinearOrder N] [L.IsOrdered] [L.Structure N] [L.OrderedStructure N]
    [L.StrictOrderedStructure N] : N ⊨ strictDLO L ↔ N ⊨ L.dlo := by
  simp only [model_strictDLO_iff, dlo, Theory.model_union_iff, model_linearOrder,
    Theory.model_insert_iff, Theory.model_singleton_iff, realize_noTopOrder_iff,
    realize_noBotOrder_iff, realize_denselyOrdered_iff, true_and]
  have hsto : IsStrictTotalOrder N (· < ·) := inferInstance
  simp only [hsto, true_and]
  refine ⟨fun ⟨hD, _, _⟩ ↦ ⟨⟨fun a ↦ ?_⟩, ⟨fun a ↦ ?_⟩, hD⟩,
    fun ⟨_, _, hD⟩ ↦ ⟨hD, NoTopOrder.to_noMaxOrder N, NoBotOrder.to_noMinOrder N⟩⟩
  · obtain ⟨b, hb⟩ := exists_gt a; exact ⟨b, not_le.mpr hb⟩
  · obtain ⟨b, hb⟩ := exists_lt a; exact ⟨b, not_le.mpr hb⟩

/-- Equipping `ℤ` with `<` models `strictLinearOrderTheory Language.strictOrder`. -/
theorem _root_.Int.model_strictLinearOrderTheory_strictOrder :
    @Theory.Model Language.strictOrder ℤ (strictOrderStructure ℤ)
      (strictLinearOrderTheory Language.strictOrder) := by
  let _ : Language.strictOrder.Structure ℤ := strictOrderStructure ℤ; infer_instance

/-- Separating witness on `ℤ`: `(ℤ, <)` does not model `strictDLO Language.strictOrder`. -/
theorem _root_.Int.not_model_strictDLO_strictOrder :
    ¬ @Theory.Model Language.strictOrder ℤ (strictOrderStructure ℤ)
      (strictDLO Language.strictOrder) := by
  let _ : Language.strictOrder.Structure ℤ := strictOrderStructure ℤ
  rw [model_strictDLO_iff]; rintro ⟨_, hD, _, _⟩; exact Int.not_denselyOrdered hD

end LinearOrderModels

end AxiomsAndTheories

end FirstOrder.Language
