module

public import PaperLib.ModelTheory.LinearOrder.QuantifierElimination
public import PaperLib.ModelTheory.LinearOrder.StrictOrder

/-!
# Weak-Order Bi-Translation, Non-Axiomatizability of Well-Orders, and Atomic DNF

This module develops the mutual syntactic `{<} ↔ {≤}` formula translations between
`FirstOrder.Language.strictOrder` and `FirstOrder.Language.order` (bridging
`TauCeti.ModelTheory.Order` to prove non-axiomatizability of infinite countable well-orders in
`{<}`), together with variable splitting, positive rewriting of negated atoms, the positive atomic
clause criterion, and simultaneous positive/negative atomic DNF compilation (`toAtomicDNFPair`,
`elimExFromClause`) over strict linear orders.

## Main declarations

- `FirstOrder.Language.Term.strictOrderToOrder`, `FirstOrder.Language.Term.orderToStrictOrder`,
  `FirstOrder.Language.BoundedFormula.strictOrderToOrder`,
  `FirstOrder.Language.BoundedFormula.orderToStrictOrder`: mutual quantifier-free syntactic
  translations between `Language.strictOrder` and `Language.order`.
- `FirstOrder.Language.Structure.hasQuantifierElimination_strictOrder_iff_order`,
  `FirstOrder.Language.Theory.hasQuantifierElimination_strictOrder_iff_order`,
  `FirstOrder.Language.model_dlo_order_iff_union_strictOrderToOrder`,
  `FirstOrder.Language.exists_countable_model_strictOrder_not_wellFoundedLT`,
  `FirstOrder.Language.not_exists_strictOrder_theory_model_iff_nonempty_orderIso`: `{<} ↔ {≤}`
  quantifier-elimination transfers and non-axiomatizability of infinite countable well-orders in
  `Language.strictOrder` via
  `FirstOrder.Language.exists_countable_elementarilyEquivalent_not_wellFoundedLT`.
- `FirstOrder.Language.Term.lastVar`, `FirstOrder.Language.Term.liftSucc`,
  `FirstOrder.Language.splitLastVar`: variable splitting and outer-term lifting.
- `FirstOrder.Language.not_bdEqual_iff_bdLt_sup_bdLt`, `FirstOrder.Language.not_bdLt_iff_bdLe`,
  `Theory.hasQuantifierElimination_iff_ex_listInf_isAtomic_of_strictLinearOrder`,
  `FirstOrder.Language.BoundedFormula.toAtomicDNFPair`,
  `FirstOrder.Language.BoundedFormula.realize_toAtomicDNFPair_of_isQF`,
  `FirstOrder.Language.BoundedFormula.IsQF.iff_toAtomicDNF`,
  `FirstOrder.Language.BoundedFormula.elimExFromClause`,
  `FirstOrder.Language.BoundedFormula.iff_elimExFromClause`: positive negated-atom rewritings,
  positive atomic clause criterion, simultaneous atomic DNF compilation (valid in all empty and
  nonempty models of `strictLinearOrderTheory L`), and single-clause existential lifting.

## References

* Grzegorz Jagiella, *On canonicity of almost linear minimal orders*, arXiv:2609.36313 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w w'

namespace FirstOrder.Language

open FirstOrder Structure BoundedFormula

section OrderBiTranslation

/-- Translates a term in `Language.strictOrder` to the corresponding variable term in
`Language.order`. -/
def Term.strictOrderToOrder {β : Type*} : Language.strictOrder.Term β → Language.order.Term β
  | .var v => .var v
  | .func f _ => isEmptyElim f

/-- Translates a term in `Language.order` to the corresponding variable term in
`Language.strictOrder`. -/
def Term.orderToStrictOrder {β : Type*} : Language.order.Term β → Language.strictOrder.Term β
  | .var v => .var v
  | .func f _ => isEmptyElim f

/-- `Term.strictOrderToOrder` maps `Term.var v` to `Term.var v`. -/
@[simp, grind =] theorem Term.strictOrderToOrder_var {β : Type*} (v : β) :
    (Term.var v : Language.strictOrder.Term β).strictOrderToOrder = Term.var v := rfl

/-- `Term.orderToStrictOrder` maps `Term.var v` to `Term.var v`. -/
@[simp, grind =] theorem Term.orderToStrictOrder_var {β : Type*} (v : β) :
    (Term.var v : Language.order.Term β).orderToStrictOrder = Term.var v := rfl

/-- Translating a `Language.strictOrder` term to `Language.order` and back is the identity. -/
@[simp, grind =] theorem Term.orderToStrictOrder_strictOrderToOrder {β : Type*}
    (t : Language.strictOrder.Term β) : t.strictOrderToOrder.orderToStrictOrder = t := by
  cases t with | var _ => rfl | func f _ => exact isEmptyElim f

/-- Translating a `Language.order` term to `Language.strictOrder` and back is the identity. -/
@[simp, grind =] theorem Term.strictOrderToOrder_orderToStrictOrder {β : Type*}
    (t : Language.order.Term β) : t.orderToStrictOrder.strictOrderToOrder = t := by
  cases t with | var _ => rfl | func f _ => exact isEmptyElim f

/-- Realizing a translated term `t.strictOrderToOrder` agrees with realizing `t`. -/
@[simp, grind =] theorem Term.realize_strictOrderToOrder {M : Type*}
    [Language.Structure Language.strictOrder M] [Language.Structure Language.order M] {β : Type*}
    (t : Language.strictOrder.Term β) (v : β → M) :
    t.strictOrderToOrder.realize v = t.realize v := by
  cases t with | var _ => rfl | func f _ => exact isEmptyElim f

/-- Realizing a translated term `t.orderToStrictOrder` agrees with realizing `t`. -/
@[simp, grind =] theorem Term.realize_orderToStrictOrder {M : Type*}
    [Language.Structure Language.order M] [Language.Structure Language.strictOrder M] {β : Type*}
    (t : Language.order.Term β) (v : β → M) :
    t.orderToStrictOrder.realize v = t.realize v := by
  cases t with | var _ => rfl | func f _ => exact isEmptyElim f

/-- Syntactically translates a bounded formula in `Language.strictOrder` to `Language.order` by
rewriting $t_1 < t_2$ as $(t_1 \le t_2) \wedge \neg(t_2 \le t_1)$. -/
def BoundedFormula.strictOrderToOrder {α : Type w} :
    ∀ {n : ℕ}, Language.strictOrder.BoundedFormula α n → Language.order.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁.strictOrderToOrder t₂.strictOrderToOrder
  | _, @BoundedFormula.rel _ _ _ 2 .lt ts =>
    (ts 0).strictOrderToOrder.lt (ts 1).strictOrderToOrder
  | _, .imp φ₁ φ₂ => .imp φ₁.strictOrderToOrder φ₂.strictOrderToOrder
  | _, .all φ => .all φ.strictOrderToOrder

/-- Syntactically translates a bounded formula in `Language.order` to `Language.strictOrder` by
rewriting $t_1 \le t_2$ as $(t_1 < t_2) \vee (t_1 = t_2)$. -/
def BoundedFormula.orderToStrictOrder {α : Type w} :
    ∀ {n : ℕ}, Language.order.BoundedFormula α n → Language.strictOrder.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁.orderToStrictOrder t₂.orderToStrictOrder
  | _, @BoundedFormula.rel _ _ _ 2 .le ts =>
    (ts 0).orderToStrictOrder.bdLe (ts 1).orderToStrictOrder
  | _, .imp φ₁ φ₂ => .imp φ₁.orderToStrictOrder φ₂.orderToStrictOrder
  | _, .all φ => .all φ.orderToStrictOrder

/-- `BoundedFormula.strictOrderToOrder` preserves `falsum`. -/
@[simp, grind =] theorem BoundedFormula.strictOrderToOrder_falsum {α : Type w} {n : ℕ} :
    (falsum : Language.strictOrder.BoundedFormula α n).strictOrderToOrder = falsum := rfl

/-- `BoundedFormula.strictOrderToOrder` translates atomic equality termwise. -/
@[simp, grind =] theorem BoundedFormula.strictOrderToOrder_equal {α : Type w} {n : ℕ}
    (t₁ t₂ : Language.strictOrder.Term (α ⊕ Fin n)) :
    (t₁.bdEqual t₂).strictOrderToOrder =
      t₁.strictOrderToOrder.bdEqual t₂.strictOrderToOrder := rfl

/-- `BoundedFormula.strictOrderToOrder` translates the strict inequality relation
`StrictOrderRel.lt` to `Term.lt`. -/
@[simp, grind =] theorem BoundedFormula.strictOrderToOrder_rel_lt {α : Type w} {n : ℕ}
    (ts : Fin 2 → Language.strictOrder.Term (α ⊕ Fin n)) :
    (BoundedFormula.rel StrictOrderRel.lt ts).strictOrderToOrder =
      (ts 0).strictOrderToOrder.lt (ts 1).strictOrderToOrder := rfl

/-- `BoundedFormula.strictOrderToOrder` distributes over implication. -/
@[simp, grind =] theorem BoundedFormula.strictOrderToOrder_imp {α : Type w} {n : ℕ}
    (φ₁ φ₂ : Language.strictOrder.BoundedFormula α n) :
    (φ₁.imp φ₂).strictOrderToOrder = φ₁.strictOrderToOrder.imp φ₂.strictOrderToOrder := rfl

/-- `BoundedFormula.strictOrderToOrder` commutes with universal quantification. -/
@[simp, grind =] theorem BoundedFormula.strictOrderToOrder_all {α : Type w} {n : ℕ}
    (φ : Language.strictOrder.BoundedFormula α (n + 1)) :
    φ.all.strictOrderToOrder = φ.strictOrderToOrder.all := rfl

/-- `BoundedFormula.orderToStrictOrder` preserves `falsum`. -/
@[simp, grind =] theorem BoundedFormula.orderToStrictOrder_falsum {α : Type w} {n : ℕ} :
    (falsum : Language.order.BoundedFormula α n).orderToStrictOrder = falsum := rfl

/-- `BoundedFormula.orderToStrictOrder` translates atomic equality termwise. -/
@[simp, grind =] theorem BoundedFormula.orderToStrictOrder_equal {α : Type w} {n : ℕ}
    (t₁ t₂ : Language.order.Term (α ⊕ Fin n)) :
    (t₁.bdEqual t₂).orderToStrictOrder =
      t₁.orderToStrictOrder.bdEqual t₂.orderToStrictOrder := rfl

/-- `BoundedFormula.orderToStrictOrder` translates the weak inequality relation `orderRel.le` to
`Term.bdLe`. -/
@[simp, grind =] theorem BoundedFormula.orderToStrictOrder_rel_le {α : Type w} {n : ℕ}
    (ts : Fin 2 → Language.order.Term (α ⊕ Fin n)) :
    (BoundedFormula.rel orderRel.le ts).orderToStrictOrder =
      (ts 0).orderToStrictOrder.bdLe (ts 1).orderToStrictOrder := rfl

/-- `BoundedFormula.orderToStrictOrder` distributes over implication. -/
@[simp, grind =] theorem BoundedFormula.orderToStrictOrder_imp {α : Type w} {n : ℕ}
    (φ₁ φ₂ : Language.order.BoundedFormula α n) :
    (φ₁.imp φ₂).orderToStrictOrder = φ₁.orderToStrictOrder.imp φ₂.orderToStrictOrder := rfl

/-- `BoundedFormula.orderToStrictOrder` commutes with universal quantification. -/
@[simp, grind =] theorem BoundedFormula.orderToStrictOrder_all {α : Type w} {n : ℕ}
    (φ : Language.order.BoundedFormula α (n + 1)) :
    φ.all.orderToStrictOrder = φ.orderToStrictOrder.all := rfl

/-- `BoundedFormula.strictOrderToOrder` preserves quantifier-free formulas. -/
theorem BoundedFormula.IsQF.strictOrderToOrder {α : Type w} {n : ℕ}
    {φ : Language.strictOrder.BoundedFormula α n} (hφ : φ.IsQF) :
    φ.strictOrderToOrder.IsQF := by
  induction hφ with
  | falsum => exact isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal _ _ => exact (IsAtomic.equal _ _).isQF
    | @rel k R ts =>
      rcases R with _ | _
      exact (Relations.isAtomic leSymb ![_, _]).isQF.inf
        (Relations.isAtomic leSymb ![_, _]).isQF.not
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

/-- `BoundedFormula.orderToStrictOrder` preserves quantifier-free formulas. -/
theorem BoundedFormula.IsQF.orderToStrictOrder {α : Type w} {n : ℕ}
    {φ : Language.order.BoundedFormula α n} (hφ : φ.IsQF) :
    φ.orderToStrictOrder.IsQF := by
  induction hφ with
  | falsum => exact isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal _ _ => exact (IsAtomic.equal _ _).isQF
    | @rel k R ts => rcases R with _ | _; exact Term.isQF_bdLe _ _
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private lemma strictOrder.realize_rel_lt {M : Type*} [LT M]
    [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M]
    {α : Type*} {n : ℕ} (ts : Fin 2 → Language.strictOrder.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (Relations.boundedFormula StrictOrderRel.lt ts).Realize v xs ↔
      (ts 0).realize (Sum.elim v xs) < (ts 1).realize (Sum.elim v xs) := by
  have h2 : ts = ![ts 0, ts 1] := by ext ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]
  conv_lhs => rw [h2]
  exact Term.realize_bdLt

/-- On any preorder with compatible `<` and `≤` structures, `BoundedFormula.strictOrderToOrder`
preserves and reflects formula realization. -/
@[simp, grind =] theorem BoundedFormula.realize_strictOrderToOrder {α : Type w} {M : Type w'}
    [Preorder M] [Language.Structure Language.strictOrder M]
    [StrictOrderedStructure Language.strictOrder M] [Language.Structure Language.order M]
    [OrderedStructure Language.order M] {n : ℕ} (φ : Language.strictOrder.BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) :
    φ.strictOrderToOrder.Realize v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.strictOrderToOrder, Realize, Term.realize_strictOrderToOrder]
  | rel R ts =>
    cases R
    rw [BoundedFormula.strictOrderToOrder_rel_lt, Term.realize_lt, Term.realize_strictOrderToOrder,
      Term.realize_strictOrderToOrder]
    exact (strictOrder.realize_rel_lt ts v xs).symm
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.strictOrderToOrder, realize_imp, ih₁, ih₂]
  | all _ ih =>
    simp only [BoundedFormula.strictOrderToOrder, realize_all]
    exact forall_congr' fun a ↦ ih (Fin.snoc xs a)

private lemma order.realize_rel_le {M : Type*} [LE M]
    [Language.Structure Language.order M] [OrderedStructure Language.order M]
    {α : Type*} {n : ℕ} (ts : Fin 2 → Language.order.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (Relations.boundedFormula orderRel.le ts).Realize v xs ↔
      (ts 0).realize (Sum.elim v xs) ≤ (ts 1).realize (Sum.elim v xs) := by
  have h2 : ts = ![ts 0, ts 1] := by ext ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]
  conv_lhs => rw [h2]
  exact Term.realize_le

/-- On any partial order with compatible `≤` and `<` structures,
`BoundedFormula.orderToStrictOrder` preserves and reflects formula realization. -/
@[simp, grind =] theorem BoundedFormula.realize_orderToStrictOrder {α : Type w} {M : Type w'}
    [PartialOrder M] [Language.Structure Language.order M] [OrderedStructure Language.order M]
    [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M]
    {n : ℕ} (φ : Language.order.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    φ.orderToStrictOrder.Realize v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.orderToStrictOrder, Realize, Term.realize_orderToStrictOrder]
  | rel R ts =>
    cases R
    rw [BoundedFormula.orderToStrictOrder_rel_le, Term.realize_bdLe,
      Term.realize_orderToStrictOrder, Term.realize_orderToStrictOrder]
    exact (order.realize_rel_le ts v xs).symm
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.orderToStrictOrder, realize_imp, ih₁, ih₂]
  | all _ ih =>
    simp only [BoundedFormula.orderToStrictOrder, realize_all]
    exact forall_congr' fun a ↦ ih (Fin.snoc xs a)

/-- Sentence-level realization equivalence for `BoundedFormula.strictOrderToOrder`. -/
@[simp, grind =] theorem Sentence.realize_strictOrderToOrder {M : Type w'} [Preorder M]
    [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M]
    [Language.Structure Language.order M] [OrderedStructure Language.order M]
    (φ : Language.strictOrder.Sentence) :
    M ⊨ BoundedFormula.strictOrderToOrder φ ↔ M ⊨ φ :=
  BoundedFormula.realize_strictOrderToOrder φ default default

/-- Sentence-level realization equivalence for `BoundedFormula.orderToStrictOrder`. -/
@[simp, grind =] theorem Sentence.realize_orderToStrictOrder {M : Type w'} [PartialOrder M]
    [Language.Structure Language.order M] [OrderedStructure Language.order M]
    [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M]
    (φ : Language.order.Sentence) :
    M ⊨ BoundedFormula.orderToStrictOrder φ ↔ M ⊨ φ :=
  BoundedFormula.realize_orderToStrictOrder φ default default

/-- On any partial order `P` equipped with compatible `<` and `≤` structures, `(P, <)` admits
structure-level quantifier elimination in `Language.strictOrder` if and only if `(P, ≤)` admits
structure-level quantifier elimination in `Language.order`. -/
theorem Structure.hasQuantifierElimination_strictOrder_iff_order (P : Type w) [PartialOrder P]
    [Language.Structure Language.strictOrder P] [StrictOrderedStructure Language.strictOrder P]
    [Language.Structure Language.order P] [OrderedStructure Language.order P] :
    Structure.HasQuantifierElimination Language.strictOrder P ↔
      Structure.HasQuantifierElimination Language.order P := by
  refine ⟨fun h α n ψ ↦ ?_, fun h α n φ ↦ ?_⟩
  · obtain ⟨φ₀, hQF, hIff⟩ := h α n ψ.orderToStrictOrder
    refine ⟨φ₀.strictOrderToOrder, hQF.strictOrderToOrder, fun v xs ↦ ?_⟩
    rw [BoundedFormula.realize_strictOrderToOrder, ← hIff,
      BoundedFormula.realize_orderToStrictOrder]
  · obtain ⟨ψ₀, hQF, hIff⟩ := h α n φ.strictOrderToOrder
    refine ⟨ψ₀.orderToStrictOrder, hQF.orderToStrictOrder, fun v xs ↦ ?_⟩
    rw [BoundedFormula.realize_orderToStrictOrder, ← hIff,
      BoundedFormula.realize_strictOrderToOrder]

/-- Any strict-linear-order theory `T ⊇ strictLinearOrderTheory Language.strictOrder` admits
quantifier elimination if and only if `Language.order.linearOrderTheory ∪ (strictOrderToOrder '' T)`
admits quantifier elimination in `Language.order`. -/
theorem Theory.hasQuantifierElimination_strictOrder_iff_order {T : Language.strictOrder.Theory}
    (hT : strictLinearOrderTheory Language.strictOrder ⊆ T) :
    T.HasQuantifierElimination ↔
      (Language.order.linearOrderTheory ∪
        BoundedFormula.strictOrderToOrder '' T).HasQuantifierElimination := by
  classical
  refine ⟨fun hQE α n ψ ↦ ?_, fun hQE α n φ ↦ ?_⟩
  · obtain ⟨φ₀, hQF, hIff⟩ := hQE α n ψ.orderToStrictOrder
    refine ⟨φ₀.strictOrderToOrder, hQF.strictOrderToOrder, fun N v xs ↦ ?_⟩
    have hN_union : (N : Type _) ⊨
        Language.order.linearOrderTheory ∪ BoundedFormula.strictOrderToOrder '' T := N.is_model
    have _ : (N : Type _) ⊨ Language.order.linearOrderTheory :=
      hN_union.mono Set.subset_union_left
    let _ : LinearOrder N := Language.order.linearOrderOfModels N
    let _ : Language.strictOrder.Structure N := strictOrderStructure N
    have _ := strictOrderedStructure_strictOrderStructure N
    have _ : (N : Type _) ⊨ T := by
      rw [Theory.model_iff]
      intro σ hσ
      have hmem : BoundedFormula.strictOrderToOrder σ ∈
          Language.order.linearOrderTheory ∪ BoundedFormula.strictOrderToOrder '' T :=
        Set.mem_union_right _ (Set.mem_image_of_mem _ hσ)
      exact (Sentence.realize_strictOrderToOrder (M := N) σ).mp
        (Theory.realize_sentence_of_mem _ hmem)
    have hM := Theory.ModelsBoundedFormula.realize_boundedFormula hIff (N : Type _) (v := v)
      (xs := xs)
    rw [BoundedFormula.realize_iff] at hM ⊢
    rw [BoundedFormula.realize_strictOrderToOrder, ← hM, BoundedFormula.realize_orderToStrictOrder]
  · obtain ⟨ψ₀, hQF, hIff⟩ := hQE α n φ.strictOrderToOrder
    refine ⟨ψ₀.orderToStrictOrder, hQF.orderToStrictOrder, fun N v xs ↦ ?_⟩
    have _ : (N : Type _) ⊨ strictLinearOrderTheory Language.strictOrder := N.is_model.mono hT
    let _ : LinearOrder N := linearOrderOfModelStrictLinearOrder Language.strictOrder N
    have _ := strictOrderedStructure_ltOfStructure Language.strictOrder N
    let _ : Language.order.Structure N := orderStructure N
    have _ : (N : Type _) ⊨
        Language.order.linearOrderTheory ∪ BoundedFormula.strictOrderToOrder '' T := by
      rw [Theory.model_union_iff]
      refine ⟨inferInstance, ?_⟩
      rw [Theory.model_iff]
      rintro _ ⟨σ, hσ, rfl⟩
      exact (Sentence.realize_strictOrderToOrder (M := N) σ).mpr
        (Theory.realize_sentence_of_mem T hσ)
    have hM := Theory.ModelsBoundedFormula.realize_boundedFormula hIff (N : Type _) (v := v)
      (xs := xs)
    rw [BoundedFormula.realize_iff] at hM ⊢
    rw [BoundedFormula.realize_orderToStrictOrder, ← hM, BoundedFormula.realize_strictOrderToOrder]

/-- A `Language.order`-structure `N` models `Language.order.dlo` if and only if it models
`Language.order.linearOrderTheory ∪ (strictOrderToOrder '' strictDLO Language.strictOrder)`. -/
theorem model_dlo_order_iff_union_strictOrderToOrder (N : Type w) [Language.order.Structure N] :
    N ⊨ Language.order.dlo ↔
      N ⊨ (Language.order.linearOrderTheory ∪
        BoundedFormula.strictOrderToOrder '' strictDLO Language.strictOrder) := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have _ : N ⊨ Language.order.dlo := h
    let _ : LinearOrder N := Language.order.linearOrderOfModels N
    let _ : Language.strictOrder.Structure N := strictOrderStructure N
    have _ := strictOrderedStructure_strictOrderStructure N
    have _ : DenselyOrdered N := Language.order.denselyOrdered_of_dlo N
    have _ : NoTopOrder N := Language.order.noTopOrder_of_dlo N
    have _ : NoBotOrder N := Language.order.noBotOrder_of_dlo N
    have _ : NoMaxOrder N := NoTopOrder.to_noMaxOrder N
    have _ : NoMinOrder N := NoBotOrder.to_noMinOrder N
    rw [Theory.model_union_iff]
    refine ⟨inferInstance, ?_⟩
    rw [Theory.model_iff]
    rintro _ ⟨σ, hσ, rfl⟩
    exact (Sentence.realize_strictOrderToOrder σ).mpr
      (Theory.realize_sentence_of_mem (strictDLO Language.strictOrder) hσ)
  · rw [Theory.model_union_iff] at h
    rcases h with ⟨hLO, hImg⟩
    have _ : N ⊨ Language.order.linearOrderTheory := hLO
    let _ : LinearOrder N := Language.order.linearOrderOfModels N
    let _ : Language.strictOrder.Structure N := strictOrderStructure N
    have _ := strictOrderedStructure_strictOrderStructure N
    have hStrict : N ⊨ strictDLO Language.strictOrder := by
      rw [Theory.model_iff]
      intro σ hσ
      exact (Sentence.realize_strictOrderToOrder σ).mp
        ((Theory.model_iff _).mp hImg _ (Set.mem_image_of_mem _ hσ))
    obtain ⟨_, hDense, hNoMax, hNoMin⟩ :=
      (model_strictDLO_iff (L := Language.strictOrder) (M := N)).mp hStrict
    have _ : DenselyOrdered N := hDense
    have _ : NoMaxOrder N := hNoMax
    have _ : NoMinOrder N := hNoMin
    infer_instance

/-- **Well-foundedness is not first-order in `{<}`.** Every `Language.strictOrder` theory holding
in an infinite linear order `M` has a countable non-well-founded linear-order model in the same
universe, deduced from
`FirstOrder.Language.exists_countable_elementarilyEquivalent_not_wellFoundedLT`. -/
theorem exists_countable_model_strictOrder_not_wellFoundedLT
    (T : Language.strictOrder.Theory) (M : Type w) [Language.strictOrder.Structure M]
    [LinearOrder M] [Language.strictOrder.StrictOrderedStructure M] [Infinite M] [M ⊨ T] :
    ∃ (N : Type w) (_ : Language.strictOrder.Structure N) (_ : LinearOrder N)
      (_ : Language.strictOrder.StrictOrderedStructure N),
      Countable N ∧ N ⊨ T ∧ ¬ WellFoundedLT N := by
  let _ : Language.order.Structure M := orderStructure M
  obtain ⟨N, _, _, _, hCount, hMN, hNotWF⟩ :=
    exists_countable_elementarilyEquivalent_not_wellFoundedLT.{0, 0, w, w} Language.order M
  let _ : Language.strictOrder.Structure N := strictOrderStructure N
  refine ⟨N, inferInstance, inferInstance, inferInstance, hCount, ?_, hNotWF⟩
  rw [Theory.model_iff]; intro φ hφ
  exact (Sentence.realize_strictOrderToOrder φ).mp
    ((hMN.realize_sentence φ.strictOrderToOrder).mp
      ((Sentence.realize_strictOrderToOrder φ).mpr (Theory.realize_sentence_of_mem T hφ)))

/-- **Infinite countable well-orders are not first-order axiomatizable in `{<}`.** For any infinite
countable well-order `M`, no `Language.strictOrder` theory characterizes order isomorphism to `M`
among countable linear orders in the universe of `M`. -/
theorem not_exists_strictOrder_theory_model_iff_nonempty_orderIso (M : Type w) [LinearOrder M]
    [WellFoundedLT M] [Infinite M] [Countable M] :
    ¬ ∃ T : Language.strictOrder.Theory, ∀ (N : Type w) [Language.strictOrder.Structure N]
      [LinearOrder N] [Language.strictOrder.StrictOrderedStructure N] [Countable N],
      N ⊨ T ↔ Nonempty (M ≃o N) := by
  rintro ⟨T, hT⟩
  let _ : Language.strictOrder.Structure M := strictOrderStructure M
  have _ : M ⊨ T := (hT M).mpr ⟨OrderIso.refl M⟩
  obtain ⟨N, _, _, _, _, hNT, hwf⟩ := exists_countable_model_strictOrder_not_wellFoundedLT T M
  obtain ⟨e⟩ := (hT N).mp hNT
  exact hwf e.symm.toOrderEmbedding.wellFoundedLT

end OrderBiTranslation

section AtomicDNF

variable {L : Language.{u, v}} {T : L.Theory} {α : Type w} {M : Type w'} {n : ℕ}

/-- The innermost bound variable in `L.Term (α ⊕ Fin (n + 1))`, quantified by `BoundedFormula.ex`.
-/
abbrev Term.lastVar : L.Term (α ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))

/-- Lifts a term `t : L.Term (α ⊕ Fin n)` to `L.Term (α ⊕ Fin (n + 1))` along `Fin.castSucc`. -/
def Term.liftSucc (t : L.Term (α ⊕ Fin n)) : L.Term (α ⊕ Fin (n + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

/-- Definitional expansion of `Term.liftSucc`. -/
lemma Term.liftSucc_def (t : L.Term (α ⊕ Fin n)) :
    t.liftSucc = t.relabel (Sum.map id Fin.castSucc) := rfl

/-- `Term.liftSucc` maps `Term.var w` to `Term.var (Sum.map id Fin.castSucc w)`. -/
@[simp, grind =] lemma Term.liftSucc_var (w : α ⊕ Fin n) :
    (Term.var w : L.Term (α ⊕ Fin n)).liftSucc = Term.var (Sum.map id Fin.castSucc w) := rfl

/-- Evaluating `Sum.map id Fin.castSucc w` under `Sum.elim v (Fin.snoc xs a)` ignores `a`. -/
@[simp, grind =] lemma sum_elim_snoc_map_castSucc (v : α → M) (xs : Fin n → M) (a : M)
    (w : α ⊕ Fin n) :
    Sum.elim v (Fin.snoc xs a) (Sum.map id Fin.castSucc w) = Sum.elim v xs w := by
  rcases w with b | i <;> [rfl; simp [Fin.snoc_castSucc] ]

/-- Realizing `t.liftSucc` at `Fin.snoc xs a` agrees with realizing `t` at `xs`. -/
@[simp, grind =] lemma Term.realize_liftSucc [L.Structure M] (t : L.Term (α ⊕ Fin n)) (v : α → M)
    (xs : Fin n → M) (a : M) :
    t.liftSucc.realize (Sum.elim v (Fin.snoc xs a)) = t.realize (Sum.elim v xs) := by
  rw [Term.liftSucc, Term.realize_relabel]
  congr 1; ext w; exact sum_elim_snoc_map_castSucc v xs a w

/-- Splits a variable in `α ⊕ Fin (n + 1)` into `none` at `Fin.last n` and `some w` otherwise. -/
def splitLastVar : α ⊕ Fin (n + 1) → Option (α ⊕ Fin n)
  | Sum.inl a => some (Sum.inl a)
  | Sum.inr i => if h : (i : ℕ) < n then some (Sum.inr ⟨i, h⟩) else none

/-- `splitLastVar` maps a free variable `Sum.inl a` to `some (Sum.inl a)`. -/
@[simp, grind =] lemma splitLastVar_inl (a : α) :
    splitLastVar (Sum.inl a : α ⊕ Fin (n + 1)) = some (Sum.inl a) := rfl

/-- `splitLastVar` maps the innermost bound variable `Sum.inr (Fin.last n)` to `none`. -/
@[simp, grind =] lemma splitLastVar_inr_last :
    splitLastVar (Sum.inr (Fin.last n) : α ⊕ Fin (n + 1)) = none := by simp [splitLastVar]

/-- Splitting a variable mapped along `Fin.castSucc` recovers the original variable. -/
@[simp, grind =] lemma splitLastVar_map_castSucc (w : α ⊕ Fin n) :
    splitLastVar (Sum.map id Fin.castSucc w) = some w := by
  rcases w with a | ⟨i, hi⟩ <;> [rfl; simp [splitLastVar, hi] ]

/-- Variable splitting returns `none` if and only if the variable is `Sum.inr (Fin.last n)`. -/
lemma splitLastVar_eq_none_iff {v : α ⊕ Fin (n + 1)} :
    splitLastVar v = none ↔ v = Sum.inr (Fin.last n) := by
  rcases v with a | ⟨i, hi⟩
  · simp [splitLastVar]
  · simp only [splitLastVar, dite_eq_right_iff, reduceCtorEq, imp_false, not_lt, Sum.inr.injEq,
      Fin.ext_iff, Fin.val_last]
    omega

/-- Variable splitting returns `some w` if and only if `Sum.map id Fin.castSucc w = v`. -/
lemma splitLastVar_eq_some_iff {v : α ⊕ Fin (n + 1)} {w : α ⊕ Fin n} :
    splitLastVar v = some w ↔ Sum.map id Fin.castSucc w = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ splitLastVar_map_castSucc w⟩
  rcases v with a | ⟨i, hi⟩
  · simp only [splitLastVar, Option.some.injEq] at h; subst h; rfl
  · simp only [splitLastVar] at h; split_ifs at h with hlt
    simp only [Option.some.injEq] at h; subst h; rfl

section StrictLinearOrderRewriting

variable [IsStrictOrdered L]

private lemma realize_not_bdEqual_of_model_strictLinearOrder {N : Type w'} [L.Structure N]
    [hMod : N ⊨ strictLinearOrderTheory L] (t₁ t₂ : L.Term (α ⊕ Fin n))
    (v : α → N) (xs : Fin n → N) :
    (∼(t₁.bdEqual t₂)).Realize v xs ↔ (t₁.bdLt t₂ ⊔ t₂.bdLt t₁).Realize v xs := by
  let _ : LT N := ltOfStructure L N
  have _ := strictOrderedStructure_ltOfStructure L N
  have hN : IsStrictTotalOrder N (· < ·) := model_strictLinearOrderTheory_iff.mp hMod
  simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    BoundedFormula.realize_sup, Term.realize_bdLt]
  generalize t₁.realize (Sum.elim v xs) = a
  generalize t₂.realize (Sum.elim v xs) = b
  refine ⟨fun hne ↦ ?_, ?_⟩
  · by_cases hlt : a < b
    · exact Or.inl hlt
    · by_cases hgt : b < a
      · exact Or.inr hgt
      · exact False.elim (hne (hN.trichotomous a b hlt hgt))
  · rintro (hlt | hgt) rfl <;> [exact hN.irrefl a hlt; exact hN.irrefl a hgt]

private lemma realize_not_bdLt_of_model_strictLinearOrder {N : Type w'} [L.Structure N]
    [hMod : N ⊨ strictLinearOrderTheory L] (t₁ t₂ : L.Term (α ⊕ Fin n))
    (v : α → N) (xs : Fin n → N) :
    (∼(t₁.bdLt t₂)).Realize v xs ↔ (t₂.bdLe t₁).Realize v xs := by
  let _ : LT N := ltOfStructure L N
  have _ := strictOrderedStructure_ltOfStructure L N
  have hN : IsStrictTotalOrder N (· < ·) := model_strictLinearOrderTheory_iff.mp hMod
  simp only [Term.bdLe_def, BoundedFormula.realize_not, BoundedFormula.realize_sup,
    Term.realize_bdLt, BoundedFormula.realize_bdEqual]
  generalize t₁.realize (Sum.elim v xs) = a
  generalize t₂.realize (Sum.elim v xs) = b
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · by_cases hgt : b < a
    · exact Or.inl hgt
    · exact Or.inr (hN.trichotomous b a hgt hnot)
  · rintro (hgt | rfl) hlt <;> [exact hN.irrefl a (hN.trans a b a hlt hgt); exact hN.irrefl b hlt]

/-- Over `strictLinearOrderTheory L`, $\neg(t_1 = t_2)$ is equivalent to
$(t_1 < t_2) \vee (t_2 < t_1)$. -/
theorem not_bdEqual_iff_bdLt_sup_bdLt (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    ∼(t₁.bdEqual t₂) ⇔[strictLinearOrderTheory L] (t₁.bdLt t₂ ⊔ t₂.bdLt t₁) :=
  fun _ v xs ↦
    BoundedFormula.realize_iff.mpr (realize_not_bdEqual_of_model_strictLinearOrder _ _ v xs)

/-- Over `strictLinearOrderTheory L`, $\neg(t_1 < t_2)$ is equivalent to $t_2 \le t_1$. -/
theorem not_bdLt_iff_bdLe (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    ∼(t₁.bdLt t₂) ⇔[strictLinearOrderTheory L] t₂.bdLe t₁ :=
  fun _ v xs ↦ BoundedFormula.realize_iff.mpr (realize_not_bdLt_of_model_strictLinearOrder _ _ v xs)

/-- In a strict-ordered language `L` whose only relation symbol is `ltSymb`, every negated atomic
formula is equivalent over `T ⊇ strictLinearOrderTheory L` to a disjunction of atomic clauses. -/
theorem BoundedFormula.IsAtomic.exists_atomic_dnf_of_strictLinearOrder
    (hRel : ∀ ⦃k : ℕ⦄ (R : L.Relations k), k = 2 ∧ HEq R (ltSymb : L.Relations 2))
    (hT : strictLinearOrderTheory L ⊆ T) {φ : L.BoundedFormula α n} (hφ : φ.IsAtomic) :
    ∃ clauses : List (List (L.BoundedFormula α n)),
      (∀ c ∈ clauses, ∀ δ ∈ c, δ.IsAtomic) ∧
        (∼φ ⇔[T] BoundedFormula.listSup (clauses.map BoundedFormula.listInf)) := by
  cases hφ with
  | equal t₁ t₂ =>
    refine ⟨[ [t₁.bdLt t₂], [t₂.bdLt t₁] ], by simp [Term.isAtomic_bdLt], ?_⟩
    exact ((not_bdEqual_iff_bdLt_sup_bdLt t₁ t₂).mono hT).trans fun _ _ _ ↦ by
      simp [listSup_cons, listSup_nil, listInf_cons, listInf_nil]
  | @rel l R ts =>
    obtain ⟨rfl, hR⟩ := hRel R; cases hR
    have hts : ts = ![ts 0, ts 1] := by ext ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]
    have hrel : Relations.boundedFormula (ltSymb : L.Relations 2) ts = (ts 0).bdLt (ts 1) := by
      conv_lhs => rw [hts]
      rfl
    rw [hrel]
    refine ⟨[ [(ts 1).bdLt (ts 0)], [(ts 1).bdEqual (ts 0)] ],
      by simp [Term.isAtomic_bdLt, IsAtomic.equal], ?_⟩
    exact ((not_bdLt_iff_bdLe (ts 0) (ts 1)).mono hT).trans fun _ _ _ ↦ by
      simp [Term.bdLe_def, listSup_cons, listSup_nil, listInf_cons, listInf_nil]

/-- Positive atomic clause criterion over strict linear orders: when `ltSymb` is the unique
relation symbol of `L` and `strictLinearOrderTheory L ⊆ T`, `T` admits quantifier elimination if
and only if every existential quantification `(listInf c).ex` of a finite conjunction of atomic
formulas is `T`-equivalent to a quantifier-free bounded formula. -/
theorem Theory.hasQuantifierElimination_iff_ex_listInf_isAtomic_of_strictLinearOrder
    (hRel : ∀ ⦃k : ℕ⦄ (R : L.Relations k), k = 2 ∧ HEq R (ltSymb : L.Relations 2))
    (hT : strictLinearOrderTheory L ⊆ T) :
    T.HasQuantifierElimination ↔
      ∀ (α : Type) (n : ℕ) (c : List (L.BoundedFormula α (n + 1))),
        (∀ δ ∈ c, δ.IsAtomic) →
          ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ ((listInf c).ex ⇔[T] ψ) :=
  Theory.hasQuantifierElimination_iff_ex_listInf_isAtomic_of_neg_atomic
    fun _ _ _ hφ ↦ hφ.exists_atomic_dnf_of_strictLinearOrder hRel hT

end StrictLinearOrderRewriting

namespace BoundedFormula

variable [IsStrictOrdered L]

/-- Simultaneously computes positive and negative DNF clause lists of atomic formulas (`bdEqual`
and `bdLt`) for a quantifier-free bounded formula in a strict-ordered language `L`. -/
def toAtomicDNFPair {n : ℕ} : L.BoundedFormula α n →
    List (List (L.BoundedFormula α n)) × List (List (L.BoundedFormula α n))
  | .falsum => ([], [ [] ])
  | .equal t₁ t₂ => ([ [t₁.bdEqual t₂] ], [ [t₁.bdLt t₂], [t₂.bdLt t₁] ])
  | @BoundedFormula.rel _ _ _ k _ ts =>
    if h : k = 2 then
      let t₁ := ts (Fin.cast h.symm 0); let t₂ := ts (Fin.cast h.symm 1)
      ([ [t₁.bdLt t₂] ], [ [t₂.bdLt t₁], [t₂.bdEqual t₁] ])
    else ([], [])
  | .imp φ₁ φ₂ =>
    let p₁ := toAtomicDNFPair φ₁; let p₂ := toAtomicDNFPair φ₂
    (p₁.2 ++ p₂.1, p₁.1.flatMap fun c₁ ↦ p₂.2.map fun c₂ ↦ c₁ ++ c₂)
  | .all _ => ([], [])

/-- `toAtomicDNFPair` on `falsum` yields empty positive DNF and tautological negative DNF. -/
@[simp, grind =] lemma toAtomicDNFPair_falsum :
    toAtomicDNFPair (falsum : L.BoundedFormula α n) = ([], [ [] ]) := rfl

/-- `toAtomicDNFPair` on `t₁ = t₂` emits `[ [t₁ = t₂] ]` positively and
`[ [t₁ < t₂], [t₂ < t₁] ]` negatively. -/
@[simp, grind =] lemma toAtomicDNFPair_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    toAtomicDNFPair (t₁.bdEqual t₂) = ([ [t₁.bdEqual t₂] ], [ [t₁.bdLt t₂], [t₂.bdLt t₁] ]) := rfl

/-- `toAtomicDNFPair` on `t₁ < t₂` emits `[ [t₁ < t₂] ]` positively and
`[ [t₂ < t₁], [t₂ = t₁] ]` negatively. -/
@[simp, grind =] lemma toAtomicDNFPair_bdLt (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    toAtomicDNFPair (t₁.bdLt t₂) = ([ [t₁.bdLt t₂] ], [ [t₂.bdLt t₁], [t₂.bdEqual t₁] ]) := rfl

/-- `toAtomicDNFPair` on an implication combines the dual DNFs of its premise and conclusion. -/
@[simp, grind =] lemma toAtomicDNFPair_imp (φ₁ φ₂ : L.BoundedFormula α n) :
    toAtomicDNFPair (φ₁.imp φ₂) =
      ((toAtomicDNFPair φ₁).2 ++ (toAtomicDNFPair φ₂).1,
        (toAtomicDNFPair φ₁).1.flatMap fun c₁ ↦
          (toAtomicDNFPair φ₂).2.map fun c₂ ↦ c₁ ++ c₂) := rfl

/-- `toAtomicDNFPair` returns `([], [])` on quantified formulas `φ.all`. -/
@[simp, grind =] lemma toAtomicDNFPair_all (φ : L.BoundedFormula α (n + 1)) :
    toAtomicDNFPair φ.all = ([], []) := rfl

/-- Every formula occurring in any clause produced by `toAtomicDNFPair` is atomic. -/
lemma isAtomic_toAtomicDNFPair (φ : L.BoundedFormula α n) :
    (∀ c ∈ (toAtomicDNFPair φ).1, ∀ δ ∈ c, δ.IsAtomic) ∧
      (∀ c ∈ (toAtomicDNFPair φ).2, ∀ δ ∈ c, δ.IsAtomic) := by
  induction φ with
  | falsum => simp [toAtomicDNFPair]
  | equal t₁ t₂ => simp [toAtomicDNFPair, IsAtomic.equal, Term.isAtomic_bdLt]
  | @rel k _ ts =>
    simp only [toAtomicDNFPair]; split_ifs with h
    · simp [Term.isAtomic_bdLt, IsAtomic.equal]
    · simp
  | imp φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨fun c hc δ hδ ↦ ?_, fun c hc δ hδ ↦ ?_⟩
    · simp only [toAtomicDNFPair, List.mem_append] at hc
      exact hc.elim (fun h ↦ ih₁.2 c h δ hδ) (fun h ↦ ih₂.1 c h δ hδ)
    · simp only [toAtomicDNFPair, List.mem_flatMap, List.mem_map] at hc
      rcases hc with ⟨c₁, hc₁, c₂, hc₂, rfl⟩
      exact (List.mem_append.mp hδ).elim (ih₁.1 c₁ hc₁ δ) (ih₂.2 c₂ hc₂ δ)
  | all _ _ => simp [toAtomicDNFPair]

private lemma realize_toAtomicDNFPair_rel {N : Type w'} [L.Structure N]
    [N ⊨ strictLinearOrderTheory L]
    (hRel : ∀ ⦃k : ℕ⦄ (R : L.Relations k), k = 2 ∧ HEq R (ltSymb : L.Relations 2))
    {k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin n)) (v : α → N) (xs : Fin n → N) :
    ((listSup ((toAtomicDNFPair (R.boundedFormula ts)).1.map listInf)).Realize v xs ↔
        (R.boundedFormula ts).Realize v xs) ∧
      ((listSup ((toAtomicDNFPair (R.boundedFormula ts)).2.map listInf)).Realize v xs ↔
        (∼(R.boundedFormula ts)).Realize v xs) := by
  obtain ⟨rfl, hR⟩ := hRel R; cases hR
  have hts : ts = ![ts 0, ts 1] := by ext ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]
  have hrel : Relations.boundedFormula (ltSymb : L.Relations 2) ts = (ts 0).bdLt (ts 1) := by
    conv_lhs => rw [hts]
    rfl
  have hneg := realize_not_bdLt_of_model_strictLinearOrder (ts 0) (ts 1) v xs
  rw [Term.bdLe_def, realize_sup] at hneg
  simp only [Relations.boundedFormula, toAtomicDNFPair, ↓reduceDIte, Fin.cast_refl, List.map,
    listSup_cons, listInf_cons, listInf_nil, listSup_nil, realize_sup, realize_inf,
    realize_top, and_true, realize_bot, or_false]
  rw [← Relations.boundedFormula, hrel]
  exact ⟨Iff.rfl, hneg.symm⟩

/-- In every model `N ⊨ strictLinearOrderTheory L` (empty or nonempty, in any universe) where
`ltSymb` is the only relation symbol of `L`, `(toAtomicDNFPair φ).1` realizes `φ` and
`(toAtomicDNFPair φ).2` realizes `∼φ` for every quantifier-free formula `φ`. -/
theorem realize_toAtomicDNFPair_of_isQF (N : Type w') [L.Structure N]
    [N ⊨ strictLinearOrderTheory L]
    (hRel : ∀ ⦃k : ℕ⦄ (R : L.Relations k), k = 2 ∧ HEq R (ltSymb : L.Relations 2))
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (v : α → N) (xs : Fin n → N) :
    ((listSup ((toAtomicDNFPair φ).1.map listInf)).Realize v xs ↔ φ.Realize v xs) ∧
      ((listSup ((toAtomicDNFPair φ).2.map listInf)).Realize v xs ↔ (∼φ).Realize v xs) := by
  induction hφ with
  | falsum =>
    have hbot : ¬ (falsum : L.BoundedFormula α n).Realize v xs := False.elim
    simp [toAtomicDNFPair, listSup_cons, listSup_nil, listInf_nil, hbot]
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ =>
      have hneg := realize_not_bdEqual_of_model_strictLinearOrder t₁ t₂ v xs
      rw [realize_sup] at hneg
      simp [toAtomicDNFPair, Term.bdEqual, listSup_cons, listSup_nil, listInf_cons, listInf_nil,
        hneg.symm]
    | @rel k R ts => exact realize_toAtomicDNFPair_rel hRel R ts v xs
  | imp _ _ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · rw [toAtomicDNFPair_imp, List.map_append, realize_listSup_append, ih₁.2, ih₂.1, realize_not,
        realize_imp]
      tauto
    · rw [toAtomicDNFPair_imp, realize_listSup_map_listInf, realize_not, realize_imp, not_imp,
        ← realize_not, ← ih₁.1, ← ih₂.2, realize_listSup_map_listInf, realize_listSup_map_listInf]
      simp only [List.mem_flatMap, List.mem_map]
      refine ⟨fun ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, h⟩ ↦
        ⟨⟨c₁, hc₁, fun δ hδ ↦ h δ (List.mem_append_left c₂ hδ)⟩,
          ⟨c₂, hc₂, fun δ hδ ↦ h δ (List.mem_append_right c₁ hδ)⟩⟩,
        fun ⟨⟨c₁, hc₁, h₁'⟩, ⟨c₂, hc₂, h₂'⟩⟩ ↦
          ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩,
            fun δ hδ ↦ (List.mem_append.mp hδ).elim (h₁' δ) (h₂' δ)⟩⟩

/-- Over `T ⊇ strictLinearOrderTheory L` where `ltSymb` is the only relation symbol, every
quantifier-free formula `φ` is $T$-equivalent to `listSup ((toAtomicDNFPair φ).1.map listInf)`. -/
theorem IsQF.iff_toAtomicDNF
    (hRel : ∀ ⦃k : ℕ⦄ (R : L.Relations k), k = 2 ∧ HEq R (ltSymb : L.Relations 2))
    (hT : strictLinearOrderTheory L ⊆ T) {φ : L.BoundedFormula α n} (hφ : φ.IsQF) :
    φ ⇔[T] BoundedFormula.listSup ((toAtomicDNFPair φ).1.map BoundedFormula.listInf) :=
  Theory.Iff.mono (fun N v xs ↦ by
    rw [realize_iff, (realize_toAtomicDNFPair_of_isQF (N : Type _) hRel hφ v xs).1]) hT

/-- Lifts a single-clause existential eliminator `elimClause` on lists of atomic formulas to
arbitrary quantifier-free formulas via `toAtomicDNFPair`. -/
def elimExFromClause
    (elimClause : List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    (ψ : L.BoundedFormula α (n + 1)) : L.BoundedFormula α n :=
  listSup ((toAtomicDNFPair ψ).1.map elimClause)

/-- Definitional expansion of `elimExFromClause`. -/
lemma elimExFromClause_def
    (elimClause : List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    (ψ : L.BoundedFormula α (n + 1)) :
    elimExFromClause elimClause ψ = listSup ((toAtomicDNFPair ψ).1.map elimClause) := rfl

/-- Lifting a quantifier-free single-clause eliminator produces a quantifier-free formula. -/
lemma isQF_elimExFromClause
    (elimClause : List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    (hQF : ∀ c, (elimClause c).IsQF) (ψ : L.BoundedFormula α (n + 1)) :
    (elimExFromClause elimClause ψ).IsQF := by
  refine IsQF.listSup fun χ hχ ↦ ?_
  rcases List.mem_map.mp hχ with ⟨c, _, rfl⟩; exact hQF c

/-- If `elimClause` eliminates `(listInf c).ex` up to `⇔[T]` for every atomic clause `c`, then
`elimExFromClause elimClause ψ` is $T$-equivalent to `ψ.ex` for every quantifier-free `ψ`. -/
theorem iff_elimExFromClause
    (hRel : ∀ ⦃k : ℕ⦄ (R : L.Relations k), k = 2 ∧ HEq R (ltSymb : L.Relations 2))
    (hT : strictLinearOrderTheory L ⊆ T)
    (elimClause : List (L.BoundedFormula α (n + 1)) → L.BoundedFormula α n)
    (hIff : ∀ c, (∀ δ ∈ c, δ.IsAtomic) → ((listInf c).ex ⇔[T] elimClause c))
    {ψ : L.BoundedFormula α (n + 1)} (hψ : ψ.IsQF) :
    ψ.ex ⇔[T] elimExFromClause elimClause ψ := by
  refine ((hψ.iff_toAtomicDNF hRel hT).ex.trans (BoundedFormula.ex_listSup _)).trans ?_
  rw [List.map_map, elimExFromClause]
  refine BoundedFormula.listSup_congr ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun c hc ↦ hIff c ((isAtomic_toAtomicDNFPair ψ).1 c hc)

end BoundedFormula

end AtomicDNF

end FirstOrder.Language
