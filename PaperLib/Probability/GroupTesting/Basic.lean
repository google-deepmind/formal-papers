module

public import PaperLib.Computability.QueryComplexity.DecisionTree
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic

import PaperLib.Computability.QueryComplexity.RelationalYao

/-!
# Binomial Group Testing Model, Expected Cost, and Measure-Theoretic BTA Bridge

This module develops the foundational model of adaptive binomial group testing on finite
populations $U$ using `QueryComplexity.DTree`:
1. Perfect pooled oracle `ProbabilityTheory.groupOracle` (BTA3--BTA4), pool containment
   `ProbabilityTheory.QueriesSubset`, exact defect recovery `ProbabilityTheory.ResolvesOn`, and
   item relabeling `QueryComplexity.DTree.mapItems`.
2. Configuration weights `ProbabilityTheory.binomCostWeight`, expected query cost
   `ProbabilityTheory.binomExpectedCost`, test-count law `ProbabilityTheory.binomCostProb`,
   first-query conditioning decompositions, and the BTA1--BTA2 measure bridge
   `ProbabilityTheory.measureReal_cost_eq_binomCostProb` and
   `ProbabilityTheory.integral_cost_eq_binomExpectedCost`.

## Main declarations

- `QueryComplexity.DTree.mapItems`
- `ProbabilityTheory.groupOracle`, `ProbabilityTheory.QueriesSubset`, `ProbabilityTheory.ResolvesOn`
- `ProbabilityTheory.binomCostWeight`, `ProbabilityTheory.binomExpectedCost`,
  `ProbabilityTheory.binomCostProb`, `ProbabilityTheory.measureReal_cost_eq_binomCostProb`,
  `ProbabilityTheory.integral_cost_eq_binomExpectedCost`

## References

* Viktor Skorniakov, Ugnė Čižikovienė, *On the Optimal Pairwise Group Testing Algorithm*,
  arXiv:2207.10331 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

/-! ### Query Decision Tree Item Relabeling -/

namespace QueryComplexity

/-- Relabels every queried pool and leaf output of a group testing tree along `e : α ≃ β`. -/
def DTree.mapItems {α β : Type*} (e : α ≃ β) :
    DTree (Finset α) Bool (Finset α) → DTree (Finset β) Bool (Finset β)
  | .leaf S => .leaf (S.map e.toEmbedding)
  | .node Q k => .node (Q.map e.toEmbedding) fun b ↦ (k b).mapItems e

lemma DTree.mapItems_def {α β : Type*} (e : α ≃ β) (tree : DTree (Finset α) Bool (Finset α)) :
    tree.mapItems e = match tree with
      | .leaf S => .leaf (S.map e.toEmbedding)
      | .node Q k => .node (Q.map e.toEmbedding) fun b ↦ (k b).mapItems e := by
  cases tree <;> rfl

@[simp, grind =] lemma DTree.mapItems_leaf {α β : Type*} (e : α ≃ β) (S : Finset α) :
    (DTree.leaf S : DTree (Finset α) Bool (Finset α)).mapItems e = .leaf (S.map e.toEmbedding) :=
  rfl

@[simp, grind =] lemma DTree.mapItems_node {α β : Type*} (e : α ≃ β) (Q : Finset α)
    (k : Bool → DTree (Finset α) Bool (Finset α)) :
    (DTree.node Q k).mapItems e = .node (Q.map e.toEmbedding) fun b ↦ (k b).mapItems e := rfl

@[simp, grind =] lemma DTree.mapItems_refl {α : Type*} (tree : DTree (Finset α) Bool (Finset α)) :
    tree.mapItems (Equiv.refl α) = tree := by
  induction tree with
  | leaf _ => simp
  | node _ _ ih =>
      simp only [DTree.mapItems_node, Equiv.refl_toEmbedding, Finset.map_refl]
      congr; exact funext ih

lemma DTree.mapItems_trans {α β γ : Type*} (e₁ : α ≃ β) (e₂ : β ≃ γ)
    (tree : DTree (Finset α) Bool (Finset α)) :
    (tree.mapItems e₁).mapItems e₂ = tree.mapItems (e₁.trans e₂) := by
  induction tree with
  | leaf _ => simp [Finset.map_map]
  | node _ _ ih => simp only [DTree.mapItems_node, Finset.map_map]; congr 1; exact funext ih

@[simp, grind =] lemma DTree.mapItems_symm_mapItems {α β : Type*} (e : α ≃ β)
    (tree : DTree (Finset α) Bool (Finset α)) : (tree.mapItems e).mapItems e.symm = tree := by
  rw [DTree.mapItems_trans, Equiv.self_trans_symm, DTree.mapItems_refl]

lemma DTree.eval_mapItems {α β : Type*} (e : α ≃ β) (tree : DTree (Finset α) Bool (Finset α))
    (y : Finset β → Bool) :
    (tree.mapItems e).eval y = (tree.eval (y ∘ Finset.map e.toEmbedding)).map e.toEmbedding := by
  induction tree with | leaf _ => simp | node Q _ ih => simp [ih (y (Q.map e.toEmbedding))]

lemma DTree.cost_mapItems {α β : Type*} (e : α ≃ β) (tree : DTree (Finset α) Bool (Finset α))
    (y : Finset β → Bool) :
    (tree.mapItems e).cost y = tree.cost (y ∘ Finset.map e.toEmbedding) := by
  induction tree with | leaf _ => simp | node Q _ ih => simp [ih (y (Q.map e.toEmbedding))]

lemma DTree.depth_mapItems {α β : Type*} (e : α ≃ β) (tree : DTree (Finset α) Bool (Finset α)) :
    (tree.mapItems e).depth = tree.depth := by
  induction tree with
  | leaf _ => simp
  | node _ _ ih =>
      simp only [DTree.mapItems_node, DTree.depth_node]; congr 1
      exact Finset.sup_congr rfl fun a _ ↦ ih a

end QueryComplexity

namespace ProbabilityTheory

/-! ### Group Testing Oracle, Query Containment, and Resolving Decision Trees -/

section OracleAndResolving

/-- Perfect group testing oracle on `w : α → Bool`. -/
def groupOracle {α : Type*} (w : α → Bool) (T : Finset α) : Bool := decide (∃ x ∈ T, w x = true)

lemma groupOracle_def {α : Type*} (w : α → Bool) (T : Finset α) :
    groupOracle w T = decide (∃ x ∈ T, w x = true) := rfl

@[simp, grind =] lemma groupOracle_eq_true_iff {α : Type*} (w : α → Bool) (T : Finset α) :
    groupOracle w T = true ↔ ∃ x ∈ T, w x = true := by rw [groupOracle_def, decide_eq_true_eq]

@[simp, grind =] lemma groupOracle_eq_false_iff {α : Type*} (w : α → Bool) (T : Finset α) :
    groupOracle w T = false ↔ ∀ x ∈ T, w x = false := by
  rw [groupOracle_def, decide_eq_false_iff_not]; push Not; simp

@[simp, grind =] lemma groupOracle_empty {α : Type*} (w : α → Bool) :
    groupOracle w (∅ : Finset α) = false := by simp

@[simp, grind =] lemma groupOracle_singleton {α : Type*} (w : α → Bool) (a : α) :
    groupOracle w ({a} : Finset α) = w a := by cases h : w a <;> simp [h]

lemma groupOracle_union {α : Type*} [DecidableEq α] (w : α → Bool) (S T : Finset α) :
    groupOracle w (S ∪ T) = (groupOracle w S || groupOracle w T) := by
  cases hS : groupOracle w S <;> cases hT : groupOracle w T
  · rw [Bool.false_or, groupOracle_eq_false_iff]
    exact fun x hx ↦ (Finset.mem_union.mp hx).elim
      ((groupOracle_eq_false_iff w S).mp hS x) ((groupOracle_eq_false_iff w T).mp hT x)
  · obtain ⟨x, hx, hwx⟩ := (groupOracle_eq_true_iff w T).mp hT
    exact (groupOracle_eq_true_iff _ _).mpr ⟨x, Finset.mem_union_right S hx, hwx⟩
  · obtain ⟨x, hx, hwx⟩ := (groupOracle_eq_true_iff w S).mp hS
    exact (groupOracle_eq_true_iff _ _).mpr ⟨x, Finset.mem_union_left T hx, hwx⟩
  · obtain ⟨x, hx, hwx⟩ := (groupOracle_eq_true_iff w S).mp hS
    exact (groupOracle_eq_true_iff _ _).mpr ⟨x, Finset.mem_union_left T hx, hwx⟩

lemma groupOracle_mono {α : Type*} {w : α → Bool} {S T : Finset α} (hST : S ⊆ T)
    (hS : groupOracle w S = true) : groupOracle w T = true := by
  obtain ⟨x, hxS, hwx⟩ := (groupOracle_eq_true_iff w S).mp hS
  exact (groupOracle_eq_true_iff w T).mpr ⟨x, hST hxS, hwx⟩

lemma groupOracle_eqOn {α : Type*} {w₁ w₂ : α → Bool} {T : Finset α}
    (h : ∀ x ∈ T, w₁ x = w₂ x) : groupOracle w₁ T = groupOracle w₂ T := by
  rw [groupOracle_def, groupOracle_def]
  exact decide_eq_decide.mpr ⟨fun ⟨x, hx, hwx⟩ ↦ ⟨x, hx, (h x hx) ▸ hwx⟩,
    fun ⟨x, hx, hwx⟩ ↦ ⟨x, hx, (h x hx).symm ▸ hwx⟩⟩

@[simp, grind =] lemma groupOracle_map_equiv {α β : Type*} (e : α ≃ β) (w : β → Bool)
    (T : Finset α) : groupOracle w (T.map e.toEmbedding) = groupOracle (w ∘ e) T := by
  rw [groupOracle_def, groupOracle_def]
  exact decide_eq_decide.mpr
    ⟨fun ⟨_, hy, hwy⟩ ↦ by obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy; exact ⟨x, hx, hwy⟩,
    fun ⟨x, hx, hwx⟩ ↦ ⟨e x, Finset.mem_map_of_mem _ hx, hwx⟩⟩

lemma eval_mapItems_groupOracle {α β : Type*} (e : α ≃ β)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) (w : β → Bool) :
    (T.mapItems e).eval (groupOracle w) = (T.eval (groupOracle (w ∘ e))).map e.toEmbedding := by
  rw [QueryComplexity.DTree.eval_mapItems]
  exact congrArg (·.map e.toEmbedding)
    (congrArg T.eval (funext fun Q ↦ groupOracle_map_equiv e w Q))

lemma cost_mapItems_groupOracle {α β : Type*} (e : α ≃ β)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) (w : β → Bool) :
    (T.mapItems e).cost (groupOracle w) = T.cost (groupOracle (w ∘ e)) := by
  rw [QueryComplexity.DTree.cost_mapItems]
  exact congrArg T.cost (funext fun Q ↦ groupOracle_map_equiv e w Q)

/-- Structural predicate asserting that every internal pool queried anywhere in `T` lies in `U`. -/
def QueriesSubset {α : Type*} (U : Finset α) :
    QueryComplexity.DTree (Finset α) Bool (Finset α) → Prop
  | .leaf _ => True
  | .node Q k => Q ⊆ U ∧ ∀ b : Bool, QueriesSubset U (k b)

lemma queriesSubset_def {α : Type*} (U : Finset α)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    QueriesSubset U T = match T with
      | .leaf _ => True
      | .node Q k => Q ⊆ U ∧ ∀ b : Bool, QueriesSubset U (k b) := by cases T <;> rfl

@[simp] lemma queriesSubset_leaf {α : Type*} (U S : Finset α) : QueriesSubset U (.leaf S) := trivial

@[simp, grind =] lemma queriesSubset_node {α : Type*} (U Q : Finset α)
    (k : Bool → QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    QueriesSubset U (.node Q k) ↔ Q ⊆ U ∧ ∀ b : Bool, QueriesSubset U (k b) := Iff.rfl

lemma QueriesSubset.mono {α : Type*} {U V : Finset α} (hUV : U ⊆ V)
    {T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (hT : QueriesSubset U T) :
    QueriesSubset V T := by
  induction T with
  | leaf _ => simp
  | node Q k ih =>
      obtain ⟨hQU, hk⟩ := (queriesSubset_node U Q k).mp hT
      exact (queriesSubset_node V Q k).mpr ⟨hQU.trans hUV, fun b ↦ ih b (hk b)⟩

lemma QueriesSubset.eval_eq_of_eqOn {α : Type*} {U : Finset α}
    {T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (hT : QueriesSubset U T)
    {w₁ w₂ : α → Bool} (hw : ∀ x ∈ U, w₁ x = w₂ x) :
    T.eval (groupOracle w₁) = T.eval (groupOracle w₂) := by
  induction T with
  | leaf _ => simp
  | node Q k ih =>
      obtain ⟨hQU, hk⟩ := (queriesSubset_node U Q k).mp hT
      simp only [QueryComplexity.DTree.eval_node, groupOracle_eqOn fun x hx ↦ hw x (hQU hx)]
      exact ih (groupOracle w₂ Q) (hk _)

lemma QueriesSubset.cost_eq_of_eqOn {α : Type*} {U : Finset α}
    {T : QueryComplexity.DTree (Finset α) Bool (Finset α)} (hT : QueriesSubset U T)
    {w₁ w₂ : α → Bool} (hw : ∀ x ∈ U, w₁ x = w₂ x) :
    T.cost (groupOracle w₁) = T.cost (groupOracle w₂) := by
  induction T with
  | leaf _ => simp
  | node Q k ih =>
      obtain ⟨hQU, hk⟩ := (queriesSubset_node U Q k).mp hT
      simp only [QueryComplexity.DTree.cost_node, groupOracle_eqOn fun x hx ↦ hw x (hQU hx)]
      exact congrArg (1 + ·) (ih (groupOracle w₂ Q) (hk _))

@[simp, grind =] lemma queriesSubset_mapItems_iff {α β : Type*} (e : α ≃ β) (U : Finset α)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    QueriesSubset (U.map e.toEmbedding) (T.mapItems e) ↔ QueriesSubset U T := by
  induction T with
  | leaf _ => simp
  | node _ _ ih =>
      simp only [QueryComplexity.DTree.mapItems_node, queriesSubset_node, Finset.map_subset_map, ih]

/-- A decision tree `T` resolves `U` if `QueriesSubset U T` and for every `w : α → Bool`,
`T.eval (groupOracle w) = U.filter (fun x ↦ w x = true)`. -/
def ResolvesOn {α : Type*} (T : QueryComplexity.DTree (Finset α) Bool (Finset α))
    (U : Finset α) : Prop :=
  QueriesSubset U T ∧ ∀ w : α → Bool, T.eval (groupOracle w) = U.filter (fun x ↦ w x = true)

lemma resolvesOn_def {α : Type*} (T : QueryComplexity.DTree (Finset α) Bool (Finset α))
    (U : Finset α) : ResolvesOn T U = (QueriesSubset U T ∧
      ∀ w : α → Bool, T.eval (groupOracle w) = U.filter (fun x ↦ w x = true)) := rfl

@[grind =] lemma resolvesOn_iff {α : Type*}
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) (U : Finset α) :
    ResolvesOn T U ↔ QueriesSubset U T ∧
      ∀ w : α → Bool, T.eval (groupOracle w) = U.filter (fun x ↦ w x = true) := Iff.rfl

lemma ResolvesOn.queriesSubset {α : Type*} {T : QueryComplexity.DTree (Finset α) Bool (Finset α)}
    {U : Finset α} (h : ResolvesOn T U) : QueriesSubset U T := h.1

lemma ResolvesOn.eval_eq {α : Type*} {T : QueryComplexity.DTree (Finset α) Bool (Finset α)}
    {U : Finset α} (h : ResolvesOn T U) (w : α → Bool) :
    T.eval (groupOracle w) = U.filter (fun x ↦ w x = true) := h.2 w

/-- A leaf decision tree cannot resolve any nonempty item set `U`. -/
lemma not_resolvesOn_leaf_of_nonempty {α : Type*} {U S : Finset α} (hU : U.Nonempty) :
    ¬ ResolvesOn (.leaf S) U := by
  intro hres
  have ht := hres.eval_eq (fun _ ↦ true); have hf := hres.eval_eq (fun _ ↦ false)
  simp only [QueryComplexity.DTree.eval_leaf] at ht hf
  obtain ⟨x, hxU⟩ := hU
  have hxS : x ∈ S := ht ▸ Finset.mem_filter.mpr ⟨hxU, trivial⟩
  rw [hf] at hxS; simp at hxS

/-- Relabeling invariance of `ResolvesOn` along an item equivalence `e : α ≃ β`. -/
@[simp, grind =] lemma resolvesOn_mapItems_iff {α β : Type*} (e : α ≃ β)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) (U : Finset α) :
    ResolvesOn (T.mapItems e) (U.map e.toEmbedding) ↔ ResolvesOn T U := by
  constructor
  · intro h; refine ⟨(queriesSubset_mapItems_iff e U T).mp h.queriesSubset, fun w ↦ ?_⟩
    have hmap := h.eval_eq (w ∘ e.symm)
    rw [eval_mapItems_groupOracle, Finset.filter_map] at hmap
    exact Finset.map_injective e.toEmbedding (by simpa [Function.comp_def] using hmap)
  · intro h; refine ⟨(queriesSubset_mapItems_iff e U T).mpr h.queriesSubset, fun w ↦ ?_⟩
    rw [eval_mapItems_groupOracle, h.eval_eq (w ∘ e), Finset.filter_map]; rfl

end OracleAndResolving

/-! ### Binomial Expected Cost, Test-Count Law, and Measure-Theoretic BTA Bridge -/

section BinomialCost

/-- Binomial weight `∏ i : U, if w i then p else 1 - p` for `w : U → Bool`. -/
def binomCostWeight {α : Type*} (U : Finset α) (p : ℝ) (w : U → Bool) : ℝ :=
  ∏ i : U, if w i then p else 1 - p

lemma binomCostWeight_def {α : Type*} (U : Finset α) (p : ℝ) (w : U → Bool) :
    binomCostWeight U p w = ∏ i : U, if w i then p else 1 - p := rfl

lemma binomCostWeight_nonneg {α : Type*} (U : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (w : U → Bool) : 0 ≤ binomCostWeight U p w :=
  Finset.prod_nonneg fun i _ ↦ by cases w i <;> simp <;> linarith

lemma binomCostWeight_le_one {α : Type*} (U : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (w : U → Bool) : binomCostWeight U p w ≤ 1 :=
  (Finset.prod_induction (fun i : U ↦ if w i then p else 1 - p) (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
      (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by simpa using hb.2)⟩)
    ⟨zero_le_one, le_rfl⟩
    (fun i _ ↦ by cases w i <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      constructor <;> linarith)).2

@[simp, grind =] lemma binomCostWeight_empty {α : Type*} (p : ℝ) (w : (∅ : Finset α) → Bool) :
    binomCostWeight (∅ : Finset α) p w = 1 := by simp [binomCostWeight_def]

lemma binomCostWeight_singleton {α : Type*} (a : α) (p : ℝ) (w : ({a} : Finset α) → Bool) :
    binomCostWeight ({a} : Finset α) p w =
      if w ⟨a, Finset.mem_singleton_self a⟩ then p else 1 - p := Fintype.prod_unique _

/-- Binomial configuration weights sum to `1` over `w : U → Bool`. -/
lemma sum_binomCostWeight {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ) :
    ∑ w : U → Bool, binomCostWeight U p w = 1 := by
  simp only [binomCostWeight_def]
  rw [← Fintype.prod_sum fun (_ : U) (b : Bool) ↦ if b then p else 1 - p]
  exact Finset.prod_eq_one fun _ _ ↦ by simp

@[simp, grind =] lemma binomCostWeight_false {α : Type*} (U : Finset α) (p : ℝ) :
    binomCostWeight U p (fun _ ↦ false) = (1 - p) ^ U.card := by simp [binomCostWeight_def]

@[simp, grind =] lemma binomCostWeight_true {α : Type*} (U : Finset α) (p : ℝ) :
    binomCostWeight U p (fun _ ↦ true) = p ^ U.card := by simp [binomCostWeight_def]

private noncomputable def mapItemsBoolEquiv {α β : Type*} (e : α ≃ β) (U : Finset α) :
    (↥(U.map e.toEmbedding) → Bool) ≃ (U → Bool) where
  toFun w i := w ⟨e i.val, Finset.mem_map_of_mem _ i.property⟩
  invFun w j := w ⟨e.symm j.val, by
    obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp j.property; simpa [← hxe] using hx⟩
  left_inv _ := funext fun _ ↦ by simp
  right_inv _ := funext fun _ ↦ by simp

private lemma mapItemsBoolEquiv_groupOracle {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (U : Finset α) (w : ↥(U.map e.toEmbedding) → Bool)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    (T.mapItems e).cost (groupOracle fun y ↦
        if hy : y ∈ U.map e.toEmbedding then w ⟨y, hy⟩ else false) =
      T.cost (groupOracle fun x ↦
        if hx : x ∈ U then mapItemsBoolEquiv e U w ⟨x, hx⟩ else false) := by
  rw [cost_mapItems_groupOracle]; congr 1; apply congrArg groupOracle; funext x
  by_cases hx : x ∈ U
  · simp [mapItemsBoolEquiv, hx]
  · have hex : e x ∉ U.map e.toEmbedding := fun hmem ↦ by
      obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hmem; exact hx (e.injective hyx ▸ hy)
    simp [hx]

lemma binomCostWeight_map_equiv {α β : Type*} (e : α ≃ β) (U : Finset α) (p : ℝ)
    (w : ↥(U.map e.toEmbedding) → Bool) :
    binomCostWeight (U.map e.toEmbedding) p w =
      binomCostWeight U p (fun i ↦ w ⟨e i.val, Finset.mem_map_of_mem _ i.property⟩) := by
  let eqv : U ≃ ↥(U.map e.toEmbedding) :=
    ⟨fun i ↦ ⟨e i.val, Finset.mem_map_of_mem _ i.property⟩,
      fun j ↦ ⟨e.symm j.val, by
        obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp j.property; simpa [← hxe] using hx⟩,
      fun i ↦ Subtype.ext (e.symm_apply_apply i.val), fun j ↦ Subtype.ext
          (e.apply_symm_apply j.val)⟩
  exact (Fintype.prod_equiv eqv _ _ fun _ ↦ rfl).symm

private noncomputable def splitBoolEquiv {α : Type*} [DecidableEq α] {U Q : Finset α}
    (hQU : Q ⊆ U) : (U → Bool) ≃ (Q → Bool) × (↥(U \ Q) → Bool) where
  toFun w := (fun i ↦ w ⟨i.val, hQU i.property⟩, fun i ↦ w ⟨i.val, Finset.sdiff_subset i.property⟩)
  invFun p i := if hi : i.val ∈ Q then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val, Finset.mem_sdiff.mpr
      ⟨i.property, hi⟩⟩
  left_inv _ := funext fun i ↦ by by_cases hi : i.val ∈ Q <;> simp [hi]
  right_inv _ := Prod.ext (funext fun i ↦ by simp [i.property])
    (funext fun i ↦ by simp [(Finset.mem_sdiff.mp i.property).2])

private lemma binomCostWeight_splitBoolEquiv {α : Type*} [DecidableEq α] {U Q : Finset α}
    (hQU : Q ⊆ U) (p : ℝ) (w : U → Bool) :
    binomCostWeight U p w =
      binomCostWeight Q p (splitBoolEquiv hQU w).1 *
        binomCostWeight (U \ Q) p (splitBoolEquiv hQU w).2 := by
  simp only [binomCostWeight_def, splitBoolEquiv, Equiv.coe_fn_mk]
  let e : U ≃ Q ⊕ ↥(U \ Q) :=
    ⟨fun i ↦ if hi : i.val ∈ Q then Sum.inl ⟨i.val, hi⟩
        else Sum.inr ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩,
      Sum.elim (fun i ↦ ⟨i.val, hQU i.property⟩) (fun i ↦ ⟨i.val, Finset.sdiff_subset i.property⟩),
      fun i ↦ by by_cases hi : i.val ∈ Q <;> simp [hi],
      fun s ↦ by cases s with | inl i => simp [i.property] | inr i => simp [(Finset.mem_sdiff.mp
          i.property).2]⟩
  rw [Fintype.prod_equiv e _
      (Sum.elim (fun i : Q ↦ if w ⟨i.val, hQU i.property⟩ then p else 1 - p)
        (fun i : ↥(U \ Q) ↦ if w ⟨i.val, Finset.sdiff_subset i.property⟩ then p else 1 - p))
      (fun i ↦ by by_cases hi : i.val ∈ Q <;> simp [e, hi]),
    Fintype.prod_sum_type]; rfl

/-- General factorization of weighted sums over `U → Bool` along any subset `Q ⊆ U`. -/
lemma sum_binomCostWeight_split_subset {α : Type*} [DecidableEq α] {U Q : Finset α}
    (hQU : Q ⊆ U) (p : ℝ) (f : (α → Bool) → ℝ) :
    ∑ w : U → Bool, binomCostWeight U p w *
        f (fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) =
      ∑ wQ : Q → Bool, binomCostWeight Q p wQ *
        ∑ wR : ↥(U \ Q) → Bool, binomCostWeight (U \ Q) p wR *
          f (fun x ↦ if hxQ : x ∈ Q then wQ ⟨x, hxQ⟩
            else if hxR : x ∈ U \ Q then wR ⟨x, hxR⟩ else false) := by
  have heqv := Fintype.sum_equiv (splitBoolEquiv hQU)
    (fun w : U → Bool ↦ binomCostWeight U p w * f (fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false))
    (fun qr : (Q → Bool) × (↥(U \ Q) → Bool) ↦
      binomCostWeight Q p qr.1 * binomCostWeight (U \ Q) p qr.2 *
        f (fun x ↦ if hxQ : x ∈ Q then qr.1 ⟨x, hxQ⟩
          else if hxR : x ∈ U \ Q then qr.2 ⟨x, hxR⟩ else false))
    (fun w ↦ by
      rw [binomCostWeight_splitBoolEquiv hQU p w]; congr 1; apply congrArg f; funext x
      by_cases hxU : x ∈ U <;> by_cases hxQ : x ∈ Q
      · simp [splitBoolEquiv, hxU, hxQ]
      · simp [splitBoolEquiv, hxU, hxQ, Finset.mem_sdiff.mpr ⟨hxU, hxQ⟩]
      · exact absurd (hQU hxQ) hxU
      · simp [hxU, hxQ, show x ∉ U \ Q from fun h ↦ hxU (Finset.sdiff_subset h)])
  rw [heqv, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Splitting a weighted sum over `U → Bool` at a single item `a ∈ U`. -/
lemma sum_binomCostWeight_split_mem {α : Type*} [DecidableEq α] {U : Finset α} {a : α}
    (ha : a ∈ U) (p : ℝ) (f : (α → Bool) → ℝ) :
    ∑ w : U → Bool, binomCostWeight U p w *
        f (fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) =
      p * ∑ wR : ↥(U \ {a}) → Bool, binomCostWeight (U \ {a}) p wR *
          f (fun x ↦ if x = a then true
            else if hxR : x ∈ U \ {a} then wR ⟨x, hxR⟩ else false) +
        (1 - p) * ∑ wR : ↥(U \ {a}) → Bool, binomCostWeight (U \ {a}) p wR *
          f (fun x ↦ if hxR : x ∈ U \ {a} then wR ⟨x, hxR⟩ else false) := by
  rw [sum_binomCostWeight_split_subset (Finset.singleton_subset_iff.mpr ha) p f]
  let eqvBool : (({a} : Finset α) → Bool) ≃ Bool :=
    ⟨fun w ↦ w ⟨a, Finset.mem_singleton_self a⟩, fun b _ ↦ b,
      fun w ↦ funext fun i ↦ by
        obtain rfl : i = ⟨a, Finset.mem_singleton_self a⟩ :=
          Subtype.ext (Finset.mem_singleton.mp i.property)
        rfl,
      fun _ ↦ rfl⟩
  have heqv := Fintype.sum_equiv eqvBool
    (fun wQ : ({a} : Finset α) → Bool ↦ binomCostWeight ({a} : Finset α) p wQ *
      ∑ wR : ↥(U \ {a}) → Bool, binomCostWeight (U \ {a}) p wR *
        f (fun x ↦ if hxQ : x ∈ ({a} : Finset α) then wQ ⟨x, hxQ⟩
          else if hxR : x ∈ U \ {a} then wR ⟨x, hxR⟩ else false))
    (fun b : Bool ↦ (if b then p else 1 - p) *
      ∑ wR : ↥(U \ {a}) → Bool, binomCostWeight (U \ {a}) p wR *
        f (fun x ↦ if x = a then b else if hxR : x ∈ U \ {a} then wR ⟨x, hxR⟩ else false))
    (fun wQ ↦ by
      rw [binomCostWeight_singleton]; congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ congrArg _ (congrArg f (funext fun x ↦ ?_))
      by_cases hxa : x = a <;> [(subst hxa; simp [eqvBool]); simp [Finset.mem_singleton, hxa]])
  rw [heqv, Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
  congr 2; refine Finset.sum_congr rfl fun _ _ ↦ congrArg _ (congrArg f (funext fun x ↦ ?_))
  by_cases hxa : x = a <;> simp [hxa]

/-- Binomial expected query cost of `T` on population `U` with defectiveness probability `p`. -/
def binomExpectedCost {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) : ℝ :=
  ∑ w : U → Bool, binomCostWeight U p w *
    (T.cost (groupOracle fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) : ℝ)

lemma binomExpectedCost_def {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    binomExpectedCost U p T = ∑ w : U → Bool, binomCostWeight U p w *
      (T.cost (groupOracle fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) : ℝ) := rfl

@[simp, grind =] lemma binomExpectedCost_leaf {α : Type*} [DecidableEq α] (U S : Finset α)
    (p : ℝ) : binomExpectedCost U p (.leaf S) = 0 := by simp [binomExpectedCost_def]

/-- On the empty population `∅`, the binomial expected cost of `T` equals its all-false path
cost. -/
lemma binomExpectedCost_empty {α : Type*} [DecidableEq α] (p : ℝ)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    binomExpectedCost (∅ : Finset α) p T = (T.cost (groupOracle fun _ ↦ false) : ℝ) := by
  rw [binomExpectedCost_def, Fintype.sum_unique]; simp

/-- On a singleton population `{a}`, the binomial expected cost of `T` is `p` times the positive
cost plus `1 - p` times the negative cost. -/
lemma binomExpectedCost_singleton {α : Type*} [DecidableEq α] (a : α) (p : ℝ)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    binomExpectedCost ({a} : Finset α) p T =
      p * (T.cost (groupOracle fun x ↦ decide (x = a)) : ℝ) +
        (1 - p) * (T.cost (groupOracle fun _ ↦ false) : ℝ) := by
  rw [binomExpectedCost_def, sum_binomCostWeight_split_mem (Finset.mem_singleton_self a) p
    (fun g ↦ (T.cost (groupOracle g) : ℝ))]
  have hsdiff : ({a} : Finset α) \ {a} = ∅ := Finset.sdiff_self {a}
  have hdec : (fun x : α ↦ if x = a then true else false) = fun x ↦ decide (x = a) := by
    funext x; by_cases hxa : x = a <;> simp [hxa]
  rw [hsdiff, Fintype.sum_unique, Fintype.sum_unique]
  simp only [binomCostWeight_empty, one_mul, Finset.notMem_empty, ↓reduceDIte]; rw [hdec]

lemma binomExpectedCost_nonneg {α : Type*} [DecidableEq α] (U : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    0 ≤ binomExpectedCost U p T :=
  Finset.sum_nonneg fun w _ ↦ mul_nonneg (binomCostWeight_nonneg U hp0 hp1 w) (Nat.cast_nonneg _)

lemma binomExpectedCost_le_depth {α : Type*} [DecidableEq α] (U : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    binomExpectedCost U p T ≤ (T.depth : ℝ) := by
  rw [binomExpectedCost_def]
  refine (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (QueryComplexity.DTree.cost_le_depth T _))
    (binomCostWeight_nonneg U hp0 hp1 w)).trans_eq ?_
  rw [← Finset.sum_mul, sum_binomCostWeight, one_mul]

lemma binomExpectedCost_mapItems {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (U : Finset α) (p : ℝ) (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    binomExpectedCost (U.map e.toEmbedding) p (T.mapItems e) = binomExpectedCost U p T := by
  rw [binomExpectedCost_def, binomExpectedCost_def]
  exact Fintype.sum_equiv (mapItemsBoolEquiv e U) _ _ fun w ↦ by
    rw [binomCostWeight_map_equiv e U p w, mapItemsBoolEquiv_groupOracle e U w T]; rfl

/-- Conditioning decomposition of `binomExpectedCost U p (.node Q k)` on the first query `Q ⊆ U`. -/
lemma binomExpectedCost_node_subset {α : Type*} [DecidableEq α] {U Q : Finset α} (hQU : Q ⊆ U)
    (p : ℝ) (k : Bool → QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    binomExpectedCost U p (.node Q k) =
      1 + ∑ wQ : Q → Bool, binomCostWeight Q p wQ *
        ∑ wR : ↥(U \ Q) → Bool, binomCostWeight (U \ Q) p wR *
          ((k (decide (∃ i : Q, wQ i = true))).cost
            (groupOracle fun x ↦ if hxQ : x ∈ Q then wQ ⟨x, hxQ⟩
              else if hxR : x ∈ U \ Q then wR ⟨x, hxR⟩ else false) : ℝ) := by
  rw [binomExpectedCost_def]
  simp only [QueryComplexity.DTree.cost_node, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
    Finset.sum_add_distrib, sum_binomCostWeight]
  congr 1; rw [sum_binomCostWeight_split_subset hQU p
    (fun g ↦ ((k (groupOracle g Q)).cost (groupOracle g) : ℝ))]
  refine Finset.sum_congr rfl fun wQ _ ↦ congrArg _ (Finset.sum_congr rfl fun wR _ ↦ ?_)
  have hq : groupOracle (fun x ↦ if hxQ : x ∈ Q then wQ ⟨x, hxQ⟩
      else if hxR : x ∈ U \ Q then wR ⟨x, hxR⟩ else false) Q =
      decide (∃ i : Q, wQ i = true) := by
    rw [groupOracle_def]
    exact decide_eq_decide.mpr ⟨fun ⟨x, hxQ, hwx⟩ ↦ ⟨⟨x, hxQ⟩, by simpa [hxQ] using hwx⟩,
      fun ⟨i, hwi⟩ ↦ ⟨i.val, i.property, by simpa [i.property] using hwi⟩⟩
  rw [hq]

/-- Conditioning decomposition of `binomExpectedCost U p (.node {a} k)` when `a ∈ U` and both
subtrees query within `U \ {a}`. -/
lemma binomExpectedCost_node_singleton {α : Type*} [DecidableEq α] {U : Finset α} {a : α}
    (ha : a ∈ U) (p : ℝ) (k : Bool → QueryComplexity.DTree (Finset α) Bool (Finset α))
    (htrue : QueriesSubset (U \ {a}) (k true)) (hfalse : QueriesSubset (U \ {a}) (k false)) :
    binomExpectedCost U p (.node {a} k) =
      1 + p * binomExpectedCost (U \ {a}) p (k true) +
        (1 - p) * binomExpectedCost (U \ {a}) p (k false) := by
  rw [binomExpectedCost_def]
  simp only [QueryComplexity.DTree.cost_node, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
    Finset.sum_add_distrib, sum_binomCostWeight]
  rw [sum_binomCostWeight_split_mem ha p
    (fun g ↦ ((k (groupOracle g {a})).cost (groupOracle g) : ℝ))]
  have ht :
      ∑ wR : ↥(U \ {a}) → Bool, binomCostWeight (U \ {a}) p wR *
          ((k (groupOracle (fun x ↦ if x = a then true else
            if hxR : x ∈ U \ {a} then wR ⟨x, hxR⟩ else false) {a})).cost
            (groupOracle fun x ↦ if x = a then true else
              if hxR : x ∈ U \ {a} then wR ⟨x, hxR⟩ else false) : ℝ) =
        binomExpectedCost (U \ {a}) p (k true) := by
    rw [binomExpectedCost_def]; refine Finset.sum_congr rfl fun _ _ ↦ congrArg _ ?_
    simp only [groupOracle_singleton, ↓reduceIte]
    exact congrArg Nat.cast (htrue.cost_eq_of_eqOn fun x hx ↦ by
      have hne : x ≠ a := (Finset.mem_sdiff.mp hx).2 ∘ Finset.mem_singleton.mpr; simp [hne, hx])
  have hf :
      ∑ wR : ↥(U \ {a}) → Bool, binomCostWeight (U \ {a}) p wR *
          ((k (groupOracle (fun x ↦ if hxR : x ∈ U \ {a} then wR ⟨x, hxR⟩ else false) {a})).cost
            (groupOracle fun x ↦ if hxR : x ∈ U \ {a} then wR ⟨x, hxR⟩ else false) : ℝ) =
        binomExpectedCost (U \ {a}) p (k false) := by
    rw [binomExpectedCost_def]; refine Finset.sum_congr rfl fun wR _ ↦ congrArg _ ?_
    have hq : groupOracle (fun x ↦ if hxR : x ∈ U \ {a} then wR ⟨x, hxR⟩ else false) {a} =
        false := by simp
    exact Eq.trans (by rw [hq]) (congrArg Nat.cast (hfalse.cost_eq_of_eqOn (w₁ := fun x ↦
      if hxR : x ∈ U \ {a} then wR ⟨x, hxR⟩ else false) fun _ _ ↦ rfl))
  rw [ht, hf, add_assoc]

/-- Exact binomial probability that the path query cost of `T` on `U` equals `k`. -/
def binomCostProb {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) (k : ℕ) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : U → Bool ↦
      T.cost (groupOracle fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) = k),
    binomCostWeight U p w

lemma binomCostProb_def {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) (k : ℕ) :
    binomCostProb U p T k = ∑ w ∈ Finset.univ.filter (fun w : U → Bool ↦
        T.cost (groupOracle fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) = k),
      binomCostWeight U p w := rfl

lemma binomCostProb_nonneg {α : Type*} [DecidableEq α] (U : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) (k : ℕ) :
    0 ≤ binomCostProb U p T k :=
  Finset.sum_nonneg fun w _ ↦ binomCostWeight_nonneg U hp0 hp1 w

lemma binomCostProb_le_one {α : Type*} [DecidableEq α] (U : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) (k : ℕ) :
    binomCostProb U p T k ≤ 1 := by
  rw [binomCostProb_def, ← sum_binomCostWeight U p]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun w _ _ ↦ binomCostWeight_nonneg U hp0 hp1 w

@[simp, grind =] lemma binomCostProb_leaf {α : Type*} [DecidableEq α] (U S : Finset α)
    (p : ℝ) (k : ℕ) : binomCostProb U p (.leaf S) k = if k = 0 then 1 else 0 := by
  rw [binomCostProb_def]
  by_cases hk : k = 0
  · subst hk; simp [sum_binomCostWeight]
  · simp [hk, Ne.symm hk]

lemma binomCostProb_eq_zero_of_depth_lt {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) {k : ℕ} (hk : T.depth < k) :
    binomCostProb U p T k = 0 := by
  rw [binomCostProb_def]
  exact Finset.sum_eq_zero fun _ hw ↦ absurd ((Finset.mem_filter.mp hw).2 ▸
    QueryComplexity.DTree.cost_le_depth T _) (not_le_of_gt hk)

/-- The test-count probabilities `binomCostProb U p T k` over `k ≤ T.depth` sum to `1`. -/
lemma sum_binomCostProb_eq_one {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    ∑ k ∈ Finset.range (T.depth + 1), binomCostProb U p T k = 1 := by
  simp_rw [binomCostProb_def]
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (T.depth + 1))
    (g := fun w : U → Bool ↦ T.cost (groupOracle fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false))
    (fun _ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (QueryComplexity.DTree.cost_le_depth T _)))
    (fun w : U → Bool ↦ binomCostWeight U p w)]
  exact sum_binomCostWeight U p

/-- Expresses `binomExpectedCost U p T` as the first moment `∑ k, k * binomCostProb U p T k`. -/
lemma binomExpectedCost_eq_sum_binomCostProb {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    binomExpectedCost U p T =
      ∑ k ∈ Finset.range (T.depth + 1), (k : ℝ) * binomCostProb U p T k := by
  rw [binomExpectedCost_def]; simp_rw [binomCostProb_def, Finset.mul_sum]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (T.depth + 1))
    (g := fun w : U → Bool ↦ T.cost (groupOracle fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false))
    (fun _ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (QueryComplexity.DTree.cost_le_depth T _)))
    (fun w : U → Bool ↦ binomCostWeight U p w *
      (T.cost (groupOracle fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) : ℝ))
  rw [← hfib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun w hw ↦ by
    rw [(Finset.mem_filter.mp hw).2, mul_comm]

lemma binomCostProb_mapItems {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (U : Finset α) (p : ℝ) (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) (k : ℕ) :
    binomCostProb (U.map e.toEmbedding) p (T.mapItems e) k = binomCostProb U p T k := by
  rw [binomCostProb_def, binomCostProb_def, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (mapItemsBoolEquiv e U) _ _ fun w ↦ ?_
  rw [binomCostWeight_map_equiv e U p w, mapItemsBoolEquiv_groupOracle e U w T]; rfl

private lemma preimage_decide_eq {α Ω : Type*} {U : Finset α} (Z : Ω → U → ℝ) (w : U → Bool) :
    {ω | (fun i : U ↦ decide (Z ω i = 1)) = w} =
      Z ⁻¹' (Set.univ.pi fun i : U ↦ if w i then {1} else ({1}ᶜ : Set ℝ)) := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
    forall_true_left, funext_iff]
  exact forall_congr' fun i ↦ by cases w i <;> simp

private lemma measurableSet_decide_eq {α Ω : Type*} [MeasurableSpace Ω] {U : Finset α}
    {Y : Ω → U → ℝ} (hY : Measurable Y) (w : U → Bool) :
    MeasurableSet {ω | (fun i : U ↦ decide (Y ω i = 1)) = w} := by
  rw [preimage_decide_eq]
  exact hY (MeasurableSet.univ_pi fun i ↦ by
    cases w i <;> [exact (measurableSet_singleton (1 : ℝ)).compl; exact measurableSet_singleton 1])

/-- Under BTA1--BTA2, each `w : U → Bool` occurs with probability `binomCostWeight U p w`. -/
lemma measureReal_decide_eq_binomCostWeight {α Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : U → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : U, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) (w : U → Bool) :
    P.real {ω | (fun i : U ↦ decide (X i ω = 1)) = w} = binomCostWeight U p w := by
  classical
  let q : unitInterval := ⟨p, hp0, hp1⟩
  have hS : ∀ b : Bool, MeasurableSet (if b then ({1} : Set ℝ) else {1}ᶜ) := fun b ↦ by
    cases b <;> [exact (measurableSet_singleton (1 : ℝ)).compl; exact measurableSet_singleton 1]
  have hX_ae : AEMeasurable (fun ω i ↦ X i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hX_law i).aemeasurable
  have hpi : P.map (fun ω i ↦ X i ω) = Measure.pi (fun _ : U ↦ Ber((1 : ℝ), 0, q)) := by
    rw [hX_indep.map_fun_eq_pi_map fun i ↦ (hX_law i).aemeasurable]
    congr 1; ext1 i; exact (hX_law i).map_eq
  rw [preimage_decide_eq (fun ω i ↦ X i ω) w, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hX_ae (MeasurableSet.univ_pi fun i ↦ hS (w i)),
    hpi, Measure.pi_pi, ENNReal.toReal_prod, binomCostWeight_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [← measureReal_def]
  cases w i
  · exact bernoulliMeasure_real_apply_of_notMem_of_mem q
      (measurableSet_singleton (1 : ℝ)).compl (by simp) (by norm_num)
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem q
      (measurableSet_singleton (1 : ℝ)) rfl (by norm_num)

private lemma bernoulliPi_mk_props {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {X : U → Ω → ℝ}
    (hX_indep : iIndepFun X P) (hX_law : ∀ i : U, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P) :
    let hX_ae : AEMeasurable (fun ω i ↦ X i ω) P :=
      aemeasurable_pi_iff.mpr fun i ↦ (hX_law i).aemeasurable
    let Y : Ω → U → ℝ := hX_ae.mk _
    Measurable Y ∧ (fun ω i ↦ X i ω) =ᵐ[P] Y ∧ iIndepFun (fun i ω ↦ Y ω i) P ∧
      ∀ i : U, HasLaw (fun ω ↦ Y ω i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P := by
  intro hX_ae Y
  exact ⟨hX_ae.measurable_mk, hX_ae.ae_eq_mk,
    hX_indep.congr fun i ↦ hX_ae.ae_eq_mk.mono fun ω hω ↦ congrFun hω i,
    fun i ↦ (hX_law i).congr (hX_ae.ae_eq_mk.mono fun ω hω ↦ (congrFun hω i).symm)⟩

/-- Measure-theoretic BTA distribution bridge: under mutually independent `Ber((1 : ℝ), 0, p)`
item indicators, the probability that `T` takes `k` tests equals `binomCostProb U p T k`. -/
theorem measureReal_cost_eq_binomCostProb {α Ω : Type*} [DecidableEq α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : U → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : U, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) (k : ℕ) :
    P.real {ω | T.cost (groupOracle fun x ↦
        if hx : x ∈ U then decide (X ⟨x, hx⟩ ω = 1) else false) = k} =
      binomCostProb U p T k := by
  have hX_ae : AEMeasurable (fun ω i ↦ X i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hX_law i).aemeasurable
  let Y : Ω → U → ℝ := hX_ae.mk _
  obtain ⟨hY_meas, hY_ae, hY_indep, hY_law⟩ := bernoulliPi_mk_props hp0 hp1 hX_indep hX_law
  let Ew (w : U → Bool) : Set Ω := {ω | (fun i : U ↦ decide (Y ω i = 1)) = w}
  let F : Finset (U → Bool) := Finset.univ.filter fun w : U → Bool ↦
    T.cost (groupOracle fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) = k
  have hdisj : Set.PairwiseDisjoint (↑F : Set (U → Bool)) Ew := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hunion : {ω | T.cost (groupOracle fun x ↦
        if hx : x ∈ U then decide (Y ω ⟨x, hx⟩ = 1) else false) = k} = ⋃ w ∈ F, Ew w := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, F, Finset.mem_filter,
      Finset.mem_univ, true_and, Ew]
    exact ⟨fun hk ↦ ⟨fun i ↦ decide (Y ω i = 1), hk, rfl⟩,
      fun ⟨_, hw, hw'⟩ ↦ by subst hw'; exact hw⟩
  have hae : {ω | T.cost (groupOracle fun x ↦
        if hx : x ∈ U then decide (X ⟨x, hx⟩ ω = 1) else false) = k} =ᵐ[P]
      {ω | T.cost (groupOracle fun x ↦
        if hx : x ∈ U then decide (Y ω ⟨x, hx⟩ = 1) else false) = k} := by
    filter_upwards [hY_ae] with ω hω
    have hpt : ∀ i : U, X i ω = Y ω i := fun i ↦ congrFun hω i; simp [hpt]
  rw [measureReal_congr hae, hunion,
    measureReal_biUnion_finset hdisj (fun w _ ↦ measurableSet_decide_eq hY_meas w),
    binomCostProb_def]
  exact Finset.sum_congr rfl fun w _ ↦
    measureReal_decide_eq_binomCostWeight hp0 hp1 hY_indep hY_law w

/-- Measure-theoretic BTA expectation bridge: under mutually independent `Ber((1 : ℝ), 0, p)`
item indicators, the Bochner integral of path cost equals `binomExpectedCost U p T`. -/
theorem integral_cost_eq_binomExpectedCost {α Ω : Type*} [DecidableEq α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : U → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : U, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩) P)
    (T : QueryComplexity.DTree (Finset α) Bool (Finset α)) :
    ∫ ω, (T.cost (groupOracle fun x ↦
        if hx : x ∈ U then decide (X ⟨x, hx⟩ ω = 1) else false) : ℝ) ∂P =
      binomExpectedCost U p T := by
  have hX_ae : AEMeasurable (fun ω i ↦ X i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hX_law i).aemeasurable
  let Y : Ω → U → ℝ := hX_ae.mk _
  obtain ⟨hY_meas, hY_ae, hY_indep, hY_law⟩ := bernoulliPi_mk_props hp0 hp1 hX_indep hX_law
  let Ew (w : U → Bool) : Set Ω := {ω | (fun i : U ↦ decide (Y ω i = 1)) = w}
  let c (w : U → Bool) : ℝ :=
    (T.cost (groupOracle fun x ↦ if hx : x ∈ U then w ⟨x, hx⟩ else false) : ℝ)
  have hY_eq :
      (fun ω ↦ (T.cost (groupOracle fun x ↦
          if hx : x ∈ U then decide (Y ω ⟨x, hx⟩ = 1) else false) : ℝ)) =
        fun ω ↦ ∑ w : U → Bool, (Ew w).indicator (fun _ ↦ c w) ω := by
    funext ω
    have hsum : ∑ w : U → Bool, (Ew w).indicator (fun _ ↦ c w) ω =
        c (fun i : U ↦ decide (Y ω i = 1)) := by
      rw [Finset.sum_eq_single_of_mem (fun i : U ↦ decide (Y ω i = 1)) (Finset.mem_univ _)]
      · simp [Ew]
      · intro _ _ hw; rw [Set.indicator_of_notMem]; exact fun hmem ↦ hw hmem.symm
    exact hsum.symm
  have hae :
      (fun ω ↦ (T.cost (groupOracle fun x ↦
          if hx : x ∈ U then decide (X ⟨x, hx⟩ ω = 1) else false) : ℝ)) =ᵐ[P]
        fun ω ↦ (T.cost (groupOracle fun x ↦
          if hx : x ∈ U then decide (Y ω ⟨x, hx⟩ = 1) else false) : ℝ) := by
    filter_upwards [hY_ae] with ω hω
    have hpt : ∀ i : U, X i ω = Y ω i := fun i ↦ congrFun hω i; simp [hpt]
  rw [integral_congr_ae hae, hY_eq, integral_finsetSum Finset.univ
    fun w _ ↦ (integrable_const (c w)).indicator (measurableSet_decide_eq hY_meas w),
    binomExpectedCost_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [integral_indicator_const (c w) (measurableSet_decide_eq hY_meas w), smul_eq_mul,
    measureReal_decide_eq_binomCostWeight hp0 hp1 hY_indep hY_law w, mul_comm]

/-- Coordinate projections on the canonical Bernoulli product space `U → ℝ` are mutually
independent. -/
lemma iIndepFun_coord_bernoulliPi {α : Type*} (U : Finset α) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    iIndepFun (fun (i : U) (ω : U → ℝ) ↦ ω i)
      (Measure.pi fun _ : U ↦ Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩)) :=
  iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- Each coordinate projection on the canonical Bernoulli product space `U → ℝ` has law
`Ber(1, 0, p)`. -/
lemma hasLaw_coord_bernoulliPi {α : Type*} (U : Finset α) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (i : U) :
    HasLaw (fun (ω : U → ℝ) ↦ ω i) Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩)
      (Measure.pi fun _ : U ↦ Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩)) :=
  (measurePreserving_eval (fun _ : U ↦ Ber((1 : ℝ), 0, ⟨p, hp0, hp1⟩)) i).hasLaw

end BinomialCost

end ProbabilityTheory
