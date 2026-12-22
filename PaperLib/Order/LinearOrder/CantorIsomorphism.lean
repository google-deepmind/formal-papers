/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import PaperLib.Order.LinearOrder.Scattered.Basic

import Mathlib.Data.Rat.Encodable
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.Separable

/-!
# Cantor's Isomorphism Theorems, Dedekind Completeness of `ℝ`, and Hausdorff Condensation

This module develops classical structure theory for countable, Dedekind-complete, and scattered
linear orders under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Order.LinearOrder.CantorIsomorphism.IsScatteredLinearOrder`: scattered linear order
  predicate reusing `PaperLib.Order.IsScattered`.
- `PaperLib.Order.LinearOrder.CantorIsomorphism.scatteredIntervalSetoid`: Hausdorff's
  scattered-interval equivalence relation on a linear order.
- `PaperLib.Order.LinearOrder.CantorIsomorphism.hausdorffCondensationLexSumIso`: canonical order
  isomorphism between a linear order and the lexicographic sum of its scattered condensation
  fibers over `PaperLib.Order.ScatteredCondensation α`.

## Main results

1. **Cantor's Back-and-Forth Isomorphism Theorems**:
   `PaperLib.Order.LinearOrder.CantorIsomorphism.cantor_countableDenseNoEndpoints_orderIso` and
   `PaperLib.Order.LinearOrder.CantorIsomorphism.cantor_countableDense_fourWayClassification`
   classify nontrivial countable densely ordered linear orders across the four endpoint
   configurations (`ℚ`, `WithBot ℚ`, `WithTop ℚ`, and
   `WithBot (WithTop ℚ) ≃o {q : ℚ // 0 ≤ q ∧ q ≤ 1}`), together with pairwise non-isomorphism and
   nontriviality sharpness.
2. **Universality of `ℚ`**:
   `PaperLib.Order.LinearOrder.CantorIsomorphism.countableLinearOrder_embeds_rat` embeds every
   countable linear order into `ℚ` (and into `WithBot ℚ`, `WithTop ℚ`, and
   `{q : ℚ // 0 < q ∧ q < 1}`).
3. **Dedekind Completeness Characterization of `ℝ`**:
   `PaperLib.Order.LinearOrder.CantorIsomorphism.uniqueOrderIsoOfDenseOrderIso`,
   `PaperLib.Order.LinearOrder.CantorIsomorphism.orderIso_real_eq_of_eqOn_dense`, and
   `dedekindComplete_separable_denseNoEndpoints_orderIso_real` (in
   `PaperLib.Order.LinearOrder.CantorIsomorphism`).
4. **Scattered Linear Orders and Hausdorff Condensation**: closure under suborders, order duals,
   finite orders, well-orders, converse well-orders, and generalized lexicographic sums
   (`PaperLib.Order.LinearOrder.CantorIsomorphism.scattered_closed_under_lexSum`), together with
   density and subsingleton/nontriviality criteria for `PaperLib.Order.ScatteredCondensation α`.

## References

- G. Cantor, *Beiträge zur Begründung der transfiniten Mengenlehre*, Math. Ann. **46** (1895),
  doi:10.1007/bf02124929.
- F. Hausdorff, *Grundzüge einer Theorie der geordneten Mengen*, Math. Ann. **65** (1908),
  doi:10.1007/bf01451165.
- J. G. Rosenstein, *Linear Orderings*, Pure and Applied Mathematics **98**, Academic Press, 1982,
  doi:10.1016/s0079-8169(08)x6040-4.
- R. Fraïssé, *Theory of Relations*, Studies in Logic and the Foundations of Mathematics **118**,
  North-Holland, 1986.
- T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  doi:10.1007/3-540-44761-x, ISBN 978-3-540-44085-7.
-/

public section

namespace PaperLib.Order.LinearOrder.CantorIsomorphism

/-! ### Private auxiliary helpers for endpoint decompositions -/

private noncomputable def orderIsoWithBotGt {α : Type*} [LinearOrder α] [OrderBot α] :
    α ≃o WithBot {x : α // ⊥ < x} where
  toFun x :=
    if h : x = ⊥ then ⊥ else WithBot.some ⟨x, lt_of_le_of_ne bot_le (Ne.symm h)⟩
  invFun := WithBot.recBotCoe ⊥ Subtype.val
  left_inv x := by
    by_cases h : x = ⊥
    · simp [h]
    · simp [h]
  right_inv x := by
    cases x with
    | bot => simp
    | coe x =>
      have hne : x.val ≠ ⊥ := ne_of_gt x.property
      simp [hne]
  map_rel_iff' {x y} := by
    by_cases hx : x = ⊥ <;> by_cases hy : y = ⊥
    · simp [hx, hy]
    · simp [hx, hy]
    · have hgt : ⊥ < x := lt_of_le_of_ne bot_le (Ne.symm hx)
      simp [hx, hy, not_le_of_gt hgt]
    · simp [hx, hy]

private noncomputable def orderIsoWithTopLt {α : Type*} [LinearOrder α] [OrderTop α] :
    α ≃o WithTop {x : α // x < ⊤} where
  toFun x :=
    if h : x = ⊤ then ⊤ else WithTop.some ⟨x, lt_of_le_of_ne le_top h⟩
  invFun := WithTop.recTopCoe ⊤ Subtype.val
  left_inv x := by
    by_cases h : x = ⊤
    · simp [h]
    · simp [h]
  right_inv x := by
    cases x with
    | top => simp
    | coe x =>
      have hne : x.val ≠ ⊤ := ne_of_lt x.property
      simp [hne]
  map_rel_iff' {x y} := by
    by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤
    · simp [hx, hy]
    · have hlt : y < ⊤ := lt_of_le_of_ne le_top hy
      simp [hx, hy, not_le_of_gt hlt]
    · simp [hx, hy]
    · simp [hx, hy]

private lemma bot_lt_top_of_nontrivial {α : Type*} [LinearOrder α] [OrderBot α] [OrderTop α]
    [Nontrivial α] : (⊥ : α) < ⊤ := by
  let _ : BoundedOrder α := {}
  exact bot_lt_top

private noncomputable def orderIsoWithBotWithTopIoo {α : Type*} [LinearOrder α] [OrderBot α]
    [OrderTop α] [Nontrivial α] :
    α ≃o WithBot (WithTop {x : α // ⊥ < x ∧ x < ⊤}) := by
  let e₁ : α ≃o WithBot {x : α // ⊥ < x} := orderIsoWithBotGt
  let _ : OrderTop {x : α // ⊥ < x} :=
    { top := ⟨⊤, bot_lt_top_of_nontrivial⟩
      le_top := fun _ ↦ le_top }
  let e₂ : {x : α // ⊥ < x} ≃o WithTop {y : {x : α // ⊥ < x} // y < ⊤} :=
    orderIsoWithTopLt
  let e₃ : {y : {x : α // ⊥ < x} // y < ⊤} ≃o {x : α // ⊥ < x ∧ x < ⊤} :=
    { toFun := fun z ↦ ⟨z.val.val, z.val.property, z.property⟩
      invFun := fun z ↦ ⟨⟨z.val, z.property.1⟩, z.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact e₁.trans (OrderIso.withBotCongr (e₂.trans (OrderIso.withTopCongr e₃)))

private lemma denseNoEndpoints_gtBot {α : Type*} [LinearOrder α] [OrderBot α]
    [DenselyOrdered α] [NoMaxOrder α] :
    Nonempty {x : α // ⊥ < x} ∧ DenselyOrdered {x : α // ⊥ < x} ∧
      NoMinOrder {x : α // ⊥ < x} ∧ NoMaxOrder {x : α // ⊥ < x} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_gt (⊥ : α)
    exact ⟨⟨x, hx⟩⟩
  · refine ⟨fun x y hxy ↦ ?_⟩
    obtain ⟨z, hxz, hzy⟩ := exists_between (Subtype.coe_lt_coe.mpr hxy)
    exact ⟨⟨z, x.property.trans hxz⟩, Subtype.coe_lt_coe.mp hxz, Subtype.coe_lt_coe.mp hzy⟩
  · refine ⟨fun x ↦ ?_⟩
    obtain ⟨z, hbz, hzx⟩ := exists_between x.property
    exact ⟨⟨z, hbz⟩, Subtype.coe_lt_coe.mp hzx⟩
  · refine ⟨fun x ↦ ?_⟩
    obtain ⟨z, hxz⟩ := exists_gt x.val
    exact ⟨⟨z, x.property.trans hxz⟩, Subtype.coe_lt_coe.mp hxz⟩

private lemma denseNoEndpoints_ltTop {α : Type*} [LinearOrder α] [OrderTop α]
    [DenselyOrdered α] [NoMinOrder α] :
    Nonempty {x : α // x < ⊤} ∧ DenselyOrdered {x : α // x < ⊤} ∧
      NoMinOrder {x : α // x < ⊤} ∧ NoMaxOrder {x : α // x < ⊤} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_lt (⊤ : α)
    exact ⟨⟨x, hx⟩⟩
  · refine ⟨fun x y hxy ↦ ?_⟩
    obtain ⟨z, hxz, hzy⟩ := exists_between (Subtype.coe_lt_coe.mpr hxy)
    exact ⟨⟨z, hzy.trans y.property⟩, Subtype.coe_lt_coe.mp hxz, Subtype.coe_lt_coe.mp hzy⟩
  · refine ⟨fun x ↦ ?_⟩
    obtain ⟨z, hzx⟩ := exists_lt x.val
    exact ⟨⟨z, hzx.trans x.property⟩, Subtype.coe_lt_coe.mp hzx⟩
  · refine ⟨fun x ↦ ?_⟩
    obtain ⟨z, hxz, hzt⟩ := exists_between x.property
    exact ⟨⟨z, hzt⟩, Subtype.coe_lt_coe.mp hxz⟩

private lemma denseNoEndpoints_IooBotTop {α : Type*} [LinearOrder α] [OrderBot α] [OrderTop α]
    [Nontrivial α] [DenselyOrdered α] :
    Nonempty {x : α // ⊥ < x ∧ x < ⊤} ∧ DenselyOrdered {x : α // ⊥ < x ∧ x < ⊤} ∧
      NoMinOrder {x : α // ⊥ < x ∧ x < ⊤} ∧ NoMaxOrder {x : α // ⊥ < x ∧ x < ⊤} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨z, hbz, hzt⟩ := exists_between (bot_lt_top_of_nontrivial (α := α))
    exact ⟨⟨z, hbz, hzt⟩⟩
  · refine ⟨fun x y hxy ↦ ?_⟩
    obtain ⟨z, hxz, hzy⟩ := exists_between (Subtype.coe_lt_coe.mpr hxy)
    exact ⟨⟨z, x.property.1.trans hxz, hzy.trans y.property.2⟩,
      Subtype.coe_lt_coe.mp hxz, Subtype.coe_lt_coe.mp hzy⟩
  · refine ⟨fun x ↦ ?_⟩
    obtain ⟨z, hbz, hzx⟩ := exists_between x.property.1
    exact ⟨⟨z, hbz, hzx.trans x.property.2⟩, Subtype.coe_lt_coe.mp hzx⟩
  · refine ⟨fun x ↦ ?_⟩
    obtain ⟨z, hxz, hzt⟩ := exists_between x.property.2
    exact ⟨⟨z, x.property.1.trans hxz, hzt⟩, Subtype.coe_lt_coe.mp hxz⟩

private noncomputable def extendDenseFun {α β : Type*} [LinearOrder α]
    [ConditionallyCompleteLinearOrder β] {s : Set α} {t : Set β} (e : ↥s ≃o ↥t) (x : α) : β :=
  sSup {y : β | ∃ a : ↥s, a.val < x ∧ (e a).val = y}

private lemma extendDenseFun_nonempty {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [NoMinOrder α] [ConditionallyCompleteLinearOrder β]
    {s : Set α} (hs : Dense s) {t : Set β} (e : ↥s ≃o ↥t) (x : α) :
    {y : β | ∃ a : ↥s, a.val < x ∧ (e a).val = y}.Nonempty := by
  obtain ⟨a, has, hax⟩ := hs.exists_lt x
  exact ⟨(e ⟨a, has⟩).val, ⟨a, has⟩, hax, rfl⟩

private lemma extendDenseFun_bddAbove {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [NoMaxOrder α] [ConditionallyCompleteLinearOrder β]
    {s : Set α} (hs : Dense s) {t : Set β} (e : ↥s ≃o ↥t) (x : α) :
    BddAbove {y : β | ∃ a : ↥s, a.val < x ∧ (e a).val = y} := by
  obtain ⟨b, hbs, hxb⟩ := hs.exists_gt x
  refine ⟨(e ⟨b, hbs⟩).val, ?_⟩
  rintro y ⟨a, hax, rfl⟩
  exact Subtype.coe_le_coe.mpr (e.monotone (Subtype.coe_le_coe.mp (hax.trans hxb).le))

private lemma extendDenseFun_apply_mem {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [NoMinOrder α] [NoMaxOrder α]
    [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β] [DenselyOrdered β]
    {s : Set α} (hs : Dense s) {t : Set β} (ht : Dense t) (e : ↥s ≃o ↥t) (a : ↥s) :
    extendDenseFun e a.val = (e a).val := by
  apply le_antisymm
  · refine csSup_le (extendDenseFun_nonempty hs e a.val) ?_
    rintro y ⟨a', ha'a, rfl⟩
    exact Subtype.coe_le_coe.mpr (e.monotone (Subtype.coe_le_coe.mp ha'a.le))
  · by_contra hlt
    push Not at hlt
    obtain ⟨z, hzt, hfz, hzea⟩ := ht.exists_between hlt
    let b : ↥s := e.symm ⟨z, hzt⟩
    have heb : (e b).val = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzt⟩)
    have hba : b < a := e.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (heb.symm ▸ hzea))
    have hz_le : z ≤ extendDenseFun e a.val :=
      le_csSup (extendDenseFun_bddAbove hs e a.val) ⟨b, Subtype.coe_lt_coe.mpr hba, heb⟩
    exact not_le_of_gt hfz hz_le

private lemma extendDenseFun_strictMono {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    [ConditionallyCompleteLinearOrder β]
    {s : Set α} (hs : Dense s) {t : Set β} (e : ↥s ≃o ↥t) :
    StrictMono (extendDenseFun e) := by
  intro x₁ x₂ hlt
  obtain ⟨a₁, ha₁s, hx₁a₁, ha₁x₂⟩ := hs.exists_between hlt
  obtain ⟨a₂, ha₂s, ha₁a₂, ha₂x₂⟩ := hs.exists_between ha₁x₂
  have h1 : extendDenseFun e x₁ ≤ (e ⟨a₁, ha₁s⟩).val := by
    refine csSup_le (extendDenseFun_nonempty hs e x₁) ?_
    rintro y ⟨a, hax₁, rfl⟩
    exact Subtype.coe_le_coe.mpr (e.monotone (Subtype.coe_le_coe.mp (hax₁.trans hx₁a₁).le))
  have h2 : (e ⟨a₁, ha₁s⟩).val < (e ⟨a₂, ha₂s⟩).val :=
    Subtype.coe_lt_coe.mpr (e.strictMono (Subtype.coe_lt_coe.mp ha₁a₂))
  have h3 : (e ⟨a₂, ha₂s⟩).val ≤ extendDenseFun e x₂ :=
    le_csSup (extendDenseFun_bddAbove hs e x₂) ⟨⟨a₂, ha₂s⟩, ha₂x₂, rfl⟩
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)

private lemma extendDenseFun_left_inv {α β : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [DenselyOrdered β] [NoMinOrder β] [NoMaxOrder β]
    {s : Set α} (hs : Dense s) {t : Set β} (ht : Dense t) (e : ↥s ≃o ↥t) (x : α) :
    extendDenseFun e.symm (extendDenseFun e x) = x := by
  let f := extendDenseFun e
  let g := extendDenseFun e.symm
  have hf_strict : StrictMono f := extendDenseFun_strictMono hs e
  have hg_strict : StrictMono g := extendDenseFun_strictMono ht e.symm
  rcases lt_trichotomy (g (f x)) x with hlt | heq | hgt
  · obtain ⟨a, has, hlt1, hlt2⟩ := hs.exists_between hlt
    have h1 : (e ⟨a, has⟩).val < f x := by
      rw [← extendDenseFun_apply_mem hs ht e ⟨a, has⟩]
      exact hf_strict hlt2
    have h2 : a < g (f x) := by
      have hg_eq : g (e ⟨a, has⟩).val = a := by
        simpa [g] using extendDenseFun_apply_mem ht hs e.symm (e ⟨a, has⟩)
      rw [← hg_eq]
      exact hg_strict h1
    exact (lt_asymm hlt1 h2).elim
  · exact heq
  · obtain ⟨a, has, hlt1, hlt2⟩ := hs.exists_between hgt
    have h1 : f x < (e ⟨a, has⟩).val := by
      rw [← extendDenseFun_apply_mem hs ht e ⟨a, has⟩]
      exact hf_strict hlt1
    have h2 : g (f x) < a := by
      have hg_eq : g (e ⟨a, has⟩).val = a := by
        simpa [g] using extendDenseFun_apply_mem ht hs e.symm (e ⟨a, has⟩)
      rw [← hg_eq]
      exact hg_strict h1
    exact (lt_asymm hlt2 h2).elim

private noncomputable def extendDenseOrderIso {α β : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [DenselyOrdered β] [NoMinOrder β] [NoMaxOrder β]
    {s : Set α} (hs : Dense s) {t : Set β} (ht : Dense t) (e : ↥s ≃o ↥t) :
    α ≃o β where
  toFun := extendDenseFun e
  invFun := extendDenseFun e.symm
  left_inv := extendDenseFun_left_inv hs ht e
  right_inv := extendDenseFun_left_inv ht hs e.symm
  map_rel_iff' := (extendDenseFun_strictMono hs e).le_iff_le

private lemma not_nonempty_orderIso_of_noMin_orderBot {α β : Type*}
    [LinearOrder α] [NoMinOrder α] [LinearOrder β] [OrderBot β] :
    ¬ Nonempty (α ≃o β) := by
  rintro ⟨e⟩
  obtain ⟨a, ha⟩ := exists_lt (e.symm (⊥ : β))
  exact not_lt_of_ge (bot_le : (⊥ : β) ≤ e a) (by simpa using e.strictMono ha)

private lemma not_nonempty_orderIso_of_noMax_orderTop {α β : Type*}
    [LinearOrder α] [NoMaxOrder α] [LinearOrder β] [OrderTop β] :
    ¬ Nonempty (α ≃o β) := by
  rintro ⟨e⟩
  obtain ⟨a, ha⟩ := exists_gt (e.symm (⊤ : β))
  exact not_lt_of_ge (le_top : e a ≤ (⊤ : β)) (by simpa using e.strictMono ha)

/-! ### Section 1: Cantor's Back-and-Forth Isomorphism Theorems -/

/-- **Cantor's isomorphism theorem (no endpoints)**: any two nonempty countable densely ordered
linear orders without minimum or maximum elements are order-isomorphic. -/
theorem cantor_countableDenseNoEndpoints_orderIso
    {α β : Type*} [LinearOrder α] [LinearOrder β]
    [Countable α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] [Nonempty α]
    [Countable β] [DenselyOrdered β] [NoMinOrder β] [NoMaxOrder β] [Nonempty β] :
    Nonempty (α ≃o β) :=
  Order.iso_of_countable_dense α β

/-- Every nonempty countable densely ordered linear order without endpoints is order-isomorphic
to `ℚ`. -/
theorem cantor_countableDenseNoEndpoints_orderIso_rat
    {α : Type*} [LinearOrder α]
    [Countable α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] [Nonempty α] :
    Nonempty (α ≃o ℚ) :=
  cantor_countableDenseNoEndpoints_orderIso

/-- Every countable densely ordered linear order with a minimum (`OrderBot`) and no maximum
(`NoMaxOrder`) is order-isomorphic to `WithBot ℚ`. -/
theorem cantor_countableDenseWithBotNoMax_orderIso_withBotRat
    {α : Type*} [LinearOrder α] [OrderBot α]
    [Countable α] [DenselyOrdered α] [NoMaxOrder α] :
    Nonempty (α ≃o WithBot ℚ) := by
  obtain ⟨hNe, hDense, hNoMin, hNoMax⟩ := denseNoEndpoints_gtBot (α := α)
  obtain ⟨e⟩ := cantor_countableDenseNoEndpoints_orderIso_rat (α := {x : α // ⊥ < x})
  exact ⟨orderIsoWithBotGt.trans (OrderIso.withBotCongr e)⟩

/-- Any two countable densely ordered linear orders with minimum and no maximum are
order-isomorphic. -/
theorem cantor_countableDenseWithBotNoMax_orderIso
    {α β : Type*} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
    [Countable α] [DenselyOrdered α] [NoMaxOrder α]
    [Countable β] [DenselyOrdered β] [NoMaxOrder β] :
    Nonempty (α ≃o β) := by
  obtain ⟨e₁⟩ := cantor_countableDenseWithBotNoMax_orderIso_withBotRat (α := α)
  obtain ⟨e₂⟩ := cantor_countableDenseWithBotNoMax_orderIso_withBotRat (α := β)
  exact ⟨e₁.trans e₂.symm⟩

/-- Every countable densely ordered linear order having a minimum element (`∃ m, IsMin m`) and no
maximum element is order-isomorphic to `WithBot ℚ`. -/
theorem cantor_countableDenseExistsMinNoMax_orderIso_withBotRat
    {α : Type*} [LinearOrder α] [Countable α] [DenselyOrdered α] [NoMaxOrder α]
    (hmin : ∃ m : α, IsMin m) :
    Nonempty (α ≃o WithBot ℚ) := by
  obtain ⟨m, hm⟩ := hmin
  let _ : OrderBot α := { bot := m, bot_le := fun x ↦ hm.isBot x }
  exact cantor_countableDenseWithBotNoMax_orderIso_withBotRat

/-- Every countable densely ordered linear order with no minimum (`NoMinOrder`) and a maximum
(`OrderTop`) is order-isomorphic to `WithTop ℚ`. -/
theorem cantor_countableDenseNoMinWithTop_orderIso_withTopRat
    {α : Type*} [LinearOrder α] [OrderTop α]
    [Countable α] [DenselyOrdered α] [NoMinOrder α] :
    Nonempty (α ≃o WithTop ℚ) := by
  obtain ⟨hNe, hDense, hNoMin, hNoMax⟩ := denseNoEndpoints_ltTop (α := α)
  obtain ⟨e⟩ := cantor_countableDenseNoEndpoints_orderIso_rat (α := {x : α // x < ⊤})
  exact ⟨orderIsoWithTopLt.trans (OrderIso.withTopCongr e)⟩

/-- Any two countable densely ordered linear orders with no minimum and a maximum are
order-isomorphic. -/
theorem cantor_countableDenseNoMinWithTop_orderIso
    {α β : Type*} [LinearOrder α] [OrderTop α] [LinearOrder β] [OrderTop β]
    [Countable α] [DenselyOrdered α] [NoMinOrder α]
    [Countable β] [DenselyOrdered β] [NoMinOrder β] :
    Nonempty (α ≃o β) := by
  obtain ⟨e₁⟩ := cantor_countableDenseNoMinWithTop_orderIso_withTopRat (α := α)
  obtain ⟨e₂⟩ := cantor_countableDenseNoMinWithTop_orderIso_withTopRat (α := β)
  exact ⟨e₁.trans e₂.symm⟩

/-- Every countable densely ordered linear order with no minimum element and a maximum element
(`∃ M, IsMax M`) is order-isomorphic to `WithTop ℚ`. -/
theorem cantor_countableDenseNoMinExistsMax_orderIso_withTopRat
    {α : Type*} [LinearOrder α] [Countable α] [DenselyOrdered α] [NoMinOrder α]
    (hmax : ∃ M : α, IsMax M) :
    Nonempty (α ≃o WithTop ℚ) := by
  obtain ⟨M, hM⟩ := hmax
  let _ : OrderTop α := { top := M, le_top := fun x ↦ hM.isTop x }
  exact cantor_countableDenseNoMinWithTop_orderIso_withTopRat

/-- Every nontrivial countable densely ordered linear order with both minimum (`OrderBot`) and
maximum (`OrderTop`) is order-isomorphic to `WithBot (WithTop ℚ)`. -/
theorem cantor_countableDenseBounded_orderIso_withBotWithTopRat
    {α : Type*} [LinearOrder α] [OrderBot α] [OrderTop α]
    [Nontrivial α] [Countable α] [DenselyOrdered α] :
    Nonempty (α ≃o WithBot (WithTop ℚ)) := by
  obtain ⟨hNe, hDense, hNoMin, hNoMax⟩ := denseNoEndpoints_IooBotTop (α := α)
  obtain ⟨e⟩ := cantor_countableDenseNoEndpoints_orderIso_rat (α := {x : α // ⊥ < x ∧ x < ⊤})
  exact ⟨orderIsoWithBotWithTopIoo.trans (OrderIso.withBotCongr (OrderIso.withTopCongr e))⟩

/-- Any two nontrivial countable densely ordered bounded linear orders are order-isomorphic. -/
theorem cantor_countableDenseBounded_orderIso
    {α β : Type*} [LinearOrder α] [OrderBot α] [OrderTop α] [Nontrivial α]
    [LinearOrder β] [OrderBot β] [OrderTop β] [Nontrivial β]
    [Countable α] [DenselyOrdered α] [Countable β] [DenselyOrdered β] :
    Nonempty (α ≃o β) := by
  obtain ⟨e₁⟩ := cantor_countableDenseBounded_orderIso_withBotWithTopRat (α := α)
  obtain ⟨e₂⟩ := cantor_countableDenseBounded_orderIso_withBotWithTopRat (α := β)
  exact ⟨e₁.trans e₂.symm⟩

/-- The canonical bounded countable dense linear order `WithBot (WithTop ℚ)` is order-isomorphic
to the closed rational unit interval `{q : ℚ // 0 ≤ q ∧ q ≤ 1}`. -/
theorem withBotWithTopRat_orderIso_unitRatIcc :
    Nonempty (WithBot (WithTop ℚ) ≃o {q : ℚ // 0 ≤ q ∧ q ≤ 1}) := by
  let _ : OrderBot {q : ℚ // 0 ≤ q ∧ q ≤ 1} :=
    { bot := ⟨0, le_rfl, zero_le_one⟩, bot_le := fun x ↦ x.property.1 }
  let _ : OrderTop {q : ℚ // 0 ≤ q ∧ q ≤ 1} :=
    { top := ⟨1, zero_le_one, le_rfl⟩, le_top := fun x ↦ x.property.2 }
  have : Nontrivial {q : ℚ // 0 ≤ q ∧ q ≤ 1} :=
    ⟨⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, by simp⟩⟩
  have : DenselyOrdered {q : ℚ // 0 ≤ q ∧ q ≤ 1} := ⟨fun x y hxy ↦ by
    obtain ⟨z, hxz, hzy⟩ := exists_between (Subtype.coe_lt_coe.mpr hxy)
    exact ⟨⟨z, x.property.1.trans hxz.le, hzy.le.trans y.property.2⟩,
      Subtype.coe_lt_coe.mp hxz, Subtype.coe_lt_coe.mp hzy⟩⟩
  obtain ⟨e⟩ :=
    cantor_countableDenseBounded_orderIso_withBotWithTopRat (α := {q : ℚ // 0 ≤ q ∧ q ≤ 1})
  exact ⟨e.symm⟩

/-- Every nontrivial countable densely ordered linear order with both minimum and maximum is
order-isomorphic to `{q : ℚ // 0 ≤ q ∧ q ≤ 1}`. -/
theorem cantor_countableDenseBounded_orderIso_unitRatIcc
    {α : Type*} [LinearOrder α] [OrderBot α] [OrderTop α]
    [Nontrivial α] [Countable α] [DenselyOrdered α] :
    Nonempty (α ≃o {q : ℚ // 0 ≤ q ∧ q ≤ 1}) := by
  obtain ⟨e₁⟩ := cantor_countableDenseBounded_orderIso_withBotWithTopRat (α := α)
  obtain ⟨e₂⟩ := withBotWithTopRat_orderIso_unitRatIcc
  exact ⟨e₁.trans e₂⟩

/-- Every nontrivial countable densely ordered linear order possessing both a minimum element and
a maximum element is order-isomorphic to `{q : ℚ // 0 ≤ q ∧ q ≤ 1}`. -/
theorem cantor_countableDenseExistsMinMax_orderIso_unitRatIcc
    {α : Type*} [LinearOrder α] [Nontrivial α] [Countable α] [DenselyOrdered α]
    (hmin : ∃ m : α, IsMin m) (hmax : ∃ M : α, IsMax M) :
    Nonempty (α ≃o {q : ℚ // 0 ≤ q ∧ q ≤ 1}) := by
  obtain ⟨m, hm⟩ := hmin
  obtain ⟨M, hM⟩ := hmax
  let _ : OrderBot α := { bot := m, bot_le := fun x ↦ hm.isBot x }
  let _ : OrderTop α := { top := M, le_top := fun x ↦ hM.isTop x }
  exact cantor_countableDenseBounded_orderIso_unitRatIcc

/-- **Unified four-way Cantor classification**: every nontrivial countable densely ordered linear
order is order-isomorphic to exactly one of the four canonical models `ℚ`, `WithBot ℚ`,
`WithTop ℚ`, or `WithBot (WithTop ℚ)`. -/
theorem cantor_countableDense_fourWayClassification
    {α : Type*} [LinearOrder α] [Countable α] [DenselyOrdered α] [Nontrivial α] :
    Nonempty (α ≃o ℚ) ∨ Nonempty (α ≃o WithBot ℚ) ∨
      Nonempty (α ≃o WithTop ℚ) ∨ Nonempty (α ≃o WithBot (WithTop ℚ)) := by
  by_cases hmin : ∃ m : α, IsMin m
  · obtain ⟨m, hm⟩ := hmin
    let _ : OrderBot α := { bot := m, bot_le := fun x ↦ hm.isBot x }
    by_cases hmax : ∃ M : α, IsMax M
    · obtain ⟨M, hM⟩ := hmax
      let _ : OrderTop α := { top := M, le_top := fun x ↦ hM.isTop x }
      exact Or.inr (Or.inr (Or.inr cantor_countableDenseBounded_orderIso_withBotWithTopRat))
    · have : NoMaxOrder α := ⟨fun x ↦ by
        by_contra h
        push Not at h
        exact hmax ⟨x, fun y _ ↦ h y⟩⟩
      exact Or.inr (Or.inl cantor_countableDenseWithBotNoMax_orderIso_withBotRat)
  · have : NoMinOrder α := ⟨fun x ↦ by
      by_contra h
      push Not at h
      exact hmin ⟨x, fun y _ ↦ h y⟩⟩
    by_cases hmax : ∃ M : α, IsMax M
    · obtain ⟨M, hM⟩ := hmax
      let _ : OrderTop α := { top := M, le_top := fun x ↦ hM.isTop x }
      exact Or.inr (Or.inr (Or.inl cantor_countableDenseNoMinWithTop_orderIso_withTopRat))
    · have : NoMaxOrder α := ⟨fun x ↦ by
        by_contra h
        push Not at h
        exact hmax ⟨x, fun y _ ↦ h y⟩⟩
      exact Or.inl cantor_countableDenseNoEndpoints_orderIso_rat

/-- `ℚ` and `WithBot ℚ` are not order-isomorphic. -/
theorem not_nonempty_rat_orderIso_withBotRat : ¬ Nonempty (ℚ ≃o WithBot ℚ) :=
  not_nonempty_orderIso_of_noMin_orderBot

/-- `ℚ` and `WithTop ℚ` are not order-isomorphic. -/
theorem not_nonempty_rat_orderIso_withTopRat : ¬ Nonempty (ℚ ≃o WithTop ℚ) :=
  not_nonempty_orderIso_of_noMax_orderTop

/-- `WithBot ℚ` and `WithTop ℚ` are not order-isomorphic. -/
theorem not_nonempty_withBotRat_orderIso_withTopRat : ¬ Nonempty (WithBot ℚ ≃o WithTop ℚ) := by
  rintro ⟨e⟩
  exact not_nonempty_orderIso_of_noMin_orderBot (α := WithTop ℚ) (β := WithBot ℚ) ⟨e.symm⟩

/-- `ℚ` and `WithBot (WithTop ℚ)` are not order-isomorphic. -/
theorem not_nonempty_rat_orderIso_withBotWithTopRat :
    ¬ Nonempty (ℚ ≃o WithBot (WithTop ℚ)) :=
  not_nonempty_orderIso_of_noMin_orderBot

/-- `WithBot ℚ` and `WithBot (WithTop ℚ)` are not order-isomorphic. -/
theorem not_nonempty_withBotRat_orderIso_withBotWithTopRat :
    ¬ Nonempty (WithBot ℚ ≃o WithBot (WithTop ℚ)) := by
  have : NoMaxOrder (WithBot ℚ) := ⟨fun x ↦ by
    cases x with
    | bot => exact ⟨(0 : ℚ), WithBot.bot_lt_coe 0⟩
    | coe q =>
      obtain ⟨r, hqr⟩ := exists_gt q
      exact ⟨(r : ℚ), WithBot.coe_lt_coe.mpr hqr⟩⟩
  exact not_nonempty_orderIso_of_noMax_orderTop

/-- `WithTop ℚ` and `WithBot (WithTop ℚ)` are not order-isomorphic. -/
theorem not_nonempty_withTopRat_orderIso_withBotWithTopRat :
    ¬ Nonempty (WithTop ℚ ≃o WithBot (WithTop ℚ)) := by
  have : NoMinOrder (WithTop ℚ) := ⟨fun x ↦ by
    cases x with
    | top => exact ⟨(0 : ℚ), WithTop.coe_lt_top 0⟩
    | coe q =>
      obtain ⟨r, hrq⟩ := exists_lt q
      exact ⟨(r : ℚ), WithTop.coe_lt_coe.mpr hrq⟩⟩
  exact not_nonempty_orderIso_of_noMin_orderBot

/-- Sharpness witness: the singleton `PUnit` is countable, densely ordered, and bounded, yet
isomorphic to none of the four nontrivial Cantor models. -/
theorem not_orderIso_punit_cantorModels :
    ¬ Nonempty (PUnit ≃o ℚ) ∧ ¬ Nonempty (PUnit ≃o WithBot ℚ) ∧
      ¬ Nonempty (PUnit ≃o WithTop ℚ) ∧ ¬ Nonempty (PUnit ≃o WithBot (WithTop ℚ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨e⟩
    exact zero_ne_one (e.symm.injective (Subsingleton.elim (e.symm 0) (e.symm 1)))
  · rintro ⟨e⟩
    exact WithBot.bot_ne_coe (e.symm.injective (Subsingleton.elim (e.symm ⊥) (e.symm (0 : ℚ))))
  · rintro ⟨e⟩
    exact WithTop.coe_ne_top (e.symm.injective (Subsingleton.elim (e.symm (0 : ℚ)) (e.symm ⊤)))
  · rintro ⟨e⟩
    exact WithBot.bot_ne_coe
      (e.symm.injective (Subsingleton.elim (e.symm ⊥) (e.symm (WithBot.some ⊤))))

/-! ### Section 2: Universality of `ℚ` for Countable Linear Orders -/

/-- **Cantor's universality theorem**: every countable linear order embeds into `ℚ`. -/
theorem countableLinearOrder_embeds_rat
    {α : Type*} [LinearOrder α] [Countable α] :
    Nonempty (α ↪o ℚ) :=
  Order.embedding_from_countable_to_dense α ℚ

/-- Every countable linear order embeds into `WithBot ℚ`. -/
theorem countableLinearOrder_embeds_withBotRat
    {α : Type*} [LinearOrder α] [Countable α] :
    Nonempty (α ↪o WithBot ℚ) := by
  obtain ⟨f⟩ := countableLinearOrder_embeds_rat (α := α)
  let emb : ℚ ↪o WithBot ℚ :=
    OrderEmbedding.ofStrictMono WithBot.some (fun _ _ h ↦ WithBot.coe_lt_coe.mpr h)
  exact ⟨f.trans emb⟩

/-- Every countable linear order embeds into `WithTop ℚ`. -/
theorem countableLinearOrder_embeds_withTopRat
    {α : Type*} [LinearOrder α] [Countable α] :
    Nonempty (α ↪o WithTop ℚ) := by
  obtain ⟨f⟩ := countableLinearOrder_embeds_rat (α := α)
  let emb : ℚ ↪o WithTop ℚ :=
    OrderEmbedding.ofStrictMono WithTop.some (fun _ _ h ↦ WithTop.coe_lt_coe.mpr h)
  exact ⟨f.trans emb⟩

/-- `ℚ` is order-isomorphic to the open rational unit interval `{q : ℚ // 0 < q ∧ q < 1}`. -/
theorem rat_orderIso_unitRatIoo :
    Nonempty (ℚ ≃o {q : ℚ // 0 < q ∧ q < 1}) := by
  have : Nonempty {q : ℚ // 0 < q ∧ q < 1} := ⟨⟨(1 : ℚ) / 2, by norm_num, by norm_num⟩⟩
  have : DenselyOrdered {q : ℚ // 0 < q ∧ q < 1} := ⟨fun x y hxy ↦ by
    obtain ⟨z, hxz, hzy⟩ := exists_between (Subtype.coe_lt_coe.mpr hxy)
    exact ⟨⟨z, x.property.1.trans hxz, hzy.trans y.property.2⟩,
      Subtype.coe_lt_coe.mp hxz, Subtype.coe_lt_coe.mp hzy⟩⟩
  have : NoMinOrder {q : ℚ // 0 < q ∧ q < 1} := ⟨fun x ↦ by
    obtain ⟨z, h0z, hzx⟩ := exists_between x.property.1
    exact ⟨⟨z, h0z, hzx.trans x.property.2⟩, Subtype.coe_lt_coe.mp hzx⟩⟩
  have : NoMaxOrder {q : ℚ // 0 < q ∧ q < 1} := ⟨fun x ↦ by
    obtain ⟨z, hxz, hz1⟩ := exists_between x.property.2
    exact ⟨⟨z, x.property.1.trans hxz, hz1⟩, Subtype.coe_lt_coe.mp hxz⟩⟩
  exact cantor_countableDenseNoEndpoints_orderIso

/-- Every countable linear order embeds into the open rational unit interval
`{q : ℚ // 0 < q ∧ q < 1}`. -/
theorem countableLinearOrder_embeds_unitRatIoo
    {α : Type*} [LinearOrder α] [Countable α] :
    Nonempty (α ↪o {q : ℚ // 0 < q ∧ q < 1}) := by
  obtain ⟨f⟩ := countableLinearOrder_embeds_rat (α := α)
  obtain ⟨e⟩ := rat_orderIso_unitRatIoo
  exact ⟨f.trans e.toOrderEmbedding⟩

/-! ### Section 3: Dedekind Completeness Characterization of `ℝ` -/

/-- **Unique extension over dense suborders**: if `α` and `β` are conditionally complete densely
ordered linear orders without endpoints, equipped with their order topologies, and `e : s ≃o t` is
an order isomorphism between dense subsets `s ⊆ α` and `t ⊆ β`, then there is a unique order
isomorphism `α ≃o β` extending `e`. -/
@[instance_reducible]
noncomputable def uniqueOrderIsoOfDenseOrderIso
    {α β : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [DenselyOrdered β] [NoMinOrder β] [NoMaxOrder β]
    {s : Set α} (hs : Dense s) {t : Set β} (ht : Dense t) (e : ↥s ≃o ↥t) :
    Unique {f : α ≃o β // ∀ x : s, f x = e x} where
  default :=
    ⟨extendDenseOrderIso hs ht e, fun x ↦ extendDenseFun_apply_mem hs ht e x⟩
  uniq := by
    have hle : ∀ (f₁ f₂ : α ≃o β), (∀ x : s, f₁ x = e x) → (∀ x : s, f₂ x = e x) →
        ∀ x : α, f₁ x ≤ f₂ x := by
      intro f₁ f₂ hf₁ hf₂ x
      by_contra hgt
      push Not at hgt
      obtain ⟨b, hbt, h1, h2⟩ := ht.exists_between hgt
      let a : ↥s := e.symm ⟨b, hbt⟩
      have hba : (e a).val = b := congrArg Subtype.val (e.apply_symm_apply ⟨b, hbt⟩)
      have hxa : x < a.val := f₂.lt_iff_lt.mp ((hf₂ a).trans hba ▸ h1)
      have hax : a.val < x := f₁.lt_iff_lt.mp ((hf₁ a).trans hba ▸ h2)
      exact lt_asymm hxa hax
    rintro ⟨f, hf⟩
    apply Subtype.ext
    ext x
    exact le_antisymm
      (hle f (extendDenseOrderIso hs ht e) hf (fun y ↦ extendDenseFun_apply_mem hs ht e y) x)
      (hle (extendDenseOrderIso hs ht e) f (fun y ↦ extendDenseFun_apply_mem hs ht e y) hf x)

/-- **Unique extension into `ℝ`**: given dense subsets `s ⊆ α` and `t ⊆ ℝ` and `e : s ≃o t`,
there is a unique order isomorphism `α ≃o ℝ` extending `e`. -/
@[instance_reducible]
noncomputable def uniqueOrderIsoRealOfDenseOrderIso
    {α : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    {s : Set α} (hs : Dense s) {t : Set ℝ} (ht : Dense t) (e : ↥s ≃o ↥t) :
    Unique {f : α ≃o ℝ // ∀ x : s, f x = e x} :=
  uniqueOrderIsoOfDenseOrderIso hs ht e

/-- The canonical order isomorphism produced by `uniqueOrderIsoOfDenseOrderIso` agrees with `e`
on `s`. -/
theorem uniqueOrderIsoOfDenseOrderIso_default_apply
    {α β : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [DenselyOrdered β] [NoMinOrder β] [NoMaxOrder β]
    {s : Set α} (hs : Dense s) {t : Set β} (ht : Dense t) (e : ↥s ≃o ↥t) (x : ↥s) :
    ((uniqueOrderIsoOfDenseOrderIso hs ht e).default : α ≃o β) x = e x :=
  (uniqueOrderIsoOfDenseOrderIso hs ht e).default.property x

/-- The canonical order isomorphism produced by `uniqueOrderIsoRealOfDenseOrderIso` agrees with
`e` on `s`. -/
theorem uniqueOrderIsoRealOfDenseOrderIso_default_apply
    {α : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    {s : Set α} (hs : Dense s) {t : Set ℝ} (ht : Dense t) (e : ↥s ≃o ↥t) (x : ↥s) :
    ((uniqueOrderIsoRealOfDenseOrderIso hs ht e).default : α ≃o ℝ) x = e x :=
  (uniqueOrderIsoRealOfDenseOrderIso hs ht e).default.property x

/-- **Rigidity of `OrderIso ℝ ℝ` over any dense subset**: two order automorphisms of `ℝ` that
agree on a dense subset `s ⊆ ℝ` are equal. -/
theorem orderIso_real_eq_of_eqOn_dense
    {s : Set ℝ} (hs : Dense s) {f g : ℝ ≃o ℝ} (hfg : ∀ x ∈ s, f x = g x) :
    f = g := by
  have hle : ∀ {f₁ f₂ : ℝ ≃o ℝ}, (∀ x ∈ s, f₁ x = f₂ x) → ∀ x : ℝ, f₁ x ≤ f₂ x := by
    intro f₁ f₂ h x
    by_contra hgt
    push Not at hgt
    have hlt' : x < f₂.symm (f₁ x) := by simpa using f₂.symm.strictMono hgt
    obtain ⟨a, has, h1, h2⟩ := hs.exists_between hlt'
    have hfa : f₁ a < f₁ x := by
      rw [h a has]
      simpa using f₂.strictMono h2
    exact lt_asymm (f₁.lt_iff_lt.mp hfa) h1
  ext x
  exact le_antisymm (hle hfg x) (hle (fun y hy ↦ (hfg y hy).symm) x)

/-- **Rigidity of `OrderIso ℝ ℝ` over `ℚ`**: an order automorphism of `ℝ` that fixes every
rational number is the identity. -/
theorem orderIso_real_eq_refl_of_rat
    {f : ℝ ≃o ℝ} (hf : ∀ q : ℚ, f (q : ℝ) = (q : ℝ)) :
    f = OrderIso.refl ℝ := by
  refine orderIso_real_eq_of_eqOn_dense Rat.denseRange_cast ?_
  rintro _ ⟨q, rfl⟩
  exact hf q

/-- **Dedekind completeness characterization of `ℝ`**: every nonempty conditionally complete,
separable (in its order topology), densely ordered linear order without endpoints is
order-isomorphic to `ℝ`. -/
theorem dedekindComplete_separable_denseNoEndpoints_orderIso_real
    {α : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [TopologicalSpace.SeparableSpace α] [DenselyOrdered α]
    [NoMinOrder α] [NoMaxOrder α] [Nonempty α] :
    Nonempty (α ≃o ℝ) := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense α
  have : Countable ↥s := hs_count.to_subtype
  have : Nonempty ↥s := by
    obtain ⟨x₀⟩ := ‹Nonempty α›
    obtain ⟨a, has, _⟩ := hs_dense.exists_gt x₀
    exact ⟨⟨a, has⟩⟩
  have : DenselyOrdered ↥s := ⟨fun x y hxy ↦ by
    obtain ⟨z, hzs, hxz, hzy⟩ := hs_dense.exists_between (Subtype.coe_lt_coe.mpr hxy)
    exact ⟨⟨z, hzs⟩, Subtype.coe_lt_coe.mp hxz, Subtype.coe_lt_coe.mp hzy⟩⟩
  have : NoMinOrder ↥s := ⟨fun x ↦ by
    obtain ⟨z, hzs, hzx⟩ := hs_dense.exists_lt x.val
    exact ⟨⟨z, hzs⟩, Subtype.coe_lt_coe.mp hzx⟩⟩
  have : NoMaxOrder ↥s := ⟨fun x ↦ by
    obtain ⟨z, hzs, hxz⟩ := hs_dense.exists_gt x.val
    exact ⟨⟨z, hzs⟩, Subtype.coe_lt_coe.mp hxz⟩⟩
  obtain ⟨e₁⟩ := cantor_countableDenseNoEndpoints_orderIso_rat (α := ↥s)
  let ratEmb : ℚ ↪o ℝ := OrderEmbedding.ofStrictMono (Rat.cast : ℚ → ℝ) Rat.cast_strictMono
  let e : ↥s ≃o ↥(Set.range (Rat.cast : ℚ → ℝ)) := e₁.trans ratEmb.orderIso
  exact ⟨(uniqueOrderIsoRealOfDenseOrderIso hs_dense Rat.denseRange_cast e).default.val⟩

/-- Any two nonempty conditionally complete, separable, densely ordered linear orders without
endpoints are order-isomorphic. -/
theorem dedekindComplete_separable_denseNoEndpoints_orderIso
    {α β : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [TopologicalSpace.SeparableSpace α] [DenselyOrdered α]
    [NoMinOrder α] [NoMaxOrder α] [Nonempty α]
    [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [TopologicalSpace.SeparableSpace β] [DenselyOrdered β]
    [NoMinOrder β] [NoMaxOrder β] [Nonempty β] :
    Nonempty (α ≃o β) := by
  obtain ⟨e₁⟩ := dedekindComplete_separable_denseNoEndpoints_orderIso_real (α := α)
  obtain ⟨e₂⟩ := dedekindComplete_separable_denseNoEndpoints_orderIso_real (α := β)
  exact ⟨e₁.trans e₂.symm⟩

/-! ### Section 4: Scattered Linear Orders & Hausdorff Condensation -/

/-- A linear order `α` is *scattered* if there exists no order embedding from `ℚ` into `α`
(reusing the canonical `PaperLib.Order.IsScattered` predicate). -/
@[expose]
def IsScatteredLinearOrder (α : Type*) [LinearOrder α] : Prop :=
  Order.IsScattered α

/-- Definitional expansion of `IsScatteredLinearOrder`. -/
theorem isScatteredLinearOrder_def (α : Type*) [LinearOrder α] :
    IsScatteredLinearOrder α ↔ ¬ Nonempty (ℚ ↪o α) :=
  Order.isScattered_iff.trans not_nonempty_iff.symm

/-- Bridge between `IsScatteredLinearOrder` and `PaperLib.Order.IsScattered`. -/
@[simp, grind =]
theorem isScatteredLinearOrder_iff {α : Type*} [LinearOrder α] :
    IsScatteredLinearOrder α ↔ Order.IsScattered α :=
  Iff.rfl

/-- Scatteredness pulls back along any order embedding. -/
theorem IsScatteredLinearOrder.of_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (hβ : IsScatteredLinearOrder β) (f : α ↪o β) : IsScatteredLinearOrder α :=
  Order.IsScattered.of_orderEmbedding (hβ := hβ) f

/-- Scatteredness is invariant under order isomorphism. -/
theorem isScatteredLinearOrder_congr {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) : IsScatteredLinearOrder α ↔ IsScatteredLinearOrder β :=
  Order.OrderIso.isScattered_iff e

/-- Every suborder (subtype) of a scattered linear order is scattered. -/
theorem scattered_subtype {α : Type*} [LinearOrder α]
    (hα : IsScatteredLinearOrder α) (s : Set α) : IsScatteredLinearOrder ↥s :=
  @Order.instIsScatteredSubtype α _ hα s

/-- The order dual of a scattered linear order is scattered. -/
theorem scattered_orderDual {α : Type*} [LinearOrder α]
    (hα : IsScatteredLinearOrder α) : IsScatteredLinearOrder αᵒᵈ :=
  Order.instIsScatteredOrderDual (hα := hα)

/-- A linear order is scattered if and only if its order dual is scattered. -/
theorem isScatteredLinearOrder_orderDual_iff {α : Type*} [LinearOrder α] :
    IsScatteredLinearOrder αᵒᵈ ↔ IsScatteredLinearOrder α :=
  ⟨fun h ↦ (Order.OrderIso.isScattered_iff (_root_.OrderIso.dualDual α)).mp
    (scattered_orderDual h), scattered_orderDual⟩

/-- Every finite linear order is scattered. -/
theorem scattered_of_finite {α : Type*} [LinearOrder α] [Finite α] :
    IsScatteredLinearOrder α :=
  Order.instIsScatteredOfFinite

/-- Every well-ordered linear order (`WellFoundedLT`) is scattered. -/
theorem scattered_of_wellFoundedLT {α : Type*} [LinearOrder α] [WellFoundedLT α] :
    IsScatteredLinearOrder α :=
  Order.instIsScatteredOfWellFoundedLT

/-- Every converse well-ordered linear order (`WellFoundedGT`) is scattered. -/
theorem scattered_of_wellFoundedGT {α : Type*} [LinearOrder α] [WellFoundedGT α] :
    IsScatteredLinearOrder α :=
  Order.instIsScatteredOfWellFoundedGT

/-- Scattered linear orders are closed under binary lexicographic sums `α ⊕ₗ β`. -/
theorem scattered_sumLex {α β : Type*} [LinearOrder α] [LinearOrder β]
    (hα : IsScatteredLinearOrder α) (hβ : IsScatteredLinearOrder β) :
    IsScatteredLinearOrder (α ⊕ₗ β) :=
  Order.instIsScatteredSumLex (hα := hα) (hβ := hβ)

/-- **Closure under generalized lexicographic sums**: if `I` is a scattered linear order and
each fiber `L i` is a scattered linear order, then the lexicographic sum `Σₗ i : I, L i` is
scattered. -/
theorem scattered_closed_under_lexSum {I : Type*} {L : I → Type*}
    [LinearOrder I] [∀ i, LinearOrder (L i)]
    (hI : IsScatteredLinearOrder I) (hL : ∀ i, IsScatteredLinearOrder (L i)) :
    IsScatteredLinearOrder (Σₗ i : I, L i) :=
  Order.instIsScatteredSigmaLex (hι := hI) (hα := hL)

/-- Hausdorff's scattered-interval equivalence relation on a linear order `α`: `x ≈ y` iff the
closed interval `[min x y, max x y]` is scattered. -/
@[expose]
def scatteredIntervalSetoid (α : Type*) [LinearOrder α] : Setoid α :=
  Order.scatteredCondensationSetoid α

/-- Definitional characterization of `scatteredIntervalSetoid` via closed intervals
`[min x y, max x y]`. -/
theorem scatteredIntervalSetoid_rel_iff {α : Type*} [LinearOrder α] {x y : α} :
    (scatteredIntervalSetoid α).r x y ↔ IsScatteredLinearOrder ↥(Set.Icc (min x y) (max x y)) :=
  Order.scatteredCondensationSetoid_rel.trans Order.scatteredIntervalRel_iff

/-- Characterization of `scatteredIntervalSetoid` via unordered closed intervals `Set.uIcc x y`. -/
theorem scatteredIntervalSetoid_rel_uIcc_iff {α : Type*} [LinearOrder α] {x y : α} :
    (scatteredIntervalSetoid α).r x y ↔ IsScatteredLinearOrder ↥(Set.uIcc x y) :=
  Order.scatteredCondensationSetoid_rel.trans Order.scatteredIntervalRel_iff

/-- Every equivalence class of `scatteredIntervalSetoid α` is order-convex (`Set.OrdConnected`). -/
theorem ordConnected_scatteredIntervalClass (α : Type*) [LinearOrder α] (x : α) :
    Set.OrdConnected {y : α | (scatteredIntervalSetoid α).r x y} := by
  have hset : {y : α | (scatteredIntervalSetoid α).r x y} =
      {y : α | Order.ScatteredIntervalRel α x y} := by
    ext y
    exact Order.scatteredCondensationSetoid_rel
  rw [hset]
  exact Order.ordConnected_scatteredIntervalRel α x

/-- The Hausdorff scattered condensation quotient `PaperLib.Order.ScatteredCondensation α` is
densely ordered. -/
theorem scatteredCondensation_denselyOrdered (α : Type*) [LinearOrder α] :
    DenselyOrdered (Order.ScatteredCondensation α) :=
  inferInstance

/-- The Hausdorff scattered condensation quotient is subsingleton if and only if `α` is
scattered. -/
theorem subsingleton_scatteredCondensation_iff {α : Type*} [LinearOrder α] :
    Subsingleton (Order.ScatteredCondensation α) ↔ IsScatteredLinearOrder α := by
  constructor
  · intro hsub
    refine ⟨⟨fun φ ↦ ?_⟩⟩
    have heq : Order.ScatteredCondensation.mk (φ 0) = Order.ScatteredCondensation.mk (φ 1) :=
      Subsingleton.elim _ _
    have hrel : Order.ScatteredIntervalRel α (φ 0) (φ 1) :=
      Order.ScatteredCondensation.mk_eq_mk_iff.mp heq
    have h01 : φ 0 < φ 1 := φ.strictMono zero_lt_one
    have hIcc : Order.IsScattered ↥(Set.Icc (φ 0) (φ 1)) :=
      (Order.scatteredIntervalRel_iff_Icc h01.le).mp hrel
    obtain ⟨e⟩ := rat_orderIso_unitRatIoo
    let ψ : {q : ℚ // 0 < q ∧ q < 1} ↪o ↥(Set.Icc (φ 0) (φ 1)) :=
      OrderEmbedding.ofStrictMono
        (fun q ↦ ⟨φ q.val, (φ.strictMono q.property.1).le, (φ.strictMono q.property.2).le⟩)
        (fun _ _ hlt ↦ Subtype.coe_lt_coe.mp (φ.strictMono (Subtype.coe_lt_coe.mpr hlt)))
    exact hIcc.isEmpty_rat_orderEmbedding.false (e.toOrderEmbedding.trans ψ)
  · intro hscat
    have : Order.IsScattered α := hscat
    refine ⟨fun c₁ c₂ ↦ Order.ScatteredCondensation.inductionOn₂ c₁ c₂ fun x y ↦ ?_⟩
    exact Order.ScatteredCondensation.mk_eq_mk_iff.mpr
      (Order.scatteredIntervalRel_iff.mpr inferInstance)

/-- The Hausdorff scattered condensation quotient is nontrivial if and only if `α` is not
scattered (and in that case it is a nontrivial densely ordered linear order). -/
theorem nontrivial_scatteredCondensation_iff {α : Type*} [LinearOrder α] :
    Nontrivial (Order.ScatteredCondensation α) ↔ ¬ IsScatteredLinearOrder α := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_scatteredCondensation_iff]

/-- Every fiber of Hausdorff's condensation quotient is nonempty. -/
theorem hausdorff_condensation_fiber_nonempty {α : Type*} [LinearOrder α]
    (c : Order.ScatteredCondensation α) : Nonempty c.Fiber :=
  inferInstance

/-- Every fiber of Hausdorff's condensation quotient is a scattered linear order. -/
theorem hausdorff_condensation_fiber_scattered {α : Type*} [LinearOrder α]
    (c : Order.ScatteredCondensation α) : IsScatteredLinearOrder c.Fiber :=
  Order.ScatteredCondensation.instIsScatteredFiber c

/-- **Hausdorff's condensation lexicographic sum decomposition**: every linear order `α` is
canonically order-isomorphic to the lexicographic sum of its nonempty scattered condensation
fibers over the densely ordered quotient `PaperLib.Order.ScatteredCondensation α`. -/
@[expose]
def hausdorffCondensationLexSumIso (α : Type*) [LinearOrder α] :
    α ≃o Σₗ c : Order.ScatteredCondensation α, c.Fiber :=
  Order.hausdorffDenseSumIso α

/-- Forward evaluation of `hausdorffCondensationLexSumIso`. -/
@[simp, grind =]
theorem hausdorffCondensationLexSumIso_apply {α : Type*} [LinearOrder α] (x : α) :
    hausdorffCondensationLexSumIso α x =
      toLex (⟨Order.ScatteredCondensation.mk x, ⟨x, rfl⟩⟩ :
        Σ c : Order.ScatteredCondensation α, c.Fiber) :=
  rfl

/-- Inverse evaluation of `hausdorffCondensationLexSumIso`. -/
@[simp, grind =]
theorem hausdorffCondensationLexSumIso_symm_apply {α : Type*} [LinearOrder α]
    (c : Order.ScatteredCondensation α) (x : c.Fiber) :
    (hausdorffCondensationLexSumIso α).symm (toLex ⟨c, x⟩) = x.val :=
  rfl

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive witness: `Empty` is scattered. -/
theorem isScatteredLinearOrder_empty : IsScatteredLinearOrder Empty :=
  Order.instIsScatteredOfFinite

/-- Positive witness: `Unit` is scattered. -/
theorem isScatteredLinearOrder_unit : IsScatteredLinearOrder Unit :=
  Order.instIsScatteredOfFinite

/-- Positive witness: `ℕ` is scattered. -/
theorem isScatteredLinearOrder_nat : IsScatteredLinearOrder ℕ :=
  Order.instIsScatteredNat

/-- Positive witness: `ℕᵒᵈ` is scattered. -/
theorem isScatteredLinearOrder_natDual : IsScatteredLinearOrder ℕᵒᵈ :=
  Order.instIsScatteredNatDual

/-- Positive witness: `ℤ` is scattered. -/
theorem isScatteredLinearOrder_int : IsScatteredLinearOrder ℤ :=
  Order.instIsScatteredInt

/-- Negative witness: `ℚ` is not scattered. -/
theorem not_isScatteredLinearOrder_rat : ¬ IsScatteredLinearOrder ℚ :=
  Order.not_isScattered_rat

/-- Negative witness: `ℝ` is not scattered. -/
theorem not_isScatteredLinearOrder_real : ¬ IsScatteredLinearOrder ℝ :=
  Order.not_isScattered_real

-- Non-vacuity witness for Cantor's isomorphism theorem: `ℚ ≃o ℚ` is nonempty.
example : Nonempty (ℚ ≃o ℚ) :=
  cantor_countableDenseNoEndpoints_orderIso (α := ℚ) (β := ℚ)

-- Non-vacuity witness for Dedekind's characterization of `ℝ`: `ℝ ≃o ℝ` is nonempty and
-- satisfies all hypotheses of `dedekindComplete_separable_denseNoEndpoints_orderIso_real`.
example : Nonempty (ℝ ≃o ℝ) :=
  dedekindComplete_separable_denseNoEndpoints_orderIso_real (α := ℝ)

end PaperLib.Order.LinearOrder.CantorIsomorphism
