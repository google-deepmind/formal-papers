module

public import PaperLib.Order.Interval.Biorder
public import Mathlib.Data.Quot

/-!
# Trace Quotients and Quotient Biorders

This module constructs the left and right trace quotients $A / {\sim^*}$ and $X / {\sim^{**}}$ of
an arbitrary heterogeneous binary relation $r : A \to X \to \mathrm{Prop}$ along with the induced
quotient relation $\widehat{r}$, proves preservation of the Ferrers biorder condition and all
strict and weak traces on equivalence classes, establishes antisymmetry and linearization of the
quotient weak traces, and provides concrete finite biorder and non-biorder separation witnesses.
All results are proved under standard Lean axioms.

## Main declarations

- `Order.LeftTraceQuotient`, `Order.RightTraceQuotient`, `Order.LeftTraceQuotient.lift`,
  `Order.RightTraceQuotient.lift`: trace quotient carriers $A / {\sim^*}$ and $X / {\sim^{**}}$
  together with quotient-equality characterizations (`Order.leftTraceQuotient_mk_eq_mk`,
  `Order.rightTraceQuotient_mk_eq_mk`) and direct function-lifting eliminators.
- `Order.quotientBiorder`: the lifted relation $\widehat{r}$ on
  `Order.LeftTraceQuotient r` and `Order.RightTraceQuotient r`, preserving the biorder condition
  (`Order.isBiorder_quotientBiorder_iff`, `Order.IsBiorder.quotientBiorder`), complements, and all
  strict and weak traces (`Order.leftTrace_quotientBiorder_mk`,
  `Order.rightTrace_quotientBiorder_mk`, `Order.weakLeftTrace_quotientBiorder_mk`,
  `Order.weakRightTrace_quotientBiorder_mk`).
- `Order.weakLeftTrace_quotientBiorder_antisymm`, `Order.weakRightTrace_quotientBiorder_antisymm`,
  `Order.IsBiorder.isLinearOrder_weakLeftTrace_quotientBiorder`,
  `Order.IsBiorder.isLinearOrder_weakRightTrace_quotientBiorder`,
  `Order.IsBiorder.isStrictTotalOrder_leftTrace_quotientBiorder`,
  `Order.IsBiorder.isStrictTotalOrder_rightTrace_quotientBiorder`: unconditional partial-order
  structure of weak traces on trace quotients and linearization when $r$ is a biorder.
- `Order.isBiorder_eq_iff_subsingleton`, `Order.not_isBiorder_eq_finTwo`,
  `Order.finThreeTwoBiorder`, `Order.isBiorder_finThreeTwoBiorder`,
  `Order.exists_ne_and_leftTraceEquiv_finThreeTwoBiorder`: trace characterizations of equality,
  concrete finite non-biorder witnesses on `Fin 2`, and a concrete biorder from `Fin 3` to `Fin 2`
  with non-singleton left-trace classes and nontrivial strict traces.

## References

* Asier Estevan Muguerza, *A new approach on distributed systems: orderings and
  representability*, arXiv:2306.16888 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Order

section QuotientBiorder

variable {A X : Type*}

/-- The left trace quotient $A / {\sim^*}$ of $A$ by `Order.leftTraceSetoid r`. -/
abbrev LeftTraceQuotient (r : A → X → Prop) : Type _ := Quotient (leftTraceSetoid r)

/-- The right trace quotient $X / {\sim^{**}}$ of $X$ by `Order.rightTraceSetoid r`. -/
abbrev RightTraceQuotient (r : A → X → Prop) : Type _ := Quotient (rightTraceSetoid r)

/-- Two left-trace quotient classes `⟦a⟧` and `⟦b⟧` are equal if and only if $a \sim^* b$. -/
theorem leftTraceQuotient_mk_eq_mk {r : A → X → Prop} {a b : A} :
    (⟦a⟧ : LeftTraceQuotient r) = ⟦b⟧ ↔ leftTraceEquiv r a b :=
  Quotient.eq.trans leftTraceSetoid_rel

/-- Two right-trace quotient classes `⟦x⟧` and `⟦y⟧` are equal if and only if $x \sim^{**} y$. -/
theorem rightTraceQuotient_mk_eq_mk {r : A → X → Prop} {x y : X} :
    (⟦x⟧ : RightTraceQuotient r) = ⟦y⟧ ↔ rightTraceEquiv r x y :=
  Quotient.eq.trans rightTraceSetoid_rel

/-- Lift a map $f : A \to \beta$ respecting `Order.leftTraceEquiv r` to
`Order.LeftTraceQuotient r`. -/
def LeftTraceQuotient.lift {β : Type*} {r : A → X → Prop} (f : A → β)
    (hf : ∀ a b : A, leftTraceEquiv r a b → f a = f b) : LeftTraceQuotient r → β :=
  Quotient.lift f fun a b hab ↦ hf a b (leftTraceSetoid_rel.mp hab)

/-- Definitional equality expanding `Order.LeftTraceQuotient.lift`. -/
theorem LeftTraceQuotient.lift_def {β : Type*} {r : A → X → Prop} (f : A → β)
    (hf : ∀ a b : A, leftTraceEquiv r a b → f a = f b) :
    LeftTraceQuotient.lift f hf =
      Quotient.lift f (fun a b hab ↦ hf a b (leftTraceSetoid_rel.mp hab)) := by
  ext q; rfl

/-- Evaluation of `Order.LeftTraceQuotient.lift` on an equivalence class `⟦a⟧`. -/
@[simp, grind =] theorem LeftTraceQuotient.lift_mk {β : Type*} {r : A → X → Prop} (f : A → β)
    (hf : ∀ a b : A, leftTraceEquiv r a b → f a = f b) (a : A) :
    LeftTraceQuotient.lift f hf ⟦a⟧ = f a :=
  congrFun (LeftTraceQuotient.lift_def f hf) ⟦a⟧

/-- Lift a map $g : X \to \beta$ respecting `Order.rightTraceEquiv r` to
`Order.RightTraceQuotient r`. -/
def RightTraceQuotient.lift {β : Type*} {r : A → X → Prop} (g : X → β)
    (hg : ∀ x y : X, rightTraceEquiv r x y → g x = g y) : RightTraceQuotient r → β :=
  Quotient.lift g fun x y hxy ↦ hg x y (rightTraceSetoid_rel.mp hxy)

/-- Definitional equality expanding `Order.RightTraceQuotient.lift`. -/
theorem RightTraceQuotient.lift_def {β : Type*} {r : A → X → Prop} (g : X → β)
    (hg : ∀ x y : X, rightTraceEquiv r x y → g x = g y) :
    RightTraceQuotient.lift g hg =
      Quotient.lift g (fun x y hxy ↦ hg x y (rightTraceSetoid_rel.mp hxy)) := by
  ext q; rfl

/-- Evaluation of `Order.RightTraceQuotient.lift` on an equivalence class `⟦x⟧`. -/
@[simp, grind =] theorem RightTraceQuotient.lift_mk {β : Type*} {r : A → X → Prop} (g : X → β)
    (hg : ∀ x y : X, rightTraceEquiv r x y → g x = g y) (x : X) :
    RightTraceQuotient.lift g hg ⟦x⟧ = g x :=
  congrFun (RightTraceQuotient.lift_def g hg) ⟦x⟧

/-- The quotient relation $\widehat{r}$ on $A / {\sim^*} \times X / {\sim^{**}}$ lifted from
$r : A \to X \to \mathrm{Prop}$ via `Order.r_iff_of_leftTraceEquiv_of_rightTraceEquiv`. -/
def quotientBiorder (r : A → X → Prop) : LeftTraceQuotient r → RightTraceQuotient r → Prop :=
  Quotient.lift₂ r fun _ _ _ _ ha hx ↦
    propext (r_iff_of_leftTraceEquiv_of_rightTraceEquiv
      (leftTraceSetoid_rel.mp ha) (rightTraceSetoid_rel.mp hx))

/-- Definitional equality expanding `Order.quotientBiorder`. -/
theorem quotientBiorder_def (r : A → X → Prop) :
    quotientBiorder r = Quotient.lift₂ r (fun _ _ _ _ ha hx ↦
      propext (r_iff_of_leftTraceEquiv_of_rightTraceEquiv
        (leftTraceSetoid_rel.mp ha) (rightTraceSetoid_rel.mp hx))) := by
  ext qa qx; rfl

/-- Evaluation of `Order.quotientBiorder` on equivalence-class representatives `⟦a⟧` and `⟦x⟧`. -/
@[simp, grind =] theorem quotientBiorder_mk (r : A → X → Prop) (a : A) (x : X) :
    quotientBiorder r ⟦a⟧ ⟦x⟧ ↔ r a x := Iff.rfl

/-- `Order.quotientBiorder r` is a biorder if and only if $r$ is a biorder. -/
@[simp, grind =] theorem isBiorder_quotientBiorder_iff {r : A → X → Prop} :
    IsBiorder (quotientBiorder r) ↔ IsBiorder r :=
  (isBiorder_comap_iff Quotient.mk_surjective Quotient.mk_surjective).symm

/-- If $r$ is a biorder, its quotient relation `Order.quotientBiorder r` is a biorder. -/
theorem IsBiorder.quotientBiorder {r : A → X → Prop} (hr : IsBiorder r) :
    IsBiorder (Order.quotientBiorder r) := isBiorder_quotientBiorder_iff.mpr hr

/-- The transposed dual complement of `Order.quotientBiorder r` on classes `⟦x⟧, ⟦a⟧` coincides
with `Order.biorderDualCompl r x a`. -/
@[grind =] theorem biorderDualCompl_quotientBiorder_mk {r : A → X → Prop} {x : X} {a : A} :
    biorderDualCompl (quotientBiorder r) ⟦x⟧ ⟦a⟧ ↔ biorderDualCompl r x a := by
  rw [biorderDualCompl_iff, biorderDualCompl_iff, quotientBiorder_mk]

/-- The direct complement of `Order.quotientBiorder r` on classes `⟦a⟧, ⟦x⟧` coincides with
`Order.biorderCompl r a x`. -/
@[grind =] theorem biorderCompl_quotientBiorder_mk {r : A → X → Prop} {a : A} {x : X} :
    biorderCompl (quotientBiorder r) ⟦a⟧ ⟦x⟧ ↔ biorderCompl r a x := by
  rw [biorderCompl_iff, biorderCompl_iff, quotientBiorder_mk]

/-- The strict left trace of `Order.quotientBiorder r` on classes `⟦a⟧, ⟦b⟧` coincides with
`Order.leftTrace r a b`. -/
@[simp, grind =] theorem leftTrace_quotientBiorder_mk {r : A → X → Prop} {a b : A} :
    leftTrace (quotientBiorder r) ⟦a⟧ ⟦b⟧ ↔ leftTrace r a b := by
  rw [leftTrace_iff, leftTrace_iff, Quotient.exists]; rfl

/-- The strict right trace of `Order.quotientBiorder r` on classes `⟦x⟧, ⟦y⟧` coincides with
`Order.rightTrace r x y`. -/
@[simp, grind =] theorem rightTrace_quotientBiorder_mk {r : A → X → Prop} {x y : X} :
    rightTrace (quotientBiorder r) ⟦x⟧ ⟦y⟧ ↔ rightTrace r x y := by
  rw [rightTrace_iff, rightTrace_iff, Quotient.exists]; rfl

/-- The weak left trace of `Order.quotientBiorder r` on classes `⟦a⟧, ⟦b⟧` coincides with
`Order.weakLeftTrace r a b`. -/
@[simp, grind =] theorem weakLeftTrace_quotientBiorder_mk {r : A → X → Prop} {a b : A} :
    weakLeftTrace (quotientBiorder r) ⟦a⟧ ⟦b⟧ ↔ weakLeftTrace r a b := by
  rw [weakLeftTrace_iff, weakLeftTrace_iff]
  exact not_congr leftTrace_quotientBiorder_mk

/-- The weak right trace of `Order.quotientBiorder r` on classes `⟦x⟧, ⟦y⟧` coincides with
`Order.weakRightTrace r x y`. -/
@[simp, grind =] theorem weakRightTrace_quotientBiorder_mk {r : A → X → Prop} {x y : X} :
    weakRightTrace (quotientBiorder r) ⟦x⟧ ⟦y⟧ ↔ weakRightTrace r x y := by
  rw [weakRightTrace_iff, weakRightTrace_iff]
  exact not_congr rightTrace_quotientBiorder_mk

/-- Left trace equivalence of `Order.quotientBiorder r` on classes `⟦a⟧, ⟦b⟧` coincides with
`Order.leftTraceEquiv r a b`. -/
@[simp, grind =] theorem leftTraceEquiv_quotientBiorder_mk {r : A → X → Prop} {a b : A} :
    leftTraceEquiv (quotientBiorder r) ⟦a⟧ ⟦b⟧ ↔ leftTraceEquiv r a b := by
  rw [leftTraceEquiv_iff, leftTraceEquiv_iff]
  exact and_congr weakLeftTrace_quotientBiorder_mk weakLeftTrace_quotientBiorder_mk

/-- Right trace equivalence of `Order.quotientBiorder r` on classes `⟦x⟧, ⟦y⟧` coincides with
`Order.rightTraceEquiv r x y`. -/
@[simp, grind =] theorem rightTraceEquiv_quotientBiorder_mk {r : A → X → Prop} {x y : X} :
    rightTraceEquiv (quotientBiorder r) ⟦x⟧ ⟦y⟧ ↔ rightTraceEquiv r x y := by
  rw [rightTraceEquiv_iff, rightTraceEquiv_iff]
  exact and_congr weakRightTrace_quotientBiorder_mk weakRightTrace_quotientBiorder_mk

/-- Antisymmetry of `Order.weakLeftTrace` on `Order.LeftTraceQuotient r`. -/
theorem weakLeftTrace_quotientBiorder_antisymm {r : A → X → Prop} {qa qb : LeftTraceQuotient r}
    (hab : weakLeftTrace (quotientBiorder r) qa qb)
    (hba : weakLeftTrace (quotientBiorder r) qb qa) : qa = qb := by
  induction qa using Quotient.ind; induction qb using Quotient.ind
  exact Quotient.sound (leftTraceSetoid_rel.mpr (leftTraceEquiv_iff.mpr
    ⟨weakLeftTrace_quotientBiorder_mk.mp hab, weakLeftTrace_quotientBiorder_mk.mp hba⟩))

/-- Antisymmetry of `Order.weakRightTrace` on `Order.RightTraceQuotient r`. -/
theorem weakRightTrace_quotientBiorder_antisymm {r : A → X → Prop} {qx qy : RightTraceQuotient r}
    (hxy : weakRightTrace (quotientBiorder r) qx qy)
    (hyx : weakRightTrace (quotientBiorder r) qy qx) : qx = qy := by
  induction qx using Quotient.ind; induction qy using Quotient.ind
  exact Quotient.sound (rightTraceSetoid_rel.mpr (rightTraceEquiv_iff.mpr
    ⟨weakRightTrace_quotientBiorder_mk.mp hxy, weakRightTrace_quotientBiorder_mk.mp hyx⟩))

/-- Left trace equivalence of `Order.quotientBiorder r` reduces to equality in
`Order.LeftTraceQuotient r`. -/
theorem leftTraceEquiv_quotientBiorder_iff_eq {r : A → X → Prop} {qa qb : LeftTraceQuotient r} :
    leftTraceEquiv (quotientBiorder r) qa qb ↔ qa = qb :=
  ⟨fun h ↦ weakLeftTrace_quotientBiorder_antisymm (leftTraceEquiv_iff.mp h).1
      (leftTraceEquiv_iff.mp h).2,
    fun h ↦ h ▸ leftTraceEquiv_refl (quotientBiorder r) qa⟩

/-- Right trace equivalence of `Order.quotientBiorder r` reduces to equality in
`Order.RightTraceQuotient r`. -/
theorem rightTraceEquiv_quotientBiorder_iff_eq {r : A → X → Prop} {qx qy : RightTraceQuotient r} :
    rightTraceEquiv (quotientBiorder r) qx qy ↔ qx = qy :=
  ⟨fun h ↦ weakRightTrace_quotientBiorder_antisymm (rightTraceEquiv_iff.mp h).1
      (rightTraceEquiv_iff.mp h).2,
    fun h ↦ h ▸ rightTraceEquiv_refl (quotientBiorder r) qx⟩

/-- For any relation $r$, `Order.weakLeftTrace (Order.quotientBiorder r)` is a partial order on
`Order.LeftTraceQuotient r`. -/
theorem isPartialOrder_weakLeftTrace_quotientBiorder (r : A → X → Prop) :
    IsPartialOrder (LeftTraceQuotient r) (weakLeftTrace (quotientBiorder r)) where
  toIsPreorder := isPreorder_weakLeftTrace _
  antisymm _ _ := weakLeftTrace_quotientBiorder_antisymm

/-- For any relation $r$, `Order.weakRightTrace (Order.quotientBiorder r)` is a partial order on
`Order.RightTraceQuotient r`. -/
theorem isPartialOrder_weakRightTrace_quotientBiorder (r : A → X → Prop) :
    IsPartialOrder (RightTraceQuotient r) (weakRightTrace (quotientBiorder r)) where
  toIsPreorder := isPreorder_weakRightTrace _
  antisymm _ _ := weakRightTrace_quotientBiorder_antisymm

/-- `IsPartialOrder` instance for `Order.weakLeftTrace (Order.quotientBiorder r)`. -/
instance instIsPartialOrderWeakLeftTraceQuotientBiorder (r : A → X → Prop) :
    IsPartialOrder (LeftTraceQuotient r) (weakLeftTrace (quotientBiorder r)) :=
  isPartialOrder_weakLeftTrace_quotientBiorder r

/-- `IsPartialOrder` instance for `Order.weakRightTrace (Order.quotientBiorder r)`. -/
instance instIsPartialOrderWeakRightTraceQuotientBiorder (r : A → X → Prop) :
    IsPartialOrder (RightTraceQuotient r) (weakRightTrace (quotientBiorder r)) :=
  isPartialOrder_weakRightTrace_quotientBiorder r

/-- For a biorder $r$, `Order.weakLeftTrace (Order.quotientBiorder r)` is a linear order on
`Order.LeftTraceQuotient r`. -/
theorem IsBiorder.isLinearOrder_weakLeftTrace_quotientBiorder {r : A → X → Prop}
    (hr : IsBiorder r) :
    IsLinearOrder (LeftTraceQuotient r) (weakLeftTrace (Order.quotientBiorder r)) :=
  have := hr.quotientBiorder.total_weakLeftTrace
  {}

/-- For a biorder $r$, `Order.weakRightTrace (Order.quotientBiorder r)` is a linear order on
`Order.RightTraceQuotient r`. -/
theorem IsBiorder.isLinearOrder_weakRightTrace_quotientBiorder {r : A → X → Prop}
    (hr : IsBiorder r) :
    IsLinearOrder (RightTraceQuotient r) (weakRightTrace (Order.quotientBiorder r)) :=
  have := hr.quotientBiorder.total_weakRightTrace
  {}

/-- For a biorder $r$, `Order.leftTrace (Order.quotientBiorder r)` is a strict total order on
`Order.LeftTraceQuotient r`. -/
theorem IsBiorder.isStrictTotalOrder_leftTrace_quotientBiorder {r : A → X → Prop}
    (hr : IsBiorder r) :
    IsStrictTotalOrder (LeftTraceQuotient r) (leftTrace (Order.quotientBiorder r)) where
  toIsStrictOrder := hr.quotientBiorder.isStrictOrder_leftTrace
  trichotomous _ _ hab hba :=
    weakLeftTrace_quotientBiorder_antisymm (weakLeftTrace_iff.mpr hba) (weakLeftTrace_iff.mpr hab)

/-- For a biorder $r$, `Order.rightTrace (Order.quotientBiorder r)` is a strict total order on
`Order.RightTraceQuotient r`. -/
theorem IsBiorder.isStrictTotalOrder_rightTrace_quotientBiorder {r : A → X → Prop}
    (hr : IsBiorder r) :
    IsStrictTotalOrder (RightTraceQuotient r) (rightTrace (Order.quotientBiorder r)) where
  toIsStrictOrder := hr.quotientBiorder.isStrictOrder_rightTrace
  trichotomous _ _ hxy hyx :=
    weakRightTrace_quotientBiorder_antisymm (weakRightTrace_iff.mpr hyx)
      (weakRightTrace_iff.mpr hxy)

end QuotientBiorder

section StructuralWitnesses

/-- For equality `(· = ·)` on any type $\alpha$, `Order.leftTrace` coincides with inequality
`(· ≠ ·)`. -/
@[simp, grind =] theorem leftTrace_eq_iff_ne {α : Type*} {a b : α} :
    leftTrace (· = · : α → α → Prop) a b ↔ a ≠ b := by
  rw [leftTrace_iff]
  exact ⟨fun ⟨_, haz, hbz⟩ h ↦ hbz (h.symm.trans haz),
    fun hne ↦ ⟨a, rfl, fun hba ↦ hne hba.symm⟩⟩

/-- For equality `(· = ·)` on any type $\alpha$, `Order.rightTrace` coincides with inequality
`(· ≠ ·)`. -/
@[simp, grind =] theorem rightTrace_eq_iff_ne {α : Type*} {x y : α} :
    rightTrace (· = · : α → α → Prop) x y ↔ x ≠ y := by
  rw [rightTrace_iff]
  exact ⟨fun ⟨_, hncx, hcy⟩ h ↦ hncx (hcy.trans h.symm), fun hne ↦ ⟨y, hne.symm, rfl⟩⟩

/-- For equality `(· = ·)` on any type $\alpha$, `Order.weakLeftTrace` coincides with equality
`(· = ·)`. -/
@[simp, grind =] theorem weakLeftTrace_eq_iff_eq {α : Type*} {a b : α} :
    weakLeftTrace (· = · : α → α → Prop) a b ↔ a = b := by
  rw [weakLeftTrace_iff, leftTrace_eq_iff_ne, Classical.not_not, eq_comm]

/-- For equality `(· = ·)` on any type $\alpha$, `Order.weakRightTrace` coincides with equality
`(· = ·)`. -/
@[simp, grind =] theorem weakRightTrace_eq_iff_eq {α : Type*} {x y : α} :
    weakRightTrace (· = · : α → α → Prop) x y ↔ x = y := by
  rw [weakRightTrace_iff, rightTrace_eq_iff_ne, Classical.not_not, eq_comm]

/-- For equality `(· = ·)` on any type $\alpha$, `Order.leftTraceEquiv` coincides with equality
`(· = ·)`. -/
@[simp, grind =] theorem leftTraceEquiv_eq_iff_eq {α : Type*} {a b : α} :
    leftTraceEquiv (· = · : α → α → Prop) a b ↔ a = b := by
  rw [leftTraceEquiv_iff, weakLeftTrace_eq_iff_eq, weakLeftTrace_eq_iff_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm⟩⟩

/-- For equality `(· = ·)` on any type $\alpha$, `Order.rightTraceEquiv` coincides with equality
`(· = ·)`. -/
@[simp, grind =] theorem rightTraceEquiv_eq_iff_eq {α : Type*} {x y : α} :
    rightTraceEquiv (· = · : α → α → Prop) x y ↔ x = y := by
  rw [rightTraceEquiv_iff, weakRightTrace_eq_iff_eq, weakRightTrace_eq_iff_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm⟩⟩

/-- Equality `(· = ·)` on $\alpha$ is a biorder if and only if $\alpha$ is a `Subsingleton`. -/
theorem isBiorder_eq_iff_subsingleton {α : Type*} :
    IsBiorder (· = · : α → α → Prop) ↔ Subsingleton α := by
  rw [isBiorder_iff]
  exact ⟨fun h ↦ ⟨fun a b ↦ (h (rfl : a = a) (rfl : b = b)).elim id Eq.symm⟩,
    fun h _ _ _ _ _ _ ↦ Or.inl (h.elim _ _)⟩

/-- Concrete non-biorder witness: equality `(· = ·)` on `Fin 2` fails the Ferrers condition. -/
theorem not_isBiorder_eq_finTwo : ¬ IsBiorder (· = · : Fin 2 → Fin 2 → Prop) := fun h ↦
  (isBiorder_iff.mp h (rfl : (0 : Fin 2) = 0) (rfl : (1 : Fin 2) = 1)).elim Fin.zero_ne_one
    (fun h10 ↦ Fin.zero_ne_one h10.symm)

/-- Concrete witness that `Order.weakLeftTrace` of `(· = ·)` on `Fin 2` is not total. -/
theorem not_total_weakLeftTrace_eq_finTwo :
    ¬ Std.Total (weakLeftTrace (· = · : Fin 2 → Fin 2 → Prop)) :=
  fun htot ↦ not_isBiorder_eq_finTwo (isBiorder_iff_total_weakLeftTrace.mpr htot)

/-- Concrete witness that `Order.weakRightTrace` of `(· = ·)` on `Fin 2` is not total. -/
theorem not_total_weakRightTrace_eq_finTwo :
    ¬ Std.Total (weakRightTrace (· = · : Fin 2 → Fin 2 → Prop)) :=
  fun htot ↦ not_isBiorder_eq_finTwo (isBiorder_iff_total_weakRightTrace.mpr htot)

/-- Concrete biorder from `Fin 3` to `Fin 2` defined by $a = 0 \vee x = 1$, identifying
$1, 2 \in \mathrm{Fin}\,3$ into a single two-element left-trace equivalence class while separating
$0$ from $\{1, 2\}$. -/
def finThreeTwoBiorder (a : Fin 3) (x : Fin 2) : Prop := a = 0 ∨ x = 1

/-- Definitional equality expanding `Order.finThreeTwoBiorder`. -/
theorem finThreeTwoBiorder_def (a : Fin 3) (x : Fin 2) :
    finThreeTwoBiorder a x = (a = 0 ∨ x = 1) := propext Iff.rfl

/-- Evaluation of `Order.finThreeTwoBiorder`. -/
@[simp, grind =] theorem finThreeTwoBiorder_iff {a : Fin 3} {x : Fin 2} :
    finThreeTwoBiorder a x ↔ a = 0 ∨ x = 1 := Iff.rfl

/-- `Order.finThreeTwoBiorder` is a biorder from `Fin 3` to `Fin 2`. -/
theorem isBiorder_finThreeTwoBiorder : IsBiorder finThreeTwoBiorder :=
  isBiorder_iff.mpr fun _ _ _ _ hax _ ↦ hax.imp Or.inl Or.inr

/-- Elements $1$ and $2$ of `Fin 3` are left-trace equivalent under `Order.finThreeTwoBiorder`. -/
theorem leftTraceEquiv_finThreeTwoBiorder_one_two : leftTraceEquiv finThreeTwoBiorder 1 2 :=
  leftTraceEquiv_iff_forall.mpr fun _ ↦
    ⟨fun h ↦ Or.inr (h.resolve_left (by decide)), fun h ↦ Or.inr (h.resolve_left (by decide))⟩

/-- Concrete witness that `Order.finThreeTwoBiorder` admits distinct left-trace equivalent
elements in `Fin 3`. -/
theorem exists_ne_and_leftTraceEquiv_finThreeTwoBiorder :
    ∃ a b : Fin 3, a ≠ b ∧ leftTraceEquiv finThreeTwoBiorder a b :=
  ⟨1, 2, by decide, leftTraceEquiv_finThreeTwoBiorder_one_two⟩

/-- Nontriviality of the strict left trace of `Order.finThreeTwoBiorder`: $0 \prec^* 1$. -/
theorem leftTrace_finThreeTwoBiorder_zero_one : leftTrace finThreeTwoBiorder 0 1 :=
  leftTrace_iff.mpr ⟨0, Or.inl rfl, fun h ↦ h.elim (by decide) (by decide)⟩

/-- Nontriviality of the strict right trace of `Order.finThreeTwoBiorder`: $0 \prec^{**} 1$. -/
theorem rightTrace_finThreeTwoBiorder_zero_one : rightTrace finThreeTwoBiorder 0 1 :=
  rightTrace_iff.mpr ⟨1, fun h ↦ h.elim (by decide) (by decide), Or.inr rfl⟩

end StructuralWitnesses

end Order
