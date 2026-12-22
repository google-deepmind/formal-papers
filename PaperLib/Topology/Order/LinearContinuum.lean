module

public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.RatLemmas

/-!
# Linear Continua, Haar--König Compactness, and the Lexicographic Unit Square

This module develops the intrinsic order-theoretic and topological theory of linear continua and
linearly ordered topological spaces (`OrderTopology`):

1. **Linear continua (`Order.IsLinearContinuum`)**: `Prop`-valued mixin class on a `LinearOrder`
   combining dense order (`DenselyOrdered`) and the least upper bound property for nonempty
   bounded-above subsets, together with greatest lower bounds, `OrderDual` symmetry, automatic
   synthesis from `[ConditionallyCompleteLinearOrder α] [DenselyOrdered α]`, invariance under
   order isomorphisms, and the lexicographic unit square `[0, 1] ×ₗ [0, 1]`
   (`TopologicalSpace.LexUnitSquare`).
2. **Interval compactness and conditional completeness**: on any linearly ordered topological
   space, `CompactIccSpace α` is equivalent (`OrderTopology.compactIccSpace_tfae`) to conditional
   least upper bounds and to conditional greatest lower bounds.
3. **Haar--König compactness theorem (1910)**: on any linearly ordered topological space (including
   empty orders without extra nonemptiness assumptions), `CompactSpace α` is equivalent
   (`OrderTopology.compactSpace_tfae`) to unconditional least upper bounds when nonempty,
   unconditional greatest lower bounds when nonempty, interval compactness combined with global
   extrema when nonempty, and existence of a compatible `CompleteLinearOrder α` structure when
   nonempty (`OrderTopology.exists_completeLinearOrder_of_compactSpace`).
4. **Munkres--Birkhoff connectedness theorem**: on any linearly ordered topological space,
   `PreconnectedSpace α` is equivalent (`OrderTopology.preconnectedSpace_tfae`) to
   `Order.IsLinearContinuum α`, to `DenselyOrdered α ∧ CompactIccSpace α`, and to preconnectedness
   of all order-connected subsets or all closed intervals, yielding
   `Order.IsLinearContinuum.isPreconnected_iff_ordConnected`.
5. **Lexicographic unit square and separation witnesses**: `TopologicalSpace.LexUnitSquare` is a
   nontrivial compact connected completely normal (`T5Space`) first-countable linear continuum that
   is neither separable, second-countable, nor metrizable, complemented by separation witnesses on
   `ℚ` (densely ordered without compact closed intervals) and `ℤ` (compact closed intervals without
   dense order).

## Main declarations

- `Order.IsLinearContinuum`, `Order.isLinearContinuum_iff`,
  `Order.IsLinearContinuum.exists_isGLB`, `OrderIso.isLinearContinuum_iff`: linear continua,
  greatest lower bounds, duality, and order-isomorphism invariance.
- `TopologicalSpace.LexUnitSquare`, `TopologicalSpace.LexUnitSquare.orderDualIso`: the
  lexicographic unit square `[0, 1] ×ₗ [0, 1]` with its order topology and order-reversing
  self-duality involution.
- `CompactIccSpace.exists_isLUB`, `CompactIccSpace.exists_isGLB`,
  `OrderTopology.compactIccSpace_of_forall_bddAbove_exists_isLUB`,
  `OrderTopology.compactIccSpace_of_forall_bddBelow_exists_isGLB`,
  `OrderTopology.compactIccSpace_tfae`: equivalence of compact closed intervals and conditional
  completeness.
- `OrderTopology.compactSpace_tfae`, `OrderTopology.compactSpace_iff_forall_exists_isLUB`,
  `OrderTopology.compactSpace_iff_forall_exists_isGLB`,
  `OrderTopology.exists_completeLinearOrder_of_compactSpace`: Haar--König compactness theorem.
- `Order.IsLinearContinuum.toCompactIccSpace`,
  `OrderTopology.isLinearContinuum_of_preconnectedSpace`,
  `OrderTopology.preconnectedSpace_tfae`, `OrderTopology.preconnectedSpace_iff_isLinearContinuum`,
  `Order.IsLinearContinuum.toPreconnectedSpace`,
  `OrderTopology.connectedSpace_iff_nonempty_and_isLinearContinuum`,
  `Order.IsLinearContinuum.isPreconnected_iff_ordConnected`: Munkres--Birkhoff connectedness
  theorem.
- `TopologicalSpace.LexUnitSquare.not_separableSpace`,
  `TopologicalSpace.LexUnitSquare.not_secondCountableTopology`,
  `TopologicalSpace.LexUnitSquare.not_metrizableSpace`, `Rat.not_isCompact_Icc_zero_one`,
  `Rat.not_compactIccSpace`,
  `Rat.not_isLinearContinuum`, `Rat.not_preconnectedSpace`, `Int.not_denselyOrdered_int`,
  `Int.not_isLinearContinuum`, `Int.not_preconnectedSpace`,
  `TopologicalSpace.exists_nontrivial_compact_connected_orderTopology_not_metrizableSpace`,
  `Order.exists_nontrivial_isLinearContinuum`, `Order.exists_nontrivial_not_isLinearContinuum`:
  separation and non-vacuity witnesses.

## References

* Sachin B Bhalekar, *Simple way to prove compactness of closed intervals in simply ordered set
  with order topology*, arXiv:1903.12390 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function OrderDual Set TopologicalSpace Topology

/-! ### Linear continua and the lexicographic unit square -/

namespace Order

/-- A linear order $\alpha$ is a *linear continuum* if it is densely ordered and every nonempty
subset of $\alpha$ that is bounded above admits a least upper bound in $\alpha$. -/
class IsLinearContinuum (α : Type*) [LinearOrder α] : Prop where
  /-- Between any two strictly ordered elements of $\alpha$ there lies a third element. -/
  denselyOrdered : DenselyOrdered α
  /-- Every nonempty bounded-above subset of $\alpha$ admits a least upper bound in $\alpha$. -/
  exists_isLUB : ∀ ⦃A : Set α⦄, A.Nonempty → BddAbove A → ∃ s : α, IsLUB A s

section Basic

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Unfolding characterization of `Order.IsLinearContinuum`. -/
@[simp, grind =]
theorem isLinearContinuum_iff :
    IsLinearContinuum α ↔
      DenselyOrdered α ∧ ∀ ⦃A : Set α⦄, A.Nonempty → BddAbove A → ∃ s : α, IsLUB A s :=
  ⟨fun ⟨hd, hl⟩ ↦ ⟨hd, hl⟩, fun ⟨hd, hl⟩ ↦ ⟨hd, hl⟩⟩

namespace IsLinearContinuum

/-- Every linear continuum is densely ordered. -/
instance (priority := 100) toDenselyOrdered [h : IsLinearContinuum α] :
    DenselyOrdered α :=
  h.denselyOrdered

/-- In a linear continuum, every nonempty subset that is bounded below admits a greatest lower
bound, obtained as the least upper bound of its set of lower bounds. -/
theorem exists_isGLB [IsLinearContinuum α] {A : Set α}
    (hne : A.Nonempty) (hbdd : BddBelow A) : ∃ i : α, IsGLB A i := by
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨i, hi⟩ := IsLinearContinuum.exists_isLUB (A := lowerBounds A) hbdd ⟨a₀, fun _ hb ↦ hb ha₀⟩
  exact ⟨i, isLUB_lowerBounds.mp hi⟩

end IsLinearContinuum

/-- Every densely ordered conditionally complete linear order is a linear continuum. -/
instance (priority := 100) instIsLinearContinuumOfConditionallyCompleteLinearOrder
    {γ : Type*} [ConditionallyCompleteLinearOrder γ] [DenselyOrdered γ] :
    IsLinearContinuum γ where
  denselyOrdered := inferInstance
  exists_isLUB _ hne hbdd := ⟨sSup _, isLUB_csSup hne hbdd⟩

/-- The dual linear order $\alpha^{\mathrm{op}}$ of a linear continuum $\alpha$ is a linear
continuum. -/
instance instIsLinearContinuumOrderDual [IsLinearContinuum α] : IsLinearContinuum αᵒᵈ where
  denselyOrdered := inferInstance
  exists_isLUB A hne hbdd := by
    obtain ⟨i, hi⟩ := IsLinearContinuum.exists_isGLB (α := α) (A := ofDual ⁻¹' A) hne hbdd
    exact ⟨toDual i, hi⟩

/-- Transport of `Order.IsLinearContinuum` along an order isomorphism. -/
theorem _root_.OrderIso.isLinearContinuum (e : α ≃o β) [IsLinearContinuum α] :
    IsLinearContinuum β where
  denselyOrdered :=
    ⟨fun x y hxy ↦ by
      obtain ⟨z, hxz, hzy⟩ := exists_between (e.symm.lt_iff_lt.2 hxy)
      exact ⟨e z, by simpa using e.lt_iff_lt.2 hxz, by simpa using e.lt_iff_lt.2 hzy⟩⟩
  exists_isLUB B hne hbdd := by
    obtain ⟨b₀, hb₀⟩ := hne
    obtain ⟨u₀, hu₀⟩ := hbdd
    have hpre_ne : (e ⁻¹' B).Nonempty := ⟨e.symm b₀, by simpa using hb₀⟩
    have hpre_bdd : BddAbove (e ⁻¹' B) :=
      ⟨e.symm u₀, fun a ha ↦ (e.le_symm_apply).2 (hu₀ ha)⟩
    obtain ⟨s, hs⟩ := IsLinearContinuum.exists_isLUB hpre_ne hpre_bdd
    refine ⟨e s, fun b hb ↦ ?_, fun u hu ↦ ?_⟩
    · exact (e.symm_apply_le).1 (hs.1 (by simpa using hb))
    · exact e.le_symm_apply.1 (hs.2 fun a ha ↦ e.le_symm_apply.2 (hu ha))

/-- Order isomorphisms preserve and reflect `Order.IsLinearContinuum`. -/
theorem _root_.OrderIso.isLinearContinuum_iff (e : α ≃o β) :
    IsLinearContinuum α ↔ IsLinearContinuum β :=
  ⟨fun _ ↦ e.isLinearContinuum, fun _ ↦ e.symm.isLinearContinuum⟩

end Basic

end Order

namespace TopologicalSpace

/-- The *lexicographic unit square* $[0, 1] \times_{\mathrm{lex}} [0, 1]$, defined as the
lexicographic product of two copies of `Set.Icc (0 : ℝ) 1` and equipped with its intrinsic order
topology. -/
def LexUnitSquare : Type := Set.Icc (0 : ℝ) 1 ×ₗ Set.Icc (0 : ℝ) 1

namespace LexUnitSquare

/-- Construct a point of `LexUnitSquare` from horizontal and vertical coordinates in $[0, 1]$. -/
def mk (x y : Set.Icc (0 : ℝ) 1) : LexUnitSquare := toLex (x, y)

/-- Definitional equation for `LexUnitSquare.mk`. -/
theorem mk_def (x y : Set.Icc (0 : ℝ) 1) : mk x y = toLex (x, y) := rfl

/-- First (horizontal) coordinate projection `LexUnitSquare → Set.Icc (0 : ℝ) 1`. -/
def fst (p : LexUnitSquare) : Set.Icc (0 : ℝ) 1 := (ofLex p).1

/-- Definitional equation for `LexUnitSquare.fst`. -/
theorem fst_def (p : LexUnitSquare) : p.fst = (ofLex p).1 := rfl

/-- Second (vertical) coordinate projection `LexUnitSquare → Set.Icc (0 : ℝ) 1`. -/
def snd (p : LexUnitSquare) : Set.Icc (0 : ℝ) 1 := (ofLex p).2

/-- Definitional equation for `LexUnitSquare.snd`. -/
theorem snd_def (p : LexUnitSquare) : p.snd = (ofLex p).2 := rfl

/-- The first coordinate of `LexUnitSquare.mk x y` is `x`. -/
@[simp, grind =]
theorem fst_mk (x y : Set.Icc (0 : ℝ) 1) : (mk x y).fst = x := rfl

/-- The second coordinate of `LexUnitSquare.mk x y` is `y`. -/
@[simp, grind =]
theorem snd_mk (x y : Set.Icc (0 : ℝ) 1) : (mk x y).snd = y := rfl

/-- Reconstructing a point of `LexUnitSquare` from its coordinates recovers the point. -/
@[simp, grind =]
theorem mk_fst_snd (p : LexUnitSquare) : mk p.fst p.snd = p := rfl

/-- Coordinatewise extensionality on `LexUnitSquare`. -/
@[ext]
theorem ext {p q : LexUnitSquare} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) : p = q :=
  Prod.ext h₁ h₂

/-- Lexicographic linear order on `LexUnitSquare`. -/
noncomputable instance instLinearOrder : LinearOrder LexUnitSquare :=
  inferInstanceAs (LinearOrder (Set.Icc (0 : ℝ) 1 ×ₗ Set.Icc (0 : ℝ) 1))

/-- Bounded order on `LexUnitSquare` with `⊥ = (0, 0)` and `⊤ = (1, 1)`. -/
noncomputable instance instBoundedOrder : BoundedOrder LexUnitSquare :=
  inferInstanceAs (BoundedOrder (Set.Icc (0 : ℝ) 1 ×ₗ Set.Icc (0 : ℝ) 1))

/-- `LexUnitSquare` is densely ordered. -/
instance instDenselyOrdered : DenselyOrdered LexUnitSquare :=
  inferInstanceAs (DenselyOrdered (Set.Icc (0 : ℝ) 1 ×ₗ Set.Icc (0 : ℝ) 1))

/-- Default element `⊥ = (0, 0)` on `LexUnitSquare`. -/
noncomputable instance instInhabited : Inhabited LexUnitSquare := ⟨⊥⟩

/-- `LexUnitSquare` is nontrivial (`(0, 0) ≠ (1, 1)`). -/
instance instNontrivial : Nontrivial LexUnitSquare :=
  ⟨⟨⊥, ⊤, fun h ↦ zero_ne_one <| congrArg (fun p : LexUnitSquare ↦ (p.fst : ℝ)) h⟩⟩

/-- Order topology on `LexUnitSquare` induced by its lexicographic linear order. -/
noncomputable instance instTopologicalSpace : TopologicalSpace LexUnitSquare :=
  Preorder.topology LexUnitSquare

/-- `LexUnitSquare` carries the order topology of its lexicographic order. -/
instance instOrderTopology : OrderTopology LexUnitSquare := ⟨rfl⟩

/-- Coordinate characterization of `≤` on `LexUnitSquare`. -/
@[simp, grind =]
theorem le_iff {p q : LexUnitSquare} :
    p ≤ q ↔ p.fst < q.fst ∨ p.fst = q.fst ∧ p.snd ≤ q.snd :=
  Prod.Lex.le_iff

/-- Coordinate characterization of `<` on `LexUnitSquare`. -/
@[simp, grind =]
theorem lt_iff {p q : LexUnitSquare} :
    p < q ↔ p.fst < q.fst ∨ p.fst = q.fst ∧ p.snd < q.snd :=
  Prod.Lex.lt_iff

/-- Definitional identity `⊥ = mk 0 0` in `LexUnitSquare`. -/
theorem bot_def : (⊥ : LexUnitSquare) = mk 0 0 := rfl

/-- Definitional identity `⊤ = mk 1 1` in `LexUnitSquare`. -/
theorem top_def : (⊤ : LexUnitSquare) = mk 1 1 := rfl

/-- The first coordinate of `⊥ : LexUnitSquare` is `0`. -/
@[simp, grind =]
theorem fst_bot : (⊥ : LexUnitSquare).fst = 0 := rfl

/-- The second coordinate of `⊥ : LexUnitSquare` is `0`. -/
@[simp, grind =]
theorem snd_bot : (⊥ : LexUnitSquare).snd = 0 := rfl

/-- The first coordinate of `⊤ : LexUnitSquare` is `1`. -/
@[simp, grind =]
theorem fst_top : (⊤ : LexUnitSquare).fst = 1 := rfl

/-- The second coordinate of `⊤ : LexUnitSquare` is `1`. -/
@[simp, grind =]
theorem snd_top : (⊤ : LexUnitSquare).snd = 1 := rfl

/-- The coordinatewise reflection $(x, y) \mapsto (1 - x, 1 - y)$ as an order isomorphism from
`LexUnitSquare` onto its order dual `LexUnitSquareᵒᵈ`. -/
noncomputable def orderDualIso : LexUnitSquare ≃o LexUnitSquareᵒᵈ where
  toFun p := toDual (mk (unitInterval.symm p.fst) (unitInterval.symm p.snd))
  invFun p := mk (unitInterval.symm (ofDual p).fst) (unitInterval.symm (ofDual p).snd)
  left_inv p := by ext <;> simp
  right_inv p := ofDual.injective (by ext <;> simp)
  map_rel_iff' {p q} := by
    change mk (unitInterval.symm q.fst) (unitInterval.symm q.snd) ≤
      mk (unitInterval.symm p.fst) (unitInterval.symm p.snd) ↔ p ≤ q
    rw [le_iff, le_iff]
    simp [eq_comm]

/-- Forward evaluation of `LexUnitSquare.orderDualIso`. -/
@[simp, grind =]
theorem orderDualIso_apply (p : LexUnitSquare) :
    orderDualIso p = toDual (mk (unitInterval.symm p.fst) (unitInterval.symm p.snd)) := rfl

/-- Inverse evaluation of `LexUnitSquare.orderDualIso`. -/
@[simp, grind =]
theorem orderDualIso_symm_apply (p : LexUnitSquareᵒᵈ) :
    orderDualIso.symm p =
      mk (unitInterval.symm (ofDual p).fst) (unitInterval.symm (ofDual p).snd) := rfl

end LexUnitSquare

end TopologicalSpace

/-! ### Complete linear order synthesis from unconditional suprema -/

section CompleteLinearOrderAux

/-- Construct a `CompleteLattice` on a `LinearOrder` from existence of least upper bounds for all
subsets, preserving `max` and `min` on binary operations. -/
@[instance_reducible]
private noncomputable def completeLatticeOfForallExistsIsLUB {α : Type*} [LinearOrder α]
    (h : ∀ S : Set α, ∃ s : α, IsLUB S s) : CompleteLattice α where
  __ := LinearOrder.toLattice
  top := (h univ).choose
  le_top x := (h univ).choose_spec.1 (mem_univ x)
  bot := (h ∅).choose
  bot_le x := (h ∅).choose_spec.2 (by simp)
  sSup S := (h S).choose
  isLUB_sSup S := (h S).choose_spec
  sInf S := (h (lowerBounds S)).choose
  isGLB_sInf S := isLUB_lowerBounds.mp (h (lowerBounds S)).choose_spec

/-- Construct a `CompleteLinearOrder` on a `LinearOrder` from existence of least upper bounds for
all subsets, preserving the underlying `LinearOrder`. -/
@[instance_reducible]
private noncomputable def completeLinearOrderOfForallExistsIsLUB {α : Type*} [LinearOrder α]
    (h : ∀ S : Set α, ∃ s : α, IsLUB S s) : CompleteLinearOrder α :=
  let : CompleteLattice α := completeLatticeOfForallExistsIsLUB h
  { ‹CompleteLattice α›, ‹LinearOrder α›, LinearOrder.toBiheytingAlgebra α with }

/-- Construct a `CompleteLinearOrder` on a nonempty closed interval `Set.Icc a b` from conditional
least upper bounds in `α`. -/
@[instance_reducible]
private noncomputable def completeLinearOrderIcc {α : Type*} [LinearOrder α]
    (hLUB : ∀ ⦃A : Set α⦄, A.Nonempty → BddAbove A → ∃ s : α, IsLUB A s)
    {a b : α} (hab : a ≤ b) : CompleteLinearOrder (Icc a b) :=
  completeLinearOrderOfForallExistsIsLUB fun S ↦ by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨⟨a, left_mem_Icc.2 hab⟩, by simp, fun x _ ↦ x.property.1⟩
    · obtain ⟨s, hs⟩ := hLUB (hS.image Subtype.val) ⟨b, fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property.2⟩
      obtain ⟨c, hc⟩ := hS
      have hs_mem : s ∈ Icc a b :=
        ⟨c.property.1.trans (hs.1 ⟨c, hc, rfl⟩), hs.2 fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property.2⟩
      exact ⟨⟨s, hs_mem⟩, .of_image Subtype.coe_le_coe hs⟩

end CompleteLinearOrderAux

/-! ### Compact closed intervals and conditional completeness -/

section CompactIcc

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]

/-- In a linearly ordered topological space with compact closed intervals, every nonempty subset
that is bounded above has a least upper bound. -/
theorem CompactIccSpace.exists_isLUB [CompactIccSpace α] {A : Set α}
    (hne : A.Nonempty) (hbdd : BddAbove A) : ∃ s : α, IsLUB A s := by
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨b₀, hb₀⟩ := hbdd
  have hle₀ : a₀ ≤ b₀ := hb₀ ha₀
  let P : Type _ := { p : α × α // p.1 ∈ A ∧ p.2 ∈ upperBounds A }
  let F : P → Set α := fun p ↦ Icc p.val.1 p.val.2
  have hclosed : ∀ p, IsClosed (F p) := fun _ ↦ isClosed_Icc
  obtain ⟨s, -, hsF⟩ := (isCompact_Icc (a := a₀) (b := b₀)).inter_iInter_nonempty F hclosed
    fun t ↦ by
      rcases t.eq_empty_or_nonempty with rfl | ht
      · exact ⟨a₀, ⟨le_rfl, hle₀⟩, by simp⟩
      · obtain ⟨pa, -, ha_eq⟩ := t.exists_mem_eq_sup' ht (fun p ↦ p.val.1)
        obtain ⟨pu, -, hu_eq⟩ := t.exists_mem_eq_inf' ht (fun p ↦ p.val.2)
        let x := max a₀ pa.val.1
        have hx_le_b₀ : x ≤ b₀ := max_le hle₀ (hb₀ pa.property.1)
        have hx_le_u : x ≤ pu.val.2 := max_le (pu.property.2 ha₀) (pu.property.2 pa.property.1)
        refine ⟨x, ⟨le_max_left _ _, hx_le_b₀⟩, mem_iInter₂.2 fun p hp ↦ ⟨?_, ?_⟩⟩
        · exact (Finset.le_sup' (fun q : P ↦ q.val.1) hp).trans (ha_eq.le.trans (le_max_right _ _))
        · exact (hx_le_u.trans hu_eq.symm.le).trans (Finset.inf'_le (fun q : P ↦ q.val.2) hp)
  exact ⟨s, fun a ha ↦ (mem_iInter.1 hsF ⟨(a, b₀), ha, hb₀⟩).1,
    fun u hu ↦ (mem_iInter.1 hsF ⟨(a₀, u), ha₀, hu⟩).2⟩

/-- In a linearly ordered topological space with compact closed intervals, every nonempty subset
that is bounded below has a greatest lower bound. -/
theorem CompactIccSpace.exists_isGLB [CompactIccSpace α] {A : Set α}
    (hne : A.Nonempty) (hbdd : BddBelow A) : ∃ i : α, IsGLB A i := by
  obtain ⟨s, hs⟩ := CompactIccSpace.exists_isLUB (α := αᵒᵈ) (A := ofDual ⁻¹' A) hne hbdd
  exact ⟨ofDual s, hs⟩

/-- If every nonempty bounded-above subset of a linearly ordered topological space has a least
upper bound, then every closed interval `Set.Icc a b` is compact (`CompactIccSpace α`). -/
theorem OrderTopology.compactIccSpace_of_forall_bddAbove_exists_isLUB
    (hLUB : ∀ ⦃A : Set α⦄, A.Nonempty → BddAbove A → ∃ s : α, IsLUB A s) :
    CompactIccSpace α := by
  refine CompactIccSpace.mk' fun {a b} hab ↦ ?_
  rw [isCompact_iff_compactSpace]
  let instCLO : CompleteLinearOrder (Icc a b) := completeLinearOrderIcc hLUB hab
  exact @compactSpace_of_completeLinearOrder (Icc a b) instCLO _ orderTopology_of_ordConnected

/-- If every nonempty bounded-below subset of a linearly ordered topological space has a greatest
lower bound, then every closed interval `Set.Icc a b` is compact (`CompactIccSpace α`). -/
theorem OrderTopology.compactIccSpace_of_forall_bddBelow_exists_isGLB
    (hGLB : ∀ ⦃A : Set α⦄, A.Nonempty → BddBelow A → ∃ i : α, IsGLB A i) :
    CompactIccSpace α := by
  refine OrderTopology.compactIccSpace_of_forall_bddAbove_exists_isLUB fun A hne hbdd ↦ ?_
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨s, hs⟩ := hGLB hbdd ⟨a₀, fun _ hu ↦ hu ha₀⟩
  exact ⟨s, isGLB_upperBounds.mp hs⟩

variable (α) in
/-- Four-way equivalence between interval compactness and conditional completeness on a linearly
ordered topological space:
1. `CompactIccSpace α`;
2. Every nonempty bounded-above subset of `α` has a least upper bound;
3. Every nonempty bounded-below subset of `α` has a greatest lower bound;
4. Every closed interval `Set.Icc a b` is compact. -/
theorem OrderTopology.compactIccSpace_tfae :
    List.TFAE [
      CompactIccSpace α,
      ∀ A : Set α, A.Nonempty → BddAbove A → ∃ s : α, IsLUB A s,
      ∀ A : Set α, A.Nonempty → BddBelow A → ∃ i : α, IsGLB A i,
      ∀ a b : α, IsCompact (Icc a b) ] := by
  tfae_have 1 → 2 := fun h A hne hbdd ↦ @CompactIccSpace.exists_isLUB α _ _ _ h A hne hbdd
  tfae_have 2 → 3 := fun h A hne hbdd ↦ by
    obtain ⟨a₀, ha₀⟩ := hne
    obtain ⟨i, hi⟩ := h (lowerBounds A) hbdd ⟨a₀, fun _ hb ↦ hb ha₀⟩
    exact ⟨i, isLUB_lowerBounds.mp hi⟩
  tfae_have 3 → 4 := fun h a b ↦
    @CompactIccSpace.isCompact_Icc α _ _
      (OrderTopology.compactIccSpace_of_forall_bddBelow_exists_isGLB fun _ hne hbdd ↦ h _ hne hbdd)
      a b
  tfae_have 4 → 1 := fun h ↦ ⟨fun {a b} ↦ h a b⟩
  tfae_finish

/-- Compactness of closed intervals in the order topology is equivalent to the conditional least
upper bound property. -/
theorem OrderTopology.compactIccSpace_iff_forall_bddAbove_exists_isLUB :
    CompactIccSpace α ↔ ∀ A : Set α, A.Nonempty → BddAbove A → ∃ s : α, IsLUB A s :=
  (OrderTopology.compactIccSpace_tfae α).out 1 2

/-- Compactness of closed intervals in the order topology is equivalent to the conditional greatest
lower bound property. -/
theorem OrderTopology.compactIccSpace_iff_forall_bddBelow_exists_isGLB :
    CompactIccSpace α ↔ ∀ A : Set α, A.Nonempty → BddBelow A → ∃ i : α, IsGLB A i :=
  (OrderTopology.compactIccSpace_tfae α).out 1 3

end CompactIcc

/-! ### Haar--König compactness theorem -/

section HaarKoenig

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]

variable (α) in
/-- **Haar--König Compactness Theorem** (1910): for any linearly ordered topological space $\alpha$
(without assuming $\alpha$ is nonempty), the following are equivalent:
1. `CompactSpace α`;
2. If `Nonempty α`, then every subset `S : Set α` admits a least upper bound;
3. If `Nonempty α`, then every subset `S : Set α` admits a greatest lower bound;
4. `CompactIccSpace α` and, whenever `Nonempty α`, `α` has both a bottom element and a top
   element;
5. If `Nonempty α`, then `α` admits a `CompleteLinearOrder` structure whose underlying
   `LinearOrder` coincides with `‹LinearOrder α›`. -/
theorem OrderTopology.compactSpace_tfae :
    List.TFAE [
      CompactSpace α,
      Nonempty α → ∀ S : Set α, ∃ s : α, IsLUB S s,
      Nonempty α → ∀ S : Set α, ∃ i : α, IsGLB S i,
      CompactIccSpace α ∧ (Nonempty α → (∃ b : α, IsBot b) ∧ (∃ t : α, IsTop t)),
      Nonempty α → ∃ inst : CompleteLinearOrder α, inst.toLinearOrder = ‹LinearOrder α› ] := by
  tfae_have 1 → 4 := fun hcomp ↦ by
    have hIcc : CompactIccSpace α := ⟨fun {a b} ↦ isClosed_Icc.isCompact⟩
    refine ⟨hIcc, fun hne ↦ ?_⟩
    obtain ⟨b, -, hb⟩ := (isCompact_univ : IsCompact (univ : Set α)).exists_isLeast univ_nonempty
    obtain ⟨t, -, ht⟩ :=
      (isCompact_univ : IsCompact (univ : Set α)).exists_isGreatest univ_nonempty
    exact ⟨⟨b, fun x ↦ hb (mem_univ x)⟩, ⟨t, fun x ↦ ht (mem_univ x)⟩⟩
  tfae_have 4 → 2 := fun ⟨hIcc, hextr⟩ hne S ↦ by
    obtain ⟨⟨b, hb⟩, ⟨t, ht⟩⟩ := hextr hne
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨b, by simp, fun x _ ↦ hb x⟩
    · exact @CompactIccSpace.exists_isLUB α _ _ _ hIcc S hS ⟨t, fun x _ ↦ ht x⟩
  tfae_have 2 → 3 := fun hLUB hne S ↦ by
    obtain ⟨i, hi⟩ := hLUB hne (lowerBounds S)
    exact ⟨i, isLUB_lowerBounds.mp hi⟩
  tfae_have 3 → 5 := fun hGLB hne ↦ by
    have hLUB : ∀ S : Set α, ∃ s : α, IsLUB S s := fun S ↦ by
      obtain ⟨s, hs⟩ := hGLB hne (upperBounds S)
      exact ⟨s, isGLB_upperBounds.mp hs⟩
    exact ⟨completeLinearOrderOfForallExistsIsLUB hLUB, LinearOrder.ext fun _ _ ↦ Iff.rfl⟩
  tfae_have 5 → 1 := fun hCLO ↦ by
    rcases isEmpty_or_nonempty α with hemp | hne
    · infer_instance
    · obtain ⟨inst, hlin⟩ := hCLO hne
      have hpre : inst.toLinearOrder.toPartialOrder.toPreorder =
          ‹LinearOrder α›.toPartialOrder.toPreorder :=
        congrArg (@PartialOrder.toPreorder α) (congrArg (@LinearOrder.toPartialOrder α) hlin)
      have hord : @OrderTopology α _
          (@CompleteLinearOrder.toLinearOrder α inst).toPartialOrder.toPreorder :=
        ⟨(@OrderTopology.topology_eq_generate_intervals α _
          ‹LinearOrder α›.toPartialOrder.toPreorder _).trans (by rw [hpre])⟩
      exact @compactSpace_of_completeLinearOrder α inst _ hord
  tfae_finish

/-- **Haar--König Compactness Theorem** (supremum form): a nonempty linearly ordered topological
space is compact if and only if every subset admits a least upper bound. -/
theorem OrderTopology.compactSpace_iff_forall_exists_isLUB [Nonempty α] :
    CompactSpace α ↔ ∀ S : Set α, ∃ s : α, IsLUB S s := by
  exact ((OrderTopology.compactSpace_tfae α).out 1 2).trans
    ⟨fun h ↦ h ‹Nonempty α›, fun h _ ↦ h⟩

/-- **Haar--König Compactness Theorem** (infimum form): a nonempty linearly ordered topological
space is compact if and only if every subset admits a greatest lower bound. -/
theorem OrderTopology.compactSpace_iff_forall_exists_isGLB [Nonempty α] :
    CompactSpace α ↔ ∀ S : Set α, ∃ i : α, IsGLB S i := by
  exact ((OrderTopology.compactSpace_tfae α).out 1 3).trans
    ⟨fun h ↦ h ‹Nonempty α›, fun h _ ↦ h⟩

/-- Every nonempty compact linearly ordered topological space admits a `CompleteLinearOrder`
structure extending its given `LinearOrder`. -/
theorem OrderTopology.exists_completeLinearOrder_of_compactSpace [Nonempty α]
    (hcomp : CompactSpace α) :
    ∃ inst : CompleteLinearOrder α, inst.toLinearOrder = ‹LinearOrder α› :=
  (((OrderTopology.compactSpace_tfae α).out 1 5 :
    CompactSpace α ↔ Nonempty α → _).mp hcomp) ‹Nonempty α›

end HaarKoenig

/-! ### Munkres--Birkhoff connectedness theorem for linear continua -/

section Connectedness

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]

namespace Order.IsLinearContinuum

/-- Every linear continuum equipped with the order topology has compact closed intervals. -/
instance (priority := 100) toCompactIccSpace [Order.IsLinearContinuum α] :
    CompactIccSpace α :=
  OrderTopology.compactIccSpace_of_forall_bddAbove_exists_isLUB
    fun _ hne hbdd ↦ Order.IsLinearContinuum.exists_isLUB hne hbdd

end Order.IsLinearContinuum

/-- Every preconnected linearly ordered topological space is a linear continuum. -/
theorem OrderTopology.isLinearContinuum_of_preconnectedSpace [PreconnectedSpace α] :
    Order.IsLinearContinuum α where
  denselyOrdered := denselyOrdered_of_preconnectedSpace
  exists_isLUB A hne hbdd := by
    have : DenselyOrdered α := denselyOrdered_of_preconnectedSpace
    by_contra hno
    let U : Set α := ⋃ a ∈ A, Iio a
    let V : Set α := upperBounds A
    have hUopen : IsOpen U := isOpen_biUnion fun a _ ↦ isOpen_Iio
    have hVopen : IsOpen V := by
      rw [isOpen_iff_mem_nhds]
      intro u hu
      have hnotMin : ¬ IsLeast V u := fun hleast ↦ hno ⟨u, hleast⟩
      have hex_lt : ∃ v ∈ V, v < u := by
        by_contra! hle
        exact hnotMin ⟨hu, hle⟩
      obtain ⟨v, hvV, hvu⟩ := hex_lt
      exact mem_of_superset (Ioi_mem_nhds hvu) fun x hx a ha ↦ (hvV ha).trans hx.le
    have hdisj : Disjoint U V := by
      refine disjoint_left.2 fun x hxU hxV ↦ ?_
      obtain ⟨a, haA, hxa⟩ := mem_iUnion₂.1 hxU
      exact hxa.not_ge (hxV haA)
    have hcover : univ ⊆ U ∪ V := fun x _ ↦ by
      by_cases hxV : x ∈ V
      · exact .inr hxV
      · obtain ⟨a, haA, hax⟩ : ∃ a ∈ A, x < a := by
          simpa [V, upperBounds] using hxV
        exact .inl (mem_iUnion₂.2 ⟨a, haA, hax⟩)
    obtain ⟨a₀, ha₀⟩ := hne
    obtain ⟨b₀, hb₀⟩ := hbdd
    have hUne : U.Nonempty := by
      -- Either `A` has a strict upper jump inside `A` or `b₀ ∈ V` and `a₀ < v < b₀`:
      by_cases ha₀V : a₀ ∈ V
      · exact absurd ⟨a₀, ha₀V, fun u hu ↦ hu ha₀⟩ hno
      · obtain ⟨a₁, ha₁, ha₀₁⟩ : ∃ a₁ ∈ A, a₀ < a₁ := by
          simpa [V, upperBounds] using ha₀V
        exact ⟨a₀, mem_iUnion₂.2 ⟨a₁, ha₁, ha₀₁⟩⟩
    have hVne : V.Nonempty := ⟨b₀, hb₀⟩
    have hinter : (univ ∩ (U ∩ V)).Nonempty :=
      isPreconnected_univ U V hUopen hVopen hcover (by simpa using hUne) (by simpa using hVne)
    obtain ⟨x, -, hxU, hxV⟩ := hinter
    exact hdisj.le_bot ⟨hxU, hxV⟩

/-- In a linear continuum with the order topology, every closed interval `Set.Icc a b` is
preconnected. -/
theorem Order.IsLinearContinuum.isPreconnected_Icc [Order.IsLinearContinuum α] {a b : α} :
    IsPreconnected (Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty hba.not_ge]
    exact isPreconnected_empty
  · rw [isPreconnected_iff_preconnectedSpace]
    let instCLO : CompleteLinearOrder (Icc a b) :=
      completeLinearOrderIcc (fun _ hne hbdd ↦ Order.IsLinearContinuum.exists_isLUB hne hbdd) hab
    have instDense : DenselyOrdered (Icc a b) :=
      ⟨fun x y hxy ↦ by
        obtain ⟨z, hxz, hzy⟩ := exists_between (Subtype.coe_lt_coe.2 hxy)
        exact ⟨⟨z, x.property.1.trans hxz.le, hzy.le.trans y.property.2⟩, hxz, hzy⟩⟩
    have instOT : OrderTopology (Icc a b) := orderTopology_of_ordConnected
    exact @ordered_connected_space (Icc a b) _
      instCLO.toConditionallyCompleteLinearOrderBot.toConditionallyCompleteLinearOrder instOT
      instDense

/-- In a linear continuum with the order topology, every order-connected subset is preconnected. -/
theorem Order.IsLinearContinuum.isPreconnected_of_ordConnected [Order.IsLinearContinuum α]
    {s : Set α} (hs : s.OrdConnected) : IsPreconnected s :=
  isPreconnected_of_forall_pair fun x hx y hy ↦
    ⟨uIcc x y, hs.uIcc_subset hx hy, left_mem_uIcc, right_mem_uIcc,
      Order.IsLinearContinuum.isPreconnected_Icc⟩

/-- In a linear continuum with the order topology, a subset is preconnected if and only if it is
order-connected. -/
theorem Order.IsLinearContinuum.isPreconnected_iff_ordConnected [Order.IsLinearContinuum α]
    {s : Set α} : IsPreconnected s ↔ s.OrdConnected :=
  ⟨IsPreconnected.ordConnected, Order.IsLinearContinuum.isPreconnected_of_ordConnected⟩

variable (α) in
/-- **Munkres--Birkhoff Connectedness Theorem**: for any linearly ordered topological space
$\alpha$,
the following five conditions are equivalent:
1. `PreconnectedSpace α`;
2. `Order.IsLinearContinuum α`;
3. `DenselyOrdered α ∧ CompactIccSpace α`;
4. Every order-connected subset `s : Set α` is preconnected;
5. Every closed interval `Set.Icc a b` is preconnected. -/
theorem OrderTopology.preconnectedSpace_tfae :
    List.TFAE [
      PreconnectedSpace α,
      Order.IsLinearContinuum α,
      DenselyOrdered α ∧ CompactIccSpace α,
      ∀ s : Set α, s.OrdConnected → IsPreconnected s,
      ∀ a b : α, IsPreconnected (Icc a b) ] := by
  tfae_have 1 → 2 := fun h ↦ @OrderTopology.isLinearContinuum_of_preconnectedSpace α _ _ _ h
  tfae_have 2 → 3 := fun h ↦
    ⟨h.denselyOrdered, @Order.IsLinearContinuum.toCompactIccSpace α _ _ _ h⟩
  tfae_have 3 → 4 := fun ⟨hdense, hIcc⟩ s hs ↦ by
    have : Order.IsLinearContinuum α :=
      ⟨hdense, fun _ hne hbdd ↦ @CompactIccSpace.exists_isLUB α _ _ _ hIcc _ hne hbdd⟩
    exact Order.IsLinearContinuum.isPreconnected_of_ordConnected hs
  tfae_have 4 → 5 := fun h a b ↦ h (Icc a b) ordConnected_Icc
  tfae_have 5 → 1 := fun h ↦
    ⟨isPreconnected_of_forall_pair fun x _ y _ ↦
      ⟨uIcc x y, subset_univ _, left_mem_uIcc, right_mem_uIcc, h (min x y) (max x y)⟩⟩
  tfae_finish

/-- A linearly ordered topological space is preconnected if and only if it is a linear continuum. -/
theorem OrderTopology.preconnectedSpace_iff_isLinearContinuum :
    PreconnectedSpace α ↔ Order.IsLinearContinuum α :=
  (OrderTopology.preconnectedSpace_tfae α).out 1 2

namespace Order.IsLinearContinuum

/-- Every linear continuum equipped with the order topology is a preconnected space. -/
instance (priority := 100) toPreconnectedSpace
    [Order.IsLinearContinuum α] : PreconnectedSpace α :=
  OrderTopology.preconnectedSpace_iff_isLinearContinuum.mpr ‹_›

end Order.IsLinearContinuum

/-- A linearly ordered topological space is connected if and only if it is nonempty and a linear
continuum. -/
theorem OrderTopology.connectedSpace_iff_nonempty_and_isLinearContinuum :
    ConnectedSpace α ↔ Nonempty α ∧ Order.IsLinearContinuum α := by
  rw [connectedSpace_iff_univ, IsConnected, ← nonempty_iff_univ_nonempty,
    ← preconnectedSpace_iff_univ, OrderTopology.preconnectedSpace_iff_isLinearContinuum]

end Connectedness

/-! ### Topological properties of the lexicographic unit square and separation witnesses -/

namespace TopologicalSpace.LexUnitSquare

/-- Every subset of `LexUnitSquare` admits a least upper bound: `LexUnitSquare` is unconditionally
order-complete. -/
theorem forall_exists_isLUB (S : Set LexUnitSquare) : ∃ s : LexUnitSquare, IsLUB S s := by
  have : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨⊥, isLUB_empty⟩
  · let X : Set (Set.Icc (0 : ℝ) 1) := fst '' S
    let x₀ : Set.Icc (0 : ℝ) 1 := sSup X
    have hx₀_lub : IsLUB X x₀ := isLUB_sSup X
    let Y : Set (Set.Icc (0 : ℝ) 1) := { y | mk x₀ y ∈ S }
    let y₀ : Set.Icc (0 : ℝ) 1 := sSup Y
    have hy₀_lub : IsLUB Y y₀ := isLUB_sSup Y
    refine ⟨mk x₀ y₀, fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · rcases (hx₀_lub.1 ⟨p, hp, rfl⟩).lt_or_eq with hlt | heq
      · exact le_iff.2 (.inl hlt)
      · refine le_iff.2 (.inr ⟨heq, hy₀_lub.1 ?_⟩)
        change mk x₀ p.snd ∈ S
        rw [← heq, mk_fst_snd]
        exact hp
    · by_cases hY : Y.Nonempty
      · obtain ⟨y, hy⟩ := hY
        have hqx : x₀ ≤ q.fst := Prod.Lex.monotone_fst _ _ (hq hy)
        rcases hqx.eq_or_lt with heq | hlt
        · refine le_iff.2 (.inr ⟨heq, hy₀_lub.2 fun y' hy' ↦ ?_⟩)
          rcases le_iff.1 (hq hy') with hlt' | ⟨_, hle'⟩
          · exact absurd hlt' heq.not_lt
          · exact hle'
        · exact le_iff.2 (.inl hlt)
      · have hy₀ : y₀ = ⊥ := isBot_iff_eq_bot.mp <| by
          rwa [← isLUB_empty_iff, ← Set.not_nonempty_iff_eq_empty.mp hY]
        have hqx : x₀ ≤ q.fst := hx₀_lub.2 <| by
          rintro _ ⟨p, hp, rfl⟩
          exact Prod.Lex.monotone_fst _ _ (hq hp)
        rcases hqx.eq_or_lt with heq | hlt
        · exact le_iff.2 (.inr ⟨heq, hy₀ ▸ bot_le⟩)
        · exact le_iff.2 (.inl hlt)

/-- `LexUnitSquare` is a linear continuum. -/
instance instIsLinearContinuum : Order.IsLinearContinuum LexUnitSquare where
  denselyOrdered := inferInstance
  exists_isLUB A _ _ := forall_exists_isLUB A

/-- `LexUnitSquare` is compact by the Haar--König compactness theorem. -/
instance instCompactSpace : CompactSpace LexUnitSquare :=
  OrderTopology.compactSpace_iff_forall_exists_isLUB.mpr forall_exists_isLUB

/-- `LexUnitSquare` is preconnected. -/
instance instPreconnectedSpace : PreconnectedSpace LexUnitSquare := inferInstance

/-- `LexUnitSquare` is connected. -/
instance instConnectedSpace : ConnectedSpace LexUnitSquare :=
  OrderTopology.connectedSpace_iff_nonempty_and_isLinearContinuum.mpr
    ⟨inferInstance, inferInstance⟩

/-- `LexUnitSquare` is completely normal Hausdorff (`T5Space`). -/
instance instT5Space : T5Space LexUnitSquare := inferInstance

private lemma isCountablyGenerated_nhdsGE (p : LexUnitSquare) :
    (𝓝[≥] p).IsCountablyGenerated := by
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense (Set.Icc (0 : ℝ) 1)
  by_cases hy : p.snd < 1
  · have htop_p : p < mk p.fst 1 := lt_iff.2 (.inr ⟨rfl, hy⟩)
    have hbasis : (𝓝[≥] p).HasBasis (fun d : Set.Icc (0 : ℝ) 1 ↦ d ∈ D ∧ p.snd < d)
        (fun d ↦ Ico p (mk p.fst d)) := by
      refine (nhdsGE_basis_of_exists_gt ⟨mk p.fst 1, htop_p⟩).to_hasBasis
        (fun u hpu ↦ ?_) (fun d hd ↦ ⟨mk p.fst d, lt_iff.2 (.inr ⟨rfl, hd.2⟩), Subset.rfl⟩)
      rcases lt_iff.1 hpu with hlt | ⟨heq, hlt⟩
      · obtain ⟨d, hdD, hyd, _⟩ := hDd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hy)
        exact ⟨d, ⟨hdD, hyd⟩, Ico_subset_Ico_right (le_iff.2 (.inl hlt))⟩
      · obtain ⟨d, hdD, hyd, hdu⟩ := hDd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hlt)
        exact ⟨d, ⟨hdD, hyd⟩, Ico_subset_Ico_right (le_iff.2 (.inr ⟨heq, hdu.le⟩))⟩
    exact HasCountableBasis.isCountablyGenerated ⟨hbasis, hDc.mono fun _ hd ↦ hd.1⟩
  · have hy1 : p.snd = 1 := le_antisymm p.snd.property.2 (not_lt.1 hy)
    by_cases hx : p.fst < 1
    · have htop_p : p < mk 1 0 := lt_iff.2 (.inl hx)
      have hbasis : (𝓝[≥] p).HasBasis (fun d : Set.Icc (0 : ℝ) 1 ↦ d ∈ D ∧ p.fst < d)
          (fun d ↦ Ico p (mk d 0)) := by
        refine (nhdsGE_basis_of_exists_gt ⟨mk 1 0, htop_p⟩).to_hasBasis
          (fun u hpu ↦ ?_) (fun d hd ↦ ⟨mk d 0, lt_iff.2 (.inl hd.2), Subset.rfl⟩)
        rcases lt_iff.1 hpu with hlt | ⟨_, hlt⟩
        · obtain ⟨d, hdD, hxd, hdu⟩ := hDd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hlt)
          exact ⟨d, ⟨hdD, hxd⟩, Ico_subset_Ico_right (le_iff.2 (.inl hdu))⟩
        · rw [hy1] at hlt
          exact absurd hlt (not_lt_of_ge u.snd.property.2)
      exact HasCountableBasis.isCountablyGenerated ⟨hbasis, hDc.mono fun _ hd ↦ hd.1⟩
    · have hp_top : p = ⊤ := ext (le_antisymm p.fst.property.2 (not_lt.1 hx)) hy1
      rw [hp_top, Ici_top, nhdsWithin_singleton]
      exact isCountablyGenerated_pure ⊤

private lemma isCountablyGenerated_nhdsLE (p : LexUnitSquare) :
    (𝓝[≤] p).IsCountablyGenerated := by
  let e : LexUnitSquare ≃ₜ LexUnitSquareᵒᵈ := orderDualIso.toHomeomorph
  have h1 : 𝓝[≤] p = Filter.comap e (𝓝[≤] (e p)) := by
    rw [nhdsWithin, nhdsWithin, e.isInducing.nhds_eq_comap, Filter.comap_inf, comap_principal]
    congr 2
    ext q
    exact orderDualIso.le_iff_le.symm
  rw [h1]
  have : (𝓝[≤] (e p)).IsCountablyGenerated :=
    isCountablyGenerated_nhdsGE (ofDual (e p))
  exact Filter.comap.isCountablyGenerated _ _

/-- `LexUnitSquare` is first-countable: every point admits countable left and right neighborhood
bases, whether it lies in the vertical interior $0 < y < 1$ or on the boundary lines $y = 0$ and
$y = 1$. -/
instance instFirstCountableTopology : FirstCountableTopology LexUnitSquare where
  nhds_generated_countable p := by
    rw [← nhdsLE_sup_nhdsGE]
    have := isCountablyGenerated_nhdsLE p
    have := isCountablyGenerated_nhdsGE p
    infer_instance

/-- `LexUnitSquare` is not separable: the uncountable family of nonempty open vertical intervals
`Set.Ioo (mk x 0) (mk x 1)` indexed by $x \in [0, 1]$ is pairwise disjoint. -/
theorem not_separableSpace : ¬ SeparableSpace LexUnitSquare := by
  intro hsep
  let V : Set.Icc (0 : ℝ) 1 → Set LexUnitSquare := fun x ↦ Ioo (mk x 0) (mk x 1)
  have hopen : ∀ x ∈ (univ : Set (Set.Icc (0 : ℝ) 1)), IsOpen (V x) := fun _ _ ↦ isOpen_Ioo
  have hne : ∀ x ∈ (univ : Set (Set.Icc (0 : ℝ) 1)), (V x).Nonempty := by
    intro x _
    refine ⟨mk x ⟨1 / 2, by norm_num⟩, ?_, ?_⟩
    · exact lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.2 (by norm_num)⟩)
    · exact lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.2 (by norm_num)⟩)
  have hdisj : PairwiseDisjoint (univ : Set (Set.Icc (0 : ℝ) 1)) V := by
    intro x _ x' _ hxx'
    refine disjoint_left.2 fun p hpx hpx' ↦ hxx' ?_
    have hfst {z : Set.Icc (0 : ℝ) 1} (hp : p ∈ V z) : p.fst = z := by
      rcases lt_iff.1 hp.1 with hlt | ⟨heq, _⟩
      · rcases lt_iff.1 hp.2 with hlt' | ⟨heq', _⟩
        · exact absurd (hlt.trans hlt') (lt_irrefl _)
        · exact absurd (heq' ▸ hlt) (lt_irrefl _)
      · exact heq.symm
    exact (hfst hpx).symm.trans (hfst hpx')
  have hcnt : (univ : Set (Set.Icc (0 : ℝ) 1)).Countable :=
    hdisj.countable_of_isOpen hopen hne
  have hcntIcc : (Set.Icc (0 : ℝ) 1).Countable := by
    have := hcnt.image (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)
    rwa [image_univ, Subtype.range_coe] at this
  exact absurd (Cardinal.Real.Icc_countable_iff.mp hcntIcc) (by norm_num)

/-- `LexUnitSquare` is not second-countable. -/
theorem not_secondCountableTopology : ¬ SecondCountableTopology LexUnitSquare :=
  fun h ↦ not_separableSpace (@SecondCountableTopology.to_separableSpace _ _ h)

/-- `LexUnitSquare` is not metrizable: a compact metrizable space is second-countable, whereas
`LexUnitSquare` is compact and not second-countable. -/
theorem not_metrizableSpace : ¬ MetrizableSpace LexUnitSquare := by
  intro hmet
  exact not_secondCountableTopology (by infer_instance)

end TopologicalSpace.LexUnitSquare

/-! ### Separation witnesses on `ℚ`, `ℤ`, and existential summaries -/

section SeparationWitnesses

/-- The rational closed interval `Set.Icc (0 : ℚ) 1` is not compact. -/
theorem Rat.not_isCompact_Icc_zero_one : ¬ IsCompact (Icc (0 : ℚ) 1) := by
  intro hcomp
  have hint : interior (Icc (0 : ℚ) 1) = ∅ := Rat.interior_compact_eq_empty hcomp
  have hmem : (1 / 2 : ℚ) ∈ interior (Icc (0 : ℚ) 1) :=
    mem_interior.2 ⟨Ioo 0 1, Ioo_subset_Icc_self, isOpen_Ioo, by norm_num, by norm_num⟩
  rw [hint] at hmem
  exact hmem

/-- The rational line `ℚ` does not have compact closed intervals (`[0, 1] ∩ ℚ` is not compact). -/
theorem Rat.not_compactIccSpace : ¬ CompactIccSpace ℚ :=
  fun h ↦ Rat.not_isCompact_Icc_zero_one (@CompactIccSpace.isCompact_Icc ℚ _ _ h 0 1)

/-- The rational line `ℚ` is densely ordered (`DenselyOrdered ℚ`) but is not a linear continuum. -/
theorem Rat.not_isLinearContinuum : ¬ Order.IsLinearContinuum ℚ :=
  fun h ↦ Rat.not_compactIccSpace (@Order.IsLinearContinuum.toCompactIccSpace ℚ _ _ _ h)

/-- The rational line `ℚ` is not preconnected. -/
theorem Rat.not_preconnectedSpace : ¬ PreconnectedSpace ℚ :=
  fun h ↦ Rat.not_isLinearContinuum (OrderTopology.preconnectedSpace_iff_isLinearContinuum.mp h)

/-- The integers `ℤ` have compact closed intervals (`CompactIccSpace ℤ`) but are not densely
ordered. -/
theorem Int.not_denselyOrdered_int : ¬ DenselyOrdered ℤ := by
  intro h
  obtain ⟨z, hz0, hz1⟩ := exists_between (zero_lt_one : (0 : ℤ) < 1)
  omega

/-- The integers `ℤ` are not a linear continuum. -/
theorem Int.not_isLinearContinuum : ¬ Order.IsLinearContinuum ℤ :=
  fun h ↦ Int.not_denselyOrdered_int h.denselyOrdered

/-- The integers `ℤ` are not preconnected. -/
theorem Int.not_preconnectedSpace : ¬ PreconnectedSpace ℤ :=
  fun h ↦ Int.not_isLinearContinuum (OrderTopology.preconnectedSpace_iff_isLinearContinuum.mp h)

/-- There exists a nontrivial compact connected first-countable linearly ordered topological space
(hence completely normal Hausdorff) that is not metrizable, witnessed by `LexUnitSquare`. -/
theorem TopologicalSpace.exists_nontrivial_compact_connected_orderTopology_not_metrizableSpace :
    ∃ (α : Type) (_ : LinearOrder α) (_ : TopologicalSpace α),
      Nontrivial α ∧ OrderTopology α ∧ Order.IsLinearContinuum α ∧
      CompactSpace α ∧ ConnectedSpace α ∧ FirstCountableTopology α ∧ ¬ MetrizableSpace α :=
  ⟨LexUnitSquare, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, LexUnitSquare.not_metrizableSpace⟩

/-- Positive non-vacuity witness: there exists a nontrivial linear continuum (`ℝ` or
`LexUnitSquare`). -/
theorem Order.exists_nontrivial_isLinearContinuum :
    ∃ (α : Type) (_ : LinearOrder α), Nontrivial α ∧ Order.IsLinearContinuum α :=
  ⟨LexUnitSquare, inferInstance, inferInstance, inferInstance⟩

/-- Negative non-tautology witness: there exists a nontrivial densely ordered linear order that is
not a linear continuum (`ℚ`), and a nontrivial conditionally complete linear order that is not a
linear continuum (`ℤ`). -/
theorem Order.exists_nontrivial_not_isLinearContinuum :
    (∃ (α : Type) (_ : LinearOrder α),
      Nontrivial α ∧ DenselyOrdered α ∧ ¬ Order.IsLinearContinuum α) ∧
    (∃ (β : Type) (_ : ConditionallyCompleteLinearOrder β),
      Nontrivial β ∧ ¬ Order.IsLinearContinuum β) :=
  ⟨⟨ℚ, inferInstance, inferInstance, inferInstance, Rat.not_isLinearContinuum⟩,
   ⟨ℤ, inferInstance, inferInstance, Int.not_isLinearContinuum⟩⟩

end SeparationWitnesses

end
