module

public import PaperLib.InformationTheory.Coding.PosetCode
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.OrderDual
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Sigma
import Mathlib.FieldTheory.Finiteness
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.MacWilliams.Basic

/-!
# Poset-Block Codes, Poset-Block Metric, and MacWilliams-Type Identities

Poset-block codes on `(i : ι) × Fin (π i)` with `P : PartialOrder ι`, reusing
`TauCeti.LinearCode` and `Submodule.euclideanDual`: dual order (`dualOrder`,
`dualOrderToOrderDual`, `dualOrderIso`), slices (`blockSlice`, `blockLinearEquiv`), metric
(`blockSupport`, `posetBlockSupport`, `posetBlockWeight`, `posetBlockDist`), unit/discrete
specializations and relabelings (`unitBlockEquiv`, `blockPermEquiv`), weight polynomials
(`posetBlockWeightDistribution`, `posetBlockWeightPolynomial`), `AdmitsMacWilliamsIdentity`,
positive `Fin 1` / discrete `π ≡ 1` theorems, and `Fin 2` witnesses.

## References

* Jerry Anderson Pinheiro, Marcelo Firer, *Classification of poset-block spaces admitting
  MacWilliams-type identity*, arXiv:1202.6409 (2012) (source licensed under CC BY 3.0).
-/

public section

open Finset Function Pointwise Set

namespace PosetBlock

/-! ### Dual Partial Order and Block Projections -/

section DualOrderAndSlices

/-- The order-reversed dual partial order `P^∨` on `ι`, with `x ≤ y` iff `P.le y x`. -/
@[instance_reducible]
def dualOrder {ι : Type*} (P : PartialOrder ι) : PartialOrder ι where
  le x y := P.le y x
  lt x y := P.lt y x
  le_refl := P.le_refl
  le_trans _ _ _ h₁ h₂ := P.le_trans _ _ _ h₂ h₁
  lt_iff_le_not_ge x y := P.lt_iff_le_not_ge y x
  le_antisymm _ _ h₁ h₂ := P.le_antisymm _ _ h₂ h₁

theorem dualOrder_def {ι : Type*} (P : PartialOrder ι) :
    dualOrder P =
      { le := fun x y ↦ P.le y x
        lt := fun x y ↦ P.lt y x
        le_refl := P.le_refl
        le_trans := fun _ _ _ h₁ h₂ ↦ P.le_trans _ _ _ h₂ h₁
        lt_iff_le_not_ge := fun x y ↦ P.lt_iff_le_not_ge y x
        le_antisymm := fun _ _ h₁ h₂ ↦ P.le_antisymm _ _ h₂ h₁ } := by rfl

@[simp, grind =] theorem dualOrder_le_iff {ι : Type*} (P : PartialOrder ι) (x y : ι) :
    (dualOrder P).le x y ↔ P.le y x := by rfl

@[simp, grind =] theorem dualOrder_lt_iff {ι : Type*} (P : PartialOrder ι) (x y : ι) :
    (dualOrder P).lt x y ↔ P.lt y x := by rfl

@[simp] theorem dualOrder_dualOrder {ι : Type*} (P : PartialOrder ι) :
    dualOrder (dualOrder P) = P := PartialOrder.ext fun _ _ ↦ by simp

@[simp] theorem dualOrder_discreteOrder (ι : Type*) :
    dualOrder (PosetCode.discreteOrder ι) = PosetCode.discreteOrder ι :=
  PartialOrder.ext fun _ _ ↦ by simp [eq_comm]

/-- Canonical order isomorphism identifying `(ι, dualOrder P)` with `OrderDual`. -/
def dualOrderToOrderDual {ι : Type*} (P : PartialOrder ι) :
    @OrderIso ι ιᵒᵈ (dualOrder P).toLE (@OrderDual.instLE ι P.toLE) :=
  { toFun := OrderDual.toDual, invFun := OrderDual.ofDual,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := by rfl }

@[simp, grind =] theorem dualOrderToOrderDual_apply {ι : Type*} (P : PartialOrder ι) (x : ι) :
    dualOrderToOrderDual P x = OrderDual.toDual x := by rfl

@[simp, grind =] theorem dualOrderToOrderDual_symm_apply {ι : Type*} (P : PartialOrder ι)
    (x : ιᵒᵈ) : (RelIso.symm (dualOrderToOrderDual P)) x = OrderDual.ofDual x := by rfl

/-- An order isomorphism `P ≃o Q` induces `(dualOrder P) ≃o (dualOrder Q)`. -/
def dualOrderIso {ι κ : Type*} {P : PartialOrder ι} {Q : PartialOrder κ}
    (e : @OrderIso ι κ P.toLE Q.toLE) :
    @OrderIso ι κ (dualOrder P).toLE (dualOrder Q).toLE where
  toEquiv := e.toEquiv
  map_rel_iff' {a b} := by
    change (dualOrder Q).le (e a) (e b) ↔ (dualOrder P).le a b
    rw [dualOrder_le_iff, dualOrder_le_iff]; exact e.map_rel_iff (a := b) (b := a)

/-- The `i`-th block slice of a word `u : ((i : ι) × Fin (π i)) → A`. -/
def blockSlice {ι A : Type*} (π : ι → ℕ) (u : ((i : ι) × Fin (π i)) → A) (i : ι) :
    Fin (π i) → A := fun j ↦ u ⟨i, j⟩

theorem blockSlice_def {ι A : Type*} (π : ι → ℕ) (u : ((i : ι) × Fin (π i)) → A) :
    blockSlice π u = fun i j ↦ u ⟨i, j⟩ := by rfl

@[simp, grind =] theorem blockSlice_apply {ι A : Type*} (π : ι → ℕ)
    (u : ((i : ι) × Fin (π i)) → A) (i : ι) (j : Fin (π i)) :
    blockSlice π u i j = u ⟨i, j⟩ := by rfl

@[simp] theorem blockSlice_zero {ι A : Type*} (π : ι → ℕ) [Zero A] (i : ι) :
    blockSlice π (0 : ((i : ι) × Fin (π i)) → A) i = 0 := by rfl

@[simp] theorem blockSlice_add {ι A : Type*} (π : ι → ℕ) [Add A]
    (u v : ((i : ι) × Fin (π i)) → A) (i : ι) :
    blockSlice π (u + v) i = blockSlice π u i + blockSlice π v i := by rfl

@[simp] theorem blockSlice_sub {ι A : Type*} (π : ι → ℕ) [Sub A]
    (u v : ((i : ι) × Fin (π i)) → A) (i : ι) :
    blockSlice π (u - v) i = blockSlice π u i - blockSlice π v i := by rfl

@[simp] theorem blockSlice_neg {ι A : Type*} (π : ι → ℕ) [Neg A]
    (u : ((i : ι) × Fin (π i)) → A) (i : ι) : blockSlice π (-u) i = -blockSlice π u i := by rfl

@[simp] theorem blockSlice_smul {ι R A : Type*} (π : ι → ℕ) [SMul R A] (c : R)
    (u : ((i : ι) × Fin (π i)) → A) (i : ι) :
    blockSlice π (c • u) i = c • blockSlice π u i := by rfl

@[simp] theorem blockSlice_eq_zero_iff {ι A : Type*} (π : ι → ℕ) [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) : blockSlice π u = 0 ↔ u = 0 :=
  ⟨fun h ↦ funext fun ⟨i, j⟩ ↦ congrFun (congrFun h i) j, fun h ↦ by subst h; rfl⟩

/-- Currying linear equivalence between `((i : ι) × Fin (π i)) → F` and
`∀ i : ι, Fin (π i) → F`. -/
def blockLinearEquiv {ι F : Type*} (π : ι → ℕ) [Semiring F] :
    (((i : ι) × Fin (π i)) → F) ≃ₗ[F] (∀ i : ι, Fin (π i) → F) :=
  { toFun := blockSlice π, invFun := fun f p ↦ f p.1 p.2,
    left_inv := fun _ ↦ by rfl, right_inv := fun _ ↦ by rfl,
    map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }

@[simp, grind =] theorem blockLinearEquiv_apply {ι F : Type*} (π : ι → ℕ) [Semiring F]
    (u : ((i : ι) × Fin (π i)) → F) : blockLinearEquiv π u = blockSlice π u := by rfl

@[simp, grind =] theorem blockLinearEquiv_symm_apply {ι F : Type*} (π : ι → ℕ) [Semiring F]
    (f : ∀ i : ι, Fin (π i) → F) (p : (i : ι) × Fin (π i)) :
    (blockLinearEquiv π).symm f p = f p.1 p.2 := by rfl

end DualOrderAndSlices

/-! ### Block Support, Poset-Block Support, Weight, and Metric -/

section PosetBlockMetric

/-- The block support of `u` is `{i : ι | blockSlice π u i ≠ 0}`. -/
def blockSupport {ι A : Type*} (π : ι → ℕ) [Zero A] (u : ((i : ι) × Fin (π i)) → A) :
    Set ι := {i : ι | blockSlice π u i ≠ 0}

@[simp, grind =] theorem mem_blockSupport_iff {ι A : Type*} (π : ι → ℕ) [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) (i : ι) :
    i ∈ blockSupport π u ↔ blockSlice π u i ≠ 0 := by rfl

theorem mem_blockSupport_iff_exists {ι A : Type*} (π : ι → ℕ) [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) (i : ι) :
    i ∈ blockSupport π u ↔ ∃ j : Fin (π i), u ⟨i, j⟩ ≠ 0 := by
  rw [mem_blockSupport_iff, ne_eq, funext_iff, not_forall]; simp

@[simp] theorem blockSupport_zero {ι A : Type*} (π : ι → ℕ) [Zero A] :
    blockSupport π (0 : ((i : ι) × Fin (π i)) → A) = ∅ := by ext i; simp

@[simp] theorem blockSupport_neg {ι A : Type*} (π : ι → ℕ) [AddGroup A]
    (u : ((i : ι) × Fin (π i)) → A) : blockSupport π (-u) = blockSupport π u := by ext i; simp

theorem blockSupport_add_subset {ι A : Type*} (π : ι → ℕ) [AddZeroClass A]
    (u v : ((i : ι) × Fin (π i)) → A) :
    blockSupport π (u + v) ⊆ blockSupport π u ∪ blockSupport π v := fun i hi ↦ by
  rw [mem_blockSupport_iff, blockSlice_add] at hi
  rw [Set.mem_union, mem_blockSupport_iff, mem_blockSupport_iff]
  by_contra! h; exact hi (by rw [h.1, h.2, add_zero])

theorem blockSupport_smul_subset {ι R A : Type*} (π : ι → ℕ) [Zero A] [SMulZeroClass R A]
    (c : R) (u : ((i : ι) × Fin (π i)) → A) : blockSupport π (c • u) ⊆ blockSupport π u :=
  fun _ hi h0 ↦ hi (by rw [blockSlice_smul, h0, smul_zero])

theorem blockSupport_smul_eq {ι R A : Type*} (π : ι → ℕ) [Zero R] [Zero A]
    [SMulZeroClass R A] [NoZeroSMulDivisors R A] {c : R} (hc : c ≠ 0)
    (u : ((i : ι) × Fin (π i)) → A) : blockSupport π (c • u) = blockSupport π u := by
  ext i; simp only [mem_blockSupport_iff_exists, Pi.smul_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, fun h ↦ hj (by rw [h, smul_zero])⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, fun h ↦ hj ((eq_zero_or_eq_zero_of_smul_eq_zero h).resolve_left hc)⟩⟩

@[simp] theorem blockSupport_eq_empty_iff {ι A : Type*} (π : ι → ℕ) [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) : blockSupport π u = ∅ ↔ u = 0 := by
  rw [Set.eq_empty_iff_forall_notMem]; simp_rw [mem_blockSupport_iff, not_not, ← funext_iff]
  exact blockSlice_eq_zero_iff π u

/-- The `P`-poset-block support of `u` is the lower closure of `blockSupport π u` in `P`. -/
def posetBlockSupport {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ) [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) : @LowerSet ι P.toLE :=
  @lowerClosure ι P.toPreorder (blockSupport π u)

theorem posetBlockSupport_def {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ) [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) :
    posetBlockSupport P π u = @lowerClosure ι P.toPreorder (blockSupport π u) := by rfl

@[simp] theorem mem_posetBlockSupport_iff {ι A : Type*} (P : PartialOrder ι)
    (π : ι → ℕ) [Zero A] (u : ((i : ι) × Fin (π i)) → A) (i : ι) :
    i ∈ posetBlockSupport P π u ↔ ∃ j : ι, blockSlice π u j ≠ 0 ∧ P.le i j := by
  let _ := P.toPreorder; simp [posetBlockSupport_def, mem_lowerClosure]

@[simp] theorem posetBlockSupport_zero {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ) [Zero A] :
    posetBlockSupport P π (0 : ((i : ι) × Fin (π i)) → A) = ⊥ := by
  let _ := P.toPreorder; simp [posetBlockSupport_def]

@[simp] theorem posetBlockSupport_neg {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ)
    [AddGroup A] (u : ((i : ι) × Fin (π i)) → A) :
    posetBlockSupport P π (-u) = posetBlockSupport P π u := by
  let _ := P.toPreorder; simp [posetBlockSupport_def]

theorem posetBlockSupport_add_le {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ)
    [AddZeroClass A] (u v : ((i : ι) × Fin (π i)) → A) :
    posetBlockSupport P π (u + v) ≤ posetBlockSupport P π u ⊔ posetBlockSupport P π v := by
  let _ := P.toPreorder
  rw [posetBlockSupport_def, posetBlockSupport_def, posetBlockSupport_def, ← lowerClosure_union]
  exact lowerClosure_mono (blockSupport_add_subset π u v)

theorem posetBlockSupport_le_iff {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ) [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) (I : @LowerSet ι P.toLE) :
    posetBlockSupport P π u ≤ I ↔ blockSupport π u ⊆ (I : Set ι) := by
  let _ := P.toPreorder; rw [posetBlockSupport_def]; exact lowerClosure_le

theorem blockSupport_subset_posetBlockSupport {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ)
    [Zero A] (u : ((i : ι) × Fin (π i)) → A) :
    blockSupport π u ⊆ (posetBlockSupport P π u : Set ι) := by
  let _ := P.toPreorder; rw [posetBlockSupport_def]; exact subset_lowerClosure

@[simp] theorem posetBlockSupport_eq_bot_iff {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ)
    [Zero A] (u : ((i : ι) × Fin (π i)) → A) : posetBlockSupport P π u = ⊥ ↔ u = 0 := by
  let _ := P.toPreorder
  rw [← SetLike.coe_set_eq, LowerSet.coe_bot, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ (blockSupport_eq_empty_iff π u).mp (Set.eq_empty_iff_forall_notMem.mpr
    fun i hi ↦ h i (blockSupport_subset_posetBlockSupport P π u hi)), ?_⟩
  rintro rfl i hi; simp at hi

theorem posetBlockSupport_smul_eq {ι R A : Type*} (P : PartialOrder ι) (π : ι → ℕ) [Zero R]
    [Zero A] [SMulZeroClass R A] [NoZeroSMulDivisors R A] {c : R} (hc : c ≠ 0)
    (u : ((i : ι) × Fin (π i)) → A) :
    posetBlockSupport P π (c • u) = posetBlockSupport P π u := by
  rw [posetBlockSupport_def, blockSupport_smul_eq π hc u, posetBlockSupport_def]

/-- The `(P, π)`-poset-block weight of `u` is `Nat.card (posetBlockSupport P π u)`. -/
noncomputable def posetBlockWeight {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ) [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) : ℕ := Nat.card (posetBlockSupport P π u)

theorem posetBlockWeight_def {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ) [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) :
    posetBlockWeight P π u = Nat.card (posetBlockSupport P π u) := by rfl

@[simp] theorem posetBlockWeight_zero {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ) [Zero A] :
    posetBlockWeight P π (0 : ((i : ι) × Fin (π i)) → A) = 0 := by
  let _ := P.toPreorder; rw [posetBlockWeight_def, posetBlockSupport_zero]; simp

@[simp] theorem posetBlockWeight_neg {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ)
    [AddGroup A] (u : ((i : ι) × Fin (π i)) → A) :
    posetBlockWeight P π (-u) = posetBlockWeight P π u := by
  rw [posetBlockWeight_def, posetBlockSupport_neg, posetBlockWeight_def]

theorem posetBlockWeight_add_le {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ) [Finite ι]
    [AddZeroClass A] (u v : ((i : ι) × Fin (π i)) → A) :
    posetBlockWeight P π (u + v) ≤ posetBlockWeight P π u + posetBlockWeight P π v := by
  let _ := P.toPreorder
  have hsub : (posetBlockSupport P π (u + v) : Set ι) ⊆
      (posetBlockSupport P π u : Set ι) ∪ (posetBlockSupport P π v : Set ι) :=
    posetBlockSupport_add_le P π u v
  change Nat.card (posetBlockSupport P π (u + v) : Set ι) ≤
    Nat.card (posetBlockSupport P π u : Set ι) + Nat.card (posetBlockSupport P π v : Set ι)
  simp only [Nat.card_coe_set_eq]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)

@[simp] theorem posetBlockWeight_eq_zero_iff {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ)
    [Finite ι] [Zero A] (u : ((i : ι) × Fin (π i)) → A) :
    posetBlockWeight P π u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ by_contra fun hu ↦ ?_, fun hu ↦ hu ▸ posetBlockWeight_zero P π⟩
  obtain ⟨i, hi⟩ := Set.ne_empty_iff_nonempty.mp ((blockSupport_eq_empty_iff π u).not.mpr hu)
  let _ : Nonempty (posetBlockSupport P π u) :=
    ⟨⟨i, blockSupport_subset_posetBlockSupport P π u hi⟩⟩
  exact absurd (h ▸ (Nat.card_pos : 0 < Nat.card (posetBlockSupport P π u))) (Nat.lt_irrefl 0)

@[simp] theorem posetBlockWeight_pos_iff {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ)
    [Finite ι] [Zero A] (u : ((i : ι) × Fin (π i)) → A) :
    0 < posetBlockWeight P π u ↔ u ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, posetBlockWeight_eq_zero_iff]

theorem posetBlockWeight_le_card {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ) [Fintype ι]
    [Zero A] (u : ((i : ι) × Fin (π i)) → A) : posetBlockWeight P π u ≤ Fintype.card ι := by
  rw [posetBlockWeight_def, ← @Nat.card_eq_fintype_card ι]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Poset-block weight is monotone with respect to strengthening the partial order. -/
theorem posetBlockWeight_mono {ι A : Type*} {P₁ P₂ : PartialOrder ι} (π : ι → ℕ)
    [Finite ι] [Zero A] (hP : ∀ i j, P₁.le i j → P₂.le i j)
    (u : ((i : ι) × Fin (π i)) → A) : posetBlockWeight P₁ π u ≤ posetBlockWeight P₂ π u := by
  have hsub : (posetBlockSupport P₁ π u : Set ι) ⊆ (posetBlockSupport P₂ π u : Set ι) :=
    fun i hi ↦ let ⟨j, hj, hij⟩ := (mem_posetBlockSupport_iff P₁ π u i).mp hi
      (mem_posetBlockSupport_iff P₂ π u i).mpr ⟨j, hj, hP i j hij⟩
  exact Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)

theorem posetBlockWeight_smul_eq {ι R A : Type*} (P : PartialOrder ι) (π : ι → ℕ) [Zero R]
    [Zero A] [SMulZeroClass R A] [NoZeroSMulDivisors R A] {c : R} (hc : c ≠ 0)
    (u : ((i : ι) × Fin (π i)) → A) : posetBlockWeight P π (c • u) = posetBlockWeight P π u := by
  rw [posetBlockWeight_def, posetBlockSupport_smul_eq P π hc u, posetBlockWeight_def]

/-- The `(P, π)`-poset-block distance between `u` and `v` is `posetBlockWeight P π (u - v)`. -/
noncomputable def posetBlockDist {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ) [Zero A]
    [Sub A] (u v : ((i : ι) × Fin (π i)) → A) : ℕ := posetBlockWeight P π (u - v)

theorem posetBlockDist_def {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ) [Zero A] [Sub A]
    (u v : ((i : ι) × Fin (π i)) → A) :
    posetBlockDist P π u v = posetBlockWeight P π (u - v) := by rfl

@[simp] theorem posetBlockDist_self {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ)
    [AddGroup A] (u : ((i : ι) × Fin (π i)) → A) : posetBlockDist P π u u = 0 := by
  rw [posetBlockDist_def, sub_self, posetBlockWeight_zero]

theorem posetBlockDist_comm {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ) [AddGroup A]
    (u v : ((i : ι) × Fin (π i)) → A) : posetBlockDist P π u v = posetBlockDist P π v u := by
  rw [posetBlockDist_def, posetBlockDist_def, ← neg_sub v u, posetBlockWeight_neg]

/-- Poset-block distance satisfies the triangle inequality on finite block index types. -/
theorem posetBlockDist_triangle {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ) [Finite ι]
    [AddGroup A] (u v w : ((i : ι) × Fin (π i)) → A) :
    posetBlockDist P π u w ≤ posetBlockDist P π u v + posetBlockDist P π v w := by
  rw [posetBlockDist_def, posetBlockDist_def, posetBlockDist_def, ← sub_add_sub_cancel u v w]
  exact posetBlockWeight_add_le P π (u - v) (v - w)

@[simp] theorem posetBlockDist_eq_zero_iff {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ)
    [Finite ι] [AddGroup A] (u v : ((i : ι) × Fin (π i)) → A) :
    posetBlockDist P π u v = 0 ↔ u = v := by
  rw [posetBlockDist_def, posetBlockWeight_eq_zero_iff, sub_eq_zero]

end PosetBlockMetric

/-! ### Specializations and Isometric Block Relabeling -/

section SpecializationsAndRelabeling

private theorem map_euclideanDual_of_dotProduct {α β R : Type*} [CommSemiring R]
    [Fintype α] [Fintype β] (e : (α → R) ≃ₗ[R] (β → R))
    (he : ∀ u v, e u ⬝ᵥ e v = u ⬝ᵥ v) (C : TauCeti.LinearCode R α) :
    Submodule.map e.toLinearMap (Submodule.euclideanDual C) =
      Submodule.euclideanDual (Submodule.map e.toLinearMap C) := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Submodule.mem_euclideanDual,
    Submodule.mem_euclideanDual]
  constructor
  · rintro h w ⟨u, hu, rfl⟩; change e u ⬝ᵥ e x = 0; rw [he]; exact h u hu
  · intro h u hu; rw [← he]; exact h (e u) (Submodule.mem_map_of_mem hu)

/-- Equivalence identifying words with unit blocks `π ≡ 1` with plain words on `ι`. -/
def unitBlockEquiv {ι A : Type*} : (((_ : ι) × Fin 1) → A) ≃ (ι → A) :=
  { toFun := fun u i ↦ u ⟨i, 0⟩, invFun := fun x p ↦ x p.1,
    left_inv := fun u ↦ funext fun ⟨i, j⟩ ↦ congrArg (fun k ↦ u ⟨i, k⟩) (Fin.eq_zero j).symm,
    right_inv := fun _ ↦ rfl }

@[simp, grind =] theorem unitBlockEquiv_apply {ι A : Type*} (u : ((_ : ι) × Fin 1) → A)
    (i : ι) : unitBlockEquiv u i = u ⟨i, 0⟩ := by rfl

@[simp, grind =] theorem unitBlockEquiv_symm_apply {ι A : Type*} (x : ι → A)
    (p : (_ : ι) × Fin 1) : unitBlockEquiv.symm x p = x p.1 := by rfl

/-- Linear equivalence identifying words with unit blocks `π ≡ 1` with `ι → F`. -/
def unitBlockLinearEquiv {ι F : Type*} [Semiring F] :
    (((_ : ι) × Fin 1) → F) ≃ₗ[F] (ι → F) :=
  { toEquiv := unitBlockEquiv, map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }

@[simp, grind =] theorem unitBlockLinearEquiv_apply {ι F : Type*} [Semiring F]
    (u : ((_ : ι) × Fin 1) → F) : unitBlockLinearEquiv u = unitBlockEquiv u := by rfl

@[simp, grind =] theorem unitBlockLinearEquiv_symm_apply {ι F : Type*} [Semiring F]
    (x : ι → F) : (unitBlockLinearEquiv (F := F) (ι := ι)).symm x = unitBlockEquiv.symm x := by
  rfl

private theorem blockSupport_unit_eq {ι A : Type*} [Zero A] (u : ((_ : ι) × Fin 1) → A) :
    blockSupport (fun _ ↦ 1) u = Function.support (unitBlockEquiv u) := by
  ext i; rw [mem_blockSupport_iff_exists, Function.mem_support, unitBlockEquiv_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ Fin.eq_zero j ▸ hj, fun hi ↦ ⟨0, hi⟩⟩

theorem posetBlockSupport_unit_eq {ι A : Type*} (P : PartialOrder ι) [Zero A]
    (u : ((_ : ι) × Fin 1) → A) :
    posetBlockSupport P (fun _ ↦ 1) u = PosetCode.posetSupport P (unitBlockEquiv u) := by
  rw [posetBlockSupport_def, blockSupport_unit_eq, PosetCode.posetSupport_def]

/-- When `π ≡ 1`, poset-block weight coincides with `PosetCode.posetWeight`. -/
theorem posetBlockWeight_unit_eq {ι A : Type*} (P : PartialOrder ι) [Zero A]
    (u : ((_ : ι) × Fin 1) → A) :
    posetBlockWeight P (fun _ ↦ 1) u = PosetCode.posetWeight P (unitBlockEquiv u) := by
  rw [posetBlockWeight_def, posetBlockSupport_unit_eq, PosetCode.posetWeight_def]

/-- `unitBlockEquiv` preserves the Euclidean dot product. -/
theorem dotProduct_unitBlockEquiv {ι F : Type*} [Fintype ι] [NonUnitalNonAssocSemiring F]
    (u v : ((_ : ι) × Fin 1) → F) : unitBlockEquiv u ⬝ᵥ unitBlockEquiv v = u ⬝ᵥ v := by
  rw [dotProduct, dotProduct]; symm
  let e : ((_ : ι) × Fin 1) ≃ ι :=
    { toFun := Sigma.fst, invFun := fun i ↦ ⟨i, 0⟩,
      left_inv := fun ⟨_, j⟩ ↦ Sigma.ext rfl (by rw [Fin.eq_zero j]), right_inv := fun _ ↦ rfl }
  exact (Equiv.sum_comp e.symm (fun p ↦ u p * v p)).symm

/-- Mapping along `unitBlockLinearEquiv` commutes with `Submodule.euclideanDual`. -/
theorem map_euclideanDual_unitBlockLinearEquiv {ι R : Type*} [CommSemiring R] [Fintype ι]
    (C : TauCeti.LinearCode R ((_ : ι) × Fin 1)) :
    Submodule.map (unitBlockLinearEquiv (F := R)).toLinearMap (Submodule.euclideanDual C) =
      Submodule.euclideanDual (Submodule.map (unitBlockLinearEquiv (F := R)).toLinearMap C) :=
  map_euclideanDual_of_dotProduct unitBlockLinearEquiv dotProduct_unitBlockEquiv C

@[simp] theorem posetBlockSupport_discreteOrder {ι A : Type*} (π : ι → ℕ) [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) :
    (posetBlockSupport (PosetCode.discreteOrder ι) π u : Set ι) = blockSupport π u := by
  ext i; simp

@[simp] theorem posetBlockWeight_discreteOrder {ι A : Type*} (π : ι → ℕ) [Zero A]
    (u : ((i : ι) × Fin (π i)) → A) :
    posetBlockWeight (PosetCode.discreteOrder ι) π u = Nat.card (blockSupport π u) := by
  rw [posetBlockWeight_def]
  change Nat.card (posetBlockSupport (PosetCode.discreteOrder ι) π u : Set ι) = _
  rw [posetBlockSupport_discreteOrder]

/-- Coordinate equivalence induced on `(i : ι) × Fin (π i)` by a block bijection `e : ι ≃ κ`. -/
def blockCoordEquiv {ι κ : Type*} (π : ι → ℕ) (e : ι ≃ κ) :
    ((i : ι) × Fin (π i)) ≃ ((j : κ) × Fin (π (e.symm j))) where
  toFun p := ⟨e p.1, Fin.cast (congrArg π (e.symm_apply_apply p.1).symm) p.2⟩
  invFun q := ⟨e.symm q.1, q.2⟩
  left_inv p := Sigma.ext (e.symm_apply_apply p.1)
    ((Fin.heq_ext_iff (congrArg π (e.symm_apply_apply p.1))).mpr rfl)
  right_inv q := Sigma.ext (e.apply_symm_apply q.1)
    ((Fin.heq_ext_iff (congrArg (fun x ↦ π (e.symm x)) (e.apply_symm_apply q.1))).mpr rfl)

@[simp, grind =] theorem blockCoordEquiv_apply {ι κ : Type*} (π : ι → ℕ) (e : ι ≃ κ)
    (p : (i : ι) × Fin (π i)) : blockCoordEquiv π e p =
      ⟨e p.1, Fin.cast (congrArg π (e.symm_apply_apply p.1).symm) p.2⟩ := by rfl

@[simp, grind =] theorem blockCoordEquiv_symm_apply {ι κ : Type*} (π : ι → ℕ) (e : ι ≃ κ)
    (q : (j : κ) × Fin (π (e.symm j))) :
    (blockCoordEquiv π e).symm q = ⟨e.symm q.1, q.2⟩ := by rfl

/-- Equivalence on word spaces induced by a block bijection `e : ι ≃ κ` over any alphabet `A`. -/
def blockPermFunEquiv {ι κ A : Type*} (π : ι → ℕ) (e : ι ≃ κ) :
    (((i : ι) × Fin (π i)) → A) ≃ (((j : κ) × Fin (π (e.symm j))) → A) :=
  Equiv.arrowCongr (blockCoordEquiv π e) (Equiv.refl A)

@[simp, grind =] theorem blockPermFunEquiv_apply {ι κ A : Type*} (π : ι → ℕ) (e : ι ≃ κ)
    (u : ((i : ι) × Fin (π i)) → A) (q : (j : κ) × Fin (π (e.symm j))) :
    blockPermFunEquiv π e u q = u ⟨e.symm q.1, q.2⟩ := by rfl

@[simp, grind =] theorem blockPermFunEquiv_symm_apply {ι κ A : Type*} (π : ι → ℕ) (e : ι ≃ κ)
    (w : ((j : κ) × Fin (π (e.symm j))) → A) (p : (i : ι) × Fin (π i)) :
    (blockPermFunEquiv π e).symm w p =
      w ⟨e p.1, Fin.cast (congrArg π (e.symm_apply_apply p.1).symm) p.2⟩ := by rfl

/-- Linear equivalence on word spaces induced by a block bijection `e : ι ≃ κ`. -/
def blockPermEquiv {ι κ F : Type*} (π : ι → ℕ) (e : ι ≃ κ) [Semiring F] :
    (((i : ι) × Fin (π i)) → F) ≃ₗ[F] (((j : κ) × Fin (π (e.symm j))) → F) :=
  { toEquiv := blockPermFunEquiv π e, map_add' := fun _ _ ↦ by rfl,
    map_smul' := fun _ _ ↦ by rfl }

@[simp, grind =] theorem blockPermEquiv_apply {ι κ F : Type*} (π : ι → ℕ) (e : ι ≃ κ)
    [Semiring F] (u : ((i : ι) × Fin (π i)) → F) :
    blockPermEquiv π e u = blockPermFunEquiv π e u := by rfl

@[simp, grind =] theorem blockPermEquiv_symm_apply {ι κ F : Type*} (π : ι → ℕ) (e : ι ≃ κ)
    [Semiring F] (w : ((j : κ) × Fin (π (e.symm j))) → F) :
    (blockPermEquiv (F := F) π e).symm w = (blockPermFunEquiv π e).symm w := by rfl

/-- `blockPermEquiv` preserves the Euclidean dot product. -/
theorem dotProduct_blockPermEquiv {ι κ F : Type*} [Fintype ι] [Fintype κ] [Semiring F]
    (π : ι → ℕ) (e : ι ≃ κ) (u v : ((i : ι) × Fin (π i)) → F) :
    blockPermEquiv π e u ⬝ᵥ blockPermEquiv π e v = u ⬝ᵥ v :=
  Equiv.sum_comp (blockCoordEquiv π e).symm (fun p ↦ u p * v p)

/-- Mapping along `blockPermEquiv` commutes with `Submodule.euclideanDual`. -/
theorem map_euclideanDual_blockPermEquiv {ι κ R : Type*} [CommSemiring R] [Fintype ι]
    [Fintype κ] (π : ι → ℕ) (e : ι ≃ κ) (C : TauCeti.LinearCode R ((i : ι) × Fin (π i))) :
    Submodule.map (blockPermEquiv π e).toLinearMap (Submodule.euclideanDual C) =
      Submodule.euclideanDual (Submodule.map (blockPermEquiv π e).toLinearMap C) :=
  map_euclideanDual_of_dotProduct (blockPermEquiv π e) (dotProduct_blockPermEquiv π e) C

private theorem posetBlockWeight_blockPerm_of_iff {ι κ A : Type*} {P : PartialOrder ι}
    {Q : PartialOrder κ} (π : ι → ℕ) [Zero A] (e : ι ≃ κ)
    (he : ∀ a b, Q.le (e a) (e b) ↔ P.le a b) (u : ((i : ι) × Fin (π i)) → A) :
    posetBlockWeight Q (fun k ↦ π (e.symm k)) (blockPermFunEquiv π e u) =
      posetBlockWeight P π u := by
  have hiff : ∀ j : κ, j ∈ posetBlockSupport Q (fun k ↦ π (e.symm k)) (blockPermFunEquiv π e u) ↔
      e.symm j ∈ posetBlockSupport P π u := fun j ↦ by
    rw [mem_posetBlockSupport_iff, mem_posetBlockSupport_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, hjk⟩; refine ⟨e.symm k, hk, ?_⟩
      rwa [← he (e.symm j) (e.symm k), e.apply_symm_apply, e.apply_symm_apply]
    · rintro ⟨i, hi, hij⟩; refine ⟨e i, ?_, (e.apply_symm_apply j) ▸ (he (e.symm j) i).mpr hij⟩
      change blockSlice π u (e.symm (e i)) ≠ 0; rwa [e.symm_apply_apply]
  exact Nat.card_congr
    { toFun := fun ⟨j, hj⟩ ↦ ⟨e.symm j, (hiff j).mp hj⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨e i, (hiff (e i)).mpr (by rwa [e.symm_apply_apply])⟩
      left_inv := fun ⟨j, _⟩ ↦ Subtype.ext (e.apply_symm_apply j)
      right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (e.symm_apply_apply i) }

theorem posetBlockWeight_blockPermFunEquiv {ι κ A : Type*} {P : PartialOrder ι}
    {Q : PartialOrder κ} (π : ι → ℕ) [Zero A] (e : @OrderIso ι κ P.toLE Q.toLE)
    (u : ((i : ι) × Fin (π i)) → A) :
    posetBlockWeight Q (fun k ↦ π (e.toEquiv.symm k)) (blockPermFunEquiv π e.toEquiv u) =
      posetBlockWeight P π u :=
  posetBlockWeight_blockPerm_of_iff π e.toEquiv (fun _ _ ↦ e.map_rel_iff) u

/-- Order-isomorphic block relabeling via `blockPermEquiv` preserves poset-block weight. -/
theorem posetBlockWeight_blockPermEquiv {ι κ F : Type*} {P : PartialOrder ι}
    {Q : PartialOrder κ} (π : ι → ℕ) [Semiring F] (e : @OrderIso ι κ P.toLE Q.toLE)
    (u : ((i : ι) × Fin (π i)) → F) :
    posetBlockWeight Q (fun k ↦ π (e.toEquiv.symm k)) (blockPermEquiv π e.toEquiv u) =
      posetBlockWeight P π u := posetBlockWeight_blockPermFunEquiv π e u

private def blockCastEquiv {κ F : Type*} {π₁ π₂ : κ → ℕ} (hπ : ∀ j, π₁ j = π₂ j) [Semiring F] :
    (((j : κ) × Fin (π₁ j)) → F) ≃ₗ[F] (((j : κ) × Fin (π₂ j)) → F) :=
  { toEquiv := Equiv.arrowCongr (Equiv.sigmaCongrRight fun j ↦ finCongr (hπ j)) (Equiv.refl F),
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem map_euclideanDual_blockCastEquiv {κ R : Type*} [CommSemiring R] [Fintype κ]
    {π₁ π₂ : κ → ℕ} (hπ : ∀ j, π₁ j = π₂ j) (C : TauCeti.LinearCode R ((j : κ) × Fin (π₁ j))) :
    Submodule.map (blockCastEquiv hπ).toLinearMap (Submodule.euclideanDual C) =
      Submodule.euclideanDual (Submodule.map (blockCastEquiv hπ).toLinearMap C) :=
  map_euclideanDual_of_dotProduct (blockCastEquiv hπ)
    (fun u v ↦ Equiv.sum_comp (Equiv.sigmaCongrRight fun j ↦ finCongr (hπ j)).symm
      (fun p ↦ u p * v p)) C

private theorem posetBlockWeight_blockCastEquiv {κ F : Type*} (Q : PartialOrder κ) [Semiring F]
    {π₁ π₂ : κ → ℕ} (hπ : ∀ j, π₁ j = π₂ j) (u : ((j : κ) × Fin (π₁ j)) → F) :
    posetBlockWeight Q π₂ (blockCastEquiv hπ u) = posetBlockWeight Q π₁ u := by
  have hsupp : blockSupport π₂ (blockCastEquiv hπ u) = blockSupport π₁ u := by
    ext j; simp only [mem_blockSupport_iff_exists]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨(finCongr (hπ j)).symm k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨finCongr (hπ j) k, ?_⟩⟩
    change u ⟨j, (finCongr (hπ j)).symm (finCongr (hπ j) k)⟩ ≠ 0
    rwa [Equiv.symm_apply_apply]
  rw [posetBlockWeight_def, posetBlockSupport_def, hsupp, ← posetBlockSupport_def,
    posetBlockWeight_def]

end SpecializationsAndRelabeling

/-! ### Weight Distribution, Weight Enumerator Polynomial, and MacWilliams-Type Identity -/

section WeightPolynomialAndMacWilliams

/-- The `(P, π)`-poset-block weight distribution of `C` at weight `w`. -/
noncomputable def posetBlockWeightDistribution {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ)
    [Zero A] (C : Set (((i : ι) × Fin (π i)) → A)) (w : ℕ) : ℕ :=
  Nat.card {u : ((i : ι) × Fin (π i)) → A // u ∈ C ∧ posetBlockWeight P π u = w}

theorem posetBlockWeightDistribution_def {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ)
    [Zero A] (C : Set (((i : ι) × Fin (π i)) → A)) (w : ℕ) :
    posetBlockWeightDistribution P π C w =
      Nat.card {u : ((i : ι) × Fin (π i)) → A // u ∈ C ∧ posetBlockWeight P π u = w} := by rfl

theorem posetBlockWeightDistribution_eq_card_filter {ι A : Type*} (P : PartialOrder ι)
    (π : ι → ℕ) [Zero A] {C : Set (((i : ι) × Fin (π i)) → A)} (hC : C.Finite) (w : ℕ) :
    posetBlockWeightDistribution P π C w = #{u ∈ hC.toFinset | posetBlockWeight P π u = w} := by
  classical
  rw [posetBlockWeightDistribution_def]
  refine (Nat.card_eq_card_finite_toFinset
    (hC.subset (t := {u | u ∈ C ∧ posetBlockWeight P π u = w}) fun _ hu ↦ hu.1)).trans ?_
  congr 1; ext u; simp

@[simp] theorem posetBlockWeightDistribution_zero {ι A : Type*} (P : PartialOrder ι)
    (π : ι → ℕ) [Finite ι] [Zero A] {C : Set (((i : ι) × Fin (π i)) → A)} (h0 : 0 ∈ C) :
    posetBlockWeightDistribution P π C 0 = 1 := by
  rw [posetBlockWeightDistribution_def, Nat.card_eq_one_iff_exists]
  exact ⟨⟨0, h0, posetBlockWeight_zero P π⟩,
    fun u ↦ Subtype.ext ((posetBlockWeight_eq_zero_iff P π u.val).mp u.property.2)⟩

theorem posetBlockWeightDistribution_eq_zero_of_card_lt {ι A : Type*} (P : PartialOrder ι)
    (π : ι → ℕ) [Fintype ι] [Zero A] (C : Set (((i : ι) × Fin (π i)) → A)) {w : ℕ}
    (hw : Fintype.card ι < w) : posetBlockWeightDistribution P π C w = 0 := by
  rw [posetBlockWeightDistribution_def, Nat.card_eq_zero]
  exact .inl ⟨fun u ↦ ((posetBlockWeight_le_card P π u.val).trans_lt hw).ne u.property.2⟩

theorem posetBlockWeightDistribution_ne_zero_iff {ι A : Type*} (P : PartialOrder ι)
    (π : ι → ℕ) [Zero A] {C : Set (((i : ι) × Fin (π i)) → A)} (hC : C.Finite) {w : ℕ} :
    posetBlockWeightDistribution P π C w ≠ 0 ↔ ∃ u ∈ C, posetBlockWeight P π u = w := by
  classical
  rw [posetBlockWeightDistribution_eq_card_filter P π hC, Ne, Finset.card_eq_zero, ← Ne,
    Finset.ne_empty_iff_nonempty]; simp [Finset.Nonempty]

theorem sum_posetBlockWeightDistribution {ι A : Type*} (P : PartialOrder ι) (π : ι → ℕ)
    [Fintype ι] [Zero A] {C : Set (((i : ι) × Fin (π i)) → A)} (hC : C.Finite) :
    ∑ w ∈ Finset.range (Fintype.card ι + 1),
      posetBlockWeightDistribution P π C w = Nat.card C := by
  classical
  rw [Nat.card_eq_card_finite_toFinset hC, Finset.card_eq_sum_card_fiberwise
    (f := posetBlockWeight P π) (t := Finset.range (Fintype.card ι + 1))
    fun u _ ↦ Finset.mem_range_succ_iff.mpr (posetBlockWeight_le_card P π u)]
  exact Finset.sum_congr rfl fun w _ ↦ posetBlockWeightDistribution_eq_card_filter P π hC w

theorem posetBlockWeightDistribution_image_equiv {ι κ A B : Type*} {P : PartialOrder ι}
    {Q : PartialOrder κ} {π : ι → ℕ} {π' : κ → ℕ} [Zero A] [Zero B]
    (C : Set (((i : ι) × Fin (π i)) → A))
    (f : (((i : ι) × Fin (π i)) → A) ≃ (((j : κ) × Fin (π' j)) → B))
    (hf : ∀ u, posetBlockWeight Q π' (f u) = posetBlockWeight P π u) (w : ℕ) :
    posetBlockWeightDistribution Q π' (f '' C) w = posetBlockWeightDistribution P π C w := by
  rw [posetBlockWeightDistribution_def, posetBlockWeightDistribution_def]
  exact (Nat.card_congr (Equiv.subtypeEquiv f fun u ↦ by simp [hf])).symm

theorem posetBlockWeightDistribution_congr_orderIso {ι κ A : Type*} {P : PartialOrder ι}
    {Q : PartialOrder κ} (π : ι → ℕ) [Zero A] (e : @OrderIso ι κ P.toLE Q.toLE)
    (C : Set (((i : ι) × Fin (π i)) → A)) (w : ℕ) :
    posetBlockWeightDistribution Q (fun j ↦ π (e.toEquiv.symm j))
        ((blockPermFunEquiv π e.toEquiv) '' C) w = posetBlockWeightDistribution P π C w :=
  posetBlockWeightDistribution_image_equiv C _ (posetBlockWeight_blockPermFunEquiv π e) w

theorem posetBlockWeightDistribution_unit_eq {ι A : Type*} (P : PartialOrder ι) [Zero A]
    (C : Set (((_ : ι) × Fin 1) → A)) (w : ℕ) :
    posetBlockWeightDistribution P (fun _ ↦ 1) C w =
      Nat.card {x : ι → A // x ∈ unitBlockEquiv '' C ∧ PosetCode.posetWeight P x = w} :=
  Nat.card_congr (Equiv.subtypeEquiv unitBlockEquiv fun _ ↦ by simp [posetBlockWeight_unit_eq])

/-- The one-variable `(P, π)`-poset-block weight enumerator polynomial `∑ w, A_w(C) Y^w`. -/
noncomputable def posetBlockWeightPolynomial {ι A : Type*} [Fintype ι] (P : PartialOrder ι)
    (π : ι → ℕ) [Zero A] (C : Set (((i : ι) × Fin (π i)) → A)) : Polynomial ℤ :=
  ∑ w ∈ Finset.range (Fintype.card ι + 1),
    Polynomial.monomial w (posetBlockWeightDistribution P π C w : ℤ)

theorem posetBlockWeightPolynomial_def {ι A : Type*} [Fintype ι] (P : PartialOrder ι)
    (π : ι → ℕ) [Zero A] (C : Set (((i : ι) × Fin (π i)) → A)) :
    posetBlockWeightPolynomial P π C = ∑ w ∈ Finset.range (Fintype.card ι + 1),
      Polynomial.monomial w (posetBlockWeightDistribution P π C w : ℤ) := by rfl

@[simp, grind =] theorem coeff_posetBlockWeightPolynomial {ι A : Type*} [Fintype ι]
    (P : PartialOrder ι) (π : ι → ℕ) [Zero A] (C : Set (((i : ι) × Fin (π i)) → A)) (w : ℕ) :
    (posetBlockWeightPolynomial P π C).coeff w = posetBlockWeightDistribution P π C w := by
  rw [posetBlockWeightPolynomial_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq, ite_eq_left_iff]; intro hw
  rw [posetBlockWeightDistribution_eq_zero_of_card_lt P π C (by simpa [Nat.lt_succ_iff] using hw),
    Nat.cast_zero]

theorem posetBlockWeightPolynomial_eq_sum {ι A : Type*} [Fintype ι] (P : PartialOrder ι)
    (π : ι → ℕ) [Zero A] {C : Set (((i : ι) × Fin (π i)) → A)} (hC : C.Finite) :
    posetBlockWeightPolynomial P π C =
      ∑ u ∈ hC.toFinset, Polynomial.X ^ posetBlockWeight P π u := by
  classical
  rw [posetBlockWeightPolynomial_def, ← Finset.sum_fiberwise_of_maps_to
    (g := posetBlockWeight P π) (t := Finset.range (Fintype.card ι + 1))
    fun u _ ↦ Finset.mem_range_succ_iff.mpr (posetBlockWeight_le_card P π u)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2], Finset.sum_const,
    posetBlockWeightDistribution_eq_card_filter P π hC, nsmul_eq_mul,
    ← Polynomial.C_mul_X_pow_eq_monomial]; simp

@[simp] theorem eval_one_posetBlockWeightPolynomial {ι A : Type*} [Fintype ι]
    (P : PartialOrder ι) (π : ι → ℕ) [Zero A] {C : Set (((i : ι) × Fin (π i)) → A)}
    (hC : C.Finite) : (posetBlockWeightPolynomial P π C).eval 1 = Nat.card C := by
  simp [posetBlockWeightPolynomial_def, Polynomial.eval_finsetSum,
    ← sum_posetBlockWeightDistribution P π hC]

theorem posetBlockWeightPolynomial_image_equiv {ι κ A B : Type*} [Fintype ι] [Fintype κ]
    {P : PartialOrder ι} {Q : PartialOrder κ} {π : ι → ℕ} {π' : κ → ℕ} [Zero A] [Zero B]
    (hcard : Fintype.card ι = Fintype.card κ) (C : Set (((i : ι) × Fin (π i)) → A))
    (f : (((i : ι) × Fin (π i)) → A) ≃ (((j : κ) × Fin (π' j)) → B))
    (hf : ∀ u, posetBlockWeight Q π' (f u) = posetBlockWeight P π u) :
    posetBlockWeightPolynomial Q π' (f '' C) = posetBlockWeightPolynomial P π C := by
  rw [posetBlockWeightPolynomial_def, posetBlockWeightPolynomial_def, hcard]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [posetBlockWeightDistribution_image_equiv C f hf w]

theorem posetBlockWeightPolynomial_congr_orderIso {ι κ A : Type*} [Fintype ι] [Fintype κ]
    {P : PartialOrder ι} {Q : PartialOrder κ} (π : ι → ℕ) [Zero A]
    (e : @OrderIso ι κ P.toLE Q.toLE) (C : Set (((i : ι) × Fin (π i)) → A)) :
    posetBlockWeightPolynomial Q (fun j ↦ π (e.toEquiv.symm j))
        ((blockPermFunEquiv π e.toEquiv) '' C) = posetBlockWeightPolynomial P π C :=
  posetBlockWeightPolynomial_image_equiv (Fintype.card_congr e.toEquiv) C _
    (posetBlockWeight_blockPermFunEquiv π e)

theorem posetBlockWeightPolynomial_eq_iff_weightDistribution_eq {ι A : Type*} [Fintype ι]
    (P : PartialOrder ι) (π : ι → ℕ) [Zero A] (C₁ C₂ : Set (((i : ι) × Fin (π i)) → A)) :
    posetBlockWeightPolynomial P π C₁ = posetBlockWeightPolynomial P π C₂ ↔
      ∀ w, posetBlockWeightDistribution P π C₁ w = posetBlockWeightDistribution P π C₂ w := by
  refine ⟨fun h w ↦ ?_, fun h ↦ by ext w; simp [h w]⟩
  have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff w) h
  simp only [coeff_posetBlockWeightPolynomial] at hc; exact Int.ofNat.inj hc

theorem posetBlockWeightPolynomial_discreteOrder_unit_eq {ι A : Type*} [Fintype ι] [Zero A]
    [DecidableEq A] (C : Set (((_ : ι) × Fin 1) → A)) :
    posetBlockWeightPolynomial (PosetCode.discreteOrder ι) (fun _ ↦ 1) C =
      (unitBlockEquiv '' C).weightPolynomial := by
  rw [posetBlockWeightPolynomial_def, Set.weightPolynomial_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [posetBlockWeightDistribution_unit_eq, Set.weightDistribution_def]
  congr 1; simp only [PosetCode.posetWeight_discreteOrder]

/-- A pair `(P, π)` over `F` admits a MacWilliams-type identity if codes with equal
`(P, π)`-weight polynomials have duals with equal `(dualOrder P, π)`-weight polynomials. -/
def AdmitsMacWilliamsIdentity (F : Type*) [Field F] {ι : Type*} [Fintype ι]
    (P : PartialOrder ι) (π : ι → ℕ) : Prop :=
  ∀ C₁ C₂ : TauCeti.LinearCode F ((i : ι) × Fin (π i)),
    posetBlockWeightPolynomial P π (C₁ : Set (((i : ι) × Fin (π i)) → F)) =
        posetBlockWeightPolynomial P π (C₂ : Set (((i : ι) × Fin (π i)) → F)) →
      posetBlockWeightPolynomial (dualOrder P) π
          (Submodule.euclideanDual C₁ : Set (((i : ι) × Fin (π i)) → F)) =
        posetBlockWeightPolynomial (dualOrder P) π
          (Submodule.euclideanDual C₂ : Set (((i : ι) × Fin (π i)) → F))

theorem admitsMacWilliamsIdentity_def (F : Type*) [Field F] {ι : Type*}
    [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ) :
    AdmitsMacWilliamsIdentity F P π ↔
      ∀ C₁ C₂ : TauCeti.LinearCode F ((i : ι) × Fin (π i)),
        posetBlockWeightPolynomial P π (C₁ : Set (((i : ι) × Fin (π i)) → F)) =
            posetBlockWeightPolynomial P π (C₂ : Set (((i : ι) × Fin (π i)) → F)) →
          posetBlockWeightPolynomial (dualOrder P) π
              (Submodule.euclideanDual C₁ : Set (((i : ι) × Fin (π i)) → F)) =
            posetBlockWeightPolynomial (dualOrder P) π
              (Submodule.euclideanDual C₂ : Set (((i : ι) × Fin (π i)) → F)) := by rfl

theorem admitsMacWilliamsIdentity_iff (F : Type*) [Field F] {ι : Type*}
    [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ) :
    AdmitsMacWilliamsIdentity F P π ↔
      ∀ C₁ C₂ : TauCeti.LinearCode F ((i : ι) × Fin (π i)),
        (∀ w, posetBlockWeightDistribution P π (C₁ : Set (((i : ι) × Fin (π i)) → F)) w =
            posetBlockWeightDistribution P π (C₂ : Set (((i : ι) × Fin (π i)) → F)) w) →
          ∀ w, posetBlockWeightDistribution (dualOrder P) π
              (Submodule.euclideanDual C₁ : Set (((i : ι) × Fin (π i)) → F)) w =
            posetBlockWeightDistribution (dualOrder P) π
              (Submodule.euclideanDual C₂ : Set (((i : ι) × Fin (π i)) → F)) w := by
  rw [admitsMacWilliamsIdentity_def]
  simp_rw [posetBlockWeightPolynomial_eq_iff_weightDistribution_eq]

private theorem admitsMacWilliamsIdentity_of_orderIso_aux {F : Type*} [Field F]
    {ι κ : Type*} [Fintype ι] [Fintype κ] {P : PartialOrder ι} {Q : PartialOrder κ}
    {π : ι → ℕ} {π' : κ → ℕ} (e : @OrderIso ι κ P.toLE Q.toLE) (hπ : ∀ i, π' (e i) = π i)
    (hMW : AdmitsMacWilliamsIdentity F P π) : AdmitsMacWilliamsIdentity F Q π' := by
  let W₁ := ((i : ι) × Fin (π i)) → F; let W₂ := ((j : κ) × Fin (π' j)) → F
  have hπ' : ∀ j, π (e.toEquiv.symm j) = π' j := fun j ↦
    (hπ (e.symm j)).symm.trans (congrArg π' (e.apply_symm_apply j))
  let Φ : W₁ ≃ₗ[F] W₂ := (blockPermEquiv π e.toEquiv).trans (blockCastEquiv hπ')
  have hΦ_wt (R₀ : PartialOrder ι) (R₁ : PartialOrder κ)
      (heR : ∀ a b, R₁.le (e.toEquiv a) (e.toEquiv b) ↔ R₀.le a b) (u : W₁) :
      posetBlockWeight R₁ π' (Φ u) = posetBlockWeight R₀ π u := by
    change posetBlockWeight R₁ π' (blockCastEquiv hπ' (blockPermEquiv π e.toEquiv u)) = _
    rw [posetBlockWeight_blockCastEquiv R₁ hπ', blockPermEquiv_apply]
    exact posetBlockWeight_blockPerm_of_iff π e.toEquiv heR u
  have hΦ_dual (C : TauCeti.LinearCode F ((i : ι) × Fin (π i))) :
      Submodule.map Φ.toLinearMap (Submodule.euclideanDual C) =
        Submodule.euclideanDual (Submodule.map Φ.toLinearMap C) := by
    have hcomp : Φ.toLinearMap =
        (blockCastEquiv hπ').toLinearMap.comp (blockPermEquiv π e.toEquiv).toLinearMap := rfl
    rw [hcomp, Submodule.map_comp, Submodule.map_comp, map_euclideanDual_blockPermEquiv,
      map_euclideanDual_blockCastEquiv]
  have htr (R₀ : PartialOrder ι) (R₁ : PartialOrder κ)
      (he : ∀ a b, R₁.le (e.toEquiv a) (e.toEquiv b) ↔ R₀.le a b)
      (A₀ : TauCeti.LinearCode F ((i : ι) × Fin (π i))) :
      posetBlockWeightPolynomial R₁ π' ((A₀.map Φ.toLinearMap : Submodule F W₂) : Set W₂) =
        posetBlockWeightPolynomial R₀ π (A₀ : Set W₁) :=
    posetBlockWeightPolynomial_image_equiv (Fintype.card_congr e.toEquiv) (A₀ : Set W₁)
      Φ.toEquiv (hΦ_wt _ _ he)
  rw [admitsMacWilliamsIdentity_def] at hMW ⊢; intro D₁ D₂ hD
  let C₁ := D₁.map Φ.symm.toLinearMap; let C₂ := D₂.map Φ.symm.toLinearMap
  have hCD₁ : C₁.map Φ.toLinearMap = D₁ := by ext y; simp [C₁, Submodule.mem_map_equiv]
  have hCD₂ : C₂.map Φ.toLinearMap = D₂ := by ext y; simp [C₂, Submodule.mem_map_equiv]
  rw [← hCD₁, ← hCD₂, ← hΦ_dual C₁, ← hΦ_dual C₂,
    htr (dualOrder P) (dualOrder Q) (fun _ _ ↦ (dualOrderIso e).map_rel_iff) _,
    htr (dualOrder P) (dualOrder Q) (fun _ _ ↦ (dualOrderIso e).map_rel_iff) _,
    hMW C₁ C₂ (by rw [← htr P Q (fun _ _ ↦ e.map_rel_iff) C₁,
      ← htr P Q (fun _ _ ↦ e.map_rel_iff) C₂, hCD₁, hCD₂, hD])]

/-- Admitting a MacWilliams-type identity is invariant under order isomorphisms compatible with
the block-length function `π`. -/
theorem admitsMacWilliamsIdentity_congr_orderIso (F : Type*) [Field F]
    {ι κ : Type*} [Fintype ι] [Fintype κ] {P : PartialOrder ι} {Q : PartialOrder κ}
    {π : ι → ℕ} {π' : κ → ℕ} (e : @OrderIso ι κ P.toLE Q.toLE) (hπ : ∀ i, π' (e i) = π i) :
    AdmitsMacWilliamsIdentity F P π ↔ AdmitsMacWilliamsIdentity F Q π' :=
  ⟨admitsMacWilliamsIdentity_of_orderIso_aux e hπ,
    admitsMacWilliamsIdentity_of_orderIso_aux e.symm fun j ↦
      (hπ (e.symm j)).symm.trans (congrArg π' (e.apply_symm_apply j))⟩

/-- Every single-block poset-block space (`ι = Fin 1`) admits a MacWilliams-type identity. -/
theorem admitsMacWilliamsIdentity_fin_one (F : Type*) [Field F] [Finite F]
    (P : PartialOrder (Fin 1)) (π : Fin 1 → ℕ) : AdmitsMacWilliamsIdentity F P π := by
  classical
  have hpoly (R₀ : PartialOrder (Fin 1)) (C : TauCeti.LinearCode F ((i : Fin 1) × Fin (π i))) :
      posetBlockWeightPolynomial R₀ π (C : Set (((i : Fin 1) × Fin (π i)) → F)) =
        1 + Polynomial.C ((Nat.card C : ℤ) - 1) * Polynomial.X := by
    have hCfin : (C : Set (((i : Fin 1) × Fin (π i)) → F)).Finite := Set.toFinite _
    have h0 : (0 : ((i : Fin 1) × Fin (π i)) → F) ∈ hCfin.toFinset :=
      hCfin.mem_toFinset.mpr C.zero_mem
    have hwt : ∀ u ∈ hCfin.toFinset.erase 0, posetBlockWeight R₀ π u = 1 := fun u hu ↦ by
      have := (posetBlockWeight_pos_iff R₀ π u).mpr (Finset.mem_erase.mp hu).1
      have : posetBlockWeight R₀ π u ≤ 1 := by simpa using posetBlockWeight_le_card R₀ π u
      omega
    rw [posetBlockWeightPolynomial_eq_sum R₀ π hCfin, ← Finset.add_sum_erase _ _ h0,
      posetBlockWeight_zero, pow_zero, Finset.sum_congr rfl fun u hu ↦ by rw [hwt u hu, pow_one],
      Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem h0,
      (Nat.card_eq_card_finite_toFinset hCfin).symm, Nat.cast_pred Nat.card_pos]; simp
  rw [admitsMacWilliamsIdentity_def]; intro C₁ C₂ hC
  have hcard : Nat.card C₁ = Nat.card C₂ := Int.ofNat.inj <| by
    have hev := congrArg (fun p : Polynomial ℤ ↦ p.eval 1) hC
    rwa [eval_one_posetBlockWeightPolynomial P π (Set.toFinite _),
      eval_one_posetBlockWeightPolynomial P π (Set.toFinite _),
      Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hev
  have hm₁ := Submodule.natCard_mul_natCard_euclideanDual C₁
  have hm₂ := Submodule.natCard_mul_natCard_euclideanDual C₂; rw [hcard] at hm₁
  rw [hpoly (dualOrder P) _, hpoly (dualOrder P) _,
    Nat.eq_of_mul_eq_mul_left Nat.card_pos (hm₁.trans hm₂.symm)]

/-- Every discrete partial order with unit block lengths `π ≡ 1` admits a MacWilliams-type
identity, via `TauCeti`'s classical Hamming MacWilliams identity. -/
theorem admitsMacWilliamsIdentity_discreteOrder_one (F : Type*) [Field F] [Finite F]
    {ι : Type*} [Fintype ι] :
    AdmitsMacWilliamsIdentity F (PosetCode.discreteOrder ι) (fun _ ↦ 1) := by
  classical
  rw [admitsMacWilliamsIdentity_def]; intro C₁ C₂ hC
  let D₁ := C₁.map (unitBlockLinearEquiv (F := F)).toLinearMap
  let D₂ := C₂.map (unitBlockLinearEquiv (F := F)).toLinearMap
  have hW₁ : (D₁ : Set (ι → F)).weightPolynomial = (D₂ : Set (ι → F)).weightPolynomial := by
    change (unitBlockEquiv '' (C₁ : Set (((_ : ι) × Fin 1) → F))).weightPolynomial =
      (unitBlockEquiv '' (C₂ : Set (((_ : ι) × Fin 1) → F))).weightPolynomial
    rw [← posetBlockWeightPolynomial_discreteOrder_unit_eq,
      ← posetBlockWeightPolynomial_discreteOrder_unit_eq]; exact hC
  have henum : (D₁ : Set (ι → F)).weightEnumerator = (D₂ : Set (ι → F)).weightEnumerator := by
    rw [Set.weightEnumerator_def, Set.weightEnumerator_def]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff w) hW₁
    simp only [Set.coeff_weightPolynomial] at hc; rw [Int.ofNat.inj hc]
  have hcard : Nat.card D₁ = Nat.card D₂ := Int.ofNat.inj <| by
    have hev := congrArg (fun p : Polynomial ℤ ↦ p.eval 1) hW₁
    rwa [Set.eval_one_weightPolynomial (Set.toFinite _),
      Set.eval_one_weightPolynomial (Set.toFinite _), Nat.card_coe_set_eq,
      Nat.card_coe_set_eq] at hev
  have hdual_enum : (Submodule.euclideanDual D₁ : Set (ι → F)).weightEnumerator =
      (Submodule.euclideanDual D₂ : Set (ι → F)).weightEnumerator :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') <| by
      rw [Submodule.natCard_mul_weightEnumerator_euclideanDual D₁, henum,
        ← Submodule.natCard_mul_weightEnumerator_euclideanDual D₂, hcard]
  have hd (C : TauCeti.LinearCode F ((_ : ι) × Fin 1)) :
      (Submodule.euclideanDual (C.map (unitBlockLinearEquiv (F := F)).toLinearMap) :
        Set (ι → F)) = unitBlockEquiv '' (Submodule.euclideanDual C : Set _) :=
    congrArg SetLike.coe (map_euclideanDual_unitBlockLinearEquiv C).symm
  rw [dualOrder_discreteOrder, posetBlockWeightPolynomial_discreteOrder_unit_eq,
    posetBlockWeightPolynomial_discreteOrder_unit_eq, ← hd C₁, ← hd C₂,
    ← Set.aeval_weightEnumerator, ← Set.aeval_weightEnumerator, hdual_enum]

end WeightPolynomialAndMacWilliams

/-! ### Concrete Witnesses -/

section Witnesses

private lemma single_ne_zero {π : Fin 2 → ℕ} (p : (k : Fin 2) × Fin (π k)) :
    (Pi.single p (1 : ZMod 2) : ((k : Fin 2) × Fin (π k)) → ZMod 2) ≠ 0 := fun h ↦ by
  classical
  have h0 := congrFun h p; rw [Pi.zero_apply, Pi.single_eq_same] at h0; exact one_ne_zero h0

private lemma posetBlockWeight_single_discrete {π : Fin 2 → ℕ} (i : Fin 2) (j : Fin (π i)) :
    posetBlockWeight (PosetCode.discreteOrder (Fin 2)) π
      (Pi.single (⟨i, j⟩ : (k : Fin 2) × Fin (π k)) (1 : ZMod 2)) = 1 := by
  classical
  have hsupp : blockSupport π (Pi.single (⟨i, j⟩ : (k : Fin 2) × Fin (π k)) (1 : ZMod 2)) =
      {i} := by
    ext k; rw [mem_blockSupport_iff_exists, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hm⟩ ↦ by_contra fun hne ↦ hm (Pi.single_eq_of_ne (fun h ↦
      hne (congrArg Sigma.fst h)) _), ?_⟩
    rintro rfl; exact ⟨j, by rw [Pi.single_eq_same]; exact one_ne_zero⟩
  rw [posetBlockWeight_discreteOrder, hsupp, Nat.card_coe_set_eq, Set.ncard_singleton]

private lemma posetBlockWeightPolynomial_span_singleton {P : PartialOrder (Fin 2)}
    {π : Fin 2 → ℕ} {v : ((k : Fin 2) × Fin (π k)) → ZMod 2} (hv0 : v ≠ 0) :
    posetBlockWeightPolynomial P π
        (Submodule.span (ZMod 2) {v} : Set (((k : Fin 2) × Fin (π k)) → ZMod 2)) =
      1 + Polynomial.X ^ posetBlockWeight P π v := by
  have hfin : (Submodule.span (ZMod 2) {v} :
      Set (((k : Fin 2) × Fin (π k)) → ZMod 2)).Finite := Set.toFinite _
  have hset : hfin.toFinset = {0, v} := by
    ext u; rw [Set.Finite.mem_toFinset, SetLike.mem_coe, Submodule.mem_span_singleton,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ h.elim (fun hu ↦ ⟨0, hu ▸ zero_smul _ _⟩)
      (fun hu ↦ ⟨1, hu ▸ one_smul _ _⟩)⟩
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
    · exact Or.inl (hc.symm.trans (zero_smul _ _))
    · exact Or.inr (hc.symm.trans (one_smul _ _))
  rw [posetBlockWeightPolynomial_eq_sum P π hfin, hset, Finset.sum_pair hv0.symm,
    posetBlockWeight_zero, pow_zero]

/-- Negative witness: a discrete poset on `Fin 2` with unequal block lengths `π = ![1, 2]`
does not admit a MacWilliams-type identity over `ZMod 2`. -/
theorem not_admitsMacWilliamsIdentity_discreteOrder_fin_two :
    ¬ AdmitsMacWilliamsIdentity (ZMod 2) (PosetCode.discreteOrder (Fin 2)) ![1, 2] := by
  classical
  intro hMW
  let π : Fin 2 → ℕ := ![1, 2]; let P := PosetCode.discreteOrder (Fin 2)
  let p0 : (k : Fin 2) × Fin (π k) := ⟨0, ⟨0, by decide⟩⟩
  let p1 : (k : Fin 2) × Fin (π k) := ⟨1, ⟨0, by decide⟩⟩
  let p11 : (k : Fin 2) × Fin (π k) := ⟨1, ⟨1, by decide⟩⟩
  let e₀ : ((k : Fin 2) × Fin (π k)) → ZMod 2 := Pi.single p0 1
  let e₁ : ((k : Fin 2) × Fin (π k)) → ZMod 2 := Pi.single p1 1
  let C₁ : TauCeti.LinearCode (ZMod 2) ((k : Fin 2) × Fin (π k)) := Submodule.span (ZMod 2) {e₀}
  let C₂ : TauCeti.LinearCode (ZMod 2) ((k : Fin 2) × Fin (π k)) := Submodule.span (ZMod 2) {e₁}
  have hC₁₂ : posetBlockWeightPolynomial P π (C₁ : Set (((k : Fin 2) × Fin (π k)) → ZMod 2)) =
      posetBlockWeightPolynomial P π (C₂ : Set (((k : Fin 2) × Fin (π k)) → ZMod 2)) := by
    rw [posetBlockWeightPolynomial_span_singleton (single_ne_zero p0),
      posetBlockWeightPolynomial_span_singleton (single_ne_zero p1),
      posetBlockWeight_single_discrete 0 ⟨0, by decide⟩,
      posetBlockWeight_single_discrete 1 ⟨0, by decide⟩]
  have hcoeff2 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 2)
    ((admitsMacWilliamsIdentity_def _ _ _).mp hMW C₁ C₂ hC₁₂)
  simp only [coeff_posetBlockWeightPolynomial] at hcoeff2
  have hzero₁ : posetBlockWeightDistribution (dualOrder P) π
      (Submodule.euclideanDual C₁ : Set (((k : Fin 2) × Fin (π k)) → ZMod 2)) 2 = 0 := by
    rw [posetBlockWeightDistribution_eq_card_filter _ _ (Set.toFinite _), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro u hu ha
    rw [Set.Finite.mem_toFinset, SetLike.mem_coe, Submodule.mem_euclideanDual] at hu
    have hu0 : u p0 = 0 := by
      simpa [e₀, single_dotProduct] using hu e₀ (Submodule.subset_span (Set.mem_singleton _))
    have hsub : blockSupport π u ⊆ ({1} : Set (Fin 2)) := fun i hi ↦ by
      obtain ⟨j, hj⟩ := (mem_blockSupport_iff_exists π u i).mp hi; fin_cases i
      · exact absurd (by rw [Fin.eq_zero j]; exact hu0) hj
      · exact Set.mem_singleton 1
    rw [dualOrder_discreteOrder, posetBlockWeight_discreteOrder, Nat.card_coe_set_eq] at ha
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_singleton 1)
    omega
  let y : ((k : Fin 2) × Fin (π k)) → ZMod 2 := Pi.single p0 1 + Pi.single p11 1
  have hy_mem : y ∈ Submodule.euclideanDual C₂ := by
    rw [Submodule.mem_euclideanDual_span]; intro x hx; rw [Set.mem_singleton_iff.mp hx]
    change e₁ ⬝ᵥ (Pi.single p0 1 + Pi.single p11 1) = 0
    rw [dotProduct_add, dotProduct_single, dotProduct_single,
      show e₁ p0 = 0 from Pi.single_eq_of_ne (by simp [p0, p1]) _,
      show e₁ p11 = 0 from Pi.single_eq_of_ne (by simp [p1, p11]) _]; simp
  have hy_wt : posetBlockWeight (dualOrder P) π y = 2 := by
    have hsupp : blockSupport π y = Set.univ := by
      ext i; simp only [mem_blockSupport_iff_exists, Set.mem_univ, iff_true]; fin_cases i
      · exact ⟨⟨0, by decide⟩, by simp [y, p0, p11, Pi.single_eq_of_ne]⟩
      · exact ⟨⟨1, by decide⟩, by
          have hp : p11 ≠ p0 := by simp [p0, p11]
          simp [y, p11, Pi.single_eq_of_ne hp]⟩
    rw [dualOrder_discreteOrder, posetBlockWeight_discreteOrder, hsupp, Nat.card_coe_set_eq,
      Set.ncard_univ, Nat.card_fin]
  have hpos₂ : 0 < posetBlockWeightDistribution (dualOrder P) π
      (Submodule.euclideanDual C₂ : Set (((k : Fin 2) × Fin (π k)) → ZMod 2)) 2 :=
    Nat.pos_of_ne_zero <| (posetBlockWeightDistribution_ne_zero_iff _ _ (Set.toFinite _)).mpr
      ⟨y, hy_mem, hy_wt⟩
  rw [hzero₁] at hcoeff2; exact Nat.lt_irrefl 0 ((Int.ofNat.inj hcoeff2) ▸ hpos₂)

/-- Concrete `1`-dimensional poset-block linear code over `ZMod 2` on `Fin 2` with block sizes
`π = ![2, 1]`, spanned by `(0, 0; 1)`. -/
def witnessCodeFinTwo :
    TauCeti.LinearCode (ZMod 2) ((i : Fin 2) × Fin ((![2, 1] : Fin 2 → ℕ) i)) :=
  Submodule.span (ZMod 2)
    {Pi.single (⟨1, (⟨0, by decide⟩ : Fin ((![2, 1] : Fin 2 → ℕ) 1))⟩ :
      (i : Fin 2) × Fin ((![2, 1] : Fin 2 → ℕ) i)) (1 : ZMod 2)}

/-- Under chain order `0 ≤ 1` with `π = ![2, 1]`, `witnessCodeFinTwo` has weight polynomial
`1 + X^2`, whereas under the discrete order it has `1 + X`. -/
theorem witnessCodeFinTwo_posetBlockWeightPolynomial :
    posetBlockWeightPolynomial (inferInstance : PartialOrder (Fin 2)) ![2, 1]
        (witnessCodeFinTwo : Set (((i : Fin 2) × Fin ((![2, 1] : Fin 2 → ℕ) i)) → ZMod 2)) =
        1 + Polynomial.X ^ 2 ∧
      posetBlockWeightPolynomial (PosetCode.discreteOrder (Fin 2)) ![2, 1]
        (witnessCodeFinTwo : Set (((i : Fin 2) × Fin ((![2, 1] : Fin 2 → ℕ) i)) → ZMod 2)) =
        1 + Polynomial.X := by
  classical
  let π : Fin 2 → ℕ := ![2, 1]; let Pchain : PartialOrder (Fin 2) := inferInstance
  let j1 : Fin (π 1) := ⟨0, by decide⟩
  let v : ((i : Fin 2) × Fin (π i)) → ZMod 2 := Pi.single ⟨1, j1⟩ 1
  have hps : (posetBlockSupport Pchain π v : Set (Fin 2)) = Set.univ := by
    ext i; simp only [SetLike.mem_coe, mem_posetBlockSupport_iff, Set.mem_univ, iff_true]
    refine ⟨1, fun h ↦ by have h0 := congrFun h j1; simp [v] at h0, ?_⟩; fin_cases i <;> decide
  have hwt_chain : posetBlockWeight Pchain π v = 2 := by
    rw [posetBlockWeight_def]; change Nat.card (posetBlockSupport Pchain π v : Set (Fin 2)) = 2
    rw [Nat.card_coe_set_eq, hps, Set.ncard_univ, Nat.card_fin]
  refine ⟨?_, ?_⟩
  · change posetBlockWeightPolynomial Pchain π
        (Submodule.span (ZMod 2) {v} : Set (((k : Fin 2) × Fin (π k)) → ZMod 2)) = _
    rw [posetBlockWeightPolynomial_span_singleton (single_ne_zero ⟨1, j1⟩), hwt_chain]
  · change posetBlockWeightPolynomial (PosetCode.discreteOrder (Fin 2)) π
        (Submodule.span (ZMod 2) {v} : Set (((k : Fin 2) × Fin (π k)) → ZMod 2)) = _
    rw [posetBlockWeightPolynomial_span_singleton (single_ne_zero ⟨1, j1⟩),
      posetBlockWeight_single_discrete 1 j1, pow_one]

end Witnesses

end PosetBlock
