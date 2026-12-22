module

public import PaperLib.Order.LinearOrder.LocallyFiniteBlock.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Order.SuccPred.LinearLocallyFinite

/-!
# Order-Isomorphism Classification of Locally Finite Blocks

Every `D`-block `B` in a linear order `α` (`PaperLib.Order.IsDBlock D B`) carries a locally finite
order structure (`PaperLib.Order.IsDBlock.locallyFiniteOrder`). Applying Mathlib's classification
of linear locally finite orders (`Mathlib.Order.SuccPred.LinearLocallyFinite`) yields an exact
4-way classification of `D`-blocks according to whether `B` has a least or greatest element:
- finite (equivalently, order-isomorphic to `Fin d` and `Set.Icc (1 : ℤ) (d : ℤ)` for
  `d = B.ncard`),
- order-isomorphic to `ℕ` and `Set.Ici (1 : ℤ)` (least element, no greatest element),
- order-isomorphic to `ℕᵒᵈ` and `Set.Iic (-1 : ℤ)` (greatest element, no least element),
- order-isomorphic to `ℤ` and `(Set.univ : Set ℤ)` (neither least nor greatest element).

Specializing to subsets `D ⊆ ℤ`, every nonempty subset `D : Set ℤ` is itself a `D`-block,
yielding the trichotomy for infinite subsets of `ℤ`.

## Main declarations

- `PaperLib.Order.orderIsoNatIciOne`, `PaperLib.Order.orderIsoNatDualIicNegOne`,
  `PaperLib.Order.orderIsoFinIccOne`, `PaperLib.Order.orderIsoIntUniv`: canonical order
  isomorphisms between `ℕ`, `ℕᵒᵈ`, `Fin d`, `ℤ` and standard subsets of `ℤ`, with
  `@[simp, grind =]` evaluation APIs.
- `PaperLib.Order.IsDBlock.locallyFiniteOrder`: locally finite order structure on `↥B` for a
  `D`-block `B`.
- `PaperLib.Order.nonempty_orderIso_fin_of_finite`,
  `PaperLib.Order.nonempty_orderIso_fin_ncard_of_finite`,
  `PaperLib.Order.nonempty_orderIso_Icc_one_of_finite`,
  `PaperLib.Order.nonempty_orderIso_Icc_one_ncard_of_finite`: order-isomorphism classification
  of finite subsets of a linear order.
- `PaperLib.Order.IsDBlock.finite_of_isLeast_isGreatest`,
  `PaperLib.Order.IsDBlock.finite_iff_exists_isLeast_and_isGreatest`,
  `PaperLib.Order.IsDBlock.orderIso_nat_of_isLeast_not_isGreatest`,
  `PaperLib.Order.IsDBlock.orderIso_iciOne_of_isLeast_not_isGreatest`,
  `PaperLib.Order.IsDBlock.nonempty_orderIso_iciOne_iff`,
  `PaperLib.Order.IsDBlock.orderIso_natDual_of_not_isLeast_isGreatest`,
  `PaperLib.Order.IsDBlock.orderIso_iicNegOne_of_not_isLeast_isGreatest`,
  `PaperLib.Order.IsDBlock.nonempty_orderIso_iicNegOne_iff`,
  `PaperLib.Order.IsDBlock.orderIso_int_of_not_isLeast_not_isGreatest`,
  `PaperLib.Order.IsDBlock.orderIso_intUniv_of_not_isLeast_not_isGreatest`,
  `PaperLib.Order.IsDBlock.nonempty_orderIso_int_iff`,
  `PaperLib.Order.IsDBlock.nonempty_orderIso_intUniv_iff`,
  `PaperLib.Order.IsDBlock.classification`, `PaperLib.Order.IsDBlock.classification_int`:
  4-way classification of `D`-blocks and exact extremum characterizations.
- `PaperLib.Order.isDBlock_self_of_int`,
  `PaperLib.Order.infinite_int_subset_orderIso_trichotomy`,
  `PaperLib.Order.infinite_int_subset_orderIso_intUniv_iff`,
  `PaperLib.Order.infinite_int_subset_orderIso_iciOne_iff`,
  `PaperLib.Order.infinite_int_subset_orderIso_iicNegOne_iff`: block property for nonempty
  `D ⊆ ℤ` and trichotomy for infinite subsets of `ℤ`.

## References

- Felix Hausdorff, *Grundzüge einer Theorie der geordneten Mengen*, Mathematische Annalen 65
  (1908), 435–505, `doi:10.1007/bf01451165`.
- Roland Fraïssé, *Theory of Relations*, Studies in Logic and the Foundations of Mathematics,
  vol. 118, North-Holland, Amsterdam, 1986.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`, ISBN 0-521-78451-4.
- Richard P. Stanley, *Enumerative Combinatorics*, Cambridge University Press, 2012.
- Herbert B. Enderton, *Elements of Set Theory*, Academic Press, New York, 1977.
-/

public section

namespace PaperLib.Order

section CanonicalOrderIsos

/-- Canonical order isomorphism `ℕ ≃o ↥(Set.Ici (1 : ℤ))`, sending `n` to `n + 1`. -/
@[expose]
def orderIsoNatIciOne : ℕ ≃o ↥(Set.Ici (1 : ℤ)) where
  toFun n := ⟨(n : ℤ) + 1, by simp [Set.mem_Ici]⟩
  invFun z := (z.val - 1).toNat
  left_inv n := by
    dsimp only
    omega
  right_inv z := by
    ext
    dsimp only
    have hz : (1 : ℤ) ≤ z.val := z.property
    omega
  map_rel_iff' := by
    intro a b
    simp [Subtype.mk_le_mk]

@[simp, grind =]
theorem orderIsoNatIciOne_apply (n : ℕ) : (orderIsoNatIciOne n : ℤ) = (n : ℤ) + 1 :=
  rfl

@[simp, grind =]
theorem orderIsoNatIciOne_symm_apply (z : ↥(Set.Ici (1 : ℤ))) :
    orderIsoNatIciOne.symm z = (z.val - 1).toNat :=
  rfl

/-- Canonical order isomorphism `ℕᵒᵈ ≃o ↥(Set.Iic (-1 : ℤ))`, sending `n` to `-n - 1`. -/
@[expose]
def orderIsoNatDualIicNegOne : ℕᵒᵈ ≃o ↥(Set.Iic (-1 : ℤ)) where
  toFun n := ⟨-((OrderDual.ofDual n : ℕ) : ℤ) - 1, by simp only [Set.mem_Iic]; omega⟩
  invFun z := OrderDual.toDual (-z.val - 1).toNat
  left_inv n := by
    apply OrderDual.ofDual_inj.mp
    simp only [OrderDual.ofDual_toDual]
    omega
  right_inv z := by
    ext
    simp only [OrderDual.ofDual_toDual]
    have hz : z.val ≤ (-1 : ℤ) := z.property
    omega
  map_rel_iff' := by
    intro a b
    change -((OrderDual.ofDual a : ℕ) : ℤ) - 1 ≤ -((OrderDual.ofDual b : ℕ) : ℤ) - 1 ↔
      OrderDual.ofDual b ≤ OrderDual.ofDual a
    omega

@[simp, grind =]
theorem orderIsoNatDualIicNegOne_apply (n : ℕᵒᵈ) :
    (orderIsoNatDualIicNegOne n : ℤ) = -((OrderDual.ofDual n : ℕ) : ℤ) - 1 :=
  rfl

@[simp, grind =]
theorem orderIsoNatDualIicNegOne_symm_apply (z : ↥(Set.Iic (-1 : ℤ))) :
    orderIsoNatDualIicNegOne.symm z = OrderDual.toDual (-z.val - 1).toNat :=
  rfl

/-- Canonical order isomorphism `Fin d ≃o ↥(Set.Icc (1 : ℤ) (d : ℤ))`, sending `i` to `i + 1`. -/
@[expose]
def orderIsoFinIccOne (d : ℕ) : Fin d ≃o ↥(Set.Icc (1 : ℤ) (d : ℤ)) where
  toFun i := ⟨(i.val : ℤ) + 1, by simp only [Set.mem_Icc]; omega⟩
  invFun z := ⟨(z.val - 1).toNat, by have hz := z.property; simp only [Set.mem_Icc] at hz; omega⟩
  left_inv i := by
    ext
    dsimp only
    omega
  right_inv z := by
    ext
    dsimp only
    have hz := z.property
    simp only [Set.mem_Icc] at hz
    omega
  map_rel_iff' := by
    intro a b
    simp [Subtype.mk_le_mk]

@[simp, grind =]
theorem orderIsoFinIccOne_apply (d : ℕ) (i : Fin d) :
    (orderIsoFinIccOne d i : ℤ) = (i.val : ℤ) + 1 :=
  rfl

@[simp, grind =]
theorem orderIsoFinIccOne_symm_apply_val (d : ℕ) (z : ↥(Set.Icc (1 : ℤ) (d : ℤ))) :
    ((orderIsoFinIccOne d).symm z).val = (z.val - 1).toNat :=
  rfl

/-- Canonical order isomorphism `ℤ ≃o (Set.univ : Set ℤ)`. -/
@[expose]
def orderIsoIntUniv : ℤ ≃o (Set.univ : Set ℤ) where
  toFun z := ⟨z, trivial⟩
  invFun z := z.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem orderIsoIntUniv_apply (z : ℤ) : (orderIsoIntUniv z : ℤ) = z :=
  rfl

@[simp, grind =]
theorem orderIsoIntUniv_symm_apply (z : (Set.univ : Set ℤ)) :
    orderIsoIntUniv.symm z = z.val :=
  rfl

end CanonicalOrderIsos

section LocallyFiniteAndFinite

variable {α : Type*} [LinearOrder α]

/-- A `D`-block `B` inherits a `LocallyFiniteOrder` structure on `↥B`. Not declared as a global
instance to avoid conflicting with computable `LocallyFiniteOrder` instances on `ℕ` and `ℤ`. -/
@[expose, instance_reducible]
noncomputable def IsDBlock.locallyFiniteOrder {D B : Set α} (hB : IsDBlock D B) :
    LocallyFiniteOrder ↥B :=
  LocallyFiniteOrder.ofFiniteIcc fun a b ↦ by
    have hsub : (Subtype.val : ↥B → α) '' (Set.Icc a b : Set ↥B) ⊆ Set.Icc a.val b.val ∩ B := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hx, x.property⟩
    exact (Set.finite_image_iff Subtype.val_injective.injOn).mp
      ((hB.finite_Icc_inter_self a.property b.property).subset hsub)

/-- Any finite subset `D` of a linear order is order-isomorphic to `Fin hD.toFinset.card`. -/
theorem nonempty_orderIso_fin_of_finite {D : Set α} (hD : D.Finite) :
    Nonempty (↥D ≃o Fin hD.toFinset.card) := by
  let e₁ : ↥D ≃o ↥hD.toFinset :=
    { toFun := fun x ↦ ⟨x.val, hD.mem_toFinset.mpr x.property⟩
      invFun := fun x ↦ ⟨x.val, hD.mem_toFinset.mp x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨e₁.trans (Finset.orderIsoOfFin hD.toFinset rfl).symm⟩

/-- Any finite subset `D` of a linear order is order-isomorphic to `Fin D.ncard`. -/
theorem nonempty_orderIso_fin_ncard_of_finite {D : Set α} (hD : D.Finite) :
    Nonempty (↥D ≃o Fin D.ncard) := by
  rw [Set.ncard_eq_toFinset_card D hD]
  exact nonempty_orderIso_fin_of_finite hD

/-- Any finite subset `D` of a linear order is order-isomorphic to
`Set.Icc (1 : ℤ) (hD.toFinset.card : ℤ)`. -/
theorem nonempty_orderIso_Icc_one_of_finite {D : Set α} (hD : D.Finite) :
    Nonempty (↥D ≃o ↥(Set.Icc (1 : ℤ) (hD.toFinset.card : ℤ))) := by
  rcases nonempty_orderIso_fin_of_finite hD with ⟨e⟩
  exact ⟨e.trans (orderIsoFinIccOne hD.toFinset.card)⟩

/-- Any finite subset `D` of a linear order is order-isomorphic to
`Set.Icc (1 : ℤ) (D.ncard : ℤ)`. -/
theorem nonempty_orderIso_Icc_one_ncard_of_finite {D : Set α} (hD : D.Finite) :
    Nonempty (↥D ≃o ↥(Set.Icc (1 : ℤ) (D.ncard : ℤ))) := by
  rcases nonempty_orderIso_fin_ncard_of_finite hD with ⟨e⟩
  exact ⟨e.trans (orderIsoFinIccOne D.ncard)⟩

end LocallyFiniteAndFinite

section Classification

variable {α : Type*} [LinearOrder α]

private lemma noMaxOrder_of_not_exists_isGreatest {B : Set α}
    (hnomax : ¬ ∃ M, IsGreatest B M) : NoMaxOrder ↥B :=
  ⟨fun a ↦ by
    by_contra h
    push Not at h
    exact hnomax ⟨a.val, a.property, fun x hx ↦ h ⟨x, hx⟩⟩⟩

private lemma noMinOrder_of_not_exists_isLeast {B : Set α}
    (hnomin : ¬ ∃ m, IsLeast B m) : NoMinOrder ↥B :=
  ⟨fun a ↦ by
    by_contra h
    push Not at h
    exact hnomin ⟨a.val, a.property, fun x hx ↦ h ⟨x, hx⟩⟩⟩

/-- A `D`-block with both a least element and a greatest element is finite. -/
theorem IsDBlock.finite_of_isLeast_isGreatest {D B : Set α} (hB : IsDBlock D B)
    (hmin : ∃ m, IsLeast B m) (hmax : ∃ M, IsGreatest B M) : B.Finite := by
  rcases hmin with ⟨m, hmB, hmle⟩
  rcases hmax with ⟨M, hMB, hMge⟩
  exact (hB.finite_Icc_inter_self hmB hMB).subset fun x hx ↦ ⟨⟨hmle hx, hMge hx⟩, hx⟩

/-- A `D`-block is finite if and only if it has both a least element and a greatest element. -/
theorem IsDBlock.finite_iff_exists_isLeast_and_isGreatest {D B : Set α} (hB : IsDBlock D B) :
    B.Finite ↔ (∃ m, IsLeast B m) ∧ (∃ M, IsGreatest B M) := by
  refine ⟨fun hfin ↦ ?_, fun ⟨hmin, hmax⟩ ↦ hB.finite_of_isLeast_isGreatest hmin hmax⟩
  rcases hB.nonempty with ⟨a, ha⟩
  have hne : hfin.toFinset.Nonempty := ⟨a, hfin.mem_toFinset.mpr ha⟩
  refine ⟨⟨hfin.toFinset.min' hne, hfin.mem_toFinset.mp (Finset.min'_mem _ hne),
    fun x hx ↦ Finset.min'_le _ _ (hfin.mem_toFinset.mpr hx)⟩,
    ⟨hfin.toFinset.max' hne, hfin.mem_toFinset.mp (Finset.max'_mem _ hne),
    fun x hx ↦ Finset.le_max' _ _ (hfin.mem_toFinset.mpr hx)⟩⟩

/-- A `D`-block with a least element and no greatest element is order-isomorphic to `ℕ`. -/
theorem IsDBlock.orderIso_nat_of_isLeast_not_isGreatest {D B : Set α} (hB : IsDBlock D B)
    (hmin : ∃ m, IsLeast B m) (hnomax : ¬ ∃ M, IsGreatest B M) :
    Nonempty (↥B ≃o ℕ) := by
  rcases hmin with ⟨m, hmB, hmle⟩
  let _ : LocallyFiniteOrder ↥B := hB.locallyFiniteOrder
  let _ : SuccOrder ↥B := LinearLocallyFiniteOrder.succOrder ↥B
  let _ : PredOrder ↥B := LinearLocallyFiniteOrder.predOrder ↥B
  let _ : Bot ↥B := ⟨⟨m, hmB⟩⟩
  let _ : OrderBot ↥B := ⟨fun x ↦ hmle x.property⟩
  let _ : NoMaxOrder ↥B := noMaxOrder_of_not_exists_isGreatest hnomax
  exact ⟨orderIsoNatOfLinearSuccPredArch⟩

/-- A `D`-block with a least element and no greatest element is order-isomorphic to
`Set.Ici (1 : ℤ)`. -/
theorem IsDBlock.orderIso_iciOne_of_isLeast_not_isGreatest {D B : Set α} (hB : IsDBlock D B)
    (hmin : ∃ m, IsLeast B m) (hnomax : ¬ ∃ M, IsGreatest B M) :
    Nonempty (↥B ≃o ↥(Set.Ici (1 : ℤ))) := by
  rcases hB.orderIso_nat_of_isLeast_not_isGreatest hmin hnomax with ⟨e⟩
  exact ⟨e.trans orderIsoNatIciOne⟩

/-- A `D`-block is order-isomorphic to `Set.Ici (1 : ℤ)` if and only if it has a least element
and no greatest element. -/
theorem IsDBlock.nonempty_orderIso_iciOne_iff {D B : Set α} (hB : IsDBlock D B) :
    Nonempty (↥B ≃o ↥(Set.Ici (1 : ℤ))) ↔ (∃ m, IsLeast B m) ∧ ¬ ∃ M, IsGreatest B M := by
  refine ⟨fun ⟨e⟩ ↦ ⟨?_, ?_⟩, fun ⟨hmin, hnomax⟩ ↦
    hB.orderIso_iciOne_of_isLeast_not_isGreatest hmin hnomax⟩
  · let one : ↥(Set.Ici (1 : ℤ)) := ⟨1, Set.mem_Ici.mpr le_rfl⟩
    refine ⟨(e.symm one).val, (e.symm one).property, fun x hx ↦ ?_⟩
    exact e.symm_apply_le.mpr (show one ≤ e ⟨x, hx⟩ from Set.mem_Ici.mp (e ⟨x, hx⟩).property)
  · rintro ⟨M, hMB, hMge⟩
    let z : ↥(Set.Ici (1 : ℤ)) := e ⟨M, hMB⟩
    let z' : ↥(Set.Ici (1 : ℤ)) :=
      ⟨z.val + 1, Set.mem_Ici.mpr (by have hz : (1 : ℤ) ≤ z.val := z.property; omega)⟩
    have hle : e.symm z' ≤ ⟨M, hMB⟩ := hMge (e.symm z').property
    have hzle : z' ≤ z := by simpa [z, OrderIso.symm_apply_le] using hle
    have hzlt : z.val < z.val + 1 := Int.lt_succ z.val
    exact not_lt_of_ge hzle hzlt

/-- A `D`-block with a greatest element and no least element is order-isomorphic to `ℕᵒᵈ`. -/
theorem IsDBlock.orderIso_natDual_of_not_isLeast_isGreatest {D B : Set α} (hB : IsDBlock D B)
    (hnomin : ¬ ∃ m, IsLeast B m) (hmax : ∃ M, IsGreatest B M) :
    Nonempty (↥B ≃o ℕᵒᵈ) := by
  rcases hmax with ⟨M, hMB, hMge⟩
  let _ : LocallyFiniteOrder ↥B := hB.locallyFiniteOrder
  let _ : SuccOrder (↥B)ᵒᵈ := LinearLocallyFiniteOrder.succOrder (↥B)ᵒᵈ
  let _ : PredOrder (↥B)ᵒᵈ := LinearLocallyFiniteOrder.predOrder (↥B)ᵒᵈ
  let _ : Bot (↥B)ᵒᵈ := ⟨OrderDual.toDual ⟨M, hMB⟩⟩
  let _ : OrderBot (↥B)ᵒᵈ := ⟨fun x ↦ hMge (OrderDual.ofDual x).property⟩
  let _ : NoMinOrder ↥B := noMinOrder_of_not_exists_isLeast hnomin
  exact ⟨(OrderIso.dualDual ↥B).trans (orderIsoNatOfLinearSuccPredArch (ι := (↥B)ᵒᵈ)).dual⟩

/-- A `D`-block with a greatest element and no least element is order-isomorphic to
`Set.Iic (-1 : ℤ)`. -/
theorem IsDBlock.orderIso_iicNegOne_of_not_isLeast_isGreatest {D B : Set α} (hB : IsDBlock D B)
    (hnomin : ¬ ∃ m, IsLeast B m) (hmax : ∃ M, IsGreatest B M) :
    Nonempty (↥B ≃o ↥(Set.Iic (-1 : ℤ))) := by
  rcases hB.orderIso_natDual_of_not_isLeast_isGreatest hnomin hmax with ⟨e⟩
  exact ⟨e.trans orderIsoNatDualIicNegOne⟩

/-- A `D`-block is order-isomorphic to `Set.Iic (-1 : ℤ)` if and only if it has no least element
and has a greatest element. -/
theorem IsDBlock.nonempty_orderIso_iicNegOne_iff {D B : Set α} (hB : IsDBlock D B) :
    Nonempty (↥B ≃o ↥(Set.Iic (-1 : ℤ))) ↔ (¬ ∃ m, IsLeast B m) ∧ ∃ M, IsGreatest B M := by
  refine ⟨fun ⟨e⟩ ↦ ⟨?_, ?_⟩, fun ⟨hnomin, hmax⟩ ↦
    hB.orderIso_iicNegOne_of_not_isLeast_isGreatest hnomin hmax⟩
  · rintro ⟨m, hmB, hmle⟩
    let z : ↥(Set.Iic (-1 : ℤ)) := e ⟨m, hmB⟩
    let z' : ↥(Set.Iic (-1 : ℤ)) :=
      ⟨z.val - 1, Set.mem_Iic.mpr (by have hz : z.val ≤ (-1 : ℤ) := z.property; omega)⟩
    have hle : ⟨m, hmB⟩ ≤ e.symm z' := hmle (e.symm z').property
    have hzle : z ≤ z' := by simpa [z, OrderIso.le_symm_apply] using hle
    have hzlt : z.val - 1 < z.val := by omega
    exact not_lt_of_ge hzle hzlt
  · let negOne : ↥(Set.Iic (-1 : ℤ)) := ⟨-1, Set.mem_Iic.mpr le_rfl⟩
    refine ⟨(e.symm negOne).val, (e.symm negOne).property, fun x hx ↦ ?_⟩
    exact e.le_symm_apply.mpr (show e ⟨x, hx⟩ ≤ negOne from Set.mem_Iic.mp (e ⟨x, hx⟩).property)

/-- A `D`-block with neither a least element nor a greatest element is order-isomorphic to `ℤ`. -/
theorem IsDBlock.orderIso_int_of_not_isLeast_not_isGreatest {D B : Set α} (hB : IsDBlock D B)
    (hnomin : ¬ ∃ m, IsLeast B m) (hnomax : ¬ ∃ M, IsGreatest B M) :
    Nonempty (↥B ≃o ℤ) := by
  let _ : Nonempty ↥B := hB.nonempty.to_subtype
  let _ : LocallyFiniteOrder ↥B := hB.locallyFiniteOrder
  let _ : SuccOrder ↥B := LinearLocallyFiniteOrder.succOrder ↥B
  let _ : PredOrder ↥B := LinearLocallyFiniteOrder.predOrder ↥B
  let _ : NoMinOrder ↥B := noMinOrder_of_not_exists_isLeast hnomin
  let _ : NoMaxOrder ↥B := noMaxOrder_of_not_exists_isGreatest hnomax
  exact ⟨orderIsoIntOfLinearSuccPredArch⟩

/-- A `D`-block with neither a least element nor a greatest element is order-isomorphic to
`(Set.univ : Set ℤ)`. -/
theorem IsDBlock.orderIso_intUniv_of_not_isLeast_not_isGreatest {D B : Set α} (hB : IsDBlock D B)
    (hnomin : ¬ ∃ m, IsLeast B m) (hnomax : ¬ ∃ M, IsGreatest B M) :
    Nonempty (↥B ≃o (Set.univ : Set ℤ)) := by
  rcases hB.orderIso_int_of_not_isLeast_not_isGreatest hnomin hnomax with ⟨e⟩
  exact ⟨e.trans orderIsoIntUniv⟩

/-- A `D`-block is order-isomorphic to `ℤ` if and only if it has neither a least element nor a
greatest element. -/
theorem IsDBlock.nonempty_orderIso_int_iff {D B : Set α} (hB : IsDBlock D B) :
    Nonempty (↥B ≃o ℤ) ↔ (¬ ∃ m, IsLeast B m) ∧ ¬ ∃ M, IsGreatest B M := by
  refine ⟨fun ⟨e⟩ ↦ ⟨?_, ?_⟩, fun ⟨hnomin, hnomax⟩ ↦
    hB.orderIso_int_of_not_isLeast_not_isGreatest hnomin hnomax⟩
  · rintro ⟨m, hmB, hmle⟩
    have hle : ⟨m, hmB⟩ ≤ e.symm (e ⟨m, hmB⟩ - 1) := hmle (e.symm _).property
    simp [OrderIso.le_symm_apply] at hle
  · rintro ⟨M, hMB, hMge⟩
    have hle : e.symm (e ⟨M, hMB⟩ + 1) ≤ ⟨M, hMB⟩ := hMge (e.symm _).property
    simp [OrderIso.symm_apply_le] at hle

/-- A `D`-block is order-isomorphic to `(Set.univ : Set ℤ)` if and only if it has neither a least
element nor a greatest element. -/
theorem IsDBlock.nonempty_orderIso_intUniv_iff {D B : Set α} (hB : IsDBlock D B) :
    Nonempty (↥B ≃o (Set.univ : Set ℤ)) ↔ (¬ ∃ m, IsLeast B m) ∧ ¬ ∃ M, IsGreatest B M := by
  rw [← hB.nonempty_orderIso_int_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.trans orderIsoIntUniv.symm⟩, fun ⟨e⟩ ↦ ⟨e.trans orderIsoIntUniv⟩⟩

/-- Four-way order-isomorphism classification of a `D`-block into finite blocks,
`Set.Ici (1 : ℤ)`, `Set.Iic (-1 : ℤ)`, and `(Set.univ : Set ℤ)`. -/
theorem IsDBlock.classification {D B : Set α} (hB : IsDBlock D B) :
    B.Finite ∨ Nonempty (↥B ≃o ↥(Set.Ici (1 : ℤ))) ∨
      Nonempty (↥B ≃o ↥(Set.Iic (-1 : ℤ))) ∨ Nonempty (↥B ≃o (Set.univ : Set ℤ)) := by
  by_cases hmin : ∃ m, IsLeast B m
  · by_cases hmax : ∃ M, IsGreatest B M
    · exact Or.inl (hB.finite_of_isLeast_isGreatest hmin hmax)
    · exact Or.inr (Or.inl (hB.orderIso_iciOne_of_isLeast_not_isGreatest hmin hmax))
  · by_cases hmax : ∃ M, IsGreatest B M
    · exact Or.inr (Or.inr (Or.inl (hB.orderIso_iicNegOne_of_not_isLeast_isGreatest hmin hmax)))
    · exact Or.inr (Or.inr (Or.inr
        (hB.orderIso_intUniv_of_not_isLeast_not_isGreatest hmin hmax)))

/-- Four-way order-isomorphism classification of a `D`-block into finite blocks,
`Set.Ici (1 : ℤ)`, `Set.Iic (-1 : ℤ)`, and `ℤ`. -/
theorem IsDBlock.classification_int {D B : Set α} (hB : IsDBlock D B) :
    B.Finite ∨ Nonempty (↥B ≃o ↥(Set.Ici (1 : ℤ))) ∨
      Nonempty (↥B ≃o ↥(Set.Iic (-1 : ℤ))) ∨ Nonempty (↥B ≃o ℤ) := by
  rcases hB.classification with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases h with ⟨e⟩
    exact Or.inr (Or.inr (Or.inr ⟨e.trans orderIsoIntUniv.symm⟩))

end Classification

section IntSubsets

/-- Every nonempty subset `D ⊆ ℤ` is itself a `D`-block. -/
theorem isDBlock_self_of_int {D : Set ℤ} (hD : D.Nonempty) : IsDBlock D D := by
  rcases hD with ⟨a, ha⟩
  rw [isDBlock_def]
  refine ⟨a, ha, ?_⟩
  ext b
  simp only [mem_dBlockOf_iff, finiteIntervalRel_iff, iff_self_and]
  intro _
  exact (Set.finite_Icc (min a b) (max a b)).subset Set.inter_subset_left

/-- Order-isomorphism trichotomy for infinite subsets of `ℤ`: every infinite `D : Set ℤ` is
order-isomorphic to `(Set.univ : Set ℤ)`, `Set.Ici (1 : ℤ)`, or `Set.Iic (-1 : ℤ)`. -/
theorem infinite_int_subset_orderIso_trichotomy {D : Set ℤ} (hD : D.Infinite) :
    Nonempty (↥D ≃o (Set.univ : Set ℤ)) ∨ Nonempty (↥D ≃o ↥(Set.Ici (1 : ℤ))) ∨
      Nonempty (↥D ≃o ↥(Set.Iic (-1 : ℤ))) := by
  rcases (isDBlock_self_of_int hD.nonempty).classification with hfin | hici | hiic | huniv
  · exact absurd hfin hD
  · exact Or.inr (Or.inl hici)
  · exact Or.inr (Or.inr hiic)
  · exact Or.inl huniv

/-- An infinite subset `D ⊆ ℤ` is order-isomorphic to `(Set.univ : Set ℤ)` if and only if it has
neither a least element nor a greatest element. -/
theorem infinite_int_subset_orderIso_intUniv_iff {D : Set ℤ} (hD : D.Infinite) :
    Nonempty (↥D ≃o (Set.univ : Set ℤ)) ↔ (¬ ∃ m, IsLeast D m) ∧ ¬ ∃ M, IsGreatest D M :=
  (isDBlock_self_of_int hD.nonempty).nonempty_orderIso_intUniv_iff

/-- An infinite subset `D ⊆ ℤ` is order-isomorphic to `Set.Ici (1 : ℤ)` if and only if it has a
least element. -/
theorem infinite_int_subset_orderIso_iciOne_iff {D : Set ℤ} (hD : D.Infinite) :
    Nonempty (↥D ≃o ↥(Set.Ici (1 : ℤ))) ↔ ∃ m, IsLeast D m := by
  have hB : IsDBlock D D := isDBlock_self_of_int hD.nonempty
  rw [hB.nonempty_orderIso_iciOne_iff]
  exact ⟨fun h ↦ h.1, fun hmin ↦ ⟨hmin, fun hmax ↦ hD (hB.finite_of_isLeast_isGreatest hmin hmax)⟩⟩

/-- An infinite subset `D ⊆ ℤ` is order-isomorphic to `Set.Iic (-1 : ℤ)` if and only if it has a
greatest element. -/
theorem infinite_int_subset_orderIso_iicNegOne_iff {D : Set ℤ} (hD : D.Infinite) :
    Nonempty (↥D ≃o ↥(Set.Iic (-1 : ℤ))) ↔ ∃ M, IsGreatest D M := by
  have hB : IsDBlock D D := isDBlock_self_of_int hD.nonempty
  rw [hB.nonempty_orderIso_iicNegOne_iff]
  exact ⟨fun h ↦ h.2, fun hmax ↦ ⟨fun hmin ↦ hD (hB.finite_of_isLeast_isGreatest hmin hmax), hmax⟩⟩

end IntSubsets

end PaperLib.Order
