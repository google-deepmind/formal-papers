/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Dimension.LexSum
public import PaperLib.Order.Dimension.Product

import Mathlib.Order.Hom.WithTopBot
import Mathlib.Tactic.FinCases

/-!
# Open Conjectures on Dimensions of Poset Products

This module formalizes, under standard Lean axioms, the two-sided extremal-adjunction dimension
jump on standard examples, the central open product dimension conjectures of Trotter, Kelly–Trotter,
and Bergman (stated as canonical `Prop` predicates rather than axioms), additive defect sharpness
witnesses, order-duality equivalences, unconditional special cases, and reduction of the product
dimension conjectures to connected posets.

## Main definitions

* `Order.PosetProductDimConjecture`: general product dimension conjecture
  $\dim(P \times Q) \ge \dim(P) + \dim(Q) - 2$ for finite nonempty partial orders $P, Q$.
* `Order.LeastBoundProductDimConjecture`, `Order.GreatestBoundProductDimConjecture`,
  `Order.SameBoundProductDimConjecture`: one-sided same-extremum defect-$1$ product dimension
  conjectures.
* `Order.OppositeBoundProductDimConjecture`: opposite-extremum defect-$1$ product dimension
  conjecture.

## Main results

* `Order.posetDim_fin_two_prod_fin_two_prod_withBot_withTop_standardExample`,
  `Order.posetDim_fin_two_prod_fin_two_prod_withTop_withBot_standardExample`: two-step dimension
  jump under simultaneous bottom and top adjunction to $S_n$ ($n \ge 3$).
* `Order.posetProductDimConjecture_iff_univ`, `Order.posetProductDimConjecture_iff_nat`,
  `Order.PosetProductDimConjecture.le_posetDim_prod`, and their analogues for
  `Order.LeastBoundProductDimConjecture`, `Order.GreatestBoundProductDimConjecture`,
  `Order.SameBoundProductDimConjecture`, and `Order.OppositeBoundProductDimConjecture`:
  universe-polymorphic characterizations, $\mathbb{N}$-additive forms, and elimination lemmas.
* `Order.posetDim_add_sub_two_eq_fin_two_sq_standardExample`, `Order.posetDim_withTop_sum_punit`,
  `Order.posetDim_fin_two_prod_withTop_sum_punit`,
  `Order.posetDim_add_sub_one_eq_fin_two_withTop_sum_punit`,
  `Order.posetDim_fin_two_prod_withBot_sum_punit`,
  `Order.posetDim_add_sub_one_eq_fin_two_withBot_sum_punit`: defect-$2$ and defect-$1$ sharpness
  witnesses.
* `Order.leastBoundProductDimConjecture_iff_greatestBoundProductDimConjecture`,
  `Order.sameBoundProductDimConjecture_iff_leastBound`,
  `Order.sameBoundProductDimConjecture_iff_greatestBound`,
  `Order.oppositeBoundProductDimConjecture_iff_bot_top`,
  `Order.oppositeBoundProductDimConjecture_iff_top_bot`: duality and symmetry equivalences.
* `Order.posetDim_add_sub_two_le_prod_of_min_le_two`,
  `Order.posetDim_add_sub_one_le_prod_of_min_le_one`,
  `Order.posetDim_add_sub_one_le_prod_of_exists_isBot_isTop`,
  `Order.posetDim_add_sub_one_le_prod_of_boundedOrder`: unconditional special cases.
* `Order.posetDim_sigma_prod_of_two_le`, `Order.posetDim_sum_prod`,
  `Order.posetProductDimConjecture_iff_connected`,
  `Order.sameBoundProductDimConjecture_iff_connected`,
  `Order.oppositeBoundProductDimConjecture_iff_connected`: disjoint-sum product formulas and
  reduction to connected posets.

## References

* D. Kelly and W. T. Trotter, Jr., *Dimension theory for ordered sets*, in *Ordered Sets
  (Banff, 1981)*, NATO Adv. Study Inst. Ser. C 83, D. Reidel, 1982, pp. 171–211,
  doi:10.1007/978-94-009-7798-3_5.
* W. T. Trotter, *Combinatorics and Partially Ordered Sets: Dimension Theory*, Johns Hopkins
  University Press, Baltimore, MD, 1992, ISBN 0-8018-4425-8.
* G. M. Bergman, *Some frustrating questions on dimensions of products of posets*,
  Discrete Mathematics 349 (2026), no. 6, 115002.
* George M. Bergman, *Further thoughts on dimensions of posets*, arXiv:2607.13385 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Order

universe u v

/-! ### Private universe-transport and order-isomorphism helpers -/

section PrivateHelpers

/-- One-field `Type 0` carrier used solely to pull back a finite partial order from an arbitrary
universe `Type u` along `Finite.exists_equiv_fin` without colliding with `Fin.instPartialOrder`. -/
private structure SmallFiniteCarrier (n : ℕ) : Type where
  ofFin ::
  val : Fin n

private instance instFiniteSmallFiniteCarrier (n : ℕ) : Finite (SmallFiniteCarrier n) :=
  Finite.of_equiv (Fin n) ⟨SmallFiniteCarrier.ofFin, SmallFiniteCarrier.val,
    fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

/-- Every finite partial order in `Type u` is order-isomorphic to a finite partial order in
`Type 0`. -/
private lemma exists_small_orderIso (P : Type u) [PartialOrder P] [Finite P] :
    ∃ (P₀ : Type) (_ : PartialOrder P₀) (_ : Finite P₀), Nonempty (P ≃o P₀) := by
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin P
  let po : PartialOrder (SmallFiniteCarrier n) :=
    { le := fun a b ↦ eqv.symm a.val ≤ eqv.symm b.val
      le_refl := fun a ↦ le_refl (eqv.symm a.val)
      le_trans := fun a b c ↦ le_trans
      le_antisymm := fun a b hab hba ↦ by
        cases a; cases b; congr
        exact eqv.symm.injective (le_antisymm hab hba) }
  refine ⟨SmallFiniteCarrier n, po, inferInstance, ⟨?_⟩⟩
  exact
    { toFun := fun x ↦ ⟨eqv x⟩
      invFun := fun a ↦ eqv.symm a.val
      left_inv := eqv.symm_apply_apply
      right_inv := fun ⟨k⟩ ↦ congrArg SmallFiniteCarrier.ofFin (eqv.apply_symm_apply k)
      map_rel_iff' := fun {x y} ↦ by
        change eqv.symm (eqv x) ≤ eqv.symm (eqv y) ↔ x ≤ y
        simp only [Equiv.symm_apply_apply] }

private def prodOrderEmbeddingCongr {A B C D : Type*} [LE A] [LE B] [LE C] [LE D]
    (f : A ↪o B) (g : C ↪o D) : A × C ↪o B × D where
  toFun ac := (f ac.1, g ac.2)
  inj' _ _ h := Prod.ext (f.injective (congrArg Prod.fst h)) (g.injective (congrArg Prod.snd h))
  map_rel_iff' := Prod.mk_le_mk.trans ((and_congr f.map_rel_iff g.map_rel_iff).trans
    Prod.mk_le_mk.symm)

private def prodOrderDualIso (P Q : Type*) [LE P] [LE Q] : (P × Q)ᵒᵈ ≃o Pᵒᵈ × Qᵒᵈ where
  toFun pq := (OrderDual.toDual (OrderDual.ofDual pq).1, OrderDual.toDual (OrderDual.ofDual pq).2)
  invFun pq := OrderDual.toDual (OrderDual.ofDual pq.1, OrderDual.ofDual pq.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma exists_isBot_iff_of_orderIso {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q) :
    (∃ b : P, IsBot b) ↔ ∃ b : Q, IsBot b :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨e b, fun y ↦ by rw [← e.apply_symm_apply y, e.map_rel_iff]; exact hb _⟩,
   fun ⟨b, hb⟩ ↦ ⟨e.symm b, fun x ↦ by rw [← e.symm_apply_apply x, e.symm.map_rel_iff]; exact hb _⟩⟩

private lemma exists_isTop_iff_of_orderIso {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q) :
    (∃ t : P, IsTop t) ↔ ∃ t : Q, IsTop t :=
  ⟨fun ⟨t, ht⟩ ↦ ⟨e t, fun y ↦ by rw [← e.apply_symm_apply y, e.map_rel_iff]; exact ht _⟩,
   fun ⟨t, ht⟩ ↦ ⟨e.symm t, fun x ↦ by rw [← e.symm_apply_apply x, e.symm.map_rel_iff]; exact ht _⟩⟩

private lemma exists_isBot_orderDual_iff {P : Type*} [LE P] :
    (∃ b : Pᵒᵈ, IsBot b) ↔ ∃ t : P, IsTop t :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨OrderDual.ofDual b, isTop_ofDual_iff.mpr hb⟩,
   fun ⟨t, ht⟩ ↦ ⟨OrderDual.toDual t, isBot_toDual_iff.mpr ht⟩⟩

private lemma exists_isTop_orderDual_iff {P : Type*} [LE P] :
    (∃ t : Pᵒᵈ, IsTop t) ↔ ∃ b : P, IsBot b :=
  ⟨fun ⟨t, ht⟩ ↦ ⟨OrderDual.ofDual t, isBot_ofDual_iff.mpr ht⟩,
   fun ⟨b, hb⟩ ↦ ⟨OrderDual.toDual b, isTop_toDual_iff.mpr hb⟩⟩

private lemma posetDim_defect_le_iff_of_orderIso {P : Type u} {Q : Type v}
    {P' : Type*} {Q' : Type*} [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q]
    [PartialOrder P'] [Finite P'] [PartialOrder Q'] [Finite Q']
    (eP : P ≃o P') (eQ : Q ≃o Q') (k : ℤ) :
    (posetDim P : ℤ) + posetDim Q - k ≤ posetDim (P × Q) ↔
      (posetDim P' : ℤ) + posetDim Q' - k ≤ posetDim (P' × Q') := by
  rw [eP.posetDim_eq, eQ.posetDim_eq, (OrderIso.prodCongr eP eQ).posetDim_eq]

private lemma forall_defect_le_iff_univ
    (R₀ : ∀ (P Q : Type) [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q], Prop)
    (Rᵤ : ∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P]
      [PartialOrder Q] [Finite Q], Prop)
    (hR₀ : ∀ {P : Type u} {Q : Type v} {P₀ Q₀ : Type}
      [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q]
      [PartialOrder P₀] [Finite P₀] [PartialOrder Q₀] [Finite Q₀],
      P ≃o P₀ → Q ≃o Q₀ → Rᵤ P Q → R₀ P₀ Q₀)
    (hRᵤ : ∀ {P Q : Type} [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q],
      R₀ P Q → Rᵤ (ULift.{u} P) (ULift.{v} Q))
    (k : ℤ) :
    (∀ (P Q : Type) [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q],
      R₀ P Q → (posetDim P : ℤ) + posetDim Q - k ≤ posetDim (P × Q)) ↔
      (∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q],
        Rᵤ P Q → (posetDim P : ℤ) + posetDim Q - k ≤ posetDim (P × Q)) := by
  refine ⟨fun h P Q _ _ _ _ hR ↦ ?_, fun h P Q _ _ _ _ hR ↦ ?_⟩
  · obtain ⟨P₀, _, _, ⟨eP⟩⟩ := exists_small_orderIso P
    obtain ⟨Q₀, _, _, ⟨eQ⟩⟩ := exists_small_orderIso Q
    exact (posetDim_defect_le_iff_of_orderIso eP eQ k).mpr (h P₀ Q₀ (hR₀ eP eQ hR))
  · exact (posetDim_defect_le_iff_of_orderIso
      (ULift.orderIso.{u} : ULift.{u} P ≃o P) (ULift.orderIso.{v} : ULift.{v} Q ≃o Q) k).mp
      (h (ULift.{u} P) (ULift.{v} Q) (hRᵤ hR))

private lemma int_sub_le_iff_nat {a b c k : ℕ} :
    (a : ℤ) + b - k ≤ c ↔ a + b ≤ c + k := by omega

end PrivateHelpers

/-! ### Two-sided jump on standard examples -/

section TwoSidedJump

/-- **Two-step dimension jump under simultaneous bottom and top adjunction**
(`WithBot (WithTop (StandardExample n))`): for every $n \ge 3$, adjoining both a least element and a
greatest element to $S_n$ leaves $\dim(S_{n,+}^{+}) = n$ unchanged while raising the dimension of
its product with $\mathbf{2} \times \mathbf{2}$ from $n$ to $n + 2$. -/
theorem posetDim_fin_two_prod_fin_two_prod_withBot_withTop_standardExample {n : ℕ} (hn : 3 ≤ n) :
    posetDim ((Fin 2 × Fin 2) × WithBot (WithTop (StandardExample n))) = n + 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [posetDim_prod_of_boundedOrder, posetDim_fin_two_prod_fin_two,
    posetDim_withBot_withTop_of_nontrivial, posetDim_standardExample (by omega), Nat.add_comm]

/-- **Two-step dimension jump under simultaneous bottom and top adjunction**
(`WithTop (WithBot (StandardExample n))`): for every $n \ge 3$,
$\dim\bigl((\mathbf{2} \times \mathbf{2}) \times (S_{n,+})^+\bigr) = n + 2$. -/
theorem posetDim_fin_two_prod_fin_two_prod_withTop_withBot_standardExample {n : ℕ} (hn : 3 ≤ n) :
    posetDim ((Fin 2 × Fin 2) × WithTop (WithBot (StandardExample n))) = n + 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [posetDim_prod_of_boundedOrder, posetDim_fin_two_prod_fin_two,
    posetDim_withTop_withBot_of_nontrivial, posetDim_standardExample (by omega), Nat.add_comm]

end TwoSidedJump

/-! ### Open product dimension conjectures -/

section ProductConjectures

/-- **General poset product dimension conjecture**: for all finite nonempty partial orders $P$ and
$Q$, $\dim(P \times Q) \ge \dim(P) + \dim(Q) - 2$ in $\mathbb{Z}$ (equivalently,
$\dim(P) + \dim(Q) \le \dim(P \times Q) + 2$ in $\mathbb{N}$).

References: W. T. Trotter; D. Kelly and W. T. Trotter, Jr., *Dimension theory for ordered sets*, in
*Ordered Sets (Banff, 1981)*, NATO Adv. Study Inst. Ser. C 83 (1982), 171–211; G. M. Bergman,
*Some frustrating questions on dimensions of products of posets*, Discrete Mathematics 349 (2026),
no. 6, 115002, Question 3.2(i). -/
@[expose]
def PosetProductDimConjecture : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q],
    (posetDim P : ℤ) + posetDim Q - 2 ≤ posetDim (P × Q)

/-- Definitional equality for `Order.PosetProductDimConjecture`. -/
lemma posetProductDimConjecture_def :
    PosetProductDimConjecture =
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nonempty P]
        [PartialOrder Q] [Finite Q] [Nonempty Q],
        (posetDim P : ℤ) + posetDim Q - 2 ≤ posetDim (P × Q) := rfl

/-- Propositional unfolding of `Order.PosetProductDimConjecture`. -/
lemma posetProductDimConjecture_iff :
    PosetProductDimConjecture ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nonempty P]
        [PartialOrder Q] [Finite Q] [Nonempty Q],
        (posetDim P : ℤ) + posetDim Q - 2 ≤ posetDim (P × Q) := Iff.rfl

/-- Universe-polymorphic characterization of `Order.PosetProductDimConjecture` over arbitrary
universes `u` and `v`. -/
theorem posetProductDimConjecture_iff_univ :
    PosetProductDimConjecture ↔
      ∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nonempty P]
        [PartialOrder Q] [Finite Q] [Nonempty Q],
        (posetDim P : ℤ) + posetDim Q - 2 ≤ posetDim (P × Q) := by
  have h := forall_defect_le_iff_univ
    (fun P Q _ _ _ _ ↦ Nonempty P ∧ Nonempty Q)
    (fun (P : Type u) (Q : Type v) _ _ _ _ ↦ Nonempty P ∧ Nonempty Q)
    (fun eP eQ ⟨hP, hQ⟩ ↦ ⟨eP.toEquiv.nonempty_congr.mp hP, eQ.toEquiv.nonempty_congr.mp hQ⟩)
    (fun ⟨hP, hQ⟩ ↦ ⟨ULift.orderIso.{u}.toEquiv.nonempty_congr.mpr hP,
      ULift.orderIso.{v}.toEquiv.nonempty_congr.mpr hQ⟩) 2
  exact ⟨fun H P Q _ _ _ _ _ _ ↦ h.mp (fun P Q _ _ _ _ ⟨_, _⟩ ↦ H P Q) P Q ⟨‹_›, ‹_›⟩,
    fun H P Q _ _ _ _ _ _ ↦ h.mpr (fun P Q _ _ _ _ ⟨_, _⟩ ↦ H P Q) P Q ⟨‹_›, ‹_›⟩⟩

/-- $\mathbb{N}$-additive characterization of `Order.PosetProductDimConjecture`:
$\dim(P) + \dim(Q) \le \dim(P \times Q) + 2$. -/
theorem posetProductDimConjecture_iff_nat :
    PosetProductDimConjecture ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nonempty P]
        [PartialOrder Q] [Finite Q] [Nonempty Q],
        posetDim P + posetDim Q ≤ posetDim (P × Q) + 2 :=
  ⟨fun h P Q _ _ _ _ _ _ ↦ int_sub_le_iff_nat.mp (h P Q),
   fun h P Q _ _ _ _ _ _ ↦ int_sub_le_iff_nat.mpr (h P Q)⟩

/-- Universe-polymorphic elimination of `Order.PosetProductDimConjecture`. -/
theorem PosetProductDimConjecture.le_posetDim_prod (h : PosetProductDimConjecture)
    (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q] :
    (posetDim P : ℤ) + posetDim Q - 2 ≤ posetDim (P × Q) :=
  posetProductDimConjecture_iff_univ.mp h P Q

/-- **Least-element product dimension conjecture**: for all finite partial orders $P$ and $Q$ each
possessing a least element, $\dim(P \times Q) \ge \dim(P) + \dim(Q) - 1$.

Reference: G. M. Bergman, *Some frustrating questions on dimensions of products of posets*,
Discrete Mathematics 349 (2026), no. 6, 115002, Question 3.3(ii). -/
@[expose]
def LeastBoundProductDimConjecture : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q],
    (∃ b : P, IsBot b) → (∃ b : Q, IsBot b) →
      (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q)

/-- Definitional equality for `Order.LeastBoundProductDimConjecture`. -/
lemma leastBoundProductDimConjecture_def :
    LeastBoundProductDimConjecture =
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q],
        (∃ b : P, IsBot b) → (∃ b : Q, IsBot b) →
          (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) := rfl

/-- Propositional unfolding of `Order.LeastBoundProductDimConjecture`. -/
lemma leastBoundProductDimConjecture_iff :
    LeastBoundProductDimConjecture ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q],
        (∃ b : P, IsBot b) → (∃ b : Q, IsBot b) →
          (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) := Iff.rfl

/-- Universe-polymorphic characterization of `Order.LeastBoundProductDimConjecture` over arbitrary
universes `u` and `v`. -/
theorem leastBoundProductDimConjecture_iff_univ :
    LeastBoundProductDimConjecture ↔
      ∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q],
        (∃ b : P, IsBot b) → (∃ b : Q, IsBot b) →
          (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) := by
  have h := forall_defect_le_iff_univ
    (fun P Q _ _ _ _ ↦ (∃ b : P, IsBot b) ∧ (∃ b : Q, IsBot b))
    (fun (P : Type u) (Q : Type v) _ _ _ _ ↦ (∃ b : P, IsBot b) ∧ (∃ b : Q, IsBot b))
    (fun eP eQ ↦ And.imp (exists_isBot_iff_of_orderIso eP).mp (exists_isBot_iff_of_orderIso eQ).mp)
    (And.imp (exists_isBot_iff_of_orderIso ULift.orderIso.{u}).mpr
      (exists_isBot_iff_of_orderIso ULift.orderIso.{v}).mpr) 1
  simpa only [LeastBoundProductDimConjecture, and_imp] using h

/-- $\mathbb{N}$-additive characterization of `Order.LeastBoundProductDimConjecture`:
$\dim(P) + \dim(Q) \le \dim(P \times Q) + 1$. -/
theorem leastBoundProductDimConjecture_iff_nat :
    LeastBoundProductDimConjecture ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q],
        (∃ b : P, IsBot b) → (∃ b : Q, IsBot b) →
          posetDim P + posetDim Q ≤ posetDim (P × Q) + 1 :=
  ⟨fun h P Q _ _ _ _ hbP hbQ ↦ int_sub_le_iff_nat.mp (h P Q hbP hbQ),
   fun h P Q _ _ _ _ hbP hbQ ↦ int_sub_le_iff_nat.mpr (h P Q hbP hbQ)⟩

/-- Universe-polymorphic elimination of `Order.LeastBoundProductDimConjecture`. -/
theorem LeastBoundProductDimConjecture.le_posetDim_prod (h : LeastBoundProductDimConjecture)
    {P : Type u} {Q : Type v} [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q]
    (hbP : ∃ b : P, IsBot b) (hbQ : ∃ b : Q, IsBot b) :
    (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) :=
  leastBoundProductDimConjecture_iff_univ.mp h P Q hbP hbQ

/-- **Greatest-element product dimension conjecture**: for all finite partial orders $P$ and $Q$
each possessing a greatest element, $\dim(P \times Q) \ge \dim(P) + \dim(Q) - 1$.

Reference: G. M. Bergman, *Some frustrating questions on dimensions of products of posets*,
Discrete Mathematics 349 (2026), no. 6, 115002, Question 3.3(ii). -/
@[expose]
def GreatestBoundProductDimConjecture : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q],
    (∃ t : P, IsTop t) → (∃ t : Q, IsTop t) →
      (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q)

/-- Definitional equality for `Order.GreatestBoundProductDimConjecture`. -/
lemma greatestBoundProductDimConjecture_def :
    GreatestBoundProductDimConjecture =
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q],
        (∃ t : P, IsTop t) → (∃ t : Q, IsTop t) →
          (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) := rfl

/-- Propositional unfolding of `Order.GreatestBoundProductDimConjecture`. -/
lemma greatestBoundProductDimConjecture_iff :
    GreatestBoundProductDimConjecture ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q],
        (∃ t : P, IsTop t) → (∃ t : Q, IsTop t) →
          (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) := Iff.rfl

/-- Universe-polymorphic characterization of `Order.GreatestBoundProductDimConjecture` over
arbitrary universes `u` and `v`. -/
theorem greatestBoundProductDimConjecture_iff_univ :
    GreatestBoundProductDimConjecture ↔
      ∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q],
        (∃ t : P, IsTop t) → (∃ t : Q, IsTop t) →
          (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) := by
  have h := forall_defect_le_iff_univ
    (fun P Q _ _ _ _ ↦ (∃ t : P, IsTop t) ∧ (∃ t : Q, IsTop t))
    (fun (P : Type u) (Q : Type v) _ _ _ _ ↦ (∃ t : P, IsTop t) ∧ (∃ t : Q, IsTop t))
    (fun eP eQ ↦ And.imp (exists_isTop_iff_of_orderIso eP).mp (exists_isTop_iff_of_orderIso eQ).mp)
    (And.imp (exists_isTop_iff_of_orderIso ULift.orderIso.{u}).mpr
      (exists_isTop_iff_of_orderIso ULift.orderIso.{v}).mpr) 1
  simpa only [GreatestBoundProductDimConjecture, and_imp] using h

/-- $\mathbb{N}$-additive characterization of `Order.GreatestBoundProductDimConjecture`:
$\dim(P) + \dim(Q) \le \dim(P \times Q) + 1$. -/
theorem greatestBoundProductDimConjecture_iff_nat :
    GreatestBoundProductDimConjecture ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q],
        (∃ t : P, IsTop t) → (∃ t : Q, IsTop t) →
          posetDim P + posetDim Q ≤ posetDim (P × Q) + 1 :=
  ⟨fun h P Q _ _ _ _ htP htQ ↦ int_sub_le_iff_nat.mp (h P Q htP htQ),
   fun h P Q _ _ _ _ htP htQ ↦ int_sub_le_iff_nat.mpr (h P Q htP htQ)⟩

/-- Universe-polymorphic elimination of `Order.GreatestBoundProductDimConjecture`. -/
theorem GreatestBoundProductDimConjecture.le_posetDim_prod (h : GreatestBoundProductDimConjecture)
    {P : Type u} {Q : Type v} [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q]
    (htP : ∃ t : P, IsTop t) (htQ : ∃ t : Q, IsTop t) :
    (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) :=
  greatestBoundProductDimConjecture_iff_univ.mp h P Q htP htQ

/-- **Same-extremum product dimension conjecture**: for all finite nonempty partial orders $P$ and
$Q$ that either both possess a least element or both possess a greatest element,
$\dim(P \times Q) \ge \dim(P) + \dim(Q) - 1$.

Reference: G. M. Bergman, *Some frustrating questions on dimensions of products of posets*,
Discrete Mathematics 349 (2026), no. 6, 115002, Question 3.3(ii). -/
@[expose]
def SameBoundProductDimConjecture : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q],
    (((∃ b : P, IsBot b) ∧ (∃ b : Q, IsBot b)) ∨
      ((∃ t : P, IsTop t) ∧ (∃ t : Q, IsTop t))) →
      (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q)

/-- Definitional equality for `Order.SameBoundProductDimConjecture`. -/
lemma sameBoundProductDimConjecture_def :
    SameBoundProductDimConjecture =
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nonempty P]
        [PartialOrder Q] [Finite Q] [Nonempty Q],
        (((∃ b : P, IsBot b) ∧ (∃ b : Q, IsBot b)) ∨
          ((∃ t : P, IsTop t) ∧ (∃ t : Q, IsTop t))) →
          (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) := rfl

/-- Propositional unfolding of `Order.SameBoundProductDimConjecture`. -/
lemma sameBoundProductDimConjecture_iff :
    SameBoundProductDimConjecture ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nonempty P]
        [PartialOrder Q] [Finite Q] [Nonempty Q],
        (((∃ b : P, IsBot b) ∧ (∃ b : Q, IsBot b)) ∨
          ((∃ t : P, IsTop t) ∧ (∃ t : Q, IsTop t))) →
          (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) := Iff.rfl

/-- Universe-polymorphic characterization of `Order.SameBoundProductDimConjecture` over arbitrary
universes `u` and `v`. -/
theorem sameBoundProductDimConjecture_iff_univ :
    SameBoundProductDimConjecture ↔
      ∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nonempty P]
        [PartialOrder Q] [Finite Q] [Nonempty Q],
        (((∃ b : P, IsBot b) ∧ (∃ b : Q, IsBot b)) ∨
          ((∃ t : P, IsTop t) ∧ (∃ t : Q, IsTop t))) →
          (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) := by
  have h := forall_defect_le_iff_univ
    (fun P Q _ _ _ _ ↦ Nonempty P ∧ Nonempty Q ∧
      (((∃ b : P, IsBot b) ∧ (∃ b : Q, IsBot b)) ∨
        ((∃ t : P, IsTop t) ∧ (∃ t : Q, IsTop t))))
    (fun (P : Type u) (Q : Type v) _ _ _ _ ↦ Nonempty P ∧ Nonempty Q ∧
      (((∃ b : P, IsBot b) ∧ (∃ b : Q, IsBot b)) ∨
        ((∃ t : P, IsTop t) ∧ (∃ t : Q, IsTop t))))
    (fun eP eQ ⟨hP, hQ, hex⟩ ↦ ⟨eP.toEquiv.nonempty_congr.mp hP,
      eQ.toEquiv.nonempty_congr.mp hQ, hex.imp
        (And.imp (exists_isBot_iff_of_orderIso eP).mp (exists_isBot_iff_of_orderIso eQ).mp)
        (And.imp (exists_isTop_iff_of_orderIso eP).mp (exists_isTop_iff_of_orderIso eQ).mp)⟩)
    (fun ⟨hP, hQ, hex⟩ ↦ ⟨ULift.orderIso.{u}.toEquiv.nonempty_congr.mpr hP,
      ULift.orderIso.{v}.toEquiv.nonempty_congr.mpr hQ, hex.imp
        (And.imp (exists_isBot_iff_of_orderIso ULift.orderIso.{u}).mpr
          (exists_isBot_iff_of_orderIso ULift.orderIso.{v}).mpr)
        (And.imp (exists_isTop_iff_of_orderIso ULift.orderIso.{u}).mpr
          (exists_isTop_iff_of_orderIso ULift.orderIso.{v}).mpr)⟩) 1
  exact ⟨fun H P Q _ _ _ _ _ _ hex ↦
      h.mp (fun P Q _ _ _ _ ⟨_, _, hex'⟩ ↦ H P Q hex') P Q ⟨‹_›, ‹_›, hex⟩,
    fun H P Q _ _ _ _ _ _ hex ↦
      h.mpr (fun P Q _ _ _ _ ⟨_, _, hex'⟩ ↦ H P Q hex') P Q ⟨‹_›, ‹_›, hex⟩⟩

/-- $\mathbb{N}$-additive characterization of `Order.SameBoundProductDimConjecture`:
$\dim(P) + \dim(Q) \le \dim(P \times Q) + 1$. -/
theorem sameBoundProductDimConjecture_iff_nat :
    SameBoundProductDimConjecture ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nonempty P]
        [PartialOrder Q] [Finite Q] [Nonempty Q],
        (((∃ b : P, IsBot b) ∧ (∃ b : Q, IsBot b)) ∨
          ((∃ t : P, IsTop t) ∧ (∃ t : Q, IsTop t))) →
          posetDim P + posetDim Q ≤ posetDim (P × Q) + 1 :=
  ⟨fun h P Q _ _ _ _ _ _ hex ↦ int_sub_le_iff_nat.mp (h P Q hex),
   fun h P Q _ _ _ _ _ _ hex ↦ int_sub_le_iff_nat.mpr (h P Q hex)⟩

/-- Universe-polymorphic elimination of `Order.SameBoundProductDimConjecture`. -/
theorem SameBoundProductDimConjecture.le_posetDim_prod (h : SameBoundProductDimConjecture)
    {P : Type u} {Q : Type v} [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q]
    (hex : ((∃ b : P, IsBot b) ∧ (∃ b : Q, IsBot b)) ∨
      ((∃ t : P, IsTop t) ∧ (∃ t : Q, IsTop t))) :
    (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) :=
  sameBoundProductDimConjecture_iff_univ.mp h P Q hex

/-- **Opposite-extremum product dimension conjecture**: for all finite nonempty partial orders $P$
and $Q$ such that one possesses a least element and the other possesses a greatest element,
$\dim(P \times Q) \ge \dim(P) + \dim(Q) - 1$.

Reference: G. M. Bergman, *Some frustrating questions on dimensions of products of posets*,
Discrete Mathematics 349 (2026), no. 6, 115002, Question 3.3(i). -/
@[expose]
def OppositeBoundProductDimConjecture : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q],
    (((∃ b : P, IsBot b) ∧ (∃ t : Q, IsTop t)) ∨
      ((∃ t : P, IsTop t) ∧ (∃ b : Q, IsBot b))) →
      (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q)

/-- Definitional equality for `Order.OppositeBoundProductDimConjecture`. -/
lemma oppositeBoundProductDimConjecture_def :
    OppositeBoundProductDimConjecture =
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nonempty P]
        [PartialOrder Q] [Finite Q] [Nonempty Q],
        (((∃ b : P, IsBot b) ∧ (∃ t : Q, IsTop t)) ∨
          ((∃ t : P, IsTop t) ∧ (∃ b : Q, IsBot b))) →
          (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) := rfl

/-- Propositional unfolding of `Order.OppositeBoundProductDimConjecture`. -/
lemma oppositeBoundProductDimConjecture_iff :
    OppositeBoundProductDimConjecture ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nonempty P]
        [PartialOrder Q] [Finite Q] [Nonempty Q],
        (((∃ b : P, IsBot b) ∧ (∃ t : Q, IsTop t)) ∨
          ((∃ t : P, IsTop t) ∧ (∃ b : Q, IsBot b))) →
          (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) := Iff.rfl

/-- Universe-polymorphic characterization of `Order.OppositeBoundProductDimConjecture` over
arbitrary universes `u` and `v`. -/
theorem oppositeBoundProductDimConjecture_iff_univ :
    OppositeBoundProductDimConjecture ↔
      ∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nonempty P]
        [PartialOrder Q] [Finite Q] [Nonempty Q],
        (((∃ b : P, IsBot b) ∧ (∃ t : Q, IsTop t)) ∨
          ((∃ t : P, IsTop t) ∧ (∃ b : Q, IsBot b))) →
          (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) := by
  have h := forall_defect_le_iff_univ
    (fun P Q _ _ _ _ ↦ Nonempty P ∧ Nonempty Q ∧
      (((∃ b : P, IsBot b) ∧ (∃ t : Q, IsTop t)) ∨
        ((∃ t : P, IsTop t) ∧ (∃ b : Q, IsBot b))))
    (fun (P : Type u) (Q : Type v) _ _ _ _ ↦ Nonempty P ∧ Nonempty Q ∧
      (((∃ b : P, IsBot b) ∧ (∃ t : Q, IsTop t)) ∨
        ((∃ t : P, IsTop t) ∧ (∃ b : Q, IsBot b))))
    (fun eP eQ ⟨hP, hQ, hex⟩ ↦ ⟨eP.toEquiv.nonempty_congr.mp hP,
      eQ.toEquiv.nonempty_congr.mp hQ, hex.imp
        (And.imp (exists_isBot_iff_of_orderIso eP).mp (exists_isTop_iff_of_orderIso eQ).mp)
        (And.imp (exists_isTop_iff_of_orderIso eP).mp (exists_isBot_iff_of_orderIso eQ).mp)⟩)
    (fun ⟨hP, hQ, hex⟩ ↦ ⟨ULift.orderIso.{u}.toEquiv.nonempty_congr.mpr hP,
      ULift.orderIso.{v}.toEquiv.nonempty_congr.mpr hQ, hex.imp
        (And.imp (exists_isBot_iff_of_orderIso ULift.orderIso.{u}).mpr
          (exists_isTop_iff_of_orderIso ULift.orderIso.{v}).mpr)
        (And.imp (exists_isTop_iff_of_orderIso ULift.orderIso.{u}).mpr
          (exists_isBot_iff_of_orderIso ULift.orderIso.{v}).mpr)⟩) 1
  exact ⟨fun H P Q _ _ _ _ _ _ hex ↦
      h.mp (fun P Q _ _ _ _ ⟨_, _, hex'⟩ ↦ H P Q hex') P Q ⟨‹_›, ‹_›, hex⟩,
    fun H P Q _ _ _ _ _ _ hex ↦
      h.mpr (fun P Q _ _ _ _ ⟨_, _, hex'⟩ ↦ H P Q hex') P Q ⟨‹_›, ‹_›, hex⟩⟩

/-- $\mathbb{N}$-additive characterization of `Order.OppositeBoundProductDimConjecture`:
$\dim(P) + \dim(Q) \le \dim(P \times Q) + 1$. -/
theorem oppositeBoundProductDimConjecture_iff_nat :
    OppositeBoundProductDimConjecture ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nonempty P]
        [PartialOrder Q] [Finite Q] [Nonempty Q],
        (((∃ b : P, IsBot b) ∧ (∃ t : Q, IsTop t)) ∨
          ((∃ t : P, IsTop t) ∧ (∃ b : Q, IsBot b))) →
          posetDim P + posetDim Q ≤ posetDim (P × Q) + 1 :=
  ⟨fun h P Q _ _ _ _ _ _ hex ↦ int_sub_le_iff_nat.mp (h P Q hex),
   fun h P Q _ _ _ _ _ _ hex ↦ int_sub_le_iff_nat.mpr (h P Q hex)⟩

/-- Universe-polymorphic elimination of `Order.OppositeBoundProductDimConjecture`. -/
theorem OppositeBoundProductDimConjecture.le_posetDim_prod (h : OppositeBoundProductDimConjecture)
    {P : Type u} {Q : Type v} [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q]
    (hex : ((∃ b : P, IsBot b) ∧ (∃ t : Q, IsTop t)) ∨
      ((∃ t : P, IsTop t) ∧ (∃ b : Q, IsBot b))) :
    (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) :=
  oppositeBoundProductDimConjecture_iff_univ.mp h P Q hex

end ProductConjectures

/-! ### Sharpness of the additive defects -/

section Sharpness

/-- **Sharpness of the additive defect $2$**: for every $n \ge 3$,
$P = \mathbf{2} \times \mathbf{2}$ and $Q = S_n$ achieve equality
$\dim(P) + \dim(Q) - 2 = \dim(P \times Q)$ in `Order.PosetProductDimConjecture`. -/
theorem posetDim_add_sub_two_eq_fin_two_sq_standardExample {n : ℕ} (hn : 3 ≤ n) :
    (posetDim (Fin 2 × Fin 2) : ℤ) + posetDim (StandardExample n) - 2 =
      posetDim ((Fin 2 × Fin 2) × StandardExample n) := by
  rw [posetDim_fin_two_prod_fin_two, posetDim_standardExample (by omega),
    posetDim_fin_two_prod_fin_two_prod_standardExample hn]
  omega

/-- The $3$-element V-shaped poset `WithTop (PUnit ⊕ PUnit)` (two incomparable minimal elements
below a greatest element $\top$) has order dimension $2$. -/
theorem posetDim_withTop_sum_punit :
    posetDim (WithTop (PUnit.{u + 1} ⊕ PUnit.{v + 1})) = 2 := by
  have : Nontrivial (PUnit.{u + 1} ⊕ PUnit.{v + 1}) :=
    ⟨⟨Sum.inl PUnit.unit, Sum.inr PUnit.unit, Sum.inl_ne_inr⟩⟩
  rw [posetDim_withTop_of_nontrivial, posetDim_sum_punit]

/-- Exact product dimension $\dim\bigl(\mathbf{2} \times (\mathbf{1} \oplus \mathbf{1})^+\bigr) = 2$
via an explicit $2$-coordinate embedding into $\mathbb{N}^2$. -/
@[simp]
theorem posetDim_fin_two_prod_withTop_sum_punit :
    posetDim (Fin 2 × WithTop (PUnit.{u + 1} ⊕ PUnit.{v + 1})) = 2 := by
  refine le_antisymm ?_ ?_
  · let φ : Fin 2 × WithTop (PUnit.{u + 1} ⊕ PUnit.{v + 1}) → Fin 2 → ℕ :=
      fun ⟨i, q⟩ r ↦
        let c : ℕ := if (i : ℕ) = 0 then 1 else 2
        WithTop.recTopCoe c
          (Sum.elim (fun _ ↦ if (r : ℕ) = 0 then c else 0)
            (fun _ ↦ if (r : ℕ) = 0 then 0 else c)) q
    refine posetDim_le_iff_nonempty_orderEmbedding_nat.mpr
      ⟨OrderEmbedding.ofMapLEIff φ fun ⟨i₁, q₁⟩ ⟨i₂, q₂⟩ ↦ ?_⟩
    rw [Pi.le_def, Fin.forall_fin_two]
    rcases q₁ with _ | ⟨⟨⟩ | ⟨⟩⟩ <;> rcases q₂ with _ | ⟨⟨⟩ | ⟨⟩⟩ <;>
      fin_cases i₁ <;> fin_cases i₂ <;>
      simp [φ, WithTop.none_eq_top, WithTop.optionSome_eq_some]
  · exact posetDim_withTop_sum_punit.symm.trans_le
      (posetDim_right_le_prod (Fin 2) (WithTop (PUnit.{u + 1} ⊕ PUnit.{v + 1})))

/-- **Sharpness of the additive defect $1$ (`WithTop` witness)**: $P = \mathbf{2}$ (bounded,
$\dim(P) = 1$) and $Q = (\mathbf{1} \oplus \mathbf{1})^+$ (greatest element $\top$, $\dim(Q) = 2$)
satisfy the hypotheses of `Order.GreatestBoundProductDimConjecture`,
`Order.SameBoundProductDimConjecture`, and `Order.OppositeBoundProductDimConjecture` while
achieving equality $\dim(P) + \dim(Q) - 1 = \dim(P \times Q) = 2$. -/
theorem posetDim_add_sub_one_eq_fin_two_withTop_sum_punit :
    (posetDim (Fin 2) : ℤ) + posetDim (WithTop (PUnit.{u + 1} ⊕ PUnit.{v + 1})) - 1 =
      posetDim (Fin 2 × WithTop (PUnit.{u + 1} ⊕ PUnit.{v + 1})) := by
  rw [posetDim_fin_two, posetDim_withTop_sum_punit, posetDim_fin_two_prod_withTop_sum_punit]
  rfl

/-- Dual product dimension $\dim\bigl(\mathbf{2} \times (\mathbf{1} \oplus \mathbf{1})_+\bigr) = 2$.
-/
@[simp]
theorem posetDim_fin_two_prod_withBot_sum_punit :
    posetDim (Fin 2 × WithBot (PUnit.{u + 1} ⊕ PUnit.{v + 1})) = 2 := by
  let S := PUnit.{u + 1} ⊕ PUnit.{v + 1}
  let sDual : Sᵒᵈ ≃o S :=
    { toEquiv := OrderDual.ofDual
      map_rel_iff' := fun {a b} ↦ by
        obtain ⟨a, rfl⟩ := OrderDual.toDual.surjective a
        obtain ⟨b, rfl⟩ := OrderDual.toDual.surjective b
        rcases a with ⟨⟩ | ⟨⟩ <;> rcases b with ⟨⟩ | ⟨⟩
        exacts [iff_of_true le_rfl le_rfl,
          iff_of_false Sum.not_inl_le_inr Sum.not_inr_le_inl,
          iff_of_false Sum.not_inr_le_inl Sum.not_inl_le_inr,
          iff_of_true le_rfl le_rfl] }
  let withBotDual : (WithBot S)ᵒᵈ ≃o WithTop S :=
    (WithTop.toDualBotEquiv (α := S)).symm.trans (OrderIso.withTopCongr sDual)
  rw [← posetDim_orderDual (Fin 2 × WithBot S), (prodOrderDualIso _ _).posetDim_eq,
    (OrderIso.prodCongr Fin.revOrderIso withBotDual).posetDim_eq,
    posetDim_fin_two_prod_withTop_sum_punit]

/-- **Sharpness of the additive defect $1$ (`WithBot` witness)**: $P = \mathbf{2}$ and
$Q = (\mathbf{1} \oplus \mathbf{1})_+$ both possess least elements and achieve equality
$\dim(P) + \dim(Q) - 1 = \dim(P \times Q) = 2$ in `Order.LeastBoundProductDimConjecture`. -/
theorem posetDim_add_sub_one_eq_fin_two_withBot_sum_punit :
    (posetDim (Fin 2) : ℤ) + posetDim (WithBot (PUnit.{u + 1} ⊕ PUnit.{v + 1})) - 1 =
      posetDim (Fin 2 × WithBot (PUnit.{u + 1} ⊕ PUnit.{v + 1})) := by
  have : Nontrivial (PUnit.{u + 1} ⊕ PUnit.{v + 1}) :=
    ⟨⟨Sum.inl PUnit.unit, Sum.inr PUnit.unit, Sum.inl_ne_inr⟩⟩
  rw [posetDim_fin_two, posetDim_withBot_of_nontrivial, posetDim_sum_punit,
    posetDim_fin_two_prod_withBot_sum_punit]
  rfl

end Sharpness

/-! ### Duality equivalences and unconditional special cases -/

section DualityAndSpecialCases

/-- **Order-duality equivalence**: `Order.LeastBoundProductDimConjecture` holds if and only if
`Order.GreatestBoundProductDimConjecture` holds. -/
theorem leastBoundProductDimConjecture_iff_greatestBoundProductDimConjecture :
    LeastBoundProductDimConjecture ↔ GreatestBoundProductDimConjecture := by
  refine ⟨fun h P Q _ _ _ _ htP htQ ↦ ?_, fun h P Q _ _ _ _ hbP hbQ ↦ ?_⟩
  · have hdual := h Pᵒᵈ Qᵒᵈ (exists_isBot_orderDual_iff.mpr htP)
      (exists_isBot_orderDual_iff.mpr htQ)
    simpa only [posetDim_orderDual, ← (prodOrderDualIso P Q).posetDim_eq] using hdual
  · have hdual := h Pᵒᵈ Qᵒᵈ (exists_isTop_orderDual_iff.mpr hbP)
      (exists_isTop_orderDual_iff.mpr hbQ)
    simpa only [posetDim_orderDual, ← (prodOrderDualIso P Q).posetDim_eq] using hdual

/-- `Order.SameBoundProductDimConjecture` is equivalent to
`Order.LeastBoundProductDimConjecture`. -/
theorem sameBoundProductDimConjecture_iff_leastBound :
    SameBoundProductDimConjecture ↔ LeastBoundProductDimConjecture := by
  refine ⟨fun h P Q _ _ _ _ hbP hbQ ↦ ?_, fun h P Q _ _ _ _ _ _ hex ↦ ?_⟩
  · have : Nonempty P := let ⟨bP, _⟩ := hbP; ⟨bP⟩
    have : Nonempty Q := let ⟨bQ, _⟩ := hbQ; ⟨bQ⟩
    exact h P Q (Or.inl ⟨hbP, hbQ⟩)
  · rcases hex with ⟨hbP, hbQ⟩ | ⟨htP, htQ⟩
    · exact h P Q hbP hbQ
    · exact leastBoundProductDimConjecture_iff_greatestBoundProductDimConjecture.mp h P Q htP htQ

/-- `Order.SameBoundProductDimConjecture` is equivalent to
`Order.GreatestBoundProductDimConjecture`. -/
theorem sameBoundProductDimConjecture_iff_greatestBound :
    SameBoundProductDimConjecture ↔ GreatestBoundProductDimConjecture :=
  sameBoundProductDimConjecture_iff_leastBound.trans
    leastBoundProductDimConjecture_iff_greatestBoundProductDimConjecture

/-- **Factor-swap reduction for `Order.OppositeBoundProductDimConjecture`**: the opposite-extremum
conjecture holds if and only if $\dim(P \times Q) \ge \dim(P) + \dim(Q) - 1$ whenever $P$ has a
least element and $Q$ has a greatest element. -/
theorem oppositeBoundProductDimConjecture_iff_bot_top :
    OppositeBoundProductDimConjecture ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q],
        (∃ b : P, IsBot b) → (∃ t : Q, IsTop t) →
          (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) := by
  refine ⟨fun h P Q _ _ _ _ hbP htQ ↦ ?_, fun h P Q _ _ _ _ _ _ hex ↦ ?_⟩
  · have : Nonempty P := let ⟨bP, _⟩ := hbP; ⟨bP⟩
    have : Nonempty Q := let ⟨tQ, _⟩ := htQ; ⟨tQ⟩
    exact h P Q (Or.inl ⟨hbP, htQ⟩)
  · rcases hex with ⟨hbP, htQ⟩ | ⟨htP, hbQ⟩
    · exact h P Q hbP htQ
    · have hswap := h Q P hbQ htP
      rw [posetDim_prod_comm Q P] at hswap
      omega

/-- Symmetric formulation of `Order.OppositeBoundProductDimConjecture`: the conjecture holds if and
only if $\dim(P \times Q) \ge \dim(P) + \dim(Q) - 1$ whenever $P$ has a greatest element and $Q$
has a least element. -/
theorem oppositeBoundProductDimConjecture_iff_top_bot :
    OppositeBoundProductDimConjecture ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q],
        (∃ t : P, IsTop t) → (∃ b : Q, IsBot b) →
          (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) := by
  rw [oppositeBoundProductDimConjecture_iff_bot_top]
  refine ⟨fun h P Q _ _ _ _ htP hbQ ↦ ?_, fun h P Q _ _ _ _ hbP htQ ↦ ?_⟩
  · have hswap := h Q P hbQ htP
    rw [posetDim_prod_comm Q P] at hswap; omega
  · have hswap := h Q P htQ hbP
    rw [posetDim_prod_comm Q P] at hswap; omega

/-- **Unconditional defect-$2$ bound when $\min(\dim(P), \dim(Q)) \le 2$**: for any finite nonempty
partial orders $P$ and $Q$ with $\min(\dim(P), \dim(Q)) \le 2$,
$\dim(P \times Q) \ge \dim(P) + \dim(Q) - 2$. -/
theorem posetDim_add_sub_two_le_prod_of_min_le_two {P Q : Type*}
    [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q]
    (h : min (posetDim P) (posetDim Q) ≤ 2) :
    (posetDim P : ℤ) + posetDim Q - 2 ≤ posetDim (P × Q) := by
  have hmax := max_posetDim_le_prod P Q
  omega

/-- **Unconditional defect-$1$ bound when $\min(\dim(P), \dim(Q)) \le 1$**: for any finite nonempty
partial orders $P$ and $Q$ with $\min(\dim(P), \dim(Q)) \le 1$,
$\dim(P \times Q) \ge \dim(P) + \dim(Q) - 1$. -/
theorem posetDim_add_sub_one_le_prod_of_min_le_one {P Q : Type*}
    [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q]
    (h : min (posetDim P) (posetDim Q) ≤ 1) :
    (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) := by
  have hmax := max_posetDim_le_prod P Q
  omega

/-- **Unconditional defect-$1$ bound for posets with least and greatest elements** (unbundled
`IsBot` / `IsTop` form): if $P$ and $Q$ are finite partial orders each possessing both a least
element and a greatest element, then $\dim(P \times Q) \ge \dim(P) + \dim(Q) - 1$. -/
theorem posetDim_add_sub_one_le_prod_of_exists_isBot_isTop {P Q : Type*}
    [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q]
    (hbP : ∃ b : P, IsBot b) (htP : ∃ t : P, IsTop t)
    (hbQ : ∃ b : Q, IsBot b) (htQ : ∃ t : Q, IsTop t) :
    (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) := by
  rw [posetDim_prod_of_exists_isBot_isTop hbP htP hbQ htQ]
  omega

/-- **Unconditional defect-$1$ bound for bounded posets**: for any finite bounded partial orders
$P$ and $Q$, $\dim(P \times Q) \ge \dim(P) + \dim(Q) - 1$. -/
theorem posetDim_add_sub_one_le_prod_of_boundedOrder (P Q : Type*)
    [PartialOrder P] [Finite P] [BoundedOrder P]
    [PartialOrder Q] [Finite Q] [BoundedOrder Q] :
    (posetDim P : ℤ) + posetDim Q - 1 ≤ posetDim (P × Q) := by
  rw [posetDim_prod_of_boundedOrder P Q]
  omega

end DualityAndSpecialCases

/-! ### Products with disjoint sums and reduction to connected posets -/

section ConnectedReduction

/-- **Order dimension of a finite disjoint sum multiplied by a poset ($n \ge 2$)**: for $n \ge 2$,
finite nonempty partial orders $P_0, \dots, P_{n-1}$, and a finite nonempty partial order $Q$,
$\dim\bigl((\Sigma_{i : \mathrm{Fin}\,n} P_i) \times Q\bigr) =
\max\bigl(2, \sup_{i < n} \dim(P_i \times Q)\bigr)$. -/
theorem posetDim_sigma_prod_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {P : Fin n → Type*} [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    (Q : Type*) [PartialOrder Q] [Finite Q] [Nonempty Q] :
    posetDim ((Σ i, P i) × Q) = max 2 (Finset.univ.sup fun i ↦ posetDim (P i × Q)) := by
  rw [(OrderIso.sigmaProdDistrib P Q).posetDim_eq, posetDim_sigma_of_two_le hn]

/-- **Order dimension of a binary disjoint sum multiplied by a poset**: for finite nonempty partial
orders $P_0$, $P_1$, and $Q$,
$\dim((P_0 \oplus P_1) \times Q) = \max\bigl(2, \max(\dim(P_0 \times Q), \dim(P_1 \times Q))\bigr)$.
-/
theorem posetDim_sum_prod (P₀ : Type*) (P₁ : Type*) (Q : Type*)
    [PartialOrder P₀] [Finite P₀] [Nonempty P₀]
    [PartialOrder P₁] [Finite P₁] [Nonempty P₁]
    [PartialOrder Q] [Finite Q] [Nonempty Q] :
    posetDim ((P₀ ⊕ P₁) × Q) = max 2 (max (posetDim (P₀ × Q)) (posetDim (P₁ × Q))) := by
  rw [(OrderIso.sumProdDistrib P₀ P₁ Q).posetDim_eq, posetDim_sum]

/-- **Reduction of `Order.PosetProductDimConjecture` to connected posets**: the general poset
product dimension conjecture holds for all finite nonempty partial orders if and only if
$\dim(C \times D) \ge \dim(C) + \dim(D) - 2$ holds for all finite nonempty connected partial orders
$C$ and $D$. -/
theorem posetProductDimConjecture_iff_connected :
    PosetProductDimConjecture ↔
      ∀ (C D : Type) [PartialOrder C] [Finite C] [Nonempty C]
        [PartialOrder D] [Finite D] [Nonempty D],
        IsConnectedPoset C → IsConnectedPoset D →
          (posetDim C : ℤ) + posetDim D - 2 ≤ posetDim (C × D) := by
  refine ⟨fun h C D _ _ _ _ _ _ _ _ ↦ h C D, fun hconn P Q _ _ _ _ _ _ ↦ ?_⟩
  by_cases hmin : min (posetDim P) (posetDim Q) ≤ 2
  · exact posetDim_add_sub_two_le_prod_of_min_le_two hmin
  · have hP3 : 3 ≤ posetDim P := by omega
    have hQ3 : 3 ≤ posetDim Q := by omega
    obtain ⟨m, _, C, _, _, _, hCconn, ⟨eP⟩⟩ := exists_orderIso_sigma_connected P
    obtain ⟨n, _, D, _, _, _, hDconn, ⟨eQ⟩⟩ := exists_orderIso_sigma_connected Q
    obtain ⟨i, hi⟩ := exists_posetDim_eq_of_three_le_posetDim_sigma (P := C)
      (eP.posetDim_eq ▸ hP3)
    obtain ⟨j, hj⟩ := exists_posetDim_eq_of_three_le_posetDim_sigma (P := D)
      (eQ.posetDim_eq ▸ hQ3)
    have hCi : posetDim (C i) = posetDim P := hi.trans eP.posetDim_eq.symm
    have hDj : posetDim (D j) = posetDim Q := hj.trans eQ.posetDim_eq.symm
    let emb : C i × D j ↪o P × Q :=
      prodOrderEmbeddingCongr
        ((OrderEmbedding.sigmaMk i).trans eP.symm.toOrderEmbedding)
        ((OrderEmbedding.sigmaMk j).trans eQ.symm.toOrderEmbedding)
    have hle : posetDim (C i × D j) ≤ posetDim (P × Q) := emb.posetDim_le
    have hCD := hconn (C i) (D j) (hCconn i) (hDconn j)
    omega

/-- Restriction equivalence of `Order.SameBoundProductDimConjecture` to connected posets (since
every poset possessing a least element or a greatest element is connected). -/
theorem sameBoundProductDimConjecture_iff_connected :
    SameBoundProductDimConjecture ↔
      ∀ (C D : Type) [PartialOrder C] [Finite C] [Nonempty C]
        [PartialOrder D] [Finite D] [Nonempty D],
        IsConnectedPoset C → IsConnectedPoset D →
          (((∃ b : C, IsBot b) ∧ (∃ b : D, IsBot b)) ∨
            ((∃ t : C, IsTop t) ∧ (∃ t : D, IsTop t))) →
          (posetDim C : ℤ) + posetDim D - 1 ≤ posetDim (C × D) := by
  refine ⟨fun h C D _ _ _ _ _ _ _ _ hex ↦ h C D hex, fun h C D _ _ _ _ _ _ hex ↦ ?_⟩
  rcases hex with ⟨hbC, hbD⟩ | ⟨htC, htD⟩
  · exact h C D (isConnectedPoset_of_exists_isBot hbC) (isConnectedPoset_of_exists_isBot hbD)
      (Or.inl ⟨hbC, hbD⟩)
  · exact h C D (isConnectedPoset_of_exists_isTop htC) (isConnectedPoset_of_exists_isTop htD)
      (Or.inr ⟨htC, htD⟩)

/-- Restriction equivalence of `Order.OppositeBoundProductDimConjecture` to connected posets (since
every poset possessing a least element or a greatest element is connected). -/
theorem oppositeBoundProductDimConjecture_iff_connected :
    OppositeBoundProductDimConjecture ↔
      ∀ (C D : Type) [PartialOrder C] [Finite C] [Nonempty C]
        [PartialOrder D] [Finite D] [Nonempty D],
        IsConnectedPoset C → IsConnectedPoset D →
          (((∃ b : C, IsBot b) ∧ (∃ t : D, IsTop t)) ∨
            ((∃ t : C, IsTop t) ∧ (∃ b : D, IsBot b))) →
          (posetDim C : ℤ) + posetDim D - 1 ≤ posetDim (C × D) := by
  refine ⟨fun h C D _ _ _ _ _ _ _ _ hex ↦ h C D hex, fun h C D _ _ _ _ _ _ hex ↦ ?_⟩
  rcases hex with ⟨hbC, htD⟩ | ⟨htC, hbD⟩
  · exact h C D (isConnectedPoset_of_exists_isBot hbC) (isConnectedPoset_of_exists_isTop htD)
      (Or.inl ⟨hbC, htD⟩)
  · exact h C D (isConnectedPoset_of_exists_isTop htC) (isConnectedPoset_of_exists_isBot hbD)
      (Or.inr ⟨htC, hbD⟩)

end ConnectedReduction

end Order
