module

public import PaperLib.Combinatorics.BoardTiling.AztecDiamond.RowPyramid
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Hom.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Row-Pyramid Generating Functions and Exchange Recurrences

This module develops the enumerative theory of the bivariate generating function
`Combinatorics.rowPyramidGenFun` of finite two-layer row pyramids `R_k` over arbitrary commutative
semirings, establishing its boundary evaluations, ring-homomorphism functoriality, three-term linear
recurrence, and universal subtraction-free bilinear Cassini/exchange identity.

## Main declarations

* `Combinatorics.rowPyramidGenFun`, `Combinatorics.rowPyramidGenFun_zero`,
  `Combinatorics.rowPyramidGenFun_one`, and `Combinatorics.map_rowPyramidGenFun`: bivariate
  generating function `∑_P y₀^{|whiteRemoved|} y₁^{|blackRemoved|}` of `RowPyramidPartition k`,
  initial values, and commutation with ring homomorphisms.
* `Combinatorics.rowPyramidGenFun_add_two_eq` and
  `Combinatorics.rowPyramidGenFun_three_term_recurrence`: subtraction-free and commutative-ring
  three-term linear recurrences.
* `Combinatorics.rowPyramidGenFun_mul_sub_two_eq`: universal bilinear Cassini/exchange identity
  over any commutative semiring, matching the Kronecker cluster exchange relation.

## References

* Grace Zhang, *Stable Cluster Variables*, arXiv:1810.03699 (2018) (source licensed under CC BY
  4.0).
-/

public section

namespace Combinatorics

/-- Bivariate generating function `∑_P y₀^{|whiteRemoved|} y₁^{|blackRemoved|}` of all stable
partitions of the row pyramid `R_k`. -/
def rowPyramidGenFun {R : Type*} [CommSemiring R] (k : ℕ) (y₀ y₁ : R) : R :=
  ∑ P : RowPyramidPartition k, y₀ ^ P.whiteRemoved.card * y₁ ^ P.blackRemoved.card

theorem rowPyramidGenFun_def {R : Type*} [CommSemiring R] (k : ℕ) (y₀ y₁ : R) :
    rowPyramidGenFun k y₀ y₁ =
      ∑ P : RowPyramidPartition k, y₀ ^ P.whiteRemoved.card * y₁ ^ P.blackRemoved.card := by rfl

@[simp, grind =]
theorem rowPyramidGenFun_zero {R : Type*} [CommSemiring R] (y₀ y₁ : R) :
    rowPyramidGenFun 0 y₀ y₁ = 1 := by
  rw [rowPyramidGenFun_def, Fintype.sum_unique]
  simp only [RowPyramidPartition.default_eq_empty, RowPyramidPartition.empty_whiteRemoved,
    RowPyramidPartition.empty_blackRemoved, Finset.card_empty, pow_zero, mul_one]

@[simp, grind =]
theorem rowPyramidGenFun_one {R : Type*} [CommSemiring R] (y₀ y₁ : R) :
    rowPyramidGenFun 1 y₀ y₁ = 1 + y₀ := by
  have huniv : (Finset.univ : Finset (RowPyramidPartition 1)) =
      {RowPyramidPartition.empty 1, RowPyramidPartition.ofInterval 1 0 1 (by omega) le_rfl} := by
    ext P
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 1) ∈ P.whiteRemoved
    · right
      ext x
      · fin_cases x
        exact iff_of_true h0 ((RowPyramidPartition.mem_ofInterval_whiteRemoved 1 0 1
          (by omega) le_rfl _).mpr ⟨le_rfl, Nat.zero_lt_one⟩)
      · exact Fin.elim0 x
    · left
      rw [RowPyramidPartition.eq_empty_iff_whiteRemoved_eq_empty,
        Finset.eq_empty_iff_forall_notMem]
      intro x; fin_cases x; exact h0
  have hne : RowPyramidPartition.empty 1 ≠
      RowPyramidPartition.ofInterval 1 0 1 (by omega) le_rfl := fun h ↦ by
    have hc := congrArg (fun P ↦ P.whiteRemoved.card) h
    simp only [RowPyramidPartition.empty_whiteRemoved, Finset.card_empty,
      RowPyramidPartition.ofInterval_whiteRemoved_card] at hc
    omega
  rw [rowPyramidGenFun_def, huniv, Finset.sum_pair hne]
  simp only [RowPyramidPartition.empty_whiteRemoved, RowPyramidPartition.empty_blackRemoved,
    Finset.card_empty, pow_zero, mul_one, RowPyramidPartition.ofInterval_whiteRemoved_card,
    RowPyramidPartition.ofInterval_blackRemoved_card, Nat.sub_zero, Nat.sub_self, pow_one]

/-- Ring homomorphisms commute with `rowPyramidGenFun`. -/
theorem map_rowPyramidGenFun {R S F : Type*} [CommSemiring R] [CommSemiring S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (k : ℕ) (y₀ y₁ : R) :
    f (rowPyramidGenFun k y₀ y₁) = rowPyramidGenFun k (f y₀) (f y₁) := by
  simp only [rowPyramidGenFun_def, map_sum, map_mul, map_pow]

private def initRow {n : ℕ} (P : RowPyramidPartition (n + 2)) : RowPyramidPartition (n + 1) where
  whiteRemoved := Finset.univ.filter fun x : Fin (n + 1) ↦ x.castSucc ∈ P.whiteRemoved
  blackRemoved := Finset.univ.filter fun i : Fin n ↦
    (⟨i.val, by omega⟩ : Fin (n + 1)) ∈ P.blackRemoved
  is_stable i hi := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact P.is_stable ⟨i.val, by omega⟩ hi

private def finCastBlack (n : ℕ) : Fin n ↪ Fin (n + 1) :=
  ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa only [Fin.mk.injEq] using h)⟩

private lemma last_notMem_map_castSucc {n : ℕ} (S : Finset (Fin (n + 1))) :
    Fin.last (n + 1) ∉ S.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩ := by
  simp only [Finset.mem_map, not_exists, not_and]
  intro x _ hx
  have hv := congrArg Fin.val hx
  simp only [Function.Embedding.coeFn_mk, Fin.val_castSucc, Fin.val_last] at hv
  omega

private lemma last_notMem_map_black {n : ℕ} (S : Finset (Fin n)) :
    Fin.last n ∉ S.map (finCastBlack n) := by
  simp only [Finset.mem_map, not_exists, not_and]
  intro i _ hi
  exact Nat.ne_of_lt i.isLt (congrArg Fin.val hi)

private def liftRow {n : ℕ} (Q : RowPyramidPartition (n + 1)) (bW bB : Bool)
    (hb : bB = true → bW = true ∧ Fin.last n ∈ Q.whiteRemoved) :
    RowPyramidPartition (n + 2) where
  whiteRemoved := (if bW then {Fin.last (n + 1)} else ∅) ∪
    Q.whiteRemoved.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  blackRemoved := (if bB then {Fin.last n} else ∅) ∪ Q.blackRemoved.map (finCastBlack n)
  is_stable i hi := by
    simp only [Finset.mem_union, Finset.mem_map] at hi ⊢
    rcases hi with hiB | ⟨j, hj, rfl⟩
    · cases bB with
      | false => simp at hiB
      | true =>
        simp only [ite_true, Finset.mem_singleton] at hiB
        subst hiB
        rcases hb rfl with ⟨rfl, hQ⟩
        exact ⟨Or.inr ⟨Fin.last n, hQ, rfl⟩,
          Or.inl (Finset.mem_singleton.mpr (Fin.ext (by simp)))⟩
    · have hst := Q.is_stable j hj
      exact ⟨Or.inr ⟨⟨j.val, by omega⟩, hst.1, rfl⟩, Or.inr ⟨⟨j.val + 1, by omega⟩, hst.2, rfl⟩⟩

private lemma initRow_liftRow {n : ℕ} (Q : RowPyramidPartition (n + 1)) (bW bB : Bool) (hb) :
    initRow (liftRow Q bW bB hb) = Q := by
  ext x
  · have hne : x.castSucc ≠ Fin.last (n + 1) := by
      intro h; have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at hv
      omega
    cases bW <;> simp only [initRow, liftRow, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, hne,
      false_or, Finset.mem_map, Function.Embedding.coeFn_mk, (Fin.castSucc_injective _).eq_iff,
      exists_eq_right]
  · have hne : finCastBlack n x ≠ Fin.last n :=
      fun h ↦ Nat.ne_of_lt x.isLt (congrArg Fin.val h)
    have heq : (⟨x.val, by omega⟩ : Fin (n + 1)) = finCastBlack n x := rfl
    cases bB <;> simp only [initRow, liftRow, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, heq,
      hne, false_or, Finset.mem_map, (finCastBlack n).injective.eq_iff, exists_eq_right]

private def rowSplitEquiv (n : ℕ) :
    RowPyramidPartition (n + 2) ≃
      RowPyramidPartition (n + 1) ⊕
        (RowPyramidPartition (n + 1) ⊕
          { Q : RowPyramidPartition (n + 1) // Fin.last n ∈ Q.whiteRemoved }) where
  toFun P :=
    if hw : Fin.last (n + 1) ∈ P.whiteRemoved then
      if hb : Fin.last n ∈ P.blackRemoved then
        Sum.inr (Sum.inr ⟨initRow P, by
          simp only [initRow, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (P.is_stable (Fin.last n) hb).1⟩)
      else Sum.inr (Sum.inl (initRow P))
    else Sum.inl (initRow P)
  invFun
    | Sum.inl Q => liftRow Q false false (by simp)
    | Sum.inr (Sum.inl Q) => liftRow Q true false (by simp)
    | Sum.inr (Sum.inr ⟨Q, hQ⟩) => liftRow Q true true (fun _ ↦ ⟨rfl, hQ⟩)
  left_inv P := by
    have hrestore : ∀ (bW bB : Bool) (hb) (hw_iff : bW = true ↔ Fin.last (n + 1) ∈ P.whiteRemoved)
        (hb_iff : bB = true ↔ Fin.last n ∈ P.blackRemoved),
        liftRow (initRow P) bW bB hb = P := by
      intro bW bB hb hw_iff hb_iff
      ext x
      · by_cases hx : x = Fin.last (n + 1)
        · subst hx
          cases bW <;> simp only [liftRow, Bool.false_eq_true, ↓reduceIte, Finset.mem_union,
            Finset.mem_singleton, Finset.notMem_empty, last_notMem_map_castSucc, or_false,
            true_iff, false_iff] at hw_iff ⊢ <;> exact hw_iff
        · have hlt : x.val < n + 1 := by
            have hne : x.val ≠ n + 1 := fun hv ↦ hx (Fin.ext hv); omega
          have hxc : (⟨x.val, hlt⟩ : Fin (n + 1)).castSucc = x := Fin.ext rfl
          rw [← hxc]
          cases bW <;> simp only [liftRow, initRow, Bool.false_eq_true, ↓reduceIte,
            Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, hxc ▸ hx, false_or,
            Finset.mem_map, Function.Embedding.coeFn_mk, (Fin.castSucc_injective _).eq_iff,
            exists_eq_right, Finset.mem_filter, Finset.mem_univ, true_and]
      · by_cases hx : x = Fin.last n
        · subst hx
          cases bB <;> simp only [liftRow, Bool.false_eq_true, ↓reduceIte, Finset.mem_union,
            Finset.mem_singleton, Finset.notMem_empty, last_notMem_map_black (n := n), or_false,
            true_iff, false_iff] at hb_iff ⊢ <;> exact hb_iff
        · have hlt : x.val < n := by
            have hne : x.val ≠ n := fun hv ↦ hx (Fin.ext hv); omega
          have hxc : finCastBlack n ⟨x.val, hlt⟩ = x := Fin.ext rfl
          rw [← hxc]
          cases bB <;> simp only [liftRow, initRow, Bool.false_eq_true, ↓reduceIte,
            Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, hxc ▸ hx, false_or,
            Finset.mem_map, (finCastBlack n).injective.eq_iff, exists_eq_right, Finset.mem_filter,
            Finset.mem_univ, true_and]
          all_goals rfl
    by_cases hw : Fin.last (n + 1) ∈ P.whiteRemoved
    · by_cases hb : Fin.last n ∈ P.blackRemoved
      · simp only [hw, hb, dite_true]
        exact hrestore true true _ (by simp [hw]) (by simp [hb])
      · simp only [hw, hb, dite_true, dite_false]
        exact hrestore true false _ (by simp [hw]) (by simp [hb])
    · have hb : Fin.last n ∉ P.blackRemoved := fun h ↦ hw (P.is_stable (Fin.last n) h).2
      simp only [hw, dite_false]
      exact hrestore false false _ (by simp [hw]) (by simp [hb])
  right_inv s := by
    rcases s with Q | Q | ⟨Q, hQ⟩
    · have hw : Fin.last (n + 1) ∉ (liftRow Q false false (by simp)).whiteRemoved := by
        simp only [liftRow, Bool.false_eq_true, ↓reduceIte, Finset.empty_union,
          last_notMem_map_castSucc, not_false_eq_true]
      simp only [hw, dite_false, initRow_liftRow]
    · have hw : Fin.last (n + 1) ∈ (liftRow Q true false (by simp)).whiteRemoved := by
        simp only [liftRow, ↓reduceIte, Finset.singleton_union, Finset.mem_insert, true_or]
      have hb : Fin.last n ∉ (liftRow Q true false (by simp)).blackRemoved := by
        simp only [liftRow, Bool.false_eq_true, ↓reduceIte, Finset.empty_union,
          last_notMem_map_black (n := n), not_false_eq_true]
      simp only [hw, hb, dite_true, dite_false, initRow_liftRow]
    · have hw : Fin.last (n + 1) ∈ (liftRow Q true true (fun _ ↦ ⟨rfl, hQ⟩)).whiteRemoved := by
        simp only [liftRow, ↓reduceIte, Finset.singleton_union, Finset.mem_insert, true_or]
      have hb : Fin.last n ∈ (liftRow Q true true (fun _ ↦ ⟨rfl, hQ⟩)).blackRemoved := by
        simp only [liftRow, ↓reduceIte, Finset.singleton_union, Finset.mem_insert, true_or]
      simp only [hw, hb, dite_true, initRow_liftRow]

private lemma sum_notMem_last_eq {R : Type*} [CommSemiring R] (m : ℕ) (y₀ y₁ : R) :
    (∑ P ∈ Finset.univ.filter (fun P : RowPyramidPartition (m + 1) ↦
        Fin.last m ∉ P.whiteRemoved),
      y₀ ^ P.whiteRemoved.card * y₁ ^ P.blackRemoved.card) =
    rowPyramidGenFun m y₀ y₁ := by
  cases m with
  | zero =>
    have hflt : Finset.univ.filter (fun P : RowPyramidPartition 1 ↦
        Fin.last 0 ∉ P.whiteRemoved) = {RowPyramidPartition.empty 1} := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        RowPyramidPartition.eq_empty_iff_whiteRemoved_eq_empty]
      exact ⟨fun h0 ↦ Finset.eq_empty_iff_forall_notMem.mpr fun x ↦
        (Subsingleton.elim x (Fin.last 0)) ▸ h0,
        fun hW ↦ by simp only [hW, Finset.notMem_empty, not_false_eq_true]⟩
    rw [hflt, Finset.sum_singleton, rowPyramidGenFun_zero]
    simp only [RowPyramidPartition.empty_whiteRemoved, RowPyramidPartition.empty_blackRemoved,
      Finset.card_empty, pow_zero, mul_one]
  | succ n =>
    rw [rowPyramidGenFun_def]
    symm
    refine Finset.sum_bij (fun Q _ ↦ liftRow Q false false (by simp)) ?_ ?_ ?_ ?_
    · intro Q _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, liftRow, Bool.false_eq_true,
        ↓reduceIte, Finset.empty_union, last_notMem_map_castSucc, not_false_eq_true]
    · intro Q₁ _ Q₂ _ h
      simpa only [initRow_liftRow] using congrArg initRow h
    · intro P hP
      have hw : Fin.last (n + 1) ∉ P.whiteRemoved := (Finset.mem_filter.mp hP).2
      refine ⟨initRow P, Finset.mem_univ _, ?_⟩
      have hleft := (rowSplitEquiv n).left_inv P
      simpa only [rowSplitEquiv, hw, dite_false] using hleft
    · intro Q _
      simp only [liftRow, Bool.false_eq_true, ↓reduceIte, Finset.empty_union, Finset.card_map]

/-- Subtraction-free 3-term linear recurrence for `rowPyramidGenFun` over any commutative
semiring. -/
theorem rowPyramidGenFun_add_two_eq {R : Type*} [CommSemiring R] (n : ℕ) (y₀ y₁ : R) :
    rowPyramidGenFun (n + 2) y₀ y₁ + y₀ * y₁ * rowPyramidGenFun n y₀ y₁ =
      (1 + y₀ + y₀ * y₁) * rowPyramidGenFun (n + 1) y₀ y₁ := by
  have heq : rowPyramidGenFun (n + 2) y₀ y₁ =
      rowPyramidGenFun (n + 1) y₀ y₁ + y₀ * rowPyramidGenFun (n + 1) y₀ y₁ +
        y₀ * y₁ * ∑ Q ∈ Finset.univ.filter (fun Q : RowPyramidPartition (n + 1) ↦
            Fin.last n ∈ Q.whiteRemoved),
          y₀ ^ Q.whiteRemoved.card * y₁ ^ Q.blackRemoved.card := by
    rw [rowPyramidGenFun_def]
    rw [← (rowSplitEquiv n).symm.sum_comp]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h0 : (∑ Q : RowPyramidPartition (n + 1),
        y₀ ^ ((rowSplitEquiv n).symm (Sum.inl Q)).whiteRemoved.card *
          y₁ ^ ((rowSplitEquiv n).symm (Sum.inl Q)).blackRemoved.card) =
        rowPyramidGenFun (n + 1) y₀ y₁ := by
      rw [rowPyramidGenFun_def]
      refine Fintype.sum_congr _ _ fun Q ↦ ?_
      simp only [rowSplitEquiv, Equiv.coe_fn_symm_mk, liftRow, Bool.false_eq_true, ↓reduceIte,
        Finset.empty_union, Finset.card_map]
    have h1 : (∑ Q : RowPyramidPartition (n + 1),
        y₀ ^ ((rowSplitEquiv n).symm (Sum.inr (Sum.inl Q))).whiteRemoved.card *
          y₁ ^ ((rowSplitEquiv n).symm (Sum.inr (Sum.inl Q))).blackRemoved.card) =
        y₀ * rowPyramidGenFun (n + 1) y₀ y₁ := by
      rw [rowPyramidGenFun_def, Finset.mul_sum]
      refine Fintype.sum_congr _ _ fun Q ↦ ?_
      have hw : ((rowSplitEquiv n).symm (Sum.inr (Sum.inl Q))).whiteRemoved.card =
          Q.whiteRemoved.card + 1 := by
        simp only [rowSplitEquiv, Equiv.coe_fn_symm_mk, liftRow, ↓reduceIte,
          Finset.singleton_union, Finset.card_insert_of_notMem (last_notMem_map_castSucc _),
          Finset.card_map]
      have hb : ((rowSplitEquiv n).symm (Sum.inr (Sum.inl Q))).blackRemoved.card =
          Q.blackRemoved.card := by
        simp only [rowSplitEquiv, Equiv.coe_fn_symm_mk, liftRow, Bool.false_eq_true, ↓reduceIte,
          Finset.empty_union, Finset.card_map]
      rw [hw, hb, pow_succ]
      ring
    have h2 : (∑ q : { Q : RowPyramidPartition (n + 1) // Fin.last n ∈ Q.whiteRemoved },
        y₀ ^ ((rowSplitEquiv n).symm (Sum.inr (Sum.inr q))).whiteRemoved.card *
          y₁ ^ ((rowSplitEquiv n).symm (Sum.inr (Sum.inr q))).blackRemoved.card) =
        y₀ * y₁ * ∑ Q ∈ Finset.univ.filter (fun Q : RowPyramidPartition (n + 1) ↦
            Fin.last n ∈ Q.whiteRemoved),
          y₀ ^ Q.whiteRemoved.card * y₁ ^ Q.blackRemoved.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun q _ ↦ q.val)
        (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun Q hQ ↦ ⟨⟨Q, (Finset.mem_filter.mp hQ).2⟩, Finset.mem_univ _, rfl⟩)
        fun ⟨Q, hQ⟩ _ ↦ ?_
      have hw : ((rowSplitEquiv n).symm (Sum.inr (Sum.inr ⟨Q, hQ⟩))).whiteRemoved.card =
          Q.whiteRemoved.card + 1 := by
        simp only [rowSplitEquiv, Equiv.coe_fn_symm_mk, liftRow, ↓reduceIte,
          Finset.singleton_union, Finset.card_insert_of_notMem (last_notMem_map_castSucc _),
          Finset.card_map]
      have hb : ((rowSplitEquiv n).symm (Sum.inr (Sum.inr ⟨Q, hQ⟩))).blackRemoved.card =
          Q.blackRemoved.card + 1 := by
        simp only [rowSplitEquiv, Equiv.coe_fn_symm_mk, liftRow, ↓reduceIte,
          Finset.singleton_union,
          Finset.card_insert_of_notMem (last_notMem_map_black (n := n) Q.blackRemoved),
          Finset.card_map]
      rw [hw, hb, pow_succ, pow_succ]
      ring
    rw [h0, h1, h2, add_assoc]
  have hQsplit : rowPyramidGenFun (n + 1) y₀ y₁ =
      (∑ Q ∈ Finset.univ.filter (fun Q : RowPyramidPartition (n + 1) ↦
          Fin.last n ∈ Q.whiteRemoved),
        y₀ ^ Q.whiteRemoved.card * y₁ ^ Q.blackRemoved.card) +
      rowPyramidGenFun n y₀ y₁ := by
    rw [rowPyramidGenFun_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun Q : RowPyramidPartition (n + 1) ↦ Fin.last n ∈ Q.whiteRemoved),
      sum_notMem_last_eq n y₀ y₁]
  rw [heq]
  calc
    rowPyramidGenFun (n + 1) y₀ y₁ + y₀ * rowPyramidGenFun (n + 1) y₀ y₁ +
        y₀ * y₁ * (∑ Q ∈ Finset.univ.filter (fun Q : RowPyramidPartition (n + 1) ↦
            Fin.last n ∈ Q.whiteRemoved), y₀ ^ Q.whiteRemoved.card * y₁ ^ Q.blackRemoved.card) +
        y₀ * y₁ * rowPyramidGenFun n y₀ y₁
      = (1 + y₀) * rowPyramidGenFun (n + 1) y₀ y₁ +
          y₀ * y₁ * ((∑ Q ∈ Finset.univ.filter (fun Q : RowPyramidPartition (n + 1) ↦
              Fin.last n ∈ Q.whiteRemoved), y₀ ^ Q.whiteRemoved.card * y₁ ^ Q.blackRemoved.card) +
            rowPyramidGenFun n y₀ y₁) := by ring
    _ = (1 + y₀ + y₀ * y₁) * rowPyramidGenFun (n + 1) y₀ y₁ := by rw [← hQsplit]; ring

/-- Three-term linear recurrence for `rowPyramidGenFun` over any commutative ring (`2 ≤ k`). -/
theorem rowPyramidGenFun_three_term_recurrence {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (y₀ y₁ : R) :
    rowPyramidGenFun k y₀ y₁ =
      (1 + y₀ + y₀ * y₁) * rowPyramidGenFun (k - 1) y₀ y₁ -
        y₀ * y₁ * rowPyramidGenFun (k - 2) y₀ y₁ := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hk1 : n + 2 - 1 = n + 1 := by omega
  have hk2 : n + 2 - 2 = n := by omega
  rw [hk1, hk2]
  exact eq_sub_of_add_eq (rowPyramidGenFun_add_two_eq n y₀ y₁)

private lemma rowPyramidGenFun_cassini_commRing {R : Type*} [CommRing R] (n : ℕ) (y₀ y₁ : R) :
    rowPyramidGenFun (n + 2) y₀ y₁ * rowPyramidGenFun n y₀ y₁ -
      (rowPyramidGenFun (n + 1) y₀ y₁) ^ 2 = y₀ ^ (n + 2) * y₁ ^ (n + 1) := by
  induction n with
  | zero =>
    have h2 := rowPyramidGenFun_three_term_recurrence (k := 2) le_rfl y₀ y₁
    have h21 : (2 : ℕ) - 1 = 1 := rfl
    have h22 : (2 : ℕ) - 2 = 0 := rfl
    rw [h21, h22, rowPyramidGenFun_one, rowPyramidGenFun_zero] at h2
    rw [h2, rowPyramidGenFun_zero, rowPyramidGenFun_one]
    ring
  | succ n ih =>
    have h3 := rowPyramidGenFun_three_term_recurrence (k := n + 3) (by omega) y₀ y₁
    have h2 := rowPyramidGenFun_three_term_recurrence (k := n + 2) (by omega) y₀ y₁
    have hn31 : n + 3 - 1 = n + 2 := by omega
    have hn32 : n + 3 - 2 = n + 1 := by omega
    have hn21 : n + 2 - 1 = n + 1 := by omega
    have hn22 : n + 2 - 2 = n := by omega
    rw [hn31, hn32] at h3
    rw [hn21, hn22] at h2
    calc
      rowPyramidGenFun (n + 3) y₀ y₁ * rowPyramidGenFun (n + 1) y₀ y₁ -
          (rowPyramidGenFun (n + 2) y₀ y₁) ^ 2
        = rowPyramidGenFun (n + 2) y₀ y₁ *
            ((1 + y₀ + y₀ * y₁) * rowPyramidGenFun (n + 1) y₀ y₁ -
              rowPyramidGenFun (n + 2) y₀ y₁) -
            y₀ * y₁ * (rowPyramidGenFun (n + 1) y₀ y₁) ^ 2 := by rw [h3]; ring
      _ = y₀ * y₁ *
            (rowPyramidGenFun (n + 2) y₀ y₁ * rowPyramidGenFun n y₀ y₁ -
              (rowPyramidGenFun (n + 1) y₀ y₁) ^ 2) := by rw [h2]; ring
      _ = y₀ ^ (n + 3) * y₁ ^ (n + 2) := by rw [ih]; ring

/-- Universal bilinear Cassini/exchange recurrence for `rowPyramidGenFun` over **any** commutative
semiring (`2 ≤ k`):
`rowPyramidGenFun k y₀ y₁ * rowPyramidGenFun (k - 2) y₀ y₁ =
  y₀ ^ k * y₁ ^ (k - 1) + (rowPyramidGenFun (k - 1) y₀ y₁) ^ 2`,
matching the Kronecker cluster exchange relation. -/
theorem rowPyramidGenFun_mul_sub_two_eq {R : Type*} [CommSemiring R] {k : ℕ} (hk : 2 ≤ k)
    (y₀ y₁ : R) :
    rowPyramidGenFun k y₀ y₁ * rowPyramidGenFun (k - 2) y₀ y₁ =
      y₀ ^ k * y₁ ^ (k - 1) + (rowPyramidGenFun (k - 1) y₀ y₁) ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hk1 : n + 2 - 1 = n + 1 := by omega
  have hk2 : n + 2 - 2 = n := by omega
  rw [hk1, hk2]
  let X₀Z : MvPolynomial Bool ℤ := MvPolynomial.X false
  let X₁Z : MvPolynomial Bool ℤ := MvPolynomial.X true
  have hZ : rowPyramidGenFun (n + 2) X₀Z X₁Z * rowPyramidGenFun n X₀Z X₁Z =
      X₀Z ^ (n + 2) * X₁Z ^ (n + 1) + (rowPyramidGenFun (n + 1) X₀Z X₁Z) ^ 2 :=
    eq_add_of_sub_eq (rowPyramidGenFun_cassini_commRing n X₀Z X₁Z)
  let ι : MvPolynomial Bool ℕ →+* MvPolynomial Bool ℤ := MvPolynomial.map (Nat.castRingHom ℤ)
  let X₀N : MvPolynomial Bool ℕ := MvPolynomial.X false
  let X₁N : MvPolynomial Bool ℕ := MvPolynomial.X true
  have hN : rowPyramidGenFun (n + 2) X₀N X₁N * rowPyramidGenFun n X₀N X₁N =
      X₀N ^ (n + 2) * X₁N ^ (n + 1) + (rowPyramidGenFun (n + 1) X₀N X₁N) ^ 2 := by
    apply MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    change ι _ = ι _
    simp only [map_mul, map_add, map_pow, map_rowPyramidGenFun, ι, X₀N, X₁N, MvPolynomial.map_X]
    exact hZ
  let φ : MvPolynomial Bool ℕ →ₐ[ℕ] R := MvPolynomial.aeval (fun b : Bool ↦ cond b y₁ y₀)
  simpa only [map_mul, map_add, map_pow, map_rowPyramidGenFun, φ, X₀N, X₁N,
    MvPolynomial.aeval_X, Bool.cond_false, Bool.cond_true] using congrArg φ hN

end Combinatorics
