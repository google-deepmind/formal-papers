module

public import PaperLib.Combinatorics.Additive.CapSet
public import Mathlib.Algebra.MvPolynomial.Degrees

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Multilinear Polynomial Rank Lemma and Tao's Slice Rank

This module develops two foundational polynomial-method rank tools:

1. **Croot–Lev–Pach Multilinear Polynomial Lemma**:
   - `MvPolynomial.forall_degreeOf_le_one_iff_support_le_one`: equivalence between coordinatewise
     degree bounds `∀ i, f.degreeOf i ≤ 1` and monomial support multilinearity
     `∀ m ∈ f.support, ∀ i, m i ≤ 1`.
   - `MvPolynomial.degreeOf_prod_X_finset_le_one`: squarefree coordinate products `∏ j ∈ s, X j`
     have individual degree at most `1` in every variable.
   - `MvPolynomial.eval_zero_at_zero_of_forall_degreeOf_le_one` and
     `MvPolynomial.eval_zero_at_zero_of_forall_support_le_one`: over any field `F`, if a
     multilinear polynomial `f ∈ F[X₀, ..., X_{n-1}]` of total degree at most `d` satisfies
     `f(a - b) = 0` for all distinct `a, b ∈ A ⊆ F^n` with
     `2 * ∑ i ∈ Finset.range (d / 2 + 1), n.choose i < A.card`, then `f(0) = 0`.
2. **Tao's Slice Rank**:
   - `hasSliceRankLe_card`: every three-tensor `T : I → I → I → K` over a commutative semiring
     `K` and finite index type `I` satisfies `HasSliceRankLe T (Fintype.card I)`.
   - `sliceRank` (`sliceRank_def`, `hasSliceRankLe_sliceRank`, `sliceRank_le_iff`,
     `le_sliceRank_iff`, `sliceRank_le_card`, `sliceRank_diag_eq_card`): minimum `r : ℕ` with
     `HasSliceRankLe T r`, equaling `Fintype.card I` for diagonal tensors over a field.
   - `hasSliceRankLe_max_one_card`, `sliceRankPos` (`sliceRankPos_def`, `one_le_sliceRankPos`,
     `hasSliceRankLe_sliceRankPos`, `sliceRankPos_le_iff`, `le_sliceRankPos_iff`,
     `sliceRankPos_eq_max_one_sliceRank`, `sliceRankPos_diag_eq_card`): Tao–Sawin positive
     slice rank (minimum `d ≥ 1` with `HasSliceRankLe T d`), equaling `Fintype.card I` for
     nonempty diagonal tensors over a field.
3. **Non-Vacuity and Sharpness Witnesses**:
   - Positive, negative, and equality-sharpness witnesses for multilinear polynomials and the
     Croot–Lev–Pach lemma (`MvPolynomial.exists_nonzero_forall_degreeOf_le_one_fin_two`,
     `MvPolynomial.exists_not_forall_degreeOf_le_one_fin_two`,
     `MvPolynomial.eval_zero_at_zero_of_forall_degreeOf_le_one_witness`,
     `MvPolynomial.eval_zero_at_zero_sharp_finOne`), together with diagonal, rank-1, and zero-tensor
     witnesses for `sliceRank` and `sliceRankPos` (`sliceRank_diag_finTwo_eq_two`,
     `sliceRankPos_diag_finTwo_eq_two`, `sliceRank_const_finTwo_eq_one`,
     `sliceRankPos_const_finTwo_eq_one`, `sliceRank_zero_finTwo`, `sliceRankPos_zero_finTwo`).

## Main declarations

* `MvPolynomial.forall_degreeOf_le_one_iff_support_le_one`
* `MvPolynomial.degreeOf_prod_X_finset_le_one`
* `MvPolynomial.eval_zero_at_zero_of_forall_degreeOf_le_one`
* `MvPolynomial.eval_zero_at_zero_of_forall_support_le_one`
* `hasSliceRankLe_card`, `hasSliceRankLe_max_one_card`, `sliceRank`, `sliceRank_def`,
  `hasSliceRankLe_sliceRank`, `sliceRank_le_iff`, `le_sliceRank_iff`, `sliceRank_le_card`,
  `sliceRank_diag_eq_card`
* `sliceRankPos`, `sliceRankPos_def`, `one_le_sliceRankPos`, `hasSliceRankLe_sliceRankPos`,
  `sliceRankPos_le_iff`, `le_sliceRankPos_iff`, `sliceRankPos_eq_max_one_sliceRank`,
  `sliceRankPos_diag_eq_card`

## Source correspondence

* Croot, Lev, and Pach (2017), *Progression-free sets in $\mathbb{Z}_4^n$ are exponentially
  small*, Ann. of Math. 185, Lemma 1 (`MvPolynomial.eval_zero_at_zero_of_forall_degreeOf_le_one`).
* Tao and Sawin (2016), *Notes on the "slice rank" of tensors* (`sliceRank`, `sliceRankPos`,
  `sliceRank_diag_eq_card`, `sliceRankPos_diag_eq_card`).

## References

* Ernie Croot, Vsevolod F. Lev, Péter Pál Pach, *Past and future of the cap set problem*,
  arXiv:2408.02328 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Multilinear Polynomials and the Croot–Lev–Pach Lemma -/

namespace MvPolynomial

/-- Coordinatewise degree at most `1` is equivalent to every monomial exponent in the support
being at most `1`. -/
theorem forall_degreeOf_le_one_iff_support_le_one {σ R : Type*} [CommSemiring R]
    (f : MvPolynomial σ R) :
    (∀ i : σ, f.degreeOf i ≤ 1) ↔ (∀ m ∈ f.support, ∀ i : σ, m i ≤ 1) :=
  ⟨fun h m hm i ↦ (degreeOf_le_iff.mp (h i)) m hm,
    fun h i ↦ degreeOf_le_iff.mpr fun m hm ↦ h m hm i⟩

/-- Every finite product of distinct indeterminates `∏ j ∈ s, X j` has individual degree at most
`1` in every variable. -/
theorem degreeOf_prod_X_finset_le_one {σ R : Type*} [CommSemiring R]
    (s : Finset σ) (i : σ) :
    (∏ j ∈ s, (X j : MvPolynomial σ R)).degreeOf i ≤ 1 := by
  classical
  suffices h : (∏ j ∈ s, (X j : MvPolynomial σ R)).degreeOf i ≤ if i ∈ s then 1 else 0 from
    h.trans (by split_ifs <;> omega)
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_comm]
    by_cases hia : i = a
    · subst hia
      simp only [Finset.mem_insert_self, ↓reduceIte]
      have hns : i ∉ s := ha
      rw [ite_eq_right hns] at ih
      exact (degreeOf_mul_X_self i _).trans (by omega)
    · rw [degreeOf_mul_X_of_ne _ hia]
      simpa [Finset.mem_insert, hia] using ih

private lemma prod_add_split_card_le {F : Type*} [CommRing F] {n d : ℕ}
    (S : Finset (Fin n)) (hSd : S.card ≤ d) (x y : Fin n → F) :
    ∏ i ∈ S, (x i + y i) =
      (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card ≤ d / 2),
        (∏ i ∈ I, x i) * (if I ⊆ S then ∏ i ∈ S \ I, y i else 0)) +
      (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) ↦ J.card ≤ d / 2),
        (if J ⊆ S ∧ ¬ (S \ J).card ≤ d / 2 then ∏ i ∈ S \ J, x i else 0) *
          (∏ i ∈ J, y i)) := by
  classical
  let Low : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card ≤ d / 2)
  rw [Finset.prod_add, ← Finset.sum_filter_add_sum_filter_not S.powerset
    (fun I ↦ I.card ≤ d / 2)]
  congr 1
  · have hfilt : S.powerset.filter (fun I ↦ I.card ≤ d / 2) = Low.filter (fun I ↦ I ⊆ S) := by
      ext I
      simp only [Low, Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and, and_comm]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    split_ifs <;> simp
  · have hbij : ∑ I ∈ S.powerset.filter (fun I ↦ ¬ I.card ≤ d / 2),
        (∏ i ∈ I, x i) * ∏ i ∈ S \ I, y i =
        ∑ J ∈ S.powerset.filter (fun J ↦ ¬ (S \ J).card ≤ d / 2),
          (∏ i ∈ S \ J, x i) * ∏ i ∈ J, y i := by
      refine Finset.sum_bij (fun I _ ↦ S \ I) ?_ ?_ ?_ ?_
      · intro I hI
        obtain ⟨hIS, hgt⟩ := Finset.mem_filter.mp hI
        have hIS' : I ⊆ S := Finset.mem_powerset.mp hIS
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.sdiff_subset, true_and,
          Finset.sdiff_sdiff_eq_self hIS']
        exact hgt
      · intro I₁ hI₁ I₂ hI₂ heq
        have h1 : I₁ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hI₁).1
        have h2 : I₂ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hI₂).1
        rw [← Finset.sdiff_sdiff_eq_self h1, heq, Finset.sdiff_sdiff_eq_self h2]
      · intro J hJ
        obtain ⟨hJS, hgt⟩ := Finset.mem_filter.mp hJ
        have hJS' : J ⊆ S := Finset.mem_powerset.mp hJS
        refine ⟨S \ J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, hgt⟩,
          Finset.sdiff_sdiff_eq_self hJS'⟩
      · intro I hI
        have hIS : I ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
        rw [Finset.sdiff_sdiff_eq_self hIS]
    have hfilt2 : S.powerset.filter (fun J ↦ ¬ (S \ J).card ≤ d / 2) =
        Low.filter (fun J ↦ J ⊆ S ∧ ¬ (S \ J).card ≤ d / 2) := by
      ext J
      simp only [Low, Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hJS, hgt⟩
        have hsum : (S \ J).card + J.card = S.card := Finset.card_sdiff_add_card_eq_card hJS
        have hJ_le : J.card ≤ d / 2 := by omega
        exact ⟨hJ_le, hJS, hgt⟩
      · rintro ⟨_, hJS, hgt⟩
        exact ⟨hJS, hgt⟩
    rw [hbij, hfilt2, Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    split_ifs <;> simp

/-- **Croot–Lev–Pach Multilinear Polynomial Lemma**: over any field `F`, if a multilinear
polynomial `f ∈ F[X₀, ..., X_{n-1}]` (every variable having degree at most `1`) of total degree
at most `d` satisfies `f(a - b) = 0` for all distinct `a, b ∈ A ⊆ F^n` with
`2 * ∑ i ∈ Finset.range (d / 2 + 1), n.choose i < A.card`, then `f(0) = 0`. -/
theorem eval_zero_at_zero_of_forall_degreeOf_le_one {F : Type*} [Field F] {n d : ℕ}
    (f : MvPolynomial (Fin n) F)
    (hml : ∀ i : Fin n, f.degreeOf i ≤ 1)
    (hdeg : f.totalDegree ≤ d)
    (A : Finset (Fin n → F))
    (hcard : 2 * ∑ i ∈ Finset.range (d / 2 + 1), n.choose i < A.card)
    (heval : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → eval (a - b) f = 0) :
    eval 0 f = 0 := by
  classical
  by_contra hf0
  let Low : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card ≤ d / 2)
  have hLow_card : Low.card = ∑ i ∈ Finset.range (d / 2 + 1), n.choose i := by
    have hbi : Low = (Finset.range (d / 2 + 1)).biUnion
        (fun k ↦ (Finset.univ : Finset (Fin n)).powersetCard k) := by
      ext I
      simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
      exact ⟨fun h ↦ ⟨I.card, h, rfl⟩, fun ⟨k, hk, heq⟩ ↦ heq ▸ hk⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro I hIi hIj
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hIi hIj
      exact hij (hIi.symm.trans hIj)
  let A' := {x : Fin n → F // x ∈ A}
  let M : Matrix A' A' F := Matrix.of fun a b ↦ eval (a.val - b.val) f
  have hM_diag : M = Matrix.diagonal (fun _ : A' ↦ eval 0 f) := by
    ext a b
    simp only [M, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp [sub_self]
    · have hne : a.val ≠ b.val := fun h ↦ hab (Subtype.ext h)
      simp only [hab, ↓reduceIte]
      exact heval a.val a.property b.val b.property hne
  have hM_rank_eq : M.rank = A.card := by
    rw [hM_diag, Matrix.rank_diagonal]
    have hcard_sub : Fintype.card {a : A' // eval 0 f ≠ 0} = Fintype.card A' :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ hf0)
    exact hcard_sub.trans (Fintype.card_coe A)
  have hsupp_ml := (forall_degreeOf_le_one_iff_support_le_one f).mp hml
  have hm_card_le : ∀ m ∈ f.support, m.support.card ≤ d := fun m hm ↦ by
    have hsum1 : m.support.card = m.sum fun _ e ↦ e := by
      rw [Finset.card_eq_sum_ones, Finsupp.sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : m i ≤ 1 := hsupp_ml m hm i
      have hne : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
      omega
    exact hsum1 ▸ (le_totalDegree hm).trans hdeg
  let u₁ : Finset (Fin n) → A' → F := fun I a ↦ ∏ i ∈ I, a.val i
  let v₁ : Finset (Fin n) → A' → F := fun I b ↦
    ∑ m ∈ f.support, if I ⊆ m.support then f.coeff m * ∏ i ∈ m.support \ I, (-b.val i) else 0
  let u₂ : Finset (Fin n) → A' → F := fun J a ↦
    ∑ m ∈ f.support,
      if J ⊆ m.support ∧ ¬ (m.support \ J).card ≤ d / 2
      then f.coeff m * ∏ i ∈ m.support \ J, a.val i
      else 0
  let v₂ : Finset (Fin n) → A' → F := fun J b ↦ ∏ i ∈ J, (-b.val i)
  have hM_decomp : M =
      (∑ I ∈ Low, Matrix.vecMulVec (u₁ I) (v₁ I)) +
      (∑ J ∈ Low, Matrix.vecMulVec (u₂ J) (v₂ J)) := by
    ext a b
    simp only [M, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    have heval_ab : eval (a.val - b.val) f =
        ∑ m ∈ f.support, f.coeff m * ∏ i ∈ m.support, (a.val i + (-b.val i)) := by
      rw [eval_eq]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hle : m i ≤ 1 := hsupp_ml m hm i
      have hne : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have hm1 : m i = 1 := by omega
      simp [hm1, sub_eq_add_neg]
    rw [heval_ab]
    have hsplit : ∀ m ∈ f.support,
        f.coeff m * ∏ i ∈ m.support, (a.val i + (-b.val i)) =
          (∑ I ∈ Low, u₁ I a *
            (if I ⊆ m.support then f.coeff m * ∏ i ∈ m.support \ I, (-b.val i) else 0)) +
          (∑ J ∈ Low,
            (if J ⊆ m.support ∧ ¬ (m.support \ J).card ≤ d / 2
             then f.coeff m * ∏ i ∈ m.support \ J, a.val i
             else 0) * v₂ J b) := by
      intro m hm
      rw [prod_add_split_card_le m.support (hm_card_le m hm) a.val (fun i ↦ -b.val i)]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun I _ ↦ ?_
        split_ifs <;> simp only [u₁, mul_zero, mul_left_comm]
      · refine Finset.sum_congr rfl fun J _ ↦ ?_
        split_ifs <;> simp only [v₂, mul_zero, zero_mul, mul_left_comm, mul_assoc]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      simp only [v₁, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      simp only [u₂, Finset.sum_mul]
  have hM_rank_le : M.rank ≤ 2 * Low.card := by
    rw [hM_decomp]
    refine (Matrix.rank_add_le _ _).trans ?_
    have h1 : (∑ I ∈ Low, Matrix.vecMulVec (u₁ I) (v₁ I)).rank ≤ Low.card := by
      rw [← Matrix.cRank_toNat_eq_rank]
      simpa using Cardinal.toNat_le_toNat (Matrix.cRank_sum_vecMulVec_le Low u₁ v₁)
        Cardinal.natCast_lt_aleph0
    have h2 : (∑ J ∈ Low, Matrix.vecMulVec (u₂ J) (v₂ J)).rank ≤ Low.card := by
      rw [← Matrix.cRank_toNat_eq_rank]
      simpa using Cardinal.toNat_le_toNat (Matrix.cRank_sum_vecMulVec_le Low u₂ v₂)
        Cardinal.natCast_lt_aleph0
    omega
  rw [hM_rank_eq, hLow_card] at hM_rank_le
  omega

/-- Monomial-support variant of `MvPolynomial.eval_zero_at_zero_of_forall_degreeOf_le_one`. -/
theorem eval_zero_at_zero_of_forall_support_le_one {F : Type*} [Field F] {n d : ℕ}
    (f : MvPolynomial (Fin n) F)
    (hml : ∀ m ∈ f.support, ∀ i : Fin n, m i ≤ 1)
    (hdeg : f.totalDegree ≤ d)
    (A : Finset (Fin n → F))
    (hcard : 2 * ∑ i ∈ Finset.range (d / 2 + 1), n.choose i < A.card)
    (heval : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → eval (a - b) f = 0) :
    eval 0 f = 0 :=
  eval_zero_at_zero_of_forall_degreeOf_le_one f
    ((forall_degreeOf_le_one_iff_support_le_one f).mpr hml) hdeg A hcard heval

end MvPolynomial

/-! ### 2. Tao's Slice Rank -/

section SliceRank

/-- Every three-tensor `T : I → I → I → K` over a commutative semiring `K` and finite index type
`I` has slice rank at most `Fintype.card I` (via `r₁ = Fintype.card I` coordinate slices). -/
theorem hasSliceRankLe_card {I K : Type*} [CommSemiring K] [Fintype I]
    (T : I → I → I → K) : HasSliceRankLe T (Fintype.card I) := by
  classical
  rw [hasSliceRankLe_def]
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, 0, 0, by omega,
    (fun a x ↦ if e a = x then 1 else 0),
    (fun a y z ↦ T (e a) y z),
    Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun x y z ↦ ?_⟩
  simp only [Fin.sum_univ_zero, add_zero]
  rw [Finset.sum_eq_single (e.symm x)]
  · simp
  · intro a _ hne
    have hne' : e a ≠ x := fun h ↦ hne (by subst h; simp)
    simp [hne']
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Tao's Slice Rank**: for a three-tensor `T : I → I → I → K` over a commutative semiring `K`
and finite index type `I`, the minimum `r : ℕ` such that `HasSliceRankLe T r`. -/
noncomputable def sliceRank {I K : Type*} [CommSemiring K] [Fintype I]
    (T : I → I → I → K) : ℕ :=
  @Nat.find _ (Classical.decPred _) ⟨Fintype.card I, hasSliceRankLe_card T⟩

/-- Definitional expansion of `sliceRank`. -/
theorem sliceRank_def {I K : Type*} [CommSemiring K] [Fintype I]
    (T : I → I → I → K) :
    sliceRank T =
      @Nat.find _ (Classical.decPred _) ⟨Fintype.card I, hasSliceRankLe_card T⟩ :=
  rfl

/-- Every finite three-tensor admits a slice decomposition of size `sliceRank T`. -/
theorem hasSliceRankLe_sliceRank {I K : Type*} [CommSemiring K] [Fintype I]
    (T : I → I → I → K) : HasSliceRankLe T (sliceRank T) :=
  @Nat.find_spec _ (Classical.decPred _) ⟨Fintype.card I, hasSliceRankLe_card T⟩

@[simp, grind =]
theorem sliceRank_le_iff {I K : Type*} [CommSemiring K] [Fintype I]
    (T : I → I → I → K) (r : ℕ) :
    sliceRank T ≤ r ↔ HasSliceRankLe T r :=
  ⟨fun hle ↦ (hasSliceRankLe_sliceRank T).mono hle,
    fun hr ↦ @Nat.find_min' _ (Classical.decPred _) ⟨Fintype.card I, hasSliceRankLe_card T⟩ r hr⟩

/-- Lower bound characterization of `sliceRank`. -/
theorem le_sliceRank_iff {I K : Type*} [CommSemiring K] [Fintype I]
    (T : I → I → I → K) (r : ℕ) :
    r ≤ sliceRank T ↔ ∀ s < r, ¬ HasSliceRankLe T s := by
  classical
  simpa only [sliceRank_def] using
    @Nat.le_find_iff (HasSliceRankLe T) (Classical.decPred _)
      ⟨Fintype.card I, hasSliceRankLe_card T⟩ r

/-- The slice rank of any three-tensor on `I` is at most `Fintype.card I`. -/
theorem sliceRank_le_card {I K : Type*} [CommSemiring K] [Fintype I]
    (T : I → I → I → K) : sliceRank T ≤ Fintype.card I :=
  (sliceRank_le_iff T _).mpr (hasSliceRankLe_card T)

/-- Over any field `K` and finite index type `I`, any diagonal three-tensor
(`T x x x ≠ 0` and `T x y z ≠ 0 → x = y ∧ y = z`) has `sliceRank T = Fintype.card I`. -/
theorem sliceRank_diag_eq_card {I K : Type*} [Field K] [Fintype I]
    {T : I → I → I → K}
    (hdiag : ∀ x : I, T x x x ≠ 0)
    (hoff : ∀ x y z : I, T x y z ≠ 0 → x = y ∧ y = z) :
    sliceRank T = Fintype.card I :=
  le_antisymm (sliceRank_le_card T)
    (HasSliceRankLe.diag_card_le hdiag hoff (hasSliceRankLe_sliceRank T))

/-- Every three-tensor `T : I → I → I → K` over a commutative semiring `K` and finite index type
`I` has slice rank at most `max 1 (Fintype.card I)`. -/
theorem hasSliceRankLe_max_one_card {I K : Type*} [CommSemiring K] [Fintype I]
    (T : I → I → I → K) : HasSliceRankLe T (max 1 (Fintype.card I)) :=
  (hasSliceRankLe_card T).mono (le_max_right _ _)

/-- **Positive Slice Rank**: the minimum `d ≥ 1` such that `HasSliceRankLe T d`, matching the
Tao–Sawin convention for positive-rank decompositions. -/
noncomputable def sliceRankPos {I K : Type*} [CommSemiring K] [Fintype I]
    (T : I → I → I → K) : ℕ :=
  @Nat.find (fun d ↦ 1 ≤ d ∧ HasSliceRankLe T d) (Classical.decPred _)
    ⟨max 1 (Fintype.card I), le_max_left _ _, hasSliceRankLe_max_one_card T⟩

/-- Definitional expansion of `sliceRankPos`. -/
theorem sliceRankPos_def {I K : Type*} [CommSemiring K] [Fintype I]
    (T : I → I → I → K) :
    sliceRankPos T =
      @Nat.find (fun d ↦ 1 ≤ d ∧ HasSliceRankLe T d) (Classical.decPred _)
        ⟨max 1 (Fintype.card I), le_max_left _ _, hasSliceRankLe_max_one_card T⟩ :=
  rfl

/-- `sliceRankPos T` is always at least `1`. -/
theorem one_le_sliceRankPos {I K : Type*} [CommSemiring K] [Fintype I]
    (T : I → I → I → K) : 1 ≤ sliceRankPos T :=
  (@Nat.find_spec (fun d ↦ 1 ≤ d ∧ HasSliceRankLe T d) (Classical.decPred _)
    ⟨max 1 (Fintype.card I), le_max_left _ _, hasSliceRankLe_max_one_card T⟩).1

/-- Every finite three-tensor admits a slice decomposition of size `sliceRankPos T`. -/
theorem hasSliceRankLe_sliceRankPos {I K : Type*} [CommSemiring K] [Fintype I]
    (T : I → I → I → K) : HasSliceRankLe T (sliceRankPos T) :=
  (@Nat.find_spec (fun d ↦ 1 ≤ d ∧ HasSliceRankLe T d) (Classical.decPred _)
    ⟨max 1 (Fintype.card I), le_max_left _ _, hasSliceRankLe_max_one_card T⟩).2

@[simp, grind =]
theorem sliceRankPos_le_iff {I K : Type*} [CommSemiring K] [Fintype I]
    (T : I → I → I → K) (r : ℕ) :
    sliceRankPos T ≤ r ↔ 1 ≤ r ∧ HasSliceRankLe T r :=
  ⟨fun hle ↦ ⟨(one_le_sliceRankPos T).trans hle, (hasSliceRankLe_sliceRankPos T).mono hle⟩,
    fun hr ↦ @Nat.find_min' (fun d ↦ 1 ≤ d ∧ HasSliceRankLe T d) (Classical.decPred _)
      ⟨max 1 (Fintype.card I), le_max_left _ _, hasSliceRankLe_max_one_card T⟩ r hr⟩

/-- Lower bound characterization of `sliceRankPos`. -/
theorem le_sliceRankPos_iff {I K : Type*} [CommSemiring K] [Fintype I]
    (T : I → I → I → K) (r : ℕ) :
    r ≤ sliceRankPos T ↔ ∀ s < r, 1 ≤ s → ¬ HasSliceRankLe T s := by
  classical
  have h := @Nat.le_find_iff (fun d ↦ 1 ≤ d ∧ HasSliceRankLe T d) (Classical.decPred _)
    ⟨max 1 (Fintype.card I), le_max_left _ _, hasSliceRankLe_max_one_card T⟩ r
  simpa only [sliceRankPos_def, not_and] using h

/-- `sliceRankPos T` equals `max 1 (sliceRank T)`. -/
theorem sliceRankPos_eq_max_one_sliceRank {I K : Type*} [CommSemiring K] [Fintype I]
    (T : I → I → I → K) : sliceRankPos T = max 1 (sliceRank T) :=
  le_antisymm
    ((sliceRankPos_le_iff T _).mpr
      ⟨le_max_left _ _, (hasSliceRankLe_sliceRank T).mono (le_max_right _ _)⟩)
    (max_le (one_le_sliceRankPos T)
      ((sliceRank_le_iff T _).mpr (hasSliceRankLe_sliceRankPos T)))

/-- Over any field `K` and nonempty finite index type `I`, any diagonal three-tensor
(`T x x x ≠ 0` and `T x y z ≠ 0 → x = y ∧ y = z`) has `sliceRankPos T = Fintype.card I`. -/
theorem sliceRankPos_diag_eq_card {I K : Type*} [Field K] [Fintype I] [Nonempty I]
    {T : I → I → I → K}
    (hdiag : ∀ x : I, T x x x ≠ 0)
    (hoff : ∀ x y z : I, T x y z ≠ 0 → x = y ∧ y = z) :
    sliceRankPos T = Fintype.card I := by
  rw [sliceRankPos_eq_max_one_sliceRank, sliceRank_diag_eq_card hdiag hoff,
    max_eq_right Fintype.card_pos]

end SliceRank

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

namespace MvPolynomial

/-- Positive witness for multilinear polynomials: `C 1 - X 0 * X 1` in `ℚ[X₀, X₁]` is nonzero,
has individual degree at most `1` in every variable, and has total degree `2`. -/
theorem exists_nonzero_forall_degreeOf_le_one_fin_two :
    ∃ f : MvPolynomial (Fin 2) ℚ,
      f ≠ 0 ∧ (∀ i : Fin 2, f.degreeOf i ≤ 1) ∧ f.totalDegree = 2 := by
  let f : MvPolynomial (Fin 2) ℚ := C 1 - X 0 * X 1
  refine ⟨f, ?_, ?_, ?_⟩
  · intro h0
    have hev := congrArg (eval (fun _ ↦ (0 : ℚ))) h0
    simp [f] at hev
  · intro i
    have hprod : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) =
        ∏ j ∈ ({0, 1} : Finset (Fin 2)), (X j : MvPolynomial (Fin 2) ℚ) := by
      rw [Finset.prod_pair (by decide)]
    have h1 : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ).degreeOf i ≤ 1 := by
      rw [hprod]
      exact degreeOf_prod_X_finset_le_one {0, 1} i
    exact (degreeOf_sub_le i (C 1) (X 0 * X 1)).trans (by simp [h1])
  · have hm : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      simp [X, monomial_mul_monomial]
    have hle : f.totalDegree ≤ 2 := by
      have hsub : f = C 1 + (-1 : ℚ) • (X 0 * X 1) := by
        simp [f, sub_eq_add_neg]
      rw [hsub]
      refine (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_smul_le _ _).trans ?_))
      rw [hm, totalDegree_monomial _ one_ne_zero]
      simp [Finsupp.sum_add_index']
    have hge : 2 ≤ f.totalDegree := by
      let m : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
      have hm_supp : m ∈ f.support := by
        rw [mem_support_iff, show f = C 1 - X 0 * X 1 from rfl, AddMonoidAlgebra.coeff_sub,
          sub_apply, C_apply, coeff_monomial, hm,
          show Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 = m from rfl, coeff_monomial]
        have hm0 : m ≠ 0 := fun h ↦ by
          have := congrFun (congrArg DFunLike.coe h) 0
          simp [m] at this
        simp [hm0]
      have hsum : (m.sum fun _ e ↦ e) = 2 := by
        simp [m, Finsupp.sum_add_index']
      have htd := le_totalDegree hm_supp
      rwa [hsum] at htd
    exact le_antisymm hle hge

/-- Negative witness for multilinearity: `X 0 ^ 2` in `ℚ[X₀, X₁]` fails `∀ i, f.degreeOf i ≤ 1`. -/
theorem exists_not_forall_degreeOf_le_one_fin_two :
    ∃ f : MvPolynomial (Fin 2) ℚ, ¬ ∀ i : Fin 2, f.degreeOf i ≤ 1 := by
  refine ⟨X 0 ^ 2, fun h ↦ ?_⟩
  have h0 := h 0
  rw [degreeOf_X_self_pow] at h0
  omega

/-- Joint non-vacuity witness for `MvPolynomial.eval_zero_at_zero_of_forall_degreeOf_le_one`:
on `A = {v : Fin 3 → ZMod 3 | v 0 = 0}` (`A.card = 9 > 8`), the nonzero degree-`2` multilinear
polynomial `f = X 0 + X 0 * X 1` vanishes on all `a - b` for `a, b ∈ A` and at `0`. -/
theorem eval_zero_at_zero_of_forall_degreeOf_le_one_witness :
    ∃ (f : MvPolynomial (Fin 3) (ZMod 3)) (A : Finset (Fin 3 → ZMod 3)),
      f ≠ 0 ∧ (∀ i : Fin 3, f.degreeOf i ≤ 1) ∧ f.totalDegree ≤ 2 ∧
      2 * ∑ i ∈ Finset.range (2 / 2 + 1), (3 : ℕ).choose i < A.card ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → eval (a - b) f = 0) ∧
      eval 0 f = 0 := by
  let f : MvPolynomial (Fin 3) (ZMod 3) := X 0 + X 0 * X 1
  let A : Finset (Fin 3 → ZMod 3) := Finset.univ.filter fun v ↦ v 0 = 0
  have hA_card : A.card = 9 := by
    let e : {v : Fin 3 → ZMod 3 // v ∈ A} ≃ (Fin 2 → ZMod 3) :=
      { toFun := fun v ↦ Fin.tail v.val
        invFun := fun w ↦ ⟨Fin.cons 0 w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        left_inv := fun v ↦ Subtype.ext (by
          ext i
          fin_cases i
          · simpa using (Finset.mem_filter.mp v.property).2.symm
          · rfl
          · rfl)
        right_inv := fun w ↦ by ext i; fin_cases i <;> rfl }
    simpa [Fintype.card_coe, Fintype.card_pi, ZMod.card] using Fintype.card_congr e
  refine ⟨f, A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hev := congrArg (eval ![1, 0, 0]) h0
    simp [f] at hev
  · intro i
    have hprod : (X 0 * X 1 : MvPolynomial (Fin 3) (ZMod 3)) =
        ∏ j ∈ ({0, 1} : Finset (Fin 3)), (X j : MvPolynomial (Fin 3) (ZMod 3)) := by
      rw [Finset.prod_pair (by decide)]
    have h1 : (X 0 * X 1 : MvPolynomial (Fin 3) (ZMod 3)).degreeOf i ≤ 1 := by
      rw [hprod]
      exact degreeOf_prod_X_finset_le_one {0, 1} i
    have h0 : (X 0 : MvPolynomial (Fin 3) (ZMod 3)).degreeOf i ≤ 1 := by
      rw [← Finset.prod_singleton (X : Fin 3 → MvPolynomial (Fin 3) (ZMod 3)) 0]
      exact degreeOf_prod_X_finset_le_one {0} i
    exact (degreeOf_add_le i (X 0) (X 0 * X 1)).trans (max_le h0 h1)
  · exact (totalDegree_add _ _).trans (max_le (by simp)
      ((totalDegree_mul _ _).trans (by simp)))
  · rw [hA_card]
    decide
  · intro a ha b hb _
    have ha0 : a 0 = 0 := (Finset.mem_filter.mp ha).2
    have hb0 : b 0 = 0 := (Finset.mem_filter.mp hb).2
    simp [f, ha0, hb0]
  · simp [f]

/-- Equality sharpness witness for `MvPolynomial.eval_zero_at_zero_of_forall_degreeOf_le_one`:
for `n = 1`, `d = 1`, `F = ZMod 2`, `A = Finset.univ` (`A.card = 2 = 2 * ∑_{i ≤ 0} 1.choose i`),
and `f = C 1 - X 0`, we have `eval (a - b) f = 0` for all distinct `a, b ∈ A` while
`eval 0 f ≠ 0`. -/
theorem eval_zero_at_zero_sharp_finOne :
    ∃ (f : MvPolynomial (Fin 1) (ZMod 2)) (A : Finset (Fin 1 → ZMod 2)),
      (∀ i : Fin 1, f.degreeOf i ≤ 1) ∧ f.totalDegree ≤ 1 ∧
      A.card = 2 * ∑ i ∈ Finset.range (1 / 2 + 1), (1 : ℕ).choose i ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → eval (a - b) f = 0) ∧
      eval 0 f ≠ 0 := by
  let f : MvPolynomial (Fin 1) (ZMod 2) := C 1 - X 0
  let A : Finset (Fin 1 → ZMod 2) := Finset.univ
  refine ⟨f, A, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact (degreeOf_sub_le 0 (C 1) (X 0)).trans (by simp)
  · have hsub : f = C 1 + (-1 : ZMod 2) • X 0 := by
      change C 1 - X 0 = C 1 + (-1 : ZMod 2) • X 0
      rw [sub_eq_add_neg, neg_one_smul]
    rw [hsub]
    exact (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_smul_le _ _).trans (by simp)))
  · have hA : A.card = 2 := by
      simp [A, Fintype.card_pi, ZMod.card]
    rw [hA]
    simp
  · intro a _ b _ hab
    have hne0 : a 0 ≠ b 0 := fun h ↦ hab (funext fun i ↦ (Subsingleton.elim i 0) ▸ h)
    have hsub1 : ∀ x y : ZMod 2, x ≠ y → x - y = 1 := by decide
    have hdiff : (a - b) 0 = 1 := hsub1 (a 0) (b 0) hne0
    simp [f, map_sub, eval_X, hdiff]
  · simp [f, map_sub]

end MvPolynomial

/-- Positive sharpness witness for `sliceRank`: the diagonal tensor on `Fin 2` over `ZMod 3` has
`sliceRank = 2`. -/
theorem sliceRank_diag_finTwo_eq_two :
    sliceRank (fun x y z : Fin 2 ↦ if x = y ∧ y = z then (1 : ZMod 3) else 0) = 2 := by
  have hfact : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa [Fintype.card_fin] using sliceRank_diag_eq_card
    (I := Fin 2) (K := ZMod 3)
    (fun x ↦ by simp)
    (fun x y z hne ↦ by split_ifs at hne with h <;> [exact h; exact absurd rfl hne])

/-- Positive sharpness witness for `sliceRankPos`: the diagonal tensor on `Fin 2` over `ZMod 3`
has `sliceRankPos = 2`. -/
theorem sliceRankPos_diag_finTwo_eq_two :
    sliceRankPos (fun x y z : Fin 2 ↦ if x = y ∧ y = z then (1 : ZMod 3) else 0) = 2 := by
  have hfact : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa [Fintype.card_fin] using sliceRankPos_diag_eq_card
    (I := Fin 2) (K := ZMod 3)
    (fun x ↦ by simp)
    (fun x y z hne ↦ by split_ifs at hne with h <;> [exact h; exact absurd rfl hne])

private lemma hasSliceRankLe_zero_iff {I K : Type*} [CommSemiring K] (T : I → I → I → K) :
    HasSliceRankLe T 0 ↔ T = 0 := by
  rw [hasSliceRankLe_def]
  constructor
  · rintro ⟨r₁, r₂, r₃, hle, f₁, g₁, f₂, g₂, f₃, g₃, hT⟩
    have hr1 : r₁ = 0 := by omega
    have hr2 : r₂ = 0 := by omega
    have hr3 : r₃ = 0 := by omega
    subst hr1 hr2 hr3
    funext x y z
    simpa using hT x y z
  · intro h0
    subst h0
    refine ⟨0, 0, 0, le_rfl, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      fun _ _ _ ↦ by simp⟩

/-- Positive witness for a rank-1 tensor: the all-ones tensor on `Fin 2` over `ℚ` has
`sliceRank = 1`. -/
theorem sliceRank_const_finTwo_eq_one :
    sliceRank (fun _ _ _ : Fin 2 ↦ (1 : ℚ)) = 1 := by
  refine le_antisymm ((sliceRank_le_iff _ 1).mpr ?_) ?_
  · rw [hasSliceRankLe_def]
    refine ⟨1, 0, 0, le_rfl, (fun _ _ ↦ 1), (fun _ _ _ ↦ 1),
      Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ _ _ ↦ by simp⟩
  · rw [le_sliceRank_iff]
    intro s hs hle0
    have hs0 : s = 0 := by omega
    subst hs0
    have h0 := (hasSliceRankLe_zero_iff (fun _ _ _ : Fin 2 ↦ (1 : ℚ))).mp hle0
    have h1 := congrFun (congrFun (congrFun h0 0) 0) 0
    norm_num at h1

/-- Positive witness for `sliceRankPos` on a rank-1 tensor: the all-ones tensor on `Fin 2` over
`ℚ` has `sliceRankPos = 1`. -/
theorem sliceRankPos_const_finTwo_eq_one :
    sliceRankPos (fun _ _ _ : Fin 2 ↦ (1 : ℚ)) = 1 := by
  rw [sliceRankPos_eq_max_one_sliceRank, sliceRank_const_finTwo_eq_one]
  simp

/-- Zero-tensor contrast witness: on `Fin 2` over `ℚ`, the zero tensor has `sliceRank 0 = 0`
whereas `sliceRankPos 0 = 1`. -/
theorem sliceRank_zero_finTwo :
    sliceRank (0 : Fin 2 → Fin 2 → Fin 2 → ℚ) = 0 :=
  Nat.eq_zero_of_le_zero ((sliceRank_le_iff _ 0).mpr ((hasSliceRankLe_zero_iff _).mpr rfl))

/-- Zero-tensor witness for `sliceRankPos`: `sliceRankPos 0 = 1` on `Fin 2` over `ℚ`. -/
theorem sliceRankPos_zero_finTwo :
    sliceRankPos (0 : Fin 2 → Fin 2 → Fin 2 → ℚ) = 1 := by
  rw [sliceRankPos_eq_max_one_sliceRank, sliceRank_zero_finTwo]
  simp

end Witnesses
