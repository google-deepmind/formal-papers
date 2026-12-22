module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import PaperLib.LinearAlgebra.Matrix.NilClean.Ring

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import PaperLib.LinearAlgebra.Matrix.NilClean.FieldMatrix

/-!
# Nil-Clean Matrix Rings over Boolean, Local, and Commutative Nil-Clean Rings

Cayley–Hamilton nilpotency of matrices with nilpotent entries over commutative rings, nil-clean
matrix rings over Boolean rings, characterization of commutative local nil-clean rings, and the
Breaz–Călugăreanu–Danchev–Micu theorem that $M_\iota(R)$ is nil-clean for every commutative
nil-clean ring $R$.

## Main definitions

* `PaperLib.Matrix.instIsNilCleanRingOfBooleanRing`: `IsNilCleanRing` instance on `Matrix ι ι R`
  for any Boolean ring `R` and finite type `ι`.
* `PaperLib.Ring.booleanRingQuotientNilradical`: `BooleanRing` instance on `R ⧸ nilradical R` for
  any commutative nil-clean ring `R`.
* `PaperLib.Matrix.instIsNilCleanRingOfCommRing`: `IsNilCleanRing` instance on `Matrix ι ι R` for
  any commutative nil-clean ring `R` and finite type `ι`.
* `PaperLib.Matrix.instIsNilCleanRingZModTwoPow`: `IsNilCleanRing` instance on
  `Matrix (Fin n) (Fin n) (ZMod (2 ^ k))`.

## Main results

* `PaperLib.Matrix.isNilpotent_of_entries_isNilpotent`: over a commutative ring, a finite square
  matrix with nilpotent entries is nilpotent.
* `PaperLib.Ring.maximalIdeal_eq_nilradical_of_isNilCleanRing`,
  `PaperLib.Ring.nonempty_residueField_equiv_zmod_two_of_isNilCleanRing`,
  `PaperLib.Ring.isNilCleanRing_iff_maximalIdeal_eq_nilradical_and_residueField_equiv_zmod_two`:
  characterization of commutative local nil-clean rings via `IsLocalRing.maximalIdeal R =
  nilradical R` and `IsLocalRing.ResidueField R ≃+* ZMod 2`.
* `PaperLib.Matrix.isNilCleanRing_of_maximalIdeal_eq_nilradical`,
  `PaperLib.Matrix.isNilCleanRing_of_isLocalRing`: local matrix ring corollaries.

## References

* S. Breaz, G. Călugăreanu, P. Danchev, and T. Micu, *Nil-clean matrix rings*, Linear Algebra
  Appl. **439** (2013), 3115–3119, DOI: `10.1016/j.laa.2013.06.031`.
* A. J. Diesl, *Nil clean rings*, J. Algebra (2013), DOI: `10.1016/j.jalgebra.2013.02.020`.
* T. Koşan, Z. Wang, and Y. Zhou, *Nil-clean and strongly nil-clean rings*, J. Pure Appl. Algebra
  (2016), DOI: `10.1016/j.jpaa.2015.07.009`.
* W. K. Nicholson, *Lifting Idempotents and Exchange Rings*, Trans. Amer. Math. Soc. (1977),
  DOI: `10.1090/s0002-9947-1977-0439876-2`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer,
  1999, DOI: `10.1007/978-1-4612-0525-8`.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics
  **131**, Springer, 2001, DOI: `10.1007/978-1-4419-8616-0`.
* O. Bezushchak, *Derivations of rings of infinite matrices*, arXiv:2310.11509 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace PaperLib

namespace Matrix

open _root_.Matrix

section NilpotentEntries

private lemma isNilpotent_finset_sum_of_commute {R α : Type*} [_root_.Ring R] (s : Finset α)
    (f : α → R) (hnil : ∀ a ∈ s, IsNilpotent (f a))
    (hcomm : ∀ a ∈ s, ∀ b ∈ s, Commute (f a) (f b)) :
    IsNilpotent (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsNilpotent.zero]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    have hx_nil : IsNilpotent (f x) := hnil x (Finset.mem_insert_self x s)
    have hs_nil : IsNilpotent (∑ a ∈ s, f a) :=
      ih (fun a ha ↦ hnil a (Finset.mem_insert_of_mem ha))
        (fun a ha b hb ↦ hcomm a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
    have hcomm_sum : Commute (f x) (∑ a ∈ s, f a) :=
      Commute.sum_right s _ _ fun a ha ↦
        hcomm x (Finset.mem_insert_self x s) a (Finset.mem_insert_of_mem ha)
    exact hcomm_sum.isNilpotent_add hx_nil hs_nil

/-- Over any commutative ring `R`, a finite square matrix `A : Matrix ι ι R` whose entries are all
nilpotent is itself nilpotent. -/
theorem isNilpotent_of_entries_isNilpotent {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι R} (hA : ∀ i j : ι, IsNilpotent (A i j)) :
    IsNilpotent A := by
  by_cases hι : IsEmpty ι
  · exact ⟨1, Matrix.ext fun i _ ↦ (hι.false i).elim⟩
  let I : Ideal R := nilradical R
  let π : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hmap_zero : A.map π = 0 := by
    ext i j
    rw [Matrix.map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_nilradical.mpr (hA i j)
  have hcp_map : (A.charpoly).map π = X ^ Fintype.card ι := by
    rw [← Matrix.charpoly_map, hmap_zero, Matrix.charpoly_zero]
  let q : R[X] := X ^ Fintype.card ι - A.charpoly
  have hq_coeff : ∀ k : ℕ, IsNilpotent (q.coeff k) := by
    intro k
    rw [← mem_nilradical, ← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map]
    have hq_map : q.map π = 0 := by
      simp [q, Polynomial.map_sub, hcp_map]
    rw [hq_map, Polynomial.coeff_zero]
  have hAN_eq : A ^ Fintype.card ι =
      ∑ k ∈ q.support, algebraMap R (Matrix ι ι R) (q.coeff k) * A ^ k := by
    have hch := Matrix.aeval_self_charpoly A
    have hq_eval : Polynomial.aeval A q = A ^ Fintype.card ι := by
      simp [q, map_sub, map_pow, aeval_X, hch]
    rw [← hq_eval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
    rfl
  have hAN_nil : IsNilpotent (A ^ Fintype.card ι) := by
    rw [hAN_eq]
    refine isNilpotent_finset_sum_of_commute q.support _ (fun k _ ↦ ?_) (fun k₁ _ k₂ _ ↦ ?_)
    · have hcomm_k : Commute (algebraMap R (Matrix ι ι R) (q.coeff k)) (A ^ k) :=
        Algebra.commutes (q.coeff k) (A ^ k)
      exact hcomm_k.isNilpotent_mul_right ((hq_coeff k).map (algebraMap R (Matrix ι ι R)))
    · change (algebraMap R _ (q.coeff k₁) * A ^ k₁) * (algebraMap R _ (q.coeff k₂) * A ^ k₂) =
        (algebraMap R _ (q.coeff k₂) * A ^ k₂) * (algebraMap R _ (q.coeff k₁) * A ^ k₁)
      have hc1 := Algebra.commutes (q.coeff k₁) (A ^ k₂)
      have hc2 := Algebra.commutes (q.coeff k₂) (A ^ k₁)
      have hc12 := Algebra.commutes (q.coeff k₁) (algebraMap R (Matrix ι ι R) (q.coeff k₂))
      have hAA : A ^ k₁ * A ^ k₂ = A ^ k₂ * A ^ k₁ := (Commute.refl A).pow_pow k₁ k₂
      calc (algebraMap R _ (q.coeff k₁) * A ^ k₁) * (algebraMap R _ (q.coeff k₂) * A ^ k₂)
          = algebraMap R _ (q.coeff k₁) * (A ^ k₁ * algebraMap R _ (q.coeff k₂)) * A ^ k₂ := by
              simp only [mul_assoc]
        _ = (algebraMap R _ (q.coeff k₁) * algebraMap R _ (q.coeff k₂)) * (A ^ k₁ * A ^ k₂) := by
              rw [← hc2]; simp only [mul_assoc]
        _ = (algebraMap R _ (q.coeff k₂) * algebraMap R _ (q.coeff k₁)) * (A ^ k₂ * A ^ k₁) := by
              rw [hc12, hAA]
        _ = algebraMap R _ (q.coeff k₂) * (algebraMap R _ (q.coeff k₁) * A ^ k₂) * A ^ k₁ := by
              simp only [mul_assoc]
        _ = (algebraMap R _ (q.coeff k₂) * A ^ k₂) * (algebraMap R _ (q.coeff k₁) * A ^ k₁) := by
              rw [hc1]; simp only [mul_assoc]
  obtain ⟨r, hr⟩ := hAN_nil
  exact ⟨Fintype.card ι * r, by rw [pow_mul, hr]⟩

end NilpotentEntries

section BooleanMatrixRings

@[instance_reducible]
private def booleanRingQuotient {B : Type*} [BooleanRing B] (I : Ideal B) :
    BooleanRing (B ⧸ I) :=
    { (inferInstance : _root_.Ring (B ⧸ I)) with
    isIdempotentElem := fun x ↦ by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [IsIdempotentElem, ← map_mul, BooleanRing.mul_self] }

private noncomputable def booleanCornerProdEquiv {B : Type*} [BooleanRing B] (e : B) :
    B ≃+* (B ⧸ Ideal.span ({e} : Set B)) × (B ⧸ Ideal.span ({1 + e} : Set B)) := by
  let I₁ : Ideal B := Ideal.span ({e} : Set B)
  let I₂ : Ideal B := Ideal.span ({1 + e} : Set B)
  have he_mul : e * (1 + e) = 0 := by
    rw [mul_add, mul_one, BooleanRing.mul_self, BooleanRing.add_self]
  let lift₁ : B ⧸ I₁ →+ B :=
    QuotientAddGroup.lift I₁.toAddSubgroup (AddMonoidHom.mulRight (1 + e)) fun x hx ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      change (r * e) * (1 + e) = 0
      rw [mul_assoc, he_mul, mul_zero]
  let lift₂ : B ⧸ I₂ →+ B :=
    QuotientAddGroup.lift I₂.toAddSubgroup (AddMonoidHom.mulRight e) fun x hx ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      change (r * (1 + e)) * e = 0
      rw [mul_assoc, mul_comm (1 + e) e, he_mul, mul_zero]
  refine
    { toFun := fun b ↦ (Ideal.Quotient.mk I₁ b, Ideal.Quotient.mk I₂ b)
      invFun := fun p ↦ lift₁ p.1 + lift₂ p.2
      left_inv := fun b ↦ by
        change b * (1 + e) + b * e = b
        rw [← mul_add, add_assoc, BooleanRing.add_self, add_zero, mul_one]
      right_inv := fun ⟨q₁, q₂⟩ ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q₁
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q₂
        refine Prod.ext ?_ ?_
        · change Ideal.Quotient.mk I₁ (x * (1 + e) + y * e) = Ideal.Quotient.mk I₁ x
          apply Ideal.Quotient.eq.mpr
          rw [Ideal.mem_span_singleton']
          refine ⟨x + y, ?_⟩
          calc (x + y) * e = (x + x) + (x * e + y * e) := by
                rw [BooleanRing.add_self, zero_add]; ring
            _ = x * (1 + e) + y * e + x := by ring
            _ = x * (1 + e) + y * e - x := by rw [BooleanRing.sub_eq_add]
        · change Ideal.Quotient.mk I₂ (x * (1 + e) + y * e) = Ideal.Quotient.mk I₂ y
          apply Ideal.Quotient.eq.mpr
          rw [Ideal.mem_span_singleton']
          refine ⟨x + y, ?_⟩
          calc (x + y) * (1 + e) = x * (1 + e) + y * e + y := by ring
            _ = x * (1 + e) + y * e - y := by rw [BooleanRing.sub_eq_add]
      map_mul' := fun a b ↦ Prod.ext (map_mul _ a b) (map_mul _ a b)
      map_add' := fun a b ↦ Prod.ext (map_add _ a b) (map_add _ a b) }

private def matrixProdRingEquiv (ι A B : Type*) [Fintype ι] [Semiring A]
    [Semiring B] : Matrix ι ι (A × B) ≃+* Matrix ι ι A × Matrix ι ι B where
  toFun M := (M.map Prod.fst, M.map Prod.snd)
  invFun P := Matrix.of fun i j ↦ (P.1 i j, P.2 i j)
  left_inv M := by ext i j <;> rfl
  right_inv P := Prod.ext (by ext i j; rfl) (by ext i j; rfl)
  map_mul' M N := Prod.ext
    (by ext i j; simp [Matrix.mul_apply, Prod.fst_sum])
    (by ext i j; simp [Matrix.mul_apply, Prod.snd_sum])
  map_add' M N := Prod.ext (by ext i j; rfl) (by ext i j; rfl)

private lemma isNilCleanRing_matrix_of_finite_booleanRing {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (n : ℕ) {B : Type*} [BooleanRing B] [Fintype B],
      Fintype.card B = n → PaperLib.Ring.IsNilCleanRing (Matrix ι ι B) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B instB instFin hcard
    by_cases hsub : Subsingleton B
    · infer_instance
    have hnt : Nontrivial B := not_subsingleton_iff_nontrivial.mp hsub
    by_cases hall : ∀ b : B, b = 0 ∨ b = 1
    · classical
      let iso : B ≃+* ZMod 2 :=
        { toFun := fun b ↦ if b = 0 then 0 else 1
          invFun := fun x ↦ if x = 0 then 0 else 1
          left_inv := fun b ↦ by
            dsimp only
            rcases hall b with rfl | rfl
            · rw [ite_eq_left rfl, ite_eq_left rfl]
            · rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero]
          right_inv := fun x ↦ by
            dsimp only
            have hx : x = 0 ∨ x = 1 := by
              fin_cases x
              · exact Or.inl rfl
              · exact Or.inr rfl
            rcases hx with rfl | rfl
            · rw [ite_eq_left rfl, ite_eq_left rfl]
            · rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero]
          map_mul' := fun a b ↦ by
            rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
            · rw [zero_mul, ite_eq_left rfl, zero_mul]
            · rw [zero_mul, ite_eq_left rfl, zero_mul]
            · rw [mul_zero, ite_eq_left rfl, mul_zero]
            · rw [mul_one, ite_eq_right one_ne_zero, mul_one]
          map_add' := fun a b ↦ by
            rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
            · rw [add_zero, ite_eq_left rfl, add_zero]
            · rw [zero_add, ite_eq_left rfl, ite_eq_right one_ne_zero, zero_add]
            · rw [add_zero, ite_eq_left rfl, ite_eq_right one_ne_zero, add_zero]
            · rw [BooleanRing.add_self, ite_eq_left rfl, ite_eq_right one_ne_zero]; rfl }
      let eqv : Matrix ι ι (ZMod 2) ≃+* Matrix ι ι B := iso.symm.mapMatrix
      exact PaperLib.Ring.IsNilCleanRing.of_surjective eqv.toRingHom eqv.surjective
    · push Not at hall
      obtain ⟨e, he0, he1⟩ := hall
      classical
      let I₁ : Ideal B := Ideal.span ({e} : Set B)
      let I₂ : Ideal B := Ideal.span ({1 + e} : Set B)
      let instB₁ : BooleanRing (B ⧸ I₁) := booleanRingQuotient I₁
      let instB₂ : BooleanRing (B ⧸ I₂) := booleanRingQuotient I₂
      let eqv := booleanCornerProdEquiv e
      let _ : Fintype (B ⧸ I₁) := Fintype.ofFinite (B ⧸ I₁)
      let _ : Fintype (B ⧸ I₂) := Fintype.ofFinite (B ⧸ I₂)
      have hnt₁ : Nontrivial (B ⧸ I₁) := by
        refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ he1 ?_
        have h1 : (1 : B) ∈ I₁ := htop ▸ Submodule.mem_top
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h1
        calc e = 1 * e := (one_mul e).symm
          _ = (r * e) * e := by rw [hr]
          _ = r * (e * e) := mul_assoc r e e
          _ = 1 := by rw [BooleanRing.mul_self, hr]
      have hnt₂ : Nontrivial (B ⧸ I₂) := by
        refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ he0 ?_
        have h1 : (1 : B) ∈ I₂ := htop ▸ Submodule.mem_top
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h1
        have hmul : (r * (1 + e)) * e = 1 * e := congrArg (· * e) hr
        have hz : (1 + e) * e = 0 := by
          rw [add_mul, one_mul, BooleanRing.mul_self, BooleanRing.add_self]
        rw [mul_assoc, hz, mul_zero, one_mul] at hmul
        exact hmul.symm
      have hc₁_gt : 1 < Fintype.card (B ⧸ I₁) := Fintype.one_lt_card
      have hc₂_gt : 1 < Fintype.card (B ⧸ I₂) := Fintype.one_lt_card
      have hprod_card : n = Fintype.card (B ⧸ I₁) * Fintype.card (B ⧸ I₂) := by
        rw [← hcard, Fintype.card_congr eqv.toEquiv, Fintype.card_prod]
      have hc₁_lt : Fintype.card (B ⧸ I₁) < n := by
        rw [hprod_card]
        exact lt_mul_of_one_lt_right (Nat.zero_lt_of_lt hc₁_gt) hc₂_gt
      have hc₂_lt : Fintype.card (B ⧸ I₂) < n := by
        rw [hprod_card]
        exact lt_mul_of_one_lt_left (Nat.zero_lt_of_lt hc₂_gt) hc₁_gt
      have hnc₁ : PaperLib.Ring.IsNilCleanRing (Matrix ι ι (B ⧸ I₁)) :=
        @ih (Fintype.card (B ⧸ I₁)) hc₁_lt (B ⧸ I₁) instB₁ _ rfl
      have hnc₂ : PaperLib.Ring.IsNilCleanRing (Matrix ι ι (B ⧸ I₂)) :=
        @ih (Fintype.card (B ⧸ I₂)) hc₂_lt (B ⧸ I₂) instB₂ _ rfl
      have hnc_prod : PaperLib.Ring.IsNilCleanRing (Matrix ι ι (B ⧸ I₁) × Matrix ι ι (B ⧸ I₂)) :=
        @PaperLib.Ring.instIsNilCleanRingProd _ _ _ _ hnc₁ hnc₂
      let matEqv : Matrix ι ι B ≃+* Matrix ι ι (B ⧸ I₁) × Matrix ι ι (B ⧸ I₂) :=
        eqv.mapMatrix.trans (matrixProdRingEquiv ι (B ⧸ I₁) (B ⧸ I₂))
      exact @PaperLib.Ring.IsNilCleanRing.of_surjective _ _ _ _ hnc_prod
        matEqv.symm.toRingHom matEqv.symm.surjective

private lemma finite_subring_closure_booleanRing {R : Type*} [BooleanRing R] (s : Finset R) :
    Finite (Subring.closure (s : Set R)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hle : Subring.closure ((∅ : Finset R) : Set R) ≤ ⊥ := by simp
    have hbot : ∀ x : R, x ∈ (⊥ : Subring R) → x ∈ ({0, 1} : Set R) := by
      intro x hx
      obtain ⟨z, rfl⟩ := Subring.mem_bot.mp hx
      rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hz : ((k + k : ℤ) : R) = 0 := by push_cast; exact BooleanRing.add_self _
        rw [hz]; exact Set.mem_insert 0 {1}
      · have hz : ((2 * k + 1 : ℤ) : R) = 1 := by
          calc ((2 * k + 1 : ℤ) : R) = ((k : R) + (k : R)) + 1 := by push_cast; ring
            _ = 1 := by rw [BooleanRing.add_self, zero_add]
        rw [hz]; exact Set.mem_insert_of_mem 0 rfl
    exact Finite.Set.subset ({0, 1} : Set R) fun x hx ↦ hbot x (hle hx)
  | @insert a s _ ih =>
    let S := Subring.closure (s : Set R)
    let _ : Finite S := ih
    let φ : S × S → R := fun p ↦ p.1.val + p.2.val * a
    let T : Subring R :=
      { carrier := Set.range φ
        mul_mem' := by
          rintro _ _ ⟨⟨x₁, y₁⟩, rfl⟩ ⟨⟨x₂, y₂⟩, rfl⟩
          refine ⟨⟨x₁ * x₂, x₁ * y₂ + y₁ * x₂ + y₁ * y₂⟩, ?_⟩
          dsimp only [φ]
          calc x₁.val * x₂.val + (x₁.val * y₂.val + y₁.val * x₂.val + y₁.val * y₂.val) * a
              = x₁.val * x₂.val + (x₁.val * y₂.val + y₁.val * x₂.val) * a +
                  y₁.val * y₂.val * (a * a) := by
                  rw [BooleanRing.mul_self a]; ring
            _ = (x₁.val + y₁.val * a) * (x₂.val + y₂.val * a) := by ring
        one_mem' := ⟨⟨1, 0⟩, by simp [φ]⟩
        add_mem' := by
          rintro _ _ ⟨⟨x₁, y₁⟩, rfl⟩ ⟨⟨x₂, y₂⟩, rfl⟩
          exact ⟨⟨x₁ + x₂, y₁ + y₂⟩, by dsimp only [φ]; push_cast; ring⟩
        zero_mem' := ⟨⟨0, 0⟩, by simp [φ]⟩
        neg_mem' := by
          rintro _ ⟨⟨x, y⟩, rfl⟩
          exact ⟨⟨-x, -y⟩, by dsimp only [φ]; push_cast; ring⟩ }
    have hle : Subring.closure ((insert a s : Finset R) : Set R) ≤ T := by
      rw [Finset.coe_insert, Subring.closure_le]
      rintro x (rfl | hx)
      · exact ⟨⟨0, 1⟩, by simp [φ]⟩
      · exact ⟨⟨⟨x, Subring.subset_closure hx⟩, 0⟩, by simp [φ]⟩
    have hT_fin : Finite T := Set.finite_range φ
    exact Finite.of_injective (Subring.inclusion hle) (Subring.inclusion_injective hle)

/-- For any Boolean ring `R` and finite index type `ι`, `Matrix ι ι R` is nil-clean. -/
instance instIsNilCleanRingOfBooleanRing {R ι : Type*} [BooleanRing R] [Fintype ι]
    [DecidableEq ι] : PaperLib.Ring.IsNilCleanRing (Matrix ι ι R) where
  isNilCleanElement A := by
    classical
    let s : Finset R := Finset.univ.image fun p : ι × ι ↦ A p.1 p.2
    let S : Subring R := Subring.closure (s : Set R)
    let _ : Finite S := finite_subring_closure_booleanRing s
    let _ : Fintype S := Fintype.ofFinite S
    let instBS : BooleanRing S :=
      { (inferInstance : _root_.Ring S) with
        isIdempotentElem := fun x ↦ Subtype.ext (BooleanRing.mul_self x.val) }
    have hncS : PaperLib.Ring.IsNilCleanRing (Matrix ι ι S) :=
      @isNilCleanRing_matrix_of_finite_booleanRing ι _ _ (Fintype.card S) S instBS _ rfl
    let A₀ : Matrix ι ι S := Matrix.of fun i j ↦
      ⟨A i j, Subring.subset_closure (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, j),
        Finset.mem_univ _, rfl⟩))⟩
    have hA₀ : PaperLib.Ring.IsNilCleanElement A₀ :=
      @PaperLib.Ring.IsNilCleanRing.isNilCleanElement _ _ hncS A₀
    have hmap : S.subtype.mapMatrix A₀ = A := by ext i j; rfl
    rw [← hmap]
    exact hA₀.map S.subtype.mapMatrix

end BooleanMatrixRings

end Matrix

namespace Ring

/-- For any commutative nil-clean ring `R`, the quotient `R ⧸ nilradical R` is a Boolean ring. -/
@[expose, instance_reducible]
def booleanRingQuotientNilradical (R : Type*) [CommRing R] [IsNilCleanRing R] :
    BooleanRing (R ⧸ nilradical R) :=
  { (inferInstance : _root_.Ring (R ⧸ nilradical R)) with
    isIdempotentElem := fun x ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨e, n, he, hn, rfl⟩ := IsNilCleanRing.isNilCleanElement r
      have hn0 : Ideal.Quotient.mk (nilradical R) n = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr hn)
      rw [map_add, hn0, add_zero, IsIdempotentElem, ← map_mul, he.eq] }

/-- In any commutative local nil-clean ring `R`, `IsLocalRing.maximalIdeal R = nilradical R`. -/
theorem maximalIdeal_eq_nilradical_of_isNilCleanRing (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNilCleanRing R] :
    IsLocalRing.maximalIdeal R = nilradical R := by
  apply le_antisymm
  · intro x hx
    rw [mem_nilradical]
    obtain ⟨e, n, he, hn, rfl⟩ := IsNilCleanRing.isNilCleanElement x
    have he01 : e = 0 ∨ e = 1 := by
      have hmul0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with hu | hu
      · obtain ⟨u, rfl⟩ := hu
        have hu1 : (u : R) = 1 := by
          calc (u : R) = (u : R) * ((u : R) * ↑u⁻¹) := by rw [Units.mul_inv, mul_one]
            _ = ((u : R) * (u : R)) * ↑u⁻¹ := (mul_assoc _ _ _).symm
            _ = (u : R) * ↑u⁻¹ := by rw [he.eq]
            _ = 1 := Units.mul_inv u
        exact Or.inr hu1
      · obtain ⟨u, hu_eq⟩ := hu
        rw [← hu_eq] at hmul0
        have hu0 : e = 0 := by
          calc e = e * ((u : R) * ↑u⁻¹) := by rw [Units.mul_inv, mul_one]
            _ = (e * (u : R)) * ↑u⁻¹ := (mul_assoc _ _ _).symm
            _ = 0 := by rw [hmul0, zero_mul]
        exact Or.inl hu0
    rcases he01 with rfl | rfl
    · simpa using hn
    · exfalso
      exact (IsLocalRing.mem_maximalIdeal (1 + n)).mp hx hn.isUnit_one_add
  · intro x hx
    rw [IsLocalRing.mem_maximalIdeal]
    exact (mem_nilradical.mp hx).not_isUnit

/-- In any commutative local nil-clean ring `R`, `IsLocalRing.ResidueField R` is isomorphic to
`ZMod 2`. -/
theorem nonempty_residueField_equiv_zmod_two_of_isNilCleanRing (R : Type*) [CommRing R]
    [IsLocalRing R] [IsNilCleanRing R] :
    Nonempty (IsLocalRing.ResidueField R ≃+* ZMod 2) := by
  have hres : IsNilCleanRing (IsLocalRing.ResidueField R) :=
    IsNilCleanRing.of_surjective (IsLocalRing.residue R) Ideal.Quotient.mk_surjective
  exact (Field.isNilCleanRing_iff_nonempty_ringEquiv_zmod_two (IsLocalRing.ResidueField R)).mp hres

/-- Characterization of commutative local nil-clean rings: `R` is nil-clean if and only if
`IsLocalRing.maximalIdeal R = nilradical R` and
`Nonempty (IsLocalRing.ResidueField R ≃+* ZMod 2)`. -/
theorem isNilCleanRing_iff_maximalIdeal_eq_nilradical_and_residueField_equiv_zmod_two
    (R : Type*) [CommRing R] [IsLocalRing R] :
    IsNilCleanRing R ↔
      IsLocalRing.maximalIdeal R = nilradical R ∧
        Nonempty (IsLocalRing.ResidueField R ≃+* ZMod 2) := by
  refine ⟨fun h ↦ ⟨@maximalIdeal_eq_nilradical_of_isNilCleanRing R _ _ h,
    @nonempty_residueField_equiv_zmod_two_of_isNilCleanRing R _ _ h⟩, fun ⟨hmax, ⟨iso⟩⟩ ↦ ?_⟩
  have hnil : ∀ x ∈ IsLocalRing.maximalIdeal R, IsNilpotent x := fun x hx ↦ by
    rw [hmax, mem_nilradical] at hx
    exact hx
  rw [isNilCleanRing_iff_quotient_of_isNil (IsLocalRing.maximalIdeal R) hnil]
  exact IsNilCleanRing.of_surjective iso.symm.toRingHom iso.symm.surjective

end Ring

namespace Matrix

open _root_.Matrix

/-- **Breaz–Călugăreanu–Danchev–Micu Commutative Nil-Clean Matrix Theorem**: for any commutative
nil-clean ring `R` and finite index type `ι`, `Matrix ι ι R` is nil-clean. -/
instance instIsNilCleanRingOfCommRing {R ι : Type*} [CommRing R] [PaperLib.Ring.IsNilCleanRing R]
    [Fintype ι] [DecidableEq ι] : PaperLib.Ring.IsNilCleanRing (Matrix ι ι R) := by
  let I : Ideal R := nilradical R
  let instBQ : BooleanRing (R ⧸ I) := PaperLib.Ring.booleanRingQuotientNilradical R
  let Φ : Matrix ι ι R →+* Matrix ι ι (R ⧸ I) := (Ideal.Quotient.mk I).mapMatrix
  have hΦ_surj : Function.Surjective Φ := fun M ↦ by
    choose lift hlift using fun i j ↦ Ideal.Quotient.mk_surjective (M i j)
    exact ⟨Matrix.of lift, Matrix.ext fun i j ↦ hlift i j⟩
  let K : Ideal (Matrix ι ι R) := RingHom.ker Φ
  have hK_nil : ∀ M ∈ K, IsNilpotent M := by
    intro M hM
    rw [RingHom.mem_ker] at hM
    refine isNilpotent_of_entries_isNilpotent fun i j ↦ ?_
    have hij := congrFun (congrFun hM i) j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
      Ideal.Quotient.eq_zero_iff_mem, mem_nilradical] at hij
    exact hij
  have hnc_quot : PaperLib.Ring.IsNilCleanRing (Matrix ι ι R ⧸ K) := by
    let eqv := RingHom.quotientKerEquivOfSurjective hΦ_surj
    have hnc_cod : PaperLib.Ring.IsNilCleanRing (Matrix ι ι (R ⧸ I)) :=
      @instIsNilCleanRingOfBooleanRing (R ⧸ I) ι instBQ _ _
    exact @PaperLib.Ring.IsNilCleanRing.of_surjective _ _ _ _ hnc_cod eqv.symm.toRingHom
      eqv.symm.surjective
  exact (PaperLib.Ring.isNilCleanRing_iff_quotient_of_isNil K hK_nil).mpr hnc_quot

/-- If `R` is a commutative local ring with `IsLocalRing.maximalIdeal R = nilradical R` and
`Nonempty (IsLocalRing.ResidueField R ≃+* ZMod 2)` (equivalently, `R` is nil-clean), then
`Matrix (Fin n) (Fin n) R` is nil-clean for every `n : ℕ`. -/
theorem isNilCleanRing_of_maximalIdeal_eq_nilradical (R : Type*) [CommRing R] [IsLocalRing R]
    (hmax : IsLocalRing.maximalIdeal R = nilradical R)
    (hres : Nonempty (IsLocalRing.ResidueField R ≃+* ZMod 2)) (n : ℕ) :
    PaperLib.Ring.IsNilCleanRing (Matrix (Fin n) (Fin n) R) := by
  have hnc : PaperLib.Ring.IsNilCleanRing R :=
    (PaperLib.Ring.isNilCleanRing_iff_maximalIdeal_eq_nilradical_and_residueField_equiv_zmod_two
      R).mpr ⟨hmax, hres⟩
  exact @instIsNilCleanRingOfCommRing R (Fin n) _ hnc _ _

/-- **Breaz–Călugăreanu–Danchev–Micu Local Matrix Corollary**: if `R` is a commutative local
nil-clean ring, then `Matrix (Fin n) (Fin n) R` is nil-clean for every `n : ℕ`. -/
theorem isNilCleanRing_of_isLocalRing (R : Type*) [CommRing R] [IsLocalRing R]
    [PaperLib.Ring.IsNilCleanRing R] (n : ℕ) :
    PaperLib.Ring.IsNilCleanRing (Matrix (Fin n) (Fin n) R) :=
  isNilCleanRing_of_maximalIdeal_eq_nilradical R
    (PaperLib.Ring.maximalIdeal_eq_nilradical_of_isNilCleanRing R)
    (PaperLib.Ring.nonempty_residueField_equiv_zmod_two_of_isNilCleanRing R) n

/-- For every `n, k : ℕ`, `Matrix (Fin n) (Fin n) (ZMod (2 ^ k))` is nil-clean. -/
instance instIsNilCleanRingZModTwoPow (n k : ℕ) :
    PaperLib.Ring.IsNilCleanRing (Matrix (Fin n) (Fin n) (ZMod (2 ^ k))) := by
  have hnc_zmod : PaperLib.Ring.IsStronglyNilCleanRing (ZMod (2 ^ k)) := by
    let I : Ideal (ZMod (2 ^ k)) := Ideal.span ({(2 : ZMod (2 ^ k))} : Set (ZMod (2 ^ k)))
    have hI_nil : ∀ x ∈ I, IsNilpotent x := by
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      refine ⟨k, ?_⟩
      rw [mul_pow]
      have h2k : (2 : ZMod (2 ^ k)) ^ k = 0 := by norm_cast; exact ZMod.natCast_self (2 ^ k)
      rw [h2k, mul_zero]
    have hbool : ∀ a : ZMod (2 ^ k), a ^ 2 - a ∈ I := by
      intro a
      rcases Nat.even_or_odd (a.val) with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [Ideal.mem_span_singleton']
        refine ⟨(m : ZMod (2 ^ k)) * (a - 1), ?_⟩
        have ha : (a : ZMod (2 ^ k)) = 2 * (m : ZMod (2 ^ k)) := by
          have hv : (a.val : ZMod (2 ^ k)) = a := ZMod.natCast_zmod_val a
          rw [← hv, hm]; push_cast; ring
        rw [ha]; ring
      · rw [Ideal.mem_span_singleton']
        refine ⟨(m : ZMod (2 ^ k)) * a, ?_⟩
        have ha1 : (a : ZMod (2 ^ k)) - 1 = 2 * (m : ZMod (2 ^ k)) := by
          have hv : (a.val : ZMod (2 ^ k)) = a := ZMod.natCast_zmod_val a
          rw [← hv, hm]; push_cast; ring
        calc (m : ZMod (2 ^ k)) * a * 2 = a * (2 * m) := by ring
          _ = a * (a - 1) := by rw [← ha1]
          _ = a ^ 2 - a := by ring
    exact PaperLib.Ring.isStronglyNilCleanRing_of_sq_sub_self_mem_of_isNil I hI_nil hbool
  infer_instance

end Matrix

end PaperLib
