module

public import PaperLib.RingTheory.HabiroRing.QFallingFactorial
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.Polynomial.RootEnumeration

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Polynomial $q$-Discriminants, Root-Product Formulas, and Trinomials

This module develops the characteristic-free theory of polynomial $q$-discriminants over
commutative rings and fields, together with binomial resultant identities and the repaired
trinomial $q$-discriminant formulas:

1. **$q$-Sylvester derivative matrix and $q$-discriminant**: `Polynomial.qSylvesterDeriv` replaces
   the ordinary derivative in `Polynomial.sylvesterDeriv` by `QAnalogue.polyQDeriv q f` and the
   bottom-right entry by `QAnalogue.qInt q n`, recovering `Polynomial.sylvesterDeriv` at $q = 1$.
   `Polynomial.qDiscr` is its signed determinant, satisfying `Polynomial.qDiscr_one`,
   `Polynomial.qDiscr_C`, base change, exact degree-one, quadratic, and cubic formulas, scaling
   `Polynomial.qDiscr_C_mul`, and the resultant identity `Polynomial.resultant_polyQDeriv`.
2. **Root-evaluation and division-free root-product formulas**: over any commutative ring, when
   $f = C(a) \prod_{i=0}^{n-1} (X - C(r_i))$ with $n \ge 1$, `f.leadingCoeff * f.qDiscr q` is
   expressed via evaluations of `QAnalogue.polyQDeriv q f` at $r_i$, and universally via
   `MvPolynomial` over `ℤ` we obtain the division-free product formula
   `a ^ (2 * n - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (r i - q * r j) * (q * r i - r j)`
   together with its field Laurent factorization and root-ratio vanishing criterion.
3. **Coprime binomial resultants and trinomial $q$-discriminants**:
   `Polynomial.resultant_binomial_coprime` computes
   `resultant (C c * X ^ m + C d) (C a * X ^ n + C b) m n` for coprime $m, n \ge 1$ universally
   over any commutative ring, and `Polynomial.qDiscr_trinomial_qInt`, `Polynomial.qDiscr_trinomial`,
   `Polynomial.qDiscr_trinomial_field`, and `Polynomial.qDiscr_trinomial_one_right` establish the
   repaired trinomial $q$-discriminant formulas alongside concrete benchmark specializations.

## Main declarations

- `Polynomial.qSylvesterDeriv`, `Polynomial.qSylvesterDeriv_def`,
  `Polynomial.qSylvesterDeriv_one`, `Polynomial.qSylvesterDeriv_map_map`,
  `Polynomial.qSylvesterDeriv_updateRow`.
- `Polynomial.qDiscr`, `Polynomial.qDiscr_def`, `Polynomial.qDiscr_one`, `Polynomial.qDiscr_C`,
  `Polynomial.qDiscr_map_map`, `Polynomial.qDiscr_of_degree_eq_one`,
  `Polynomial.qDiscr_of_degree_eq_two`, `Polynomial.qDiscr_of_degree_eq_three`,
  `Polynomial.resultant_polyQDeriv`, `Polynomial.qDiscr_C_mul`.
- `Polynomial.qDiscr_prod_X_sub_C`, `Polynomial.leadingCoeff_mul_qDiscr_eq_prod_eval_polyQDeriv`,
  `Polynomial.qDiscr_eq_prod_roots`, `Polynomial.qDiscr_eq_q_pow_prod_field`,
  `Polynomial.qDiscr_eq_zero_iff_exists_root_ratio`.
- `Polynomial.resultant_binomial_coprime`, `Polynomial.resultant_trinomial_polyQDeriv`,
  `Polynomial.qDiscr_trinomial_qInt`, `Polynomial.qDiscr_trinomial`,
  `Polynomial.qDiscr_trinomial_field`, `Polynomial.qDiscr_trinomial_one_right`,
  `Polynomial.qDiscr_trinomial_three_two`, `Polynomial.qDiscr_trinomial_four_three`.

## References

* Innocent Ndikubwayo, *Around a Conjecture of K. Tran*, arXiv:1910.00278 (2019) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Polynomial

/-! ### Section 1: The $q$-Sylvester Derivative Matrix and $q$-Discriminant -/

section QSylvesterSemiring

variable {R S : Type*} [Semiring R] [Semiring S]

private lemma polyQDeriv_map (φ : R →+* S) (q : R) (f : R[X]) :
    QAnalogue.polyQDeriv (φ q) (f.map φ) = (QAnalogue.polyQDeriv q f).map φ := by
  ext n
  rw [QAnalogue.coeff_polyQDeriv, coeff_map, coeff_map, QAnalogue.coeff_polyQDeriv, map_mul,
    QAnalogue.map_qInt]

/-- The $q$-Sylvester matrix for `f` and its Jackson $q$-derivative `QAnalogue.polyQDeriv q f`,
modified by dividing the bottom row by the leading coefficient of `f` (so that its signed
determinant is the $q$-discriminant `Polynomial.qDiscr q f`). -/
noncomputable def qSylvesterDeriv (q : R) (f : R[X]) :
    Matrix (Fin (f.natDegree - 1 + f.natDegree)) (Fin (f.natDegree - 1 + f.natDegree)) R :=
  let n := f.natDegree
  if hn : n = 0 then 0
  else ((QAnalogue.polyQDeriv q f).sylvester f (n - 1) n).updateRow ⟨2 * n - 2, by omega⟩
    (fun j ↦ if ↑j = n - 2 then 1 else if ↑j = 2 * n - 2 then QAnalogue.qInt q n else 0)

/-- Explicit unfolding of `Polynomial.qSylvesterDeriv`. -/
lemma qSylvesterDeriv_def (q : R) (f : R[X]) :
    f.qSylvesterDeriv q =
      let n := f.natDegree
      if hn : n = 0 then 0
      else ((QAnalogue.polyQDeriv q f).sylvester f (n - 1) n).updateRow ⟨2 * n - 2, by omega⟩
        (fun j ↦ if ↑j = n - 2 then 1 else if ↑j = 2 * n - 2 then QAnalogue.qInt q n else 0) :=
  rfl

/-- At $q = 1$, `Polynomial.qSylvesterDeriv` recovers `Polynomial.sylvesterDeriv`. -/
@[simp, grind =]
lemma qSylvesterDeriv_one (f : R[X]) : f.qSylvesterDeriv 1 = f.sylvesterDeriv := by
  rw [qSylvesterDeriv_def, sylvesterDeriv]
  dsimp only
  split_ifs with hn
  · rfl
  · congr 1
    · rw [QAnalogue.polyQDeriv_one_param]
    · ext j
      simp [QAnalogue.qInt_one_left]

/-- Mapping coefficients along a ring homomorphism `φ` preserves `Polynomial.qSylvesterDeriv`
after reindexing by the degree equality `(f.map φ).natDegree = f.natDegree`. -/
lemma qSylvesterDeriv_map_map {f : R[X]} (q : R) (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree) :
    Matrix.reindex (finCongr (by rw [hdeg])) (finCongr (by rw [hdeg]))
      ((f.map φ).qSylvesterDeriv (φ q)) = φ.mapMatrix (f.qSylvesterDeriv q) := by
  classical
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, qSylvesterDeriv_def, hdeg]
  by_cases hn : f.natDegree = 0
  · simp [hn]
  · simp [hn, hdeg, Matrix.updateRow_apply, Fin.ext_iff, sylvester, polyQDeriv_map,
      Fin.addCases, apply_ite φ, QAnalogue.map_qInt]

/-- Multiplying the bottom row of `f.qSylvesterDeriv q` by `f.leadingCoeff` recovers the
ordinary Sylvester matrix `(QAnalogue.polyQDeriv q f).sylvester f (f.natDegree - 1) f.natDegree`
when `0 < f.natDegree`. -/
lemma qSylvesterDeriv_updateRow (q : R) (f : R[X]) (hf : 0 < f.natDegree) :
    (f.qSylvesterDeriv q).updateRow ⟨2 * f.natDegree - 2, by omega⟩
      (f.leadingCoeff • (f.qSylvesterDeriv q ⟨2 * f.natDegree - 2, by omega⟩)) =
    (QAnalogue.polyQDeriv q f).sylvester f (f.natDegree - 1) f.natDegree := by
  have hn : f.natDegree ≠ 0 := hf.ne'
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [qSylvesterDeriv_def, dite_eq_right hn]
  rcases ne_or_eq i (2 * f.natDegree - 2) with hi' | rfl
  · rw [Matrix.updateRow_ne (Fin.ne_of_val_ne hi'),
      Matrix.updateRow_ne (Fin.ne_of_val_ne hi')]
  · rw [Matrix.updateRow_self, Pi.smul_apply, Matrix.updateRow_self, smul_eq_mul]
    set n := f.natDegree
    have hn_eq : f.natDegree = n := rfl
    by_cases hn1 : n = 1
    · have hj0 : j = 0 := by omega
      subst hj0
      have hj_eq : (⟨0, hj⟩ : Fin (n - 1 + n)) = Fin.natAdd (n - 1) ⟨0, by omega⟩ := by
        ext
        simp [hn1]
      rw [hj_eq, sylvester, Matrix.of_apply, Fin.addCases_right]
      simp only [Fin.natAdd_mk, add_zero, mul_ite, mul_one, mul_zero, zero_add, Set.mem_Icc,
        zero_le, tsub_le_iff_right, true_and, tsub_zero, QAnalogue.coeff_polyQDeriv,
        Fin.val_mk]
      rw [hn_eq, hn1]
      simp only [Nat.reduceSub, Nat.sub_self, ite_true, zero_add, QAnalogue.qInt_one_right,
        mul_one, leadingCoeff, hn_eq, hn1, Nat.le_refl, ite_true]
    · by_cases hjm : j < n - 1
      · have hj_eq : (⟨j, hj⟩ : Fin (n - 1 + n)) = Fin.castAdd n ⟨j, hjm⟩ := rfl
        rw [hj_eq, sylvester, Matrix.of_apply, Fin.addCases_left]
        simp only [Set.mem_Icc, Fin.val_castAdd, hn_eq]
        by_cases hcond : j ≤ 2 * n - 2 ∧ 2 * n - 2 ≤ j + n
        · have hj_eq_sub : j = n - 2 := by omega
          have hne : j ≠ 2 * n - 2 := by omega
          rw [ite_eq_left hcond, ite_eq_left hj_eq_sub, mul_one,
            show 2 * n - 2 - j = n from by omega, ← hn_eq, leadingCoeff]
        · have hne1 : j ≠ n - 2 := by omega
          have hne2 : j ≠ 2 * n - 2 := by omega
          rw [ite_eq_right hcond, ite_eq_right hne1, ite_eq_right hne2, mul_zero]
      · have hjge : n - 1 ≤ j := Nat.le_of_not_lt hjm
        have hj_eq : (⟨j, hj⟩ : Fin (n - 1 + n)) =
            Fin.natAdd (n - 1) ⟨j - (n - 1), by omega⟩ := by
          ext
          simp only [Fin.val_natAdd]
          omega
        rw [hj_eq, sylvester, Matrix.of_apply, Fin.addCases_right]
        simp only [Set.mem_Icc, Fin.val_natAdd, hn_eq]
        have hval : n - 1 + (j - (n - 1)) = j := by omega
        rw [hval]
        by_cases hcond : j - (n - 1) ≤ 2 * n - 2 ∧ 2 * n - 2 ≤ j - (n - 1) + (n - 1)
        · have hj_eq_top : j = 2 * n - 2 := by omega
          have hne1 : j ≠ n - 2 := by omega
          have hidx : 2 * n - 2 - (2 * n - 2 - (n - 1)) + 1 = n := by omega
          rw [ite_eq_left hcond, ite_eq_right hne1, ite_eq_left hj_eq_top, hj_eq_top,
            QAnalogue.coeff_polyQDeriv, hidx, ← hn_eq, leadingCoeff]
        · have hne1 : j ≠ n - 2 := by omega
          have hne2 : j ≠ 2 * n - 2 := by omega
          rw [ite_eq_right hcond, ite_eq_right hne1, ite_eq_right hne2, mul_zero]

end QSylvesterSemiring

section QDiscrCommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The $q$-discriminant of a polynomial `f : R[X]` at parameter `q : R`, defined as the signed
determinant of `f.qSylvesterDeriv q`. At $q = 1$, it agrees with `Polynomial.discr f`. -/
noncomputable def qDiscr (q : R) (f : R[X]) : R :=
  (f.qSylvesterDeriv q).det * (-1) ^ (f.natDegree * (f.natDegree - 1) / 2)

/-- Explicit unfolding of `Polynomial.qDiscr`. -/
lemma qDiscr_def (q : R) (f : R[X]) :
    f.qDiscr q = (f.qSylvesterDeriv q).det * (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) := rfl

/-- At $q = 1$, `Polynomial.qDiscr` agrees with `Polynomial.discr`. -/
@[simp, grind =]
lemma qDiscr_one (f : R[X]) : f.qDiscr 1 = f.discr := by
  rw [qDiscr_def, qSylvesterDeriv_one, discr]

/-- The $q$-discriminant of a constant polynomial is `1`. -/
@[simp, grind =]
lemma qDiscr_C (q r : R) : (C r).qDiscr q = 1 := by
  let e : Fin ((C r).natDegree - 1 + (C r).natDegree) ≃ Fin 0 := finCongr (by simp)
  simp [qDiscr_def, ← Matrix.det_reindex_self e]

/-- The $q$-discriminant of `0` is `1`. -/
@[simp, grind =]
lemma qDiscr_zero (q : R) : (0 : R[X]).qDiscr q = 1 := by
  simpa using qDiscr_C q (0 : R)

/-- Base change of `Polynomial.qDiscr` along a ring homomorphism `φ : R →+* S` whenever
`(f.map φ).natDegree = f.natDegree`. -/
lemma qDiscr_map_map {f : R[X]} (q : R) (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree) :
    (f.map φ).qDiscr (φ q) = φ (f.qDiscr q) := by
  classical
  simp only [qDiscr_def, hdeg, map_mul, map_pow, map_neg, map_one]
  congr 1
  rw [RingHom.map_det]
  let e : Fin ((f.map φ).natDegree - 1 + (f.map φ).natDegree) ≃
      Fin (f.natDegree - 1 + f.natDegree) := finCongr (by rw [hdeg])
  rw [← Matrix.det_reindex_self e]
  congr 1
  exact qSylvesterDeriv_map_map q φ hdeg

/-- Base change of `Polynomial.qDiscr` for a monic polynomial. -/
@[simp]
lemma Monic.qDiscr_map {f : R[X]} (hf : f.Monic) (q : R) (φ : R →+* S) :
    (f.map φ).qDiscr (φ q) = φ (f.qDiscr q) := by
  nontriviality S
  exact qDiscr_map_map q φ (hf.natDegree_map φ)

/-- The $q$-discriminant of a degree-one polynomial is `1`. -/
lemma qDiscr_of_degree_eq_one (q : R) {f : R[X]} (hf : f.degree = 1) : f.qDiscr q = 1 := by
  rw [← Nat.cast_one, degree_eq_iff_natDegree_eq_of_pos one_pos] at hf
  let e : Fin (f.natDegree - 1 + f.natDegree) ≃ Fin 1 := finCongr (by omega)
  have hM : (f.qSylvesterDeriv q).reindex e e = !![1] := by
    have : NeZero (f.natDegree - 1 + f.natDegree) := ⟨by omega⟩
    ext ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨rfl⟩ : i = 0 := by omega
    obtain ⟨rfl⟩ : j = 0 := by omega
    simp [e, qSylvesterDeriv_def, hf]
  simp [qDiscr_def, ← Matrix.det_reindex_self e, hM, hf]

/-- Standard formula for the $q$-discriminant of a quadratic polynomial:
$\mathrm{discr}_q(a X^2 + b X + c) = b^2 q - (q + 1)^2 a c$. -/
lemma qDiscr_of_degree_eq_two (q : R) {f : R[X]} (hf : f.degree = 2) :
    f.qDiscr q = f.coeff 1 ^ 2 * q - (q + 1) ^ 2 * f.coeff 2 * f.coeff 0 := by
  rw [← Nat.cast_two, degree_eq_iff_natDegree_eq_of_pos two_pos] at hf
  let e : Fin (f.natDegree - 1 + f.natDegree) ≃ Fin 3 := finCongr (by omega)
  rw [qDiscr_def, ← Matrix.det_reindex_self e]
  have hM : (f.qSylvesterDeriv q).reindex e e =
      !![f.coeff 0,                  f.coeff 1,         0;
         f.coeff 1, (1 + q) * f.coeff 2, f.coeff 1;
                 1,                          0,     1 + q] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, qSylvesterDeriv_def, sylvester, QAnalogue.coeff_polyQDeriv,
        QAnalogue.qInt_def, Finset.sum_range_succ, Fin.addCases, hf, Fin.cast, mul_comm,
        add_comm]
  simp only [hM, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val, hf]
  ring

private lemma qSylvesterDeriv_of_natDegree_eq_three (q : R) {f : R[X]} (hf : f.natDegree = 3) :
    (f.qSylvesterDeriv q).reindex (finCongr <| by rw [hf]) (finCongr <| by rw [hf]) =
    !![f.coeff 0, 0, f.coeff 1, 0, 0;
       f.coeff 1, f.coeff 0, (1 + q) * f.coeff 2, f.coeff 1, 0;
       f.coeff 2, f.coeff 1, (1 + q + q ^ 2) * f.coeff 3, (1 + q) * f.coeff 2, f.coeff 1;
       f.coeff 3, f.coeff 2, 0, (1 + q + q ^ 2) * f.coeff 3, (1 + q) * f.coeff 2;
       0, 1, 0, 0, 1 + q + q ^ 2] := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have hq1 : QAnalogue.qInt q 1 = 1 := QAnalogue.qInt_one_right q
  have hq2 : QAnalogue.qInt q 2 = 1 + q := by
    simp [QAnalogue.qInt_def, Finset.sum_range_succ]
  have hq3 : QAnalogue.qInt q 3 = 1 + q + q ^ 2 := by
    simp [QAnalogue.qInt_def, Finset.sum_range_succ]
  simp only [qSylvesterDeriv_def, hf, OfNat.ofNat_ne_zero, ↓reduceDIte, sylvester, Fin.addCases,
    Nat.add_one_sub_one, Fin.val_castLT, Set.mem_Icc, Fin.val_fin_le, Fin.val_subNat, Fin.val_cast,
    tsub_le_iff_right, QAnalogue.coeff_polyQDeriv, eq_rec_constant, dite_eq_ite, Nat.reduceMul,
    Nat.reduceSub, Matrix.reindex_apply, finCongr_symm, Matrix.submatrix_apply, finCongr_apply,
    Fin.cast_mk, Matrix.updateRow_apply, Fin.mk.injEq, Matrix.of_apply, Fin.mk_le_mk,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  have hi' : i ∈ Finset.range 5 := Finset.mem_range.mpr hi
  have hj' : j ∈ Finset.range 5 := Finset.mem_range.mpr hj
  fin_cases hi' <;>
  · simp only [Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.zero_eta,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
      Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLeDiff, nonpos_iff_eq_zero,
      OfNat.one_ne_ofNat, ↓reduceIte, zero_add, zero_le, le_add_iff_nonneg_left, and_true]
    fin_cases hj' <;> simp [hq1, hq2, hq3, mul_comm]

/-- Explicit formula for the $q$-discriminant of a cubic polynomial. -/
lemma qDiscr_of_degree_eq_three (q : R) {f : R[X]} (hf : f.degree = 3) :
    f.qDiscr q =
      -(f.coeff 3 ^ 2 * f.coeff 0 ^ 2 * (1 + q + q ^ 2) ^ 3) -
        f.coeff 2 ^ 2 * q ^ 2 * (-(f.coeff 1 ^ 2 * q) + f.coeff 2 * f.coeff 0 * (1 + q) ^ 2) +
        f.coeff 3 * f.coeff 1 * q *
          (-(f.coeff 1 ^ 2 * q * (1 + q) ^ 2) +
            f.coeff 2 * f.coeff 0 * (1 + 5 * q + 6 * q ^ 2 + 5 * q ^ 3 + q ^ 4)) := by
  apply natDegree_eq_of_degree_eq_some at hf
  let e : Fin ((f.natDegree - 1) + f.natDegree) ≃ Fin 5 := finCongr (by rw [hf])
  rw [qDiscr_def, ← Matrix.det_reindex_self e, qSylvesterDeriv_of_natDegree_eq_three q hf]
  simp [Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3), Fin.succAbove,
    Matrix.det_fin_three, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, hf]
  ring

/-- Division-free relation between the resultant `f.resultant (QAnalogue.polyQDeriv q f)` and
`f.qDiscr q` when `0 < f.degree`. -/
lemma resultant_polyQDeriv (q : R) {f : R[X]} (hf : 0 < f.degree) :
    f.resultant (QAnalogue.polyQDeriv q f) f.natDegree (f.natDegree - 1) =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * f.qDiscr q := by
  rw [← natDegree_pos_iff_degree_pos] at hf
  rw [resultant_comm, resultant, ← qSylvesterDeriv_updateRow q f hf, Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self, qDiscr_def, mul_comm f.natDegree]
  have hdvd : 2 ∣ f.natDegree * (f.natDegree - 1) := by
    obtain ⟨k, hk⟩ := Nat.even_mul_pred_self f.natDegree
    exact ⟨k, by omega⟩
  have hsq : ((-1 : R) ^ (f.natDegree * (f.natDegree - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hpow : (-1 : R) ^ ((f.natDegree - 1) * f.natDegree) = 1 := by
    rw [mul_comm, ← Nat.div_mul_cancel hdvd, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  rw [hpow, one_mul, mul_comm (f.natDegree - 1)]
  calc
    f.leadingCoeff * (f.qSylvesterDeriv q).det
      = f.leadingCoeff * (f.qSylvesterDeriv q).det *
          ((-1 : R) ^ (f.natDegree * (f.natDegree - 1) / 2)) ^ 2 := by rw [hsq, mul_one]
    _ = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff *
          ((f.qSylvesterDeriv q).det * (-1) ^ (f.natDegree * (f.natDegree - 1) / 2)) := by
          ring

/-- Scaling law for `Polynomial.qDiscr` whenever multiplying by `C a` preserves `natDegree`. -/
lemma qDiscr_C_mul_of_natDegree_eq (q a : R) (f : R[X])
    (hdeg : (C a * f).natDegree = f.natDegree) :
    (C a * f).qDiscr q = a ^ (2 * f.natDegree - 2) * f.qDiscr q := by
  by_cases hn : f.natDegree = 0
  · obtain ⟨r, rfl⟩ := natDegree_eq_zero.mp hn
    rw [← C_mul, qDiscr_C, qDiscr_C]
    simp
  have hpos : 0 < f.natDegree := Nat.pos_of_ne_zero hn
  let n := f.natDegree
  have hC : C a * f = a • f := (Algebra.smul_def a f).symm
  have hderiv : QAnalogue.polyQDeriv q (C a * f) = a • QAnalogue.polyQDeriv q f := by
    rw [hC, map_smul]
  let e : Fin ((C a * f).natDegree - 1 + (C a * f).natDegree) ≃ Fin (n - 1 + n) :=
    finCongr (by rw [hdeg])
  let d : Fin (n - 1 + n) → R := fun i ↦ if i.val = 2 * n - 2 then 1 else a
  have hmat : ((C a * f).qSylvesterDeriv q).reindex e e =
      Matrix.diagonal d * f.qSylvesterDeriv q := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_mul]
    simp only [qSylvesterDeriv_def, hdeg, hn, ↓reduceDIte, Matrix.updateRow_apply, Fin.ext_iff, d]
    change (if i = 2 * n - 2 then _ else _) = (if i = 2 * n - 2 then 1 else a) *
      if i = 2 * n - 2 then _ else _
    by_cases hirow : i = 2 * n - 2
    · simp only [hirow, ↓reduceIte, one_mul]
      change (if j = n - 2 then 1 else if j = 2 * n - 2 then QAnalogue.qInt q n else 0) =
        if j = n - 2 then 1 else if j = 2 * n - 2 then QAnalogue.qInt q n else 0
      rfl
    · simp only [hirow, ↓reduceIte]
      by_cases hjcol : j < n - 1
      · have hjL : e.symm ⟨j, hj⟩ = Fin.castAdd (C a * f).natDegree ⟨j, by omega⟩ := rfl
        have hjR : (⟨j, hj⟩ : Fin (n - 1 + n)) = Fin.castAdd n ⟨j, hjcol⟩ := rfl
        change ((QAnalogue.polyQDeriv q (C a * f)).sylvester (C a * f) ((C a * f).natDegree - 1)
          (C a * f).natDegree) (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩) =
          a * ((QAnalogue.polyQDeriv q f).sylvester f (n - 1) n) ⟨i, hi⟩ ⟨j, hj⟩
        rw [hjL, hjR, sylvester, sylvester, Matrix.of_apply, Matrix.of_apply,
          Fin.addCases_left, Fin.addCases_left]
        rw [show (e.symm ⟨i, hi⟩ : ℕ) = i from rfl]
        simp only [Set.mem_Icc, hdeg, coeff_C_mul]
        split_ifs <;> ring
      · have hjL : e.symm ⟨j, hj⟩ =
            Fin.natAdd ((C a * f).natDegree - 1) ⟨j - (n - 1), by omega⟩ := by
          ext
          change j = (C a * f).natDegree - 1 + (j - (n - 1))
          omega
        have hjR : (⟨j, hj⟩ : Fin (n - 1 + n)) = Fin.natAdd (n - 1) ⟨j - (n - 1), by omega⟩ := by
          ext
          simp only [Fin.val_natAdd]
          omega
        change ((QAnalogue.polyQDeriv q (C a * f)).sylvester (C a * f) ((C a * f).natDegree - 1)
          (C a * f).natDegree) (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩) =
          a * ((QAnalogue.polyQDeriv q f).sylvester f (n - 1) n) ⟨i, hi⟩ ⟨j, hj⟩
        rw [hjL, hjR, sylvester, sylvester, Matrix.of_apply, Matrix.of_apply,
          Fin.addCases_right, Fin.addCases_right]
        rw [show (e.symm ⟨i, hi⟩ : ℕ) = i from rfl]
        simp only [Set.mem_Icc, hdeg, hderiv, Algebra.smul_def, algebraMap_eq, coeff_C_mul]
        split_ifs <;> ring
  rw [qDiscr_def, qDiscr_def, ← Matrix.det_reindex_self e, hmat, Matrix.det_mul,
    Matrix.det_diagonal, hdeg]
  have hprod : (∏ i : Fin (n - 1 + n), if i.val = 2 * n - 2 then (1 : R) else a) =
      a ^ (2 * n - 2) := by
    let k : Fin (n - 1 + n) := ⟨2 * n - 2, by omega⟩
    have hprod_eq : (∏ i : Fin (n - 1 + n), if i.val = 2 * n - 2 then (1 : R) else a) =
        ∏ i : Fin (n - 1 + n), if i = k then (1 : R) else a := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Fin.ext_iff, k]
    rw [hprod_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), ite_eq_left rfl,
      one_mul]
    have hrest : (∏ i ∈ Finset.univ.erase k, if i = k then (1 : R) else a) =
        ∏ _i ∈ Finset.univ.erase k, a :=
      Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi)
    rw [hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin]
    congr 1
    omega
  rw [hprod]
  ring

/-- Scaling law for `Polynomial.qDiscr` over an integral domain when `a ≠ 0`. -/
lemma qDiscr_C_mul [IsDomain R] (q a : R) (ha : a ≠ 0) (f : R[X]) :
    (C a * f).qDiscr q = a ^ (2 * f.natDegree - 2) * f.qDiscr q :=
  qDiscr_C_mul_of_natDegree_eq q a f (natDegree_C_mul ha)

end QDiscrCommRing

/-! ### Section 2: Root-Evaluation and Root-Product Formulas -/

section QDiscrRootProduct

/-- The Jackson $q$-derivative decreases the degree bound by at least one. -/
lemma polyQDeriv_natDegree_le {R : Type*} [Semiring R] (q : R) (f : R[X]) :
    (QAnalogue.polyQDeriv q f).natDegree ≤ f.natDegree - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [QAnalogue.coeff_polyQDeriv, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- When `0 < f.natDegree`, the Jackson $q$-derivative has strictly smaller `natDegree`. -/
lemma polyQDeriv_natDegree_lt {R : Type*} [Semiring R] (q : R) {f : R[X]}
    (hf : 0 < f.natDegree) :
    (QAnalogue.polyQDeriv q f).natDegree < f.natDegree :=
  lt_of_le_of_lt (polyQDeriv_natDegree_le q f) (Nat.sub_lt hf one_pos)

private lemma sum_card_Ioi_eq (n : ℕ) :
    ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 := by
  simp only [Fin.card_Ioi, Fin.sum_univ_eq_sum_range fun i ↦ n - 1 - i]
  rw [Finset.sum_range_reflect (fun i ↦ i) n, Finset.sum_range_id]

private lemma eval_polyQDeriv_prod_X_sub_C {R : Type*} [CommRing R] {n : ℕ} (q : R)
    (r : Fin n → R) (i : Fin n) :
    (QAnalogue.polyQDeriv q (∏ j : Fin n, (X - C (r j)))).eval (r i) =
      ∏ j ∈ Finset.univ.erase i, (q * r i - r j) := by
  let qM : MvPolynomial (Fin n ⊕ Unit) ℤ := MvPolynomial.X (Sum.inr ())
  let rM : Fin n → MvPolynomial (Fin n ⊕ Unit) ℤ := fun j ↦ MvPolynomial.X (Sum.inl j)
  let PM : (MvPolynomial (Fin n ⊕ Unit) ℤ)[X] := ∏ j : Fin n, (X - C (rM j))
  have hdiff := congrArg (Polynomial.eval (rM i)) (QAnalogue.one_sub_mul_X_mul_polyQDeriv qM PM)
  have heval_root : PM.eval (rM i) = 0 := by
    simp only [PM, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have heval_scale : (QAnalogue.polyQScale qM PM).eval (rM i) =
      (qM * rM i - rM i) * ∏ j ∈ Finset.univ.erase i, (qM * rM i - rM j) := by
    rw [QAnalogue.eval_polyQScale]
    simp only [PM, eval_prod, eval_sub, eval_X, eval_C]
    exact (Finset.mul_prod_erase Finset.univ (fun j ↦ qM * rM i - rM j)
      (Finset.mem_univ i)).symm
  have hmul_eq : (1 - qM) * rM i * (QAnalogue.polyQDeriv qM PM).eval (rM i) =
      (1 - qM) * rM i * ∏ j ∈ Finset.univ.erase i, (qM * rM i - rM j) := by
    have hL : (C (1 - qM) * X * QAnalogue.polyQDeriv qM PM).eval (rM i) =
        (1 - qM) * rM i * (QAnalogue.polyQDeriv qM PM).eval (rM i) := by
      simp [eval_mul, eval_C, eval_X, mul_assoc]
    rw [hL, eval_sub, heval_root, heval_scale] at hdiff
    calc
      (1 - qM) * rM i * (QAnalogue.polyQDeriv qM PM).eval (rM i)
        = 0 - (qM * rM i - rM i) * ∏ j ∈ Finset.univ.erase i, (qM * rM i - rM j) := hdiff
      _ = (1 - qM) * rM i * ∏ j ∈ Finset.univ.erase i, (qM * rM i - rM j) := by ring
  have h1q : (1 - qM) ≠ 0 := by
    intro h0
    have h0' := congrArg (MvPolynomial.eval 0) h0
    simp [qM] at h0'
  have hri : rM i ≠ 0 := MvPolynomial.X_ne_zero _
  have hidM : (QAnalogue.polyQDeriv qM PM).eval (rM i) =
      ∏ j ∈ Finset.univ.erase i, (qM * rM i - rM j) :=
    mul_left_cancel₀ (mul_ne_zero h1q hri) hmul_eq
  let φ : MvPolynomial (Fin n ⊕ Unit) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim r (fun _ ↦ q))
  have hqφ : φ qM = q := MvPolynomial.eval₂Hom_X' _ _ _
  have hrφ : ∀ j, φ (rM j) = r j := fun j ↦ MvPolynomial.eval₂Hom_X' _ _ _
  have hmapP : PM.map φ = ∏ j : Fin n, (X - C (r j)) := by
    simp [PM, Polynomial.map_prod, rM, φ, MvPolynomial.eval₂Hom_X']
  have heval_map : (QAnalogue.polyQDeriv q (∏ j : Fin n, (X - C (r j)))).eval (r i) =
      φ ((QAnalogue.polyQDeriv qM PM).eval (rM i)) := by
    rw [← hqφ, ← hrφ i, ← hmapP, polyQDeriv_map, Polynomial.eval_map_apply]
  rw [heval_map, hidM]
  simp [hqφ, hrφ]

/-- Over any commutative ring `R`, if `f = C a * ∏ j : Fin n, (X - C (r j))`, then the
Jackson $q$-derivative of `f` evaluated at `r i` equals
`a * ∏ j ∈ Finset.univ.erase i, (q * r i - r j)`. -/
theorem eval_polyQDeriv_eq_prod_sub {R : Type*} [CommRing R] {n : ℕ} (q a : R) (r : Fin n → R)
    {f : R[X]} (hf : f = C a * ∏ j : Fin n, (X - C (r j))) (i : Fin n) :
    (QAnalogue.polyQDeriv q f).eval (r i) =
      a * ∏ j ∈ Finset.univ.erase i, (q * r i - r j) := by
  rw [hf, ← smul_eq_C_mul a, LinearMap.map_smul, smul_eq_C_mul, eval_mul, eval_C,
    eval_polyQDeriv_prod_X_sub_C]

/-- **Universal root-product formula for monic polynomials.** Over any commutative ring `R`,
`(∏ i : Fin n, (X - C (r i))).qDiscr q = ∏ i, ∏ j ∈ Finset.Ioi i, (r i - q * r j) *
(q * r i - r j)`. -/
theorem qDiscr_prod_X_sub_C {R : Type*} [CommRing R] {n : ℕ} (q : R) (r : Fin n → R) :
    (∏ i, (X - C (r i))).qDiscr q =
      ∏ i, ∏ j ∈ Finset.Ioi i, (r i - q * r j) * (q * r i - r j) := by
  let qM : MvPolynomial (Fin n ⊕ Unit) ℤ := MvPolynomial.X (Sum.inr ())
  let rM : Fin n → MvPolynomial (Fin n ⊕ Unit) ℤ := fun j ↦ MvPolynomial.X (Sum.inl j)
  let PM : (MvPolynomial (Fin n ⊕ Unit) ℤ)[X] := ∏ j : Fin n, (X - C (rM j))
  have hPM : PM.Monic := monic_prod_X_sub_C _ _
  have hM : PM.qDiscr qM =
      ∏ i, ∏ j ∈ Finset.Ioi i, (rM i - qM * rM j) * (qM * rM i - rM j) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hPM1 : PM = C 1 := by simp [PM]
      rw [hPM1, qDiscr_C]
      simp
    · have hdeg : PM.natDegree = n := by simp [PM]
      have hpos : 0 < PM.degree := natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; exact hn)
      have hres := resultant_polyQDeriv qM hpos
      rw [hdeg, hPM.leadingCoeff, mul_one] at hres
      have hsplits : PM.Splits := Splits.prod fun _ _ ↦ Splits.X_sub_C _
      have hderiv_deg : (QAnalogue.polyQDeriv qM PM).natDegree ≤ n - 1 :=
        (polyQDeriv_natDegree_le qM PM).trans_eq (by rw [hdeg])
      have hprod := resultant_eq_prod_eval PM (QAnalogue.polyQDeriv qM PM) (n - 1) hderiv_deg
        hsplits
      have hroots : PM.roots = Finset.univ.val.map rM := by
        have hfms : PM = (Multiset.map (fun a ↦ X - C a) (Finset.univ.val.map rM)).prod := by
          rw [show PM = ∏ j : Fin n, (X - C (rM j)) from rfl, Finset.prod_eq_multiset_prod,
            Multiset.map_map]
          rfl
        rw [hfms, roots_multiset_prod_X_sub_C]
      rw [hdeg, hPM.leadingCoeff, one_pow, one_mul, hroots, Multiset.map_map,
        ← Finset.prod_eq_multiset_prod, hres] at hprod
      simp only [Function.comp_apply] at hprod
      have heval_prod :
          (∏ i : Fin n, (QAnalogue.polyQDeriv qM PM).eval (rM i)) =
            (-1 : MvPolynomial (Fin n ⊕ Unit) ℤ) ^ (n * (n - 1) / 2) *
              ∏ i, ∏ j ∈ Finset.Ioi i, (rM i - qM * rM j) * (qM * rM i - rM j) := by
        calc
          (∏ i : Fin n, (QAnalogue.polyQDeriv qM PM).eval (rM i))
            = ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (qM * rM i - rM j) :=
              Finset.prod_congr rfl fun i _ ↦ eval_polyQDeriv_prod_X_sub_C qM rM i
          _ = ∏ i : Fin n, ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (qM * rM i - rM j) := by
              simp only [Finset.compl_singleton]
          _ = ∏ i, ∏ j ∈ Finset.Ioi i, (qM * rM i - rM j) * (qM * rM j - rM i) :=
              (Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag
                fun a b ↦ qM * rM b - rM a).symm
          _ = ∏ i, ∏ j ∈ Finset.Ioi i,
                (-1 : MvPolynomial (Fin n ⊕ Unit) ℤ) *
                  ((rM i - qM * rM j) * (qM * rM i - rM j)) := by
              refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
              ring
          _ = (-1 : MvPolynomial (Fin n ⊕ Unit) ℤ) ^ (n * (n - 1) / 2) *
                ∏ i, ∏ j ∈ Finset.Ioi i, (rM i - qM * rM j) * (qM * rM i - rM j) := by
              simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
                sum_card_Ioi_eq]
      rw [heval_prod] at hprod
      exact ((isUnit_one.neg.pow (n * (n - 1) / 2)).mul_right_injective hprod)
  let φ : MvPolynomial (Fin n ⊕ Unit) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim r (fun _ ↦ q))
  have hqφ : φ qM = q := MvPolynomial.eval₂Hom_X' _ _ _
  have hrφ : ∀ j, φ (rM j) = r j := fun j ↦ MvPolynomial.eval₂Hom_X' _ _ _
  have hmapP : PM.map φ = ∏ j : Fin n, (X - C (r j)) := by
    simp [PM, Polynomial.map_prod, rM, φ, MvPolynomial.eval₂Hom_X']
  have key := hPM.qDiscr_map qM φ
  rw [hmapP, hqφ] at key
  rw [key, hM]
  simp [hqφ, hrφ]

/-- Quadratic-pair form of `Polynomial.qDiscr_prod_X_sub_C`:
`(∏ i : Fin n, (X - C (r i))).qDiscr q =
∏ i, ∏ j ∈ Finset.Ioi i, (q * (r i ^ 2 + r j ^ 2) - (q ^ 2 + 1) * (r i * r j))`. -/
theorem qDiscr_prod_X_sub_C_eq_quad {R : Type*} [CommRing R] {n : ℕ} (q : R) (r : Fin n → R) :
    (∏ i, (X - C (r i))).qDiscr q =
      ∏ i, ∏ j ∈ Finset.Ioi i, (q * (r i ^ 2 + r j ^ 2) - (q ^ 2 + 1) * (r i * r j)) := by
  rw [qDiscr_prod_X_sub_C]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  ring

/-- Universal non-monic root-product formula over any commutative ring `R` when `f = C a *
∏ i : Fin n, (X - C (r i))` preserves degree `n`. -/
theorem qDiscr_eq_prod_roots_of_eq {R : Type*} [CommRing R] {n : ℕ} (q a : R) (r : Fin n → R)
    {f : R[X]} (hf : f = C a * ∏ i : Fin n, (X - C (r i))) (hdeg : f.natDegree = n) :
    f.qDiscr q =
      a ^ (2 * n - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (r i - q * r j) * (q * r i - r j) := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact Subsingleton.elim _ _
  have hpdeg : (∏ i : Fin n, (X - C (r i))).natDegree = n := by simp
  have hscale_deg : (C a * ∏ i : Fin n, (X - C (r i))).natDegree =
      (∏ i : Fin n, (X - C (r i))).natDegree := by
    rw [← hf, hdeg, hpdeg]
  rw [hf, qDiscr_C_mul_of_natDegree_eq q a _ hscale_deg, hpdeg, qDiscr_prod_X_sub_C]

/-- **Leading-coefficient times $q$-discriminant via $q$-derivative evaluations.** Over any
commutative ring `R`, if `f = C a * ∏ i : Fin n, (X - C (r i))` has degree `n ≥ 1`, then
`f.leadingCoeff * f.qDiscr q =
(-1) ^ (n * (n - 1) / 2) * a ^ (n - 1) * ∏ i : Fin n, (QAnalogue.polyQDeriv q f).eval (r i)`. -/
theorem leadingCoeff_mul_qDiscr_eq_prod_eval_polyQDeriv {R : Type*} [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) (q a : R) (r : Fin n → R) {f : R[X]}
    (hf : f = C a * ∏ i : Fin n, (X - C (r i))) (hdeg : f.natDegree = n) :
    f.leadingCoeff * f.qDiscr q =
      (-1) ^ (n * (n - 1) / 2) * a ^ (n - 1) *
        ∏ i : Fin n, (QAnalogue.polyQDeriv q f).eval (r i) := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact Subsingleton.elim _ _
  have hPmon : (∏ i : Fin n, (X - C (r i))).Monic := monic_prod_X_sub_C _ _
  have hPdeg : (∏ i : Fin n, (X - C (r i))).natDegree = n := by simp
  have hPcoeff : (∏ i : Fin n, (X - C (r i))).coeff n = 1 := by
    rw [← hPmon.leadingCoeff, leadingCoeff]
    congr 1
    exact hPdeg.symm
  have hlc : f.leadingCoeff = a := by
    rw [leadingCoeff, hdeg, hf, coeff_C_mul, hPcoeff, mul_one]
  have hR_prod :
      (∏ i : Fin n, (QAnalogue.polyQDeriv q f).eval (r i)) =
        a ^ n * (-1 : R) ^ (n * (n - 1) / 2) *
          ∏ i, ∏ j ∈ Finset.Ioi i, (r i - q * r j) * (q * r i - r j) := by
    calc
      (∏ i : Fin n, (QAnalogue.polyQDeriv q f).eval (r i))
        = ∏ i : Fin n, a * ∏ j ∈ Finset.univ.erase i, (q * r i - r j) :=
          Finset.prod_congr rfl fun i _ ↦ eval_polyQDeriv_eq_prod_sub q a r hf i
      _ = a ^ n * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (q * r i - r j) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = a ^ n * ∏ i : Fin n, ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (q * r i - r j) := by
          simp only [Finset.compl_singleton]
      _ = a ^ n * ∏ i, ∏ j ∈ Finset.Ioi i, (q * r i - r j) * (q * r j - r i) := by
          congr 1
          exact (Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag fun a b ↦ q * r b - r a).symm
      _ = a ^ n * ∏ i, ∏ j ∈ Finset.Ioi i, (-1 : R) * ((r i - q * r j) * (q * r i - r j)) := by
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
          ring
      _ = a ^ n * (-1 : R) ^ (n * (n - 1) / 2) *
            ∏ i, ∏ j ∈ Finset.Ioi i, (r i - q * r j) * (q * r i - r j) := by
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
            sum_card_Ioi_eq]
          ring
  rw [hlc, qDiscr_eq_prod_roots_of_eq q a r hf hdeg, hR_prod]
  have hsq : ((-1 : R) ^ (n * (n - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hexp1 : 2 * n - 2 + 1 = 2 * n - 1 := by omega
  have hexp2 : (n - 1) + n = 2 * n - 1 := by omega
  calc
    a * (a ^ (2 * n - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (r i - q * r j) * (q * r i - r j))
      = a ^ (2 * n - 1) * 1 *
          ∏ i, ∏ j ∈ Finset.Ioi i, (r i - q * r j) * (q * r i - r j) := by
          rw [← mul_assoc, ← pow_succ', hexp1, mul_one]
    _ = a ^ ((n - 1) + n) * ((-1 : R) ^ (n * (n - 1) / 2)) ^ 2 *
          ∏ i, ∏ j ∈ Finset.Ioi i, (r i - q * r j) * (q * r i - r j) := by
          rw [hexp2, hsq]
    _ = (-1) ^ (n * (n - 1) / 2) * a ^ (n - 1) *
          (a ^ n * (-1) ^ (n * (n - 1) / 2) *
            ∏ i, ∏ j ∈ Finset.Ioi i, (r i - q * r j) * (q * r i - r j)) := by ring

/-- Root-evaluation product identity for any degree-sized root enumeration of positive degree. -/
theorem leadingCoeff_mul_qDiscr_eq_prod_eval_polyQDeriv_of_isRootEnumeration
    {R L : Type*} [CommRing R] [CommRing L] [IsDomain L] [Algebra R L]
    (q : R) {f : R[X]} (hfpos : 0 < f.natDegree) {r : Fin f.natDegree → L}
    (hr : IsRootEnumeration f r) :
    algebraMap R L (f.leadingCoeff * f.qDiscr q) =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
        algebraMap R L f.leadingCoeff ^ (f.natDegree - 1) *
          ∏ i : Fin f.natDegree,
            (QAnalogue.polyQDeriv (algebraMap R L q) (f.map (algebraMap R L))).eval (r i) := by
  have hdeg : f.natDegree ≤ Fintype.card (Fin f.natDegree) := by simp
  have hid := leadingCoeff_mul_qDiscr_eq_prod_eval_polyQDeriv (n := f.natDegree) hfpos
    (algebraMap R L q) (algebraMap R L f.leadingCoeff) r (hr.map_eq_C_mul_prod_X_sub_C hdeg)
    (hr.natDegree_map hdeg)
  rwa [hr.leadingCoeff_map hdeg, qDiscr_map_map q (algebraMap R L) (hr.natDegree_map hdeg),
    ← map_mul] at hid

/-- **Root-product formula for the $q$-discriminant.** For any degree-sized root enumeration `r` of
`f : R[X]` in a domain `L`, `algebraMap R L (f.qDiscr q)` equals
`algebraMap R L f.leadingCoeff ^ (2 * f.natDegree - 2) * ∏ i, ∏ j ∈ Finset.Ioi i,
(r i - algebraMap R L q * r j) * (algebraMap R L q * r i - r j)`. -/
theorem qDiscr_eq_prod_roots {R L : Type*} [CommRing R] [CommRing L] [IsDomain L] [Algebra R L]
    (q : R) {f : R[X]} {r : Fin f.natDegree → L} (hr : IsRootEnumeration f r) :
    algebraMap R L (f.qDiscr q) =
      algebraMap R L f.leadingCoeff ^ (2 * f.natDegree - 2) *
        ∏ i, ∏ j ∈ Finset.Ioi i,
          (r i - algebraMap R L q * r j) * (algebraMap R L q * r i - r j) := by
  have hdeg : f.natDegree ≤ Fintype.card (Fin f.natDegree) := by simp
  by_cases hzero : f.map (algebraMap R L) = 0
  · have hfdeg : f.natDegree = 0 := by simpa [hzero] using (hr.natDegree_map hdeg).symm
    have hqdiscr : f.qDiscr q = 1 := by rw [eq_C_of_natDegree_eq_zero hfdeg, qDiscr_C]
    have : IsEmpty (Fin f.natDegree) := by simp [hfdeg]
    simp [hqdiscr, hfdeg, Finset.prod_of_isEmpty]
  · have hnonzero : algebraMap R L f.leadingCoeff ≠ 0 := by
      rw [← hr.leadingCoeff_map hdeg]
      exact leadingCoeff_ne_zero.mpr hzero
    have hpdeg : (∏ i, (X - C (r i))).natDegree = f.natDegree := by simp
    rw [← qDiscr_map_map q (algebraMap R L) (hr.natDegree_map hdeg),
      hr.map_eq_C_mul_prod_X_sub_C hdeg,
      qDiscr_C_mul (algebraMap R L q) _ hnonzero _, hpdeg, qDiscr_prod_X_sub_C]

/-- Laurent field form of the root-product formula when `q ≠ 0`:
`algebraMap K L (f.qDiscr q)` factors `algebraMap K L q ^ (n * (n - 1) / 2)` times
`∏ i < j, (r i ^ 2 + r j ^ 2 - (q + q⁻¹) * (r i * r j))`. -/
theorem qDiscr_eq_q_pow_prod_field {K L : Type*} [Field K] [Field L] [Algebra K L]
    {q : K} (hq : q ≠ 0) {f : K[X]} {r : Fin f.natDegree → L}
    (hr : IsRootEnumeration f r) :
    algebraMap K L (f.qDiscr q) =
      algebraMap K L f.leadingCoeff ^ (2 * f.natDegree - 2) *
        algebraMap K L q ^ (f.natDegree * (f.natDegree - 1) / 2) *
        ∏ i, ∏ j ∈ Finset.Ioi i,
          (r i ^ 2 + r j ^ 2 - (algebraMap K L q + (algebraMap K L q)⁻¹) * (r i * r j)) := by
  have hqL : algebraMap K L q ≠ 0 := by simpa using hq
  rw [qDiscr_eq_prod_roots q hr]
  have hpair : ∀ i : Fin f.natDegree, ∀ j ∈ Finset.Ioi i,
      (r i - algebraMap K L q * r j) * (algebraMap K L q * r i - r j) =
        algebraMap K L q *
          (r i ^ 2 + r j ^ 2 - (algebraMap K L q + (algebraMap K L q)⁻¹) * (r i * r j)) := by
    intro i j _
    field_simp [hqL]
    ring
  rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl (hpair i)]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
    sum_card_Ioi_eq]
  ring

/-- Square-root field form of the root-product formula when `q ≠ 0` and `u ^ 2 = algebraMap K L q`.
-/
theorem qDiscr_eq_pow_prod_sqrt_field {K L : Type*} [Field K] [Field L] [Algebra K L]
    {q : K} (hq : q ≠ 0) {u : L} (hu : u ^ 2 = algebraMap K L q)
    {f : K[X]} {r : Fin f.natDegree → L} (hr : IsRootEnumeration f r) :
    algebraMap K L (f.qDiscr q) =
      algebraMap K L f.leadingCoeff ^ (2 * f.natDegree - 2) *
        u ^ (f.natDegree * (f.natDegree - 1)) *
        ∏ i, ∏ j ∈ Finset.Ioi i, (u⁻¹ * r i - u * r j) * (u * r i - u⁻¹ * r j) := by
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hu
    exact hq ((algebraMap K L).injective (by simpa using hu.symm))
  rw [qDiscr_eq_q_pow_prod_field hq hr, ← hu]
  have hdvd : 2 ∣ f.natDegree * (f.natDegree - 1) := by
    obtain ⟨k, hk⟩ := Nat.even_mul_pred_self f.natDegree
    exact ⟨k, by omega⟩
  rw [← pow_mul, Nat.mul_div_cancel' hdvd]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  field_simp [hu0]
  ring

/-- **Root-ratio vanishing criterion for $q$-discriminants.** Over fields `K` and `L`, for a
nonzero polynomial `f : K[X]` with root enumeration `r : Fin f.natDegree → L`,
`algebraMap K L (f.qDiscr q) = 0` holds if and only if there exist distinct indices `i ≠ j` with
`r i = algebraMap K L q * r j`. This includes the boundary values `q = 0` and `q = 1`. -/
theorem qDiscr_eq_zero_iff_exists_root_ratio {K L : Type*} [Field K] [Field L] [Algebra K L]
    (q : K) {f : K[X]} (hf0 : f ≠ 0) {r : Fin f.natDegree → L}
    (hr : IsRootEnumeration f r) :
    algebraMap K L (f.qDiscr q) = 0 ↔
      ∃ i j : Fin f.natDegree, i ≠ j ∧ r i = algebraMap K L q * r j := by
  have hlc : algebraMap K L f.leadingCoeff ^ (2 * f.natDegree - 2) ≠ 0 :=
    pow_ne_zero _ (by simp [leadingCoeff_ne_zero.mpr hf0])
  rw [qDiscr_eq_prod_roots q hr, mul_eq_zero, or_iff_right hlc, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, _, hj⟩
    rw [Finset.prod_eq_zero_iff] at hj
    rcases hj with ⟨j, hij, hfac⟩
    have hlt : i < j := Finset.mem_Ioi.mp hij
    rw [mul_eq_zero, sub_eq_zero, sub_eq_zero] at hfac
    rcases hfac with h1 | h2
    · exact ⟨i, j, hlt.ne, h1⟩
    · exact ⟨j, i, hlt.ne.symm, h2.symm⟩
  · rintro ⟨i, j, hij, hratio⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, Finset.mem_univ i, Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt)
        (by rw [hratio, sub_self, zero_mul])⟩
    · exact ⟨j, Finset.mem_univ j, Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt)
        (by rw [hratio, sub_self, mul_zero])⟩

/-- Base-field equivalence form of `Polynomial.qDiscr_eq_zero_iff_exists_root_ratio`. -/
theorem qDiscr_eq_zero_iff_exists_root_ratio' {K L : Type*} [Field K] [Field L] [Algebra K L]
    (q : K) {f : K[X]} (hf0 : f ≠ 0) {r : Fin f.natDegree → L}
    (hr : IsRootEnumeration f r) :
    f.qDiscr q = 0 ↔ ∃ i j : Fin f.natDegree, i ≠ j ∧ r i = algebraMap K L q * r j := by
  rw [← qDiscr_eq_zero_iff_exists_root_ratio q hf0 hr]
  exact ⟨fun h ↦ by simp [h], fun h ↦ (algebraMap K L).injective (by simpa using h)⟩

end QDiscrRootProduct

/-! ### Section 3: Coprime Binomial Resultants and Trinomial $q$-Discriminants -/

section QDiscrTrinomial

private lemma neg_one_pow_coprime_mul {R : Type*} [CommRing R] {m n : ℕ} (hcop : Nat.Coprime m n) :
    (-1 : R) ^ (m * n) = -(-1 : R) ^ (m + n) := by
  rcases Nat.even_or_odd m with hm2 | hm2 <;> rcases Nat.even_or_odd n with hn2 | hn2
  · exact absurd hcop (Nat.not_coprime_of_dvd_of_dvd (by decide) hm2.two_dvd hn2.two_dvd)
  · simp [hm2.neg_one_pow, hn2.neg_one_pow, pow_add, pow_mul]
  · simp [hm2.neg_one_pow, hn2.neg_one_pow, pow_add, pow_mul]
  · simp [hm2.neg_one_pow, hn2.neg_one_pow, pow_add, pow_mul]

private lemma neg_one_pow_sq_mul {R : Type*} [CommRing R] (n : ℕ) :
    (-1 : R) ^ (n * n) = (-1 : R) ^ n := by
  rcases Nat.even_or_odd n with hn | hn <;> simp [hn.neg_one_pow, pow_mul]

private lemma resultant_binomial_coprime_step {F : Type*} [Field F] {m n : ℕ}
    (hn : 1 ≤ n) (hnm : n < m) {a b c d : F} (ha : a ≠ 0)
    (ih : (C (-(c * b / a)) * X ^ (m - n) + C d).resultant (C a * X ^ n + C b) (m - n) n =
      (-(c * b / a)) ^ n * b ^ (m - n) - (-1) ^ ((m - n) + n) * a ^ (m - n) * d ^ n) :
    (C c * X ^ m + C d).resultant (C a * X ^ n + C b) m n =
      c ^ n * b ^ m - (-1) ^ (m + n) * a ^ m * d ^ n := by
  let m' := m - n
  let f : F[X] := C c * X ^ m + C d
  let g : F[X] := C a * X ^ n + C b
  let p : F[X] := -(C (c / a) * X ^ m')
  have hpdeg : p.natDegree + n ≤ m := by
    have hle : p.natDegree ≤ m' := by
      dsimp [p]
      rw [natDegree_neg]
      exact natDegree_C_mul_X_pow_le _ _
    omega
  have hgdeg : g.natDegree ≤ n :=
    (natDegree_add_le (C a * X ^ n) (C b)).trans
      (max_le (natDegree_C_mul_X_pow_le a n) ((natDegree_C b).trans_le (Nat.zero_le n)))
  have hfp : f + g * p = C (-(c * b / a)) * X ^ m' + C d := by
    have hX : (X : F[X]) ^ m = X ^ n * X ^ m' := by
      rw [← pow_add, add_comm n m', Nat.sub_add_cancel hnm.le]
    calc
      f + g * p
        = (C c * (X ^ n * X ^ m') + C d) -
            (C a * X ^ n + C b) * (C (c / a) * X ^ m') := by
            simp only [f, g, p, hX, mul_neg]
            ring
      _ = C (c - a * (c / a)) * (X ^ n * X ^ m') + C (-(b * (c / a))) * X ^ m' + C d := by
          simp only [C_sub, C_neg, C_mul]
          ring
      _ = C (-(c * b / a)) * X ^ m' + C d := by
          rw [mul_div_cancel₀ _ ha, sub_self, C_0, zero_mul, zero_add,
            show -(b * (c / a)) = -(c * b / a) by ring]
  have hf'deg : (C (-(c * b / a)) * X ^ m' + C d).natDegree ≤ m' :=
    (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le (-(c * b / a)) m') (by simp))
  have hgcoeff : g.coeff n = a := by
    simp [g, coeff_X_pow, coeff_C, show n ≠ 0 by omega]
  have hstep : f.resultant g m n =
      (-1 : F) ^ (n * n) * a ^ n *
        (C (-(c * b / a)) * X ^ m' + C d).resultant g m' n := by
    rw [← resultant_add_mul_left f g p m n hpdeg hgdeg, hfp,
      show m = m' + n from (Nat.sub_add_cancel hnm.le).symm,
      resultant_add_left_deg _ _ _ _ _ hf'deg, hgcoeff]
  rw [hstep, ih]
  have hsqn : (-1 : F) ^ (n * n) * (-1 : F) ^ n = 1 := by
    rw [neg_one_pow_sq_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hparity : (-1 : F) ^ (n * n) * (-1 : F) ^ (m' + n) = (-1 : F) ^ (m + n) := by
    rw [neg_one_pow_sq_mul, show m' + n = m from Nat.sub_add_cancel hnm.le, ← pow_add, add_comm n m]
  calc
    (-1 : F) ^ (n * n) * a ^ n *
        ((-(c * b / a)) ^ n * b ^ m' - (-1) ^ (m' + n) * a ^ m' * d ^ n)
      = (-1 : F) ^ (n * n) * (-1 : F) ^ n * c ^ n * (a ^ n / a ^ n) * (b ^ n * b ^ m') -
          ((-1 : F) ^ (n * n) * (-1 : F) ^ (m' + n)) * (a ^ n * a ^ m') * d ^ n := by
          rw [neg_eq_neg_one_mul (c * b / a), mul_pow, div_pow]
          ring
    _ = 1 * c ^ n * 1 * b ^ m - (-1) ^ (m + n) * a ^ m * d ^ n := by
          rw [hsqn, hparity, div_self (pow_ne_zero n ha), ← pow_add, ← pow_add, add_comm n m',
            Nat.sub_add_cancel hnm.le]
    _ = c ^ n * b ^ m - (-1) ^ (m + n) * a ^ m * d ^ n := by ring

private lemma resultant_binomial_coprime_field {F : Type*} [Field F] :
    ∀ N m n : ℕ, m + n = N → 1 ≤ m → 1 ≤ n → Nat.Coprime m n →
      ∀ a b c d : F, a ≠ 0 → c ≠ 0 →
        (C c * X ^ m + C d).resultant (C a * X ^ n + C b) m n =
          c ^ n * b ^ m - (-1) ^ (m + n) * a ^ m * d ^ n := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro m n hN hm hn hcop a b c d ha hc
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · rw [resultant_comm]
      have hsub_eq :
          (C a * X ^ n + C b).resultant (C c * X ^ m + C d) n m =
            a ^ m * d ^ n - (-1) ^ (n + m) * c ^ n * b ^ m := by
        by_cases hd : d = 0
        · subst hd
          have hgdeg : (C a * X ^ n + C b).natDegree ≤ n :=
            (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le a n) (by simp))
          have hg0 : (C a * X ^ n + C b).coeff 0 = b := by
            simp [coeff_X_pow, coeff_C, show (0 : ℕ) ≠ n by omega]
          rw [C_0, add_zero, resultant_C_mul_right, resultant_X_pow_right _ _ _ hgdeg, hg0,
            neg_one_pow_coprime_mul hcop.symm, zero_pow (by omega), mul_zero, zero_sub]
          ring
        · have hm' : 1 ≤ n - m := by omega
          have hlt : (n - m) + m < N := by omega
          have hcop' : Nat.Coprime (n - m) m := by
            have hadd : Nat.Coprime ((n - m) + m) m := by
              rw [Nat.sub_add_cancel hmn.le]
              exact hcop.symm
            exact Nat.coprime_add_self_left.mp hadd
          have hc' : -(a * d / c) ≠ 0 := by simp [ha, hd, hc]
          exact resultant_binomial_coprime_step hm hmn hc
            (ih ((n - m) + m) hlt (n - m) m rfl hm' hm hcop' c d (-(a * d / c)) b hc hc')
      rw [hsub_eq]
      have hsign1 : (-1 : F) ^ (m * n) = -(-1 : F) ^ (m + n) := neg_one_pow_coprime_mul hcop
      have hsign2 : (-1 : F) ^ (m * n) * (-1 : F) ^ (n + m) = -1 := by
        rw [add_comm n m, hsign1]
        have hsq : ((-1 : F) ^ (m + n)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        linear_combination -hsq
      calc
        (-1 : F) ^ (m * n) * (a ^ m * d ^ n - (-1) ^ (n + m) * c ^ n * b ^ m)
          = (-1 : F) ^ (m * n) * a ^ m * d ^ n -
              ((-1 : F) ^ (m * n) * (-1 : F) ^ (n + m)) * c ^ n * b ^ m := by ring
        _ = (-(-1 : F) ^ (m + n)) * a ^ m * d ^ n - (-1) * c ^ n * b ^ m := by
            rw [hsign2, hsign1]
        _ = c ^ n * b ^ m - (-1) ^ (m + n) * a ^ m * d ^ n := by ring
    · have hm1 : m = 1 := by simpa [Nat.Coprime] using hcop
      subst hm1
      have hf : C c * X ^ 1 + C d = C c * (X - C (-d / c)) := by
        rw [pow_one, mul_sub, ← C_mul, neg_div, mul_neg, mul_div_cancel₀ _ hc, C_neg,
          sub_neg_eq_add]
      have hgdeg : (C a * X ^ 1 + C b).natDegree ≤ 1 := by compute_degree!
      rw [hf, resultant_C_mul_left, resultant_X_sub_C_left _ _ _ hgdeg]
      simp only [pow_one, eval_add, eval_mul, eval_C, eval_X]
      field_simp [hc]
      ring
    · by_cases hb : b = 0
      · subst hb
        have hfdeg : (C c * X ^ m + C d).natDegree ≤ m :=
          (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le c m) (by simp))
        have hf0 : (C c * X ^ m + C d).coeff 0 = d := by
          simp [coeff_X_pow, coeff_C, show (0 : ℕ) ≠ m by omega]
        rw [C_0, add_zero, resultant_C_mul_right, resultant_X_pow_right _ _ _ hfdeg, hf0,
          neg_one_pow_coprime_mul hcop, zero_pow (by omega), mul_zero, zero_sub]
        ring
      · have hm' : 1 ≤ m - n := by omega
        have hlt : (m - n) + n < N := by omega
        have hcop' : Nat.Coprime (m - n) n := by
          have hadd : Nat.Coprime ((m - n) + n) n := by rwa [Nat.sub_add_cancel hnm.le]
          exact Nat.coprime_add_self_left.mp hadd
        have hc' : -(c * b / a) ≠ 0 := by simp [hc, hb, ha]
        exact resultant_binomial_coprime_step hn hnm ha
          (ih ((m - n) + n) hlt (m - n) n rfl hm' hn hcop' a b (-(c * b / a)) d ha hc')

/-- **Universal coprime binomial resultant formula.** Over any commutative ring `R`, for coprime
exponents `m, n ≥ 1`,
`(C c * X ^ m + C d).resultant (C a * X ^ n + C b) m n = c ^ n * b ^ m - (-1) ^ (m + n) * a ^ m *
d ^ n`. -/
theorem resultant_binomial_coprime {R : Type*} [CommRing R] (a b c d : R) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    (C c * X ^ m + C d).resultant (C a * X ^ n + C b) m n =
      c ^ n * b ^ m - (-1) ^ (m + n) * a ^ m * d ^ n := by
  let aM : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
  let bM : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
  let cM : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
  let dM : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
  let K := FractionRing (MvPolynomial (Fin 4) ℤ)
  let ι : MvPolynomial (Fin 4) ℤ →+* K := algebraMap _ _
  have hinj : Function.Injective ι := FaithfulSMul.algebraMap_injective _ K
  have haK : ι aM ≠ 0 := (map_ne_zero_iff ι hinj).mpr (MvPolynomial.X_ne_zero 0)
  have hcK : ι cM ≠ 0 := (map_ne_zero_iff ι hinj).mpr (MvPolynomial.X_ne_zero 2)
  have hK := resultant_binomial_coprime_field (m + n) m n rfl hm hn hcop
    (ι aM) (ι bM) (ι cM) (ι dM) haK hcK
  have hmapfι : (C cM * X ^ m + C dM).map ι = C (ι cM) * X ^ m + C (ι dM) := by simp
  have hmapgι : (C aM * X ^ n + C bM).map ι = C (ι aM) * X ^ n + C (ι bM) := by simp
  have hM : (C cM * X ^ m + C dM).resultant (C aM * X ^ n + C bM) m n =
      cM ^ n * bM ^ m - (-1) ^ (m + n) * aM ^ m * dM ^ n := by
    apply hinj
    rw [← resultant_map_map, hmapfι, hmapgι, hK]
    simp
  let φ : MvPolynomial (Fin 4) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b, c, d]
  have haφ : φ aM = a := MvPolynomial.eval₂Hom_X' _ _ _
  have hbφ : φ bM = b := MvPolynomial.eval₂Hom_X' _ _ _
  have hcφ : φ cM = c := MvPolynomial.eval₂Hom_X' _ _ _
  have hdφ : φ dM = d := MvPolynomial.eval₂Hom_X' _ _ _
  have hmapfφ : (C cM * X ^ m + C dM).map φ = C c * X ^ m + C d := by
    simp [hcφ, hdφ]
  have hmapgφ : (C aM * X ^ n + C bM).map φ = C a * X ^ n + C b := by
    simp [haφ, hbφ]
  have hres := congrArg φ hM
  rw [← resultant_map_map, hmapfφ, hmapgφ] at hres
  rw [hres]
  simp [haφ, hbφ, hcφ, hdφ]

private lemma trinomial_rhs_eq_one_sub_pow_mul {R : Type*} [CommRing R] (q A B : R)
    {k l : ℕ} (hlk : l ≤ k) :
    (q ^ k - 1) ^ k * A ^ l - B ^ k * (1 - q ^ l) ^ l * (q ^ l - q ^ k) ^ (k - l) =
      (1 - q) ^ k * ((-1) ^ k * QAnalogue.qInt q k ^ k * A ^ l -
        B ^ k * q ^ (l * (k - l)) * QAnalogue.qInt q l ^ l *
          QAnalogue.qInt q (k - l) ^ (k - l)) := by
  have h1 : q ^ k - 1 = -(1 - q) * QAnalogue.qInt q k := by
    rw [neg_mul, QAnalogue.one_sub_mul_qInt]
    ring
  have h2 : 1 - q ^ l = (1 - q) * QAnalogue.qInt q l := (QAnalogue.one_sub_mul_qInt q l).symm
  have h3 : q ^ l - q ^ k = q ^ l * ((1 - q) * QAnalogue.qInt q (k - l)) := by
    rw [QAnalogue.one_sub_mul_qInt, mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hlk]
  rw [h1, h2, h3, mul_pow, neg_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]
  have hexp : (1 - q) ^ l * (1 - q) ^ (k - l) = (1 - q) ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hlk]
  calc
    (-1) ^ k * (1 - q) ^ k * QAnalogue.qInt q k ^ k * A ^ l -
        B ^ k * ((1 - q) ^ l * QAnalogue.qInt q l ^ l) *
          (q ^ (l * (k - l)) * ((1 - q) ^ (k - l) * QAnalogue.qInt q (k - l) ^ (k - l)))
      = (1 - q) ^ k * ((-1) ^ k * QAnalogue.qInt q k ^ k * A ^ l) -
          ((1 - q) ^ l * (1 - q) ^ (k - l)) *
            (B ^ k * q ^ (l * (k - l)) * QAnalogue.qInt q l ^ l *
              QAnalogue.qInt q (k - l) ^ (k - l)) := by ring
    _ = (1 - q) ^ k * ((-1) ^ k * QAnalogue.qInt q k ^ k * A ^ l -
          B ^ k * q ^ (l * (k - l)) * QAnalogue.qInt q l ^ l *
            QAnalogue.qInt q (k - l) ^ (k - l)) := by
        rw [hexp, mul_sub]

private lemma trinomial_mvPoly_identities {k l : ℕ} (hl : 1 ≤ l) (hlk : l < k)
    (hcop : Nat.Coprime k l) :
    let qM : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
    let AM : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
    let BM : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
    let fM : (MvPolynomial (Fin 3) ℤ)[X] := C AM * X ^ k + C BM * X ^ l + 1
    (1 - qM) ^ k * fM.resultant (QAnalogue.polyQDeriv qM fM) k (k - 1) =
        (-1) ^ k * AM ^ (k - l) * ((qM ^ k - 1) ^ k * AM ^ l -
          BM ^ k * (1 - qM ^ l) ^ l * (qM ^ l - qM ^ k) ^ (k - l)) ∧
      fM.qDiscr qM =
        (-1) ^ (k * (k + 1) / 2) * AM ^ (k - l - 1) *
          ((-1) ^ k * QAnalogue.qInt qM k ^ k * AM ^ l -
            BM ^ k * qM ^ (l * (k - l)) * QAnalogue.qInt qM l ^ l *
              QAnalogue.qInt qM (k - l) ^ (k - l)) := by
  intro qM AM BM fM
  have h1q : (1 - qM) ≠ 0 := by
    intro h0
    have h0' := congrArg (MvPolynomial.eval 0) h0
    simp [qM] at h0'
  have hAM : AM ≠ 0 := MvPolynomial.X_ne_zero _
  have hqIntk : QAnalogue.qInt qM k ≠ 0 := by
    intro h0
    have h0' := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) h0
    have hmap : MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (QAnalogue.qInt qM k) = (k : ℤ) := by
      simp [QAnalogue.qInt_def, qM]
    rw [hmap, map_zero] at h0'
    omega
  have hfM_coeff_k : fM.coeff k = AM := by
    simp [fM, coeff_X_pow, coeff_one, hlk.ne.symm, show k ≠ 0 by omega]
  have hfM_coeff_0 : fM.coeff 0 = 1 := by
    simp [fM, coeff_X_pow, show (0 : ℕ) ≠ k by omega, show (0 : ℕ) ≠ l by omega]
  have hfM_deg : fM.natDegree = k := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [hfM_coeff_k]; exact hAM))
    dsimp [fM]
    compute_degree!
    exact hlk.le
  have hfM_lc : fM.leadingCoeff = AM := by rw [leadingCoeff, hfM_deg, hfM_coeff_k]
  have hderiv_coeff : (QAnalogue.polyQDeriv qM fM).coeff (k - 1) = AM * QAnalogue.qInt qM k := by
    rw [QAnalogue.coeff_polyQDeriv, Nat.sub_add_cancel (by omega), hfM_coeff_k]
  have hderiv_ne : QAnalogue.polyQDeriv qM fM ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hderiv_coeff
    exact mul_ne_zero hAM hqIntk hderiv_coeff.symm
  have hderiv_deg : (QAnalogue.polyQDeriv qM fM).natDegree = k - 1 := by
    refine le_antisymm ((polyQDeriv_natDegree_le qM fM).trans_eq (by rw [hfM_deg])) ?_
    exact le_natDegree_of_ne_zero (by rw [hderiv_coeff]; exact mul_ne_zero hAM hqIntk)
  have hway1 : fM.resultant (C (1 - qM) * (X * QAnalogue.polyQDeriv qM fM)) k k =
      (1 - qM) ^ k * (-1) ^ k * fM.resultant (QAnalogue.polyQDeriv qM fM) k (k - 1) := by
    have hXdeg : (X : (MvPolynomial (Fin 3) ℤ)[X]).natDegree = 1 := natDegree_X
    have hk_eq : k = (X : (MvPolynomial (Fin 3) ℤ)[X]).natDegree +
        (QAnalogue.polyQDeriv qM fM).natDegree := by
      rw [hXdeg, hderiv_deg]
      omega
    rw [resultant_C_mul_right]
    conv_lhs =>
      arg 2; arg 4
      rw [hk_eq]
    rw [resultant_mul_right fM X (QAnalogue.polyQDeriv qM fM) k hfM_deg.le, hXdeg, hderiv_deg,
      ← pow_one (X : (MvPolynomial (Fin 3) ℤ)[X]),
      resultant_X_pow_right fM k 1 hfM_deg.le, hfM_coeff_0]
    ring
  have hdiff : C (1 - qM) * (X * QAnalogue.polyQDeriv qM fM) = fM - QAnalogue.polyQScale qM fM := by
    rw [← mul_assoc, QAnalogue.one_sub_mul_X_mul_polyQDeriv]
  let h₂ : (MvPolynomial (Fin 3) ℤ)[X] :=
    C (BM * (qM ^ k - qM ^ l)) * X ^ l + C (qM ^ k - 1)
  have hscale_sub : -QAnalogue.polyQScale qM fM + fM * C (qM ^ k) = h₂ := by
    have hs : QAnalogue.polyQScale qM fM =
        C (AM * qM ^ k) * X ^ k + C (BM * qM ^ l) * X ^ l + 1 := by
      simp only [fM, map_add, map_mul, map_pow, map_one, QAnalogue.polyQScale_C,
        QAnalogue.polyQScale_X, mul_pow]
      rw [← C_pow, ← C_pow]
      ring
    rw [hs]
    simp only [fM, h₂, C_mul, C_sub, C_pow, C_1]
    ring
  have h₂_deg : h₂.natDegree ≤ l := by
    dsimp [h₂]
    compute_degree!
  have hway2_a : fM.resultant (C (1 - qM) * (X * QAnalogue.polyQDeriv qM fM)) k k =
      AM ^ (k - l) * fM.resultant h₂ k l := by
    rw [hdiff]
    have h1 : fM.resultant (fM - QAnalogue.polyQScale qM fM) k k =
        fM.resultant (-QAnalogue.polyQScale qM fM) k k := by
      have hp0 : (-C (1 : MvPolynomial (Fin 3) ℤ)).natDegree + k ≤ k := by simp
      have hr := resultant_add_mul_right fM (fM - QAnalogue.polyQScale qM fM) (-C 1) k k hp0
        hfM_deg.le
      have heq : fM - QAnalogue.polyQScale qM fM + fM * (-C 1) = -QAnalogue.polyQScale qM fM := by
        simp only [C_1]
        ring
      rw [heq] at hr
      exact hr.symm
    have h2 : fM.resultant (-QAnalogue.polyQScale qM fM) k k = fM.resultant h₂ k k := by
      have hp1 : (C (qM ^ k)).natDegree + k ≤ k := by simp
      have hr := resultant_add_mul_right fM (-QAnalogue.polyQScale qM fM) (C (qM ^ k)) k k hp1
        hfM_deg.le
      rw [hscale_sub] at hr
      exact hr.symm
    rw [h1, h2]
    conv_lhs =>
      arg 4
      rw [show k = l + (k - l) by omega]
    rw [resultant_add_right_deg fM h₂ k l (k - l) h₂_deg, hfM_coeff_k]
  let u : MvPolynomial (Fin 3) ℤ := qM ^ k - qM ^ l
  have hu : u ≠ 0 := by
    intro h0
    have h0' := congrArg (MvPolynomial.eval (fun _ ↦ (2 : ℤ))) h0
    have hmap : MvPolynomial.eval (fun _ ↦ (2 : ℤ)) u = (2 : ℤ) ^ k - (2 : ℤ) ^ l := by
      simp [u, qM]
    rw [hmap, map_zero, sub_eq_zero] at h0'
    have hlt2 : (2 : ℤ) ^ l < (2 : ℤ) ^ k := pow_lt_pow_right₀ (by decide) hlk
    omega
  have hCu_f : C u * fM + h₂ * (-C 1) = C (AM * u) * X ^ k + C (1 - qM ^ l) := by
    simp only [fM, h₂, u, C_mul, C_sub, C_pow, C_1]
    ring
  have hres_kl : fM.resultant h₂ k l =
      (qM ^ k - 1) ^ k * AM ^ l - BM ^ k * (1 - qM ^ l) ^ l * (qM ^ l - qM ^ k) ^ (k - l) := by
    have hCmul : u ^ l * fM.resultant h₂ k l =
        u ^ l * ((qM ^ k - 1) ^ k * AM ^ l -
          BM ^ k * (1 - qM ^ l) ^ l * (qM ^ l - qM ^ k) ^ (k - l)) := by
      have hleft : (C u * fM).resultant h₂ k l = u ^ l * fM.resultant h₂ k l :=
        resultant_C_mul_left fM h₂ k l u
      have hp0 : (-C (1 : MvPolynomial (Fin 3) ℤ)).natDegree + l ≤ k := by simp; omega
      have hsub := resultant_add_mul_left (C u * fM) h₂ (-C 1) k l hp0 h₂_deg
      rw [hCu_f] at hsub
      have hbin := resultant_binomial_coprime (BM * u) (qM ^ k - 1) (AM * u) (1 - qM ^ l)
        (by omega) hl hcop
      have hu_fact : u ^ k = u ^ l * u ^ (k - l) := by
        rw [← pow_add, Nat.add_sub_of_le hlk.le]
      have hu_neg : (-1 : MvPolynomial (Fin 3) ℤ) ^ (k + l) * u ^ (k - l) =
          (qM ^ l - qM ^ k) ^ (k - l) := by
        rw [show u = (-1 : MvPolynomial (Fin 3) ℤ) * (qM ^ l - qM ^ k) by simp [u], mul_pow,
          ← mul_assoc, ← pow_add, show k + l + (k - l) = 2 * k by omega, pow_mul, neg_one_sq,
          one_pow, one_mul]
      rw [← hleft, ← hsub]
      change (C (AM * u) * X ^ k + C (1 - qM ^ l)).resultant
          (C (BM * (qM ^ k - qM ^ l)) * X ^ l + C (qM ^ k - 1)) k l = _
      rw [show qM ^ k - qM ^ l = u from rfl, hbin, mul_pow, mul_pow, hu_fact]
      calc
        AM ^ l * u ^ l * (qM ^ k - 1) ^ k -
            (-1) ^ (k + l) * (BM ^ k * (u ^ l * u ^ (k - l))) * (1 - qM ^ l) ^ l
          = u ^ l * ((qM ^ k - 1) ^ k * AM ^ l -
              BM ^ k * (1 - qM ^ l) ^ l * ((-1) ^ (k + l) * u ^ (k - l))) := by ring
        _ = u ^ l * ((qM ^ k - 1) ^ k * AM ^ l -
              BM ^ k * (1 - qM ^ l) ^ l * (qM ^ l - qM ^ k) ^ (k - l)) := by rw [hu_neg]
    exact mul_left_cancel₀ (pow_ne_zero l hu) hCmul
  have hres_M : (1 - qM) ^ k * fM.resultant (QAnalogue.polyQDeriv qM fM) k (k - 1) =
      (-1) ^ k * AM ^ (k - l) * ((qM ^ k - 1) ^ k * AM ^ l -
        BM ^ k * (1 - qM ^ l) ^ l * (qM ^ l - qM ^ k) ^ (k - l)) := by
    have hcomb := hway1.symm.trans hway2_a
    rw [hres_kl] at hcomb
    have hsqk : ((-1 : MvPolynomial (Fin 3) ℤ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc
      (1 - qM) ^ k * fM.resultant (QAnalogue.polyQDeriv qM fM) k (k - 1)
        = ((-1 : MvPolynomial (Fin 3) ℤ) ^ k) ^ 2 *
            ((1 - qM) ^ k * fM.resultant (QAnalogue.polyQDeriv qM fM) k (k - 1)) := by
            rw [hsqk, one_mul]
      _ = (-1) ^ k * ((1 - qM) ^ k * (-1) ^ k *
            fM.resultant (QAnalogue.polyQDeriv qM fM) k (k - 1)) := by ring
      _ = (-1) ^ k * (AM ^ (k - l) * ((qM ^ k - 1) ^ k * AM ^ l -
            BM ^ k * (1 - qM ^ l) ^ l * (qM ^ l - qM ^ k) ^ (k - l))) := by rw [hcomb]
      _ = (-1) ^ k * AM ^ (k - l) * ((qM ^ k - 1) ^ k * AM ^ l -
            BM ^ k * (1 - qM ^ l) ^ l * (qM ^ l - qM ^ k) ^ (k - l)) := by ring
  refine ⟨hres_M, ?_⟩
  have hpos : 0 < fM.degree := natDegree_pos_iff_degree_pos.mp (by rw [hfM_deg]; omega)
  have hqd := resultant_polyQDeriv qM hpos
  rw [hfM_deg, hfM_lc] at hqd
  rw [hqd] at hres_M
  have hk_sum : k + k * (k - 1) / 2 = k * (k + 1) / 2 := by
    obtain ⟨t, ht⟩ := Nat.even_mul_pred_self k
    have ht1 : k * (k - 1) / 2 = t := by omega
    have ht2 : k * (k + 1) / 2 = k + t := by
      have : k * (k + 1) = k * (k - 1) + 2 * k := by
        cases k with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; ring
      omega
    omega
  have hsign : (-1 : MvPolynomial (Fin 3) ℤ) ^ (k * (k - 1) / 2) * (-1) ^ k =
      (-1) ^ (k * (k + 1) / 2) := by
    rw [← pow_add, add_comm _ k, hk_sum]
  have hsq_half : ((-1 : MvPolynomial (Fin 3) ℤ) ^ (k * (k - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hAM_pow : AM ^ (k - l) = AM * AM ^ (k - l - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  let rhsQInt : MvPolynomial (Fin 3) ℤ :=
    (-1) ^ k * QAnalogue.qInt qM k ^ k * AM ^ l -
      BM ^ k * qM ^ (l * (k - l)) * QAnalogue.qInt qM l ^ l *
        QAnalogue.qInt qM (k - l) ^ (k - l)
  have h1q_discr : (1 - qM) ^ k * (AM * fM.qDiscr qM) =
      (1 - qM) ^ k * (AM * ((-1) ^ (k * (k + 1) / 2) * AM ^ (k - l - 1) * rhsQInt)) := by
    calc
      (1 - qM) ^ k * (AM * fM.qDiscr qM)
        = ((-1 : MvPolynomial (Fin 3) ℤ) ^ (k * (k - 1) / 2)) ^ 2 *
            ((1 - qM) ^ k * (AM * fM.qDiscr qM)) := by rw [hsq_half, one_mul]
      _ = (-1) ^ (k * (k - 1) / 2) * ((1 - qM) ^ k *
            ((-1) ^ (k * (k - 1) / 2) * AM * fM.qDiscr qM)) := by ring
      _ = (-1) ^ (k * (k - 1) / 2) * ((-1) ^ k * AM ^ (k - l) *
            ((qM ^ k - 1) ^ k * AM ^ l -
              BM ^ k * (1 - qM ^ l) ^ l * (qM ^ l - qM ^ k) ^ (k - l))) := by rw [hres_M]
      _ = ((-1) ^ (k * (k - 1) / 2) * (-1) ^ k) * AM ^ (k - l) *
            ((1 - qM) ^ k * rhsQInt) := by
            rw [trinomial_rhs_eq_one_sub_pow_mul qM AM BM hlk.le]
            ring
      _ = (-1) ^ (k * (k + 1) / 2) * (AM * AM ^ (k - l - 1)) * ((1 - qM) ^ k * rhsQInt) := by
            rw [hsign, hAM_pow]
      _ = (1 - qM) ^ k * (AM * ((-1) ^ (k * (k + 1) / 2) * AM ^ (k - l - 1) * rhsQInt)) := by
            ring
  exact mul_left_cancel₀ hAM (mul_left_cancel₀ (pow_ne_zero k h1q) h1q_discr)

/-- Resultant identity for a trinomial `C A * X ^ k + C B * X ^ l + 1` against its Jackson
$q$-derivative over any commutative ring `R`, requiring no degree-preservation or nonvanishing
hypotheses. -/
theorem resultant_trinomial_polyQDeriv {R : Type*} [CommRing R] (q A B : R) {k l : ℕ}
    (hl : 1 ≤ l) (hlk : l < k) (hcop : Nat.Coprime k l) :
    (1 - q) ^ k *
        (C A * X ^ k + C B * X ^ l + 1).resultant
          (QAnalogue.polyQDeriv q (C A * X ^ k + C B * X ^ l + 1)) k (k - 1) =
      (-1) ^ k * A ^ (k - l) *
        ((q ^ k - 1) ^ k * A ^ l - B ^ k * (1 - q ^ l) ^ l * (q ^ l - q ^ k) ^ (k - l)) := by
  let qM : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let AM : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let BM : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  let fM : (MvPolynomial (Fin 3) ℤ)[X] := C AM * X ^ k + C BM * X ^ l + 1
  have hM := (trinomial_mvPoly_identities hl hlk hcop).1
  let φ : MvPolynomial (Fin 3) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) ![q, A, B]
  have hqφ : φ (MvPolynomial.X 0) = q := MvPolynomial.eval₂Hom_X' _ _ _
  have hAφ : φ (MvPolynomial.X 1) = A := MvPolynomial.eval₂Hom_X' _ _ _
  have hBφ : φ (MvPolynomial.X 2) = B := MvPolynomial.eval₂Hom_X' _ _ _
  have hmapf : fM.map φ = C A * X ^ k + C B * X ^ l + 1 := by
    simp [fM, AM, BM, hAφ, hBφ]
  have hmapd : (QAnalogue.polyQDeriv qM fM).map φ =
      QAnalogue.polyQDeriv q (C A * X ^ k + C B * X ^ l + 1) := by
    rw [← polyQDeriv_map, show φ qM = q from hqφ, hmapf]
  have hres := congrArg φ hM
  simp only [map_mul, map_sub, map_one, map_pow, map_neg] at hres
  rw [← resultant_map_map, hmapf, hmapd] at hres
  simpa only [hqφ, hAφ, hBφ] using hres

/-- **Division-free $q$-integer trinomial $q$-discriminant formula.** Over any commutative ring `R`,
for coprime `1 ≤ l < k` and `(C A * X ^ k + C B * X ^ l + 1).natDegree = k`:
`(C A * X ^ k + C B * X ^ l + 1).qDiscr q =
(-1) ^ (k * (k + 1) / 2) * A ^ (k - l - 1) * ((-1) ^ k * QAnalogue.qInt q k ^ k * A ^ l -
B ^ k * q ^ (l * (k - l)) * QAnalogue.qInt q l ^ l * QAnalogue.qInt q (k - l) ^ (k - l))`. -/
theorem qDiscr_trinomial_qInt {R : Type*} [CommRing R] (q A B : R) {k l : ℕ}
    (hl : 1 ≤ l) (hlk : l < k) (hcop : Nat.Coprime k l)
    (hdeg : (C A * X ^ k + C B * X ^ l + 1 : R[X]).natDegree = k) :
    (C A * X ^ k + C B * X ^ l + 1).qDiscr q =
      (-1) ^ (k * (k + 1) / 2) * A ^ (k - l - 1) *
        ((-1) ^ k * QAnalogue.qInt q k ^ k * A ^ l -
          B ^ k * q ^ (l * (k - l)) * QAnalogue.qInt q l ^ l *
            QAnalogue.qInt q (k - l) ^ (k - l)) := by
  let qM : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let AM : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let BM : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  let fM : (MvPolynomial (Fin 3) ℤ)[X] := C AM * X ^ k + C BM * X ^ l + 1
  have hAM : AM ≠ 0 := MvPolynomial.X_ne_zero _
  have hfM_coeff : fM.coeff k = AM := by
    simp [fM, coeff_X_pow, coeff_one, hlk.ne.symm, show k ≠ 0 by omega]
  have hfM_deg : fM.natDegree = k := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [hfM_coeff]; exact hAM))
    dsimp [fM]
    compute_degree!
    exact hlk.le
  have hM := (trinomial_mvPoly_identities hl hlk hcop).2
  let φ : MvPolynomial (Fin 3) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) ![q, A, B]
  have hqφ : φ (MvPolynomial.X 0) = q := MvPolynomial.eval₂Hom_X' _ _ _
  have hAφ : φ (MvPolynomial.X 1) = A := MvPolynomial.eval₂Hom_X' _ _ _
  have hBφ : φ (MvPolynomial.X 2) = B := MvPolynomial.eval₂Hom_X' _ _ _
  have hmapf : fM.map φ = C A * X ^ k + C B * X ^ l + 1 := by
    simp [fM, AM, BM, hAφ, hBφ]
  have hmap_deg : (fM.map φ).natDegree = fM.natDegree := by rw [hmapf, hdeg, hfM_deg]
  have key := qDiscr_map_map qM φ hmap_deg
  rw [hmapf, show φ qM = q from hqφ] at key
  rw [key, hM]
  simp only [map_mul, map_sub, map_pow, map_neg, map_one, QAnalogue.map_qInt, hqφ, hAφ, hBφ]

/-- **Repaired universal trinomial $q$-discriminant formula.** Over any commutative ring `R`, for
coprime `1 ≤ l < k` and `(C A * X ^ k + C B * X ^ l + 1).natDegree = k`:
`(1 - q) ^ k * (C A * X ^ k + C B * X ^ l + 1).qDiscr q =
(-1) ^ (k * (k + 1) / 2) * A ^ (k - l - 1) * ((q ^ k - 1) ^ k * A ^ l -
B ^ k * (1 - q ^ l) ^ l * (q ^ l - q ^ k) ^ (k - l))`. -/
theorem qDiscr_trinomial {R : Type*} [CommRing R] (q A B : R) {k l : ℕ}
    (hl : 1 ≤ l) (hlk : l < k) (hcop : Nat.Coprime k l)
    (hdeg : (C A * X ^ k + C B * X ^ l + 1 : R[X]).natDegree = k) :
    (1 - q) ^ k * (C A * X ^ k + C B * X ^ l + 1).qDiscr q =
      (-1) ^ (k * (k + 1) / 2) * A ^ (k - l - 1) *
        ((q ^ k - 1) ^ k * A ^ l - B ^ k * (1 - q ^ l) ^ l * (q ^ l - q ^ k) ^ (k - l)) := by
  rw [qDiscr_trinomial_qInt q A B hl hlk hcop hdeg, trinomial_rhs_eq_one_sub_pow_mul q A B hlk.le]
  ring

private lemma natDegree_trinomial_eq_of_ne_zero {R : Type*} [CommRing R] {A B : R} {k l : ℕ}
    (hl : 1 ≤ l) (hlk : l < k) (hA : A ≠ 0) :
    (C A * X ^ k + C B * X ^ l + 1 : R[X]).natDegree = k := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · compute_degree!
    exact hlk.le
  · simp [coeff_X_pow, coeff_one, hlk.ne.symm, show k ≠ 0 by omega, hA]

/-- Division-free $q$-integer trinomial $q$-discriminant formula assuming `A ≠ 0` over any
commutative ring `R`. -/
theorem qDiscr_trinomial_qInt_of_ne_zero {R : Type*} [CommRing R] (q A B : R) {k l : ℕ}
    (hl : 1 ≤ l) (hlk : l < k) (hcop : Nat.Coprime k l) (hA : A ≠ 0) :
    (C A * X ^ k + C B * X ^ l + 1).qDiscr q =
      (-1) ^ (k * (k + 1) / 2) * A ^ (k - l - 1) *
        ((-1) ^ k * QAnalogue.qInt q k ^ k * A ^ l -
          B ^ k * q ^ (l * (k - l)) * QAnalogue.qInt q l ^ l *
            QAnalogue.qInt q (k - l) ^ (k - l)) :=
  qDiscr_trinomial_qInt q A B hl hlk hcop (natDegree_trinomial_eq_of_ne_zero hl hlk hA)

/-- Universal trinomial $q$-discriminant formula assuming `A ≠ 0` over any commutative ring `R`. -/
theorem qDiscr_trinomial_of_ne_zero {R : Type*} [CommRing R] (q A B : R) {k l : ℕ}
    (hl : 1 ≤ l) (hlk : l < k) (hcop : Nat.Coprime k l) (hA : A ≠ 0) :
    (1 - q) ^ k * (C A * X ^ k + C B * X ^ l + 1).qDiscr q =
      (-1) ^ (k * (k + 1) / 2) * A ^ (k - l - 1) *
        ((q ^ k - 1) ^ k * A ^ l - B ^ k * (1 - q ^ l) ^ l * (q ^ l - q ^ k) ^ (k - l)) :=
  qDiscr_trinomial q A B hl hlk hcop (natDegree_trinomial_eq_of_ne_zero hl hlk hA)

/-- Field division form of the repaired trinomial $q$-discriminant formula when `A ≠ 0` and
`q ≠ 1`. -/
theorem qDiscr_trinomial_field {K : Type*} [Field K] (q A B : K) {k l : ℕ}
    (hl : 1 ≤ l) (hlk : l < k) (hcop : Nat.Coprime k l) (hA : A ≠ 0) (hq : q ≠ 1) :
    (C A * X ^ k + C B * X ^ l + 1).qDiscr q =
      (-1) ^ (k * (k + 1) / 2) * A ^ (k - l - 1) *
        ((q ^ k - 1) ^ k * A ^ l - B ^ k * (1 - q ^ l) ^ l * (q ^ l - q ^ k) ^ (k - l)) /
          (1 - q) ^ k := by
  have h1q : (1 - q) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hq.symm)
  rw [eq_div_iff h1q, mul_comm, qDiscr_trinomial_of_ne_zero q A B hl hlk hcop hA]

/-- Exact specialization of the trinomial $q$-discriminant formula at `l = 1` (`2 ≤ k`, `A ≠ 0`)
over any commutative ring `R` (without requiring `q ≠ 1`). -/
theorem qDiscr_trinomial_one_right {R : Type*} [CommRing R] (q A B : R) {k : ℕ}
    (hk : 2 ≤ k) (hA : A ≠ 0) :
    (C A * X ^ k + C B * X + 1).qDiscr q =
      (-1) ^ (k * (k + 1) / 2 + 1) * A ^ (k - 2) *
        (B ^ k * q ^ (k - 1) * QAnalogue.qInt q (k - 1) ^ (k - 1) +
          (-1) ^ (k - 1) * QAnalogue.qInt q k ^ k * A) := by
  have h := qDiscr_trinomial_qInt_of_ne_zero q A B le_rfl (by omega : 1 < k)
    (Nat.coprime_one_right k) hA
  rw [pow_one] at h
  rw [h]
  simp only [Nat.sub_sub, one_mul, pow_one, QAnalogue.qInt_one_right, mul_one,
    show 1 + 1 = 2 from rfl]
  have hpow_neg : -((-1 : R) ^ k) = (-1 : R) ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_lhs => rw [hk_eq, pow_succ]
    ring
  calc
    (-1 : R) ^ (k * (k + 1) / 2) * A ^ (k - 2) *
        ((-1) ^ k * QAnalogue.qInt q k ^ k * A -
          B ^ k * q ^ (k - 1) * QAnalogue.qInt q (k - 1) ^ (k - 1))
      = (-1) ^ (k * (k + 1) / 2 + 1) * A ^ (k - 2) *
          (B ^ k * q ^ (k - 1) * QAnalogue.qInt q (k - 1) ^ (k - 1) +
            (-((-1 : R) ^ k)) * QAnalogue.qInt q k ^ k * A) := by
          rw [pow_succ]
          ring
    _ = (-1) ^ (k * (k + 1) / 2 + 1) * A ^ (k - 2) *
          (B ^ k * q ^ (k - 1) * QAnalogue.qInt q (k - 1) ^ (k - 1) +
            (-1) ^ (k - 1) * QAnalogue.qInt q k ^ k * A) := by
          rw [hpow_neg]

/-- Concrete `(k, l) = (3, 2)` trinomial $q$-discriminant benchmark over any commutative ring `R`
with `A ≠ 0`. -/
theorem qDiscr_trinomial_three_two {R : Type*} [CommRing R] (q A B : R) (hA : A ≠ 0) :
    (C A * X ^ 3 + C B * X ^ 2 + 1).qDiscr q =
      -A ^ 2 * QAnalogue.qInt q 3 ^ 3 - B ^ 3 * q ^ 2 * QAnalogue.qInt q 2 ^ 2 := by
  have h := qDiscr_trinomial_qInt_of_ne_zero q A B (k := 3) (l := 2)
    (by decide) (by decide) (by decide) hA
  rw [h]
  norm_num
  ring

/-- Concrete `(k, l) = (4, 3)` trinomial $q$-discriminant benchmark over any commutative ring `R`
with `A ≠ 0`. -/
theorem qDiscr_trinomial_four_three {R : Type*} [CommRing R] (q A B : R) (hA : A ≠ 0) :
    (C A * X ^ 4 + C B * X ^ 3 + 1).qDiscr q =
      A ^ 3 * QAnalogue.qInt q 4 ^ 4 - B ^ 4 * q ^ 3 * QAnalogue.qInt q 3 ^ 3 := by
  have h := qDiscr_trinomial_qInt_of_ne_zero q A B (k := 4) (l := 3)
    (by decide) (by decide) (by decide) hA
  rw [h]
  norm_num
  ring

end QDiscrTrinomial

end Polynomial
