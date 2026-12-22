module

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.RingTheory.HabiroRing.QFallingFactorial
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-!
# $q$-Appell Polynomial Sequences, Umbral Group Structure, and Determinant Formulas

Reusable theory of characteristic-free and unit-factorial $q$-Appell polynomial sequences
over arbitrary commutative rings and fields, built on `QAnalogue.qInt`, `QAnalogue.qFactorial`,
`QAnalogue.qBinom`, and `QAnalogue.polyQDeriv`:

1. **Formal $q$-Appell differential characterization and polynomial expansion**:
   `Polynomial.IsQAppell` and `Polynomial.qAppellSeq`: a sequence $P_n \in R[X]$ is $q$-Appell
   if $P_0 = 1$ and $\partial_{q, X} P_{n + 1} = [n + 1]_q P_n$ for all $n \in \mathbb{N}$
   (characterizing `Polynomial.qAppellSeq q a` when $[m + 1]_q$ is regular for all $m$, and
   holding unconditionally for `qAppellSeq q a n = ∑ k ≤ n, qBinom q n k * a k * X ^ (n - k)`
   when `a 0 = 1`), together with its bridge to analytic `QCalculus.qDeriv` on `𝕜 → 𝕜`.
2. **Umbral composition, 2-iterated $q$-Appell sequences, and $q$-exponential generating series**:
   `Polynomial.qUmbralComp`, `Polynomial.iteratedQAppellSeq`, `PowerSeries.qExpSeries`,
   `PowerSeries.qAppellEgf`, and `Polynomial.NormalizedQAppell`: the umbral composition
   `(qAppellSeq q a) ∘_q (qAppellSeq q b)` agrees with `qAppellSeq q (qBinomConv q a b)` and
   corresponds to formal power series multiplication `qAppellEgf q a * qAppellEgf q b` whenever
   all $q$-factorials `[n]_q!` are invertible, turning normalized $q$-Appell sequences into an
   abelian group isomorphic to the multiplicative subgroup of $1$-constant power series.
3. **Universal determinant representation and inversion recurrences**:
   `Matrix.qAppellDetMatrix`, `Matrix.pow_mul_eq_det_qAppellDetMatrix`,
   `Matrix.iteratedQAppellSeq_eq_div_det`, `Matrix.qAppellSeq_eq_div_det`: characteristic-free
   and field/unit determinant representations, explicit reciprocal inversion formulas
   `Polynomial.qReciprocalSeq`, and non-vacuity / sharpness witnesses.

## Main declarations

* `Polynomial.IsQAppell`, `Polynomial.qAppellSeq`, `Polynomial.qUmbralComp`,
  `Polynomial.qBinomConv`, `Polynomial.qBinomConv_comm`, `Polynomial.qBinomConv_assoc`.
* `Polynomial.isQAppell_qAppellSeq`, `Polynomial.isQAppell_eq_qAppellSeq`,
  `Polynomial.qDeriv_eval_eq_eval_polyQDeriv`, `Polynomial.qDeriv_eval_qAppellSeq_succ`,
  `Polynomial.qUmbralComp_qAppellSeq`, `Polynomial.qUmbralComp_qAppellSeq_comm`,
  `Polynomial.qUmbralComp_qAppellSeq_assoc`.
* `Polynomial.iteratedQAppellSeq`, `Polynomial.iteratedQAppellSeq_eq_qUmbralComp`,
  `Polynomial.iteratedQAppellSeq_comm`, `Polynomial.iteratedQAppellSeq_eq_sum_polyQDeriv`.
* `PowerSeries.qExpSeries`, `PowerSeries.qAppellEgf`,
  `PowerSeries.qAppellEgf_mul_qAppellEgf`, `PowerSeries.qAppellEgf_mul_qExpSeries_X`,
  `PowerSeries.qAppellEgf_mul_qAppellEgf_mul_qExpSeries_X`,
  `PowerSeries.unitConstantSubmonoid`, `PowerSeries.normalizedQAppellMulEquiv`.
* `Polynomial.NormalizedQAppell`, `Polynomial.qReciprocalSeq`.
* `Matrix.qAppellDetMatrix`, `Matrix.pow_mul_eq_det_qAppellDetMatrix`,
  `Matrix.pow_mul_iteratedQAppellSeq_eq_det`, `Matrix.iteratedQAppellSeq_eq_div_det`,
  `Matrix.qAppellSeq_eq_div_det`.
* `Polynomial.exists_isQAppell_ne_qAppellSeq_of_not_regular`, `Polynomial.qAppellSeq_half_witness`.

## References

* Subuhi Khan, Mumtaz Riyasat, *Determinant approach to the 2-Iterated q-Appell and mixed type
  q-Appell polynomials*, arXiv:1606.04265 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace Polynomial

/-! ### $q$-Appell polynomial sequences and algebraic $q$-derivatives -/

section QAppellSeq

variable {R : Type*} [CommRing R]

/-- Characteristic-free $q$-Appell predicate for a polynomial sequence `P : ℕ → R[X]` over a
commutative ring `R`: `P 0 = 1` and `polyQDeriv q (P (n + 1)) = C (qInt q (n + 1)) * P n` for
every `n : ℕ`. -/
def IsQAppell (q : R) (P : ℕ → R[X]) : Prop :=
  P 0 = 1 ∧ ∀ n : ℕ, QAnalogue.polyQDeriv q (P (n + 1)) = C (QAnalogue.qInt q (n + 1)) * P n

theorem isQAppell_def (q : R) (P : ℕ → R[X]) :
    IsQAppell q P ↔
      P 0 = 1 ∧ ∀ n : ℕ, QAnalogue.polyQDeriv q (P (n + 1)) = C (QAnalogue.qInt q (n + 1)) * P n :=
  Iff.rfl

@[simp, grind =]
theorem isQAppell_iff (q : R) (P : ℕ → R[X]) :
    IsQAppell q P ↔
      P 0 = 1 ∧ ∀ n : ℕ, QAnalogue.polyQDeriv q (P (n + 1)) = C (QAnalogue.qInt q (n + 1)) * P n :=
  Iff.rfl

/-- Explicit $q$-Appell polynomial `∑ k ≤ n, qBinom q n k * a k * X ^ (n - k)` associated to a
coefficient sequence `a : ℕ → R`. -/
noncomputable def qAppellSeq (q : R) (a : ℕ → R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C (QAnalogue.qBinom q n k * a k) * X ^ (n - k)

theorem qAppellSeq_def (q : R) (a : ℕ → R) (n : ℕ) :
    qAppellSeq q a n =
      ∑ k ∈ Finset.range (n + 1), C (QAnalogue.qBinom q n k * a k) * X ^ (n - k) := rfl

@[simp, grind =]
theorem qAppellSeq_zero (q : R) (a : ℕ → R) : qAppellSeq q a 0 = C (a 0) := by
  simp [qAppellSeq_def]

theorem eval_qAppellSeq (q : R) (a : ℕ → R) (n : ℕ) (x : R) :
    (qAppellSeq q a n).eval x =
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * a k * x ^ (n - k) := by
  rw [qAppellSeq_def, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

@[simp, grind =]
theorem eval_zero_qAppellSeq (q : R) (a : ℕ → R) (n : ℕ) :
    (qAppellSeq q a n).eval 0 = a n := by
  rw [eval_qAppellSeq, Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hlt : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    have hpos : n - k ≠ 0 := by omega
    simp [zero_pow hpos]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem

@[simp, grind =]
theorem coeff_qAppellSeq (q : R) (a : ℕ → R) (n m : ℕ) :
    (qAppellSeq q a n).coeff m =
      if m ≤ n then QAnalogue.qBinom q n m * a (n - m) else 0 := by
  rw [qAppellSeq_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hm : m ≤ n
  · rw [ite_eq_left hm, Finset.sum_eq_single (n - m)]
    · have hsub : n - (n - m) = m := Nat.sub_sub_self hm
      rw [ite_eq_left hsub.symm, QAnalogue.qBinom_sub_self q hm]
    · intro k hk hne
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hne' : m ≠ n - k := by omega
      exact ite_eq_right hne'
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n m))) hmem
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hne : m ≠ n - k := by omega
    exact ite_eq_right hne

/-- Monicity of `qAppellSeq q a n` whenever `a 0 = 1`. -/
theorem monic_qAppellSeq (q : R) {a : ℕ → R} (ha0 : a 0 = 1) (n : ℕ) :
    (qAppellSeq q a n).Monic := by
  rw [Monic, leadingCoeff]
  have hle : (qAppellSeq q a n).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    rw [coeff_qAppellSeq, ite_eq_right (not_le.mpr hm)]
  have htop : (qAppellSeq q a n).coeff n = 1 := by
    rw [coeff_qAppellSeq, ite_eq_left le_rfl, Nat.sub_self, QAnalogue.qBinom_self, ha0, mul_one]
  by_cases hsub : Subsingleton R
  · exact Subsingleton.elim _ _
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
    have hge : n ≤ (qAppellSeq q a n).natDegree := le_natDegree_of_ne_zero (by rw [htop]; simp)
    rw [le_antisymm hle hge, htop]

/-- Exact natural degree `n` of `qAppellSeq q a n` over a nontrivial commutative ring when
`a 0 = 1`. -/
theorem natDegree_qAppellSeq_of_eq_one [Nontrivial R] (q : R) {a : ℕ → R} (ha0 : a 0 = 1)
    (n : ℕ) : (qAppellSeq q a n).natDegree = n := by
  have hle : (qAppellSeq q a n).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    rw [coeff_qAppellSeq, ite_eq_right (not_le.mpr hm)]
  have htop : (qAppellSeq q a n).coeff n = 1 := by
    rw [coeff_qAppellSeq, ite_eq_left le_rfl, Nat.sub_self, QAnalogue.qBinom_self, ha0, mul_one]
  exact le_antisymm hle (le_natDegree_of_ne_zero (by rw [htop]; simp))

/-- Map naturality of `qAppellSeq` along any commutative ring homomorphism `f : R →+* S`. -/
theorem map_qAppellSeq {S : Type*} [CommRing S] (f : R →+* S) (q : R) (a : ℕ → R) (n : ℕ) :
    (qAppellSeq q a n).map f = qAppellSeq (f q) (fun k ↦ f (a k)) n := by
  rw [qAppellSeq_def, qAppellSeq_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul,
    QAnalogue.map_qBinom]

/-- Polynomial $q$-derivative of `qAppellSeq q a (n + 1)`:
`polyQDeriv q (qAppellSeq q a (n + 1)) = C (qInt q (n + 1)) * qAppellSeq q a n`. -/
@[simp, grind =]
theorem polyQDeriv_qAppellSeq_succ (q : R) (a : ℕ → R) (n : ℕ) :
    QAnalogue.polyQDeriv q (qAppellSeq q a (n + 1)) =
      C (QAnalogue.qInt q (n + 1)) * qAppellSeq q a n := by
  ext m
  rw [QAnalogue.coeff_polyQDeriv, coeff_qAppellSeq, coeff_C_mul, coeff_qAppellSeq]
  by_cases hm : m ≤ n
  · have hm1 : m + 1 ≤ n + 1 := Nat.succ_le_succ hm
    rw [ite_eq_left hm1, ite_eq_left hm, Nat.add_sub_add_right]
    have habs := QAnalogue.qBinom_succ_mul_qInt q n m
    calc
      QAnalogue.qBinom q (n + 1) (m + 1) * a (n - m) * QAnalogue.qInt q (m + 1)
          = (QAnalogue.qBinom q (n + 1) (m + 1) * QAnalogue.qInt q (m + 1)) * a (n - m) := by ring
      _ = (QAnalogue.qInt q (n + 1) * QAnalogue.qBinom q n m) * a (n - m) := by rw [habs]
      _ = QAnalogue.qInt q (n + 1) * (QAnalogue.qBinom q n m * a (n - m)) := by ring
  · have hm1 : ¬ (m + 1 ≤ n + 1) := by omega
    rw [ite_eq_right hm1, ite_eq_right hm, zero_mul, mul_zero]

/-- Iterated polynomial $q$-derivative of `qAppellSeq q a n`:
`polyQDeriv q ^[k] (qAppellSeq q a n)` scales `qAppellSeq q a (n - k)` by
`∏ j ∈ Ico (n - k) n, qInt q (j + 1)`. -/
theorem iterate_polyQDeriv_qAppellSeq (q : R) (a : ℕ → R) {k n : ℕ} (hkn : k ≤ n) :
    (QAnalogue.polyQDeriv q)^[k] (qAppellSeq q a n) =
      C (∏ j ∈ Finset.Ico (n - k) n, QAnalogue.qInt q (j + 1)) * qAppellSeq q a (n - k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hkn' : k ≤ n := Nat.le_of_succ_le hkn
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [Function.iterate_succ_apply', ih hkn']
    have hsmul :
        QAnalogue.polyQDeriv q
          (C (∏ j ∈ Finset.Ico (n - k) n, QAnalogue.qInt q (j + 1)) * qAppellSeq q a (n - k)) =
          C (∏ j ∈ Finset.Ico (n - k) n, QAnalogue.qInt q (j + 1)) *
            QAnalogue.polyQDeriv q (qAppellSeq q a (n - k)) := by
      rw [← smul_eq_C_mul, ← smul_eq_C_mul, LinearMap.map_smul]
    rw [hsmul, hsub, polyQDeriv_qAppellSeq_succ, ← mul_assoc, ← C_mul]
    congr 2
    have hs : Finset.Ico (n - (k + 1)) n =
        insert (n - (k + 1)) (Finset.Ico (n - (k + 1) + 1) n) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotin : n - (k + 1) ∉ Finset.Ico (n - (k + 1) + 1) n := by
      simp [Finset.mem_Ico]
    rw [hs, Finset.prod_insert hnotin, mul_comm, ← hsub]

/-- Factorial-cleared iterated $q$-derivative identity for `qAppellSeq`:
`C (qFactorial q (n - k)) * (polyQDeriv q)^[k] (qAppellSeq q a n) =
  C (qFactorial q n) * qAppellSeq q a (n - k)`. -/
theorem qFactorial_mul_iterate_polyQDeriv_qAppellSeq (q : R) (a : ℕ → R) {k n : ℕ} (hkn : k ≤ n) :
    C (QAnalogue.qFactorial q (n - k)) * (QAnalogue.polyQDeriv q)^[k] (qAppellSeq q a n) =
      C (QAnalogue.qFactorial q n) * qAppellSeq q a (n - k) := by
  rw [iterate_polyQDeriv_qAppellSeq q a hkn, ← mul_assoc, ← C_mul]
  congr 1
  have hprod :
      QAnalogue.qFactorial q (n - k) * ∏ j ∈ Finset.Ico (n - k) n, QAnalogue.qInt q (j + 1) =
        QAnalogue.qFactorial q n := by
    rw [QAnalogue.qFactorial_def, QAnalogue.qFactorial_def]
    exact Finset.prod_range_mul_prod_Ico (fun i ↦ QAnalogue.qInt q (i + 1)) (Nat.sub_le n k)
  rw [hprod]

/-- If `a 0 = 1`, then `qAppellSeq q a` satisfies `IsQAppell q`. -/
theorem isQAppell_qAppellSeq (q : R) {a : ℕ → R} (ha0 : a 0 = 1) :
    IsQAppell q (qAppellSeq q a) :=
  ⟨by simp [ha0], polyQDeriv_qAppellSeq_succ q a⟩

/-- Uniqueness of $q$-Appell polynomial sequences when every positive $q$-integer `[m + 1]_q` is a
regular element of `R`: any `IsQAppell q P` equals `qAppellSeq q (fun n ↦ (P n).eval 0)`. -/
theorem isQAppell_eq_qAppellSeq {q : R} (hreg : ∀ m : ℕ, IsRegular (QAnalogue.qInt q (m + 1)))
    {P : ℕ → R[X]} (hP : IsQAppell q P) (n : ℕ) :
    P n = qAppellSeq q (fun k ↦ (P k).eval 0) n := by
  induction n with
  | zero => simp [hP.1]
  | succ n ih =>
    have hd : QAnalogue.polyQDeriv q (P (n + 1)) =
        QAnalogue.polyQDeriv q (qAppellSeq q (fun k ↦ (P k).eval 0) (n + 1)) := by
      rw [hP.2 n, polyQDeriv_qAppellSeq_succ, ih]
    ext m
    cases m with
    | zero =>
      rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_zero_qAppellSeq]
    | succ m =>
      have hcm := congrArg (fun f : R[X] ↦ f.coeff m) hd
      rw [QAnalogue.coeff_polyQDeriv, QAnalogue.coeff_polyQDeriv] at hcm
      exact (hreg m).right hcm

/-- When `q = 1`, `qAppellSeq 1` specializes to ordinary binomial Appell sequences
`∑ k ≤ n, (n.choose k : R) * a k * X ^ (n - k)`. -/
theorem qAppellSeq_one_left (a : ℕ → R) (n : ℕ) :
    qAppellSeq (1 : R) a n =
      ∑ k ∈ Finset.range (n + 1), C ((n.choose k : R) * a k) * X ^ (n - k) := by
  simp [qAppellSeq_def]

end QAppellSeq

section AnalyticBridge

/-- Analytic bridge between Jackson's $q$-derivative `QCalculus.qDeriv` and the algebraic polynomial
$q$-derivative `QAnalogue.polyQDeriv`: for `q ≠ 1` in any nontrivially normed field `𝕜`,
`QCalculus.qDeriv q (fun t ↦ f.eval t) x = (QAnalogue.polyQDeriv q f).eval x` at every `x : 𝕜`. -/
theorem qDeriv_eval_eq_eval_polyQDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜}
    (hq : q ≠ 1) (f : 𝕜[X]) (x : 𝕜) :
    QCalculus.qDeriv q (fun t ↦ f.eval t) x = (QAnalogue.polyQDeriv q f).eval x := by
  by_cases hx : x = 0
  · subst hx
    rw [QCalculus.qDeriv_zero, f.deriv, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero,
      Polynomial.coeff_derivative, QAnalogue.coeff_polyQDeriv]
    simp
  · induction f using Polynomial.induction_on' with
    | add g h ihg ihh =>
      simp only [eval_add, map_add]
      rw [QCalculus.qDeriv_add q _ _ hx, ihg, ihh]
    | monomial n a =>
      simp only [eval_monomial, QAnalogue.polyQDeriv_monomial]
      rw [QCalculus.qDeriv_const_mul q a (fun t ↦ t ^ n) hx, QCalculus.qDeriv_pow hq n x]
      cases n with
      | zero => simp
      | succ n => simp [mul_assoc]

/-- Analytic Jackson $q$-derivative identity (eq. 1.8) for `qAppellSeq`: for `q ≠ 1` in any
nontrivially normed field `𝕜`,
`QCalculus.qDeriv q (fun t ↦ (qAppellSeq q a (n + 1)).eval t) x =
  QAnalogue.qInt q (n + 1) * (qAppellSeq q a n).eval x`. -/
theorem qDeriv_eval_qAppellSeq_succ {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜}
    (hq : q ≠ 1) (a : ℕ → 𝕜) (n : ℕ) (x : 𝕜) :
    QCalculus.qDeriv q (fun t ↦ (qAppellSeq q a (n + 1)).eval t) x =
      QAnalogue.qInt q (n + 1) * (qAppellSeq q a n).eval x := by
  rw [qDeriv_eval_eq_eval_polyQDeriv hq, polyQDeriv_qAppellSeq_succ, eval_mul, eval_C]

end AnalyticBridge

/-! ### $q$-umbral composition, $q$-binomial convolution, and abelian group structure -/

section QUmbralGroup

variable {R : Type*} [CommRing R]

/-- The $q$-umbral composition `(P ∘_q Q) n` of two polynomial sequences `P, Q : ℕ → R[X]`,
obtained by replacing `X ^ k` in `P n` by `Q k`: `∑ k ≤ n, C ((P n).coeff k) * Q k`. -/
noncomputable def qUmbralComp (P Q : ℕ → R[X]) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((P n).coeff k) * Q k

theorem qUmbralComp_def (P Q : ℕ → R[X]) (n : ℕ) :
    qUmbralComp P Q n = ∑ k ∈ Finset.range (n + 1), C ((P n).coeff k) * Q k := rfl

@[simp, grind =]
theorem qUmbralComp_zero (P Q : ℕ → R[X]) :
    qUmbralComp P Q 0 = C ((P 0).coeff 0) * Q 0 := by simp [qUmbralComp_def]

/-- $q$-binomial convolution of two sequences `a, b : ℕ → R` at base `q`:
`(qBinomConv q a b) n = ∑ k ≤ n, qBinom q n k * a k * b (n - k)`. -/
noncomputable def qBinomConv (q : R) (a b : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * a k * b (n - k)

theorem qBinomConv_def (q : R) (a b : ℕ → R) (n : ℕ) :
    qBinomConv q a b n = ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * a k * b (n - k) := rfl

@[simp, grind =]
theorem qBinomConv_zero (q : R) (a b : ℕ → R) :
    qBinomConv q a b 0 = a 0 * b 0 := by simp [qBinomConv_def]

/-- Commutativity of $q$-binomial convolution. -/
theorem qBinomConv_comm (q : R) (a b : ℕ → R) :
    qBinomConv q a b = qBinomConv q b a := by
  funext m
  rw [qBinomConv_def, qBinomConv_def, ← Finset.sum_range_reflect _ (m + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : m + 1 - 1 - k = m - k := by omega
  have hsub2 : m - (m - k) = k := Nat.sub_sub_self hkm
  rw [hsub, hsub2, QAnalogue.qBinom_sub_self q hkm]
  ring

/-- Associativity of $q$-binomial convolution. -/
theorem qBinomConv_assoc (q : R) (a b c : ℕ → R) :
    qBinomConv q (qBinomConv q a b) c = qBinomConv q a (qBinomConv q b c) := by
  funext n
  rw [qBinomConv_def, qBinomConv_def]
  have hL :
      (∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * qBinomConv q a b k * c (n - k)) =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          if j ≤ k then
            QAnalogue.qBinom q n k * QAnalogue.qBinom q k j * a j * b (k - j) * c (n - k)
          else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [qBinomConv_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_filter]
    have hsub : (Finset.range (n + 1)).filter (fun j ↦ j ≤ k) = Finset.range (k + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hsub]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.sum_filter, qBinomConv_def, Finset.mul_sum]
  refine Finset.sum_bij (fun k _ ↦ k - j)
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact Finset.mem_range.mpr (by omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      omega)
    (fun l hl ↦ by
      rw [Finset.mem_range] at hl
      refine ⟨l + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩)
    fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  have hjk : j ≤ k := hk.2
  have hkn : k ≤ n := Nat.lt_succ_iff.mp hk.1
  have htri : QAnalogue.qBinom q n ((k - j) + j) * QAnalogue.qBinom q ((k - j) + j) j =
      QAnalogue.qBinom q n j * QAnalogue.qBinom q (n - j) (k - j) :=
    QAnalogue.qBinom_mul_qBinom_add q (by omega)
  rw [Nat.sub_add_cancel hjk] at htri
  have hsub : n - j - (k - j) = n - k := by omega
  rw [hsub]
  calc
    QAnalogue.qBinom q n k * QAnalogue.qBinom q k j * a j * b (k - j) * c (n - k)
        = (QAnalogue.qBinom q n k * QAnalogue.qBinom q k j) * a j * b (k - j) * c (n - k) := by
          ring
    _ = (QAnalogue.qBinom q n j * QAnalogue.qBinom q (n - j) (k - j)) *
          a j * b (k - j) * c (n - k) := by
          rw [htri]
    _ = QAnalogue.qBinom q n j * a j *
          (QAnalogue.qBinom q (n - j) (k - j) * b (k - j) * c (n - k)) := by ring

/-- The Kronecker delta identity sequence `δ_{n, 0}` for `qBinomConv`. -/
def qDeltaSeq (R : Type*) [Zero R] [One R] : ℕ → R
  | 0 => 1
  | _ + 1 => 0

@[simp, grind =] theorem qDeltaSeq_zero (R : Type*) [Zero R] [One R] : qDeltaSeq R 0 = 1 := rfl

@[simp, grind =] theorem qDeltaSeq_succ (R : Type*) [Zero R] [One R] (n : ℕ) :
    qDeltaSeq R (n + 1) = 0 := rfl

@[simp, grind =]
theorem qAppellSeq_qDeltaSeq (q : R) (n : ℕ) :
    qAppellSeq q (qDeltaSeq R) n = X ^ n := by
  rw [qAppellSeq_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk; simp
  · simp

@[simp, grind =]
theorem qBinomConv_qDeltaSeq_left (q : R) (a : ℕ → R) :
    qBinomConv q (qDeltaSeq R) a = a := by
  funext n
  rw [qBinomConv_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk; simp
  · simp

@[simp, grind =]
theorem qBinomConv_qDeltaSeq_right (q : R) (a : ℕ → R) :
    qBinomConv q a (qDeltaSeq R) = a := by
  rw [qBinomConv_comm, qBinomConv_qDeltaSeq_left]

/-- Operational identity for the $q$-umbral composition of two `qAppellSeq` families:
`qUmbralComp (qAppellSeq q a) (qAppellSeq q b) n = qAppellSeq q (qBinomConv q a b) n`. -/
theorem qUmbralComp_qAppellSeq (q : R) (a b : ℕ → R) (n : ℕ) :
    qUmbralComp (qAppellSeq q a) (qAppellSeq q b) n =
      qAppellSeq q (qBinomConv q a b) n := by
  rw [qUmbralComp_def]
  have hexp :
      ∑ k ∈ Finset.range (n + 1), C ((qAppellSeq q a n).coeff k) * qAppellSeq q b k =
        ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (k + 1),
          C (QAnalogue.qBinom q n k * a (n - k) * (QAnalogue.qBinom q k l * b (k - l))) *
            X ^ l := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_qAppellSeq, ite_eq_left hkn, qAppellSeq_def, Finset.mul_sum]
    rw [← Finset.sum_range_reflect (fun l ↦
      C (QAnalogue.qBinom q n k * a (n - k) * (QAnalogue.qBinom q k l * b (k - l))) * X ^ l)
      (k + 1)]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsub : k + 1 - 1 - l = k - l := by omega
    have hsub2 : k - (k - l) = l := Nat.sub_sub_self hlk
    rw [hsub, hsub2, QAnalogue.qBinom_sub_self q hlk, ← mul_assoc, ← C_mul]
  rw [hexp]
  let F : ℕ → ℕ → R[X] := fun k l ↦
    C (QAnalogue.qBinom q n k * a (n - k) * (QAnalogue.qBinom q k l * b (k - l))) * X ^ l
  have hrect :
      (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (k + 1), F k l) =
        ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          if l ≤ k then F k l else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hrect, Finset.sum_comm]
  have hRHS :
      qAppellSeq q (qBinomConv q a b) n =
        ∑ l ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - l + 1),
          C (QAnalogue.qBinom q n (n - l) * (QAnalogue.qBinom q (n - l) r * a r * b (n - l - r))) *
            X ^ l := by
    rw [qAppellSeq_def, ← Finset.sum_range_reflect _ (n + 1)]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsub : n + 1 - 1 - l = n - l := by omega
    have hsub2 : n - (n - l) = l := Nat.sub_sub_self hln
    rw [hsub, hsub2, qBinomConv_def, Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [hRHS]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ ↦ n - k)
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact Finset.mem_range.mpr (by omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      omega)
    (fun r hr ↦ by
      rw [Finset.mem_range] at hr
      refine ⟨n - r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩)
    fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  have hlk : l ≤ k := hk.2
  have hkn : k ≤ n := Nat.lt_succ_iff.mp hk.1
  have hsub1 : (k - l) + l ≤ n := by omega
  have htri : QAnalogue.qBinom q n ((k - l) + l) * QAnalogue.qBinom q ((k - l) + l) l =
      QAnalogue.qBinom q n l * QAnalogue.qBinom q (n - l) (k - l) :=
    QAnalogue.qBinom_mul_qBinom_add q hsub1
  have hkl : (k - l) + l = k := Nat.sub_add_cancel hlk
  have hkl' : n - l - (n - k) = k - l := by omega
  have hkl'' : k - l ≤ n - l := by omega
  rw [hkl] at htri
  have hsym1 : QAnalogue.qBinom q n l = QAnalogue.qBinom q n (n - l) :=
    (QAnalogue.qBinom_sub_self q hln).symm
  dsimp only [F]
  rw [← QAnalogue.qBinom_sub_self q hlk, hkl']
  congr 1; congr 1
  calc
    QAnalogue.qBinom q n k * a (n - k) * (QAnalogue.qBinom q k (k - l) * b (k - l))
        = (QAnalogue.qBinom q n k * QAnalogue.qBinom q k (k - l)) * a (n - k) * b (k - l) := by ring
    _ = (QAnalogue.qBinom q n k * QAnalogue.qBinom q k l) * a (n - k) * b (k - l) := by
        rw [QAnalogue.qBinom_sub_self q hlk]
    _ = (QAnalogue.qBinom q n l * QAnalogue.qBinom q (n - l) (k - l)) *
          a (n - k) * b (k - l) := by rw [htri]
    _ = (QAnalogue.qBinom q n l * QAnalogue.qBinom q (n - l) (n - l - (k - l))) *
          a (n - k) * b (k - l) := by rw [QAnalogue.qBinom_sub_self q hkl'']
    _ = QAnalogue.qBinom q n (n - l) *
          (QAnalogue.qBinom q (n - l) (n - k) * a (n - k) * b (k - l)) := by
        have hsub3 : n - l - (k - l) = n - k := by omega
        rw [hsym1, hsub3]; ring

/-- Commutativity of $q$-umbral composition on `qAppellSeq` families. -/
theorem qUmbralComp_qAppellSeq_comm (q : R) (a b : ℕ → R) :
    qUmbralComp (qAppellSeq q a) (qAppellSeq q b) =
      qUmbralComp (qAppellSeq q b) (qAppellSeq q a) := by
  funext n
  rw [qUmbralComp_qAppellSeq, qUmbralComp_qAppellSeq, qBinomConv_comm]

/-- Associativity of $q$-umbral composition on `qAppellSeq` families. -/
theorem qUmbralComp_qAppellSeq_assoc (q : R) (a b c : ℕ → R) :
    qUmbralComp (qUmbralComp (qAppellSeq q a) (qAppellSeq q b)) (qAppellSeq q c) =
      qUmbralComp (qAppellSeq q a) (qUmbralComp (qAppellSeq q b) (qAppellSeq q c)) := by
  funext n
  have hL : qUmbralComp (qAppellSeq q a) (qAppellSeq q b) = qAppellSeq q (qBinomConv q a b) := by
    funext m; exact qUmbralComp_qAppellSeq q a b m
  have hR : qUmbralComp (qAppellSeq q b) (qAppellSeq q c) = qAppellSeq q (qBinomConv q b c) := by
    funext m; exact qUmbralComp_qAppellSeq q b c m
  rw [hL, hR, qUmbralComp_qAppellSeq, qUmbralComp_qAppellSeq, qBinomConv_assoc]

/-- The recursive reciprocal sequence `β : ℕ → R` of `a : ℕ → R` under $q$-binomial convolution,
defined for any `inv0` (typically `inv0 = (a 0)⁻¹` when `a 0` is a unit) by `β 0 = inv0` and
`β (n + 1) = -inv0 * ∑ k ∈ Icc 1 (n + 1), qBinom q (n + 1) k * a k * β (n + 1 - k)`.
When `a 0 * inv0 = 1`, `qBinomConv q a β = qDeltaSeq R`. -/
noncomputable def qReciprocalSeq (q : R) (a : ℕ → R) (inv0 : R) : ℕ → R
  | 0 => inv0
  | n + 1 =>
    -inv0 * ∑ k : Fin (n + 1),
      QAnalogue.qBinom q (n + 1) ((k : ℕ) + 1) * a ((k : ℕ) + 1) * qReciprocalSeq q a inv0 (n - k)

@[simp, grind =]
theorem qReciprocalSeq_zero (q : R) (a : ℕ → R) (inv0 : R) :
    qReciprocalSeq q a inv0 0 = inv0 := by
  rw [qReciprocalSeq]

theorem qReciprocalSeq_succ (q : R) (a : ℕ → R) (inv0 : R) (n : ℕ) :
    qReciprocalSeq q a inv0 (n + 1) =
      -inv0 * ∑ k ∈ Finset.Icc 1 (n + 1),
        QAnalogue.qBinom q (n + 1) k * a k * qReciprocalSeq q a inv0 (n + 1 - k) := by
  rw [qReciprocalSeq]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    QAnalogue.qBinom q (n + 1) (k + 1) * a (k + 1) * qReciprocalSeq q a inv0 (n - k))]
  symm
  refine Finset.sum_bij (fun k _ ↦ k - 1)
    (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      exact Finset.mem_range.mpr (by omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega)
    (fun m hm ↦ by
      rw [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hm⟩, Nat.add_sub_cancel m 1⟩)
    fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have hsub1 : k - 1 + 1 = k := Nat.sub_add_cancel hk.1
      have hsub2 : n + 1 - k = n - (k - 1) := by omega
      rw [hsub1, hsub2]

/-- Fundamental Cauchy-product inversion identity: whenever `a 0 * inv0 = 1`, the $q$-binomial
convolution of `a` with `qReciprocalSeq q a inv0` is the Kronecker delta sequence `qDeltaSeq R`. -/
theorem qBinomConv_qReciprocalSeq (q : R) {a : ℕ → R} {inv0 : R} (h0 : a 0 * inv0 = 1) :
    qBinomConv q a (qReciprocalSeq q a inv0) = qDeltaSeq R := by
  funext n
  cases n with
  | zero => simpa using h0
  | succ n =>
    rw [qBinomConv_def, Finset.sum_range_succ']
    have hIcc :
        (∑ k ∈ Finset.range (n + 1),
            QAnalogue.qBinom q (n + 1) (k + 1) * a (k + 1) *
              qReciprocalSeq q a inv0 (n + 1 - (k + 1))) =
          ∑ k ∈ Finset.Icc 1 (n + 1),
            QAnalogue.qBinom q (n + 1) k * a k * qReciprocalSeq q a inv0 (n + 1 - k) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ by
          rw [Finset.mem_Icc] at hm
          exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩)
        fun k _ ↦ rfl
    rw [hIcc, Nat.sub_zero, QAnalogue.qBinom_zero_right, one_mul, qReciprocalSeq_succ]
    set S := ∑ k ∈ Finset.Icc 1 (n + 1),
      QAnalogue.qBinom q (n + 1) k * a k * qReciprocalSeq q a inv0 (n + 1 - k)
    calc
      S + a 0 * (-inv0 * S) = S - (a 0 * inv0) * S := by ring
      _ = S - 1 * S := by rw [h0]
      _ = 0 := by ring

/-- Symmetry of `qBinomConv_qReciprocalSeq`. -/
theorem qReciprocalSeq_qBinomConv (q : R) {a : ℕ → R} {inv0 : R} (h0 : a 0 * inv0 = 1) :
    qBinomConv q (qReciprocalSeq q a inv0) a = qDeltaSeq R := by
  rw [qBinomConv_comm, qBinomConv_qReciprocalSeq q h0]

end QUmbralGroup

/-- Carrier subtype of normalized $q$-Appell coefficient sequences (`a 0 = 1`) over `R`, equipped
with `qBinomConv q` as its commutative group law (Al-Salam's abelian group of $q$-Appell
sequences). -/
@[ext]
structure NormalizedQAppell (R : Type*) [CommRing R] (q : R) where
  /-- Coefficient sequence `a_n = A_{n,q}(0)`. -/
  coeff : ℕ → R
  /-- Normalization `a_0 = 1`. -/
  coeff_zero : coeff 0 = 1

namespace NormalizedQAppell

variable {R : Type*} [CommRing R] {q : R}

/-- The underlying polynomial sequence `qAppellSeq q x.coeff : ℕ → R[X]`. -/
noncomputable def polySeq (x : NormalizedQAppell R q) : ℕ → R[X] :=
  qAppellSeq q x.coeff

theorem polySeq_isQAppell (x : NormalizedQAppell R q) : IsQAppell q x.polySeq :=
  isQAppell_qAppellSeq q x.coeff_zero

theorem polySeq_injective : Function.Injective (polySeq (R := R) (q := q)) := by
  intro x y h
  ext n
  have hn := congrArg (fun P ↦ (P n).eval 0) h
  simpa only [polySeq, eval_zero_qAppellSeq] using hn

noncomputable instance instCommGroup : CommGroup (NormalizedQAppell R q) where
  mul x y := ⟨qBinomConv q x.coeff y.coeff, by simp [x.coeff_zero, y.coeff_zero]⟩
  mul_assoc x y z := by
    ext n
    change qBinomConv q (qBinomConv q x.coeff y.coeff) z.coeff n =
      qBinomConv q x.coeff (qBinomConv q y.coeff z.coeff) n
    rw [qBinomConv_assoc]
  one := ⟨qDeltaSeq R, rfl⟩
  one_mul x := by
    ext n
    change qBinomConv q (qDeltaSeq R) x.coeff n = x.coeff n
    rw [qBinomConv_qDeltaSeq_left]
  mul_one x := by
    ext n
    change qBinomConv q x.coeff (qDeltaSeq R) n = x.coeff n
    rw [qBinomConv_qDeltaSeq_right]
  inv x := ⟨qReciprocalSeq q x.coeff 1, by rw [qReciprocalSeq_zero]⟩
  inv_mul_cancel x := by
    ext n
    change qBinomConv q (qReciprocalSeq q x.coeff 1) x.coeff n = qDeltaSeq R n
    rw [qReciprocalSeq_qBinomConv q (by simp [x.coeff_zero])]
  mul_comm x y := by
    ext n
    change qBinomConv q x.coeff y.coeff n = qBinomConv q y.coeff x.coeff n
    rw [qBinomConv_comm]

@[simp, grind =]
theorem coeff_mul (x y : NormalizedQAppell R q) :
    (x * y).coeff = qBinomConv q x.coeff y.coeff := rfl

@[simp, grind =]
theorem coeff_one : (1 : NormalizedQAppell R q).coeff = qDeltaSeq R := rfl

@[simp, grind =]
theorem coeff_inv (x : NormalizedQAppell R q) :
    x⁻¹.coeff = qReciprocalSeq q x.coeff 1 := rfl

@[simp, grind =]
theorem polySeq_mul (x y : NormalizedQAppell R q) :
    (x * y).polySeq = qUmbralComp x.polySeq y.polySeq := by
  funext n
  simpa [polySeq] using (qUmbralComp_qAppellSeq q x.coeff y.coeff n).symm

@[simp, grind =]
theorem polySeq_one (n : ℕ) : (1 : NormalizedQAppell R q).polySeq n = X ^ n := by
  simp [polySeq]

end NormalizedQAppell

/-! ### 2-iterated $q$-Appell polynomial sequences and $D_q$-operator series -/

section IteratedQAppell

variable {R : Type*} [CommRing R]

/-- The 2-iterated $q$-Appell polynomial sequence associated to two coefficient sequences
`a, b : ℕ → R` (Theorem 2.2):
`iteratedQAppellSeq q a b n = ∑ k ≤ n, C (qBinom q n k * a k) * qAppellSeq q b (n - k)`. -/
noncomputable def iteratedQAppellSeq (q : R) (a b : ℕ → R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C (QAnalogue.qBinom q n k * a k) * qAppellSeq q b (n - k)

theorem iteratedQAppellSeq_def (q : R) (a b : ℕ → R) (n : ℕ) :
    iteratedQAppellSeq q a b n =
      ∑ k ∈ Finset.range (n + 1), C (QAnalogue.qBinom q n k * a k) * qAppellSeq q b (n - k) := rfl

@[simp, grind =]
theorem iteratedQAppellSeq_zero (q : R) (a b : ℕ → R) :
    iteratedQAppellSeq q a b 0 = C (a 0 * b 0) := by
  simp [iteratedQAppellSeq_def]

theorem eval_iteratedQAppellSeq (q : R) (a b : ℕ → R) (n : ℕ) (x : R) :
    (iteratedQAppellSeq q a b n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * a k * (qAppellSeq q b (n - k)).eval x := by
  rw [iteratedQAppellSeq_def, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

@[simp, grind =]
theorem eval_zero_iteratedQAppellSeq (q : R) (a b : ℕ → R) (n : ℕ) :
    (iteratedQAppellSeq q a b n).eval 0 = qBinomConv q a b n := by
  rw [eval_iteratedQAppellSeq, qBinomConv_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_zero_qAppellSeq]

/-- Identification of the 2-iterated $q$-Appell sequence with $q$-umbral composition and with the
$q$-binomial convolution sequence `qAppellSeq q (qBinomConv q a b)`. -/
theorem iteratedQAppellSeq_eq_qAppellSeq (q : R) (a b : ℕ → R) (n : ℕ) :
    iteratedQAppellSeq q a b n = qAppellSeq q (qBinomConv q a b) n := by
  rw [iteratedQAppellSeq_def]
  have hcomp :
      ∑ k ∈ Finset.range (n + 1), C (QAnalogue.qBinom q n k * a k) * qAppellSeq q b (n - k) =
        qUmbralComp (qAppellSeq q a) (qAppellSeq q b) n := by
    rw [qUmbralComp_def, ← Finset.sum_range_reflect _ (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n + 1 - 1 - k = n - k := by omega
    have hsub2 : n - (n - k) = k := Nat.sub_sub_self hkn
    rw [hsub, coeff_qAppellSeq, ite_eq_left hkn, hsub2, QAnalogue.qBinom_sub_self q hkn]
  rw [hcomp, qUmbralComp_qAppellSeq]

/-- Umbral-composition form of `iteratedQAppellSeq`. -/
theorem iteratedQAppellSeq_eq_qUmbralComp (q : R) (a b : ℕ → R) (n : ℕ) :
    iteratedQAppellSeq q a b n = qUmbralComp (qAppellSeq q a) (qAppellSeq q b) n := by
  rw [iteratedQAppellSeq_eq_qAppellSeq, qUmbralComp_qAppellSeq]

/-- Commutativity of 2-iterated $q$-Appell polynomials. -/
theorem iteratedQAppellSeq_comm (q : R) (a b : ℕ → R) (n : ℕ) :
    iteratedQAppellSeq q a b n = iteratedQAppellSeq q b a n := by
  rw [iteratedQAppellSeq_eq_qAppellSeq, iteratedQAppellSeq_eq_qAppellSeq, qBinomConv_comm]

/-- A 2-iterated $q$-Appell polynomial sequence is itself a $q$-Appell sequence when
`a 0 = 1` and `b 0 = 1`. -/
theorem isQAppell_iteratedQAppellSeq (q : R) {a b : ℕ → R} (ha0 : a 0 = 1) (hb0 : b 0 = 1) :
    IsQAppell q (iteratedQAppellSeq q a b) := by
  have heq : iteratedQAppellSeq q a b = qAppellSeq q (qBinomConv q a b) := by
    funext m; exact iteratedQAppellSeq_eq_qAppellSeq q a b m
  rw [heq]
  exact isQAppell_qAppellSeq q (by simp [ha0, hb0])

/-- Factorial-cleared differential operator representation of `iteratedQAppellSeq`:
`C (qFactorial q n) * iteratedQAppellSeq q a b n =
  ∑ k ≤ n, C (a k * qBinom q n k * qFactorial q (n - k)) * (polyQDeriv q)^[k] (qAppellSeq q b n)`.
-/
theorem qFactorial_mul_iteratedQAppellSeq_eq_sum_polyQDeriv (q : R) (a b : ℕ → R) (n : ℕ) :
    C (QAnalogue.qFactorial q n) * iteratedQAppellSeq q a b n =
      ∑ k ∈ Finset.range (n + 1),
        C (a k * QAnalogue.qBinom q n k * QAnalogue.qFactorial q (n - k)) *
          (QAnalogue.polyQDeriv q)^[k] (qAppellSeq q b n) := by
  rw [iteratedQAppellSeq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 := qFactorial_mul_iterate_polyQDeriv_qAppellSeq q b hkn
  calc
    C (QAnalogue.qFactorial q n) * (C (QAnalogue.qBinom q n k * a k) * qAppellSeq q b (n - k))
        = C (QAnalogue.qBinom q n k * a k) *
            (C (QAnalogue.qFactorial q n) * qAppellSeq q b (n - k)) := by ring
    _ = C (QAnalogue.qBinom q n k * a k) *
          (C (QAnalogue.qFactorial q (n - k)) *
            (QAnalogue.polyQDeriv q)^[k] (qAppellSeq q b n)) := by rw [← h1]
    _ = C (a k * QAnalogue.qBinom q n k * QAnalogue.qFactorial q (n - k)) *
          (QAnalogue.polyQDeriv q)^[k] (qAppellSeq q b n) := by
        rw [← mul_assoc, ← C_mul]; congr 2; ring

/-- Unit-factorial form of the differential operator representation: if every `[k]_q!` (`k ≤ n`)
is invertible, then
`iteratedQAppellSeq q a b n = ∑ k ≤ n, C (a k * Ring.inverse (qFactorial q k)) *
  (polyQDeriv q)^[k] (qAppellSeq q b n)`. -/
theorem iteratedQAppellSeq_eq_sum_polyQDeriv_of_isUnit (q : R) (a b : ℕ → R) {n : ℕ}
    (hu : ∀ k ≤ n, IsUnit (QAnalogue.qFactorial q k)) :
    iteratedQAppellSeq q a b n =
      ∑ k ∈ Finset.range (n + 1),
        C (a k * Ring.inverse (QAnalogue.qFactorial q k)) *
          (QAnalogue.polyQDeriv q)^[k] (qAppellSeq q b n) := by
  have hun : IsUnit (QAnalogue.qFactorial q n) := hu n le_rfl
  apply (isUnit_C.mpr hun).mul_left_cancel
  rw [qFactorial_mul_iteratedQAppellSeq_eq_sum_polyQDeriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← mul_assoc, ← C_mul]
  congr 2
  have hfac := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hkn
  have huk := hu k hkn
  symm
  calc
    QAnalogue.qFactorial q n * (a k * Ring.inverse (QAnalogue.qFactorial q k))
        = a k * (QAnalogue.qBinom q n k * QAnalogue.qFactorial q k *
            QAnalogue.qFactorial q (n - k)) * Ring.inverse (QAnalogue.qFactorial q k) := by
          rw [hfac]; ring
    _ = a k * QAnalogue.qBinom q n k * QAnalogue.qFactorial q (n - k) *
          (QAnalogue.qFactorial q k * Ring.inverse (QAnalogue.qFactorial q k)) := by ring
    _ = a k * QAnalogue.qBinom q n k * QAnalogue.qFactorial q (n - k) := by
          rw [Ring.mul_inverse_cancel _ huk, mul_one]

/-- Field form of the differential operator representation: over any field `K`, if
`qFactorial q k ≠ 0` for all `k ≤ n`, then
`iteratedQAppellSeq q a b n =
  ∑ k ≤ n, C (a k / qFactorial q k) * (polyQDeriv q)^[k] (qAppellSeq q b n)`. -/
theorem iteratedQAppellSeq_eq_sum_polyQDeriv {K : Type*} [Field K] (q : K) (a b : ℕ → K) {n : ℕ}
    (hq : ∀ k ≤ n, QAnalogue.qFactorial q k ≠ 0) :
    iteratedQAppellSeq q a b n =
      ∑ k ∈ Finset.range (n + 1),
        C (a k / QAnalogue.qFactorial q k) * (QAnalogue.polyQDeriv q)^[k] (qAppellSeq q b n) := by
  have hu : ∀ k ≤ n, IsUnit (QAnalogue.qFactorial q k) := fun k hk ↦ (hq k hk).isUnit
  simpa [div_eq_mul_inv, Ring.inverse_eq_inv'] using
    iteratedQAppellSeq_eq_sum_polyQDeriv_of_isUnit q a b hu

end IteratedQAppell

end Polynomial

/-! ### Formal $q$-exponential generating series and isomorphism to unit power series -/

namespace PowerSeries

section QExpGenFun

variable {R : Type*} [CommRing R]

/-- The formal $q$-exponential generating series of a sequence `a : ℕ → R`:
`qAppellEgf q a = mk fun n ↦ a n * Ring.inverse (qFactorial q n)`. -/
noncomputable def qAppellEgf (q : R) (a : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ a n * Ring.inverse (QAnalogue.qFactorial q n)

theorem qAppellEgf_def (q : R) (a : ℕ → R) :
    qAppellEgf q a = PowerSeries.mk fun n ↦ a n * Ring.inverse (QAnalogue.qFactorial q n) := rfl

@[simp, grind =]
theorem coeff_qAppellEgf (q : R) (a : ℕ → R) (n : ℕ) :
    coeff n (qAppellEgf q a) = a n * Ring.inverse (QAnalogue.qFactorial q n) := by
  rw [qAppellEgf_def, coeff_mk]

/-- The formal $q$-exponential series `e_q(t) = ∑_{n ≥ 0} (qFactorial q n)⁻¹ t^n` in `R⟦t⟧`. -/
noncomputable def qExpSeries (q : R) : R⟦X⟧ :=
  qAppellEgf q (fun _ ↦ 1)

theorem qExpSeries_def (q : R) : qExpSeries q = qAppellEgf q (fun _ ↦ 1) := rfl

@[simp, grind =]
theorem coeff_qExpSeries (q : R) (n : ℕ) :
    coeff n (qExpSeries q) = Ring.inverse (QAnalogue.qFactorial q n) := by
  simp [qExpSeries_def]

/-- Product of two `qAppellEgf` formal power series equals `qAppellEgf q (qBinomConv q a b)`
whenever all $q$-factorials `[n]_q!` are units in `R`. -/
theorem qAppellEgf_mul_qAppellEgf (q : R) (hu : ∀ n : ℕ, IsUnit (QAnalogue.qFactorial q n))
    (a b : ℕ → R) :
    qAppellEgf q a * qAppellEgf q b = qAppellEgf q (Polynomial.qBinomConv q a b) := by
  ext n
  rw [coeff_mul, coeff_qAppellEgf, Polynomial.qBinomConv_def,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ coeff k (qAppellEgf q a) * coeff l (qAppellEgf q b)) n]
  apply (hu n).mul_right_cancel
  rw [Finset.sum_mul, mul_assoc, Ring.inverse_mul_cancel _ (hu n), mul_one]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have huk := hu k
  have hunk := hu (n - k)
  rw [coeff_qAppellEgf, coeff_qAppellEgf]
  have hfac := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hkn
  calc
    a k * Ring.inverse (QAnalogue.qFactorial q k) *
        (b (n - k) * Ring.inverse (QAnalogue.qFactorial q (n - k))) * QAnalogue.qFactorial q n
      = a k * Ring.inverse (QAnalogue.qFactorial q k) *
          (b (n - k) * Ring.inverse (QAnalogue.qFactorial q (n - k))) *
          (QAnalogue.qBinom q n k * QAnalogue.qFactorial q k * QAnalogue.qFactorial q (n - k)) := by
          rw [hfac]
    _ = QAnalogue.qBinom q n k * a k * b (n - k) *
          (QAnalogue.qFactorial q k * Ring.inverse (QAnalogue.qFactorial q k)) *
          (QAnalogue.qFactorial q (n - k) * Ring.inverse (QAnalogue.qFactorial q (n - k))) := by
          ring
    _ = QAnalogue.qBinom q n k * a k * b (n - k) := by
          rw [Ring.mul_inverse_cancel _ huk, Ring.mul_inverse_cancel _ hunk, mul_one, mul_one]

/-- Formal $q$-exponential generating function identity for $q$-Appell polynomials over `R[X]`:
`qAppellEgf (C q) (fun n ↦ C (a n)) * qAppellEgf (C q) (fun n ↦ X ^ n) =
  qAppellEgf (C q) (qAppellSeq q a)` whenever `[n]_q!` are units in `R`. -/
theorem qAppellEgf_mul_qExpSeries_X (q : R) (hu : ∀ n : ℕ, IsUnit (QAnalogue.qFactorial q n))
    (a : ℕ → R) :
    qAppellEgf (Polynomial.C q) (fun n ↦ Polynomial.C (a n)) *
        qAppellEgf (Polynomial.C q) (fun n ↦ (Polynomial.X : Polynomial R) ^ n) =
      qAppellEgf (Polynomial.C q) (Polynomial.qAppellSeq q a) := by
  have huC : ∀ n : ℕ, IsUnit (QAnalogue.qFactorial (Polynomial.C q) n) := fun n ↦ by
    have hmap : QAnalogue.qFactorial (Polynomial.C q) n =
        Polynomial.C (QAnalogue.qFactorial q n) := by
      simpa using (QAnalogue.map_qFactorial (Polynomial.C : R →+* Polynomial R) q n).symm
    rw [hmap]
    exact (hu n).map Polynomial.C
  rw [qAppellEgf_mul_qAppellEgf (Polynomial.C q) huC]
  congr 1
  funext n
  rw [Polynomial.qBinomConv_def, Polynomial.qAppellSeq_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hqb : QAnalogue.qBinom (Polynomial.C q) n k = Polynomial.C (QAnalogue.qBinom q n k) := by
    simpa using (QAnalogue.map_qBinom (Polynomial.C : R →+* Polynomial R) q n k).symm
  rw [hqb, ← Polynomial.C_mul]

/-- Formal $q$-exponential generating function identity for 2-iterated $q$-Appell polynomials:
`A_q^I(t) * A_q^{II}(t) * e_q(X t) = ∑_{n ≥ 0} A_{n,q}^{[2]}(X) t^n / [n]_q!`. -/
theorem qAppellEgf_mul_qAppellEgf_mul_qExpSeries_X (q : R)
    (hu : ∀ n : ℕ, IsUnit (QAnalogue.qFactorial q n)) (a b : ℕ → R) :
    qAppellEgf (Polynomial.C q) (fun n ↦ Polynomial.C (a n)) *
        qAppellEgf (Polynomial.C q) (fun n ↦ Polynomial.C (b n)) *
        qAppellEgf (Polynomial.C q) (fun n ↦ (Polynomial.X : Polynomial R) ^ n) =
      qAppellEgf (Polynomial.C q) (Polynomial.iteratedQAppellSeq q a b) := by
  have huC : ∀ n : ℕ, IsUnit (QAnalogue.qFactorial (Polynomial.C q) n) := fun n ↦ by
    have hmap : QAnalogue.qFactorial (Polynomial.C q) n =
        Polynomial.C (QAnalogue.qFactorial q n) := by
      simpa using (QAnalogue.map_qFactorial (Polynomial.C : R →+* Polynomial R) q n).symm
    rw [hmap]
    exact (hu n).map Polynomial.C
  rw [qAppellEgf_mul_qAppellEgf (Polynomial.C q) huC,
    qAppellEgf_mul_qAppellEgf (Polynomial.C q) huC]
  congr 1
  funext n
  rw [Polynomial.iteratedQAppellSeq_eq_qAppellSeq q a b n, Polynomial.qAppellSeq_def,
    Polynomial.qBinomConv_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hqb : QAnalogue.qBinom (Polynomial.C q) n k = Polynomial.C (QAnalogue.qBinom q n k) := by
    simpa using (QAnalogue.map_qBinom (Polynomial.C : R →+* Polynomial R) q n k).symm
  have hconv :
      Polynomial.qBinomConv (Polynomial.C q) (fun n ↦ Polynomial.C (a n))
          (fun n ↦ Polynomial.C (b n)) k =
        Polynomial.C (Polynomial.qBinomConv q a b k) := by
    rw [Polynomial.qBinomConv_def, Polynomial.qBinomConv_def, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hqb' : QAnalogue.qBinom (Polynomial.C q) k j =
        Polynomial.C (QAnalogue.qBinom q k j) := by
      simpa using (QAnalogue.map_qBinom (Polynomial.C : R →+* Polynomial R) q k j).symm
    simp only [hqb', ← Polynomial.C_mul]
  rw [hqb, hconv, ← Polynomial.C_mul]

end QExpGenFun

/-- The multiplicative submonoid of formal power series `f : R⟦X⟧` with `constantCoeff f = 1`. -/
def unitConstantSubmonoid (R : Type*) [CommSemiring R] : Submonoid R⟦X⟧ where
  carrier := { f : R⟦X⟧ | constantCoeff f = 1 }
  mul_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
    rw [ha, hb, one_mul]
  one_mem' := by simp

@[simp]
theorem mem_unitConstantSubmonoid {R : Type*} [CommSemiring R] {f : R⟦X⟧} :
    f ∈ unitConstantSubmonoid R ↔ constantCoeff f = 1 := Iff.rfl

section QExpGenFunEquiv

variable {R : Type*} [CommRing R]

/-- Multiplicative monoid (hence group) isomorphism between `NormalizedQAppell R q` (under
$q$-umbral composition) and `unitConstantSubmonoid R`, whenever every `[n]_q!` is invertible in
`R` (Al-Salam's abelian group theorem). -/
noncomputable def normalizedQAppellMulEquiv (q : R)
    (hu : ∀ n : ℕ, IsUnit (QAnalogue.qFactorial q n)) :
    Polynomial.NormalizedQAppell R q ≃* unitConstantSubmonoid R where
  toFun x := ⟨qAppellEgf q x.coeff, by
    rw [mem_unitConstantSubmonoid, ← coeff_zero_eq_constantCoeff_apply, coeff_qAppellEgf,
      x.coeff_zero]
    simp⟩
  invFun f := ⟨fun n ↦ QAnalogue.qFactorial q n * coeff n (f : R⟦X⟧), by
    have hf0 := f.property
    rw [mem_unitConstantSubmonoid, ← coeff_zero_eq_constantCoeff_apply] at hf0
    simp [hf0]⟩
  left_inv x := by
    ext n
    simp only [coeff_qAppellEgf]
    rw [mul_comm (QAnalogue.qFactorial q n), mul_assoc, Ring.inverse_mul_cancel _ (hu n), mul_one]
  right_inv f := by
    ext n
    simp only [coeff_qAppellEgf]
    rw [mul_comm (QAnalogue.qFactorial q n), mul_assoc, Ring.mul_inverse_cancel _ (hu n), mul_one]
  map_mul' x y := by
    ext n
    change coeff n (qAppellEgf q (x * y).coeff) =
      coeff n (qAppellEgf q x.coeff * qAppellEgf q y.coeff)
    rw [Polynomial.NormalizedQAppell.coeff_mul, qAppellEgf_mul_qAppellEgf q hu]

end QExpGenFunEquiv

end PowerSeries

/-! ### Universal determinant theorem and inversion recurrences -/

namespace Matrix

section DeterminantFormula

variable {R : Type*} [CommRing R]

/-- The `(n + 1) × (n + 1)` matrix whose determinant gives
`(-1)^n * beta 0 ^ (n + 1) * A^[2]_n(x)`:
- row `0`: `(1, A2 1, A2 2, ..., A2 n)` (assuming `A2 0 = 1`);
- row `1`: `(beta 0, beta 1, ..., beta n)`;
- row `r + 1` (`1 ≤ r < n`): `0` for `j < r`, and `qBinom q j r * beta (j - r)` for `j ≥ r`. -/
noncomputable def qAppellDetMatrix (q : R) (A2 beta : ℕ → R) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i j : Fin (n + 1)) ↦
    if (i : ℕ) = 0 then if (j : ℕ) = 0 then 1 else A2 j
    else if (j : ℕ) < (i : ℕ) - 1 then 0
    else QAnalogue.qBinom q j ((i : ℕ) - 1) * beta ((j : ℕ) - ((i : ℕ) - 1))

theorem qAppellDetMatrix_def (q : R) (A2 beta : ℕ → R) (n : ℕ) :
    qAppellDetMatrix q A2 beta n =
      Matrix.of fun (i j : Fin (n + 1)) ↦
        if (i : ℕ) = 0 then if (j : ℕ) = 0 then 1 else A2 j
        else if (j : ℕ) < (i : ℕ) - 1 then 0
        else QAnalogue.qBinom q j ((i : ℕ) - 1) * beta ((j : ℕ) - ((i : ℕ) - 1)) := rfl

@[simp, grind =]
theorem qAppellDetMatrix_apply (q : R) (A2 beta : ℕ → R) (n : ℕ) (i j : Fin (n + 1)) :
    qAppellDetMatrix q A2 beta n i j =
      if (i : ℕ) = 0 then if (j : ℕ) = 0 then 1 else A2 j
      else if (j : ℕ) < (i : ℕ) - 1 then 0
      else QAnalogue.qBinom q j ((i : ℕ) - 1) * beta ((j : ℕ) - ((i : ℕ) - 1)) := rfl

/-- Ring-homomorphism naturality of `Matrix.qAppellDetMatrix` under `Matrix.map`. -/
theorem map_qAppellDetMatrix {S : Type*} [CommRing S] (f : R →+* S) (q : R) (A2 beta : ℕ → R)
    (n : ℕ) :
    (qAppellDetMatrix q A2 beta n).map f =
      qAppellDetMatrix (f q) (fun k ↦ f (A2 k)) (fun k ↦ f (beta k)) n := by
  ext i j
  rw [map_apply, qAppellDetMatrix_apply, qAppellDetMatrix_apply]
  split_ifs <;> simp [QAnalogue.map_qBinom]

private lemma det_updateCol_eq_of_lowerTriangular {n : ℕ} (L : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hL_lt : ∀ i j : Fin (n + 1), (i : ℕ) < j → L i j = 0)
    (u : Fin (n + 1) → R) :
    (L.updateCol (Fin.last n) (L *ᵥ u)).det =
      u (Fin.last n) * ∏ i : Fin (n + 1), L i i := by
  have hcol : L *ᵥ u = fun i ↦ ∑ k : Fin (n + 1), u k • L i k := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  rw [hcol, Matrix.det_updateCol_sum, smul_eq_mul,
    Matrix.det_of_isLowerTriangular L fun i j hij ↦ hL_lt i j hij]

/-- **Characteristic-free determinant identity** (generalizing the determinant representation to any
commutative ring without division by `beta 0`): if `A2 0 = 1` and `u : ℕ → R` satisfies
`∑ k ≤ m, qBinom q m k * beta (m - k) * u k = A2 m` for all `m ≤ n`, then
`beta 0 ^ (n + 1) * u n = (-1) ^ n * (qAppellDetMatrix q A2 beta n).det`. -/
theorem pow_mul_eq_det_qAppellDetMatrix (q : R) (A2 beta u : ℕ → R) (n : ℕ)
    (hA20 : A2 0 = 1)
    (hsys : ∀ m ≤ n, ∑ k ∈ Finset.range (m + 1),
      QAnalogue.qBinom q m k * beta (m - k) * u k = A2 m) :
    beta 0 ^ (n + 1) * u n = (-1 : R) ^ n * (qAppellDetMatrix q A2 beta n).det := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun (m k : Fin (n + 1)) ↦
      if (k : ℕ) ≤ m then QAnalogue.qBinom q m k * beta ((m : ℕ) - k) else 0
  have hL_lt : ∀ i j : Fin (n + 1), (i : ℕ) < j → L i j = 0 := fun i j hij ↦ by
    simp only [L, Matrix.of_apply, ite_eq_right (not_le.mpr hij)]
  have hL_diag : ∏ i : Fin (n + 1), L i i = beta 0 ^ (n + 1) := by
    have hdiag : ∀ i : Fin (n + 1), L i i = beta 0 := fun i ↦ by
      simp [L, QAnalogue.qBinom_self]
    simp [hdiag, Finset.prod_const]
  let uFin : Fin (n + 1) → R := fun k ↦ u k
  have hmul : L *ᵥ uFin = fun m : Fin (n + 1) ↦ A2 m := by
    ext m
    rw [Matrix.mulVec, dotProduct]
    have hfin :
        (∑ k : Fin (n + 1), L m k * uFin k) =
          ∑ k ∈ Finset.range ((m : ℕ) + 1), QAnalogue.qBinom q m k * beta ((m : ℕ) - k) * u k := by
      classical
      have hflt :
          (∑ k : Fin (n + 1), L m k * uFin k) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ (k : ℕ) ≤ m), L m k * uFin k := by
        refine (Finset.sum_filter_of_ne (s := Finset.univ)
          (p := fun k : Fin (n + 1) ↦ (k : ℕ) ≤ m) fun k _ hne ↦ ?_).symm
        by_contra hnot
        simp only [L, Matrix.of_apply, ite_eq_right hnot, zero_mul] at hne
        exact hne rfl
      rw [hflt, ← Fin.sum_univ_eq_sum_range (fun k ↦
        QAnalogue.qBinom q m k * beta ((m : ℕ) - k) * u k)]
      refine Finset.sum_bij (fun k hk ↦ ⟨(k : ℕ), by
          have hk' := (Finset.mem_filter.mp hk).2
          exact Nat.lt_succ_of_le hk'⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ _ k₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun r _ ↦ ⟨⟨r.val, lt_of_lt_of_le r.isLt m.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp r.isLt⟩, rfl⟩)
        (fun k hk ↦ by
          have hk' : (k : ℕ) ≤ m := (Finset.mem_filter.mp hk).2
          simp only [L, Matrix.of_apply, uFin, ite_eq_left hk'])
    rw [hfin]
    exact hsys m (Nat.lt_succ_iff.mp m.isLt)
  have hdetL := det_updateCol_eq_of_lowerTriangular L hL_lt uFin
  rw [hmul, hL_diag, mul_comm] at hdetL
  let B := (L.updateCol (Fin.last n) (fun m : Fin (n + 1) ↦ A2 m))ᵀ
  have hBdet : B.det = beta 0 ^ (n + 1) * u n := by
    rw [Matrix.det_transpose]
    exact hdetL.trans (by simp [uFin])
  let rotInv : Equiv.Perm (Fin (n + 1)) := (finRotate (n + 1))⁻¹
  have hsub : B.submatrix rotInv id = qAppellDetMatrix q A2 beta n := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, B, Matrix.transpose_apply, Matrix.updateCol_apply,
      qAppellDetMatrix_apply]
    rcases i with ⟨_ | k, hk⟩
    · have hrot : rotInv ⟨0, hk⟩ = Fin.last n := by
        change (finRotate (n + 1)).symm ⟨0, hk⟩ = Fin.last n
        rw [Equiv.symm_apply_eq]
        exact (finRotate_last (n := n)).symm
      rw [hrot]
      simp only [↓reduceIte]
      by_cases hj : (j : ℕ) = 0
      · simp [hj, hA20]
      · simp [hj]
    · have hlt : (⟨k, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by simp [Fin.ext_iff]; omega
      have hval : finRotate (n + 1) ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
        ext
        rw [coe_finRotate_of_ne_last hlt]
      have hrot : rotInv ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
        change (finRotate (n + 1)).symm ⟨k + 1, hk⟩ = ⟨k, by omega⟩
        rw [Equiv.symm_apply_eq]
        exact hval.symm
      rw [hrot, ite_eq_right hlt]
      simp only [L, Matrix.of_apply, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
      by_cases hjk : (j : ℕ) < k
      · have hk1 : ¬ (k ≤ (j : ℕ)) := by omega
        simp [hjk, hk1]
      · have hkj : k ≤ (j : ℕ) := by omega
        simp [hjk, hkj]
  have hdet_perm : (qAppellDetMatrix q A2 beta n).det =
      (Equiv.Perm.sign rotInv : R) * B.det := by
    rw [← hsub, Matrix.det_permute]
  have hsign : (Equiv.Perm.sign rotInv : R) = (-1 : R) ^ n := by
    dsimp [rotInv]
    rw [Equiv.Perm.sign_inv, sign_finRotate]
    simp only [Nat.add_sub_cancel, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [hdet_perm, hsign, hBdet, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul]

/-- **Characteristic-free determinant identity for 2-iterated $q$-Appell polynomials**:
if `b 0 = 1`, `a 0 * beta 0 = 1`, and `beta = qReciprocalSeq q a (beta 0)` (or any reciprocal
sequence satisfying `qBinomConv q a beta = qDeltaSeq R`), then
`beta 0 ^ (n + 1) * iteratedQAppellSeq q a b n =
  (-1) ^ n * (qAppellDetMatrix q (qAppellSeq q b) beta n).det`. -/
theorem pow_mul_iteratedQAppellSeq_eq_det (q : R) (a b beta : ℕ → R) (n : ℕ)
    (hb0 : b 0 = 1) (hrec : Polynomial.qBinomConv q a beta = Polynomial.qDeltaSeq R) :
    Polynomial.C (beta 0 ^ (n + 1)) * Polynomial.iteratedQAppellSeq q a b n =
      (-1 : Polynomial R) ^ n *
        (qAppellDetMatrix (Polynomial.C q) (Polynomial.qAppellSeq q b)
          (fun k ↦ Polynomial.C (beta k)) n).det := by
  have hsys : ∀ m ≤ n, ∑ k ∈ Finset.range (m + 1),
      QAnalogue.qBinom (Polynomial.C q) m k * Polynomial.C (beta (m - k)) *
        Polynomial.iteratedQAppellSeq q a b k =
      Polynomial.qAppellSeq q b m := fun m _ ↦ by
    have hqb : ∀ k, QAnalogue.qBinom (Polynomial.C q) m k =
        Polynomial.C (QAnalogue.qBinom q m k) := fun k ↦ by
      simpa using (QAnalogue.map_qBinom (Polynomial.C : R →+* Polynomial R) q m k).symm
    have heq :
        (∑ k ∈ Finset.range (m + 1), QAnalogue.qBinom (Polynomial.C q) m k *
            Polynomial.C (beta (m - k)) * Polynomial.iteratedQAppellSeq q a b k) =
          Polynomial.qAppellSeq q
            (Polynomial.qBinomConv q (Polynomial.qBinomConv q a b) beta) m := by
      have hcomp :=
        Polynomial.qUmbralComp_qAppellSeq q beta (Polynomial.qBinomConv q a b) m
      rw [Polynomial.qUmbralComp_def] at hcomp
      rw [Polynomial.qBinomConv_comm, ← hcomp]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Polynomial.coeff_qAppellSeq, ite_eq_left hkm,
        Polynomial.iteratedQAppellSeq_eq_qAppellSeq q a b k, hqb, ← Polynomial.C_mul]
    rw [heq, Polynomial.qBinomConv_assoc, Polynomial.qBinomConv_comm q b beta,
      ← Polynomial.qBinomConv_assoc, hrec, Polynomial.qBinomConv_qDeltaSeq_left]
  have h0 : Polynomial.qAppellSeq q b 0 = 1 := by simp [hb0]
  have hdet := pow_mul_eq_det_qAppellDetMatrix (Polynomial.C q) (Polynomial.qAppellSeq q b)
    (fun k ↦ Polynomial.C (beta k)) (Polynomial.iteratedQAppellSeq q a b) n h0 hsys
  simpa only [map_pow] using hdet

/-- Field / division form of the determinant representation for 2-iterated $q$-Appell polynomials:
over any field `K`, if `b 0 = 1`, `beta 0 ≠ 0`, and `qBinomConv q a beta = qDeltaSeq K`, then for
every `n : ℕ`,
`iteratedQAppellSeq q a b n = (-1) ^ n / C (beta 0 ^ (n + 1)) * (qAppellDetMatrix ...).det`. -/
theorem iteratedQAppellSeq_eq_div_det {K : Type*} [Field K] (q : K) (a b beta : ℕ → K) (n : ℕ)
    (hb0 : b 0 = 1) (hbeta0 : beta 0 ≠ 0)
    (hrec : Polynomial.qBinomConv q a beta = Polynomial.qDeltaSeq K) :
    Polynomial.iteratedQAppellSeq q a b n =
      Polynomial.C ((-1 : K) ^ n / beta 0 ^ (n + 1)) *
        (qAppellDetMatrix (Polynomial.C q) (Polynomial.qAppellSeq q b)
          (fun k ↦ Polynomial.C (beta k)) n).det := by
  have h := pow_mul_iteratedQAppellSeq_eq_det q a b beta n hb0 hrec
  have hu : IsUnit (Polynomial.C (beta 0 ^ (n + 1))) :=
    Polynomial.isUnit_C.mpr (pow_ne_zero (n + 1) hbeta0).isUnit
  apply hu.mul_left_cancel
  have hcancel : Polynomial.C (beta 0 ^ (n + 1)) * Polynomial.C ((-1 : K) ^ n / beta 0 ^ (n + 1)) =
      (-1 : Polynomial K) ^ n := by
    rw [← Polynomial.C_mul, mul_div_cancel₀ _ (pow_ne_zero (n + 1) hbeta0), map_pow, map_neg,
      map_one]
  rw [h, ← mul_assoc, hcancel]

/-- Field / division form for a single $q$-Appell sequence:
if `qBinomConv q a beta = qDeltaSeq K` with `beta 0 ≠ 0`, then
`qAppellSeq q a n = C ((-1)^n / beta 0 ^ (n + 1)) * (qAppellDetMatrix ...).det`. -/
theorem qAppellSeq_eq_div_det {K : Type*} [Field K] (q : K) (a beta : ℕ → K) (n : ℕ)
    (hbeta0 : beta 0 ≠ 0) (hrec : Polynomial.qBinomConv q a beta = Polynomial.qDeltaSeq K) :
    Polynomial.qAppellSeq q a n =
      Polynomial.C ((-1 : K) ^ n / beta 0 ^ (n + 1)) *
        (qAppellDetMatrix (Polynomial.C q) (fun k ↦ Polynomial.X ^ k)
          (fun k ↦ Polynomial.C (beta k)) n).det := by
  have h := iteratedQAppellSeq_eq_div_det q a (Polynomial.qDeltaSeq K) beta n rfl hbeta0 hrec
  have hit : Polynomial.iteratedQAppellSeq q a (Polynomial.qDeltaSeq K) n =
      Polynomial.qAppellSeq q a n := by
    rw [Polynomial.iteratedQAppellSeq_eq_qAppellSeq, Polynomial.qBinomConv_qDeltaSeq_right]
  have hseq : Polynomial.qAppellSeq q (Polynomial.qDeltaSeq K) = fun k ↦ Polynomial.X ^ k := by
    funext k; exact Polynomial.qAppellSeq_qDeltaSeq q k
  rwa [hit, hseq] at h

end DeterminantFormula

end Matrix

namespace Polynomial

section InversionRecurrences

variable {R : Type*} [CommRing R]

/-- Inversion recurrence for $q$-Appell polynomials:
`C (beta 0) * qAppellSeq q a n =
  X ^ n - ∑ k < n, C (qBinom q n k * beta (n - k)) * qAppellSeq q a k`. -/
theorem mul_qAppellSeq_eq_X_pow_sub (q : R) (a beta : ℕ → R)
    (hrec : qBinomConv q a beta = qDeltaSeq R) (n : ℕ) :
    C (beta 0) * qAppellSeq q a n =
      X ^ n -
        ∑ k ∈ Finset.range n, C (QAnalogue.qBinom q n k * beta (n - k)) * qAppellSeq q a k := by
  have hsum :
      (∑ k ∈ Finset.range (n + 1), C (QAnalogue.qBinom q n k * beta (n - k)) * qAppellSeq q a k) =
        X ^ n := by
    have hL :
        (∑ k ∈ Finset.range (n + 1), C (QAnalogue.qBinom q n k * beta (n - k)) * qAppellSeq q a k) =
          qUmbralComp (qAppellSeq q beta) (qAppellSeq q a) n := by
      rw [qUmbralComp_def]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [coeff_qAppellSeq, ite_eq_left hkn]
    rw [hL, qUmbralComp_qAppellSeq, qBinomConv_comm, hrec, qAppellSeq_qDeltaSeq]
  rw [Finset.sum_range_succ, Nat.sub_self, QAnalogue.qBinom_self, one_mul] at hsum
  exact eq_sub_of_add_eq' hsum

/-- Monomial expansion into $q$-Appell polynomials:
`X ^ n = ∑ k ≤ n, C (qBinom q n k * beta (n - k)) * qAppellSeq q a k`. -/
theorem X_pow_eq_sum_qAppellSeq (q : R) (a beta : ℕ → R)
    (hrec : qBinomConv q a beta = qDeltaSeq R) (n : ℕ) :
    X ^ n =
      ∑ k ∈ Finset.range (n + 1), C (QAnalogue.qBinom q n k * beta (n - k)) * qAppellSeq q a k := by
  have h := mul_qAppellSeq_eq_X_pow_sub q a beta hrec n
  rw [Finset.sum_range_succ, Nat.sub_self, QAnalogue.qBinom_self, one_mul, add_comm]
  exact eq_add_of_sub_eq h.symm

/-- Inversion identity for 2-iterated $q$-Appell polynomials:
`qAppellSeq q b n = ∑ k ≤ n, C (qBinom q n k * beta (n - k)) * iteratedQAppellSeq q a b k`. -/
theorem qAppellSeq_eq_sum_iteratedQAppellSeq (q : R) (a b beta : ℕ → R)
    (hrec : qBinomConv q a beta = qDeltaSeq R) (n : ℕ) :
    qAppellSeq q b n =
      ∑ k ∈ Finset.range (n + 1),
        C (QAnalogue.qBinom q n k * beta (n - k)) * iteratedQAppellSeq q a b k := by
  have hsum :
      (∑ k ∈ Finset.range (n + 1),
          C (QAnalogue.qBinom q n k * beta (n - k)) * iteratedQAppellSeq q a b k) =
        qAppellSeq q (qBinomConv q (qBinomConv q a b) beta) n := by
    have hL :
        (∑ k ∈ Finset.range (n + 1),
            C (QAnalogue.qBinom q n k * beta (n - k)) * iteratedQAppellSeq q a b k) =
          qUmbralComp (qAppellSeq q beta) (qAppellSeq q (qBinomConv q a b)) n := by
      rw [qUmbralComp_def]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [coeff_qAppellSeq, ite_eq_left hkn, iteratedQAppellSeq_eq_qAppellSeq q a b k]
    rw [hL, qUmbralComp_qAppellSeq, qBinomConv_comm]
  rw [hsum, qBinomConv_assoc, qBinomConv_comm q b beta, ← qBinomConv_assoc, hrec,
    qBinomConv_qDeltaSeq_left]

/-- Inversion recurrence for 2-iterated $q$-Appell polynomials:
`C (beta 0) * iteratedQAppellSeq q a b n =
  qAppellSeq q b n - ∑ k < n, C (qBinom q n k * beta (n - k)) * iteratedQAppellSeq q a b k`. -/
theorem mul_iteratedQAppellSeq_eq_sub (q : R) (a b beta : ℕ → R)
    (hrec : qBinomConv q a beta = qDeltaSeq R) (n : ℕ) :
    C (beta 0) * iteratedQAppellSeq q a b n =
      qAppellSeq q b n -
        ∑ k ∈ Finset.range n,
          C (QAnalogue.qBinom q n k * beta (n - k)) * iteratedQAppellSeq q a b k := by
  have h := qAppellSeq_eq_sum_iteratedQAppellSeq q a b beta hrec n
  rw [Finset.sum_range_succ, Nat.sub_self, QAnalogue.qBinom_self, one_mul] at h
  exact eq_sub_of_add_eq' h.symm

end InversionRecurrences

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Sharpness witness for `isQAppell_eq_qAppellSeq`: when `q = -1` over `ℚ`, `[2]_{-1} = 0` is
not regular, and `P k = if k < 2 then X ^ k else 0` satisfies `IsQAppell (-1)` while differing at
`n = 2` from `qAppellSeq (-1) (fun k ↦ (P k).eval 0) 2 = X ^ 2`. -/
theorem exists_isQAppell_ne_qAppellSeq_of_not_regular :
    ∃ P : ℕ → ℚ[X], IsQAppell (-1 : ℚ) P ∧
      P 2 ≠ qAppellSeq (-1 : ℚ) (fun k ↦ (P k).eval 0) 2 := by
  let P : ℕ → ℚ[X] := fun k ↦ if k < 2 then X ^ k else 0
  have hq2 : QAnalogue.qInt (-1 : ℚ) 2 = 0 := by simp [QAnalogue.qInt_succ]
  refine ⟨P, ⟨by simp [P], fun n ↦ ?_⟩, ?_⟩
  · rcases n with _ | _ | n
    · simp [P]
    · simp [P, hq2]
    · have h1 : ¬ (n + 3 < 2) := by omega
      have h2 : ¬ (n + 2 < 2) := by omega
      change QAnalogue.polyQDeriv (-1 : ℚ) (if n + 3 < 2 then X ^ (n + 3) else 0) =
        C (QAnalogue.qInt (-1 : ℚ) (n + 3)) * (if n + 2 < 2 then X ^ (n + 2) else 0)
      rw [ite_eq_right h1, ite_eq_right h2, map_zero, mul_zero]
  · intro heq
    have hc := congrArg (fun f : ℚ[X] ↦ f.coeff 2) heq
    have hL : (P 2).coeff 2 = 0 := by simp [P]
    have hR : (qAppellSeq (-1 : ℚ) (fun k ↦ (P k).eval 0) 2).coeff 2 = 1 := by
      rw [coeff_qAppellSeq, ite_eq_left le_rfl, Nat.sub_self, QAnalogue.qBinom_self, one_mul]
      simp [P]
    rw [hL, hR] at hc
    exact zero_ne_one hc

/-- Positive intended-domain witness over `ℚ` at `q = 1 / 2`: explicit degree-`2` evaluation and
determinant verification for `a k = [k + 1]_{1/2}⁻¹` and `b k = if k = 0 then 1 else -1 / 2`. -/
theorem qAppellSeq_half_witness :
    let q : ℚ := 1 / 2
    let a : ℕ → ℚ := fun k ↦ (QAnalogue.qInt q (k + 1))⁻¹
    let b : ℕ → ℚ := fun k ↦ if k = 0 then 1 else (-1 / 2 : ℚ)
    let beta : ℕ → ℚ := Polynomial.qReciprocalSeq q a 1
    IsQAppell q (iteratedQAppellSeq q a b) ∧
      qAppellSeq q a 2 = X ^ 2 + C (1 : ℚ) * X + C (4 / 7 : ℚ) ∧
      iteratedQAppellSeq q a b 2 =
        (Matrix.qAppellDetMatrix (C q) (qAppellSeq q b) (fun k ↦ C (beta k)) 2).det := by
  refine ⟨isQAppell_iteratedQAppellSeq _ (by simp) rfl, ?_, ?_⟩
  · ext m
    rw [coeff_qAppellSeq]
    rcases m with _ | _ | _ | m
    · norm_num [QAnalogue.qInt_succ, QAnalogue.qBinom_zero_right]
    · norm_num [QAnalogue.qInt_succ, QAnalogue.qBinom_one_right]
    · simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.sub_self, QAnalogue.qBinom_self, one_mul,
        map_one, coeff_add, coeff_X_pow, coeff_X, coeff_C, Nat.reduceEqDiff,
        add_zero, zero_add]
      norm_num [QAnalogue.qInt_succ]
    · have hm : ¬ (m + 3 ≤ 2) := by omega
      rw [ite_eq_right hm]
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      have h1 : m + 3 ≠ 2 := by omega
      simp [h1]
  · have hbeta0 : Polynomial.qReciprocalSeq (1 / 2 : ℚ)
        (fun k ↦ (QAnalogue.qInt (1 / 2 : ℚ) (k + 1))⁻¹) 1 0 ≠ 0 := by
      simp [qReciprocalSeq_zero]
    have hdet := Matrix.iteratedQAppellSeq_eq_div_det (1 / 2 : ℚ)
      (fun k ↦ (QAnalogue.qInt (1 / 2 : ℚ) (k + 1))⁻¹)
      (fun k ↦ if k = 0 then 1 else (-1 / 2 : ℚ))
      (Polynomial.qReciprocalSeq (1 / 2 : ℚ)
        (fun k ↦ (QAnalogue.qInt (1 / 2 : ℚ) (k + 1))⁻¹) 1)
      2 rfl hbeta0 (qBinomConv_qReciprocalSeq (1 / 2 : ℚ) (by simp))
    simpa [qReciprocalSeq_zero] using hdet

end Witnesses

end Polynomial
