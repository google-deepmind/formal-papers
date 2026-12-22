module

public import PaperLib.Analysis.Interlacing.Basic
public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

import PaperLib.Analysis.Interlacing.Wagner
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Basis Transformations, Pochhammer Operators, and Triangular Matrices

Formalizes polynomial basis transformations, infinite lower-triangular matrix multiplication and row
generating polynomials, Brenti's falling-factorial real-rootedness theorem (F. Brenti, *Mem. Amer.
Math. Soc.* 413, 1989) with its Stirling second-kind exponential generating function and basis
transformation, and the Su--Yang--Zhang simple-root preservation theorem for generalized ascending
Pochhammer bases (X.-T. Su, D.-Y. Yang, and W.-W. Zhang, *Australas. J. Combin.* 56, 2013).

## Main declarations

- `Polynomial.SplitsNonpos`, `Polynomial.basisTransform`, `Polynomial.basisTransform_comp`,
  `Matrix.triMul`, `Matrix.triPow`, `Matrix.rowGenPoly`, `Matrix.rowGenPoly_triMul`,
  `Matrix.rowGenPoly_triMul_one` (with `_def`, `@[simp]`/`_apply`, associativity).
- `Polynomial.stirlingThetaOp`, `Polynomial.isNonposRealRooted_stirlingThetaOp`,
  `Polynomial.stirlingSecondPoly`, `PowerSeries.hasGenFun_stirlingSecondPoly`,
  `Polynomial.descToMonomial`, `Polynomial.monomialToDesc`,
  `Polynomial.splitsNonpos_descToMonomial`, `Polynomial.splitsNonpos_stirlingSecondTransform`.
- `Polynomial.genAscPochhammer`, `Polynomial.suShiftOp`,
  `Polynomial.isNonposRealRooted_nodup_suShiftOp`,
  `Polynomial.splitsNonpos_nodup_genAscPochhammerTransform`, plus concrete positive and sharpness
  witnesses.

## References

* Jianxi Mao, Lijie Wang, *The Narayana transformation*, arXiv:2607.01572 (2026) (source
  licensed under CC BY 4.0).
-/

public section
open Finset
/-! ### Nonpositive splitting polynomials and basis transformations -/
namespace Polynomial
section SplitsNonpos
/-- A real polynomial splits with nonpositive roots if it splits over `ℝ` and all roots are `≤ 0`.
-/
def SplitsNonpos (f : ℝ[X]) : Prop := f.Splits ∧ ∀ r ∈ f.roots, r ≤ 0

lemma splitsNonpos_def (f : ℝ[X]) : f.SplitsNonpos = (f.Splits ∧ ∀ r ∈ f.roots, r ≤ 0) := by rfl

@[simp, grind =] lemma splitsNonpos_iff (f : ℝ[X]) :
    f.SplitsNonpos ↔ f.Splits ∧ ∀ r ∈ f.roots, r ≤ 0 := Iff.rfl

/-- The zero polynomial splits with nonpositive roots. -/
lemma splitsNonpos_zero : (0 : ℝ[X]).SplitsNonpos := ⟨Splits.zero, by simp⟩

/-- Every constant polynomial splits with nonpositive roots. -/
lemma splitsNonpos_C (c : ℝ) : (C c).SplitsNonpos := ⟨Splits.C c, by simp⟩

/-- The indeterminate `X` splits with nonpositive roots. -/
lemma splitsNonpos_X : (X : ℝ[X]).SplitsNonpos :=
  ⟨Splits.X, fun r hr ↦ by simp [roots_X] at hr; linarith⟩

/-- Products of polynomials that split with nonpositive roots split with nonpositive roots. -/
lemma splitsNonpos_mul {f g : ℝ[X]} (hf : f.SplitsNonpos) (hg : g.SplitsNonpos) :
    (f * g).SplitsNonpos := by
  by_cases hf0 : f = 0; · subst hf0; simp
  by_cases hg0 : g = 0; · subst hg0; simp
  refine ⟨hf.1.mul hg.1, fun r hr ↦ ?_⟩
  rw [roots_mul (mul_ne_zero hf0 hg0), Multiset.mem_add] at hr; exact hr.elim (hf.2 r) (hg.2 r)

/-- Scaling by a constant preserves `SplitsNonpos`. -/
lemma splitsNonpos_C_mul (c : ℝ) {f : ℝ[X]} (hf : f.SplitsNonpos) : (C c * f).SplitsNonpos :=
  splitsNonpos_mul (splitsNonpos_C c) hf

private lemma splitsNonpos_neg_iff (f : ℝ[X]) : (-f).SplitsNonpos ↔ f.SplitsNonpos := by
  simp only [splitsNonpos_iff, roots_neg]
  exact ⟨fun ⟨hs, hr⟩ ↦ ⟨by simpa using hs.neg, hr⟩, fun ⟨hs, hr⟩ ↦ ⟨hs.neg, hr⟩⟩

/-- Monomial powers `X ^ k` split with nonpositive roots. -/
lemma splitsNonpos_X_pow (k : ℕ) : (X ^ k : ℝ[X]).SplitsNonpos := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ']; exact splitsNonpos_mul splitsNonpos_X ih

/-- Every nonpositive real-rooted polynomial splits with nonpositive roots. -/
lemma IsNonposRealRooted.splitsNonpos {f : ℝ[X]} (hf : f.IsNonposRealRooted) :
    f.SplitsNonpos := ⟨hf.splits, fun _ hr ↦ hf.root_le_zero hr⟩

/-- For polynomials with strictly positive leading coefficient, `SplitsNonpos` is equivalent to
`IsNonposRealRooted`. -/
lemma splitsNonpos_iff_isNonposRealRooted_of_pos {f : ℝ[X]} (hf : 0 < f.leadingCoeff) :
    f.SplitsNonpos ↔ f.IsNonposRealRooted :=
  ⟨fun h ↦ (isNonposRealRooted_iff f).mpr ⟨(isPosLeadRealRooted_iff f).mpr ⟨h.1, hf⟩, h.2⟩,
    IsNonposRealRooted.splitsNonpos⟩

/-- Any splitting polynomial with nonnegative coefficients splits with nonpositive roots. -/
theorem splitsNonpos_of_splits_of_coeff_nonneg {f : ℝ[X]} (hf : f.Splits)
    (hcoeff : ∀ k, 0 ≤ f.coeff k) : f.SplitsNonpos := by
  by_cases hf0 : f = 0; · subst hf0; exact splitsNonpos_zero
  exact (IsPosLeadRealRooted.isNonposRealRooted_of_coeff_nonneg ((isPosLeadRealRooted_iff f).mpr
    ⟨hf, leadingCoeff_pos_of_coeff_nonneg hf0 hcoeff⟩) hcoeff).splitsNonpos

/-- Precomposing a `SplitsNonpos` polynomial with `a * X + d` (`a > 0`, `d ≥ 0`) preserves
`SplitsNonpos`. -/
theorem splitsNonpos_comp_linear {f : ℝ[X]} (hf : f.SplitsNonpos) {a d : ℝ} (ha : 0 < a)
    (hd : 0 ≤ d) : (f.comp (C a * X + C d)).SplitsNonpos := by
  by_cases hf0 : f = 0; · subst hf0; simp
  set g : ℝ[X] := C a * X + C d
  have h1 : (C a * X : ℝ[X]).natDegree = 1 := natDegree_C_mul_X (a := a) ha.ne'
  have hgnat : g.natDegree = 1 := by
    rw [show g = C a * X + C d from rfl,
      natDegree_add_eq_left_of_natDegree_lt (by simp [h1] : (C d : ℝ[X]).natDegree < _), h1]
  have hglc : g.leadingCoeff = a := by
    rw [show g = C a * X + C d from rfl, add_comm, leadingCoeff_add_of_degree_lt (by
      simpa [degree_C_mul_X ha.ne'] using degree_C_le.trans_lt (by simp : (0 : WithBot ℕ) < 1)),
      leadingCoeff_C_mul_X]
  have hcomp_ne : f.comp g ≠ 0 := fun h0 ↦ hf0 <| Polynomial.funext fun y ↦ by
    have hgy : g.eval ((y - d) / a) = y := by
      simp only [g, eval_add, eval_mul, eval_C, eval_X]; field_simp [ha.ne']; ring
    simpa [eval_comp, eval_zero, hgy] using congrArg (eval ((y - d) / a)) h0
  refine ⟨hf.1.comp_of_natDegree_le_one_of_invertible hgnat.le
    (hglc ▸ invertibleOfNonzero ha.ne'), fun r hr ↦ ?_⟩
  have har : a * r + d ≤ 0 := hf.2 _ ((mem_roots hf0).mpr
    (by simpa [g] using (mem_roots hcomp_ne).mp hr)); nlinarith
end SplitsNonpos
section BasisTransform
private lemma linearMap_eq_of_X_pow {R : Type*} [Semiring R] {M : Type*} [AddCommMonoid M]
    [Module R M] {f g : R[X] →ₗ[R] M} (h : ∀ n, f (X ^ n) = g (X ^ n)) : f = g :=
  lhom_ext' fun n ↦ LinearMap.ext fun a ↦ by
    simp only [LinearMap.comp_apply, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, h]

/-- The `R`-linear basis transformation `p ↦ ∑ k, p.coeff k • B k` sending `X^k ↦ B k`. -/
noncomputable def basisTransform {R : Type*} [Semiring R] (B : ℕ → R[X]) : R[X] →ₗ[R] R[X] :=
  lsum fun k ↦ LinearMap.toSpanSingleton R R[X] (B k)

lemma basisTransform_def {R : Type*} [Semiring R] (B : ℕ → R[X]) (p : R[X]) :
    basisTransform B p = ∑ k ∈ p.support, C (p.coeff k) * B k := by
  simp [basisTransform, lsum_apply, sum_def, smul_eq_C_mul]

@[simp] lemma basisTransform_X_pow {R : Type*} [Semiring R] (B : ℕ → R[X]) (k : ℕ) :
    basisTransform B (X ^ k) = B k := by
  rw [← monomial_one_right_eq_X_pow, basisTransform, lsum_apply]; simp

/-- Action of `basisTransform B` on a scaled monomial `C a * X ^ k`. -/
lemma basisTransform_C_mul_X_pow {R : Type*} [Semiring R] (B : ℕ → R[X]) (a : R) (k : ℕ) :
    basisTransform B (C a * X ^ k) = C a * B k := by
  rw [← smul_eq_C_mul, map_smul, basisTransform_X_pow, smul_eq_C_mul]

/-- Expansion of `basisTransform B p` over `Finset.range (p.natDegree + 1)`. -/
lemma basisTransform_eq_sum {R : Type*} [Semiring R] (B : ℕ → R[X]) (p : R[X]) :
    basisTransform B p = ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k) * B k := by
  rw [basisTransform_def]; exact Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (le_natDegree_of_mem_supp k hk))) fun k _ hk ↦ by
      simp [notMem_support_iff.mp hk]

private lemma basisTransform_eq_sum_of_natDegree_le {R : Type*} [Semiring R] (B : ℕ → R[X])
    {p : R[X]} {n : ℕ} (hn : p.natDegree ≤ n) :
    basisTransform B p = ∑ k ∈ Finset.range (n + 1), C (p.coeff k) * B k := by
  rw [basisTransform_eq_sum]
  exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn)) fun k _ hnot ↦ by
    simp only [Finset.mem_range, not_lt] at hnot
    rw [coeff_eq_zero_of_natDegree_lt hnot, map_zero, zero_mul]

/-- Precomposing a polynomial basis `B` with `g` intertwines `basisTransform` with `.comp g`. -/
theorem basisTransform_comp {R : Type*} [CommSemiring R] (B : ℕ → R[X]) (p g : R[X]) :
    basisTransform (fun k ↦ (B k).comp g) p = (basisTransform B p).comp g := by
  rw [basisTransform_def, basisTransform_def, sum_comp]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comp, C_comp]
end BasisTransform
end Polynomial
/-! ### Triangular matrix algebra and row generating polynomials -/
namespace Matrix
open Polynomial
section Triangular
/-- Triangular product `(triMul M N) n k = ∑ i ∈ Icc k n, M n i * N i k`. -/
def triMul {R : Type*} [Semiring R] (M N : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  fun n k ↦ ∑ i ∈ Finset.Icc k n, M n i * N i k

lemma triMul_def {R : Type*} [Semiring R] (M N : Matrix ℕ ℕ R) :
    triMul M N = fun n k ↦ ∑ i ∈ Finset.Icc k n, M n i * N i k := by rfl

@[simp] lemma triMul_apply {R : Type*} [Semiring R] (M N : Matrix ℕ ℕ R) (n k : ℕ) :
    triMul M N n k = ∑ i ∈ Finset.Icc k n, M n i * N i k := by rfl

/-- Iterated triangular power `triPow M r` under `Matrix.triMul`. -/
def triPow {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) : ℕ → Matrix ℕ ℕ R
  | 0 => 1
  | r + 1 => triMul (triPow M r) M

lemma triPow_def {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) (r : ℕ) :
    triPow M r = Nat.rec 1 (fun _ P ↦ triMul P M) r := by
  induction r with | zero => rfl | succ r ih => simp [triPow, ih]

@[simp] lemma triPow_zero {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) : triPow M 0 = 1 := by rfl

@[simp] lemma triPow_succ {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) (r : ℕ) :
    triPow M (r + 1) = triMul (triPow M r) M := by rfl

/-- Every product `triMul M N` is lower triangular. -/
lemma isLowerTriangular_triMul {R : Type*} [Semiring R] (M N : Matrix ℕ ℕ R) :
    (triMul M N).IsLowerTriangular := fun _ _ hnk ↦ by
  simp [triMul_apply, Finset.Icc_eq_empty_of_lt (OrderDual.toDual_lt_toDual.mp hnk)]

/-- Every iterated power `triPow M r` is lower triangular. -/
lemma isLowerTriangular_triPow {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) (r : ℕ) :
    (triPow M r).IsLowerTriangular := by
  cases r with | zero => exact blockTriangular_one | succ r => exact isLowerTriangular_triMul _ _

/-- Associativity of lower-triangular matrix multiplication `triMul`. -/
theorem triMul_assoc {R : Type*} [Semiring R] (M N P : Matrix ℕ ℕ R) :
    triMul (triMul M N) P = triMul M (triMul N P) := by
  ext n k; simp only [triMul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_congr rfl fun j hj ↦ by
        rw [show Finset.Icc j n = (Finset.Icc k n).filter (j ≤ ·) from by
          ext i; simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢; omega, Finset.sum_filter],
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [show Finset.Icc k i = (Finset.Icc k n).filter (· ≤ i) from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_filter] at hi ⊢; omega, Finset.sum_filter]

/-- Right identity `triMul M 1 = M` for lower-triangular matrices. -/
lemma triMul_one {R : Type*} [Semiring R] {M : Matrix ℕ ℕ R} (hM : M.IsLowerTriangular) :
    triMul M 1 = M := by
  ext n k; rw [triMul_apply]; by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [one_apply_ne hik])
      fun hk ↦ (hk (Finset.mem_Icc.mpr ⟨le_rfl, hkn⟩)).elim]; simp
  · rw [Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge hkn), Finset.sum_empty]
    exact (hM (OrderDual.toDual_lt_toDual.mpr (Nat.lt_of_not_ge hkn))).symm

/-- Left identity `triMul 1 M = M` for lower-triangular matrices. -/
lemma one_triMul {R : Type*} [Semiring R] {M : Matrix ℕ ℕ R} (hM : M.IsLowerTriangular) :
    triMul 1 M = M := by
  ext n k; rw [triMul_apply]; by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single n (fun i _ hin ↦ by simp [one_apply_ne hin.symm])
      fun hn ↦ (hn (Finset.mem_Icc.mpr ⟨hkn, le_rfl⟩)).elim]; simp
  · rw [Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge hkn), Finset.sum_empty]
    exact (hM (OrderDual.toDual_lt_toDual.mpr (Nat.lt_of_not_ge hkn))).symm

/-- The `n`-th row generating polynomial `∑ k ≤ n, M n k * X^k`. -/
noncomputable def rowGenPoly {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1), C (M n k) * X ^ k

lemma rowGenPoly_def {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) (n : ℕ) :
    rowGenPoly M n = ∑ k ∈ Finset.range (n + 1), C (M n k) * X ^ k := by rfl

@[simp] lemma coeff_rowGenPoly {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) (n k : ℕ) :
    (rowGenPoly M n).coeff k = if k ≤ n then M n k else 0 := by
  rw [rowGenPoly_def, finsetSum_coeff]; simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

/-- For a lower-triangular matrix `M`, `(rowGenPoly M n).coeff k = M n k` for all `k`. -/
lemma coeff_rowGenPoly_of_isLowerTriangular {R : Type*} [Semiring R] {M : Matrix ℕ ℕ R}
    (hM : M.IsLowerTriangular) (n k : ℕ) : (rowGenPoly M n).coeff k = M n k := by
  rw [coeff_rowGenPoly]; split_ifs with hkn
  · rfl
  · exact (hM (OrderDual.toDual_lt_toDual.mpr (Nat.lt_of_not_ge hkn))).symm

@[simp] lemma rowGenPoly_one {R : Type*} [Semiring R] (n : ℕ) :
    rowGenPoly (1 : Matrix ℕ ℕ R) n = X ^ n := by
  rw [rowGenPoly_def, Finset.sum_eq_single n (fun k _ hkn ↦ by simp [one_apply_ne hkn.symm])
    fun hn ↦ (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim]; simp

/-- Multiplicativity of row generating polynomials under triangular matrix multiplication:
`rowGenPoly (triMul M N) n = basisTransform (rowGenPoly N) (rowGenPoly M n)`. -/
theorem rowGenPoly_triMul {R : Type*} [Semiring R] (M N : Matrix ℕ ℕ R) (n : ℕ) :
    rowGenPoly (triMul M N) n = basisTransform (rowGenPoly N) (rowGenPoly M n) := by
  have hdeg : (rowGenPoly M n).natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_rowGenPoly, ite_eq_right_iff]; intro h; omega
  rw [basisTransform_eq_sum_of_natDegree_le (rowGenPoly N) hdeg,
    show ∑ k ∈ Finset.range (n + 1), C ((rowGenPoly M n).coeff k) * rowGenPoly N k =
      ∑ i ∈ Finset.range (n + 1), C (M n i) * rowGenPoly N i from Finset.sum_congr rfl fun i hi ↦
        by rw [coeff_rowGenPoly, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]]
  simp only [rowGenPoly_def, triMul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_congr rfl fun k _ ↦ by
        rw [show Finset.Icc k n = (Finset.range (n + 1)).filter (k ≤ ·) from by
          ext i; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega,
          Finset.sum_filter],
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [show Finset.range (i + 1) = (Finset.range (n + 1)).filter (· ≤ i) from by
      ext k; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega, Finset.sum_filter]

/-- Right multiplication by `1` preserves row generating polynomials for arbitrary matrices. -/
@[simp] lemma rowGenPoly_triMul_one {R : Type*} [Semiring R] (M : Matrix ℕ ℕ R) (n : ℕ) :
    rowGenPoly (triMul M 1) n = rowGenPoly M n := by
  rw [rowGenPoly_triMul]
  have hdeg : (rowGenPoly M n).natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_rowGenPoly, ite_eq_right_iff]; intro h; omega
  rw [basisTransform_eq_sum_of_natDegree_le _ hdeg]
  conv_rhs => rw [rowGenPoly_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [coeff_rowGenPoly, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), rowGenPoly_one]
end Triangular
end Matrix
/-! ### Brenti's differential operator and Rolle root-counting -/
namespace Polynomial
section StirlingThetaOp

/-- Brenti's differential operator `p ↦ (X + C lam) * p + X * p.derivative`. -/
noncomputable def stirlingThetaOp (lam : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := (X + C lam) * p + X * p.derivative
  map_add' p q := by rw [derivative_add]; ring
  map_smul' r p := by simp only [RingHom.id_apply, smul_eq_C_mul, derivative_C_mul]; ring

lemma stirlingThetaOp_def (lam : ℝ) (p : ℝ[X]) :
    stirlingThetaOp lam p = (X + C lam) * p + X * p.derivative := by rfl

@[simp] lemma stirlingThetaOp_apply (lam : ℝ) (p : ℝ[X]) :
    stirlingThetaOp lam p = (X + C lam) * p + X * p.derivative := by rfl

/-- Action of `stirlingThetaOp lam` on a monomial `X ^ k`. -/
lemma stirlingThetaOp_X_pow (lam : ℝ) (k : ℕ) :
    stirlingThetaOp lam (X ^ k) = X ^ (k + 1) + C (lam + k) * X ^ k := by
  rw [stirlingThetaOp_apply, derivative_X_pow]
  cases k with
  | zero => simp
  | succ k =>
    have hpow : X * (C ((k : ℝ) + 1) * X ^ k) = C ((k : ℝ) + 1) * X ^ (k + 1) := by
      rw [mul_left_comm, ← pow_succ']
    simp only [Nat.cast_succ, C_add, C_1] at hpow ⊢; rw [Nat.add_sub_cancel, hpow, pow_succ']; ring

private lemma exists_hasDerivAt_eq_zero_Ioi {f f' : ℝ → ℝ} {a : ℝ} (hf : Continuous f)
    (ha0 : f a = 0) (htop : Filter.Tendsto f Filter.atTop (nhds 0))
    (hdiff : ∀ x > a, HasDerivAt f (f' x) x) : ∃ c > a, f' c = 0 := by
  have hpos : ∀ (g g' : ℝ → ℝ) (x₀ : ℝ), Continuous g → g a = 0 →
      Filter.Tendsto g Filter.atTop (nhds 0) → (∀ x > a, HasDerivAt g (g' x) x) →
      a < x₀ → 0 < g x₀ → ∃ c > a, g' c = 0 := fun g g' x₀ hg hga hgtop hgdiff hx₀a hgt ↦ by
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hgtop.eventually (gt_mem_nhds hgt))
    set b := max M (x₀ + 1); have hxb : x₀ < b := by linarith [le_max_right M (x₀ + 1)]
    obtain ⟨c, hcIcc, hcmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (hx₀a.trans hxb).le) hg.continuousOn
    have hcge : g x₀ ≤ g c := hcmax ⟨hx₀a.le, hxb.le⟩
    have hcIoo : c ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hcIcc.1 (fun h ↦ by linarith [h ▸ hcge]),
      lt_of_le_of_ne hcIcc.2 (fun h ↦ by linarith [h ▸ hcge, hM b (le_max_left M (x₀ + 1))])⟩
    exact ⟨c, hcIoo.1, (hcmax.isLocalMax
      (Icc_mem_nhds hcIoo.1 hcIoo.2)).hasDerivAt_eq_zero (hgdiff c hcIoo.1)⟩
  by_cases hzero : ∀ x > a, f x = 0
  · exact ⟨a + 1, by linarith, (hdiff (a + 1) (by linarith)).unique ((hasDerivAt_const (a + 1)
      (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds (by linarith)) hzero))⟩
  · push Not at hzero; obtain ⟨x₀, hx₀a, hx₀ne⟩ := hzero
    rcases lt_or_gt_of_ne hx₀ne with hneg | hgt
    · obtain ⟨c, hc, hfc⟩ := hpos (fun x ↦ -f x) (fun x ↦ -f' x) x₀ hf.neg (by simp [ha0])
        (by simpa using htop.neg) (fun x hx ↦ (hdiff x hx).fun_neg) hx₀a (neg_pos.mpr hneg)
      exact ⟨c, hc, neg_eq_zero.mp hfc⟩
    · exact hpos f f' x₀ hf ha0 htop hdiff hx₀a hgt

private lemma tendsto_rpow_eval_mul_exp_neg_atTop (P : ℝ[X]) (γ : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ t ^ γ * Real.exp (-t) * P.eval (-t)) Filter.atTop (nhds 0) := by
  have hev : (fun t : ℝ ↦ t ^ γ * Real.exp (-t) * P.eval (-t)) =ᶠ[Filter.atTop] fun t : ℝ ↦
      ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * (-1 : ℝ) ^ k * (t ^ (γ + (k : ℝ)) * Real.exp (-1 * t)) := by
    refine Filter.eventually_of_mem (Filter.Ioi_mem_atTop 0) fun t ht ↦ ?_
    dsimp only; rw [eval_eq_sum_range, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Real.rpow_add ht, Real.rpow_natCast, neg_mul, one_mul, neg_eq_neg_one_mul, mul_pow]; ring
  rw [Filter.tendsto_congr' hev, ← Finset.sum_const_zero (s := Finset.range (P.natDegree + 1))]
  exact tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun k _ ↦ by
    simpa using (_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (γ + k) 1 zero_lt_one).const_mul (P.coeff k * (-1 : ℝ) ^ k)

private lemma finset_sort_le_of_le {s : Finset ℝ} {i j : ℕ}
    (hi : i < (s.sort (· ≤ ·)).length) (hj : j < (s.sort (· ≤ ·)).length) (hij : i ≤ j) :
    (s.sort (· ≤ ·))[i] ≤ (s.sort (· ≤ ·))[j] :=
  (eq_or_lt_of_le hij).elim (fun h ↦ by subst h; exact le_rfl)
    fun h ↦ List.pairwise_iff_getElem.mp (Finset.pairwise_sort s (· ≤ ·)) i j hi hj h

private lemma finset_sort_strict {s : Finset ℝ} {i j : ℕ}
    (hi : i < (s.sort (· ≤ ·)).length) (hj : j < (s.sort (· ≤ ·)).length) (hij : i < j) :
    (s.sort (· ≤ ·))[i] < (s.sort (· ≤ ·))[j] :=
  lt_of_le_of_ne (finset_sort_le_of_le hi hj hij.le) fun heq ↦ by
    have := (List.Nodup.getElem_inj_iff (Finset.sort_nodup s (· ≤ ·))).mp heq; omega

private lemma rootMultiplicity_linear_add_deriv {P Q : ℝ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    {a b c d : ℝ} (hQeq : Q = (C a * X + C b) * P + (C c * X + C d) * P.derivative)
    {r : ℝ} (hr : P.eval r = 0) (hcd : c * r + d ≠ 0) :
    Q.rootMultiplicity r = P.rootMultiplicity r - 1 := by
  set m := P.rootMultiplicity r
  have hm : 1 ≤ m := Nat.succ_le_of_lt ((rootMultiplicity_pos hP).mpr hr)
  obtain ⟨U, hPU, hUr⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP r
  have hQfac : Q = (X - C r) ^ (m - 1) * ((C a * X + C b) * (X - C r) * U +
      (C c * X + C d) * (C (m : ℝ) * U + (X - C r) * U.derivative)) := by
    rw [hQeq, hPU, derivative_mul, show derivative ((X - C r) ^ m) =
        C (m : ℝ) * (X - C r) ^ (m - 1) by rw [derivative_pow, derivative_sub, derivative_X,
          derivative_C, sub_zero, mul_one, C_eq_natCast],
      show (X - C r) ^ m = (X - C r) ^ (m - 1) * (X - C r) by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]]; ring
  have hVr : ((C a * X + C b) * (X - C r) * U +
      (C c * X + C d) * (C (m : ℝ) * U + (X - C r) * U.derivative)).eval r ≠ 0 := by
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_mul,
      zero_add, add_zero]
    exact mul_ne_zero hcd (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      fun h0 ↦ hUr (dvd_iff_isRoot.mpr h0))
  rw [hQfac, rootMultiplicity_mul (hQfac ▸ hQ), rootMultiplicity_X_sub_C_pow,
    rootMultiplicity_eq_zero_iff.mpr fun h0 ↦ (hVr h0).elim, add_zero]

private lemma rolle_split_nonneg {P Q : ℝ[X]} (δ : ℕ) (hP : P.IsNonposRealRooted) (hQ : Q ≠ 0)
    (hdeg : Q.natDegree = P.natDegree + δ) (hlc : 0 < Q.leadingCoeff)
    (hmult : ∀ r, P.eval r = 0 → Q.rootMultiplicity r = P.rootMultiplicity r - 1)
    {U₀ : Finset ℝ} (hU₀_ne : U₀.Nonempty) (hU₀_card : U₀.card = P.roots.toFinset.card + δ)
    (a₀ : ℝ) (hU₀_gt : ∀ u ∈ U₀, a₀ ≤ u) (hU₀_nn : ∀ u ∈ U₀, 0 ≤ u)
    (hs_sub : ∀ r ∈ P.roots.toFinset, -r ∈ U₀) {F F' : ℝ → ℝ} (hFcont : Continuous F)
    (hFderiv : ∀ t > a₀, HasDerivAt F (F' t) t) (hFzero : ∀ u ∈ U₀, F u = 0)
    (hFtop : Filter.Tendsto F Filter.atTop (nhds 0))
    (hF'zero : ∀ {t}, a₀ < t → F' t = 0 → Q.eval (-t) = 0) : Q.IsNonposRealRooted := by
  classical
  have hUpos := hU₀_ne.card_pos
  have hUlen : (U₀.sort (· ≤ ·)).length = U₀.card := Finset.length_sort _
  have hlast : (U₀.sort (· ≤ ·)).length - 1 < (U₀.sort (· ≤ ·)).length := by omega
  have hmid : ∀ i : Fin ((U₀.sort (· ≤ ·)).length - 1),
      ∃ y ∈ Set.Ioo (U₀.sort (· ≤ ·))[i.val] (U₀.sort (· ≤ ·))[i.val + 1], F' y = 0 := fun i ↦ by
    have hi : i.val < (U₀.sort (· ≤ ·)).length := by omega
    have hi1 : i.val + 1 < (U₀.sort (· ≤ ·)).length := by omega
    have hmi := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    exact exists_hasDerivAt_eq_zero (finset_sort_strict hi hi1 (by omega)) hFcont.continuousOn
      ((hFzero _ hmi).trans (hFzero _ ((Finset.mem_sort (· ≤ ·)).mp
        (List.getElem_mem hi1))).symm) fun t ht ↦ hFderiv t ((hU₀_gt _ hmi).trans_lt ht.1)
  choose ym hym_Ioo hym_root using hmid
  have hym_inj : Function.Injective ym := fun i j hij ↦ by
    by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · linarith [finset_sort_le_of_le (s := U₀) (by omega) (by omega) (Nat.succ_le_of_lt hlt),
        (hym_Ioo i).2, (hym_Ioo j).1]
    · linarith [finset_sort_le_of_le (s := U₀) (by omega) (by omega) (Nat.succ_le_of_lt hgt),
        (hym_Ioo j).2, (hym_Ioo i).1]
  have hym_not_U : ∀ i, ym i ∉ U₀ := fun i hmem ↦ by
    obtain ⟨j, hj, _⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hmem)
    rcases lt_or_ge j (i.val + 1) with hlt | hge
    · linarith [finset_sort_le_of_le (s := U₀) hj (by omega) (Nat.le_of_lt_succ hlt), (hym_Ioo i).1]
    · linarith [finset_sort_le_of_le (s := U₀) (by omega) hj hge, (hym_Ioo i).2]
  obtain ⟨t_end, ht_end_gt, hFt_end⟩ := exists_hasDerivAt_eq_zero_Ioi
    (a := (U₀.sort (· ≤ ·))[(U₀.sort (· ≤ ·)).length - 1]) hFcont
    (hFzero _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlast))) hFtop fun t ht ↦
      hFderiv t ((hU₀_gt _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlast))).trans_lt ht)
  set T : Finset ℝ := insert (-t_end) (Finset.univ.image fun i ↦ -(ym i))
  have hTcard : T.card = P.roots.toFinset.card + δ := by
    rw [Finset.card_insert_of_notMem fun hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩; have : ym i = t_end := neg_inj.mp hi
        linarith [finset_sort_le_of_le (s := U₀) (by omega) hlast
          (show i.val + 1 ≤ (U₀.sort (· ≤ ·)).length - 1 by omega), (hym_Ioo i).2],
      Finset.card_image_of_injective _ (fun _ _ h ↦ hym_inj (neg_inj.mp h)), Finset.card_fin,
      hUlen]; omega
  have hdisj : Disjoint P.roots.toFinset T := Finset.disjoint_right.mpr fun y hy hyp ↦ by
    have hyU := hs_sub y hyp; rcases Finset.mem_insert.mp hy with rfl | hmem
    · obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hyU)
      rw [neg_neg] at hjeq; linarith [finset_sort_le_of_le (s := U₀) hj hlast
        (Nat.le_sub_one_of_lt hj)]
    · rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩; rw [neg_neg] at hyU; exact hym_not_U i hyU
  have hT_sub : T ⊆ Q.roots.toFinset := fun y hy ↦ Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr (by
    rcases Finset.mem_insert.mp hy with rfl | hmem
    · exact hF'zero ((hU₀_gt _ ((Finset.mem_sort (· ≤ ·)).mp
        (List.getElem_mem hlast))).trans_lt ht_end_gt) hFt_end
    · rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
      exact hF'zero ((hU₀_gt _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem
        (by omega : i.val < (U₀.sort (· ≤ ·)).length)))).trans_lt (hym_Ioo i).1) (hym_root i)))
  have hsum1 : ∑ r ∈ P.roots.toFinset, Q.roots.count r = P.natDegree - P.roots.toFinset.card := by
    have h2 := Finset.sum_congr rfl fun r (hr : r ∈ P.roots.toFinset) ↦ show
        Q.roots.count r + 1 = P.roots.count r by
      rw [count_roots, hmult r ((mem_roots hP.ne_zero).mp (Multiset.mem_toFinset.mp hr)),
        ← count_roots]; have := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr); omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Multiset.toFinset_sum_count_eq, ← hP.splits.natDegree_eq_card_roots] at h2; omega
  have hU_sub : (P.roots.toFinset ∩ Q.roots.toFinset) ∪ T ⊆ Q.roots.toFinset :=
    Finset.union_subset Finset.inter_subset_right hT_sub
  have hs_le : P.roots.toFinset.card ≤ P.natDegree :=
    hP.splits.natDegree_eq_card_roots ▸ Multiset.toFinset_card_le _
  have htot : Q.roots.card = ∑ a ∈ Q.roots.toFinset, Q.roots.count a :=
    (Multiset.toFinset_sum_count_eq Q.roots).symm
  have hT_ge : T.card ≤ ∑ z ∈ T, Q.roots.count z := by
    simpa using Finset.sum_le_sum fun z hz ↦ show 1 ≤ Q.roots.count z from
      Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hT_sub hz))
  have hU_eq : ∑ a ∈ (P.roots.toFinset ∩ Q.roots.toFinset) ∪ T, Q.roots.count a =
      ∑ r ∈ P.roots.toFinset, Q.roots.count r + ∑ z ∈ T, Q.roots.count z := by
    rw [Finset.sum_union (hdisj.mono_left Finset.inter_subset_left)]
    congr 1; exact Finset.sum_subset (Finset.inter_subset_left (s₁ := P.roots.toFinset)
      (s₂ := Q.roots.toFinset)) fun r hrs hnot ↦ Multiset.count_eq_zero_of_notMem fun hm ↦
        hnot (Finset.mem_inter.mpr ⟨hrs, Multiset.mem_toFinset.mpr hm⟩)
  have hcard_le_tot : ∑ a ∈ (P.roots.toFinset ∩ Q.roots.toFinset) ∪ T, Q.roots.count a ≤
      Q.roots.card := htot ▸ Finset.sum_le_sum_of_subset hU_sub
  have hcard_le : Q.roots.card ≤ Q.natDegree := card_roots' Q
  refine ⟨⟨splits_iff_card_roots.mpr (by omega), hlc⟩, fun y hy ↦ ?_⟩
  by_cases hyU : y ∈ P.roots.toFinset; · exact hP.root_le_zero (Multiset.mem_toFinset.mp hyU)
  have hyT : y ∈ T := by
    by_contra hnotT
    have hsum_ins := Finset.sum_le_sum_of_subset (f := fun a ↦ Q.roots.count a)
      (Finset.insert_subset (Multiset.mem_toFinset.mpr hy) hU_sub)
    rw [Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_inter]; tauto), ← htot]
      at hsum_ins
    have := Multiset.count_pos.mpr hy; omega
  rcases Finset.mem_insert.mp hyT with rfl | hmem
  · linarith [hU₀_nn _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlast))]
  · rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
    linarith [hU₀_nn _ ((Finset.mem_sort (· ≤ ·)).mp
      (List.getElem_mem (by omega : i.val < (U₀.sort (· ≤ ·)).length))), (hym_Ioo i).1]

/-- **Brenti's differential operator preservation**: for `lam ≥ 0`, `stirlingThetaOp lam`
preserves `IsNonposRealRooted`. -/
theorem isNonposRealRooted_stirlingThetaOp {lam : ℝ} (hlam : 0 ≤ lam) {p : ℝ[X]}
    (hp : p.IsNonposRealRooted) : (stirlingThetaOp lam p).IsNonposRealRooted := by
  classical
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [show stirlingThetaOp 0 p = X * (p + p.derivative) by
      rw [stirlingThetaOp_apply, map_zero, add_zero]; ring]
    refine isNonposRealRooted_X_mul ?_; set Q := p + p.derivative
    by_cases hdeg0 : p.natDegree = 0
    · dsimp only [Q]; rw [eq_C_of_natDegree_eq_zero hdeg0, derivative_C, add_zero]
      exact isNonposRealRooted_C_of_pos (by simpa [leadingCoeff, hdeg0] using hp.leadingCoeff_pos)
    have hlt := natDegree_derivative_lt hdeg0
    have hQlc : Q.leadingCoeff = p.leadingCoeff := by
      dsimp only [Q]; rw [add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree hlt)]
    have hQne : Q ≠ 0 := leadingCoeff_ne_zero.mp (hQlc ▸ hp.leadingCoeff_pos.ne')
    have hs_ne : p.roots.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr fun h0 ↦ by
      have := hp.splits.natDegree_eq_card_roots; rw [h0, Multiset.card_zero] at this; omega
    let F : ℝ → ℝ := fun t ↦ Real.exp (-t) * p.eval (-t)
    let F' : ℝ → ℝ := fun t ↦ -Real.exp (-t) * Q.eval (-t)
    have hFd : ∀ t, HasDerivAt F (F' t) t := fun t ↦ by
      have h1 : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have h2 : HasDerivAt (fun x ↦ p.eval (-x)) (-p.derivative.eval (-t)) t := by
        simpa [Function.comp_def] using (p.hasDerivAt (-t)).comp t (hasDerivAt_id t).neg
      convert h1.mul h2 using 1; simp only [F', Q, eval_add]; ring
    exact rolle_split_nonneg 0 hp hQne (by simp only [Q]; rw [natDegree_add_eq_left_of_natDegree_lt
        hlt, add_zero]) (hQlc ▸ hp.leadingCoeff_pos) (fun r hr ↦ rootMultiplicity_linear_add_deriv
        hp.ne_zero hQne (a := 0) (b := 1) (c := 0) (d := 1) (by simp [Q]) hr (by norm_num))
      (Finset.image_nonempty.mpr hs_ne) (by rw [Finset.card_image_of_injective _ neg_injective,
        add_zero]) (-1) (fun u hu ↦ by
          rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
          linarith [hp.root_le_zero (Multiset.mem_toFinset.mp hr)])
      (fun u hu ↦ by
        rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
        exact neg_nonneg.mpr (hp.root_le_zero (Multiset.mem_toFinset.mp hr)))
      (fun r hr ↦ Finset.mem_image.mpr ⟨r, hr, rfl⟩) (continuous_iff_continuousAt.mpr fun t ↦
        (hFd t).continuousAt) (fun t _ ↦ hFd t) (fun u hu ↦ by
          rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩; dsimp only [F]
          rw [neg_neg, ((mem_roots hp.ne_zero).mp (Multiset.mem_toFinset.mp hr)).eq_zero,
            mul_zero]) ((_root_.funext fun t ↦ by simp [F] : F = fun t : ℝ ↦
          t ^ (0 : ℝ) * Real.exp (-t) * p.eval (-t)) ▸ tendsto_rpow_eval_mul_exp_neg_atTop p 0)
      (fun _ h0 ↦ (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (Real.exp_pos _).ne'))
  · set m := p.rootMultiplicity 0
    obtain ⟨R, hpR, hR_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp.ne_zero 0
    rw [map_zero, sub_zero] at hpR
    have hR_eval0 : R.eval 0 ≠ 0 := fun h0 ↦ hR_ndvd (dvd_iff_isRoot.mpr h0)
    have hR_ne : R ≠ 0 := fun h0 ↦ hp.ne_zero (by rw [hpR, h0, mul_zero])
    have hR_lc : R.leadingCoeff = p.leadingCoeff := by
      rw [hpR, leadingCoeff_mul, leadingCoeff_X_pow, one_mul]
    have hR_nr : R.IsNonposRealRooted :=
      hp.of_dvd ⟨X ^ m, by rw [hpR, mul_comm]⟩ (hR_lc ▸ hp.leadingCoeff_pos)
    set γ : ℝ := lam + (m : ℝ); have hγ : 0 < γ := by positivity
    set Q : ℝ[X] := (X + C γ) * R + X * R.derivative
    have hXder : X * (X ^ m).derivative = C (m : ℝ) * X ^ m := by
      cases m with | zero => simp | succ k => rw [derivative_X_pow, Nat.add_sub_cancel]; ring
    have htheta_eq : stirlingThetaOp lam p = X ^ m * Q := by
      rw [stirlingThetaOp_apply, hpR, derivative_mul, mul_add, ← mul_assoc X _ R, hXder]
      simp only [Q, γ, C_add]; ring
    have h1 : ((X + C γ) * R).natDegree = R.natDegree + 1 := by
      rw [natDegree_mul (X_add_C_ne_zero γ) hR_ne, natDegree_X_add_C, add_comm]
    have hlt_nat : (X * R.derivative).natDegree < ((X + C γ) * R).natDegree := by
      rw [h1]; by_cases hRd : R.derivative = 0; · simp [hRd]
      have hR_d := natDegree_derivative_lt (p := R) fun h0 ↦ hRd (by
        rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
      exact (natDegree_mul_le).trans_lt (by rw [natDegree_X, add_comm]; omega)
    have hQlc : Q.leadingCoeff = R.leadingCoeff := by
      dsimp only [Q]; rw [add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree hlt_nat),
        leadingCoeff_mul, (monic_X_add_C γ).leadingCoeff, one_mul]
    have hQne : Q ≠ 0 := leadingCoeff_ne_zero.mp (hQlc ▸ hR_nr.leadingCoeff_pos.ne')
    set U₀ : Finset ℝ := insert 0 (R.roots.toFinset.image Neg.neg)
    have h0_not : (0 : ℝ) ∉ R.roots.toFinset.image Neg.neg := fun hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨r, hr, h0⟩; have hr0 : r = 0 := by linarith
      exact hR_eval0 (by simpa [hr0] using ((mem_roots hR_ne).mp
        (Multiset.mem_toFinset.mp hr)).eq_zero)
    have hU₀_nn : ∀ u ∈ U₀, (0 : ℝ) ≤ u := fun u hu ↦ by
      rcases Finset.mem_insert.mp hu with rfl | hm; · exact le_rfl
      rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
      exact neg_nonneg.mpr (hR_nr.root_le_zero (Multiset.mem_toFinset.mp hr))
    let F : ℝ → ℝ := fun t ↦ t ^ γ * Real.exp (-t) * R.eval (-t)
    let F' : ℝ → ℝ := fun t ↦ t ^ (γ - 1) * Real.exp (-t) * Q.eval (-t)
    have hQ_nr : Q.IsNonposRealRooted :=
      rolle_split_nonneg 1 hR_nr hQne (by simp only [Q]; rw [natDegree_add_eq_left_of_natDegree_lt
          hlt_nat, h1]) (hQlc ▸ hR_nr.leadingCoeff_pos) (fun r hr ↦
          rootMultiplicity_linear_add_deriv hR_ne hQne (a := 1) (b := γ) (c := 1) (d := 0)
            (by simp [Q]) hr (by simpa using fun h0 ↦ hR_eval0 (by rwa [h0] at hr)))
        (Finset.insert_nonempty _ _) (by rw [Finset.card_insert_of_notMem h0_not,
          Finset.card_image_of_injective _ neg_injective]) 0 hU₀_nn hU₀_nn
        (fun r hr ↦ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, hr, rfl⟩)) (F := F)
        (F' := F') (((Real.continuous_rpow_const hγ.le).mul
          (Real.continuous_exp.comp continuous_neg)).mul (R.continuous.comp continuous_neg))
        (fun t ht ↦ by
          have h1' := Real.hasDerivAt_rpow_const (p := γ) (Or.inl ht.ne')
          have h2' : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
            simpa using (hasDerivAt_id t).neg.exp
          have h3' : HasDerivAt (fun x : ℝ ↦ R.eval (-x)) (-R.derivative.eval (-t)) t := by
            simpa [Function.comp_def] using (R.hasDerivAt (-t)).comp t (hasDerivAt_id t).neg
          have hpow : t ^ γ = t * t ^ (γ - 1) := by
            conv_lhs => rw [show γ = 1 + (γ - 1) by ring, Real.rpow_add ht, Real.rpow_one]
          convert (h1'.mul h2').mul h3' using 1
          simp only [F', Q, Pi.mul_apply, eval_add, eval_mul, eval_X, eval_C]; rw [hpow]; ring)
        (fun u hu ↦ by
          rcases Finset.mem_insert.mp hu with rfl | hm; · simp [F, Real.zero_rpow hγ.ne']
          rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩; dsimp only [F]
          rw [neg_neg, ((mem_roots hR_ne).mp (Multiset.mem_toFinset.mp hr)).eq_zero, mul_zero])
        (tendsto_rpow_eval_mul_exp_neg_atTop R γ) (fun ht h0 ↦ (mul_eq_zero.mp h0).resolve_left
          (mul_ne_zero (Real.rpow_pos_of_pos ht _).ne' (Real.exp_pos _).ne'))
    rw [htheta_eq]; exact isNonposRealRooted_mul ((splitsNonpos_iff_isNonposRealRooted_of_pos
      (by simp)).mp (splitsNonpos_X_pow m)) hQ_nr

end StirlingThetaOp

/-! ### Stirling polynomials of the second kind, exponential generating function, and Brenti's
falling-factorial theorem -/

section StirlingSecond

/-- The `n`-th Stirling polynomial of the second kind `S_{n,2}(X) = ∑ k ≤ n, S₂(n, k) X^k`. -/
noncomputable def stirlingSecondPoly (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C (Nat.stirlingSecond n k : R) * X ^ k

lemma stirlingSecondPoly_def (R : Type*) [Semiring R] (n : ℕ) : stirlingSecondPoly R n =
    ∑ k ∈ Finset.range (n + 1), C (Nat.stirlingSecond n k : R) * X ^ k := by rfl

@[simp, grind =] lemma coeff_stirlingSecondPoly (R : Type*) [Semiring R] (n k : ℕ) :
    (stirlingSecondPoly R n).coeff k = (Nat.stirlingSecond n k : R) := by
  rw [stirlingSecondPoly_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · symm; simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k)]

@[simp] lemma stirlingSecondPoly_zero (R : Type*) [Semiring R] : stirlingSecondPoly R 0 = 1 := by
  simp [stirlingSecondPoly_def]

/-- Differential recurrence `S_{n+1,2}(X) = X (S_{n,2}(X) + S'_{n,2}(X))` for Stirling polynomials
of the second kind. -/
lemma stirlingSecondPoly_succ (R : Type*) [Semiring R] (n : ℕ) :
    stirlingSecondPoly R (n + 1) =
      X * (stirlingSecondPoly R n + (stirlingSecondPoly R n).derivative) := by
  ext k; cases k with | zero => simp [Nat.stirlingSecond_succ_zero] | succ k =>
    simp only [coeff_stirlingSecondPoly, Nat.stirlingSecond_succ_succ, Nat.cast_add,
      Nat.cast_mul, coeff_X_mul, coeff_add, coeff_derivative, Nat.cast_add_one]
    rw [← Nat.cast_add_one k, ← Nat.cast_mul, Nat.mul_comm (k + 1), Nat.cast_mul, add_comm]

/-- Linear map sending `⟨X⟩_n ↦ X^n` (equivalently `X^n ↦ stirlingSecondPoly ℝ n`). -/
noncomputable def descToMonomial : ℝ[X] →ₗ[ℝ] ℝ[X] := basisTransform (stirlingSecondPoly ℝ)

lemma descToMonomial_def (p : ℝ[X]) :
    descToMonomial p = basisTransform (stirlingSecondPoly ℝ) p := by rfl

/-- Linear map sending `X^n ↦ ⟨X⟩_n`. -/
noncomputable def monomialToDesc : ℝ[X] →ₗ[ℝ] ℝ[X] := basisTransform (descPochhammer ℝ)

lemma monomialToDesc_def (p : ℝ[X]) :
    monomialToDesc p = basisTransform (descPochhammer ℝ) p := by rfl

/-- `descToMonomial` is a left inverse to `monomialToDesc`. -/
theorem descToMonomial_monomialToDesc (p : ℝ[X]) : descToMonomial (monomialToDesc p) = p := by
  have hlin : ∀ m, descToMonomial (X ^ m) =
      ∑ k ∈ Finset.range (m + 1), Nat.stirlingSecond m k • (X ^ k : ℝ[X]) := fun m ↦ by
    rw [descToMonomial, basisTransform_X_pow]; simp [stirlingSecondPoly, nsmul_eq_mul]
  have hinv := (Nat.stirling_inversion_iff (fun m : ℕ ↦ (X ^ m : ℝ[X]))
    (fun m ↦ descToMonomial (X ^ m))).mp hlin
  exact DFunLike.congr_fun (linearMap_eq_of_X_pow (f := descToMonomial.comp monomialToDesc)
    (g := LinearMap.id) fun n ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, monomialToDesc, basisTransform_X_pow,
        descPochhammer_eq_sum_signedStirlingFirst, map_sum]
      simp_rw [map_zsmul]; exact (hinv n).symm) p

/-- `monomialToDesc` is a left inverse to `descToMonomial`. -/
theorem monomialToDesc_descToMonomial (p : ℝ[X]) : monomialToDesc (descToMonomial p) = p :=
  DFunLike.congr_fun (linearMap_eq_of_X_pow (f := monomialToDesc.comp descToMonomial)
    (g := LinearMap.id) fun n ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, descToMonomial, basisTransform_X_pow,
        stirlingSecondPoly, map_sum, ← smul_eq_C_mul, map_smul, monomialToDesc]
      exact (X_pow_eq_sum_stirlingSecond_descPochhammer ℝ n).symm) p

/-- Intertwining relation between multiplication by `X + C lam` and `stirlingThetaOp lam` under
`descToMonomial`. -/
lemma descToMonomial_X_add_C_mul (lam : ℝ) (q : ℝ[X]) :
    descToMonomial ((X + C lam) * q) = stirlingThetaOp lam (descToMonomial q) := by
  have h1 : ∀ p : ℝ[X], descToMonomial ((X + C lam) * monomialToDesc p) =
      stirlingThetaOp lam p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp only [map_add, mul_add, ihp, ihq]
    | monomial k r =>
      have hD : ∀ m : ℕ, descToMonomial (descPochhammer ℝ m) = X ^ m := fun m ↦ by
        simpa [monomialToDesc] using descToMonomial_monomialToDesc (X ^ m)
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, mul_smul_comm, monomialToDesc,
        basisTransform_X_pow, show (X + C lam) * descPochhammer ℝ k = descPochhammer ℝ (k + 1) +
          C (lam + k) * descPochhammer ℝ k by
          rw [descPochhammer_succ_right, C_add, ← C_eq_natCast]; ring,
        ← smul_eq_C_mul (lam + (k : ℝ)), map_smul, map_add, map_smul, hD, hD,
        show r • (X ^ (k + 1) + (lam + ↑k) • X ^ k) =
          r • (X ^ (k + 1) + C (lam + k) * X ^ k) by simp only [smul_eq_C_mul],
        ← stirlingThetaOp_X_pow lam k, ← map_smul]
  simpa [monomialToDesc_descToMonomial] using h1 (descToMonomial q)

private lemma prod_X_add_C_induction (s : Multiset ℝ) (hs : ∀ α ∈ s, 0 ≤ α) :
    ∀ c : ℝ, 0 < c → (descToMonomial (C c * (s.map fun α ↦ X + C α).prod)).IsNonposRealRooted := by
  induction s using Multiset.induction_on with
  | empty =>
    intro c hc; rw [Multiset.map_zero, Multiset.prod_zero, mul_one,
      show descToMonomial (C c) = descToMonomial (C c * X ^ 0) from by simp,
      descToMonomial_def, basisTransform_C_mul_X_pow, stirlingSecondPoly_zero, mul_one]
    exact isNonposRealRooted_C_of_pos hc
  | cons α s ih =>
    intro c hc; rw [show C c * ((α ::ₘ s).map fun β ↦ X + C β).prod =
        (X + C α) * (C c * (s.map fun β ↦ X + C β).prod) by
      rw [Multiset.map_cons, Multiset.prod_cons]; ring, descToMonomial_X_add_C_mul]
    exact isNonposRealRooted_stirlingThetaOp (hs α (Multiset.mem_cons_self α s))
      (ih (fun β hβ ↦ hs β (Multiset.mem_cons_of_mem hβ)) c hc)

/-- **Brenti's Falling-Factorial Theorem (`IsNonposRealRooted` form)**: `descToMonomial` preserves
`IsNonposRealRooted`. -/
theorem isNonposRealRooted_descToMonomial {p : ℝ[X]} (hp : p.IsNonposRealRooted) :
    (descToMonomial p).IsNonposRealRooted := by
  set s := p.roots.map Neg.neg
  have hp_eq : p = C p.leadingCoeff * (s.map fun α ↦ X + C α).prod := by
    conv_lhs => rw [hp.splits.eq_prod_roots]
    simp only [s, Multiset.map_map, Function.comp_def, map_neg, sub_eq_add_neg]
  rw [hp_eq]; exact prod_X_add_C_induction s (fun α hα ↦ by
    rcases Multiset.mem_map.mp hα with ⟨r, hr, rfl⟩; linarith [hp.root_le_zero hr])
    p.leadingCoeff hp.leadingCoeff_pos

/-- **Brenti's Falling-Factorial Theorem (`SplitsNonpos` form)**: if `f = ∑ a_k ⟨x⟩_k` splits with
nonpositive roots, then `∑ a_k x^k = descToMonomial f` splits with nonpositive roots. -/
theorem splitsNonpos_descToMonomial {p : ℝ[X]} (hp : p.SplitsNonpos) :
    (descToMonomial p).SplitsNonpos := by
  by_cases hp0 : p = 0; · subst hp0; simp
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp0) with _ | hpos
  · have hres := (isNonposRealRooted_descToMonomial ((splitsNonpos_iff_isNonposRealRooted_of_pos
      (by rw [leadingCoeff_neg]; linarith)).mp ((splitsNonpos_neg_iff p).mpr hp))).splitsNonpos
    rwa [map_neg, splitsNonpos_neg_iff] at hres
  · exact (isNonposRealRooted_descToMonomial
      ((splitsNonpos_iff_isNonposRealRooted_of_pos hpos).mp hp)).splitsNonpos

/-- The Stirling second-kind basis transform `X^k ↦ S_{k,2}(X)` preserves `IsNonposRealRooted`. -/
theorem isNonposRealRooted_stirlingSecondTransform {p : ℝ[X]} (hp : p.IsNonposRealRooted) :
    (basisTransform (stirlingSecondPoly ℝ) p).IsNonposRealRooted :=
  isNonposRealRooted_descToMonomial hp

/-- The Stirling second-kind basis transform `X^k ↦ S_{k,2}(X)` preserves `SplitsNonpos`. -/
theorem splitsNonpos_stirlingSecondTransform {p : ℝ[X]} (hp : p.SplitsNonpos) :
    (basisTransform (stirlingSecondPoly ℝ) p).SplitsNonpos :=
  splitsNonpos_descToMonomial hp
end StirlingSecond
end Polynomial
namespace PowerSeries
/-- Exponential generating function for `stirlingSecondPoly` over any commutative `ℚ`-algebra `R`:
`∑ S_{n,2}(X) Z^n / n! = exp(X (e^Z - 1))`. -/
theorem hasGenFun_stirlingSecondPoly (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.mk (fun n ↦ Polynomial.C (algebraMap ℚ R (1 / (n.factorial : ℚ))) *
        Polynomial.stirlingSecondPoly R n) = (PowerSeries.exp (Polynomial R)).subst
      (PowerSeries.C (Polynomial.X : Polynomial R) * (PowerSeries.exp (Polynomial R) - 1)) := by
  have hsub : HasSubst (PowerSeries.C (Polynomial.X : Polynomial R) *
      (PowerSeries.exp (Polynomial R) - 1)) :=
    (HasSubst.of_constantCoeff_zero' (by simp)).mul_right
  refine PowerSeries.ext fun n ↦ ?_; rw [coeff_mk, coeff_subst' hsub]
  have hterm : ∀ k : ℕ, coeff k (exp (Polynomial R)) • coeff n ((PowerSeries.C
        (Polynomial.X : Polynomial R) * (exp (Polynomial R) - 1)) ^ k) =
      if k ≤ n then Polynomial.C (algebraMap ℚ R (1 / (n.factorial : ℚ))) *
        (Polynomial.C (Nat.stirlingSecond n k : R) * Polynomial.X ^ k) else 0 := fun k ↦ by
    rw [smul_eq_mul, coeff_exp, mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
      exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, PowerSeries.coeff_smul,
      coeff_stirlingSecondPow]
    by_cases hkn : k ≤ n
    · rw [ite_eq_left hkn, smul_eq_mul, ← map_natCast (algebraMap ℚ (Polynomial R))]
      have ha : ∀ q : ℚ, algebraMap ℚ (Polynomial R) q = Polynomial.C (algebraMap ℚ R q) :=
        fun _ ↦ rfl
      have hq : (1 / (k.factorial : ℚ)) * ((k.factorial : ℚ) *
          ((Nat.stirlingSecond n k : ℚ) / (n.factorial : ℚ))) =
          (1 / (n.factorial : ℚ)) * (Nat.stirlingSecond n k : ℚ) := by
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
      rw [ha, ha, ha, show Polynomial.C (algebraMap ℚ R (1 / ↑k.factorial)) * (Polynomial.X ^ k *
          (Polynomial.C (algebraMap ℚ R ↑k.factorial) * Polynomial.C (algebraMap ℚ R
            (↑(n.stirlingSecond k) / ↑n.factorial)))) = Polynomial.C (algebraMap ℚ R
          ((1 / ↑k.factorial) * (↑k.factorial * (↑(n.stirlingSecond k) / ↑n.factorial)))) *
            Polynomial.X ^ k by simp only [map_mul]; ring,
        hq, map_mul, ← map_natCast (algebraMap ℚ R), Polynomial.C_mul, mul_assoc]
    · rw [ite_eq_right hkn, Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k),
        Nat.cast_zero, zero_div, map_zero, smul_zero, mul_zero, mul_zero]
  simp_rw [hterm]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)) fun k hk ↦ by
    rw [Function.mem_support] at hk; by_contra hnot
    exact hk (ite_eq_right fun hle ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))),
    Polynomial.stirlingSecondPoly_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦
    (ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm
end PowerSeries
/-! ### Su--Yang--Zhang generalized ascending Pochhammer theorem -/
namespace Polynomial
section GenAscPochhammer
/-- Generalized ascending Pochhammer polynomial `(X | μ)_n = X (X + μ) ⋯ (X + (n - 1) μ)`. -/
noncomputable def genAscPochhammer (R : Type*) [Semiring R] (μ : R) : ℕ → R[X]
  | 0 => 1
  | n + 1 => genAscPochhammer R μ n * (X + C ((n : R) * μ))

lemma genAscPochhammer_def (R : Type*) [Semiring R] (μ : R) (n : ℕ) :
    genAscPochhammer R μ n = Nat.rec 1 (fun k p ↦ p * (X + C ((k : R) * μ))) n := by
  induction n with | zero => rfl | succ n ih => simp [genAscPochhammer, ih]

@[simp] lemma genAscPochhammer_zero (R : Type*) [Semiring R] (μ : R) :
    genAscPochhammer R μ 0 = 1 := by rfl

/-- Right step recurrence `(X | μ)_{n+1} = (X | μ)_n (X + n μ)`. -/
@[simp] lemma genAscPochhammer_succ (R : Type*) [Semiring R] (μ : R) (n : ℕ) :
    genAscPochhammer R μ (n + 1) = genAscPochhammer R μ n * (X + C ((n : R) * μ)) := by rfl

/-- Left shift recurrence `(X | μ)_{n+1} = X ((X + μ) | μ)_n`. -/
lemma genAscPochhammer_succ_left (R : Type*) [CommSemiring R] (μ : R) (n : ℕ) :
    genAscPochhammer R μ (n + 1) = X * (genAscPochhammer R μ n).comp (X + C μ) := by
  induction n with | zero => simp [genAscPochhammer_succ] | succ n ih =>
    conv_lhs => rw [genAscPochhammer_succ, ih]
    conv_rhs => rw [genAscPochhammer_succ, mul_comp, add_comp, X_comp, C_comp]
    rw [mul_assoc]; congr 1
    rw [Nat.cast_succ, add_mul, one_mul, map_add, add_assoc, add_comm (C μ)]

/-- Su--Yang--Zhang shift operator `Q ↦ X * Q(X + μ) + lam * Q`. -/
noncomputable def suShiftOp (μ lam : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun Q := X * Q.comp (X + C μ) + C lam * Q
  map_add' P Q := by rw [add_comp]; ring
  map_smul' r Q := by simp only [RingHom.id_apply, smul_eq_C_mul, mul_comp, C_comp]; ring

lemma suShiftOp_def (μ lam : ℝ) (Q : ℝ[X]) :
    suShiftOp μ lam Q = X * Q.comp (X + C μ) + C lam * Q := by rfl

@[simp] lemma suShiftOp_apply (μ lam : ℝ) (Q : ℝ[X]) :
    suShiftOp μ lam Q = X * Q.comp (X + C μ) + C lam * Q := by rfl

private lemma eval_sign_between_sortedRootsDesc {Q : ℝ[X]} (hQ : Q.Splits)
    (hlead : 0 < Q.leadingCoeff) (k : ℕ) (x : ℝ)
    (hhi : k = 0 ∨ ∃ hk : k - 1 < Q.sortedRootsDesc.length, x < Q.sortedRootsDesc[k - 1])
    (hlo : k = Q.sortedRootsDesc.length ∨ ∃ hk : k < Q.sortedRootsDesc.length,
      Q.sortedRootsDesc[k] < x) : 0 < (-1 : ℝ) ^ k * Q.eval x := by
  rw [eval_eq_leadingCoeff_mul_prod_sortedRootsDesc hQ x]; set r := Q.sortedRootsDesc
  have hsplit : (r.map fun a ↦ x - a).prod = ∏ j : Fin r.length, (x - r[j.val]) := by
    rw [← List.prod_ofFn]; exact congrArg List.prod (List.ext_getElem (by simp) fun _ _ _ ↦ by simp)
  have hk_le : k ≤ r.length := by rcases hlo with rfl | ⟨hk, _⟩; exacts [le_rfl, hk.le]
  set sLt := Finset.univ.filter fun j : Fin r.length ↦ j.val < k
  have hcard : sLt.card = k := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective,
      show sLt.image Fin.val = Finset.range k from by
        ext m; simp only [sLt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨_, hj, h⟩ ↦ h ▸ hj, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩, Finset.card_range]
  have hneg : 0 < (-1 : ℝ) ^ k * ∏ j ∈ sLt, (x - r[j.val]) := by
    have hp : 0 < ∏ j ∈ sLt, (-(x - r[j.val])) := Finset.prod_pos fun j hj ↦ by
      rcases hhi with rfl | ⟨hk1, _⟩
      · have := (Finset.mem_filter.mp hj).2; omega
      · linarith [sortedRootsDesc_antitone j.isLt hk1
          (by have := (Finset.mem_filter.mp hj).2; omega)]
    rwa [Finset.prod_neg, hcard] at hp
  have hpos : 0 < ∏ j ∈ sLtᶜ, (x - r[j.val]) := Finset.prod_pos fun j hj ↦ by
    rcases hlo with rfl | ⟨hk, _⟩; · simp [sLt] at hj
    · linarith [sortedRootsDesc_antitone hk j.isLt
        (by simpa [sLt, Finset.mem_compl, Finset.mem_filter, not_lt] using hj)]
  rw [hsplit, (Finset.prod_mul_prod_compl sLt _).symm, show (-1 : ℝ) ^ k * (Q.leadingCoeff *
      ((∏ j ∈ sLt, (x - r[j.val])) * ∏ j ∈ sLtᶜ, (x - r[j.val]))) =
    Q.leadingCoeff * ((-1 : ℝ) ^ k * ∏ j ∈ sLt, (x - r[j.val])) *
      ∏ j ∈ sLtᶜ, (x - r[j.val]) by ring]
  exact mul_pos (mul_pos hlead hneg) hpos

private lemma exists_root_Ioo_of_mul_neg {f : ℝ[X]} {u v : ℝ} (huv : u < v)
    (hneg : f.eval u * f.eval v < 0) : ∃ r, u < r ∧ r < v ∧ f.eval r = 0 := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hneg.ne) with hu | hu
  · obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo huv.le f.continuous.continuousOn
      ⟨hu, by nlinarith⟩; exact ⟨r, hr.1, hr.2, hfr⟩
  · obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo' huv.le f.continuous.continuousOn
      ⟨by nlinarith, hu⟩; exact ⟨r, hr.1, hr.2, hfr⟩

private lemma sortedRootsDesc_of_strictAnti_roots {S : ℝ[X]} {d : ℕ} (hS : S ≠ 0)
    (hdeg : S.natDegree = d) (y : Fin d → ℝ) (hy_root : ∀ k, S.eval (y k) = 0)
    (hy_anti : ∀ i j : Fin d, i < j → y j < y i) :
    S.Splits ∧ S.roots.Nodup ∧ S.sortedRootsDesc = List.ofFn y := by
  have hy_inj : Function.Injective y := fun i j h ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd h (hy_anti i j hlt).ne'
    · rfl
    · exact absurd h (hy_anti j i hgt).ne
  have hsub : Finset.univ.image y ⊆ S.roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots hS).mpr (hy_root k))
  have hcard1 : d ≤ S.roots.toFinset.card :=
    (Finset.card_image_of_injective _ hy_inj ▸ Finset.card_fin d).symm ▸ Finset.card_le_card hsub
  have hcard2 := Multiset.toFinset_card_le S.roots; have hcard3 := card_roots' S
  have hnd : S.roots.Nodup := Multiset.dedup_eq_self.mp (Multiset.eq_of_le_of_card_le
    (Multiset.dedup_le S.roots) (by change S.roots.card ≤ S.roots.toFinset.card; omega))
  have heq_set : Finset.univ.image y = S.roots.toFinset := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injective _ hy_inj, Finset.card_fin]; omega)
  have hL_eq : (List.ofFn y : Multiset ℝ) = S.roots :=
    (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr hy_inj)) hnd).mpr fun x ↦ by
      rw [Multiset.mem_coe, List.mem_ofFn, ← Multiset.mem_toFinset, ← heq_set, Finset.mem_image]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, Finset.mem_univ k, hk⟩, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  refine ⟨splits_iff_card_roots.mpr (by omega), hnd, ?_⟩
  rw [sortedRootsDesc_def, ← hL_eq, Multiset.coe_sort]; exact List.mergeSort_eq_self _
    (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      simp only [List.getElem_ofFn]; exact (hy_anti ⟨i, by simpa using hi⟩
        ⟨j, by simpa using hj⟩ hij).le)

private lemma strictAnti_of_gap {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (y : Fin n → ℝ)
    (hgap : ∀ (k : ℕ) (hk : k + 1 < n), y ⟨k + 1, hk⟩ + μ ≤ y ⟨k, by omega⟩) :
    ∀ i j : Fin n, i < j → y j < y i := by
  suffices h : ∀ (b a : ℕ) (ha : a < n) (hb : b < n), a < b → y ⟨b, hb⟩ < y ⟨a, ha⟩ from
    fun i j hij ↦ h j.val i.val i.isLt j.isLt hij
  intro b; induction b with | zero => intro a _ _ hab; omega | succ b ih =>
    intro a ha hb hab; rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · linarith [hgap a hb]
    · exact (by linarith [hgap b hb] : y ⟨b + 1, hb⟩ < y ⟨b, by omega⟩).trans
        (ih a ha (by omega) hlt)

private lemma suShiftOp_deg_lc {μ lam : ℝ} {Q : ℝ[X]} (hQ : Q ≠ 0) :
    (suShiftOp μ lam Q).natDegree = Q.natDegree + 1 ∧
      (suShiftOp μ lam Q).leadingCoeff = Q.leadingCoeff := by
  have hcomp_ne : Q.comp (X + C μ) ≠ 0 := fun h0 ↦ hQ <| Polynomial.funext fun y ↦ by
    simpa using congrArg (eval (y - μ)) h0
  have hX_deg : (X * Q.comp (X + C μ)).natDegree = Q.natDegree + 1 := by
    rw [natDegree_mul X_ne_zero hcomp_ne, natDegree_X, natDegree_comp, natDegree_X_add_C, mul_one,
      add_comm]
  have hlt : (C lam * Q).natDegree < (X * Q.comp (X + C μ)).natDegree := by
    rw [hX_deg]; exact (natDegree_C_mul_le lam Q).trans_lt (Nat.lt_succ_self _)
  have hX_lc : (X * Q.comp (X + C μ)).leadingCoeff = Q.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_X, one_mul, leadingCoeff_comp (by simp),
      (monic_X_add_C μ).leadingCoeff, one_pow, mul_one]
  rw [suShiftOp_apply]; exact ⟨by rw [natDegree_add_eq_left_of_natDegree_lt hlt, hX_deg],
    by rw [add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree hlt), hX_lc]⟩

private lemma suShiftOp_zero_lam {μ : ℝ} (hμ : 0 < μ) {Q : ℝ[X]} (hQ : Q.IsNonposRealRooted)
    (hgap : ∀ (i : ℕ) (hi : i + 1 < Q.sortedRootsDesc.length),
      Q.sortedRootsDesc[i + 1] + μ ≤ Q.sortedRootsDesc[i]) :
    (suShiftOp μ 0 Q).IsNonposRealRooted ∧ (suShiftOp μ 0 Q).roots.Nodup ∧
      ∀ (i : ℕ) (hi : i + 1 < (suShiftOp μ 0 Q).sortedRootsDesc.length),
        (suShiftOp μ 0 Q).sortedRootsDesc[i + 1] + μ ≤ (suShiftOp μ 0 Q).sortedRootsDesc[i] := by
  set S := suShiftOp μ 0 Q
  obtain ⟨hS_deg, hS_lc⟩ := suShiftOp_deg_lc (μ := μ) (lam := 0) hQ.ne_zero
  have hS_ne : S ≠ 0 := leadingCoeff_ne_zero.mp (hS_lc ▸ hQ.leadingCoeff_pos.ne')
  have hlen : Q.sortedRootsDesc.length = Q.natDegree := length_sortedRootsDesc_of_splits hQ.splits
  let y : Fin (Q.natDegree + 1) → ℝ := fun k ↦
    if hk0 : k.val = 0 then 0 else Q.sortedRootsDesc[k.val - 1]'(by omega) - μ
  have hy_s : ∀ j : Fin Q.natDegree,
      y ⟨j.val + 1, by omega⟩ = Q.sortedRootsDesc[j.val]'(by omega) - μ := fun j ↦ by
    simp only [y, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
  have hy_nn : ∀ k, y k ≤ 0 := fun k ↦ by
    dsimp only [y]; split_ifs; · exact le_rfl
    · linarith [hQ.root_le_zero (mem_sortedRootsDesc.mp (List.getElem_mem (by omega :
        k.val - 1 < Q.sortedRootsDesc.length)))]
  have hy_gap : ∀ (k : ℕ) (hk : k + 1 < Q.natDegree + 1),
      y ⟨k + 1, hk⟩ + μ ≤ y ⟨k, by omega⟩ := fun k hk ↦ by
    cases k with
    | zero =>
      rw [show (⟨0, by omega⟩ : Fin _) = 0 from rfl, show y 0 = 0 from by simp [y],
        hy_s ⟨0, by omega⟩]; linarith [hQ.root_le_zero (mem_sortedRootsDesc.mp
          (List.getElem_mem (by omega : 0 < Q.sortedRootsDesc.length)))]
    | succ j => rw [hy_s ⟨j, by omega⟩, hy_s ⟨j + 1, by omega⟩]; linarith [hgap j (by omega)]
  have hy_root : ∀ k, S.eval (y k) = 0 := fun k ↦ by
    rcases eq_or_ne k.val 0 with hk0 | hk0
    · rw [show k = 0 from Fin.ext hk0, show y 0 = 0 from by simp [y]]; simp [S]
    · have hyk : y k = Q.sortedRootsDesc[k.val - 1]'(by omega) - μ := by
        dsimp only [y]; split_ifs with h0
        · exact (hk0 h0).elim
        · rfl
      have hr := (IsRoot.def).mp ((mem_roots hQ.ne_zero).mp (mem_sortedRootsDesc.mp
        (List.getElem_mem (by omega : k.val - 1 < Q.sortedRootsDesc.length))))
      simp only [S, suShiftOp_apply, map_zero, zero_mul, add_zero, eval_mul, eval_X, eval_comp,
        eval_add, eval_C, hyk, sub_add_cancel]; rw [hr, mul_zero]
  obtain ⟨hS_spl, hS_nd, hS_sort⟩ := sortedRootsDesc_of_strictAnti_roots hS_ne hS_deg y hy_root
    (strictAnti_of_gap hμ y hy_gap)
  have hSlen : S.sortedRootsDesc.length = Q.natDegree + 1 := by rw [hS_sort, List.length_ofFn]
  refine ⟨⟨⟨hS_spl, hS_lc ▸ hQ.leadingCoeff_pos⟩, fun r hr ↦ ?_⟩, hS_nd, fun i hi ↦ ?_⟩
  · rw [← mem_sortedRootsDesc, hS_sort, List.mem_ofFn] at hr; rcases hr with ⟨k, rfl⟩; exact hy_nn k
  · change S.sortedRootsDesc[i + 1] + μ ≤ S.sortedRootsDesc[i]
    simp only [hS_sort, List.getElem_ofFn]; exact hy_gap i (hSlen ▸ hi)

private lemma suShiftOp_bot_root {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) {Q : ℝ[X]}
    (hQ : Q.IsNonposRealRooted) (hd : 0 < Q.natDegree) :
    ∃ yb, yb < Q.sortedRootsDesc[Q.natDegree - 1]'(by
        rw [length_sortedRootsDesc_of_splits hQ.splits]; omega) - μ ∧
      (suShiftOp μ lam Q).eval yb = 0 := by
  set S := suShiftOp μ lam Q
  obtain ⟨hS_deg, hS_lc⟩ := suShiftOp_deg_lc (μ := μ) (lam := lam) hQ.ne_zero
  have hlen : Q.sortedRootsDesc.length = Q.natDegree := length_sortedRootsDesc_of_splits hQ.splits
  set b := Q.sortedRootsDesc[Q.natDegree - 1]'(by omega) - μ
  have hP0 : Q.eval (b + μ) = 0 := by
    simp only [b, sub_add_cancel]
    exact (mem_roots hQ.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem (by omega)))
  have hS_b : 0 < (-1 : ℝ) ^ Q.natDegree * S.eval b := by
    rw [show S.eval b = lam * Q.eval b by simp [S, suShiftOp_apply, hP0], ← mul_assoc,
      mul_comm ((-1 : ℝ) ^ Q.natDegree) lam, mul_assoc]
    exact mul_pos hlam (eval_sign_between_sortedRootsDesc hQ.splits hQ.leadingCoeff_pos Q.natDegree
      b (Or.inr ⟨by omega, by linarith⟩) (Or.inl hlen.symm))
  set H : ℝ[X] := C ((-1 : ℝ) ^ (Q.natDegree + 1)) * S.comp (-X)
  have hH_deg : 0 < H.degree := natDegree_pos_iff_degree_pos.mp (by
    rw [natDegree_C_mul (pow_ne_zero _ (by norm_num)), natDegree_comp, natDegree_neg, natDegree_X,
      mul_one, hS_deg]; omega)
  have hH_lc : 0 < H.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by simp), leadingCoeff_neg,
      leadingCoeff_X, hS_deg, mul_comm S.leadingCoeff _, ← mul_assoc, ← pow_add, ← two_mul,
      pow_mul]; simp only [neg_one_sq, one_pow, one_mul]; rw [hS_lc]; exact hQ.leadingCoeff_pos
  obtain ⟨t, _, ht_gt⟩ := ((H.tendsto_atTop_of_leadingCoeff_nonneg hH_deg hH_lc.le).eventually
    (Filter.eventually_gt_atTop (0 : ℝ)) |>.and (Filter.eventually_gt_atTop (-b))).exists
  have hS_M : (-1 : ℝ) ^ Q.natDegree * S.eval (-t) < 0 := by
    have hHev : H.eval t = (-1 : ℝ) ^ (Q.natDegree + 1) * S.eval (-t) := by simp [H]
    rw [pow_succ, mul_assoc, neg_one_mul] at hHev; linarith
  have hsq : ((-1 : ℝ) ^ Q.natDegree) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  obtain ⟨yb, _, hy2, hyS⟩ := exists_root_Ioo_of_mul_neg (by linarith : -t < b)
    (by nlinarith [mul_neg_of_neg_of_pos hS_M hS_b])
  exact ⟨yb, hy2, hyS⟩

private lemma suShiftOp_mid_root {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) {Q : ℝ[X]}
    (hQ : Q.IsNonposRealRooted) (hgap : ∀ (i : ℕ) (hi : i + 1 < Q.sortedRootsDesc.length),
      Q.sortedRootsDesc[i + 1] + μ ≤ Q.sortedRootsDesc[i]) {i : ℕ} (hi : i + 1 < Q.natDegree) :
    have hlen : Q.sortedRootsDesc.length = Q.natDegree := length_sortedRootsDesc_of_splits hQ.splits
    ∃ y, Q.sortedRootsDesc[i + 1]'(by omega) ≤ y ∧
      y ≤ Q.sortedRootsDesc[i]'(by omega) - μ ∧ (suShiftOp μ lam Q).eval y = 0 := by
  intro hlen; set S := suShiftOp μ lam Q
  have hr_root : ∀ (j : ℕ) (hj : j < Q.natDegree),
      Q.eval (Q.sortedRootsDesc[j]'(hlen ▸ hj)) = 0 := fun j hj ↦
    (mem_roots hQ.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem (hlen ▸ hj)))
  have hgap_i : Q.sortedRootsDesc[i + 1]'(by omega) ≤
      Q.sortedRootsDesc[i]'(by omega) - μ := by linarith [hgap i (by omega)]
  rcases eq_or_lt_of_le hgap_i with heq | hlt
  · have hQ2 : Q.eval (Q.sortedRootsDesc[i + 1]'(by omega) + μ) = 0 := by
      rw [heq, sub_add_cancel]; exact hr_root i (by omega)
    exact ⟨Q.sortedRootsDesc[i + 1]'(by omega), le_rfl, heq.le,
      by simp [S, hr_root (i + 1) hi, hQ2]⟩
  · have hP0 : Q.eval (Q.sortedRootsDesc[i]'(by omega) - μ + μ) = 0 := by
      rw [sub_add_cancel]; exact hr_root i (by omega)
    have hS_pi : 0 < (-1 : ℝ) ^ (i + 1) * S.eval (Q.sortedRootsDesc[i]'(by omega) - μ) := by
      have hSeq : S.eval (Q.sortedRootsDesc[i]'(by omega) - μ) =
          lam * Q.eval (Q.sortedRootsDesc[i]'(by omega) - μ) := by
        simp only [S, suShiftOp_apply, eval_add, eval_mul, eval_X, eval_comp, eval_C]
        rw [hP0, mul_zero, zero_add]
      rw [hSeq, ← mul_assoc, mul_comm ((-1 : ℝ) ^ (i + 1)) lam, mul_assoc]
      exact mul_pos hlam (eval_sign_between_sortedRootsDesc hQ.splits hQ.leadingCoeff_pos (i + 1)
        (Q.sortedRootsDesc[i]'(by omega) - μ)
        (Or.inr ⟨by omega, by simpa using sub_lt_self (Q.sortedRootsDesc[i]'(by omega)) hμ⟩)
        (Or.inr ⟨by omega, hlt⟩))
    have hri1_neg : Q.sortedRootsDesc[i + 1]'(by omega) < 0 := by
      linarith [hQ.root_le_zero (mem_sortedRootsDesc.mp (List.getElem_mem (by omega :
        i < Q.sortedRootsDesc.length))), hgap_i]
    have hS_ri1 : (-1 : ℝ) ^ (i + 1) * S.eval (Q.sortedRootsDesc[i + 1]'(by omega)) < 0 := by
      rw [show S.eval (Q.sortedRootsDesc[i + 1]'(by omega)) =
          Q.sortedRootsDesc[i + 1]'(by omega) * Q.eval (Q.sortedRootsDesc[i + 1]'(by omega) + μ) by
          simp [S, hr_root (i + 1) hi],
        ← mul_assoc, mul_comm ((-1 : ℝ) ^ (i + 1)) _, mul_assoc]
      exact mul_neg_of_neg_of_pos hri1_neg (eval_sign_between_sortedRootsDesc hQ.splits
        hQ.leadingCoeff_pos (i + 1) (Q.sortedRootsDesc[i + 1]'(by omega) + μ)
        (Or.inr ⟨by omega, by simpa using (by linarith :
          Q.sortedRootsDesc[i + 1]'(by omega) + μ < Q.sortedRootsDesc[i]'(by omega))⟩)
        (Or.inr ⟨by omega, by linarith⟩))
    have hsq : ((-1 : ℝ) ^ (i + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    obtain ⟨ym, hy1, hy2, hyS⟩ := exists_root_Ioo_of_mul_neg hlt
      (by nlinarith [mul_neg_of_neg_of_pos hS_ri1 hS_pi])
    exact ⟨ym, hy1.le, hy2.le, hyS⟩

/-- **Su--Yang--Zhang Shift Operator Lemma**: for `μ > 0` and `lam ≥ 0`, `suShiftOp μ lam`
preserves nonpositive real-rootedness, simplicity (`roots.Nodup`), and `μ`-separation of descending
roots. -/
theorem isNonposRealRooted_nodup_suShiftOp {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    {Q : ℝ[X]} (hQ : Q.IsNonposRealRooted)
    (hgap : ∀ (i : ℕ) (hi : i + 1 < Q.sortedRootsDesc.length),
      Q.sortedRootsDesc[i + 1] + μ ≤ Q.sortedRootsDesc[i]) :
    (suShiftOp μ lam Q).IsNonposRealRooted ∧ (suShiftOp μ lam Q).roots.Nodup ∧
      ∀ (i : ℕ) (hi : i + 1 < (suShiftOp μ lam Q).sortedRootsDesc.length),
        (suShiftOp μ lam Q).sortedRootsDesc[i + 1] + μ ≤
          (suShiftOp μ lam Q).sortedRootsDesc[i] := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos; · exact suShiftOp_zero_lam hμ hQ hgap
  set S := suShiftOp μ lam Q
  obtain ⟨hS_deg, hS_lc⟩ := suShiftOp_deg_lc (μ := μ) (lam := lam) hQ.ne_zero
  have hS_ne : S ≠ 0 := leadingCoeff_ne_zero.mp (hS_lc ▸ hQ.leadingCoeff_pos.ne')
  have hlen : Q.sortedRootsDesc.length = Q.natDegree := length_sortedRootsDesc_of_splits hQ.splits
  by_cases hd0 : Q.natDegree = 0
  · have hQ_eq : Q = C Q.leadingCoeff := by
      rw [leadingCoeff, hd0]; exact eq_C_of_natDegree_eq_zero hd0
    have hS_eq : S = C Q.leadingCoeff * (X + C lam) := by
      rw [show S = suShiftOp μ lam Q from rfl, suShiftOp_apply]
      conv_lhs => rw [hQ_eq, C_comp]
      ring
    have hnr : S.IsNonposRealRooted := by
      rw [hS_eq]; exact isNonposRealRooted_mul (isNonposRealRooted_C_of_pos hQ.leadingCoeff_pos)
        (isNonposRealRooted_X_add_C_of_nonneg hlam)
    have hSnd : S.roots.Nodup := by
      rw [hS_eq, roots_C_mul _ hQ.leadingCoeff_pos.ne', show X + C lam = X - C (-lam) by
        simp [sub_eq_add_neg], roots_X_sub_C]; exact Multiset.nodup_singleton _
    refine ⟨hnr, hSnd, fun i hi ↦ ?_⟩
    rw [length_sortedRootsDesc_of_splits hnr.splits, hS_deg, hd0] at hi; omega
  have hd_pos := Nat.pos_of_ne_zero hd0
  have hr_root : ∀ (j : ℕ) (hj : j < Q.natDegree),
      Q.eval (Q.sortedRootsDesc[j]'(hlen ▸ hj)) = 0 := fun j hj ↦
    (mem_roots hQ.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem (hlen ▸ hj)))
  have hr_le : ∀ (j : ℕ) (hj : j < Q.natDegree), Q.sortedRootsDesc[j]'(hlen ▸ hj) ≤ 0 :=
    fun j hj ↦ hQ.root_le_zero (mem_sortedRootsDesc.mp (List.getElem_mem (hlen ▸ hj)))
  have hex : ∀ k : Fin (Q.natDegree + 1), ∃ y, S.eval y = 0 ∧ (k.val = 0 → y ≤ 0) ∧
      (∀ hk : 0 < k.val, y ≤ Q.sortedRootsDesc[k.val - 1]'(by omega) - μ) ∧
      (∀ hk : k.val < Q.natDegree, Q.sortedRootsDesc[k.val]'(by omega) ≤ y) := fun k ↦ by
    rcases eq_or_ne k.val 0 with hk0 | hk0
    · refine (eq_or_lt_of_le (hr_le 0 hd_pos)).elim
        (fun h0 ↦ ⟨0, by simp [S, h0 ▸ hr_root 0 hd_pos], fun _ ↦ le_rfl, fun hk ↦ by omega,
          fun _ ↦ by rw [show Q.sortedRootsDesc[k.val]'(by omega) =
            Q.sortedRootsDesc[0]'(by omega) by simp [hk0], h0]⟩) fun hlt0 ↦ ?_
      have hS0 : 0 < S.eval 0 := by
        have hQ0 := eval_sign_between_sortedRootsDesc hQ.splits hQ.leadingCoeff_pos 0 0
          (Or.inl rfl) (Or.inr ⟨by omega, hlt0⟩)
        simpa [S] using mul_pos hlam_pos hQ0
      have hP0 := eval_sign_between_sortedRootsDesc hQ.splits hQ.leadingCoeff_pos 0
        (Q.sortedRootsDesc[0]'(by omega) + μ) (Or.inl rfl) (Or.inr ⟨by omega, by linarith⟩)
      have hSr : S.eval (Q.sortedRootsDesc[0]'(by omega)) < 0 := by
        rw [show S.eval (Q.sortedRootsDesc[0]'(by omega)) = Q.sortedRootsDesc[0]'(by omega) *
          Q.eval (Q.sortedRootsDesc[0]'(by omega) + μ) by simp [S, hr_root 0 hd_pos]]
        exact mul_neg_of_neg_of_pos hlt0 (by simpa using hP0)
      obtain ⟨y₀, hy1, hy2, hyS⟩ := exists_root_Ioo_of_mul_neg hlt0 (by nlinarith)
      exact ⟨y₀, hyS, fun _ ↦ hy2.le, fun hk ↦ by omega, fun _ ↦ by simpa [hk0] using hy1.le⟩
    · rcases eq_or_ne k.val Q.natDegree with hkl | hkl
      · obtain ⟨yb, hy2, hyS⟩ := suShiftOp_bot_root hμ hlam_pos hQ hd_pos
        exact ⟨yb, hyS, fun h0 ↦ (hk0 h0).elim, fun _ ↦ by simpa [hkl] using hy2.le,
          fun hk ↦ by omega⟩
      · have hik : (k.val - 1) + 1 = k.val := by omega
        obtain ⟨ym, hy1, hy2, hyS⟩ := suShiftOp_mid_root hμ hlam_pos hQ hgap (i := k.val - 1)
          (by omega)
        exact ⟨ym, hyS, fun h0 ↦ (hk0 h0).elim, fun _ ↦ hy2, fun _ ↦ by simpa only [hik] using hy1⟩
  choose y hy_root hy_0 hy_hi hy_lo using hex
  have hy_nn : ∀ k, y k ≤ 0 := fun k ↦ (eq_or_ne k.val 0).elim (hy_0 k) fun hk0 ↦ by
    linarith [hy_hi k (Nat.pos_of_ne_zero hk0), hr_le (k.val - 1) (by omega)]
  have hy_gap : ∀ (k : ℕ) (hk : k + 1 < Q.natDegree + 1),
      y ⟨k + 1, hk⟩ + μ ≤ y ⟨k, by omega⟩ := fun k hk ↦ by
    have h1 := hy_lo ⟨k, by omega⟩ (by omega : k < Q.natDegree)
    have h2 := hy_hi ⟨k + 1, hk⟩ (Nat.succ_pos k); simp only [Nat.add_sub_cancel] at h2; linarith
  obtain ⟨hS_spl, hS_nd, hS_sort⟩ := sortedRootsDesc_of_strictAnti_roots hS_ne hS_deg y hy_root
    (strictAnti_of_gap hμ y hy_gap)
  have hSlen : S.sortedRootsDesc.length = Q.natDegree + 1 := by rw [hS_sort, List.length_ofFn]
  refine ⟨⟨⟨hS_spl, hS_lc ▸ hQ.leadingCoeff_pos⟩, fun r hr ↦ ?_⟩, hS_nd, fun i hi ↦ ?_⟩
  · rw [← mem_sortedRootsDesc, hS_sort, List.mem_ofFn] at hr; rcases hr with ⟨k, rfl⟩; exact hy_nn k
  · change S.sortedRootsDesc[i + 1] + μ ≤ S.sortedRootsDesc[i]
    simp only [hS_sort, List.getElem_ofFn]; exact hy_gap i (hSlen ▸ hi)

private lemma genAscPochhammerTransform_X_add_C_mul (μ lam : ℝ) (g : ℝ[X]) :
    basisTransform (genAscPochhammer ℝ μ) ((X + C lam) * g) =
      suShiftOp μ lam (basisTransform (genAscPochhammer ℝ μ) g) := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq => rw [mul_add, map_add, ihp, ihq, map_add, map_add]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm, map_smul, map_smul,
      add_mul, mul_comm (C lam), ← pow_succ', map_add, basisTransform_X_pow,
      show X ^ k * C lam = C lam * X ^ k by ring, basisTransform_C_mul_X_pow,
      basisTransform_X_pow, genAscPochhammer_succ_left, suShiftOp_apply]
    simp only [smul_eq_C_mul, mul_comp, C_comp]; ring

private lemma genAscPochhammerTransform_prod_induction {μ : ℝ} (hμ : 0 < μ) (s : Multiset ℝ)
    (hs : ∀ α ∈ s, 0 ≤ α) : ∀ c : ℝ, 0 < c →
      (basisTransform (genAscPochhammer ℝ μ)
        (C c * (s.map fun α ↦ X + C α).prod)).IsNonposRealRooted ∧
      (basisTransform (genAscPochhammer ℝ μ)
        (C c * (s.map fun α ↦ X + C α).prod)).roots.Nodup ∧
      ∀ (i : ℕ) (hi : i + 1 < (basisTransform (genAscPochhammer ℝ μ)
          (C c * (s.map fun α ↦ X + C α).prod)).sortedRootsDesc.length),
        (basisTransform (genAscPochhammer ℝ μ)
            (C c * (s.map fun α ↦ X + C α).prod)).sortedRootsDesc[i + 1] + μ ≤
          (basisTransform (genAscPochhammer ℝ μ)
            (C c * (s.map fun α ↦ X + C α).prod)).sortedRootsDesc[i] := by
  induction s using Multiset.induction_on with
  | empty =>
    intro c hc; have hQ : basisTransform (genAscPochhammer ℝ μ)
        (C c * ((0 : Multiset ℝ).map fun α ↦ X + C α).prod) = C c := by
      rw [Multiset.map_zero, Multiset.prod_zero, mul_one,
        show basisTransform (genAscPochhammer ℝ μ) (C c) =
          basisTransform (genAscPochhammer ℝ μ) (C c * X ^ 0) from by simp,
        basisTransform_C_mul_X_pow, genAscPochhammer_zero, mul_one]
    simp_rw [hQ]; refine ⟨isNonposRealRooted_C_of_pos hc, by simp, fun i hi ↦ ?_⟩
    simp only [sortedRootsDesc_C, List.length_nil] at hi; omega
  | cons α s ih =>
    intro c hc; have hprod : C c * ((α ::ₘ s).map fun β ↦ X + C β).prod =
        (X + C α) * (C c * (s.map fun β ↦ X + C β).prod) := by
      rw [Multiset.map_cons, Multiset.prod_cons]; ring
    simp_rw [hprod, genAscPochhammerTransform_X_add_C_mul]
    obtain ⟨h1, _, h3⟩ := ih (fun β hβ ↦ hs β (Multiset.mem_cons_of_mem hβ)) c hc
    exact isNonposRealRooted_nodup_suShiftOp hμ (hs α (Multiset.mem_cons_self α s)) h1 h3

/-- **Su--Yang--Zhang Generalized Rising-Factorial Theorem**: for `μ > 0`, the basis transformation
`X^k ↦ (X | μ)_k` maps every `SplitsNonpos` polynomial to a `SplitsNonpos` polynomial with simple
roots (`roots.Nodup`). -/
theorem splitsNonpos_nodup_genAscPochhammerTransform {μ : ℝ} (hμ : 0 < μ) {p : ℝ[X]}
    (hp : p.SplitsNonpos) :
    (basisTransform (genAscPochhammer ℝ μ) p).SplitsNonpos ∧
      (basisTransform (genAscPochhammer ℝ μ) p).roots.Nodup := by
  by_cases hp0 : p = 0; · subst hp0; simp
  have hpos_case : ∀ q : ℝ[X], q.IsNonposRealRooted →
      (basisTransform (genAscPochhammer ℝ μ) q).SplitsNonpos ∧
        (basisTransform (genAscPochhammer ℝ μ) q).roots.Nodup := fun q hq ↦ by
    set s := q.roots.map Neg.neg
    have hq_eq : q = C q.leadingCoeff * (s.map fun α ↦ X + C α).prod := by
      conv_lhs => rw [hq.splits.eq_prod_roots]
      simp only [s, Multiset.map_map, Function.comp_def, map_neg, sub_eq_add_neg]
    obtain ⟨h1, h2, _⟩ := genAscPochhammerTransform_prod_induction hμ s (fun α hα ↦ by
      rcases Multiset.mem_map.mp hα with ⟨r, hr, rfl⟩; linarith [hq.root_le_zero hr])
      q.leadingCoeff hq.leadingCoeff_pos
    rw [hq_eq]; exact ⟨h1.splitsNonpos, h2⟩
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp0) with _ | hpos
  · obtain ⟨h1, h2⟩ := hpos_case (-p) ((splitsNonpos_iff_isNonposRealRooted_of_pos
      (by rw [leadingCoeff_neg]; linarith)).mp ((splitsNonpos_neg_iff p).mpr hp))
    rw [map_neg, splitsNonpos_neg_iff] at h1; rw [map_neg, roots_neg] at h2; exact ⟨h1, h2⟩
  · exact hpos_case p ((splitsNonpos_iff_isNonposRealRooted_of_pos hpos).mp hp)

end GenAscPochhammer

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma stirlingSecondPoly_one_two :
    stirlingSecondPoly ℝ 1 = X ∧ stirlingSecondPoly ℝ 2 = X ^ 2 + X := by
  have h1 : stirlingSecondPoly ℝ 1 = X := by
    rw [stirlingSecondPoly_succ, stirlingSecondPoly_zero, derivative_one, add_zero, mul_one]
  exact ⟨h1, by rw [stirlingSecondPoly_succ, h1, derivative_X]; ring⟩

/-- Positive witness for Brenti's falling-factorial transform: `descToMonomial ((X + 1)^2) =
X^2 + 3 X + 1` is nonpositive real-rooted. -/
theorem stirlingSecondTransform_X_add_one_sq_witness :
    descToMonomial ((X + 1 : ℝ[X]) ^ 2) = X ^ 2 + C 3 * X + 1 ∧
      (descToMonomial ((X + 1 : ℝ[X]) ^ 2)).IsNonposRealRooted := by
  have heq : descToMonomial ((X + 1 : ℝ[X]) ^ 2) = X ^ 2 + C 3 * X + 1 := by
    rw [show (X + 1 : ℝ[X]) ^ 2 = X ^ 2 + C 2 * X ^ 1 + 1 by
        rw [sq, pow_one]; simp only [map_ofNat]; ring,
      descToMonomial_def, map_add, map_add, basisTransform_X_pow, basisTransform_C_mul_X_pow,
      show (1 : ℝ[X]) = X ^ 0 by simp, basisTransform_X_pow, stirlingSecondPoly_one_two.2,
      stirlingSecondPoly_one_two.1, stirlingSecondPoly_zero]; simp only [map_ofNat]; ring
  exact ⟨heq, isNonposRealRooted_descToMonomial (by
    rw [sq]
    exact isNonposRealRooted_mul isNonposRealRooted_X_add_one isNonposRealRooted_X_add_one)⟩

/-- Positive witness for the Su--Yang--Zhang rising-factorial transform: for `μ = 2`, transforming
`(X + 1)^2` under `(X | 2)_k` gives `X^2 + 4 X + 1`, which splits with simple nonpositive roots. -/
theorem genAscPochhammerTransform_X_add_one_sq_witness :
    basisTransform (genAscPochhammer ℝ 2) ((X + 1 : ℝ[X]) ^ 2) = X ^ 2 + C 4 * X + 1 ∧
      (basisTransform (genAscPochhammer ℝ 2) ((X + 1 : ℝ[X]) ^ 2)).SplitsNonpos ∧
      (basisTransform (genAscPochhammer ℝ 2) ((X + 1 : ℝ[X]) ^ 2)).roots.Nodup := by
  have hP1 : genAscPochhammer ℝ 2 1 = X := by
    rw [genAscPochhammer_succ, genAscPochhammer_zero]; simp
  have hP2 : genAscPochhammer ℝ 2 2 = X ^ 2 + C 2 * X := by
    rw [genAscPochhammer_succ, hP1]; simp only [Nat.cast_one, one_mul]; ring
  have heq : basisTransform (genAscPochhammer ℝ 2) ((X + 1 : ℝ[X]) ^ 2) = X ^ 2 + C 4 * X + 1 := by
    rw [show (X + 1 : ℝ[X]) ^ 2 = X ^ 2 + C 2 * X ^ 1 + 1 by
        rw [sq, pow_one]; simp only [map_ofNat]; ring,
      map_add, map_add, basisTransform_X_pow, basisTransform_C_mul_X_pow,
      show (1 : ℝ[X]) = X ^ 0 by simp, basisTransform_X_pow, hP2, hP1, genAscPochhammer_zero]
    simp only [map_ofNat]; ring
  exact ⟨heq, splitsNonpos_nodup_genAscPochhammerTransform (by norm_num) (by
    rw [sq]; exact (isNonposRealRooted_mul isNonposRealRooted_X_add_one
      isNonposRealRooted_X_add_one).splitsNonpos)⟩

/-- Sharpness witness for Brenti's falling-factorial transform: `(X - 1)^2` is positive-leading
real-rooted, yet `descToMonomial ((X - 1)^2) = X^2 - X + 1` does not split over `ℝ`. -/
theorem not_splits_stirlingSecondTransform_X_sub_one_sq :
    ((X - 1 : ℝ[X]) ^ 2).IsPosLeadRealRooted ∧
      descToMonomial ((X - 1 : ℝ[X]) ^ 2) = X ^ 2 - X + 1 ∧
      ¬ (descToMonomial ((X - 1 : ℝ[X]) ^ 2)).Splits := by
  have heq : descToMonomial ((X - 1 : ℝ[X]) ^ 2) = X ^ 2 - X + 1 := by
    rw [show (X - 1 : ℝ[X]) ^ 2 = X ^ 2 - C 2 * X ^ 1 + 1 by
        rw [sq, pow_one]; simp only [map_ofNat]; ring,
      sub_eq_add_neg, descToMonomial_def, map_add, map_add, map_neg, basisTransform_X_pow,
      basisTransform_C_mul_X_pow, show (1 : ℝ[X]) = X ^ 0 by simp, basisTransform_X_pow,
      stirlingSecondPoly_one_two.2, stirlingSecondPoly_one_two.1, stirlingSecondPoly_zero]
    simp only [map_ofNat]; ring
  have hns : ¬ (X ^ 2 - X + 1 : ℝ[X]).Splits := fun hs ↦ by
    have hne : (X ^ 2 - X + 1 : ℝ[X]) ≠ 0 := fun h0 ↦ by simpa using congrArg (eval 0) h0
    have hdeg : (X ^ 2 - X + 1 : ℝ[X]).natDegree = 2 := by
      have hsub : (X ^ 2 - X : ℝ[X]).natDegree = 2 := by
        rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt] <;> simp
      rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [hsub]
    have hempty : (X ^ 2 - X + 1 : ℝ[X]).roots = 0 := Multiset.eq_zero_iff_forall_notMem.mpr
      fun r hr ↦ by have hev := (mem_roots hne).mp hr; simp only [IsRoot.def, eval_add, eval_sub,
        eval_pow, eval_X, eval_one] at hev; nlinarith [sq_nonneg (r - 1 / 2)]
    have hcard := hs.natDegree_eq_card_roots; rw [hdeg, hempty, Multiset.card_zero] at hcard; omega
  exact ⟨by rw [sq]; exact
    isPosLeadRealRooted_mul isPosLeadRealRooted_X_sub_one isPosLeadRealRooted_X_sub_one,
    heq, by rwa [heq]⟩

end Witnesses

end Polynomial
