module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.LaurentLattice

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Polynomial.Chebyshev
import TauCeti.Analysis.Complex.Schwarz
import TauCeti.NumberTheory.Transcendental.Baker.Delta
import TauCeti.RingTheory.Binomial

/-!
# Chebyshev Basis Change and Two-Variable Schwarz Bound for Interpolation Determinants

This module develops the analytic and algebraic determinant machinery for the
Laurent–Mignotte–Nesterenko two-logarithm lower bound:

* `LaurentAnalytic.chebyshevScaled`: Chebyshev polynomials scaled to match the leading
  coefficient $1 / k!$ of Baker's binomial polynomials $\Delta(X; k)$, together with their
  supremum bound on $[-B, B]$.
* `LaurentAnalytic.det_eq_of_same_leadingCoeff` and
  `LaurentAnalytic.det_multichoose_eq_det_chebyshev`: invariance of lifted-triangle
  interpolation determinants under polynomial basis changes preserving degrees and leading
  coefficients.
* `LaurentAnalytic.sum_natDegree_ge_choose_two_of_linearIndependent` and
  `LaurentAnalytic.sum_choose_two_add_mul_ge`: vanishing-order combinatorics and the
  sum-of-squares quadratic lower bound for $c \ge 1/3$.
* `LaurentAnalytic.interp_det_schwarz_bound`: two-variable Cauchy–Schwarz bound for
  interpolation determinants $\det_{i, j}(P_i(x_j) \exp(a_i x_j z + b_i \delta_j w))$.
-/

public section

open Polynomial Finset Metric

namespace LaurentAnalytic

/-! ### Scaled Chebyshev Polynomials and Leading Coefficients -/

/-- The Chebyshev polynomial of degree $k$ rescaled on $[-B, B]$ to have leading coefficient
$1 / k!$, matching Baker's binomial polynomial $\Delta(X; k)$. -/
noncomputable def chebyshevScaled (B : ℝ) (k : ℕ) : ℝ[X] :=
  if k = 0 then 1
  else Polynomial.C (B ^ k / (2 ^ (k - 1) * (k.factorial : ℝ))) *
    (Polynomial.Chebyshev.T ℝ (k : ℤ)).comp (Polynomial.C B⁻¹ * Polynomial.X)

/-- The degree-$0$ scaled Chebyshev polynomial is the constant polynomial `1`. -/
@[simp]
theorem chebyshevScaled_zero (B : ℝ) : chebyshevScaled B 0 = 1 := by
  simp [chebyshevScaled]

/-- For every nonzero scale `B`, the scaled Chebyshev polynomial `chebyshevScaled B k` has
degree `k`. -/
theorem natDegree_chebyshevScaled {B : ℝ} (hB : B ≠ 0) (k : ℕ) :
    (chebyshevScaled B k).natDegree = k := by
  by_cases hk : k = 0
  · subst hk; simp [chebyshevScaled]
  · simp only [chebyshevScaled, hk, ↓reduceIte]
    have hcoeff_ne : B ^ k / (2 ^ (k - 1) * (k.factorial : ℝ)) ≠ 0 := by
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hpow : (2 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      exact div_ne_zero (pow_ne_zero k hB) (mul_ne_zero hpow hfac)
    have hT_deg : (Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree = k := by
      simp
    have hlin_deg : (Polynomial.C B⁻¹ * Polynomial.X : ℝ[X]).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul_X _ (inv_ne_zero hB)]
    have hcomp_deg : ((Polynomial.Chebyshev.T ℝ (k : ℤ)).comp
        (Polynomial.C B⁻¹ * Polynomial.X)).natDegree = k := by
      rw [Polynomial.natDegree_comp, hT_deg, hlin_deg, mul_one]
    rw [Polynomial.natDegree_C_mul hcoeff_ne, hcomp_deg]

/-- For every nonzero scale `B`, the scaled Chebyshev polynomial `chebyshevScaled B k` has
leading coefficient `(k! : ℝ)⁻¹`. -/
theorem leadingCoeff_chebyshevScaled {B : ℝ} (hB : B ≠ 0) (k : ℕ) :
    (chebyshevScaled B k).leadingCoeff = ((k.factorial : ℝ))⁻¹ := by
  by_cases hk : k = 0
  · subst hk; simp [chebyshevScaled]
  · simp only [chebyshevScaled, hk, ↓reduceIte]
    have hT_deg : (Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree = k := by
      simp
    have hT_lc : (Polynomial.Chebyshev.T ℝ (k : ℤ)).leadingCoeff = (2 : ℝ) ^ (k - 1) := by
      simp [Polynomial.Chebyshev.leadingCoeff_T]
    have hlin_deg : (Polynomial.C B⁻¹ * Polynomial.X : ℝ[X]).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X _ (inv_ne_zero hB)
    have hlin_lc : (Polynomial.C B⁻¹ * Polynomial.X : ℝ[X]).leadingCoeff = B⁻¹ := by
      rw [Polynomial.leadingCoeff_C_mul_X]
    have hcomp_lc : ((Polynomial.Chebyshev.T ℝ (k : ℤ)).comp
        (Polynomial.C B⁻¹ * Polynomial.X)).leadingCoeff = (2 : ℝ) ^ (k - 1) * (B⁻¹) ^ k := by
      rw [Polynomial.leadingCoeff_comp (by omega : (Polynomial.C B⁻¹ * Polynomial.X).natDegree ≠ 0),
        hT_lc, hT_deg, hlin_lc]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hpow : (2 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hBk : B ^ k ≠ 0 := pow_ne_zero k hB
    rw [inv_pow]
    field_simp

/-- Uniform supremum bound on `[-B, B]` for the scaled Chebyshev polynomial `chebyshevScaled B k`
when `B > 0`: its absolute value is at most `2 * (B / 2) ^ k / k!`. -/
theorem abs_eval_chebyshevScaled_le {B x : ℝ} (hB : 0 < B) (hx : |x| ≤ B) (k : ℕ) :
    |(chebyshevScaled B k).eval x| ≤ 2 * (B / 2) ^ k / (k.factorial : ℝ) := by
  by_cases hk : k = 0
  · subst hk
    simp only [chebyshevScaled_zero, Polynomial.eval_one, abs_one, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one]
    norm_num
  · simp only [chebyshevScaled, hk, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_X, abs_mul]
    have hxb : |B⁻¹ * x| ≤ 1 := by
      rw [abs_mul, abs_inv, abs_of_pos hB]
      rw [inv_mul_le_iff₀ hB, mul_one]
      exact hx
    have hxb_lo : -1 ≤ B⁻¹ * x := neg_le_of_abs_le hxb
    have hxb_hi : B⁻¹ * x ≤ 1 := le_of_abs_le hxb
    set θ : ℝ := Real.arccos (B⁻¹ * x)
    have hcos : Real.cos θ = B⁻¹ * x := Real.cos_arccos hxb_lo hxb_hi
    have hT_abs : |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (B⁻¹ * x)| ≤ 1 := by
      rw [← hcos, Polynomial.Chebyshev.T_real_cos]
      exact Real.abs_cos_le_one _
    have hc_nonneg : 0 ≤ B ^ k / (2 ^ (k - 1) * (k.factorial : ℝ)) := by positivity
    rw [abs_of_nonneg hc_nonneg]
    have hmul : B ^ k / (2 ^ (k - 1) * (k.factorial : ℝ)) *
        |(Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (B⁻¹ * x)| ≤
        B ^ k / (2 ^ (k - 1) * (k.factorial : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left hT_abs hc_nonneg
    refine hmul.trans_eq ?_
    rw [mul_one, div_pow]
    have h2 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      cases k with
      | zero => exact absurd rfl hk
      | succ m => simp [pow_succ']
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2m : (2 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [h2]
    field_simp

/-- The Baker binomial polynomial `Ring.multichoose (X + 1 : ℚ[X]) k` has leading coefficient
`(k! : ℚ)⁻¹`. -/
theorem leadingCoeff_multichoose_X_add_one (k : ℕ) :
    (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) k).leadingCoeff = ((k.factorial : ℚ))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := TauCeti.Ring.add_one_nsmul_multichoose_add_one (Polynomial.X + 1 : ℚ[X]) k
    have hnsmul : ((k + 1) • Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k + 1)).leadingCoeff =
        ((k + 1 : ℚ)) * (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k + 1)).leadingCoeff := by
      have hc : ((k + 1 : ℕ) : ℚ[X]) = Polynomial.C ((k + 1 : ℚ)) := by simp
      rw [nsmul_eq_mul, hc, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    have hrhs : (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) k *
        ((Polynomial.X + 1 : ℚ[X]) + (k : ℚ[X]))).leadingCoeff =
        (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) k).leadingCoeff := by
      have hlin : (Polynomial.X + 1 : ℚ[X]) + (k : ℚ[X]) =
          Polynomial.X + Polynomial.C ((1 : ℚ) + (k : ℚ)) := by
        simp [add_assoc]
      rw [hlin, Polynomial.leadingCoeff_mul, (Polynomial.monic_X_add_C _).leadingCoeff, mul_one]
    have heq : ((k + 1 : ℚ)) * (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (k + 1)).leadingCoeff =
        ((k.factorial : ℚ))⁻¹ := by
      rw [← hnsmul, hrec, hrhs, ih]
    have hk1 : (k + 1 : ℚ) ≠ 0 := by positivity
    have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    apply mul_left_cancel₀ hk1
    rw [heq]
    field_simp

/-! ### Determinant Invariance Under Leading-Coefficient-Preserving Basis Changes -/

private theorem exists_monic_expansion {K : Type*} [Field K]
    {P : ℕ → K[X]}
    (hP_deg : ∀ k, (P k).natDegree = k)
    (hP_lc_ne : ∀ k, (P k).leadingCoeff ≠ 0) :
    ∀ (d : ℕ) (f : K[X]), f.natDegree ≤ d →
      ∃ c : ℕ → K, f = ∑ j ∈ Finset.range (d + 1), Polynomial.C (c j) * P j ∧
        c d = f.coeff d * (P d).leadingCoeff⁻¹ := by
  intro d
  induction d with
  | zero =>
    intro f hf
    refine ⟨fun _ ↦ f.coeff 0 * (P 0).leadingCoeff⁻¹, ?_, rfl⟩
    rw [Finset.sum_range_one]
    set a : K := (P 0).leadingCoeff
    have hP0 : P 0 = Polynomial.C a := by
      have h0 : (P 0).natDegree = 0 := hP_deg 0
      change P 0 = Polynomial.C ((P 0).coeff (P 0).natDegree)
      rw [h0]
      exact Polynomial.eq_C_of_natDegree_eq_zero h0
    have hf0 : f = Polynomial.C (f.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)
    change f = Polynomial.C (f.coeff 0 * a⁻¹) * P 0
    rw [hf0, hP0, ← Polynomial.C_mul, mul_assoc, inv_mul_cancel₀ (hP_lc_ne 0), mul_one]
    simp
  | succ d ih =>
    intro f hf
    set α : K := f.coeff (d + 1) * (P (d + 1)).leadingCoeff⁻¹
    set g : K[X] := f - Polynomial.C α * P (d + 1)
    have hg_deg : g.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hmd : m = d + 1
      · subst hmd
        have hlc : (P (d + 1)).coeff (d + 1) = (P (d + 1)).leadingCoeff := by
          rw [Polynomial.leadingCoeff, hP_deg (d + 1)]
        rw [hlc, mul_assoc, inv_mul_cancel₀ (hP_lc_ne (d + 1)), mul_one, sub_self]
      · have hgt : d + 1 < m := by omega
        have hf0 : f.coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hgt)
        have hP0 : (P (d + 1)).coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP_deg]; exact hgt)
        rw [hf0, hP0, mul_zero, sub_zero]
    obtain ⟨c', hc'_eq, _⟩ := ih g hg_deg
    refine ⟨fun j ↦ if j = d + 1 then α else c' j, ?_, by simp [α]⟩
    rw [Finset.sum_range_succ]
    have hsum_prev : ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (if j = d + 1 then α else c' j) * P j =
        ∑ j ∈ Finset.range (d + 1), Polynomial.C (c' j) * P j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp [show j ≠ d + 1 by omega]
    dsimp only
    rw [hsum_prev, ite_eq_left rfl, ← hc'_eq]
    simp [g]

/-- If two polynomial families $P_k, Q_k \in K[X]$ share the exact same degree $k$ and nonzero
leading coefficient, then on any downward-closed index set $\mathcal{I} \subseteq \mathbb{N}^2$,
the interpolation determinants $\det_{i, j}(P_{k_i}(x_j) f(l_i, j))$ and
$\det_{i, j}(Q_{k_i}(x_j) f(l_i, j))$ are equal. -/
theorem det_eq_of_same_leadingCoeff {K : Type*} [Field K] {N : ℕ}
    {idx : Fin N → ℕ × ℕ} (hidx_inj : Function.Injective idx)
    (hidx_down : ∀ i k', k' ≤ (idx i).1 → ∃ i', idx i' = (k', (idx i).2))
    {P Q : ℕ → K[X]}
    (hP_deg : ∀ k, (P k).natDegree = k) (hQ_deg : ∀ k, (Q k).natDegree = k)
    (hPQ_lc : ∀ k, (P k).leadingCoeff = (Q k).leadingCoeff)
    (hP_lc_ne : ∀ k, (P k).leadingCoeff ≠ 0)
    (x : Fin N → K) (f : ℕ → Fin N → K) :
    (Matrix.of fun i j : Fin N ↦ (P (idx i).1).eval (x j) * f (idx i).2 j).det =
      (Matrix.of fun i j : Fin N ↦ (Q (idx i).1).eval (x j) * f (idx i).2 j).det := by
  classical
  have hexp : ∀ k : ℕ, ∃ c : ℕ → K,
      Q k = ∑ m ∈ Finset.range (k + 1), Polynomial.C (c m) * P m ∧ c k = 1 := by
    intro k
    obtain ⟨c, hc_eq, hc_top⟩ :=
      exists_monic_expansion hP_deg hP_lc_ne k (Q k) (le_of_eq (hQ_deg k))
    refine ⟨c, hc_eq, ?_⟩
    have hQl : (Q k).coeff k = (Q k).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hQ_deg k]
    rw [hc_top, hQl, ← hPQ_lc k, mul_inv_cancel₀ (hP_lc_ne k)]
  choose c hc_eq hc_one using hexp
  let U : Matrix (Fin N) (Fin N) K := Matrix.of fun i i' ↦
    if (idx i').2 = (idx i).2 ∧ (idx i').1 ≤ (idx i).1 then c (idx i).1 (idx i').1 else 0
  let MP : Matrix (Fin N) (Fin N) K :=
    Matrix.of fun i j ↦ (P (idx i).1).eval (x j) * f (idx i).2 j
  let MQ : Matrix (Fin N) (Fin N) K :=
    Matrix.of fun i j ↦ (Q (idx i).1).eval (x j) * f (idx i).2 j
  have hmul : U * MP = MQ := by
    ext i j
    simp only [Matrix.mul_apply, U, MP, MQ, Matrix.of_apply]
    have hfilt : ∑ i' : Fin N,
        (if (idx i').2 = (idx i).2 ∧ (idx i').1 ≤ (idx i).1 then c (idx i).1 (idx i').1 else 0) *
          ((P (idx i').1).eval (x j) * f (idx i').2 j) =
        ∑ i' ∈ Finset.univ.filter
          (fun i' : Fin N ↦ (idx i').2 = (idx i).2 ∧ (idx i').1 ≤ (idx i).1),
          c (idx i).1 (idx i').1 * (P (idx i').1).eval (x j) * f (idx i).2 j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      split_ifs with h
      · rw [h.1]; ring
      · ring
    rw [hfilt, ← Finset.sum_mul]
    have hbij : ∑ i' ∈ Finset.univ.filter
        (fun i' : Fin N ↦ (idx i').2 = (idx i).2 ∧ (idx i').1 ≤ (idx i).1),
        c (idx i).1 (idx i').1 * (P (idx i').1).eval (x j) =
        ∑ m ∈ Finset.range ((idx i).1 + 1), c (idx i).1 m * (P m).eval (x j) := by
      refine Finset.sum_nbij (fun i' ↦ (idx i').1) ?_ ?_ ?_ ?_
      · intro i' hi'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact hidx_inj (Prod.ext heq (hi₁.1.trans hi₂.1.symm))
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_range] at hm
        obtain ⟨i', hi'⟩ := hidx_down i m (by omega)
        refine ⟨i', ?_, by dsimp only; rw [hi']⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hi']
        omega
      · intro _ _; rfl
    rw [hbij]
    have hQeval : (Q (idx i).1).eval (x j) =
        ∑ m ∈ Finset.range ((idx i).1 + 1), c (idx i).1 m * (P m).eval (x j) := by
      have h := congr_arg (Polynomial.evalRingHom (x j)) (hc_eq (idx i).1)
      rw [map_sum] at h
      simpa only [Polynomial.coe_evalRingHom, map_mul, Polynomial.eval_C] using h
    rw [← hQeval]
  let e : Equiv.Perm (Fin N) := Tuple.sort (fun i : Fin N ↦ (idx i).1)
  have he_mono : Monotone (fun a : Fin N ↦ (idx (e a)).1) :=
    Tuple.monotone_sort (fun i : Fin N ↦ (idx i).1)
  let U' : Matrix (Fin N) (Fin N) K := Matrix.reindex e.symm e.symm U
  have hlt : U'.IsLowerTriangular := by
    intro a b hab
    have hab' : a < b := hab
    simp only [U', Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, U,
      Matrix.of_apply]
    split_ifs with h
    · exfalso
      have hle : (idx (e a)).1 ≤ (idx (e b)).1 := he_mono hab'.le
      have heq1 : (idx (e b)).1 = (idx (e a)).1 := le_antisymm h.2 hle
      have heq : idx (e b) = idx (e a) := Prod.ext heq1 h.1
      have : b = a := e.injective (hidx_inj heq)
      exact hab'.ne' this
    · rfl
  have hU'_det : U'.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U' hlt]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    simp only [U', Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, U,
      Matrix.of_apply, le_refl, and_self, ↓reduceIte]
    exact hc_one (idx (e a)).1
  have hU_det : U.det = 1 := by
    rw [← Matrix.det_reindex_self e.symm U]
    exact hU'_det
  have hdet : MQ.det = U.det * MP.det := by rw [← hmul, Matrix.det_mul]
  rw [hU_det, one_mul] at hdet
  exact hdet.symm

/-- Lifted-triangle interpolation determinants with Baker's binomial polynomials $\Delta(X; k)$
equal the corresponding determinants with rescaled Chebyshev polynomials `chebyshevScaled B k`. -/
theorem det_multichoose_eq_det_chebyshev {M q c₀ : ℕ} {B : ℝ} (hB : B ≠ 0)
    (idx : Fin (LaurentZero.liftedTriSet M q c₀).card ≃ ↥(LaurentZero.liftedTriSet M q c₀))
    (x : Fin (LaurentZero.liftedTriSet M q c₀).card → ℝ)
    (f : ℕ → Fin (LaurentZero.liftedTriSet M q c₀).card → ℂ) :
    (Matrix.of fun i j ↦
      ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).val.1).map (algebraMap ℚ ℂ)).eval
          (x j : ℂ) * f (idx i).val.2 j).det =
    (Matrix.of fun i j ↦
      ((chebyshevScaled B (idx i).val.1).map (algebraMap ℝ ℂ)).eval
          (x j : ℂ) * f (idx i).val.2 j).det := by
  let idx' : Fin (LaurentZero.liftedTriSet M q c₀).card → ℕ × ℕ := fun i ↦ (idx i).val
  have hidx_inj : Function.Injective idx' := fun i₁ i₂ h ↦ idx.injective (Subtype.ext h)
  have hidx_down : ∀ i k', k' ≤ (idx' i).1 → ∃ i', idx' i' = (k', (idx' i).2) := by
    intro i k' hk'
    have hmem_i := LaurentZero.mem_liftedTriSet.mp (idx i).property
    have hmem' : (k', (idx' i).2) ∈ LaurentZero.liftedTriSet M q c₀ :=
      LaurentZero.mem_liftedTriSet.mpr ⟨hmem_i.1, le_trans hk' hmem_i.2⟩
    refine ⟨idx.symm ⟨(k', (idx' i).2), hmem'⟩, ?_⟩
    simp [idx']
  have hP_deg : ∀ k,
      ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) k).map (algebraMap ℚ ℂ)).natDegree = k := by
    intro k
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
      TauCeti.natDegree_multichoose_X_add_one]
  have hQ_deg : ∀ k, ((chebyshevScaled B k).map (algebraMap ℝ ℂ)).natDegree = k := by
    intro k
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      natDegree_chebyshevScaled hB]
  have hP_lc : ∀ k,
      ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) k).map (algebraMap ℚ ℂ)).leadingCoeff =
        ((k.factorial : ℂ))⁻¹ := by
    intro k
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ ℂ).injective,
      leadingCoeff_multichoose_X_add_one]
    simp
  have hQ_lc : ∀ k,
      ((chebyshevScaled B k).map (algebraMap ℝ ℂ)).leadingCoeff = ((k.factorial : ℂ))⁻¹ := by
    intro k
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective,
      leadingCoeff_chebyshevScaled hB]
    simp
  exact det_eq_of_same_leadingCoeff hidx_inj hidx_down hP_deg hQ_deg
    (fun k ↦ (hP_lc k).trans (hQ_lc k).symm)
    (fun k ↦ by rw [hP_lc]; exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
    (fun j ↦ (x j : ℂ)) f

/-! ### Vanishing-Order Combinatorics and Sum-of-Squares Lower Bound -/

private theorem two_mul_sum_fin_val (n : ℕ) :
    2 * ∑ i : Fin n, (i : ℕ) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h : 2 * (∑ i : Fin m, (i : ℕ) + m) = 2 * ∑ i : Fin m, (i : ℕ) + 2 * m := by ring
    rw [h, ih]
    cases m with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring

private theorem fin_val_le_of_strictMono {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) :
    ∀ i : Fin n, i.val ≤ f i := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hm : m < n := by omega
    have hlt : f ⟨m, hm⟩ < f ⟨m + 1, hk⟩ := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    have hle : m ≤ f ⟨m, hm⟩ := ih hm
    dsimp only at hle ⊢
    omega

private theorem sum_natDegree_ge_of_inj {n : ℕ} {d : Fin n → ℕ}
    (hinj : Function.Injective d) :
    n * (n - 1) ≤ 2 * ∑ i : Fin n, d i := by
  let e : Equiv.Perm (Fin n) := Tuple.sort d
  have hmono : Monotone (d ∘ e) := Tuple.monotone_sort d
  have hstrict : StrictMono (d ∘ e) := hmono.strictMono_of_injective (hinj.comp e.injective)
  have hge : ∀ i : Fin n, i.val ≤ (d ∘ e) i := fin_val_le_of_strictMono hstrict
  have hsum_eq : ∑ i : Fin n, d i = ∑ i : Fin n, (d ∘ e) i :=
    (Equiv.sum_comp e d).symm
  rw [hsum_eq, ← two_mul_sum_fin_val n]
  exact Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun i _ ↦ hge i)

private theorem sum_natDegree_ge_aux :
    ∀ (S : ℕ) {n : ℕ} (p : Fin n → ℂ[X]),
      ∑ i : Fin n, (p i).natDegree = S →
      LinearIndependent ℂ p →
      n * (n - 1) ≤ 2 * S := by
  intro S
  induction S using Nat.strongRecOn with
  | ind S ih =>
    intro n p hS hli
    by_cases hinj : Function.Injective (fun i : Fin n ↦ (p i).natDegree)
    · rw [← hS]
      exact sum_natDegree_ge_of_inj hinj
    · simp only [Function.Injective, not_forall] at hinj
      rcases hinj with ⟨i₁, i₂, hdeg, hne⟩
      have hne' : i₁ ≠ i₂ := hne
      have hp₁ : p i₁ ≠ 0 := hli.ne_zero i₁
      have hp₂ : p i₂ ≠ 0 := hli.ne_zero i₂
      have hdeg_pos : 0 < (p i₂).natDegree := by
        by_contra h0
        have h0' : (p i₂).natDegree = 0 := by omega
        have h0₁ : (p i₁).natDegree = 0 := hdeg.trans h0'
        set a₁ : ℂ := (p i₁).leadingCoeff
        set a₂ : ℂ := (p i₂).leadingCoeff
        have hc₁ : p i₁ = Polynomial.C a₁ := by
          change p i₁ = Polynomial.C ((p i₁).coeff (p i₁).natDegree)
          rw [h0₁]
          exact Polynomial.eq_C_of_natDegree_eq_zero h0₁
        have hc₂ : p i₂ = Polynomial.C a₂ := by
          change p i₂ = Polynomial.C ((p i₂).coeff (p i₂).natDegree)
          rw [h0']
          exact Polynomial.eq_C_of_natDegree_eq_zero h0'
        have hcomb : a₂ • p i₁ - a₁ • p i₂ = 0 := by
          rw [hc₁, hc₂, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
            ← Polynomial.C_mul, ← Polynomial.C_mul, mul_comm, sub_self]
        have hrel := Fintype.linearIndependent_iff.mp hli
          (fun i ↦ if i = i₁ then a₂ else if i = i₂ then -a₁ else 0) (by
            have h1 : ∑ i : Fin n,
                (if i = i₁ then a₂ else if i = i₂ then -a₁ else 0) • p i =
                a₂ • p i₁ + (-a₁) • p i₂ := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
              simp only [↓reduceIte]
              congr 1
              rw [← Finset.add_sum_erase _ _
                (Finset.mem_erase.mpr ⟨hne'.symm, Finset.mem_univ i₂⟩)]
              simp only [hne'.symm, ↓reduceIte]
              have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
                  (if i = i₁ then a₂ else if i = i₂ then -a₁ else 0) • p i = 0 := by
                refine Finset.sum_eq_zero fun i hi ↦ ?_
                simp only [Finset.mem_erase] at hi
                simp [hi.1, hi.2.1]
              rw [hrest, add_zero]
            rw [h1, neg_smul, ← sub_eq_add_neg, hcomb]) i₁
        simp only [↓reduceIte] at hrel
        exact Polynomial.leadingCoeff_ne_zero.mpr hp₂ hrel
      set α : ℂ := (p i₂).leadingCoeff / (p i₁).leadingCoeff
      set q : Fin n → ℂ[X] := Function.update p i₂ (p i₂ - Polynomial.C α * p i₁)
      have hq_deg : (q i₂).natDegree < (p i₂).natDegree := by
        simp only [q, Function.update_self]
        have hle : (p i₂ - Polynomial.C α * p i₁).natDegree ≤ (p i₂).natDegree := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl ?_)
          calc (Polynomial.C α * p i₁).natDegree
              ≤ (Polynomial.C α).natDegree + (p i₁).natDegree := Polynomial.natDegree_mul_le
            _ = (p i₂).natDegree := by rw [Polynomial.natDegree_C, zero_add, hdeg]
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hne_sub : p i₂ - Polynomial.C α * p i₁ ≠ 0 := by
          intro h0
          rw [h0, Polynomial.natDegree_zero] at heq
          omega
        have hlc_ne : (p i₂ - Polynomial.C α * p i₁).coeff (p i₂).natDegree ≠ 0 := by
          rw [← heq]
          exact Polynomial.leadingCoeff_ne_zero.mpr hne_sub
        apply hlc_ne
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← hdeg, Polynomial.coeff_natDegree,
          hdeg, Polynomial.coeff_natDegree]
        have hlc₁ : (p i₁).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp₁
        simp only [α]
        field_simp
        ring
      have hq_sum_lt : ∑ i : Fin n, (q i).natDegree < S := by
        rw [← hS]
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₂, Finset.mem_univ i₂, hq_deg⟩
        by_cases hi : i = i₂
        · subst hi; exact hq_deg.le
        · simp [q, hi]
      have hq_li : LinearIndependent ℂ q := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        set c' : Fin n → ℂ := fun i ↦ if i = i₁ then c i₁ - α * c i₂ else c i
        have hc'_sum : ∑ i : Fin n, c' i • p i = 0 := by
          rw [← hc]
          have hq_exp : ∑ i : Fin n, c i • q i =
              ∑ i : Fin n, c i • p i - (α * c i₂) • p i₁ := by
            rw [← Finset.add_sum_erase Finset.univ (fun i ↦ c i • q i) (Finset.mem_univ i₂),
              ← Finset.add_sum_erase Finset.univ (fun i ↦ c i • p i) (Finset.mem_univ i₂)]
            have hrest : ∑ i ∈ Finset.univ.erase i₂, c i • q i =
                ∑ i ∈ Finset.univ.erase i₂, c i • p i := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              simp [q, Finset.ne_of_mem_erase hi]
            rw [hrest]
            simp only [q, Function.update_self, smul_sub, Polynomial.smul_eq_C_mul]
            rw [Polynomial.C_mul]
            ring
          have hc'_exp : ∑ i : Fin n, c' i • p i =
              ∑ i : Fin n, c i • p i - (α * c i₂) • p i₁ := by
            rw [← Finset.add_sum_erase Finset.univ (fun i ↦ c' i • p i) (Finset.mem_univ i₁),
              ← Finset.add_sum_erase Finset.univ (fun i ↦ c i • p i) (Finset.mem_univ i₁)]
            have hrest : ∑ i ∈ Finset.univ.erase i₁, c' i • p i =
                ∑ i ∈ Finset.univ.erase i₁, c i • p i := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              simp [c', Finset.ne_of_mem_erase hi]
            rw [hrest]
            simp only [c', ↓reduceIte, sub_smul]
            abel
          rw [hq_exp, hc'_exp]
        have hc'_zero := Fintype.linearIndependent_iff.mp hli c' hc'_sum
        have hc₂ : c i₂ = 0 := by
          have := hc'_zero i₂
          simpa [c', hne'.symm] using this
        intro i
        by_cases hi : i = i₁
        · rw [hi]
          have h1 := hc'_zero i₁
          simp only [c', ↓reduceIte, hc₂, mul_zero, sub_zero] at h1
          exact h1
        · have := hc'_zero i
          simpa [c', hi] using this
      exact le_trans (ih _ hq_sum_lt q rfl hq_li) (Nat.mul_le_mul_left 2 hq_sum_lt.le)

/-- Any $n$ linearly independent polynomials in $\mathbb{C}[X]$ satisfy
$n(n - 1) \le 2 \sum_{i=1}^n \deg p_i$. -/
theorem sum_natDegree_ge_choose_two_of_linearIndependent {n : ℕ} {p : Fin n → ℂ[X]}
    (hli : LinearIndependent ℂ p) :
    n * (n - 1) ≤ 2 * ∑ i : Fin n, (p i).natDegree :=
  sum_natDegree_ge_aux (∑ i : Fin n, (p i).natDegree) p rfl hli

private theorem sos_quad_bound {a b R Nr c : ℝ}
    (hc : 1 / 3 ≤ c) (hR : 0 ≤ R) (hN : 0 ≤ Nr) (hsum : a + b + R = Nr) :
    (1 + 2 * c - c ^ 2) / 4 * Nr ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 + c * Nr * (b + 2 * R) := by
  have h1 : 0 ≤ (a - (1 + c) / 2 * Nr) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (b - (1 - c) / 2 * Nr) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (3 * c - 1) / 2 * Nr * R := by
    have : 0 ≤ (3 * c - 1) / 2 := by linarith
    positivity
  have hident :
      (a ^ 2 + b ^ 2) / 2 + c * Nr * (b + 2 * R) - (1 + 2 * c - c ^ 2) / 4 * Nr ^ 2 =
      (a - (1 + c) / 2 * Nr) ^ 2 / 2 + (b - (1 - c) / 2 * Nr) ^ 2 / 2 +
        (3 * c - 1) / 2 * Nr * R + (a + b + R - Nr) * ((1 + c) / 2 * Nr) := by
    ring
  have hz : a + b + R - Nr = 0 := by linarith
  rw [hz, zero_mul, add_zero] at hident
  linarith

/-- One-line sum-of-squares lower bound: for any tuple $r : \mathrm{Fin}\, N \to \mathbb{N}$
and any $c \ge 1/3$,
$$\sum_t \binom{N_t}{2} + c N \sum_{i} r_i \ge \frac{1 + 2 c - c^2}{4} N^2 - \frac{N}{2},$$
where $N_t = \lvert \{i : r_i = t\} \rvert$. -/
theorem sum_choose_two_add_mul_ge {N : ℕ} (r : Fin N → ℕ) {c : ℝ} (hc : 1 / 3 ≤ c) :
    (1 + 2 * c - c ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2 ≤
      (∑ t ∈ Finset.univ.image r,
        ((Finset.univ.filter fun i : Fin N ↦ r i = t).card : ℝ) *
          (((Finset.univ.filter fun i : Fin N ↦ r i = t).card : ℝ) - 1) / 2) +
      c * (N : ℝ) * ∑ i : Fin N, (r i : ℝ) := by
  classical
  let S : Finset ℕ := (Finset.univ.image r) ∪ {0, 1}
  let cnt : ℕ → ℝ := fun t ↦ ((Finset.univ.filter fun i : Fin N ↦ r i = t).card : ℝ)
  have hcnt_zero : ∀ t, t ∉ Finset.univ.image r → cnt t = 0 := by
    intro t ht
    simp only [cnt, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ heq
    exact ht (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
  have hsum_cnt : ∑ t ∈ S, cnt t = (N : ℝ) := by
    have hnat : ∑ t ∈ S, (Finset.univ.filter fun i : Fin N ↦ r i = t).card = N := by
      have hcard := Finset.card_eq_sum_card_fiberwise
        (f := r) (s := Finset.univ) (t := S) (fun i _ ↦
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      simpa using hcard.symm
    change ∑ t ∈ S, ((Finset.univ.filter fun i : Fin N ↦ r i = t).card : ℝ) = (N : ℝ)
    exact_mod_cast hnat
  have hsum_r : ∑ i : Fin N, (r i : ℝ) = ∑ t ∈ S, (t : ℝ) * cnt t := by
    have hnat : ∑ i : Fin N, r i =
        ∑ t ∈ S, t * (Finset.univ.filter fun i : Fin N ↦ r i = t).card := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := r) (s := Finset.univ) (t := S)
        (fun i _ ↦ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        smul_eq_mul, mul_comm]
    change ∑ i : Fin N, (r i : ℝ) =
      ∑ t ∈ S, (t : ℝ) * ((Finset.univ.filter fun i : Fin N ↦ r i = t).card : ℝ)
    exact_mod_cast hnat
  have hsum_choose : ∑ t ∈ Finset.univ.image r, cnt t * (cnt t - 1) / 2 =
      ∑ t ∈ S, cnt t * (cnt t - 1) / 2 := by
    refine Finset.sum_subset Finset.subset_union_left fun t _ ht ↦ ?_
    rw [hcnt_zero t ht]; ring
  change (1 + 2 * c - c ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2 ≤
    (∑ t ∈ Finset.univ.image r, cnt t * (cnt t - 1) / 2) +
      c * (N : ℝ) * ∑ i : Fin N, (r i : ℝ)
  rw [hsum_choose, hsum_r]
  have h0S : (0 : ℕ) ∈ S := Finset.mem_union_right _ (by simp)
  have h1S : (1 : ℕ) ∈ S := Finset.mem_union_right _ (by simp)
  let S2 : Finset ℕ := (S.erase 0).erase 1
  have hsplit : ∀ f : ℕ → ℝ, ∑ t ∈ S, f t = f 0 + f 1 + ∑ t ∈ S2, f t := fun f ↦ by
    rw [← Finset.add_sum_erase S f h0S,
      ← Finset.add_sum_erase (S.erase 0) f (Finset.mem_erase.mpr ⟨by decide, h1S⟩)]
    ring
  have hN_eq : cnt 0 + cnt 1 + ∑ t ∈ S2, cnt t = (N : ℝ) := by
    rw [← hsplit cnt, hsum_cnt]
  have hsq_eq : ∑ t ∈ S, cnt t * (cnt t - 1) / 2 =
      (cnt 0 ^ 2 + cnt 1 ^ 2 + ∑ t ∈ S2, cnt t ^ 2) / 2 - (N : ℝ) / 2 := by
    have h1 : ∑ t ∈ S, cnt t * (cnt t - 1) / 2 =
        (∑ t ∈ S, cnt t ^ 2) / 2 - (∑ t ∈ S, cnt t) / 2 := by
      rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [h1, hsum_cnt, hsplit (fun t ↦ cnt t ^ 2)]
  have hr_eq : ∑ t ∈ S, (t : ℝ) * cnt t = cnt 1 + ∑ t ∈ S2, (t : ℝ) * cnt t := by
    rw [hsplit (fun t ↦ (t : ℝ) * cnt t)]
    have h0 : ((0 : ℕ) : ℝ) * cnt 0 = 0 := by norm_num
    have h1 : ((1 : ℕ) : ℝ) * cnt 1 = cnt 1 := by norm_num
    rw [h0, h1, zero_add]
  rw [hsq_eq, hr_eq]
  have hS2_ge : 2 * (∑ t ∈ S2, cnt t) ≤ ∑ t ∈ S2, (t : ℝ) * cnt t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hne1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
    have hne0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 2 ≤ t by omega)
    exact mul_le_mul_of_nonneg_right ht2 (Nat.cast_nonneg _)
  have hS2_sq_nonneg : 0 ≤ ∑ t ∈ S2, cnt t ^ 2 :=
    Finset.sum_nonneg fun t _ ↦ sq_nonneg (cnt t)
  have hR_nonneg : 0 ≤ ∑ t ∈ S2, cnt t := Finset.sum_nonneg fun t _ ↦ Nat.cast_nonneg _
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hkey := sos_quad_bound hc hR_nonneg hN_nonneg hN_eq
  have hcN : 0 ≤ c * (N : ℝ) := mul_nonneg (by linarith) hN_nonneg
  have hr_ineq : c * (N : ℝ) * (cnt 1 + 2 * ∑ t ∈ S2, cnt t) ≤
      c * (N : ℝ) * (cnt 1 + ∑ t ∈ S2, (t : ℝ) * cnt t) :=
    mul_le_mul_of_nonneg_left (by linarith) hcN
  linarith

/-! ### Two-Variable Schwarz Bound for Interpolation Determinants -/

private theorem iteratedDeriv_cexp_const_mul (a : ℂ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ Complex.exp (a * w)) z = a ^ n * Complex.exp (a * z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun w : ℂ ↦ Complex.exp (a * w)) =
        fun w : ℂ ↦ a * Complex.exp (a * w) := by
      funext w
      have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (a * w)) (Complex.exp (a * w) * a) w := by
        simpa using (hasDerivAt_id w |>.const_mul a).cexp
      rw [hd.deriv, mul_comm]
    rw [hderiv, iteratedDeriv_const_mul_field, ih]
    ring

private theorem iteratedDeriv_finset_sum_entire {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, Differentiable ℂ (f i)) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ ∑ i ∈ s, f i w) z =
      ∑ i ∈ s, iteratedDeriv n (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : Differentiable ℂ (f a) := hf a (Finset.mem_insert_self a s)
    have hf_s : Differentiable ℂ (fun w : ℂ ↦ ∑ i ∈ s, f i w) :=
      Differentiable.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun w : ℂ ↦ ∑ i ∈ insert a s, f i w) =
        (fun w ↦ f a w + ∑ i ∈ s, f i w) := by
      funext w
      exact Finset.sum_insert ha
    rw [hfun, iteratedDeriv_fun_add
      ((hf_a.contDiff (n := ⊤)).contDiffAt.of_le le_top)
      ((hf_s.contDiff (n := ⊤)).contDiffAt.of_le le_top),
      Finset.sum_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private theorem finset_sum_pow_eq_sum_pi {N : ℕ} (v : Fin N → ℂ) (m : ℕ) :
    (∑ i : Fin N, v i) ^ m =
      ∑ α : Fin m → Fin N,
        ∏ i : Fin N, v i ^ (Finset.univ.filter fun u : Fin m ↦ α u = i).card := by
  rw [Finset.sum_pow']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.prod_fiberwise_of_maps_to (g := α) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2], Finset.prod_const]

private theorem det_vanish_of_small_order {N : ℕ} {P : Fin N → ℂ[X]} {k : Fin N → ℕ}
    (hk : ∀ i, (P i).natDegree ≤ k i) (x δ : Fin N → ℂ)
    (m_vec n_vec : Fin N → ℕ) {c : ℝ} (hc : 1 / 3 ≤ c)
    (hord : (∑ i : Fin N, (m_vec i : ℝ)) + c * (N : ℝ) * (∑ i : Fin N, (n_vec i : ℝ)) <
      ((1 + 2 * c - c ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2) - ∑ i : Fin N, (k i : ℝ)) :
    (Matrix.of fun i j : Fin N ↦ (P i).eval (x j) * x j ^ m_vec i * δ j ^ n_vec i).det = 0 := by
  classical
  by_contra hdet
  set M : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun i j ↦ (P i).eval (x j) * x j ^ m_vec i * δ j ^ n_vec i
  have hli_rows : LinearIndependent ℂ (fun i : Fin N ↦ M i) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hmul : Matrix.vecMul v M = 0 := by
      funext j
      have hj := congr_fun hv j
      simpa [Matrix.vecMul, dotProduct] using hj
    have hv0 : v = 0 := by
      by_contra hne
      exact hdet (Matrix.exists_vecMul_eq_zero_iff.mp ⟨v, hne, hmul⟩)
    intro i
    exact congr_fun hv0 i
  have hgroup : ∀ t ∈ Finset.univ.image n_vec,
      let G : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ n_vec i = t
      G.card * (G.card - 1) ≤ 2 * ∑ i ∈ G, (k i + m_vec i) := by
    intro t _
    set G : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ n_vec i = t
    let eG : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
    let pG : Fin G.card → ℂ[X] := fun u ↦ P (eG u).val * Polynomial.X ^ m_vec (eG u).val
    have hpG_li : LinearIndependent ℂ pG := by
      rw [Fintype.linearIndependent_iff]
      intro coeff hcoeff
      set v : Fin N → ℂ := fun i ↦ if h : i ∈ G then coeff (eG.symm ⟨i, h⟩) else 0
      have hv_sum : ∑ i : Fin N, v i • M i = 0 := by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, M, Matrix.of_apply]
        have hstep : ∑ i : Fin N, v i * ((P i).eval (x j) * x j ^ m_vec i * δ j ^ n_vec i) =
            δ j ^ t * ∑ u : Fin G.card, coeff u * (pG u).eval (x j) := by
          have hfilt : ∑ i : Fin N, v i * ((P i).eval (x j) * x j ^ m_vec i * δ j ^ n_vec i) =
              ∑ i ∈ G, v i * ((P i).eval (x j) * x j ^ m_vec i * δ j ^ t) := by
            rw [← Finset.sum_subset (Finset.subset_univ G)]
            · refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [(Finset.mem_filter.mp hi).2]
            · intro i _ hi
              simp [v, hi]
          rw [hfilt, Finset.mul_sum]
          rw [← Finset.sum_coe_sort G (fun i ↦ v i * ((P i).eval (x j) * x j ^ m_vec i *
            δ j ^ t))]
          rw [← Equiv.sum_comp eG]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hmem : (eG u).val ∈ G := (eG u).property
          have hvu : v (eG u).val = coeff u := by
            simp only [v, dite_eq_left hmem]
            have : (⟨(eG u).val, hmem⟩ : ↥G) = eG u := Subtype.eta _ _
            rw [this, Equiv.symm_apply_apply]
          rw [hvu]
          simp only [pG, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
          ring
        rw [hstep]
        have heval0 : ∑ u : Fin G.card, coeff u * (pG u).eval (x j) = 0 := by
          have h := congr_arg (Polynomial.evalRingHom (x j)) hcoeff
          rw [map_sum, map_zero] at h
          simpa only [Polynomial.smul_eq_C_mul, map_mul, Polynomial.coe_evalRingHom,
            Polynomial.eval_C] using h
        rw [heval0, mul_zero]
      have hv0 := Fintype.linearIndependent_iff.mp hli_rows v hv_sum
      intro u
      have hmem : (eG u).val ∈ G := (eG u).property
      have := hv0 (eG u).val
      simp only [v, dite_eq_left hmem] at this
      have hsub : (⟨(eG u).val, hmem⟩ : ↥G) = eG u := Subtype.eta _ _
      rwa [hsub, Equiv.symm_apply_apply] at this
    have hdeg_sum := sum_natDegree_ge_choose_two_of_linearIndependent hpG_li
    refine le_trans hdeg_sum (Nat.mul_le_mul_left 2 ?_)
    have hsum_le : ∑ u : Fin G.card, (pG u).natDegree ≤
        ∑ u : Fin G.card, (k (eG u).val + m_vec (eG u).val) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      calc (P (eG u).val * Polynomial.X ^ m_vec (eG u).val).natDegree
          ≤ (P (eG u).val).natDegree + (Polynomial.X ^ m_vec (eG u).val : ℂ[X]).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ k (eG u).val + m_vec (eG u).val :=
            add_le_add (hk (eG u).val) (Polynomial.natDegree_X_pow_le _)
    refine hsum_le.trans_eq ?_
    rw [Equiv.sum_comp eG (fun i : ↥G ↦ k i.val + m_vec i.val)]
    exact Finset.sum_coe_sort G (fun i ↦ k i + m_vec i)
  have hsum_groups : ∑ t ∈ Finset.univ.image n_vec,
      ((Finset.univ.filter fun i : Fin N ↦ n_vec i = t).card : ℝ) *
        (((Finset.univ.filter fun i : Fin N ↦ n_vec i = t).card : ℝ) - 1) / 2 ≤
      (∑ i : Fin N, (k i : ℝ)) + ∑ i : Fin N, (m_vec i : ℝ) := by
    have hreal : ∀ t ∈ Finset.univ.image n_vec,
        let cnt : ℝ := ((Finset.univ.filter fun i : Fin N ↦ n_vec i = t).card : ℝ)
        cnt * (cnt - 1) / 2 ≤
          ∑ i ∈ Finset.univ.filter fun i : Fin N ↦ n_vec i = t, ((k i : ℝ) + (m_vec i : ℝ)) := by
      intro t ht
      set G := Finset.univ.filter fun i : Fin N ↦ n_vec i = t
      have hnat : G.card * (G.card - 1) ≤ 2 * ∑ i ∈ G, (k i + m_vec i) := hgroup t ht
      have hcast : (G.card : ℝ) * ((G.card : ℝ) - 1) ≤
          2 * ∑ i ∈ G, ((k i : ℝ) + (m_vec i : ℝ)) := by
        cases hG : G.card with
        | zero =>
          simp only [Nat.cast_zero, zero_mul]
          exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity)
        | succ d =>
          rw [hG] at hnat
          have hnat' : (d + 1) * d ≤ 2 * ∑ i ∈ G, (k i + m_vec i) := by
            simpa only [Nat.add_sub_cancel] using hnat
          have hcast' : ((d + 1 : ℕ) : ℝ) * (d : ℝ) ≤
              2 * ∑ i ∈ G, ((k i : ℝ) + (m_vec i : ℝ)) := by exact_mod_cast hnat'
          simpa [Nat.cast_add, Nat.cast_one] using hcast'
      linarith
    have hle := Finset.sum_le_sum hreal
    have hfib : ∑ t ∈ Finset.univ.image n_vec,
        ∑ i ∈ Finset.univ.filter fun i : Fin N ↦ n_vec i = t, ((k i : ℝ) + (m_vec i : ℝ)) =
        ∑ i : Fin N, ((k i : ℝ) + (m_vec i : ℝ)) :=
      Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) _
    rw [hfib, Finset.sum_add_distrib] at hle
    exact hle
  have hsos := sum_choose_two_add_mul_ge n_vec hc
  linarith

/-- **Two-variable Schwarz bound for interpolation determinants**: if $P_i \in \mathbb{C}[X]$ have
$\deg P_i \le k_i$, $\rho > 1$, $c \ge 1/3$, and
$\lVert \det_{i, j}(P_i(x_j) \exp(a_i x_j z + b_i \delta_j w)) \rVert \le M_{\sup}$ for all
$\lVert z \rVert \le \rho$ and $\lVert w \rVert \le 2 \rho^{c N}$, then
$$\Bigl\lVert \det_{i, j}\bigl(P_i(x_j) \exp(a_i x_j + b_i \delta_j)\bigr) \Bigr\rVert \le
  2 M_{\sup} \rho^{-K_{\mathrm{eff}}},$$
where $K_{\mathrm{eff}} = \frac{1 + 2 c - c^2}{4} N^2 - \frac{N}{2} - \sum_{i=1}^N k_i$. -/
theorem interp_det_schwarz_bound {N : ℕ} {P : Fin N → ℂ[X]} {k : Fin N → ℕ}
    (hk : ∀ i, (P i).natDegree ≤ k i)
    (x a b δ : Fin N → ℂ) {ρ c M_sup : ℝ}
    (hρ : 1 < ρ) (hc : 1 / 3 ≤ c) (hM_sup : 0 ≤ M_sup)
    (hbound : ∀ z w : ℂ, ‖z‖ ≤ ρ → ‖w‖ ≤ 2 * ρ ^ (c * (N : ℝ)) →
      ‖(Matrix.of fun i j : Fin N ↦
        (P i).eval (x j) * Complex.exp (a i * x j * z + b i * δ j * w)).det‖ ≤ M_sup) :
    ‖(Matrix.of fun i j : Fin N ↦
      (P i).eval (x j) * Complex.exp (a i * x j + b i * δ j)).det‖ ≤
    2 * M_sup * ρ ^ (-(((1 + 2 * c - c ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2) -
      ∑ i : Fin N, (k i : ℝ))) := by
  classical
  have hρ_pos : 0 < ρ := lt_trans zero_lt_one hρ
  set Rw : ℝ := 2 * ρ ^ (c * (N : ℝ))
  have hRw_pos : 0 < Rw := mul_pos two_pos (Real.rpow_pos_of_pos hρ_pos _)
  set Keff : ℝ := ((1 + 2 * c - c ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2) -
    ∑ i : Fin N, (k i : ℝ)
  set Pσ : Equiv.Perm (Fin N) → ℂ := fun σ ↦
    (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin N, (P i).eval (x (σ i))
  set Aσ : Equiv.Perm (Fin N) → ℂ := fun σ ↦ ∑ i : Fin N, a i * x (σ i)
  set Bσ : Equiv.Perm (Fin N) → ℂ := fun σ ↦ ∑ i : Fin N, b i * δ (σ i)
  let g : ℂ → ℂ → ℂ := fun z w ↦
    (Matrix.of fun i j : Fin N ↦
      (P i).eval (x j) * Complex.exp (a i * x j * z + b i * δ j * w)).det
  have hg_exp : ∀ z w : ℂ,
      g z w = ∑ σ : Equiv.Perm (Fin N),
        Pσ σ * Complex.exp (Aσ σ * z) * Complex.exp (Bσ σ * w) := by
    intro z w
    simp only [g]
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, Pσ, Aσ, Bσ, Units.smul_def, zsmul_eq_mul,
      Finset.prod_mul_distrib, ← Complex.exp_sum, Complex.exp_add, ← Finset.sum_mul]
    ring
  let h : ℕ → ℂ → ℂ := fun n z ↦
    ((n.factorial : ℂ))⁻¹ * ∑ σ : Equiv.Perm (Fin N),
      Pσ σ * Bσ σ ^ n * Complex.exp (Aσ σ * z)
  have hg_diff_w : ∀ z : ℂ, Differentiable ℂ (fun w : ℂ ↦ g z w) := by
    intro z
    have heq : (fun w : ℂ ↦ g z w) = fun w ↦ ∑ σ : Equiv.Perm (Fin N),
        (Pσ σ * Complex.exp (Aσ σ * z)) * Complex.exp (Bσ σ * w) := by
      funext w; exact hg_exp z w
    rw [heq]
    exact Differentiable.fun_sum fun σ _ ↦
      (Complex.differentiable_exp.comp (differentiable_id.const_mul (Bσ σ))).const_mul _
  have hderiv_w : ∀ (n : ℕ) (z : ℂ),
      iteratedDeriv n (fun w : ℂ ↦ g z w) 0 = (n.factorial : ℂ) * h n z := by
    intro n z
    have heq : (fun w : ℂ ↦ g z w) = fun w ↦ ∑ σ : Equiv.Perm (Fin N),
        (Pσ σ * Complex.exp (Aσ σ * z)) * Complex.exp (Bσ σ * w) := by
      funext w; exact hg_exp z w
    rw [heq]
    rw [iteratedDeriv_finset_sum_entire Finset.univ
      (fun σ w ↦ Pσ σ * Complex.exp (Aσ σ * z) * Complex.exp (Bσ σ * w))
      (fun σ _ ↦ (Complex.differentiable_exp.comp
        (differentiable_id.const_mul (Bσ σ))).const_mul _)]
    have hterm : ∀ σ : Equiv.Perm (Fin N),
        iteratedDeriv n (fun w : ℂ ↦ Pσ σ * Complex.exp (Aσ σ * z) *
          Complex.exp (Bσ σ * w)) 0 = Pσ σ * Bσ σ ^ n * Complex.exp (Aσ σ * z) := fun σ ↦ by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul, mul_zero, Complex.exp_zero,
        mul_one]
      ring
    simp_rw [hterm]
    simp only [h]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
  have hh_diff : ∀ n : ℕ, Differentiable ℂ (h n) := by
    intro n
    exact (Differentiable.fun_sum fun σ _ ↦
      (Complex.differentiable_exp.comp
        (differentiable_id.const_mul (Aσ σ))).const_mul _).const_mul _
  have hh_bound_disk : ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ ρ → ‖h n z‖ ≤ M_sup / Rw ^ n := by
    intro n z hz
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hRw_pos
      (hg_diff_w z).differentiableOn.diffContOnCl (fun w hw ↦ by
        rw [mem_sphere_zero_iff_norm] at hw
        exact hbound z w hz hw.le)
    rw [hderiv_w n z, norm_mul, Complex.norm_natCast] at hcauchy
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hmul : (n.factorial : ℝ) * ‖h n z‖ ≤ (n.factorial : ℝ) * (M_sup / Rw ^ n) := by
      simpa [mul_div_assoc] using hcauchy
    exact le_of_mul_le_mul_left hmul hfac_pos
  have hh_vanish : ∀ (n m : ℕ), (m : ℝ) + c * (N : ℝ) * (n : ℝ) < Keff →
      iteratedDeriv m (h n) 0 = 0 := by
    intro n m hord
    have hderiv_z : iteratedDeriv m (h n) 0 =
        ((n.factorial : ℂ))⁻¹ * ∑ σ : Equiv.Perm (Fin N),
          Pσ σ * Aσ σ ^ m * Bσ σ ^ n := by
      simp only [h]
      rw [iteratedDeriv_const_mul_field,
        iteratedDeriv_finset_sum_entire Finset.univ
          (fun σ z ↦ Pσ σ * Bσ σ ^ n * Complex.exp (Aσ σ * z))
          (fun σ _ ↦ (Complex.differentiable_exp.comp
            (differentiable_id.const_mul (Aσ σ))).const_mul _)]
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul, mul_zero, Complex.exp_zero,
        mul_one]
      ring
    rw [hderiv_z]
    suffices hsum0 : ∑ σ : Equiv.Perm (Fin N), Pσ σ * Aσ σ ^ m * Bσ σ ^ n = 0 by
      rw [hsum0, mul_zero]
    have hexpand : ∑ σ : Equiv.Perm (Fin N), Pσ σ * Aσ σ ^ m * Bσ σ ^ n =
        ∑ α : Fin m → Fin N, ∑ β : Fin n → Fin N,
          (∏ i : Fin N, a i ^ (Finset.univ.filter fun u : Fin m ↦ α u = i).card *
            b i ^ (Finset.univ.filter fun v : Fin n ↦ β v = i).card) *
          (Matrix.of fun i j : Fin N ↦
            (P i).eval (x j) *
              x j ^ (Finset.univ.filter fun u : Fin m ↦ α u = i).card *
              δ j ^ (Finset.univ.filter fun v : Fin n ↦ β v = i).card).det := by
      have hterm : ∀ σ : Equiv.Perm (Fin N),
          Pσ σ * Aσ σ ^ m * Bσ σ ^ n =
          ∑ α : Fin m → Fin N, ∑ β : Fin n → Fin N,
            (∏ i : Fin N, a i ^ (Finset.univ.filter fun u : Fin m ↦ α u = i).card *
              b i ^ (Finset.univ.filter fun v : Fin n ↦ β v = i).card) *
            ((Equiv.Perm.sign σ : ℂ) * ∏ i : Fin N,
              ((P i).eval (x (σ i)) *
                x (σ i) ^ (Finset.univ.filter fun u : Fin m ↦ α u = i).card *
                δ (σ i) ^ (Finset.univ.filter fun v : Fin n ↦ β v = i).card)) := by
        intro σ
        rw [show Aσ σ ^ m = ∑ α : Fin m → Fin N,
              ∏ i : Fin N, (a i * x (σ i)) ^ (Finset.univ.filter fun u : Fin m ↦ α u = i).card
            from finset_sum_pow_eq_sum_pi (fun i ↦ a i * x (σ i)) m,
          show Bσ σ ^ n = ∑ β : Fin n → Fin N,
              ∏ i : Fin N, (b i * δ (σ i)) ^ (Finset.univ.filter fun v : Fin n ↦ β v = i).card
            from finset_sum_pow_eq_sum_pi (fun i ↦ b i * δ (σ i)) n]
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        simp only [Pσ, mul_pow, Finset.prod_mul_distrib]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [← Matrix.det_transpose, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [Units.smul_def, zsmul_eq_mul]
    rw [hexpand]
    refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
    set mv : Fin N → ℕ := fun i ↦ (Finset.univ.filter fun u : Fin m ↦ α u = i).card
    set nv : Fin N → ℕ := fun i ↦ (Finset.univ.filter fun v : Fin n ↦ β v = i).card
    have hmv : ∑ i : Fin N, (mv i : ℝ) = (m : ℝ) := by
      have hnat : ∑ i : Fin N, mv i = m := by
        have h := Finset.card_eq_sum_card_fiberwise (f := α) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)
        simpa [mv] using h.symm
      exact_mod_cast hnat
    have hnv : ∑ i : Fin N, (nv i : ℝ) = (n : ℝ) := by
      have hnat : ∑ i : Fin N, nv i = n := by
        have h := Finset.card_eq_sum_card_fiberwise (f := β) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)
        simpa [nv] using h.symm
      exact_mod_cast hnat
    have hdet0 := det_vanish_of_small_order hk x δ mv nv hc (by rwa [hmv, hnv])
    rw [hdet0, mul_zero]
  have hh_at_one : ∀ n : ℕ, ‖h n 1‖ ≤ M_sup * ρ ^ (-Keff) * (2 : ℝ)⁻¹ ^ n := by
    intro n
    set mn : ℕ := Nat.ceil (Keff - c * (N : ℝ) * (n : ℝ))
    have hmn_ge : Keff - c * (N : ℝ) * (n : ℝ) ≤ (mn : ℝ) := Nat.le_ceil _
    have hord_at_zero : (mn : ℕ∞) ≤ analyticOrderAt (h n) 0 := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
        ((hh_diff n).analyticAt 0)]
      intro m hm
      apply hh_vanish n m
      have hlt : (m : ℝ) < Keff - c * (N : ℝ) * (n : ℝ) := by
        by_contra hge
        push Not at hge
        have hceil : mn ≤ m := Nat.ceil_le.mpr hge
        omega
      linarith
    have hschwarz := TauCeti.norm_le_mul_prod_div_pow
      (f := h n) (c := 0) (T := ρ) (M := M_sup / Rw ^ n)
      (s := {0}) (k := fun _ ↦ mn)
      (fun z _ ↦ (hh_diff n).analyticAt z)
      (fun w hw ↦ by simp only [Finset.mem_singleton] at hw; subst hw; exact hord_at_zero)
      (by intro w hw; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw; subst hw
          simpa [mem_ball_zero_iff] using hρ_pos)
      (fun w hw ↦ hh_bound_disk n w (by rw [mem_sphere_zero_iff_norm] at hw; exact hw.le))
      (z := 1) (by simp [hρ.le])
    simp only [Finset.prod_singleton, sub_zero, norm_one, norm_zero, one_div] at hschwarz
    have hRw_pow : (Rw ^ n)⁻¹ = (2 : ℝ)⁻¹ ^ n * ρ ^ (-(c * (N : ℝ) * (n : ℝ))) := by
      simp only [Rw, mul_pow, mul_inv, inv_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le, ← Real.rpow_neg hρ_pos.le]
    have hρ_pow : (ρ⁻¹) ^ mn = ρ ^ (-(mn : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hρ_pos.le]
    have hcomb : ρ ^ (-(c * (N : ℝ) * (n : ℝ))) * ρ ^ (-(mn : ℝ)) ≤ ρ ^ (-Keff) := by
      rw [← Real.rpow_add hρ_pos]
      exact Real.rpow_le_rpow_of_exponent_le hρ.le (by linarith)
    calc ‖h n 1‖
        ≤ M_sup / Rw ^ n * (ρ⁻¹) ^ mn := hschwarz
      _ = M_sup * ((2 : ℝ)⁻¹ ^ n * ρ ^ (-(c * (N : ℝ) * (n : ℝ)))) * ρ ^ (-(mn : ℝ)) := by
          rw [div_eq_mul_inv, hRw_pow, hρ_pow]
      _ = M_sup * (ρ ^ (-(c * (N : ℝ) * (n : ℝ))) * ρ ^ (-(mn : ℝ))) * (2 : ℝ)⁻¹ ^ n := by ring
      _ ≤ M_sup * ρ ^ (-Keff) * (2 : ℝ)⁻¹ ^ n := by
          have h1 : 0 ≤ (2 : ℝ)⁻¹ ^ n := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb hM_sup) h1
  have htaylor : HasSum (fun n : ℕ ↦ h n 1) (g 1 1) := by
    have hT := Complex.hasSum_taylorSeries_of_entire (hg_diff_w 1) 0 1
    convert hT using 1
    funext n
    rw [sub_zero, one_pow, one_smul, hderiv_w n 1, smul_eq_mul]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  have hgeom : HasSum (fun n : ℕ ↦ M_sup * ρ ^ (-Keff) * (2 : ℝ)⁻¹ ^ n)
      (2 * M_sup * ρ ^ (-Keff)) := by
    have h1 : HasSum (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) (1 - (2 : ℝ)⁻¹)⁻¹ :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    have h2 : HasSum (fun n : ℕ ↦ M_sup * ρ ^ (-Keff) * ((2 : ℝ)⁻¹) ^ n)
        (M_sup * ρ ^ (-Keff) * (1 - (2 : ℝ)⁻¹)⁻¹) := h1.mul_left _
    convert h2 using 1
    ring
  have hnorm_le : ‖g 1 1‖ ≤ 2 * M_sup * ρ ^ (-Keff) := by
    have hsum_norm : Summable (fun n : ℕ ↦ ‖h n 1‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hh_at_one hgeom.summable
    have htsum_eq : ∑' n : ℕ, h n 1 = g 1 1 := htaylor.tsum_eq
    calc ‖g 1 1‖
        = ‖∑' n : ℕ, h n 1‖ := by rw [htsum_eq]
      _ ≤ ∑' n : ℕ, ‖h n 1‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, (M_sup * ρ ^ (-Keff) * (2 : ℝ)⁻¹ ^ n) :=
          hsum_norm.tsum_le_tsum hh_at_one hgeom.summable
      _ = 2 * M_sup * ρ ^ (-Keff) := hgeom.tsum_eq
  simpa [g] using hnorm_le

end LaurentAnalytic
