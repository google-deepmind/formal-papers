/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Geometry.Symplectic.LinearReduction
public import TauCeti.Geometry.Symplectic.SymplecticTransport

import Mathlib.Tactic.Ring

/-!
# Alternating Circulant Matrices, Bilinear Symplectic Descent, and Cyclic Midpoint Inversion

Algebra, spectral theory, symplectic descent, and cyclic midpoint inversion for the `n × n`
alternating circulant matrix `Matrix.alternatingCirculant R n` with first row `0, 1, -1, 1, ...`.

## Main declarations

1. **Alternating circulant matrices**: `Matrix.alternatingCirculantRow`,
   `Matrix.alternatingCirculant` via `Matrix.circulant`, upper-triangular sign formula, and odd-`n`
   skew-symmetry.
2. **Telescoping kernel & Davis eigenvalues**: characteristic-free telescoping identity
   `Matrix.alternatingCirculant_mulVec_add_finRotate`, kernel characterization, Davis polynomial
   `Matrix.alternatingCirculantEigenPoly`, Fourier-mode eigenvectors, and zero-set theorem.
3. **Bilinear forms & symplectic descent**: `LinearMap.BilinForm.alternatingCirculantBilin`,
   upper-triangular formula, alternating property, kernel `constVecSubmodule R E n`, and descent to
   `TauCeti.SymplecticForm ((Fin n → E) ⧸ constVecSubmodule ℝ E n)`.
4. **Cyclic midpoint operator**: `LinearMap.cyclicMidpointMap`, `LinearMap.alternatingCyclicSum`,
   odd-`n` equivalence `LinearMap.cyclicMidpointEquiv`, even-`n` range/kernel characterization, and
   `n = 3, 4` witnesses.

## References

* Maxim Arnold, Lael Costa, Serge Tabachnikov, *A family of maps and a vector field on plane
  polygons*, arXiv:2402.15848 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators RealInnerProductSpace

/-! ### Alternating circulant matrices -/

namespace Matrix

section AlternatingCirculantBasic

variable (R : Type*) [Ring R]

/-- First-row generator `0, 1, -1, 1, -1, ...` of `Matrix.alternatingCirculant R n`. -/
def alternatingCirculantRow (n : ℕ) : Fin n → R :=
  fun k ↦ if k.val = 0 then 0 else (-1 : R) ^ (k.val + 1)

theorem alternatingCirculantRow_def (n : ℕ) (k : Fin n) :
    alternatingCirculantRow R n k = if k.val = 0 then 0 else (-1 : R) ^ (k.val + 1) := rfl

@[simp, grind =]
theorem alternatingCirculantRow_zero (n : ℕ) [NeZero n] :
    alternatingCirculantRow R n 0 = 0 := by simp [alternatingCirculantRow]

@[simp, grind =]
theorem alternatingCirculantRow_of_ne_zero {n : ℕ} {k : Fin n} (hk : k.val ≠ 0) :
    alternatingCirculantRow R n k = (-1 : R) ^ (k.val + 1) := by simp [alternatingCirculantRow, hk]

/-- The `n × n` alternating circulant matrix over `R` with first row `0, 1, -1, 1, -1, ...`,
defined via `Matrix.circulant` as `(Matrix.circulant (alternatingCirculantRow R n))ᵀ`. -/
def alternatingCirculant (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  (Matrix.circulant (alternatingCirculantRow R n))ᵀ

theorem alternatingCirculant_def (n : ℕ) :
    alternatingCirculant R n = (Matrix.circulant (alternatingCirculantRow R n))ᵀ := rfl

@[simp, grind =]
theorem alternatingCirculant_apply (n : ℕ) (i j : Fin n) :
    alternatingCirculant R n i j = alternatingCirculantRow R n (j - i) := rfl

@[grind =]
theorem alternatingCirculant_row_zero (n : ℕ) [NeZero n] (j : Fin n) :
    alternatingCirculant R n 0 j = alternatingCirculantRow R n j := by simp [alternatingCirculant]

@[grind =]
theorem alternatingCirculant_diag (n : ℕ) (i : Fin n) :
    alternatingCirculant R n i i = 0 := by have : NeZero n := i.neZero; simp [alternatingCirculant]

private lemma neg_one_pow_parity {a b : ℕ} (h : a % 2 = b % 2) : (-1 : R) ^ a = (-1 : R) ^ b := by
  have hred (k : ℕ) : (-1 : R) ^ k = (-1 : R) ^ (k % 2) := by
    conv_lhs => rw [← Nat.div_add_mod k 2]
    rw [pow_add, pow_mul, show (-1 : R) ^ 2 = 1 by simp, one_pow, one_mul]
  rw [hred a, hred b, h]

private lemma val_sub_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) : (j - i).val = j.val - i.val := by
  have hj : j.val < n := j.isLt; have hlt : i.val < j.val := hij
  change (n - i.val + j.val) % n = j.val - i.val
  rw [show n - i.val + j.val = n + (j.val - i.val) by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega)]

/-- For `i < j`, `(alternatingCirculant R n) i j = (-1) ^ (i.val + j.val - 1)`. -/
theorem alternatingCirculant_apply_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    alternatingCirculant R n i j = (-1 : R) ^ (i.val + j.val - 1) := by
  have hval := val_sub_of_lt hij; have hlt : i.val < j.val := hij
  rw [alternatingCirculant_apply, alternatingCirculantRow_of_ne_zero R (by omega), hval]
  exact neg_one_pow_parity R (by omega)

/-- For odd `n`, `Matrix.alternatingCirculantRow R n` is an odd function on `Fin n`. -/
theorem alternatingCirculantRow_neg_of_odd {n : ℕ} (hn : Odd n) (k : Fin n) :
    alternatingCirculantRow R n (-k) = -alternatingCirculantRow R n k := by
  have : NeZero n := k.neZero
  by_cases hk : k.val = 0
  · have hk0 : k = 0 := Fin.ext hk; subst hk0; simp
  · have hklt : k.val < n := k.isLt
    have hneg_val : (-k).val = n - k.val := by rw [Fin.val_neg']; exact Nat.mod_eq_of_lt (by omega)
    rw [alternatingCirculantRow_of_ne_zero R (by omega), alternatingCirculantRow_of_ne_zero R hk,
      hneg_val]
    obtain ⟨m, rfl⟩ := hn
    rw [neg_one_pow_parity R (b := k.val + 2) (by omega), pow_succ, mul_neg_one]

/-- For odd `n`, `Matrix.alternatingCirculant R n` is skew-symmetric. -/
theorem transpose_alternatingCirculant {n : ℕ} (hn : Odd n) :
    (alternatingCirculant R n)ᵀ = -alternatingCirculant R n := by
  ext i j; have : NeZero n := i.neZero
  simp only [transpose_apply, Matrix.neg_apply, alternatingCirculant_apply]
  rw [show i - j = -(j - i) by abel, alternatingCirculantRow_neg_of_odd R hn]

end AlternatingCirculantBasic

/-! ### Telescoping kernel identity and Davis complex eigenvalue formula -/

section TelescopingKernel

variable {R : Type*} [CommRing R]

private lemma odd_pos {n : ℕ} (hn : Odd n) : 0 < n := by obtain ⟨m, rfl⟩ := hn; omega

private lemma alternatingCirculantRow_add_pred_of_odd {n : ℕ} [NeZero n] (hn : Odd n) (d : Fin n) :
    alternatingCirculantRow R n d + alternatingCirculantRow R n (d - 1) =
      (if d = 1 then (1 : R) else 0) - (if d = 0 then (1 : R) else 0) := by
  obtain ⟨m, rfl⟩ := hn
  by_cases hm : m = 0
  · subst hm
    have hd0 : d = 0 := Fin.ext (by have := d.isLt; omega)
    have h10 : (1 : Fin (2 * 0 + 1)) = 0 := Fin.ext (by simp)
    subst hd0; simp [h10]
  · have h1v : (1 : Fin (2 * m + 1)).val = 1 := by
      change 1 % (2 * m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
    by_cases hd0 : d = 0
    · subst hd0
      have h01 : (0 : Fin (2 * m + 1)) ≠ 1 := fun h ↦ by
        have hv := congrArg Fin.val h; rw [Fin.val_zero, h1v] at hv; omega
      have hneg1 : ((0 : Fin (2 * m + 1)) - 1).val = 2 * m := by
        rw [zero_sub, Fin.val_neg', h1v]; exact Nat.mod_eq_of_lt (by omega)
      rw [alternatingCirculantRow_zero, zero_add, alternatingCirculantRow_of_ne_zero R (by omega),
        hneg1, ite_eq_right h01, ite_eq_left rfl, zero_sub,
        neg_one_pow_parity R (b := 1) (by omega), pow_one]
    · have hd_ne : d.val ≠ 0 := fun h ↦ hd0 (Fin.ext h); have hdlt : d.val < 2 * m + 1 := d.isLt
      by_cases hd1 : d = 1
      · subst hd1
        rw [sub_self, alternatingCirculantRow_zero, add_zero,
          alternatingCirculantRow_of_ne_zero R hd_ne, h1v, ite_eq_left rfl, ite_eq_right hd0,
          sub_zero]
        norm_num
      · have hd_ne1 : d.val ≠ 1 := fun h ↦ hd1 (Fin.ext (by rw [h, h1v]))
        have hpred : (d - 1).val = d.val - 1 := Fin.val_sub_one_of_ne_zero hd0
        rw [alternatingCirculantRow_of_ne_zero R hd_ne,
          alternatingCirculantRow_of_ne_zero R (by omega), hpred, ite_eq_right hd1,
          ite_eq_right hd0, sub_self, neg_one_pow_parity R (b := d.val - 1 + 2) (by omega),
          pow_succ, mul_neg_one, neg_add_cancel]

/-- Characteristic-free telescoping identity for odd `n`: adding consecutive entries `i` and
`finRotate n i` of `alternatingCirculant R n *ᵥ v` telescopes to `v (finRotate n i) - v i`. -/
theorem alternatingCirculant_mulVec_add_finRotate {n : ℕ} (hn : Odd n) (v : Fin n → R)
    (i : Fin n) :
    (alternatingCirculant R n *ᵥ v) i + (alternatingCirculant R n *ᵥ v) (finRotate n i) =
      v (finRotate n i) - v i := by
  have : NeZero n := i.neZero
  simp only [mulVec, dotProduct, alternatingCirculant_apply, ← Finset.sum_add_distrib, ← add_mul]
  have hterm : ∀ j : Fin n,
      (alternatingCirculantRow R n (j - i) + alternatingCirculantRow R n (j - finRotate n i)) *
          v j =
        (if j = finRotate n i then v j else 0) - (if j = i then v j else 0) := fun j ↦ by
    have hrot : j - finRotate n i = (j - i) - 1 := by rw [finRotate_apply]; abel
    rw [hrot, alternatingCirculantRow_add_pred_of_odd hn (j - i), sub_mul]
    have h1 : j - i = 1 ↔ j = finRotate n i := by
      rw [finRotate_apply, sub_eq_iff_eq_add, add_comm]
    simp only [h1, sub_eq_zero, ite_mul, one_mul, zero_mul]
  simp_rw [hterm]; rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp

private lemma sum_alternatingCirculantRow_of_odd {n : ℕ} (hn : Odd n) :
    ∑ k : Fin n, alternatingCirculantRow R n k = 0 := by
  obtain ⟨m, rfl⟩ := hn
  have hrew : (∑ k : Fin (2 * m + 1), alternatingCirculantRow R (2 * m + 1) k) =
      ∑ k ∈ Finset.range (2 * m + 1), if k = 0 then (0 : R) else (-1 : R) ^ (k + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if k = 0 then (0 : R) else (-1 : R) ^ (k + 1))]; rfl
  rw [hrew]; clear hrew
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, zero_add, ite_eq_right (by omega), ite_eq_right (by omega),
      neg_one_pow_parity R (b := 0) (by omega), pow_zero,
      neg_one_pow_parity R (b := 1) (by omega), pow_one, add_neg_cancel]

/-- For odd `n` over any commutative ring `R`, `alternatingCirculant R n *ᵥ v = 0` iff `v` is
constant. -/
theorem alternatingCirculant_mulVec_eq_zero_iff {n : ℕ} [NeZero n] (hn : Odd n) (v : Fin n → R) :
    alternatingCirculant R n *ᵥ v = 0 ↔ ∀ i : Fin n, v i = v 0 := by
  constructor
  · intro hv
    have hstep : ∀ i : Fin n, v (finRotate n i) = v i := fun i ↦ by
      have h := alternatingCirculant_mulVec_add_finRotate hn v i
      rw [hv, Pi.zero_apply, Pi.zero_apply, add_zero] at h; exact sub_eq_zero.mp h.symm
    have hiter : ∀ k : ℕ, v ((finRotate n)^[k] 0) = v 0 := fun k ↦ by
      induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', hstep, ih]
    intro i
    have hi : (finRotate n)^[i.val] (0 : Fin n) = i := by
      rw [← finCycle_eq_finRotate_iterate, finCycle_apply, zero_add]
    rw [← hi]; exact hiter i.val
  · intro hv; ext i
    simp only [mulVec, dotProduct, alternatingCirculant_apply, Pi.zero_apply]
    simp_rw [show ∀ j : Fin n, alternatingCirculantRow R n (j - i) * v j =
      alternatingCirculantRow R n (j - i) * v 0 from fun j ↦ by rw [hv j], ← Finset.sum_mul]
    have hshift : ∑ j : Fin n, alternatingCirculantRow R n (j - i) =
        ∑ k : Fin n, alternatingCirculantRow R n k :=
      Fintype.sum_equiv (Equiv.subRight i) _ _ (fun _ ↦ rfl)
    rw [hshift, sum_alternatingCirculantRow_of_odd hn, zero_mul]

/-- For odd `n` over any commutative ring `R`, the kernel of `(alternatingCirculant R n).mulVecLin`
is the span of the all-ones vector `fun _ ↦ 1`. -/
theorem ker_alternatingCirculant_mulVecLin {n : ℕ} (hn : Odd n) :
    LinearMap.ker (alternatingCirculant R n).mulVecLin =
      Submodule.span R ({fun _ : Fin n ↦ (1 : R)} : Set (Fin n → R)) := by
  have : NeZero n := ⟨(odd_pos hn).ne'⟩
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, alternatingCirculant_mulVec_eq_zero_iff hn,
    Submodule.mem_span_singleton]
  exact ⟨fun hv ↦ ⟨v 0, funext fun i ↦ by simp [hv i]⟩, fun ⟨c, hc⟩ i ↦ by rw [← hc]; simp⟩

/-- The Davis eigenvalue polynomial associated to `Matrix.alternatingCirculant ℂ n`. -/
def alternatingCirculantEigenPoly (n : ℕ) (x : ℂ) : ℂ :=
  ∑ k : Fin n, if k.val = 0 then (0 : ℂ) else (-1 : ℂ) ^ (k.val + 1) * x ^ k.val

theorem alternatingCirculantEigenPoly_def (n : ℕ) (x : ℂ) :
    alternatingCirculantEigenPoly n x =
      ∑ k : Fin n, if k.val = 0 then (0 : ℂ) else (-1 : ℂ) ^ (k.val + 1) * x ^ k.val := rfl

@[simp, grind =]
theorem alternatingCirculantEigenPoly_zero (n : ℕ) : alternatingCirculantEigenPoly n 0 = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by by_cases hk : k.val = 0 <;> simp [hk, zero_pow]

/-- Closed-form polynomial identity for odd `n`:
`(1 + x) * alternatingCirculantEigenPoly n x = x * (1 - x ^ (n - 1))`. -/
theorem one_add_mul_alternatingCirculantEigenPoly {n : ℕ} (hn : Odd n) (x : ℂ) :
    (1 + x) * alternatingCirculantEigenPoly n x = x * (1 - x ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ := hn
  rw [show 2 * m + 1 - 1 = 2 * m by omega, alternatingCirculantEigenPoly,
    Fin.sum_univ_eq_sum_range (fun k ↦ if k = 0 then (0 : ℂ) else (-1 : ℂ) ^ (k + 1) * x ^ k)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, mul_add, mul_add, ih, ite_eq_right (by omega),
      ite_eq_right (by omega), neg_one_pow_parity ℂ (b := 0) (by omega), pow_zero,
      neg_one_pow_parity ℂ (b := 1) (by omega), pow_one]
    ring

private lemma exp_two_pi_mul_I_div_pow {n : ℕ} (hn : n ≠ 0) (k : Fin n) :
    Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ)) ^ n = 1 := by
  rw [← Complex.exp_natCast_mul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [show (n : ℂ) * (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ)) =
      (k.val : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hn0],
    Complex.exp_nat_mul_two_pi_mul_I]

/-- For odd `n`, no `n`-th root of unity `exp (2 * π * I * k / n)` equals `-1`. -/
theorem exp_two_pi_mul_I_div_ne_neg_one {n : ℕ} (hn : Odd n) (k : Fin n) :
    Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ)) ≠ -1 := by
  intro h; have hpow := exp_two_pi_mul_I_div_pow (odd_pos hn).ne' k
  rw [h, hn.neg_one_pow] at hpow; norm_num at hpow

/-- Davis eigenvector formula: for `n ≠ 0` and `k : Fin n`, the Fourier mode `j ↦ λ_k ^ j.val`
with `λ_k = exp (2 * π * I * k / n)` is an eigenvector of `alternatingCirculant ℂ n` with
eigenvalue `alternatingCirculantEigenPoly n λ_k`. -/
theorem alternatingCirculant_mulVec_fourierMode {n : ℕ} (hn : n ≠ 0) (k : Fin n) :
    let lam : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))
    alternatingCirculant ℂ n *ᵥ (fun j : Fin n ↦ lam ^ j.val) =
      alternatingCirculantEigenPoly n lam • (fun j : Fin n ↦ lam ^ j.val) := by
  have : NeZero n := ⟨hn⟩; intro lam
  have hlam_n : lam ^ n = 1 := exp_two_pi_mul_I_div_pow hn k
  ext i
  simp only [mulVec, dotProduct, alternatingCirculant_apply, Pi.smul_apply, smul_eq_mul,
    alternatingCirculantEigenPoly, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
  simp only [Equiv.subRight_apply]
  have hpow : lam ^ j.val = lam ^ (j - i).val * lam ^ i.val := by
    rw [← pow_add]
    have hmod : ((j - i).val + i.val) % n = j.val := by
      have hval := congrArg Fin.val (sub_add_cancel j i); rwa [Fin.val_add] at hval
    conv_rhs =>
      rw [← Nat.div_add_mod ((j - i).val + i.val) n, pow_add, pow_mul, hlam_n, one_pow, one_mul,
        hmod]
  by_cases hji : (j - i).val = 0
  · simp [alternatingCirculantRow, hji]
  · simp only [alternatingCirculantRow, hji, ↓reduceIte, hpow]; ring

/-- For odd `n` and `k : Fin n`, `alternatingCirculantEigenPoly n λ_k = 0` iff `k = 0`. -/
theorem alternatingCirculantEigenPoly_exp_eq_zero_iff {n : ℕ} [NeZero n] (hn : Odd n)
    (k : Fin n) :
    alternatingCirculantEigenPoly n
        (Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))) = 0 ↔
      k = 0 := by
  set lam : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))
  have hlam_n : lam ^ n = 1 := exp_two_pi_mul_I_div_pow (odd_pos hn).ne' k
  have hpoly := one_add_mul_alternatingCirculantEigenPoly hn lam
  rw [show lam * (1 - lam ^ (n - 1)) = lam - 1 by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (odd_pos hn), hlam_n]] at hpoly
  constructor
  · intro hz; rw [hz, mul_zero] at hpoly
    have hlam1 : lam = 1 := sub_eq_zero.mp hpoly.symm
    dsimp only [lam] at hlam1
    rw [Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (odd_pos hn).ne'] at hlam1
    exact Fin.ext (Nat.eq_zero_of_dvd_of_lt hlam1 k.isLt)
  · intro hk0; have hlam1 : lam = 1 := by simp [lam, hk0]
    rw [hlam1]; rw [hlam1, sub_self] at hpoly
    exact (mul_eq_zero.mp hpoly).resolve_left (by norm_num)

end TelescopingKernel

end Matrix

/-! ### Alternating circulant bilinear forms and symplectic descent -/

namespace LinearMap.BilinForm

section AlternatingCirculantBilin

variable (R E : Type*) [CommRing R] [AddCommGroup E] [Module R E]

/-- The submodule of constant `n`-tuples in `Fin n → E`. -/
def constVecSubmodule (n : ℕ) : Submodule R (Fin n → E) :=
  LinearMap.range (LinearMap.pi fun _ : Fin n ↦ (LinearMap.id : E →ₗ[R] E))

theorem constVecSubmodule_def (n : ℕ) :
    constVecSubmodule R E n =
      LinearMap.range (LinearMap.pi fun _ : Fin n ↦ (LinearMap.id : E →ₗ[R] E)) := rfl

variable {R E}

@[simp, grind =]
theorem mem_constVecSubmodule_iff {n : ℕ} (v : Fin n → E) :
    v ∈ constVecSubmodule R E n ↔ ∃ x : E, ∀ i : Fin n, v i = x := by
  simp only [constVecSubmodule, LinearMap.mem_range, LinearMap.pi_apply, LinearMap.id_apply,
    funext_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun i ↦ (hx i).symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, fun i ↦ (hx i).symm⟩⟩

/-- Alternating circulant bilinear form on `Fin n → E` induced by `B : E →ₗ[R] E →ₗ[R] R`. -/
def alternatingCirculantBilin (B : E →ₗ[R] E →ₗ[R] R) (n : ℕ) :
    (Fin n → E) →ₗ[R] (Fin n → E) →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun u v ↦ ∑ i : Fin n, ∑ j : Fin n, Matrix.alternatingCirculant R n i j • B (u i) (v j))
    (fun u₁ u₂ v ↦ by
      simp_rw [Pi.add_apply, map_add, LinearMap.add_apply, smul_add, Finset.sum_add_distrib])
    (fun c u v ↦ by
      simp_rw [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_comm _ c, ← Finset.smul_sum])
    (fun u v₁ v₂ ↦ by simp_rw [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib])
    (fun c u v ↦ by simp_rw [Pi.smul_apply, map_smul, smul_comm _ c, ← Finset.smul_sum])

theorem alternatingCirculantBilin_def (B : E →ₗ[R] E →ₗ[R] R) (n : ℕ) (u v : Fin n → E) :
    alternatingCirculantBilin B n u v =
      ∑ i : Fin n, ∑ j : Fin n, Matrix.alternatingCirculant R n i j • B (u i) (v j) := rfl

@[simp, grind =]
theorem alternatingCirculantBilin_apply (B : E →ₗ[R] E →ₗ[R] R) (n : ℕ) (u v : Fin n → E) :
    alternatingCirculantBilin B n u v =
      ∑ i : Fin n, ∑ j : Fin n, Matrix.alternatingCirculant R n i j * B (u i) (v j) := rfl

private lemma alternatingCirculant_skew_entry {n : ℕ} (hn : Odd n) (i j : Fin n) :
    Matrix.alternatingCirculant R n j i = -Matrix.alternatingCirculant R n i j := by
  simpa [Matrix.transpose_apply, Matrix.neg_apply] using
    congrFun (congrFun (Matrix.transpose_alternatingCirculant R hn) i) j

/-- For odd `n`, `alternatingCirculantBilin B n` admits the upper-triangular expansion
`∑ i, ∑ j, if i < j then (-1) ^ (i.val + j.val - 1) • (B (u i) (v j) - B (u j) (v i)) else 0`. -/
theorem alternatingCirculantBilin_eq_sum_lt (B : E →ₗ[R] E →ₗ[R] R)
    {n : ℕ} (hn : Odd n) (u v : Fin n → E) :
    alternatingCirculantBilin B n u v =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then (-1 : R) ^ (i.val + j.val - 1) • (B (u i) (v j) - B (u j) (v i))
        else 0 := by
  have hsplit (i : Fin n) :
      (∑ j : Fin n, Matrix.alternatingCirculant R n i j * B (u i) (v j)) =
        (∑ j : Fin n, if i < j then Matrix.alternatingCirculant R n i j * B (u i) (v j) else 0) +
        (∑ j : Fin n,
          if j < i then Matrix.alternatingCirculant R n i j * B (u i) (v j) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt_of_gt hij]
    · rw [Matrix.alternatingCirculant_diag, zero_mul]; simp
    · simp [hji, not_lt_of_gt hji]
  rw [alternatingCirculantBilin_apply]; simp_rw [hsplit, Finset.sum_add_distrib]
  have hlower :
      (∑ i : Fin n, ∑ j : Fin n,
          if j < i then Matrix.alternatingCirculant R n i j * B (u i) (v j) else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j then -(Matrix.alternatingCirculant R n i j * B (u j) (v i)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · rw [ite_eq_left hij, ite_eq_left hij, alternatingCirculant_skew_entry hn, neg_mul]
    · simp [hij]
  rw [hlower, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte, Matrix.alternatingCirculant_apply_of_lt R hij, smul_eq_mul]; ring
  · simp [hij]

/-- For odd `n` and symmetric `B`, `alternatingCirculantBilin B n` is alternating. -/
theorem isAlt_alternatingCirculantBilin {B : E →ₗ[R] E →ₗ[R] R} (hB : B.IsSymm)
    {n : ℕ} (hn : Odd n) : LinearMap.BilinForm.IsAlt (alternatingCirculantBilin B n) := fun u ↦ by
  rw [alternatingCirculantBilin_eq_sum_lt B hn u u]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i < j
  · have hsym : B (u j) (u i) = B (u i) (u j) := hB.eq (u j) (u i)
    rw [ite_eq_left hij, hsym, sub_self, smul_zero]
  · simp [hij]

/-- For odd `n` and `B` with `LinearMap.ker B = ⊥`, the kernel of `alternatingCirculantBilin B n`
is precisely `constVecSubmodule R E n`. -/
theorem ker_alternatingCirculantBilin {B : E →ₗ[R] E →ₗ[R] R} (hB : LinearMap.ker B = ⊥)
    {n : ℕ} (hn : Odd n) :
    LinearMap.ker (alternatingCirculantBilin B n) = constVecSubmodule R E n := by
  have : NeZero n := ⟨(by obtain ⟨m, rfl⟩ := hn; omega : 0 < n).ne'⟩
  ext u; rw [LinearMap.mem_ker, mem_constVecSubmodule_iff]
  constructor
  · intro hu
    have hmul (w : E) :
        Matrix.mulVec (Matrix.alternatingCirculant R n) (fun i : Fin n ↦ B (u i) w) = 0 := by
      ext j; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have h := LinearMap.congr_fun hu (Pi.single (M := fun _ : Fin n ↦ E) j w)
      rw [LinearMap.zero_apply, alternatingCirculantBilin_apply] at h
      have hsingle (i : Fin n) :
          (∑ k : Fin n, Matrix.alternatingCirculant R n i k *
              B (u i) (Pi.single (M := fun _ : Fin n ↦ E) j w k)) =
            Matrix.alternatingCirculant R n i j * B (u i) w := by
        rw [Finset.sum_eq_single j] <;> simp +contextual [Pi.single_eq_of_ne]
      simp_rw [hsingle] at h
      have hneg : ∑ i : Fin n, Matrix.alternatingCirculant R n j i * B (u i) w =
          -(∑ i : Fin n, Matrix.alternatingCirculant R n i j * B (u i) w) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [alternatingCirculant_skew_entry hn, neg_mul]
      rw [hneg, h, neg_zero]
    refine ⟨u 0, fun i ↦ ?_⟩
    have hdiff : u i - u 0 ∈ LinearMap.ker B := by
      rw [LinearMap.mem_ker]; ext w
      rw [map_sub, LinearMap.sub_apply, LinearMap.zero_apply]
      exact sub_eq_zero.mpr
        ((Matrix.alternatingCirculant_mulVec_eq_zero_iff hn (fun k ↦ B (u k) w)).mp (hmul w) i)
    rw [hB, Submodule.mem_bot] at hdiff; exact sub_eq_zero.mp hdiff
  · rintro ⟨x, hx⟩; refine LinearMap.ext fun v ↦ ?_
    rw [LinearMap.zero_apply, alternatingCirculantBilin_apply]; simp_rw [hx]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul]
    have hcol : ∑ i : Fin n, Matrix.alternatingCirculant R n i j = 0 := by
      have hneg : ∑ i : Fin n, Matrix.alternatingCirculant R n i j =
          -(∑ i : Fin n, Matrix.alternatingCirculant R n j i) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ alternatingCirculant_skew_entry hn j i
      rw [hneg, neg_eq_zero]
      have h1 := (Matrix.alternatingCirculant_mulVec_eq_zero_iff (R := R) hn
        (fun _ : Fin n ↦ (1 : R))).mpr (fun _ ↦ rfl)
      simpa [Matrix.mulVec, dotProduct] using congrFun h1 j
    rw [hcol, zero_mul]

end AlternatingCirculantBilin

section SymplecticDescent

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a real inner product space `E` and odd `n`, the alternating circulant bilinear form built
from `innerₗ E` descends to `TauCeti.SymplecticForm ((Fin n → E) ⧸ constVecSubmodule ℝ E n)`. -/
noncomputable def alternatingCirculantSymplecticForm {n : ℕ} (hn : Odd n) :
    TauCeti.SymplecticForm ((Fin n → E) ⧸ constVecSubmodule ℝ E n) :=
  (LinearMap.BilinForm.IsAlt.symplecticFormQuotKer
    (isAlt_alternatingCirculantBilin (isSymm_inner (E := E)) hn)).transport
    (Submodule.quotEquivOfEq _ _ (ker_alternatingCirculantBilin
      (by
        rw [Submodule.eq_bot_iff]; intro x hx
        exact inner_self_eq_zero.mp (LinearMap.congr_fun (LinearMap.mem_ker.mp hx) x)) hn))

@[simp, grind =]
theorem alternatingCirculantSymplecticForm_mk {n : ℕ} (hn : Odd n) (u v : Fin n → E) :
    alternatingCirculantSymplecticForm E hn (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      alternatingCirculantBilin (innerₗ E) n u v := by
  let hker := ker_alternatingCirculantBilin (B := innerₗ E)
    (by
      rw [Submodule.eq_bot_iff]; intro x hx
      exact inner_self_eq_zero.mp (LinearMap.congr_fun (LinearMap.mem_ker.mp hx) x)) hn
  have htr := TauCeti.SymplecticForm.transport_apply_apply
    (LinearMap.BilinForm.IsAlt.symplecticFormQuotKer
      (isAlt_alternatingCirculantBilin (isSymm_inner (E := E)) hn))
    (Submodule.quotEquivOfEq _ _ hker) (Submodule.Quotient.mk u) (Submodule.Quotient.mk v)
  rw [Submodule.quotEquivOfEq_mk, Submodule.quotEquivOfEq_mk,
    LinearMap.BilinForm.IsAlt.symplecticFormQuotKer_mk] at htr
  exact htr

end SymplecticDescent

end LinearMap.BilinForm

/-! ### Cyclic midpoint operator and alternating inverse -/

namespace LinearMap

section CyclicMidpointBasic

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

/-- Alternating cyclic sum `P ↦ fun i ↦ ∑ j : Fin n, (-1) ^ j.val • P ((finRotate n)^[j.val] i)`.
-/
def alternatingCyclicSum (n : ℕ) : (Fin n → V) →ₗ[R] (Fin n → V) where
  toFun P i := ∑ j : Fin n, (-1 : R) ^ j.val • P ((finRotate n)^[j.val] i)
  map_add' P Q := by ext i; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c P := by
    ext i; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm c]

theorem alternatingCyclicSum_def (n : ℕ) (P : Fin n → V) (i : Fin n) :
    alternatingCyclicSum R V n P i =
      ∑ j : Fin n, (-1 : R) ^ j.val • P ((finRotate n)^[j.val] i) := rfl

@[simp, grind =]
theorem alternatingCyclicSum_apply (n : ℕ) (P : Fin n → V) (i : Fin n) :
    alternatingCyclicSum R V n P i =
      ∑ j : Fin n, (-1 : R) ^ j.val • P ((finRotate n)^[j.val] i) := rfl

/-- Alternating vertex sum `P ↦ ∑ j : Fin n, (-1) ^ j.val • P j`. -/
def alternatingVertexSumLinearMap (n : ℕ) : (Fin n → V) →ₗ[R] V where
  toFun P := ∑ j : Fin n, (-1 : R) ^ j.val • P j
  map_add' P Q := by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c P := by simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm c]

theorem alternatingVertexSumLinearMap_def (n : ℕ) (P : Fin n → V) :
    alternatingVertexSumLinearMap R V n P = ∑ j : Fin n, (-1 : R) ^ j.val • P j := rfl

@[simp, grind =]
theorem alternatingVertexSumLinearMap_apply (n : ℕ) (P : Fin n → V) :
    alternatingVertexSumLinearMap R V n P = ∑ j : Fin n, (-1 : R) ^ j.val • P j := rfl

/-- Alternating constant map `v ↦ fun i ↦ (-1) ^ i.val • v`. -/
def alternatingConstMap (n : ℕ) : V →ₗ[R] (Fin n → V) where
  toFun v i := (-1 : R) ^ i.val • v
  map_add' v w := by ext i; simp [smul_add]
  map_smul' c v := by ext i; simp [smul_comm c]

theorem alternatingConstMap_def (n : ℕ) (v : V) (i : Fin n) :
    alternatingConstMap R V n v i = (-1 : R) ^ i.val • v := rfl

@[simp, grind =]
theorem alternatingConstMap_apply (n : ℕ) (v : V) (i : Fin n) :
    alternatingConstMap R V n v i = (-1 : R) ^ i.val • v := rfl

private lemma finRotate_iterate_self {n : ℕ} (i : Fin n) : (finRotate n)^[n] i = i := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hlast : (finRotate (m + 1))^[m] i = i + Fin.last m := by
      simpa [Fin.val_last, finCycle_apply] using
        (congrFun (finCycle_eq_finRotate_iterate (k := Fin.last m)) i).symm
    rw [Function.iterate_succ_apply', hlast, finRotate_apply, add_assoc]
    have h0 : Fin.last m + 1 = 0 := by ext; simp
    rw [h0, add_zero]

private lemma alternating_telescoping_sum {n : ℕ} (f : Fin n → V) (i : Fin n) :
    ∑ j : Fin n, (-1 : R) ^ j.val • (f ((finRotate n)^[j.val] i) +
      f ((finRotate n)^[j.val + 1] i)) =
      (1 - (-1 : R) ^ n) • f i := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (-1 : R) ^ k • (f ((finRotate n)^[k] i) +
      f ((finRotate n)^[k + 1] i))) n]
  have htel (m : ℕ) :
      ∑ k ∈ Finset.range m, (-1 : R) ^ k • (f ((finRotate n)^[k] i) +
        f ((finRotate n)^[k + 1] i)) =
      f i - (-1 : R) ^ m • f ((finRotate n)^[m] i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, smul_add, pow_succ, mul_neg_one, neg_smul]; abel
  rw [htel n, finRotate_iterate_self, sub_smul, one_smul]

end CyclicMidpointBasic

section CyclicMidpointInvertible

variable (R V : Type*) [CommRing R] [Invertible (2 : R)] [AddCommGroup V] [Module R V]

/-- Cyclic midpoint map `S ↦ fun i ↦ (⅟2) • (S i + S (finRotate n i))`. -/
def cyclicMidpointMap (n : ℕ) : (Fin n → V) →ₗ[R] (Fin n → V) where
  toFun S i := (⅟(2 : R)) • (S i + S (finRotate n i))
  map_add' S T := by ext i; simp only [Pi.add_apply, ← smul_add]; congr 1; abel
  map_smul' c S := by
    ext i; simp only [Pi.smul_apply, RingHom.id_apply, ← smul_add, smul_comm c (⅟(2 : R))]

theorem cyclicMidpointMap_def (n : ℕ) (S : Fin n → V) (i : Fin n) :
    cyclicMidpointMap R V n S i = (⅟(2 : R)) • (S i + S (finRotate n i)) := rfl

@[simp, grind =]
theorem cyclicMidpointMap_apply (n : ℕ) (S : Fin n → V) (i : Fin n) :
    cyclicMidpointMap R V n S i = (⅟(2 : R)) • (S i + S (finRotate n i)) := rfl

/-- For odd `n`, `alternatingCyclicSum R V n` is a left inverse to `cyclicMidpointMap R V n`. -/
theorem alternatingCyclicSum_comp_cyclicMidpointMap {n : ℕ} (hn : Odd n) :
    (alternatingCyclicSum R V n).comp (cyclicMidpointMap R V n) = LinearMap.id := by
  refine LinearMap.ext fun S ↦ funext fun i ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, alternatingCyclicSum_apply,
    cyclicMidpointMap_apply]
  have hcomm (j : Fin n) :
      (-1 : R) ^ j.val • (⅟(2 : R)) •
        (S ((finRotate n)^[j.val] i) + S (finRotate n ((finRotate n)^[j.val] i))) =
      (⅟(2 : R)) • ((-1 : R) ^ j.val •
        (S ((finRotate n)^[j.val] i) + S ((finRotate n)^[j.val + 1] i))) := by
    rw [Function.iterate_succ_apply', smul_comm]
  simp_rw [hcomm, ← Finset.smul_sum, alternating_telescoping_sum, hn.neg_one_pow]
  rw [sub_neg_eq_add, one_add_one_eq_two, smul_smul, invOf_mul_self, one_smul]

/-- For odd `n`, `alternatingCyclicSum R V n` is a right inverse to `cyclicMidpointMap R V n`. -/
theorem cyclicMidpointMap_comp_alternatingCyclicSum {n : ℕ} (hn : Odd n) :
    (cyclicMidpointMap R V n).comp (alternatingCyclicSum R V n) = LinearMap.id := by
  refine LinearMap.ext fun P ↦ funext fun i ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, cyclicMidpointMap_apply,
    alternatingCyclicSum_apply]
  have hshift : ∑ j : Fin n, (-1 : R) ^ j.val • P ((finRotate n)^[j.val] (finRotate n i)) =
      ∑ j : Fin n, (-1 : R) ^ j.val • P ((finRotate n)^[j.val + 1] i) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [← Function.iterate_succ_apply]
  rw [hshift, ← Finset.sum_add_distrib]
  simp_rw [← smul_add, alternating_telescoping_sum, hn.neg_one_pow, sub_neg_eq_add,
    one_add_one_eq_two, smul_smul, invOf_mul_self, one_smul]

/-- For odd `n` and `Invertible (2 : R)`, the cyclic midpoint linear equivalence
`(Fin n → V) ≃ₗ[R] (Fin n → V)` with explicit inverse `alternatingCyclicSum R V n`. -/
def cyclicMidpointEquiv {n : ℕ} (hn : Odd n) : (Fin n → V) ≃ₗ[R] (Fin n → V) :=
  LinearEquiv.ofLinearMap (cyclicMidpointMap R V n) (alternatingCyclicSum R V n)
    (cyclicMidpointMap_comp_alternatingCyclicSum R V hn)
    (alternatingCyclicSum_comp_cyclicMidpointMap R V hn)

theorem cyclicMidpointEquiv_def {n : ℕ} (hn : Odd n) :
    (cyclicMidpointEquiv R V hn : (Fin n → V) →ₗ[R] (Fin n → V)) = cyclicMidpointMap R V n := rfl

@[simp, grind =]
theorem cyclicMidpointEquiv_apply {n : ℕ} (hn : Odd n) (S : Fin n → V) (i : Fin n) :
    cyclicMidpointEquiv R V hn S i = (⅟(2 : R)) • (S i + S (finRotate n i)) := rfl

@[simp, grind =]
theorem cyclicMidpointEquiv_symm_apply {n : ℕ} (hn : Odd n) (P : Fin n → V) (i : Fin n) :
    (cyclicMidpointEquiv R V hn).symm P i =
      ∑ j : Fin n, (-1 : R) ^ j.val • P ((finRotate n)^[j.val] i) := rfl

/-- For even `n`, the range of `cyclicMidpointMap R V n` equals the kernel of
`alternatingVertexSumLinearMap R V n`. -/
theorem range_cyclicMidpointMap_of_even {n : ℕ} (hn : Even n) :
    LinearMap.range (cyclicMidpointMap R V n) =
      LinearMap.ker (alternatingVertexSumLinearMap R V n) := by
  ext P; rw [LinearMap.mem_range, LinearMap.mem_ker, alternatingVertexSumLinearMap_apply]
  constructor
  · rintro ⟨S, rfl⟩
    cases n with
    | zero => simp
    | succ m =>
      have hcomm (j : Fin (m + 1)) :
          (-1 : R) ^ j.val • cyclicMidpointMap R V (m + 1) S j =
          (⅟(2 : R)) • ((-1 : R) ^ j.val •
            (S ((finRotate (m + 1))^[j.val] 0) + S ((finRotate (m + 1))^[j.val + 1] 0))) := by
        have hj : (finRotate (m + 1))^[j.val] (0 : Fin (m + 1)) = j := by
          rw [← finCycle_eq_finRotate_iterate, finCycle_apply, zero_add]
        rw [cyclicMidpointMap_apply, smul_comm, Function.iterate_succ_apply', hj]
      simp_rw [hcomm, ← Finset.smul_sum, alternating_telescoping_sum, hn.neg_one_pow, sub_self,
        zero_smul, smul_zero]
  · intro hP
    cases n with
    | zero => exact ⟨0, funext fun i ↦ i.elim0⟩
    | succ m =>
      refine ⟨fun i ↦ (2 : R) • ∑ k : Fin (m + 1),
          if k.val < i.val then (-1 : R) ^ (i.val - 1 - k.val) • P k else 0, funext fun i ↦ ?_⟩
      rw [cyclicMidpointMap_apply, ← smul_add, smul_smul, invOf_mul_self, one_smul]
      by_cases hlast : i = Fin.last m
      · subst hlast; rw [finRotate_last]
        have hzero : (∑ k : Fin (m + 1), if k.val < (0 : Fin (m + 1)).val then
            (-1 : R) ^ ((0 : Fin (m + 1)).val - 1 - k.val) • P k else 0) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp
        rw [hzero, add_zero]
        have hodd_m : Odd m := by obtain ⟨r, hr⟩ := hn; exact ⟨r - 1, by omega⟩
        rw [Fin.sum_univ_castSucc, Fin.val_last, hodd_m.neg_one_pow, neg_one_smul] at hP
        have hPm : P (Fin.last m) = ∑ k : Fin m, (-1 : R) ^ k.castSucc.val • P k.castSucc :=
          (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hP)).symm
        rw [hPm, Fin.sum_univ_castSucc]; simp only [Fin.val_last, lt_irrefl, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Fin.val_castSucc, ite_eq_left k.isLt]
        exact congrArg (· • P k.castSucc) (Matrix.neg_one_pow_parity R
          (by obtain ⟨r, hr⟩ := hodd_m; omega))
      · have hilt : i.val < m := Fin.val_lt_last hlast
        rw [coe_finRotate_of_ne_last hlast, ← Finset.sum_add_distrib]
        have hterm (k : Fin (m + 1)) :
            (if k.val < i.val then (-1 : R) ^ (i.val - 1 - k.val) • P k else 0) +
              (if k.val < i.val + 1 then (-1 : R) ^ (i.val + 1 - 1 - k.val) • P k else 0) =
            if k = i then P k else 0 := by
          by_cases hki : k.val < i.val
          · rw [ite_eq_left hki, ite_eq_left (by omega : k.val < i.val + 1),
              ite_eq_right (fun h ↦ by omega : k ≠ i),
              show i.val + 1 - 1 - k.val = (i.val - 1 - k.val) + 1 by omega,
              pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
          · by_cases hkeq : k = i
            · subst hkeq
              rw [ite_eq_right hki, ite_eq_left (Nat.lt_succ_self _), ite_eq_left rfl, zero_add,
                show k.val + 1 - 1 - k.val = 0 by omega, pow_zero, one_smul]
            · have hne : k.val ≠ i.val := fun h ↦ hkeq (Fin.ext h)
              rw [ite_eq_right hki, ite_eq_right (by omega : ¬ k.val < i.val + 1),
                ite_eq_right hkeq, add_zero]
        simp_rw [hterm]; rw [Finset.sum_ite_eq']; simp

/-- For even `n`, the kernel of `cyclicMidpointMap R V n` equals the range of
`alternatingConstMap R V n`. -/
theorem ker_cyclicMidpointMap_of_even {n : ℕ} (hn : Even n) :
    LinearMap.ker (cyclicMidpointMap R V n) = LinearMap.range (alternatingConstMap R V n) := by
  ext S; rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hS
    cases n with
    | zero => exact ⟨0, funext fun i ↦ i.elim0⟩
    | succ m =>
      refine ⟨S 0, ?_⟩
      have hstep (i : Fin (m + 1)) : S (finRotate (m + 1) i) = -S i := by
        have hi := congrFun hS i; rw [cyclicMidpointMap_apply, Pi.zero_apply] at hi
        exact eq_neg_of_add_eq_zero_right
          (by simpa [smul_smul, mul_invOf_self, one_smul] using congrArg ((2 : R) • ·) hi)
      have hiter (k : ℕ) : S ((finRotate (m + 1))^[k] 0) = (-1 : R) ^ k • S 0 := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', hstep, ih, pow_succ, mul_neg_one, neg_smul]
      ext i; rw [alternatingConstMap_apply]
      have hi : (finRotate (m + 1))^[i.val] (0 : Fin (m + 1)) = i := by
        rw [← finCycle_eq_finRotate_iterate, finCycle_apply, zero_add]
      simpa [hi] using (hiter i.val).symm
  · rintro ⟨v, rfl⟩
    cases n with
    | zero => exact funext fun i ↦ i.elim0
    | succ m =>
      ext i; rw [cyclicMidpointMap_apply, Pi.zero_apply, alternatingConstMap_apply,
        alternatingConstMap_apply]
      by_cases hlast : i = Fin.last m
      · subst hlast
        have hodd_m : Odd m := by obtain ⟨r, hr⟩ := hn; exact ⟨r - 1, by omega⟩
        rw [finRotate_last, Fin.val_zero, pow_zero, Fin.val_last, hodd_m.neg_one_pow,
          neg_one_smul, one_smul, neg_add_cancel, smul_zero]
      · rw [coe_finRotate_of_ne_last hlast, pow_succ, mul_neg_one, neg_smul, add_neg_cancel,
          smul_zero]

end CyclicMidpointInvertible

end LinearMap

/-! ### Concrete `n = 3` and `n = 4` witnesses -/

namespace Matrix

/-- Concrete `n = 3` witness over `ℤ`: `alternatingCirculant ℤ 3` is skew-symmetric and kills
constant vectors while mapping `![1, 0, 0]` to `![0, -1, 1]`. -/
theorem alternatingCirculant_three_witness :
    (alternatingCirculant ℤ 3)ᵀ = -alternatingCirculant ℤ 3 ∧
      alternatingCirculant ℤ 3 *ᵥ (fun _ : Fin 3 ↦ (1 : ℤ)) = 0 ∧
      alternatingCirculant ℤ 3 *ᵥ ![1, 0, 0] = ![0, -1, 1] := by
  refine ⟨transpose_alternatingCirculant ℤ (by decide),
    (alternatingCirculant_mulVec_eq_zero_iff (by decide) _).mpr (fun _ ↦ rfl), ?_⟩
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, alternatingCirculant_apply]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, alternatingCirculant_apply]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, alternatingCirculant_apply,
      alternatingCirculantRow_def, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, mul_one, mul_zero, add_zero]; decide

/-- Concrete `n = 4` sharpness witness over `ℤ`: `alternatingCirculant ℤ 4` is not skew-symmetric.
-/
theorem alternatingCirculant_four_not_skew :
    (alternatingCirculant ℤ 4)ᵀ ≠ -alternatingCirculant ℤ 4 := by
  intro h
  have h02 := congrFun (congrFun h 0) 2
  have hval : (alternatingCirculant ℤ 4)ᵀ 0 2 = -1 := by
    simp only [Matrix.transpose_apply, alternatingCirculant_apply, alternatingCirculantRow_def]
    decide
  have hneg : (-alternatingCirculant ℤ 4) 0 2 = 1 := by
    simp only [Matrix.neg_apply, alternatingCirculant_apply, alternatingCirculantRow_def]; decide
  rw [hval, hneg] at h02; norm_num at h02

end Matrix

namespace LinearMap

/-- Concrete `n = 3` witness over `ℚ`: `cyclicMidpointEquiv ℚ ℚ` maps `![0, 2, 4]` to `![1, 3, 2]`,
with inverse recovering `![0, 2, 4]`. -/
theorem cyclicMidpointEquiv_three_witness :
    cyclicMidpointEquiv ℚ ℚ (n := 3) (by decide) ![0, 2, 4] = ![1, 3, 2] ∧
      (cyclicMidpointEquiv ℚ ℚ (n := 3) (by decide)).symm ![1, 3, 2] = ![0, 2, 4] := by
  have h1 : cyclicMidpointEquiv ℚ ℚ (n := 3) (by decide) ![0, 2, 4] = ![1, 3, 2] := by
    ext i; fin_cases i <;> simp [cyclicMidpointEquiv_apply, finRotate_apply] <;> norm_num
  exact ⟨h1, h1 ▸ (cyclicMidpointEquiv ℚ ℚ (n := 3) (by decide)).symm_apply_apply _⟩

/-- Concrete `n = 4` sharpness witness over `ℚ`: `cyclicMidpointMap ℚ ℚ 4` has nonzero kernel
element `![1, -1, 1, -1]` and misses `![1, 0, 0, 0]`. -/
theorem cyclicMidpointMap_four_witness :
    (![1, -1, 1, -1] : Fin 4 → ℚ) ∈ LinearMap.ker (cyclicMidpointMap ℚ ℚ 4) ∧
      (![1, -1, 1, -1] : Fin 4 → ℚ) ≠ 0 ∧
      (![1, 0, 0, 0] : Fin 4 → ℚ) ∉ LinearMap.range (cyclicMidpointMap ℚ ℚ 4) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ker_cyclicMidpointMap_of_even ℚ ℚ (by decide), LinearMap.mem_range]
    refine ⟨1, funext fun i ↦ ?_⟩
    fin_cases i <;> simp only [alternatingConstMap_apply, Fin.reduceFinMk, Fin.val_zero,
      Fin.val_one, Fin.val_two, smul_eq_mul, mul_one, Matrix.cons_val] <;> norm_num
  · intro h; have h0 := congrFun h 0; norm_num at h0
  · rw [range_cyclicMidpointMap_of_even ℚ ℚ (by decide), LinearMap.mem_ker,
      alternatingVertexSumLinearMap_apply]; simp [Fin.sum_univ_four]

end LinearMap
