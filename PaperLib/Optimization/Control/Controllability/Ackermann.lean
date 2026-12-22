module

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import PaperLib.LinearAlgebra.Matrix.CompanionRegular
import PaperLib.Optimization.Control.Controllability.Hautus

/-!
# Ackermann's Pole-Placement Formula and Continuous Matrix Inversion

This module develops Ackermann's single-input state-feedback pole-placement formula over arbitrary
commutative rings and fields, together with continuous matrix inversion, continuous basis
coordinates, and continuous Ackermann feedback on general parameter spaces:

1. **Single-input square reachability matrix**: `Matrix.singleInputReachabilityMatrix`, its
   reindexing equivalence with `Matrix.controllabilityVectorMatrix`, and its determinant
   invertibility / nonvanishing equivalence with `Matrix.IsControllable` over fields.
2. **Ackermann state-feedback formula and ring-general pole placement**:
   `Matrix.ackermannFeedback` (uniformly handling `n = 0` and `n = m + 1`), single-input
   rank-one feedback invariance of controllability, and the ring-general Ackermann theorem
   `Matrix.charpoly_sub_vecMulVec_ackermannFeedback` (and `+ (-ackermannFeedback)` variant)
   proved via similarity conjugation to `Matrix.kostantCompanion`, together with field
   controllability specializations.
3. **Continuous matrix inversion and continuous Ackermann feedback**: continuity of pointwise
   matrix inversion `Matrix.continuous_inv_of_det_ne_zero`, continuity and uniqueness of linear
   system solutions and moving-basis coordinates `Matrix.continuous_solve_of_det_ne_zero` and
   `Matrix.existsUnique_continuous_basis_coords_of_det_ne_zero`, continuity of bounded-degree
   matrix polynomial evaluation `Matrix.continuous_aeval_of_continuous`, and continuity of
   parameter-dependent Ackermann feedback `Matrix.continuous_ackermannFeedback`.
4. **Nontrivial `Fin 2` witnesses and sharpness**: explicit pole assignment for the `Fin 2` shift
   system over `ℚ`, impossibility of arbitrary pole placement for an uncontrollable `Fin 2` pair
   (`Matrix.not_exists_feedback_charpoly_of_uncontrollable`), and a continuous parameter-varying
   `Fin 2` witness over `ℝ`.

## Main declarations

* `Matrix.singleInputReachabilityMatrix`, `Matrix.singleInputReachabilityMatrix_def`,
  `Matrix.singleInputReachabilityMatrix_apply`,
  `Matrix.singleInputReachabilityMatrix_eq_reindex_controllabilityVectorMatrix`,
  `Matrix.isUnit_det_singleInputReachabilityMatrix_iff_isControllable`,
  `Matrix.det_singleInputReachabilityMatrix_ne_zero_iff_isControllable`.
* `Matrix.ackermannFeedback`, `Matrix.ackermannFeedback_def`, `Matrix.ackermannFeedback_zero`,
  `Matrix.ackermannFeedback_succ`, `Matrix.ackermannFeedback_apply`,
  `Matrix.isControllable_sub_vecMulVec_iff`, `Matrix.isControllable_add_vecMulVec_iff`,
  `Matrix.charpoly_sub_vecMulVec_ackermannFeedback`,
  `Matrix.charpoly_add_vecMulVec_neg_ackermannFeedback`,
  `Matrix.charpoly_sub_vecMulVec_ackermannFeedback_of_isControllable`,
  `Matrix.charpoly_add_vecMulVec_neg_ackermannFeedback_of_isControllable`.
* `Matrix.continuous_inv_of_det_ne_zero`, `Matrix.continuous_solve_of_det_ne_zero`,
  `Matrix.existsUnique_continuous_basis_coords_of_det_ne_zero`,
  `Matrix.continuous_aeval_of_continuous`, `Matrix.continuous_coeff_prod_X_sub_C`,
  `Matrix.continuous_singleInputReachabilityMatrix`,
  `Matrix.continuous_ackermannFeedback_of_det_ne_zero`, `Matrix.continuous_ackermannFeedback`.
* `Matrix.ackermannFeedback_shift_fin_two_rat`,
  `Matrix.not_exists_feedback_charpoly_of_uncontrollable`,
  `Matrix.continuous_ackermannFeedback_fin_two_real_witness`.

## References

* Michael Schönlein, *Feedback equivalence and uniform ensemble reachability*, arXiv:2106.00658
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial

namespace Matrix

/-! ### 1. Single-input square reachability matrix bridge -/

section SingleInputReachability

/-- The square single-input Kalman reachability matrix `[b, A b, …, A^(n - 1) b]` indexed by
`Fin n × Fin n` over a semiring `R`. -/
def singleInputReachabilityMatrix {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i t ↦ (A ^ (t : ℕ) *ᵥ b) i

/-- Definitional unfolding of `Matrix.singleInputReachabilityMatrix`. -/
theorem singleInputReachabilityMatrix_def {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    singleInputReachabilityMatrix A b = Matrix.of fun i (t : Fin n) ↦ (A ^ (t : ℕ) *ᵥ b) i :=
  rfl

/-- Entrywise evaluation of `Matrix.singleInputReachabilityMatrix`. -/
@[simp, grind =]
theorem singleInputReachabilityMatrix_apply {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (i t : Fin n) :
    singleInputReachabilityMatrix A b i t = (A ^ (t : ℕ) *ᵥ b) i :=
  rfl

/-- Column `t` of `Matrix.singleInputReachabilityMatrix A b` is `A ^ (t : ℕ) *ᵥ b`. -/
@[simp]
theorem col_singleInputReachabilityMatrix {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (t : Fin n) :
    (singleInputReachabilityMatrix A b).col t = A ^ (t : ℕ) *ᵥ b :=
  rfl

/-- Over any commutative ring `R`, `Matrix.singleInputReachabilityMatrix A b` is the column
reindexing of `Matrix.controllabilityVectorMatrix A b` along `finCongr (Fintype.card_fin n)`. -/
theorem singleInputReachabilityMatrix_eq_reindex_controllabilityVectorMatrix {n : ℕ} {R : Type*}
    [CommRing R] (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    singleInputReachabilityMatrix A b =
      (controllabilityVectorMatrix A b).reindex (Equiv.refl (Fin n))
        (finCongr (Fintype.card_fin n)) := by
  ext i t
  simp [singleInputReachabilityMatrix_apply, controllabilityVectorMatrix_apply]

/-- Over any field `K`, the determinant of `Matrix.singleInputReachabilityMatrix A b` is a unit if
and only if `(A, replicateCol (Fin 1) b)` is controllable. -/
theorem isUnit_det_singleInputReachabilityMatrix_iff_isControllable {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    IsUnit (singleInputReachabilityMatrix A b).det ↔
      IsControllable A (replicateCol (Fin 1) b) := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
    ← Matrix.rank_eq_card_iff_mulVec_injective,
    singleInputReachabilityMatrix_eq_reindex_controllabilityVectorMatrix, Matrix.rank_reindex,
    ← controllabilityRank_replicateCol_eq_rank_controllabilityVectorMatrix,
    controllabilityRank_eq_card_iff_isControllable]

/-- Over any field `K`, `(singleInputReachabilityMatrix A b).det ≠ 0` if and only if
`(A, replicateCol (Fin 1) b)` is controllable. -/
theorem det_singleInputReachabilityMatrix_ne_zero_iff_isControllable {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    (singleInputReachabilityMatrix A b).det ≠ 0 ↔
      IsControllable A (replicateCol (Fin 1) b) := by
  rw [← isUnit_iff_ne_zero, isUnit_det_singleInputReachabilityMatrix_iff_isControllable]

end SingleInputReachability

/-! ### 2. Ackermann state-feedback formula and ring-general pole placement -/

section AckermannPolePlacement

variable {n : ℕ} {R : Type*} [CommRing R]

/-- **Ackermann state-feedback row vector** `ackermannFeedback A b p : Fin n → R` for a
single-input pair `(A, b)` and target polynomial `p : R[X]`, defined as `0` when `n = 0` and
`(eₙ₋₁ᵀ * (singleInputReachabilityMatrix A b)⁻¹) * p(A)` when `n = m + 1`. -/
noncomputable def ackermannFeedback (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (p : R[X]) :
    Fin n → R :=
  if hn : n = 0 then 0
  else
    (Pi.single ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.zero_lt_one⟩ (1 : R) ᵥ*
      (singleInputReachabilityMatrix A b)⁻¹) ᵥ* Polynomial.aeval A p

/-- Definitional unfolding of `Matrix.ackermannFeedback`. -/
theorem ackermannFeedback_def (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (p : R[X]) :
    ackermannFeedback A b p =
      if hn : n = 0 then 0
      else
        (Pi.single ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.zero_lt_one⟩ (1 : R) ᵥ*
          (singleInputReachabilityMatrix A b)⁻¹) ᵥ* Polynomial.aeval A p :=
  rfl

/-- At dimension `n = 0`, `Matrix.ackermannFeedback` vanishes identically. -/
@[simp, grind =]
theorem ackermannFeedback_zero (A : Matrix (Fin 0) (Fin 0) R) (b : Fin 0 → R) (p : R[X]) :
    ackermannFeedback A b p = 0 := by
  simp [ackermannFeedback]

/-- Explicit formula for `Matrix.ackermannFeedback` at positive dimension `n = m + 1`. -/
@[simp, grind =]
theorem ackermannFeedback_succ {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (b : Fin (m + 1) → R) (p : R[X]) :
    ackermannFeedback A b p =
      (Pi.single (Fin.last m) (1 : R) ᵥ* (singleInputReachabilityMatrix A b)⁻¹) ᵥ*
        Polynomial.aeval A p := by
  simp [ackermannFeedback, Fin.last]

/-- Entrywise evaluation of `Matrix.ackermannFeedback` at positive dimension `n = m + 1`. -/
theorem ackermannFeedback_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (b : Fin (m + 1) → R) (p : R[X]) (j : Fin (m + 1)) :
    ackermannFeedback A b p j =
      ((Pi.single (Fin.last m) (1 : R) ᵥ* (singleInputReachabilityMatrix A b)⁻¹) ᵥ*
        Polynomial.aeval A p) j := by
  rw [ackermannFeedback_succ]

private lemma replicateCol_mul_replicateRow_eq_vecMulVec (b f : Fin n → R) :
    replicateCol (Fin 1) b * replicateRow (Fin 1) f = vecMulVec b f := by
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply]

/-- Over any commutative ring `R`, subtracting a rank-one state feedback `vecMulVec b f`
preserves controllability of `(A, replicateCol (Fin 1) b)`. -/
theorem isControllable_sub_vecMulVec_iff (A : Matrix (Fin n) (Fin n) R) (b f : Fin n → R) :
    IsControllable (A - vecMulVec b f) (replicateCol (Fin 1) b) ↔
      IsControllable A (replicateCol (Fin 1) b) := by
  have hsub : A - vecMulVec b f = A + replicateCol (Fin 1) b * replicateRow (Fin 1) (-f) := by
    rw [replicateCol_mul_replicateRow_eq_vecMulVec, vecMulVec_neg, sub_eq_add_neg]
  rw [hsub, isControllable_add_mul_iff]

/-- Over any commutative ring `R`, adding a rank-one state feedback `vecMulVec b f` preserves
controllability of `(A, replicateCol (Fin 1) b)`. -/
theorem isControllable_add_vecMulVec_iff (A : Matrix (Fin n) (Fin n) R) (b f : Fin n → R) :
    IsControllable (A + vecMulVec b f) (replicateCol (Fin 1) b) ↔
      IsControllable A (replicateCol (Fin 1) b) := by
  have hadd : A + vecMulVec b f = A + replicateCol (Fin 1) b * replicateRow (Fin 1) f := by
    rw [replicateCol_mul_replicateRow_eq_vecMulVec]
  rw [hadd, isControllable_add_mul_iff]

private lemma aeval_eq_pow_add_sum_fin {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    {p : R[X]} (hp_monic : p.Monic) (hp_deg : p.natDegree = m + 1) :
    Polynomial.aeval A p =
      A ^ (m + 1) + ∑ k : Fin (m + 1), p.coeff k.val • A ^ k.val := by
  have hp_lt : p.natDegree < m + 2 := by omega
  have hcoeff : p.coeff (m + 1) = 1 := hp_deg ▸ hp_monic.leadingCoeff
  rw [Polynomial.aeval_eq_sum_range' hp_lt, Finset.sum_range_succ, hcoeff, one_smul,
    add_comm _ (A ^ (m + 1))]
  exact congrArg (A ^ (m + 1) + ·) (Finset.sum_range fun x ↦ p.coeff x • A ^ x)

private lemma monic_natDegree_eq_sum_fin {m : ℕ} {p : R[X]} (hp_monic : p.Monic)
    (hp_deg : p.natDegree = m + 1) :
    p = X ^ (m + 1) + ∑ k : Fin (m + 1), C (p.coeff k.val) * X ^ k.val := by
  have hp_lt : p.natDegree < m + 2 := by omega
  have hcoeff : p.coeff (m + 1) = 1 := hp_deg ▸ hp_monic.leadingCoeff
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' hp_lt]
  rw [Finset.sum_range_succ, hcoeff, map_one, one_mul, add_comm _ (X ^ (m + 1))]
  exact congrArg (X ^ (m + 1) + ·) (Finset.sum_range fun x ↦ C (p.coeff x) * X ^ x)

private lemma charpoly_eq_of_isUnit_det_mul_eq_mul
    {A B Q : Matrix (Fin n) (Fin n) R} (hQ : IsUnit Q.det) (h : Q * A = B * Q) :
    A.charpoly = B.charpoly := by
  calc
    A.charpoly = (1 * A).charpoly := by rw [Matrix.one_mul]
    _ = (Q⁻¹ * Q * A).charpoly := by rw [Matrix.nonsing_inv_mul Q hQ]
    _ = (Q⁻¹ * (B * Q)).charpoly := by rw [Matrix.mul_assoc, h]
    _ = ((Q⁻¹ * B) * Q).charpoly := by rw [Matrix.mul_assoc]
    _ = (Q * (Q⁻¹ * B)).charpoly := Matrix.charpoly_mul_comm (Q⁻¹ * B) Q
    _ = ((Q * Q⁻¹) * B).charpoly := by rw [Matrix.mul_assoc]
    _ = (1 * B).charpoly := by rw [Matrix.mul_nonsing_inv Q hQ]
    _ = B.charpoly := by rw [Matrix.one_mul]

/-- **Ackermann pole-placement theorem (ring-general form).** Over any commutative ring `R`, if
`singleInputReachabilityMatrix A b` has unit determinant and `p : R[X]` is monic of degree `n`,
then the closed-loop matrix `A - vecMulVec b (ackermannFeedback A b p)` has characteristic
polynomial `p`. -/
theorem charpoly_sub_vecMulVec_ackermannFeedback {A : Matrix (Fin n) (Fin n) R} {b : Fin n → R}
    {p : R[X]} (hdet : IsUnit (singleInputReachabilityMatrix A b).det)
    (hp_monic : p.Monic) (hp_deg : p.natDegree = n) :
    (A - vecMulVec b (ackermannFeedback A b p)).charpoly = p := by
  cases n with
  | zero =>
    rw [Polynomial.eq_one_of_monic_natDegree_zero hp_monic hp_deg, Matrix.charpoly_isEmpty]
  | succ m =>
    let Rmat := singleInputReachabilityMatrix A b
    let qT : Fin (m + 1) → R := Pi.single (Fin.last m) (1 : R) ᵥ* Rmat⁻¹
    have hqT_pow (t : Fin (m + 1)) :
        qT ⬝ᵥ (A ^ (t : ℕ) *ᵥ b) = if t = Fin.last m then 1 else 0 := by
      have hvec : qT ᵥ* Rmat = Pi.single (Fin.last m) (1 : R) := by
        dsimp only [qT]
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul Rmat hdet, Matrix.vecMul_one]
      have ht := congrFun hvec t
      have hcol : (qT ᵥ* Rmat) t = qT ⬝ᵥ (A ^ (t : ℕ) *ᵥ b) := by
        simp [Matrix.vecMul, dotProduct, Rmat, singleInputReachabilityMatrix_apply]
      rw [← hcol, ht, Pi.single_apply]
    let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j ↦ (qT ᵥ* A ^ (i : ℕ)) j
    have hQR (i j : Fin (m + 1)) (hij : i.val + j.val ≤ m) :
        (Q * Rmat) i j = if i.val + j.val = m then 1 else 0 := by
      have hmul : (Q * Rmat) i j = qT ⬝ᵥ (A ^ (i.val + j.val) *ᵥ b) := by
        calc
          (Q * Rmat) i j = ∑ k : Fin (m + 1), (qT ᵥ* A ^ i.val) k * (A ^ j.val *ᵥ b) k := by
            simp [Q, Rmat, Matrix.mul_apply, singleInputReachabilityMatrix_apply]
          _ = (qT ᵥ* A ^ i.val) ⬝ᵥ (A ^ j.val *ᵥ b) := rfl
          _ = qT ⬝ᵥ (A ^ i.val *ᵥ (A ^ j.val *ᵥ b)) :=
            (Matrix.dotProduct_mulVec qT (A ^ i.val) (A ^ j.val *ᵥ b)).symm
          _ = qT ⬝ᵥ (A ^ (i.val + j.val) *ᵥ b) := by
            rw [Matrix.mulVec_mulVec, ← pow_add]
      rw [hmul, show i.val + j.val = (⟨i.val + j.val, by omega⟩ : Fin (m + 1)).val from rfl,
        hqT_pow ⟨i.val + j.val, by omega⟩]
      simp [Fin.ext_iff]
    let T : Matrix (Fin (m + 1)) (Fin (m + 1)) R := (Q * Rmat).submatrix id Fin.revPerm
    have hT_low : T.IsLowerTriangular := fun i j hij ↦ by
      have hij_val : i.val < j.val := hij
      have hsum : i.val + (Fin.rev j).val ≤ m := by simp only [Fin.val_rev]; omega
      have hne : i.val + (Fin.rev j).val ≠ m := by simp only [Fin.val_rev]; omega
      change (Q * Rmat) i (Fin.rev j) = 0
      rw [hQR i (Fin.rev j) hsum, ite_eq_right_iff]
      exact fun h ↦ absurd h hne
    have hT_diag (i : Fin (m + 1)) : T i i = 1 := by
      have hsum : i.val + (Fin.rev i).val = m := by simp only [Fin.val_rev]; omega
      change (Q * Rmat) i (Fin.rev i) = 1
      rw [hQR i (Fin.rev i) hsum.le, ite_eq_left_iff]
      exact fun h ↦ absurd hsum h
    have hT_det : T.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular T hT_low]
      simp [hT_diag]
    have hQdet : IsUnit Q.det := by
      have hperm : (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1))) : R) *
          (Q.det * Rmat.det) = 1 := by
        rw [← Matrix.det_mul, ← Matrix.det_permute', ← hT_det]
      exact isUnit_iff_exists_inv.mpr
        ⟨(Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1))) : R) * Rmat.det,
          by linear_combination hperm⟩
    let c : Fin (m + 1) → R := fun j ↦ p.coeff (Fin.rev j).val
    have hQb (i : Fin (m + 1)) : (Q *ᵥ b) i = if i = Fin.last m then 1 else 0 := by
      have hmul : (Q *ᵥ b) i = qT ⬝ᵥ (A ^ i.val *ᵥ b) := by
        calc
          (Q *ᵥ b) i = (qT ᵥ* A ^ i.val) ⬝ᵥ b := by simp [Q, Matrix.mulVec, dotProduct]
          _ = qT ⬝ᵥ (A ^ i.val *ᵥ b) := (Matrix.dotProduct_mulVec qT (A ^ i.val) b).symm
      rw [hmul, hqT_pow i]
    have hconj : Q * (A - vecMulVec b (ackermannFeedback A b p)) = kostantCompanion c * Q := by
      rw [Matrix.mul_sub, Matrix.mul_vecMulVec]
      ext i j
      rw [Matrix.sub_apply, Matrix.vecMulVec_apply, hQb i]
      rw [show (Q * A) i j = (qT ᵥ* A ^ (i.val + 1)) j from by
        calc
          (Q * A) i j = ((qT ᵥ* A ^ i.val) ᵥ* A) j := by
            simp [Q, Matrix.mul_apply, Matrix.vecMul, dotProduct]
          _ = (qT ᵥ* (A ^ i.val * A)) j := by rw [Matrix.vecMul_vecMul]
          _ = (qT ᵥ* A ^ (i.val + 1)) j := by rw [pow_succ]]
      by_cases hi : i = Fin.last m
      · subst hi
        simp only [↓reduceIte, one_mul, ackermannFeedback_succ]
        change (qT ᵥ* A ^ (m + 1)) j - (qT ᵥ* Polynomial.aeval A p) j =
          (kostantCompanion c * Q) (Fin.last m) j
        rw [← Pi.sub_apply, ← Matrix.vecMul_sub, aeval_eq_pow_add_sum_fin A hp_monic hp_deg,
          sub_add_eq_sub_sub, sub_self, zero_sub, Matrix.vecMul_neg, Pi.neg_apply,
          Matrix.mul_apply]
        simp only [kostantCompanion_apply_last, neg_mul, Finset.sum_neg_distrib]
        congr 1
        simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Q,
          Matrix.of_apply, c, Fin.rev_rev, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      · have hi_val : i.val < m :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun h ↦ hi (Fin.ext h)
        simp only [hi, ↓reduceIte, zero_mul, sub_zero]
        obtain ⟨i₀, rfl⟩ : ∃ i₀ : Fin m, i = i₀.castSucc := ⟨⟨i.val, hi_val⟩, Fin.ext rfl⟩
        rw [Matrix.mul_apply, Fintype.sum_eq_single i₀.succ]
        · rw [show i₀.castSucc.val + 1 = i₀.succ.val from rfl,
            kostantCompanion_apply_castSucc_succ, one_mul]
          rfl
        · intro k hk
          rw [kostantCompanion_apply_of_val_succ_lt c (by simp) (by
            intro heq
            exact hk (Fin.ext (by simpa [Fin.val_castSucc, Fin.val_succ] using heq.symm))),
            zero_mul]
    rw [charpoly_eq_of_isUnit_det_mul_eq_mul hQdet hconj, charpoly_kostantCompanion c]
    have hc_eq (k : Fin (m + 1)) : c (Fin.rev k) = p.coeff k.val := by
      dsimp only [c]
      rw [Fin.rev_rev]
    simp_rw [hc_eq]
    exact (monic_natDegree_eq_sum_fin hp_monic hp_deg).symm

/-- **Ackermann pole-placement theorem (`+ (-ackermannFeedback)` sign convention).** Over any
commutative ring `R`, if `singleInputReachabilityMatrix A b` has unit determinant and `p : R[X]`
is monic of degree `n`, then `(A + vecMulVec b (-ackermannFeedback A b p)).charpoly = p`. -/
theorem charpoly_add_vecMulVec_neg_ackermannFeedback {A : Matrix (Fin n) (Fin n) R} {b : Fin n → R}
    {p : R[X]} (hdet : IsUnit (singleInputReachabilityMatrix A b).det)
    (hp_monic : p.Monic) (hp_deg : p.natDegree = n) :
    (A + vecMulVec b (-ackermannFeedback A b p)).charpoly = p := by
  rw [vecMulVec_neg, ← sub_eq_add_neg]
  exact charpoly_sub_vecMulVec_ackermannFeedback hdet hp_monic hp_deg

section FieldForm

variable {K : Type*} [Field K]

/-- **Ackermann pole-placement theorem over a field.** If `(A, replicateCol (Fin 1) b)` is
controllable over a field `K` and `p : K[X]` is monic of degree `n`, then
`(A - vecMulVec b (ackermannFeedback A b p)).charpoly = p`. -/
theorem charpoly_sub_vecMulVec_ackermannFeedback_of_isControllable
    {A : Matrix (Fin n) (Fin n) K} {b : Fin n → K} {p : K[X]}
    (hctrl : IsControllable A (replicateCol (Fin 1) b)) (hp_monic : p.Monic)
    (hp_deg : p.natDegree = n) :
    (A - vecMulVec b (ackermannFeedback A b p)).charpoly = p :=
  charpoly_sub_vecMulVec_ackermannFeedback
    ((isUnit_det_singleInputReachabilityMatrix_iff_isControllable A b).mpr hctrl)
    hp_monic hp_deg

/-- **Ackermann pole-placement theorem over a field (`+ (-ackermannFeedback)` form).** If
`(A, replicateCol (Fin 1) b)` is controllable over a field `K` and `p : K[X]` is monic of degree
`n`, then `(A + vecMulVec b (-ackermannFeedback A b p)).charpoly = p`. -/
theorem charpoly_add_vecMulVec_neg_ackermannFeedback_of_isControllable
    {A : Matrix (Fin n) (Fin n) K} {b : Fin n → K} {p : K[X]}
    (hctrl : IsControllable A (replicateCol (Fin 1) b)) (hp_monic : p.Monic)
    (hp_deg : p.natDegree = n) :
    (A + vecMulVec b (-ackermannFeedback A b p)).charpoly = p :=
  charpoly_add_vecMulVec_neg_ackermannFeedback
    ((isUnit_det_singleInputReachabilityMatrix_iff_isControllable A b).mpr hctrl)
    hp_monic hp_deg

end FieldForm

end AckermannPolePlacement

/-! ### 3. Continuous matrix inversion, moving-basis coordinates, and continuous feedback -/

section Continuity

/-- **Continuous matrix inversion**: if `T : P → Matrix m m 𝕜` is continuous into
square matrices over a topological field `𝕜` and `(T θ).det ≠ 0` everywhere, then `θ ↦ (T θ)⁻¹`
is continuous. -/
theorem continuous_inv_of_det_ne_zero {P 𝕜 m : Type*} [TopologicalSpace P] [Field 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜] [Fintype m] [DecidableEq m]
    {T : P → Matrix m m 𝕜} (hT : Continuous T) (hdet : ∀ θ, (T θ).det ≠ 0) :
    Continuous fun θ ↦ (T θ)⁻¹ := by
  have hinv : (fun θ ↦ (T θ)⁻¹) = fun θ ↦ (T θ).det⁻¹ • (T θ).adjugate := by
    funext θ
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv]
  exact (hT.matrix_det.inv₀ hdet).smul hT.matrix_adjugate

private lemma mulVec_eq_sum_col {m n R : Type*} [Fintype n] [CommSemiring R]
    (M : Matrix m n R) (x : n → R) : M *ᵥ x = ∑ j : n, x j • M.col j := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- **Continuous linear solve and moving-basis coordinates**: if `T : P → Matrix m m 𝕜`
is continuous with `(T θ).det ≠ 0` everywhere and `v : P → m → 𝕜` is continuous, then
`α θ := (T θ)⁻¹ *ᵥ v θ` is continuous, satisfies `T θ *ᵥ α θ = v θ` and
`∑ j, α θ j • (T θ).col j = v θ`, and is the unique pointwise solution. -/
theorem continuous_solve_of_det_ne_zero {P 𝕜 m : Type*} [TopologicalSpace P] [Field 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜] [Fintype m] [DecidableEq m]
    {T : P → Matrix m m 𝕜} {v : P → m → 𝕜} (hT : Continuous T) (hv : Continuous v)
    (hdet : ∀ θ, (T θ).det ≠ 0) :
    Continuous (fun θ ↦ (T θ)⁻¹ *ᵥ v θ) ∧
      (∀ θ, T θ *ᵥ ((T θ)⁻¹ *ᵥ v θ) = v θ) ∧
      (∀ θ, ∑ j : m, ((T θ)⁻¹ *ᵥ v θ) j • (T θ).col j = v θ) ∧
      (∀ θ (β : m → 𝕜), T θ *ᵥ β = v θ → β = (T θ)⁻¹ *ᵥ v θ) := by
  have hinv : Continuous fun θ ↦ (T θ)⁻¹ := continuous_inv_of_det_ne_zero hT hdet
  have hsol : ∀ θ, T θ *ᵥ ((T θ)⁻¹ *ᵥ v θ) = v θ := fun θ ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((hdet θ).isUnit), Matrix.one_mulVec]
  refine ⟨hinv.matrix_mulVec hv, hsol, fun θ ↦ ?_, fun θ β hβ ↦ ?_⟩
  · rw [← mulVec_eq_sum_col, hsol θ]
  · calc
      β = (1 : Matrix m m 𝕜) *ᵥ β := (Matrix.one_mulVec β).symm
      _ = ((T θ)⁻¹ * T θ) *ᵥ β := by rw [Matrix.nonsing_inv_mul _ ((hdet θ).isUnit)]
      _ = (T θ)⁻¹ *ᵥ (T θ *ᵥ β) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (T θ)⁻¹ *ᵥ v θ := by rw [hβ]

/-- Existence and uniqueness of continuous coordinates `α : P → m → 𝕜` expanding a continuous
vector family `v : P → m → 𝕜` in the moving column basis `(T θ).col` when `T` is continuous and
everywhere nonsingular. -/
theorem existsUnique_continuous_basis_coords_of_det_ne_zero {P 𝕜 m : Type*} [TopologicalSpace P]
    [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜] [Fintype m]
    [DecidableEq m] {T : P → Matrix m m 𝕜} {v : P → m → 𝕜} (hT : Continuous T) (hv : Continuous v)
    (hdet : ∀ θ, (T θ).det ≠ 0) :
    ∃! α : P → m → 𝕜, Continuous α ∧ ∀ θ, ∑ j : m, α θ j • (T θ).col j = v θ := by
  obtain ⟨hcont, -, hsum, huniq⟩ := continuous_solve_of_det_ne_zero hT hv hdet
  refine ⟨fun θ ↦ (T θ)⁻¹ *ᵥ v θ, ⟨hcont, hsum⟩, fun β ⟨_, hβ⟩ ↦ funext fun θ ↦ ?_⟩
  exact huniq θ (β θ) (by rw [mulVec_eq_sum_col, hβ θ])

/-- Continuity of parameter-dependent matrix polynomial evaluation
`θ ↦ Polynomial.aeval (A θ) (p θ)` when `A` is continuous, `(p θ).natDegree ≤ d` for all `θ`,
and every coefficient `i ≤ d` of `p` depends continuously on `θ`. -/
theorem continuous_aeval_of_continuous {P R m : Type*} [TopologicalSpace P] [CommSemiring R]
    [TopologicalSpace R] [IsTopologicalSemiring R] [Fintype m] [DecidableEq m] {d : ℕ}
    {A : P → Matrix m m R} {p : P → R[X]} (hA : Continuous A)
    (hp_deg : ∀ θ, (p θ).natDegree ≤ d)
    (hp_coeff : ∀ i ≤ d, Continuous fun θ ↦ (p θ).coeff i) :
    Continuous fun θ ↦ Polynomial.aeval (A θ) (p θ) := by
  have heq : (fun θ ↦ Polynomial.aeval (A θ) (p θ)) =
      fun θ ↦ ∑ i ∈ Finset.range (d + 1), (p θ).coeff i • A θ ^ i := by
    funext θ
    exact Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (hp_deg θ)) (A θ)
  rw [heq]
  refine continuous_finsetSum _ fun i hi ↦ ?_
  exact (hp_coeff i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).smul (hA.pow i)

/-- Continuity of every polynomial coefficient of a finite product `∏ i ∈ s, (X - C (r θ i))` of
continuous linear factors. -/
theorem continuous_coeff_prod_X_sub_C {P R ι : Type*} [TopologicalSpace P] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (s : Finset ι) {r : P → ι → R}
    (hr : ∀ i ∈ s, Continuous fun θ ↦ r θ i) (k : ℕ) :
    Continuous fun θ ↦ (∏ i ∈ s, (Polynomial.X - Polynomial.C (r θ i))).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp [continuous_const]
  | @insert a s ha ih =>
    have hra : Continuous fun θ ↦ r θ a := hr a (Finset.mem_insert_self a s)
    have hrs : ∀ i ∈ s, Continuous fun θ ↦ r θ i := fun i hi ↦
      hr i (Finset.mem_insert_of_mem hi)
    have hmul :
        (fun θ ↦ (∏ i ∈ insert a s, (Polynomial.X - Polynomial.C (r θ i))).coeff k) =
          fun θ ↦ ∑ ij ∈ Finset.antidiagonal k,
            (Polynomial.X - Polynomial.C (r θ a)).coeff ij.1 *
              (∏ i ∈ s, (Polynomial.X - Polynomial.C (r θ i))).coeff ij.2 := by
      funext θ
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [hmul]
    refine continuous_finsetSum _ fun ij _ ↦ ?_
    have hlin : Continuous fun θ ↦ (Polynomial.X - Polynomial.C (r θ a)).coeff ij.1 := by
      cases ij.1 with
      | zero => simpa using hra.neg
      | succ d => simp [Polynomial.coeff_X, continuous_const]
    exact hlin.mul (ih hrs ij.2)

/-- Continuity of `θ ↦ singleInputReachabilityMatrix (A θ) (b θ)` for continuous `(A, b)`. -/
theorem continuous_singleInputReachabilityMatrix {P R : Type*} [TopologicalSpace P] [Semiring R]
    [TopologicalSpace R] [IsTopologicalSemiring R] {n : ℕ} {A : P → Matrix (Fin n) (Fin n) R}
    {b : P → Fin n → R} (hA : Continuous A) (hb : Continuous b) :
    Continuous fun θ ↦ singleInputReachabilityMatrix (A θ) (b θ) := by
  refine continuous_matrix fun i t ↦ ?_
  exact (continuous_apply i).comp ((hA.pow (t : ℕ)).matrix_mulVec hb)

/-- Continuity of `θ ↦ ackermannFeedback (A θ) (b θ) (p θ)` when `(A, b)` is continuous,
`singleInputReachabilityMatrix (A θ) (b θ)` is everywhere nonsingular, and `p θ` has bounded
degree with continuous coefficients. -/
theorem continuous_ackermannFeedback_of_det_ne_zero {P 𝕜 : Type*} [TopologicalSpace P] [Field 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜] {n d : ℕ}
    {A : P → Matrix (Fin n) (Fin n) 𝕜} {b : P → Fin n → 𝕜} {p : P → 𝕜[X]}
    (hA : Continuous A) (hb : Continuous b) (hp_deg : ∀ θ, (p θ).natDegree ≤ d)
    (hp_coeff : ∀ i ≤ d, Continuous fun θ ↦ (p θ).coeff i)
    (hdet : ∀ θ, (singleInputReachabilityMatrix (A θ) (b θ)).det ≠ 0) :
    Continuous fun θ ↦ ackermannFeedback (A θ) (b θ) (p θ) := by
  cases n with
  | zero =>
    simp only [ackermannFeedback_zero]
    exact continuous_const
  | succ m =>
    simp only [ackermannFeedback_succ]
    have hRcont := continuous_singleInputReachabilityMatrix hA hb
    have hRinv := continuous_inv_of_det_ne_zero hRcont hdet
    have hqcont :=
      (continuous_const (y := Pi.single (Fin.last m) (1 : 𝕜))).matrix_vecMul hRinv
    have haeval := continuous_aeval_of_continuous hA hp_deg hp_coeff
    exact hqcont.matrix_vecMul haeval

/-- **Continuity of Ackermann state feedback under pointwise controllability.** If `A`, `b`, and
the coefficients (up to `d`) of a bounded-degree polynomial family `p` are continuous, and
`(A θ, replicateCol (Fin 1) (b θ))` is controllable for every `θ`, then
`θ ↦ ackermannFeedback (A θ) (b θ) (p θ)` is continuous. -/
theorem continuous_ackermannFeedback {P 𝕜 : Type*} [TopologicalSpace P] [Field 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜] {n d : ℕ}
    {A : P → Matrix (Fin n) (Fin n) 𝕜} {b : P → Fin n → 𝕜} {p : P → 𝕜[X]}
    (hA : Continuous A) (hb : Continuous b) (hp_deg : ∀ θ, (p θ).natDegree ≤ d)
    (hp_coeff : ∀ i ≤ d, Continuous fun θ ↦ (p θ).coeff i)
    (hctrl : ∀ θ, IsControllable (A θ) (replicateCol (Fin 1) (b θ))) :
    Continuous fun θ ↦ ackermannFeedback (A θ) (b θ) (p θ) :=
  continuous_ackermannFeedback_of_det_ne_zero hA hb hp_deg hp_coeff fun θ ↦
    (det_singleInputReachabilityMatrix_ne_zero_iff_isControllable (A θ) (b θ)).mpr (hctrl θ)

end Continuity

/-! ### 4. Nontrivial `Fin 2` witnesses and sharpness -/

section Witnesses

/-- Concrete `Fin 2` controllable shift system `(A, b)` over `ℚ` assigning characteristic
polynomial `(X - C 2) * (X - C 5)` via `Matrix.ackermannFeedback`, with explicit feedback vector
`![10, -7]`. -/
theorem ackermannFeedback_shift_fin_two_rat :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (b : Fin 2 → ℚ),
      IsControllable A (replicateCol (Fin 1) b) ∧
      ackermannFeedback A b ((Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 5)) =
        ![10, -7] ∧
      (A - vecMulVec b
        (ackermannFeedback A b
          ((Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 5)))).charpoly =
        (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 5) := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let b : Fin 2 → ℚ := Pi.single 1 1
  let p : ℚ[X] := (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 5)
  have hdet : (singleInputReachabilityMatrix A b).det = -1 := by
    rw [Matrix.det_fin_two]
    simp [singleInputReachabilityMatrix_apply, A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hctrl : IsControllable A (replicateCol (Fin 1) b) :=
    (det_singleInputReachabilityMatrix_ne_zero_iff_isControllable A b).mp (by rw [hdet]; norm_num)
  have hp_eq : p = Polynomial.X ^ 2 - Polynomial.C 7 * Polynomial.X + Polynomial.C 10 := by
    dsimp [p]
    rw [show (7 : ℚ) = 2 + 5 from by norm_num, show (10 : ℚ) = 2 * 5 from by norm_num,
      map_add, map_mul]
    ring
  have hp_monic : p.Monic := by
    dsimp [p]
    exact (Polynomial.monic_X_sub_C 2).mul (Polynomial.monic_X_sub_C 5)
  have hp_deg : p.natDegree = 2 := by
    rw [hp_eq]
    compute_degree!
  have hchar : (A - vecMulVec b (ackermannFeedback A b p)).charpoly = p :=
    charpoly_sub_vecMulVec_ackermannFeedback_of_isControllable hctrl hp_monic hp_deg
  have hRinv : (singleInputReachabilityMatrix A b)⁻¹ = singleInputReachabilityMatrix A b := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, singleInputReachabilityMatrix_apply, A, b,
        Matrix.mulVec, dotProduct]
  have hfb : ackermannFeedback A b p = ![10, -7] := by
    rw [ackermannFeedback_succ, hRinv, hp_eq]
    have hA2 : A ^ 2 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, A]
    have haeval : Polynomial.aeval A p =
        A ^ 2 - (7 : ℚ) • A + (10 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
      rw [hp_eq]
      simp [map_add, map_sub, map_mul, Algebra.smul_def]
    rw [← hp_eq, haeval, hA2]
    ext j
    fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, singleInputReachabilityMatrix_apply, A, b,
        Matrix.mulVec]
  exact ⟨A, b, hctrl, hfb, hchar⟩

/-- Sharpness witness on `Fin 2` over `ℚ`: when controllability fails (`A = 1`, `b = ![0, 1]`),
every closed-loop matrix `A - vecMulVec b f` retains `1` as an eigenvalue, so no state feedback
can assign any polynomial `p` with `p.eval 1 ≠ 0` (in particular `(X - C 2) * (X - C 5)`). -/
theorem not_exists_feedback_charpoly_of_uncontrollable :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (b : Fin 2 → ℚ),
      ¬ IsControllable A (replicateCol (Fin 1) b) ∧
      (∀ p : ℚ[X], p.eval 1 ≠ 0 → ¬ ∃ f : Fin 2 → ℚ, (A - vecMulVec b f).charpoly = p) ∧
      ¬ ∃ f : Fin 2 → ℚ,
        (A - vecMulVec b f).charpoly =
          (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 5) := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := 1
  let b : Fin 2 → ℚ := Pi.single 1 1
  have hdet0 : (singleInputReachabilityMatrix A b).det = 0 := by
    rw [Matrix.det_fin_two]
    simp [singleInputReachabilityMatrix_apply, A, b]
  have hnctrl : ¬ IsControllable A (replicateCol (Fin 1) b) := by
    rw [← det_singleInputReachabilityMatrix_ne_zero_iff_isControllable, hdet0]
    exact not_not.mpr rfl
  have hfor : ∀ p : ℚ[X], p.eval 1 ≠ 0 →
      ¬ ∃ f : Fin 2 → ℚ, (A - vecMulVec b f).charpoly = p := by
    rintro p hp ⟨f, rfl⟩
    apply hp
    rw [Matrix.eval_charpoly]
    have hrow0 : ∀ j : Fin 2, (Matrix.scalar (Fin 2) (1 : ℚ) - (A - vecMulVec b f)) 0 j = 0 := by
      intro j
      fin_cases j <;> simp [A, b, vecMulVec_apply]
    exact Matrix.det_eq_zero_of_row_eq_zero 0 hrow0
  refine ⟨A, b, hnctrl, hfor, hfor _ ?_⟩
  simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  norm_num

/-- Non-vacuity witness on `ℝ` for `Matrix.continuous_ackermannFeedback` and
`Matrix.charpoly_sub_vecMulVec_ackermannFeedback_of_isControllable` on a continuous
parameter-varying `Fin 2` family `A θ = [[0, 1], [θ, 0]]`, `b θ = ![0, 1]`, and
`p θ = (X - C (θ + 2)) * (X - C (θ + 5))`. -/
theorem continuous_ackermannFeedback_fin_two_real_witness :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun θ ↦
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then θ else 0
    let b : ℝ → Fin 2 → ℝ := fun _ ↦ Pi.single 1 1
    let p : ℝ → ℝ[X] := fun θ ↦
      (Polynomial.X - Polynomial.C (θ + 2)) * (Polynomial.X - Polynomial.C (θ + 5))
    Continuous (fun θ ↦ ackermannFeedback (A θ) (b θ) (p θ)) ∧
      (∀ θ, IsControllable (A θ) (replicateCol (Fin 1) (b θ))) ∧
      (∀ θ, (A θ - vecMulVec (b θ) (ackermannFeedback (A θ) (b θ) (p θ))).charpoly = p θ) := by
  intro A b p
  have hA : Continuous A := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp [A]
    · exact (continuous_const (y := (0 : ℝ))).congr fun _ ↦ by simp
    · exact (continuous_const (y := (1 : ℝ))).congr fun _ ↦ by simp
    · exact continuous_id.congr fun _ ↦ by simp
    · exact (continuous_const (y := (0 : ℝ))).congr fun _ ↦ by simp
  have hb : Continuous b := continuous_const
  have hp_eq (θ : ℝ) :
      p θ = Polynomial.X ^ 2 - Polynomial.C (2 * θ + 7) * Polynomial.X +
        Polynomial.C ((θ + 2) * (θ + 5)) := by
    dsimp [p]
    rw [show 2 * θ + 7 = (θ + 2) + (θ + 5) from by ring]
    simp only [map_add, map_mul]
    ring
  have hp_monic (θ : ℝ) : (p θ).Monic :=
    (Polynomial.monic_X_sub_C (θ + 2)).mul (Polynomial.monic_X_sub_C (θ + 5))
  have hp_deg (θ : ℝ) : (p θ).natDegree = 2 := by
    rw [hp_eq θ]
    compute_degree!
  have hp_coeff (i : ℕ) : i ≤ 2 → Continuous fun θ ↦ (p θ).coeff i := by
    intro _
    have hprod : (fun θ ↦ (p θ).coeff i) =
        fun θ ↦ (∏ k : Fin 2,
          (Polynomial.X - Polynomial.C (if k = 0 then θ + 2 else θ + 5))).coeff i := by
      funext θ
      simp [p, Fin.prod_univ_two]
    rw [hprod]
    refine continuous_coeff_prod_X_sub_C Finset.univ (fun k _ ↦ ?_) i
    fin_cases k <;> dsimp <;> fun_prop
  have hctrl (θ : ℝ) : IsControllable (A θ) (replicateCol (Fin 1) (b θ)) := by
    rw [← det_singleInputReachabilityMatrix_ne_zero_iff_isControllable, Matrix.det_fin_two]
    simp [singleInputReachabilityMatrix_apply, A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨continuous_ackermannFeedback hA hb (fun θ ↦ (hp_deg θ).le) hp_coeff hctrl, hctrl,
    fun θ ↦ charpoly_sub_vecMulVec_ackermannFeedback_of_isControllable
      (hctrl θ) (hp_monic θ) (hp_deg θ)⟩

end Witnesses

end Matrix
