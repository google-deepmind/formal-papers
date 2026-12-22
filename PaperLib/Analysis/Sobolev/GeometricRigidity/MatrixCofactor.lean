module

public import PaperLib.Analysis.Matrix.SpecialOrthogonalDistance
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix Cofactor Estimates, Distance to $\mathrm{SO}(n)$, and $L^2$ Rotation Minimizers

This module develops matrix-analytic estimates for the cofactor map, the Frobenius distance
`Matrix.distSpecialOrthogonal` to $\mathrm{SO}(n)$, and the first-order optimality condition for
$L^2$-closest rotations on finite-measure sets under standard Lean axioms.

## Main declarations

* `PaperLib.GeometricRigidity.cofactor_eq_self_of_mem_specialOrthogonalGroup`: every
  $R \in \mathrm{SO}(n)$ satisfies $\mathrm{cof}(R) = R$.
* `PaperLib.GeometricRigidity.frobenius_norm_eq_sqrt_of_mem_specialOrthogonalGroup`: every
  $R \in \mathrm{SO}(n)$ has Frobenius norm $\sqrt{n}$.
* `PaperLib.GeometricRigidity.frobenius_norm_mul_le`: submultiplicativity of the Frobenius norm on
  real $n \times n$ matrices.
* `PaperLib.GeometricRigidity.exists_lipschitz_cofactor_on_closedBall`: the cofactor map is
  Lipschitz on every closed Frobenius ball.
* `PaperLib.GeometricRigidity.exists_norm_sub_cofactor_le_distSpecialOrthogonal`: linear control of
  $\lVert A - \mathrm{cof}(A) \rVert$ by $\mathrm{dist}(A, \mathrm{SO}(n))$ on bounded sets.
* `PaperLib.GeometricRigidity.distSpecialOrthogonal_sub_le`,
  `PaperLib.GeometricRigidity.norm_sub_one_le_distSpecialOrthogonal_add`,
  `PaperLib.GeometricRigidity.norm_le_two_mul_distSpecialOrthogonal_of_le`,
  `PaperLib.GeometricRigidity.abs_norm_sq_sub_dim_le`,
  `PaperLib.GeometricRigidity.norm_symmPart_le_distSpecialOrthogonal_add_sq`: quantitative Frobenius
  estimates relating $A$, $\lVert A \rVert^2 - n$, and the symmetric part
  $\frac{1}{2}(H + H^{\mathsf{T}})$ to $\mathrm{dist}(\cdot, \mathrm{SO}(n))$.
* `PaperLib.GeometricRigidity.exists_minimizer_specialOrthogonalGroup_setIntegral`: existence of an
  $L^2$-optimal rotation $R_0 \in \mathrm{SO}(n)$ on a finite-measure set together with the
  symmetry of the integral of $R_0^{\mathsf{T}} F - I$.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace PaperLib.GeometricRigidity

/-! ### 1. Algebraic and Frobenius Norm Identities on $\mathrm{SO}(n)$ -/

private theorem mem_orthogonalGroup_real_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ Q * Qᵀ = 1 :=
  Matrix.mem_orthogonalGroup_iff (Fin n) ℝ

private theorem mem_orthogonalGroup_real_iff' {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ Qᵀ * Q = 1 :=
  Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ

private theorem frobenius_norm_sq_eq_sum_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private theorem abs_apply_le_frobenius_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : |A i j| ≤ ‖A‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, frobenius_norm_sq_eq_sum_sq]
  have hinner : A i j ^ 2 ≤ ∑ b : Fin n, A i b ^ 2 :=
    Finset.single_le_sum (fun b _ ↦ sq_nonneg (A i b)) (Finset.mem_univ j)
  have houter : (∑ b : Fin n, A i b ^ 2) ≤ ∑ a : Fin n, ∑ b : Fin n, A a b ^ 2 :=
    Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (A a b))
      (Finset.mem_univ i)
  exact le_trans hinner houter

/-- Every special orthogonal real matrix equals its own cofactor matrix. -/
theorem cofactor_eq_self_of_mem_specialOrthogonalGroup {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    R.cofactor = R := by
  rcases Matrix.mem_specialOrthogonalGroup_iff.mp hR with ⟨hO, hdet⟩
  have hmul : R * Rᵀ = 1 := mem_orthogonalGroup_real_iff.mp hO
  have hT : R.cofactorᵀ = Rᵀ := by
    calc R.cofactorᵀ = R.cofactorᵀ * (R * Rᵀ) := by rw [hmul, Matrix.mul_one]
      _ = (R.cofactorᵀ * R) * Rᵀ := by rw [Matrix.mul_assoc]
      _ = (R.det • (1 : Matrix (Fin n) (Fin n) ℝ)) * Rᵀ := by rw [Matrix.cofactor_transpose_mul]
      _ = Rᵀ := by rw [hdet, one_smul, Matrix.one_mul]
  calc R.cofactor = R.cofactorᵀᵀ := (Matrix.transpose_transpose R.cofactor).symm
    _ = Rᵀᵀ := by rw [hT]
    _ = R := Matrix.transpose_transpose R

/-- Every special orthogonal real `n × n` matrix has Frobenius norm `√n`. -/
theorem frobenius_norm_eq_sqrt_of_mem_specialOrthogonalGroup {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ‖R‖ = √(n : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg R),
    Matrix.frobenius_norm_sq_of_mem_orthogonalGroup (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1]

/-- The Frobenius norm on real `n × n` matrices is submultiplicative. -/
theorem frobenius_norm_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    frobenius_norm_sq_eq_sum_sq]
  have hcs : ∀ i j : Fin n,
      (A * B) i j ^ 2 ≤ (∑ k : Fin n, A i k ^ 2) * (∑ k : Fin n, B k j ^ 2) := by
    intro i j
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ A i k) (fun k ↦ B k j)
  calc ∑ i : Fin n, ∑ j : Fin n, (A * B) i j ^ 2
      ≤ ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, A i k ^ 2) * (∑ k : Fin n, B k j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcs i j
    _ = ∑ i : Fin n, (∑ k : Fin n, A i k ^ 2) * (∑ j : Fin n, ∑ k : Fin n, B k j ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
    _ = (∑ i : Fin n, ∑ k : Fin n, A i k ^ 2) * (∑ j : Fin n, ∑ k : Fin n, B k j ^ 2) := by
        rw [← Finset.sum_mul]
    _ = (∑ i : Fin n, ∑ k : Fin n, A i k ^ 2) * (∑ k : Fin n, ∑ j : Fin n, B k j ^ 2) := by
        congr 1
        exact Finset.sum_comm

/-! ### 2. Local Lipschitz Regularity of the Cofactor Map -/

private theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι)
    {u v : ι → ℝ} {C d : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hu : ∀ k ∈ s, |u k| ≤ C) (hv : ∀ k ∈ s, |v k| ≤ C) (huv : ∀ k ∈ s, |u k - v k| ≤ d) :
    |∏ k ∈ s, u k - ∏ k ∈ s, v k| ≤ (s.card : ℝ) * C ^ (s.card - 1) * d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hsplit : u a * (∏ k ∈ s, u k) - v a * (∏ k ∈ s, v k) =
        (u a - v a) * (∏ k ∈ s, u k) + v a * (∏ k ∈ s, u k - ∏ k ∈ s, v k) := by ring
    have huP : |∏ k ∈ s, u k| ≤ C ^ s.card := by
      rw [Finset.abs_prod]
      calc ∏ k ∈ s, |u k| ≤ ∏ _k ∈ s, C := by
            gcongr with k hk
            exact hu k (Finset.mem_insert_of_mem hk)
        _ = C ^ s.card := by simp
    have hih := ih (fun k hk ↦ hu k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hv k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ huv k (Finset.mem_insert_of_mem hk))
    have hua : |u a - v a| ≤ d := huv a (Finset.mem_insert_self a s)
    have hva : |v a| ≤ C := hv a (Finset.mem_insert_self a s)
    calc |u a * (∏ k ∈ s, u k) - v a * (∏ k ∈ s, v k)|
        ≤ |(u a - v a) * (∏ k ∈ s, u k)| + |v a * (∏ k ∈ s, u k - ∏ k ∈ s, v k)| := by
          rw [hsplit]; exact abs_add_le _ _
      _ = |u a - v a| * |∏ k ∈ s, u k| + |v a| * |∏ k ∈ s, u k - ∏ k ∈ s, v k| := by
          rw [abs_mul, abs_mul]
      _ ≤ d * C ^ s.card + C * ((s.card : ℝ) * C ^ (s.card - 1) * d) := by
          gcongr
      _ = ((s.card + 1 : ℕ) : ℝ) * C ^ (s.card + 1 - 1) * d := by
          cases hcard : s.card with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            rw [pow_succ']
            ring

private theorem cofactor_apply_eq_sum_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    A.cofactor i j = ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℝ) *
        ∏ k : Fin n, if σ k = i then Pi.single j (1 : ℝ) k else A (σ k) k := by
  rw [Matrix.cofactor_apply, Matrix.adjugate_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hk : σ k = i
  · simp [Matrix.updateRow_apply, hk]
  · simp [Matrix.updateRow_apply, hk]

/-- The cofactor map is Lipschitz on every closed Frobenius ball `‖A‖ ≤ M`. -/
theorem exists_lipschitz_cofactor_on_closedBall (n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 < L ∧ ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      ‖A‖ ≤ M → ‖B‖ ≤ M → ‖A.cofactor - B.cofactor‖ ≤ L * ‖A - B‖ := by
  let C : ℝ := max M 1
  have hC : 0 ≤ C := le_trans hM (le_max_left M 1)
  have hMC : M ≤ C := le_max_left M 1
  have h1C : 1 ≤ C := le_max_right M 1
  let Lentry : ℝ := (Nat.factorial n : ℝ) * (n : ℝ) * C ^ (n - 1)
  have hLentry_nonneg : 0 ≤ Lentry := by positivity
  let L : ℝ := (n : ℝ) * Lentry + 1
  refine ⟨L, by positivity, fun A B hA hB ↦ ?_⟩
  have hentry : ∀ i j : Fin n, |A.cofactor i j - B.cofactor i j| ≤ Lentry * ‖A - B‖ := by
    intro i j
    rw [cofactor_apply_eq_sum_perm, cofactor_apply_eq_sum_perm, ← Finset.sum_sub_distrib]
    calc |∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℝ) *
              (∏ k : Fin n, if σ k = i then Pi.single j (1 : ℝ) k else A (σ k) k) -
             (Equiv.Perm.sign σ : ℝ) *
              (∏ k : Fin n, if σ k = i then Pi.single j (1 : ℝ) k else B (σ k) k))|
        ≤ ∑ σ : Equiv.Perm (Fin n),
            |(Equiv.Perm.sign σ : ℝ) *
              (∏ k : Fin n, if σ k = i then Pi.single j (1 : ℝ) k else A (σ k) k) -
             (Equiv.Perm.sign σ : ℝ) *
              (∏ k : Fin n, if σ k = i then Pi.single j (1 : ℝ) k else B (σ k) k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), (n : ℝ) * C ^ (n - 1) * ‖A - B‖ := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          rw [← mul_sub, abs_mul]
          have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, one_mul]
          have hsingle_le : ∀ k : Fin n, |Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) k| ≤ C := by
            intro k
            by_cases hjk : k = j
            · subst hjk; simp [h1C]
            · simp [Pi.single_eq_of_ne hjk, hC]
          have hprod := abs_prod_sub_prod_le (Finset.univ : Finset (Fin n))
            (u := fun k ↦ if σ k = i then Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) k else A (σ k) k)
            (v := fun k ↦ if σ k = i then Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) k else B (σ k) k)
            hC (norm_nonneg (A - B))
            (fun k _ ↦ by
              by_cases hk : σ k = i
              · simp only [hk, ↓reduceIte]; exact hsingle_le k
              · simp only [hk, ↓reduceIte]
                exact le_trans (abs_apply_le_frobenius_norm A (σ k) k) (le_trans hA hMC))
            (fun k _ ↦ by
              by_cases hk : σ k = i
              · simp only [hk, ↓reduceIte]; exact hsingle_le k
              · simp only [hk, ↓reduceIte]
                exact le_trans (abs_apply_le_frobenius_norm B (σ k) k) (le_trans hB hMC))
            (fun k _ ↦ by
              by_cases hk : σ k = i
              · simp [hk, norm_nonneg]
              · simp only [hk, ↓reduceIte]
                exact abs_apply_le_frobenius_norm (A - B) (σ k) k)
          simpa using hprod
      _ = Lentry * ‖A - B‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, Lentry]
          ring
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq]
  have hsq : ∑ i : Fin n, ∑ j : Fin n, (A.cofactor - B.cofactor) i j ^ 2 ≤
      ((n : ℝ) * Lentry * ‖A - B‖) ^ 2 := by
    calc ∑ i : Fin n, ∑ j : Fin n, (A.cofactor - B.cofactor) i j ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (Lentry * ‖A - B‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [Matrix.sub_apply, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
      _ = ((n : ℝ) * Lentry * ‖A - B‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hle : (n : ℝ) * Lentry * ‖A - B‖ ≤ L * ‖A - B‖ := by
    have : (n : ℝ) * Lentry ≤ L := by simp [L]
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  exact le_trans hsq (pow_le_pow_left₀ (by positivity) hle 2)

/-- On every closed Frobenius ball `‖A‖ ≤ M`, `‖A - A.cofactor‖` is linearly controlled by the
Frobenius distance `A.distSpecialOrthogonal` to `SO(n)`. -/
theorem exists_norm_sub_cofactor_le_distSpecialOrthogonal (n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ,
      ‖A‖ ≤ M → ‖A - A.cofactor‖ ≤ C * A.distSpecialOrthogonal := by
  let M' : ℝ := max M (√(n : ℝ))
  have hM' : 0 ≤ M' := le_trans hM (le_max_left _ _)
  obtain ⟨L, hLpos, hL⟩ := exists_lipschitz_cofactor_on_closedBall n hM'
  refine ⟨1 + L, by linarith, fun A hA ↦ ?_⟩
  obtain ⟨R, hR, hAR⟩ := Matrix.exists_mem_specialOrthogonalGroup_norm_sub_eq A
  have hAM' : ‖A‖ ≤ M' := le_trans hA (le_max_left _ _)
  have hRM' : ‖R‖ ≤ M' := by
    rw [frobenius_norm_eq_sqrt_of_mem_specialOrthogonalGroup hR]
    exact le_max_right _ _
  have hRcof : R.cofactor = R := cofactor_eq_self_of_mem_specialOrthogonalGroup hR
  have hsplit : A - A.cofactor = (A - R) - (A.cofactor - R.cofactor) := by
    rw [hRcof]
    abel
  calc ‖A - A.cofactor‖ = ‖(A - R) - (A.cofactor - R.cofactor)‖ := by rw [hsplit]
    _ ≤ ‖A - R‖ + ‖A.cofactor - R.cofactor‖ := norm_sub_le _ _
    _ ≤ ‖A - R‖ + L * ‖A - R‖ := by linarith [hL A R hAM' hRM']
    _ = (1 + L) * A.distSpecialOrthogonal := by rw [hAR]; ring

/-! ### 3. Quantitative Frobenius Bounds for `Matrix.distSpecialOrthogonal` -/

/-- The Frobenius distance to `SO(n)` is `1`-Lipschitz. -/
theorem distSpecialOrthogonal_sub_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    |A.distSpecialOrthogonal - B.distSpecialOrthogonal| ≤ ‖A - B‖ := by
  simpa [Real.dist_eq, dist_eq_norm] using
    Matrix.lipschitzWith_distSpecialOrthogonal.dist_le_mul A B

/-- The distance of `A` to the identity is bounded by `dist(A, SO(n)) + 2√n`. -/
theorem norm_sub_one_le_distSpecialOrthogonal_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A - 1‖ ≤ A.distSpecialOrthogonal + 2 * √(n : ℝ) := by
  obtain ⟨R, hR, hAR⟩ := Matrix.exists_mem_specialOrthogonalGroup_norm_sub_eq A
  have hRnorm : ‖R‖ = √(n : ℝ) := frobenius_norm_eq_sqrt_of_mem_specialOrthogonalGroup hR
  have h1norm : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = √(n : ℝ) :=
    frobenius_norm_eq_sqrt_of_mem_specialOrthogonalGroup (Submonoid.one_mem _)
  have hsplit : A - 1 = (A - R) + (R - 1) := by abel
  calc ‖A - 1‖ = ‖(A - R) + (R - 1)‖ := by rw [hsplit]
    _ ≤ ‖A - R‖ + ‖R - 1‖ := norm_add_le _ _
    _ ≤ ‖A - R‖ + (‖R‖ + ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖) := by linarith [norm_sub_le R 1]
    _ = A.distSpecialOrthogonal + 2 * √(n : ℝ) := by rw [hAR, hRnorm, h1norm]; ring

/-- For matrices with `2√n ≤ ‖A‖`, the Frobenius norm is bounded by `2 * dist(A, SO(n))`. -/
theorem norm_le_two_mul_distSpecialOrthogonal_of_le {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : 2 * √(n : ℝ) ≤ ‖A‖) :
    ‖A‖ ≤ 2 * A.distSpecialOrthogonal := by
  obtain ⟨R, hR, hAR⟩ := Matrix.exists_mem_specialOrthogonalGroup_norm_sub_eq A
  have hRnorm : ‖R‖ = √(n : ℝ) := frobenius_norm_eq_sqrt_of_mem_specialOrthogonalGroup hR
  have htri : ‖A‖ ≤ ‖A - R‖ + ‖R‖ := by
    simpa [sub_add_cancel] using norm_add_le (A - R) R
  linarith

/-- Deviation of `‖A‖ ^ 2` from the dimension `n` is controlled by `dist(A, SO(n))`. -/
theorem abs_norm_sq_sub_dim_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |‖A‖ ^ 2 - (n : ℝ)| ≤ (A.distSpecialOrthogonal + 2 * √(n : ℝ)) * A.distSpecialOrthogonal := by
  obtain ⟨R, hR, hAR⟩ := Matrix.exists_mem_specialOrthogonalGroup_norm_sub_eq A
  have hRsq : ‖R‖ ^ 2 = (n : ℝ) :=
    Matrix.frobenius_norm_sq_of_mem_orthogonalGroup (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  have hRnorm : ‖R‖ = √(n : ℝ) := frobenius_norm_eq_sqrt_of_mem_specialOrthogonalGroup hR
  have hdiff : |‖A‖ - ‖R‖| ≤ A.distSpecialOrthogonal := by
    rw [← hAR]
    exact abs_norm_sub_norm_le A R
  have hsum_nonneg : 0 ≤ ‖A‖ + ‖R‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsum : ‖A‖ + ‖R‖ ≤ A.distSpecialOrthogonal + 2 * √(n : ℝ) := by
    have htri : ‖A‖ ≤ ‖A - R‖ + ‖R‖ := by
      simpa [sub_add_cancel] using norm_add_le (A - R) R
    linarith
  have hfactor : |‖A‖ ^ 2 - (n : ℝ)| = |‖A‖ - ‖R‖| * (‖A‖ + ‖R‖) := by
    rw [← hRsq]
    have hsq : ‖A‖ ^ 2 - ‖R‖ ^ 2 = (‖A‖ - ‖R‖) * (‖A‖ + ‖R‖) := by ring
    rw [hsq, abs_mul, abs_of_nonneg hsum_nonneg]
  rw [hfactor]
  calc |‖A‖ - ‖R‖| * (‖A‖ + ‖R‖)
      ≤ A.distSpecialOrthogonal * (A.distSpecialOrthogonal + 2 * √(n : ℝ)) :=
        mul_le_mul hdiff hsum hsum_nonneg (Matrix.distSpecialOrthogonal_nonneg A)
    _ = (A.distSpecialOrthogonal + 2 * √(n : ℝ)) * A.distSpecialOrthogonal := mul_comm _ _

/-- Linearized symmetric-strain control: the Frobenius norm of `(1 / 2) • (H + Hᵀ)` is bounded by
`dist(1 + H, SO(n)) + 2 * ‖H‖ ^ 2`. -/
theorem norm_symmPart_le_distSpecialOrthogonal_add_sq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    ‖(1 / 2 : ℝ) • (H + Hᵀ)‖ ≤ (1 + H).distSpecialOrthogonal + 2 * ‖H‖ ^ 2 := by
  obtain ⟨R, hR, hHR⟩ := Matrix.exists_mem_specialOrthogonalGroup_norm_sub_eq (1 + H)
  set K : Matrix (Fin n) (Fin n) ℝ := R - 1
  have hR_eq : R = 1 + K := by simp [K]
  have hR_orth : Rᵀ * R = 1 :=
    mem_orthogonalGroup_real_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  have hK_symm : K + Kᵀ = -(Kᵀ * K) := by
    have hexp : (1 + K)ᵀ * (1 + K) = 1 := by simpa [hR_eq] using hR_orth
    have h1 : 1 + K + Kᵀ + Kᵀ * K = 1 := by
      calc 1 + K + Kᵀ + Kᵀ * K
          = (1 + Kᵀ) * (1 + K) := by
              rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
              abel
        _ = (1 + K)ᵀ * (1 + K) := by rw [Matrix.transpose_add, Matrix.transpose_one]
        _ = 1 := hexp
    have hzero : K + Kᵀ + Kᵀ * K = 0 := by
      calc K + Kᵀ + Kᵀ * K = (1 + K + Kᵀ + Kᵀ * K) - 1 := by abel
        _ = 1 - 1 := by rw [h1]
        _ = 0 := sub_self 1
    exact eq_neg_of_add_eq_zero_left hzero
  have hK_symm_norm : ‖K + Kᵀ‖ ≤ ‖K‖ ^ 2 := by
    calc ‖K + Kᵀ‖ = ‖-(Kᵀ * K)‖ := by rw [hK_symm]
      _ = ‖Kᵀ * K‖ := norm_neg _
      _ ≤ ‖Kᵀ‖ * ‖K‖ := frobenius_norm_mul_le Kᵀ K
      _ = ‖K‖ ^ 2 := by rw [Matrix.frobenius_norm_transpose, sq]
  have hHK_eq : H - K = (1 + H) - R := by
    simp only [K]
    abel
  have hHK_norm : ‖H - K‖ = (1 + H).distSpecialOrthogonal := by
    rw [hHK_eq, hHR]
  have hd_le_H : (1 + H).distSpecialOrthogonal ≤ ‖H‖ := by
    have h := Matrix.distSpecialOrthogonal_le_norm_sub (1 + H) (Submonoid.one_mem _)
    simpa [add_sub_cancel_left] using h
  have hK_norm : ‖K‖ ≤ 2 * ‖H‖ := by
    have hsplit : K = H - (H - K) := by abel
    calc ‖K‖ = ‖H - (H - K)‖ := by conv_lhs => rw [hsplit]
      _ ≤ ‖H‖ + ‖H - K‖ := norm_sub_le _ _
      _ = ‖H‖ + (1 + H).distSpecialOrthogonal := by rw [hHK_norm]
      _ ≤ 2 * ‖H‖ := by linarith
  have hK_sq : ‖K‖ ^ 2 ≤ 4 * ‖H‖ ^ 2 := by
    have hsq := mul_le_mul hK_norm hK_norm (norm_nonneg K) (by positivity)
    linarith
  have hdecomp : H + Hᵀ = (H - K) + (H - K)ᵀ + (K + Kᵀ) := by
    rw [Matrix.transpose_sub]
    abel
  have hH_symm_norm : ‖H + Hᵀ‖ ≤ 2 * (1 + H).distSpecialOrthogonal + 4 * ‖H‖ ^ 2 := by
    calc ‖H + Hᵀ‖ = ‖(H - K) + (H - K)ᵀ + (K + Kᵀ)‖ := by rw [hdecomp]
      _ ≤ ‖(H - K) + (H - K)ᵀ‖ + ‖K + Kᵀ‖ := norm_add_le _ _
      _ ≤ ‖H - K‖ + ‖(H - K)ᵀ‖ + ‖K + Kᵀ‖ := by linarith [norm_add_le (H - K) (H - K)ᵀ]
      _ = 2 * ‖H - K‖ + ‖K + Kᵀ‖ := by rw [Matrix.frobenius_norm_transpose]; ring
      _ ≤ 2 * (1 + H).distSpecialOrthogonal + 4 * ‖H‖ ^ 2 := by linarith
  rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  linarith

/-! ### 4. $L^2$-Closest Rotation on a Finite-Measure Set and First-Order Optimality -/

private theorem continuous_frobenius_enorm {n : ℕ} :
    Continuous (eNorm : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞) := by
  have hnorm : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ‖M‖) =
      fun M ↦ √(∑ i : Fin n, ∑ j : Fin n, M i j ^ 2) := by
    funext M
    rw [← Real.sqrt_sq (norm_nonneg M), frobenius_norm_sq_eq_sum_sq]
  have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ‖M‖) := by
    rw [hnorm]
    exact Real.continuous_sqrt.comp (by fun_prop)
  have he : (eNorm : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞) =
      fun M ↦ ENNReal.ofReal ‖M‖ := funext fun M ↦ (ofReal_norm M).symm
  rw [he]
  exact ENNReal.continuous_ofReal.comp hc

private noncomputable local instance instContinuousENormFrobeniusMatrix {n : ℕ} :
    ContinuousENorm (Matrix (Fin n) (Fin n) ℝ) where
  continuous_eNorm := continuous_frobenius_enorm

private noncomputable def frobeniusEntryCLM {n : ℕ} (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact abs_apply_le_frobenius_norm A i j)

private theorem integrable_matrix_entry {n : ℕ} {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {F : E → Matrix (Fin n) (Fin n) ℝ} (hF : Integrable F ν) (i j : Fin n) :
    Integrable (fun x ↦ F x i j) ν :=
  (frobeniusEntryCLM i j).integrable_comp hF

private theorem integral_matrix_entry {n : ℕ} {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {F : E → Matrix (Fin n) (Fin n) ℝ} (hF : Integrable F ν) (i j : Fin n) :
    (∫ x, F x ∂ν) i j = ∫ x, F x i j ∂ν :=
  ((frobeniusEntryCLM i j).integral_comp_comm hF).symm

private theorem exp_skew_mem_specialOrthogonalGroup {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : Wᵀ = -W) (t : ℝ) :
    NormedSpace.exp (t • W) ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_orthogonalGroup_real_iff, ← Matrix.exp_transpose, Matrix.transpose_smul, hW,
      smul_neg, Matrix.exp_mul_exp_neg]
  · rw [Matrix.det_exp, Matrix.trace_smul]
    have htr : W.trace = 0 := by
      have h1 : W.trace = Wᵀ.trace := (Matrix.trace_transpose W).symm
      rw [hW, Matrix.trace_neg] at h1
      linarith
    simp [htr]

private theorem hasDerivAt_inner_exp_smul {n : ℕ} (A W : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ ⟪A, NormedSpace.exp (t • W)⟫_ℝ) ⟪A, W⟫_ℝ 0 := by
  have hfun : (fun t : ℝ ↦ ⟪A, NormedSpace.exp (t • W)⟫_ℝ) =
      fun t ↦ ∑ i : Fin n, ∑ j : Fin n, A i j * (NormedSpace.exp (t • W)) i j := by
    ext t
    exact Matrix.frobenius_real_inner_eq_sum_mul A (NormedSpace.exp (t • W))
  rw [hfun, Matrix.frobenius_real_inner_eq_sum_mul]
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  simpa [NormedSpace.exp_zero] using
    (Matrix.hasDerivAt_exp_smul_apply W i j (0 : ℝ)).const_mul (A i j)

private theorem inner_eq_zero_of_isMaxOn_specialOrthogonalGroup {n : ℕ}
    {A W : Matrix (Fin n) (Fin n) ℝ} (hW : Wᵀ = -W)
    (hmax : ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ⟪A, Q⟫_ℝ ≤ ⟪A, 1⟫_ℝ) :
    ⟪A, W⟫_ℝ = 0 := by
  have hloc : IsLocalMax (fun t : ℝ ↦ ⟪A, NormedSpace.exp (t • W)⟫_ℝ) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simpa [NormedSpace.exp_zero] using hmax _ (exp_skew_mem_specialOrthogonalGroup hW t)
  exact hloc.hasDerivAt_eq_zero (hasDerivAt_inner_exp_smul A W)

private theorem eq_transpose_of_isMaxOn_specialOrthogonalGroup {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hmax : ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ⟪A, Q⟫_ℝ ≤ ⟪A, 1⟫_ℝ)
    (i j : Fin n) : A i j = A j i := by
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j (1 : ℝ) - Matrix.single j i (1 : ℝ)
  have hW : Wᵀ = -W := by
    ext a b
    simp only [W, Matrix.transpose_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.single_apply]
    have h1 : (i = b ∧ j = a) ↔ (j = a ∧ i = b) := and_comm
    have h2 : (j = b ∧ i = a) ↔ (i = a ∧ j = b) := and_comm
    simp only [h1, h2]
    ring
  have hzero : ⟪A, W⟫_ℝ = 0 := inner_eq_zero_of_isMaxOn_specialOrthogonalGroup hW hmax
  have hsingle : ∀ p q : Fin n,
      ∑ a : Fin n, ∑ b : Fin n, A a b * Matrix.single p q (1 : ℝ) a b = A p q := by
    intro p q
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro b _ hb
        simp [hb.symm]
      · simp
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
    · simp
  have hval : ⟪A, W⟫_ℝ = A i j - A j i := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    calc ∑ a : Fin n, ∑ b : Fin n, A a b * W a b
        = ∑ a : Fin n, ∑ b : Fin n,
            (A a b * Matrix.single i j (1 : ℝ) a b - A a b * Matrix.single j i (1 : ℝ) a b) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [W, Matrix.sub_apply, mul_sub]
      _ = (∑ a : Fin n, ∑ b : Fin n, A a b * Matrix.single i j (1 : ℝ) a b) -
          (∑ a : Fin n, ∑ b : Fin n, A a b * Matrix.single j i (1 : ℝ) a b) := by
          simp only [Finset.sum_sub_distrib]
      _ = A i j - A j i := by rw [hsingle i j, hsingle j i]
  linarith

private theorem integrable_finset_sum_aux {ι E : Type*} [MeasurableSpace E] {ν : Measure E}
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_aux {ι E : Type*} [MeasurableSpace E] {ν : Measure E}
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ x, (∑ i ∈ s, f i x) ∂ν = ∑ i ∈ s, ∫ x, f i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private theorem setIntegral_norm_sub_sq_eq {n : ℕ} {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {S : Set E} (hS_fin : μ S < ⊤) {F : E → Matrix (Fin n) (Fin n) ℝ}
    (hF : MemLp F 2 (μ.restrict S)) (R : Matrix (Fin n) (Fin n) ℝ) :
    ∫ x in S, ‖F x - R‖ ^ 2 ∂μ =
      (∫ x in S, ‖F x‖ ^ 2 ∂μ) - 2 * ⟪∫ x in S, F x ∂μ, R⟫_ℝ +
        (μ.real S) * ‖R‖ ^ 2 := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS_fin.ne
  have hF_int : Integrable F (μ.restrict S) := hF.integrable one_le_two
  have hF_sq : Integrable (fun x ↦ ‖F x‖ ^ 2) (μ.restrict S) :=
    hF.integrable_norm_pow (by decide)
  have hinner_eq : (fun x ↦ ⟪F x, R⟫_ℝ) =
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n, F x i j * R i j := by
    ext x
    exact Matrix.frobenius_real_inner_eq_sum_mul (F x) R
  have hinner_int1 : Integrable (fun x ↦ ⟪F x, R⟫_ℝ) (μ.restrict S) := by
    rw [hinner_eq]
    exact integrable_finset_sum_aux _ fun i _ ↦ integrable_finset_sum_aux _ fun j _ ↦
      (integrable_matrix_entry hF_int i j).mul_const (R i j)
  have hinner_int : Integrable (fun x ↦ 2 * ⟪F x, R⟫_ℝ) (μ.restrict S) :=
    hinner_int1.const_mul 2
  have hconst_int : Integrable (fun _ : E ↦ ‖R‖ ^ 2) (μ.restrict S) := integrable_const _
  have hsub_int : Integrable (fun x ↦ ‖F x‖ ^ 2 - 2 * ⟪F x, R⟫_ℝ) (μ.restrict S) :=
    hF_sq.sub hinner_int
  have hpt : (fun x ↦ ‖F x - R‖ ^ 2) =
      fun x ↦ (‖F x‖ ^ 2 - 2 * ⟪F x, R⟫_ℝ) + ‖R‖ ^ 2 := by
    ext x
    rw [norm_sub_sq_real]
  rw [hpt, integral_add hsub_int hconst_int, integral_sub hF_sq hinner_int]
  have hinner_pull : ∫ x in S, 2 * ⟪F x, R⟫_ℝ ∂μ = 2 * ⟪∫ x in S, F x ∂μ, R⟫_ℝ := by
    rw [integral_const_mul]
    congr 1
    rw [hinner_eq, Matrix.frobenius_real_inner_eq_sum_mul,
      integral_finset_sum_aux _ fun i _ ↦ integrable_finset_sum_aux _ fun j _ ↦
        (integrable_matrix_entry hF_int i j).mul_const (R i j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_aux _ fun j _ ↦ (integrable_matrix_entry hF_int i j).mul_const (R i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const, integral_matrix_entry hF_int i j]
  rw [hinner_pull, integral_const]
  simp [Measure.real_def, smul_eq_mul]

/-- Every $L^2$ matrix field on a finite-measure set admits an $L^2$-closest constant rotation
$R_0 \in \mathrm{SO}(n)$, and the integral of $R_0^{\mathsf{T}} F - I$ is symmetric. -/
theorem exists_minimizer_specialOrthogonalGroup_setIntegral {n : ℕ} {E : Type*}
    [MeasurableSpace E] {μ : Measure E} {S : Set E} (hS_fin : μ S < ⊤)
    {F : E → Matrix (Fin n) (Fin n) ℝ} (hF : MemLp F 2 (μ.restrict S)) :
    ∃ R₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      (∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
        ∫ x in S, ‖F x - R₀‖ ^ 2 ∂μ ≤ ∫ x in S, ‖F x - R‖ ^ 2 ∂μ) ∧
      (∀ i j : Fin n,
        ∫ x in S, ((R₀ᵀ * F x - 1) i j - (R₀ᵀ * F x - 1) j i) ∂μ = 0) := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS_fin.ne
  have hF_int : Integrable F (μ.restrict S) := hF.integrable one_le_two
  let J : Matrix (Fin n) (Fin n) ℝ → ℝ := fun R ↦ ∫ x in S, ‖F x - R‖ ^ 2 ∂μ
  let M₀ : Matrix (Fin n) (Fin n) ℝ := ∫ x in S, F x ∂μ
  have hJ_cont : Continuous J := by
    have hJ_eq : J = fun R ↦ (∫ x in S, ‖F x‖ ^ 2 ∂μ) - 2 * ⟪M₀, R⟫_ℝ +
        (μ.real S) * ‖R‖ ^ 2 := by
      ext R
      exact setIntegral_norm_sub_sq_eq hS_fin hF R
    rw [hJ_eq]
    fun_prop
  obtain ⟨R₀, hR₀, hR₀_min⟩ := Matrix.isCompact_specialOrthogonalGroup.exists_isMinOn
    Matrix.nonempty_specialOrthogonalGroup hJ_cont.continuousOn
  refine ⟨R₀, hR₀, fun R hR ↦ hR₀_min hR, fun i j ↦ ?_⟩
  have hmax_M₀ : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ⟪M₀, R⟫_ℝ ≤ ⟪M₀, R₀⟫_ℝ := by
    intro R hR
    have hle : J R₀ ≤ J R := hR₀_min hR
    have h1 := setIntegral_norm_sub_sq_eq hS_fin hF R₀
    have h2 := setIntegral_norm_sub_sq_eq hS_fin hF R
    have hR₀sq : ‖R₀‖ ^ 2 = (n : ℝ) :=
      Matrix.frobenius_norm_sq_of_mem_orthogonalGroup
        (Matrix.mem_specialOrthogonalGroup_iff.mp hR₀).1
    have hRsq : ‖R‖ ^ 2 = (n : ℝ) :=
      Matrix.frobenius_norm_sq_of_mem_orthogonalGroup
        (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
    dsimp only [J] at hle
    rw [h1, h2, hR₀sq, hRsq] at hle
    dsimp only [M₀]
    linarith
  have hmax_A : ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ⟪R₀ᵀ * M₀, Q⟫_ℝ ≤ ⟪R₀ᵀ * M₀, 1⟫_ℝ := by
    intro Q hQ
    have hinner_eq : ∀ P : Matrix (Fin n) (Fin n) ℝ, ⟪R₀ᵀ * M₀, P⟫_ℝ = ⟪M₀, R₀ * P⟫_ℝ := by
      intro P
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hinner_eq Q, hinner_eq 1, Matrix.mul_one]
    exact hmax_M₀ (R₀ * Q) (Submonoid.mul_mem _ hR₀ hQ)
  have hsymm : (R₀ᵀ * M₀) i j = (R₀ᵀ * M₀) j i :=
    eq_transpose_of_isMaxOn_specialOrthogonalGroup hmax_A i j
  have hmul_int : ∀ a b : Fin n,
      Integrable (fun x ↦ (R₀ᵀ * F x) a b) (μ.restrict S) := by
    intro a b
    have hEq : (fun x ↦ (R₀ᵀ * F x) a b) = fun x ↦ ∑ k : Fin n, R₀ᵀ a k * F x k b := by
      ext x
      exact Matrix.mul_apply
    rw [hEq]
    exact integrable_finset_sum_aux _ fun k _ ↦
      (integrable_matrix_entry hF_int k b).const_mul (R₀ᵀ a k)
  have hmul_eval : ∀ a b : Fin n,
      ∫ x in S, (R₀ᵀ * F x) a b ∂μ = (R₀ᵀ * M₀) a b := by
    intro a b
    have hEq : (fun x ↦ (R₀ᵀ * F x) a b) = fun x ↦ ∑ k : Fin n, R₀ᵀ a k * F x k b := by
      ext x
      exact Matrix.mul_apply
    rw [hEq, integral_finset_sum_aux _ fun k _ ↦
        (integrable_matrix_entry hF_int k b).const_mul (R₀ᵀ a k),
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [M₀]
    rw [integral_const_mul, integral_matrix_entry hF_int k b]
  have hpt : (fun x ↦ ((R₀ᵀ * F x - 1) i j - (R₀ᵀ * F x - 1) j i)) =
      fun x ↦ (R₀ᵀ * F x) i j - (R₀ᵀ * F x) j i := by
    ext x
    have hone : (1 : Matrix (Fin n) (Fin n) ℝ) i j = (1 : Matrix (Fin n) (Fin n) ℝ) j i := by
      simp [Matrix.one_apply, eq_comm]
    simp only [Matrix.sub_apply]
    linarith
  rw [hpt, integral_sub (hmul_int i j) (hmul_int j i), hmul_eval i j, hmul_eval j i]
  linarith

end PaperLib.GeometricRigidity
