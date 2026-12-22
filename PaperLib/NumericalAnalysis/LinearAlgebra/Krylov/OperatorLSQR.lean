module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.OperatorGKB
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Operator Bidiagonal Least Squares and the Paige–Saunders LSQR Recurrence

Projected Golub–Kahan bidiagonal least-squares approximations and the Paige–Saunders LSQR Givens
QR update for linear maps `T : X →ₗ[ℝ] Y` between finite-dimensional real inner product spaces,
proved under standard Lean axioms:

1. **Operator Moore–Penrose characterization (`LinearMap.eq_moorePenroseInverse_apply_iff`)**:
   normal-equation and kernel-orthogonality characterization `x = A.moorePenroseInverse y ↔
   A.adjoint (A x - y) = 0 ∧ x ∈ (LinearMap.ker A)ᗮ`.
2. **Bidiagonal least-squares subproblem and exact termination (`LinearMap.gkbBidiag`,
   `LinearMap.gkbCoeff`, `LinearMap.gkbApprox`)**: unconditional forward and adjoint bidiagonal
   expansions, isometric residual reduction, Krylov variational minimization, normal residual
   `‖T.adjoint (T (T.gkbApprox b k) - b)‖ = γ_k δ_k |y_{k-1}|`, and unconditional recovery
   `T.gkbApprox b (T.gkbTerminateStep b) = T.moorePenroseInverse b`.
3. **Paige–Saunders Givens QR update (`LinearMap.lsqrState`, `LinearMap.lsqrIterate`)**: streaming
   QR update matching `T.gkbApprox b k` for all `k ≤ T.gkbTerminateStep b`, exact recovery of
   `T.moorePenroseInverse b` at termination, and a concrete two-step witness on
   `EuclideanSpace ℝ (Fin 2)` separating `T.lsqrIterate b 1 ≠ T.moorePenroseInverse b` prior to
   termination.

## Main declarations

* `LinearMap.eq_moorePenroseInverse_apply_iff`.
* `LinearMap.gkbBidiag`, `LinearMap.gkbCoeff`, `LinearMap.gkbApprox`,
  `LinearMap.apply_sum_gkbV_sub_eq`, `LinearMap.adjoint_sum_gkbU_eq`,
  `LinearMap.norm_apply_sum_gkbV_sub_eq`, `LinearMap.norm_apply_gkbApprox_sub_le`,
  `LinearMap.adjoint_residual_gkbApprox`, `LinearMap.norm_adjoint_residual_gkbApprox`,
  `LinearMap.gkbApprox_gkbTerminateStep`.
* `LinearMap.lsqrState`, `LinearMap.lsqrIterate`,
  `LinearMap.lsqrIterate_eq_gkbApprox_of_gkbGamma_ne_zero`, `LinearMap.lsqrIterate_eq_gkbApprox`,
  `LinearMap.lsqrIterate_gkbTerminateStep`, `LinearMap.exists_gkbTerminateStep_eq_two`.

## References

* Haibo Li, *Krylov iterative methods for linear least squares problems with linear equality
  constraints*, arXiv:2501.01655 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace LinearMap

private lemma sum_eq_add_of_ne {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (a b : ι) (hab : a ≠ b) (f : ι → M) (hf : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : ι, f x = f a + f b := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun x : ι ↦ x = a ∨ x = b)
    fun x _ hx ↦ by by_contra h; push Not at h; exact hx (hf x h.1 h.2)]
  have hp : (Finset.univ : Finset ι).filter (fun x ↦ x = a ∨ x = b) = {a, b} := by ext; simp
  rw [hp, Finset.sum_pair hab]

/-! ### 1. Operator Moore–Penrose inverse characterization -/

section MoorePenroseChar

/-- Normal-equation and kernel-orthogonality characterization of `A.moorePenroseInverse y`. -/
theorem eq_moorePenroseInverse_apply_iff {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (A : E →ₗ[𝕜] F) (y : F) (x : E) :
    x = A.moorePenroseInverse y ↔ A.adjoint (A x - y) = 0 ∧ x ∈ (LinearMap.ker A)ᗮ := by
  have hMP := A.isMoorePenroseInverse_moorePenroseInverse
  have hstat0 : A.adjoint (A (A.moorePenroseInverse y) - y) = 0 := by
    have hcomp : A.adjoint ∘ₗ (A ∘ₗ A.moorePenroseInverse) = A.adjoint := by
      calc A.adjoint ∘ₗ (A ∘ₗ A.moorePenroseInverse)
          = A.adjoint ∘ₗ (A ∘ₗ A.moorePenroseInverse).adjoint := by
              rw [hMP.isSymmetric_comp.adjoint_eq]
        _ = ((A ∘ₗ A.moorePenroseInverse) ∘ₗ A).adjoint := (LinearMap.adjoint_comp _ _).symm
        _ = A.adjoint := by rw [LinearMap.comp_assoc, hMP.comp_comp_self]
    rw [map_sub, sub_eq_zero]; exact LinearMap.congr_fun hcomp y
  have horth0 : A.moorePenroseInverse y ∈ (LinearMap.ker A)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz; rw [LinearMap.mem_ker] at hz
    calc ⟪z, A.moorePenroseInverse y⟫_𝕜
        = ⟪z, (A.moorePenroseInverse ∘ₗ A) (A.moorePenroseInverse y)⟫_𝕜 := by
            rw [comp_apply, hMP.apply_apply_apply']
      _ = ⟪(A.moorePenroseInverse ∘ₗ A) z, A.moorePenroseInverse y⟫_𝕜 :=
            (hMP.isSymmetric_comp' z _).symm
      _ = 0 := by rw [comp_apply, hz, map_zero, inner_zero_left]
  refine ⟨fun hx ↦ hx ▸ ⟨hstat0, horth0⟩, fun ⟨hstat, horth⟩ ↦ ?_⟩
  let d := x - A.moorePenroseInverse y
  have hd_orth : d ∈ (LinearMap.ker A)ᗮ := Submodule.sub_mem _ horth horth0
  have hd_adj : A.adjoint (A d) = 0 := by
    have hsub : A d = (A x - y) - (A (A.moorePenroseInverse y) - y) := by
      simp only [d, map_sub]; abel
    rw [hsub, map_sub, hstat, hstat0, sub_self]
  have hd_ker : d ∈ LinearMap.ker A :=
    LinearMap.mem_ker.mpr (inner_self_eq_zero.mp
      (by rw [← A.adjoint_inner_right, hd_adj, inner_zero_right]))
  exact sub_eq_zero.mp
    (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hd_ker hd_orth))

end MoorePenroseChar

/-! ### 2. Bidiagonal subproblem, normal residual, and exactness at termination -/

section BidiagonalSubproblem

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The `(k + 1) × k` lower bidiagonal matrix `B_k` generated by `k` steps of operator GKB on
`(T, b)`, with main diagonal `γ_0, ..., γ_{k-1}` and subdiagonal `δ_1, ..., δ_k`. -/
noncomputable def gkbBidiag (T : X →ₗ[ℝ] Y) (b : Y) (k : ℕ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  (Matrix.rectUpperBidiag (fun j ↦ T.gkbGamma b j) (fun j ↦ T.gkbDelta b (j + 1)))ᵀ

/-- Definitional formula for `LinearMap.gkbBidiag`. -/
theorem gkbBidiag_def (T : X →ₗ[ℝ] Y) (b : Y) (k : ℕ) :
    T.gkbBidiag b k =
      (Matrix.rectUpperBidiag (fun j ↦ T.gkbGamma b j) (fun j ↦ T.gkbDelta b (j + 1)))ᵀ := by
  rfl

/-- Coordinate vector `y_k = B_k⁺ (δ₀ e₀) : EuclideanSpace ℝ (Fin k)` solving the projected
bidiagonal least-squares subproblem at step `k`. -/
noncomputable def gkbCoeff (T : X →ₗ[ℝ] Y) (b : Y) (k : ℕ) : EuclideanSpace ℝ (Fin k) :=
  (T.gkbBidiag b k).pinv.toEuclideanLin (T.gkbDelta b 0 • EuclideanSpace.single 0 1)

/-- Definitional formula for `LinearMap.gkbCoeff`. -/
theorem gkbCoeff_def (T : X →ₗ[ℝ] Y) (b : Y) (k : ℕ) :
    T.gkbCoeff b k =
      (T.gkbBidiag b k).pinv.toEuclideanLin (T.gkbDelta b 0 • EuclideanSpace.single 0 1) := by rfl

@[simp, grind =] theorem gkbCoeff_zero (T : X →ₗ[ℝ] Y) (b : Y) : T.gkbCoeff b 0 = 0 :=
  Subsingleton.elim _ _

/-- The `k`-th operator GKB least-squares approximation `x_k = ∑_{j < k} (y_k)_j • v_j`. -/
noncomputable def gkbApprox (T : X →ₗ[ℝ] Y) (b : Y) (k : ℕ) : X :=
  ∑ j : Fin k, T.gkbCoeff b k j • T.gkbV b j

/-- Definitional formula for `LinearMap.gkbApprox`. -/
theorem gkbApprox_def (T : X →ₗ[ℝ] Y) (b : Y) (k : ℕ) :
    T.gkbApprox b k = ∑ j : Fin k, T.gkbCoeff b k j • T.gkbV b j := by rfl

@[simp, grind =] theorem gkbApprox_zero (T : X →ₗ[ℝ] Y) (b : Y) : T.gkbApprox b 0 = 0 := by
  simp [gkbApprox_def]

/-- Unconditional forward bidiagonal residual expansion: for every `k : ℕ` and
`y : EuclideanSpace ℝ (Fin k)`, `T (∑_j y_j • v_j) - b` expands along `u_0, ..., u_k` with
coordinates `B_k y - δ₀ e₀`. -/
theorem apply_sum_gkbV_sub_eq (T : X →ₗ[ℝ] Y) (b : Y) {k : ℕ} (y : EuclideanSpace ℝ (Fin k)) :
    T (∑ j : Fin k, y j • T.gkbV b j) - b =
      ∑ i : Fin (k + 1),
        (((T.gkbBidiag b k).toEuclideanLin y -
          T.gkbDelta b 0 • EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) :
          EuclideanSpace ℝ (Fin (k + 1))) i • T.gkbU b i := by
  simp only [PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hrhs0 : (∑ i : Fin (k + 1),
      (T.gkbDelta b 0 • EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) i • T.gkbU b i) = b := by
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [EuclideanSpace.single, hi])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have h0 : (T.gkbDelta b 0 • EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) 0 =
        T.gkbDelta b 0 := by simp [EuclideanSpace.single]
    rw [h0, Fin.val_zero, gkbDelta_zero_smul_gkbU_zero]
  rw [hrhs0]; refine congrArg (· - b) ?_
  have hcol : ∀ j : Fin k, (∑ i : Fin (k + 1),
      (T.gkbBidiag b k i j * y j) • T.gkbU b i) = y j • T (T.gkbV b j) := fun j ↦ by
    rw [sum_eq_add_of_ne j.castSucc j.succ (fun h ↦ by simpa using congrArg Fin.val h) _
      (fun i h1 h2 ↦ by
        rw [gkbBidiag_def, Matrix.transpose_rectUpperBidiag_apply_of_ne _ _ h1 h2, zero_mul,
          zero_smul])]
    simp only [gkbBidiag_def, Matrix.transpose_apply, Matrix.rectUpperBidiag_apply_castSucc,
      Matrix.rectUpperBidiag_apply_succ, Fin.val_castSucc, Fin.val_succ, mul_comm _ (y j),
      mul_smul, ← smul_add]
    rw [add_comm, gkbDelta_succ_smul_gkbU_succ, sub_add_cancel]
  have hsum : (∑ i : Fin (k + 1), ((T.gkbBidiag b k).toEuclideanLin y) i • T.gkbU b i) =
      ∑ j : Fin k, ∑ i : Fin (k + 1), (T.gkbBidiag b k i j * y j) • T.gkbU b i := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.sum_smul]
    exact Finset.sum_comm
  rw [hsum, Finset.sum_congr rfl fun j _ ↦ hcol j, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_smul T (y j) (T.gkbV b j)

/-- Unconditional adjoint bidiagonal expansion of `T.adjoint (∑_{i < k+1} z_i • u_i)`. -/
theorem adjoint_sum_gkbU_eq (T : X →ₗ[ℝ] Y) (b : Y) {k : ℕ}
    (z : EuclideanSpace ℝ (Fin (k + 1))) :
    T.adjoint (∑ i : Fin (k + 1), z i • T.gkbU b i) =
      (∑ j : Fin k, ((T.gkbBidiag b k)ᴴ.toEuclideanLin z) j • T.gkbV b j) +
        (z (Fin.last k) * T.gkbGamma b k) • T.gkbV b k := by
  have hBt : ∀ j : Fin k, ((T.gkbBidiag b k)ᴴ.toEuclideanLin z) j =
      z j.castSucc * T.gkbGamma b j + z j.succ * T.gkbDelta b (j + 1) := fun j ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, star_trivial]
    rw [sum_eq_add_of_ne j.castSucc j.succ (fun h ↦ by simpa using congrArg Fin.val h) _
      (fun i h1 h2 ↦ by
        rw [gkbBidiag_def, Matrix.transpose_rectUpperBidiag_apply_of_ne _ _ h1 h2, zero_mul])]
    simp [gkbBidiag_def, mul_comm]
  have hcs := Fin.sum_univ_castSucc (fun i : Fin (k + 1) ↦ (z i * T.gkbGamma b i) • T.gkbV b i)
  have hss := Fin.sum_univ_succ (fun i : Fin (k + 1) ↦ z i • T.adjoint (T.gkbU b i))
  simp only [Fin.val_castSucc, Fin.val_last] at hcs
  simp only [Fin.val_zero, Fin.val_succ] at hss
  simp only [hBt, add_smul, Finset.sum_add_distrib]
  rw [add_right_comm, ← hcs,
    Fin.sum_univ_succ (fun i : Fin (k + 1) ↦ (z i * T.gkbGamma b i) • T.gkbV b i),
    add_assoc, ← Finset.sum_add_distrib]
  simp only [Fin.val_zero, Fin.val_succ, mul_smul, ← smul_add, gkbGamma_zero_smul_gkbV_zero,
    gkbGamma_succ_smul_gkbV_succ, sub_add_cancel]
  rw [← hss, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul T.adjoint (z i) (T.gkbU b i)

private lemma norm_sum_smul_sq_of_orthonormal {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ι → E} (hv : Orthonormal ℝ v)
    (c : ι → ℝ) : ‖∑ i : ι, c i • v i‖ ^ 2 = ∑ i : ι, c i ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _]
  simp only [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp hv,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← sq]

private lemma gkbBidiag_residual_last (T : X →ₗ[ℝ] Y) (b : Y) {k : ℕ} (hk : 0 < k)
    (y : EuclideanSpace ℝ (Fin k)) :
    (((T.gkbBidiag b k).toEuclideanLin y -
      T.gkbDelta b 0 • EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) :
      EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) =
      T.gkbDelta b k * y ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ := by
  let idx : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
  have hlast_ne : (Fin.last k : Fin (k + 1)) ≠ 0 := Fin.ext_iff.not.mpr (by simp; omega)
  have hr0 : (T.gkbDelta b 0 • EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) (Fin.last k) =
      0 := by simp [EuclideanSpace.single, hlast_ne]
  rw [PiLp.sub_apply, hr0, sub_zero]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single idx
    (fun j _ hj ↦ by
      have h1 : Fin.last k ≠ j.castSucc := Fin.ext_iff.not.mpr (by simp; omega)
      have h2 : Fin.last k ≠ j.succ := fun e ↦ hj (Fin.ext (by
        have := congrArg Fin.val e; dsimp [idx] at this ⊢; omega))
      rw [gkbBidiag_def, Matrix.transpose_rectUpperBidiag_apply_of_ne _ _ h1 h2, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hsucc : Fin.last k = idx.succ := Fin.ext (by dsimp [idx]; omega)
  rw [hsucc, gkbBidiag_def, Matrix.transpose_apply, Matrix.rectUpperBidiag_apply_succ]; dsimp [idx]
  rw [Nat.sub_add_cancel hk]

/-- Isometric residual reduction: prior to breakdown (`∀ i < k, γ_i * δ_i ≠ 0`),
`‖T (∑_j y_j • v_j) - b‖ = ‖B_k y - δ₀ e₀‖` for every `y : EuclideanSpace ℝ (Fin k)` (even if
`δ_k = 0`). -/
theorem norm_apply_sum_gkbV_sub_eq {T : X →ₗ[ℝ] Y} {b : Y} {k : ℕ}
    (hnb : ∀ i < k, T.gkbGamma b i * T.gkbDelta b i ≠ 0) (y : EuclideanSpace ℝ (Fin k)) :
    ‖T (∑ j : Fin k, y j • T.gkbV b j) - b‖ =
      ‖(T.gkbBidiag b k).toEuclideanLin y - T.gkbDelta b 0 • EuclideanSpace.single 0 1‖ := by
  let w : EuclideanSpace ℝ (Fin (k + 1)) :=
    (T.gkbBidiag b k).toEuclideanLin y - T.gkbDelta b 0 • EuclideanSpace.single 0 1
  rw [T.apply_sum_gkbV_sub_eq b y]
  change ‖∑ i : Fin (k + 1), w i • T.gkbU b i‖ = ‖w‖
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rcases ne_or_eq (T.gkbDelta b k) 0 with hδk | hδk
  · have horth : Orthonormal ℝ (fun i : Fin (k + 1) ↦ T.gkbU b i) :=
      orthonormal_gkbU_of_ne_zero
        (fun i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
          (fun hik ↦ right_ne_zero_of_mul (hnb i hik)) (fun e ↦ e ▸ hδk))
        (fun i hi ↦ left_ne_zero_of_mul (hnb i (Nat.lt_of_succ_lt_succ hi)))
    rw [norm_sum_smul_sq_of_orthonormal horth, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hw0 : w = 0 := by
        ext i; fin_cases i
        simp [w, hδk, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      simp [hw0]
    · have hwlast : w (Fin.last k) = 0 := by rw [gkbBidiag_residual_last T b hk y, hδk, zero_mul]
      rw [Fin.sum_univ_castSucc, hwlast, zero_smul, add_zero]
      simp only [Fin.val_castSucc]
      rw [norm_sum_smul_sq_of_orthonormal (orthonormal_gkbU hnb), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_castSucc, hwlast, norm_zero, sq, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq]

/-- Variational optimality of `T.gkbApprox b k`: prior to breakdown, `T.gkbApprox b k` minimizes
`‖T x - b‖` over `Module.End.krylovSubspace (T.adjoint ∘ₗ T) (T.adjoint b) k`. -/
theorem norm_apply_gkbApprox_sub_le {T : X →ₗ[ℝ] Y} {b : Y} {k : ℕ}
    (hnb : ∀ i < k, T.gkbGamma b i * T.gkbDelta b i ≠ 0) {x : X}
    (hx : x ∈ Module.End.krylovSubspace (T.adjoint ∘ₗ T) (T.adjoint b) k) :
    ‖T (T.gkbApprox b k) - b‖ ≤ ‖T x - b‖ := by
  rw [← T.span_gkbV_eq_krylovSubspace hnb, Submodule.mem_span_range_iff_exists_fun] at hx
  rcases hx with ⟨c, rfl⟩
  let y : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 c
  change ‖T (T.gkbApprox b k) - b‖ ≤ ‖T (∑ j : Fin k, y j • T.gkbV b j) - b‖
  rw [gkbApprox_def, T.norm_apply_sum_gkbV_sub_eq hnb, T.norm_apply_sum_gkbV_sub_eq hnb,
    gkbCoeff_def]
  exact Matrix.isLeastSquaresSol_pinv (T.gkbBidiag b k)
    (T.gkbDelta b 0 • EuclideanSpace.single 0 1) y

/-- Exact vector formula for the normal residual `T.adjoint (T (T.gkbApprox b k) - b)` when
`0 < k`. -/
theorem adjoint_residual_gkbApprox (T : X →ₗ[ℝ] Y) (b : Y) {k : ℕ} (hk : 0 < k) :
    T.adjoint (T (T.gkbApprox b k) - b) =
      (T.gkbGamma b k * T.gkbDelta b k * T.gkbCoeff b k ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩) •
        T.gkbV b k := by
  let B := T.gkbBidiag b k
  let r₀ : EuclideanSpace ℝ (Fin (k + 1)) := T.gkbDelta b 0 • EuclideanSpace.single 0 1
  let z : EuclideanSpace ℝ (Fin (k + 1)) := B.toEuclideanLin (T.gkbCoeff b k) - r₀
  have hBtz : Bᴴ.toEuclideanLin z = 0 := by
    simp only [z, B, r₀, gkbCoeff_def, map_sub, Matrix.toEuclideanLin,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc,
      Matrix.conjTranspose_mul_self_mul_pinv, sub_self]
  rw [gkbApprox_def, T.apply_sum_gkbV_sub_eq b (T.gkbCoeff b k), T.adjoint_sum_gkbU_eq b]
  change (∑ j : Fin k, (Bᴴ.toEuclideanLin z) j • T.gkbV b j) +
      (z (Fin.last k) * T.gkbGamma b k) • T.gkbV b k = _
  rw [hBtz, gkbBidiag_residual_last T b hk (T.gkbCoeff b k)]
  simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
  exact congrArg (· • T.gkbV b k) (by ring)

/-- Compact normal-residual norm identity for `0 < k`:
`‖T.adjoint (T (T.gkbApprox b k) - b)‖ = γ_k * δ_k * |(T.gkbCoeff b k) ⟨k - 1, _⟩|`. -/
theorem norm_adjoint_residual_gkbApprox (T : X →ₗ[ℝ] Y) (b : Y) {k : ℕ} (hk : 0 < k) :
    ‖T.adjoint (T (T.gkbApprox b k) - b)‖ =
      T.gkbGamma b k * T.gkbDelta b k * |T.gkbCoeff b k ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩| := by
  rw [T.adjoint_residual_gkbApprox b hk]
  rcases eq_or_ne (T.gkbGamma b k) 0 with hγ0 | hγ0
  · simp [hγ0]
  · rw [norm_smul, norm_gkbV_of_ne_zero hγ0, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (T.gkbGamma_nonneg b k), abs_of_nonneg (T.gkbDelta_nonneg b k)]

/-- **Exactness of operator Golub–Kahan approximation at termination.** For every linear map
`T : X →ₗ[ℝ] Y` and vector `b : Y`, `T.gkbApprox b (T.gkbTerminateStep b)` equals
`T.moorePenroseInverse b`. -/
theorem gkbApprox_gkbTerminateStep (T : X →ₗ[ℝ] Y) (b : Y) :
    T.gkbApprox b (T.gkbTerminateStep b) = T.moorePenroseInverse b := by
  rw [eq_moorePenroseInverse_apply_iff]
  have hrange_orth : LinearMap.range T.adjoint ≤ (LinearMap.ker T)ᗮ := by
    rintro _ ⟨u, rfl⟩ z hz; rw [LinearMap.mem_ker] at hz
    rw [T.adjoint_inner_right, hz, inner_zero_left]
  refine ⟨?_, ?_⟩
  · set kt := T.gkbTerminateStep b with hkt_def
    rcases Nat.eq_zero_or_pos kt with h0 | hpos
    · have hadj0 : T.adjoint b = 0 := T.gkbTerminateStep_eq_zero_iff.mp (hkt_def.symm.trans h0)
      rw [h0, gkbApprox_zero, map_zero, zero_sub, map_neg, hadj0, neg_zero]
    · rw [T.adjoint_residual_gkbApprox b hpos, T.gkbGamma_mul_gkbDelta_gkbTerminateStep b,
        zero_mul, zero_smul]
  · rw [gkbApprox_def]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (hrange_orth (T.gkbV_mem_range_adjoint b j))

end BidiagonalSubproblem

/-! ### 3. Paige–Saunders Givens QR update (`lsqrIterate`) -/

section PaigeSaunders

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- State recursion `(x_k, z_k, φ̄_k, ρ̄_k)` of the Paige–Saunders LSQR Givens QR update for
`(T, b)`. -/
noncomputable def lsqrState (T : X →ₗ[ℝ] Y) (b : Y) : ℕ → X × X × ℝ × ℝ
  | 0 => (0, T.gkbV b 0, T.gkbDelta b 0, T.gkbGamma b 0)
  | i + 1 =>
      let st := T.lsqrState b i; let ρ := Real.sqrt (st.2.2.2 ^ 2 + T.gkbDelta b (i + 1) ^ 2)
      let c := st.2.2.2 / ρ; let s := T.gkbDelta b (i + 1) / ρ
      (st.1 + (c * st.2.2.1 / ρ) • st.2.1,
        T.gkbV b (i + 1) - (s * T.gkbGamma b (i + 1) / ρ) • st.2.1,
        s * st.2.2.1, -c * T.gkbGamma b (i + 1))

/-- Definitional unfolding of `LinearMap.lsqrState` at `0` and `i + 1`. -/
theorem lsqrState_def (T : X →ₗ[ℝ] Y) (b : Y) :
    T.lsqrState b 0 = (0, T.gkbV b 0, T.gkbDelta b 0, T.gkbGamma b 0) ∧
    ∀ i : ℕ, T.lsqrState b (i + 1) =
      let st := T.lsqrState b i; let ρ := Real.sqrt (st.2.2.2 ^ 2 + T.gkbDelta b (i + 1) ^ 2)
      let c := st.2.2.2 / ρ; let s := T.gkbDelta b (i + 1) / ρ
      (st.1 + (c * st.2.2.1 / ρ) • st.2.1,
        T.gkbV b (i + 1) - (s * T.gkbGamma b (i + 1) / ρ) • st.2.1,
        s * st.2.2.1, -c * T.gkbGamma b (i + 1)) := ⟨by rfl, fun _ ↦ by rfl⟩

@[simp] theorem lsqrState_zero (T : X →ₗ[ℝ] Y) (b : Y) :
    T.lsqrState b 0 = (0, T.gkbV b 0, T.gkbDelta b 0, T.gkbGamma b 0) := by rfl

@[simp] theorem lsqrState_succ (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) :
    T.lsqrState b (i + 1) =
      let st := T.lsqrState b i; let ρ := Real.sqrt (st.2.2.2 ^ 2 + T.gkbDelta b (i + 1) ^ 2)
      let c := st.2.2.2 / ρ; let s := T.gkbDelta b (i + 1) / ρ
      (st.1 + (c * st.2.2.1 / ρ) • st.2.1,
        T.gkbV b (i + 1) - (s * T.gkbGamma b (i + 1) / ρ) • st.2.1,
        s * st.2.2.1, -c * T.gkbGamma b (i + 1)) := by rfl

/-- The `k`-th Paige–Saunders LSQR iterate `x_k : X` for `(T, b)`. -/
noncomputable def lsqrIterate (T : X →ₗ[ℝ] Y) (b : Y) (k : ℕ) : X := (T.lsqrState b k).1

/-- Definitional projection formula for `LinearMap.lsqrIterate`. -/
theorem lsqrIterate_def (T : X →ₗ[ℝ] Y) (b : Y) (k : ℕ) :
    T.lsqrIterate b k = (T.lsqrState b k).1 := by rfl

@[simp, grind =] theorem lsqrIterate_zero (T : X →ₗ[ℝ] Y) (b : Y) :
    T.lsqrIterate b 0 = 0 := by rfl

private noncomputable def lsqrZ (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) : X := (T.lsqrState b i).2.1

private noncomputable def lsqrPhiBar (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) : ℝ :=
  (T.lsqrState b i).2.2.1

private noncomputable def lsqrRhoBar (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) : ℝ :=
  (T.lsqrState b i).2.2.2

private noncomputable def lsqrRho (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) : ℝ :=
  Real.sqrt (lsqrRhoBar T b i ^ 2 + T.gkbDelta b (i + 1) ^ 2)

private noncomputable def lsqrCos (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) : ℝ :=
  lsqrRhoBar T b i / lsqrRho T b i

private noncomputable def lsqrSin (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) : ℝ :=
  T.gkbDelta b (i + 1) / lsqrRho T b i

private noncomputable def lsqrTheta (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) : ℝ :=
  lsqrSin T b i * T.gkbGamma b (i + 1)

private noncomputable def lsqrPhi (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) : ℝ :=
  lsqrCos T b i * lsqrPhiBar T b i

private lemma lsqrIterate_succ_eq (T : X →ₗ[ℝ] Y) (b : Y) (i : ℕ) :
    T.lsqrIterate b (i + 1) =
      T.lsqrIterate b i + (lsqrPhi T b i / lsqrRho T b i) • lsqrZ T b i := by rfl

private lemma lsqrIterate_eq_sum (T : X →ₗ[ℝ] Y) (b : Y) :
    ∀ k : ℕ, T.lsqrIterate b k = ∑ i : Fin k, (lsqrPhi T b i / lsqrRho T b i) • lsqrZ T b i
  | 0 => by simp
  | k + 1 => by rw [lsqrIterate_succ_eq, lsqrIterate_eq_sum T b k, Fin.sum_univ_castSucc]; rfl

private lemma lsqrRhoBar_ne_zero (T : X →ₗ[ℝ] Y) (b : Y) {k : ℕ}
    (hγ : ∀ j < k, T.gkbGamma b j ≠ 0) : ∀ i < k, lsqrRhoBar T b i ≠ 0
  | 0, hi => hγ 0 hi
  | i + 1, hi => by
    have hρbar : lsqrRhoBar T b i ≠ 0 := lsqrRhoBar_ne_zero T b hγ i (Nat.lt_of_succ_lt hi)
    have hρpos : 0 < lsqrRho T b i :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hρbar) (sq_nonneg _))
    change -lsqrCos T b i * T.gkbGamma b (i + 1) ≠ 0
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hρbar hρpos.ne')) (hγ (i + 1) hi)

private lemma lsqrRho_pos (T : X →ₗ[ℝ] Y) (b : Y) {k : ℕ}
    (hγ : ∀ j < k, T.gkbGamma b j ≠ 0) {i : ℕ} (hi : i < k) : 0 < lsqrRho T b i :=
  Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (lsqrRhoBar_ne_zero T b hγ i hi)) (sq_nonneg _))

private lemma lsqrCos_sq_add_lsqrSin_sq (T : X →ₗ[ℝ] Y) (b : Y) {k : ℕ}
    (hγ : ∀ j < k, T.gkbGamma b j ≠ 0) {i : ℕ} (hi : i < k) :
    lsqrCos T b i ^ 2 + lsqrSin T b i ^ 2 = 1 := by
  have hρ := (lsqrRho_pos T b hγ hi).ne'
  have hsq : lsqrRho T b i ^ 2 = lsqrRhoBar T b i ^ 2 + T.gkbDelta b (i + 1) ^ 2 :=
    Real.sq_sqrt (by positivity)
  dsimp only [lsqrCos, lsqrSin]
  rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hρ)]

private noncomputable def lsqrUpperR (T : X →ₗ[ℝ] Y) (b : Y) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.upperBidiag (fun i ↦ lsqrRho T b i) (fun i ↦ lsqrTheta T b i)

private lemma gkbV_eq_sum_lsqrUpperR_lsqrZ (T : X →ₗ[ℝ] Y) (b : Y) {k : ℕ}
    (hγ : ∀ j < k, T.gkbGamma b j ≠ 0) (j : Fin k) :
    T.gkbV b j = ∑ i : Fin k, (lsqrUpperR T b k i j / lsqrRho T b i) • lsqrZ T b i := by
  rcases j with ⟨m, hm⟩
  cases m with
  | zero =>
    rw [Finset.sum_eq_single ⟨0, hm⟩
      (fun i _ hi ↦ by
        have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
        rw [lsqrUpperR, Matrix.upperBidiag_apply_of_ne _ _ ⟨by dsimp; omega, by dsimp; omega⟩,
          zero_div, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [lsqrUpperR, Matrix.upperBidiag_apply_self, div_self (lsqrRho_pos T b hγ hm).ne', one_smul]
    rfl
  | succ m =>
    rw [sum_eq_add_of_ne ⟨m, by omega⟩ ⟨m + 1, hm⟩
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) _
      (fun i h1 h2 ↦ by
        have hv1 : (i : ℕ) ≠ m := fun h ↦ h1 (Fin.ext h)
        have hv2 : (i : ℕ) ≠ m + 1 := fun h ↦ h2 (Fin.ext h)
        rw [lsqrUpperR, Matrix.upperBidiag_apply_of_ne _ _ ⟨by dsimp; omega, by dsimp; omega⟩,
          zero_div, zero_smul])]
    rw [lsqrUpperR, Matrix.upperBidiag_apply_of_eq_add_one _ _ rfl,
      Matrix.upperBidiag_apply_self, div_self (lsqrRho_pos T b hγ hm).ne', one_smul]
    change T.gkbV b (m + 1) = (lsqrTheta T b m / lsqrRho T b m) • lsqrZ T b m +
      (T.gkbV b (m + 1) - (lsqrTheta T b m / lsqrRho T b m) • lsqrZ T b m)
    abel

private lemma lsqrUpperR_transpose_mul_self (T : X →ₗ[ℝ] Y) (b : Y) {k : ℕ}
    (hγ : ∀ j < k, T.gkbGamma b j ≠ 0) :
    (lsqrUpperR T b k)ᵀ * lsqrUpperR T b k = (T.gkbBidiag b k)ᵀ * T.gkbBidiag b k := by
  have htriR : ((lsqrUpperR T b k)ᵀ * lsqrUpperR T b k).IsTridiagonal :=
    (Matrix.isUpperBidiagonal_upperBidiag _ _).isTridiagonal_transpose_mul_self
  have htriB : ((T.gkbBidiag b k)ᵀ * T.gkbBidiag b k).IsTridiagonal := by
    have hBt : (T.gkbBidiag b k)ᵀ.IsUpperBidiagonal := by
      rw [gkbBidiag_def, Matrix.transpose_transpose]
      exact Matrix.isUpperBidiagonal_rectUpperBidiag _ _
    simpa only [Matrix.transpose_transpose] using hBt.isTridiagonal_mul_transpose_self
  have hdiag : ∀ j : Fin k, ((lsqrUpperR T b k)ᵀ * lsqrUpperR T b k) j j =
      ((T.gkbBidiag b k)ᵀ * T.gkbBidiag b k) j j := fun ⟨m, hm⟩ ↦ by
    have hBj : ((T.gkbBidiag b k)ᵀ * T.gkbBidiag b k) ⟨m, hm⟩ ⟨m, hm⟩ =
        T.gkbGamma b m ^ 2 + T.gkbDelta b (m + 1) ^ 2 := by
      rw [Matrix.mul_apply, sum_eq_add_of_ne (⟨m, hm⟩ : Fin k).castSucc (⟨m, hm⟩ : Fin k).succ
        (fun h ↦ by simpa using congrArg Fin.val h) _
        (fun r h1 h2 ↦ by
          rw [Matrix.transpose_apply, gkbBidiag_def,
            Matrix.transpose_rectUpperBidiag_apply_of_ne _ _ h1 h2, zero_mul])]
      rw [gkbBidiag_def]
      simp only [Matrix.transpose_apply, Matrix.rectUpperBidiag_apply_castSucc,
        Matrix.rectUpperBidiag_apply_succ, sq]
    rw [hBj, Matrix.mul_apply]
    cases m with
    | zero =>
      rw [Finset.sum_eq_single ⟨0, hm⟩
        (fun r _ hr ↦ by
          have hr0 : (r : ℕ) ≠ 0 := fun h ↦ hr (Fin.ext h)
          rw [Matrix.transpose_apply, lsqrUpperR,
            Matrix.upperBidiag_apply_of_ne _ _ ⟨by dsimp; omega, by dsimp; omega⟩, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [lsqrUpperR, Matrix.transpose_apply, Matrix.upperBidiag_apply_self, ← sq]
      exact Real.sq_sqrt (by positivity)
    | succ m =>
      rw [sum_eq_add_of_ne ⟨m, by omega⟩ ⟨m + 1, hm⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) _
        (fun r h1 h2 ↦ by
          have hv1 : (r : ℕ) ≠ m := fun h ↦ h1 (Fin.ext h)
          have hv2 : (r : ℕ) ≠ m + 1 := fun h ↦ h2 (Fin.ext h)
          rw [Matrix.transpose_apply, lsqrUpperR,
            Matrix.upperBidiag_apply_of_ne _ _ ⟨by dsimp; omega, by dsimp; omega⟩, zero_mul])]
      rw [Matrix.transpose_apply, Matrix.transpose_apply, lsqrUpperR,
        Matrix.upperBidiag_apply_of_eq_add_one _ _ rfl, Matrix.upperBidiag_apply_self, ← sq, ← sq]
      have hρsq : lsqrRho T b (m + 1) ^ 2 =
          (-lsqrCos T b m * T.gkbGamma b (m + 1)) ^ 2 + T.gkbDelta b (m + 2) ^ 2 :=
        Real.sq_sqrt (by positivity)
      dsimp only
      rw [hρsq]; dsimp only [lsqrTheta]
      linear_combination T.gkbGamma b (m + 1) ^ 2 *
        lsqrCos_sq_add_lsqrSin_sq T b hγ (i := m) (by omega)
  have hsuper : ∀ m : ℕ, (hm : m + 1 < k) →
      ((lsqrUpperR T b k)ᵀ * lsqrUpperR T b k) ⟨m, by omega⟩ ⟨m + 1, hm⟩ =
        ((T.gkbBidiag b k)ᵀ * T.gkbBidiag b k) ⟨m, by omega⟩ ⟨m + 1, hm⟩ := fun m hm ↦ by
    have hBm : ((T.gkbBidiag b k)ᵀ * T.gkbBidiag b k) ⟨m, by omega⟩ ⟨m + 1, hm⟩ =
        T.gkbDelta b (m + 1) * T.gkbGamma b (m + 1) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (⟨m, by omega⟩ : Fin k).succ
        (fun r _ hr ↦ by
          by_cases hrc : r = (⟨m, by omega⟩ : Fin k).castSucc
          · subst hrc
            rw [gkbBidiag_def, Matrix.transpose_rectUpperBidiag_apply_of_ne _ _
              (Fin.ext_iff.not.mpr (by dsimp; omega)) (Fin.ext_iff.not.mpr (by dsimp; omega)),
              mul_zero]
          · rw [Matrix.transpose_apply, gkbBidiag_def,
              Matrix.transpose_rectUpperBidiag_apply_of_ne _ _ hrc hr, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hsc : (⟨m, by omega⟩ : Fin k).succ = (⟨m + 1, hm⟩ : Fin k).castSucc := Fin.ext rfl
      rw [Matrix.transpose_apply, gkbBidiag_def, Matrix.transpose_apply,
        Matrix.rectUpperBidiag_apply_succ, hsc, Matrix.transpose_apply,
        Matrix.rectUpperBidiag_apply_castSucc]
    have hRm : ((lsqrUpperR T b k)ᵀ * lsqrUpperR T b k) ⟨m, by omega⟩ ⟨m + 1, hm⟩ =
        lsqrRho T b m * lsqrTheta T b m := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨m, by omega⟩
        (fun r _ hr ↦ by
          have hrm : (r : ℕ) ≠ m := fun h ↦ hr (Fin.ext h)
          by_cases hr1 : (r : ℕ) = m + 1
          · rw [Matrix.transpose_apply, lsqrUpperR,
              Matrix.upperBidiag_apply_of_ne _ _ ⟨by dsimp; omega, by dsimp; omega⟩, zero_mul]
          · rw [lsqrUpperR,
              Matrix.upperBidiag_apply_of_ne _ _ ⟨by dsimp; omega, by dsimp; omega⟩, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Matrix.transpose_apply, lsqrUpperR, Matrix.upperBidiag_apply_self,
        Matrix.upperBidiag_apply_of_eq_add_one _ _ rfl]
    rw [hBm, hRm]; dsimp only [lsqrTheta, lsqrSin]
    rw [← mul_assoc, mul_div_cancel₀ _ (lsqrRho_pos T b hγ (by omega : m < k)).ne']
  ext i j
  by_cases hij : (i : ℕ) = (j : ℕ)
  · obtain rfl : i = j := Fin.ext hij; exact hdiag i
  · by_cases h1 : (j : ℕ) = (i : ℕ) + 1
    · have hj_lt : (i : ℕ) + 1 < k := h1 ▸ j.isLt
      rw [(Fin.ext h1 : j = ⟨(i : ℕ) + 1, hj_lt⟩)]; exact hsuper i hj_lt
    · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
      · have hsymR : ((lsqrUpperR T b k)ᵀ * lsqrUpperR T b k) i j =
            ((lsqrUpperR T b k)ᵀ * lsqrUpperR T b k) j i := by
          rw [← Matrix.transpose_apply (_ * _), Matrix.transpose_mul, Matrix.transpose_transpose]
        have hsymB : ((T.gkbBidiag b k)ᵀ * T.gkbBidiag b k) i j =
            ((T.gkbBidiag b k)ᵀ * T.gkbBidiag b k) j i := by
          rw [← Matrix.transpose_apply (_ * _), Matrix.transpose_mul, Matrix.transpose_transpose]
        have hi_lt : (j : ℕ) + 1 < k := h2 ▸ i.isLt
        rw [hsymR, hsymB, (Fin.ext h2 : i = ⟨(j : ℕ) + 1, hi_lt⟩)]; exact hsuper j hi_lt
      · rw [Matrix.isTridiagonal_iff.mp htriR i j (by omega),
          Matrix.isTridiagonal_iff.mp htriB i j (by omega)]

private lemma lsqrUpperR_transpose_mulVec_phi (T : X →ₗ[ℝ] Y) (b : Y) {k : ℕ}
    (hγ : ∀ j < k, T.gkbGamma b j ≠ 0) :
    (lsqrUpperR T b k)ᵀ *ᵥ (fun i : Fin k ↦ lsqrPhi T b i) =
      (T.gkbBidiag b k)ᵀ *ᵥ (T.gkbDelta b 0 • Pi.single (0 : Fin (k + 1)) 1) := by
  ext ⟨m, hm⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_single_one]
  cases m with
  | zero =>
    simp only [Matrix.col_apply, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
    have h0 : (0 : Fin (k + 1)) = (⟨0, hm⟩ : Fin k).castSucc := rfl
    rw [h0, gkbBidiag_def, Matrix.transpose_apply, Matrix.rectUpperBidiag_apply_castSucc,
      Matrix.mulVec, dotProduct,
      Finset.sum_eq_single ⟨0, hm⟩
        (fun r _ hr ↦ by
          have hr0 : (r : ℕ) ≠ 0 := fun h ↦ hr (Fin.ext h)
          rw [Matrix.transpose_apply, lsqrUpperR,
            Matrix.upperBidiag_apply_of_ne _ _ ⟨by dsimp; omega, by dsimp; omega⟩, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Matrix.transpose_apply, lsqrUpperR, Matrix.upperBidiag_apply_self]
    have hρ := (lsqrRho_pos T b hγ hm).ne'
    dsimp only [lsqrPhi, lsqrCos]
    change lsqrRho T b 0 * (T.gkbGamma b 0 / lsqrRho T b 0 * T.gkbDelta b 0) = _
    field_simp
  | succ m =>
    simp only [Matrix.col_apply, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
    rw [gkbBidiag_def, Matrix.transpose_rectUpperBidiag_apply_of_ne _ _
      (Fin.ext_iff.not.mpr (by simp)) (Fin.ext_iff.not.mpr (by simp)), mul_zero,
      Matrix.mulVec, dotProduct,
      sum_eq_add_of_ne ⟨m, by omega⟩ ⟨m + 1, hm⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) _
        (fun r h1 h2 ↦ by
          have hv1 : (r : ℕ) ≠ m := fun h ↦ h1 (Fin.ext h)
          have hv2 : (r : ℕ) ≠ m + 1 := fun h ↦ h2 (Fin.ext h)
          rw [Matrix.transpose_apply, lsqrUpperR,
            Matrix.upperBidiag_apply_of_ne _ _ ⟨by dsimp; omega, by dsimp; omega⟩, zero_mul])]
    rw [Matrix.transpose_apply, Matrix.transpose_apply, lsqrUpperR,
      Matrix.upperBidiag_apply_of_eq_add_one _ _ rfl, Matrix.upperBidiag_apply_self]
    have hρ1 := (lsqrRho_pos T b hγ hm).ne'
    have hprod : lsqrRho T b (m + 1) * lsqrPhi T b (m + 1) =
        (-lsqrCos T b m * T.gkbGamma b (m + 1)) * (lsqrSin T b m * lsqrPhiBar T b m) := by
      change lsqrRho T b (m + 1) *
          ((-lsqrCos T b m * T.gkbGamma b (m + 1)) / lsqrRho T b (m + 1) *
            (lsqrSin T b m * lsqrPhiBar T b m)) = _
      rw [← mul_assoc, mul_div_cancel₀ _ hρ1]
    change lsqrTheta T b m * lsqrPhi T b m + lsqrRho T b (m + 1) * lsqrPhi T b (m + 1) = 0
    rw [hprod]; dsimp only [lsqrTheta, lsqrPhi]; ring

/-- Whenever `∀ j < k, T.gkbGamma b j ≠ 0`, the `k`-th Paige–Saunders LSQR iterate equals
`T.gkbApprox b k`. -/
theorem lsqrIterate_eq_gkbApprox_of_gkbGamma_ne_zero {T : X →ₗ[ℝ] Y} {b : Y} {k : ℕ}
    (hγ : ∀ j < k, T.gkbGamma b j ≠ 0) :
    T.lsqrIterate b k = T.gkbApprox b k := by
  let R := lsqrUpperR T b k
  let φ : Fin k → ℝ := fun i ↦ lsqrPhi T b i
  have hRdet : IsUnit R.det := by
    dsimp only [R, lsqrUpperR]; rw [Matrix.det_upperBidiag, IsUnit.prod_univ_iff]
    exact fun i ↦ (lsqrRho_pos T b hγ i.isLt).ne'.isUnit
  let y : Fin k → ℝ := R⁻¹ *ᵥ φ
  have hRy : R *ᵥ y = φ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mulVec]
  have hnorm_eq : ((T.gkbBidiag b k)ᴴ * T.gkbBidiag b k) *ᵥ y =
      (T.gkbBidiag b k)ᴴ *ᵥ (T.gkbDelta b 0 • EuclideanSpace.single 0 1).ofLp := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← lsqrUpperR_transpose_mul_self T b hγ,
      ← Matrix.mulVec_mulVec, hRy, lsqrUpperR_transpose_mulVec_phi T b hγ]
    simp [EuclideanSpace.single]
  have hy_eq : WithLp.toLp 2 y = T.gkbCoeff b k := by
    have hinj : Function.Injective (T.gkbBidiag b k).toEuclideanLin :=
      Matrix.injective_toEuclideanLin_transpose_rectUpperBidiag fun j ↦ hγ j j.isLt
    have hls : (T.gkbBidiag b k).IsLeastSquaresSol
        (T.gkbDelta b 0 • EuclideanSpace.single 0 1) (WithLp.toLp 2 y) :=
      Matrix.isLeastSquaresSol_iff_normal_mulVec.mpr hnorm_eq
    exact hinj ((Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls).trans
      (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
        (Matrix.isLeastSquaresSol_pinv (T.gkbBidiag b k)
          (T.gkbDelta b 0 • EuclideanSpace.single 0 1))).symm)
  rw [lsqrIterate_eq_sum, gkbApprox_def, ← hy_eq]
  have hv_expand : ∑ j : Fin k, y j • T.gkbV b j =
      ∑ i : Fin k, ((R *ᵥ y) i / lsqrRho T b i) • lsqrZ T b i := by
    simp_rw [gkbV_eq_sum_lsqrUpperR_lsqrZ T b hγ, Finset.smul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [smul_smul, ← Finset.sum_smul]; congr 1
    simp only [R, Matrix.mulVec, dotProduct, div_eq_mul_inv]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hv_expand, hRy]

/-- **Equivalence of Paige–Saunders LSQR and operator GKB least squares.** For every step
`k ≤ T.gkbTerminateStep b`, `T.lsqrIterate b k = T.gkbApprox b k`. -/
theorem lsqrIterate_eq_gkbApprox {T : X →ₗ[ℝ] Y} {b : Y} {k : ℕ}
    (hk : k ≤ T.gkbTerminateStep b) :
    T.lsqrIterate b k = T.gkbApprox b k :=
  lsqrIterate_eq_gkbApprox_of_gkbGamma_ne_zero fun _ hj ↦
    left_ne_zero_of_mul (T.gkbGamma_mul_gkbDelta_ne_zero_of_lt_gkbTerminateStep (hj.trans_le hk))

/-- **Exactness of Paige–Saunders LSQR at termination.** At `k = T.gkbTerminateStep b`,
`T.lsqrIterate b (T.gkbTerminateStep b) = T.moorePenroseInverse b`. -/
theorem lsqrIterate_gkbTerminateStep (T : X →ₗ[ℝ] Y) (b : Y) :
    T.lsqrIterate b (T.gkbTerminateStep b) = T.moorePenroseInverse b :=
  (T.lsqrIterate_eq_gkbApprox le_rfl).trans (T.gkbApprox_gkbTerminateStep b)

/-! ### 4. Concrete two-step witness on `EuclideanSpace ℝ (Fin 2)` -/

/-- Concrete `Fin 2` witness where operator GKB genuinely requires `2` steps:
`T.gkbTerminateStep b = 2`, `T.lsqrIterate b 1 ≠ T.moorePenroseInverse b`, and
`T.lsqrIterate b 2 = T.moorePenroseInverse b`. -/
theorem exists_gkbTerminateStep_eq_two :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : EuclideanSpace ℝ (Fin 2)),
      T.gkbTerminateStep b = 2 ∧
        T.lsqrIterate b 1 ≠ T.moorePenroseInverse b ∧
        T.lsqrIterate b 2 = T.moorePenroseInverse b := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then 1
      else if i = 1 ∧ j = 1 then 2 else 0
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let xStar : EuclideanSpace ℝ (Fin 2) := b - (1 / 2 : ℝ) • e₁
  have hadj : T.adjoint = Aᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hnorm_b : ‖b‖ = 1 := by simp [b, PiLp.norm_single]
  have hnorm_e1 : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hδ0 : T.gkbDelta b 0 = 1 := by rw [T.gkbDelta_zero b, hnorm_b]
  have hu0 : T.gkbU b 0 = b := by rw [T.gkbU_zero b, hnorm_b, inv_one, one_smul]
  have hadj_b : T.adjoint b = b := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [hadj, A, b, Matrix.toLpLin_apply, EuclideanSpace.single, Function.swap]
  have hγ0 : T.gkbGamma b 0 = 1 := by
    rw [T.gkbGamma_zero b, ← T.gkbU_zero b, hu0, hadj_b, hnorm_b]
  have hv0 : T.gkbV b 0 = b := by
    rw [T.gkbV_zero b, ← T.gkbGamma_zero b, ← T.gkbU_zero b, hγ0, hu0, hadj_b, inv_one, one_smul]
  have hr1 : T (T.gkbV b 0) - T.gkbGamma b 0 • T.gkbU b 0 = e₁ := by
    rw [hv0, hγ0, hu0, one_smul]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [T, A, b, e₁, Matrix.toLpLin_apply, EuclideanSpace.single, Function.swap]
  have hδ1 : T.gkbDelta b 1 = 1 := by rw [T.gkbDelta_succ b 0, hr1, hnorm_e1]
  have hu1 : T.gkbU b 1 = e₁ := by rw [T.gkbU_succ b 0, hr1, hnorm_e1, inv_one, one_smul]
  have hs1 : T.adjoint (T.gkbU b 1) - T.gkbDelta b 1 • T.gkbV b 0 = (2 : ℝ) • e₁ := by
    rw [hu1, hδ1, hv0, one_smul]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [hadj, A, b, e₁, Matrix.toLpLin_apply, EuclideanSpace.single, Function.swap]
  have hγ1 : T.gkbGamma b 1 = 2 := by
    rw [T.gkbGamma_succ b 0, hs1, norm_smul, Real.norm_eq_abs, hnorm_e1]; norm_num
  have hv1 : T.gkbV b 1 = e₁ := by
    rw [T.gkbV_succ b 0, ← T.gkbGamma_succ b 0, hγ1, hs1, smul_smul]; norm_num
  have hr2 : T (T.gkbV b 1) - T.gkbGamma b 1 • T.gkbU b 1 = 0 := by
    rw [hv1, hγ1, hu1]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [T, A, e₁, Matrix.toLpLin_apply, EuclideanSpace.single, Function.swap]
  have hδ2 : T.gkbDelta b 2 = 0 := by rw [T.gkbDelta_succ b 1, hr2, norm_zero]
  have hkt : T.gkbTerminateStep b = 2 := by
    have hle : T.gkbTerminateStep b ≤ 2 :=
      T.gkbTerminateStep_le_of_eq_zero (by rw [hδ2, mul_zero])
    have hgt := T.gkbGamma_mul_gkbDelta_gkbTerminateStep b
    have h0 : T.gkbTerminateStep b ≠ 0 := fun h ↦ by rw [h, hγ0, hδ0] at hgt; norm_num at hgt
    have h1 : T.gkbTerminateStep b ≠ 1 := fun h ↦ by rw [h, hγ1, hδ1] at hgt; norm_num at hgt
    omega
  have hxstar : T.moorePenroseInverse b = xStar := by
    symm; rw [eq_moorePenroseInverse_apply_iff]
    have hTx : T xStar = b := by
      have hTb : T b = b + e₁ := by
        have h := hr1; rw [hv0, hγ0, hu0, one_smul] at h; exact sub_eq_iff_eq_add'.mp h
      have hTe1 : T e₁ = (2 : ℝ) • e₁ := by
        have h := hr2; rw [hv1, hγ1, hu1] at h; exact sub_eq_zero.mp h
      simp only [xStar, map_sub, map_smul, hTb, hTe1, smul_smul]
      norm_num
    refine ⟨by rw [hTx, sub_self, map_zero], ?_⟩
    rw [Submodule.mem_orthogonal]; intro z hz; rw [LinearMap.mem_ker] at hz
    have hz00 : (T z) 0 = 0 := by rw [hz]; rfl
    have hz01 : (T z) 1 = 0 := by rw [hz]; rfl
    simp only [T, A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply] at hz00 hz01
    norm_num at hz00 hz01
    have hz_eq : z = 0 := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i
      · change z.ofLp 0 = 0; linarith
      · change z.ofLp 1 = 0; linarith
    rw [hz_eq, inner_zero_left]
  refine ⟨T, b, hkt, ?_,
    (congrArg (T.lsqrIterate b) hkt.symm).trans (T.lsqrIterate_gkbTerminateStep b)⟩
  intro heq
  have h1coord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (heq.trans hxstar)
  have hlhs : (T.lsqrIterate b 1) 1 = 0 := by
    rw [lsqrIterate_succ_eq, lsqrIterate_zero, zero_add]
    change (_ • T.gkbV b 0) 1 = 0
    rw [hv0]; simp [b, EuclideanSpace.single]
  have hrhs : xStar 1 = -(1 / 2 : ℝ) := by simp [xStar, b, e₁, EuclideanSpace.single]
  rw [hlhs, hrhs] at h1coord; norm_num at h1coord

end PaigeSaunders

end LinearMap
