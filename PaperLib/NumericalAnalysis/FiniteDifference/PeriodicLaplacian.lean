module

public import PaperLib.Analysis.Fourier.CyclicPlancherel

import Mathlib.Algebra.Order.Star.Real

/-!
# Periodic Discrete Laplacians, Finite-Volume Dirichlet Operators, and Cyclic Spectral Theory

This module develops two canonical one-dimensional discrete Laplacian operators:

1. **Periodic gradient, Laplacian, and zero-mean projection on `ZMod N`**:
   `Matrix.periodicDiffMatrix N` ($(D_N x)_i = x_{i+1} - x_i$), the symmetric positive semidefinite
   `Matrix.periodicLaplacian N = (periodicDiffMatrix N)ᵀ * periodicDiffMatrix N`
   ($(L_N x)_i = 2 x_i - x_{i+1} - x_{i-1}$), conservation, exact constant kernel, zero-mean
   coercivity, and the orthogonal projection `Matrix.zeroMeanProj N = I - N⁻¹ J`.
2. **Cyclic DFT spectral diagonalization**:
   `Matrix.periodicLaplacianEig N k = 4 sin²(π k / N)`, exact diagonalization under `ZMod.dft`
   (complex and real), and the Plancherel Dirichlet-energy identity.
3. **Cell-centered 1D finite-volume Dirichlet Laplacian on `Fin N`**:
   the weighted incidence matrix `Matrix.fvDirichletDiffMatrix N` ($\pm\sqrt{2}$ on boundary faces)
   uniformly for all $N \in \mathbb{N}$, the symmetric positive definite
   `Matrix.fvDirichletLaplacian N = B_N B_Nᵀ`, boundary and interior stencils, boundary flux
   `Matrix.fvDirichletBoundaryFlux N T_L T_R`, and exact affine-profile reproduction.
4. **Non-vacuity and sharpness witnesses** on `ZMod 2`, `ZMod 3`, `ZMod 4`, `Fin 1`, `Fin 2`,
   and `Fin 3`.

## Main declarations

* `Matrix.periodicDiffMatrix`, `Matrix.periodicDiffMatrix_mulVec`, `Matrix.periodicLaplacian`,
  `Matrix.periodicLaplacian_apply`, `Matrix.periodicLaplacian_mulVec`,
  `Matrix.isSymm_periodicLaplacian`, `Matrix.posSemidef_periodicLaplacian`,
  `Matrix.sum_periodicLaplacian_mulVec`, `Matrix.periodicLaplacian_mulVec_const`,
  `Matrix.dotProduct_periodicLaplacian_mulVec`, `Matrix.periodicLaplacian_mulVec_eq_zero_iff`,
  `Matrix.dotProduct_periodicLaplacian_mulVec_pos`.
* `Matrix.zeroMeanProj`, `Matrix.isSymm_zeroMeanProj`, `Matrix.zeroMeanProj_mulVec`,
  `Matrix.sum_zeroMeanProj_mulVec`, `Matrix.zeroMeanProj_mul_self`,
  `Matrix.periodicLaplacian_mul_zeroMeanProj`, `Matrix.zeroMeanProj_mul_periodicLaplacian`,
  `Matrix.zeroMeanProj_mulVec_eq_self_iff`.
* `Matrix.periodicLaplacianEig`, `Matrix.periodicLaplacianEig_eq_two_sub_two_cos`,
  `Matrix.periodicLaplacianEig_zero`, `Matrix.periodicLaplacianEig_pos`,
  `Matrix.periodicLaplacianEig_eq_zero_iff`, `Matrix.periodicLaplacianEig_nonneg`,
  `Matrix.periodicLaplacianEig_le_four`, `Matrix.dft_periodicLaplacian_map_mulVec`,
  `Matrix.dft_periodicLaplacian_mulVec`, `Matrix.dotProduct_periodicLaplacian_mulVec_eq_sum_dft`.
* `Matrix.fvDirichletDiffMatrix`, `Matrix.fvDirichletLaplacian`,
  `Matrix.fvDirichletDiffMatrix_transpose_mulVec_injective`, `Matrix.isSymm_fvDirichletLaplacian`,
  `Matrix.posDef_fvDirichletLaplacian`, `Matrix.fvDirichletLaplacian_apply`,
  `Matrix.fvDirichletLaplacian_one`, `Matrix.fvDirichletLaplacian_mulVec_zero`,
  `Matrix.fvDirichletLaplacian_mulVec_last`, `Matrix.fvDirichletLaplacian_mulVec_interior`,
  `Matrix.fvDirichletBoundaryFlux`, `Matrix.fvDirichletBoundaryFlux_eq_single_add_single`,
  `Matrix.fvDirichletLaplacian_mulVec_linearProfile`,
  `Matrix.fvDirichletLaplacian_mulVec_linearProfile_sub_eq_zero`.

## References

* Idan Versano, Eli Turkel, Semyon Tsynkov, *Fourth order accurate compact scheme for
  first-order maxwell's equations*, arXiv:2306.17263 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace ZMod

namespace Matrix

/-! ### 1. Periodic Finite-Difference Gradient, Laplacian, and Zero-Mean Projection -/

section PeriodicLaplacian

/-- The periodic forward finite-difference matrix on `ZMod N`, defined entrywise by
`(i, j) ↦ (if j = i + 1 then 1 else 0) - (if j = i then 1 else 0)`. Works uniformly for all `N`. -/
def periodicDiffMatrix (N : ℕ) : Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.of fun i j ↦ (if j = i + 1 then (1 : ℝ) else 0) - (if j = i then 1 else 0)

theorem periodicDiffMatrix_def (N : ℕ) :
    periodicDiffMatrix N =
      Matrix.of fun i j ↦ (if j = i + 1 then (1 : ℝ) else 0) - (if j = i then 1 else 0) := by rfl

@[simp, grind =]
theorem periodicDiffMatrix_apply (N : ℕ) (i j : ZMod N) :
    periodicDiffMatrix N i j = (if j = i + 1 then (1 : ℝ) else 0) - (if j = i then 1 else 0) := by
  rfl

/-- Matrix-vector action of `Matrix.periodicDiffMatrix`: `(D_N *ᵥ x) i = x (i + 1) - x i`. -/
theorem periodicDiffMatrix_mulVec (N : ℕ) [NeZero N] (x : ZMod N → ℝ) (i : ZMod N) :
    (periodicDiffMatrix N *ᵥ x) i = x (i + 1) - x i := by
  simp only [mulVec, dotProduct, periodicDiffMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma periodicDiffMatrix_transpose_mulVec (N : ℕ) [NeZero N] (y : ZMod N → ℝ) (i : ZMod N) :
    ((periodicDiffMatrix N)ᵀ *ᵥ y) i = y (i - 1) - y i := by
  simp only [mulVec, dotProduct, transpose_apply, periodicDiffMatrix_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  have h1 : (∑ x : ZMod N, if i = x + 1 then y x else 0) = y (i - 1) := by
    have hiff : ∀ x : ZMod N, (i = x + 1) ↔ (x = i - 1) := fun x ↦
      ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
    simp_rw [hiff]; simp
  simp [h1]

/-- The periodic discrete Laplacian on `ZMod N`, factored as `D_Nᵀ * D_N`. -/
def periodicLaplacian (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℝ :=
  (periodicDiffMatrix N)ᵀ * periodicDiffMatrix N

theorem periodicLaplacian_def (N : ℕ) [NeZero N] :
    periodicLaplacian N = (periodicDiffMatrix N)ᵀ * periodicDiffMatrix N := by rfl

/-- Matrix-vector action of `Matrix.periodicLaplacian`:
`(L_N *ᵥ x) i = 2 * x i - x (i + 1) - x (i - 1)`. -/
theorem periodicLaplacian_mulVec (N : ℕ) [NeZero N] (x : ZMod N → ℝ) (i : ZMod N) :
    (periodicLaplacian N *ᵥ x) i = 2 * x i - x (i + 1) - x (i - 1) := by
  rw [periodicLaplacian_def, ← mulVec_mulVec, periodicDiffMatrix_transpose_mulVec,
    periodicDiffMatrix_mulVec, periodicDiffMatrix_mulVec, sub_add_cancel]
  ring

/-- Uniform entry formula for `Matrix.periodicLaplacian`, valid for all `N` with `[NeZero N]`
(including `N = 1` and `N = 2`). -/
@[simp, grind =]
theorem periodicLaplacian_apply (N : ℕ) [NeZero N] (i j : ZMod N) :
    periodicLaplacian N i j =
      (if j = i then (2 : ℝ) else 0) - (if j = i + 1 then 1 else 0) -
        (if j = i - 1 then 1 else 0) := by
  have h := periodicLaplacian_mulVec N (Pi.single j (1 : ℝ)) i
  rw [mulVec_single_one, col_apply] at h
  rw [h]
  simp only [Pi.single_apply, eq_comm (a := j)]
  split_ifs <;> ring

/-- `Matrix.periodicLaplacian N` is symmetric. -/
theorem isSymm_periodicLaplacian (N : ℕ) [NeZero N] : (periodicLaplacian N).IsSymm := by
  rw [IsSymm, periodicLaplacian_def, transpose_mul, transpose_transpose]

/-- `Matrix.periodicLaplacian N` is positive semidefinite. -/
theorem posSemidef_periodicLaplacian (N : ℕ) [NeZero N] : (periodicLaplacian N).PosSemidef := by
  rw [periodicLaplacian_def]
  have h := posSemidef_conjTranspose_mul_self (periodicDiffMatrix N)
  simpa only [conjTranspose_eq_transpose_of_trivial] using h

/-- Discrete conservation law: the components of `periodicLaplacian N *ᵥ x` sum to `0`. -/
theorem sum_periodicLaplacian_mulVec (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    ∑ i : ZMod N, (periodicLaplacian N *ᵥ x) i = 0 := by
  simp_rw [periodicLaplacian_mulVec, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ i : ZMod N, x (i + 1) = ∑ i : ZMod N, x i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) x
  have h2 : ∑ i : ZMod N, x (i - 1) = ∑ i : ZMod N, x i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) x
  rw [h1, h2]
  ring

/-- Constant vectors lie in the kernel of `Matrix.periodicLaplacian N`. -/
@[simp]
theorem periodicLaplacian_mulVec_const (N : ℕ) [NeZero N] (c : ℝ) :
    periodicLaplacian N *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  rw [periodicLaplacian_mulVec, Pi.zero_apply]
  ring

/-- Discrete Dirichlet energy identity:
`x ⬝ᵥ (periodicLaplacian N *ᵥ x) = ∑ i, (x (i + 1) - x i) ^ 2`. -/
theorem dotProduct_periodicLaplacian_mulVec (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    dotProduct x (periodicLaplacian N *ᵥ x) = ∑ i : ZMod N, (x (i + 1) - x i) ^ 2 := by
  rw [periodicLaplacian_def, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, periodicDiffMatrix_mulVec, sq]

private lemma eq_const_of_forall_add_one_eq {N : ℕ} [NeZero N] {x : ZMod N → ℝ}
    (hstep : ∀ i : ZMod N, x (i + 1) = x i) (i j : ZMod N) : x i = x j := by
  have hnat : ∀ n : ℕ, x (i + (n : ZMod N)) = x i := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [← add_assoc, hstep, ih]
  have hj : i + ((j - i).val : ZMod N) = j := by rw [ZMod.natCast_zmod_val, add_sub_cancel]
  rw [← hj, hnat]

/-- Exact kernel characterization of `Matrix.periodicLaplacian N`: `L_N *ᵥ x = 0` if and only if
`x` is constant on `ZMod N`. -/
theorem periodicLaplacian_mulVec_eq_zero_iff (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    periodicLaplacian N *ᵥ x = 0 ↔ ∀ i j : ZMod N, x i = x j := by
  constructor
  · intro h0
    have henergy : ∑ i : ZMod N, (x (i + 1) - x i) ^ 2 = 0 := by
      rw [← dotProduct_periodicLaplacian_mulVec, h0, dotProduct_zero]
    have hstep : ∀ i : ZMod N, x (i + 1) = x i := fun i ↦ by
      have hsq : (x (i + 1) - x i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp henergy i (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact eq_const_of_forall_add_one_eq hstep
  · intro hconst
    ext i
    rw [periodicLaplacian_mulVec, Pi.zero_apply, hconst (i + 1) i, hconst (i - 1) i]
    ring

/-- Strict positivity of the periodic Laplacian quadratic form on nonzero zero-mean vectors. -/
theorem dotProduct_periodicLaplacian_mulVec_pos {N : ℕ} [NeZero N] {x : ZMod N → ℝ}
    (hmean : ∑ i : ZMod N, x i = 0) (hx : x ≠ 0) :
    0 < dotProduct x (periodicLaplacian N *ᵥ x) := by
  have hnonneg : 0 ≤ dotProduct x (periodicLaplacian N *ᵥ x) := by
    rw [dotProduct_periodicLaplacian_mulVec]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hx ?_
  have henergy : ∑ i : ZMod N, (x (i + 1) - x i) ^ 2 = 0 := by
    rw [← dotProduct_periodicLaplacian_mulVec, ← hzero]
  have hstep : ∀ i : ZMod N, x (i + 1) = x i := fun i ↦ by
    have hsq : (x (i + 1) - x i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp henergy i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hconst := eq_const_of_forall_add_one_eq hstep
  ext i
  rw [Pi.zero_apply]
  have hsum : ∑ j : ZMod N, x j = (N : ℝ) * x i := by
    calc ∑ j : ZMod N, x j = ∑ _j : ZMod N, x i := Finset.sum_congr rfl fun j _ ↦ hconst j i
      _ = (N : ℝ) * x i := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [hmean] at hsum
  exact (mul_eq_zero.mp hsum.symm).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne N))

/-- The orthogonal projection matrix onto the zero-mean subspace of `ZMod N → ℝ`:
`P_N = I - (1 / N) • J`. -/
noncomputable def zeroMeanProj (N : ℕ) : Matrix (ZMod N) (ZMod N) ℝ :=
  1 - (1 / (N : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ)

theorem zeroMeanProj_def (N : ℕ) :
    zeroMeanProj N = 1 - (1 / (N : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem zeroMeanProj_apply (N : ℕ) (i j : ZMod N) :
    zeroMeanProj N i j = (if i = j then (1 : ℝ) else 0) - 1 / (N : ℝ) := by
  rw [zeroMeanProj_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, mul_one]

/-- `Matrix.zeroMeanProj N` is symmetric. -/
theorem isSymm_zeroMeanProj (N : ℕ) : (zeroMeanProj N).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  simp only [zeroMeanProj_apply, eq_comm (a := i)]

/-- Matrix-vector action of `Matrix.zeroMeanProj N`:
`(P_N *ᵥ x) i = x i - (∑ j, x j) / N`. -/
theorem zeroMeanProj_mulVec (N : ℕ) [NeZero N] (x : ZMod N → ℝ) (i : ZMod N) :
    (zeroMeanProj N *ᵥ x) i = x i - (∑ j : ZMod N, x j) / (N : ℝ) := by
  simp only [mulVec, dotProduct, zeroMeanProj_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, one_div_mul_eq_div,
    ← Finset.sum_div]

/-- Every vector in the range of `Matrix.zeroMeanProj N` has zero mean. -/
theorem sum_zeroMeanProj_mulVec (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    ∑ i : ZMod N, (zeroMeanProj N *ᵥ x) i = 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp_rw [zeroMeanProj_mulVec, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  field_simp
  ring

/-- `Matrix.zeroMeanProj N` is idempotent: `P_N * P_N = P_N`. -/
@[simp]
theorem zeroMeanProj_mul_self (N : ℕ) [NeZero N] :
    zeroMeanProj N * zeroMeanProj N = zeroMeanProj N := by
  ext i j
  have h : (zeroMeanProj N * zeroMeanProj N) i j =
      (zeroMeanProj N *ᵥ (zeroMeanProj N *ᵥ Pi.single j (1 : ℝ))) i := by
    rw [mulVec_mulVec, mulVec_single_one, col_apply]
  rw [h, zeroMeanProj_mulVec, sum_zeroMeanProj_mulVec, zero_div, sub_zero, mulVec_single_one,
    col_apply]

/-- Right absorption of `Matrix.zeroMeanProj N` by `Matrix.periodicLaplacian N`:
`L_N * P_N = L_N`. -/
@[simp]
theorem periodicLaplacian_mul_zeroMeanProj (N : ℕ) [NeZero N] :
    periodicLaplacian N * zeroMeanProj N = periodicLaplacian N := by
  ext i j
  rw [Matrix.mul_apply]
  have hsum : ∑ k : ZMod N, periodicLaplacian N i k * zeroMeanProj N k j =
      periodicLaplacian N i j -
        (1 / (N : ℝ)) * (periodicLaplacian N *ᵥ (fun _ ↦ (1 : ℝ))) i := by
    simp only [zeroMeanProj_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, mulVec, dotProduct, mul_comm _ (1 / (N : ℝ)),
      ← Finset.mul_sum]
  rw [hsum, periodicLaplacian_mulVec_const, Pi.zero_apply, mul_zero, sub_zero]

/-- Left absorption of `Matrix.zeroMeanProj N` by `Matrix.periodicLaplacian N`:
`P_N * L_N = L_N`. -/
@[simp]
theorem zeroMeanProj_mul_periodicLaplacian (N : ℕ) [NeZero N] :
    zeroMeanProj N * periodicLaplacian N = periodicLaplacian N := by
  have h := congrArg Matrix.transpose (periodicLaplacian_mul_zeroMeanProj N)
  rwa [transpose_mul, (isSymm_zeroMeanProj N).eq, (isSymm_periodicLaplacian N).eq] at h

/-- Fixed-point characterization of `Matrix.zeroMeanProj N`:
`P_N *ᵥ x = x ↔ ∑ i, x i = 0`. -/
theorem zeroMeanProj_mulVec_eq_self_iff (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    zeroMeanProj N *ᵥ x = x ↔ ∑ i : ZMod N, x i = 0 := by
  constructor
  · intro hx
    rw [← hx]
    exact sum_zeroMeanProj_mulVec N x
  · intro hmean
    ext i
    rw [zeroMeanProj_mulVec, hmean, zero_div, sub_zero]

end PeriodicLaplacian

/-! ### 2. Cyclic Discrete Fourier Spectral Diagonalization -/

section CyclicDFT

/-- The `k`-th eigenvalue of `Matrix.periodicLaplacian N`:
`λ_k(L_N) = 4 sin²(π k.val / N)`. -/
noncomputable def periodicLaplacianEig (N : ℕ) (k : ZMod N) : ℝ :=
  4 * Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) ^ 2

theorem periodicLaplacianEig_def (N : ℕ) (k : ZMod N) :
    periodicLaplacianEig N k = 4 * Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) ^ 2 := by rfl

/-- Cosine form of `Matrix.periodicLaplacianEig`:
`λ_k(L_N) = 2 - 2 cos(2 π k.val / N)`. -/
theorem periodicLaplacianEig_eq_two_sub_two_cos (N : ℕ) (k : ZMod N) :
    periodicLaplacianEig N k = 2 - 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) := by
  rw [periodicLaplacianEig_def]
  have h2 : 2 * Real.pi * (k.val : ℝ) / (N : ℝ) = 2 * (Real.pi * (k.val : ℝ) / (N : ℝ)) := by ring
  rw [h2, Real.cos_two_mul, Real.cos_sq']; ring

/-- The zero-frequency eigenvalue vanishes: `λ_0(L_N) = 0`. -/
@[simp]
theorem periodicLaplacianEig_zero (N : ℕ) : periodicLaplacianEig N 0 = 0 := by
  rw [periodicLaplacianEig_def, ZMod.val_zero]; simp

/-- Every nonzero frequency mode has a strictly positive eigenvalue: `k ≠ 0 → 0 < λ_k(L_N)`. -/
theorem periodicLaplacianEig_pos {N : ℕ} [NeZero N] {k : ZMod N} (hk : k ≠ 0) :
    0 < periodicLaplacianEig N k := by
  rw [periodicLaplacianEig_def]
  have hval_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦ hk ((ZMod.val_eq_zero k).mp h0)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hpos : 0 < Real.pi * (k.val : ℝ) / (N : ℝ) := by positivity
  have hlt : Real.pi * (k.val : ℝ) / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hN_pos]
    have hlt' : (k.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt k)
    nlinarith [Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  positivity

/-- Characterization of the zero eigenvalue: `λ_k(L_N) = 0 ↔ k = 0`. -/
theorem periodicLaplacianEig_eq_zero_iff {N : ℕ} [NeZero N] {k : ZMod N} :
    periodicLaplacianEig N k = 0 ↔ k = 0 :=
  ⟨fun h0 ↦ by by_contra hk; exact (periodicLaplacianEig_pos hk).ne' h0,
    fun h ↦ h ▸ periodicLaplacianEig_zero N⟩

/-- Every eigenvalue of `Matrix.periodicLaplacian N` is nonnegative. -/
theorem periodicLaplacianEig_nonneg (N : ℕ) (k : ZMod N) :
    0 ≤ periodicLaplacianEig N k := by
  rw [periodicLaplacianEig_def]; positivity

/-- Sharp spectral upper bound: every eigenvalue of `Matrix.periodicLaplacian N` satisfies
`λ_k(L_N) ≤ 4`. -/
theorem periodicLaplacianEig_le_four (N : ℕ) (k : ZMod N) :
    periodicLaplacianEig N k ≤ 4 := by
  rw [periodicLaplacianEig_def]
  linarith [Real.sin_sq_le_one (Real.pi * (k.val : ℝ) / (N : ℝ))]

/-- Complex matrix-vector action of `Matrix.periodicLaplacian N`:
`((L_N).map Complex.ofReal *ᵥ z) i = 2 * z i - z (i + 1) - z (i - 1)`. -/
theorem periodicLaplacian_map_ofReal_mulVec (N : ℕ) [NeZero N] (z : ZMod N → ℂ) (i : ZMod N) :
    ((periodicLaplacian N).map Complex.ofReal *ᵥ z) i = 2 * z i - z (i + 1) - z (i - 1) := by
  simp only [mulVec, dotProduct, map_apply, periodicLaplacian_apply, Complex.ofReal_sub,
    sub_mul, Finset.sum_sub_distrib]
  simp only [apply_ite Complex.ofReal, Complex.ofReal_ofNat, Complex.ofReal_zero,
    Complex.ofReal_one, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma two_sub_stdAddChar_sub_neg (N : ℕ) [NeZero N] (k : ZMod N) :
    (2 : ℂ) - ZMod.stdAddChar k - ZMod.stdAddChar (-k) = (periodicLaplacianEig N k : ℂ) := by
  have hk : k = ((k.val : ℤ) : ZMod N) := by simp
  have hadd : ZMod.stdAddChar k + ZMod.stdAddChar (-k) =
      (2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) : ℂ) := by
    conv_lhs => rw [hk, ← Int.cast_neg, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    push_cast
    rw [Complex.cos]
    have h1 : 2 * (Real.pi : ℂ) * (k.val : ℂ) / (N : ℂ) * Complex.I =
        2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) / (N : ℂ) := by ring
    have h2 : -(2 * (Real.pi : ℂ) * (k.val : ℂ) / (N : ℂ)) * Complex.I =
        2 * (Real.pi : ℂ) * Complex.I * -(k.val : ℂ) / (N : ℂ) := by ring
    rw [h1, h2]
    ring
  rw [periodicLaplacianEig_eq_two_sub_two_cos, Complex.ofReal_sub, Complex.ofReal_ofNat,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination -hadd

/-- **Complex cyclic DFT diagonalization of `Matrix.periodicLaplacian`**:
for every `z : ZMod N → ℂ` and `k : ZMod N`,
`𝓕 (L_N *ᵥ z) k = λ_k(L_N) * 𝓕 z k`. -/
theorem dft_periodicLaplacian_map_mulVec (N : ℕ) [NeZero N] (z : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft ((periodicLaplacian N).map Complex.ofReal *ᵥ z) k =
      (periodicLaplacianEig N k : ℂ) * ZMod.dft z k := by
  have hfun : (periodicLaplacian N).map Complex.ofReal *ᵥ z =
      (2 : ℂ) • z - ZMod.cyclicTranslate (-1) z - ZMod.cyclicTranslate 1 z := by
    ext i
    rw [periodicLaplacian_map_ofReal_mulVec, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, ZMod.cyclicTranslate_apply, ZMod.cyclicTranslate_apply, sub_neg_eq_add]
  rw [hfun, map_sub, map_sub, map_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ZMod.dft_cyclicTranslate, ZMod.dft_cyclicTranslate, smul_eq_mul, smul_eq_mul]
  simp only [neg_mul, one_mul, neg_neg]
  rw [← two_sub_stdAddChar_sub_neg]
  ring

/-- **Real cyclic DFT diagonalization of `Matrix.periodicLaplacian`**:
for every `x : ZMod N → ℝ` and `k : ZMod N`,
`𝓕 (fun i ↦ ((L_N *ᵥ x) i : ℂ)) k = λ_k(L_N) * 𝓕 (fun i ↦ (x i : ℂ)) k`. -/
theorem dft_periodicLaplacian_mulVec (N : ℕ) [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) :
    ZMod.dft (fun i ↦ ((periodicLaplacian N *ᵥ x) i : ℂ)) k =
      (periodicLaplacianEig N k : ℂ) * ZMod.dft (fun i ↦ (x i : ℂ)) k := by
  have hcoe : (fun i ↦ ((periodicLaplacian N *ᵥ x) i : ℂ)) =
      (periodicLaplacian N).map Complex.ofReal *ᵥ (fun j ↦ (x j : ℂ)) := by
    ext i
    rw [periodicLaplacian_mulVec, periodicLaplacian_map_ofReal_mulVec]
    push_cast
    rfl
  rw [hcoe, dft_periodicLaplacian_map_mulVec]

/-- **Plancherel Dirichlet-energy identity for `Matrix.periodicLaplacian`**:
`x ⬝ᵥ (L_N *ᵥ x) = N⁻¹ ∑ k, λ_k(L_N) * ‖𝓕 x k‖²`. -/
theorem dotProduct_periodicLaplacian_mulVec_eq_sum_dft (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    dotProduct x (periodicLaplacian N *ᵥ x) =
      (N : ℝ)⁻¹ * ∑ k : ZMod N,
        periodicLaplacianEig N k * ‖ZMod.dft (fun i ↦ (x i : ℂ)) k‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hre := congrArg Complex.re
    (ZMod.sum_inner_dft_eq (fun i ↦ (x i : ℂ)) (fun i ↦ ((periodicLaplacian N *ᵥ x) i : ℂ)))
  have hlhs : (∑ k : ZMod N,
      ⟪ZMod.dft (fun i ↦ (x i : ℂ)) k,
       ZMod.dft (fun i ↦ ((periodicLaplacian N *ᵥ x) i : ℂ)) k⟫_ℂ).re =
      ∑ k : ZMod N, periodicLaplacianEig N k * ‖ZMod.dft (fun i ↦ (x i : ℂ)) k‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dft_periodicLaplacian_mulVec]
    change (⟪ZMod.dft (fun i ↦ (x i : ℂ)) k,
      (periodicLaplacianEig N k : ℂ) • ZMod.dft (fun i ↦ (x i : ℂ)) k⟫_ℂ).re = _
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hrhs : ((N : ℂ) * ∑ j : ZMod N,
      ⟪(x j : ℂ), ((periodicLaplacian N *ᵥ x) j : ℂ)⟫_ℂ).re =
      (N : ℝ) * dotProduct x (periodicLaplacian N *ᵥ x) := by
    have hinner : ∀ j : ZMod N,
        ⟪(x j : ℂ), ((periodicLaplacian N *ᵥ x) j : ℂ)⟫_ℂ =
          ((x j * (periodicLaplacian N *ᵥ x) j : ℝ) : ℂ) := fun j ↦ by
      rw [RCLike.inner_apply, Complex.conj_ofReal]
      push_cast
      ring
    simp_rw [hinner, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    rfl
  rw [hlhs, hrhs] at hre
  rw [hre, inv_mul_cancel_left₀ hN]

end CyclicDFT

/-! ### 3. Cell-Centered 1D Finite-Volume Dirichlet Laplacian on `Fin N` -/

section FVDirichlet

/-- The `N × (N + 1)` cell-to-face incidence matrix for the 1D cell-centered finite-volume
Dirichlet Laplacian on `Fin N`, weighting the two boundary faces (`f = 0` and `f = N`) by `±√2`
to reflect half-cell distances `h / 2` uniformly for all `N : ℕ` (including `N = 0, 1, 2`). -/
noncomputable def fvDirichletDiffMatrix (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) ℝ :=
  Matrix.of fun i f ↦
    (if f.val = i.val then (if i.val = 0 then -Real.sqrt 2 else -1) else 0) +
    (if f.val = i.val + 1 then (if i.val + 1 = N then Real.sqrt 2 else 1) else 0)

theorem fvDirichletDiffMatrix_def (N : ℕ) :
    fvDirichletDiffMatrix N =
      Matrix.of fun i f ↦
        (if f.val = i.val then (if i.val = 0 then -Real.sqrt 2 else -1) else 0) +
        (if f.val = i.val + 1 then (if i.val + 1 = N then Real.sqrt 2 else 1) else 0) := by rfl

@[simp, grind =]
theorem fvDirichletDiffMatrix_apply (N : ℕ) (i : Fin N) (f : Fin (N + 1)) :
    fvDirichletDiffMatrix N i f =
      (if f.val = i.val then (if i.val = 0 then -Real.sqrt 2 else -1) else 0) +
      (if f.val = i.val + 1 then (if i.val + 1 = N then Real.sqrt 2 else 1) else 0) := by rfl

/-- The cell-centered 1D finite-volume Dirichlet Laplacian on `Fin N`, factored as `B_N * B_Nᵀ`. -/
noncomputable def fvDirichletLaplacian (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fvDirichletDiffMatrix N * (fvDirichletDiffMatrix N)ᵀ

theorem fvDirichletLaplacian_def (N : ℕ) :
    fvDirichletLaplacian N = fvDirichletDiffMatrix N * (fvDirichletDiffMatrix N)ᵀ := by rfl

private lemma sum_fvDirichletDiffMatrix_mul (N : ℕ) (i : Fin N) (g : Fin (N + 1) → ℝ) :
    (∑ f : Fin (N + 1), fvDirichletDiffMatrix N i f * g f) =
      (if i.val = 0 then -Real.sqrt 2 else -1) * g i.castSucc +
      (if i.val + 1 = N then Real.sqrt 2 else 1) * g i.succ := by
  simp_rw [fvDirichletDiffMatrix_apply, add_mul, Finset.sum_add_distrib]
  have h1 : ∀ f : Fin (N + 1), (f.val = i.val) ↔ (f = i.castSucc) := fun f ↦ by
    rw [Fin.ext_iff, Fin.val_castSucc]
  have h2 : ∀ f : Fin (N + 1), (f.val = i.val + 1) ↔ (f = i.succ) := fun f ↦ by
    rw [Fin.ext_iff, Fin.val_succ]
  simp_rw [h1, h2, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma fvDirichletDiffMatrix_transpose_mulVec_zero {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    ((fvDirichletDiffMatrix N)ᵀ *ᵥ x) ⟨0, Nat.succ_pos N⟩ = -Real.sqrt 2 * x ⟨0, hN⟩ := by
  simp only [mulVec, dotProduct, transpose_apply, fvDirichletDiffMatrix_apply]
  have hsimp : ∀ i : Fin N,
      ((if (0 : ℕ) = i.val then (if i.val = 0 then -Real.sqrt 2 else -1) else 0) +
       (if (0 : ℕ) = i.val + 1 then (if i.val + 1 = N then Real.sqrt 2 else 1) else 0)) * x i =
      if i = ⟨0, hN⟩ then -Real.sqrt 2 * x i else 0 := fun i ↦ by
    by_cases hi : i = ⟨0, hN⟩
    · subst hi; simp
    · have hi0 : ¬ ((0 : ℕ) = i.val) := fun h ↦ hi (Fin.ext h.symm)
      simp [hi, hi0]
  simp_rw [hsimp, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma fvDirichletDiffMatrix_transpose_mulVec_last {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    ((fvDirichletDiffMatrix N)ᵀ *ᵥ x) ⟨N, Nat.lt_succ_self N⟩ =
      Real.sqrt 2 * x ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
  simp only [mulVec, dotProduct, transpose_apply, fvDirichletDiffMatrix_apply]
  have hsimp : ∀ i : Fin N,
      ((if N = i.val then (if i.val = 0 then -Real.sqrt 2 else -1) else 0) +
       (if N = i.val + 1 then (if i.val + 1 = N then Real.sqrt 2 else 1) else 0)) * x i =
      if i = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ then Real.sqrt 2 * x i else 0 := fun i ↦ by
    have hlt : ¬ (N = i.val) := Nat.ne_of_gt i.isLt
    by_cases hi : i = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    · subst hi; have hlast : N - 1 + 1 = N := Nat.sub_add_cancel hN; simp [hlt, hlast]
    · have hne : ¬ (N = i.val + 1) := fun h ↦ hi (Fin.ext (by dsimp; omega)); simp [hi, hlt, hne]
  simp_rw [hsimp, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma fvDirichletDiffMatrix_transpose_mulVec_interior {N : ℕ} {k : ℕ} (hk : k + 1 < N)
    (x : Fin N → ℝ) :
    ((fvDirichletDiffMatrix N)ᵀ *ᵥ x) ⟨k + 1, by omega⟩ =
      x ⟨k, by omega⟩ - x ⟨k + 1, hk⟩ := by
  simp only [mulVec, dotProduct, transpose_apply, fvDirichletDiffMatrix_apply, add_mul,
    Finset.sum_add_distrib]
  have h1 : ∀ i : Fin N,
      (if k + 1 = i.val then (if i.val = 0 then -Real.sqrt 2 else -1) else 0) * x i =
      if i = ⟨k + 1, hk⟩ then -x i else 0 := fun i ↦ by
    by_cases hi : i = ⟨k + 1, hk⟩
    · subst hi; simp
    · have hne : ¬ (k + 1 = i.val) := fun h ↦ hi (Fin.ext h.symm); simp [hi, hne]
  have h2 : ∀ i : Fin N,
      (if k + 1 = i.val + 1 then (if i.val + 1 = N then Real.sqrt 2 else 1) else 0) * x i =
      if i = ⟨k, by omega⟩ then x i else 0 := fun i ↦ by
    by_cases hi : i = ⟨k, by omega⟩
    · subst hi
      have hneN : ¬ (k + 1 = N) := by omega
      simp [hneN]
    · have hne : ¬ (k = i.val) := fun h ↦ hi (Fin.ext h.symm); simp [hi, hne]
  simp_rw [h1, h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- `(fvDirichletDiffMatrix N)ᵀ` has injective matrix-vector action `mulVec` for every `N : ℕ`. -/
theorem fvDirichletDiffMatrix_transpose_mulVec_injective (N : ℕ) :
    Function.Injective (fvDirichletDiffMatrix N)ᵀ.mulVec := by
  intro x y hxy
  have hsub : (fvDirichletDiffMatrix N)ᵀ *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  have hz : ∀ k : ℕ, (hk : k < N) → (x - y) ⟨k, hk⟩ = 0 := fun k ↦ by
    induction k with
    | zero =>
      intro h0
      have hrow := congrFun hsub ⟨0, Nat.succ_pos N⟩
      rw [fvDirichletDiffMatrix_transpose_mulVec_zero h0, Pi.zero_apply] at hrow
      exact (mul_eq_zero.mp hrow).resolve_left (neg_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos))
    | succ k ih =>
      intro hk
      have hrow := congrFun hsub ⟨k + 1, by omega⟩
      rw [fvDirichletDiffMatrix_transpose_mulVec_interior hk, Pi.zero_apply,
        ih (by omega), zero_sub, neg_eq_zero] at hrow
      exact hrow
  ext i
  exact sub_eq_zero.mp (hz i.val i.isLt)

/-- `Matrix.fvDirichletLaplacian N` is symmetric for every `N : ℕ`. -/
theorem isSymm_fvDirichletLaplacian (N : ℕ) : (fvDirichletLaplacian N).IsSymm := by
  rw [IsSymm, fvDirichletLaplacian_def, transpose_mul, transpose_transpose]

/-- `Matrix.fvDirichletLaplacian N` is symmetric positive definite for every `N : ℕ`. -/
theorem posDef_fvDirichletLaplacian (N : ℕ) : (fvDirichletLaplacian N).PosDef := by
  have h := (PosDef.one (n := Fin (N + 1)) (R := ℝ)).conjTranspose_mul_mul_same
    (fvDirichletDiffMatrix_transpose_mulVec_injective N)
  simpa only [fvDirichletLaplacian_def, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose, Matrix.mul_one] using h

/-- Uniform entry formula for `Matrix.fvDirichletLaplacian N`, valid for all `N : ℕ` (including
`N = 1`, where the sole diagonal entry is `4`, and `N ≥ 2`, where boundary diagonals are `3` and
interior diagonals are `2`). -/
@[simp, grind =]
theorem fvDirichletLaplacian_apply (N : ℕ) (i j : Fin N) :
    fvDirichletLaplacian N i j =
      if i = j then (if i.val = 0 then (2 : ℝ) else 1) + (if i.val + 1 = N then 2 else 1)
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
      else 0 := by
  rw [fvDirichletLaplacian_def, Matrix.mul_apply]
  simp only [transpose_apply]
  rw [sum_fvDirichletDiffMatrix_mul N i (fun f ↦ fvDirichletDiffMatrix N j f)]
  simp only [fvDirichletDiffMatrix_apply, Fin.val_castSucc, Fin.val_succ]
  by_cases hij : i = j
  · subst hij
    have hneq1 : ¬ (i.val = i.val + 1) := by omega
    have hneq2 : ¬ (i.val + 1 = i.val) := by omega
    simp only [ite_true, hneq1, hneq2, ite_false, add_zero, zero_add]
    split_ifs <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · have hval_ne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hval_ne' : i.val + 1 ≠ j.val + 1 := by omega
    by_cases h1 : i.val + 1 = j.val
    · have h1a : ¬ (i.val = j.val + 1) := by omega
      have h0 : ¬ (j.val = 0) := by omega
      have hN : ¬ (i.val + 1 = N) := by omega
      rw [ite_eq_right hij, ite_eq_left (Or.inl h1), ite_eq_right hval_ne, ite_eq_right h1a,
        ite_eq_left h1, ite_eq_right hval_ne', ite_eq_right hN, ite_eq_right h0]
      ring
    · by_cases h2 : j.val + 1 = i.val
      · have h0 : ¬ (i.val = 0) := by omega
        have hN : ¬ (j.val + 1 = N) := by omega
        rw [ite_eq_right hij, ite_eq_left (Or.inr h2), ite_eq_right hval_ne,
          ite_eq_left h2.symm, ite_eq_right h1, ite_eq_right hval_ne', ite_eq_right h0,
          ite_eq_right hN]
        ring
      · have h1a : ¬ (i.val = j.val + 1) := fun h ↦ h2 h.symm
        rw [ite_eq_right hij, ite_eq_right (not_or.mpr ⟨h1, h2⟩), ite_eq_right hval_ne,
          ite_eq_right h1a, ite_eq_right h1, ite_eq_right hval_ne']
        ring

/-- For `N = 1`, `fvDirichletLaplacian 1` is the `1 × 1` matrix with entry `4`. -/
theorem fvDirichletLaplacian_one :
    fvDirichletLaplacian 1 = Matrix.of fun _ _ ↦ (4 : ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [fvDirichletLaplacian_apply]
  norm_num

/-- Left boundary stencil of `Matrix.fvDirichletLaplacian N` for `N ≥ 2`:
`(L_N *ᵥ x) 0 = 3 * x 0 - x 1`. -/
theorem fvDirichletLaplacian_mulVec_zero {N : ℕ} (hN : 2 ≤ N) (x : Fin N → ℝ) :
    (fvDirichletLaplacian N *ᵥ x) ⟨0, by omega⟩ =
      3 * x ⟨0, by omega⟩ - x ⟨1, by omega⟩ := by
  rw [fvDirichletLaplacian_def, ← mulVec_mulVec, mulVec, dotProduct,
    sum_fvDirichletDiffMatrix_mul]
  have hne1 : ¬ ((0 : ℕ) + 1 = N) := by omega
  simp only [ite_true, hne1, ite_false]
  change -Real.sqrt 2 * ((fvDirichletDiffMatrix N)ᵀ *ᵥ x) ⟨0, Nat.succ_pos N⟩ +
      1 * ((fvDirichletDiffMatrix N)ᵀ *ᵥ x) ⟨0 + 1, by omega⟩ = _
  rw [fvDirichletDiffMatrix_transpose_mulVec_zero (by omega),
    fvDirichletDiffMatrix_transpose_mulVec_interior (k := 0) (by omega)]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : (⟨0 + 1, by omega⟩ : Fin N) = ⟨1, by omega⟩ := rfl
  rw [h1]
  linear_combination x ⟨0, by omega⟩ * hsq

/-- Right boundary stencil of `Matrix.fvDirichletLaplacian N` for `N ≥ 2`:
`(L_N *ᵥ x) (N - 1) = 3 * x (N - 1) - x (N - 2)`. -/
theorem fvDirichletLaplacian_mulVec_last {N : ℕ} (hN : 2 ≤ N) (x : Fin N → ℝ) :
    (fvDirichletLaplacian N *ᵥ x) ⟨N - 1, by omega⟩ =
      3 * x ⟨N - 1, by omega⟩ - x ⟨N - 2, by omega⟩ := by
  rw [fvDirichletLaplacian_def, ← mulVec_mulVec, mulVec, dotProduct,
    sum_fvDirichletDiffMatrix_mul]
  have hne0 : ¬ (N - 1 = 0) := by omega
  have hlast : N - 1 + 1 = N := by omega
  simp only [hne0, hlast, ite_true, ite_false]
  have hcast : (⟨N - 1, by omega⟩ : Fin N).castSucc = ⟨(N - 2) + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hsucc : (⟨N - 1, by omega⟩ : Fin N).succ = ⟨N, Nat.lt_succ_self N⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hcast, hsucc, fvDirichletDiffMatrix_transpose_mulVec_interior (k := N - 2) (by omega),
    fvDirichletDiffMatrix_transpose_mulVec_last (by omega)]
  have hidx : (⟨(N - 2) + 1, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [hidx]
  linear_combination x ⟨N - 1, by omega⟩ * hsq

/-- Interior stencil of `Matrix.fvDirichletLaplacian N`: for every `i : Fin N` with
`0 < i.1` and `i.1 + 1 < N`, `(L_N *ᵥ x) i = 2 * x i - x (i - 1) - x (i + 1)`. -/
theorem fvDirichletLaplacian_mulVec_interior {N : ℕ} (x : Fin N → ℝ) (i : Fin N)
    (hi0 : 0 < i.val) (hiN : i.val + 1 < N) :
    (fvDirichletLaplacian N *ᵥ x) i =
      2 * x i - x ⟨i.val - 1, by omega⟩ - x ⟨i.val + 1, hiN⟩ := by
  rw [fvDirichletLaplacian_def, ← mulVec_mulVec, mulVec, dotProduct,
    sum_fvDirichletDiffMatrix_mul]
  have hne0 : ¬ (i.val = 0) := by omega
  have hneN : ¬ (i.val + 1 = N) := by omega
  simp only [hne0, hneN, ite_false]
  have hcast : i.castSucc = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  have hsucc : i.succ = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp)
  rw [hcast, hsucc, fvDirichletDiffMatrix_transpose_mulVec_interior (k := i.val - 1) (by omega),
    fvDirichletDiffMatrix_transpose_mulVec_interior (k := i.val) hiN]
  have hidx1 : (⟨(i.val - 1) + 1, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
  have hidx2 : (⟨i.val, by omega⟩ : Fin N) = i := Fin.ext rfl
  rw [hidx1, hidx2]
  ring

/-- The inhomogeneous Dirichlet boundary-flux vector `(2 * T_L) • e_0 + (2 * T_R) • e_{N - 1}` for
the cell-centered 1D finite-volume Dirichlet Laplacian on `Fin N`, defined uniformly for all
`N : ℕ` (including `N = 1`, where cell `0` receives `2 * T_L + 2 * T_R`). -/
def fvDirichletBoundaryFlux (N : ℕ) (T_L T_R : ℝ) (i : Fin N) : ℝ :=
  (if i.val = 0 then 2 * T_L else 0) + (if i.val + 1 = N then 2 * T_R else 0)

theorem fvDirichletBoundaryFlux_def (N : ℕ) (T_L T_R : ℝ) :
    fvDirichletBoundaryFlux N T_L T_R =
      fun i : Fin N ↦ (if i.val = 0 then 2 * T_L else 0) + (if i.val + 1 =
        N then 2 * T_R else 0) := by
  rfl

@[simp, grind =]
theorem fvDirichletBoundaryFlux_apply (N : ℕ) (T_L T_R : ℝ) (i : Fin N) :
    fvDirichletBoundaryFlux N T_L T_R i =
      (if i.val = 0 then 2 * T_L else 0) + (if i.val + 1 = N then 2 * T_R else 0) := by rfl

/-- Basis-vector representation of `Matrix.fvDirichletBoundaryFlux` for `[NeZero N]`:
`b = (2 * T_L) • e_0 + (2 * T_R) • e_{N - 1}`. -/
theorem fvDirichletBoundaryFlux_eq_single_add_single (N : ℕ) [NeZero N] (T_L T_R : ℝ) :
    fvDirichletBoundaryFlux N T_L T_R =
      (2 * T_L) • Pi.single (⟨0, NeZero.pos N⟩ : Fin N) (1 : ℝ) +
      (2 * T_R) • Pi.single (⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ : Fin N) (1 : ℝ) := by
  ext i
  rw [fvDirichletBoundaryFlux_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, Pi.single_apply, Pi.single_apply]
  have hN : 0 < N := NeZero.pos N
  have h1 : (i = ⟨0, hN⟩) ↔ (i.val = 0) := by rw [Fin.ext_iff]
  have h2 : (i = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) ↔ (i.val + 1 = N) := by
    rw [Fin.ext_iff]; dsimp; omega
  simp only [h1, h2]
  split_ifs <;> ring

/-- **Exact linear-profile reproduction for the finite-volume Dirichlet Laplacian**:
evaluating `fvDirichletLaplacian N` on the cell-centered affine profile
`x i = T_L + (T_R - T_L) * (i + 1/2) / N` yields `fvDirichletBoundaryFlux N T_L T_R` identically
for every `N : ℕ` (including `N = 1`). -/
theorem fvDirichletLaplacian_mulVec_linearProfile (N : ℕ) (T_L T_R : ℝ) :
    fvDirichletLaplacian N *ᵥ
      (fun i : Fin N ↦ T_L + (T_R - T_L) * ((i.val : ℝ) + 1 / 2) / (N : ℝ)) =
      fvDirichletBoundaryFlux N T_L T_R := by
  let x : Fin N → ℝ := fun i ↦ T_L + (T_R - T_L) * ((i.val : ℝ) + 1 / 2) / (N : ℝ)
  ext i
  have hN_pos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  by_cases h1 : N = 1
  · subst h1
    fin_cases i
    change (fvDirichletLaplacian 1 *ᵥ x) 0 = fvDirichletBoundaryFlux 1 T_L T_R 0
    rw [fvDirichletLaplacian_one, mulVec, dotProduct, Fin.sum_univ_one]
    simp only [of_apply, fvDirichletBoundaryFlux_apply, Fin.val_zero, ite_true, Nat.zero_add, x]
    ring
  · have hN2 : 2 ≤ N := by omega
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, fvDirichletLaplacian_mulVec_zero hN2 x, fvDirichletBoundaryFlux_apply]
      have hneN : ¬ ((0 : ℕ) + 1 = N) := by omega
      simp only [ite_true, hneN, ite_false, add_zero, x]
      push_cast; field_simp; ring
    · by_cases hiN : i.val + 1 = N
      · have hi_eq : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq, fvDirichletLaplacian_mulVec_last hN2 x, fvDirichletBoundaryFlux_apply]
        have hne0 : ¬ (N - 1 = 0) := by omega
        have hlast : N - 1 + 1 = N := by omega
        simp only [hne0, ite_false, hlast, ite_true, zero_add, x]
        have hcast1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        have hcast2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
          rw [Nat.cast_sub hN2, Nat.cast_ofNat]
        rw [hcast1, hcast2]; field_simp; ring
      · have hi0' : 0 < i.val := Nat.pos_of_ne_zero hi0
        have hiN' : i.val + 1 < N := by omega
        rw [fvDirichletLaplacian_mulVec_interior x i hi0' hiN', fvDirichletBoundaryFlux_apply]
        simp only [hi0, hiN, ite_false, add_zero, x]
        have hcast : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_one]
        rw [hcast]; push_cast; field_simp; ring

/-- Residual form of exact linear-profile reproduction: `L_N *ᵥ x - b = 0`. -/
theorem fvDirichletLaplacian_mulVec_linearProfile_sub_eq_zero (N : ℕ) (T_L T_R : ℝ) :
    fvDirichletLaplacian N *ᵥ
      (fun i : Fin N ↦ T_L + (T_R - T_L) * ((i.val : ℝ) + 1 / 2) / (N : ℝ)) -
      fvDirichletBoundaryFlux N T_L T_R = 0 :=
  sub_eq_zero.mpr (fvDirichletLaplacian_mulVec_linearProfile N T_L T_R)

end FVDirichlet

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- On `ZMod 2`, the alternating vector `(1, -1)` is nonzero, has zero mean, and has strictly
positive periodic Laplacian energy `8 > 0`. -/
theorem periodicLaplacian_two_zeroMean_witness :
    let x : ZMod 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    (∑ i : ZMod 2, x i = 0) ∧ x ≠ 0 ∧
      dotProduct x (periodicLaplacian 2 *ᵥ x) = 8 ∧
      0 < dotProduct x (periodicLaplacian 2 *ᵥ x) := by
  intro x
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hsum : ∑ i : ZMod 2, x i = 0 := by
    rw [huniv, Finset.sum_pair h01]; simp only [x, ite_true, h10, ite_false]; norm_num
  have hne : x ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [x] at this
  have hquad : dotProduct x (periodicLaplacian 2 *ᵥ x) = 8 := by
    rw [dotProduct_periodicLaplacian_mulVec, huniv, Finset.sum_pair h01]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [x, zero_add, h11, ite_true, h10, ite_false]; norm_num
  exact ⟨hsum, hne, hquad, by linarith⟩

/-- On `ZMod 2`, the nonzero constant vector `(1, 1)` lies in the kernel of `periodicLaplacian 2`.
-/
theorem periodicLaplacian_two_const_in_ker :
    (fun _ : ZMod 2 ↦ (1 : ℝ)) ≠ 0 ∧
      periodicLaplacian 2 *ᵥ (fun _ : ZMod 2 ↦ (1 : ℝ)) = 0 :=
  ⟨fun h0 ↦ one_ne_zero (congrFun h0 0), periodicLaplacian_mulVec_const 2 1⟩

/-- Sharpness witness: `Matrix.periodicLaplacian 2` is positive semidefinite but NOT positive
definite. -/
theorem not_posDef_periodicLaplacian_two : ¬ (periodicLaplacian 2).PosDef := by
  intro hpd
  have hne : (fun _ : ZMod 2 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hpos := hpd.dotProduct_mulVec_pos hne
  rw [periodicLaplacian_mulVec_const, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Concrete eigenvalue witness on `ZMod 3`: `λ_1(L_3) = 3 > 0`, contrasting with `λ_0(L_3) = 0`.
-/
theorem periodicLaplacianEig_three_one :
    periodicLaplacianEig 3 1 = 3 ∧ 0 < periodicLaplacianEig 3 1 ∧
      periodicLaplacianEig 3 0 = 0 := by
  have h1 : periodicLaplacianEig 3 1 = 3 := by
    rw [periodicLaplacianEig_def]
    have hval : (1 : ZMod 3).val = 1 := rfl
    rw [hval, Nat.cast_one, mul_one, Nat.cast_ofNat, Real.sin_pi_div_three, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨h1, by linarith, periodicLaplacianEig_zero 3⟩

/-- Concrete eigenvalue witness on `ZMod 4`: `λ_1(L_4) = 2`. -/
theorem periodicLaplacianEig_four_one : periodicLaplacianEig 4 1 = 2 := by
  rw [periodicLaplacianEig_def]
  have hval : (1 : ZMod 4).val = 1 := rfl
  rw [hval, Nat.cast_one, mul_one, Nat.cast_ofNat, Real.sin_pi_div_four, div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Sharp upper-bound witness on `ZMod 4`: `λ_2(L_4) = 4` attains `periodicLaplacianEig_le_four`,
contrasting with `λ_0(L_4) = 0`. -/
theorem periodicLaplacianEig_four_two :
    periodicLaplacianEig 4 2 = 4 ∧ periodicLaplacianEig 4 0 = 0 := by
  refine ⟨?_, periodicLaplacianEig_zero 4⟩
  rw [periodicLaplacianEig_def]
  have hval : (2 : ZMod 4).val = 2 := rfl
  rw [hval, Nat.cast_ofNat, Nat.cast_ofNat]
  have harg : Real.pi * 2 / (4 : ℝ) = Real.pi / 2 := by ring
  rw [harg, Real.sin_pi_div_two]
  norm_num

private lemma sum_zmod_four (f : ZMod 4 → ℝ) :
    ∑ i : ZMod 4, f i = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- On `ZMod 4`, the alternating zero-mean vector `(1, -1, 1, -1)` has strictly positive quadratic
form `16 > 0`. -/
theorem periodicLaplacian_four_zeroMean_witness :
    let x : ZMod 4 → ℝ := fun i ↦ if i = 0 ∨ i = 2 then 1 else -1
    (∑ i : ZMod 4, x i = 0) ∧ x ≠ 0 ∧
      dotProduct x (periodicLaplacian 4 *ᵥ x) = 16 ∧
      0 < dotProduct x (periodicLaplacian 4 *ᵥ x) := by
  intro x
  have hne1 : ¬ ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) := by decide
  have hne3 : ¬ ((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2) := by decide
  have hsum : ∑ i : ZMod 4, x i = 0 := by
    rw [sum_zmod_four]
    simp only [x, true_or, or_true, ite_true, hne1, hne3, ite_false]
    norm_num
  have hne : x ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [x] at this
  have hquad : dotProduct x (periodicLaplacian 4 *ᵥ x) = 16 := by
    rw [dotProduct_periodicLaplacian_mulVec, sum_zmod_four]
    have hadd : (0 : ZMod 4) + 1 = 1 ∧ (1 : ZMod 4) + 1 = 2 ∧
        (2 : ZMod 4) + 1 = 3 ∧ (3 : ZMod 4) + 1 = 0 := by decide
    rw [hadd.1, hadd.2.1, hadd.2.2.1, hadd.2.2.2]
    simp only [x, true_or, or_true, ite_true, hne1, hne3, ite_false]
    norm_num
  exact ⟨hsum, hne, hquad, by linarith⟩

/-- Concrete `Fin 1` witness: `fvDirichletLaplacian 1 0 0 = 4` and
`(fvDirichletLaplacian 1).PosDef`. -/
theorem fvDirichletLaplacian_one_apply_zero :
    fvDirichletLaplacian 1 0 0 = 4 ∧ (fvDirichletLaplacian 1).PosDef :=
  ⟨by rw [fvDirichletLaplacian_one, of_apply], posDef_fvDirichletLaplacian 1⟩

/-- Concrete `Fin 2` witness: `fvDirichletLaplacian 2` has diagonal `3`, off-diagonal `-1`, and
is symmetric positive definite (contrasting with `not_posDef_periodicLaplacian_two`). -/
theorem fvDirichletLaplacian_two_diag_and_posDef :
    fvDirichletLaplacian 2 0 0 = 3 ∧
      fvDirichletLaplacian 2 0 1 = -1 ∧
      fvDirichletLaplacian 2 1 1 = 3 ∧
      (fvDirichletLaplacian 2).PosDef := by
  refine ⟨?_, ?_, ?_, posDef_fvDirichletLaplacian 2⟩
  · simp [fvDirichletLaplacian_apply]; norm_num
  · simp [fvDirichletLaplacian_apply]
  · simp [fvDirichletLaplacian_apply]; norm_num

/-- Concrete `Fin 3` witness: `fvDirichletLaplacian 3` has diagonal `[3, 2, 3]` and is symmetric
positive definite. -/
theorem fvDirichletLaplacian_three_diag_and_posDef :
    fvDirichletLaplacian 3 0 0 = 3 ∧
      fvDirichletLaplacian 3 1 1 = 2 ∧
      fvDirichletLaplacian 3 2 2 = 3 ∧
      (fvDirichletLaplacian 3).PosDef := by
  refine ⟨?_, ?_, ?_, posDef_fvDirichletLaplacian 3⟩
  · simp [fvDirichletLaplacian_apply]; norm_num
  · simp [fvDirichletLaplacian_apply]; norm_num
  · simp [fvDirichletLaplacian_apply]; norm_num

end Witnesses

end Matrix
