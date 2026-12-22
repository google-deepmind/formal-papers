/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian

/-!
# Discrete Neumann and Periodic Poincaré Inequalities

This module develops sharp discrete Poincaré inequalities in one dimension for both homogeneous
Neumann boundary conditions on `Fin N` and periodic boundary conditions on `ZMod N`, using the
exact DCT-II spectral diagonalization of `Matrix.neumannLaplacian1D` and the cyclic DFT
Plancherel diagonalization of `Matrix.periodicLaplacian`.

## Main definitions

* `PaperLib.Matrix.discreteMean`: arithmetic mean `(∑ j : Fin N, v j) / N` of a real vector on
  `Fin N` (totalized to `0` at `N = 0`).
* `PaperLib.Matrix.zmodMean`: arithmetic mean `(∑ j : ZMod N, x j) / N` of a real vector on
  `ZMod N` for `[NeZero N]`.

## Main results

* `PaperLib.Matrix.discreteMean_one`, `PaperLib.Matrix.discreteMean_const`,
  `PaperLib.Matrix.discreteMean_add`, `PaperLib.Matrix.discreteMean_sub`,
  `PaperLib.Matrix.discreteMean_smul`, `PaperLib.Matrix.sum_sub_discreteMean_eq_zero`,
  `PaperLib.Matrix.discreteMean_sub_discreteMean`: algebraic and centering identities for
  `PaperLib.Matrix.discreteMean`.
* `PaperLib.Matrix.zmodMean_one`, `PaperLib.Matrix.zmodMean_const`,
  `PaperLib.Matrix.zmodMean_add`, `PaperLib.Matrix.zmodMean_sub`,
  `PaperLib.Matrix.zmodMean_smul`, `PaperLib.Matrix.sum_sub_zmodMean_eq_zero`,
  `PaperLib.Matrix.zmodMean_sub_zmodMean`, `PaperLib.Matrix.zeroMeanProj_mulVec_eq_sub_zmodMean`:
  algebraic and centering identities for `PaperLib.Matrix.zmodMean` and `Matrix.zeroMeanProj`.
* `PaperLib.Matrix.dotProduct_sub_const_neumannLaplacian1D_mulVec`,
  `PaperLib.Matrix.dotProduct_sub_discreteMean_neumannLaplacian1D_mulVec`,
  `PaperLib.Matrix.dotProduct_neumannLaplacian1D_mulVec_eq_sum_dct`,
  `PaperLib.Matrix.four_mul_sin_sq_pi_div_two_mul_le_neumann_energy`,
  `PaperLib.Matrix.four_div_sq_mul_sin_sq_le_weighted_neumann_energy`: invariance of the Neumann
  Dirichlet energy under mean subtraction, the DCT-II Parseval energy formula, the sharp discrete
  Neumann Poincaré inequality with optimal spectral gap `4 sin²(π / (2 N))`, and its grid-scaled
  formulation with cell width `dv > 0`.
* `PaperLib.Matrix.dotProduct_sub_const_periodicLaplacian_mulVec`,
  `PaperLib.Matrix.dotProduct_sub_zmodMean_periodicLaplacian_mulVec`,
  `PaperLib.Matrix.four_mul_sin_sq_pi_div_le_periodicLaplacianEig`,
  `PaperLib.Matrix.four_mul_sin_sq_pi_div_le_periodic_energy`: invariance of the periodic Dirichlet
  energy under mean subtraction, the sharp nonzero-mode spectral gap `4 sin²(π / N) ≤ λ_k(L_N)`,
  and the sharp discrete periodic Poincaré inequality on `ZMod N`.

## Implementation notes

All results in this module are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Sharpness and non-vacuity examples on `Fin 2`,
`Fin 3`, and `ZMod 4` are verified as `private` theorems at the end of the module.

## References

* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007, DOI: `10.1137/1.9780898717839`.
* G. Plonka, D. Potts, G. Steidl, and M. Tasche, *Numerical Fourier Analysis*, Birkhäuser, 2018,
  DOI: `10.1007/978-3-030-04306-3`.
* G. Strang, *The discrete cosine transform*, SIAM Rev. **41** (1999), no. 1, 135–147,
  DOI: `10.1137/S0036144598336745`.
* Shiheng Zhang, Jingwei Hu, *A separable and asymptotic-preserving dynamical low-rank method
  for the Vlasov-Poisson-Fokker-Planck system*, arXiv:2601.11900 (2026) (source licensed under
  CC BY 4.0).

## Tags

discrete Poincaré inequality, Neumann Laplacian, periodic Laplacian, DCT-II, cyclic DFT,
spectral gap
-/

public section

open Matrix
open scoped BigOperators

namespace PaperLib.Matrix

/-! ### 1. Discrete Means on `Fin N` and `ZMod N` -/

section Means

/-- The arithmetic mean of a real vector `v : Fin N → ℝ`. -/
@[expose] noncomputable def discreteMean (N : ℕ) (v : Fin N → ℝ) : ℝ :=
  (∑ j : Fin N, v j) / (N : ℝ)

/-- Definitional unfolding of `PaperLib.Matrix.discreteMean`. -/
theorem discreteMean_def (N : ℕ) (v : Fin N → ℝ) :
    discreteMean N v = (∑ j : Fin N, v j) / (N : ℝ) :=
  rfl

/-- On a single node (`N = 1`), the discrete mean equals the sole entry `v 0`. -/
@[simp]
theorem discreteMean_one (v : Fin 1 → ℝ) : discreteMean 1 v = v 0 := by
  simp [discreteMean_def]

/-- The discrete mean of a constant vector `Function.const (Fin N) c` equals `c` when
`[NeZero N]`. -/
@[simp]
theorem discreteMean_const (N : ℕ) [NeZero N] (c : ℝ) :
    discreteMean N (Function.const (Fin N) c) = c := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [discreteMean_def, mul_div_cancel_left₀ _ hN]

/-- Additivity of `PaperLib.Matrix.discreteMean`. -/
theorem discreteMean_add (N : ℕ) (u v : Fin N → ℝ) :
    discreteMean N (u + v) = discreteMean N u + discreteMean N v := by
  simp [discreteMean_def, Finset.sum_add_distrib, add_div]

/-- Subtractivity of `PaperLib.Matrix.discreteMean`. -/
theorem discreteMean_sub (N : ℕ) (u v : Fin N → ℝ) :
    discreteMean N (u - v) = discreteMean N u - discreteMean N v := by
  simp [discreteMean_def, Finset.sum_sub_distrib, sub_div]

/-- Homogeneity of `PaperLib.Matrix.discreteMean`. -/
theorem discreteMean_smul (N : ℕ) (c : ℝ) (v : Fin N → ℝ) :
    discreteMean N (c • v) = c * discreteMean N v := by
  rw [discreteMean_def, discreteMean_def]
  simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

/-- Subtracting `PaperLib.Matrix.discreteMean N v` from every entry produces a vector with sum
`0`. -/
theorem sum_sub_discreteMean_eq_zero (N : ℕ) (v : Fin N → ℝ) :
    ∑ j : Fin N, (v j - discreteMean N v) = 0 := by
  cases N with
  | zero => simp
  | succ n =>
    have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simp only [discreteMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hN, sub_self]

/-- Centering `v` by its discrete mean produces a vector with discrete mean `0`. -/
@[simp]
theorem discreteMean_sub_discreteMean (N : ℕ) (v : Fin N → ℝ) :
    discreteMean N (v - Function.const (Fin N) (discreteMean N v)) = 0 := by
  rw [discreteMean_def]
  simp only [Pi.sub_apply, Function.const_apply, sum_sub_discreteMean_eq_zero, zero_div]

/-- The arithmetic mean of a real vector `x : ZMod N → ℝ` for `[NeZero N]`. -/
@[expose] noncomputable def zmodMean (N : ℕ) [NeZero N] (x : ZMod N → ℝ) : ℝ :=
  (∑ j : ZMod N, x j) / (N : ℝ)

/-- Definitional unfolding of `PaperLib.Matrix.zmodMean`. -/
theorem zmodMean_def (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    zmodMean N x = (∑ j : ZMod N, x j) / (N : ℝ) :=
  rfl

/-- On `ZMod 1`, the mean equals the sole entry `x 0`. -/
@[simp]
theorem zmodMean_one (x : ZMod 1 → ℝ) : zmodMean 1 x = x 0 := by
  rw [zmodMean_def]
  have huniv : (Finset.univ : Finset (ZMod 1)) = {0} := by decide
  rw [huniv, Finset.sum_singleton]
  norm_num

/-- The mean of a constant vector `Function.const (ZMod N) c` on `ZMod N` equals `c`. -/
@[simp]
theorem zmodMean_const (N : ℕ) [NeZero N] (c : ℝ) :
    zmodMean N (Function.const (ZMod N) c) = c := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [zmodMean_def, ZMod.card, mul_div_cancel_left₀ _ hN]

/-- Additivity of `PaperLib.Matrix.zmodMean`. -/
theorem zmodMean_add (N : ℕ) [NeZero N] (x y : ZMod N → ℝ) :
    zmodMean N (x + y) = zmodMean N x + zmodMean N y := by
  simp [zmodMean_def, Finset.sum_add_distrib, add_div]

/-- Subtractivity of `PaperLib.Matrix.zmodMean`. -/
theorem zmodMean_sub (N : ℕ) [NeZero N] (x y : ZMod N → ℝ) :
    zmodMean N (x - y) = zmodMean N x - zmodMean N y := by
  simp [zmodMean_def, Finset.sum_sub_distrib, sub_div]

/-- Homogeneity of `PaperLib.Matrix.zmodMean`. -/
theorem zmodMean_smul (N : ℕ) [NeZero N] (c : ℝ) (x : ZMod N → ℝ) :
    zmodMean N (c • x) = c * zmodMean N x := by
  rw [zmodMean_def, zmodMean_def]
  simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

/-- Subtracting `PaperLib.Matrix.zmodMean N x` from every entry produces a vector on `ZMod N` with
sum `0`. -/
theorem sum_sub_zmodMean_eq_zero (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    ∑ j : ZMod N, (x j - zmodMean N x) = 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [zmodMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hN, sub_self]

/-- Centering `x : ZMod N → ℝ` by `PaperLib.Matrix.zmodMean N x` yields a vector with `zmodMean`
equal to `0`. -/
@[simp]
theorem zmodMean_sub_zmodMean (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    zmodMean N (x - Function.const (ZMod N) (zmodMean N x)) = 0 := by
  rw [zmodMean_def]
  simp only [Pi.sub_apply, Function.const_apply, sum_sub_zmodMean_eq_zero, zero_div]

/-- Action of `Matrix.zeroMeanProj N` expressed via `PaperLib.Matrix.zmodMean`:
`P_N *ᵥ x = x - Function.const (ZMod N) (zmodMean N x)`. -/
theorem zeroMeanProj_mulVec_eq_sub_zmodMean (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    zeroMeanProj N *ᵥ x = x - Function.const (ZMod N) (zmodMean N x) := by
  ext i
  rw [zeroMeanProj_mulVec, Pi.sub_apply, Function.const_apply, zmodMean_def]

end Means

/-! ### 2. Discrete Neumann Poincaré Inequality on `Fin N` -/

section NeumannPoincare

/-- Shifting `v : Fin N → ℝ` by any constant leaves the Neumann Dirichlet quadratic form
invariant. -/
theorem dotProduct_sub_const_neumannLaplacian1D_mulVec (N : ℕ) (v : Fin N → ℝ) (c : ℝ) :
    dotProduct (v - Function.const (Fin N) c)
        (neumannLaplacian1D N *ᵥ (v - Function.const (Fin N) c)) =
      dotProduct v (neumannLaplacian1D N *ᵥ v) := by
  rw [mulVec_sub, neumannLaplacian1D_mulVec_const_eq_zero, sub_zero, sub_dotProduct]
  have hzero : dotProduct (Function.const (Fin N) c) (neumannLaplacian1D N *ᵥ v) = 0 := by
    rw [(isSymm_neumannLaplacian1D N).dotProduct_mulVec_comm,
      neumannLaplacian1D_mulVec_const_eq_zero, dotProduct_zero]
  rw [hzero, sub_zero]

/-- Subtracting `PaperLib.Matrix.discreteMean N v` leaves the Neumann Dirichlet quadratic form
invariant: `(v - μ̄) ⬝ᵥ (L_N *ᵥ (v - μ̄)) = v ⬝ᵥ (L_N *ᵥ v)`. -/
theorem dotProduct_sub_discreteMean_neumannLaplacian1D_mulVec (N : ℕ) (v : Fin N → ℝ) :
    dotProduct (v - Function.const (Fin N) (discreteMean N v))
        (neumannLaplacian1D N *ᵥ (v - Function.const (Fin N) (discreteMean N v))) =
      dotProduct v (neumannLaplacian1D N *ᵥ v) :=
  dotProduct_sub_const_neumannLaplacian1D_mulVec N v (discreteMean N v)

private lemma dctTwoMatrix_transpose_mulVec_zero (N : ℕ) [NeZero N] (w : Fin N → ℝ)
    (hw : ∑ j : Fin N, w j = 0) :
    ((dctTwoMatrix N)ᵀ *ᵥ w) 0 = 0 := by
  rw [mulVec, dotProduct]
  have hterm : ∀ j : Fin N, (dctTwoMatrix N)ᵀ 0 j * w j = Real.sqrt (1 / (N : ℝ)) * w j :=
    fun j ↦ by
      simp only [transpose_apply, dctTwoMatrix_apply, Fin.val_zero, ite_true,
        discreteCosineMode_zero, Pi.one_apply, mul_one]
  simp_rw [hterm, ← Finset.mul_sum, hw, mul_zero]

private lemma dotProduct_dctTwoMatrix_transpose_mulVec (N : ℕ) (w : Fin N → ℝ) :
    dotProduct ((dctTwoMatrix N)ᵀ *ᵥ w) ((dctTwoMatrix N)ᵀ *ᵥ w) = dotProduct w w := by
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, dctTwoMatrix_mul_transpose, one_mulVec]

/-- **DCT-II spectral energy identity for the 1D discrete Neumann Laplacian**:
`w ⬝ᵥ (L_N *ᵥ w) = ∑ k, λ_k(L_N) ((C_Nᵀ *ᵥ w)_k)²`. -/
theorem dotProduct_neumannLaplacian1D_mulVec_eq_sum_dct (N : ℕ) (w : Fin N → ℝ) :
    dotProduct w (neumannLaplacian1D N *ᵥ w) =
      ∑ k : Fin N, neumannLaplacian1DEig N k * (((dctTwoMatrix N)ᵀ *ᵥ w) k) ^ 2 := by
  conv_lhs => rw [neumannLaplacian1D_eq_dctTwoMatrix_mul_diagonal]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Discrete Neumann Poincaré inequality**: for every `N ≥ 1` (`[NeZero N]`) and every
`v : Fin N → ℝ`,
`4 sin²(π / (2 N)) ∑ j, (v j - discreteMean N v)² ≤ ∑ i : Fin (N - 1), (v_{i+1} - v_i)²`. -/
theorem four_mul_sin_sq_pi_div_two_mul_le_neumann_energy (N : ℕ) [NeZero N] (v : Fin N → ℝ) :
    4 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 * ∑ j : Fin N, (v j - discreteMean N v) ^ 2 ≤
      ∑ i : Fin (N - 1), (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 := by
  by_cases hN1 : N = 1
  · subst hN1
    simp
  · have hN2 : 2 ≤ N := by
      have := NeZero.pos N
      omega
    -- Step 1: Center `v` by its mean and take the orthonormal DCT-II transform.
    let w : Fin N → ℝ := v - Function.const (Fin N) (discreteMean N v)
    let y : Fin N → ℝ := (dctTwoMatrix N)ᵀ *ᵥ w
    have hy0 : y 0 = 0 := dctTwoMatrix_transpose_mulVec_zero N w (sum_sub_discreteMean_eq_zero N v)
    -- Step 2: Bound each nonzero frequency term by the first spectral gap `λ_1(L_N)`.
    have hlam1 : neumannLaplacian1DEig N ⟨1, by omega⟩ =
        4 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 := by
      rw [neumannLaplacian1DEig_def]; simp
    have hterm : ∀ k : Fin N,
        4 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 * (y k) ^ 2 ≤
          neumannLaplacian1DEig N k * (y k) ^ 2 := fun k ↦ by
      by_cases hk : k = 0
      · subst hk; simp [hy0]
      · have hk1 : (⟨1, by omega⟩ : Fin N) ≤ k := by
          change 1 ≤ k.val
          exact Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)
        have hle : neumannLaplacian1DEig N ⟨1, by omega⟩ ≤ neumannLaplacian1DEig N k :=
          (strictMono_neumannLaplacian1DEig N).monotone hk1
        rw [hlam1] at hle
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hsum_le :
        4 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 * ∑ k : Fin N, (y k) ^ 2 ≤
          ∑ k : Fin N, neumannLaplacian1DEig N k * (y k) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hterm k
    -- Step 3: Identify the `ℓ²`-norm and spectral Dirichlet energy via Parseval and invariance.
    have hy_norm : ∑ k : Fin N, (y k) ^ 2 = ∑ j : Fin N, (v j - discreteMean N v) ^ 2 := by
      have hd := dotProduct_dctTwoMatrix_transpose_mulVec N w
      simp only [dotProduct, ← sq] at hd
      simpa [y, w] using hd
    have hspec : ∑ k : Fin N, neumannLaplacian1DEig N k * (y k) ^ 2 =
        ∑ i : Fin (N - 1), (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 := by
      rw [← dotProduct_neumannLaplacian1D_mulVec_eq_sum_dct N w,
        dotProduct_sub_discreteMean_neumannLaplacian1D_mulVec, dotProduct_neumannLaplacian1D_mulVec]
    rw [← hy_norm, ← hspec]
    exact hsum_le

/-- **Grid-scaled discrete Neumann Poincaré inequality**: for every `N ≥ 1` (`[NeZero N]`),
grid spacing `dv > 0`, and `v : Fin N → ℝ`,
`(4 / dv² · sin²(π / (2 N))) · ∑ j, (v j - discreteMean N v)² dv ≤ (1 / dv) ∑ i, (v_{i+1} - v_i)²`.
-/
theorem four_div_sq_mul_sin_sq_le_weighted_neumann_energy (N : ℕ) [NeZero N] {dv : ℝ}
    (hdv : 0 < dv) (v : Fin N → ℝ) :
    (4 / dv ^ 2 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2) *
        (∑ j : Fin N, (v j - discreteMean N v) ^ 2 * dv) ≤
      (1 / dv) * ∑ i : Fin (N - 1), (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 := by
  have hbase := four_mul_sin_sq_pi_div_two_mul_le_neumann_energy N v
  have hscaled := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ 1 / dv)
  have hlhs :
      (4 / dv ^ 2 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2) *
          (∑ j : Fin N, (v j - discreteMean N v) ^ 2 * dv) =
        (1 / dv) *
          (4 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2 *
            ∑ j : Fin N, (v j - discreteMean N v) ^ 2) := by
    rw [← Finset.sum_mul]
    have hdv_ne : dv ≠ 0 := hdv.ne'
    field_simp
  rwa [hlhs]

end NeumannPoincare

/-! ### 3. Discrete Periodic Poincaré Inequality on `ZMod N` -/

section PeriodicPoincare

/-- Shifting `x : ZMod N → ℝ` by any constant leaves the periodic Dirichlet quadratic form
invariant. -/
theorem dotProduct_sub_const_periodicLaplacian_mulVec (N : ℕ) [NeZero N] (x : ZMod N → ℝ)
    (c : ℝ) :
    dotProduct (x - Function.const (ZMod N) c)
        (periodicLaplacian N *ᵥ (x - Function.const (ZMod N) c)) =
      dotProduct x (periodicLaplacian N *ᵥ x) := by
  rw [mulVec_sub]
  have hconst : periodicLaplacian N *ᵥ Function.const (ZMod N) c = 0 :=
    periodicLaplacian_mulVec_const N c
  rw [hconst, sub_zero, sub_dotProduct]
  have hzero : dotProduct (Function.const (ZMod N) c) (periodicLaplacian N *ᵥ x) = 0 := by
    rw [(isSymm_periodicLaplacian N).dotProduct_mulVec_comm, hconst, dotProduct_zero]
  rw [hzero, sub_zero]

/-- Subtracting `PaperLib.Matrix.zmodMean N x` leaves the periodic Dirichlet quadratic form
invariant: `(x - μ̄) ⬝ᵥ (L_N *ᵥ (x - μ̄)) = x ⬝ᵥ (L_N *ᵥ x)`. -/
theorem dotProduct_sub_zmodMean_periodicLaplacian_mulVec (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    dotProduct (x - Function.const (ZMod N) (zmodMean N x))
        (periodicLaplacian N *ᵥ (x - Function.const (ZMod N) (zmodMean N x))) =
      dotProduct x (periodicLaplacian N *ᵥ x) :=
  dotProduct_sub_const_periodicLaplacian_mulVec N x (zmodMean N x)

/-- Sharp nonzero-mode spectral gap for `Matrix.periodicLaplacian`: for `N ≥ 2` and every nonzero
frequency `k : ZMod N`, `4 sin²(π / N) ≤ λ_k(L_N)`. -/
theorem four_mul_sin_sq_pi_div_le_periodicLaplacianEig {N : ℕ} (hN : 2 ≤ N) {k : ZMod N}
    (hk : k ≠ 0) :
    4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 ≤ periodicLaplacianEig N k := by
  have : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦ hk ((ZMod.val_eq_zero k).mp h0)
  have hk_lt : k.val < N := ZMod.val_lt k
  -- Step 1: Fold `k.val` into `[1, N / 2]` using `sin(π - θ) = sin(θ)`.
  let m : ℕ := min k.val (N - k.val)
  have hm_ge : 1 ≤ m := by dsimp [m]; omega
  have hm_le : 2 * m ≤ N := by dsimp [m]; omega
  have hsin_eq : Real.sin (Real.pi * (k.val : ℝ) / (N : ℝ)) =
      Real.sin (Real.pi * (m : ℝ) / (N : ℝ)) := by
    by_cases hle : k.val ≤ N - k.val
    · have hm : m = k.val := min_eq_left hle
      rw [hm]
    · have hm : m = N - k.val := min_eq_right (le_of_not_ge hle)
      have hcast : (m : ℝ) = (N : ℝ) - (k.val : ℝ) := by
        rw [hm, Nat.cast_sub hk_lt.le]
      have harg : Real.pi * (k.val : ℝ) / (N : ℝ) =
          Real.pi - Real.pi * (m : ℝ) / (N : ℝ) := by
        rw [hcast]; field_simp; ring
      rw [harg, Real.sin_pi_sub]
  -- Step 2: Apply monotonicity of `sin` on `[0, π / 2]`.
  have hα_nn : 0 ≤ Real.pi / (N : ℝ) := by positivity
  have hα_le_β : Real.pi / (N : ℝ) ≤ Real.pi * (m : ℝ) / (N : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hN_pos.le
  have hβ_le : Real.pi * (m : ℝ) / (N : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hN_pos two_pos]
    have hm2 : 2 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_le
    nlinarith [Real.pi_pos]
  have hsin_le : Real.sin (Real.pi / (N : ℝ)) ≤ Real.sin (Real.pi * (m : ℝ) / (N : ℝ)) :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], hα_le_β.trans hβ_le⟩
      ⟨by linarith [Real.pi_pos], hβ_le⟩ hα_le_β
  have hsin_nn : 0 ≤ Real.sin (Real.pi / (N : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα_nn (by linarith [hα_le_β, hβ_le, Real.pi_pos])
  -- Step 3: Square the nonnegative sine lower bound and scale by `4`.
  rw [periodicLaplacianEig_def, hsin_eq]
  have hsq : Real.sin (Real.pi / (N : ℝ)) ^ 2 ≤ Real.sin (Real.pi * (m : ℝ) / (N : ℝ)) ^ 2 := by
    nlinarith
  linarith

/-- **Discrete Periodic Poincaré inequality on `ZMod N`**: for every `N ≥ 1` (`[NeZero N]`) and
every `x : ZMod N → ℝ`,
`4 sin²(π / N) ∑ j : ZMod N, (x j - zmodMean N x)² ≤ ∑ j : ZMod N, (x (j + 1) - x j)²`. -/
theorem four_mul_sin_sq_pi_div_le_periodic_energy (N : ℕ) [NeZero N] (x : ZMod N → ℝ) :
    4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 * ∑ j : ZMod N, (x j - zmodMean N x) ^ 2 ≤
      ∑ j : ZMod N, (x (j + 1) - x j) ^ 2 := by
  by_cases hN1 : N = 1
  · subst hN1
    have hzero : ∀ j : ZMod 1, x j - zmodMean 1 x = 0 := fun j ↦ by
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj; simp [zmodMean_one]
    simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hN2 : 2 ≤ N := by
      have := NeZero.pos N
      omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    -- Step 1: Center `x` and verify its zero-frequency cyclic DFT coefficient vanishes.
    let y : ZMod N → ℝ := x - Function.const (ZMod N) (zmodMean N x)
    let yC : ZMod N → ℂ := fun j ↦ (y j : ℂ)
    have hdft0 : ZMod.dft yC 0 = 0 := by
      rw [ZMod.dft_apply]
      have hterm : ∀ j : ZMod N, ZMod.stdAddChar (-(j * (0 : ZMod N))) • yC j = (y j : ℂ) :=
        fun j ↦ by simp [yC]
      simp_rw [hterm, ← Complex.ofReal_sum]
      have hsum0 : ∑ j : ZMod N, y j = 0 := by
        simpa [y] using sum_sub_zmodMean_eq_zero N x
      rw [hsum0, Complex.ofReal_zero]
    -- Step 2: Apply the sharp spectral gap frequencywise across `ZMod N`.
    have hterm : ∀ k : ZMod N,
        4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 * ‖ZMod.dft yC k‖ ^ 2 ≤
          periodicLaplacianEig N k * ‖ZMod.dft yC k‖ ^ 2 := fun k ↦ by
      by_cases hk : k = 0
      · subst hk; simp [hdft0]
      · exact mul_le_mul_of_nonneg_right
          (four_mul_sin_sq_pi_div_le_periodicLaplacianEig hN2 hk) (sq_nonneg _)
    have hsum_le :
        (N : ℝ)⁻¹ * (4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 * ∑ k : ZMod N, ‖ZMod.dft yC k‖ ^ 2) ≤
          (N : ℝ)⁻¹ * ∑ k : ZMod N, periodicLaplacianEig N k * ‖ZMod.dft yC k‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hterm k
    -- Step 3: Conclude by cyclic Plancherel and mean-subtraction invariance.
    have hplanch :
        (N : ℝ)⁻¹ * ∑ k : ZMod N, ‖ZMod.dft yC k‖ ^ 2 = ∑ j : ZMod N, (y j) ^ 2 := by
      rw [ZMod.sum_norm_dft_sq_eq yC]
      have hnorm : ∀ j : ZMod N, ‖yC j‖ ^ 2 = (y j) ^ 2 := fun j ↦ by
        simp [yC, Complex.norm_real, sq_abs]
      simp_rw [hnorm, inv_mul_cancel_left₀ hN_pos.ne']
    have hspec :
        (N : ℝ)⁻¹ * ∑ k : ZMod N, periodicLaplacianEig N k * ‖ZMod.dft yC k‖ ^ 2 =
          ∑ j : ZMod N, (x (j + 1) - x j) ^ 2 := by
      rw [← dotProduct_periodicLaplacian_mulVec_eq_sum_dft N y,
        dotProduct_sub_zmodMean_periodicLaplacian_mulVec, dotProduct_periodicLaplacian_mulVec]
    have hlhs_eq :
        (N : ℝ)⁻¹ * (4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 * ∑ k : ZMod N, ‖ZMod.dft yC k‖ ^ 2) =
          4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 * ∑ j : ZMod N, (x j - zmodMean N x) ^ 2 := by
      calc (N : ℝ)⁻¹ *
            (4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 * ∑ k : ZMod N, ‖ZMod.dft yC k‖ ^ 2)
          = 4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 *
              ((N : ℝ)⁻¹ * ∑ k : ZMod N, ‖ZMod.dft yC k‖ ^ 2) := by
              ring
        _ = 4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 * ∑ j : ZMod N, (y j) ^ 2 := by rw [hplanch]
        _ = 4 * Real.sin (Real.pi / (N : ℝ)) ^ 2 * ∑ j : ZMod N, (x j - zmodMean N x) ^ 2 := rfl
    rwa [hlhs_eq, hspec] at hsum_le

end PeriodicPoincare

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

-- Sharpness witness on `Fin 2`: `![1, -1]` attains equality `4 = 4`.
private theorem neumannPoincare_two_eq_witness :
    let v : Fin 2 → ℝ := ![1, -1]
    discreteMean 2 v = 0 ∧
      ∑ j : Fin 2, (v j - discreteMean 2 v) ^ 2 = 2 ∧
      4 * Real.sin (Real.pi / (2 * (2 : ℝ))) ^ 2 * ∑ j : Fin 2, (v j - discreteMean 2 v) ^ 2 =
        ∑ i : Fin (2 - 1), (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 := by
  intro v
  have hmean : discreteMean 2 v = 0 := by
    simp [discreteMean_def, Fin.sum_univ_two, v]
  have hvar : ∑ j : Fin 2, (v j - discreteMean 2 v) ^ 2 = 2 := by
    rw [hmean]; norm_num [Fin.sum_univ_two, v]
  have henergy : ∑ i : Fin (2 - 1), (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 = 4 := by
    norm_num [Fin.sum_univ_one, v]
  have hsin : 4 * Real.sin (Real.pi / (2 * (2 : ℝ))) ^ 2 = 2 := by
    rw [show Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨hmean, hvar, ?_⟩
  rw [hvar, henergy, hsin]
  norm_num

-- Sharpness witness on `Fin 3`: `![1, 0, -1]` attains equality `2 = 2`.
private theorem neumannPoincare_three_eq_witness :
    let v : Fin 3 → ℝ := ![1, 0, -1]
    discreteMean 3 v = 0 ∧
      ∑ j : Fin 3, (v j - discreteMean 3 v) ^ 2 = 2 ∧
      4 * Real.sin (Real.pi / (2 * (3 : ℝ))) ^ 2 * ∑ j : Fin 3, (v j - discreteMean 3 v) ^ 2 =
        ∑ i : Fin (3 - 1), (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 := by
  intro v
  have hmean : discreteMean 3 v = 0 := by
    simp [discreteMean_def, Fin.sum_univ_three, v]
  have hvar : ∑ j : Fin 3, (v j - discreteMean 3 v) ^ 2 = 2 := by
    rw [hmean]; norm_num [Fin.sum_univ_three, v]
  have henergy : ∑ i : Fin (3 - 1), (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 = 2 := by
    rw [Fin.sum_univ_two]
    norm_num [v]
  have hsin : 4 * Real.sin (Real.pi / (2 * (3 : ℝ))) ^ 2 = 1 := by
    rw [show Real.pi / (2 * (3 : ℝ)) = Real.pi / 6 by ring, Real.sin_pi_div_six]
    norm_num
  refine ⟨hmean, hvar, ?_⟩
  rw [hvar, henergy, hsin, one_mul]

-- Strict-inequality witness on `Fin 3`: `![1, -2, 1]` satisfies `6 < 18`.
private theorem neumannPoincare_three_strict_witness :
    let v : Fin 3 → ℝ := ![1, -2, 1]
    discreteMean 3 v = 0 ∧
      4 * Real.sin (Real.pi / (2 * (3 : ℝ))) ^ 2 * ∑ j : Fin 3, (v j - discreteMean 3 v) ^ 2 <
        ∑ i : Fin (3 - 1), (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 := by
  intro v
  have hmean : discreteMean 3 v = 0 := by
    rw [discreteMean_def, Fin.sum_univ_three]
    norm_num [v]
  have hvar : ∑ j : Fin 3, (v j - discreteMean 3 v) ^ 2 = 6 := by
    rw [hmean]; norm_num [Fin.sum_univ_three, v]
  have henergy : ∑ i : Fin (3 - 1), (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 = 18 := by
    rw [Fin.sum_univ_two]
    norm_num [v]
  have hsin : 4 * Real.sin (Real.pi / (2 * (3 : ℝ))) ^ 2 = 1 := by
    rw [show Real.pi / (2 * (3 : ℝ)) = Real.pi / 6 by ring, Real.sin_pi_div_six]
    norm_num
  refine ⟨hmean, ?_⟩
  rw [hvar, henergy, hsin]
  norm_num

-- Sharpness witness on `ZMod 4`: `![1, 0, -1, 0]` attains equality `4 = 4`.
private theorem periodicPoincare_four_eq_witness :
    let x : ZMod 4 → ℝ := ![1, 0, -1, 0]
    zmodMean 4 x = 0 ∧
      ∑ j : ZMod 4, (x j - zmodMean 4 x) ^ 2 = 2 ∧
      4 * Real.sin (Real.pi / (4 : ℝ)) ^ 2 * ∑ j : ZMod 4, (x j - zmodMean 4 x) ^ 2 =
        ∑ j : ZMod 4, (x (j + 1) - x j) ^ 2 := by
  intro x
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have hsum4 (f : ZMod 4 → ℝ) : ∑ j : ZMod 4, f j = f 0 + f 1 + f 2 + f 3 := by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hmean : zmodMean 4 x = 0 := by
    rw [zmodMean_def, hsum4]
    norm_num [x]
  have hvar : ∑ j : ZMod 4, (x j - zmodMean 4 x) ^ 2 = 2 := by
    rw [hmean, hsum4]
    norm_num [x]
  have henergy : ∑ j : ZMod 4, (x (j + 1) - x j) ^ 2 = 4 := by
    rw [hsum4]
    have hadd : (0 : ZMod 4) + 1 = 1 ∧ (1 : ZMod 4) + 1 = 2 ∧
        (2 : ZMod 4) + 1 = 3 ∧ (3 : ZMod 4) + 1 = 0 := by decide
    rw [hadd.1, hadd.2.1, hadd.2.2.1, hadd.2.2.2]
    norm_num [x]
  have hsin : 4 * Real.sin (Real.pi / (4 : ℝ)) ^ 2 = 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨hmean, hvar, ?_⟩
  rw [hvar, henergy, hsin]
  norm_num

end Witnesses

end PaperLib.Matrix
