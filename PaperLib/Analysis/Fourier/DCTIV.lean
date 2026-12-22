/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Orthogonal

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Type-IV Discrete Cosine Transform (DCT-IV)

For each `N : ℕ`, the `N × N` real Type-IV Discrete Cosine Transform (DCT-IV) matrix
`Matrix.dctIV N` has entries
$$[C_N]_{k, n} = \sqrt{\frac{2}{N}}\,\cos\!\left(\frac{\pi}{4N}(2k + 1)(2n + 1)\right)
  \qquad (0 \le k, n < N).$$
Unlike DCT-II and DCT-III, which are transposes of one another, the DCT-IV matrix is
simultaneously symmetric ($C_N^\top = C_N$) and orthogonal ($C_N^\top C_N = C_N^2 = I_N$), hence
induces a linear isometric involution on $\ell^2(\{0, \dots, N - 1\}) =
\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ N)$. Moreover, its zero-frequency row $k = 0$
for $N \ge 1$ is strictly positive and strictly antitone across $n \in \{0, \dots, N - 1\}$. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Matrix.dctIV`: the $N \times N$ real DCT-IV matrix.
* `Matrix.dctIVLinearMap`: the induced real linear operator on `EuclideanSpace ℝ (Fin N)`.
* `Matrix.dctIVEquiv`: the induced linear isometric involution on `EuclideanSpace ℝ (Fin N)`.
* `Matrix.wrongPhaseCosineMatrix`: half-period cosine matrix using $\pi/(2N)$ instead of
  $\pi/(4N)$, used as a phase-sharpness counterexample.

## Main results

* `Matrix.dctIV_transpose`, `Matrix.isSymm_dctIV`: symmetry of `Matrix.dctIV N` for all `N`.
* `Matrix.dctIV_dotProduct`, `Matrix.dctIV_hasOrthogonalRows`, `Matrix.dctIV_hasOrthogonalCols`,
  `Matrix.dctIV_transpose_mul_self`, `Matrix.dctIV_mul_self`, `Matrix.dctIV_mul_transpose`,
  `Matrix.isUnit_dctIV`, `Matrix.det_dctIV_sq`, `Matrix.dctIV_mulVec_mulVec`,
  `Matrix.dotProduct_dctIV_mulVec`: row/column orthonormality, involutivity, unitness,
  determinant square, and dot-product preservation for all `N`.
* `Matrix.dctIVEquiv_symm_eq_self`, `Matrix.dctIVEquiv_dctIVEquiv`, `Matrix.inner_dctIVEquiv`,
  `Matrix.norm_dctIVEquiv`, `Matrix.continuous_dctIVEquiv`, `Matrix.hasFDerivAt_dctIVEquiv`:
  involution, inner-product/norm preservation, continuity, and Fréchet differentiability of
  `Matrix.dctIVEquiv N`.
* `Matrix.dctIV_zero_pos`, `Matrix.dctIV_zero_strictAnti`, `Matrix.dctIV_zero_le_zero_zero`:
  strict positivity and strict antitonicity of row `0` for `[NeZero N]`.
* `Matrix.dctIV_one_zero_zero`, `Matrix.dctIV_one_eq_one`, `Matrix.dctIV_two_one_one_eq_neg`,
  `Matrix.dctIV_two_zero_one_lt_zero_zero`, `Matrix.wrongPhaseCosineMatrix_two_dotProduct`,
  `Matrix.not_hasOrthogonalRows_wrongPhaseCosineMatrix_two`: small-dimension evaluations at
  $N = 1, 2$ and failure of orthogonality at phase factor $\pi/(2N)$.

## References

* G. Strang, *The Discrete Cosine Transform*, SIAM Review **41** (1999), no. 1, 135–147.
* V. Britanak, P. C. Yip, and K. R. Rao, *Discrete Cosine and Sine Transforms: General Properties,
  Fast Algorithms and Integer Approximations*, Academic Press, 2007, Ch. 2.
* Yifeng Xiong, Fan Liu, *SNR-Adaptive Ranging Waveform Design Based on Ziv-Zakai Bound
  Optimization*, arXiv:2310.02963 (2023) (source licensed under CC BY 4.0).

## Tags

discrete cosine transform, DCT-IV, orthogonal matrix, linear isometry, Fourier analysis
-/

public section

open scoped BigOperators InnerProductSpace

namespace Matrix

/-! ### 1. Definition and Symmetry -/

section Definition

/-- The $N \times N$ real Type-IV Discrete Cosine Transform (DCT-IV) matrix with entries
$\sqrt{2 / N} \cos(\pi (2k + 1)(2n + 1) / (4N))$ for $0 \le k, n < N$. -/
@[expose] noncomputable def dctIV (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (k n : Fin N) ↦
    Real.sqrt (2 / (N : ℝ)) *
      Real.cos (Real.pi / (4 * (N : ℝ)) * ((2 * (k : ℝ) + 1) * (2 * (n : ℝ) + 1)))

/-- Matrix-level definitional formula for `Matrix.dctIV`. -/
theorem dctIV_def (N : ℕ) :
    dctIV N = Matrix.of fun (k n : Fin N) ↦
      Real.sqrt (2 / (N : ℝ)) *
        Real.cos (Real.pi / (4 * (N : ℝ)) * ((2 * (k : ℝ) + 1) * (2 * (n : ℝ) + 1))) :=
  rfl

/-- Entrywise evaluation formula for `Matrix.dctIV`. -/
@[simp, grind =]
theorem dctIV_apply (N : ℕ) (k n : Fin N) :
    dctIV N k n =
      Real.sqrt (2 / (N : ℝ)) *
        Real.cos (Real.pi / (4 * (N : ℝ)) * ((2 * (k : ℝ) + 1) * (2 * (n : ℝ) + 1))) :=
  rfl

/-- The DCT-IV matrix `Matrix.dctIV N` equals its own transpose. -/
theorem dctIV_transpose (N : ℕ) : (dctIV N)ᵀ = dctIV N := by
  ext k n
  simp only [transpose_apply, dctIV_apply]
  congr 2
  ring

/-- The DCT-IV matrix `Matrix.dctIV N` is symmetric (`IsSymm`). -/
theorem isSymm_dctIV (N : ℕ) : (dctIV N).IsSymm :=
  dctIV_transpose N

end Definition

/-! ### 2. Odd-Harmonic Cosine Sums, Orthogonality, and Involutivity -/

section Orthogonality

/-- Telescoping sine-difference identity for the odd-harmonic cosine sum:
`2 * sin θ * ∑ n < N, cos ((2 * n + 1) * θ) = sin (2 * N * θ)`. -/
private theorem two_mul_sin_mul_sum_cos_odd (N : ℕ) (θ : ℝ) :
    2 * Real.sin θ * ∑ n ∈ Finset.range N, Real.cos ((2 * (n : ℝ) + 1) * θ) =
      Real.sin (2 * (N : ℝ) * θ) := by
  rw [Finset.mul_sum]
  have hterm : ∀ n : ℕ,
      2 * Real.sin θ * Real.cos ((2 * (n : ℝ) + 1) * θ) =
        Real.sin (2 * ((n + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (n : ℝ) * θ) := by
    intro n
    rw [Real.sin_sub_sin]
    push_cast
    have hdiff : (2 * ((n : ℝ) + 1) * θ - 2 * (n : ℝ) * θ) / 2 = θ := by ring
    have hsum : (2 * ((n : ℝ) + 1) * θ + 2 * (n : ℝ) * θ) / 2 = (2 * (n : ℝ) + 1) * θ := by ring
    rw [hdiff, hsum]
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun n ↦ Real.sin (2 * (n : ℝ) * θ)) N]
  simp

/-- Vanishing criterion for odd-harmonic cosine sums when `sin θ ≠ 0` and `sin (2 * N * θ) = 0`. -/
private theorem sum_cos_odd_eq_zero {N : ℕ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hsinN : Real.sin (2 * (N : ℝ) * θ) = 0) :
    ∑ n ∈ Finset.range N, Real.cos ((2 * (n : ℝ) + 1) * θ) = 0 := by
  have hprod :
      (2 * Real.sin θ) * ∑ n ∈ Finset.range N, Real.cos ((2 * (n : ℝ) + 1) * θ) = 0 := by
    rw [two_mul_sin_mul_sum_cos_odd, hsinN]
  exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero two_ne_zero hsin)

/-- Vanishing of the odd-harmonic sum at `θ₊ = π (j + k + 1) / (2N)`. -/
private theorem sum_cos_odd_plus (N : ℕ) [NeZero N] (j k : Fin N) :
    ∑ n ∈ Finset.range N,
      Real.cos ((2 * (n : ℝ) + 1) * (Real.pi * ((j : ℝ) + (k : ℝ) + 1) / (2 * (N : ℝ)))) = 0 := by
  set θ : ℝ := Real.pi * ((j : ℝ) + (k : ℝ) + 1) / (2 * (N : ℝ))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hjk_lt : (j : ℝ) + (k : ℝ) + 1 < 2 * (N : ℝ) := by
    have hj : (j : ℕ) + 1 ≤ N := j.isLt
    have hk : (k : ℕ) + 1 ≤ N := k.isLt
    have hnat : (j : ℕ) + (k : ℕ) + 1 < 2 * N := by omega
    exact_mod_cast hnat
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    positivity
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  have hmul : 2 * (N : ℝ) * θ = (((j : ℕ) + (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi := by
    dsimp [θ]
    push_cast
    field_simp [hN_pos.ne']
  have hsinN : Real.sin (2 * (N : ℝ) * θ) = 0 := by
    rw [hmul, Real.sin_nat_mul_pi]
  exact sum_cos_odd_eq_zero hsin hsinN

/-- Vanishing of the odd-harmonic sum at `θ₋ = π (j - k) / (2N)` when `j ≠ k`. -/
private theorem sum_cos_odd_minus (N : ℕ) [NeZero N] {j k : Fin N} (hjk : j ≠ k) :
    ∑ n ∈ Finset.range N,
      Real.cos ((2 * (n : ℝ) + 1) * (Real.pi * ((j : ℝ) - (k : ℝ)) / (2 * (N : ℝ)))) = 0 := by
  set θ : ℝ := Real.pi * ((j : ℝ) - (k : ℝ)) / (2 * (N : ℝ))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hdiff_ne : (j : ℝ) - (k : ℝ) ≠ 0 := by
    exact sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hjk))
  have hθ_ne : θ ≠ 0 := by
    dsimp [θ]
    exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hdiff_ne) (by positivity)
  have hdiff_gt : -(N : ℝ) < (j : ℝ) - (k : ℝ) := by
    have hk : ((k : ℕ) : ℝ) < N := Nat.cast_lt.mpr k.isLt
    linarith
  have hdiff_lt : (j : ℝ) - (k : ℝ) < N := by
    have hj : ((j : ℕ) : ℝ) < N := Nat.cast_lt.mpr j.isLt
    linarith
  have hθ_gt : -Real.pi < θ := by
    dsimp [θ]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin : Real.sin θ ≠ 0 := mt (Real.sin_eq_zero_iff_of_lt_of_lt hθ_gt hθ_lt).mp hθ_ne
  have hmul : 2 * (N : ℝ) * θ = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi := by
    dsimp [θ]
    push_cast
    field_simp [hN_pos.ne']
  have hsinN : Real.sin (2 * (N : ℝ) * θ) = 0 := by
    rw [hmul, Real.sin_int_mul_pi]
  exact sum_cos_odd_eq_zero hsin hsinN

/-- Row orthonormality of the DCT-IV matrix for `N ≥ 1`: the dot product of row `j` and row `k`
of `Matrix.dctIV N` equals `1` if `j = k` and `0` otherwise. -/
theorem dctIV_dotProduct (N : ℕ) [NeZero N] (j k : Fin N) :
    dctIV N j ⬝ᵥ dctIV N k = if j = k then 1 else 0 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  set θm : ℝ := Real.pi * ((j : ℝ) - (k : ℝ)) / (2 * (N : ℝ))
  set θp : ℝ := Real.pi * ((j : ℝ) + (k : ℝ) + 1) / (2 * (N : ℝ))
  have hdot : dctIV N j ⬝ᵥ dctIV N k =
      (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
        (Real.cos ((2 * (n : ℝ) + 1) * θm) + Real.cos ((2 * (n : ℝ) + 1) * θp)) := by
    rw [dotProduct]
    simp_rw [dctIV_apply]
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦
      Real.sqrt (2 / (N : ℝ)) *
          Real.cos (Real.pi / (4 * (N : ℝ)) * ((2 * (j : ℝ) + 1) * (2 * (n : ℝ) + 1))) *
        (Real.sqrt (2 / (N : ℝ)) *
          Real.cos (Real.pi / (4 * (N : ℝ)) * ((2 * (k : ℝ) + 1) * (2 * (n : ℝ) + 1)))))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsqrt : Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / (N : ℝ)) = 2 / (N : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have htrig := Real.two_mul_cos_mul_cos
      (Real.pi / (4 * (N : ℝ)) * ((2 * (j : ℝ) + 1) * (2 * (n : ℝ) + 1)))
      (Real.pi / (4 * (N : ℝ)) * ((2 * (k : ℝ) + 1) * (2 * (n : ℝ) + 1)))
    have hsub :
        Real.pi / (4 * (N : ℝ)) * ((2 * (j : ℝ) + 1) * (2 * (n : ℝ) + 1)) -
          Real.pi / (4 * (N : ℝ)) * ((2 * (k : ℝ) + 1) * (2 * (n : ℝ) + 1)) =
          (2 * (n : ℝ) + 1) * θm := by
      dsimp [θm]
      field_simp [hN_ne]
      ring
    have hadd :
        Real.pi / (4 * (N : ℝ)) * ((2 * (j : ℝ) + 1) * (2 * (n : ℝ) + 1)) +
          Real.pi / (4 * (N : ℝ)) * ((2 * (k : ℝ) + 1) * (2 * (n : ℝ) + 1)) =
          (2 * (n : ℝ) + 1) * θp := by
      dsimp [θp]
      field_simp [hN_ne]
      ring
    rw [hsub, hadd] at htrig
    calc
      Real.sqrt (2 / (N : ℝ)) *
          Real.cos (Real.pi / (4 * (N : ℝ)) * ((2 * (j : ℝ) + 1) * (2 * (n : ℝ) + 1))) *
        (Real.sqrt (2 / (N : ℝ)) *
          Real.cos (Real.pi / (4 * (N : ℝ)) * ((2 * (k : ℝ) + 1) * (2 * (n : ℝ) + 1))))
        = (Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / (N : ℝ))) *
            (Real.cos (Real.pi / (4 * (N : ℝ)) * ((2 * (j : ℝ) + 1) * (2 * (n : ℝ) + 1))) *
              Real.cos (Real.pi / (4 * (N : ℝ)) * ((2 * (k : ℝ) + 1) * (2 * (n : ℝ) + 1)))) := by
          ring
      _ = (1 / (N : ℝ)) *
            (2 * Real.cos (Real.pi / (4 * (N : ℝ)) * ((2 * (j : ℝ) + 1) * (2 * (n : ℝ) + 1))) *
              Real.cos (Real.pi / (4 * (N : ℝ)) * ((2 * (k : ℝ) + 1) * (2 * (n : ℝ) + 1)))) := by
          rw [hsqrt]
          ring
      _ = (1 / (N : ℝ)) *
            (Real.cos ((2 * (n : ℝ) + 1) * θm) + Real.cos ((2 * (n : ℝ) + 1) * θp)) := by
          rw [htrig]
  rw [hdot, Finset.sum_add_distrib, sum_cos_odd_plus N j k, add_zero]
  by_cases hjk : j = k
  · subst hjk
    have hθm : θm = 0 := by simp [θm]
    rw [hθm]
    simp [hN_ne]
  · rw [ite_eq_right (fun h ↦ absurd h hjk), sum_cos_odd_minus N hjk, mul_zero]

/-- For `N ≥ 1`, the rows of `Matrix.dctIV N` are pairwise orthogonal. -/
theorem dctIV_hasOrthogonalRows (N : ℕ) [NeZero N] : (dctIV N).HasOrthogonalRows :=
  fun _ _ hij ↦ by rw [dctIV_dotProduct, ite_eq_right (fun h ↦ absurd h hij)]

/-- For `N ≥ 1`, the columns of `Matrix.dctIV N` are pairwise orthogonal. -/
theorem dctIV_hasOrthogonalCols (N : ℕ) [NeZero N] : (dctIV N).HasOrthogonalCols := by
  rw [HasOrthogonalCols, dctIV_transpose]
  exact dctIV_hasOrthogonalRows N

/-- For `N ≥ 1`, `(Matrix.dctIV N)ᵀ * Matrix.dctIV N = 1`. -/
theorem dctIV_transpose_mul_self (N : ℕ) [NeZero N] : (dctIV N)ᵀ * dctIV N = 1 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hdot :
      (∑ n : Fin N, (dctIV N)ᵀ j n * dctIV N n k) = dctIV N j ⬝ᵥ dctIV N k := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [transpose_apply, show dctIV N n j = dctIV N j n from
      congr_arg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M n j) (dctIV_transpose N).symm]
    rw [show dctIV N n k = dctIV N k n from
      congr_arg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M n k) (dctIV_transpose N).symm]
  rw [hdot, dctIV_dotProduct]

/-- For `N ≥ 1`, `Matrix.dctIV N` is an involution: `Matrix.dctIV N * Matrix.dctIV N = 1`. -/
theorem dctIV_mul_self (N : ℕ) [NeZero N] : dctIV N * dctIV N = 1 := by
  simpa only [dctIV_transpose] using dctIV_transpose_mul_self N

/-- For `N ≥ 1`, `Matrix.dctIV N * (Matrix.dctIV N)ᵀ = 1`. -/
theorem dctIV_mul_transpose (N : ℕ) [NeZero N] : dctIV N * (dctIV N)ᵀ = 1 := by
  rw [dctIV_transpose, dctIV_mul_self]

/-- For `N ≥ 1`, `Matrix.dctIV N` is a unit in the matrix ring. -/
theorem isUnit_dctIV (N : ℕ) [NeZero N] : IsUnit (dctIV N) :=
  ⟨⟨dctIV N, dctIV N, dctIV_mul_self N, dctIV_mul_self N⟩, rfl⟩

/-- For `N ≥ 1`, the determinant of `Matrix.dctIV N` satisfies `(Matrix.dctIV N).det ^ 2 = 1`. -/
theorem det_dctIV_sq (N : ℕ) [NeZero N] : (dctIV N).det ^ 2 = 1 := by
  rw [sq, ← det_mul, dctIV_mul_self, det_one]

/-- For `N ≥ 1`, applying `Matrix.dctIV N` twice to any vector `x : Fin N → ℝ` recovers `x`. -/
theorem dctIV_mulVec_mulVec (N : ℕ) [NeZero N] (x : Fin N → ℝ) :
    dctIV N *ᵥ (dctIV N *ᵥ x) = x := by
  rw [mulVec_mulVec, dctIV_mul_self, one_mulVec]

/-- For `N ≥ 1`, `Matrix.dctIV N` preserves the Euclidean dot product on `Fin N → ℝ`. -/
theorem dotProduct_dctIV_mulVec (N : ℕ) [NeZero N] (x y : Fin N → ℝ) :
    (dctIV N *ᵥ x) ⬝ᵥ (dctIV N *ᵥ y) = x ⬝ᵥ y := by
  calc
    (dctIV N *ᵥ x) ⬝ᵥ (dctIV N *ᵥ y)
      = (dctIV N *ᵥ x) ᵥ* dctIV N ⬝ᵥ y := dotProduct_mulVec _ _ _
    _ = ((dctIV N)ᵀ *ᵥ (dctIV N *ᵥ x)) ⬝ᵥ y := by rw [mulVec_transpose]
    _ = (((dctIV N)ᵀ * dctIV N) *ᵥ x) ⬝ᵥ y := by rw [mulVec_mulVec]
    _ = x ⬝ᵥ y := by rw [dctIV_transpose_mul_self, one_mulVec]

end Orthogonality

/-! ### 3. Euclidean Linear Map and Linear Isometry Involution -/

section EuclideanSpace

/-- The real linear operator on `EuclideanSpace ℝ (Fin N)` induced by `Matrix.dctIV N`. -/
@[expose] noncomputable def dctIVLinearMap (N : ℕ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun x := WithLp.toLp 2 (dctIV N *ᵥ x.ofLp)
  map_add' x y := by
    ext k
    simp [mulVec_add]
  map_smul' c x := by
    ext k
    simp [mulVec_smul]

/-- Vector-level definitional formula for `Matrix.dctIVLinearMap`. -/
theorem dctIVLinearMap_def (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    dctIVLinearMap N x = WithLp.toLp 2 (dctIV N *ᵥ x.ofLp) :=
  rfl

/-- Underlying coordinate-vector formula for `Matrix.dctIVLinearMap`. -/
theorem dctIVLinearMap_ofLp (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    (dctIVLinearMap N x).ofLp = dctIV N *ᵥ x.ofLp :=
  rfl

/-- Entrywise evaluation formula for `Matrix.dctIVLinearMap`. -/
@[simp, grind =]
theorem dctIVLinearMap_apply (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    dctIVLinearMap N x k = ∑ n : Fin N, dctIV N k n * x n :=
  rfl

/-- For `N ≥ 1`, `Matrix.dctIV N` induces a self-inverse linear isometry equivalence on
`EuclideanSpace ℝ (Fin N)`. -/
@[expose] noncomputable def dctIVEquiv (N : ℕ) [NeZero N] :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun x := WithLp.toLp 2 (dctIV N *ᵥ x.ofLp)
  invFun x := WithLp.toLp 2 (dctIV N *ᵥ x.ofLp)
  map_add' x y := by
    ext k
    simp [mulVec_add]
  map_smul' c x := by
    ext k
    simp [mulVec_smul]
  left_inv x := by
    dsimp only
    rw [WithLp.ofLp_toLp, dctIV_mulVec_mulVec, WithLp.toLp_ofLp]
  right_inv x := by
    dsimp only
    rw [WithLp.ofLp_toLp, dctIV_mulVec_mulVec, WithLp.toLp_ofLp]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp_rw [sq]
    change (dctIV N *ᵥ x.ofLp) ⬝ᵥ (dctIV N *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
    exact dotProduct_dctIV_mulVec N x.ofLp x.ofLp

/-- Vector-level definitional formula for `Matrix.dctIVEquiv`. -/
theorem dctIVEquiv_def (N : ℕ) [NeZero N] (x : EuclideanSpace ℝ (Fin N)) :
    dctIVEquiv N x = WithLp.toLp 2 (dctIV N *ᵥ x.ofLp) :=
  rfl

/-- Entrywise evaluation formula for `Matrix.dctIVEquiv`. -/
@[simp, grind =]
theorem dctIVEquiv_apply (N : ℕ) [NeZero N] (x : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    dctIVEquiv N x k = ∑ n : Fin N, dctIV N k n * x n :=
  rfl

/-- The linear isometry `Matrix.dctIVEquiv N` is its own inverse. -/
theorem dctIVEquiv_symm_eq_self (N : ℕ) [NeZero N] :
    (dctIVEquiv N).symm = dctIVEquiv N :=
  rfl

/-- Pointwise evaluation of `(Matrix.dctIVEquiv N).symm`. -/
@[simp]
theorem dctIVEquiv_symm_apply (N : ℕ) [NeZero N] (x : EuclideanSpace ℝ (Fin N)) :
    (dctIVEquiv N).symm x = dctIVEquiv N x :=
  rfl

/-- Applying `Matrix.dctIVEquiv N` twice returns the original vector. -/
@[simp]
theorem dctIVEquiv_dctIVEquiv (N : ℕ) [NeZero N] (x : EuclideanSpace ℝ (Fin N)) :
    dctIVEquiv N (dctIVEquiv N x) = x := by
  simpa only [dctIVEquiv_symm_apply] using (dctIVEquiv N).symm_apply_apply x

/-- `Matrix.dctIVEquiv N` preserves the inner product on `EuclideanSpace ℝ (Fin N)`. -/
theorem inner_dctIVEquiv (N : ℕ) [NeZero N] (x y : EuclideanSpace ℝ (Fin N)) :
    ⟪dctIVEquiv N x, dctIVEquiv N y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (dctIVEquiv N).inner_map_map x y

/-- `Matrix.dctIVEquiv N` preserves the Euclidean norm on `EuclideanSpace ℝ (Fin N)`. -/
theorem norm_dctIVEquiv (N : ℕ) [NeZero N] (x : EuclideanSpace ℝ (Fin N)) :
    ‖dctIVEquiv N x‖ = ‖x‖ :=
  (dctIVEquiv N).norm_map x

/-- `Matrix.dctIVEquiv N` is continuous on `EuclideanSpace ℝ (Fin N)`. -/
theorem continuous_dctIVEquiv (N : ℕ) [NeZero N] : Continuous (dctIVEquiv N) :=
  (dctIVEquiv N).continuous

/-- `Matrix.dctIVEquiv N` is Fréchet differentiable everywhere on `EuclideanSpace ℝ (Fin N)`, with
Fréchet derivative equal to its continuous linear operator. -/
theorem hasFDerivAt_dctIVEquiv (N : ℕ) [NeZero N] (x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (dctIVEquiv N)
      (dctIVEquiv N).toContinuousLinearEquiv.toContinuousLinearMap x :=
  (dctIVEquiv N).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt

end EuclideanSpace

/-! ### 4. Zero-Mode Positivity and Strict Antitonicity -/

section ZeroMode

/-- For `N ≥ 1`, every entry of row `0` of `Matrix.dctIV N` is strictly positive. -/
theorem dctIV_zero_pos (N : ℕ) [NeZero N] (n : Fin N) : 0 < dctIV N 0 n := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h0 : ((0 : Fin N) : ℝ) = 0 := by simp
  have h2n_lt : 2 * (n : ℝ) + 1 < 2 * (N : ℝ) := by
    have hn : 2 * (n : ℕ) + 1 < 2 * N := by omega
    exact_mod_cast hn
  have harg_pos : 0 < Real.pi / (4 * (N : ℝ)) * ((2 * ((0 : Fin N) : ℝ) + 1) *
      (2 * (n : ℝ) + 1)) := by
    rw [h0]
    positivity
  have harg_lt : Real.pi / (4 * (N : ℝ)) * ((2 * ((0 : Fin N) : ℝ) + 1) *
      (2 * (n : ℝ) + 1)) < Real.pi / 2 := by
    rw [h0]
    calc
      Real.pi / (4 * (N : ℝ)) * ((2 * 0 + 1) * (2 * (n : ℝ) + 1))
        = Real.pi / (4 * (N : ℝ)) * (2 * (n : ℝ) + 1) := by ring
      _ < Real.pi / (4 * (N : ℝ)) * (2 * (N : ℝ)) := by
          exact mul_lt_mul_of_pos_left h2n_lt (by positivity)
      _ = Real.pi / 2 := by
          field_simp [hN_pos.ne']
          ring
  have hcos : 0 < Real.cos (Real.pi / (4 * (N : ℝ)) * ((2 * ((0 : Fin N) : ℝ) + 1) *
      (2 * (n : ℝ) + 1))) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_lt⟩
  have hsqrt : 0 < Real.sqrt (2 / (N : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rw [dctIV_apply]
  exact mul_pos hsqrt hcos

/-- For `N ≥ 1`, row `0` of `Matrix.dctIV N` is strictly antitone in the column index `n`. -/
theorem dctIV_zero_strictAnti (N : ℕ) [NeZero N] :
    StrictAnti (fun n : Fin N ↦ dctIV N 0 n) := by
  intro m n hmn
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set α : Fin N → ℝ := fun i ↦ Real.pi / (4 * (N : ℝ)) * (2 * (i : ℝ) + 1)
  have hα_nonneg : 0 ≤ α m := by
    dsimp [α]
    positivity
  have hα_le_pi : α n ≤ Real.pi := by
    have hn_lt : 2 * (n : ℝ) + 1 < 2 * (N : ℝ) := by
      have hn : 2 * (n : ℕ) + 1 < 2 * N := by omega
      exact_mod_cast hn
    dsimp [α]
    calc
      Real.pi / (4 * (N : ℝ)) * (2 * (n : ℝ) + 1)
        ≤ Real.pi / (4 * (N : ℝ)) * (2 * (N : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hn_lt.le (by positivity)
      _ = Real.pi / 2 := by
          field_simp [hN_pos.ne']
          ring
      _ ≤ Real.pi := by linarith [Real.pi_pos]
  have hα_lt : α m < α n := by
    dsimp [α]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    linarith
  have hcos : Real.cos (α n) < Real.cos (α m) :=
    Real.strictAntiOn_cos ⟨hα_nonneg, (hα_lt.trans_le hα_le_pi).le⟩
      ⟨hα_nonneg.trans hα_lt.le, hα_le_pi⟩ hα_lt
  have hsqrt : 0 < Real.sqrt (2 / (N : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have h0 : ((0 : Fin N) : ℝ) = 0 := by simp
  dsimp only
  rw [dctIV_apply, dctIV_apply, h0]
  simp only [mul_zero, zero_add, one_mul]
  exact mul_lt_mul_of_pos_left hcos hsqrt

/-- For `N ≥ 1`, every entry of row `0` of `Matrix.dctIV N` is bounded above by entry `(0, 0)`. -/
theorem dctIV_zero_le_zero_zero (N : ℕ) [NeZero N] (n : Fin N) :
    dctIV N 0 n ≤ dctIV N 0 0 :=
  (dctIV_zero_strictAnti N).antitone (Fin.zero_le n)

end ZeroMode

/-! ### 5. Concrete Small-Dimension Witnesses and Phase Sharpness -/

section Witnesses

/-- For `N = 1`, the unique entry `(0, 0)` of `Matrix.dctIV 1` equals `1`. -/
theorem dctIV_one_zero_zero : dctIV 1 0 0 = 1 := by
  rw [dctIV_apply]
  norm_num [Real.cos_pi_div_four]
  rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- For `N = 1`, `Matrix.dctIV 1` is the $1 \times 1$ identity matrix. -/
theorem dctIV_one_eq_one : dctIV 1 = 1 := by
  ext k n
  fin_cases k
  fin_cases n
  simpa using dctIV_one_zero_zero

/-- For `N = 2`, entry `(1, 1)` of `Matrix.dctIV 2` is the negative of entry `(0, 0)`. -/
theorem dctIV_two_one_one_eq_neg : dctIV 2 1 1 = -dctIV 2 0 0 := by
  simp only [dctIV_apply]
  have h1 : Real.pi / (4 * ((2 : ℕ) : ℝ)) *
      ((2 * (((1 : Fin 2) : ℕ) : ℝ) + 1) * (2 * (((1 : Fin 2) : ℕ) : ℝ) + 1)) =
      Real.pi / 8 + Real.pi := by norm_num; ring
  have h0 : Real.pi / (4 * ((2 : ℕ) : ℝ)) *
      ((2 * (((0 : Fin 2) : ℕ) : ℝ) + 1) * (2 * (((0 : Fin 2) : ℕ) : ℝ) + 1)) =
      Real.pi / 8 := by norm_num
  rw [h1, h0, Real.cos_add_pi, mul_neg]

/-- For `N = 2`, entry `(0, 1)` of `Matrix.dctIV 2` is strictly smaller than entry `(0, 0)`. -/
theorem dctIV_two_zero_one_lt_zero_zero : dctIV 2 0 1 < dctIV 2 0 0 :=
  dctIV_zero_strictAnti 2 (by decide : (0 : Fin 2) < 1)

/-- Modified half-period cosine matrix using phase factor $\pi/(2N)$ instead of $\pi/(4N)$, used
as a phase-sharpness counterexample showing failure of orthogonality. -/
@[expose] noncomputable def wrongPhaseCosineMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (k n : Fin N) ↦
    Real.sqrt (2 / (N : ℝ)) *
      Real.cos (Real.pi / (2 * (N : ℝ)) * ((2 * (k : ℝ) + 1) * (2 * (n : ℝ) + 1)))

/-- Matrix-level definitional formula for `Matrix.wrongPhaseCosineMatrix`. -/
theorem wrongPhaseCosineMatrix_def (N : ℕ) :
    wrongPhaseCosineMatrix N = Matrix.of fun (k n : Fin N) ↦
      Real.sqrt (2 / (N : ℝ)) *
        Real.cos (Real.pi / (2 * (N : ℝ)) * ((2 * (k : ℝ) + 1) * (2 * (n : ℝ) + 1))) :=
  rfl

/-- Entrywise evaluation formula for `Matrix.wrongPhaseCosineMatrix`. -/
@[simp, grind =]
theorem wrongPhaseCosineMatrix_apply (N : ℕ) (k n : Fin N) :
    wrongPhaseCosineMatrix N k n =
      Real.sqrt (2 / (N : ℝ)) *
        Real.cos (Real.pi / (2 * (N : ℝ)) * ((2 * (k : ℝ) + 1) * (2 * (n : ℝ) + 1))) :=
  rfl

/-- At `N = 2`, the dot product of rows `0` and `1` of `Matrix.wrongPhaseCosineMatrix 2` equals
`-1`. -/
theorem wrongPhaseCosineMatrix_two_dotProduct :
    wrongPhaseCosineMatrix 2 0 ⬝ᵥ wrongPhaseCosineMatrix 2 1 = -1 := by
  rw [dotProduct, Fin.sum_univ_two]
  simp only [wrongPhaseCosineMatrix_apply, Fin.val_zero, Fin.val_one]
  norm_num
  have h3 : Real.pi / 4 * 3 = Real.pi - Real.pi / 4 := by ring
  have h9 : Real.pi / 4 * 9 = Real.pi / 4 + 2 * Real.pi := by ring
  rw [h3, h9, Real.cos_pi_sub, Real.cos_add_two_pi, Real.cos_pi_div_four]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Phase sharpness at `N = 2`: replacing $\pi/(4N)$ by $\pi/(2N)$ destroys row orthogonality. -/
theorem not_hasOrthogonalRows_wrongPhaseCosineMatrix_two :
    ¬(wrongPhaseCosineMatrix 2).HasOrthogonalRows := by
  intro h
  have hzero : wrongPhaseCosineMatrix 2 0 ⬝ᵥ wrongPhaseCosineMatrix 2 1 = 0 :=
    h (by decide : (0 : Fin 2) ≠ 1)
  rw [wrongPhaseCosineMatrix_two_dotProduct] at hzero
  norm_num at hzero

end Witnesses

end Matrix
