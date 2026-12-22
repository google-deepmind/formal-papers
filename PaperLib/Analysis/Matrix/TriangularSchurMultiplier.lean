module

public import PaperLib.Analysis.Matrix.SchurMultiplier

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Schur Multiplier Norm of Triangular Truncation Matrices

For $n \in \mathbb{N}$ and $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike 𝕜]`), this module
introduces the $n \times n$ lower-triangular all-ones matrix `Matrix.lowerTriangularOnes` ($T_n$)
and strict Toeplitz sign matrix `Matrix.strictSignMatrix` ($S_n$), establishes the algebraic
decomposition $T_n = \frac{1}{2} I_n + \frac{1}{2} \mathbf{1}_{n \times n} + \frac{1}{2} S_n$,
derives the discrete half-shifted Fourier representation
$$S_n = \frac{1}{n} \sum_{s = 0}^{n - 1} (-i \cot \theta_s)\, (u_s \otimes \overline{u_s}), \qquad
  \theta_s = \frac{(2s + 1)\pi}{2n},$$
and proves the Angelos–Cowen–Narayan (1992) logarithmic Schur multiplier norm upper bounds
$\|S_n\|_m \le \frac{2}{\pi}(1 + \log n)$ and $\|T_n\|_m \le 1 + \frac{1}{\pi}(1 + \log n)$ for
all $n \ge 1$, together with exact low-order evaluations and strict separation $\|T_2\|_m > 1$.

## Main declarations

- `Matrix.lowerTriangularMask`, `Matrix.lowerTriangularMask_def`,
  `Matrix.lowerTriangularMask_apply`, `Matrix.isLowerTriangular_lowerTriangularMask`: canonical
  lower-triangular `{0, 1}` mask matrix.
- `Matrix.strictLowerMask`, `Matrix.strictLowerMask_def`, `Matrix.strictLowerMask_apply`,
  `Matrix.isLowerTriangular_strictLowerMask`,
  `Matrix.lowerTriangularMask_eq_strictLowerMask_add_one`: canonical strictly lower-triangular
  `{0, 1}` mask matrix.
- `Matrix.lowerTriangularOnes`, `Matrix.lowerTriangularOnes_def`,
  `Matrix.lowerTriangularOnes_apply`: the lower-triangular all-ones matrix $T_n$ on `Fin n`.
- `Matrix.strictSignMatrix`, `Matrix.strictSignMatrix_def`, `Matrix.strictSignMatrix_apply`,
  `Matrix.strictSignMatrix_eq_sub_conjTranspose`, `Matrix.lowerTriangularOnes_eq_half_add`,
  `Matrix.strictSignMatrix_eq_dft_sum`: the strict sign matrix $S_n$ and its half-shifted
  discrete Fourier decomposition.
- `Matrix.schurMultiplierNorm_strictSignMatrix_le`,
  `Matrix.schurMultiplierNorm_lowerTriangularOnes_le`: the Angelos–Cowen–Narayan logarithmic
  upper bounds on `schurMultiplierNorm`.
- `Matrix.schurMultiplierNorm_lowerTriangularOnes_one`,
  `Matrix.one_lt_schurMultiplierNorm_lowerTriangularOnes_two`,
  `Matrix.schurMultiplierNorm_strictSignMatrix_two_eq_one`: low-order exact values and strict
  separation witnesses.

## References

- J. R. Angelos, C. C. Cowen, and S. K. Narayan, *Triangular truncation and finding the norm of a
  Hadamard multiplier*, Linear Algebra Appl. **170** (1992), 117–135,
  `doi:10.1016/0024-3795(92)90414-6`.
- R. Bhatia, W. Kahan, and R.-C. Li, *Pinchings and norms of scaled triangular matrices*, Linear and
  Multilinear Algebra **50** (2002), no. 1, 15–21, `doi:10.1080/03081080290011674`.
- R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  `doi:10.1017/cbo9780511840371`.
* Walter D. van Suijlekom, *Gromov-Hausdorff convergence of state spaces for spectral
  truncations*, arXiv:2005.08544 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace Matrix

noncomputable section

/-! ### Definitions and Algebraic Structure -/

section Masks

/-- Lower-triangular `{0, 1}` mask matrix on `m` with entry `1` when `j ≤ i` and `0` else. -/
@[expose] def lowerTriangularMask (m R : Type*) [LE m] [DecidableLE m] [Zero R] [One R] :
    Matrix m m R :=
  Matrix.of fun i j ↦ if j ≤ i then 1 else 0

/-- Definitional expansion of `Matrix.lowerTriangularMask`. -/
theorem lowerTriangularMask_def (m R : Type*) [LE m] [DecidableLE m] [Zero R] [One R] :
    lowerTriangularMask m R = Matrix.of fun i j ↦ if j ≤ i then (1 : R) else 0 := rfl

/-- Entrywise evaluation of `Matrix.lowerTriangularMask`. -/
@[simp, grind =] theorem lowerTriangularMask_apply {m R : Type*} [LE m] [DecidableLE m]
    [Zero R] [One R] (i j : m) : lowerTriangularMask m R i j = if j ≤ i then (1 : R) else 0 := rfl

/-- Over any preorder, `Matrix.lowerTriangularMask` is lower triangular. -/
theorem isLowerTriangular_lowerTriangularMask (m R : Type*) [Preorder m] [DecidableLE m]
    [Zero R] [One R] : (lowerTriangularMask m R).IsLowerTriangular := fun i j (hij : i < j) ↦ by
  simp [not_le_of_gt hij]

/-- Strictly lower-triangular `{0, 1}` mask matrix on `m` with entry `1` when `j < i` and `0`
else. -/
@[expose] def strictLowerMask (m R : Type*) [LT m] [DecidableLT m] [Zero R] [One R] :
    Matrix m m R :=
  Matrix.of fun i j ↦ if j < i then 1 else 0

/-- Definitional expansion of `Matrix.strictLowerMask`. -/
theorem strictLowerMask_def (m R : Type*) [LT m] [DecidableLT m] [Zero R] [One R] :
    strictLowerMask m R = Matrix.of fun i j ↦ if j < i then (1 : R) else 0 := rfl

/-- Entrywise evaluation of `Matrix.strictLowerMask`. -/
@[simp, grind =] theorem strictLowerMask_apply {m R : Type*} [LT m] [DecidableLT m]
    [Zero R] [One R] (i j : m) : strictLowerMask m R i j = if j < i then (1 : R) else 0 := rfl

/-- Over any preorder, `Matrix.strictLowerMask` is lower triangular. -/
theorem isLowerTriangular_strictLowerMask (m R : Type*) [Preorder m] [DecidableLT m]
    [Zero R] [One R] : (strictLowerMask m R).IsLowerTriangular := fun i j (hij : i < j) ↦ by
  simp [lt_asymm hij]

/-- Over a partial order, `lowerTriangularMask m R` splits as `strictLowerMask m R + 1`. -/
theorem lowerTriangularMask_eq_strictLowerMask_add_one (m R : Type*) [PartialOrder m]
    [DecidableEq m] [DecidableLE m] [DecidableLT m] [AddZeroClass R] [One R] :
    lowerTriangularMask m R = strictLowerMask m R + 1 := by
  ext i j
  by_cases hji : j < i
  · simp [hji, hji.le, hji.ne']
  · by_cases hij : i = j
    · subst hij; simp
    · have hnot : ¬ j ≤ i := fun h ↦ hji (lt_of_le_of_ne h (Ne.symm hij))
      simp [hji, hij, hnot]

end Masks

section Definitions

variable (𝕜 : Type*) [Semiring 𝕜]

/-- The `n × n` lower-triangular all-ones matrix `(T_n)_{j, k} = 1` for `k ≤ j` and `0` for
`j < k`. -/
@[expose] def lowerTriangularOnes (n : ℕ) : Matrix (Fin n) (Fin n) 𝕜 :=
  lowerTriangularMask (Fin n) 𝕜

/-- Definitional expansion of `Matrix.lowerTriangularOnes`. -/
theorem lowerTriangularOnes_def (n : ℕ) :
    lowerTriangularOnes 𝕜 n = Matrix.of fun j k ↦ if k ≤ j then 1 else 0 := rfl

/-- Entrywise evaluation of `Matrix.lowerTriangularOnes`. -/
@[simp, grind =] theorem lowerTriangularOnes_apply (n : ℕ) (j k : Fin n) :
    lowerTriangularOnes 𝕜 n j k = if k ≤ j then 1 else 0 := rfl

end Definitions

section SignMatrix

variable (𝕜 : Type*) [Ring 𝕜]

/-- The `n × n` strict Toeplitz sign matrix `(S_n)_{j, k} = 1` if `k < j`, `0` if `j = k`, and
`-1` if `j < k`. -/
@[expose] def strictSignMatrix (n : ℕ) : Matrix (Fin n) (Fin n) 𝕜 :=
  strictLowerMask (Fin n) 𝕜 - (strictLowerMask (Fin n) 𝕜)ᵀ

/-- Definitional expansion of `Matrix.strictSignMatrix`. -/
theorem strictSignMatrix_def (n : ℕ) :
    strictSignMatrix 𝕜 n = Matrix.of fun j k ↦ if k < j then 1 else if j < k then -1 else 0 := by
  ext j k
  simp only [strictSignMatrix, Matrix.sub_apply, Matrix.transpose_apply, strictLowerMask_apply,
    Matrix.of_apply]
  rcases lt_trichotomy k j with hkj | hjk | hjk
  · simp [hkj, hkj.asymm]
  · simp [hjk]
  · simp [hjk, hjk.asymm]

/-- Entrywise evaluation of `Matrix.strictSignMatrix`. -/
@[simp, grind =] theorem strictSignMatrix_apply (n : ℕ) (j k : Fin n) :
    strictSignMatrix 𝕜 n j k = if k < j then 1 else if j < k then -1 else 0 := by
  rw [strictSignMatrix_def, Matrix.of_apply]

/-- Decomposition `S_n = T_n - T_nᴴ` over `[RCLike 𝕜]`. -/
theorem strictSignMatrix_eq_sub_conjTranspose {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) :
    strictSignMatrix 𝕜 n = lowerTriangularOnes 𝕜 n - (lowerTriangularOnes 𝕜 n)ᴴ := by
  ext j k
  change strictSignMatrix 𝕜 n j k =
    lowerTriangularOnes 𝕜 n j k - star (lowerTriangularOnes 𝕜 n k j)
  rw [strictSignMatrix_apply, lowerTriangularOnes_apply, lowerTriangularOnes_apply]
  rcases lt_trichotomy k j with hkj | rfl | hjk
  · have hnot : ¬ j ≤ k := not_le.mpr hkj
    simp [hkj, hkj.le, hnot]
  · simp
  · have hnot1 : ¬ k < j := not_lt.mpr hjk.le
    have hnot2 : ¬ k ≤ j := not_le.mpr hjk
    simp [hjk, hnot1, hnot2, hjk.le]

/-- Half-sum identity `T_n = (1 / 2) • 1 + (1 / 2) • J_n + (1 / 2) • S_n` over `[RCLike 𝕜]`. -/
theorem lowerTriangularOnes_eq_half_add {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) :
    lowerTriangularOnes 𝕜 n =
      ((2⁻¹ : ℝ) : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) +
        ((2⁻¹ : ℝ) : 𝕜) • (Matrix.of fun (_ _ : Fin n) ↦ (1 : 𝕜)) +
        ((2⁻¹ : ℝ) : 𝕜) • strictSignMatrix 𝕜 n := by
  ext j k
  change lowerTriangularOnes 𝕜 n j k =
    ((2⁻¹ : ℝ) : 𝕜) * (1 : Matrix (Fin n) (Fin n) 𝕜) j k +
      ((2⁻¹ : ℝ) : 𝕜) * 1 +
      ((2⁻¹ : ℝ) : 𝕜) * strictSignMatrix 𝕜 n j k
  rw [lowerTriangularOnes_apply, strictSignMatrix_apply]
  have hinv : ((2⁻¹ : ℝ) : 𝕜) + ((2⁻¹ : ℝ) : 𝕜) = 1 := by
    rw [← RCLike.ofReal_add]
    norm_num
  rcases lt_trichotomy k j with hkj | rfl | hjk
  · have hnot : ¬ j = k := ne_of_gt hkj
    simp only [hkj.le, ↓reduceIte, Matrix.one_apply_ne hnot, hkj]
    rw [mul_zero, zero_add, mul_one, hinv]
  · simp only [le_rfl, ↓reduceIte, Matrix.one_apply_eq, lt_self_iff_false]
    rw [mul_one, mul_zero, add_zero, hinv]
  · have hnot1 : ¬ k ≤ j := not_le.mpr hjk
    have hnot2 : ¬ k < j := not_lt.mpr hjk.le
    simp [hnot1, Matrix.one_apply_ne (ne_of_lt hjk), hnot2, hjk]

end SignMatrix

/-! ### Discrete Fourier Expansion of the Strict Sign Matrix -/

section DFTExpansion

private noncomputable def dftAngle (n s : ℕ) : ℝ :=
  ((2 * (s : ℝ) + 1) * Real.pi) / (2 * (n : ℝ))

private noncomputable def dftVec (n s : ℕ) : Fin n → ℂ :=
  fun j ↦ Complex.exp (2 * ((j : ℕ) : ℂ) * ((dftAngle n s : ℝ) : ℂ) * Complex.I)

private lemma dftAngle_pos {n : ℕ} (hn : 0 < n) (s : ℕ) : 0 < dftAngle n s := by
  unfold dftAngle
  positivity

private lemma dftAngle_lt_pi {n s : ℕ} (hs : s < n) : dftAngle n s < Real.pi := by
  unfold dftAngle
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt s.zero_le hs)
  have h1 : 2 * (s : ℝ) + 1 < 2 * (n : ℝ) := by exact_mod_cast (by omega : 2 * s + 1 < 2 * n)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

private lemma sin_dftAngle_pos {n s : ℕ} (hs : s < n) : 0 < Real.sin (dftAngle n s) :=
  Real.sin_pos_of_pos_of_lt_pi (dftAngle_pos (lt_of_le_of_lt s.zero_le hs) s) (dftAngle_lt_pi hs)

private lemma dftAngle_add_mirror {n s : ℕ} (hs : s < n) :
    dftAngle n s + dftAngle n (n - 1 - s) = Real.pi := by
  unfold dftAngle
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt s.zero_le hs)
  have hcast : ((n - 1 - s : ℕ) : ℝ) = (n : ℝ) - 1 - (s : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  field_simp [hn_pos.ne']
  ring

private lemma dftRoot_pow_nat (n s : ℕ) (m : ℕ) :
    (Complex.exp (2 * ((dftAngle n s : ℝ) : ℂ) * Complex.I)) ^ m =
      Complex.exp (2 * (m : ℂ) * ((dftAngle n s : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  ring

private lemma dftRoot_ne_one {n s : ℕ} (hs : s < n) :
    Complex.exp (2 * ((dftAngle n s : ℝ) : ℂ) * Complex.I) ≠ 1 := by
  intro h
  rw [show (2 : ℂ) * ((dftAngle n s : ℝ) : ℂ) * Complex.I =
    ((2 * dftAngle n s : ℝ) : ℂ) * Complex.I by push_cast; ring] at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have hmul : 2 * dftAngle n s = (m : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hm
    simpa [Complex.mul_im] using him
  have h0 : 0 < dftAngle n s := dftAngle_pos (lt_of_le_of_lt s.zero_le hs) s
  have hpi : dftAngle n s < Real.pi := dftAngle_lt_pi hs
  have hm0 : (0 : ℝ) < m := by nlinarith [Real.pi_pos]
  have hm1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hm_int : 0 < m := by exact_mod_cast hm0
  have hm_lt : m < 1 := by exact_mod_cast hm1
  omega

private lemma neg_I_mul_cot_eq {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    -Complex.I * (((Real.cos θ : ℝ) : ℂ) / ((Real.sin θ : ℝ) : ℂ)) =
      (Complex.exp (2 * (θ : ℂ) * Complex.I) + 1) /
        (Complex.exp (2 * (θ : ℂ) * Complex.I) - 1) := by
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hne : z ≠ 0 := Complex.exp_ne_zero _
  have hz2 : Complex.exp (2 * (θ : ℂ) * Complex.I) = z ^ 2 := by
    rw [show 2 * (θ : ℂ) * Complex.I = ((θ : ℂ) * Complex.I) + ((θ : ℂ) * Complex.I) by ring,
      Complex.exp_add, ← pow_two]
  have hz : z = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    simp only [z, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hzi : z⁻¹ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show z⁻¹ = Complex.exp (-(θ : ℂ) * Complex.I) by
      simp only [z, neg_mul, Complex.exp_neg]]
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hadd : z + z⁻¹ = 2 * (Real.cos θ : ℂ) := by
    calc z + z⁻¹ = ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) +
          ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) := congrArg₂ (· + ·) hz hzi
      _ = 2 * (Real.cos θ : ℂ) := by ring
  have hsub : z - z⁻¹ = 2 * Complex.I * (Real.sin θ : ℂ) := by
    calc z - z⁻¹ = ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) -
          ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) := congrArg₂ (· - ·) hz hzi
      _ = 2 * Complex.I * (Real.sin θ : ℂ) := by ring
  have hcos : ((Real.cos θ : ℝ) : ℂ) = (z + z⁻¹) / 2 := by rw [hadd]; ring
  have hsin_eq : ((Real.sin θ : ℝ) : ℂ) = (z - z⁻¹) / (2 * Complex.I) := by
    rw [hsub]; field_simp [Complex.I_ne_zero]
  have hsub_ne : z - z⁻¹ ≠ 0 := by
    intro h
    apply hsin
    apply Complex.ofReal_injective
    rw [hsin_eq, h, zero_div, Complex.ofReal_zero]
  have hz2_ne : z ^ 2 - 1 ≠ 0 := by
    intro h
    apply hsub_ne
    calc z - z⁻¹ = (z ^ 2 - 1) * z⁻¹ := by field_simp [hne]
      _ = 0 := by rw [h, zero_mul]
  rw [hz2, hcos, hsin_eq]
  field_simp [hne, hsub_ne, hz2_ne, Complex.I_ne_zero]
  rw [Complex.I_sq]
  ring

private lemma sum_dftRoot_pow_eq_zero {n : ℕ} (hn : 0 < n) {r : ℕ} (hr0 : 0 < r) (hrn : r < n) :
    ∑ s ∈ Finset.range n, (Complex.exp (2 * ((dftAngle n s : ℝ) : ℂ) * Complex.I)) ^ r = 0 := by
  have hterm (s : ℕ) :
      (Complex.exp (2 * ((dftAngle n s : ℝ) : ℂ) * Complex.I)) ^ r =
        Complex.exp ((r : ℂ) * (Real.pi : ℂ) / (n : ℂ) * Complex.I) *
          (Complex.exp (2 * (r : ℂ) * (Real.pi : ℂ) / (n : ℂ) * Complex.I)) ^ s := by
    rw [dftRoot_pow_nat, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    unfold dftAngle
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast
    field_simp [hn_c]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  set ω : ℂ := Complex.exp (2 * (r : ℂ) * (Real.pi : ℂ) / (n : ℂ) * Complex.I)
  have hω_pow : ω ^ n = 1 := by
    rw [← Complex.exp_natCast_mul]
    have harg : (n : ℂ) * (2 * (r : ℂ) * (Real.pi : ℂ) / (n : ℂ) * Complex.I) =
        (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn_c]
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
  have hω_ne : ω ≠ 1 := by
    intro h
    dsimp [ω] at h
    rw [show 2 * (r : ℂ) * (Real.pi : ℂ) / (n : ℂ) * Complex.I =
      ((2 * (r : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring] at h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
    have hdiv : (2 * (r : ℝ) * Real.pi / (n : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hm
      simpa [Complex.mul_im] using him
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr0
    have hr_lt : (r : ℝ) < n := Nat.cast_lt.mpr hrn
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hm_eq : (m : ℝ) = (r : ℝ) / n := by
      field_simp [hn_pos.ne', hpi] at hdiv ⊢
      linarith
    have hm0 : (0 : ℝ) < m := by rw [hm_eq]; exact div_pos hr_pos hn_pos
    have hm1 : (m : ℝ) < 1 := by rw [hm_eq]; exact (div_lt_one hn_pos).mpr hr_lt
    have hm_gt : 0 < m := by exact_mod_cast hm0
    have hm_lt : m < 1 := by exact_mod_cast hm1
    omega
  have hgeom := geom_sum_mul ω n
  rw [hω_pow, sub_self] at hgeom
  have hsum : ∑ i ∈ Finset.range n, ω ^ i = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)
  rw [hsum, mul_zero]

private lemma sum_cot_dftAngle_eq_zero (n : ℕ) :
    ∑ s ∈ Finset.range n,
      (-Complex.I * (((Real.cos (dftAngle n s) : ℝ) : ℂ) / ((Real.sin (dftAngle n s) : ℝ) : ℂ))) =
      0 := by
  have hrev := Finset.sum_range_reflect
    (fun s ↦ -Complex.I *
      (((Real.cos (dftAngle n s) : ℝ) : ℂ) / ((Real.sin (dftAngle n s) : ℝ) : ℂ))) n
  have hpair (s : ℕ) (hs : s ∈ Finset.range n) :
      ((Real.cos (dftAngle n (n - 1 - s)) : ℝ) : ℂ) /
          ((Real.sin (dftAngle n (n - 1 - s)) : ℝ) : ℂ) =
        -(((Real.cos (dftAngle n s) : ℝ) : ℂ) / ((Real.sin (dftAngle n s) : ℝ) : ℂ)) := by
    rw [Finset.mem_range] at hs
    have hmir : dftAngle n (n - 1 - s) = Real.pi - dftAngle n s := by
      linarith [dftAngle_add_mirror hs]
    rw [hmir, Real.cos_pi_sub, Real.sin_pi_sub]
    push_cast
    ring
  set S : ℂ := ∑ s ∈ Finset.range n,
    (-Complex.I * (((Real.cos (dftAngle n s) : ℝ) : ℂ) / ((Real.sin (dftAngle n s) : ℝ) : ℂ)))
  have hneg : S = -S := by
    calc S = ∑ s ∈ Finset.range n,
        (-Complex.I * (((Real.cos (dftAngle n (n - 1 - s)) : ℝ) : ℂ) /
          ((Real.sin (dftAngle n (n - 1 - s)) : ℝ) : ℂ))) := hrev.symm
      _ = ∑ s ∈ Finset.range n,
        -(-Complex.I *
          (((Real.cos (dftAngle n s) : ℝ) : ℂ) / ((Real.sin (dftAngle n s) : ℝ) : ℂ))) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [hpair s hs]
          ring
      _ = -S := by simp only [Finset.sum_neg_distrib]; rfl
  have h2 : (2 : ℂ) * S = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma cot_dftAngle_mul_pow_eq {n s d : ℕ} (hs : s < n) (hd : 0 < d) :
    -Complex.I * (((Real.cos (dftAngle n s) : ℝ) : ℂ) / ((Real.sin (dftAngle n s) : ℝ) : ℂ)) *
        (Complex.exp (2 * ((dftAngle n s : ℝ) : ℂ) * Complex.I)) ^ d =
      -Complex.I * (((Real.cos (dftAngle n s) : ℝ) : ℂ) / ((Real.sin (dftAngle n s) : ℝ) : ℂ)) +
        (1 + (Complex.exp (2 * ((dftAngle n s : ℝ) : ℂ) * Complex.I)) ^ d +
          2 * ∑ r ∈ Finset.Ico 1 d,
            (Complex.exp (2 * ((dftAngle n s : ℝ) : ℂ) * Complex.I)) ^ r) := by
  set z : ℂ := Complex.exp (2 * ((dftAngle n s : ℝ) : ℂ) * Complex.I)
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr (dftRoot_ne_one hs)
  rw [neg_I_mul_cot_eq (sin_dftAngle_pos hs).ne']
  have hsum : (∑ r ∈ Finset.range d, z ^ r) * (z - 1) = z ^ d - 1 := geom_sum_mul z d
  have hpow_sub : (z + 1) / (z - 1) * z ^ d - (z + 1) / (z - 1) =
      (z + 1) * ∑ r ∈ Finset.range d, z ^ r := by
    apply mul_right_cancel₀ hne
    calc ((z + 1) / (z - 1) * z ^ d - (z + 1) / (z - 1)) * (z - 1)
        = (z + 1) * (z ^ d - 1) := by field_simp [hne]
      _ = (z + 1) * ((∑ r ∈ Finset.range d, z ^ r) * (z - 1)) := by rw [hsum]
      _ = ((z + 1) * ∑ r ∈ Finset.range d, z ^ r) * (z - 1) := by ring
  have hsplit : (z + 1) * ∑ r ∈ Finset.range d, z ^ r =
      1 + z ^ d + 2 * ∑ r ∈ Finset.Ico 1 d, z ^ r := by
    have hsplit1 : ∑ r ∈ Finset.range d, z ^ r = 1 + ∑ r ∈ Finset.Ico 1 d, z ^ r := by
      have h0 : 0 ∈ Finset.range d := Finset.mem_range.mpr hd
      rw [← Finset.add_sum_erase _ _ h0, pow_zero]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
      omega
    have hsplit2 : z * ∑ r ∈ Finset.range d, z ^ r = z ^ d + ∑ r ∈ Finset.Ico 1 d, z ^ r := by
      rw [Finset.mul_sum]
      have hshift : ∑ r ∈ Finset.range d, z * z ^ r =
          ∑ r ∈ Finset.Ico 1 (d + 1), z ^ r := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [add_tsub_cancel_right]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [add_comm 1 r, pow_succ']
      rw [hshift]
      have hd_mem : d ∈ Finset.Ico 1 (d + 1) := Finset.mem_Ico.mpr ⟨hd, Nat.lt_succ_self d⟩
      rw [← Finset.add_sum_erase _ _ hd_mem]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r
      simp only [Finset.mem_erase, Finset.mem_Ico]
      omega
    calc (z + 1) * ∑ r ∈ Finset.range d, z ^ r
        = z * ∑ r ∈ Finset.range d, z ^ r + ∑ r ∈ Finset.range d, z ^ r := by ring
      _ = (z ^ d + ∑ r ∈ Finset.Ico 1 d, z ^ r) + (1 + ∑ r ∈ Finset.Ico 1 d, z ^ r) := by
          rw [hsplit2, hsplit1]
      _ = 1 + z ^ d + 2 * ∑ r ∈ Finset.Ico 1 d, z ^ r := by ring
  linear_combination hpow_sub + hsplit

private lemma star_dftVec (n s : ℕ) (k : Fin n) :
    star (dftVec n s k) =
      Complex.exp (-2 * ((k : ℕ) : ℂ) * ((dftAngle n s : ℝ) : ℂ) * Complex.I) := by
  simp only [dftVec, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat, Complex.conj_natCast]
  congr 1
  ring

private lemma dft_coeff_entry {n : ℕ} (hn : 0 < n) (j k : Fin n) :
    ((n : ℂ)⁻¹) * ∑ s ∈ Finset.range n,
      (-Complex.I * (((Real.cos (dftAngle n s) : ℝ) : ℂ) / ((Real.sin (dftAngle n s) : ℝ) : ℂ))) *
        (dftVec n s j * star (dftVec n s k)) =
      strictSignMatrix ℂ n j k := by
  have hprod (s : ℕ) :
      dftVec n s j * star (dftVec n s k) =
        Complex.exp (2 * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * ((dftAngle n s : ℝ) : ℂ) * Complex.I) := by
    rw [dftVec, star_dftVec, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hprod]
  have hpos_sum {d : ℕ} (hd0 : 0 < d) (hdn : d < n) :
      ((n : ℂ)⁻¹) * ∑ s ∈ Finset.range n,
        (-Complex.I * (((Real.cos (dftAngle n s) : ℝ) : ℂ) / ((Real.sin (dftAngle n s) : ℝ) : ℂ))) *
          Complex.exp (2 * ((d : ℤ) : ℂ) * ((dftAngle n s : ℝ) : ℂ) * Complex.I) = 1 := by
    have hpow (s : ℕ) :
        Complex.exp (2 * ((d : ℤ) : ℂ) * ((dftAngle n s : ℝ) : ℂ) * Complex.I) =
          (Complex.exp (2 * ((dftAngle n s : ℝ) : ℂ) * Complex.I)) ^ d := by
      rw [dftRoot_pow_nat]
      congr 1
    simp_rw [hpow]
    have hterm :
        ∑ s ∈ Finset.range n,
          (-Complex.I *
            (((Real.cos (dftAngle n s) : ℝ) : ℂ) / ((Real.sin (dftAngle n s) : ℝ) : ℂ))) *
            (Complex.exp (2 * ((dftAngle n s : ℝ) : ℂ) * Complex.I)) ^ d =
          ∑ s ∈ Finset.range n,
            (-Complex.I *
              (((Real.cos (dftAngle n s) : ℝ) : ℂ) / ((Real.sin (dftAngle n s) : ℝ) : ℂ)) +
              (1 + (Complex.exp (2 * ((dftAngle n s : ℝ) : ℂ) * Complex.I)) ^ d +
                2 * ∑ r ∈ Finset.Ico 1 d,
                  (Complex.exp (2 * ((dftAngle n s : ℝ) : ℂ) * Complex.I)) ^ r)) :=
      Finset.sum_congr rfl fun s hs ↦ cot_dftAngle_mul_pow_eq (Finset.mem_range.mp hs) hd0
    rw [hterm, Finset.sum_add_distrib, sum_cot_dftAngle_eq_zero, zero_add,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, sum_dftRoot_pow_eq_zero hn hd0 hdn, add_zero,
      ← Finset.mul_sum, Finset.sum_comm]
    have hsum_r :
        ∑ r ∈ Finset.Ico 1 d, ∑ s ∈ Finset.range n,
          (Complex.exp (2 * ((dftAngle n s : ℝ) : ℂ) * Complex.I)) ^ r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      exact sum_dftRoot_pow_eq_zero hn hr.1 (lt_trans hr.2 hdn)
    rw [hsum_r, mul_zero, add_zero, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]
  rcases lt_trichotomy (k : ℕ) (j : ℕ) with hkj | hjk | hjk
  · have hkj_fin : k < j := hkj
    rw [strictSignMatrix_apply]
    simp only [hkj_fin, ↓reduceIte]
    set d : ℕ := (j : ℕ) - (k : ℕ)
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hkj
    have hd_lt : d < n := lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
    have hd_cast : ((j : ℤ) - (k : ℤ) : ℤ) = (d : ℤ) := by omega
    rw [hd_cast]
    exact hpos_sum hd_pos hd_lt
  · have hjk_fin : j = k := Fin.ext hjk.symm
    subst hjk_fin
    simp only [strictSignMatrix_apply, lt_self_iff_false, ↓reduceIte, sub_self, Int.cast_zero,
      mul_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [sum_cot_dftAngle_eq_zero, mul_zero]
  · have hjk_fin : j < k := hjk
    have hnot : ¬ k < j := not_lt.mpr hjk_fin.le
    rw [strictSignMatrix_apply]
    simp only [hnot, hjk_fin, ↓reduceIte]
    set d : ℕ := (k : ℕ) - (j : ℕ)
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hjk
    have hd_lt : d < n := lt_of_le_of_lt (Nat.sub_le _ _) k.isLt
    have hconj_eq :
        ((n : ℂ)⁻¹) * ∑ s ∈ Finset.range n,
          (-Complex.I *
            (((Real.cos (dftAngle n s) : ℝ) : ℂ) / ((Real.sin (dftAngle n s) : ℝ) : ℂ))) *
            Complex.exp (2 * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * ((dftAngle n s : ℝ) : ℂ) * Complex.I) =
          -(star (((n : ℂ)⁻¹) * ∑ s ∈ Finset.range n,
            (-Complex.I * (((Real.cos (dftAngle n s) : ℝ) : ℂ) /
              ((Real.sin (dftAngle n s) : ℝ) : ℂ))) *
              Complex.exp (2 * ((d : ℤ) : ℂ) * ((dftAngle n s : ℝ) : ℂ) * Complex.I))) := by
      simp only [Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum, map_neg,
        Complex.conj_I, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj, map_intCast, map_ofNat]
      have harg_eq (s : ℕ) :
          2 * ((d : ℤ) : ℂ) * ((dftAngle n s : ℝ) : ℂ) * (-Complex.I) =
            2 * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * ((dftAngle n s : ℝ) : ℂ) * Complex.I := by
        have hd_cast : ((d : ℤ) : ℂ) = (k : ℂ) - (j : ℂ) := by
          have : (d : ℤ) = (k : ℤ) - (j : ℤ) := by omega
          exact_mod_cast this
        rw [hd_cast]
        push_cast
        ring
      have hterm_eq (s : ℕ) :
          Complex.exp (2 * ((d : ℤ) : ℂ) * ((dftAngle n s : ℝ) : ℂ) * (-Complex.I)) =
            Complex.exp (2 * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) *
              ((dftAngle n s : ℝ) : ℂ) * Complex.I) := by
        rw [harg_eq s]
      simp_rw [hterm_eq]
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hconj_eq, hpos_sum hd_pos hd_lt, star_one]

private lemma strictSignMatrix_eq_dft_sum_aux {n : ℕ} (hn : 0 < n) :
    strictSignMatrix ℂ n =
      ((n : ℂ)⁻¹) • ∑ s ∈ Finset.range n,
        (-Complex.I * (((Real.cos (dftAngle n s) : ℝ) : ℂ) /
          ((Real.sin (dftAngle n s) : ℝ) : ℂ))) •
          Matrix.vecMulVec (dftVec n s) (fun k : Fin n ↦ star (dftVec n s k)) := by
  ext j k
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  exact (dft_coeff_entry hn j k).symm

/-- Discrete half-shifted Fourier expansion of `strictSignMatrix ℂ n` for `0 < n`:
`S_n = (1 / n) • ∑ s < n, (-i cot θ_s) • vecMulVec u_s (star u_s)`, where
`θ_s = (2s + 1)π / (2n)` and `(u_s)_j = exp(2 i j θ_s)`. -/
theorem strictSignMatrix_eq_dft_sum {n : ℕ} (hn : 0 < n) :
    strictSignMatrix ℂ n =
      ((n : ℂ)⁻¹) • ∑ s ∈ Finset.range n,
        (-Complex.I * (((Real.cos (((2 * (s : ℝ) + 1) * Real.pi) / (2 * (n : ℝ))) : ℝ) : ℂ) /
          ((Real.sin (((2 * (s : ℝ) + 1) * Real.pi) / (2 * (n : ℝ))) : ℝ) : ℂ))) •
          Matrix.vecMulVec
            (fun j : Fin n ↦
              Complex.exp (2 * ((j : ℕ) : ℂ) *
                ((((2 * (s : ℝ) + 1) * Real.pi) / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I))
            (fun k : Fin n ↦
              star (Complex.exp (2 * ((k : ℕ) : ℂ) *
                ((((2 * (s : ℝ) + 1) * Real.pi) / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I))) :=
  strictSignMatrix_eq_dft_sum_aux hn

end DFTExpansion

/-! ### Angelos–Cowen–Narayan Logarithmic Bounds -/

section Bounds

private lemma cot_convex_midpoint_le_integral {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ≤ Real.pi / 2) :
    (b - a) * (Real.cos ((a + b) / 2) / Real.sin ((a + b) / 2)) ≤
      ∫ t in a..b, Real.cos t / Real.sin t := by
  set c : ℝ := (a + b) / 2
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc_pi : c < Real.pi / 2 := by dsimp [c]; linarith
  have hc_sin_pos : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 (by linarith [Real.pi_pos])
  set cotf : ℝ → ℝ := fun t ↦ Real.cos t / Real.sin t
  set dcotf : ℝ → ℝ := fun t ↦ -(1 / Real.sin t ^ 2)
  have hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt cotf (dcotf t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have ht_pi : t < Real.pi := lt_of_le_of_lt (ht.2.trans hb) (half_lt_self Real.pi_pos)
    have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht0 ht_pi).ne'
    have hq := (Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) hsin
    convert hq using 1
    dsimp [dcotf]
    have hpy := Real.sin_sq_add_cos_sq t
    field_simp [hsin]
    linarith
  have hd_mono : MonotoneOn dcotf (Set.Icc a b) := by
    intro x hx y hy hxy
    dsimp [dcotf]
    rw [neg_le_neg_iff]
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    have hxs : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx0 (lt_of_le_of_lt (hx.2.trans hb) (half_lt_self Real.pi_pos))
    have hsin_le : Real.sin x ≤ Real.sin y :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], hx.2.trans hb⟩
        ⟨by linarith [Real.pi_pos], hy.2.trans hb⟩ hxy
    have hsq_le : Real.sin x ^ 2 ≤ Real.sin y ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (sq_pos_of_pos hxs) hsq_le
  have hcont : ContinuousOn cotf (Set.Icc a b) :=
    Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn fun t ht ↦
      (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le ha ht.1)
        (lt_of_le_of_lt (ht.2.trans hb) (half_lt_self Real.pi_pos))).ne'
  have hc_mem : c ∈ Set.Icc a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have htan (t : ℝ) (ht : t ∈ Set.Icc a b) :
      cotf c + dcotf c * (t - c) ≤ cotf t := by
    rcases lt_trichotomy c t with hct | rfl | htc
    · have hsub : Set.Icc c t ⊆ Set.Icc a b := Set.Icc_subset_Icc hc_mem.1 ht.2
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope cotf dcotf hct
        (hcont.mono hsub) fun x hx ↦ hderiv x (hsub ⟨hx.1.le, hx.2.le⟩)
      have hdc : dcotf c ≤ dcotf ξ := hd_mono hc_mem (hsub ⟨hξ.1.le, hξ.2.le⟩) hξ.1.le
      have hpos : 0 < t - c := sub_pos.mpr hct
      rw [eq_div_iff hpos.ne'] at hξ_eq
      nlinarith
    · simp
    · have hsub : Set.Icc t c ⊆ Set.Icc a b := Set.Icc_subset_Icc ht.1 hc_mem.2
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope cotf dcotf htc
        (hcont.mono hsub) fun x hx ↦ hderiv x (hsub ⟨hx.1.le, hx.2.le⟩)
      have hdc : dcotf ξ ≤ dcotf c := hd_mono (hsub ⟨hξ.1.le, hξ.2.le⟩) hc_mem hξ.2.le
      have hpos : 0 < c - t := sub_pos.mpr htc
      rw [eq_div_iff hpos.ne'] at hξ_eq
      nlinarith
  have hint_cot : IntervalIntegrable cotf MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab.le
  have hint_lin :
      IntervalIntegrable (fun t ↦ cotf c + dcotf c * (t - c)) MeasureTheory.volume a b :=
    (Continuous.add continuous_const
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable a b
  have hle := intervalIntegral.integral_mono_on hab.le hint_lin hint_cot htan
  have hlin_val : ∫ t in a..b, (cotf c + dcotf c * (t - c)) = (b - a) * cotf c := by
    have hfun : (fun t : ℝ ↦ cotf c + dcotf c * (t - c)) =
        fun t : ℝ ↦ (cotf c - dcotf c * c) + dcotf c * t := by
      ext t; ring
    have hc1 : IntervalIntegrable (fun _ : ℝ ↦ cotf c - dcotf c * c) MeasureTheory.volume a b :=
      continuous_const.intervalIntegrable a b
    have hc2 : IntervalIntegrable (fun t : ℝ ↦ dcotf c * t) MeasureTheory.volume a b :=
      (continuous_const.mul continuous_id).intervalIntegrable a b
    rw [hfun, intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_id]
    dsimp [c]
    ring
  rw [hlin_val] at hle
  exact hle

private lemma integral_cot_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    ∫ t in a..b, Real.cos t / Real.sin t = Real.log (Real.sin b) - Real.log (Real.sin a) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x ↦ Real.log (Real.sin x)) (Real.cos t / Real.sin t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have hsin_ne : Real.sin t ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le ha ht.1)
        (lt_of_le_of_lt (ht.2.trans hb) (half_lt_self Real.pi_pos))).ne'
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_sin t).log hsin_ne
  have hcont : ContinuousOn (fun t ↦ Real.cos t / Real.sin t) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn fun t ht ↦
      (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le ha ht.1)
        (lt_of_le_of_lt (ht.2.trans hb) (half_lt_self Real.pi_pos))).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)

private lemma sum_abs_cot_dftAngle_le {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n,
        |Real.cos (dftAngle n s) / Real.sin (dftAngle n s)| ≤
      (2 / Real.pi) * (1 + Real.log (n : ℝ)) := by
  set m : ℕ := n / 2
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hsymm :
      ∑ s ∈ Finset.range n, |Real.cos (dftAngle n s) / Real.sin (dftAngle n s)| =
        2 * ∑ s ∈ Finset.range m, (Real.cos (dftAngle n s) / Real.sin (dftAngle n s)) := by
    have hpair (s : ℕ) (hs : s < n) :
        |Real.cos (dftAngle n (n - 1 - s)) / Real.sin (dftAngle n (n - 1 - s))| =
          |Real.cos (dftAngle n s) / Real.sin (dftAngle n s)| := by
      have hmir : dftAngle n (n - 1 - s) = Real.pi - dftAngle n s := by
        linarith [dftAngle_add_mirror hs]
      rw [hmir, Real.cos_pi_sub, Real.sin_pi_sub, neg_div, abs_neg]
    have hnonneg {s : ℕ} (hs : s < m) :
        0 ≤ Real.cos (dftAngle n s) / Real.sin (dftAngle n s) := by
      have hlo : 0 < dftAngle n s := dftAngle_pos hn_pos s
      have hhi : dftAngle n s ≤ Real.pi / 2 := by
        unfold dftAngle
        have h1 : (2 * (s : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * s + 1 ≤ n)
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [Real.pi_pos]
      have hcos : 0 ≤ Real.cos (dftAngle n s) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhi⟩
      have hsin : 0 < Real.sin (dftAngle n s) := sin_dftAngle_pos (by omega)
      exact div_nonneg hcos hsin.le
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hm_eq : m = k := by omega
      have hsplit : Finset.range n = Finset.range m ∪ Finset.Ico m n := by
        ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range m) (Finset.Ico m n) := by
        rw [Finset.disjoint_left]; intro s hs1 hs2
        rw [Finset.mem_range] at hs1; rw [Finset.mem_Ico] at hs2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have htop :
          ∑ s ∈ Finset.Ico m n, |Real.cos (dftAngle n s) / Real.sin (dftAngle n s)| =
            ∑ s ∈ Finset.range m, |Real.cos (dftAngle n s) / Real.sin (dftAngle n s)| := by
        refine Finset.sum_bij (fun s _ ↦ n - 1 - s) ?_ ?_ ?_ ?_
        · intro s hs; rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega
        · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
        · intro b hb; rw [Finset.mem_range] at hb
          refine ⟨n - 1 - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro s hs; rw [Finset.mem_Ico] at hs; exact (hpair s hs.2).symm
      rw [htop, ← two_mul]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      exact abs_of_nonneg (hnonneg (Finset.mem_range.mp hs))
    · have hm_eq : m = k := by omega
      have hmid_eq : Real.cos (dftAngle n m) = 0 := by
        have hm_ang : dftAngle n m = Real.pi / 2 := by
          unfold dftAngle
          have hcast : 2 * (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : 2 * m + 1 = n)
          rw [hcast]
          field_simp [hn_r.ne']
        rw [hm_ang, Real.cos_pi_div_two]
      have hsplit1 : Finset.range n = Finset.range m ∪ ({m} ∪ Finset.Ico (m + 1) n) := by
        ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        omega
      have hdisj1 : Disjoint (Finset.range m) ({m} ∪ Finset.Ico (m + 1) n) := by
        rw [Finset.disjoint_left]; intro s hs1 hs2
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_Ico] at hs1 hs2
        omega
      have hdisj2 : Disjoint ({m} : Finset ℕ) (Finset.Ico (m + 1) n) := by
        rw [Finset.disjoint_left]; intro s hs1 hs2
        simp only [Finset.mem_singleton, Finset.mem_Ico] at hs1 hs2; omega
      rw [hsplit1, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton,
        hmid_eq, zero_div, abs_zero, zero_add]
      have htop :
          ∑ s ∈ Finset.Ico (m + 1) n, |Real.cos (dftAngle n s) / Real.sin (dftAngle n s)| =
            ∑ s ∈ Finset.range m, |Real.cos (dftAngle n s) / Real.sin (dftAngle n s)| := by
        refine Finset.sum_bij (fun s _ ↦ n - 1 - s) ?_ ?_ ?_ ?_
        · intro s hs; rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega
        · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
        · intro b hb; rw [Finset.mem_range] at hb
          refine ⟨n - 1 - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro s hs; rw [Finset.mem_Ico] at hs; exact (hpair s hs.2).symm
      rw [htop, ← two_mul]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      exact abs_of_nonneg (hnonneg (Finset.mem_range.mp hs))
  rw [hsymm]
  have hm_pos : 1 ≤ m := by omega
  have hsplit_m : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0_notin : (0 : ℕ) ∉ Finset.Ico 1 m := by simp
  rw [hsplit_m, Finset.sum_insert h0_notin]
  -- Term s = 0 bound: cot(pi/(2n)) <= 2n / pi
  have hterm0 : Real.cos (dftAngle n 0) / Real.sin (dftAngle n 0) ≤ (2 * (n : ℝ)) / Real.pi := by
    have hθ0_pos : 0 < dftAngle n 0 := dftAngle_pos hn_pos 0
    have hθ0_hi : dftAngle n 0 < Real.pi / 2 := by
      unfold dftAngle; simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [Real.pi_pos, show (2 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 2 < n)]
    have htan := Real.lt_tan hθ0_pos hθ0_hi
    have hcos_pos : 0 < Real.cos (dftAngle n 0) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ0_hi⟩
    have hsin_pos : 0 < Real.sin (dftAngle n 0) := sin_dftAngle_pos (by omega)
    have hcot_le : Real.cos (dftAngle n 0) / Real.sin (dftAngle n 0) ≤ (dftAngle n 0)⁻¹ := by
      rw [div_le_iff₀ hsin_pos]
      have h1 : dftAngle n 0 < Real.sin (dftAngle n 0) / Real.cos (dftAngle n 0) := by
        simpa [Real.tan_eq_sin_div_cos] using htan
      have h2 := (lt_div_iff₀ hcos_pos).mp h1
      have h3 : Real.cos (dftAngle n 0) ≤ Real.sin (dftAngle n 0) / dftAngle n 0 :=
        (le_div_iff₀ hθ0_pos).mpr (by linarith)
      simpa [div_eq_mul_inv, mul_comm] using h3
    refine hcot_le.trans_eq ?_
    unfold dftAngle
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, inv_div]
  -- Integral comparison for s in [1, m)
  have hterm_tail (s : ℕ) (hs : s ∈ Finset.Ico 1 m) :
      Real.cos (dftAngle n s) / Real.sin (dftAngle n s) ≤
        ((n : ℝ) / Real.pi) *
          (Real.log (Real.sin (((s + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) -
            Real.log (Real.sin ((s : ℝ) * Real.pi / (n : ℝ)))) := by
    rw [Finset.mem_Ico] at hs
    set a : ℝ := (s : ℝ) * Real.pi / (n : ℝ)
    set b : ℝ := ((s + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)
    have ha_pos : 0 < a := by
      have hs1 : (0 : ℝ) < s := Nat.cast_pos.mpr hs.1
      dsimp [a]; positivity
    have hab : a < b := by
      dsimp [a, b]
      have hlt : (s : ℝ) < ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self s
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt Real.pi_pos) hn_r
    have hb_hi : b ≤ Real.pi / 2 := by
      dsimp [b]
      have hle : ((s + 1 : ℕ) : ℝ) * 2 ≤ (n : ℝ) := by
        exact_mod_cast (by omega : (s + 1) * 2 ≤ n)
      rw [div_le_div_iff₀ hn_r zero_lt_two]
      nlinarith [Real.pi_pos]
    have hmid : (a + b) / 2 = dftAngle n s := by
      dsimp [a, b]; unfold dftAngle; push_cast; field_simp [hn_r.ne']; ring
    have hba : b - a = Real.pi / (n : ℝ) := by
      dsimp [a, b]; push_cast; field_simp [hn_r.ne']; ring
    have hconv := cot_convex_midpoint_le_integral ha_pos hab hb_hi
    rw [hmid, hba, integral_cot_eq ha_pos hab.le hb_hi] at hconv
    rw [← le_div_iff₀' (by positivity : (0 : ℝ) < Real.pi / (n : ℝ))] at hconv
    simpa [div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc] using hconv
  have hsum_tail :
      ∑ s ∈ Finset.Ico 1 m, (Real.cos (dftAngle n s) / Real.sin (dftAngle n s)) ≤
        ((n : ℝ) / Real.pi) * (-Real.log (Real.sin (Real.pi / (n : ℝ)))) := by
    have hm1 : 1 ≤ m := by omega
    rcases eq_or_lt_of_le hm1 with hm_eq | hm_gt
    · rw [← hm_eq]
      simp only [Finset.Ico_self, Finset.sum_empty]
      have hsin_gt : 0 < Real.sin (Real.pi / (n : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n)))
      have hsin_le : Real.sin (Real.pi / (n : ℝ)) ≤ 1 := Real.sin_le_one _
      have hlog : Real.log (Real.sin (Real.pi / (n : ℝ))) ≤ 0 := Real.log_nonpos hsin_gt.le hsin_le
      have hneg : 0 ≤ -Real.log (Real.sin (Real.pi / (n : ℝ))) := neg_nonneg.mpr hlog
      positivity
    · have h1 := Finset.sum_le_sum hterm_tail
      rw [← Finset.mul_sum] at h1
      have htele :
          ∑ s ∈ Finset.Ico 1 m,
              (Real.log (Real.sin (((s + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) -
                Real.log (Real.sin ((s : ℝ) * Real.pi / (n : ℝ)))) =
            Real.log (Real.sin ((m : ℝ) * Real.pi / (n : ℝ))) -
              Real.log (Real.sin (Real.pi / (n : ℝ))) := by
        simpa [one_mul, Nat.cast_add, Nat.cast_one] using
          Finset.sum_Ico_sub (fun s : ℕ ↦ Real.log (Real.sin ((s : ℝ) * Real.pi / (n : ℝ))))
            hm_gt.le
      have hm_pi_pos : 0 < Real.sin ((m : ℝ) * Real.pi / (n : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (by
            rw [div_lt_iff₀ hn_r]
            nlinarith [Real.pi_pos, show (m : ℝ) < n by exact_mod_cast (by omega : m < n)])
      have hm_log_le : Real.log (Real.sin ((m : ℝ) * Real.pi / (n : ℝ))) ≤ 0 :=
        Real.log_nonpos hm_pi_pos.le (Real.sin_le_one _)
      have hsub_le :
          Real.log (Real.sin ((m : ℝ) * Real.pi / (n : ℝ))) -
              Real.log (Real.sin (Real.pi / (n : ℝ))) ≤
            -Real.log (Real.sin (Real.pi / (n : ℝ))) := by linarith
      exact h1.trans (by rw [htele]; exact mul_le_mul_of_nonneg_left hsub_le (by positivity))
  have hcomb :
      (n : ℝ)⁻¹ * (2 * (Real.cos (dftAngle n 0) / Real.sin (dftAngle n 0) +
        ∑ s ∈ Finset.Ico 1 m, Real.cos (dftAngle n s) / Real.sin (dftAngle n s))) ≤
      (2 / Real.pi) * (2 - Real.log (Real.sin (Real.pi / (n : ℝ)))) := by
    have hsum_add := add_le_add hterm0 hsum_tail
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_add zero_le_two)
      (inv_nonneg.mpr hn_r.le)
    refine h1.trans_eq ?_
    field_simp [hn_r.ne', Real.pi_ne_zero]
    ring
  refine hcomb.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set x : ℝ := Real.pi / (n : ℝ)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_le : x ≤ Real.pi / 4 := by
    dsimp [x]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hn)
  have hpi_ub : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_lb : 3.14 < Real.pi := Real.pi_gt_d2
  have hexp_ub : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpoly_pos : 0 < 1 - x ^ 2 / 6 := by
    have hx2 : x ^ 2 ≤ (Real.pi / 4) ^ 2 := by nlinarith
    nlinarith [sq_nonneg x]
  have hsin_lb : x * (1 - x ^ 2 / 6) ≤ Real.sin x := by
    have hs := Real.sin_ge_sub_cube hx_pos.le
    linarith [show x - x ^ 3 / 6 = x * (1 - x ^ 2 / 6) by ring]
  have hprod_pos : 0 < x * (1 - x ^ 2 / 6) := mul_pos hx_pos hpoly_pos
  have hlog_mono := Real.log_le_log hprod_pos hsin_lb
  have hlog_prod : Real.log (x * (1 - x ^ 2 / 6)) =
      Real.log Real.pi - Real.log (n : ℝ) + Real.log (1 - x ^ 2 / 6) := by
    rw [Real.log_mul hx_pos.ne' hpoly_pos.ne', show x = Real.pi / (n : ℝ) from rfl,
      Real.log_div Real.pi_ne_zero hn_r.ne']
  have hcmp : Real.exp 1 ≤ Real.pi * (1 - x ^ 2 / 6) := by
    have hx2 : x ^ 2 ≤ (3.15 / 4 : ℝ) ^ 2 := by
      have h1 : x ≤ 3.15 / 4 := hx_le.trans (div_le_div_of_nonneg_right hpi_ub.le (by norm_num))
      nlinarith
    have hpoly_lb : (1 - (3.15 / 4 : ℝ) ^ 2 / 6) ≤ 1 - x ^ 2 / 6 := by linarith
    have hpi_prod : 3.14 * (1 - (3.15 / 4 : ℝ) ^ 2 / 6) ≤ Real.pi * (1 - x ^ 2 / 6) := by
      nlinarith
    linarith [show (2.72 : ℝ) ≤ 3.14 * (1 - (3.15 / 4 : ℝ) ^ 2 / 6) by norm_num]
  have h1_le_log : 1 ≤ Real.log (Real.pi * (1 - x ^ 2 / 6)) := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hcmp
    rwa [Real.log_exp] at h1
  rw [Real.log_mul Real.pi_ne_zero hpoly_pos.ne'] at h1_le_log
  linarith

private lemma schurMultiplierNorm_strictSignMatrix_complex_le (n : ℕ) (hn : 0 < n) :
    (strictSignMatrix ℂ n).schurMultiplierNorm ≤ (2 / Real.pi) * (1 + Real.log (n : ℝ)) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · have hzero : strictSignMatrix ℂ 1 = 0 := by
      ext j k
      fin_cases j; fin_cases k; simp
    rw [hzero, schurMultiplierNorm_zero]
    positivity
  rcases eq_or_ne n 2 with rfl | hn2
  · have hunit : (strictSignMatrix ℂ 2)ᴴ * strictSignMatrix ℂ 2 = 1 := by
      ext j k
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases j <;> fin_cases k <;> simp [conjTranspose_apply, strictSignMatrix_apply]
    have hnorm : ‖strictSignMatrix ℂ 2‖ ≤ 1 := by
      have hsq : ‖strictSignMatrix ℂ 2‖ * ‖strictSignMatrix ℂ 2‖ ≤ 1 := by
        rw [← l2_opNorm_conjTranspose_mul_self, hunit]
        exact l2_opNorm_one_le
      nlinarith [norm_nonneg (strictSignMatrix ℂ 2)]
    have hsm : (strictSignMatrix ℂ 2).schurMultiplierNorm ≤ 1 :=
      (schurMultiplierNorm_le_l2_opNorm _).trans hnorm
    refine hsm.trans ?_
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]
    have hlt : 1 < (2 / Real.pi) * (1 + Real.log 2) := by
      have h1 : Real.pi < 2 * (1 + Real.log 2) := by nlinarith
      have h2 := (one_lt_div Real.pi_pos).mpr h1
      linarith [show (2 * (1 + Real.log 2)) / Real.pi = (2 / Real.pi) * (1 + Real.log 2) by ring]
    exact hlt.le
  have hdft_sum_bound (k : ℕ) :
      (∑ s ∈ Finset.range k,
        (-Complex.I *
          (((Real.cos (dftAngle k s) : ℝ) : ℂ) / ((Real.sin (dftAngle k s) : ℝ) : ℂ))) •
          Matrix.vecMulVec (dftVec k s) (fun j : Fin k ↦ star (dftVec k s j))).schurMultiplierNorm ≤
        ∑ s ∈ Finset.range k, |Real.cos (dftAngle k s) / Real.sin (dftAngle k s)| := by
    have htri (m : ℕ) (f : ℕ → Matrix (Fin k) (Fin k) ℂ) :
        (∑ s ∈ Finset.range m, f s).schurMultiplierNorm ≤
          ∑ s ∈ Finset.range m, (f s).schurMultiplierNorm := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact (schurMultiplierNorm_add_le _ _).trans
          (add_le_add ih (le_refl ((f m).schurMultiplierNorm)))
    refine (htri k _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    rw [schurMultiplierNorm_smul]
    have hcoef :
        ‖-Complex.I *
          (((Real.cos (dftAngle k s) : ℝ) : ℂ) / ((Real.sin (dftAngle k s) : ℝ) : ℂ))‖ =
          |Real.cos (dftAngle k s) / Real.sin (dftAngle k s)| := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, ← Complex.ofReal_div, Complex.norm_real,
        Real.norm_eq_abs]
    have hvec :
        (Matrix.vecMulVec (dftVec k s)
          (fun j : Fin k ↦ star (dftVec k s j))).schurMultiplierNorm ≤ 1 := by
      refine (schurMultiplierNorm_vecMulVec_le _ _).trans ?_
      have hu1 : ‖dftVec k s‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
        rw [dftVec, show 2 * ((j : ℕ) : ℂ) * ((dftAngle k s : ℝ) : ℂ) * Complex.I =
          ((2 * (j : ℝ) * dftAngle k s : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hu2 : ‖fun j : Fin k ↦ star (dftVec k s j)‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
        rw [norm_star, dftVec, show 2 * ((j : ℕ) : ℂ) * ((dftAngle k s : ℝ) : ℂ) * Complex.I =
          ((2 * (j : ℝ) * dftAngle k s : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      nlinarith [norm_nonneg (dftVec k s), norm_nonneg (fun j : Fin k ↦ star (dftVec k s j))]
    rw [hcoef]
    exact (mul_le_mul_of_nonneg_left hvec (abs_nonneg _)).trans_eq (mul_one _)
  rcases eq_or_ne n 3 with rfl | hn3
  · rw [strictSignMatrix_eq_dft_sum_aux (n := 3) (by norm_num), schurMultiplierNorm_smul, norm_inv,
      Complex.norm_natCast]
    have hsum_le :
        (∑ s ∈ Finset.range 3,
          (-Complex.I *
            (((Real.cos (dftAngle 3 s) : ℝ) : ℂ) / ((Real.sin (dftAngle 3 s) : ℝ) : ℂ))) •
            Matrix.vecMulVec (dftVec 3 s)
              (fun j : Fin 3 ↦ star (dftVec 3 s j))).schurMultiplierNorm ≤
          ∑ s ∈ Finset.range 3, |Real.cos (dftAngle 3 s) / Real.sin (dftAngle 3 s)| :=
      hdft_sum_bound 3
    have hnorm_cot :
        ∑ s ∈ Finset.range 3, |Real.cos (dftAngle 3 s) / Real.sin (dftAngle 3 s)| =
          2 * Real.sqrt 3 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : dftAngle 3 0 = Real.pi / 6 := by unfold dftAngle; norm_num
      have h1 : dftAngle 3 1 = Real.pi / 2 := by unfold dftAngle; norm_num; ring
      have h2 : dftAngle 3 2 = Real.pi - Real.pi / 6 := by unfold dftAngle; norm_num; ring
      rw [h0, h1, h2, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six,
        Real.cos_pi_div_two, Real.sin_pi_div_two, zero_div, abs_zero, add_zero, neg_div, abs_neg]
      have hpos : 0 ≤ Real.sqrt 3 / 2 / (1 / 2) := by positivity
      rw [abs_of_nonneg hpos]
      ring
    have htot := (mul_le_mul_of_nonneg_left (hsum_le.trans_eq hnorm_cot)
      (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹))
    refine htot.trans ?_
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hlog3 : (1.09 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
    have hsqrt3 : Real.sqrt 3 < 1.74 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num]
    have hlhs : (3 : ℝ)⁻¹ * (2 * Real.sqrt 3) < 1.16 := by nlinarith
    have hdiv : (2 / 3.15 : ℝ) < 2 / Real.pi := div_lt_div_of_pos_left zero_lt_two Real.pi_pos hpi
    have hrhs : (1.16 : ℝ) < (2 / Real.pi) * (1 + Real.log 3) := by
      have h1 : (2 / 3.15 : ℝ) * (1 + 1.09) < (2 / Real.pi) * (1 + Real.log 3) := by nlinarith
      linarith
    exact le_of_lt (hlhs.trans hrhs)
  have hn4 : 4 ≤ n := by omega
  rw [strictSignMatrix_eq_dft_sum_aux hn, schurMultiplierNorm_smul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (hdft_sum_bound n) (by positivity)).trans
    (sum_abs_cot_dftAngle_le hn4)

private lemma schurMultiplierNorm_strictSignMatrix_real_le {n : ℕ} (hn : 0 < n) :
    (strictSignMatrix ℝ n).schurMultiplierNorm ≤ (2 / Real.pi) * (1 + Real.log (n : ℝ)) := by
  have hmap : (strictSignMatrix ℝ n).map Complex.ofReal = strictSignMatrix ℂ n := by
    ext j k
    simp only [map_apply, strictSignMatrix_apply]
    split_ifs <;> simp
  rw [← schurMultiplierNorm_map_ofReal, hmap]
  exact schurMultiplierNorm_strictSignMatrix_complex_le n hn

private lemma schurMultiplierNorm_map_ofReal_rclike {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    (A.map (RCLike.ofReal : ℝ → 𝕜)).schurMultiplierNorm ≤
      (A.map Complex.ofReal).schurMultiplierNorm := by
  classical
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI0 | hI1
  · let e : 𝕜 ≃+* ℝ := RCLike.realRingEquiv hI0
    have he_norm (z : 𝕜) : ‖e z‖ = ‖z‖ := (RCLike.realLinearIsometryEquiv hI0).norm_map z
    have he_ofReal (r : ℝ) : e (r : 𝕜) = r := by
      have h1 : e (r : 𝕜) = RCLike.re (r : 𝕜) := rfl
      rw [h1, RCLike.ofReal_re]
    have hnorm_eq (C : Matrix m n 𝕜) : ‖C.map e‖ = ‖C‖ := by
      refine le_antisymm ?_ ?_
      · refine l2_opNorm_def (C.map e) ▸
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C) fun y ↦ ?_
        let y' : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun j ↦ e.symm (y.ofLp j)
        have hy' : ‖y'‖ = ‖y‖ := by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [y']
          rw [← he_norm (e.symm (y.ofLp j)), e.apply_symm_apply]
        have hact : ‖(C.map e).toEuclideanLin y‖ = ‖C.toEuclideanLin y'‖ := by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hcoord : ((C.map e).toEuclideanLin y).ofLp i = e ((C.toEuclideanLin y').ofLp i) := by
            simp only [toLpLin_apply, mulVec, dotProduct, map_apply, y',
              map_sum, map_mul, e.apply_symm_apply]
          rw [hcoord, he_norm]
        calc ‖(C.map e).toEuclideanLin y‖ = ‖C.toEuclideanLin y'‖ := hact
          _ ≤ ‖C‖ * ‖y'‖ := C.l2_opNorm_mulVec y'
          _ = ‖C‖ * ‖y‖ := by rw [hy']
      · refine l2_opNorm_def C ▸
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (C.map e)) fun y' ↦ ?_
        let y : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ e (y'.ofLp j)
        have hy : ‖y‖ = ‖y'‖ := by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [y, he_norm]
        have hact : ‖C.toEuclideanLin y'‖ = ‖(C.map e).toEuclideanLin y‖ := by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hcoord : ((C.map e).toEuclideanLin y).ofLp i = e ((C.toEuclideanLin y').ofLp i) := by
            simp only [toLpLin_apply, mulVec, dotProduct, map_apply, y, map_sum, map_mul]
          rw [← he_norm ((C.toEuclideanLin y').ofLp i), ← hcoord]
        calc ‖C.toEuclideanLin y'‖ = ‖(C.map e).toEuclideanLin y‖ := hact
          _ ≤ ‖C.map e‖ * ‖y‖ := (C.map e).l2_opNorm_mulVec y
          _ = ‖C.map e‖ * ‖y'‖ := by rw [hy]
    rw [schurMultiplierNorm_map_ofReal]
    refine (schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
    have hBe : ‖B.map e‖ ≤ 1 := by rwa [hnorm_eq]
    have hmap : ((A.map (RCLike.ofReal : ℝ → 𝕜)) ⊙ B).map e = A ⊙ B.map e := by
      ext i j
      simp [he_ofReal]
    calc ‖A.map (RCLike.ofReal : ℝ → 𝕜) ⊙ B‖
        = ‖(A.map (RCLike.ofReal : ℝ → 𝕜) ⊙ B).map e‖ := (hnorm_eq _).symm
      _ = ‖A ⊙ B.map e‖ := by rw [hmap]
      _ ≤ A.schurMultiplierNorm := l2_opNorm_hadamard_le_schurMultiplierNorm hBe
  · have hI_ne : (RCLike.I : 𝕜) ≠ 0 := fun h ↦ by simp [h] at hI1
    have hII : (RCLike.I : 𝕜) * RCLike.I = -1 := RCLike.I_mul_I_of_ne_zero hI_ne
    let φ : 𝕜 →+* ℂ :=
      { toFun := fun z ↦ ⟨RCLike.re z, RCLike.im z⟩
        map_one' := by apply Complex.ext <;> simp
        map_mul' := fun z w ↦ by
          apply Complex.ext <;> simp [RCLike.mul_re, RCLike.mul_im]
        map_zero' := by apply Complex.ext <;> simp
        map_add' := fun z w ↦ by apply Complex.ext <;> simp }
    have hφ_norm (z : 𝕜) : ‖φ z‖ = ‖z‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← RCLike.normSq_eq_def',
        RCLike.normSq_apply]
      simp [φ]
    let ψ : ℂ →+* 𝕜 :=
      { toFun := fun z ↦ (z.re : 𝕜) + (z.im : 𝕜) * RCLike.I
        map_one' := by simp
        map_mul' := fun z w ↦ by
          simp only [Complex.mul_re, Complex.mul_im, RCLike.ofReal_sub, RCLike.ofReal_mul,
            RCLike.ofReal_add]
          calc ((z.re : 𝕜) * (w.re : 𝕜) - (z.im : 𝕜) * (w.im : 𝕜)) +
              ((z.re : 𝕜) * (w.im : 𝕜) + (z.im : 𝕜) * (w.re : 𝕜)) * RCLike.I
            = (z.re : 𝕜) * (w.re : 𝕜) + (z.re : 𝕜) * ((w.im : 𝕜) * RCLike.I) +
              (z.im : 𝕜) * RCLike.I * (w.re : 𝕜) +
              (z.im : 𝕜) * (w.im : 𝕜) * ((RCLike.I : 𝕜) * RCLike.I) := by rw [hII]; ring
            _ = ((z.re : 𝕜) + (z.im : 𝕜) * RCLike.I) * ((w.re : 𝕜) + (w.im : 𝕜) * RCLike.I) := by
                ring
        map_zero' := by simp
        map_add' := fun z w ↦ by
          simp only [Complex.add_re, Complex.add_im, RCLike.ofReal_add]; ring }
    have hφ_ofReal (r : ℝ) : φ (r : 𝕜) = (r : ℂ) := by
      apply Complex.ext <;> simp [φ]
    have hnorm_eq (C : Matrix m n 𝕜) : ‖C.map φ‖ = ‖C‖ := by
      refine le_antisymm ?_ ?_
      · refine l2_opNorm_def (C.map φ) ▸
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C) fun y ↦ ?_
        let y' : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun j ↦ ψ (y.ofLp j)
        have hφψ (z : ℂ) : φ (ψ z) = z := by
          apply Complex.ext <;> simp [φ, ψ, RCLike.mul_re, RCLike.mul_im, hI1]
        have hy' : ‖y'‖ = ‖y‖ := by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [y']
          rw [← hφ_norm (ψ (y.ofLp j)), hφψ]
        have hact : ‖(C.map φ).toEuclideanLin y‖ = ‖C.toEuclideanLin y'‖ := by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hcoord : ((C.map φ).toEuclideanLin y).ofLp i = φ ((C.toEuclideanLin y').ofLp i) := by
            simp only [toLpLin_apply, mulVec, dotProduct, map_apply, y', map_sum, map_mul, hφψ]
          rw [hcoord, hφ_norm]
        calc ‖(C.map φ).toEuclideanLin y‖ = ‖C.toEuclideanLin y'‖ := hact
          _ ≤ ‖C‖ * ‖y'‖ := C.l2_opNorm_mulVec y'
          _ = ‖C‖ * ‖y‖ := by rw [hy']
      · refine l2_opNorm_def C ▸
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (C.map φ)) fun y' ↦ ?_
        let y : EuclideanSpace ℂ n := WithLp.toLp 2 fun j ↦ φ (y'.ofLp j)
        have hy : ‖y‖ = ‖y'‖ := by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [y, hφ_norm]
        have hact : ‖C.toEuclideanLin y'‖ = ‖(C.map φ).toEuclideanLin y‖ := by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hcoord : ((C.map φ).toEuclideanLin y).ofLp i = φ ((C.toEuclideanLin y').ofLp i) := by
            simp only [toLpLin_apply, mulVec, dotProduct, map_apply, y, map_sum, map_mul]
          rw [← hφ_norm ((C.toEuclideanLin y').ofLp i), ← hcoord]
        calc ‖C.toEuclideanLin y'‖ = ‖(C.map φ).toEuclideanLin y‖ := hact
          _ ≤ ‖C.map φ‖ * ‖y‖ := (C.map φ).l2_opNorm_mulVec y
          _ = ‖C.map φ‖ * ‖y'‖ := by rw [hy]
    refine (schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
    have hBφ : ‖B.map φ‖ ≤ 1 := by rwa [hnorm_eq]
    have hmap : ((A.map (RCLike.ofReal : ℝ → 𝕜)) ⊙ B).map φ =
        A.map Complex.ofReal ⊙ B.map φ := by
      ext i j
      simp [hφ_ofReal]
    calc ‖A.map (RCLike.ofReal : ℝ → 𝕜) ⊙ B‖
        = ‖(A.map (RCLike.ofReal : ℝ → 𝕜) ⊙ B).map φ‖ := (hnorm_eq _).symm
      _ = ‖A.map Complex.ofReal ⊙ B.map φ‖ := by rw [hmap]
      _ ≤ (A.map Complex.ofReal).schurMultiplierNorm :=
          l2_opNorm_hadamard_le_schurMultiplierNorm hBφ

/-- Angelos–Cowen–Narayan (1992) logarithmic Schur multiplier norm bound for the strict sign matrix:
for `n ≥ 1` and `𝕜 ∈ {ℝ, ℂ}`, `(strictSignMatrix 𝕜 n).schurMultiplierNorm ≤ (2 / π) * (1 + log n)`.
-/
theorem schurMultiplierNorm_strictSignMatrix_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 0 < n) :
    (strictSignMatrix 𝕜 n).schurMultiplierNorm ≤ (2 / Real.pi) * (1 + Real.log (n : ℝ)) := by
  have hmap_k : (strictSignMatrix ℝ n).map (RCLike.ofReal : ℝ → 𝕜) = strictSignMatrix 𝕜 n := by
    ext j k
    simp only [map_apply, strictSignMatrix_apply]
    split_ifs <;> simp
  have hmap_c : (strictSignMatrix ℝ n).map Complex.ofReal = strictSignMatrix ℂ n := by
    ext j k
    simp only [map_apply, strictSignMatrix_apply]
    split_ifs <;> simp
  calc (strictSignMatrix 𝕜 n).schurMultiplierNorm
      = ((strictSignMatrix ℝ n).map (RCLike.ofReal : ℝ → 𝕜)).schurMultiplierNorm := by
          rw [hmap_k]
    _ ≤ ((strictSignMatrix ℝ n).map Complex.ofReal).schurMultiplierNorm :=
          schurMultiplierNorm_map_ofReal_rclike _
    _ = (strictSignMatrix ℂ n).schurMultiplierNorm := by rw [hmap_c]
    _ ≤ (2 / Real.pi) * (1 + Real.log (n : ℝ)) :=
          schurMultiplierNorm_strictSignMatrix_complex_le n hn

/-- Angelos–Cowen–Narayan (1992, Theorem 1) Schur multiplier norm bound for the `n × n`
lower-triangular all-ones matrix: for `n ≥ 1` and `𝕜 ∈ {ℝ, ℂ}`,
`(lowerTriangularOnes 𝕜 n).schurMultiplierNorm ≤ 1 + (1 / π) * (1 + log n)`. -/
theorem schurMultiplierNorm_lowerTriangularOnes_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 0 < n) :
    (lowerTriangularOnes 𝕜 n).schurMultiplierNorm ≤ 1 + (1 / Real.pi) * (1 + Real.log (n : ℝ)) := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [lowerTriangularOnes_eq_half_add]
  have h1 := schurMultiplierNorm_add_le
    (((2⁻¹ : ℝ) : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) +
      ((2⁻¹ : ℝ) : 𝕜) • (Matrix.of fun (_ _ : Fin n) ↦ (1 : 𝕜)))
    (((2⁻¹ : ℝ) : 𝕜) • strictSignMatrix 𝕜 n)
  have h2 := schurMultiplierNorm_add_le
    (((2⁻¹ : ℝ) : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜))
    (((2⁻¹ : ℝ) : 𝕜) • (Matrix.of fun (_ _ : Fin n) ↦ (1 : 𝕜)))
  have hI : (((2⁻¹ : ℝ) : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).schurMultiplierNorm = 1 / 2 := by
    rw [schurMultiplierNorm_smul, schurMultiplierNorm_one, RCLike.norm_ofReal,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    norm_num
  have hJ : (((2⁻¹ : ℝ) : 𝕜) • (Matrix.of fun (_ _ : Fin n) ↦ (1 : 𝕜))).schurMultiplierNorm =
      1 / 2 := by
    rw [schurMultiplierNorm_smul, schurMultiplierNorm_of_const_one, RCLike.norm_ofReal,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    norm_num
  have hS : (((2⁻¹ : ℝ) : 𝕜) • strictSignMatrix 𝕜 n).schurMultiplierNorm ≤
      (1 / Real.pi) * (1 + Real.log (n : ℝ)) := by
    rw [schurMultiplierNorm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    have hle := schurMultiplierNorm_strictSignMatrix_le (𝕜 := 𝕜) hn
    calc (2⁻¹ : ℝ) * (strictSignMatrix 𝕜 n).schurMultiplierNorm
        ≤ (2⁻¹ : ℝ) * ((2 / Real.pi) * (1 + Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = (1 / Real.pi) * (1 + Real.log (n : ℝ)) := by ring
  linarith

/-- For `n = 1`, the `1 × 1` lower-triangular matrix has Schur multiplier norm `1`. -/
@[simp] theorem schurMultiplierNorm_lowerTriangularOnes_one {𝕜 : Type*} [RCLike 𝕜] :
    (lowerTriangularOnes 𝕜 1).schurMultiplierNorm = 1 := by
  have h : lowerTriangularOnes 𝕜 1 = 1 := by
    ext j k; fin_cases j; fin_cases k; simp
  rw [h, schurMultiplierNorm_one]

/-- Exact value for `n = 2`: `strictSignMatrix 𝕜 2` has Schur multiplier norm `1`. -/
@[simp] theorem schurMultiplierNorm_strictSignMatrix_two_eq_one {𝕜 : Type*} [RCLike 𝕜] :
    (strictSignMatrix 𝕜 2).schurMultiplierNorm = 1 := by
  refine le_antisymm ?_ ?_
  · have hunit : (strictSignMatrix 𝕜 2)ᴴ * strictSignMatrix 𝕜 2 = 1 := by
      ext j k
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases j <;> fin_cases k <;> simp [conjTranspose_apply, strictSignMatrix_apply]
    have hnorm : ‖strictSignMatrix 𝕜 2‖ ≤ 1 := by
      have hsq : ‖strictSignMatrix 𝕜 2‖ * ‖strictSignMatrix 𝕜 2‖ ≤ 1 := by
        rw [← l2_opNorm_conjTranspose_mul_self, hunit]
        exact l2_opNorm_one_le
      nlinarith [norm_nonneg (strictSignMatrix 𝕜 2)]
    exact (schurMultiplierNorm_le_l2_opNorm _).trans hnorm
  · simpa [strictSignMatrix_apply] using
      norm_entry_le_schurMultiplierNorm (strictSignMatrix 𝕜 2) 1 0

/-- Strict separation witness: `lowerTriangularOnes ℝ 2` has `{0, 1}` entries yet Schur
multiplier norm strictly exceeding `1`. -/
theorem one_lt_schurMultiplierNorm_lowerTriangularOnes_two :
    1 < (lowerTriangularOnes ℝ 2).schurMultiplierNorm := by
  have h : lowerTriangularOnes ℝ 2 = Matrix.of ![![(1 : ℝ), 0], ![1, 1]] := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [lowerTriangularOnes_apply]
  rw [h]
  exact one_lt_schurMultiplierNorm_lowerTriangular_fin_two

end Bounds

end

end Matrix

