module

public import PaperLib.Analysis.Toeplitz.Tridiagonal
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Shift

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Bounded Tridiagonal Toeplitz Operators on $\ell^2(\mathbb{N})$

This module develops bounded symmetric tridiagonal Toeplitz operators on the Hilbert sequence space
$\ell^2(\mathbb{N}; \mathbb{K})$ (`lp (fun _ : ℕ ↦ 𝕜) 2` for `[RCLike 𝕜]`) from the unilateral
shift operators `lp.rightShift` and `lp.leftShift` (`TauCeti.Analysis.Normed.Lp.Shift`), computes
the exact spectrum of `tridiagToeplitzOp ℂ δ s`, and establishes density of the finite-truncation
matrix eigenvalues `Matrix.tridiagSymmEig` in the limiting spectral interval.

## Main declarations

- `lp.tridiagToeplitzOp`, `lp.tridiagToeplitzOp_def`, `lp.tridiagToeplitzOp_apply_coeff`,
  `lp.tridiagToeplitzOp_zero_offdiag`, `lp.tridiagToeplitzOp_single_zero_offdiag`,
  `lp.inner_single_tridiagToeplitzOp_single`, `lp.isSelfAdjoint_tridiagToeplitzOp`,
  `lp.norm_tridiagToeplitzOp_sub_smul_le`.
- `lp.spectrum_tridiagToeplitzOp`, `lp.dense_tridiagSymmEig_Icc`.

## References

* A. P. Sowa, J. Fransson, *Solving the Bose-Hubbard model in new ways*, arXiv:2106.09324 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal

namespace lp

/-! ### 1. Symmetric Tridiagonal Toeplitz Operator and Finite Truncations -/

section TridiagOperator

/-- The bounded symmetric tridiagonal Toeplitz operator `δ I + s (S + S^*)` on
`lp (fun _ : ℕ ↦ 𝕜) 2`. -/
def tridiagToeplitzOp (𝕜 : Type*) [RCLike 𝕜] (δ s : ℝ) :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  (δ : 𝕜) • 1 + (s : 𝕜) • (rightShift 𝕜 𝕜 2 + leftShift 𝕜 𝕜 2)

/-- Unapplied operator decomposition of `tridiagToeplitzOp 𝕜 δ s`. -/
theorem tridiagToeplitzOp_def (𝕜 : Type*) [RCLike 𝕜] (δ s : ℝ) :
    tridiagToeplitzOp 𝕜 δ s =
      (δ : 𝕜) • 1 + (s : 𝕜) • (rightShift 𝕜 𝕜 2 + leftShift 𝕜 𝕜 2) := by
  rfl

/-- Pointwise action of `tridiagToeplitzOp 𝕜 δ s` at index `n`. -/
@[simp, grind =] theorem tridiagToeplitzOp_apply_coeff {𝕜 : Type*} [RCLike 𝕜] (δ s : ℝ)
    (f : lp (fun _ : ℕ ↦ 𝕜) 2) (n : ℕ) :
    tridiagToeplitzOp 𝕜 δ s f n =
      (δ : 𝕜) * f n + (s : 𝕜) * ((if n = 0 then 0 else f (n - 1)) + f (n + 1)) := by
  rw [tridiagToeplitzOp_def]
  cases n with
  | zero =>
    simp only [add_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
      rightShift_apply_zero, leftShift_apply, ↓reduceIte]
  | succ n =>
    simp only [add_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
      rightShift_apply_succ, leftShift_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, add_tsub_cancel_right]

/-- Boundary coordinate formula `(tridiagToeplitzOp 𝕜 δ s f) 0 = δ f₀ + s f₁`. -/
theorem tridiagToeplitzOp_apply_zero {𝕜 : Type*} [RCLike 𝕜] (δ s : ℝ)
    (f : lp (fun _ : ℕ ↦ 𝕜) 2) :
    tridiagToeplitzOp 𝕜 δ s f 0 = (δ : 𝕜) * f 0 + (s : 𝕜) * f 1 := by
  simp

/-- Interior coordinate formula
`(tridiagToeplitzOp 𝕜 δ s f) (n + 1) = δ f_{n+1} + s (f_n + f_{n+2})`. -/
theorem tridiagToeplitzOp_apply_succ {𝕜 : Type*} [RCLike 𝕜] (δ s : ℝ)
    (f : lp (fun _ : ℕ ↦ 𝕜) 2) (n : ℕ) :
    tridiagToeplitzOp 𝕜 δ s f (n + 1) = (δ : 𝕜) * f (n + 1) + (s : 𝕜) * (f n + f (n + 2)) := by
  simp

/-- When `s = 0`, `tridiagToeplitzOp 𝕜 δ 0` reduces to scalar multiplication `(δ : 𝕜) • 1`. -/
@[simp] theorem tridiagToeplitzOp_zero_offdiag (𝕜 : Type*) [RCLike 𝕜] (δ : ℝ) :
    tridiagToeplitzOp 𝕜 δ 0 = (δ : 𝕜) • 1 := by
  rw [tridiagToeplitzOp_def]
  simp

/-- Every standard basis vector `lp.single 2 i 1` is an eigenvector of `tridiagToeplitzOp 𝕜 δ 0`
with eigenvalue `δ`. -/
theorem tridiagToeplitzOp_single_zero_offdiag (𝕜 : Type*) [RCLike 𝕜] (δ : ℝ) (i : ℕ) :
    tridiagToeplitzOp 𝕜 δ 0 (lp.single 2 i (1 : 𝕜)) = (δ : 𝕜) • lp.single 2 i (1 : 𝕜) := by
  rw [tridiagToeplitzOp_zero_offdiag]
  simp

/-- Matrix elements of `tridiagToeplitzOp 𝕜 δ s` in the standard orthonormal basis agree with
the finite `m × m` tridiagonal Toeplitz matrix `Matrix.tridiagToeplitz m s δ s`. -/
theorem inner_single_tridiagToeplitzOp_single {𝕜 : Type*} [RCLike 𝕜] (δ s : ℝ)
    (m : ℕ) (i j : Fin m) :
    inner 𝕜 (lp.single 2 i.val (1 : 𝕜)) (tridiagToeplitzOp 𝕜 δ s (lp.single 2 j.val (1 : 𝕜))) =
      ((Matrix.tridiagToeplitz m s δ s i j : ℝ) : 𝕜) := by
  rw [lp.inner_single_left, RCLike.inner_apply', map_one, one_mul, tridiagToeplitzOp_apply_coeff]
  simp only [lp.single_apply]
  by_cases h0 : i = j
  · subst h0
    rw [Matrix.tridiagToeplitz_apply_self, Pi.single_eq_same]
    by_cases hi0 : i.val = 0
    · simp [hi0]
    · have h1 : i.val - 1 ≠ i.val := by omega
      simp [hi0, Pi.single_eq_of_ne h1]
  · have hne : i.val ≠ j.val := Fin.val_ne_of_ne h0
    rw [Pi.single_eq_of_ne hne, mul_zero, zero_add]
    by_cases hup : i.val + 1 = j.val
    · rw [Matrix.tridiagToeplitz_apply_upper s δ s hup, hup, Pi.single_eq_same]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · have hlo : i.val - 1 ≠ j.val := by omega
        simp [hi0, Pi.single_eq_of_ne hlo]
    · by_cases hlo : j.val + 1 = i.val
      · rw [Matrix.tridiagToeplitz_apply_lower s δ s hlo]
        have hi0 : i.val ≠ 0 := by omega
        have hsub : i.val - 1 = j.val := by omega
        have hadd : i.val + 1 ≠ j.val := by omega
        simp [hi0, hsub, Pi.single_eq_same, Pi.single_eq_of_ne hadd]
      · have hgt : i.val + 1 < j.val ∨ j.val + 1 < i.val := by omega
        rw [Matrix.tridiagToeplitz_apply_of_dist_gt s δ s hgt]
        have h2 : i.val + 1 ≠ j.val := by omega
        rw [Pi.single_eq_of_ne h2]
        by_cases hi0 : i.val = 0
        · simp [hi0]
        · have h1 : i.val - 1 ≠ j.val := by omega
          simp [hi0, Pi.single_eq_of_ne h1]

/-- `tridiagToeplitzOp 𝕜 δ s` is self-adjoint for all real parameters `δ, s`. -/
theorem isSelfAdjoint_tridiagToeplitzOp {𝕜 : Type*} [RCLike 𝕜] (δ s : ℝ) :
    IsSelfAdjoint (tridiagToeplitzOp 𝕜 δ s) := by
  rw [tridiagToeplitzOp_def, ContinuousLinearMap.isSelfAdjoint_iff', map_add,
    ContinuousLinearMap.adjoint.map_smulₛₗ, ContinuousLinearMap.adjoint.map_smulₛₗ,
    RCLike.conj_ofReal, RCLike.conj_ofReal, ContinuousLinearMap.adjoint_one, map_add,
    adjoint_rightShift, adjoint_leftShift, add_comm (leftShift 𝕜 𝕜 2)]

/-- Off-diagonal operator norm bound `‖tridiagToeplitzOp 𝕜 δ s - (δ : 𝕜) • 1‖ ≤ 2 * |s|`. -/
theorem norm_tridiagToeplitzOp_sub_smul_le {𝕜 : Type*} [RCLike 𝕜] (δ s : ℝ) :
    ‖tridiagToeplitzOp 𝕜 δ s - (δ : 𝕜) • 1‖ ≤ 2 * |s| := by
  rw [tridiagToeplitzOp_def, add_sub_cancel_left, norm_smul, RCLike.norm_ofReal]
  calc
    |s| * ‖rightShift 𝕜 𝕜 2 + leftShift 𝕜 𝕜 2‖
        ≤ |s| * (‖rightShift 𝕜 𝕜 2‖ + ‖leftShift 𝕜 𝕜 2‖) := by
          gcongr; exact norm_add_le _ _
    _ ≤ |s| * (1 + 1) := by
          gcongr
          · exact (norm_rightShift 𝕜 𝕜 2).le
          · exact norm_leftShift_le 𝕜 𝕜 2
    _ = 2 * |s| := by ring

end TridiagOperator

/-! ### 2. Exact Complex Spectrum and Finite-Truncation Eigenvalue Density -/

section Spectrum

private abbrev ComplexL2Op : Type :=
  lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2

private def truncatedWave (θ : ℝ) (M : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ if n < M then Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) else 0, by
    refine (memℓp_zero ?_).of_exponent_ge zero_le
    refine (Finset.range M).finite_toSet.subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hn ⊢
    by_contra hge
    exact hn (ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hge)⟩

private lemma truncatedWave_apply (θ : ℝ) (M n : ℕ) :
    truncatedWave θ M n =
      if n < M then Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) else 0 := rfl

private lemma norm_truncatedWave_sq (θ : ℝ) (M : ℕ) :
    ‖truncatedWave θ M‖ ^ 2 = (M : ℝ) := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hnorm : ‖truncatedWave θ M‖ ^ (2 : ℝ≥0∞).toReal = (M : ℝ) := by
    rw [lp.norm_rpow_eq_tsum h2]
    have hterm : ∀ n : ℕ, ‖truncatedWave θ M n‖ ^ (2 : ℝ≥0∞).toReal =
        if n < M then (1 : ℝ) else 0 := by
      intro n
      rw [truncatedWave_apply]
      split_ifs with hn
      · have hre : (Complex.I * (n : ℂ) * (θ : ℂ)).re = 0 := by simp
        rw [Complex.norm_exp, hre, Real.exp_zero]
        norm_num
      · simp
    simp_rw [hterm]
    rw [tsum_eq_sum (s := Finset.range M)]
    · rw [Finset.sum_congr rfl fun n hn ↦
        ite_eq_left_iff.mpr fun hge ↦ absurd (Finset.mem_range.mp hn) hge]
      simp
    · intro n hn
      simp only [Finset.mem_range] at hn
      exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hn
  simpa using hnorm

private lemma sub_tridiagToeplitzOp_apply_coeff (z : ℂ) (δ s : ℝ)
    (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (z • (1 : ComplexL2Op) - tridiagToeplitzOp ℂ δ s) f n =
      z * f n - ((δ : ℂ) * f n + (s : ℂ) * ((if n = 0 then 0 else f (n - 1)) + f (n + 1))) := by
  change (z • f - tridiagToeplitzOp ℂ δ s f) n = _
  rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    tridiagToeplitzOp_apply_coeff]
  rfl

private lemma truncatedWave_res_apply_of_interior {δ s θ : ℝ} (M n : ℕ) (hn1 : 1 ≤ n)
    (hnM : n + 1 < M) :
    (((δ + 2 * s * Real.cos θ : ℝ) : ℂ) • (1 : ComplexL2Op) -
        tridiagToeplitzOp ℂ δ s) (truncatedWave θ M) n = 0 := by
  rw [sub_tridiagToeplitzOp_apply_coeff]
  simp only [truncatedWave_apply]
  have hn0 : n ≠ 0 := by omega
  have hn_lt : n < M := by omega
  have hnm1_lt : n - 1 < M := by omega
  simp only [hn0, ↓reduceIte, hn_lt, hnm1_lt, hnM]
  have htwo : 2 * (Real.cos θ : ℂ) =
      Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) := by
    rw [Complex.ofReal_cos, Complex.two_cos]
    congr 1 <;> congr 1 <;> ring
  have hcast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  have hadd : Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsub : Complex.exp (Complex.I * ((n - 1 : ℕ) : ℂ) * (θ : ℂ)) =
      Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_add, hcast]
    congr 1
    ring
  rw [hadd, hsub]
  have hpush : ((δ + 2 * s * Real.cos θ : ℝ) : ℂ) =
      (δ : ℂ) + 2 * (s : ℂ) * (Real.cos θ : ℂ) := by push_cast; ring
  rw [hpush]
  linear_combination (s : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * htwo

private lemma truncatedWave_res_apply_of_gt {δ s θ : ℝ} {M n : ℕ} (hnM : M < n) :
    (((δ + 2 * s * Real.cos θ : ℝ) : ℂ) • (1 : ComplexL2Op) -
        tridiagToeplitzOp ℂ δ s) (truncatedWave θ M) n = 0 := by
  rw [sub_tridiagToeplitzOp_apply_coeff]
  simp only [truncatedWave_apply]
  have hn0 : n ≠ 0 := by omega
  have h1 : ¬ n < M := by omega
  have h2 : ¬ n - 1 < M := by omega
  have h3 : ¬ n + 1 < M := by omega
  simp only [hn0, ↓reduceIte, h1, h2, h3]
  ring

private lemma norm_truncatedWave_res_apply_le (δ s θ : ℝ) (M n : ℕ) :
    ‖(((δ + 2 * s * Real.cos θ : ℝ) : ℂ) • (1 : ComplexL2Op) -
        tridiagToeplitzOp ℂ δ s) (truncatedWave θ M) n‖ ≤ 4 * |s| := by
  rw [sub_tridiagToeplitzOp_apply_coeff]
  set fn : ℂ := truncatedWave θ M n
  set fnm : ℂ := if n = 0 then 0 else truncatedWave θ M (n - 1)
  set fnp : ℂ := truncatedWave θ M (n + 1)
  have hfac :
      ((δ + 2 * s * Real.cos θ : ℝ) : ℂ) * fn - ((δ : ℂ) * fn + (s : ℂ) * (fnm + fnp)) =
        (s : ℂ) * (2 * (Real.cos θ : ℂ) * fn - fnm - fnp) := by
    push_cast; ring
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hw (k : ℕ) : ‖truncatedWave θ M k‖ ≤ 1 := by
    rw [truncatedWave_apply]
    split_ifs with hk
    · have hre : (Complex.I * (k : ℂ) * (θ : ℂ)).re = 0 := by simp
      rw [Complex.norm_exp, hre, Real.exp_zero]
    · simp
  have hfnm : ‖fnm‖ ≤ 1 := by
    dsimp [fnm]; split_ifs <;> [simp; exact hw _]
  have hfnp : ‖fnp‖ ≤ 1 := hw (n + 1)
  have hcos : ‖2 * (Real.cos θ : ℂ) * fn‖ ≤ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    calc
      2 * |Real.cos θ| * ‖fn‖ ≤ 2 * 1 * 1 := by
        gcongr
        · exact Real.abs_cos_le_one θ
        · exact hw n
      _ = 2 := by ring
  have hbd : ‖2 * (Real.cos θ : ℂ) * fn - fnm - fnp‖ ≤ 4 := by
    calc
      ‖2 * (Real.cos θ : ℂ) * fn - fnm - fnp‖
          ≤ ‖2 * (Real.cos θ : ℂ) * fn - fnm‖ + ‖fnp‖ := norm_sub_le _ _
      _ ≤ (‖2 * (Real.cos θ : ℂ) * fn‖ + ‖fnm‖) + ‖fnp‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (2 + 1) + 1 := by gcongr
      _ = 4 := by ring
  calc
    |s| * ‖2 * (Real.cos θ : ℂ) * fn - fnm - fnp‖ ≤ |s| * 4 := by gcongr
    _ = 4 * |s| := by ring

private lemma norm_truncatedWave_res_sq_le (δ s θ : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    ‖(((δ + 2 * s * Real.cos θ : ℝ) : ℂ) • (1 : ComplexL2Op) -
        tridiagToeplitzOp ℂ δ s) (truncatedWave θ M)‖ ^ 2 ≤ 48 * s ^ 2 := by
  let w := (((δ + 2 * s * Real.cos θ : ℝ) : ℂ) • (1 : ComplexL2Op) -
      tridiagToeplitzOp ℂ δ s) (truncatedWave θ M)
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hnorm : ‖w‖ ^ 2 = ∑' n : ℕ, ‖w n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum h2 w
    simpa using h
  rw [hnorm]
  let S : Finset ℕ := {0, M - 1, M}
  have hzero : ∀ n ∉ S, ‖w n‖ ^ 2 = 0 := by
    intro n hn
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hwn : w n = 0 := by
      rcases lt_trichotomy n M with hlt | heq | hgt
      · have hn1 : 1 ≤ n := by omega
        have hnM : n + 1 < M := by omega
        exact truncatedWave_res_apply_of_interior M n hn1 hnM
      · exact absurd heq hn.2.2
      · exact truncatedWave_res_apply_of_gt hgt
    simp [hwn]
  rw [tsum_eq_sum hzero]
  have hterm : ∀ n ∈ S, ‖w n‖ ^ 2 ≤ 16 * s ^ 2 := by
    intro n _
    have h1 : ‖w n‖ ≤ 4 * |s| := norm_truncatedWave_res_apply_le δ s θ M n
    have h2' : ‖w n‖ ^ 2 ≤ (4 * |s|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [sq_abs s]
  calc
    ∑ n ∈ S, ‖w n‖ ^ 2 ≤ ∑ _n ∈ S, (16 * s ^ 2) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (16 * s ^ 2) := by simp
    _ ≤ 3 * (16 * s ^ 2) := by
      have hcard : S.card ≤ 3 := by
        refine (Finset.card_insert_le _ _).trans ?_
        have h2c : ({M - 1, M} : Finset ℕ).card ≤ 2 := by
          refine (Finset.card_insert_le _ _).trans ?_
          simp
        omega
      have hc : (S.card : ℝ) ≤ 3 := by exact_mod_cast hcard
      have hsq : 0 ≤ 16 * s ^ 2 := by positivity
      gcongr
    _ = 48 * s ^ 2 := by ring

/-- Exact complex spectrum of the bounded symmetric tridiagonal Toeplitz operator on
`ℓ²(ℕ; ℂ)`: `spectrum ℂ (tridiagToeplitzOp ℂ δ s) = Complex.ofReal '' [δ - 2|s|, δ + 2|s|]`. -/
theorem spectrum_tridiagToeplitzOp (δ s : ℝ) :
    spectrum ℂ (tridiagToeplitzOp ℂ δ s) =
      Complex.ofReal '' Set.Icc (δ - 2 * |s|) (δ + 2 * |s|) := by
  ext z
  constructor
  · intro hz
    have hsa : IsSelfAdjoint (tridiagToeplitzOp ℂ δ s) := isSelfAdjoint_tridiagToeplitzOp δ s
    have hre : z = (z.re : ℂ) := hsa.mem_spectrum_eq_re hz
    refine ⟨z.re, ?_, hre.symm⟩
    have hz_sub : z - (δ : ℂ) ∈ spectrum ℂ (tridiagToeplitzOp ℂ δ s - (δ : ℂ) • 1) := by
      rw [spectrum.mem_iff] at hz ⊢
      have heq : algebraMap ℂ _ (z - (δ : ℂ)) - (tridiagToeplitzOp ℂ δ s - (δ : ℂ) • 1) =
          algebraMap ℂ _ z - tridiagToeplitzOp ℂ δ s := by
        simp only [Algebra.algebraMap_eq_smul_one, sub_smul]
        abel
      rwa [heq]
    have hbound : ‖z - (δ : ℂ)‖ ≤ 2 * |s| :=
      (spectrum.norm_le_norm_of_mem hz_sub).trans (norm_tridiagToeplitzOp_sub_smul_le δ s)
    have hre_norm : ‖z - (δ : ℂ)‖ = |z.re - δ| := by
      nth_rw 1 [hre]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hre_norm] at hbound
    exact ⟨by linarith [abs_sub_le_iff.mp hbound |>.2],
      by linarith [abs_sub_le_iff.mp hbound |>.1]⟩
  · rintro ⟨lam, hlam, rfl⟩
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    by_cases hs : s = 0
    · subst hs
      have hlam_eq : lam = δ := by
        rcases hlam with ⟨h1, h2⟩
        simp only [abs_zero, mul_zero, sub_zero, add_zero] at h1 h2
        linarith
      subst hlam_eq
      rw [tridiagToeplitzOp_zero_offdiag]
      have hzero : ((lam : ℂ) • (1 : ComplexL2Op) - (lam : ℂ) • (1 : ComplexL2Op)) = 0 :=
        sub_self _
      intro hunit
      obtain ⟨u, hu⟩ := hunit
      have hu0 : (u : ComplexL2Op) = 0 := hu.trans hzero
      have h10 : (1 : ComplexL2Op) = 0 := by
        calc
          (1 : ComplexL2Op) = (↑u⁻¹ : ComplexL2Op) * (u : ComplexL2Op) := u.inv_mul.symm
          _ = (↑u⁻¹ : ComplexL2Op) * 0 := by rw [hu0]
          _ = 0 := mul_zero _
      have he := DFunLike.congr_fun h10 (lp.single 2 (0 : ℕ) (1 : ℂ))
      have hcoeff := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) he
      simp at hcoeff
    · have ht_mem : (lam - δ) / (2 * s) ∈ Set.Icc (-1 : ℝ) 1 := by
        have h2s : 2 * |s| > 0 := by positivity
        have habs : |(lam - δ) / (2 * s)| ≤ 1 := by
          rw [abs_div, abs_mul, abs_two, div_le_one h2s]
          exact abs_le.mpr ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
        exact abs_le.mp habs
      let θ : ℝ := Real.arccos ((lam - δ) / (2 * s))
      have hcos : Real.cos θ = (lam - δ) / (2 * s) := Real.cos_arccos ht_mem.1 ht_mem.2
      have hlam_eq : lam = δ + 2 * s * Real.cos θ := by
        have hs2 : 2 * s ≠ 0 := by positivity
        rw [hcos]
        field_simp
        ring
      rw [hlam_eq]
      intro hunit
      obtain ⟨u, hu⟩ := hunit
      let B : ComplexL2Op := (↑u⁻¹ : ComplexL2Op)
      have hB : B * (((δ + 2 * s * Real.cos θ : ℝ) : ℂ) • (1 : ComplexL2Op) -
          tridiagToeplitzOp ℂ δ s) = 1 := by
        rw [← hu]
        exact u.inv_mul
      obtain ⟨M, hM_gt⟩ := exists_nat_gt (‖B‖ ^ 2 * (48 * s ^ 2))
      let M' := max M 2
      have hM'2 : 2 ≤ M' := le_max_right M 2
      have hM'_gt : ‖B‖ ^ 2 * (48 * s ^ 2) < (M' : ℝ) :=
        lt_of_lt_of_le hM_gt (by exact_mod_cast le_max_left M 2)
      let ψ := truncatedWave θ M'
      have hψ_eq : ψ = B ((((δ + 2 * s * Real.cos θ : ℝ) : ℂ) • (1 : ComplexL2Op) -
          tridiagToeplitzOp ℂ δ s) ψ) := by
        have h1 := DFunLike.congr_fun hB ψ
        simpa [mul_apply_eq_comp] using h1.symm
      have hψ_norm : ‖ψ‖ ≤ ‖B‖ * ‖(((δ + 2 * s * Real.cos θ : ℝ) : ℂ) • (1 : ComplexL2Op) -
          tridiagToeplitzOp ℂ δ s) ψ‖ := by
        calc
          ‖ψ‖ = ‖B ((((δ + 2 * s * Real.cos θ : ℝ) : ℂ) • (1 : ComplexL2Op) -
              tridiagToeplitzOp ℂ δ s) ψ)‖ := by rw [← hψ_eq]
          _ ≤ ‖B‖ * ‖(((δ + 2 * s * Real.cos θ : ℝ) : ℂ) • (1 : ComplexL2Op) -
              tridiagToeplitzOp ℂ δ s) ψ‖ := B.le_opNorm _
      have hψ_sq : (M' : ℝ) ≤ ‖B‖ ^ 2 * (48 * s ^ 2) := by
        calc
          (M' : ℝ) = ‖ψ‖ ^ 2 := (norm_truncatedWave_sq θ M').symm
          _ ≤ (‖B‖ * ‖(((δ + 2 * s * Real.cos θ : ℝ) : ℂ) • (1 : ComplexL2Op) -
              tridiagToeplitzOp ℂ δ s) ψ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hψ_norm 2
          _ = ‖B‖ ^ 2 * ‖(((δ + 2 * s * Real.cos θ : ℝ) : ℂ) • (1 : ComplexL2Op) -
              tridiagToeplitzOp ℂ δ s) ψ‖ ^ 2 := by ring
          _ ≤ ‖B‖ ^ 2 * (48 * s ^ 2) := by
            gcongr
            exact norm_truncatedWave_res_sq_le δ s θ hM'2
      linarith

/-- **Finite-truncation eigenvalue density**: every point `x ∈ [δ - 2|s|, δ + 2|s|]` in the
spectrum of `tridiagToeplitzOp ℂ δ s` is approximated arbitrarily closely by eigenvalues
`Matrix.tridiagSymmEig m s δ j` of `m × m` tridiagonal Toeplitz truncations as `m → ∞`. -/
theorem dense_tridiagSymmEig_Icc (δ s : ℝ) :
    ∀ x ∈ Set.Icc (δ - 2 * |s|) (δ + 2 * |s|), ∀ ε > 0,
      ∃ N₀ : ℕ, ∀ m ≥ N₀, ∃ j : Fin m, |Matrix.tridiagSymmEig m s δ j - x| < ε := by
  intro x hx ε hε
  by_cases hs : s = 0
  · subst hs
    have hx_eq : x = δ := by
      rcases hx with ⟨h1, h2⟩
      simp only [abs_zero, mul_zero, sub_zero, add_zero] at h1 h2
      linarith
    subst hx_eq
    refine ⟨1, fun m hm ↦ ⟨⟨0, hm⟩, ?_⟩⟩
    simpa [Matrix.tridiagSymmEig_zero_offdiag] using hε
  · have ht_mem : (x - δ) / (2 * |s|) ∈ Set.Icc (-1 : ℝ) 1 := by
      have h2s : 2 * |s| > 0 := by positivity
      have habs : |(x - δ) / (2 * |s|)| ≤ 1 := by
        rw [abs_div, abs_of_pos h2s, div_le_one h2s]
        exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact abs_le.mp habs
    let θ : ℝ := Real.arccos ((x - δ) / (2 * |s|))
    have hθ_nonneg : 0 ≤ θ := Real.arccos_nonneg _
    have hθ_le_pi : θ ≤ Real.pi := Real.arccos_le_pi _
    have hcos : Real.cos θ = (x - δ) / (2 * |s|) := Real.cos_arccos ht_mem.1 ht_mem.2
    have hx_eq : x = δ + 2 * |s| * Real.cos θ := by
      have hs2 : 2 * |s| ≠ 0 := by positivity
      rw [hcos]
      field_simp
      ring
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * |s| * Real.pi / ε)
    refine ⟨max K 1, fun m hm ↦ ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_right K 1) hm
    have hmK : K ≤ m := le_trans (le_max_left K 1) hm
    let t : ℝ := θ * ((m : ℝ) + 1) / Real.pi
    have ht_nonneg : 0 ≤ t := by dsimp [t]; positivity
    have ht_le : t ≤ (m : ℝ) + 1 := by
      dsimp [t]
      rw [div_le_iff₀ Real.pi_pos]
      nlinarith
    have hex : ∃ j : Fin m, |((j.val + 1 : ℕ) : ℝ) - t| ≤ 1 := by
      by_cases htm : t < (m : ℝ)
      · refine ⟨⟨Nat.floor t, Nat.floor_lt ht_nonneg |>.mpr htm⟩, ?_⟩
        have hfl₁ : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht_nonneg
        have hfl₂ : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
        rw [Nat.cast_add, Nat.cast_one, abs_le]
        exact ⟨by linarith, by linarith⟩
      · have hmt : (m : ℝ) ≤ t := not_lt.mp htm
        refine ⟨⟨m - 1, by omega⟩, ?_⟩
        have hm_sub : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast (by omega : m - 1 + 1 = m)
        rw [hm_sub, abs_le]
        exact ⟨by linarith, by linarith⟩
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, ?_⟩
    rw [Matrix.tridiagSymmEig_def, hx_eq]
    have hdiff_eq :
        (δ + 2 * |s| * Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1))) -
          (δ + 2 * |s| * Real.cos θ) =
        2 * |s| * (Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1)) - Real.cos θ) := by
      ring
    rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * |s|)]
    have hcos_le := Real.abs_cos_sub_cos_le
      (((j.val + 1 : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1)) θ
    have harg_eq :
        (((j.val + 1 : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1) - θ) =
        (((j.val + 1 : ℕ) : ℝ) - t) * (Real.pi / ((m : ℝ) + 1)) := by
      dsimp [t]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have harg_le : |((j.val + 1 : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1) - θ| ≤
        Real.pi / ((m : ℝ) + 1) := by
      rw [harg_eq, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / ((m : ℝ) + 1))]
      simpa using mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ Real.pi / ((m : ℝ) + 1))
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hK_lt : 2 * |s| * Real.pi / ε < (m : ℝ) + 1 := by
      have hmK' : (K : ℝ) ≤ m := by exact_mod_cast hmK
      linarith
    have hfinal : 2 * |s| * (Real.pi / ((m : ℝ) + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hm_pos]
      have h2 := (div_lt_iff₀ hε).mp hK_lt
      linarith
    calc
      2 * |s| * |Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1)) - Real.cos θ|
          ≤ 2 * |s| * |((j.val + 1 : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1) - θ| := by gcongr
      _ ≤ 2 * |s| * (Real.pi / ((m : ℝ) + 1)) := by gcongr
      _ < ε := hfinal

end Spectrum

end lp
