module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# Delsarte's Linear Programming Bound and Kabatyanskii–Levenshtein Spherical Code Bounds

Orthonormal spherical Gegenbauer polynomials, symmetric three-term recurrences, the
Christoffel–Darboux kernel identity, Sturm root-interlacing and Jacobi tridiagonal Rayleigh bounds
for the largest Gegenbauer root, Delsarte's general linear programming upper bound for spherical
codes (with Rankin's sharp orthoplex specialization), and the Kabatyanskii–Levenshtein asymptotic
exponential upper bound on spherical codes with maximum inner product `c₀ = 5 / 11`.

## Main declarations

* `Polynomial.orthonormalSphericalGegenbauer` (`_def`, `_zero`, `_one`,
  `eval_orthonormalSphericalGegenbauer`, `eval_one_orthonormalSphericalGegenbauer`,
  `eval_one_orthonormalSphericalGegenbauer_pos`, `natDegree_orthonormalSphericalGegenbauer`),
  `Polynomial.sphericalGegenbauerRecB` (`_def`, `_zero`, `_of_pos`, `_pos`, `_le_half`,
  `_le_one_third`), `Polynomial.X_mul_orthonormalSphericalGegenbauer_zero`,
  `Polynomial.X_mul_orthonormalSphericalGegenbauer_succ`,
  `Polynomial.christoffelDarboux_orthonormalSphericalGegenbauer`.
* `Polynomial.sphericalGegenbauerLargestRoot` (`_def`, `_zero`, `_one`, `_mem_Ioo`,
  `eval_sphericalGegenbauerLargestRoot`, `strictMono_sphericalGegenbauerLargestRoot`,
  `eval_sphericalGegenbauerPoly_pos_of_gt_largestRoot`,
  `rayleigh_le_sphericalGegenbauerLargestRoot`,
  `sphericalGegenbauerLargestRoot_le_two_mul_max`).
* `EuclideanGeometry.sum_orthonormalSphericalGegenbauer_mul_nonneg`,
  `EuclideanGeometry.card_sq_le_sum_orthonormalSphericalGegenbauer_sq`,
  `EuclideanGeometry.delsarte_spherical_code_ncard_le`,
  `EuclideanGeometry.spherical_code_ncard_le_two_mul_of_inner_nonpos`,
  `EuclideanGeometry.exists_spherical_code_ncard_eq_two_mul`,
  `EuclideanGeometry.kabatyanskii_levenshtein_ncard_le_of_root_bounds`,
  `EuclideanGeometry.exists_spherical_code_ncard_le_five_elevenths`,
  `EuclideanGeometry.eventually_spherical_code_ncard_le_five_elevenths`.

## References

* Nikolay Dolbilin, Alexey Garber, Egon Schulte, Marjorie Senechal, *Bounds for the Regularity
  Radius of Delone Sets*, arXiv:2306.11127 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset Filter Metric
open scoped RealInnerProductSpace Topology

namespace Polynomial

section HarmonicDimensionHelpers

private lemma harmonicDim_zero (n : ℕ) :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ 0) = 1 := by
  rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (Nat.zero_le 1), Fintype.card_fin,
    Nat.multichoose_zero_right]

private lemma harmonicDim_one (n : ℕ) :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ 1) = n := by
  rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one le_rfl, Fintype.card_fin,
    Nat.multichoose_one_right]

private lemma mul_harmonicDim_succ {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (m + 1) * Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ (m + 1)) =
      (2 * m + n) * (n + m - 2).choose m := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rcases m with _ | k
  · simp [harmonicDim_one]
  · have hsum := MvPolynomial.finrank_harmonicSubmodule_add_finrank (σ := Fin n) (K := ℝ) k
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
      TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
      Nat.multichoose_eq, Nat.multichoose_eq, show n + (k + 2) - 1 = n + k + 1 by omega] at hsum
    set d := Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ (k + 2))
    set D := (n + k - 1).choose k; set C_val := (n + k - 1).choose (k + 1)
    have hCD : C_val * (k + 1) = D * (n - 1) := by
      have h := Nat.choose_succ_right_eq (n + k - 1) k
      rwa [show n + k - 1 - k = n - 1 by omega] at h
    have hPasc : (n + k).choose (k + 1) = D + C_val := by
      rw [show n + k = (n + k - 1) + 1 by omega, Nat.choose_succ_succ]
    have hTop : (k + 2) * (n + k + 1).choose (k + 2) = (n + k + 1) * (D + C_val) := by
      have h := Nat.add_one_mul_choose_eq (n + k) (k + 1); rw [hPasc] at h; linarith
    have h1 : (n - 1) * ((k + 2) * d) + (n - 1) * ((k + 2) * D) =
        (n - 1) * ((n + k + 1) * (D + C_val)) := by rw [← Nat.mul_add, ← Nat.mul_add, hsum, hTop]
    have h2 : (n - 1) * ((k + 2) * D) = (k + 2) * (C_val * (k + 1)) := by
      rw [show (n - 1) * ((k + 2) * D) = (k + 2) * (D * (n - 1)) by ring, hCD]
    have h3 : (n - 1) * ((n + k + 1) * (D + C_val)) =
        (n + k + 1) * (C_val * (k + 1)) + (n - 1) * (n + k + 1) * C_val := by
      rw [show (n - 1) * ((n + k + 1) * (D + C_val)) =
        (n + k + 1) * (D * (n - 1)) + (n - 1) * (n + k + 1) * C_val by ring, hCD]
    have h4 : (k + 2) * (C_val * (k + 1)) + (n - 1) * ((2 * (k + 1) + n) * C_val) =
        (n + k + 1) * (C_val * (k + 1)) + (n - 1) * (n + k + 1) * C_val := by
      zify [show 1 ≤ n by omega]; ring
    rw [show n + (k + 1) - 2 = n + k - 1 by omega]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n - 1) (by linarith)

private lemma harmonicDim_pos {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    0 < Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ j) := by
  rcases j with _ | m
  · simp [harmonicDim_zero]
  · exact Nat.pos_of_mul_pos_left ((mul_harmonicDim_succ hn m).symm ▸
      Nat.mul_pos (by omega) (Nat.choose_pos (by omega)))

private lemma harmonicDim_step {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    (j + 1) * (2 * j + n - 2) *
        Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ (j + 1)) =
      (j + n - 2) * (2 * j + n) *
        Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ j) := by
  rcases j with _ | m
  · simp [harmonicDim_zero, harmonicDim_one]
  · have h1 := mul_harmonicDim_succ (by omega : 2 ≤ n) m
    have h2 := mul_harmonicDim_succ (by omega : 2 ≤ n) (m + 1)
    have hch : (m + 1) * (n + (m + 1) - 2).choose (m + 1) =
        (n + m - 1) * (n + m - 2).choose m := by
      have h := Nat.add_one_mul_choose_eq (n + m - 2) m
      rw [show n + (m + 1) - 2 = n + m - 2 + 1 by omega, show n + m - 1 = n + m - 2 + 1 by omega]
      linarith
    refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) ?_
    rw [show 2 * (m + 1) + n - 2 = 2 * m + n by omega, show m + 1 + n - 2 = n + m - 1 by omega]
    zify [show 1 ≤ n + m by omega] at h1 h2 hch ⊢
    linear_combination (2 * (m : ℤ) + n) * (m + 1) * h2 +
      (2 * (m : ℤ) + n) * (2 * (m + 1) + n) * hch - ((n : ℤ) + m - 1) * (2 * (m + 1) + n) * h1

private lemma harmonicDim_le_choose {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ k) ≤ (n + k).choose (k + 1) ∧
      Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ (k + 1)) ≤
        (n + k).choose (k + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hbound : ∀ j : ℕ,
      Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ j) ≤ (n + j - 1).choose j :=
    fun j ↦ by
      rcases j with _ | _ | e
      · simp [harmonicDim_zero]
      · rw [harmonicDim_one, show n + 1 - 1 = n by omega, Nat.choose_one_right]
      · rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin, Nat.multichoose_eq]
        exact Nat.sub_le _ _
  refine ⟨(hbound k).trans ?_,
    (hbound (k + 1)).trans (by rw [show n + (k + 1) - 1 = n + k by omega])⟩
  have hP := Nat.choose_succ_succ (n + k - 1) k
  rw [show (n + k - 1).succ = n + k by omega, show k.succ = k + 1 from rfl] at hP; omega

end HarmonicDimensionHelpers

section OrthonormalAndRecurrence

/-- The orthonormal spherical Gegenbauer polynomial `q_j^{(n)}(X) ∈ ℝ[X]` in ambient dimension `n`
and degree `j`, normalized so that `q_j^{(n)}(1) = √(dim H_j(ℝ^n))`. -/
def orthonormalSphericalGegenbauer (n j : ℕ) : ℝ[X] :=
  C (Real.sqrt (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ j) : ℝ)) *
    sphericalGegenbauerPoly ℝ n j

/-- Definitional expansion of `Polynomial.orthonormalSphericalGegenbauer`. -/
theorem orthonormalSphericalGegenbauer_def (n j : ℕ) :
    orthonormalSphericalGegenbauer n j =
      C (Real.sqrt (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ j) : ℝ)) *
        sphericalGegenbauerPoly ℝ n j := rfl

@[simp, grind =]
theorem orthonormalSphericalGegenbauer_zero (n : ℕ) :
    orthonormalSphericalGegenbauer n 0 = 1 := by
  rw [orthonormalSphericalGegenbauer_def, harmonicDim_zero, sphericalGegenbauerPoly_zero]; simp

/-- Degree-one orthonormal spherical Gegenbauer polynomial `q_1^{(n)}(X) = √n * X`. -/
theorem orthonormalSphericalGegenbauer_one (n : ℕ) :
    orthonormalSphericalGegenbauer n 1 = C (Real.sqrt (n : ℝ)) * X := by
  rw [orthonormalSphericalGegenbauer_def, harmonicDim_one, sphericalGegenbauerPoly_one]

/-- Pointwise evaluation of `Polynomial.orthonormalSphericalGegenbauer`. -/
theorem eval_orthonormalSphericalGegenbauer (n j : ℕ) (t : ℝ) :
    (orthonormalSphericalGegenbauer n j).eval t =
      Real.sqrt (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ j) : ℝ) *
        (sphericalGegenbauerPoly ℝ n j).eval t := by
  rw [orthonormalSphericalGegenbauer_def, eval_mul, eval_C]

/-- Evaluation at `1`: `(orthonormalSphericalGegenbauer n j).eval 1 = √(dim H_j(ℝ^n))` for
`2 ≤ n`. -/
@[simp, grind =]
theorem eval_one_orthonormalSphericalGegenbauer {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    (orthonormalSphericalGegenbauer n j).eval 1 =
      Real.sqrt (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ j) : ℝ) := by
  rw [eval_orthonormalSphericalGegenbauer, eval_one_sphericalGegenbauerPoly ℝ hn, mul_one]

/-- Strict positivity `0 < (orthonormalSphericalGegenbauer n j).eval 1` for `2 ≤ n`. -/
theorem eval_one_orthonormalSphericalGegenbauer_pos {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    0 < (orthonormalSphericalGegenbauer n j).eval 1 := by
  rw [eval_one_orthonormalSphericalGegenbauer hn]
  exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (harmonicDim_pos hn j))

/-- Exact degree `(orthonormalSphericalGegenbauer n j).natDegree = j` for `2 ≤ n`. -/
theorem natDegree_orthonormalSphericalGegenbauer {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    (orthonormalSphericalGegenbauer n j).natDegree = j := by
  rw [orthonormalSphericalGegenbauer_def,
    natDegree_C_mul (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (harmonicDim_pos hn j))).ne',
    natDegree_sphericalGegenbauerPoly ℝ hn]

/-- Symmetric three-term recurrence coefficient
`b_{n, j} = √(j * (j + n - 3) / ((2j + n - 4) * (2j + n - 2)))` for `j ≥ 1`, and `0` at `j = 0`. -/
def sphericalGegenbauerRecB (n j : ℕ) : ℝ :=
  if j = 0 then 0
  else Real.sqrt ((j : ℝ) * ((j : ℝ) + (n : ℝ) - 3) /
    ((2 * (j : ℝ) + (n : ℝ) - 4) * (2 * (j : ℝ) + (n : ℝ) - 2)))

/-- Definitional expansion of `Polynomial.sphericalGegenbauerRecB`. -/
theorem sphericalGegenbauerRecB_def (n j : ℕ) :
    sphericalGegenbauerRecB n j =
      if j = 0 then 0
      else Real.sqrt ((j : ℝ) * ((j : ℝ) + (n : ℝ) - 3) /
        ((2 * (j : ℝ) + (n : ℝ) - 4) * (2 * (j : ℝ) + (n : ℝ) - 2))) := rfl

@[simp, grind =]
theorem sphericalGegenbauerRecB_zero (n : ℕ) : sphericalGegenbauerRecB n 0 = 0 := rfl

/-- Formula for `sphericalGegenbauerRecB n j` when `1 ≤ j`. -/
theorem sphericalGegenbauerRecB_of_pos (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    sphericalGegenbauerRecB n j = Real.sqrt ((j : ℝ) * ((j : ℝ) + (n : ℝ) - 3) /
      ((2 * (j : ℝ) + (n : ℝ) - 4) * (2 * (j : ℝ) + (n : ℝ) - 2))) := by
  have hj0 : j ≠ 0 := by omega
  simp [sphericalGegenbauerRecB_def, hj0]

/-- Strict positivity `0 < sphericalGegenbauerRecB n j` for `3 ≤ n` and `1 ≤ j`. -/
theorem sphericalGegenbauerRecB_pos {n : ℕ} (hn : 3 ≤ n) {j : ℕ} (hj : 1 ≤ j) :
    0 < sphericalGegenbauerRecB n j := by
  rw [sphericalGegenbauerRecB_of_pos n hj]
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  exact Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) (by linarith))
    (mul_pos (by linarith) (by linarith)))

/-- Uniform upper bound `sphericalGegenbauerRecB n j ≤ 1 / 2` for all `4 ≤ n` and `j : ℕ`. -/
theorem sphericalGegenbauerRecB_le_half {n : ℕ} (hn : 4 ≤ n) (j : ℕ) :
    sphericalGegenbauerRecB n j ≤ 1 / 2 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · have hj : 1 ≤ j := Nat.pos_of_ne_zero hj0
    rw [sphericalGegenbauerRecB_of_pos n hj, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact Real.sqrt_le_sqrt ((div_le_iff₀ (mul_pos (by linarith) (by linarith))).mpr (by nlinarith))

/-- Sharper upper bound `sphericalGegenbauerRecB n j ≤ 1 / 3` whenever `16 ≤ n` and `16 * j ≤ n`. -/
theorem sphericalGegenbauerRecB_le_one_third {n j : ℕ} (hn : 16 ≤ n) (hj : 16 * j ≤ n) :
    sphericalGegenbauerRecB n j ≤ 1 / 3 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    rw [sphericalGegenbauerRecB_of_pos n hj1, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hj_le : 16 * (j : ℝ) ≤ n := by exact_mod_cast hj
    exact Real.sqrt_le_sqrt ((div_le_iff₀ (mul_pos (by linarith) (by linarith))).mpr (by nlinarith))

/-- Degree-zero symmetric recurrence `X * q_0^{(n)} = b_{n, 1} * q_1^{(n)}` for `3 ≤ n`. -/
theorem X_mul_orthonormalSphericalGegenbauer_zero {n : ℕ} (hn : 3 ≤ n) :
    X * orthonormalSphericalGegenbauer n 0 =
      C (sphericalGegenbauerRecB n 1) * orthonormalSphericalGegenbauer n 1 := by
  rw [orthonormalSphericalGegenbauer_zero, mul_one, orthonormalSphericalGegenbauer_one,
    sphericalGegenbauerRecB_of_pos n le_rfl, ← mul_assoc, ← map_mul]
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + (n : ℝ) - 3) /
      ((2 * ((1 : ℕ) : ℝ) + (n : ℝ) - 4) * (2 * ((1 : ℕ) : ℝ) + (n : ℝ) - 2)) = (n : ℝ)⁻¹ := by
    push_cast; rw [div_eq_iff (mul_ne_zero (by linarith) (by linarith))]
    field_simp [show (n : ℝ) ≠ 0 by linarith]; ring
  rw [h1, Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne', map_one, one_mul]

/-- Symmetric three-term recurrence
`X * q_{m+1}^{(n)} = b_{n, m+2} * q_{m+2}^{(n)} + b_{n, m+1} * q_m^{(n)}` for `3 ≤ n`. -/
theorem X_mul_orthonormalSphericalGegenbauer_succ {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    X * orthonormalSphericalGegenbauer n (m + 1) =
      C (sphericalGegenbauerRecB n (m + 2)) * orthonormalSphericalGegenbauer n (m + 2) +
        C (sphericalGegenbauerRecB n (m + 1)) * orthonormalSphericalGegenbauer n m := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set d₀ : ℝ := (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ m) : ℝ)
  set d₁ : ℝ := (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ (m + 1)) : ℝ)
  set d₂ : ℝ := (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ (m + 2)) : ℝ)
  have hstep₀ : ((m : ℝ) + 1) * (2 * (m : ℝ) + (n : ℝ) - 2) * d₁ =
      ((m : ℝ) + (n : ℝ) - 2) * (2 * (m : ℝ) + (n : ℝ)) * d₀ := by
    have h := congrArg (fun k : ℕ ↦ (k : ℝ)) (harmonicDim_step hn m)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h; simpa [d₀, d₁] using h
  have hstep₁ : ((m : ℝ) + 2) * (2 * (m : ℝ) + (n : ℝ)) * d₂ =
      ((m : ℝ) + (n : ℝ) - 1) * (2 * (m : ℝ) + (n : ℝ) + 2) * d₁ := by
    have h := congrArg (fun k : ℕ ↦ (k : ℝ)) (harmonicDim_step hn (m + 1))
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h; push_cast at h; linear_combination h
  have hc₂ : sphericalGegenbauerRecB n (m + 2) * Real.sqrt d₂ =
      ((m : ℝ) + (n : ℝ) - 1) / (2 * (m : ℝ) + (n : ℝ)) * Real.sqrt d₁ := by
    have hp2 : 0 ≤ (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) + (n : ℝ) - 3) /
        ((2 * ((m + 2 : ℕ) : ℝ) + (n : ℝ) - 4) * (2 * ((m + 2 : ℕ) : ℝ) + (n : ℝ) - 2))) :=
      div_nonneg (mul_nonneg (by push_cast; linarith) (by push_cast; linarith))
        (mul_nonneg (by push_cast; linarith) (by push_cast; linarith))
    rw [sphericalGegenbauerRecB_of_pos n (by omega), ← Real.sqrt_mul hp2]
    have hrad : (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) + (n : ℝ) - 3) /
        ((2 * ((m + 2 : ℕ) : ℝ) + (n : ℝ) - 4) * (2 * ((m + 2 : ℕ) : ℝ) + (n : ℝ) - 2))) * d₂ =
        (((m : ℝ) + (n : ℝ) - 1) / (2 * (m : ℝ) + (n : ℝ))) ^ 2 * d₁ := by
      push_cast; rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (pow_ne_zero 2 (by linarith))]
      linear_combination ((m : ℝ) + (n : ℝ) - 1) * (2 * (m : ℝ) + (n : ℝ)) * hstep₁
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]
  have hc₁ : sphericalGegenbauerRecB n (m + 1) * Real.sqrt d₀ =
      ((m : ℝ) + 1) / (2 * (m : ℝ) + (n : ℝ)) * Real.sqrt d₁ := by
    have hp1 : 0 ≤ (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + (n : ℝ) - 3) /
        ((2 * ((m + 1 : ℕ) : ℝ) + (n : ℝ) - 4) * (2 * ((m + 1 : ℕ) : ℝ) + (n : ℝ) - 2))) :=
      div_nonneg (mul_nonneg (by push_cast; linarith) (by push_cast; linarith))
        (mul_nonneg (by push_cast; linarith) (by push_cast; linarith))
    rw [sphericalGegenbauerRecB_of_pos n (by omega), ← Real.sqrt_mul hp1]
    have hrad : (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + (n : ℝ) - 3) /
        ((2 * ((m + 1 : ℕ) : ℝ) + (n : ℝ) - 4) * (2 * ((m + 1 : ℕ) : ℝ) + (n : ℝ) - 2))) * d₀ =
        (((m : ℝ) + 1) / (2 * (m : ℝ) + (n : ℝ))) ^ 2 * d₁ := by
      push_cast; rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (pow_ne_zero 2 (by linarith))]
      linear_combination -(((m : ℝ) + 1) * (2 * (m : ℝ) + (n : ℝ))) * hstep₀
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]
  rw [orthonormalSphericalGegenbauer_def n (m + 1), orthonormalSphericalGegenbauer_def n (m + 2),
    orthonormalSphericalGegenbauer_def n m]
  change X * (C (Real.sqrt d₁) * sphericalGegenbauerPoly ℝ n (m + 1)) =
    C (sphericalGegenbauerRecB n (m + 2)) *
      (C (Real.sqrt d₂) * sphericalGegenbauerPoly ℝ n (m + 2)) +
    C (sphericalGegenbauerRecB n (m + 1)) * (C (Real.sqrt d₀) * sphericalGegenbauerPoly ℝ n m)
  rw [← mul_assoc (C (sphericalGegenbauerRecB n (m + 2))), ← map_mul, hc₂,
    ← mul_assoc (C (sphericalGegenbauerRecB n (m + 1))), ← map_mul, hc₁,
    sphericalGegenbauerPoly_add_two]
  have hden1 : (m : ℝ) + (n : ℝ) - 1 ≠ 0 := by linarith
  have hden2 : 2 * (m : ℝ) + (n : ℝ) ≠ 0 := by linarith
  have hA : C (((m : ℝ) + (n : ℝ) - 1) / (2 * (m : ℝ) + (n : ℝ)) * Real.sqrt d₁) *
      C ((2 * (m : ℝ) + (n : ℝ)) / ((m : ℝ) + (n : ℝ) - 1)) = C (Real.sqrt d₁) := by
    rw [← map_mul]; congr 1; field_simp [hden1, hden2]
  have hB : C (((m : ℝ) + (n : ℝ) - 1) / (2 * (m : ℝ) + (n : ℝ)) * Real.sqrt d₁) *
      C (((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) - 1)) =
      C (((m : ℝ) + 1) / (2 * (m : ℝ) + (n : ℝ)) * Real.sqrt d₁) := by
    rw [← map_mul]; congr 1; field_simp [hden1, hden2]
  linear_combination -hA * X * sphericalGegenbauerPoly ℝ n (m + 1) +
    hB * sphericalGegenbauerPoly ℝ n m

/-- **Christoffel–Darboux Polynomial Identity** for `orthonormalSphericalGegenbauer` (`3 ≤ n`):
`(X - C s) * ∑_{j=0}^k q_j(s) q_j = b_{k+1} * (q_k(s) q_{k+1} - q_{k+1}(s) q_k)`. -/
theorem christoffelDarboux_orthonormalSphericalGegenbauer {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (s : ℝ) :
    (X - C s) * ∑ j ∈ range (k + 1),
        C ((orthonormalSphericalGegenbauer n j).eval s) * orthonormalSphericalGegenbauer n j =
      C (sphericalGegenbauerRecB n (k + 1)) *
        (C ((orthonormalSphericalGegenbauer n k).eval s) *
            orthonormalSphericalGegenbauer n (k + 1) -
          C ((orthonormalSphericalGegenbauer n (k + 1)).eval s) *
            orthonormalSphericalGegenbauer n k) := by
  induction k with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, orthonormalSphericalGegenbauer_zero, eval_one,
      map_one, one_mul, mul_one]
    have h0 := X_mul_orthonormalSphericalGegenbauer_zero hn
    rw [orthonormalSphericalGegenbauer_zero, mul_one] at h0
    have hev := congrArg (eval s) h0; simp only [eval_X, eval_mul, eval_C] at hev
    rw [mul_sub, ← map_mul, ← hev, ← h0]
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    have hrec := X_mul_orthonormalSphericalGegenbauer_succ hn m
    have hev := congrArg (eval s) hrec
    simp only [eval_mul, eval_X, eval_add, eval_C] at hev
    have hterm : (X - C s) * (C ((orthonormalSphericalGegenbauer n (m + 1)).eval s) *
          orthonormalSphericalGegenbauer n (m + 1)) =
        C ((orthonormalSphericalGegenbauer n (m + 1)).eval s) *
          (X * orthonormalSphericalGegenbauer n (m + 1)) -
        C (s * (orthonormalSphericalGegenbauer n (m + 1)).eval s) *
          orthonormalSphericalGegenbauer n (m + 1) := by simp only [map_mul]; ring
    rw [hterm, hrec, hev]; simp only [map_add, map_mul]; ring

end OrthonormalAndRecurrence

section RootsAndRayleigh

private lemma eq_C_leadingCoeff_mul_prod_of_strictMono {p : ℝ[X]} {d : ℕ}
    (hdeg : p.natDegree = d) {u : Fin d → ℝ} (hu : StrictMono u)
    (hroot : ∀ i : Fin d, p.eval (u i) = 0) :
    p = C p.leadingCoeff * ∏ i : Fin d, (X - C (u i)) := by
  rcases d with _ | m
  · simp only [Fin.prod_univ_zero, mul_one]
    conv_lhs => rw [eq_C_of_natDegree_eq_zero hdeg]
    rw [leadingCoeff, hdeg]
  · set q : ℝ[X] := C p.leadingCoeff * ∏ i : Fin (m + 1), (X - C (u i))
    have hmonic : (∏ i : Fin (m + 1), (X - C (u i))).Monic :=
      monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (u i)
    have hq_deg : (∏ i : Fin (m + 1), (X - C (u i))).natDegree = m + 1 := by
      rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (u i)]; simp
    have hdiff_coeff : ∀ k ≥ m + 1, (p - q).coeff k = 0 := fun k hk ↦ by
      by_cases heq : k = m + 1
      · subst heq
        have hlead := hmonic.coeff_natDegree; rw [hq_deg] at hlead
        rw [coeff_sub, coeff_C_mul, hlead, mul_one, leadingCoeff, hdeg, sub_self]
      · have hgt : m + 1 < k := by omega
        have hq_le : q.natDegree ≤ m + 1 :=
          natDegree_mul_le.trans (by rw [natDegree_C, zero_add, hq_deg])
        rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq_le hgt), sub_self]
    by_contra hne
    have hpq_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
    have hpq_deg : (p - q).natDegree < m + 1 := by
      by_contra! hge
      exact leadingCoeff_ne_zero.mpr hpq_ne (hdiff_coeff (p - q).natDegree hge)
    have himg : Finset.univ.image u ⊆ (p - q).roots.toFinset := fun x hx ↦ by
      rcases mem_image.mp hx with ⟨i, -, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hpq_ne, IsRoot.def, eval_sub, hroot i, zero_sub,
        neg_eq_zero, eval_mul, eval_prod, prod_eq_zero (mem_univ i) (by simp), mul_zero]
    have hcard1 : (Finset.univ.image u).card = m + 1 := by
      rw [card_image_of_injective _ hu.injective, card_fin]
    have hle := (card_le_card himg).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
    omega

private lemma leadingCoeff_sphericalGegenbauerPoly_pos {n : ℕ} (hn : 2 ≤ n) {j : ℕ}
    {u : Fin j → ℝ} (hu : StrictMono u) (hIoo : ∀ i : Fin j, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (hroot : ∀ i : Fin j, (sphericalGegenbauerPoly ℝ n j).eval (u i) = 0) :
    0 < (sphericalGegenbauerPoly ℝ n j).leadingCoeff := by
  have hev := congrArg (eval 1) (eq_C_leadingCoeff_mul_prod_of_strictMono
    (natDegree_sphericalGegenbauerPoly ℝ hn j) hu hroot)
  rw [eval_one_sphericalGegenbauerPoly ℝ hn j, eval_mul, eval_C, eval_prod] at hev
  have hprod : 0 < ∏ i : Fin j, ((X - C (u i)).eval (1 : ℝ)) :=
    prod_pos fun i _ ↦ by simp only [eval_sub, eval_X, eval_C]; linarith [(hIoo i).2]
  nlinarith

private lemma exists_interlacing_roots_sphericalGegenbauer {n : ℕ} (hn : 2 ≤ n) :
    ∀ j : ℕ, ∃ u : Fin j → ℝ,
      StrictMono u ∧
      (∀ i : Fin j, u i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ i : Fin j, (sphericalGegenbauerPoly ℝ n j).eval (u i) = 0) ∧
      (∀ m : ℕ, j = m + 1 → ∀ i : Fin j,
        0 < (-1 : ℝ) ^ (m - i.val) * (sphericalGegenbauerPoly ℝ n m).eval (u i)) := by
  intro j; induction j with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun _ h ↦ absurd h (Nat.zero_ne_add_one _)⟩
  | succ m ih =>
    rcases m with _ | m
    · refine ⟨fun _ ↦ 0, fun _ _ hab ↦ by omega, fun _ ↦ ⟨by norm_num, by norm_num⟩,
        fun _ ↦ by simp, fun m' hm' _ ↦ ?_⟩
      obtain rfl : m' = 0 := by omega
      simp
    · obtain ⟨u, hu_mono, hu_Ioo, hu_root, hu_sign⟩ := ih
      have hsign_prev := hu_sign m rfl
      let g : Fin (m + 3) → ℝ := fun r ↦
        if h0 : r.val = 0 then -1 else if hlast : r.val = m + 2 then 1 else u ⟨r.val - 1, by omega⟩
      have hg_mono : StrictMono g := by
        intro a b hab; change a.val < b.val at hab; dsimp only [g]
        split_ifs with ha0 hal hb0 hbl hbl2 <;> try omega
        · norm_num
        · exact (hu_Ioo _).1
        · exact (hu_Ioo _).2
        · exact hu_mono (show (⟨a.val - 1, _⟩ : Fin (m + 1)) < ⟨b.val - 1, _⟩ by
            change a.val - 1 < b.val - 1; omega)
      have hg_sign : ∀ r : Fin (m + 3),
          0 < (-1 : ℝ) ^ (m + 2 - r.val) * (sphericalGegenbauerPoly ℝ n (m + 2)).eval (g r) := by
        intro r; dsimp only [g]; split_ifs with hr0 hrl
        · rw [hr0, Nat.sub_zero, show (-1 : ℝ) = -(1 : ℝ) by ring,
            sphericalGegenbauerPoly_eval_neg, eval_one_sphericalGegenbauerPoly ℝ hn, mul_one,
            ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          exact zero_lt_one
        · rw [hrl, Nat.sub_self, pow_zero, one_mul, eval_one_sphericalGegenbauerPoly ℝ hn]
          exact zero_lt_one
        · set idx : Fin (m + 1) := ⟨r.val - 1, by omega⟩
          have hrec := congrArg (eval (u idx)) (sphericalGegenbauerPoly_add_two ℝ n m)
          simp only [eval_sub, eval_mul, eval_C, eval_X, hu_root idx, mul_zero, zero_sub] at hrec
          have hc_pos : 0 < ((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) - 1) :=
            div_pos (by positivity) (by
              have : (2 : ℝ) ≤ n := by exact_mod_cast hn
              linarith [Nat.cast_nonneg (α := ℝ) m])
          rw [hrec, show m + 2 - r.val = (m - idx.val) + 1 by dsimp [idx]; omega, pow_succ]
          have hrew : (-1 : ℝ) ^ (m - idx.val) * -1 *
              -(((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) - 1) *
                (sphericalGegenbauerPoly ℝ n m).eval (u idx)) =
              (((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) - 1)) *
                ((-1 : ℝ) ^ (m - idx.val) * (sphericalGegenbauerPoly ℝ n m).eval (u idx)) := by ring
          rw [hrew]; exact mul_pos hc_pos (hsign_prev idx)
      have hv_ex : ∀ k : Fin (m + 2), ∃ x ∈ Set.Ioo (g k.castSucc) (g k.succ),
          (sphericalGegenbauerPoly ℝ n (m + 2)).eval x = 0 := fun k ↦ by
        set P₂ := sphericalGegenbauerPoly ℝ n (m + 2)
        have hlt : g k.castSucc < g k.succ :=
          hg_mono (show k.castSucc < k.succ by change k.val < k.val + 1; omega)
        have hs1 := hg_sign k.castSucc; have hs2 := hg_sign k.succ
        rw [Fin.val_castSucc, show m + 2 - k.val =
            (m + 2 - (k.val + 1)) + 1 by omega, pow_succ] at hs1
        rw [Fin.val_succ] at hs2
        have hprod_neg : P₂.eval (g k.castSucc) * P₂.eval (g k.succ) < 0 := by
          have hm := mul_pos hs1 hs2
          have hsq : ((-1 : ℝ) ^ (m + 2 - (k.val + 1))) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
          nlinarith
        rcases lt_or_gt_of_ne (fun h : P₂.eval (g k.castSucc) = 0 ↦ by
            rw [h, zero_mul] at hprod_neg; exact lt_irrefl 0 hprod_neg) with hneg | hpos
        · exact intermediate_value_Ioo hlt.le P₂.continuous.continuousOn ⟨hneg, by nlinarith⟩
        · exact intermediate_value_Ioo' hlt.le P₂.continuous.continuousOn ⟨by nlinarith, hpos⟩
      choose v hv_mem hv_root using hv_ex
      refine ⟨v, fun a b hab ↦ (hv_mem a).2.trans
        ((hg_mono.monotone (show a.succ ≤ b.castSucc from hab)).trans_lt (hv_mem b).1), ?_,
        hv_root, ?_⟩
      · intro k
        have hlo := hg_mono.monotone (show (⟨0, by omega⟩ : Fin (m + 3)) ≤ k.castSucc by
          change 0 ≤ k.val; omega)
        have hhi := hg_mono.monotone (show k.succ ≤ ⟨m + 2, by omega⟩ by
          change k.val + 1 ≤ m + 2; omega)
        have hg0 : g ⟨0, by omega⟩ = -1 := by simp [g]
        have hgl : g ⟨m + 2, by omega⟩ = 1 := by simp [g]
        exact ⟨hg0 ▸ lt_of_le_of_lt hlo (hv_mem k).1, hgl ▸ lt_of_lt_of_le (hv_mem k).2 hhi⟩
      · intro m' hm' k
        obtain rfl : m' = m + 1 := by omega
        have hfac := eq_C_leadingCoeff_mul_prod_of_strictMono
          (natDegree_sphericalGegenbauerPoly ℝ hn (m + 1)) hu_mono hu_root
        have hlc_pos := leadingCoeff_sphericalGegenbauerPoly_pos hn hu_mono hu_Ioo hu_root
        rw [hfac, eval_mul, eval_C, eval_prod]
        have hprod_pos : 0 < ∏ i : Fin (m + 1),
            ((if i.val < k.val then (1 : ℝ) else -1) * (v k - u i)) :=
          prod_pos fun i _ ↦ by
            have hui_eq : u i = g ⟨i.val + 1, by omega⟩ := by
              have hne2 : i.val + 1 ≠ m + 2 := by omega
              simp only [g, Nat.succ_ne_zero, hne2, ↓reduceDIte, Nat.add_sub_cancel]
            split_ifs with hik
            · have hle := hg_mono.monotone (show (⟨i.val + 1, by omega⟩ : Fin (m + 3)) ≤
                k.castSucc by
                change i.val + 1 ≤ k.val; omega)
              linarith [(hv_mem k).1, hui_eq]
            · have hle := hg_mono.monotone (show k.succ ≤ ⟨i.val + 1, by omega⟩ by
                change k.val + 1 ≤ i.val + 1; omega)
              linarith [(hv_mem k).2, hui_eq]
        rw [prod_mul_distrib] at hprod_pos
        have hsigns : (∏ i : Fin (m + 1), (if i.val < k.val then (1 : ℝ) else -1)) =
            (-1 : ℝ) ^ (m + 1 - k.val) := by
          rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin (m + 1) ↦ i.val < k.val)]
          have hp1 : ∏ x ∈ univ.filter (fun i : Fin (m + 1) ↦ i.val < k.val),
              (if x.val < k.val then (1 : ℝ) else -1) = 1 :=
            prod_eq_one fun x hx ↦ by simp [(mem_filter.mp hx).2]
          have hp2 : ∏ x ∈ univ.filter (fun i : Fin (m + 1) ↦ ¬ i.val < k.val),
              (if x.val < k.val then (1 : ℝ) else -1) =
              (-1 : ℝ) ^ (univ.filter (fun i : Fin (m + 1) ↦ ¬ i.val < k.val)).card := by
            rw [prod_congr (g := fun _ ↦ (-1 : ℝ)) rfl fun x hx ↦ by simp [(mem_filter.mp hx).2],
              prod_const]
          have hcard_lt : (univ.filter (fun i : Fin (m + 1) ↦ i.val < k.val)).card = k.val := by
            have hbij : (univ.filter (fun i : Fin (m + 1) ↦ i.val < k.val)).image Fin.val =
                range k.val := by
              ext a; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
              exact ⟨fun ⟨x, hx, hxa⟩ ↦ hxa ▸ hx, fun ha ↦ ⟨⟨a, by omega⟩, ha, rfl⟩⟩
            rw [← card_image_of_injective _ Fin.val_injective, hbij, card_range]
          have htot := card_filter_add_card_filter_not
            (s := (univ : Finset (Fin (m + 1)))) (fun i : Fin (m + 1) ↦ i.val < k.val)
          rw [hcard_lt, card_fin] at htot
          rw [hp1, one_mul, hp2, show (univ.filter _).card = m + 1 - k.val by omega]
        have heval_prod : (∏ x : Fin (m + 1), (X - C (u x)).eval (v k)) =
            ∏ x : Fin (m + 1), (v k - u x) := prod_congr rfl fun _ _ ↦ by simp
        rw [hsigns] at hprod_pos
        rw [heval_prod, show (-1 : ℝ) ^ (m + 1 - k.val) *
            ((sphericalGegenbauerPoly ℝ n (m + 1)).leadingCoeff *
              ∏ x : Fin (m + 1), (v k - u x)) =
            (sphericalGegenbauerPoly ℝ n (m + 1)).leadingCoeff *
              ((-1 : ℝ) ^ (m + 1 - k.val) * ∏ x : Fin (m + 1), (v k - u x)) by ring]
        exact mul_pos hlc_pos hprod_pos

/-- Canonical largest root of `sphericalGegenbauerPoly ℝ n j` in `[-1, 1]` for `j ≥ 1`,
and `-1` at `j = 0`. -/
def sphericalGegenbauerLargestRoot (n j : ℕ) : ℝ :=
  if j = 0 then -1
  else sSup { t ∈ Set.Icc (-1 : ℝ) 1 | (sphericalGegenbauerPoly ℝ n j).eval t = 0 }

/-- Definitional expansion of `Polynomial.sphericalGegenbauerLargestRoot`. -/
theorem sphericalGegenbauerLargestRoot_def (n j : ℕ) :
    sphericalGegenbauerLargestRoot n j =
      if j = 0 then -1
      else sSup { t ∈ Set.Icc (-1 : ℝ) 1 | (sphericalGegenbauerPoly ℝ n j).eval t = 0 } := rfl

@[simp, grind =]
theorem sphericalGegenbauerLargestRoot_zero (n : ℕ) :
    sphericalGegenbauerLargestRoot n 0 = -1 := rfl

private lemma eq_largest_of_interlacing_roots {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj : 1 ≤ j)
    {u : Fin j → ℝ} (hu : StrictMono u) (hIoo : ∀ i : Fin j, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (hroot : ∀ i : Fin j, (sphericalGegenbauerPoly ℝ n j).eval (u i) = 0) :
    sphericalGegenbauerLargestRoot n j = u ⟨j - 1, by omega⟩ := by
  have hj0 : j ≠ 0 := by omega
  rw [sphericalGegenbauerLargestRoot_def]; simp only [hj0, ↓reduceIte]
  apply IsGreatest.csSup_eq
  refine ⟨⟨Set.Ioo_subset_Icc_self (hIoo _), hroot _⟩, fun t ht ↦ ?_⟩
  have ht0 : (sphericalGegenbauerPoly ℝ n j).eval t = 0 := ht.2
  have hfac := eq_C_leadingCoeff_mul_prod_of_strictMono
    (natDegree_sphericalGegenbauerPoly ℝ hn j) hu hroot
  rw [hfac, eval_mul, eval_C, eval_prod] at ht0
  have hlc := leadingCoeff_sphericalGegenbauerPoly_pos hn hu hIoo hroot
  obtain ⟨i, -, hi0⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp ht0).resolve_left hlc.ne')
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi0; subst hi0
  exact hu.monotone (show i ≤ ⟨j - 1, by omega⟩ by change i.val ≤ j - 1; omega)

/-- Explicit degree-one value `sphericalGegenbauerLargestRoot n 1 = 0` for `2 ≤ n`. -/
@[simp]
theorem sphericalGegenbauerLargestRoot_one {n : ℕ} (hn : 2 ≤ n) :
    sphericalGegenbauerLargestRoot n 1 = 0 := by
  simpa using eq_largest_of_interlacing_roots hn le_rfl (u := fun _ : Fin 1 ↦ (0 : ℝ))
    (fun _ _ hab ↦ by omega) (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ ↦ by simp)

/-- For `2 ≤ n` and `1 ≤ j`, `sphericalGegenbauerLargestRoot n j` lies strictly in `(-1, 1)`. -/
theorem sphericalGegenbauerLargestRoot_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj : 1 ≤ j) :
    sphericalGegenbauerLargestRoot n j ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨u, hu, hIoo, hroot, -⟩ := exists_interlacing_roots_sphericalGegenbauer hn j
  rw [eq_largest_of_interlacing_roots hn hj hu hIoo hroot]; exact hIoo _

/-- `sphericalGegenbauerLargestRoot n j` is a root of `sphericalGegenbauerPoly ℝ n j` for
`2 ≤ n` and `1 ≤ j`. -/
@[simp]
theorem eval_sphericalGegenbauerLargestRoot {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj : 1 ≤ j) :
    (sphericalGegenbauerPoly ℝ n j).eval (sphericalGegenbauerLargestRoot n j) = 0 := by
  obtain ⟨u, hu, hIoo, hroot, -⟩ := exists_interlacing_roots_sphericalGegenbauer hn j
  rw [eq_largest_of_interlacing_roots hn hj hu hIoo hroot]; exact hroot _

/-- For `2 ≤ n` and `t > sphericalGegenbauerLargestRoot n j`, `P_j^{(n)}(t) > 0`. -/
theorem eval_sphericalGegenbauerPoly_pos_of_gt_largestRoot {n : ℕ} (hn : 2 ≤ n) (j : ℕ)
    {t : ℝ} (ht : sphericalGegenbauerLargestRoot n j < t) :
    0 < (sphericalGegenbauerPoly ℝ n j).eval t := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · have hj : 1 ≤ j := Nat.pos_of_ne_zero hj0
    obtain ⟨u, hu, hIoo, hroot, -⟩ := exists_interlacing_roots_sphericalGegenbauer hn j
    rw [eq_largest_of_interlacing_roots hn hj hu hIoo hroot] at ht
    rw [eq_C_leadingCoeff_mul_prod_of_strictMono
      (natDegree_sphericalGegenbauerPoly ℝ hn j) hu hroot, eval_mul, eval_C, eval_prod]
    refine mul_pos (leadingCoeff_sphericalGegenbauerPoly_pos hn hu hIoo hroot)
      (prod_pos fun i _ ↦ ?_)
    simp only [eval_sub, eval_X, eval_C]
    linarith [hu.monotone (show i ≤ ⟨j - 1, by omega⟩ by change i.val ≤ j - 1; omega)]

private lemma eval_succ_neg_at_largestRoot {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    (sphericalGegenbauerPoly ℝ n (k + 1)).eval (sphericalGegenbauerLargestRoot n k) < 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨u, hu, hIoo, hroot, hsign⟩ := exists_interlacing_roots_sphericalGegenbauer hn (m + 1)
  rw [eq_largest_of_interlacing_roots hn (by omega) hu hIoo hroot]
  change (sphericalGegenbauerPoly ℝ n (m + 2)).eval (u ⟨m, by omega⟩) < 0
  have hs := hsign m rfl ⟨m, by omega⟩; simp only [Nat.sub_self, pow_zero, one_mul] at hs
  have hrec := congrArg (eval (u ⟨m, by omega⟩)) (sphericalGegenbauerPoly_add_two ℝ n m)
  simp only [eval_sub, eval_mul, eval_C, eval_X, hroot ⟨m, by omega⟩, mul_zero, zero_sub] at hrec
  have hc : 0 < ((m : ℝ) + 1) / ((m : ℝ) + (n : ℝ) - 1) := div_pos (by positivity)
    (by have : (2 : ℝ) ≤ n := (by exact_mod_cast hn); linarith [Nat.cast_nonneg (α := ℝ) m])
  rw [hrec]; linarith [mul_pos hc hs]

/-- Strict monotonicity of `j ↦ sphericalGegenbauerLargestRoot n j` for `2 ≤ n`. -/
theorem strictMono_sphericalGegenbauerLargestRoot {n : ℕ} (hn : 2 ≤ n) :
    StrictMono (sphericalGegenbauerLargestRoot n) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [sphericalGegenbauerLargestRoot_zero, sphericalGegenbauerLargestRoot_one hn]; norm_num
  · have hj : 1 ≤ j := Nat.pos_of_ne_zero hj0
    have hlt1 := (sphericalGegenbauerLargestRoot_mem_Ioo hn hj).2
    have hpos1 : 0 < (sphericalGegenbauerPoly ℝ n (j + 1)).eval 1 := by
      rw [eval_one_sphericalGegenbauerPoly ℝ hn]; norm_num
    obtain ⟨r, hr_mem, hr_root⟩ := intermediate_value_Ioo hlt1.le
      (sphericalGegenbauerPoly ℝ n (j + 1)).continuous.continuousOn
      ⟨eval_succ_neg_at_largestRoot hn hj, hpos1⟩
    have hr_le : r ≤ sphericalGegenbauerLargestRoot n (j + 1) := by
      rw [sphericalGegenbauerLargestRoot_def]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      refine le_csSup ⟨1, fun x hx ↦ hx.1.2⟩ ⟨⟨?_, hr_mem.2.le⟩, hr_root⟩
      linarith [(sphericalGegenbauerLargestRoot_mem_Ioo hn hj).1, hr_mem.1]
    exact lt_of_lt_of_le hr_mem.1 hr_le

private def jacobiLinearMap (n k : ℕ) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun v := (WithLp.equiv 2 (Fin k → ℝ)).symm fun i ↦
    (if h1 : i.val + 1 < k then sphericalGegenbauerRecB n (i.val + 1) * v ⟨i.val + 1, h1⟩ else 0) +
    (if h0 : 0 < i.val then sphericalGegenbauerRecB n i.val * v ⟨i.val - 1, by omega⟩ else 0)
  map_add' x y := by ext i; simp only [PiLp.add_apply, WithLp.equiv_symm_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, WithLp.equiv_symm_apply]
    split_ifs <;> ring

private lemma inner_jacobiLinearMap_self (n k : ℕ) (v : EuclideanSpace ℝ (Fin k)) :
    ⟪v, jacobiLinearMap n k v⟫ =
      2 * ∑ j : Fin (k - 1),
        sphericalGegenbauerRecB n (j.val + 1) * v ⟨j.val, by omega⟩ * v ⟨j.val + 1, by omega⟩ := by
  rw [PiLp.inner_apply]
  simp only [jacobiLinearMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.equiv_symm_apply,
    RCLike.inner_apply, conj_trivial]
  have hsplit : (∑ i : Fin k, ((if h1 : i.val + 1 < k then
        sphericalGegenbauerRecB n (i.val + 1) * v ⟨i.val + 1, h1⟩ else 0) +
      (if h0 : 0 < i.val then sphericalGegenbauerRecB n i.val * v ⟨i.val -
          1, by omega⟩ else 0)) * v i) =
      (∑ i : Fin k, if h1 : i.val + 1 < k then
        sphericalGegenbauerRecB n (i.val + 1) * v i * v ⟨i.val + 1, h1⟩ else 0) +
      (∑ i : Fin k, if h0 : 0 < i.val then
        sphericalGegenbauerRecB n i.val * v ⟨i.val - 1, by omega⟩ * v i else 0) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
  rw [hsplit]
  rcases k with _ | m
  · simp
  · have h1 : (∑ i : Fin (m + 1), if h1 : i.val + 1 < m + 1 then
          sphericalGegenbauerRecB n (i.val + 1) * v i * v ⟨i.val + 1, h1⟩ else 0) =
        ∑ j : Fin (m + 1 - 1), sphericalGegenbauerRecB n (j.val + 1) * v ⟨j.val, by omega⟩ *
          v ⟨j.val + 1, by omega⟩ := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
      refine sum_congr rfl fun j _ ↦ ?_
      have hjm : j.val + 1 < m + 1 := by omega
      simp only [Fin.val_castSucc, hjm, ↓reduceDIte]; rfl
    have h2 : (∑ i : Fin (m + 1), if h0 : 0 < i.val then
          sphericalGegenbauerRecB n i.val * v ⟨i.val - 1, by omega⟩ * v i else 0) =
        ∑ j : Fin (m + 1 - 1), sphericalGegenbauerRecB n (j.val + 1) * v ⟨j.val, by omega⟩ *
          v ⟨j.val + 1, by omega⟩ := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]; rfl
    rw [h1, h2, two_mul]

private lemma jacobiLinearMap_eigenvector {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : (sphericalGegenbauerPoly ℝ n k).eval t = 0) :
    jacobiLinearMap n k ((WithLp.equiv 2 (Fin k → ℝ)).symm
      fun i ↦ (orthonormalSphericalGegenbauer n i.val).eval t) =
      t • ((WithLp.equiv 2 (Fin k → ℝ)).symm
        fun i ↦ (orthonormalSphericalGegenbauer n i.val).eval t) := by
  have hqk0 : (orthonormalSphericalGegenbauer n k).eval t = 0 := by
    rw [eval_orthonormalSphericalGegenbauer, ht, mul_zero]
  ext i
  simp only [jacobiLinearMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.equiv_symm_apply,
    PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_ne i.val 0 with hi0 | hi0
  · have hrec0 := congrArg (eval t) (X_mul_orthonormalSphericalGegenbauer_zero hn)
    simp only [eval_mul, eval_X, eval_C] at hrec0
    rw [hi0]; simp only [zero_add, lt_self_iff_false, ↓reduceDIte, add_zero]
    split_ifs with h1k
    · exact hrec0.symm
    · obtain rfl : k = 1 := by omega
      rw [hqk0, mul_zero] at hrec0; exact hrec0.symm
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, i.val = m + 1 := ⟨i.val - 1, by omega⟩
    have hrec := congrArg (eval t) (X_mul_orthonormalSphericalGegenbauer_succ hn m)
    simp only [eval_mul, eval_X, eval_add, eval_C] at hrec
    simp only [hm, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    split_ifs with h1k
    · exact hrec.symm
    · rw [hrec, show m + 2 = k by omega, hqk0, mul_zero, zero_add]

/-- **Jacobi Matrix Lower Rayleigh Bound**: for `3 ≤ n`, `1 ≤ k`, and any `v : Fin k → ℝ` with
`0 < ∑ i, v i ^ 2`, the Rayleigh quotient of the tridiagonal Gegenbauer Jacobi matrix is bounded
above by `sphericalGegenbauerLargestRoot n k`. -/
theorem rayleigh_le_sphericalGegenbauerLargestRoot {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin k → ℝ) (hv : 0 < ∑ i : Fin k, v i ^ 2) :
    (2 * ∑ j : Fin (k - 1),
        sphericalGegenbauerRecB n (j.val + 1) * v ⟨j.val, by omega⟩ * v ⟨j.val + 1, by omega⟩) /
      (∑ i : Fin k, v i ^ 2) ≤ sphericalGegenbauerLargestRoot n k := by
  obtain ⟨u, hu, hIoo, hroot, -⟩ :=
    exists_interlacing_roots_sphericalGegenbauer (by omega : 2 ≤ n) k
  have hmax := eq_largest_of_interlacing_roots (by omega) hk hu hIoo hroot
  let w : Fin k → EuclideanSpace ℝ (Fin k) := fun r ↦
    (WithLp.equiv 2 (Fin k → ℝ)).symm fun i ↦ (orthonormalSphericalGegenbauer n i.val).eval (u r)
  have hw_pos : ∀ r : Fin k, 0 < ‖w r‖ := fun r ↦ norm_pos_iff.mpr fun h0 ↦ by
    have h00 := congrArg (fun x : EuclideanSpace ℝ (Fin k) ↦ x ⟨0, hk⟩) h0; simp [w] at h00
  have hw_orth : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ⟪w r₁, w r₂⟫ = 0 := fun r₁ r₂ hne ↦ by
    have hcd := congrArg (eval (u r₁))
      (christoffelDarboux_orthonormalSphericalGegenbauer hn (k - 1) (u r₂))
    simp only [Nat.sub_add_cancel hk, eval_mul, eval_sub, eval_X, eval_C, eval_finsetSum] at hcd
    have hqk1 : (orthonormalSphericalGegenbauer n k).eval (u r₁) = 0 := by
      rw [eval_orthonormalSphericalGegenbauer, hroot r₁, mul_zero]
    have hqk2 : (orthonormalSphericalGegenbauer n k).eval (u r₂) = 0 := by
      rw [eval_orthonormalSphericalGegenbauer, hroot r₂, mul_zero]
    rw [hqk1, hqk2, mul_zero, zero_mul, sub_self, mul_zero] at hcd
    have hsum0 := (mul_eq_zero.mp hcd).resolve_left (sub_ne_zero.mpr (hu.injective.ne hne))
    rw [PiLp.inner_apply]; simp only [w, WithLp.equiv_symm_apply, RCLike.inner_apply, conj_trivial]
    rwa [← Fin.sum_univ_eq_sum_range] at hsum0
  let e : Fin k → EuclideanSpace ℝ (Fin k) := fun r ↦ ‖w r‖⁻¹ • w r
  have he_on : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]; intro r₁ r₂; dsimp only [e]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; split_ifs with heq
    · subst heq; rw [real_inner_self_eq_norm_sq]; field_simp [(hw_pos r₁).ne']
    · rw [hw_orth r₁ r₂ heq, mul_zero, mul_zero]
  let B := basisOfLinearIndependentOfCardEqFinrank' e he_on.linearIndependent (by simp)
  let vE : EuclideanSpace ℝ (Fin k) := (WithLp.equiv 2 (Fin k → ℝ)).symm v
  have hvE_norm : ‖vE‖ ^ 2 = ∑ i : Fin k, v i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [vE, sq]
  have hvE_exp : vE = ∑ r : Fin k, (B.repr vE r) • e r := by
    simpa [B, coe_basisOfLinearIndependentOfCardEqFinrank'] using (B.sum_repr vE).symm
  have he_eig : ∀ r : Fin k, jacobiLinearMap n k (e r) = (u r) • e r := fun r ↦ by
    dsimp only [e]; rw [LinearMap.map_smul, jacobiLinearMap_eigenvector hn hk (hroot r), smul_comm]
  have hquad : ⟪vE, jacobiLinearMap n k vE⟫ = ∑ r : Fin k, u r * (B.repr vE r) ^ 2 := by
    conv_lhs => rw [hvE_exp]
    rw [map_sum, sum_inner]; refine sum_congr rfl fun r₁ _ ↦ ?_
    rw [inner_sum, sum_eq_single r₁]
    · rw [LinearMap.map_smul, he_eig r₁, inner_smul_left, inner_smul_right, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, he_on.1 r₁, one_pow, mul_one]; ring
    · intro r₂ _ hr₂
      rw [LinearMap.map_smul, he_eig r₂, inner_smul_left, inner_smul_right, inner_smul_right,
        RCLike.conj_to_real, he_on.2 hr₂.symm, mul_zero, mul_zero, mul_zero]
    · intro h; exact (h (mem_univ r₁)).elim
  have hnorm_sq : ‖vE‖ ^ 2 = ∑ r : Fin k, (B.repr vE r) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]; conv_lhs => rw [hvE_exp]
    rw [sum_inner]; refine sum_congr rfl fun r₁ _ ↦ ?_; rw [inner_sum, sum_eq_single r₁]
    · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        he_on.1 r₁, one_pow, mul_one, sq]
    · intro r₂ _ hr₂
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, he_on.2 hr₂.symm,
        mul_zero, mul_zero]
    · intro h; exact (h (mem_univ r₁)).elim
  rw [div_le_iff₀ hv]
  change 2 * ∑ j : Fin (k - 1),
      sphericalGegenbauerRecB n (j.val + 1) * vE ⟨j.val, by omega⟩ * vE ⟨j.val + 1, by omega⟩ ≤ _
  rw [← inner_jacobiLinearMap_self n k vE, ← hvE_norm, hquad, hnorm_sq, hmax, mul_sum]
  exact sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right
    (hu.monotone (show r ≤ ⟨k - 1, _⟩ by change r.val ≤ k - 1; omega)) (sq_nonneg _)

/-- **Jacobi Matrix Upper Spectral Bound**: if `0 ≤ M` and `sphericalGegenbauerRecB n j ≤ M` for
every `1 ≤ j < k` (`3 ≤ n`, `1 ≤ k`), then `sphericalGegenbauerLargestRoot n k ≤ 2 * M`. -/
theorem sphericalGegenbauerLargestRoot_le_two_mul_max {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ j : ℕ, 1 ≤ j → j < k → sphericalGegenbauerRecB n j ≤ M) :
    sphericalGegenbauerLargestRoot n k ≤ 2 * M := by
  set u := sphericalGegenbauerLargestRoot n k
  let w : EuclideanSpace ℝ (Fin k) := (WithLp.equiv 2 (Fin k → ℝ)).symm
    fun i ↦ (orthonormalSphericalGegenbauer n i.val).eval u
  have hw_eig := jacobiLinearMap_eigenvector hn hk
    (eval_sphericalGegenbauerLargestRoot (by omega) hk)
  have hw_norm_pos : 0 < ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; let i0 : Fin k := ⟨0, hk⟩
    exact lt_of_lt_of_le (show 0 < w i0 * w i0 by simp [w, i0])
      (single_le_sum (f := fun i : Fin k ↦ w i * w i) (fun i _ ↦ mul_self_nonneg _) (mem_univ i0))
  have heq : u * ‖w‖ ^ 2 = ⟪w, jacobiLinearMap n k w⟫ := by
    rw [hw_eig, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [inner_jacobiLinearMap_self] at heq
  have hbd : 2 * ∑ j : Fin (k - 1),
        sphericalGegenbauerRecB n (j.val + 1) * w ⟨j.val, by omega⟩ * w ⟨j.val + 1, by omega⟩ ≤
      M * ∑ j : Fin (k - 1), (w ⟨j.val, by omega⟩ ^ 2 + w ⟨j.val + 1, by omega⟩ ^ 2) := by
    rw [mul_sum, mul_sum]; refine sum_le_sum fun j _ ↦ ?_
    have hb_pos := (sphericalGegenbauerRecB_pos hn (j := j.val + 1) (by omega)).le
    have hb_le := hM (j.val + 1) (by omega) (by omega)
    have ham : 2 * (w ⟨j.val, by omega⟩ * w ⟨j.val + 1, by omega⟩) ≤
        w ⟨j.val, by omega⟩ ^ 2 + w ⟨j.val + 1, by omega⟩ ^ 2 := by
      nlinarith [sq_nonneg (w ⟨j.val, by omega⟩ - w ⟨j.val + 1, by omega⟩)]
    exact (show 2 * (sphericalGegenbauerRecB n (j.val + 1) * w ⟨j.val, by omega⟩ *
        w ⟨j.val + 1, by omega⟩) = sphericalGegenbauerRecB n (j.val + 1) *
          (2 * (w ⟨j.val, by omega⟩ * w ⟨j.val + 1, by omega⟩)) by ring).trans_le
      ((mul_le_mul_of_nonneg_left ham hb_pos).trans
        (mul_le_mul_of_nonneg_right hb_le (by positivity)))
  have hsum_sq : ∑ j : Fin (k - 1), (w ⟨j.val, by omega⟩ ^ 2 + w ⟨j.val + 1, by omega⟩ ^ 2) ≤
      2 * ‖w‖ ^ 2 := by
    have hnorm : ‖w‖ ^ 2 = ∑ i : Fin k, w i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [sq]
    rcases k with _ | m
    · omega
    · rw [sum_add_distrib, hnorm, two_mul]; apply add_le_add
      · rw [Fin.sum_univ_castSucc (n := m)]
        have heq1 : (∑ j : Fin (m + 1 - 1), w ⟨j.val, by omega⟩ ^ 2) =
            ∑ i : Fin m, w i.castSucc ^ 2 := sum_congr rfl fun _ _ ↦ rfl
        rw [heq1]; linarith [sq_nonneg (w (Fin.last m))]
      · rw [Fin.sum_univ_succ (n := m)]
        have heq2 : (∑ j : Fin (m + 1 - 1), w ⟨j.val + 1, by omega⟩ ^ 2) =
            ∑ i : Fin m, w i.succ ^ 2 := sum_congr rfl fun _ _ ↦ rfl
        rw [heq2]; linarith [sq_nonneg (w 0)]
  exact le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hsum_sq hM0]) hw_norm_pos

end RootsAndRayleigh

end Polynomial

namespace EuclideanGeometry

open InnerProductSpace Polynomial

section ProductKernelPositivity

private lemma sum_prod_sum_eq_sum_sq {α ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (s : Finset α) (F : ι₁ → α → ℝ) (G : ι₂ → α → ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, (∑ a : ι₁, F a x * F a y) * (∑ b : ι₂, G b x * G b y)) =
      ∑ a : ι₁, ∑ b : ι₂, (∑ x ∈ s, F a x * G b x) ^ 2 := by
  calc ∑ x ∈ s, ∑ y ∈ s, (∑ a, F a x * F a y) * (∑ b, G b x * G b y)
      = ∑ x ∈ s, ∑ a, ∑ y ∈ s, ∑ b, (F a x * F a y) * (G b x * G b y) :=
        sum_congr rfl fun _ _ ↦ by simp_rw [sum_mul, mul_sum]; exact sum_comm
    _ = ∑ a, ∑ x ∈ s, ∑ b, ∑ y ∈ s, (F a x * F a y) * (G b x * G b y) := by
        rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ a, ∑ b, ∑ x ∈ s, ∑ y ∈ s, (F a x * G b x) * (F a y * G b y) :=
        sum_congr rfl fun _ _ ↦ by
          rw [sum_comm]
          exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ a, ∑ b, (∑ x ∈ s, F a x * G b x) ^ 2 :=
        sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
          rw [sq, sum_mul]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm

/-- **Product Gegenbauer Positive Semidefiniteness**: for `2 ≤ n`, any degrees `m, j : ℕ`, and any
finite set `s` of unit vectors in `EuclideanSpace ℝ (Fin n)`, the unweighted double sum of
`q_m(⟪x, y⟫) * q_j(⟪x, y⟫)` is nonnegative. -/
theorem sum_orthonormalSphericalGegenbauer_mul_nonneg {n : ℕ} (hn : 2 ≤ n) (m j : ℕ)
    (s : Finset (EuclideanSpace ℝ (Fin n))) (hs : ∀ x ∈ s, ‖x‖ = 1) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s,
      (orthonormalSphericalGegenbauer n m).eval ⟪x, y⟫ *
        (orthonormalSphericalGegenbauer n j).eval ⟪x, y⟫ := by
  classical
  let us : EuclideanSpace ℝ (Fin n) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun x ↦
    if hx : x ∈ s then ⟨x, mem_sphere_zero_iff_norm.mpr (hs x hx)⟩
    else ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  set dm : ℝ := (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ m) : ℝ)
  set dj : ℝ := (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ j) : ℝ)
  have hdm : 0 < dm := by
    have hp := eval_one_orthonormalSphericalGegenbauer_pos hn m
    rw [eval_one_orthonormalSphericalGegenbauer hn] at hp; exact Real.sqrt_pos.mp hp
  have hdj : 0 < dj := by
    have hp := eval_one_orthonormalSphericalGegenbauer_pos hn j
    rw [eval_one_orthonormalSphericalGegenbauer hn] at hp; exact Real.sqrt_pos.mp hp
  obtain ⟨bm⟩ : Nonempty (OrthonormalBasis
    (Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin n) m))) ℝ
    (MvPolynomial.sphericalHarmonicLpSubmodule (Fin n) m)) := ⟨stdOrthonormalBasis ℝ _⟩
  obtain ⟨bj⟩ : Nonempty (OrthonormalBasis
    (Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin n) j))) ℝ
    (MvPolynomial.sphericalHarmonicLpSubmodule (Fin n) j)) := ⟨stdOrthonormalBasis ℝ _⟩
  let Ym (a) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
    ((MvPolynomial.sphericalHarmonicEquivLp m).symm (bm a) : C(_, ℝ)) (us x)
  let Yj (b) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
    ((MvPolynomial.sphericalHarmonicEquivLp j).symm (bj b) : C(_, ℝ)) (us x)
  refine nonneg_of_mul_nonneg_right ?_ (mul_pos (Real.sqrt_pos.mpr hdm) (Real.sqrt_pos.mpr hdj))
  have hterm : ∀ x ∈ s, ∀ y ∈ s,
      (Real.sqrt dm * Real.sqrt dj) *
        ((orthonormalSphericalGegenbauer n m).eval ⟪x, y⟫ *
          (orthonormalSphericalGegenbauer n j).eval ⟪x, y⟫) =
      (∑ a, Ym a x * Ym a y) * (∑ b, Yj b x * Yj b y) := fun x hx y hy ↦ by
    have hxy : ⟪x, y⟫ = ⟪(us x).val, (us y).val⟫ := by simp [us, hx, hy]
    have hZm := zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hn m (us y) (us x)
    rw [MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis m bm (us y) (us x)] at hZm
    have hZj := zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hn j (us y) (us x)
    rw [MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis j bj (us y) (us x)] at hZj
    rw [eval_orthonormalSphericalGegenbauer, eval_orthonormalSphericalGegenbauer, hxy]
    calc (Real.sqrt dm * Real.sqrt dj) *
            (Real.sqrt dm * (sphericalGegenbauerPoly ℝ n m).eval ⟪(us x).val, (us y).val⟫ *
              (Real.sqrt dj * (sphericalGegenbauerPoly ℝ n j).eval ⟪(us x).val, (us y).val⟫))
        = (Real.sqrt dm ^ 2 * (sphericalGegenbauerPoly ℝ n m).eval ⟪(us x).val, (us y).val⟫) *
            (Real.sqrt dj ^ 2 * (sphericalGegenbauerPoly ℝ n j).eval ⟪(us x).val, (us y).val⟫) := by
            ring
      _ = _ := by rw [Real.sq_sqrt hdm.le, Real.sq_sqrt hdj.le, ← hZm, ← hZj]
  rw [mul_sum]; simp_rw [mul_sum]
  rw [sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ hterm x hx y hy, sum_prod_sum_eq_sum_sq]
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Diagonal Gegenbauer Trace Lower Bound**: for `2 ≤ n`, `k : ℕ`, and any finite set `s` of unit
vectors in `EuclideanSpace ℝ (Fin n)`, `(s.card : ℝ) ^ 2 ≤ ∑_{x, y ∈ s} q_k(⟪x, y⟫) ^ 2`. -/
theorem card_sq_le_sum_orthonormalSphericalGegenbauer_sq {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (s : Finset (EuclideanSpace ℝ (Fin n))) (hs : ∀ x ∈ s, ‖x‖ = 1) :
    (s.card : ℝ) ^ 2 ≤ ∑ x ∈ s, ∑ y ∈ s,
      ((orthonormalSphericalGegenbauer n k).eval ⟪x, y⟫) ^ 2 := by
  classical
  let us : EuclideanSpace ℝ (Fin n) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun x ↦
    if hx : x ∈ s then ⟨x, mem_sphere_zero_iff_norm.mpr (hs x hx)⟩
    else ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  set dk : ℝ := (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ k) : ℝ)
  have hdk : 0 < dk := by
    have hp := eval_one_orthonormalSphericalGegenbauer_pos hn k
    rw [eval_one_orthonormalSphericalGegenbauer hn] at hp; exact Real.sqrt_pos.mp hp
  obtain ⟨bk⟩ : Nonempty (OrthonormalBasis
    (Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin n) k))) ℝ
    (MvPolynomial.sphericalHarmonicLpSubmodule (Fin n) k)) := ⟨stdOrthonormalBasis ℝ _⟩
  let Y (a) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
    ((MvPolynomial.sphericalHarmonicEquivLp k).symm (bk a) : C(_, ℝ)) (us x)
  refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hdk)
  have hterm : ∀ x ∈ s, ∀ y ∈ s,
      ((orthonormalSphericalGegenbauer n k).eval ⟪x, y⟫) ^ 2 * dk =
        (∑ a, Y a x * Y a y) * (∑ b, Y b x * Y b y) := fun x hx y hy ↦ by
    have hxy : ⟪x, y⟫ = ⟪(us x).val, (us y).val⟫ := by simp [us, hx, hy]
    have hZk := zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hn k (us y) (us x)
    rw [MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis k bk (us y) (us x)] at hZk
    rw [eval_orthonormalSphericalGegenbauer, hxy, mul_pow, Real.sq_sqrt hdk.le]
    calc dk * (sphericalGegenbauerPoly ℝ n k).eval ⟪(us x).val, (us y).val⟫ ^ 2 * dk
        = (dk * (sphericalGegenbauerPoly ℝ n k).eval ⟪(us x).val, (us y).val⟫) *
            (dk * (sphericalGegenbauerPoly ℝ n k).eval ⟪(us x).val, (us y).val⟫) := by ring
      _ = _ := by rw [← hZk]
  have hrew : (∑ x ∈ s, ∑ y ∈ s, ((orthonormalSphericalGegenbauer n k).eval ⟪x, y⟫) ^ 2) * dk =
      ∑ a, ∑ b, (∑ x ∈ s, Y a x * Y b x) ^ 2 := by
    rw [sum_mul]; simp_rw [sum_mul]
    rw [sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ hterm x hx y hy, sum_prod_sum_eq_sum_sq]
  have hdiag : ∑ a, (∑ x ∈ s, Y a x ^ 2) ^ 2 ≤ ∑ a, ∑ b, (∑ x ∈ s, Y a x * Y b x) ^ 2 :=
    sum_le_sum fun a _ ↦ by
      simp_rw [sq (Y a _)]
      exact single_le_sum (f := fun b ↦ (∑ x ∈ s, Y a x * Y b x) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ a)
  have hcs : (∑ a, ∑ x ∈ s, Y a x ^ 2) ^ 2 ≤ dk * ∑ a, (∑ x ∈ s, Y a x ^ 2) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun a ↦ ∑ x ∈ s, Y a x ^ 2) 1
    have hcard : (∑ _a : Fin (Module.finrank ℝ
        (MvPolynomial.sphericalHarmonicLpSubmodule (Fin n) k)), (1 : ℝ) ^ 2) = dk := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      simp [MvPolynomial.finrank_sphericalHarmonicLpSubmodule, dk]
    simp only [Pi.one_apply, mul_one] at h; rw [hcard, mul_comm] at h; exact h
  have htrace : ∑ a, ∑ x ∈ s, Y a x ^ 2 = (s.card : ℝ) * dk := by
    rw [sum_comm]
    have hself : ∀ x ∈ s, ∑ a, Y a x ^ 2 = dk := fun x _ ↦ by
      simp_rw [sq]
      have hZ := zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hn k (us x) (us x)
      rw [MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis k bk (us x) (us x),
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (us x), one_pow,
        eval_one_sphericalGegenbauerPoly ℝ hn, mul_one] at hZ
      exact hZ
    rw [sum_congr rfl hself, sum_const, nsmul_eq_mul]
  rw [htrace] at hcs
  calc (s.card : ℝ) ^ 2 * dk ^ 2 = ((s.card : ℝ) * dk) ^ 2 := by ring
    _ ≤ dk * ∑ a, (∑ x ∈ s, Y a x ^ 2) ^ 2 := hcs
    _ ≤ dk * ∑ a, ∑ b, (∑ x ∈ s, Y a x * Y b x) ^ 2 := mul_le_mul_of_nonneg_left hdiag hdk.le
    _ = (∑ x ∈ s, ∑ y ∈ s, ((orthonormalSphericalGegenbauer n k).eval ⟪x, y⟫) ^ 2) * dk ^ 2 := by
        rw [← hrew]; ring

end ProductKernelPositivity

section GeneralDelsarteBound

/-- **Delsarte's Linear Programming Upper Bound for Spherical Codes**: in dimension `2 ≤ n`, let
`C ⊆ S^{n-1}` be a finite spherical code whose distinct points have inner product `≤ c₀`. If
`F = ∑_{j=0}^d f_j P_j^{(n)}` has `f_0 > 0`, `f_j ≥ 0` (`0 ≤ j ≤ d`), and `F(t) ≤ 0` on
`[-1, c₀]`, then `(C.ncard : ℝ) ≤ F.eval 1 / f 0`. -/
theorem delsarte_spherical_code_ncard_le {n : ℕ} (hn : 2 ≤ n) {c₀ : ℝ} {d : ℕ} {f : ℕ → ℝ}
    (hf0 : 0 < f 0) (hf_nonneg : ∀ j ∈ range (d + 1), 0 ≤ f j)
    (hF_le : ∀ t ∈ Set.Icc (-1 : ℝ) c₀,
      (∑ j ∈ range (d + 1), C (f j) * sphericalGegenbauerPoly ℝ n j).eval t ≤ 0)
    {C_set : Set (EuclideanSpace ℝ (Fin n))} (hfin : C_set.Finite)
    (hunit : ∀ x ∈ C_set, ‖x‖ = 1) (hpair : C_set.Pairwise fun x y ↦ ⟪x, y⟫ ≤ c₀) :
    (C_set.ncard : ℝ) ≤
      (∑ j ∈ range (d + 1), C (f j) * sphericalGegenbauerPoly ℝ n j).eval 1 / f 0 := by
  classical
  set F : ℝ[X] := ∑ j ∈ range (d + 1), C (f j) * sphericalGegenbauerPoly ℝ n j
  let s : Finset (EuclideanSpace ℝ (Fin n)) := hfin.toFinset
  rw [Set.ncard_eq_toFinset_card C_set hfin]
  have hF1_ge : f 0 ≤ F.eval 1 := by
    dsimp only [F]
    rw [eval_finsetSum, sum_range_succ' (fun j ↦ (C (f j) * sphericalGegenbauerPoly ℝ n j).eval 1)]
    simp only [sphericalGegenbauerPoly_zero, mul_one, eval_C]
    have hrest : 0 ≤ ∑ k ∈ range d, (C (f (k + 1)) * sphericalGegenbauerPoly ℝ n (k + 1)).eval 1 :=
      sum_nonneg fun k hk ↦ by
        rw [eval_mul, eval_C, eval_one_sphericalGegenbauerPoly ℝ hn, mul_one]
        exact hf_nonneg (k + 1) (mem_range.mpr (by have := mem_range.mp hk; omega))
    linarith
  rcases eq_or_ne s.card 0 with hcard0 | hcard_ne
  · rw [hcard0, Nat.cast_zero]; exact div_nonneg (hf0.le.trans hF1_ge) hf0.le
  · have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard_ne)
    have hupper : ∑ x ∈ s, ∑ y ∈ s, F.eval ⟪x, y⟫ ≤ (s.card : ℝ) * F.eval 1 := by
      refine (sum_le_sum fun x hx ↦ ?_).trans_eq (by rw [sum_const, nsmul_eq_mul])
      rw [← add_sum_erase _ _ hx]
      have hself : ⟪x, x⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hunit x (hfin.mem_toFinset.mp hx), one_pow]
      have hoff : ∑ y ∈ s.erase x, F.eval ⟪x, y⟫ ≤ 0 := sum_nonpos fun y hy ↦ by
        have hy_mem : y ∈ C_set := hfin.mem_toFinset.mp (mem_of_mem_erase hy)
        have hx_mem : x ∈ C_set := hfin.mem_toFinset.mp hx
        have hcs : -1 ≤ ⟪x, y⟫ := by
          have h := abs_real_inner_le_norm x y
          rw [hunit x hx_mem, hunit y hy_mem, mul_one] at h; exact (abs_le.mp h).1
        exact hF_le ⟪x, y⟫ ⟨hcs, hpair hx_mem hy_mem (ne_of_mem_erase hy).symm⟩
      rw [hself]; linarith
    have hlower : f 0 * (s.card : ℝ) ^ 2 ≤ ∑ x ∈ s, ∑ y ∈ s, F.eval ⟪x, y⟫ := by
      have hexp : ∑ x ∈ s, ∑ y ∈ s, F.eval ⟪x, y⟫ =
          ∑ j ∈ range (d + 1), f j *
            ∑ x ∈ s, ∑ y ∈ s, (sphericalGegenbauerPoly ℝ n j).eval ⟪x, y⟫ := by
        dsimp only [F]; simp_rw [eval_finsetSum, eval_mul, eval_C]
        simp_rw [sum_comm (s := s) (t := range (d + 1))]
        exact sum_congr rfl fun j _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by rw [mul_sum]
      rw [hexp, sum_range_succ' (fun j ↦ f j * ∑ x ∈ s, ∑ y ∈ s,
        (sphericalGegenbauerPoly ℝ n j).eval ⟪x, y⟫)]
      have h0_eq : f 0 * ∑ x ∈ s, ∑ y ∈ s, (sphericalGegenbauerPoly ℝ n 0).eval ⟪x, y⟫ =
          f 0 * (s.card : ℝ) ^ 2 := by simp [sq]
      have hrest : 0 ≤ ∑ k ∈ range d, f (k + 1) * ∑ x ∈ s, ∑ y ∈ s,
          (sphericalGegenbauerPoly ℝ n (k + 1)).eval ⟪x, y⟫ :=
        sum_nonneg fun k hk ↦ mul_nonneg
          (hf_nonneg (k + 1) (mem_range.mpr (by have := mem_range.mp hk; omega))) <| by
            have hpsd := sum_sphericalGegenbauerPoly_nonneg
              (E := EuclideanSpace ℝ (Fin n)) (by simpa [finrank_euclideanSpace_fin] using hn)
              (k + 1) s (fun _ ↦ 1) id (fun x hx ↦ hunit x (hfin.mem_toFinset.mp hx))
            simpa [finrank_euclideanSpace_fin] using hpsd
      linarith
    rw [le_div_iff₀ hf0]; nlinarith

/-- **Rankin's Orthoplex Bound (`c₀ = 0`)**: in dimension `2 ≤ n`, any finite spherical code in
`EuclideanSpace ℝ (Fin n)` with pairwise nonpositive inner products has cardinality at most
`2 * n`. -/
theorem spherical_code_ncard_le_two_mul_of_inner_nonpos {n : ℕ} (hn : 2 ≤ n)
    {C_set : Set (EuclideanSpace ℝ (Fin n))} (hfin : C_set.Finite)
    (hunit : ∀ x ∈ C_set, ‖x‖ = 1) (hpair : C_set.Pairwise fun x y ↦ ⟪x, y⟫ ≤ 0) :
    C_set.ncard ≤ 2 * n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let f : ℕ → ℝ := fun j ↦
    if j = 0 then (n : ℝ)⁻¹ else if j = 1 then 1 else if j = 2 then ((n : ℝ) - 1) / (n : ℝ) else 0
  have hF_eq : ∑ j ∈ range (2 + 1), C (f j) * sphericalGegenbauerPoly ℝ n j = X * (X + 1) := by
    rw [sum_range_succ, sum_range_succ, range_one, sum_singleton]
    simp only [f, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      sphericalGegenbauerPoly_zero, sphericalGegenbauerPoly_one, sphericalGegenbauerPoly_two,
      mul_one]
    have hne1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hne2 : (n : ℝ) ≠ 0 := by linarith
    have h1 : C (((n : ℝ) - 1) / (n : ℝ)) * ((C (n : ℝ) * X ^ 2 - 1) * C (((n : ℝ) - 1)⁻¹)) =
        X ^ 2 - C ((n : ℝ)⁻¹) := by
      have ha : (((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ) - 1)⁻¹ * (n : ℝ) = 1 := by
        field_simp [hne1, hne2]
      have hb : (((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ) - 1)⁻¹ = (n : ℝ)⁻¹ := by
        field_simp [hne1, hne2]
      exact (show _ = C ((((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ) - 1)⁻¹ * (n : ℝ)) * X ^ 2 -
        C ((((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ) - 1)⁻¹) by simp only [map_mul]; ring).trans
        (by rw [ha, hb, map_one, one_mul])
    rw [h1, map_one, one_mul]; ring
  have hbd := delsarte_spherical_code_ncard_le hn (c₀ := 0) (d := 2) (f := f)
    (by dsimp [f]; positivity)
    (fun j hj ↦ by
      have := mem_range.mp hj; rcases j with _ | _ | _ | _ <;> try omega
      · simp [f]
      · simp [f]
      · dsimp [f]; exact div_nonneg (by linarith) (by linarith))
    (fun t ht ↦ by
      rw [hF_eq]; simp only [eval_mul, eval_add, eval_X, eval_one]; nlinarith [ht.1, ht.2])
    hfin hunit hpair
  rw [hF_eq] at hbd; simp only [f, ↓reduceIte, eval_mul, eval_add, eval_X] at hbd
  have hcast : (C_set.ncard : ℝ) ≤ (2 * n : ℕ) := by
    push_cast
    rwa [eval_one, div_inv_eq_mul, show (1 : ℝ) * (1 + 1) * (n : ℝ) = 2 * (n : ℝ) by ring] at hbd
  exact_mod_cast hcast

/-- **Sharp Cross-Polytope Witness**: in every dimension `n : ℕ`, the cross-polytope `{±e_i}` of
cardinality `2 * n` consists of unit vectors with pairwise nonpositive inner products, showing
that `spherical_code_ncard_le_two_mul_of_inner_nonpos` is non-vacuous and sharp. -/
theorem exists_spherical_code_ncard_eq_two_mul (n : ℕ) :
    ∃ C_set : Set (EuclideanSpace ℝ (Fin n)),
      C_set.Finite ∧ (∀ x ∈ C_set, ‖x‖ = 1) ∧
      C_set.Pairwise (fun x y ↦ ⟪x, y⟫ ≤ 0) ∧ C_set.ncard = 2 * n := by
  have he := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)
  let g : Bool × Fin n → EuclideanSpace ℝ (Fin n) := fun p ↦
    if p.1 then EuclideanSpace.single p.2 1 else -EuclideanSpace.single p.2 1
  have hg_inj : Function.Injective g := by
    rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ heq
    have hin := congrArg (fun v ↦ ⟪EuclideanSpace.single i₁ (1 : ℝ), v⟫) heq
    by_cases hij : i₁ = i₂
    · subst hij; cases b₁ <;> cases b₂ <;> simp [g, he.1 i₁] at hin ⊢ <;> norm_num at hin
    · exfalso; cases b₁ <;> cases b₂ <;> simp [g, he.1 i₁, he.2 hij] at hin
  refine ⟨Set.range g, Set.finite_range g, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨b, i⟩, rfl⟩; cases b <;> simp [g, he.1 i]
  · rintro _ ⟨⟨b₁, i₁⟩, rfl⟩ _ ⟨⟨b₂, i₂⟩, rfl⟩ hne
    by_cases hij : i₁ = i₂
    · subst hij
      have hb : b₁ ≠ b₂ := fun h ↦ hne (by rw [h])
      cases b₁ <;> cases b₂ <;> first | exact absurd rfl hb | simp [g, he.1 i₁]
    · cases b₁ <;> cases b₂ <;> simp [g, he.2 hij]
  · rw [Set.ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]

end GeneralDelsarteBound

section KabatyanskiiLevenshtein

/-- **Parametric Kabatyanskii–Levenshtein Degree-`k` Bound**: in dimension `4 ≤ n`, if `1 ≤ k`,
`c₀ ≤ sphericalGegenbauerLargestRoot n k`, and `sphericalGegenbauerLargestRoot n (k + 1) ≤ 2 / 3`,
then every finite spherical code `C ⊆ S^{n-1}` with maximum inner product `≤ c₀` satisfies
`(C.ncard : ℝ) ≤ 6 * ((n + k).choose (k + 1) : ℝ)`. -/
theorem kabatyanskii_levenshtein_ncard_le_of_root_bounds {n : ℕ} (hn : 4 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    {c₀ : ℝ} (hc₀ : c₀ ≤ sphericalGegenbauerLargestRoot n k)
    (hhi : sphericalGegenbauerLargestRoot n (k + 1) ≤ 2 / 3)
    {C_set : Set (EuclideanSpace ℝ (Fin n))} (hfin : C_set.Finite)
    (hunit : ∀ x ∈ C_set, ‖x‖ = 1) (hpair : C_set.Pairwise fun x y ↦ ⟪x, y⟫ ≤ c₀) :
    (C_set.ncard : ℝ) ≤ 6 * ((n + k).choose (k + 1) : ℝ) := by
  classical
  let s_fin : Finset (EuclideanSpace ℝ (Fin n)) := hfin.toFinset
  rw [Set.ncard_eq_toFinset_card C_set hfin]
  rcases eq_or_ne s_fin.card 0 with h0 | hne0
  · rw [h0, Nat.cast_zero]; positivity
  · have hcard_pos : (0 : ℝ) < s_fin.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne0)
    have hn2 : 2 ≤ n := by omega
    have hn3 : 3 ≤ n := by omega
    set u_k := sphericalGegenbauerLargestRoot n k
    set u_k1 := sphericalGegenbauerLargestRoot n (k + 1)
    have hu_lt : u_k < u_k1 := strictMono_sphericalGegenbauerLargestRoot hn2 (Nat.lt_succ_self k)
    let g_sum : ℝ[X] := sphericalGegenbauerPoly ℝ n (k + 1) + sphericalGegenbauerPoly ℝ n k
    have hg_lo : g_sum.eval u_k < 0 := by
      dsimp only [g_sum, u_k]
      rw [eval_add, eval_sphericalGegenbauerLargestRoot hn2 hk, add_zero]
      exact eval_succ_neg_at_largestRoot hn2 hk
    have hg_hi : 0 < g_sum.eval u_k1 := by
      dsimp only [g_sum, u_k1]
      rw [eval_add, eval_sphericalGegenbauerLargestRoot hn2 (by omega : 1 ≤ k + 1), zero_add]
      exact eval_sphericalGegenbauerPoly_pos_of_gt_largestRoot hn2 k hu_lt
    obtain ⟨s, hs_mem, hs_zero⟩ := intermediate_value_Ioo hu_lt.le g_sum.continuous.continuousOn
      ⟨hg_lo, hg_hi⟩
    dsimp only [g_sum] at hs_zero; rw [eval_add] at hs_zero
    set lam : ℝ := (sphericalGegenbauerPoly ℝ n k).eval s
    have hlam_pos : 0 < lam := eval_sphericalGegenbauerPoly_pos_of_gt_largestRoot hn2 k hs_mem.1
    have hPk1_s : (sphericalGegenbauerPoly ℝ n (k + 1)).eval s = -lam := by linarith
    set dk : ℝ := (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ k) : ℝ)
    set dk1 : ℝ := (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ (k + 1)) : ℝ)
    have hdk_pos : 0 < Real.sqrt dk := by
      have h := eval_one_orthonormalSphericalGegenbauer_pos hn2 k
      rwa [eval_one_orthonormalSphericalGegenbauer hn2] at h
    have hdk1_pos : 0 < Real.sqrt dk1 := by
      have h := eval_one_orthonormalSphericalGegenbauer_pos hn2 (k + 1)
      rwa [eval_one_orthonormalSphericalGegenbauer hn2] at h
    have hqk_s : (orthonormalSphericalGegenbauer n k).eval s = Real.sqrt dk * lam :=
      eval_orthonormalSphericalGegenbauer n k s
    have hqk1_s : (orthonormalSphericalGegenbauer n (k + 1)).eval s = -(Real.sqrt dk1 * lam) := by
      rw [eval_orthonormalSphericalGegenbauer, hPk1_s]; ring
    have hqj_pos : ∀ j ∈ range (k + 1), 0 ≤ (orthonormalSphericalGegenbauer n j).eval s :=
      fun j hj ↦ by
        have hr_le : sphericalGegenbauerLargestRoot n j ≤ u_k :=
          (strictMono_sphericalGegenbauerLargestRoot hn2).monotone
            (Nat.lt_succ_iff.mp (mem_range.mp hj))
        rw [eval_orthonormalSphericalGegenbauer]
        exact mul_nonneg (Real.sqrt_nonneg _)
          (eval_sphericalGegenbauerPoly_pos_of_gt_largestRoot hn2 j
            (lt_of_le_of_lt hr_le hs_mem.1)).le
    let K_poly : ℝ[X] := ∑ j ∈ range (k + 1),
      C ((orthonormalSphericalGegenbauer n j).eval s) * orthonormalSphericalGegenbauer n j
    let F_poly : ℝ[X] := (X - C s) * K_poly ^ 2
    set b1 : ℝ := sphericalGegenbauerRecB n (k + 1)
    have hb1_pos : 0 < b1 := sphericalGegenbauerRecB_pos hn3 (by omega)
    have h1_sub_s : 1 / 3 ≤ 1 - s := by linarith [hs_mem.2, hhi]
    have h1_sub_pos : 0 < 1 - s := by linarith
    have hCD1 : (1 - s) * K_poly.eval 1 = 2 * b1 * lam * Real.sqrt dk * Real.sqrt dk1 := by
      have h := congrArg (eval 1) (christoffelDarboux_orthonormalSphericalGegenbauer hn3 k s)
      simp only [eval_mul, eval_sub, eval_X, eval_C,
        eval_one_orthonormalSphericalGegenbauer hn2] at h
      change (1 - s) * K_poly.eval 1 = _ at h; rw [hqk_s, hqk1_s] at h; linear_combination h
    have hF1 : F_poly.eval 1 =
        4 * b1 ^ 2 * lam ^ 2 * (Real.sqrt dk) ^ 2 * (Real.sqrt dk1) ^ 2 / (1 - s) := by
      dsimp only [F_poly]
      rw [eval_mul, eval_sub, eval_X, eval_C, eval_pow, eq_div_iff h1_sub_pos.ne']
      calc (1 - s) * K_poly.eval 1 ^ 2 * (1 - s) = ((1 - s) * K_poly.eval 1) ^ 2 := by ring
        _ = _ := by rw [hCD1]; ring
    have hupper : ∑ x ∈ s_fin, ∑ y ∈ s_fin, F_poly.eval ⟪x, y⟫ ≤
        (s_fin.card : ℝ) * F_poly.eval 1 := by
      refine (sum_le_sum fun x hx ↦ ?_).trans_eq (by rw [sum_const, nsmul_eq_mul])
      rw [← add_sum_erase _ _ hx]
      have hself : ⟪x, x⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hunit x (hfin.mem_toFinset.mp hx), one_pow]
      have hoff : ∑ y ∈ s_fin.erase x, F_poly.eval ⟪x, y⟫ ≤ 0 := sum_nonpos fun y hy ↦ by
        have hle_s : ⟪x, y⟫ ≤ s :=
          (hpair (hfin.mem_toFinset.mp hx) (hfin.mem_toFinset.mp (mem_of_mem_erase hy))
            (ne_of_mem_erase hy).symm).trans (hc₀.trans hs_mem.1.le)
        dsimp only [F_poly]; rw [eval_mul, eval_sub, eval_X, eval_C, eval_pow]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_s) (sq_nonneg _)
      rw [hself]; linarith
    have hF_expand : F_poly =
        ∑ j ∈ range (k + 1),
          C (b1 * Real.sqrt dk * lam * (orthonormalSphericalGegenbauer n j).eval s) *
            (orthonormalSphericalGegenbauer n (k + 1) * orthonormalSphericalGegenbauer n j) +
        ∑ j ∈ range (k + 1),
          C (b1 * Real.sqrt dk1 * lam * (orthonormalSphericalGegenbauer n j).eval s) *
            (orthonormalSphericalGegenbauer n k * orthonormalSphericalGegenbauer n j) := by
      have hcd := christoffelDarboux_orthonormalSphericalGegenbauer hn3 k s
      change (X - C s) * K_poly = _ at hcd
      rw [show F_poly = ((X - C s) * K_poly) * K_poly by dsimp [F_poly]; ring, hcd, hqk_s, hqk1_s]
      dsimp only [K_poly]; rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ by simp only [map_mul, map_neg]; ring
    have hlower : b1 * lam ^ 2 * Real.sqrt dk * Real.sqrt dk1 * (s_fin.card : ℝ) ^ 2 ≤
        ∑ x ∈ s_fin, ∑ y ∈ s_fin, F_poly.eval ⟪x, y⟫ := by
      have hs_unit : ∀ x ∈ s_fin, ‖x‖ = 1 := fun x hx ↦ hunit x (hfin.mem_toFinset.mp hx)
      rw [hF_expand]; simp_rw [eval_add, eval_finsetSum, eval_mul, eval_C, sum_add_distrib]
      have hsum1 : 0 ≤ ∑ x ∈ s_fin, ∑ y ∈ s_fin, ∑ j ∈ range (k + 1),
          b1 * Real.sqrt dk * lam * (orthonormalSphericalGegenbauer n j).eval s *
            ((orthonormalSphericalGegenbauer n (k + 1)).eval ⟪x, y⟫ *
              (orthonormalSphericalGegenbauer n j).eval ⟪x, y⟫) := by
        simp_rw [sum_comm (s := s_fin) (t := range (k + 1))]
        refine sum_nonneg fun j hj ↦ ?_; simp_rw [← mul_sum]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb1_pos.le hdk_pos.le) hlam_pos.le)
          (hqj_pos j hj))
          (sum_orthonormalSphericalGegenbauer_mul_nonneg hn2 (k + 1) j s_fin hs_unit)
      have hsum2 : b1 * lam ^ 2 * Real.sqrt dk * Real.sqrt dk1 * (s_fin.card : ℝ) ^ 2 ≤
          ∑ x ∈ s_fin, ∑ y ∈ s_fin, ∑ j ∈ range (k + 1),
            b1 * Real.sqrt dk1 * lam * (orthonormalSphericalGegenbauer n j).eval s *
              ((orthonormalSphericalGegenbauer n k).eval ⟪x, y⟫ *
                (orthonormalSphericalGegenbauer n j).eval ⟪x, y⟫) := by
        simp_rw [sum_comm (s := s_fin) (t := range (k + 1)), ← mul_sum]
        rw [sum_range_succ]
        have hrest : 0 ≤ ∑ j ∈ range k,
            b1 * Real.sqrt dk1 * lam * (orthonormalSphericalGegenbauer n j).eval s *
              ∑ x ∈ s_fin, ∑ y ∈ s_fin,
                (orthonormalSphericalGegenbauer n k).eval ⟪x, y⟫ *
                  (orthonormalSphericalGegenbauer n j).eval ⟪x, y⟫ :=
          sum_nonneg fun j hj ↦ mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg hb1_pos.le hdk1_pos.le) hlam_pos.le)
              (hqj_pos j (mem_range.mpr (by have := mem_range.mp hj; omega))))
            (sum_orthonormalSphericalGegenbauer_mul_nonneg hn2 k j s_fin hs_unit)
        have htop : b1 * lam ^ 2 * Real.sqrt dk * Real.sqrt dk1 * (s_fin.card : ℝ) ^ 2 ≤
            b1 * Real.sqrt dk1 * lam * (orthonormalSphericalGegenbauer n k).eval s *
              ∑ x ∈ s_fin, ∑ y ∈ s_fin,
                (orthonormalSphericalGegenbauer n k).eval ⟪x, y⟫ *
                  (orthonormalSphericalGegenbauer n k).eval ⟪x, y⟫ := by
          rw [hqk_s]; simp_rw [← sq ((orthonormalSphericalGegenbauer n k).eval _)]
          exact (show b1 * lam ^ 2 * Real.sqrt dk * Real.sqrt dk1 * (s_fin.card : ℝ) ^ 2 =
            (b1 * Real.sqrt dk1 * lam * (Real.sqrt dk * lam)) * (s_fin.card : ℝ) ^ 2 by
              ring).trans_le (mul_le_mul_of_nonneg_left
                (card_sq_le_sum_orthonormalSphericalGegenbauer_sq hn2 k s_fin hs_unit)
                (by positivity))
        linarith
      linarith
    have hcomb := hlower.trans hupper; rw [hF1] at hcomb
    set α : ℝ := b1 * lam ^ 2 * Real.sqrt dk * Real.sqrt dk1
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hcard_le : (s_fin.card : ℝ) ≤ 4 * b1 * Real.sqrt dk * Real.sqrt dk1 / (1 - s) := by
      have hrew1 : b1 * lam ^ 2 * Real.sqrt dk * Real.sqrt dk1 * (s_fin.card : ℝ) ^ 2 =
          (s_fin.card : ℝ) * (α * (s_fin.card : ℝ)) := by dsimp [α]; ring
      have hrew2 : (s_fin.card : ℝ) *
          (4 * b1 ^ 2 * lam ^ 2 * Real.sqrt dk ^ 2 * Real.sqrt dk1 ^ 2 / (1 - s)) =
          (s_fin.card : ℝ) * (α * (4 * b1 * Real.sqrt dk * Real.sqrt dk1 / (1 - s))) := by
        dsimp [α]; field_simp [h1_sub_pos.ne']
      rw [hrew1, hrew2] at hcomb
      exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hcomb hcard_pos) hα_pos
    have hfrac_le : 4 * b1 / (1 - s) ≤ 6 :=
      (div_le_iff₀ h1_sub_pos).mpr (by linarith [sphericalGegenbauerRecB_le_half hn (k + 1)])
    have hdim_le := harmonicDim_le_choose hn2 k
    have hsqrt_le : Real.sqrt dk * Real.sqrt dk1 ≤ ((n + k).choose (k + 1) : ℝ) :=
      (mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr hdim_le.1))
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr hdim_le.2))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg _))
    exact (hcard_le.trans_eq (by ring)).trans
      (mul_le_mul hfrac_le hsqrt_le (by positivity) (by norm_num))

private lemma five_elevenths_lt_largestRoot_of_large {n : ℕ} (hn : 3 * 10 ^ 10 ≤ n) :
    (5 / 11 : ℝ) < sphericalGegenbauerLargestRoot n ((10 * n) / 163) := by
  set k : ℕ := (10 * n) / 163; set m : ℕ := 50000
  have hkm : m + 2 ≤ k := by dsimp [k, m]; omega
  have hk1 : 1 ≤ k := by omega
  let v : Fin k → ℝ := fun i ↦ if k - m ≤ i.val then 1 else 0
  have hv_sq : ∑ i : Fin k, v i ^ 2 = (m : ℝ) := by
    have hsq : ∀ i : Fin k, v i ^ 2 = if k - m ≤ i.val then 1 else 0 := fun i ↦ by
      dsimp [v]; split_ifs <;> norm_num
    simp_rw [hsq]; rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    have hbij : (univ.filter (fun i : Fin k ↦ k - m ≤ i.val)).image Fin.val =
        Finset.Ico (k - m) k := by
      ext a; simp only [mem_image, mem_filter, mem_univ, true_and, Finset.mem_Ico]
      exact ⟨fun ⟨x, hx, hxa⟩ ↦ ⟨hxa ▸ hx, hxa ▸ x.isLt⟩, fun ha ↦ ⟨⟨a, ha.2⟩, ha.1, rfl⟩⟩
    rw [← card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico,
      show k - (k - m) = m by omega]
  have hb_lo : ∀ j : ℕ, k - m ≤ j → j < k - 1 →
      (22728 / 100000 : ℝ) ≤ sphericalGegenbauerRecB n (j + 1) := fun j hj_lo _ ↦ by
    rw [sphericalGegenbauerRecB_of_pos n (by omega),
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 22728 / 100000)]
    apply Real.sqrt_le_sqrt
    set x : ℝ := ((j + 1 : ℕ) : ℝ); set x₀ : ℝ := (10 / 163 : ℝ) * (n : ℝ) - 50000
    have hnR : (3 * 10 ^ 10 : ℝ) ≤ n := by exact_mod_cast hn
    have hx0_pos : 0 < x₀ := by dsimp [x₀]; linarith
    have hx_ge : x₀ ≤ x := by
      have hnat : 10 * n ≤ 163 * (j + 1 + 50000) := by dsimp [k, m] at hj_lo ⊢; omega
      have hreal : 10 * (n : ℝ) ≤ 163 * ((j : ℝ) + 1 + 50000) := by exact_mod_cast hnat
      dsimp only [x, x₀]; push_cast; linarith
    have hden_x : 0 < (2 * x + (n : ℝ) - 4) * (2 * x + (n : ℝ) - 2) :=
      mul_pos (by linarith) (by linarith)
    have hden_x0 : 0 < (2 * x₀ + (n : ℝ) - 4) * (2 * x₀ + (n : ℝ) - 2) :=
      mul_pos (by linarith) (by linarith)
    have hmono : x₀ * (x₀ + (n : ℝ) - 3) / ((2 * x₀ + (n : ℝ) - 4) * (2 * x₀ + (n : ℝ) - 2)) ≤
        x * (x + (n : ℝ) - 3) / ((2 * x + (n : ℝ) - 4) * (2 * x + (n : ℝ) - 2)) := by
      rw [div_le_div_iff₀ hden_x0 hden_x]
      have hdiff : x * (x + (n : ℝ) - 3) * ((2 * x₀ + (n : ℝ) - 4) * (2 * x₀ + (n : ℝ) - 2)) -
          x₀ * (x₀ + (n : ℝ) - 3) * ((2 * x + (n : ℝ) - 4) * (2 * x + (n : ℝ) - 2)) =
          ((n : ℝ) - 4) * ((n : ℝ) - 2) * (x - x₀) * (x + x₀ + (n : ℝ) - 3) := by ring
      have hnn : 0 ≤ ((n : ℝ) - 4) * ((n : ℝ) - 2) * (x - x₀) * (x + x₀ + (n : ℝ) - 3) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
      linarith
    refine le_trans ((le_div_iff₀ hden_x0).mpr ?_) hmono
    set t : ℝ := (n : ℝ) - 3 * 10 ^ 10
    have ht : 0 ≤ t := by dsimp [t]; linarith
    have hquad : x₀ * (x₀ + (n : ℝ) - 3) -
        (22728 / 100000 : ℝ) ^ 2 * ((2 * x₀ + (n : ℝ) - 4) * (2 * x₀ + (n : ℝ) - 2)) =
        (13370591 / 4151406250000 : ℝ) * t ^ 2 + (308674363088372847 / 2075703125000 : ℝ) * t +
          (810867264981673579124960111 / 518925781250 : ℝ) := by dsimp [x₀, t]; ring
    linarith [show (0 : ℝ) ≤ (13370591 / 4151406250000 : ℝ) * t ^ 2 +
      (308674363088372847 / 2075703125000 : ℝ) * t +
      (810867264981673579124960111 / 518925781250 : ℝ) by positivity]
  have hnum_lo : 2 * ((m - 1 : ℕ) : ℝ) * (22728 / 100000 : ℝ) ≤
      2 * ∑ j : Fin (k - 1),
        sphericalGegenbauerRecB n (j.val + 1) * v ⟨j.val, by omega⟩ * v ⟨j.val + 1, by omega⟩ := by
    let S := univ.filter (fun j : Fin (k - 1) ↦ k - m ≤ j.val)
    have hnonneg : ∀ j ∈ univ, j ∉ S →
        0 ≤ sphericalGegenbauerRecB n (j.val + 1) * v ⟨j.val, by omega⟩ * v ⟨j.val + 1, by omega⟩ :=
      fun j _ _ ↦ by
        have hb := (sphericalGegenbauerRecB_pos (by omega : 3 ≤ n) (j := j.val + 1) (by omega)).le
        have hv1 : 0 ≤ v ⟨j.val, by omega⟩ := by dsimp [v]; split_ifs <;> norm_num
        have hv2 : 0 ≤ v ⟨j.val + 1, by omega⟩ := by dsimp [v]; split_ifs <;> norm_num
        positivity
    have hcard_S : S.card = m - 1 := by
      have hbij : S.image Fin.val = Finset.Ico (k - m) (k - 1) := by
        ext a; simp only [S, mem_image, mem_filter, mem_univ, true_and, Finset.mem_Ico]
        exact ⟨fun ⟨x, hx, hxa⟩ ↦ ⟨hxa ▸ hx, hxa ▸ x.isLt⟩, fun ha ↦ ⟨⟨a, ha.2⟩, ha.1, rfl⟩⟩
      rw [← card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico]; omega
    have hS : ((m - 1 : ℕ) : ℝ) * (22728 / 100000 : ℝ) ≤
        ∑ j ∈ S, sphericalGegenbauerRecB n (j.val + 1) * v ⟨j.val, by omega⟩ *
          v ⟨j.val + 1, by omega⟩ := by
      rw [← hcard_S, ← nsmul_eq_mul, ← sum_const]; refine sum_le_sum fun j hj ↦ ?_
      have hj1 : k - m ≤ j.val := (mem_filter.mp hj).2
      have hj2 : k - m ≤ j.val + 1 := by omega
      have hvj : v ⟨j.val, by omega⟩ = 1 := by dsimp only [v]; split_ifs; rfl
      have hvj1 : v ⟨j.val + 1, by omega⟩ = 1 := by dsimp only [v]; split_ifs; rfl
      rw [hvj, hvj1, mul_one, mul_one]; exact hb_lo j.val hj1 j.isLt
    linarith [sum_le_sum_of_subset_of_nonneg (subset_univ S) hnonneg]
  have hray := rayleigh_le_sphericalGegenbauerLargestRoot (by omega : 3 ≤ n) hk1 v
    (by rw [hv_sq]; dsimp [m]; norm_num)
  rw [hv_sq] at hray
  have hstrict : (5 / 11 : ℝ) < 2 * ((m - 1 : ℕ) : ℝ) * (22728 / 100000 : ℝ) / (m : ℝ) := by
    dsimp [m]; norm_num
  exact hstrict.trans_le ((div_le_div_of_nonneg_right hnum_lo (by dsimp [m]; norm_num)).trans hray)

private lemma log_kl_entropy_bound :
    Real.log (173 / 163 : ℝ) + (10 / 163 : ℝ) * Real.log (173 / 10 : ℝ) ≤
      (0.33822 : ℝ) * Real.log 2 := by
  have h1 : Real.log (173 / 163 : ℝ) ≤ 0.059543 := by
    have heq : (173 / 163 : ℝ) = 1 - (-10 / 163 : ℝ) := by norm_num
    have habs := Real.abs_log_sub_add_sum_range_le (x := (-10 / 163 : ℝ)) (by norm_num) 4
    rw [← heq, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, range_zero,
      sum_empty] at habs
    have hhi := (abs_le.mp habs).2; norm_num at hhi; linarith
  have h2 : Real.log (173 / 160 : ℝ) ≤ 0.078123 := by
    have heq : (173 / 160 : ℝ) = 1 - (-13 / 160 : ℝ) := by norm_num
    have habs := Real.abs_log_sub_add_sum_range_le (x := (-13 / 160 : ℝ)) (by norm_num) 4
    rw [← heq, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, range_zero,
      sum_empty] at habs
    have hhi := (abs_le.mp habs).2; norm_num at hhi; linarith
  have h173 : Real.log (173 / 10 : ℝ) = 4 * Real.log 2 + Real.log (173 / 160 : ℝ) := by
    rw [show (173 / 10 : ℝ) = (2 : ℝ) ^ 4 * (173 / 160 : ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; rfl
  rw [h173]; linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- **Kabatyanskii–Levenshtein Spherical Code Upper Bound (`c₀ = 5 / 11`, explicit threshold)**:
there exists `N₀ : ℕ` such that for every ambient dimension `n ≥ N₀` and every finite subset
`C ⊆ EuclideanSpace ℝ (Fin n)` of unit vectors whose pairwise inner products satisfy
`⟪x, y⟫_ℝ ≤ 5 / 11`, `(C.ncard : ℝ) ≤ (2 : ℝ) ^ ((0.33825 : ℝ) * (n : ℝ))`. -/
theorem exists_spherical_code_ncard_le_five_elevenths :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C_set : Set (EuclideanSpace ℝ (Fin n)),
      C_set.Finite → (∀ x ∈ C_set, ‖x‖ = 1) →
      C_set.Pairwise (fun x y ↦ ⟪x, y⟫ ≤ 5 / 11) →
      (C_set.ncard : ℝ) ≤ (2 : ℝ) ^ ((0.33825 : ℝ) * (n : ℝ)) := by
  refine ⟨3 * 10 ^ 10, fun n hn C_set hfin hunit hpair ↦ ?_⟩
  set k : ℕ := (10 * n) / 163; have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hroot_hi : sphericalGegenbauerLargestRoot n (k + 1) ≤ 2 / 3 := by
    have h := sphericalGegenbauerLargestRoot_le_two_mul_max (by omega : 3 ≤ n) (k := k + 1)
      (by omega) (M := 1 / 3) (by norm_num) fun j _ hjk ↦
        sphericalGegenbauerRecB_le_one_third (by omega) (by dsimp [k] at hjk; omega)
    linarith
  have hkl := kabatyanskii_levenshtein_ncard_le_of_root_bounds (by omega : 4 ≤ n) hk1
    (five_elevenths_lt_largestRoot_of_large hn).le hroot_hi hfin hunit hpair
  set ρ : ℝ := 10 / 163
  have hρ_pos : 0 < ρ := by dsimp [ρ]; norm_num
  have h1ρ_pos : 0 < 1 + ρ := by dsimp [ρ]; norm_num
  have hbinom : ((n + k).choose (k + 1) : ℝ) * ρ ^ (k + 1) ≤ (1 + ρ) ^ (n + k) := by
    rw [add_comm 1 ρ, add_pow ρ 1 (n + k)]
    rw [← show ρ ^ (k + 1) * (1 : ℝ) ^ (n + k - (k + 1)) * ((n + k).choose (k + 1) : ℝ) =
      ((n + k).choose (k + 1) : ℝ) * ρ ^ (k + 1) by rw [one_pow]; ring]
    exact single_le_sum (f := fun m ↦ ρ ^ m * (1 : ℝ) ^ (n + k - m) * ((n + k).choose m : ℝ))
      (fun _ _ ↦ by positivity) (mem_range.mpr (by omega))
  have hchoose_le : 6 * ((n + k).choose (k + 1) : ℝ) ≤
      (6 / ρ) * ((1 + ρ) ^ n * ((1 + ρ) / ρ) ^ k) :=
    (mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos hρ_pos (k + 1))).mpr hbinom)
      (by norm_num)).trans_eq (by
        rw [pow_add (1 + ρ) n k, pow_succ ρ k, div_pow (1 + ρ) ρ k]
        field_simp [hρ_pos.ne', (pow_pos hρ_pos k).ne'])
  have hk_le : (k : ℝ) ≤ ρ * (n : ℝ) := by
    dsimp only [ρ]; rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 163)]
    exact_mod_cast (show k * 163 ≤ 10 * n by dsimp [k]; omega)
  have hrpow_k : ((1 + ρ) / ρ) ^ k ≤ ((1 + ρ) / ρ) ^ (ρ * (n : ℝ)) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by dsimp [ρ]; norm_num) hk_le
  have hpref : 6 / ρ ≤ (2 : ℝ) ^ (7 : ℝ) := by dsimp [ρ]; norm_num
  have hexp_eq : (1 + ρ) ^ n * ((1 + ρ) / ρ) ^ (ρ * (n : ℝ)) =
      Real.exp ((n : ℝ) * (Real.log (1 + ρ) + ρ * Real.log ((1 + ρ) / ρ))) := by
    rw [← Real.rpow_natCast (1 + ρ) n, Real.rpow_def_of_pos h1ρ_pos,
      Real.rpow_def_of_pos (div_pos h1ρ_pos hρ_pos), ← Real.exp_add]; congr 1; ring
  have hexp_le : Real.exp ((n : ℝ) * (Real.log (1 + ρ) + ρ * Real.log ((1 + ρ) / ρ))) ≤
      (2 : ℝ) ^ ((0.33822 : ℝ) * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos two_pos]; apply Real.exp_le_exp.mpr
    rw [show (1 + ρ) / ρ = (173 / 10 : ℝ) by dsimp [ρ]; norm_num,
      show 1 + ρ = (173 / 163 : ℝ) by dsimp [ρ]; norm_num]
    exact (mul_le_mul_of_nonneg_left log_kl_entropy_bound (Nat.cast_nonneg n)).trans_eq (by ring)
  have hnR : (3 * 10 ^ 10 : ℝ) ≤ n := by exact_mod_cast hn
  calc (C_set.ncard : ℝ) ≤ 6 * ((n + k).choose (k + 1) : ℝ) := hkl
    _ ≤ (6 / ρ) * ((1 + ρ) ^ n * ((1 + ρ) / ρ) ^ k) := hchoose_le
    _ ≤ (2 : ℝ) ^ (7 : ℝ) * ((1 + ρ) ^ n * ((1 + ρ) / ρ) ^ (ρ * (n : ℝ))) :=
        mul_le_mul hpref (mul_le_mul_of_nonneg_left hrpow_k (by positivity))
          (by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ (7 : ℝ) * (2 : ℝ) ^ ((0.33822 : ℝ) * (n : ℝ)) := by
        rw [hexp_eq]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (2 : ℝ) ^ (7 + (0.33822 : ℝ) * (n : ℝ)) := (Real.rpow_add two_pos _ _).symm
    _ ≤ (2 : ℝ) ^ ((0.33825 : ℝ) * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Kabatyanskii–Levenshtein Spherical Code Upper Bound (`c₀ = 5 / 11`, filter form)**:
for every exponent `α ≥ 0.33825` (in particular `α = 0.33825` and `α = 0.3383`), eventually for
all sufficiently large dimensions `n`, every finite spherical code `C ⊆ S^{n-1}` with pairwise
inner products `≤ 5 / 11` has cardinality at most `2 ^ (α * n)`. -/
theorem eventually_spherical_code_ncard_le_five_elevenths {α : ℝ} (hα : (0.33825 : ℝ) ≤ α) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ C_set : Set (EuclideanSpace ℝ (Fin n)),
        C_set.Finite → (∀ x ∈ C_set, ‖x‖ = 1) →
        C_set.Pairwise (fun x y ↦ ⟪x, y⟫ ≤ 5 / 11) →
        (C_set.ncard : ℝ) ≤ (2 : ℝ) ^ (α * (n : ℝ)) := by
  obtain ⟨N₀, hN₀⟩ := exists_spherical_code_ncard_le_five_elevenths
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn C_set hfin hunit hpair ↦ ?_⟩
  exact (hN₀ n hn C_set hfin hunit hpair).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg n)))

end KabatyanskiiLevenshtein

end EuclideanGeometry

end
