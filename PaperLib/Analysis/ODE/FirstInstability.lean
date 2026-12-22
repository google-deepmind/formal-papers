/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.RouthHurwitz

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.ODE.Gronwall

/-!
# Indirect Lyapunov Stability and Linear Instability in Finite Dimension

General finite-dimensional indirect Lyapunov stability and Lyapunov first instability theorems for
autonomous ODEs `x' = f(x)` near equilibria `x₀` (`f x₀ = 0`), with spectral-shift hyperbolicity,
unstable eigenvalue criteria, and coupled 3D nonlinear witnesses:

1. **Spectral shifting and unstable eigenvalue criteria (`PaperLib.ContinuousLinearMap`,
   `PaperLib.Matrix`)**:
   `PaperLib.ContinuousLinearMap.exists_spectralShift_isSpectrallyHyperbolic`,
   `PaperLib.Matrix.exists_spectralShift_isSpectrallyHyperbolic`,
   `PaperLib.Matrix.exists_re_pos_of_trace_pos`,
   `PaperLib.Matrix.exists_pos_isRoot_charpoly_of_neg_one_pow_mul_det_neg`,
   `PaperLib.Matrix.exists_re_pos_of_fin_two_of_trace_pos_or_det_neg`, and
   `PaperLib.Matrix.exists_re_pos_of_fin_three_of_violation`.
2. **General finite-dimensional Indirect Lyapunov Theorem (`PaperLib.ODE`)**:
   `PaperLib.ODE.isLyapunovStable_of_hasFDerivAt_isHurwitzStable`,
   `PaperLib.ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable`, and
   `PaperLib.ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable`.
3. **General finite-dimensional Lyapunov First Instability Theorem (`PaperLib.ODE`)**:
   `PaperLib.ODE.not_isLyapunovStable_of_hasFDerivAt_fin_exists_re_pos` via shifted real
   block-diagonal similarity, the Chetaev–Lyapunov difference form, compact trapping, and
   exponential growth comparison, lifted to arbitrary `[FiniteDimensional ℝ E]` and
   `[Fintype ι] [DecidableEq ι]`, plus `ContDiffAt` forms and
   `PaperLib.ODE.not_isLyapunovStable_fin_three_of_contDiffAt_violation`.
4. **Coupled 3D nonlinear witnesses (private)**:
   internal non-vacuity and sharpness witnesses for coupled 3D asymptotic stability,
   complex-conjugate instability (`1 ± i, -1`), and Hopf-boundary violation.

## Main declarations

* `PaperLib.ContinuousLinearMap.exists_spectralShift_isSpectrallyHyperbolic`,
  `PaperLib.Matrix.exists_spectralShift_isSpectrallyHyperbolic`,
  `PaperLib.Matrix.exists_re_pos_of_trace_pos`,
  `PaperLib.Matrix.exists_pos_isRoot_charpoly_of_neg_one_pow_mul_det_neg`,
  `PaperLib.Matrix.exists_re_pos_of_fin_two_of_trace_pos_or_det_neg`,
  `PaperLib.Matrix.exists_re_pos_of_fin_three_of_violation`.
* `PaperLib.ODE.isLyapunovStable_of_hasFDerivAt_isHurwitzStable`,
  `PaperLib.ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable`,
  `PaperLib.ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable`.
* `PaperLib.ODE.exists_shifted_blockDiagonal_cle`,
  `PaperLib.ODE.not_isLyapunovStable_of_hasFDerivAt_fin_exists_re_pos`,
  `PaperLib.ODE.not_isLyapunovStable_of_hasFDerivAt_exists_re_pos`,
  `PaperLib.ODE.not_isLocallyAsymptoticallyStable_of_hasFDerivAt_exists_re_pos`,
  `PaperLib.ODE.not_isLyapunovStable_of_hasFDerivAt_matrix_exists_re_pos`,
  `PaperLib.ODE.not_isLyapunovStable_of_contDiffAt_exists_re_pos`,
  `PaperLib.ODE.not_isLocallyAsymptoticallyStable_of_contDiffAt_exists_re_pos`,
  `PaperLib.ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_re_pos`,
  `PaperLib.ODE.not_isLyapunovStable_fin_three_of_hasFDerivAt_violation`,
  `PaperLib.ODE.not_isLocallyAsymptoticallyStable_fin_three_of_hasFDerivAt_violation`,
  `PaperLib.ODE.not_isLyapunovStable_fin_three_of_contDiffAt_violation`,
  `PaperLib.ODE.not_isLocallyAsymptoticallyStable_fin_three_of_contDiffAt_violation`.

## References

* Hassnaa Akil, Nadia Idrissi Fatmi, *A mathematical model of Breast cancer (ER+) with excess
  estrogen: Mixed treatments using Ketogenic diet, endocrine therapy and Immunotherapy*,
  arXiv:2205.11974 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix Metric Polynomial Set Topology
open scoped NNReal

/-! ### 1. Spectral Shifting and Unstable Eigenvalue Criteria -/

namespace PaperLib.ContinuousLinearMap

section SpectralShift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Existence of a hyperbolic spectral shift**: if `A : E →L[ℝ] E` has a complex characteristic
root `z₀` with `0 < z₀.re`, then there exists `σ : ℝ` with `0 < σ < z₀.re` such that
`A - σ • ContinuousLinearMap.id ℝ E` is spectrally hyperbolic and has `z₀ - (σ : ℂ)` as a
characteristic root. -/
theorem exists_spectralShift_isSpectrallyHyperbolic (A : E →L[ℝ] E) {z₀ : ℂ}
    (hz₀ : aeval z₀ (A : E →ₗ[ℝ] E).charpoly = 0) (hz₀_re : 0 < z₀.re) :
    ∃ σ : ℝ, 0 < σ ∧ σ < z₀.re ∧
      (A - σ • ContinuousLinearMap.id ℝ E).IsSpectrallyHyperbolic ∧
      aeval (z₀ - (σ : ℂ))
        ((A - σ • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 := by
  classical
  let p : ℝ[X] := (A : E →ₗ[ℝ] E).charpoly
  let pC : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hpC_ne : pC ≠ 0 := ((LinearMap.charpoly_monic (A : E →ₗ[ℝ] E)).map (algebraMap ℝ ℂ)).ne_zero
  let S : Finset ℝ := pC.roots.toFinset.image Complex.re
  let T : Finset ℝ := S.filter fun r ↦ 0 < r ∧ r < z₀.re
  have hchar_shift (σ : ℝ) (z : ℂ) :
      aeval z ((A - σ • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly =
        aeval (z + (σ : ℂ)) p := by
    have hlin : ((A - σ • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        (A : E →ₗ[ℝ] E) - σ • (1 : E →ₗ[ℝ] E) := rfl
    rw [hlin, LinearMap.charpoly_sub_smul, Polynomial.aeval_comp, map_add, aeval_X, aeval_C]
    rfl
  have hshift_ok : ∀ σ : ℝ, σ ∉ S →
      (A - σ • ContinuousLinearMap.id ℝ E).IsSpectrallyHyperbolic ∧
      aeval (z₀ - (σ : ℂ))
        ((A - σ • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 := by
    intro σ hσS
    refine ⟨?_, ?_⟩
    · rw [_root_.ContinuousLinearMap.isSpectrallyHyperbolic_iff]
      intro z hz hre
      rw [hchar_shift] at hz
      have hmem : z + (σ : ℂ) ∈ pC.roots := by
        rw [Polynomial.mem_roots hpC_ne, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
        exact hz
      have hre_mem : σ ∈ S := by
        refine Finset.mem_image.mpr ⟨z + (σ : ℂ), Multiset.mem_toFinset.mpr hmem, ?_⟩
        simp [hre]
      exact hσS hre_mem
    · rw [hchar_shift, sub_add_cancel]
      exact hz₀
  by_cases hT : T.Nonempty
  · let m : ℝ := T.min' hT
    have hm_mem : m ∈ T := Finset.min'_mem T hT
    have hm_pos : 0 < m := (Finset.mem_filter.mp hm_mem).2.1
    have hm_lt : m < z₀.re := (Finset.mem_filter.mp hm_mem).2.2
    obtain ⟨hhyp, hroot⟩ := hshift_ok (m / 2) fun hmem ↦ by
      have hm_le : m ≤ m / 2 := Finset.min'_le T (m / 2)
        (Finset.mem_filter.mpr ⟨hmem, half_pos hm_pos, (half_lt_self hm_pos).trans hm_lt⟩)
      linarith
    exact ⟨m / 2, half_pos hm_pos, (half_lt_self hm_pos).trans hm_lt, hhyp, hroot⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    obtain ⟨hhyp, hroot⟩ := hshift_ok (z₀.re / 2) fun hmem ↦ by
      have hmemT : z₀.re / 2 ∈ T :=
        Finset.mem_filter.mpr ⟨hmem, half_pos hz₀_re, half_lt_self hz₀_re⟩
      rw [hT] at hmemT
      exact Finset.notMem_empty _ hmemT
    exact ⟨z₀.re / 2, half_pos hz₀_re, half_lt_self hz₀_re, hhyp, hroot⟩

end SpectralShift

end PaperLib.ContinuousLinearMap

namespace PaperLib.Matrix

section UnstableEigenvalues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Matrix hyperbolic spectral shift**: if `M : Matrix ι ι ℝ` has a complex characteristic root
`z₀` with `0 < z₀.re`, then there exists `σ : ℝ` with `0 < σ < z₀.re` such that
`M - σ • 1` is spectrally hyperbolic and has `z₀ - (σ : ℂ)` as a characteristic root. -/
theorem exists_spectralShift_isSpectrallyHyperbolic (M : Matrix ι ι ℝ) {z₀ : ℂ}
    (hz₀ : aeval z₀ M.charpoly = 0) (hz₀_re : 0 < z₀.re) :
    ∃ σ : ℝ, 0 < σ ∧ σ < z₀.re ∧ (M - σ • (1 : Matrix ι ι ℝ)).IsSpectrallyHyperbolic ∧
      aeval (z₀ - (σ : ℂ)) (M - σ • (1 : Matrix ι ι ℝ)).charpoly = 0 := by
  have hz₀' : aeval z₀ ((toEuclideanCLM (𝕜 := ℝ) M :
      EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).charpoly = 0 := by
    rwa [charpoly_toEuclideanCLM]
  obtain ⟨σ, hσ0, hσz, hhyp, hroot⟩ :=
    PaperLib.ContinuousLinearMap.exists_spectralShift_isSpectrallyHyperbolic
      (toEuclideanCLM (𝕜 := ℝ) M) hz₀' hz₀_re
  have hsub_eq : toEuclideanCLM (𝕜 := ℝ) (M - σ • (1 : Matrix ι ι ℝ)) =
      toEuclideanCLM (𝕜 := ℝ) M - σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by
    ext x i; simp [Matrix.mulVec, dotProduct]
  refine ⟨σ, hσ0, hσz, (isSpectrallyHyperbolic_toEuclideanCLM_iff _).mp ?_, ?_⟩
  · rwa [hsub_eq]
  · rwa [← charpoly_toEuclideanCLM, hsub_eq]

private lemma multiset_sum_nonpos_of_forall_nonpos {s : Multiset ℝ}
    (hle : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons]
    have ha : a ≤ 0 := hle a (Multiset.mem_cons_self a t)
    have ht : t.sum ≤ 0 := ih fun x hx ↦ hle x (Multiset.mem_cons_of_mem hx)
    linarith

/-- **Positive-trace unstable eigenvalue criterion**: on a nonempty finite index type `ι`, if
`0 < M.trace`, then `M` has at least one complex characteristic root `z` with `0 < z.re`. -/
theorem exists_re_pos_of_trace_pos [Nonempty ι] (M : Matrix ι ι ℝ) (htr : 0 < M.trace) :
    ∃ z : ℂ, aeval z M.charpoly = 0 ∧ 0 < z.re := by
  let P : ℂ[X] := (M.map (algebraMap ℝ ℂ)).charpoly
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hmonic : P.Monic := Matrix.charpoly_monic _
  have hdeg : P.natDegree = Fintype.card ι := Matrix.charpoly_natDegree_eq_dim _
  have hnext : P.nextCoeff = -(M.trace : ℂ) := by
    have hdeg_pos : P.natDegree ≠ 0 := by rw [hdeg]; exact Fintype.card_ne_zero
    rw [Polynomial.nextCoeff_of_natDegree_pos (Nat.pos_of_ne_zero hdeg_pos), hdeg]
    have htrC : (M.trace : ℂ) = -P.coeff (Fintype.card ι - 1) := by
      have hmap : (M.map (algebraMap ℝ ℂ)).trace = (M.trace : ℂ) := by
        change (M.map (algebraMap ℝ ℂ)).trace = algebraMap ℝ ℂ M.trace
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]
      simpa only [hmap] using Matrix.trace_eq_neg_charpoly_coeff (M.map (algebraMap ℝ ℂ))
    linear_combination htrC
  have hsumC : P.roots.sum = (M.trace : ℂ) := by
    have hns := hsplits.nextCoeff_eq_neg_sum_roots_of_monic hmonic
    rw [hnext] at hns
    exact neg_inj.mp hns.symm
  have hsumR : (P.roots.map Complex.re).sum = M.trace := by
    have hre : (P.roots.sum).re = (P.roots.map Complex.re).sum :=
      map_multiset_sum Complex.reAddGroupHom P.roots
    rw [← hre, hsumC, Complex.ofReal_re]
  by_contra hnone
  push Not at hnone
  have hle_zero : (P.roots.map Complex.re).sum ≤ 0 := by
    refine multiset_sum_nonpos_of_forall_nonpos fun x hx ↦ ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    have haeval : aeval z M.charpoly = 0 := by
      rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map]
      exact Polynomial.isRoot_of_mem_roots hz
    exact hnone z haeval
  linarith

/-- **Parity-determinant positive real eigenvalue criterion**: if
`(-1 : ℝ) ^ Fintype.card ι * M.det < 0`, then `M.charpoly` admits a strictly positive real root
`r > 0`. -/
theorem exists_pos_isRoot_charpoly_of_neg_one_pow_mul_det_neg (M : Matrix ι ι ℝ)
    (hdet : (-1 : ℝ) ^ Fintype.card ι * M.det < 0) :
    ∃ r : ℝ, 0 < r ∧ M.charpoly.IsRoot r := by
  have h0 : M.charpoly.eval 0 < 0 := by
    rwa [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg]
  have hn_pos : 0 < Fintype.card ι := by
    by_contra h0_card
    have hcard0 : Fintype.card ι = 0 := Nat.eq_zero_of_not_pos h0_card
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
    rw [hcard0, pow_zero, one_mul, Matrix.det_isEmpty] at hdet
    norm_num at hdet
  let n : ℕ := Fintype.card ι
  have hdeg : M.charpoly.natDegree = n := M.charpoly_natDegree_eq_dim
  let S : ℝ := ∑ k ∈ Finset.range n, |M.charpoly.coeff k|
  let R : ℝ := 1 + S
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hR_ge : 1 ≤ R := by dsimp [R]; linarith
  have hR_eval : 0 < M.charpoly.eval R := by
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ,
      show M.charpoly.coeff n = 1 by rw [← hdeg]; exact M.charpoly_monic.leadingCoeff, one_mul]
    have hlow : -(S * R ^ (n - 1)) ≤ ∑ k ∈ Finset.range n, M.charpoly.coeff k * R ^ k := by
      have habs : |∑ k ∈ Finset.range n, M.charpoly.coeff k * R ^ k| ≤ S * R ^ (n - 1) := by
        calc |∑ k ∈ Finset.range n, M.charpoly.coeff k * R ^ k|
            ≤ ∑ k ∈ Finset.range n, |M.charpoly.coeff k * R ^ k| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k ∈ Finset.range n, |M.charpoly.coeff k| * R ^ k := by
              have hR_nn : 0 ≤ R := by dsimp [R]; positivity
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (pow_nonneg hR_nn _)]
          _ ≤ ∑ k ∈ Finset.range n, |M.charpoly.coeff k| * R ^ (n - 1) := by
              refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hR_ge (by have := Finset.mem_range.mp hk; omega)) (abs_nonneg _)
          _ = S * R ^ (n - 1) := (Finset.sum_mul ..).symm
      exact (abs_le.mp habs).1
    have hpow : R ^ n = R * R ^ (n - 1) := by
      conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ']
    have hpow_pos : 0 < R ^ (n - 1) := pow_pos (by linarith) _
    nlinarith
  obtain ⟨r, hr_mem, hr_root⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ R)
    M.charpoly.continuousOn ⟨h0.le, hR_eval.le⟩
  have hr_pos : 0 < r := lt_of_le_of_ne hr_mem.1 fun hr0 ↦ by rw [← hr0] at hr_root; linarith
  exact ⟨r, hr_pos, hr_root⟩

private lemma exists_re_pos_of_quadratic_of_neg_or_neg {p q : ℝ} (h : p < 0 ∨ q < 0) :
    ∃ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 ∧ 0 < z.re := by
  let Δ : ℝ := p ^ 2 - 4 * q
  by_cases hΔ : 0 ≤ Δ
  · set s : ℝ := Real.sqrt Δ
    have hs_sq : s ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hΔ
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg Δ
    let r : ℝ := (-p + s) / 2
    have hr_pos : 0 < r := by
      rcases h with hp | hq
      · dsimp [r]; linarith
      · have hs_gt : |p| < s := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg p) (by dsimp [Δ]; linarith)
        have hp_le : p ≤ |p| := le_abs_self p
        dsimp [r]; linarith
    have hr_eq : r ^ 2 + p * r + q = 0 := by
      dsimp [r]; linear_combination (1 / 4 : ℝ) * hs_sq
    refine ⟨(r : ℂ), ?_, by simpa using hr_pos⟩
    exact_mod_cast hr_eq
  · have hΔ_neg : Δ < 0 := lt_of_not_ge hΔ
    have hp : p < 0 := h.elim id fun hq ↦ by
      exfalso; dsimp [Δ] at hΔ_neg; nlinarith [sq_nonneg p]
    set ω : ℝ := Real.sqrt (-Δ) / 2
    have hω_sq : ω ^ 2 = q - p ^ 2 / 4 := by
      dsimp [ω, Δ]; rw [div_pow, Real.sq_sqrt (by linarith)]; ring
    let z : ℂ := ⟨-p / 2, ω⟩
    refine ⟨z, ?_, by dsimp [z]; linarith⟩
    apply Complex.ext
    · simp only [z, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, zero_mul, sub_zero]
      linarith [hω_sq]
    · simp only [z, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im, zero_mul, add_zero]
      ring

/-- **Planar `2 × 2` unstable eigenvalue criterion**: if `M : Matrix (Fin 2) (Fin 2) ℝ` satisfies
`0 < M.trace ∨ M.det < 0`, then `M.charpoly` has a complex root `z` with `0 < z.re`. -/
theorem exists_re_pos_of_fin_two_of_trace_pos_or_det_neg
    (M : Matrix (Fin 2) (Fin 2) ℝ) (h : 0 < M.trace ∨ M.det < 0) :
    ∃ z : ℂ, aeval z M.charpoly = 0 ∧ 0 < z.re := by
  have heq (z : ℂ) : aeval z M.charpoly = z ^ 2 + ((-M.trace : ℝ) : ℂ) * z + (M.det : ℂ) := by
    have hmap : aeval z M.charpoly = (M.map Complex.ofReal).charpoly.eval z := by
      have hm : M.map Complex.ofReal = M.map (algebraMap ℝ ℂ) := rfl
      rw [hm, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [hmap, Matrix.charpoly_fin_two]
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, Complex.ofReal_neg]
    have htr : (M.map Complex.ofReal).trace = (M.trace : ℂ) := by
      simp [Matrix.trace_fin_two, Matrix.map_apply]
    have hdet : (M.map Complex.ofReal).det = (M.det : ℂ) := by
      simp [Matrix.det_fin_two, Matrix.map_apply]
    rw [htr, hdet]; ring
  obtain ⟨z, hz, hre⟩ := exists_re_pos_of_quadratic_of_neg_or_neg (p := -M.trace) (q := M.det)
    (h.imp (fun ht ↦ by linarith) id)
  exact ⟨z, by rwa [heq], hre⟩

/-- **Cubic `3 × 3` Routh–Hurwitz violation unstable eigenvalue criterion**: if
`M : Matrix (Fin 3) (Fin 3) ℝ` satisfies `0 < M.trace`, `0 < M.det`,
`M.det < 0 ∧ M.det < M.trace * M.principalMinorSum 2`, or `M.det = 0 ∧ M.principalMinorSum 2 < 0`,
then `M.charpoly` has a complex root `z` with `0 < z.re`. -/
theorem exists_re_pos_of_fin_three_of_violation (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h : 0 < M.trace ∨ 0 < M.det ∨
      (M.det < 0 ∧ M.det < M.trace * M.principalMinorSum 2) ∨
      (M.det = 0 ∧ M.principalMinorSum 2 < 0)) :
    ∃ z : ℂ, aeval z M.charpoly = 0 ∧ 0 < z.re := by
  let a₁ : ℝ := -M.trace
  let a₂ : ℝ := M.principalMinorSum 2
  let a₃ : ℝ := -M.det
  have hcubic (z : ℂ) : aeval z M.charpoly =
      z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) := by
    rw [Matrix.aeval_charpoly_fin_three]
    simp only [a₁, a₂, a₃, Complex.coe_algebraMap, Complex.ofReal_neg]
    ring
  rcases h with htr | hdet_pos | ⟨hdet_neg, hhopf⟩ | ⟨hdet_zero, hm2_neg⟩
  · exact exists_re_pos_of_trace_pos M htr
  · obtain ⟨r, hr_pos, hr_root⟩ :=
      exists_pos_isRoot_charpoly_of_neg_one_pow_mul_det_neg M (by
        rw [Fintype.card_fin]; norm_num; linarith)
    refine ⟨(r : ℂ), ?_, by simpa using hr_pos⟩
    change aeval (algebraMap ℝ ℂ r) M.charpoly = 0
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id, hr_root.eq_zero, map_zero]
  · by_cases htr_pos : 0 < M.trace
    · exact exists_re_pos_of_trace_pos M htr_pos
    · have ha₁_nn : 0 ≤ a₁ := by dsimp [a₁]; linarith
      have ha₃_pos : 0 < a₃ := by dsimp [a₃]; linarith
      have hrouth_neg : a₁ * a₂ - a₃ < 0 := by dsimp [a₁, a₂, a₃]; linarith
      obtain ⟨r, hr⟩ := Polynomial.exists_real_root_of_cubic a₁ a₂ a₃
      rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
      · set s : ℝ := -r
        have hs_pos : 0 < s := neg_pos.mpr hr_neg
        set p : ℝ := a₁ + r
        set q : ℝ := a₂ + r * (a₁ + r)
        have hs2_a2_pos : 0 < s ^ 2 + a₂ := by
          have hmul_eq : s * (s ^ 2 + a₂) = a₁ * s ^ 2 + a₃ := by
            dsimp [s]; linear_combination -hr
          have hpos_rhs : 0 < a₁ * s ^ 2 + a₃ := by positivity
          nlinarith
        have hrouth_eq : a₁ * a₂ - a₃ = p * (s ^ 2 + a₂) := by
          dsimp [s, p]; linear_combination -hr
        have hp_neg : p < 0 := by nlinarith
        obtain ⟨z, hz, hz_re⟩ :=
          exists_re_pos_of_quadratic_of_neg_or_neg (p := p) (q := q) (Or.inl hp_neg)
        refine ⟨z, ?_, hz_re⟩
        have hrC : (r : ℂ) ^ 3 + (a₁ : ℂ) * (r : ℂ) ^ 2 + (a₂ : ℂ) * (r : ℂ) + (a₃ : ℂ) = 0 := by
          exact_mod_cast hr
        rw [hcubic, Polynomial.cubic_factor_of_root hrC z]
        have hq : z ^ 2 + ((a₁ : ℂ) + (r : ℂ)) * z +
            ((a₂ : ℂ) + (r : ℂ) * ((a₁ : ℂ) + (r : ℂ))) = 0 := by
          simpa only [p, q, Complex.ofReal_add, Complex.ofReal_mul] using hz
        rw [hq, mul_zero]
      · exfalso; linarith
      · refine ⟨(r : ℂ), ?_, by simpa using hr_pos⟩
        rw [hcubic]; exact_mod_cast hr
  · obtain ⟨z, hz, hz_re⟩ := exists_re_pos_of_quadratic_of_neg_or_neg (p := a₁) (q := a₂)
      (Or.inr hm2_neg)
    refine ⟨z, ?_, hz_re⟩
    rw [hcubic, show a₃ = 0 by dsimp [a₃]; linarith, Complex.ofReal_zero, add_zero,
      show z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z = z * (z ^ 2 + (a₁ : ℂ) * z + (a₂ : ℂ)) by
        ring, hz, mul_zero]

end UnstableEigenvalues

end PaperLib.Matrix

/-! ### 2. General Finite-Dimensional Indirect Lyapunov Stability -/

namespace PaperLib.ODE

open _root_.ODE

section IndirectLyapunov

private lemma lt_barrier_Icc_of_hasDerivWithinAt_nonpos {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T)) (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 < B) (hdec : ∀ s ∈ Ico 0 T, V s ≤ B → V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t < B := by
  intro t ht
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | B ≤ V s}
  have hV_sub : ContinuousOn V (Icc 0 t) := hV.mono (Icc_subset_Icc_right ht.2)
  have hmem : sInf S ∈ S :=
    (hV_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV_sub.mono (Icc_subset_Icc_right hmem.1.2))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩)
    (fun s hs ↦ by
      have hlt : V s < B := by
        by_contra hge
        push Not at hge
        exact not_le_of_gt hs.2
          (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
      simpa using hdec s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ hlt.le)
    ⟨hmem.1.1, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
  linarith [hmem.2]

private lemma isLyapunovStable_innerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → H} {x₀ : H} {B : H →L[ℝ] H}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f B x₀) (hB : B.IsHurwitzStable) :
    IsLyapunovStable f x₀ := by
  obtain ⟨c₁, c₂q, hc₁, hc₂q, hquad_bounds⟩ := hB.exists_lyapunovQuadratic_bounds
  obtain ⟨c₂b, _, hbilin_bound⟩ := hB.exists_abs_lyapunovBilinForm_le
  let c₂ : ℝ := max c₂q c₂b
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₂q (le_max_left _ _)
  have hlow : ∀ u : H, c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u := fun u ↦ (hquad_bounds u).1
  have hup : ∀ u : H, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦
    (hquad_bounds u).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hub : ∀ u v : H, |B.lyapunovBilinForm u v| ≤ c₂ * ‖u‖ * ‖v‖ := fun u v ↦
    (hbilin_bound u v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)) (norm_nonneg v))
  obtain ⟨ρ, hρ, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  refine isLyapunovStable_iff.mpr ⟨hf0, fun ε hε ↦ ?_⟩
  let r : ℝ := min ε (ρ / 2)
  have hr : 0 < r := lt_min hε (half_pos hρ)
  have hr_lt_ρ : r < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  let Bbar : ℝ := c₁ * r ^ 2
  have hBbar : 0 < Bbar := by positivity
  let δ : ℝ := Real.sqrt (Bbar / c₂)
  refine ⟨δ, Real.sqrt_pos.mpr (div_pos hBbar hc₂), fun T _ x hx hx0 t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (x s - x₀)
  let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (x s - x₀) (f (x s))
  have hV_cont : ContinuousOn V (Icc 0 T) :=
    hB.continuous_lyapunovQuadratic.comp_continuousOn (hx.continuousOn.sub continuousOn_const)
  have hV_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    hB.hasDerivWithinAt_lyapunovQuadratic_comp ((hx.hasDerivWithinAt_Ici hs).sub_const x₀)
  have hV0 : V 0 < Bbar := by
    have hsq : ‖x 0 - x₀‖ ^ 2 < Bbar / c₂ := by
      have hpow := pow_lt_pow_left₀ hx0 (norm_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (div_pos hBbar hc₂).le] at hpow
    calc V 0 ≤ c₂ * ‖x 0 - x₀‖ ^ 2 := hup _
      _ < c₂ * (Bbar / c₂) := mul_lt_mul_of_pos_left hsq hc₂
      _ = Bbar := mul_div_cancel₀ Bbar hc₂.ne'
  have hV_dec : ∀ s ∈ Ico 0 T, V s ≤ Bbar → V' s ≤ 0 := fun s _ hVs ↦ by
    set u : H := x s - x₀
    have hu_le : ‖u‖ ≤ r :=
      le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hVs) hc₁) hr.le
    have hu_dist : dist (x s) x₀ < ρ := by
      rw [dist_eq_norm]; exact hu_le.trans_lt hr_lt_ρ
    have hrem_s : ‖f (x s) - B u‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
      simpa only [hf0, sub_zero, u] using hrem hu_dist
    set w : H := f (x s) - B u
    have hV's : V' s = -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
      dsimp only [V']
      rw [show f (x s) = B u + w by simp [w], hB.lyapunovBilinForm_add_right, mul_add,
        hB.two_mul_lyapunovBilinForm_apply]
    have hpert : 2 * B.lyapunovBilinForm u w ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      have h1 : B.lyapunovBilinForm u w ≤ c₂ * ‖u‖ * ‖w‖ := (le_abs_self _).trans (hub u w)
      have h2 : c₂ * ‖u‖ * ‖w‖ ≤ c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hrem_s (by positivity)
      have h3 : c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
        field_simp [hc₂.ne']
      linarith
    nlinarith [sq_nonneg ‖u‖]
  have hVt : V t < Bbar :=
    lt_barrier_Icc_of_hasDerivWithinAt_nonpos hV_cont hV_deriv hV0 hV_dec t ht
  have hsq_lt : ‖x t - x₀‖ ^ 2 < r ^ 2 := lt_of_mul_lt_mul_left ((hlow _).trans_lt hVt) hc₁.le
  exact (lt_of_pow_lt_pow_left₀ 2 hr.le hsq_lt).trans_le (min_le_left _ _)

/-- **General finite-dimensional Indirect Lyapunov Stability Theorem (`ODE.IsLyapunovStable`)**:
if `f : E → E` on a finite-dimensional real normed space satisfies `f x₀ = 0`, `HasFDerivAt f A x₀`,
and `A.IsHurwitzStable`, then `x₀` is Lyapunov stable for `f`. -/
theorem isLyapunovStable_of_hasFDerivAt_isHurwitzStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀) (hA : A.IsHurwitzStable) :
    IsLyapunovStable f x₀ := by
  rcases subsingleton_or_nontrivial E with hsub | _
  · refine isLyapunovStable_iff.mpr ⟨hf0, fun ε hε ↦ ⟨1, one_pos, fun _ _ x _ _ _ _ ↦ ?_⟩⟩
    simpa [Subsingleton.elim (x _ - x₀) 0] using hε
  · let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let e : E ≃L[ℝ] H := ((Module.finBasis ℝ E).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv
    let B : H →L[ℝ] H := (e : E →L[ℝ] H).comp (A.comp (e.symm : H →L[ℝ] E))
    have hB : B.IsHurwitzStable := (ContinuousLinearMap.isHurwitzStable_conj_iff e A).mpr hA
    let g : H → H := fun y ↦ e (f (e.symm y))
    let y₀ : H := e x₀
    have hg0 : g y₀ = 0 := by simp [g, y₀, hf0]
    have hgderiv : HasFDerivAt g B y₀ := by
      have hf' : HasFDerivAt f A (e.symm y₀) := by simpa [y₀] using hfderiv
      exact (e : E →L[ℝ] H).hasFDerivAt.comp y₀ (hf'.comp y₀ (e.symm : H →L[ℝ] E).hasFDerivAt)
    have hstab_g : IsLyapunovStable g y₀ := isLyapunovStable_innerProductSpace hg0 hgderiv hB
    simpa only [g, y₀, ContinuousLinearEquiv.apply_symm_apply] using
      (isLyapunovStable_conj_iff e f x₀).mp hstab_g

/-- **General finite-dimensional Indirect Lyapunov Theorem (`ODE.IsLocallyAsymptoticallyStable`)**:
if `f : E → E` on a finite-dimensional real normed space satisfies `f x₀ = 0`, `HasFDerivAt f A x₀`,
and `A.IsHurwitzStable`, then `x₀` is locally asymptotically stable for `f`. -/
theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀) (hA : A.IsHurwitzStable) :
    IsLocallyAsymptoticallyStable f x₀ := by
  refine isLocallyAsymptoticallyStable_iff.mpr
    ⟨isLyapunovStable_of_hasFDerivAt_isHurwitzStable hf0 hfderiv hA, ?_⟩
  obtain ⟨δ, hδ, K, _, α, hα, hdec⟩ :=
    exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable one_pos hf0 hfderiv hA
  refine ⟨δ, hδ.1, fun x hx hx0 ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0 - x₀‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hdec x hx.continuousOn (fun s hs ↦ hx.hasDerivWithinAt hs) hx0 t ht).2
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖x 0 - x₀‖

/-- **Matrix-Jacobian Indirect Lyapunov Theorem on `ι → ℝ`**: if `f : (ι → ℝ) → (ι → ℝ)`
satisfies `f x₀ = 0`, `HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀`, and
`J.IsHurwitzStable`, then `x₀` is locally asymptotically stable for `f`. -/
theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {J : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0)
    (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hJ : J.IsHurwitzStable) :
    IsLocallyAsymptoticallyStable f x₀ :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable hf0 hfderiv
    ((Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff J).mpr hJ)

end IndirectLyapunov

/-! ### 3. General Finite-Dimensional Lyapunov First Instability Theorem -/

section FirstInstability

private lemma not_isLyapunovStable_block_shifted
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂] [Nontrivial H₂]
    {g : (H₁ × H₂) → (H₁ × H₂)} {L₁ : H₁ →L[ℝ] H₁} {L₂ : H₂ →L[ℝ] H₂} {σ : ℝ}
    (hσ : 0 < σ) (hL₁ : L₁.IsHurwitzStable) (hL₂ : L₂.IsHurwitzStable)
    (hg0 : g 0 = 0)
    (hlip : ∃ U ∈ 𝓝 (0 : H₁ × H₂), ∃ K : ℝ≥0, LipschitzOnWith K g U)
    (hg' : HasFDerivAt g
      ((L₁ + σ • ContinuousLinearMap.id ℝ H₁).prodMap
        (-L₂ + σ • ContinuousLinearMap.id ℝ H₂)) 0) :
    ¬ IsLyapunovStable g 0 := by
  intro hstab
  have := FiniteDimensional.completeSpace ℝ (H₁ × H₂)
  obtain ⟨c₁₂, c₂₂, hc₁₂, hc₂₂, hq₂⟩ := hL₂.exists_lyapunovQuadratic_bounds
  obtain ⟨c₂₁_b, _, hub₁⟩ := hL₁.exists_abs_lyapunovBilinForm_le
  obtain ⟨c₂₂_b, _, hub₂⟩ := hL₂.exists_abs_lyapunovBilinForm_le
  let C : ℝ := max c₂₂ (max c₂₁_b c₂₂_b)
  have hC : 0 < C := lt_of_lt_of_le hc₂₂ (le_max_left _ _)
  obtain ⟨ρ, hρ, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hg'.isLittleO (by positivity : (0 : ℝ) < 1 / (8 * C)))
  obtain ⟨U, hU, K, hK⟩ := hlip
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := min (ρ / 2) (R / 2)
  have hε : 0 < ε := lt_min (half_pos hρ) (half_pos hR)
  have hε_ρ : ε < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  obtain ⟨δ, hδ, hδ_stab⟩ := (isLyapunovStable_iff.mp hstab).2 ε hε
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : H₂)
  let wUnit : H₂ := ‖w₀‖⁻¹ • w₀
  have hwUnit : ‖wUnit‖ = 1 := norm_smul_inv_norm hw₀
  let s : ℝ := min (δ / 2) (ε / 2)
  have hs : 0 < s := lt_min (half_pos hδ) (half_pos hε)
  let y₀ : H₁ × H₂ := (0, s • wUnit)
  have hy₀_norm : ‖y₀‖ = s := by
    change max ‖(0 : H₁)‖ ‖s • wUnit‖ = s
    rw [norm_zero, norm_smul, hwUnit, mul_one, Real.norm_of_nonneg hs.le, max_eq_right hs.le]
  obtain ⟨y, hy_sol, hy_ball⟩ := exists_globalForwardODESol_of_compact_trap
    isOpen_ball (fun z hz ↦ ⟨K, ball 0 R, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz),
      hK.mono hR_sub⟩) (isCompact_closedBall 0 ε)
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hR)))
    (by rw [mem_closedBall_zero_iff, hy₀_norm]; exact (min_le_right _ _).trans (half_le_self hε.le))
    (fun T hT z hz t ht ↦ by
      have hlt := hδ_stab T hT z (by rw [hz.apply_zero]; exact hz.mono_domain (subset_univ _))
        (by rw [hz.apply_zero, sub_zero, hy₀_norm]
            exact (min_le_left _ _).trans_lt (half_lt_self hδ)) t ht
      rw [mem_closedBall_zero_iff]; rw [sub_zero] at hlt; exact hlt.le)
  let W : ℝ → ℝ := fun t ↦ L₂.lyapunovQuadratic (y t).2 - L₁.lyapunovQuadratic (y t).1
  let W' : ℝ → ℝ := fun t ↦
    2 * L₂.lyapunovBilinForm (y t).2 (g (y t)).2 - 2 * L₁.lyapunovBilinForm (y t).1 (g (y t)).1
  have hW_cont : ContinuousOn (fun t ↦ -W t) (Ici 0) :=
    ((hL₂.continuous_lyapunovQuadratic.comp_continuousOn
        (continuous_snd.comp_continuousOn hy_sol.continuousOn)).sub
      (hL₁.continuous_lyapunovQuadratic.comp_continuousOn
        (continuous_fst.comp_continuousOn hy_sol.continuousOn))).neg
  have hW_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ ↦ -W τ) (-W' t) (Ici t) t :=
    fun t ht ↦ by
      have h1 : HasDerivWithinAt (fun τ ↦ (y τ).1) (g (y t)).1 (Ici t) t :=
        (ContinuousLinearMap.fst ℝ H₁ H₂).hasFDerivAt.comp_hasDerivWithinAt t
          (hy_sol.hasDerivWithinAt_Ici ht)
      have h2 : HasDerivWithinAt (fun τ ↦ (y τ).2) (g (y t)).2 (Ici t) t :=
        (ContinuousLinearMap.snd ℝ H₁ H₂).hasFDerivAt.comp_hasDerivWithinAt t
          (hy_sol.hasDerivWithinAt_Ici ht)
      exact ((hL₂.hasDerivWithinAt_lyapunovQuadratic_comp h2).sub
        (hL₁.hasDerivWithinAt_lyapunovQuadratic_comp h1)).neg
  have hW_ineq : ∀ t ∈ Ici (0 : ℝ), -W' t ≤ -(-(2 * σ)) * (-W t) := fun t ht ↦ by
    set u : H₁ := (y t).1
    set w : H₂ := (y t).2
    let Alin : (H₁ × H₂) →L[ℝ] (H₁ × H₂) :=
      (L₁ + σ • ContinuousLinearMap.id ℝ H₁).prodMap (-L₂ + σ • ContinuousLinearMap.id ℝ H₂)
    set r : H₁ × H₂ := g (y t) - Alin (y t)
    have hr_le : ‖r‖ ≤ (1 / (8 * C)) * ‖y t‖ := by
      have hyt : dist (y t) 0 < ρ := by
        simpa [dist_eq_norm] using (mem_closedBall_zero_iff.mp (hy_ball t ht)).trans_lt hε_ρ
      simpa only [hg0, sub_zero, r, Alin] using hrem hyt
    have hg1 : (g (y t)).1 = L₁ u + σ • u + r.1 := by
      have hr1 : r.1 = (g (y t)).1 - (L₁ u + σ • u) := by
        simp [r, Alin, u, ContinuousLinearMap.coe_prodMap']
      rw [hr1]; abel
    have hg2 : (g (y t)).2 = -(L₂ w) + σ • w + r.2 := by
      have hr2 : r.2 = (g (y t)).2 - (-(L₂ w) + σ • w) := by
        simp [r, Alin, w, ContinuousLinearMap.coe_prodMap']
      rw [hr2]; abel
    have hL2_neg : L₂.lyapunovBilinForm w (-(L₂ w)) = -L₂.lyapunovBilinForm w (L₂ w) := by
      rw [← neg_one_smul ℝ (L₂ w), ContinuousLinearMap.lyapunovBilinForm_smul_right]; ring
    have hW'_eq : W' t = ‖w‖ ^ 2 + ‖u‖ ^ 2 + 2 * σ * W t +
        2 * L₂.lyapunovBilinForm w r.2 - 2 * L₁.lyapunovBilinForm u r.1 := by
      change 2 * L₂.lyapunovBilinForm w (g (y t)).2 - 2 * L₁.lyapunovBilinForm u (g (y t)).1 =
        ‖w‖ ^ 2 + ‖u‖ ^ 2 + 2 * σ * (L₂.lyapunovQuadratic w - L₁.lyapunovQuadratic u) +
          2 * L₂.lyapunovBilinForm w r.2 - 2 * L₁.lyapunovBilinForm u r.1
      rw [hg1, hg2, hL₂.lyapunovBilinForm_add_right, hL₂.lyapunovBilinForm_add_right,
        hL₁.lyapunovBilinForm_add_right, hL₁.lyapunovBilinForm_add_right,
        ContinuousLinearMap.lyapunovBilinForm_smul_right,
        ContinuousLinearMap.lyapunovBilinForm_smul_right,
        hL2_neg, mul_add, mul_add, mul_add, mul_add]
      have hly2 := hL₂.two_mul_lyapunovBilinForm_apply w
      have hly1 := hL₁.two_mul_lyapunovBilinForm_apply u
      simp only [ContinuousLinearMap.lyapunovQuadratic_def]
      linarith
    have hu_le : ‖u‖ ≤ ‖y t‖ := le_max_left _ _
    have hw_le : ‖w‖ ≤ ‖y t‖ := le_max_right _ _
    have hr1_le : ‖r.1‖ ≤ ‖r‖ := le_max_left _ _
    have hr2_le : ‖r.2‖ ≤ ‖r‖ := le_max_right _ _
    have hy_sq : ‖y t‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
      change (max ‖u‖ ‖w‖) ^ 2 ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2
      rcases max_cases ‖u‖ ‖w‖ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;>
        nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖w‖]
    have hrem2 : |L₂.lyapunovBilinForm w r.2| ≤ C * ‖y t‖ * ((1 / (8 * C)) * ‖y t‖) :=
      (hub₂ w r.2).trans <| mul_le_mul
        (mul_le_mul (le_trans (le_max_right _ _) (le_max_right _ _)) hw_le (norm_nonneg _)
          (by positivity))
        (hr2_le.trans hr_le) (norm_nonneg _) (by positivity)
    have hrem1 : |L₁.lyapunovBilinForm u r.1| ≤ C * ‖y t‖ * ((1 / (8 * C)) * ‖y t‖) :=
      (hub₁ u r.1).trans <| mul_le_mul
        (mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _)) hu_le (norm_nonneg _)
          (by positivity))
        (hr1_le.trans hr_le) (norm_nonneg _) (by positivity)
    have hCeq : C * ‖y t‖ * ((1 / (8 * C)) * ‖y t‖) = (1 / 8 : ℝ) * ‖y t‖ ^ 2 := by
      field_simp [hC.ne']
    have hrem_abs : |2 * L₂.lyapunovBilinForm w r.2 - 2 * L₁.lyapunovBilinForm u r.1| ≤
        (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
      have htri := abs_sub (2 * L₂.lyapunovBilinForm w r.2) (2 * L₁.lyapunovBilinForm u r.1)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    have hrem_low := (abs_le.mp hrem_abs).1
    rw [show -(-(2 * σ)) * (-W t) = -(2 * σ * W t) by ring]
    linarith [hW'_eq, hrem_low, sq_nonneg ‖u‖, sq_nonneg ‖w‖]
  have hW0 : 0 < W 0 := by
    have h1 : c₁₂ * s ^ 2 ≤ L₂.lyapunovQuadratic (s • wUnit) := by
      have hnorm : ‖s • wUnit‖ = s := by
        rw [norm_smul, hwUnit, mul_one, Real.norm_of_nonneg hs.le]
      simpa [hnorm] using (hq₂ (s • wUnit)).1
    have h0_eq : y 0 = y₀ := hy_sol.apply_zero
    dsimp only [W]
    rw [h0_eq]
    simp only [y₀, ContinuousLinearMap.lyapunovQuadratic_zero, sub_zero]
    exact lt_of_lt_of_le (by positivity) h1
  let T : ℝ := (C * ε ^ 2 / W 0) / (2 * σ)
  have hT : 0 ≤ T := by positivity
  have hgron := TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_cont hW_deriv hW_ineq hT
  rw [sub_zero, neg_mul, neg_mul, neg_neg] at hgron
  have hWT_up : W T ≤ C * ε ^ 2 := by
    have hq2_up : L₂.lyapunovQuadratic (y T).2 ≤ C * ‖(y T).2‖ ^ 2 :=
      (hq₂ (y T).2).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have hwT : ‖(y T).2‖ ≤ ε := (le_max_right _ _).trans (mem_closedBall_zero_iff.mp (hy_ball T hT))
    have hq1_nn : 0 ≤ L₁.lyapunovQuadratic (y T).1 :=
      ContinuousLinearMap.lyapunovQuadratic_nonneg _ _
    dsimp only [W]
    nlinarith [sq_le_sq' (by linarith [norm_nonneg (y T).2]) hwT]
  have hmul : W 0 * (1 + 2 * σ * T) = C * ε ^ 2 + W 0 := by
    dsimp [T]; field_simp [hW0.ne', hσ.ne']; ring
  have hexp : W 0 * (1 + 2 * σ * T) ≤ W 0 * Real.exp (2 * σ * T) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * σ * T)]) hW0.le
  linarith [hgron, hWT_up, hmul, hexp, hW0]

/-- **Shifted block-diagonal similarity decomposition**: if `M : Matrix (Fin m) (Fin m) ℝ` has a
complex characteristic root `z₀` with `0 < z₀.re`, then there exist `k < m` (`0 < m - k`),
`σ ∈ (0, z₀.re)`, Hurwitz-stable matrices `B₁ : Matrix (Fin k) (Fin k) ℝ` and
`-B₂ : Matrix (Fin (m - k)) (Fin (m - k)) ℝ`, and a continuous linear equivalence
`phi : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m - k))) ≃L[ℝ] (Fin m → ℝ)`
conjugating `M` to `(B₁ + σ • 1) ⊕ (B₂ + σ • 1)`. -/
theorem exists_shifted_blockDiagonal_cle {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {z₀ : ℂ} (hz₀ : aeval z₀ M.charpoly = 0) (hz₀_re : 0 < z₀.re) :
    ∃ (k : ℕ) (σ : ℝ) (B₁ : Matrix (Fin k) (Fin k) ℝ)
      (B₂ : Matrix (Fin (m - k)) (Fin (m - k)) ℝ)
      (phi : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m - k))) ≃L[ℝ] (Fin m → ℝ)),
      k < m ∧ 0 < m - k ∧ 0 < σ ∧ σ < z₀.re ∧ B₁.IsHurwitzStable ∧ (-B₂).IsHurwitzStable ∧
      ∀ p, phi.symm (M *ᵥ phi p) = (toEuclideanCLM (𝕜 := ℝ) B₁ p.1 + σ • p.1,
        toEuclideanCLM (𝕜 := ℝ) B₂ p.2 + σ • p.2) := by
  obtain ⟨σ, hσ_pos, hσ_lt, hhyp, hroot_B⟩ :=
    PaperLib.Matrix.exists_spectralShift_isSpectrallyHyperbolic M hz₀ hz₀_re
  let B : Matrix (Fin m) (Fin m) ℝ := M - σ • (1 : Matrix (Fin m) (Fin m) ℝ)
  obtain ⟨k, e, S, B₁, B₂, hk_le, hS_det, hblock, hB₁, hB₂⟩ :=
    hhyp.exists_blockDiagonal_similarity
  have hmk_pos : 0 < m - k := by
    by_contra hnot
    have hmk0 : m - k = 0 := Nat.eq_zero_of_not_pos hnot
    have hB_conj : (S⁻¹ * B * S).charpoly = B.charpoly := by
      rw [Matrix.charpoly_mul_comm (S⁻¹ * B) S, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS_det), Matrix.one_mul]
    have hB_char : B.charpoly = B₁.charpoly := by
      rw [← hB_conj, hblock, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
      have hB2_one : B₂.charpoly = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero B₂.charpoly_monic
          (by rw [B₂.charpoly_natDegree_eq_dim, Fintype.card_fin, hmk0])
      rw [hB2_one, mul_one]
    have hB_root : aeval (z₀ - (σ : ℂ)) B₁.charpoly = 0 := by rwa [← hB_char]
    have hre_neg : (z₀ - (σ : ℂ)).re < 0 := (Matrix.isHurwitzStable_iff.mp hB₁) _ hB_root
    simp only [Complex.sub_re, Complex.ofReal_re] at hre_neg
    linarith
  let H₁ := EuclideanSpace ℝ (Fin k)
  let H₂ := EuclideanSpace ℝ (Fin (m - k))
  let phiLin : (H₁ × H₂) ≃ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun p ↦ S *ᵥ ((Sum.elim p.1.ofLp p.2.ofLp) ∘ e)
      map_add' := fun p q ↦ by
        have hsum : (Sum.elim (p.1 + q.1).ofLp (p.2 + q.2).ofLp) ∘ e =
            (Sum.elim p.1.ofLp p.2.ofLp) ∘ e + (Sum.elim q.1.ofLp q.2.ofLp) ∘ e := by
          ext i; dsimp [Function.comp_def]; cases h : e i <;> rfl
        change S *ᵥ ((Sum.elim (p.1 + q.1).ofLp (p.2 + q.2).ofLp) ∘ e) =
          S *ᵥ ((Sum.elim p.1.ofLp p.2.ofLp) ∘ e) + S *ᵥ ((Sum.elim q.1.ofLp q.2.ofLp) ∘ e)
        rw [hsum, Matrix.mulVec_add]
      map_smul' := fun a p ↦ by
        have hsum : (Sum.elim (a • p.1).ofLp (a • p.2).ofLp) ∘ e =
            a • ((Sum.elim p.1.ofLp p.2.ofLp) ∘ e) := by
          ext i; dsimp [Function.comp_def]; cases h : e i <;> rfl
        change S *ᵥ ((Sum.elim (a • p.1).ofLp (a • p.2).ofLp) ∘ e) =
          a • S *ᵥ ((Sum.elim p.1.ofLp p.2.ofLp) ∘ e)
        rw [hsum, Matrix.mulVec_smul]
      invFun := fun x ↦
        (WithLp.toLp 2 ((S⁻¹ *ᵥ x) ∘ e.symm ∘ Sum.inl),
         WithLp.toLp 2 ((S⁻¹ *ᵥ x) ∘ e.symm ∘ Sum.inr))
      left_inv := fun p ↦ by
        dsimp only
        have hS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS_det)
        rw [Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]
        refine Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_) <;> simp
      right_inv := fun x ↦ by
        dsimp only
        have he : Sum.elim ((S⁻¹ *ᵥ x) ∘ e.symm ∘ Sum.inl) ((S⁻¹ *ᵥ x) ∘ e.symm ∘ Sum.inr) ∘ e =
            S⁻¹ *ᵥ x := by
          ext i; dsimp [Function.comp_def]
          cases h : e i with
          | inl a => dsimp; rw [← h, Equiv.symm_apply_apply]
          | inr b => dsimp; rw [← h, Equiv.symm_apply_apply]
        have hS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS_det)
        rw [he, Matrix.mulVec_mulVec, hS, Matrix.one_mulVec] }
  let phi : (H₁ × H₂) ≃L[ℝ] (Fin m → ℝ) := phiLin.toContinuousLinearEquiv
  refine ⟨k, σ, B₁, B₂, phi, Nat.sub_pos_iff_lt.mp hmk_pos, hmk_pos, hσ_pos, hσ_lt,
    hB₁, hB₂, fun p ↦ ?_⟩
  let v : Fin m → ℝ := (Sum.elim p.1.ofLp p.2.ofLp) ∘ e
  have hM_eq : M = B + σ • (1 : Matrix (Fin m) (Fin m) ℝ) := by dsimp [B]; rw [sub_add_cancel]
  have hSMS : S⁻¹ * M * S = (Matrix.fromBlocks B₁ 0 0 B₂).reindex e.symm e.symm +
      σ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [hM_eq, Matrix.mul_add, Matrix.add_mul, hblock, mul_smul_comm, smul_mul_assoc,
      Matrix.mul_one, Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS_det)]
  have hblock_v : ((Matrix.fromBlocks B₁ 0 0 B₂).reindex e.symm e.symm) *ᵥ v =
      (Sum.elim (B₁ *ᵥ p.1.ofLp) (B₂ *ᵥ p.2.ofLp)) ∘ e := by
    rw [Matrix.reindex_apply, Equiv.symm_symm]
    change ((Matrix.fromBlocks B₁ 0 0 B₂).submatrix e e) *ᵥ ((Sum.elim p.1.ofLp p.2.ofLp) ∘ e) = _
    rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    rfl
  have hprod_v : S⁻¹ *ᵥ (M *ᵥ phi p) =
      (Sum.elim (B₁ *ᵥ p.1.ofLp + σ • p.1.ofLp) (B₂ *ᵥ p.2.ofLp + σ • p.2.ofLp)) ∘ e := by
    change S⁻¹ *ᵥ (M *ᵥ (S *ᵥ v)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSMS, Matrix.add_mulVec,
      hblock_v, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i; dsimp [v, Function.comp_def]; cases e i <;> rfl
  change (WithLp.toLp 2 ((S⁻¹ *ᵥ (M *ᵥ phi p)) ∘ e.symm ∘ Sum.inl),
      WithLp.toLp 2 ((S⁻¹ *ᵥ (M *ᵥ phi p)) ∘ e.symm ∘ Sum.inr)) = _
  rw [hprod_v]
  refine Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_)
  · simp [Matrix.toEuclideanCLM_apply]
  · simp [Matrix.toEuclideanCLM_apply]

/-- **Lyapunov First Instability Theorem on `Fin m → ℝ`**: if `f : (Fin m → ℝ) → (Fin m → ℝ)`
satisfies `f x₀ = 0`, is locally Lipschitz near `x₀`, has Fréchet derivative
`LinearMap.toContinuousLinearMap M.mulVecLin` at `x₀`, and `M.charpoly` has a complex root `z₀`
with `0 < z₀.re`, then `x₀` is not Lyapunov stable for `f`. -/
theorem not_isLyapunovStable_of_hasFDerivAt_fin_exists_re_pos
    {m : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)} {x₀ : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap M.mulVecLin) x₀)
    (heig : ∃ z : ℂ, aeval z M.charpoly = 0 ∧ 0 < z.re) :
    ¬ IsLyapunovStable f x₀ := by
  obtain ⟨z₀, hz₀, hz₀_re⟩ := heig
  obtain ⟨k, σ, B₁, B₂, phi, _, hk, hσ_pos, _, hB₁, hB₂, hconj⟩ :=
    exists_shifted_blockDiagonal_cle hz₀ hz₀_re
  let H₁ := EuclideanSpace ℝ (Fin k)
  let H₂ := EuclideanSpace ℝ (Fin (m - k))
  have : Nonempty (Fin (m - k)) := ⟨⟨0, hk⟩⟩
  have hnt : Nontrivial H₂ := by
    refine ⟨⟨WithLp.toLp 2 (fun _ ↦ 1), 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun u : H₂ ↦ u ⟨0, hk⟩) h
    norm_num at h0
  let L₁ : H₁ →L[ℝ] H₁ := toEuclideanCLM (𝕜 := ℝ) B₁
  let L₂ : H₂ →L[ℝ] H₂ := toEuclideanCLM (𝕜 := ℝ) (-B₂)
  have hL₁ : L₁.IsHurwitzStable := (Matrix.isHurwitzStable_toEuclideanCLM_iff B₁).mpr hB₁
  have hL₂ : L₂.IsHurwitzStable := (Matrix.isHurwitzStable_toEuclideanCLM_iff (-B₂)).mpr hB₂
  let f₀ : (Fin m → ℝ) → (Fin m → ℝ) := fun x ↦ f (x + x₀)
  let g : (H₁ × H₂) → (H₁ × H₂) := fun p ↦ phi.symm (f₀ (phi p))
  let Alin : (H₁ × H₂) →L[ℝ] (H₁ × H₂) :=
    (L₁ + σ • ContinuousLinearMap.id ℝ H₁).prodMap (-L₂ + σ • ContinuousLinearMap.id ℝ H₂)
  have hAlin_eq : Alin = (phi.symm : (Fin m → ℝ) →L[ℝ] (H₁ × H₂)).comp
      ((LinearMap.toContinuousLinearMap M.mulVecLin).comp
        (phi : (H₁ × H₂) →L[ℝ] (Fin m → ℝ))) := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    change Alin p = phi.symm (M *ᵥ phi p)
    rw [hconj p]
    have hneg : -L₂ = toEuclideanCLM (𝕜 := ℝ) B₂ := by
      ext w i; simp [L₂]
    have hAlin_p : Alin p = (L₁ p.1 + σ • p.1, (-L₂) p.2 + σ • p.2) := rfl
    rw [hAlin_p, hneg]
  have hg' : HasFDerivAt g Alin 0 := by
    rw [hAlin_eq]
    exact phi.symm.hasFDerivAt.comp (0 : H₁ × H₂)
      ((show HasFDerivAt f (LinearMap.toContinuousLinearMap M.mulVecLin) (phi 0 + x₀) by
          simpa using hfderiv).comp (0 : H₁ × H₂) ((phi.hasFDerivAt (x := 0)).add_const x₀))
  have hglip : ∃ V ∈ 𝓝 (0 : H₁ × H₂), ∃ K' : ℝ≥0, LipschitzOnWith K' g V := by
    obtain ⟨U, hU, K, hK⟩ := hlip
    refine ⟨(fun p : H₁ × H₂ ↦ phi p + x₀) ⁻¹' U,
      (phi.continuous.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU),
      ‖(phi.symm : (Fin m → ℝ) →L[ℝ] (H₁ × H₂))‖₊ *
        (K * ‖(phi : (H₁ × H₂) →L[ℝ] (Fin m → ℝ))‖₊),
      phi.symm.lipschitzWith.comp_lipschitzOnWith (hK.comp
        (((isometry_add_right x₀).lipschitzWith.comp phi.lipschitzWith).weaken
          (by simp)).lipschitzOnWith (Set.mapsTo_preimage _ _))⟩
  intro hstab
  have hstab_f0 : IsLyapunovStable f₀ 0 := by
    refine isLyapunovStable_iff.mpr ⟨by simpa [f₀] using hf0, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδs⟩ := (isLyapunovStable_iff.mp hstab).2 ε hε
    refine ⟨δ, hδ, fun T hT y hy hy0 t ht ↦ ?_⟩
    have hx : IsLocalForwardODESol f univ (y 0 + x₀) T (fun s ↦ y s + x₀) :=
      ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ (hy.hasDerivWithinAt hs).add_const x₀⟩
    simpa only [add_sub_cancel_right, sub_zero] using
      hδs T hT (fun s ↦ y s + x₀) hx (by simpa using hy0) t ht
  have hstab_g : IsLyapunovStable g 0 := by
    simpa only [g, map_zero, ContinuousLinearEquiv.symm_symm] using
      (isLyapunovStable_conj_iff phi.symm f₀ 0).mpr hstab_f0
  exact not_isLyapunovStable_block_shifted hσ_pos hL₁ hL₂ (by simp [g, f₀, hf0]) hglip hg' hstab_g

/-- **General finite-dimensional Lyapunov First Instability Theorem (`ODE.IsLyapunovStable`)**:
if `f : E → E` on a finite-dimensional real normed space satisfies `f x₀ = 0`, is locally Lipschitz
near `x₀`, has Fréchet derivative `A` at `x₀`, and `(A : E →ₗ[ℝ] E).charpoly` has a complex root
`z` with `0 < z.re`, then `x₀` is not Lyapunov stable for `f`. -/
theorem not_isLyapunovStable_of_hasFDerivAt_exists_re_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (hfderiv : HasFDerivAt f A x₀)
    (heig : ∃ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ¬ IsLyapunovStable f x₀ := by
  let m := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  let e : E ≃L[ℝ] (Fin m → ℝ) := b.equivFun.toContinuousLinearEquiv
  let M : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  have hM_char : M.charpoly = (A : E →ₗ[ℝ] E).charpoly := LinearMap.charpoly_toMatrix _ b
  have hconj_lin : (e : E →L[ℝ] (Fin m → ℝ)).comp (A.comp (e.symm : (Fin m → ℝ) →L[ℝ] E)) =
      LinearMap.toContinuousLinearMap M.mulVecLin := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change b.equivFun (A (b.equivFun.symm v)) = M *ᵥ v
    have hrepr := LinearMap.toMatrix_mulVec_repr b b (A : E →ₗ[ℝ] E) (b.equivFun.symm v)
    change M *ᵥ b.equivFun (b.equivFun.symm v) = b.equivFun ((A : E →ₗ[ℝ] E) (b.equivFun.symm v))
      at hrepr
    rw [b.equivFun.apply_symm_apply v] at hrepr
    exact hrepr.symm
  let g : (Fin m → ℝ) → (Fin m → ℝ) := fun y ↦ e (f (e.symm y))
  have hgderiv : HasFDerivAt g (LinearMap.toContinuousLinearMap M.mulVecLin) (e x₀) := by
    rw [← hconj_lin]
    have hf' : HasFDerivAt f A (e.symm (e x₀)) := by simpa using hfderiv
    exact (e : E →L[ℝ] (Fin m → ℝ)).hasFDerivAt.comp (e x₀)
      (hf'.comp (e x₀) (e.symm : (Fin m → ℝ) →L[ℝ] E).hasFDerivAt)
  have hglip : ∃ V ∈ 𝓝 (e x₀), ∃ K' : ℝ≥0, LipschitzOnWith K' g V := by
    obtain ⟨U, hU, K, hK⟩ := hlip
    refine ⟨e.symm ⁻¹' U, e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU),
      ‖(e : E →L[ℝ] (Fin m → ℝ))‖₊ * (K * ‖(e.symm : (Fin m → ℝ) →L[ℝ] E)‖₊),
      e.lipschitzWith.comp_lipschitzOnWith
        (hK.comp e.symm.lipschitzWith.lipschitzOnWith (Set.mapsTo_preimage _ _))⟩
  intro hstab
  exact not_isLyapunovStable_of_hasFDerivAt_fin_exists_re_pos (by simp [g, hf0]) hglip hgderiv
    (by rwa [hM_char]) ((isLyapunovStable_conj_iff e f x₀).mpr hstab)

/-- **General finite-dimensional Lyapunov First Instability Theorem
(`ODE.IsLocallyAsymptoticallyStable`)**: under the hypotheses of
`ODE.not_isLyapunovStable_of_hasFDerivAt_exists_re_pos`, `x₀` is not locally asymptotically stable
for `f`. -/
theorem not_isLocallyAsymptoticallyStable_of_hasFDerivAt_exists_re_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (hfderiv : HasFDerivAt f A x₀)
    (heig : ∃ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ¬ IsLocallyAsymptoticallyStable f x₀ := fun h ↦
  not_isLyapunovStable_of_hasFDerivAt_exists_re_pos hf0 hlip hfderiv heig h.isLyapunovStable

/-- **Matrix-Jacobian Lyapunov First Instability Theorem on `ι → ℝ`**: if `f : (ι → ℝ) → (ι → ℝ)`
satisfies `f x₀ = 0`, is locally Lipschitz near `x₀`, has Fréchet derivative
`LinearMap.toContinuousLinearMap M.mulVecLin` at `x₀`, and `M.charpoly` has a complex root `z` with
`0 < z.re`, then `x₀` is not Lyapunov stable for `f`. -/
theorem not_isLyapunovStable_of_hasFDerivAt_matrix_exists_re_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {M : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap M.mulVecLin) x₀)
    (heig : ∃ z : ℂ, aeval z M.charpoly = 0 ∧ 0 < z.re) :
    ¬ IsLyapunovStable f x₀ :=
  not_isLyapunovStable_of_hasFDerivAt_exists_re_pos hf0 hlip hfderiv
    (by simpa only [Matrix.charpoly_toContinuousLinearMap_mulVecLin] using heig)

/-- **`C¹` Lyapunov First Instability Theorem (`ODE.IsLyapunovStable`)**: convenience version of
`ODE.not_isLyapunovStable_of_hasFDerivAt_exists_re_pos` assuming `ContDiffAt ℝ 1 f x₀`. -/
theorem not_isLyapunovStable_of_contDiffAt_exists_re_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀) (hfderiv : HasFDerivAt f A x₀)
    (heig : ∃ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ¬ IsLyapunovStable f x₀ :=
  let ⟨K, U, hU, hK⟩ := hf_c1.exists_lipschitzOnWith
  not_isLyapunovStable_of_hasFDerivAt_exists_re_pos hf0 ⟨U, hU, K, hK⟩ hfderiv heig

/-- **`C¹` Lyapunov First Instability Theorem (`ODE.IsLocallyAsymptoticallyStable`)**. -/
theorem not_isLocallyAsymptoticallyStable_of_contDiffAt_exists_re_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀) (hfderiv : HasFDerivAt f A x₀)
    (heig : ∃ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ¬ IsLocallyAsymptoticallyStable f x₀ := fun h ↦
  not_isLyapunovStable_of_contDiffAt_exists_re_pos hf0 hf_c1 hfderiv heig h.isLyapunovStable

/-- **`C¹` Matrix-Jacobian Lyapunov First Instability Theorem on `ι → ℝ`**. -/
theorem not_isLyapunovStable_of_contDiffAt_matrix_exists_re_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {M : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap M.mulVecLin) x₀)
    (heig : ∃ z : ℂ, aeval z M.charpoly = 0 ∧ 0 < z.re) :
    ¬ IsLyapunovStable f x₀ :=
  let ⟨K, U, hU, hK⟩ := hf_c1.exists_lipschitzOnWith
  not_isLyapunovStable_of_hasFDerivAt_matrix_exists_re_pos hf0 ⟨U, hU, K, hK⟩ hfderiv heig

/-- **Cubic Routh–Hurwitz violation instability theorem on `Fin 3 → ℝ` (locally Lipschitz)**:
if `f : (Fin 3 → ℝ) → (Fin 3 → ℝ)` vanishes at `x₀`, is locally Lipschitz near `x₀` with Fréchet
derivative `M` at `x₀`, and `M` satisfies any of the four Routh–Hurwitz violation conditions of
`Matrix.exists_re_pos_of_fin_three_of_violation`, then `x₀` is not Lyapunov stable for `f`. -/
theorem not_isLyapunovStable_fin_three_of_hasFDerivAt_violation
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap M.mulVecLin) x₀)
    (hviol : 0 < M.trace ∨ 0 < M.det ∨
      (M.det < 0 ∧ M.det < M.trace * M.principalMinorSum 2) ∨
      (M.det = 0 ∧ M.principalMinorSum 2 < 0)) :
    ¬ IsLyapunovStable f x₀ :=
  not_isLyapunovStable_of_hasFDerivAt_matrix_exists_re_pos hf0 hlip hfderiv
    (PaperLib.Matrix.exists_re_pos_of_fin_three_of_violation M hviol)

/-- **Cubic Routh–Hurwitz violation local asymptotic instability theorem on `Fin 3 → ℝ`
(locally Lipschitz)**: under the hypotheses of
`ODE.not_isLyapunovStable_fin_three_of_hasFDerivAt_violation`, `x₀` is not locally asymptotically
stable for `f`. -/
theorem not_isLocallyAsymptoticallyStable_fin_three_of_hasFDerivAt_violation
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap M.mulVecLin) x₀)
    (hviol : 0 < M.trace ∨ 0 < M.det ∨
      (M.det < 0 ∧ M.det < M.trace * M.principalMinorSum 2) ∨
      (M.det = 0 ∧ M.principalMinorSum 2 < 0)) :
    ¬ IsLocallyAsymptoticallyStable f x₀ := fun h ↦
  not_isLyapunovStable_fin_three_of_hasFDerivAt_violation hf0 hlip hfderiv hviol
    h.isLyapunovStable

/-- **`C¹` Cubic Routh–Hurwitz violation instability theorem (`ODE.IsLyapunovStable`)**:
convenience specialization of `ODE.not_isLyapunovStable_fin_three_of_hasFDerivAt_violation`
assuming `ContDiffAt ℝ 1 f x₀`. -/
theorem not_isLyapunovStable_fin_three_of_contDiffAt_violation
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap M.mulVecLin) x₀)
    (hviol : 0 < M.trace ∨ 0 < M.det ∨
      (M.det < 0 ∧ M.det < M.trace * M.principalMinorSum 2) ∨
      (M.det = 0 ∧ M.principalMinorSum 2 < 0)) :
    ¬ IsLyapunovStable f x₀ :=
  let ⟨K, U, hU, hK⟩ := hf_c1.exists_lipschitzOnWith
  not_isLyapunovStable_fin_three_of_hasFDerivAt_violation hf0 ⟨U, hU, K, hK⟩ hfderiv hviol

/-- **`C¹` Cubic Routh–Hurwitz violation local asymptotic instability theorem on `Fin 3 → ℝ`**. -/
theorem not_isLocallyAsymptoticallyStable_fin_three_of_contDiffAt_violation
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap M.mulVecLin) x₀)
    (hviol : 0 < M.trace ∨ 0 < M.det ∨
      (M.det < 0 ∧ M.det < M.trace * M.principalMinorSum 2) ∨
      (M.det = 0 ∧ M.principalMinorSum 2 < 0)) :
    ¬ IsLocallyAsymptoticallyStable f x₀ := fun h ↦
  not_isLyapunovStable_fin_three_of_contDiffAt_violation hf0 hf_c1 hfderiv hviol
    h.isLyapunovStable

end FirstInstability

/-! ### 4. Coupled Three-Dimensional Nonlinear Active and Sharpness Witnesses -/

section Witnesses

private lemma contDiff_proj_mul_proj {m : ℕ} (j k : Fin m) :
    ContDiff ℝ 1 (fun x : Fin m → ℝ ↦ x j * x k) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).contDiff.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).contDiff

private lemma contDiff_fin_three_linear_plus_quad (M : Matrix (Fin 3) (Fin 3) ℝ)
    {g : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hg0 : ContDiff ℝ 1 fun x ↦ g x 0)
    (hg1 : ContDiff ℝ 1 fun x ↦ g x 1)
    (hg2 : ContDiff ℝ 1 fun x ↦ g x 2) :
    ContDiff ℝ 1 (fun x ↦ M *ᵥ x + g x) :=
  (LinearMap.toContinuousLinearMap M.mulVecLin).contDiff.add
    (contDiff_pi.mpr fun i ↦ by fin_cases i <;> [exact hg0; exact hg1; exact hg2])

private lemma hasFDerivAt_proj_mul_proj_zero {m : ℕ} (j k : Fin m) :
    HasFDerivAt (fun x : Fin m → ℝ ↦ x j * x k) (0 : (Fin m → ℝ) →L[ℝ] ℝ) (0 : Fin m → ℝ) := by
  have hj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt
    (x := (0 : Fin m → ℝ))
  have hk := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).hasFDerivAt
    (x := (0 : Fin m → ℝ))
  simpa using hj.fun_mul hk

private lemma hasFDerivAt_fin_three_linear_plus_quad (M : Matrix (Fin 3) (Fin 3) ℝ)
    {g : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hg0 : HasFDerivAt (fun x ↦ g x 0) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0)
    (hg1 : HasFDerivAt (fun x ↦ g x 1) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0)
    (hg2 : HasFDerivAt (fun x ↦ g x 2) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0) :
    HasFDerivAt (fun x ↦ M *ᵥ x + g x) (LinearMap.toContinuousLinearMap M.mulVecLin) 0 := by
  have hpi : HasFDerivAt g (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (0 : Fin 3 → ℝ) := by
    rw [← ContinuousLinearMap.pi_zero]
    exact hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hg0; exact hg1; exact hg2]
  have hlin : HasFDerivAt (fun x : Fin 3 → ℝ ↦ M *ᵥ x)
      (LinearMap.toContinuousLinearMap M.mulVecLin) 0 :=
    (LinearMap.toContinuousLinearMap M.mulVecLin).hasFDerivAt (x := (0 : Fin 3 → ℝ))
  simpa only [add_zero] using hlin.fun_add hpi

/-- **Active coupled 3D nonlinear asymptotic stability witness**: the polynomial system
`f(x₀, x₁, x₂) = (-2 x₀ + x₁ + x₁ x₂, -x₀ - 2 x₁ + x₂ - x₀², x₀ - x₂ + x₀ x₂)` on `Fin 3 → ℝ`
has coupled non-diagonal, non-triangular Hurwitz-stable Jacobian at `0`, and is therefore both
Lyapunov stable and locally asymptotically stable at `0`. -/
private theorem isLocallyAsymptoticallyStable_coupledThreeDim_witness :
    let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i ↦
      match i with
      | 0 => -2 * x 0 + x 1 + x 1 * x 2
      | 1 => -x 0 - 2 * x 1 + x 2 - x 0 ^ 2
      | 2 => x 0 - x 2 + x 0 * x 2
    IsLyapunovStable f 0 ∧ IsLocallyAsymptoticallyStable f 0 := by
  intro f
  let J : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -2 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => -2 | 1, 2 => 1
      | 2, 0 => 1 | 2, 2 => -1 | _, _ => 0
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun x i ↦ if i = 0 then x 1 * x 2 else if i = 1 then -(x 0 ^ 2) else x 0 * x 2
  have hf_eq : f = fun x ↦ J *ᵥ x + g x := by
    ext x i; fin_cases i <;> simp [f, J, g, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) 0 := by
    rw [hf_eq]
    refine hasFDerivAt_fin_three_linear_plus_quad J ?_ ?_ ?_
    · simpa [g] using hasFDerivAt_proj_mul_proj_zero (m := 3) 1 2
    · simpa [g, sq] using (hasFDerivAt_proj_mul_proj_zero (m := 3) 0 0).fun_neg
    · simpa [g] using hasFDerivAt_proj_mul_proj_zero (m := 3) 0 2
  have hJ : J.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_three_iff, Matrix.trace_fin_three,
      Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three]
    norm_num [J]
  have hloc := isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    (by ext i; fin_cases i <;> simp [f]) hfderiv hJ
  exact ⟨hloc.isLyapunovStable, hloc⟩

/-- **Complex-conjugate positive-real-part 3D nonlinear instability witness**: the coupled 3D
nonlinear system `f(x₀, x₁, x₂) = (x₀ - x₁ + x₂ + x₁ x₂, x₀ + x₁ - x₀ x₂, -x₂ + x₀²)` has
Jacobian `M` at `0` with eigenvalues `1 ± i` and `-1`. Every real eigenvalue of `M` is strictly
negative (`r = -1`), yet `1 + i` has real part `1 > 0`, so `0` is neither Lyapunov stable nor
locally asymptotically stable for `f`. -/
private theorem not_isLyapunovStable_complexUnstableThreeDim_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => 1
        | 1, 0 => 1 | 1, 1 => 1
        | 2, 2 => -1 | _, _ => 0
    let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i ↦
      match i with
      | 0 => x 0 - x 1 + x 2 + x 1 * x 2
      | 1 => x 0 + x 1 - x 0 * x 2
      | 2 => -x 2 + x 0 ^ 2
    (∀ r : ℝ, M.charpoly.eval r = 0 → r < 0) ∧
    (aeval (1 + Complex.I) M.charpoly = 0 ∧ 0 < (1 + Complex.I).re) ∧
    ¬ IsLyapunovStable f 0 ∧ ¬ IsLocallyAsymptoticallyStable f 0 := by
  intro M f
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun x i ↦ if i = 0 then x 1 * x 2 else if i = 1 then -(x 0 * x 2) else x 0 ^ 2
  have hM_tr : M.trace = 1 := by rw [Matrix.trace_fin_three]; norm_num [M]
  have hM_m2 : M.principalMinorSum 2 = 0 := by
    rw [Matrix.principalMinorSum_two_fin_three]; norm_num [M]
  have hM_det : M.det = -2 := by rw [Matrix.det_fin_three]; norm_num [M]
  have heval_real (r : ℝ) : M.charpoly.eval r = (r + 1) * ((r - 1) ^ 2 + 1) := by
    rw [Matrix.eval_charpoly_fin_three, hM_tr, hM_m2, hM_det]; ring
  have haeval_cx : aeval (1 + Complex.I) M.charpoly = 0 := by
    rw [Matrix.aeval_charpoly_fin_three, hM_tr, hM_m2, hM_det]
    simp only [map_one, map_zero, map_neg, map_ofNat, zero_mul, add_zero]
    rw [show (1 + Complex.I) ^ 3 - (1 : ℂ) * (1 + Complex.I) ^ 2 - -(2 : ℂ) =
      ((1 + Complex.I) ^ 2 - 2 * (1 + Complex.I) + 2) * (1 + Complex.I + 1) by ring]
    have hq : (1 + Complex.I) ^ 2 - 2 * (1 + Complex.I) + 2 = 0 := by
      calc (1 + Complex.I) ^ 2 - 2 * (1 + Complex.I) + 2
          = 1 + 2 * Complex.I + Complex.I ^ 2 - 2 - 2 * Complex.I + 2 := by ring
        _ = 0 := by rw [Complex.I_sq]; ring
    rw [hq, zero_mul]
  have hf_eq : f = fun x ↦ M *ᵥ x + g x := by
    ext x i; fin_cases i <;> simp [f, M, g, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hf_c1 : ContDiffAt ℝ 1 f 0 := by
    rw [hf_eq]
    refine (contDiff_fin_three_linear_plus_quad M ?_ ?_ ?_).contDiffAt
    · simpa [g] using contDiff_proj_mul_proj (m := 3) 1 2
    · simpa [g] using (contDiff_proj_mul_proj (m := 3) 0 2).neg
    · simpa [g, sq] using contDiff_proj_mul_proj (m := 3) 0 0
  have hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap M.mulVecLin) 0 := by
    rw [hf_eq]
    refine hasFDerivAt_fin_three_linear_plus_quad M ?_ ?_ ?_
    · simpa [g] using hasFDerivAt_proj_mul_proj_zero (m := 3) 1 2
    · simpa [g] using (hasFDerivAt_proj_mul_proj_zero (m := 3) 0 2).fun_neg
    · simpa [g, sq] using hasFDerivAt_proj_mul_proj_zero (m := 3) 0 0
  have hnot_stab : ¬ IsLyapunovStable f 0 :=
    not_isLyapunovStable_of_contDiffAt_matrix_exists_re_pos
      (by ext i; fin_cases i <;> simp [f]) hf_c1 hfderiv
      ⟨1 + Complex.I, haeval_cx, by simp⟩
  refine ⟨fun r hr ↦ ?_, ⟨haeval_cx, by simp⟩, hnot_stab, fun h ↦ hnot_stab h.isLyapunovStable⟩
  rw [heval_real, mul_eq_zero] at hr
  rcases hr with hr1 | hsq
  · linarith
  · exfalso; nlinarith [sq_nonneg (r - 1)]

/-- **Sharpness witness for the cubic Hopf cross-inequality**: for the coupled 3D nonlinear system
`f(x₀, x₁, x₂) = (x₁ + x₀ x₂, x₂ - x₁², -2 x₀ - x₁ - x₂ + x₀ x₁)`, the Jacobian `M` at `0` has
`M.trace = -1 < 0`, `M.principalMinorSum 2 = 1 > 0`, and `M.det = -2 < 0`, satisfying all three
coefficient sign conditions while violating `M.trace * M.principalMinorSum 2 < M.det`
(`-1 > -2`); hence `0` is not Lyapunov stable for `f`. -/
private theorem not_isLyapunovStable_hopfViolationThreeDim_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        match i, j with
        | 0, 1 => 1 | 1, 2 => 1
        | 2, 0 => -2 | 2, 1 => -1 | 2, 2 => -1 | _, _ => 0
    let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i ↦
      match i with
      | 0 => x 1 + x 0 * x 2
      | 1 => x 2 - x 1 ^ 2
      | 2 => -2 * x 0 - x 1 - x 2 + x 0 * x 1
    M.trace < 0 ∧ 0 < M.principalMinorSum 2 ∧ M.det < 0 ∧
    M.det < M.trace * M.principalMinorSum 2 ∧
    ¬ IsLyapunovStable f 0 ∧ ¬ IsLocallyAsymptoticallyStable f 0 := by
  intro M f
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun x i ↦ if i = 0 then x 0 * x 2 else if i = 1 then -(x 1 ^ 2) else x 0 * x 1
  have hM_tr : M.trace = -1 := by rw [Matrix.trace_fin_three]; norm_num [M]
  have hM_m2 : M.principalMinorSum 2 = 1 := by
    rw [Matrix.principalMinorSum_two_fin_three]; norm_num [M]
  have hM_det : M.det = -2 := by rw [Matrix.det_fin_three]; norm_num [M]
  have hf_eq : f = fun x ↦ M *ᵥ x + g x := by
    ext x i; fin_cases i <;> simp [f, M, g, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hf_c1 : ContDiffAt ℝ 1 f 0 := by
    rw [hf_eq]
    refine (contDiff_fin_three_linear_plus_quad M ?_ ?_ ?_).contDiffAt
    · simpa [g] using contDiff_proj_mul_proj (m := 3) 0 2
    · simpa [g, sq] using (contDiff_proj_mul_proj (m := 3) 1 1).neg
    · simpa [g] using contDiff_proj_mul_proj (m := 3) 0 1
  have hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap M.mulVecLin) 0 := by
    rw [hf_eq]
    refine hasFDerivAt_fin_three_linear_plus_quad M ?_ ?_ ?_
    · simpa [g] using hasFDerivAt_proj_mul_proj_zero (m := 3) 0 2
    · simpa [g, sq] using (hasFDerivAt_proj_mul_proj_zero (m := 3) 1 1).fun_neg
    · simpa [g] using hasFDerivAt_proj_mul_proj_zero (m := 3) 0 1
  have hnot_stab : ¬ IsLyapunovStable f 0 :=
    not_isLyapunovStable_fin_three_of_contDiffAt_violation
      (by ext i; fin_cases i <;> simp [f]) hf_c1 hfderiv
      (Or.inr (Or.inr (Or.inl ⟨by rw [hM_det]; norm_num, by rw [hM_tr, hM_m2, hM_det]; norm_num⟩)))
  refine ⟨by rw [hM_tr]; norm_num, by rw [hM_m2]; norm_num, by rw [hM_det]; norm_num,
    by rw [hM_tr, hM_m2, hM_det]; norm_num, hnot_stab, fun h ↦ hnot_stab h.isLyapunovStable⟩

end Witnesses

end PaperLib.ODE
