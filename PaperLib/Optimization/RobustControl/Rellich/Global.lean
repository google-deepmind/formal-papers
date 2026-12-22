module

public import PaperLib.Optimization.RobustControl.Rellich.Puiseux
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Analytic.ConvergenceRadius
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Local and Global Rellich Hermitian Eigenvalue Perturbation Theorems

Proofs (under standard Lean axioms) of Franz Rellich's local real-analytic Hermitian eigenvalue
factorization theorem,
permutation rigidity on open intervals, and global continuations across compact intervals, open
intervals, half-lines `(a, +∞)`, `ℝ`, and `[0, +∞)`.

## Main declarations

- `RobustControl.exists_nonzero_mulVec_of_charpoly_isRoot`: nonzero eigenvector extraction for roots
  of the characteristic polynomial.
- `RobustControl.exists_analyticOnNhd_charpoly_eq_prod_of_isHermitian`: local Rellich
  factorization into real-analytic real eigenvalue branches near any point where an entrywise
  real-analytic family is Hermitian in a neighborhood.
- `RobustControl.rellich_perm_eq_of_Ioo`: permutation rigidity of real-analytic eigenvalue
  factorizations on nonempty open intervals.
- `RobustControl.exists_analyticOnNhd_charpoly_eq_prod_Icc_nhd`,
  `RobustControl.exists_analyticOnNhd_charpoly_eq_prod_Icc`,
  `RobustControl.exists_analyticOnNhd_charpoly_eq_prod_Ioo`,
  `RobustControl.exists_analyticOnNhd_charpoly_eq_prod_Ioi`,
  `RobustControl.exists_analyticOnNhd_charpoly_eq_prod_univ`,
  `RobustControl.exists_analyticOnNhd_charpoly_eq_prod_Ici_zero`: global Rellich continuations on
  compact intervals, open intervals, half-lines, `ℝ`, and `[0, +∞)`.

## References

* P. Apkarian, D. Noll, L. Ravanbod, *Non-smooth optimization for robust control of
  infinite-dimensional systems*, arXiv:1804.11320 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Polynomial Set
open scoped Matrix Matrix.Norms.L2Operator Real Topology InnerProductSpace ENNReal NNReal

namespace RobustControl

/-- Any complex root `μ` of `M.charpoly` admits a nonzero eigenvector `M.mulVec v = μ • v`. -/
theorem exists_nonzero_mulVec_of_charpoly_isRoot {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    {μ : ℂ} (hr : M.charpoly.IsRoot μ) : ∃ v : Fin d → ℂ, v ≠ 0 ∧ M.mulVec v = μ • v := by
  have hdet : (Matrix.scalar (Fin d) μ - M).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hr.eq_zero
  obtain ⟨v, hv0, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv0, ?_⟩
  have hsub : (Matrix.scalar (Fin d) μ).mulVec v = M.mulVec v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hmv; exact hmv
  have hsc : (Matrix.scalar (Fin d) μ).mulVec v = μ • v := by
    ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  exact (hsc.symm.trans hsub).symm

private lemma isHermitian_charpoly_isRoot_im_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) {μ : ℂ} (hr : M.charpoly.IsRoot μ) : μ.im = 0 := by
  obtain ⟨v, hv0, hmv⟩ := exists_nonzero_mulVec_of_charpoly_isRoot hr
  let w : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 v
  have hw0 : w ≠ 0 := fun h ↦ hv0 (congr_arg WithLp.ofLp h)
  have hMv : M.toEuclideanLin w = μ • w := by
    apply WithLp.ofLp_injective 2
    simpa [w, Matrix.toLpLin_apply] using hmv
  have hinner1 : ⟪w, M.toEuclideanLin w⟫_ℂ = μ * ((‖w‖ : ℂ) ^ 2) := by
    rw [hMv, inner_smul_right, inner_self_eq_norm_sq_to_K]; rfl
  have hadj : ⟪w, M.toEuclideanLin w⟫_ℂ = ⟪M.toEuclideanLin w, w⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]
  have hinner2 : ⟪M.toEuclideanLin w, w⟫_ℂ = starRingEnd ℂ μ * ((‖w‖ : ℂ) ^ 2) := by
    rw [hMv, inner_smul_left, inner_self_eq_norm_sq_to_K]; rfl
  have hnorm_ne : ((‖w‖ : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))
  have hconj : μ = starRingEnd ℂ μ :=
    mul_right_cancel₀ hnorm_ne (hinner1.symm.trans (hadj.trans hinner2))
  have him := congr_arg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

private lemma hermitian_sin_pow_ne_zero {N k : ℕ} (hN : 0 < N) (hndvd : ¬ N ∣ k) :
    (Complex.exp (↑(Real.pi / N) * Complex.I) ^ k).im ≠ 0 := by
  rw [← exp_natCast_mul]
  have harg : (k : ℂ) * (↑(Real.pi / N) * Complex.I) = ↑((k : ℝ) * Real.pi / N) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_im]
  intro hsin
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmul : (n : ℝ) * (N : ℝ) = (k : ℝ) := by
    have := congr_arg (fun x ↦ x * N / Real.pi) hn
    field_simp [Real.pi_ne_zero, hN0] at this
    exact this
  have hmulZ : (n : ℤ) * (N : ℤ) = (k : ℤ) := by exact_mod_cast hmul
  have hn0 : 0 ≤ n := by
    by_contra hlt; push Not at hlt
    have : (n : ℤ) * (N : ℤ) < 0 := mul_neg_of_neg_of_pos hlt (Int.natCast_pos.mpr hN)
    omega
  refine hndvd ⟨n.toNat, ?_⟩
  zify
  rw [Int.toNat_of_nonneg hn0, mul_comm]
  exact hmulZ.symm

private lemma finset_min_pos {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < r i) : ∃ δ, 0 < δ ∧ ∀ i ∈ s, δ ≤ r i := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, zero_lt_one, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert a s _ ih =>
    obtain ⟨δ₀, hδ₀, hle⟩ := ih fun i hi ↦ hr i (Finset.mem_insert_of_mem hi)
    refine ⟨min (r a) δ₀, lt_min (hr a (Finset.mem_insert_self a s)) hδ₀, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle i hi')

/-- **Local Rellich Theorem**: if
`A: ℝ → Matrix (Fin d) (Fin d) ℂ` is entrywise real-analytic at `ω₀` and Hermitian in a
neighborhood of `ω₀`, there exist `δ > 0` and real-analytic functions `λ_1, …, λ_d: ℝ → ℝ` on
`(ω₀ - δ, ω₀ + δ)` factoring `(A ω).charpoly = ∏ i, (X - C (λ_i ω: ℂ))`. -/
theorem exists_analyticOnNhd_charpoly_eq_prod_of_isHermitian {d : ℕ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℂ} {ω₀ : ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun ω ↦ A ω i j) ω₀)
    (hHerm : ∀ᶠ ω in 𝓝 ω₀, (A ω).IsHermitian) :
    ∃ δ, 0 < δ ∧ ∃ lam : Fin d → ℝ → ℝ,
      (∀ i, AnalyticOnNhd ℝ (lam i) (Ioo (ω₀ - δ) (ω₀ + δ))) ∧
      ∀ ω ∈ Ioo (ω₀ - δ) (ω₀ + δ), (A ω).charpoly = ∏ i, (X - C ((lam i ω : ℝ) : ℂ)) := by
  classical
  obtain ⟨ρ₀, hρ₀, hHermBall⟩ := Metric.eventually_nhds_iff.mp hHerm
  obtain ⟨ρc, hρc, AC, hAC, hACr⟩ := exists_matrix_complexification_at hA
  let ρ := min ρ₀ ρc
  have hρ : 0 < ρ := lt_min hρ₀ hρc
  have hHerm_s : ∀ s : ℝ, |s| < ρ → (A (ω₀ + s)).IsHermitian := fun s hs ↦
    hHermBall (by rw [Real.dist_eq]; simpa using lt_of_lt_of_le hs (min_le_left ρ₀ ρc))
  have hAC_s : ∀ s : ℝ, |s| < ρ → AC (s : ℂ) = A (ω₀ + s) := fun s hs ↦
    hACr s (lt_of_lt_of_le hs (min_le_right ρ₀ ρc))
  let P : ℂ → ℂ[X] := fun z ↦ (AC z).charpoly
  obtain ⟨N, r, hN, hr, hrN, η, hη, hfac⟩ := exists_analyticOnNhd_pow_splitting d P ρ hρ
    (fun k _ z hz ↦ analyticAt_coeff_charpoly
      (fun i j ↦ hAC i j z (ball_subset_ball (min_le_right ρ₀ ρc) hz)) k)
    (fun z _ ↦ ⟨(AC z).charpoly_monic, (AC z).charpoly_natDegree_eq_dim.trans (Fintype.card_fin d)⟩)
  let ζ : ℂ := Complex.exp (↑(Real.pi / N) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I (Real.pi / N)
  have hζ_powN : ζ ^ N = -1 := by
    dsimp only [ζ]
    rw [← exp_natCast_mul]
    have harg : (N : ℂ) * (↑(Real.pi / N) * Complex.I) = ↑Real.pi * Complex.I := by
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      push_cast; field_simp [hN0]
    rw [harg, Complex.exp_pi_mul_I]
  have hcollapse : ∀ i : Fin d, ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < r ∧ r₁ ≤ 1 ∧
      ∃ δ₁, 0 < δ₁ ∧ δ₁ ≤ r₁ ^ N ∧ ∃ fi : ℝ → ℝ,
        AnalyticOnNhd ℝ fi (Ioo (ω₀ - δ₁) (ω₀ + δ₁)) ∧
        (∀ s : ℝ, |s| < r₁ → (η i (s : ℂ)) = (fi (ω₀ + s ^ N) : ℂ)) ∧
        (∀ s : ℝ, |s| < r₁ → (η i (ζ * (s : ℂ))) = (fi (ω₀ - s ^ N) : ℂ)) := by
    intro i
    obtain ⟨p, rₚ, hp⟩ := hη i 0 (mem_ball_self hr)
    obtain ⟨r₁, hr₁_pos, hr₁_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
      (lt_min hp.r_pos (ENNReal.ofReal_pos.mpr (lt_min hr zero_lt_one)))
    have hr₁_real_pos : 0 < (r₁ : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr₁_pos)
    have hr₁_lt_min : (r₁ : ℝ) < min r 1 := by
      have := hr₁_lt.trans_le (min_le_right _ _)
      rwa [← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff (lt_min hr zero_lt_one)] at this
    have hr₁_lt_r : (r₁ : ℝ) < r := hr₁_lt_min.trans_le (min_le_left r 1)
    have hr₁_le_1 : (r₁ : ℝ) ≤ 1 := hr₁_lt_min.le.trans (min_le_right r 1)
    have hr₁_rad : (r₁ : ℝ≥0∞) < p.radius :=
      (hr₁_lt.trans_le (min_le_left _ _)).trans_le hp.r_le
    obtain ⟨C, _, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr₁_rad
    let a : ℕ → ℂ := fun k ↦ p k fun _ ↦ 1
    have ha_bd : ∀ k, ‖a k‖ * (r₁ : ℝ) ^ k ≤ C := fun k ↦ by
      calc ‖p k fun _ ↦ 1‖ * (r₁ : ℝ) ^ k
          ≤ (‖p k‖ * ∏ _ : Fin k, ‖(1 : ℂ)‖) * (r₁ : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right ((p k).le_opNorm _) (by positivity)
        _ = ‖p k‖ * (r₁ : ℝ) ^ k := by simp
        _ ≤ C := hC k
    have hp_sum : ∀ {t : ℂ}, ‖t‖ < (r₁ : ℝ) → HasSum (fun k ↦ a k * t ^ k) (η i t) := by
      intro t ht
      have hmem : t ∈ eball (0 : ℂ) rₚ := by
        rw [mem_eball_zero_iff]
        calc ‖t‖ₑ = (‖t‖₊ : ℝ≥0∞) := eNorm_eq_nnNorm t
          _ < (r₁ : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp ht)
          _ < rₚ := hr₁_lt.trans_le (min_le_left _ _)
      have hs := hp.hasSum hmem
      rw [zero_add] at hs
      refine hs.congr_fun fun k ↦ ?_
      have hvec : (fun _ : Fin k ↦ t) = fun _ : Fin k ↦ t • (1 : ℂ) := by funext; simp
      rw [hvec, (p k).map_smul_univ]
      simp [a, Finset.prod_const, mul_comm]
    let pIm : FormalMultilinearSeries ℝ ℝ ℝ :=
      FormalMultilinearSeries.ofScalars ℝ fun k ↦ (a k).im
    have hpIm_rad : (r₁ : ℝ≥0∞) ≤ pIm.radius := pIm.le_radius_of_bound C fun k ↦ by
      rw [FormalMultilinearSeries.ofScalars_norm]
      calc |(a k).im| * (r₁ : ℝ) ^ k ≤ ‖a k‖ * (r₁ : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (by positivity)
        _ ≤ C := ha_bd k
    have him_zero : ∀ k, (a k).im = 0 := by
      have hfps : HasFPowerSeriesOnBall (fun s : ℝ ↦ (η i (s : ℂ)).im) pIm 0 r₁ :=
        { r_le := hpIm_rad
          r_pos := hr₁_pos
          hasSum := fun {s} hs ↦ by
            have hs_abs : |s| < (r₁ : ℝ) := by
              rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal,
                ENNReal.ofReal_lt_ofReal_iff hr₁_real_pos] at hs
              exact hs
            have hsumC : HasSum (fun k ↦ a k * (s : ℂ) ^ k) (η i (s : ℂ)) :=
              hp_sum (by simpa [Complex.norm_real] using hs_abs)
            have hsumR := Complex.imCLM.hasSum hsumC
            rw [zero_add]
            refine hsumR.congr_fun fun k ↦ ?_
            rw [FormalMultilinearSeries.ofScalars_apply_eq]
            simp only [Complex.imCLM_apply, ← Complex.ofReal_pow, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul]
            ring }
      have hev : (fun s : ℝ ↦ (η i (s : ℂ)).im) =ᶠ[𝓝 (0 : ℝ)] 0 := by
        filter_upwards [ball_mem_nhds (0 : ℝ) hr₁_real_pos] with s hs
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
        have hsr : (s : ℂ) ∈ ball (0 : ℂ) r := by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
          exact hs.trans hr₁_lt_r
        have hsN : |s ^ N| < ρ := by
          rw [abs_pow]
          calc |s| ^ N < (r₁ : ℝ) ^ N := pow_lt_pow_left₀ hs (abs_nonneg s) hN.ne'
            _ ≤ r ^ N := pow_le_pow_left₀ hr₁_real_pos.le hr₁_lt_r.le N
            _ ≤ ρ := hrN
        have hrt : (AC ((s : ℂ) ^ N)).charpoly.IsRoot (η i (s : ℂ)) := by
          rw [IsRoot, show (AC ((s : ℂ) ^ N)).charpoly = P ((s : ℂ) ^ N) from rfl,
            hfac (s : ℂ) hsr, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
        have hEqMat : AC ((s : ℂ) ^ N) = A (ω₀ + s ^ N) := by
          rw [← Complex.ofReal_pow]; exact hAC_s (s ^ N) hsN
        exact isHermitian_charpoly_isRoot_im_zero (hHerm_s (s ^ N) hsN) (hEqMat ▸ hrt)
      have hp0 := hfps.hasFPowerSeriesAt.eq_zero_of_eventually hev
      intro k
      have hk := congrFun (congrArg (fun f : FormalMultilinearSeries ℝ ℝ ℝ ↦ fun n ↦ f n fun _ ↦ 1)
        hp0) k
      simpa [pIm, FormalMultilinearSeries.ofScalars_apply_eq] using hk
    let pRot : FormalMultilinearSeries ℝ ℝ ℝ :=
      FormalMultilinearSeries.ofScalars ℝ fun k ↦ (a k * ζ ^ k).im
    have hpRot_rad : (r₁ : ℝ≥0∞) ≤ pRot.radius := pRot.le_radius_of_bound C fun k ↦ by
      rw [FormalMultilinearSeries.ofScalars_norm]
      calc |(a k * ζ ^ k).im| * (r₁ : ℝ) ^ k ≤ ‖a k * ζ ^ k‖ * (r₁ : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (by positivity)
        _ = ‖a k‖ * (r₁ : ℝ) ^ k := by rw [norm_mul, norm_pow, hζ_norm, one_pow, mul_one]
        _ ≤ C := ha_bd k
    have hrot_zero : ∀ k, (a k * ζ ^ k).im = 0 := by
      have hfps : HasFPowerSeriesOnBall (fun s : ℝ ↦ (η i (ζ * (s : ℂ))).im) pRot 0 r₁ :=
        { r_le := hpRot_rad
          r_pos := hr₁_pos
          hasSum := fun {s} hs ↦ by
            have hs_abs : |s| < (r₁ : ℝ) := by
              rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal,
                ENNReal.ofReal_lt_ofReal_iff hr₁_real_pos] at hs
              exact hs
            have hnorm_prod : ‖ζ * (s : ℂ)‖ < (r₁ : ℝ) := by
              simpa [norm_mul, hζ_norm, Complex.norm_real] using hs_abs
            have hsumR := Complex.imCLM.hasSum (hp_sum hnorm_prod)
            rw [zero_add]
            refine hsumR.congr_fun fun k ↦ ?_
            rw [FormalMultilinearSeries.ofScalars_apply_eq]
            simp only [Complex.imCLM_apply, mul_pow, ← Complex.ofReal_pow,
              Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul]
            ring }
      have hev : (fun s : ℝ ↦ (η i (ζ * (s : ℂ))).im) =ᶠ[𝓝 (0 : ℝ)] 0 := by
        filter_upwards [ball_mem_nhds (0 : ℝ) hr₁_real_pos] with s hs
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
        have hsr : ζ * (s : ℂ) ∈ ball (0 : ℂ) r := by
          rw [mem_ball_zero_iff, norm_mul, hζ_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact hs.trans hr₁_lt_r
        have hsN : |-(s ^ N)| < ρ := by
          rw [abs_neg, abs_pow]
          calc |s| ^ N < (r₁ : ℝ) ^ N := pow_lt_pow_left₀ hs (abs_nonneg s) hN.ne'
            _ ≤ r ^ N := pow_le_pow_left₀ hr₁_real_pos.le hr₁_lt_r.le N
            _ ≤ ρ := hrN
        have hrt : (AC ((ζ * (s : ℂ)) ^ N)).charpoly.IsRoot (η i (ζ * (s : ℂ))) := by
          rw [IsRoot, show (AC ((ζ * (s : ℂ)) ^ N)).charpoly = P ((ζ * (s : ℂ)) ^ N) from rfl,
            hfac (ζ * (s : ℂ)) hsr, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
        have hpow_eq : (ζ * (s : ℂ)) ^ N = ((-(s ^ N) : ℝ) : ℂ) := by
          rw [mul_pow, hζ_powN, neg_one_mul, Complex.ofReal_neg, Complex.ofReal_pow]
        have hEqMat : AC ((ζ * (s : ℂ)) ^ N) = A (ω₀ + -(s ^ N)) := by
          rw [hpow_eq]; exact hAC_s (-(s ^ N)) hsN
        exact isHermitian_charpoly_isRoot_im_zero (hHerm_s (-(s ^ N)) hsN) (hEqMat ▸ hrt)
      have hp0 := hfps.hasFPowerSeriesAt.eq_zero_of_eventually hev
      intro k
      have hk := congrFun (congrArg (fun f : FormalMultilinearSeries ℝ ℝ ℝ ↦ fun n ↦ f n fun _ ↦ 1)
        hp0) k
      simpa [pRot, FormalMultilinearSeries.ofScalars_apply_eq] using hk
    have hvanish : ∀ k, ¬ N ∣ k → a k = 0 := by
      intro k hndvd
      have ha_re : a k = ((a k).re : ℂ) := Complex.ext rfl (him_zero k)
      have him0 : (a k * ζ ^ k).im = (a k).re * (ζ ^ k).im := by
        rw [ha_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have hre0 : (a k).re = 0 :=
        (mul_eq_zero.mp (him0.symm.trans (hrot_zero k))).resolve_right
          (hermitian_sin_pow_ne_zero hN hndvd)
      exact ha_re.trans (by simp [hre0])
    let b : ℕ → ℝ := fun m ↦ (a (m * N)).re
    let pLam : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ b
    let δ₁ : ℝ := (r₁ : ℝ) ^ N
    have hδ₁pos : 0 < δ₁ := pow_pos hr₁_real_pos N
    let r₁pow : ℝ≥0 := r₁ ^ N
    have hpLam_rad : (r₁pow : ℝ≥0∞) ≤ pLam.radius := pLam.le_radius_of_bound C fun m ↦ by
      rw [FormalMultilinearSeries.ofScalars_norm]
      calc |b m| * (r₁pow : ℝ) ^ m = |(a (m * N)).re| * (r₁ : ℝ) ^ (m * N) := by
            simp only [b, r₁pow, NNReal.coe_pow, ← pow_mul, mul_comm N m]
        _ ≤ ‖a (m * N)‖ * (r₁ : ℝ) ^ (m * N) :=
            mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (by positivity)
        _ ≤ C := ha_bd (m * N)
    let fi : ℝ → ℝ := fun ω ↦ pLam.sum (ω - ω₀)
    have hinj : Function.Injective (fun m : ℕ ↦ m * N) :=
      fun m₁ m₂ heq ↦ mul_right_cancel₀ hN.ne' heq
    refine ⟨r₁, hr₁_real_pos, hr₁_lt_r, hr₁_le_1, δ₁, hδ₁pos, le_rfl, fi, fun ω hω ↦ ?_,
      fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hmem : ω - ω₀ ∈ eball (0 : ℝ) pLam.radius := by
        rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs]
        have habs : |ω - ω₀| < δ₁ := abs_lt.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩
        exact (ENNReal.ofReal_lt_ofReal_iff hδ₁pos |>.mpr habs).trans_le
          (by simpa [r₁pow, δ₁] using hpLam_rad)
      exact (pLam.analyticOnNhd _ hmem).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl
    · have hsr : ‖(s : ℂ)‖ < (r₁ : ℝ) := by simpa [Complex.norm_real] using hs
      have hzero : ∀ k, k ∉ Set.range (fun m : ℕ ↦ m * N) → a k * (s : ℂ) ^ k = 0 := fun k hk ↦ by
        rw [hvanish k (fun ⟨m, hm⟩ ↦ hk ⟨m, (hm.trans (mul_comm N m)).symm⟩), zero_mul]
      have hsum_sub : HasSum (fun m ↦ a (m * N) * (s : ℂ) ^ (m * N)) (η i (s : ℂ)) :=
        (Function.Injective.hasSum_iff (f := fun k ↦ a k * (s : ℂ) ^ k) hinj hzero).mpr
          (hp_sum hsr)
      have hmem_eb : s ^ N ∈ eball (0 : ℝ) pLam.radius := by
        rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, abs_pow]
        calc ENNReal.ofReal (|s| ^ N) < ENNReal.ofReal δ₁ :=
              ENNReal.ofReal_lt_ofReal_iff hδ₁pos |>.mpr (pow_lt_pow_left₀ hs (abs_nonneg s) hN.ne')
          _ ≤ pLam.radius := by simpa [r₁pow, δ₁] using hpLam_rad
      have hsum_fi : HasSum (fun m ↦ ((b m * (s ^ N) ^ m : ℝ) : ℂ))
          (fi (ω₀ + s ^ N) : ℂ) := by
        have hs' := Complex.ofRealCLM.hasSum (pLam.hasSum hmem_eb)
        have hs'' : HasSum (fun m ↦ ((b m * (s ^ N) ^ m : ℝ) : ℂ))
            ((pLam.sum (s ^ N) : ℝ) : ℂ) := hs'.congr_fun fun m ↦ by
          simp only [Complex.ofRealCLM_apply, pLam, FormalMultilinearSeries.ofScalars_apply_eq,
            smul_eq_mul, mul_comm]
        simpa [fi, add_sub_cancel_left] using hs''
      refine hsum_sub.unique (hsum_fi.congr_fun fun m ↦ ?_)
      have ha_re : a (m * N) = (b m : ℂ) := Complex.ext rfl (him_zero (m * N))
      rw [ha_re, pow_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_mul]
    · have hsr : ‖ζ * (s : ℂ)‖ < (r₁ : ℝ) := by
        simpa [norm_mul, hζ_norm, Complex.norm_real] using hs
      have hzero : ∀ k, k ∉ Set.range (fun m : ℕ ↦ m * N) →
          a k * (ζ * (s : ℂ)) ^ k = 0 := fun k hk ↦ by
        rw [hvanish k (fun ⟨m, hm⟩ ↦ hk ⟨m, (hm.trans (mul_comm N m)).symm⟩), zero_mul]
      have hsum_sub : HasSum (fun m ↦ a (m * N) * (ζ * (s : ℂ)) ^ (m * N))
          (η i (ζ * (s : ℂ))) :=
        (Function.Injective.hasSum_iff (f := fun k ↦ a k * (ζ * (s : ℂ)) ^ k) hinj hzero).mpr
          (hp_sum hsr)
      have hmem_eb : -(s ^ N) ∈ eball (0 : ℝ) pLam.radius := by
        rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, abs_neg, abs_pow]
        calc ENNReal.ofReal (|s| ^ N) < ENNReal.ofReal δ₁ :=
              ENNReal.ofReal_lt_ofReal_iff hδ₁pos |>.mpr (pow_lt_pow_left₀ hs (abs_nonneg s) hN.ne')
          _ ≤ pLam.radius := by simpa [r₁pow, δ₁] using hpLam_rad
      have hsum_fi : HasSum (fun m ↦ ((b m * (-(s ^ N)) ^ m : ℝ) : ℂ))
          (fi (ω₀ - s ^ N) : ℂ) := by
        have hs' := Complex.ofRealCLM.hasSum (pLam.hasSum hmem_eb)
        have hs'' : HasSum (fun m ↦ ((b m * (-(s ^ N)) ^ m : ℝ) : ℂ))
            ((pLam.sum (-(s ^ N)) : ℝ) : ℂ) := hs'.congr_fun fun m ↦ by
          simp only [Complex.ofRealCLM_apply, pLam, FormalMultilinearSeries.ofScalars_apply_eq,
            smul_eq_mul, mul_comm]
        simpa [fi, sub_eq_add_neg, add_sub_cancel_left] using hs''
      refine hsum_sub.unique (hsum_fi.congr_fun fun m ↦ ?_)
      have ha_re : a (m * N) = (b m : ℂ) := Complex.ext rfl (him_zero (m * N))
      have hpow : (ζ * (s : ℂ)) ^ (m * N) = (((-(s ^ N)) ^ m : ℝ) : ℂ) :=
        calc (ζ * (s : ℂ)) ^ (m * N)
            = ((ζ * (s : ℂ)) ^ N) ^ m := by rw [mul_comm m N, pow_mul]
          _ = (ζ ^ N * (s : ℂ) ^ N) ^ m := by rw [mul_pow]
          _ = (-(s : ℂ) ^ N) ^ m := by rw [hζ_powN, neg_one_mul]
          _ = (((-(s ^ N)) ^ m : ℝ) : ℂ) := by norm_cast
      rw [ha_re, hpow, Complex.ofReal_mul]
  choose r₁ hr₁_pos hr₁_lt hr₁_le1 δ₁ hδ₁_pos hδ₁_le fi hfi_ana hfi_pos hfi_neg using hcollapse
  obtain ⟨δ₀, hδ₀pos, hδ₀le⟩ := finset_min_pos Finset.univ δ₁ fun i _ ↦ hδ₁_pos i
  let δ := min δ₀ (r ^ N)
  have hδpos : 0 < δ := lt_min hδ₀pos (pow_pos hr N)
  have hδle1 : ∀ i : Fin d, δ ≤ δ₁ i := fun i ↦
    (min_le_left _ _).trans (hδ₀le i (Finset.mem_univ i))
  have hδle2 : δ ≤ r ^ N := min_le_right _ _
  refine ⟨δ, hδpos, fi, fun i ω hω ↦ hfi_ana i ω
    ⟨by linarith [hω.1, hδle1 i], by linarith [hω.2, hδle1 i]⟩, fun ω hω ↦ ?_⟩
  rcases le_or_gt ω₀ ω with hge | hlt
  · let t : ℝ := ω - ω₀
    have ht0 : 0 ≤ t := sub_nonneg.mpr hge
    let s : ℝ := Real.rpow t (1 / (N : ℝ))
    have hs0 : 0 ≤ s := Real.rpow_nonneg ht0 _
    have hsN : s ^ N = t := by
      have hmul := (Real.rpow_mul ht0 (1 / (N : ℝ)) (N : ℝ)).symm
      rw [Real.rpow_natCast, one_div_mul_cancel (Nat.cast_ne_zero.mpr hN.ne'),
        Real.rpow_one] at hmul
      exact hmul
    have hlt_r₁ : ∀ i : Fin d, |s| < r₁ i := fun i ↦ by
      rw [abs_of_nonneg hs0]
      by_contra hnot; push Not at hnot
      have hpow := pow_le_pow_left₀ (hr₁_pos i).le hnot N
      rw [hsN] at hpow; linarith [hω.2, hδle1 i, hδ₁_le i]
    have hsr : (s : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
      by_contra hnot; push Not at hnot
      have hpow := pow_le_pow_left₀ hr.le hnot N
      rw [hsN] at hpow; linarith [hω.2, hδle2]
    have hs_rho : |s ^ N| < ρ := by
      rw [hsN, abs_of_nonneg ht0]
      exact (by linarith [hω.2] : t < δ).trans_le (hδle2.trans hrN)
    rw [show ω = ω₀ + s ^ N by simp [t, hsN], ← hAC_s (s ^ N) hs_rho, Complex.ofReal_pow,
      show (AC ((s : ℂ) ^ N)).charpoly = P ((s : ℂ) ^ N) from rfl, hfac (s : ℂ) hsr]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hfi_pos i s (hlt_r₁ i)]
  · let t : ℝ := ω₀ - ω
    have ht0 : 0 < t := sub_pos.mpr hlt
    let s : ℝ := Real.rpow t (1 / (N : ℝ))
    have hs0 : 0 ≤ s := Real.rpow_nonneg ht0.le _
    have hsN : s ^ N = t := by
      have hmul := (Real.rpow_mul ht0.le (1 / (N : ℝ)) (N : ℝ)).symm
      rw [Real.rpow_natCast, one_div_mul_cancel (Nat.cast_ne_zero.mpr hN.ne'),
        Real.rpow_one] at hmul
      exact hmul
    have hlt_r₁ : ∀ i : Fin d, |s| < r₁ i := fun i ↦ by
      rw [abs_of_nonneg hs0]
      by_contra hnot; push Not at hnot
      have hpow := pow_le_pow_left₀ (hr₁_pos i).le hnot N
      rw [hsN] at hpow; linarith [hω.1, hδle1 i, hδ₁_le i]
    have hsr : ζ * (s : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_mul, hζ_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hs0]
      by_contra hnot; push Not at hnot
      have hpow := pow_le_pow_left₀ hr.le hnot N
      rw [hsN] at hpow; linarith [hω.1, hδle2]
    have hs_rho : |-(s ^ N)| < ρ := by
      rw [abs_neg, hsN, abs_of_nonneg ht0.le]
      exact (by linarith [hω.1] : t < δ).trans_le (hδle2.trans hrN)
    have hpow_eq : (ζ * (s : ℂ)) ^ N = ((-(s ^ N) : ℝ) : ℂ) := by
      rw [mul_pow, hζ_powN, neg_one_mul, Complex.ofReal_neg, Complex.ofReal_pow]
    rw [show ω = ω₀ + -(s ^ N) by simp [t, hsN], ← hAC_s (-(s ^ N)) hs_rho, ← hpow_eq,
      show (AC ((ζ * (s : ℂ)) ^ N)).charpoly = P ((ζ * (s : ℂ)) ^ N) from rfl,
      hfac (ζ * (s : ℂ)) hsr]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← sub_eq_add_neg ω₀ (s ^ N), hfi_neg i s (hlt_r₁ i)]

private lemma count_map_ofReal_finset {ι : Type*} (s : Finset ι) (c : ι → ℝ) (x : ℝ) :
    Multiset.count (x : ℂ) (s.val.map fun i ↦ (c i : ℂ)) =
      (s.filter fun i ↦ c i = x).card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.count_cons,
      Finset.filter_insert]
    by_cases h : c a = x
    · simp [ha, ih, h]
    · simp [ih, h, Ne.symm h, Complex.ofReal_inj]

private lemma roots_prod_X_sub_C_perm {d : ℕ} {a b : Fin d → ℝ}
    (h : ∏ i : Fin d, (X - C (a i : ℂ)) = ∏ j : Fin d, (X - C (b j : ℂ))) :
    ∃ σ : Equiv.Perm (Fin d), ∀ i, a i = b (σ i) := by
  classical
  have hroots : ∀ (c : Fin d → ℝ),
      (∏ i : Fin d, (X - C (c i : ℂ))).roots = (Finset.univ : Finset (Fin d)).val.map
        fun i ↦ (c i : ℂ) := fun c ↦ by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have heq : (Finset.univ : Finset (Fin d)).val.map (fun i ↦ (a i : ℂ)) =
      (Finset.univ : Finset (Fin d)).val.map (fun j ↦ (b j : ℂ)) := by
    rw [← hroots a, ← hroots b, h]
  have hmem : ∀ x : ℝ, (Finset.univ.filter fun i ↦ a i = x).card =
      (Finset.univ.filter fun j ↦ b j = x).card := fun x ↦ by
    have hc := congr_arg (Multiset.count (x : ℂ)) heq
    rwa [count_map_ofReal_finset, count_map_ofReal_finset] at hc
  have hex : ∀ x : ℝ,
      ∃ e : ↥(Finset.univ.filter fun i ↦ a i = x) ≃ ↥(Finset.univ.filter fun j ↦ b j = x),
        True := fun x ↦
    ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hmem x), trivial⟩
  choose e _ using hex
  let fwd_at : ∀ x : ℝ, ∀ i : Fin d, a i = x → Fin d := fun x i hi ↦
    (e x ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).val
  let fwd : Fin d → Fin d := fun i ↦ fwd_at (a i) i rfl
  have hfwd_eq : ∀ i, b (fwd i) = a i := fun i ↦
    (Finset.mem_filter.mp
      (e (a i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩).property).2
  have hfwd_inj : Function.Injective fwd := by
    intro i₁ i₂ heq
    have hb_eq : a i₁ = a i₂ := by rw [← hfwd_eq i₁, ← hfwd_eq i₂, heq]
    have hkey : ∀ (x : ℝ) (j₁ j₂ : Fin d) (hj₁ : a j₁ = x) (hj₂ : a j₂ = x),
        fwd_at x j₁ hj₁ = fwd_at x j₂ hj₂ → j₁ = j₂ := fun x j₁ j₂ hj₁ hj₂ hfeq ↦ by
      have hsub : (⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁⟩⟩ :
          ↥(Finset.univ.filter fun k ↦ a k = x)) =
          ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hj₂⟩⟩ :=
        (e x).injective (Subtype.ext hfeq)
      exact congr_arg Subtype.val hsub
    have heq' : fwd_at (a i₁) i₁ rfl = fwd_at (a i₁) i₂ hb_eq.symm := by
      dsimp only [fwd] at heq
      have : ∀ (x : ℝ) (hx : a i₂ = x), fwd_at x i₂ hx = fwd_at (a i₂) i₂ rfl := by
        rintro x rfl; rfl
      rw [this (a i₁) hb_eq.symm]
      exact heq
    exact hkey (a i₁) i₁ i₂ rfl hb_eq.symm heq'
  exact ⟨Equiv.ofBijective fwd ((Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hfwd_inj, rfl⟩),
    fun i ↦ (hfwd_eq i).symm⟩

/-- **Permutation Rigidity on Open Intervals**: if two real-analytic tuples factor the same monic
polynomial family pointwise on a nonempty open interval `(u, v)`, they agree up to a single
constant permutation `σ` on all of `(u, v)`. -/
theorem rellich_perm_eq_of_Ioo {d : ℕ} {u v : ℝ} (huv : u < v) {lam μ : Fin d → ℝ → ℝ}
    (hlam : ∀ i, AnalyticOnNhd ℝ (lam i) (Ioo u v))
    (hmu : ∀ j, AnalyticOnNhd ℝ (μ j) (Ioo u v))
    (heq : ∀ ω ∈ Ioo u v,
      ∏ i, (X - C ((lam i ω : ℝ) : ℂ)) = ∏ j, (X - C ((μ j ω : ℝ) : ℂ))) :
    ∃ σ : Equiv.Perm (Fin d), ∀ ω ∈ Ioo u v, ∀ i, lam i ω = μ (σ i) ω := by
  classical
  cases d with
  | zero => exact ⟨Equiv.refl _, fun _ _ i ↦ Fin.elim0 i⟩
  | succ d' =>
    let cnt : ℝ → ℕ := fun ω ↦ (Finset.univ.image (fun i : Fin (d' + 1) ↦ lam i ω)).card
    let K : Finset ℕ := (Finset.range (d' + 2)).filter fun k ↦ ∃ ω ∈ Ioo u v, cnt ω = k
    have hKne : K.Nonempty := by
      have hmid : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
      refine ⟨cnt ((u + v) / 2), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, _, hmid, rfl⟩⟩
      exact (Finset.card_image_le.trans (by simp)).trans_lt (Nat.lt_succ_self _)
    obtain ⟨ω₁, hω₁, hω₁_eq⟩ := (Finset.mem_filter.mp (K.max'_mem hKne)).2
    have hω₁_max : ∀ ω ∈ Ioo u v, cnt ω ≤ cnt ω₁ := fun ω hω ↦ by
      rw [hω₁_eq]
      exact Finset.le_max' K _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        ((Finset.card_image_le.trans (by simp)).trans_lt (Nat.lt_succ_self _)), ω, hω, rfl⟩)
    have hsame_split : ∀ (f : Fin (d' + 1) → ℝ → ℝ),
        (∀ i, AnalyticOnNhd ℝ (f i) (Ioo u v)) →
        (∀ ω ∈ Ioo u v, (Finset.univ.image (fun i ↦ f i ω)).card ≤ cnt ω₁) →
        (Finset.univ.image (fun i ↦ f i ω₁)).card = cnt ω₁ →
        ∀ i i', f i ω₁ = f i' ω₁ → ∀ ω ∈ Ioo u v, f i ω = f i' ω := by
      intro f hf hf_max hf_eq i i' hii'
      have hev : ∀ᶠ ω in 𝓝 ω₁, f i ω = f i' ω := by
        by_contra hnot
        let pairs := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin (d' + 1) × Fin (d' + 1) ↦
          f p.1 ω₁ ≠ f p.2 ω₁
        have hsep : ∀ᶠ ω in 𝓝 ω₁, (ω ∈ Ioo u v) ∧
            ∀ p ∈ pairs, f p.1 ω ≠ f p.2 ω :=
          Filter.Eventually.and (isOpen_Ioo.mem_nhds hω₁)
            ((Filter.eventually_all_finset pairs).mpr fun p hp ↦
              (((hf p.1 ω₁ hω₁).continuousAt.sub (hf p.2 ω₁ hω₁).continuousAt).eventually_ne
                (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)).mono fun _ hx h ↦
                hx (sub_eq_zero.mpr h))
        obtain ⟨ω₂, ⟨hω₂_mem, hω₂_sep⟩, hω₂_ne⟩ :=
          (hsep.and_frequently (Filter.not_eventually.mp hnot)).exists
        let F : Finset (Fin (d' + 1)) := Finset.univ.filter fun k ↦ ∀ j < k, f j ω₁ ≠ f k ω₁
        have hF_inj : Set.InjOn (fun k ↦ f k ω₁) F := fun a ha b hb hab ↦ by
          rcases lt_trichotomy a b with h | rfl | h
          · exact False.elim ((Finset.mem_filter.mp hb).2 a h hab)
          · rfl
          · exact False.elim ((Finset.mem_filter.mp ha).2 b h hab.symm)
        have hF_img : F.image (fun k ↦ f k ω₁) = Finset.univ.image (fun k ↦ f k ω₁) := by
          ext y; simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, -, rfl⟩; exact ⟨k, rfl⟩
          · rintro ⟨k, rfl⟩
            let S := Finset.univ.filter fun j ↦ f j ω₁ = f k ω₁
            have hSne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
            let j₀ := S.min' hSne
            refine ⟨j₀, fun m hm hmeq ↦ ?_, (Finset.mem_filter.mp (S.min'_mem hSne)).2⟩
            exact (not_lt_of_ge (S.min'_le m (Finset.mem_filter.mpr
              ⟨Finset.mem_univ m, hmeq.trans (Finset.mem_filter.mp (S.min'_mem hSne)).2⟩))) hm
        have hF_card : F.card = cnt ω₁ := by
          rw [← hf_eq, ← hF_img, Finset.card_image_of_injOn hF_inj]
        let S₀ := F.filter fun j ↦ f j ω₁ = f i ω₁
        have hS₀ne : S₀.Nonempty := by
          obtain ⟨j, hjF, hj⟩ := Finset.mem_image.mp (hF_img ▸ Finset.mem_image_of_mem _
            (Finset.mem_univ i))
          exact ⟨j, Finset.mem_filter.mpr ⟨hjF, hj⟩⟩
        obtain ⟨k₀, hk₀⟩ := hS₀ne
        have hk₀F := (Finset.mem_filter.mp hk₀).1
        have hk₀_val := (Finset.mem_filter.mp hk₀).2
        obtain ⟨k₁, hk₁_val, hk₁_ne⟩ : ∃ k₁, f k₁ ω₁ = f i ω₁ ∧ f k₁ ω₂ ≠ f k₀ ω₂ := by
          by_cases h1 : f i ω₂ = f k₀ ω₂
          · exact ⟨i', hii'.symm, fun h2 ↦ hω₂_ne (h1.trans h2.symm)⟩
          · exact ⟨i, rfl, h1⟩
        have hk₁_notF : k₁ ∉ F := fun hk₁F ↦ by
          have : k₁ = k₀ := hF_inj hk₁F hk₀F (hk₁_val.trans hk₀_val.symm)
          exact hk₁_ne (by rw [this])
        have hF2_inj : Set.InjOn (fun k ↦ f k ω₂)
            ((insert k₁ F : Finset (Fin (d' + 1))) : Set (Fin (d' + 1))) := by
          intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_insert] at ha hb
          rcases ha with ha_eq | haF <;> rcases hb with hb_eq | hbF
          · exact ha_eq.trans hb_eq.symm
          · rw [ha_eq] at hab ⊢
            by_cases hbk : b = k₀
            · exact False.elim (hk₁_ne (hbk ▸ hab))
            · have hne1 : f k₁ ω₁ ≠ f b ω₁ := fun heq ↦ hbk <|
                hF_inj hbF hk₀F (heq.symm.trans (hk₁_val.trans hk₀_val.symm))
              exact False.elim (hω₂_sep (k₁, b) (Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne1⟩) hab)
          · rw [hb_eq] at hab ⊢
            by_cases hak : a = k₀
            · exact False.elim (hk₁_ne (hak ▸ hab.symm))
            · have hne1 : f a ω₁ ≠ f k₁ ω₁ := fun heq ↦ hak <|
                hF_inj haF hk₀F (heq.trans (hk₁_val.trans hk₀_val.symm))
              exact False.elim (hω₂_sep (a, k₁) (Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne1⟩) hab)
          · by_contra hne
            have hne1 : f a ω₁ ≠ f b ω₁ := fun heq ↦ hne (hF_inj haF hbF heq)
            exact hω₂_sep (a, b) (Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne1⟩) hab
        have hle2 : (insert k₁ F).card ≤ (Finset.univ.image fun k ↦ f k ω₂).card := by
          rw [← Finset.card_image_of_injOn hF2_inj]
          exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
        rw [Finset.card_insert_of_notMem hk₁_notF, hF_card] at hle2
        linarith [hf_max ω₂ hω₂_mem]
      exact (hf i).eqOn_of_preconnected_of_frequently_eq (hf i') isPreconnected_Ioo hω₁
        (hev.filter_mono nhdsWithin_le_nhds).frequently
    have hcnt_mu : ∀ ω ∈ Ioo u v, (Finset.univ.image fun j ↦ μ j ω).card = cnt ω := fun ω hω ↦ by
      have hall : Finset.univ.image (fun j ↦ (μ j ω : ℂ)) =
          Finset.univ.image (fun i ↦ (lam i ω : ℂ)) := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        have hrt : (∏ j, (X - C (μ j ω : ℂ))).IsRoot z ↔
            (∏ i, (X - C (lam i ω : ℂ))).IsRoot z := by rw [heq ω hω]
        simp only [IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff,
          Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero] at hrt
        constructor
        · rintro ⟨j, hj⟩; obtain ⟨i, hi⟩ := hrt.mp ⟨j, hj.symm⟩; exact ⟨i, hi.symm⟩
        · rintro ⟨i, hi⟩; obtain ⟨j, hj⟩ := hrt.mpr ⟨i, hi.symm⟩; exact ⟨j, hj.symm⟩
      have himg : (Finset.univ.image fun j ↦ μ j ω).image Complex.ofReal =
          (Finset.univ.image fun i ↦ lam i ω).image Complex.ofReal := by
        rw [Finset.image_image, Finset.image_image]; exact hall
      simpa only [Finset.card_image_of_injective _ Complex.ofReal_injective] using
        congr_arg Finset.card himg
    have hlam_eq := hsame_split lam hlam hω₁_max rfl
    have hmu_eq := hsame_split μ hmu (fun ω hω ↦ (hcnt_mu ω hω).le.trans (hω₁_max ω hω))
      (hcnt_mu ω₁ hω₁)
    obtain ⟨σ, hσ⟩ := roots_prod_X_sub_C_perm (heq ω₁ hω₁)
    refine ⟨σ, fun ω hω i ↦ ?_⟩
    let bad := Finset.univ.filter fun j : Fin (d' + 1) ↦ μ j ω₁ ≠ lam i ω₁
    have hev : ∀ᶠ t in 𝓝 ω₁, lam i t = μ (σ i) t := by
      have hsep : ∀ᶠ t in 𝓝 ω₁, ∀ j ∈ bad, lam i t ≠ μ j t :=
        (Filter.eventually_all_finset bad).mpr fun j hj ↦
          (((hlam i ω₁ hω₁).continuousAt.sub (hmu j ω₁ hω₁).continuousAt).eventually_ne
            (sub_ne_zero.mpr (Finset.mem_filter.mp hj).2.symm)).mono fun _ hx h ↦
            hx (sub_eq_zero.mpr h)
      filter_upwards [isOpen_Ioo.mem_nhds hω₁, hsep] with t ht hnot
      have hrt : (∏ j, (X - C (μ j t : ℂ))).IsRoot (lam i t : ℂ) := by
        rw [← heq t ht, IsRoot, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      simp only [IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff, eval_sub, eval_X, eval_C,
        sub_eq_zero, Finset.mem_univ, true_and, Complex.ofReal_inj] at hrt
      obtain ⟨j, hj⟩ := hrt
      have hj_eq : μ j ω₁ = lam i ω₁ := by
        by_contra hne
        exact hnot j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩) hj
      exact hj.trans (hmu_eq j (σ i) (hj_eq.trans (hσ i)) t ht)
    exact (hlam i).eqOn_of_preconnected_of_frequently_eq (hmu (σ i)) isPreconnected_Ioo hω₁
      (hev.filter_mono nhdsWithin_le_nhds).frequently hω

private def hermitianPart {d : ℕ} (A : ℝ → Matrix (Fin d) (Fin d) ℂ) (ω : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (1 / 2 : ℂ) • (A ω + (A ω)ᴴ)

private lemma hermitianPart_isHermitian {d : ℕ} (A : ℝ → Matrix (Fin d) (Fin d) ℂ) (ω : ℝ) :
    (hermitianPart A ω).IsHermitian := by
  rw [Matrix.IsHermitian, hermitianPart, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  congr 1; simp

private lemma hermitianPart_eq_of_isHermitian {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℂ} {ω : ℝ}
    (h : (A ω).IsHermitian) : hermitianPart A ω = A ω := by
  rw [hermitianPart, h.eq, ← two_smul ℂ (A ω), smul_smul]; norm_num

private lemma analyticOnNhd_hermitianPart {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℂ} {U : Set ℝ}
    (hA : ∀ i j, AnalyticOnNhd ℝ (fun ω ↦ A ω i j) U) :
    ∀ i j, AnalyticOnNhd ℝ (fun ω ↦ hermitianPart A ω i j) U := fun i j ω hω ↦ by
  have h1 : AnalyticAt ℝ (fun ω ↦ A ω i j) ω := hA i j ω hω
  have h2 : AnalyticAt ℝ (fun ω ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) (A ω j i)) ω :=
    (Complex.conjCLE.analyticAt _).comp (hA j i ω hω)
  have heq : (fun ω ↦ hermitianPart A ω i j) =
      fun ω ↦ ((1 / 2 : ℝ) : ℂ) * (A ω i j + Complex.conjCLE (A ω j i)) := by
    ext t; simp [hermitianPart, Matrix.conjTranspose_apply]
  rw [heq]
  exact analyticAt_const.mul (h1.add h2)

private lemma exists_analyticOnNhd_charpoly_eq_prod_hermitianPart_Icc {d : ℕ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℂ} {U : Set ℝ} {c e : ℝ}
    (hce : c ≤ e) (hUo : IsOpen U) (hU : Icc c e ⊆ U)
    (hA : ∀ i j, AnalyticOnNhd ℝ (fun ω ↦ A ω i j) U) :
    ∃ V : Set ℝ, IsOpen V ∧ Icc c e ⊆ V ∧ V ⊆ U ∧ ∃ lam : Fin d → ℝ → ℝ,
      (∀ i, AnalyticOnNhd ℝ (lam i) V) ∧
      ∀ ω ∈ V, (hermitianPart A ω).charpoly = ∏ i, (X - C ((lam i ω : ℝ) : ℂ)) := by
  classical
  let H := hermitianPart A
  have hHana := analyticOnNhd_hermitianPart hA
  have hHherm : ∀ ω, (H ω).IsHermitian := hermitianPart_isHermitian A
  let covers : ℝ → Prop := fun x ↦ x ∈ Icc c e ∧
    ∃ l r : ℝ, l < c ∧ x < r ∧ Ioo l r ⊆ U ∧ ∃ lam : Fin d → ℝ → ℝ,
      (∀ i, AnalyticOnNhd ℝ (lam i) (Ioo l r)) ∧
      ∀ ω ∈ Ioo l r, (H ω).charpoly = ∏ i, (X - C ((lam i ω : ℝ) : ℂ))
  let S : Set ℝ := {x | covers x}
  obtain ⟨δc, hδc, lamc, hlamc_ana, hlamc_fac⟩ :=
    exists_analyticOnNhd_charpoly_eq_prod_of_isHermitian (fun i j ↦ hHana i j c (hU ⟨le_rfl, hce⟩))
      (Filter.Eventually.of_forall hHherm)
  obtain ⟨εc, hεc, hεc_sub⟩ := Metric.isOpen_iff.mp hUo c (hU ⟨le_rfl, hce⟩)
  let dc := min δc εc
  have hdc : 0 < dc := lt_min hδc hεc
  have hcS : c ∈ S := by
    refine ⟨⟨le_rfl, hce⟩, c - dc, c + dc, by linarith, by linarith, fun ω hω ↦ hεc_sub ?_,
      lamc, fun i ↦ (hlamc_ana i).mono (Ioo_subset_Ioo (by linarith [min_le_left δc εc])
        (by linarith [min_le_left δc εc])), fun ω hω ↦ hlamc_fac ω ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hω.1, min_le_right δc εc], by linarith [hω.2, min_le_right δc εc]⟩
    · exact ⟨by linarith [hω.1, min_le_left δc εc], by linarith [hω.2, min_le_left δc εc]⟩
  have hSbdd : BddAbove S := ⟨e, fun x hx ↦ hx.1.2⟩
  let x₀ := sSup S
  have hx₀_Icc : x₀ ∈ Icc c e :=
    ⟨le_csSup hSbdd hcS, csSup_le ⟨c, hcS⟩ fun x hx ↦ hx.1.2⟩
  obtain ⟨δ₀, hδ₀, μ, hμ_ana, hμ_fac⟩ :=
    exists_analyticOnNhd_charpoly_eq_prod_of_isHermitian (fun i j ↦ hHana i j x₀ (hU hx₀_Icc))
      (Filter.Eventually.of_forall hHherm)
  obtain ⟨ε₀, hε₀, hε₀_sub⟩ := Metric.isOpen_iff.mp hUo x₀ (hU hx₀_Icc)
  let d₀ := min δ₀ ε₀
  have hd₀ : 0 < d₀ := lt_min hδ₀ hε₀
  have hIoo₀_sub : Ioo (x₀ - d₀) (x₀ + d₀) ⊆ U := fun ω hω ↦ hε₀_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hω.1, min_le_right δ₀ ε₀], by linarith [hω.2, min_le_right δ₀ ε₀]⟩
  have hμ_sub : ∀ i, AnalyticOnNhd ℝ (μ i) (Ioo (x₀ - d₀) (x₀ + d₀)) := fun i ↦
    (hμ_ana i).mono (Ioo_subset_Ioo (by linarith [min_le_left δ₀ ε₀])
      (by linarith [min_le_left δ₀ ε₀]))
  have hμ_fac' : ∀ ω ∈ Ioo (x₀ - d₀) (x₀ + d₀),
      (H ω).charpoly = ∏ i, (X - C ((μ i ω : ℝ) : ℂ)) := fun ω hω ↦
    hμ_fac ω ⟨by linarith [hω.1, min_le_left δ₀ ε₀], by linarith [hω.2, min_le_left δ₀ ε₀]⟩
  have hextend : ∃ l r : ℝ, l < c ∧ min e (x₀ + d₀ / 2) < r ∧ Ioo l r ⊆ U ∧
      ∃ lam : Fin d → ℝ → ℝ, (∀ i, AnalyticOnNhd ℝ (lam i) (Ioo l r)) ∧
      ∀ ω ∈ Ioo l r, (H ω).charpoly = ∏ i, (X - C ((lam i ω : ℝ) : ℂ)) := by
    by_cases hxc : x₀ = c
    · refine ⟨c - d₀, c + d₀, by linarith, ?_,
        by simpa [hxc] using hIoo₀_sub, μ, by simpa [hxc] using hμ_sub,
        by simpa [hxc] using hμ_fac'⟩
      have : min e (x₀ + d₀ / 2) ≤ x₀ + d₀ / 2 := min_le_right _ _
      linarith
    · have hc_lt : c < x₀ := lt_of_le_of_ne hx₀_Icc.1 (Ne.symm hxc)
      obtain ⟨x₁, hx₁S, hx₁_gt⟩ := exists_lt_of_lt_csSup ⟨c, hcS⟩
        (max_lt hc_lt (by linarith : x₀ - d₀ < x₀))
      have hx₁_gt' : c < x₁ ∧ x₀ - d₀ < x₁ := max_lt_iff.mp hx₁_gt
      obtain ⟨hx₁Icc, l₁, r₁, hl₁c, hx₁r₁, hU₁, lam₁, hlam₁_ana, hlam₁_fac⟩ := hx₁S
      by_cases hbig : x₀ + d₀ ≤ r₁
      · refine ⟨l₁, r₁, hl₁c, lt_of_le_of_lt (min_le_right _ _) (by linarith), hU₁,
          lam₁, hlam₁_ana, hlam₁_fac⟩
      · push Not at hbig
        let u := max l₁ (x₀ - d₀)
        have huv : u < r₁ := max_lt ((hl₁c.trans_le hx₁Icc.1).trans hx₁r₁)
          (hx₁_gt'.2.trans hx₁r₁)
        obtain ⟨σ, hσ⟩ := rellich_perm_eq_of_Ioo huv
          (fun i ↦ (hlam₁_ana i).mono (Ioo_subset_Ioo (le_max_left _ _) le_rfl))
          (fun i ↦ (hμ_sub i).mono (Ioo_subset_Ioo (le_max_right _ _) hbig.le))
          fun ω hω ↦ (hlam₁_fac ω ⟨(le_max_left _ _).trans_lt hω.1, hω.2⟩).symm.trans
            (hμ_fac' ω ⟨(le_max_right _ _).trans_lt hω.1, hω.2.trans hbig⟩)
        let lam' : Fin d → ℝ → ℝ := fun i ω ↦ if ω < r₁ then lam₁ i ω else μ (σ i) ω
        refine ⟨l₁, x₀ + d₀, hl₁c, lt_of_le_of_lt (min_le_right _ _) (by linarith),
          fun ω hω ↦ ?_, lam', fun i ω hω ↦ ?_, fun ω hω ↦ ?_⟩
        · by_cases hlt : ω < r₁
          · exact hU₁ ⟨hω.1, hlt⟩
          · have hgt : x₀ - d₀ < ω := by linarith [hx₁_gt'.2, hx₁r₁, hlt]
            exact hIoo₀_sub ⟨hgt, hω.2⟩
        · by_cases hlt : ω < r₁
          · refine (hlam₁_ana i ω ⟨hω.1, hlt⟩).congr ?_
            filter_upwards [Iio_mem_nhds hlt] with t ht
            simp [lam', Set.mem_Iio.mp ht]
          · have hu_lt : u < ω := by
              have h1 : l₁ < x₁ := hl₁c.trans_le hx₁Icc.1
              have : u < x₁ := max_lt h1 hx₁_gt'.2
              linarith [hx₁r₁, hlt]
            refine ((hμ_sub (σ i)) ω ⟨(le_max_right _ _).trans_lt hu_lt, hω.2⟩).congr ?_
            filter_upwards [Ioo_mem_nhds hu_lt hω.2] with t ht
            dsimp only [lam']; split_ifs with ht1
            · exact (hσ t ⟨ht.1, ht1⟩ i).symm
            · rfl
        · dsimp only [lam']; split_ifs with hlt
          · exact hlam₁_fac ω ⟨hω.1, hlt⟩
          · have hgt : x₀ - d₀ < ω := by linarith [hx₁_gt'.2, hx₁r₁, hlt]
            rw [hμ_fac' ω ⟨hgt, hω.2⟩]
            exact (Equiv.prod_comp σ fun j ↦ (X - C ((μ j ω : ℝ) : ℂ))).symm
  obtain ⟨l, r, hlc, hxr, hUsub, lam, hlam_ana, hlam_fac⟩ := hextend
  have hx₀_eq_e : x₀ = e := by
    by_contra hne
    have hlt : x₀ < e := lt_of_le_of_ne hx₀_Icc.2 hne
    have hmemS : min e (x₀ + d₀ / 2) ∈ S :=
      ⟨⟨hx₀_Icc.1.trans (le_min hlt.le (by linarith)), min_le_left _ _⟩,
        l, r, hlc, hxr, hUsub, lam, hlam_ana, hlam_fac⟩
    have hle := le_csSup hSbdd hmemS
    have : x₀ < min e (x₀ + d₀ / 2) := lt_min hlt (by linarith)
    linarith
  have hxr' : e < r := by
    rw [hx₀_eq_e, min_eq_left (by linarith : e ≤ e + d₀ / 2)] at hxr
    exact hxr
  have hIcc_sub : Icc c e ⊆ Ioo l r := fun ω hω ↦ ⟨hlc.trans_le hω.1, hω.2.trans_lt hxr'⟩
  exact ⟨Ioo l r, isOpen_Ioo, hIcc_sub, hUsub, lam, hlam_ana, hlam_fac⟩

/-- **Global Rellich Continuation on Compact Intervals (Open-Neighborhood Form)**: if `A` is
entrywise real-analytic and Hermitian on an open neighborhood `U` of `[c, e]`, there exists an
open neighborhood `V ⊆ U` of `[c, e]` supporting global real-analytic eigenvalue branches factoring
`(A ω).charpoly` throughout `V`. -/
theorem exists_analyticOnNhd_charpoly_eq_prod_Icc_nhd {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {U : Set ℝ} {c e : ℝ} (hce : c ≤ e) (hUo : IsOpen U) (hU : Icc c e ⊆ U)
    (hA : ∀ i j, AnalyticOnNhd ℝ (fun ω ↦ A ω i j) U)
    (hHerm : ∀ ω ∈ U, (A ω).IsHermitian) :
    ∃ V : Set ℝ, IsOpen V ∧ Icc c e ⊆ V ∧ V ⊆ U ∧ ∃ lam : Fin d → ℝ → ℝ,
      (∀ i, AnalyticOnNhd ℝ (lam i) V) ∧
      ∀ ω ∈ V, (A ω).charpoly = ∏ i, (X - C ((lam i ω : ℝ) : ℂ)) := by
  obtain ⟨V, hVo, hIV, hVU, lam, hana, hfac⟩ :=
    exists_analyticOnNhd_charpoly_eq_prod_hermitianPart_Icc hce hUo hU hA
  exact ⟨V, hVo, hIV, hVU, lam, hana, fun ω hω ↦ by
    rw [← hermitianPart_eq_of_isHermitian (hHerm ω (hVU hω))]
    exact hfac ω hω⟩

/-- **Global Rellich Continuation on Compact Intervals**: if `A`
is entrywise real-analytic on an open neighborhood `U` of `[c, e]` and Hermitian on `[c, e]`, there
is an open neighborhood `V ⊆ U` of `[c, e]` supporting global real-analytic eigenvalue branches
factoring `(A ω).charpoly` on `[c, e]`. -/
theorem exists_analyticOnNhd_charpoly_eq_prod_Icc {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {U : Set ℝ} {c e : ℝ} (hce : c ≤ e) (hUo : IsOpen U) (hU : Icc c e ⊆ U)
    (hA : ∀ i j, AnalyticOnNhd ℝ (fun ω ↦ A ω i j) U)
    (hHerm : ∀ ω ∈ Icc c e, (A ω).IsHermitian) :
    ∃ V : Set ℝ, IsOpen V ∧ Icc c e ⊆ V ∧ V ⊆ U ∧ ∃ lam : Fin d → ℝ → ℝ,
      (∀ i, AnalyticOnNhd ℝ (lam i) V) ∧
      ∀ ω ∈ Icc c e, (A ω).charpoly = ∏ i, (X - C ((lam i ω : ℝ) : ℂ)) := by
  obtain ⟨V, hVo, hIV, hVU, lam, hana, hfac⟩ :=
    exists_analyticOnNhd_charpoly_eq_prod_hermitianPart_Icc hce hUo hU hA
  exact ⟨V, hVo, hIV, hVU, lam, hana, fun ω hω ↦ by
    rw [← hermitianPart_eq_of_isHermitian (hHerm ω hω)]
    exact hfac ω (hIV hω)⟩

private structure RellichExhaustStage (d : ℕ) (H : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (c e : ℕ → ℝ) (n : ℕ) where
  lam : Fin d → ℝ → ℝ
  hAna : ∀ i, AnalyticOnNhd ℝ (lam i) (Ioo (c n) (e n))
  hFac : ∀ ω ∈ Ioo (c n) (e n), (H ω).charpoly = ∏ i, (X - C ((lam i ω : ℝ) : ℂ))

private theorem exists_analyticOnNhd_charpoly_eq_prod_exhaustion {d : ℕ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℂ} {U : Set ℝ} {c e : ℕ → ℝ}
    (hUo : IsOpen U) (hce : ∀ n, c n < e n) (hc_anti : ∀ n, c (n + 1) ≤ c n)
    (he_mono : ∀ n, e n ≤ e (n + 1)) (hSub : ∀ n, Icc (c n) (e n) ⊆ U)
    (hA : ∀ i j, AnalyticOnNhd ℝ (fun ω ↦ A ω i j) U)
    (hHerm : ∀ ω ∈ ⋃ n, Ioo (c n) (e n), (A ω).IsHermitian) :
    ∃ lam : Fin d → ℝ → ℝ,
      (∀ i, AnalyticOnNhd ℝ (lam i) (⋃ n, Ioo (c n) (e n))) ∧
      ∀ ω ∈ ⋃ n, Ioo (c n) (e n), (A ω).charpoly = ∏ i, (X - C ((lam i ω : ℝ) : ℂ)) := by
  classical
  let H := hermitianPart A
  have base_stage : ∀ n, RellichExhaustStage d H c e n := fun n ↦ by
    have hres := exists_analyticOnNhd_charpoly_eq_prod_hermitianPart_Icc (hce n).le hUo (hSub n) hA
    exact ⟨hres.choose_spec.2.2.2.choose,
      fun i ↦ (hres.choose_spec.2.2.2.choose_spec.1 i).mono
        (Ioo_subset_Icc_self.trans hres.choose_spec.2.1),
      fun ω hω ↦ hres.choose_spec.2.2.2.choose_spec.2 ω
        (hres.choose_spec.2.1 (Ioo_subset_Icc_self hω))⟩
  have advance : ∀ n, ∀ s : RellichExhaustStage d H c e n,
      Σ' t : RellichExhaustStage d H c e (n + 1),
        ∀ ω ∈ Ioo (c n) (e n), ∀ i, t.lam i ω = s.lam i ω := fun n s ↦ by
    let b := base_stage (n + 1)
    have hsub : Ioo (c n) (e n) ⊆ Ioo (c (n + 1)) (e (n + 1)) :=
      Ioo_subset_Ioo (hc_anti n) (he_mono n)
    have hex : ∃ σ : Equiv.Perm (Fin d),
        ∀ ω ∈ Ioo (c n) (e n), ∀ i, s.lam i ω = b.lam (σ i) ω :=
      rellich_perm_eq_of_Ioo (hce n) s.hAna (fun j ↦ (b.hAna j).mono hsub)
        fun ω hω ↦ (s.hFac ω hω).symm.trans (b.hFac ω (hsub hω))
    let σ := Classical.choose hex
    have hσ := Classical.choose_spec hex
    exact ⟨⟨fun i ω ↦ b.lam (σ i) ω, fun i ↦ b.hAna (σ i), fun ω hω ↦ by
        rw [b.hFac ω hω]
        exact (Equiv.prod_comp σ fun j ↦ (X - C ((b.lam j ω : ℝ) : ℂ))).symm⟩,
      fun ω hω i ↦ (hσ ω hω i).symm⟩
  let seq : ∀ n, RellichExhaustStage d H c e n :=
    @Nat.rec (fun n ↦ RellichExhaustStage d H c e n) (base_stage 0) fun n s ↦ (advance n s).1
  have hstep : ∀ n, ∀ ω ∈ Ioo (c n) (e n), ∀ i, (seq (n + 1)).lam i ω = (seq n).lam i ω :=
    fun n ↦ (advance n (seq n)).2
  have hmono_sub : ∀ {m n}, m ≤ n → Ioo (c m) (e m) ⊆ Ioo (c n) (e n) := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (Ioo_subset_Ioo (hc_anti _) (he_mono _))
  have hmono_eq : ∀ {m n}, m ≤ n → ∀ ω ∈ Ioo (c m) (e m), ∀ i,
      (seq n).lam i ω = (seq m).lam i ω := by
    intro m n hmn ω hω i
    induction hmn with
    | refl => rfl
    | @step k hk ih => exact (hstep k ω (hmono_sub hk hω) i).trans ih
  let lam : Fin d → ℝ → ℝ := fun i ω ↦
    if h : ∃ n, ω ∈ Ioo (c n) (e n) then (seq (Nat.find h)).lam i ω else 0
  refine ⟨lam, fun i ω hω ↦ ?_, fun ω hω ↦ ?_⟩
  · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hω
    refine ((seq n₀).hAna i ω hn₀).congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hn₀] with t ht
    have hex : ∃ n, t ∈ Ioo (c n) (e n) := ⟨n₀, ht⟩
    have hle : Nat.find hex ≤ n₀ := Nat.find_min' hex ht
    dsimp only [lam]
    split_ifs
    exact hmono_eq hle t (Nat.find_spec hex) i
  · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hω
    have hex : ∃ n, ω ∈ Ioo (c n) (e n) := ⟨n₀, hn₀⟩
    have hmem := Nat.find_spec hex
    rw [← hermitianPart_eq_of_isHermitian (hHerm ω hω)]
    rw [(seq (Nat.find hex)).hFac ω hmem]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [lam]
    split_ifs
    rfl

/-- **Global Rellich Continuation on Open Intervals `(a, b)`**. -/
theorem exists_analyticOnNhd_charpoly_eq_prod_Ioo {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {a b : ℝ} (hab : a < b)
    (hA : ∀ i j, AnalyticOnNhd ℝ (fun ω ↦ A ω i j) (Ioo a b))
    (hHerm : ∀ ω ∈ Ioo a b, (A ω).IsHermitian) :
    ∃ lam : Fin d → ℝ → ℝ,
      (∀ i, AnalyticOnNhd ℝ (lam i) (Ioo a b)) ∧
      ∀ ω ∈ Ioo a b, (A ω).charpoly = ∏ i, (X - C ((lam i ω : ℝ) : ℂ)) := by
  let m := (a + b) / 2
  let c : ℕ → ℝ := fun n ↦ a + (m - a) / (n + 2 : ℝ)
  let e : ℕ → ℝ := fun n ↦ b - (b - m) / (n + 2 : ℝ)
  have hma : 0 < m - a := by dsimp only [m]; linarith
  have hbm : 0 < b - m := by dsimp only [m]; linarith
  have hUnion : (⋃ n, Ioo (c n) (e n)) = Ioo a b := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · rintro ⟨n, h1, h2⟩
      have hc_gt : a < c n := by
        dsimp only [c]; linarith [div_pos hma (by positivity : (0 : ℝ) < n + 2)]
      have he_lt : e n < b := by
        dsimp only [e]; linarith [div_pos hbm (by positivity : (0 : ℝ) < n + 2)]
      exact ⟨hc_gt.trans h1, h2.trans he_lt⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (by positivity : 0 < (ω - a) / (m - a))
      obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (by positivity : 0 < (b - ω) / (b - m))
      let n := max n₁ n₂
      refine ⟨n, ?_, ?_⟩
      · have hdiv : 1 / ((n : ℝ) + 2) < (ω - a) / (m - a) :=
          (one_div_le_one_div_of_le (by positivity) (by
            have : (n₁ : ℝ) ≤ n := Nat.cast_le.mpr (le_max_left _ _)
            linarith)).trans_lt hn₁
        have hn2 : (0 : ℝ) < n + 2 := by positivity
        have hmul1 : (m - a) / (n + 2 : ℝ) < ω - a := by
          rw [div_lt_iff₀ hn2]
          have h3 := (lt_div_iff₀ hma).mp hdiv
          have h4 := mul_lt_mul_of_pos_right h3 hn2
          calc m - a = (1 / ((n : ℝ) + 2) * (m - a)) * ((n : ℝ) + 2) := by field_simp [hn2.ne']
            _ < (ω - a) * ((n : ℝ) + 2) := h4
        dsimp only [c]; linarith
      · have hdiv : 1 / ((n : ℝ) + 2) < (b - ω) / (b - m) :=
          (one_div_le_one_div_of_le (by positivity) (by
            have : (n₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_max_right _ _)
            linarith)).trans_lt hn₂
        have hn2 : (0 : ℝ) < n + 2 := by positivity
        have hmul2 : (b - m) / (n + 2 : ℝ) < b - ω := by
          rw [div_lt_iff₀ hn2]
          have h3 := (lt_div_iff₀ hbm).mp hdiv
          have h4 := mul_lt_mul_of_pos_right h3 hn2
          calc b - m = (1 / ((n : ℝ) + 2) * (b - m)) * ((n : ℝ) + 2) := by field_simp [hn2.ne']
            _ < (b - ω) * ((n : ℝ) + 2) := h4
        dsimp only [e]; linarith
  have hc_anti : ∀ n, c (n + 1) ≤ c n := fun n ↦ by
    dsimp only [c]; push_cast; gcongr; linarith
  have he_mono : ∀ n, e n ≤ e (n + 1) := fun n ↦ by
    dsimp only [e]; push_cast; gcongr; linarith
  have hce : ∀ n, c n < e n := fun n ↦ by
    dsimp only [c, e]
    have h1 : (m - a) / (n + 2 : ℝ) < m - a := div_lt_self hma (by linarith)
    have h2 : (b - m) / (n + 2 : ℝ) < b - m := div_lt_self hbm (by linarith)
    linarith
  have hSub : ∀ n, Icc (c n) (e n) ⊆ Ioo a b := fun n ω hω ↦
    ⟨lt_of_lt_of_le (by dsimp only [c]; linarith [div_pos hma (by positivity : (0 : ℝ) < n + 2)])
        hω.1,
      lt_of_le_of_lt hω.2
        (by dsimp only [e]; linarith [div_pos hbm (by positivity : (0 : ℝ) < n + 2)])⟩
  simpa only [hUnion] using exists_analyticOnNhd_charpoly_eq_prod_exhaustion
    isOpen_Ioo hce hc_anti he_mono hSub hA (by rwa [hUnion])

/-- **Global Rellich Continuation on Open Half-Lines `(a, +∞)`**
. -/
theorem exists_analyticOnNhd_charpoly_eq_prod_Ioi {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {a : ℝ} (hA : ∀ i j, AnalyticOnNhd ℝ (fun ω ↦ A ω i j) (Ioi a))
    (hHerm : ∀ ω ∈ Ioi a, (A ω).IsHermitian) :
    ∃ lam : Fin d → ℝ → ℝ,
      (∀ i, AnalyticOnNhd ℝ (lam i) (Ioi a)) ∧
      ∀ ω ∈ Ioi a, (A ω).charpoly = ∏ i, (X - C ((lam i ω : ℝ) : ℂ)) := by
  let c : ℕ → ℝ := fun n ↦ a + 1 / (n + 1 : ℝ)
  let e : ℕ → ℝ := fun n ↦ a + (n + 2 : ℝ)
  have hUnion : (⋃ n, Ioo (c n) (e n)) = Ioi a := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨n, h1, -⟩
      have hpos : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (by positivity)
      have hc_gt : a < c n := by dsimp only [c]; linarith
      exact hc_gt.trans h1
    · intro hω
      obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (sub_pos.mpr hω)
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt (ω - a)
      refine ⟨max n₁ n₂, ?_, ?_⟩
      · have hle : 1 / (((max n₁ n₂ : ℕ) : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) := by
          gcongr
          exact Nat.cast_le.mpr (le_max_left n₁ n₂)
        have hlt := hle.trans_lt hn₁
        dsimp only [c]; linarith
      · have hle : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_right n₁ n₂)
        dsimp only [e]; linarith
  have hc_anti : ∀ n, c (n + 1) ≤ c n := fun n ↦ by
    dsimp only [c]; push_cast; gcongr; linarith
  have he_mono : ∀ n, e n ≤ e (n + 1) := fun n ↦ by dsimp only [e]; push_cast; linarith
  have hce : ∀ n, c n < e n := fun n ↦ by
    dsimp only [c, e]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hSub : ∀ n, Icc (c n) (e n) ⊆ Ioi a := fun n ω hω ↦
    lt_of_lt_of_le
      (by dsimp only [c]; linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < n + 1)]) hω.1
  simpa only [hUnion] using exists_analyticOnNhd_charpoly_eq_prod_exhaustion
    isOpen_Ioi hce hc_anti he_mono hSub hA (by rwa [hUnion])

/-- **Global Rellich Continuation on `ℝ`**. -/
theorem exists_analyticOnNhd_charpoly_eq_prod_univ {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i j, AnalyticOnNhd ℝ (fun ω ↦ A ω i j) univ)
    (hHerm : ∀ ω : ℝ, (A ω).IsHermitian) :
    ∃ lam : Fin d → ℝ → ℝ,
      (∀ i, AnalyticOnNhd ℝ (lam i) univ) ∧
      ∀ ω : ℝ, (A ω).charpoly = ∏ i, (X - C ((lam i ω : ℝ) : ℂ)) := by
  let c : ℕ → ℝ := fun n ↦ -((n + 1 : ℕ) : ℝ)
  let e : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)
  have hUnion : (⋃ n, Ioo (c n) (e n)) = univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_Ioo, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt |ω|
    refine ⟨n, ?_, ?_⟩
    · dsimp only [c]; push_cast; linarith [neg_abs_le ω]
    · dsimp only [e]; push_cast; linarith [le_abs_self ω]
  simpa only [hUnion, mem_univ, true_implies] using
    exists_analyticOnNhd_charpoly_eq_prod_exhaustion (c := c) (e := e)
      isOpen_univ
      (fun n ↦ by
        dsimp only [c, e]
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        linarith)
      (fun n ↦ by dsimp only [c]; push_cast; linarith)
      (fun n ↦ by dsimp only [e]; push_cast; linarith)
      (fun _ _ _ ↦ trivial) hA fun ω _ ↦ hHerm ω

/-- **Global Rellich Continuation on `[0, +∞)`**: if `A` is
entrywise real-analytic on an open neighborhood `U` of `[0, +∞)` and Hermitian on `[0, +∞)`, there
exists an open neighborhood `V ⊆ U` of `[0, +∞)` supporting real-analytic branches `λ_i` on `V`
that factor `(A ω).charpoly` for every `ω ∈ [0, +∞)`. -/
theorem exists_analyticOnNhd_charpoly_eq_prod_Ici_zero {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {U : Set ℝ} (hUo : IsOpen U) (hUIci : Ici (0 : ℝ) ⊆ U)
    (hA : ∀ i j, AnalyticOnNhd ℝ (fun ω ↦ A ω i j) U)
    (hHerm : ∀ ω ∈ Ici (0 : ℝ), (A ω).IsHermitian) :
    ∃ V : Set ℝ, IsOpen V ∧ Ici (0 : ℝ) ⊆ V ∧ V ⊆ U ∧ ∃ lam : Fin d → ℝ → ℝ,
      (∀ i, AnalyticOnNhd ℝ (lam i) V) ∧
      ∀ ω ∈ Ici (0 : ℝ), (A ω).charpoly = ∏ i, (X - C ((lam i ω : ℝ) : ℂ)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo 0 (hUIci (Set.mem_Ici.mpr le_rfl))
  have hIoi_sub : Ioi (-δ) ⊆ U := fun ω hω ↦ by
    rcases le_or_gt 0 ω with hge | hlt
    · exact hUIci hge
    · exact hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ⟨hω, by linarith⟩)
  let H := hermitianPart A
  obtain ⟨lam, hana, hfac⟩ := exists_analyticOnNhd_charpoly_eq_prod_Ioi (A := H) (a := -δ)
    (fun i j ω hω ↦ analyticOnNhd_hermitianPart hA i j ω (hIoi_sub hω))
    (fun ω _ ↦ hermitianPart_isHermitian A ω)
  refine ⟨Ioi (-δ), isOpen_Ioi, fun ω hω ↦ by simp only [mem_Ici, mem_Ioi] at hω ⊢; linarith,
    hIoi_sub, lam, hana, fun ω hω ↦ ?_⟩
  rw [← hermitianPart_eq_of_isHermitian (hHerm ω hω)]
  exact hfac ω (by simp only [mem_Ici, mem_Ioi] at hω ⊢; linarith)

end RobustControl
end
