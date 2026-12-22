module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.RandomMatrix.GaussianSeries
import PaperLib.Probability.RandomMatrix.WalkTraceMoment
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Expected Operator Norm of Structured Symmetric Sub-Gaussian Random Matrices

Bandeira–van Handel (2016) expected operator-norm bound for structured symmetric random matrices
$X = b \odot g$ with independent centered sub-Gaussian upper-triangular entries:
\[
  \mathbb{E}\|X\| \le 9216\,\kappa \bigl(\sigma + \sigma_{\max}\sqrt{\log |V|}\bigr),
\]
where $\sigma = \max_i \sqrt{\sum_j b_{ij}^2}$ and $\sigma_{\max} = \max_{i,j} |b_{ij}|$.
The proof combines symmetrization, Jensen's inequality at even moment
$2p = 2\lceil \log |V| \rceil$, closed-walk Gaussian comparison, spanning-tree peeling onto a
standard $M \times M$ Gaussian Wigner matrix, and the Wigner $2p$-th trace moment bound from
`PaperLib.Probability.RandomMatrix.WalkTraceMoment`.

## Main declarations

* `ProbabilityTheory.integral_l2_opNorm_hadamard_subgaussian_le`: Bandeira–van Handel expected
  $\ell^2$ operator-norm bound for structured symmetric sub-Gaussian random matrices `b ⊙ g`.
* `ProbabilityTheory.integral_l2_opNorm_hadamard_subgaussian_zeroDiag_le`: specialization to
  vanishing-diagonal symmetric random matrices with strictly upper-triangular independence.
* `ProbabilityTheory.exists_subgaussian_opNorm_witness`: concrete non-vacuity witness on `Fin 2`
  with symmetric zero-diagonal Rademacher entries and expected operator norm equal to `1`.
* `ProbabilityTheory.integral_l2_opNorm_hadamard_subgaussian_zero_profile`: degenerate-profile
  tightness check verifying that `b = 0` achieves equality `0 = 0` in the bound.

## References

* Wei-Kuo Chen, Arnab Sen, Qiang Wu, *Joint parameter estimations for spin glasses*,
  arXiv:2406.10760 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator ProbabilityTheory Nat

namespace ProbabilityTheory

section Helpers

private abbrev UpperIdx (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≤ ij.2}

private lemma l2_opNorm_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix β β ℝ) (e : α ≃ β) :
    ‖A.submatrix e e‖ = ‖A‖ := by
  let U : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hact (x : EuclideanSpace ℝ α) :
      Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) (A.submatrix e e) x =
        U.symm (Matrix.toEuclideanCLM (n := β) (𝕜 := ℝ) A (U x)) := by
    ext i
    have hL : (Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) (A.submatrix e e) x) i =
        ∑ j : α, A (e i) (e j) * x.ofLp j := by
      simp [Matrix.mulVec, dotProduct]
    have hR : (U.symm (Matrix.toEuclideanCLM (n := β) (𝕜 := ℝ) A (U x))) i =
        ∑ j : β, A (e i) j * x.ofLp (e.symm j) := by
      simp [U, LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
        Equiv.piCongrLeft'_apply, Matrix.mulVec, dotProduct]
    rw [hL, hR]
    exact (Finset.sum_congr rfl fun j _ ↦ by simp).trans
      (e.sum_comp (fun j ↦ A (e i) j * x.ofLp (e.symm j)))
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [hact x, U.symm.norm_map, ← U.norm_map x]
    exact ContinuousLinearMap.le_opNorm _ _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    have hy : Matrix.toEuclideanCLM (n := β) (𝕜 := ℝ) A y =
        U (Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) (A.submatrix e e) (U.symm y)) := by
      rw [hact (U.symm y), U.apply_symm_apply, U.apply_symm_apply]
    rw [hy, U.norm_map, ← U.symm.norm_map y]
    exact ContinuousLinearMap.le_opNorm _ _

private lemma l2_opNorm_pow_two_mul_le_trace_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {p : ℕ} (hp : 1 ≤ p) : ‖A‖ ^ (2 * p) ≤ (A ^ (2 * p)).trace := by
  have heq : ‖A‖ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]; rfl
  rw [heq]; exact opNorm_toEuclideanLin_pow_two_mul_le_trace_pow hA hp

private lemma sqrt_add_le_sqrt_add_sqrt {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  have hsq : Real.sqrt (u + v) ^ 2 ≤ (Real.sqrt u + Real.sqrt v) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg hu hv)]
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma integral_l2_opNorm_hadamard_subgaussian_fin_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} (hN : 2 ≤ N)
    {b : Matrix (Fin N) (Fin N) ℝ} (hb : b.IsSymm)
    {g : Ω → Matrix (Fin N) (Fin N) ℝ} {κ : ℝ≥0}
    (hg_symm : ∀ ω, (g ω).IsSymm)
    (hg_meas : ∀ i j, Measurable (fun ω ↦ g ω i j))
    (hg_indep : iIndepFun (fun (e : UpperIdx N) ω ↦ g ω e.val.1 e.val.2) P)
    (hg_subG : ∀ e : UpperIdx N, HasSubgaussianMGF (fun ω ↦ g ω e.val.1 e.val.2) (κ ^ 2) P) :
    Integrable (fun ω ↦ ‖Matrix.hadamard b (g ω)‖) P ∧
      ∫ ω, ‖Matrix.hadamard b (g ω)‖ ∂P ≤
        9216 * (κ : ℝ) *
          (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
              (fun i : Fin N ↦ Real.sqrt (∑ j : Fin N, b i j ^ 2)) +
            Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩)
              (fun p : Fin N × Fin N ↦ |b p.1 p.2|) *
              Real.sqrt (Real.log (N : ℝ))) := by
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let X : Ω → Matrix (Fin N) (Fin N) ℝ := fun ω ↦ Matrix.hadamard b (g ω)
  have hg_subG_all (i j : Fin N) : HasSubgaussianMGF (fun ω ↦ g ω i j) (κ ^ 2) P := by
    rcases le_total i j with hij | hji
    · exact hg_subG ⟨(i, j), hij⟩
    · simpa only [show (fun ω ↦ g ω i j) = fun ω ↦ g ω j i from
        funext fun ω ↦ (hg_symm ω).apply j i] using hg_subG ⟨(j, i), hji⟩
  have hX_meas (i j : Fin N) : Measurable (fun ω ↦ X ω i j) :=
    measurable_const.mul (hg_meas i j)
  have hX_subG (i j : Fin N) : ∃ c : ℝ≥0, HasSubgaussianMGF (fun ω ↦ X ω i j) c P :=
    ⟨_, (hg_subG_all i j).const_mul (b i j)⟩
  have hX_int : Integrable (fun ω ↦ ‖X ω‖) P := by
    simpa using integrable_l2_opNorm_pow_of_subgaussian hX_meas hX_subG 1
  refine ⟨hX_int, ?_⟩
  set σ : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin N ↦ Real.sqrt (∑ j : Fin N, b i j ^ 2))
  set σmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : Fin N × Fin N ↦ |b p.1 p.2|)
  have hσ_nn : 0 ≤ σ :=
    (Real.sqrt_nonneg _).trans (Finset.le_sup' (f := fun i : Fin N ↦ Real.sqrt (∑ j, b i j ^ 2))
      (Finset.mem_univ ⟨0, by omega⟩))
  have hσmax_nn : 0 ≤ σmax :=
    (abs_nonneg _).trans (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ |b p.1 p.2|)
      (Finset.mem_univ (⟨0, by omega⟩, ⟨0, by omega⟩)))
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_gt : (1 / 2 : ℝ) < Real.log (N : ℝ) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log two_pos hN_real)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  by_cases hκ0 : κ = 0
  · subst hκ0
    have hae_zero : ∀ᵐ ω ∂P, g ω = 0 := by
      have hall : ∀ i j : Fin N, ∀ᵐ ω ∂P, g ω i j = 0 := fun i j ↦
        (by simpa using hg_subG_all i j :
          HasSubgaussianMGF (fun ω ↦ g ω i j) 0 P).ae_eq_zero_of_hasSubgaussianMGF_zero
      have h1 : ∀ᵐ ω ∂P, ∀ i j : Fin N, g ω i j = 0 :=
        ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hall i j
      exact h1.mono fun ω hω ↦ Matrix.ext hω
    have hX0 : (fun ω ↦ ‖X ω‖) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      hae_zero.mono fun ω hω ↦ by simp [X, hω]
    rw [integral_congr_ae hX0, integral_zero]; simp
  · by_cases hσmax0 : σmax = 0
    · have hb0 : b = 0 := Matrix.ext fun i j ↦ abs_eq_zero.mp <|
        le_antisymm ((Finset.le_sup' (f := fun p : Fin N × Fin N ↦ |b p.1 p.2|)
          (Finset.mem_univ (i, j))).trans_eq hσmax0) (abs_nonneg _)
      have hX0 : (fun ω ↦ ‖X ω‖) = fun _ ↦ (0 : ℝ) := funext fun ω ↦ by
        simp only [X, hb0, Matrix.zero_hadamard, norm_zero]
      rw [hX0, integral_zero]; positivity
    · have hκ_pos : 0 < (κ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hκ0)
      have hσmax_pos : 0 < σmax := lt_of_le_of_ne hσmax_nn (Ne.symm hσmax0)
      have hrow (i : Fin N) : ∑ j : Fin N, b i j ^ 2 ≤ σ ^ 2 := by
        have h1 : Real.sqrt (∑ j : Fin N, b i j ^ 2) ≤ σ :=
          Finset.le_sup' (f := fun i : Fin N ↦ Real.sqrt (∑ j, b i j ^ 2)) (Finset.mem_univ i)
        simpa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      have hmax (i j : Fin N) : |b i j| ≤ σmax :=
        Finset.le_sup' (f := fun p : Fin N × Fin N ↦ |b p.1 p.2|) (Finset.mem_univ (i, j))
      have hX_mean (i j : Fin N) : ∫ ω, X ω i j ∂P = 0 := by
        simp only [X, Matrix.hadamard_apply, integral_const_mul,
          (hg_subG_all i j).integral_eq_zero, mul_zero]
      have ⟨hY_int, hsymm_le⟩ := symmetrization_integral_l2_opNorm hX_meas hX_int hX_mean
      let Y : Ω × Ω → Matrix (Fin N) (Fin N) ℝ := fun q ↦ Matrix.hadamard b (g q.1 - g q.2)
      have hY_eq (q : Ω × Ω) : Y q = X q.1 - X q.2 := by
        ext i j; simp [Y, X, Matrix.hadamard_apply]; ring
      have hY_symm (q : Ω × Ω) : (Y q).IsSymm := by
        ext i j; simp [Y, Matrix.hadamard_apply, hb.apply i j,
          (hg_symm q.1).apply i j, (hg_symm q.2).apply i j]
      have hY_meas (i j : Fin N) : Measurable (fun q : Ω × Ω ↦ Y q i j) :=
        measurable_const.mul
          (((hg_meas i j).comp measurable_fst).sub ((hg_meas i j).comp measurable_snd))
      have hY_subG (i j : Fin N) :
          ∃ c : ℝ≥0, HasSubgaussianMGF (fun q : Ω × Ω ↦ Y q i j) c (P.prod P) :=
        ⟨_, (hasSubgaussianMGF_sub_prod (hg_subG_all i j)).const_mul (b i j)⟩
      set p : ℕ := Nat.ceil (Real.log (N : ℝ))
      have hp_ge_log : Real.log (N : ℝ) ≤ (p : ℝ) := Nat.le_ceil _
      have hp_pos : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
        have : (p : ℝ) = 0 := by exact_mod_cast h0
        linarith
      have hp_le_3log : (p : ℝ) ≤ 3 * Real.log (N : ℝ) := by
        have := Nat.ceil_lt_add_one hlogN_pos.le; linarith
      set M : ℕ := Nat.ceil ((σ / σmax) ^ 2) + p
      have hM_pos : 1 ≤ M := by omega
      have hM_ge : (σ / σmax) ^ 2 + (p : ℝ) ≤ (M : ℝ) := by
        have := Nat.le_ceil ((σ / σmax) ^ 2)
        push_cast [M]; linarith
      have hM_le : (M : ℝ) ≤ (σ / σmax) ^ 2 + 2 * (p : ℝ) := by
        have hceil := Nat.ceil_lt_add_one (sq_nonneg (σ / σmax))
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
        push_cast [M]; linarith
      have hY_int' : Integrable (fun q : Ω × Ω ↦ ‖Y q‖) (P.prod P) := by
        simpa only [hY_eq] using hY_int
      have hY_pow_int : Integrable (fun q : Ω × Ω ↦ ‖Y q‖ ^ (2 * p)) (P.prod P) :=
        integrable_l2_opNorm_pow_of_subgaussian hY_meas hY_subG (2 * p)
      have hY_tr_int : Integrable (fun q : Ω × Ω ↦ ((Y q) ^ (2 * p)).trace) (P.prod P) :=
        integrable_trace_pow_of_subgaussian hY_meas hY_subG (2 * p)
      have hjensen : (∫ q : Ω × Ω, ‖Y q‖ ∂(P.prod P)) ^ (2 * p) ≤
          ∫ q : Ω × Ω, ‖Y q‖ ^ (2 * p) ∂(P.prod P) :=
        (convexOn_pow (2 * p)).map_integral_le (continuous_pow (2 * p)).continuousOn isClosed_Ici
          (ae_of_all _ fun q ↦ norm_nonneg (Y q)) hY_int' hY_pow_int
      have htr_dom : ∫ q : Ω × Ω, ‖Y q‖ ^ (2 * p) ∂(P.prod P) ≤
          ∫ q : Ω × Ω, ((Y q) ^ (2 * p)).trace ∂(P.prod P) :=
        integral_mono hY_pow_int hY_tr_int fun q ↦
          l2_opNorm_pow_two_mul_le_trace_pow (hY_symm q) hp_pos
      have hstep2 :=
        integral_trace_pow_symm_sub_le_gaussian hp_pos hb hg_symm hg_meas hg_indep hg_subG
      have hstep3 := integral_trace_pow_structured_gaussian_le_wigner hp_pos hb hσmax_pos hσ_nn
        hrow hmax hM_ge hM_pos
      have hstep4 := integral_trace_pow_wigner_le hM_pos hp_pos
      set α : ℝ := 4 * Real.sqrt 2 * (κ : ℝ)
      have hN_le_pow : (N : ℝ) ≤ 2 ^ (2 * p) := by
        have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        calc (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log (by linarith)).symm
          _ ≤ Real.exp (p : ℝ) := Real.exp_le_exp.mpr hp_ge_log
          _ = (Real.exp 1) ^ p := by rw [← exp_natCast_mul, mul_one]
          _ ≤ 4 ^ p := pow_le_pow_left₀ (Real.exp_pos 1).le he4 p
          _ = 2 ^ (2 * p) := by rw [pow_mul]; norm_num
      have hM_ne : (M : ℝ) ≠ 0 := by positivity
      have hpow_chain : (∫ q : Ω × Ω, ‖Y q‖ ∂(P.prod P)) ^ (2 * p) ≤
          (256 * α * σmax * (Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ))) ^ (2 * p) := by
        calc (∫ q : Ω × Ω, ‖Y q‖ ∂(P.prod P)) ^ (2 * p)
            ≤ α ^ (2 * p) * (((N : ℝ) / (M : ℝ)) * σmax ^ (2 * p) *
                ((M : ℝ) * (128 * (Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ))) ^ (2 * p))) :=
              hjensen.trans <| htr_dom.trans <| hstep2.trans <|
                mul_le_mul_of_nonneg_left (hstep3.trans <|
                  mul_le_mul_of_nonneg_left hstep4 (by positivity)) (by positivity)
          _ = (N : ℝ) * (128 * α * σmax * (Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ))) ^ (2 * p) := by
              rw [show α ^ (2 * p) * (((N : ℝ) / (M : ℝ)) * σmax ^ (2 * p) *
                  ((M : ℝ) * (128 * (Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ))) ^ (2 * p))) =
                (N : ℝ) * (α ^ (2 * p) * σmax ^ (2 * p) *
                  (128 * (Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ))) ^ (2 * p)) by
                field_simp [hM_ne]]
              rw [← mul_pow, ← mul_pow]; congr 2; ring
          _ ≤ 2 ^ (2 * p) *
                (128 * α * σmax * (Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ))) ^ (2 * p) :=
              mul_le_mul_of_nonneg_right hN_le_pow (by positivity)
          _ = (256 * α * σmax * (Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ))) ^ (2 * p) := by
              rw [← mul_pow]; congr 1; ring
      have hEY_le : ∫ q : Ω × Ω, ‖Y q‖ ∂(P.prod P) ≤
          256 * α * σmax * (Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ)) :=
        le_of_pow_le_pow_left₀ (by omega : 2 * p ≠ 0) (by positivity) hpow_chain
      have hsqrtM : Real.sqrt (M : ℝ) ≤ σ / σmax + Real.sqrt 2 * Real.sqrt (p : ℝ) := by
        calc Real.sqrt (M : ℝ)
            ≤ Real.sqrt ((σ / σmax) ^ 2 + 2 * (p : ℝ)) := Real.sqrt_le_sqrt hM_le
          _ ≤ Real.sqrt ((σ / σmax) ^ 2) + Real.sqrt (2 * (p : ℝ)) :=
              sqrt_add_le_sqrt_add_sqrt (sq_nonneg _) (by positivity)
          _ = σ / σmax + Real.sqrt 2 * Real.sqrt (p : ℝ) := by
              rw [Real.sqrt_sq (by positivity), Real.sqrt_mul two_pos.le]
      have hsqrtp : Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
        calc Real.sqrt (p : ℝ)
            ≤ Real.sqrt (4 * Real.log (N : ℝ)) := Real.sqrt_le_sqrt (by linarith)
          _ = 2 * Real.sqrt (Real.log (N : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
      have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left two_pos.le]; norm_num
      have hα_le : α ≤ 6 * (κ : ℝ) := by
        have h4 : 4 * Real.sqrt 2 ≤ 6 := by
          have : (4 * Real.sqrt 2) ^ 2 ≤ 6 ^ 2 := by
            rw [mul_pow, Real.sq_sqrt two_pos.le]; norm_num
          exact le_of_sq_le_sq this (by norm_num)
        dsimp [α]; exact mul_le_mul_of_nonneg_right h4 hκ_pos.le
      have hbrack : σmax * (Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ)) ≤
          6 * (σ + σmax * Real.sqrt (Real.log (N : ℝ))) := by
        have hsqrt2p : Real.sqrt 2 * Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt2_le (Real.sqrt_nonneg _)
        have hsum : Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ) ≤
            σ / σmax + 6 * Real.sqrt (Real.log (N : ℝ)) := by linarith
        calc σmax * (Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ))
            ≤ σmax * (σ / σmax + 6 * Real.sqrt (Real.log (N : ℝ))) :=
              mul_le_mul_of_nonneg_left hsum hσmax_pos.le
          _ = σ + 6 * (σmax * Real.sqrt (Real.log (N : ℝ))) := by
              rw [mul_add, mul_div_cancel₀ _ hσmax_pos.ne']; ring
          _ ≤ 6 * (σ + σmax * Real.sqrt (Real.log (N : ℝ))) := by linarith
      calc ∫ ω, ‖X ω‖ ∂P
          ≤ ∫ q : Ω × Ω, ‖Y q‖ ∂(P.prod P) := by simpa only [← hY_eq] using hsymm_le
        _ ≤ 256 * α * (σmax * (Real.sqrt (M : ℝ) + Real.sqrt (p : ℝ))) := by linarith
        _ ≤ 256 * (6 * (κ : ℝ)) * (6 * (σ + σmax * Real.sqrt (Real.log (N : ℝ)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hα_le (by norm_num)) hbrack (by positivity)
              (by positivity)
        _ = 9216 * (κ : ℝ) * (σ + σmax * Real.sqrt (Real.log (N : ℝ))) := by ring

private lemma iIndepFun_upperTri_of_strictUpperTri_zeroDiag
    {Ω V : Type*} [MeasurableSpace Ω] [LinearOrder V]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → Matrix V V ℝ}
    (hg_diag : ∀ ω i, g ω i i = 0)
    (hg_indep : iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ g ω p.val.1 p.val.2) P) :
    iIndepFun (fun (p : {p : V × V // p.1 ≤ p.2}) ω ↦ g ω p.val.1 p.val.2) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hg_indep ⊢
  intro S sets hsets
  let Slt : Finset {p : V × V // p.1 ≤ p.2} := S.filter (fun p ↦ p.val.1 < p.val.2)
  let Seq : Finset {p : V × V // p.1 ≤ p.2} := S.filter (fun p ↦ ¬p.val.1 < p.val.2)
  have hdiag_eq (p : {p : V × V // p.1 ≤ p.2}) (hp : p ∈ Seq) : p.val.1 = p.val.2 :=
    le_antisymm p.property (not_lt.mp (Finset.mem_filter.mp hp).2)
  by_cases hzero : ∃ p ∈ Seq, (0 : ℝ) ∉ sets p
  · obtain ⟨p₀, hp₀, h0⟩ := hzero
    have hp₀S : p₀ ∈ S := (Finset.mem_filter.mp hp₀).1
    have hpre_empty : (fun ω ↦ g ω p₀.val.1 p₀.val.2) ⁻¹' sets p₀ = ∅ := by
      ext ω; simp [hdiag_eq p₀ hp₀, hg_diag, h0]
    have hlhs : ⋂ p ∈ S, (fun ω ↦ g ω p.val.1 p.val.2) ⁻¹' sets p = ∅ :=
      Set.eq_empty_of_subset_empty ((Set.biInter_subset_of_mem hp₀S).trans hpre_empty.subset)
    rw [hlhs, measure_empty, Finset.prod_eq_zero hp₀S (by rw [hpre_empty, measure_empty])]
  · push Not at hzero
    have hpre_univ (p : {p : V × V // p.1 ≤ p.2}) (hp : p ∈ Seq) :
        (fun ω ↦ g ω p.val.1 p.val.2) ⁻¹' sets p = Set.univ := by
      ext ω; simp [hdiag_eq p hp, hg_diag, hzero p hp]
    have hinter : ⋂ p ∈ S, (fun ω ↦ g ω p.val.1 p.val.2) ⁻¹' sets p =
        ⋂ p ∈ Slt, (fun ω ↦ g ω p.val.1 p.val.2) ⁻¹' sets p := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun h p hp ↦ h p (Finset.mem_filter.mp hp).1, fun h p hp ↦ ?_⟩
      by_cases hlt : p.val.1 < p.val.2
      · exact h p (Finset.mem_filter.mpr ⟨hp, hlt⟩)
      · have hpq : p ∈ Seq := Finset.mem_filter.mpr ⟨hp, hlt⟩
        rw [hdiag_eq p hpq, hg_diag]; exact hzero p hpq
    have hprod_eq : ∏ p ∈ Seq, P ((fun ω ↦ g ω p.val.1 p.val.2) ⁻¹' sets p) = 1 :=
      Finset.prod_eq_one fun p hp ↦ by rw [hpre_univ p hp, measure_univ]
    have hprod : ∏ p ∈ S, P ((fun ω ↦ g ω p.val.1 p.val.2) ⁻¹' sets p) =
        ∏ p ∈ Slt, P ((fun ω ↦ g ω p.val.1 p.val.2) ⁻¹' sets p) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S
        (fun p : {p : V × V // p.1 ≤ p.2} ↦ p.val.1 < p.val.2)]
      exact (congrArg (fun x ↦ (∏ p ∈ Slt, P ((fun ω ↦ g ω p.val.1 p.val.2) ⁻¹' sets p)) * x)
        hprod_eq).trans (mul_one _)
    let lift : {p : V × V // p.1 < p.2} → {p : V × V // p.1 ≤ p.2} := fun p ↦ ⟨p.val, p.property.le⟩
    have hlift_inj : Function.Injective lift := by
      intro p₁ p₂ h
      have hv : p₁.val = p₂.val := congrArg (fun x : {p : V × V // p.1 ≤ p.2} ↦ x.val) h
      exact Subtype.ext hv
    let S' : Finset {p : V × V // p.1 < p.2} :=
      Slt.attach.image fun p ↦
        ⟨p.val.val, ((Finset.mem_filter (p :=
            fun q : {p : V × V // p.1 ≤ p.2} ↦ q.val.1 < q.val.2)).mp
          p.property).2⟩
    have hSlt_eq : Slt = S'.image lift := by
      ext p
      constructor
      · intro hp
        have hlt : p.val.1 < p.val.2 := (Finset.mem_filter.mp hp).2
        refine Finset.mem_image.mpr ⟨⟨p.val, hlt⟩, ?_, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
      · intro hp
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hp
        obtain ⟨r, _, hrq⟩ := Finset.mem_image.mp hq
        have hrp : r.val = p := Subtype.ext (by
          have h1 : r.val.val = q.val := congrArg Subtype.val hrq
          have h2 : q.val = p.val := congrArg Subtype.val hqp
          exact h1.trans h2)
        exact hrp ▸ r.property
    rw [hinter, hprod, hSlt_eq, Finset.prod_image (fun _ _ _ _ h ↦ hlift_inj h)]
    have hinter' : ⋂ p ∈ S'.image lift, (fun ω ↦ g ω p.val.1 p.val.2) ⁻¹' sets p =
        ⋂ q ∈ S', (fun ω ↦ g ω q.val.1 q.val.2) ⁻¹' sets (lift q) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_image]
      exact ⟨fun h q hq ↦ h (lift q) ⟨q, hq, rfl⟩,
        fun h p ⟨q, hq, hqp⟩ ↦ hqp ▸ h q hq⟩
    rw [hinter']
    exact hg_indep S' (sets := fun q ↦ sets (lift q)) fun q hq ↦
      hsets (lift q) (Finset.mem_filter.mp (hSlt_eq ▸ Finset.mem_image_of_mem lift hq)).1

end Helpers

/-! ### Main Bandeira–van Handel bounds and non-vacuity witnesses -/

section MainTheorems

/-- **Bandeira–van Handel expected operator-norm bound for structured symmetric sub-Gaussian random
matrices.** Let $V$ be a finite linearly ordered index type with $|V| \ge 2$, let
$b \in \mathbb{R}^{V \times V}$ be a symmetric deterministic matrix, and let
$g : \Omega \to \mathbb{R}^{V \times V}$ be a symmetric random matrix whose upper-triangular entries
$\{g_{ij} : i \le j\}$ are independent and sub-Gaussian with variance proxy $\kappa^2$. Setting
$\sigma = \max_i \sqrt{\sum_j b_{ij}^2}$ and $\sigma_{\max} = \max_{i,j} |b_{ij}|$, the Hadamard
product $X = b \odot g$ has integrable $\ell^2$ operator norm and satisfies
$\mathbb{E}\|X\| \le 9216\,\kappa(\sigma + \sigma_{\max}\sqrt{\log |V|})$. -/
theorem integral_l2_opNorm_hadamard_subgaussian_le
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [LinearOrder V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Matrix V V ℝ} (hb : b.IsSymm)
    {g : Ω → Matrix V V ℝ} {κ : ℝ≥0}
    (hV : 2 ≤ Fintype.card V)
    (hg_symm : ∀ ω, (g ω).IsSymm)
    (hg_meas : ∀ i j, Measurable (fun ω ↦ g ω i j))
    (hg_indep : iIndepFun (fun (p : {p : V × V // p.1 ≤ p.2}) ω ↦ g ω p.val.1 p.val.2) P)
    (hg_subG : ∀ p : {p : V × V // p.1 ≤ p.2},
      HasSubgaussianMGF (fun ω ↦ g ω p.val.1 p.val.2) (κ ^ 2) P) :
    Integrable (fun ω ↦ ‖Matrix.hadamard b (g ω)‖) P ∧
      ∫ ω, ‖Matrix.hadamard b (g ω)‖ ∂P ≤
        9216 * (κ : ℝ) *
          (Finset.univ.sup'
              (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
              (fun i : V ↦ Real.sqrt (∑ j : V, b i j ^ 2)) +
            Finset.univ.sup'
              (Finset.univ_nonempty_iff.mpr
                ((Fintype.card_pos_iff.mp (by omega)).map fun v ↦ (v, v)))
              (fun p : V × V ↦ |b p.1 p.2|) *
              Real.sqrt (Real.log (Fintype.card V : ℝ))) := by
  let e : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  let b' : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℝ := b.submatrix e e
  let g' : Ω → Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℝ :=
    fun ω ↦ (g ω).submatrix e e
  have hb' : b'.IsSymm := by ext i j; exact hb.apply (e i) (e j)
  have hg'_symm (ω : Ω) : (g' ω).IsSymm := by ext i j; exact (hg_symm ω).apply (e i) (e j)
  have hg'_meas (i j : Fin (Fintype.card V)) : Measurable (fun ω ↦ g' ω i j) :=
    hg_meas (e i) (e j)
  let mapIdx : UpperIdx (Fintype.card V) → {p : V × V // p.1 ≤ p.2} :=
    fun p ↦ ⟨(e p.val.1, e p.val.2), e.monotone p.property⟩
  have hmapIdx_inj : Function.Injective mapIdx := fun p₁ p₂ h ↦ by
    simp only [mapIdx, Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext (e.injective h.1) (e.injective h.2))
  have hg'_indep : iIndepFun (fun (p : UpperIdx (Fintype.card V)) ω ↦ g' ω p.val.1 p.val.2) P :=
    hg_indep.precomp hmapIdx_inj
  have hg'_subG (p : UpperIdx (Fintype.card V)) :
      HasSubgaussianMGF (fun ω ↦ g' ω p.val.1 p.val.2) (κ ^ 2) P :=
    hg_subG (mapIdx p)
  have hfin := integral_l2_opNorm_hadamard_subgaussian_fin_le hV hb' hg'_symm hg'_meas hg'_indep
    hg'_subG
  have hnorm_eq (ω : Ω) : ‖Matrix.hadamard b' (g' ω)‖ = ‖Matrix.hadamard b (g ω)‖ := by
    rw [show Matrix.hadamard b' (g' ω) = (Matrix.hadamard b (g ω)).submatrix e e from
      (Matrix.submatrix_hadamard b (g ω) e e).symm]
    exact l2_opNorm_submatrix_equiv (Matrix.hadamard b (g ω)) e.toEquiv
  have hσ_eq :
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i : Fin (Fintype.card V) ↦ Real.sqrt (∑ j : Fin (Fintype.card V), b' i j ^ 2)) =
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
          (fun i : V ↦ Real.sqrt (∑ j : V, b i j ^ 2)) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [show ∑ j : Fin (Fintype.card V), b' i j ^ 2 = ∑ j : V, b (e i) j ^ 2 from
        Equiv.sum_comp e.toEquiv (fun j : V ↦ b (e i) j ^ 2)]
      exact Finset.le_sup' (f := fun i : V ↦ Real.sqrt (∑ j : V, b i j ^ 2)) (Finset.mem_univ (e i))
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have h1 : ∑ j : V, b i j ^ 2 = ∑ j : Fin (Fintype.card V), b' (e.symm i) j ^ 2 := by
        simpa [b'] using (Equiv.sum_comp e.toEquiv (fun j : V ↦ b i j ^ 2)).symm
      rw [h1]
      exact Finset.le_sup'
        (f := fun k : Fin (Fintype.card V) ↦ Real.sqrt (∑ j : Fin (Fintype.card V), b' k j ^ 2))
        (Finset.mem_univ (e.symm i))
  have hσmax_eq :
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩)
          (fun p : Fin (Fintype.card V) × Fin (Fintype.card V) ↦ |b' p.1 p.2|) =
        Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr ((Fintype.card_pos_iff.mp (by omega)).map fun v ↦ (v, v)))
          (fun p : V × V ↦ |b p.1 p.2|) := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦
        Finset.le_sup' (f := fun p : V × V ↦ |b p.1 p.2|) (Finset.mem_univ (e i, e j))
    · refine Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ ?_
      have hb_eq : |b i j| = |b' (e.symm i) (e.symm j)| := by simp [b']
      rw [hb_eq]
      exact Finset.le_sup'
        (f := fun p : Fin (Fintype.card V) × Fin (Fintype.card V) ↦ |b' p.1 p.2|)
        (Finset.mem_univ (e.symm i, e.symm j))
  simpa only [hnorm_eq, hσ_eq, hσmax_eq] using hfin

/-- **Zero-diagonal specialization of the Bandeira–van Handel expected operator-norm bound.**
When the symmetric random matrix $g$ vanishes on the diagonal ($g_{ii} = 0$) and its strictly
upper-triangular entries $\{g_{ij} : i < j\}$ are independent and $\kappa^2$-sub-Gaussian, the
Hadamard product $X = b \odot g$ satisfies the same bound
$\mathbb{E}\|X\| \le 9216\,\kappa(\sigma + \sigma_{\max}\sqrt{\log |V|})$. -/
theorem integral_l2_opNorm_hadamard_subgaussian_zeroDiag_le
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [LinearOrder V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Matrix V V ℝ} (hb : b.IsSymm)
    {g : Ω → Matrix V V ℝ} {κ : ℝ≥0}
    (hV : 2 ≤ Fintype.card V)
    (hg_symm : ∀ ω, (g ω).IsSymm)
    (hg_diag : ∀ ω i, g ω i i = 0)
    (hg_meas : ∀ i j, Measurable (fun ω ↦ g ω i j))
    (hg_indep : iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ g ω p.val.1 p.val.2) P)
    (hg_subG : ∀ p : {p : V × V // p.1 < p.2},
      HasSubgaussianMGF (fun ω ↦ g ω p.val.1 p.val.2) (κ ^ 2) P) :
    Integrable (fun ω ↦ ‖Matrix.hadamard b (g ω)‖) P ∧
      ∫ ω, ‖Matrix.hadamard b (g ω)‖ ∂P ≤
        9216 * (κ : ℝ) *
          (Finset.univ.sup'
              (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
              (fun i : V ↦ Real.sqrt (∑ j : V, b i j ^ 2)) +
            Finset.univ.sup'
              (Finset.univ_nonempty_iff.mpr
                ((Fintype.card_pos_iff.mp (by omega)).map fun v ↦ (v, v)))
              (fun p : V × V ↦ |b p.1 p.2|) *
              Real.sqrt (Real.log (Fintype.card V : ℝ))) := by
  refine integral_l2_opNorm_hadamard_subgaussian_le hb hV hg_symm hg_meas
    (iIndepFun_upperTri_of_strictUpperTri_zeroDiag hg_diag hg_indep) fun p ↦ ?_
  rcases eq_or_lt_of_le p.property with heq | hlt
  · have hzero : (fun ω ↦ g ω p.val.1 p.val.2) = fun _ ↦ (0 : ℝ) :=
      funext fun ω ↦ by rw [heq, hg_diag]
    rw [hzero]
    exact ⟨fun _ ↦ by simp, fun t ↦ by
      simp only [mgf, mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul]
      exact Real.one_le_exp (by positivity)⟩
  · exact hg_subG ⟨p.val, hlt⟩

/-- **Concrete non-vacuity witness on `Fin 2`.** A $2 \times 2$ symmetric zero-diagonal Rademacher
matrix with off-diagonal profile $b_{ij} = \mathbf{1}_{i \ne j}$ satisfies every hypothesis of both
`integral_l2_opNorm_hadamard_subgaussian_le` and
`integral_l2_opNorm_hadamard_subgaussian_zeroDiag_le` with $\kappa = 1$, $\sigma = 1$,
$\sigma_{\max} = 1$, and exact expected operator norm $\mathbb{E}\|b \odot g\| = 1$. -/
theorem exists_subgaussian_opNorm_witness :
    ∃ (b : Matrix (Fin 2) (Fin 2) ℝ) (g : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      b.IsSymm ∧
      (∀ ω, (g ω).IsSymm) ∧
      (∀ ω i, g ω i i = 0) ∧
      (∀ i j, Measurable (fun ω ↦ g ω i j)) ∧
      iIndepFun (fun (p : {p : Fin 2 × Fin 2 // p.1 < p.2}) ω ↦ g ω p.val.1 p.val.2)
        TauCeti.Probability.rademacherMeasure ∧
      (∀ p : {p : Fin 2 × Fin 2 // p.1 < p.2},
        HasSubgaussianMGF (fun ω ↦ g ω p.val.1 p.val.2) ((1 : ℝ≥0) ^ 2)
          TauCeti.Probability.rademacherMeasure) ∧
      ∫ ω, ‖Matrix.hadamard b (g ω)‖ ∂TauCeti.Probability.rademacherMeasure = 1 := by
  let b : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let g : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ Matrix.of fun i j ↦ if i = j then 0 else ω
  have hb : b.IsSymm := by ext i j; simp [b, eq_comm]
  have hg_symm (ω : ℝ) : (g ω).IsSymm := by ext i j; simp [g, eq_comm]
  have hg_diag (ω : ℝ) (i : Fin 2) : g ω i i = 0 := by simp [g]
  have hg_meas (i j : Fin 2) : Measurable (fun ω : ℝ ↦ g ω i j) := by
    by_cases h : i = j
    · simp only [g, Matrix.of_apply, h, ↓reduceIte]; exact measurable_const
    · simp only [g, Matrix.of_apply, h, ↓reduceIte]; exact measurable_id
  have hrad_subG : HasSubgaussianMGF (fun ω : ℝ ↦ ω) ((1 : ℝ≥0) ^ 2)
      TauCeti.Probability.rademacherMeasure := by
    have hae : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        Measure.map_id] with x hx
      rcases hx with rfl | rfl <;> norm_num
    have h1 := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero measurable_id.aemeasurable hae
      TauCeti.Probability.integral_id_rademacherMeasure
    have hparam : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) ^ 2 := by
      apply NNReal.coe_injective; norm_num
    rw [hparam] at h1
    exact h1
  have hcard1 : Subsingleton {p : Fin 2 × Fin 2 // p.1 < p.2} := ⟨fun p q ↦ by
    rcases p with ⟨⟨a, c⟩, h1⟩; rcases q with ⟨⟨a', c'⟩, h2⟩
    have h1' : a.val < c.val := h1
    have h2' : a'.val < c'.val := h2
    have ha : a = 0 := Fin.ext (by omega)
    have hc : c = 1 := Fin.ext (by omega)
    have ha' : a' = 0 := Fin.ext (by omega)
    have hc' : c' = 1 := Fin.ext (by omega)
    subst ha; subst hc; subst ha'; subst hc'; rfl⟩
  have hg_indep : iIndepFun (fun (p : {p : Fin 2 × Fin 2 // p.1 < p.2}) ω ↦ g ω p.val.1 p.val.2)
      TauCeti.Probability.rademacherMeasure := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    · have hS : S = {p} := Finset.ext fun q ↦
        ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim q p),
          fun h ↦ (Finset.mem_singleton.mp h) ▸ hp⟩
      rw [hS]; simp
  have hg_subG (p : {p : Fin 2 × Fin 2 // p.1 < p.2}) :
      HasSubgaussianMGF (fun ω ↦ g ω p.val.1 p.val.2) ((1 : ℝ≥0) ^ 2)
        TauCeti.Probability.rademacherMeasure := by
    have hne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
    have hfun : (fun ω : ℝ ↦ g ω p.val.1 p.val.2) = fun ω ↦ ω := by
      ext ω; simp [g, hne]
    rw [hfun]; exact hrad_subG
  have hae_norm :
      (fun ω : ℝ ↦ ‖Matrix.hadamard b (g ω)‖) =ᵐ[TauCeti.Probability.rademacherMeasure]
        fun _ ↦ (1 : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      Measure.map_id] with ω hω
    have hω' : ω = 1 ∨ ω = -1 := hω
    set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.hadamard b (g ω)
    have hsq1 : Aᴴ * A = 1 := by
      ext i j
      rcases hω' with rfl | rfl <;>
        fin_cases i <;> fin_cases j <;>
        simp [A, b, g, Matrix.mul_apply, Matrix.hadamard_apply, Fin.sum_univ_two]
    have hone : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
      exact ContinuousLinearMap.norm_id
    have hn2 : ‖A‖ ^ 2 = 1 := by
      have h1 := Matrix.l2_opNorm_conjTranspose_mul_self A
      rw [hsq1, hone] at h1
      linarith
    nlinarith [norm_nonneg A]
  refine ⟨b, g, hb, hg_symm, hg_diag, hg_meas, hg_indep, hg_subG, ?_⟩
  rw [integral_congr_ae hae_norm, integral_const, probReal_univ, one_smul]

/-- **Degenerate-profile tightness check.** When the deterministic weight matrix $b = 0$, the
Hadamard product $b \odot g$ vanishes identically, achieving equality `0 = 0` in the
Bandeira–van Handel upper bound. -/
theorem integral_l2_opNorm_hadamard_subgaussian_zero_profile
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [LinearOrder V]
    {P : Measure Ω} [IsProbabilityMeasure P] (hV : 2 ≤ Fintype.card V)
    (g : Ω → Matrix V V ℝ) (κ : ℝ≥0) :
    Integrable (fun ω ↦ ‖Matrix.hadamard (0 : Matrix V V ℝ) (g ω)‖) P ∧
      ∫ ω, ‖Matrix.hadamard (0 : Matrix V V ℝ) (g ω)‖ ∂P =
        9216 * (κ : ℝ) *
          (Finset.univ.sup'
              (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
              (fun i : V ↦ Real.sqrt (∑ j : V, (0 : Matrix V V ℝ) i j ^ 2)) +
            Finset.univ.sup'
              (Finset.univ_nonempty_iff.mpr
                ((Fintype.card_pos_iff.mp (by omega)).map fun v ↦ (v, v)))
              (fun p : V × V ↦ |(0 : Matrix V V ℝ) p.1 p.2|) *
              Real.sqrt (Real.log (Fintype.card V : ℝ))) := by
  simp

end MainTheorems

end ProbabilityTheory
