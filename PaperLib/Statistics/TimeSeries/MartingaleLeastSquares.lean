module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
public import PaperLib.Statistics.TimeSeries.MartingaleSmallBall
public import PaperLib.Statistics.TimeSeries.SelfNormalizedMartingale

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Least-Squares Identification Without Mixing Under BMSB Excitation

This module formalizes high-probability spectral-norm error bounds for ordinary least-squares
estimators under the block-martingale small-ball (BMSB) excitation condition (Simchowitz, Mania,
Tu, Jordan, and Recht, 2018), proved under standard Lean axioms by combining
`ProbabilityTheory.IsBlockMartingaleSmallBall` with the self-normalized matrix martingale bound in
`PaperLib.Statistics.TimeSeries.SelfNormalizedMartingale`.

## Main declarations

- `ProbabilityTheory.lse_spectralNorm_error_bound_of_bmsb` and
  `ProbabilityTheory.lse_spectralNorm_error_bound_of_bmsb_range`: ordinary least-squares
  spectral-norm error bounds under BMSB excitation.
- `ProbabilityTheory.exists_nontrivial_isCondSubgaussianVec_and_lse_bound` and
  `ProbabilityTheory.exists_counterexample_lse_without_gram_dominance`: Rademacher witness and
  sharpness counterexample without $(\bar{\Gamma} - \Gamma_{\mathrm{sb}})$-positive
  semidefiniteness.

## References

* Negin Musavi, Ziyao Guo, Geir E. Dullerud, Yingying Li, *Finite Sample Identification of
  Analytic Nonlinear Systems*, arXiv:2608.29908 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Matrix MeasureTheory Metric Real Set
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace ProbabilityTheory

section MatrixHelpers

private def gramWin {Ω : Type*} {dx : ℕ} (x : ℕ → Ω → EuclideanSpace ℝ (Fin dx))
    (t₀ T : ℕ) (ω : Ω) : Matrix (Fin dx) (Fin dx) ℝ :=
  ∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp

private def crossWin {Ω : Type*} {dx dy : ℕ} (w : ℕ → Ω → EuclideanSpace ℝ (Fin dy))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin dx)) (t₀ T : ℕ) (ω : Ω) : Matrix (Fin dy) (Fin dx) ℝ :=
  ∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (w t ω).ofLp (x t ω).ofLp


private lemma inner_toEuclideanLin_eq_dot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_toEuclideanLin_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪v, Aᵀ.toEuclideanLin u⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dot, inner_toEuclideanLin_eq_dot, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose]; exact dotProduct_comm _ _


private lemma inner_le_inner_of_loewner {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hab : A ≤ B) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪z, A.toEuclideanLin z⟫_ℝ ≤ ⟪z, B.toEuclideanLin z⟫_ℝ := by
  have h : 0 ≤ ⟪z, (B - A).toEuclideanLin z⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dot]
    simpa using (Matrix.le_iff.mp hab).re_dotProduct_nonneg z.ofLp
  rw [map_sub, LinearMap.sub_apply, inner_sub_right] at h; linarith

private lemma posDef_cfc_sqrt_mat {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) : (CFC.sqrt A).PosDef := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  refine ((CFC.sqrt_nonneg A).posSemidef).posDef_iff_det_ne_zero.mpr fun h0 ↦ ?_
  have hpos : (0 : ℝ) < A.det := hA.det_pos
  rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos; exact lt_irrefl (0 : ℝ) hpos

private lemma inv_sqrt_mul_inv_sqrt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  set R := CFC.sqrt A
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr (posDef_cfc_sqrt_mat hA).det_pos.ne'
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  calc R⁻¹ * R⁻¹ = R⁻¹ * R⁻¹ * (A * A⁻¹) := by
        rw [Matrix.mul_nonsing_inv A hA_unit, Matrix.mul_one]
    _ = R⁻¹ * (R⁻¹ * R) * R * A⁻¹ := by rw [← hRR]; simp only [Matrix.mul_assoc]
    _ = A⁻¹ := by rw [Matrix.nonsing_inv_mul R hR_unit, Matrix.mul_one,
          Matrix.nonsing_inv_mul R hR_unit, Matrix.one_mul]

private lemma transpose_inv_sqrt {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ := by
  have hsymm : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((CFC.sqrt_nonneg A).posSemidef).isHermitian.eq
  rw [Matrix.transpose_nonsing_inv, hsymm]

private lemma norm_sq_inv_sqrt_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖(CFC.sqrt A)⁻¹.toEuclideanLin z‖ ^ 2 = ⟪z, A⁻¹.toEuclideanLin z⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose, transpose_inv_sqrt]
  simp only [toEuclideanLin, toLpLin_apply, mulVec_mulVec, inv_sqrt_mul_inv_sqrt hA]

private lemma smul_posDef_inv {d : ℕ} {c : ℝ} (hc : 0 < c) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hcA_unit : IsUnit (c • A).det := isUnit_iff_ne_zero.mpr (hA.smul hc).det_pos.ne'
  calc (c • A)⁻¹ = (c • A)⁻¹ * ((c • A) * (c⁻¹ • A⁻¹)) := by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', one_smul,
          Matrix.mul_nonsing_inv A hA_unit, Matrix.mul_one]
    _ = c⁻¹ • A⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (c • A) hcA_unit, one_mul]



private lemma ae_finset_all_zero {Ω α : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [Zero α]
    {s : Finset ℕ} {f : ℕ → Ω → α} (hf : ∀ t ∈ s, f t =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ, ∀ t ∈ s, f t ω = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ h ↦ absurd h (Finset.notMem_empty _)
  | @insert a s' _ ih =>
    filter_upwards [hf a (Finset.mem_insert_self a s'),
      ih fun t ht ↦ hf t (Finset.mem_insert_of_mem ht)] with ω h1 h2 t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact h1
    · exact h2 t ht'

end MatrixHelpers

/-! ### 1. Least-Squares Spectral-Norm Error Bound Under BMSB Excitation -/

section LeastSquaresBMSB

private lemma posDef_of_posDef_le {d : ℕ} {V G : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) (hVG : V ≤ G) : G.PosDef := by
  simpa only [add_sub_cancel] using hV.add_posSemidef (Matrix.le_iff.mp hVG)

private lemma horizon_implies_block_coverage {dx k T : ℕ} {p δ detRatio : ℝ}
    (hdx : 0 < dx) (hk : 0 < k) (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ3 : δ < 1 / 3)
    (hdet : 1 ≤ detRatio) (hT : (10 * (k : ℝ) / p ^ 2) *
      (Real.log (1 / δ) + Real.log detRatio + 2 * (dx : ℝ) * Real.log (10 / p)) ≤ (T : ℝ)) :
    0 < T ∧ (56 / 57 : ℝ) * (T : ℝ) ≤ (((T / k) * k : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog300 : (57 / 10 : ℝ) < Real.log 3 + 2 * Real.log 10 := by
    have hlog := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 255 < (300 : ℝ) ^ 31)
    rw [Real.log_pow, Real.log_pow, show (300 : ℝ) = 3 * 10 ^ 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hlog
    push_cast at hlog; linarith [Real.log_two_gt_d9]
  have hlog_δ : Real.log 3 < Real.log (1 / δ) :=
    Real.log_lt_log (by norm_num) ((lt_div_iff₀ hδ0).mpr (by linarith))
  have hlog_p : Real.log 10 < Real.log (10 / p) :=
    Real.log_lt_log (by norm_num) ((lt_div_iff₀ hp0).mpr (by linarith))
  have hdx1 : (1 : ℝ) ≤ dx := Nat.one_le_cast.mpr hdx
  have hlog_det : 0 ≤ Real.log detRatio := Real.log_nonneg hdet
  have hlog10_pos : 0 < Real.log (10 / p) := lt_trans (Real.log_pos (by norm_num)) hlog_p
  have hsum_gt : (57 / 10 : ℝ) < Real.log (1 / δ) + Real.log detRatio +
      2 * (dx : ℝ) * Real.log (10 / p) := by nlinarith
  have hfac : 10 * (k : ℝ) ≤ 10 * (k : ℝ) / p ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hp0)]
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : p ^ 2 ≤ 1) hk_pos.le]
  have h57k_nat : 57 * k ≤ T := by
    exact_mod_cast (calc 57 * (k : ℝ) = (10 * (k : ℝ)) * (57 / 10) := by ring
      _ ≤ _ := mul_le_mul hfac hsum_gt.le (by norm_num) (by positivity)
      _ ≤ (T : ℝ) := hT)
  have hq : 57 ≤ T / k := (Nat.le_div_iff_mul_le hk).mpr h57k_nat
  have hdiv_mod := Nat.div_add_mod' T k; have hmod_lt := Nat.mod_lt T hk
  have hreal_ineq : (56 : ℝ) * (T : ℝ) ≤ 57 * (((T / k) * k : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : 56 * T ≤ 57 * ((T / k) * k))
  exact ⟨by omega, by linarith⟩

private lemma lse_error_eq_cross_mul_inv_gram {dx dy t₀ T : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin dx)} {y w : ℕ → EuclideanSpace ℝ (Fin dy)}
    {Θ_star Θ_hat : Matrix (Fin dy) (Fin dx) ℝ}
    (hmodel : ∀ t ∈ Finset.Ico t₀ (t₀ + T), y t = Θ_star.toEuclideanLin (x t) + w t)
    (hlse : Matrix.IsMatrixLeastSquaresSol (Matrix.of fun (s : Fin T) j ↦ (x (t₀ + s)).ofLp j)
      (Matrix.of fun (s : Fin T) i ↦ (y (t₀ + s)).ofLp i) Θ_hatᵀ)
    (hG_pd : (∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (x t).ofLp (x t).ofLp).PosDef) :
    Θ_hat - Θ_star =
      ((∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (w t).ofLp (x t).ofLp) *
        (CFC.sqrt (∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (x t).ofLp (x t).ofLp))⁻¹) *
        (CFC.sqrt (∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (x t).ofLp (x t).ofLp))⁻¹ := by
  set X_mat : Matrix (Fin T) (Fin dx) ℝ := Matrix.of fun (s : Fin T) j ↦ (x (t₀ + s)).ofLp j
  set Y_mat : Matrix (Fin T) (Fin dy) ℝ := Matrix.of fun (s : Fin T) i ↦ (y (t₀ + s)).ofLp i
  set W_mat : Matrix (Fin T) (Fin dy) ℝ := Matrix.of fun (s : Fin T) i ↦ (w (t₀ + s)).ofLp i
  set G : Matrix (Fin dx) (Fin dx) ℝ :=
    ∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (x t).ofLp (x t).ofLp
  set S : Matrix (Fin dy) (Fin dx) ℝ :=
    ∑ t ∈ Finset.Ico t₀ (t₀ + T), Matrix.vecMulVec (w t).ofLp (x t).ofLp
  have hY_eq : Y_mat = X_mat * Θ_starᵀ + W_mat := by
    ext s i; have hs_mem : t₀ + (s : ℕ) ∈ Finset.Ico t₀ (t₀ + T) :=
      Finset.mem_Ico.mpr ⟨Nat.le_add_right t₀ s, Nat.add_lt_add_left s.isLt t₀⟩
    have hm := congrArg (fun v : EuclideanSpace ℝ (Fin dy) ↦ v.ofLp i) (hmodel _ hs_mem)
    simp only [Y_mat, X_mat, W_mat, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, PiLp.add_apply, toEuclideanLin, toLpLin_apply, Matrix.mulVec,
      dotProduct] at hm ⊢
    rw [hm]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hXX_eq_G : X_matᴴ * X_mat = G := by
    ext j₁ j₂; simp only [X_mat, G, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range]
  have hXW_eq_ST : X_matᴴ * W_mat = Sᵀ := by
    ext j i; simp only [X_mat, W_mat, S, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial, Matrix.of_apply, Matrix.transpose_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply]
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm ((x (t₀ + k)).ofLp j) ((w (t₀ + k)).ofLp i)
  have hnorm_eq := Matrix.isMatrixLeastSquaresSol_iff_conjTranspose_mul_eq.mp hlse
  rw [hY_eq, Matrix.mul_add, ← Matrix.mul_assoc, hXX_eq_G, hXW_eq_ST] at hnorm_eq
  have hdiff : G * (Θ_hatᵀ - Θ_starᵀ) = Sᵀ := by
    rw [Matrix.mul_sub, hnorm_eq, add_sub_cancel_left]
  have hGT : Gᵀ = G := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hG_pd.isHermitian.eq
  have hdiffT : (Θ_hat - Θ_star) * G = S := by
    have htr := congrArg Matrix.transpose hdiff
    rwa [Matrix.transpose_mul, hGT, Matrix.transpose_sub, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.transpose_transpose] at htr
  calc Θ_hat - Θ_star = ((Θ_hat - Θ_star) * G) * G⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'),
          Matrix.mul_one]
    _ = (S * (CFC.sqrt G)⁻¹) * (CFC.sqrt G)⁻¹ := by
        rw [hdiffT, Matrix.mul_assoc, inv_sqrt_mul_inv_sqrt hG_pd]

/-- **General least-squares spectral-norm error bound under BMSB excitation** (Simchowitz, Mania,
Tu, Jordan, and Recht, 2018, Theorem 2.4): for the linear model $y_t = \Theta_\star x_t + w_t$ on
$[t_0, t_0 + T)$ with conditionally $\kappa_w$-sub-Gaussian disturbances $w$,
$(k, \Gamma_{\mathrm{sb}}, p)$-BMSB covariates $x$ ($d_x > 0$), Gram upper-envelope
$\bar{\Gamma} \succeq \Gamma_{\mathrm{sb}}$ failing with probability at most $\delta \in (0, 1/3)$,
and sufficient horizon $T$, any ordinary least-squares estimator $\widehat{\Theta}$ achieves the
minimax-rate operator-norm error bound with probability at least $1 - 3\delta$. -/
theorem lse_spectralNorm_error_bound_of_bmsb
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {dx dy : ℕ} [NeZero dx]
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin dx)} {y w : ℕ → Ω → EuclideanSpace ℝ (Fin dy)}
    {ℱ : Filtration ℕ m₀} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Θ_star : Matrix (Fin dy) (Fin dx) ℝ} {κ_w p δ : ℝ} {k t₀ T : ℕ}
    {Γsb Γbar : Matrix (Fin dx) (Fin dx) ℝ}
    (hmodel : ∀ ω, ∀ t ∈ Finset.Ico t₀ (t₀ + T), y t ω = Θ_star.toEuclideanLin (x t ω) + w t ω)
    (hw : IsCondSubgaussianVec w ℱ μ κ_w) (hx : IsBlockMartingaleSmallBall x ℱ μ k Γsb p)
    (hLe : (Γbar - Γsb).PosSemidef) (hub : μ.real {ω | ¬ (∑ t ∈ Finset.Ico t₀ (t₀ + T),
      Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp ≤ (T : ℝ) • Γbar)} ≤ δ)
    (hδ0 : 0 < δ) (hδ3 : δ < 1 / 3) (hT : (10 * (k : ℝ) / p ^ 2) * (Real.log (1 / δ) +
      Real.log (Γbar * Γsb⁻¹).det + 2 * (dx : ℝ) * Real.log (10 / p)) ≤ (T : ℝ))
    {Θ_hat : Ω → Matrix (Fin dy) (Fin dx) ℝ}
    (hlse : ∀ ω, Matrix.IsMatrixLeastSquaresSol
      (Matrix.of fun (s : Fin T) j ↦ (x (t₀ + s) ω).ofLp j)
      (Matrix.of fun (s : Fin T) i ↦ (y (t₀ + s) ω).ofLp i) (Θ_hat ω)ᵀ) :
    1 - 3 * δ ≤ μ.real {ω | Matrix.spectralNorm (Θ_hat ω - Θ_star) ≤ (90 * κ_w / p) *
      Real.sqrt (((dy : ℝ) + Real.log (1 / δ) + Real.log (Γbar * Γsb⁻¹).det +
        (dx : ℝ) * Real.log (10 / p)) / ((T : ℝ) * hx.posDef.isHermitian.minEigenvalue))} := by
  classical
  have hdx : 0 < dx := NeZero.pos dx
  have hdet_ge : 1 ≤ (Γbar * Γsb⁻¹).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', ← div_eq_mul_inv,
      one_le_div hx.posDef.det_pos]; exact hx.posDef.posSemidef.det_le_det (Matrix.le_iff.mpr hLe)
  obtain ⟨hT_pos, hSk⟩ := horizon_implies_block_coverage hdx hx.k_pos hx.p_pos hx.p_lt_one
    hδ0 hδ3 hdet_ge hT
  have hT_real_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hp_pos : 0 < p := hx.p_pos; have hp_lt1 : p < 1 := hx.p_lt_one
  have hlmin_pos : 0 < hx.posDef.isHermitian.minEigenvalue := hx.posDef.minEigenvalue_pos
  let G := gramWin x t₀ T; let S := crossWin w x t₀ T
  set cV : ℝ := (1 / 80 : ℝ) * p ^ 2 * (T : ℝ); have hcV_pos : 0 < cV := by positivity
  set V : Matrix (Fin dx) (Fin dx) ℝ := cV • Γsb
  set V_max : Matrix (Fin dx) (Fin dx) ℝ := (T : ℝ) • Γbar
  have hV_pd : V.PosDef := hx.posDef.smul hcV_pos
  have hVmax_sub_V : (V_max - V).PosSemidef := by
    have heq : V_max - V = (T : ℝ) • (Γbar - Γsb) + ((T : ℝ) - cV) • Γsb := by
      ext i j; simp [V_max, V, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
    have hcV_lt_T : 0 ≤ (T : ℝ) - cV := by
      dsimp only [cV]; nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : p ^ 2 ≤ 1)
        hT_real_pos.le]
    exact heq ▸ (hLe.smul hT_real_pos.le).add (hx.posDef.posSemidef.smul hcV_lt_T)
  set num : ℝ := (dy : ℝ) + Real.log (1 / δ) + Real.log (Γbar * Γsb⁻¹).det +
    (dx : ℝ) * Real.log (10 / p)
  have hnum_nn : 0 ≤ num := by
    have h1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    have h2 : 0 ≤ Real.log (Γbar * Γsb⁻¹).det := Real.log_nonneg hdet_ge
    have h3 : 0 ≤ Real.log (10 / p) := Real.log_nonneg ((le_div_iff₀ hp_pos).mpr (by linarith))
    dsimp only [num]; positivity
  set bound : ℝ :=
    (90 * κ_w / p) * Real.sqrt (num / ((T : ℝ) * hx.posDef.isHermitian.minEigenvalue))
  have hκ_nn : 0 ≤ κ_w := hw.nonneg; have hbound_nn : 0 ≤ bound := by positivity
  set E1 : Set Ω := {ω | ¬ (G ω ≤ V_max)}; set E2 : Set Ω := {ω | G ω ≤ V_max ∧ ¬ (V ≤ G ω)}
  set E3 : Set Ω := {ω | V ≤ G ω ∧ G ω ≤ V_max ∧ bound < Matrix.spectralNorm (Θ_hat ω - Θ_star)}
  have hE2_le : μ.real E2 ≤ δ := hx.measureReal_gram_not_le_le hdx hLe hδ0 t₀ T hSk hT
  have hinv_sqrt_norm : ∀ ω, V ≤ G ω → Matrix.spectralNorm ((CFC.sqrt (G ω))⁻¹) ≤
      Real.sqrt (80 / (p ^ 2 * (T : ℝ) * hx.posDef.isHermitian.minEigenvalue)) := fun ω hVG ↦ by
    have hG_pd := posDef_of_posDef_le hV_pd hVG
    have hGinv_le : (G ω)⁻¹ ≤ cV⁻¹ • Γsb⁻¹ := by
      have h1 := Matrix.PosDef.inv_le_inv hV_pd hVG; rwa [smul_posDef_inv hcV_pos hx.posDef] at h1
    set B : ℝ := Real.sqrt (80 / (p ^ 2 * (T : ℝ) * hx.posDef.isHermitian.minEigenvalue))
    refine (Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)).mpr fun z ↦
      le_of_pow_le_pow_left₀ (n := 2) (by decide)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z)) (by
        rw [norm_sq_inv_sqrt_apply hG_pd]; have hloew := inner_le_inner_of_loewner hGinv_le z
        rw [map_smul, LinearMap.smul_apply, real_inner_smul_right] at hloew
        have hquad := (hx.posDef.inv_quadratic_bounds z).2; simp only [RCLike.re_to_real] at hquad
        have hcV_inv : cV⁻¹ * hx.posDef.isHermitian.minEigenvalue⁻¹ = B ^ 2 := by
          dsimp only [B, cV]; rw [Real.sq_sqrt (by positivity)]
          field_simp [hp_pos.ne', hT_real_pos.ne', hlmin_pos.ne']
        calc ⟪z, (G ω)⁻¹.toEuclideanLin z⟫_ℝ ≤ cV⁻¹ * ⟪z, Γsb⁻¹.toEuclideanLin z⟫_ℝ := hloew
          _ ≤ cV⁻¹ * (hx.posDef.isHermitian.minEigenvalue⁻¹ * ‖z‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hquad (inv_pos.mpr hcV_pos).le
          _ = (B * ‖z‖) ^ 2 := by rw [← mul_assoc, hcV_inv, mul_pow])
  have hE3_le : μ.real E3 ≤ δ := by
    by_cases hκ0 : κ_w = 0
    · have hw0 : IsCondSubgaussianVec w ℱ μ 0 := hκ0 ▸ hw
      have hnull : μ E3 = 0 := by
        refine measure_mono_null (t := {ω | ¬ ∀ t ∈ Finset.Ico t₀ (t₀ + T), w t ω = 0})
          (fun ω ⟨hVG, _, hgt⟩ hall_ω ↦ ?_)
          (ae_iff.mp (ae_finset_all_zero fun t _ ↦ hw0.ae_eq_zero_of_zero t))
        have herr := lse_error_eq_cross_mul_inv_gram
          (fun t ht ↦ hmodel ω t ht) (hlse ω) (posDef_of_posDef_le hV_pd hVG)
        have hS0 : S ω = 0 := Finset.sum_eq_zero fun t ht ↦ by
          rw [hall_ω t ht]; ext i j; simp [Matrix.vecMulVec_apply]
        change Θ_hat ω - Θ_star = S ω * (CFC.sqrt (G ω))⁻¹ * (CFC.sqrt (G ω))⁻¹ at herr
        rw [herr, hS0, Matrix.zero_mul, Matrix.zero_mul, Matrix.spectralNorm_zero] at hgt
        linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact hδ0.le
    · set τ : ℝ := 4 * κ_w * Real.sqrt (2 * (dy : ℝ) +
        ((dx : ℝ) * Real.log 2 + Real.log (V_max * V⁻¹).det) / 2 + Real.log (1 / δ))
      have hVm_V_det : (V_max * V⁻¹).det = (80 / p ^ 2) ^ dx * (Γbar * Γsb⁻¹).det := by
        have hprod : V_max * V⁻¹ = (80 / p ^ 2) • (Γbar * Γsb⁻¹) := by
          dsimp only [V_max, V]
          rw [smul_posDef_inv hcV_pos hx.posDef, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          congr 1; dsimp only [cV]; field_simp [hp_pos.ne', hT_real_pos.ne']
        rw [hprod, Matrix.det_smul, Fintype.card_fin]
      have hrad_le_2num : 2 * (dy : ℝ) + ((dx : ℝ) * Real.log 2 +
          Real.log (V_max * V⁻¹).det) / 2 + Real.log (1 / δ) ≤ 2 * num := by
        rw [hVm_V_det, Real.log_mul (by positivity) (by linarith), Real.log_pow]
        have hlog160 : (Real.log 2 + Real.log (80 / p ^ 2)) / 2 ≤ 2 * Real.log (10 / p) := by
          rw [← Real.log_mul (by norm_num) (by positivity),
            show 2 * (80 / p ^ 2) = 160 / p ^ 2 by ring]
          have hlt4 : 160 / p ^ 2 ≤ (10 / p) ^ 4 := by
            have h10p : 10 < 10 / p := (lt_div_iff₀ hp_pos).mpr (by linarith)
            have hsq10 : 100 ≤ (10 / p) ^ 2 := by nlinarith
            rw [show 160 / p ^ 2 = (16 / 10 : ℝ) * (10 / p) ^ 2 by ring,
              show (10 / p) ^ 4 = (10 / p) ^ 2 * (10 / p) ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have hlog4 := Real.log_le_log (by positivity) hlt4
          rw [Real.log_pow] at hlog4; push_cast at hlog4; linarith
        have hdx_mul := mul_le_mul_of_nonneg_left hlog160 (Nat.cast_nonneg (α := ℝ) dx)
        have hδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
        have hdet_nn : 0 ≤ Real.log (Γbar * Γsb⁻¹).det := Real.log_nonneg hdet_ge
        dsimp only [num]; linarith
      have hτ_mul_le_bound : τ *
          Real.sqrt (80 / (p ^ 2 * (T : ℝ) * hx.posDef.isHermitian.minEigenvalue)) ≤ bound :=
        calc τ * Real.sqrt (80 / (p ^ 2 * (T : ℝ) * hx.posDef.isHermitian.minEigenvalue))
            ≤ (4 * κ_w * Real.sqrt (2 * num)) *
                Real.sqrt (80 / (p ^ 2 * (T : ℝ) * hx.posDef.isHermitian.minEigenvalue)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Real.sqrt_le_sqrt hrad_le_2num) (by positivity)) (Real.sqrt_nonneg _)
          _ = (Real.sqrt 2560 * κ_w / p) *
                Real.sqrt (num / ((T : ℝ) * hx.posDef.isHermitian.minEigenvalue)) := by
              rw [mul_assoc, ← Real.sqrt_mul (by positivity),
                show (2 * num) * (80 / (p ^ 2 * (T : ℝ) * hx.posDef.isHermitian.minEigenvalue)) =
                  (160 / p ^ 2) * (num / ((T : ℝ) * hx.posDef.isHermitian.minEigenvalue)) by ring,
                Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num),
                Real.sqrt_sq hp_pos.le, show (4 : ℝ) * Real.sqrt 160 = Real.sqrt 2560 by
                  rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
                    ← Real.sqrt_mul (by norm_num)]; congr 1; norm_num |>.symm]; ring
          _ ≤ bound := by
              refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by
                  rw [show (90 : ℝ) = Real.sqrt (90 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
                  exact Real.sqrt_le_sqrt (by norm_num)) hκ_nn) hp_pos.le) (Real.sqrt_nonneg _)
      have hsub_sn : E3 ⊆ {ω | V ≤ G ω ∧ G ω ≤ V_max ∧
          τ < Matrix.spectralNorm (S ω * (CFC.sqrt (G ω))⁻¹)} := fun ω ⟨hVG, hGVm, hgt⟩ ↦ by
        refine ⟨hVG, hGVm, lt_of_not_ge fun hle_τ ↦ ?_⟩
        have herr : Θ_hat ω - Θ_star = (S ω * (CFC.sqrt (G ω))⁻¹) * (CFC.sqrt (G ω))⁻¹ :=
          lse_error_eq_cross_mul_inv_gram
            (fun t ht ↦ hmodel ω t ht) (hlse ω) (posDef_of_posDef_le hV_pd hVG)
        have hsn : Matrix.spectralNorm (Θ_hat ω - Θ_star) ≤ bound :=
          calc Matrix.spectralNorm (Θ_hat ω - Θ_star)
              = Matrix.spectralNorm ((S ω * (CFC.sqrt (G ω))⁻¹) * (CFC.sqrt (G ω))⁻¹) := by
                rw [herr]
            _ ≤ Matrix.spectralNorm (S ω * (CFC.sqrt (G ω))⁻¹) *
                  Matrix.spectralNorm ((CFC.sqrt (G ω))⁻¹) := Matrix.spectralNorm_mul_le _ _
            _ ≤ τ * Real.sqrt (80 / (p ^ 2 * (T : ℝ) * hx.posDef.isHermitian.minEigenvalue)) :=
                mul_le_mul hle_τ (hinv_sqrt_norm ω hVG)
                  (Matrix.spectralNorm_nonneg _) (by positivity)
            _ ≤ bound := hτ_mul_le_bound
        linarith
      exact (measureReal_mono hsub_sn (measure_ne_top μ _)).trans
        (hw.measureReal_selfNormalized_spectralNorm_gt_le hx.stronglyAdapted hV_pd
          hVmax_sub_V hδ0 t₀ T)
  set Good : Set Ω := {ω | Matrix.spectralNorm (Θ_hat ω - Θ_star) ≤ bound}
  have hcompl_sub : Goodᶜ ⊆ (E1 ∪ E2) ∪ E3 := fun ω hω ↦ by
    have hgt : bound < Matrix.spectralNorm (Θ_hat ω - Θ_star) :=
      lt_of_not_ge (Set.mem_compl_iff Good ω |>.mp hω)
    by_cases hGVm : G ω ≤ V_max
    · by_cases hVG : V ≤ G ω
      · exact Or.inr ⟨hVG, hGVm, hgt⟩
      · exact Or.inl (Or.inr ⟨hGVm, hVG⟩)
    · exact Or.inl (Or.inl hGVm)
  have hcompl_le : μ.real Goodᶜ ≤ 3 * δ :=
    calc μ.real Goodᶜ ≤ μ.real ((E1 ∪ E2) ∪ E3) :=
          measureReal_mono hcompl_sub (measure_ne_top μ _)
      _ ≤ μ.real (E1 ∪ E2) + μ.real E3 := measureReal_union_le _ _
      _ ≤ (μ.real E1 + μ.real E2) + μ.real E3 := add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ (δ + δ) + δ := add_le_add (add_le_add hub hE2_le) hE3_le
      _ = 3 * δ := by ring
  have huniv : (1 : ℝ) ≤ μ.real Good + μ.real Goodᶜ :=
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ = μ.real (Good ∪ Goodᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ.real Good + μ.real Goodᶜ := measureReal_union_le Good Goodᶜ
  linarith

/-- **Least-squares spectral-norm error bound under BMSB excitation on `[0, T)`**: specialization
of `ProbabilityTheory.lse_spectralNorm_error_bound_of_bmsb` to starting time $t_0 = 0$. -/
theorem lse_spectralNorm_error_bound_of_bmsb_range
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {dx dy : ℕ} [NeZero dx]
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin dx)} {y w : ℕ → Ω → EuclideanSpace ℝ (Fin dy)}
    {ℱ : Filtration ℕ m₀} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Θ_star : Matrix (Fin dy) (Fin dx) ℝ} {κ_w p δ : ℝ} {k T : ℕ}
    {Γsb Γbar : Matrix (Fin dx) (Fin dx) ℝ}
    (hmodel : ∀ ω, ∀ t ∈ Finset.range T, y t ω = Θ_star.toEuclideanLin (x t ω) + w t ω)
    (hw : IsCondSubgaussianVec w ℱ μ κ_w) (hx : IsBlockMartingaleSmallBall x ℱ μ k Γsb p)
    (hLe : (Γbar - Γsb).PosSemidef) (hub : μ.real {ω | ¬ (∑ t ∈ Finset.range T,
      Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp ≤ (T : ℝ) • Γbar)} ≤ δ)
    (hδ0 : 0 < δ) (hδ3 : δ < 1 / 3) (hT : (10 * (k : ℝ) / p ^ 2) * (Real.log (1 / δ) +
      Real.log (Γbar * Γsb⁻¹).det + 2 * (dx : ℝ) * Real.log (10 / p)) ≤ (T : ℝ))
    {Θ_hat : Ω → Matrix (Fin dy) (Fin dx) ℝ}
    (hlse : ∀ ω, Matrix.IsMatrixLeastSquaresSol (Matrix.of fun (s : Fin T) j ↦ (x s ω).ofLp j)
      (Matrix.of fun (s : Fin T) i ↦ (y s ω).ofLp i) (Θ_hat ω)ᵀ) :
    1 - 3 * δ ≤ μ.real {ω | Matrix.spectralNorm (Θ_hat ω - Θ_star) ≤ (90 * κ_w / p) *
      Real.sqrt (((dy : ℝ) + Real.log (1 / δ) + Real.log (Γbar * Γsb⁻¹).det +
        (dx : ℝ) * Real.log (10 / p)) / ((T : ℝ) * hx.posDef.isHermitian.minEigenvalue))} := by
  have hIco : Finset.Ico 0 (0 + T) = Finset.range T := by simp
  refine lse_spectralNorm_error_bound_of_bmsb (t₀ := 0) (fun ω t ht ↦ hmodel ω t (hIco ▸ ht)) hw
    hx hLe (by simpa only [hIco] using hub) hδ0 hδ3 hT fun ω ↦ by
      simpa only [zero_add] using hlse ω

end LeastSquaresBMSB

/-! ### 2. Concrete Rademacher Witness and Hypothesis-Sharpness Counterexample -/

section WitnessesAndSharpness

private noncomputable def evenOddFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq t := MeasurableSpace.comap (fun (ω : ℕ → Bool) (i : Fin (2 * t + 1)) ↦ ω i) inferInstance
  mono' s t hst := by
    let res : (Fin (2 * t + 1) → Bool) → (Fin (2 * s + 1) → Bool) := fun g i ↦ g ⟨i, by omega⟩
    have hres : Measurable res :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (⟨i, by omega⟩ : Fin (2 * t + 1))
    change MeasurableSpace.comap (res ∘ fun (ω : ℕ → Bool) (j : Fin (2 * t + 1)) ↦ ω j)
      inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hres.comap_le
  le' t := (Measurable.of_eval fun i : Fin (2 * t + 1) ↦ measurable_pi_apply (i : ℕ)).comap_le

private lemma indep_coord_evenOddFiltration (P : ℕ → Measure Bool)
    [∀ n, IsProbabilityMeasure (P n)] {t n : ℕ} (hn : 2 * t + 1 ≤ n) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω n) inferInstance)
      (evenOddFiltration t) (Measure.infinitePi P) := by
  have hiind := iIndepFun_infinitePi (P := P) (fun _ : ℕ ↦ measurable_id (α := Bool))
  have hdisj : Disjoint ({n} : Finset ℕ) (Finset.range (2 * t + 1)) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_range]; omega
  have hind :=
    hiind.indepFun_finset {n} (Finset.range (2 * t + 1)) hdisj (fun k ↦ measurable_pi_apply k)
  exact (IndepFun_iff_Indep _ _ _).mp
    (hind.comp (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ)))
      (Measurable.of_eval fun i : Fin (2 * t + 1) ↦
        measurable_pi_apply (⟨i, Finset.mem_range.mpr i.isLt⟩ : Finset.range (2 * t + 1))))

private lemma stronglyAdapted_even_map (mapB : Bool → EuclideanSpace ℝ (Fin 1)) :
    StronglyAdapted evenOddFiltration (fun t (ω : ℕ → Bool) ↦ mapB (ω (2 * t))) := fun t ↦ by
  let idx : Fin (2 * t + 1) := ⟨2 * t, by omega⟩
  change StronglyMeasurable[evenOddFiltration t]
    ((fun g : Fin (2 * t + 1) → Bool ↦ mapB (g idx)) ∘
      fun (ω : ℕ → Bool) (i : Fin (2 * t + 1)) ↦ ω i)
  exact (((Measurable.of_discrete (f := mapB)).comp (measurable_pi_apply idx)).comp
    (Measurable.of_comap_le le_rfl)).stronglyMeasurable

private lemma abs_ofLp_zero_eq_one {v : EuclideanSpace ℝ (Fin 1)} (hv : ‖v‖ = 1) :
    |v.ofLp 0| = 1 := by
  have hsq := EuclideanSpace.norm_sq_eq v
  rw [hv, one_pow, Fin.sum_univ_one, Real.norm_eq_abs] at hsq
  exact (sq_eq_one_iff.mp hsq.symm).elim id fun h1 ↦ by linarith [abs_nonneg (v.ofLp 0)]

private lemma log_lt_of_exp_series {a : ℝ} (ha : 0 < a) (n : ℕ) {k : ℝ} (hk : 0 ≤ k)
    (hsum : a < ∑ i ∈ Finset.range n, k ^ i / i.factorial) : Real.log a < k := by
  rw [Real.log_lt_iff_lt_exp ha]; linarith [Real.sum_le_exp_of_nonneg hk n]

private lemma infinitePi_even_coord_prob {P : ℕ → Measure Bool} [∀ n, IsProbabilityMeasure (P n)]
    {t : ℕ} {q : unitInterval} (hP : P (2 * t) = bernoulliMeasure true false q) :
    (Measure.infinitePi P).real {ω : ℕ → Bool | ω (2 * t) = true} = (q : ℝ) := by
  have hpre : {ω : ℕ → Bool | ω (2 * t) = true} = (fun ω ↦ ω (2 * t)) ⁻¹' {true} := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply (measurable_pi_apply (2 * t))
    (MeasurableSet.singleton true), Measure.infinitePi_map_eval, ← measureReal_def, hP,
    bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false) q
      (MeasurableSet.singleton true) (Set.mem_singleton true) (by simp)]

private lemma bmsb_even_single_prob {P : ℕ → Measure Bool} [∀ n, IsProbabilityMeasure (P n)]
    {c0 p μ_prob : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp_le : p ≤ μ_prob)
    (hprob : ∀ t : ℕ, (Measure.infinitePi P).real {ω : ℕ → Bool | ω (2 * t) = true} = μ_prob)
    (hc0_0 : c0 = 0 ∨ c0 = -1) :
    IsBlockMartingaleSmallBall (fun t (ω : ℕ → Bool) ↦
        (if ω (2 * t) then (1 : ℝ) else c0) • EuclideanSpace.single (0 : Fin 1) 1)
      evenOddFiltration (Measure.infinitePi P) 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) p := by
  let x : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) := fun t ω ↦
    (if ω (2 * t) then (1 : ℝ) else c0) • EuclideanSpace.single (0 : Fin 1) 1
  rw [isBlockMartingaleSmallBall_iff]
  refine ⟨by decide, Matrix.PosDef.one, hp0, hp1,
    stronglyAdapted_even_map (fun b ↦ (if b then (1 : ℝ) else c0) • EuclideanSpace.single 0 1),
    fun t v hv ↦ ?_⟩
  let ind : (ℕ → Bool) → ℝ := fun ω ↦
    if Real.sqrt ⟪v, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v⟫_ℝ ≤ |⟪v, x (t + 1) ω⟫_ℝ|
    then 1 else 0
  have hind_eq : Set.indicator
      {ω' : ℕ → Bool | Real.sqrt ⟪v, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v⟫_ℝ ≤
        |⟪v, x (t + 1) ω'⟫_ℝ|} (fun _ ↦ (1 : ℝ)) = ind := by
    ext ω; dsimp only [ind]
    by_cases hmem : Real.sqrt ⟪v, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v⟫_ℝ ≤
        |⟪v, x (t + 1) ω⟫_ℝ|
    · rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    · rw [Set.indicator_of_notMem hmem, ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
  have hind_val : ∀ ω, ind ω = if ω (2 * (t + 1)) = true then 1 else
      (if c0 = 0 then 0 else 1) := fun ω ↦ by
    have hin : |⟪v, x (t + 1) ω⟫_ℝ| = if ω (2 * (t + 1)) = true then 1 else |c0| := by
      simp only [x, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
        PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
        mul_one]
      rw [abs_mul, abs_ofLp_zero_eq_one hv, mul_one]; cases ω (2 * (t + 1)) <;> simp
    dsimp only [ind]; rw [show Real.sqrt ⟪v, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v⟫_ℝ =
      1 by simp [toEuclideanLin, hv], hin]
    rcases hc0_0 with rfl | rfl <;> cases ω (2 * (t + 1)) <;> norm_num
  have hIcc : (Finset.Icc 1 1 : Finset ℕ) = {1} := rfl
  simp only [hIcc, Finset.sum_singleton, Nat.cast_one, div_one, one_mul]
  change ∀ᵐ ω ∂Measure.infinitePi P, p ≤ (Measure.infinitePi P)[Set.indicator
      {ω' : ℕ → Bool | Real.sqrt ⟪v, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v⟫_ℝ ≤
        |⟪v, x (t + 1) ω'⟫_ℝ|} (fun _ ↦ (1 : ℝ)) | evenOddFiltration t] ω
  rw [hind_eq]; rcases hc0_0 with rfl | rfl
  · have hind_ind : ind = fun ω ↦ if ω (2 * (t + 1)) = true then 1 else 0 :=
      funext fun ω ↦ by simpa using hind_val ω
    have hind_sm : StronglyMeasurable[MeasurableSpace.comap
        (fun ω : ℕ → Bool ↦ ω (2 * (t + 1))) inferInstance] ind := by
      rw [hind_ind]; exact ((Measurable.of_discrete
        (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0)).comp
        (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have _ : IsFiniteMeasure ((Measure.infinitePi P).trim (evenOddFiltration.le t)) :=
      isFiniteMeasure_trim (evenOddFiltration.le t)
    have hce := condExp_indep_eq (measurable_pi_apply (2 * (t + 1))).comap_le
      (evenOddFiltration.le t) hind_sm
      (indep_coord_evenOddFiltration P (t := t) (n := 2 * (t + 1)) (by omega))
    have hint_ind : ∫ ω, ind ω ∂(Measure.infinitePi P) = μ_prob := by
      let ev : (ℕ → Bool) → Bool := fun ω ↦ ω (2 * (t + 1))
      have hind_set : ind = Set.indicator (ev ⁻¹' {true}) (fun _ ↦ (1 : ℝ)) := by
        ext ω; rw [hind_ind]; by_cases h : ω (2 * (t + 1)) = true <;> simp [ev, h]
      rw [hind_set, integral_indicator ((measurable_pi_apply (2 * (t + 1)))
        (MeasurableSet.singleton true)), setIntegral_const, smul_eq_mul, mul_one]
      exact hprob (t + 1)
    filter_upwards [hce] with ω hω; rw [hω, hint_ind]; exact hp_le
  · have hind_one : ind = fun _ ↦ (1 : ℝ) := funext fun ω ↦ by simpa using hind_val ω
    rw [hind_one, condExp_const (evenOddFiltration.le t)]
    exact Filter.Eventually.of_forall fun _ ↦ hp1.le

private lemma isCondSubgaussianVec_rademacher_odd {dy : ℕ} [NeZero dy]
    (P : ℕ → Measure Bool) [∀ n, IsProbabilityMeasure (P n)] (hodd : ∀ t : ℕ,
      P (2 * t + 1) = bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) :
    IsCondSubgaussianVec (fun t (ω : ℕ → Bool) ↦
        (if ω (2 * t + 1) then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin dy) 1)
      evenOddFiltration (Measure.infinitePi P) 1 := by
  set w : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin dy) := fun t ω ↦
    (if ω (2 * t + 1) then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin dy) 1
  let mapBool : Bool → EuclideanSpace ℝ (Fin dy) := fun b ↦
    (if b then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin dy) 1
  have hmeas : ∀ t : ℕ, StronglyMeasurable[evenOddFiltration (t + 1)] (w t) := fun t ↦ by
    let idx : Fin (2 * (t + 1) + 1) := ⟨2 * t + 1, by omega⟩
    change StronglyMeasurable[evenOddFiltration (t + 1)]
      ((fun g : Fin (2 * (t + 1) + 1) → Bool ↦ mapBool (g idx)) ∘
        fun (ω : ℕ → Bool) (i : Fin (2 * (t + 1) + 1)) ↦ ω i)
    exact (((Measurable.of_discrete (f := mapBool)).comp (measurable_pi_apply idx)).comp
      (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hindep : ∀ t : ℕ, Indep (MeasurableSpace.comap (w t) inferInstance)
      (evenOddFiltration t) (Measure.infinitePi P) := fun t ↦ by
    have hle : MeasurableSpace.comap (w t) inferInstance ≤
        MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (2 * t + 1)) inferInstance := by
      change MeasurableSpace.comap (mapBool ∘ fun ω : ℕ → Bool ↦ ω (2 * t + 1)) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (Measurable.of_discrete (f := mapBool)).comap_le
    exact indep_of_indep_of_le_left (indep_coord_evenOddFiltration P (le_refl (2 * t + 1))) hle
  refine IsCondSubgaussianVec.of_indep_hasSubgaussianMGF (by norm_num) hmeas hindep
    fun t u hu ↦ ?_
  have hu0 : |u.ofLp 0| ≤ 1 := by
    have hle : ‖u.ofLp 0‖ ≤ ‖u‖ := PiLp.norm_apply_le u 0; rwa [hu, Real.norm_eq_abs] at hle
  have hin_eq : ∀ ω : ℕ → Bool,
      ⟪u, w t ω⟫_ℝ = (if ω (2 * t + 1) then (1 : ℝ) else -1) * u.ofLp 0 := fun ω ↦ by
    cases hb : ω (2 * t + 1) <;> simp [w, hb, PiLp.inner_apply, EuclideanSpace.single]
  have hbdd : ∀ᵐ ω ∂(Measure.infinitePi P), ⟪u, w t ω⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 :=
    Filter.Eventually.of_forall fun ω ↦ by
      rw [hin_eq ω]; cases ω (2 * t + 1) <;> simp <;> constructor <;> linarith [abs_le.mp hu0]
  have hint0 : ∫ ω, ⟪u, w t ω⟫_ℝ ∂(Measure.infinitePi P) = 0 := by
    let g : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else -1) * u.ofLp 0
    have hmap_int := integral_map (μ := Measure.infinitePi P)
      (measurable_pi_apply (2 * t + 1)).aemeasurable
      (Measurable.of_discrete (f := g)).aestronglyMeasurable
    rw [integral_congr_ae (Filter.Eventually.of_forall hin_eq), ← hmap_int,
      Measure.infinitePi_map_eval, hodd t, integral_bernoulliMeasure]
    simp [g]; ring
  have hsubg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    ((continuous_const.inner continuous_id).measurable.comp
      (((hmeas t).mono (evenOddFiltration.le (t + 1))).measurable)).aemeasurable hbdd hint0
  exact (by ext; simp [Real.nnNorm_of_nonneg]; rfl :
    ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = ⟨1 ^ 2, sq_nonneg 1⟩) ▸ hsubg

/-- **Nontrivial Rademacher realization of `IsCondSubgaussianVec` and the BMSB LSE bound**:
on $\Omega = \mathbb{N} \to \mathrm{Bool}$ with the infinite fair-coin Bernoulli product measure
and alternating coordinate filtration, both `IsCondSubgaussianVec` (with $\kappa_w = 1$ and
nonzero disturbances) and all hypotheses and conclusion of
`ProbabilityTheory.lse_spectralNorm_error_bound_of_bmsb_range` hold simultaneously. -/
theorem exists_nontrivial_isCondSubgaussianVec_and_lse_bound :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (μ : @Measure Ω m₀) (ℱ : Filtration ℕ m₀)
      (x y w : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (Θ_star : Matrix (Fin 1) (Fin 1) ℝ) (Θ_hat : Ω → Matrix (Fin 1) (Fin 1) ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω m₀ μ ∧ (∃ ω, w 0 ω ≠ 0) ∧
        IsCondSubgaussianVec w ℱ μ 1 ∧
        IsBlockMartingaleSmallBall x ℱ μ 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) ∧
        (∀ ω, ∀ t ∈ Finset.range 1000, y t ω = Θ_star.toEuclideanLin (x t ω) + w t ω) ∧
        (∀ ω, Matrix.IsMatrixLeastSquaresSol (Matrix.of fun (s : Fin 1000) j ↦ (x s ω).ofLp j)
          (Matrix.of fun (s : Fin 1000) i ↦ (y s ω).ofLp i) (Θ_hat ω)ᵀ) ∧
        (1 / 4 : ℝ) ≤ μ.real {ω | Matrix.spectralNorm (Θ_hat ω - Θ_star) ≤
          (90 * (1 : ℝ) / (1 / 2)) * Real.sqrt
            (((1 : ℝ) + Real.log (1 / (1 / 4 : ℝ)) + Real.log 20) / (1000 : ℝ))} := by
  let P : ℕ → Measure Bool := fun _ ↦
    bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure (ℕ → Bool) := Measure.infinitePi P
  let x : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) := fun t ω ↦
    (if ω (2 * t) then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 1) 1
  let w : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) := fun t ω ↦
    (if ω (2 * t + 1) then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 1) 1
  let Θ_star : Matrix (Fin 1) (Fin 1) ℝ := 1
  let y : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) := fun t ω ↦
    Θ_star.toEuclideanLin (x t ω) + w t ω
  let Θ_hat : (ℕ → Bool) → Matrix (Fin 1) (Fin 1) ℝ := fun ω ↦
    (((Matrix.of fun (s : Fin 1000) j ↦ (x s ω).ofLp j).pinv) *
      (Matrix.of fun (s : Fin 1000) i ↦ (y s ω).ofLp i))ᵀ
  have hw : IsCondSubgaussianVec w evenOddFiltration μ 1 :=
    isCondSubgaussianVec_rademacher_odd P (fun _ ↦ rfl)
  have hx : IsBlockMartingaleSmallBall x evenOddFiltration μ 1
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) :=
    bmsb_even_single_prob (μ_prob := 1 / 2) (by norm_num) (by norm_num) (le_refl _)
      (fun _ ↦ infinitePi_even_coord_prob (q := ⟨1 / 2, by norm_num, by norm_num⟩) rfl)
      (Or.inr rfl)
  have hub : μ.real {ω | ¬ (∑ t ∈ Finset.range 1000,
      Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp ≤
        ((1000 : ℕ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))} ≤ (1 / 4 : ℝ) := by
    have hempty : {ω : ℕ → Bool | ¬ (∑ t ∈ Finset.range 1000,
        Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp ≤
          ((1000 : ℕ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Classical.not_not]
      rw [show (∑ t ∈ Finset.range 1000, Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp) =
          ((1000 : ℕ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
        ext i j; fin_cases i; fin_cases j
        have hx0 : ∀ t : ℕ, (x t ω).ofLp 0 * (x t ω).ofLp 0 = 1 := fun t ↦ by
          simp only [x]; cases ω (2 * t) <;> simp [EuclideanSpace.single]
        simp [Matrix.sum_apply, Matrix.vecMulVec_apply, hx0]]
    rw [hempty, measureReal_empty]; norm_num
  have hdet1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹).det = 1 := by
    rw [Matrix.mul_nonsing_inv 1 (by simp), Matrix.det_one]
  have hT_bound : (10 * ((1 : ℕ) : ℝ) / (1 / 2 : ℝ) ^ 2) * (Real.log (1 / (1 / 4 : ℝ)) +
      Real.log ((1 : Matrix (Fin 1) (Fin 1) ℝ) * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹).det +
      2 * ((1 : ℕ) : ℝ) * Real.log (10 / (1 / 2 : ℝ))) ≤ ((1000 : ℕ) : ℝ) := by
    rw [hdet1, Real.log_one]; push_cast
    have hlog4 : Real.log (1 / (1 / 4 : ℝ)) < 2 := by
      rw [show (1 / (1 / 4 : ℝ)) = 4 by norm_num, Real.log_four_eq]; linarith [Real.log_two_lt_d9]
    have hlog20 : Real.log (10 / (1 / 2 : ℝ)) < 4 := by
      rw [show (10 / (1 / 2 : ℝ)) = 20 by norm_num]
      exact log_lt_of_exp_series (by norm_num) 4 (by norm_num) (by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    linarith
  have hlse : ∀ ω, Matrix.IsMatrixLeastSquaresSol
      (Matrix.of fun (s : Fin 1000) j ↦ (x s ω).ofLp j)
      (Matrix.of fun (s : Fin 1000) i ↦ (y s ω).ofLp i) (Θ_hat ω)ᵀ := fun ω ↦ by
    dsimp only [Θ_hat]; rw [Matrix.transpose_transpose]
    exact Matrix.isMatrixLeastSquaresSol_pinv_mul _ _
  have hmain := lse_spectralNorm_error_bound_of_bmsb_range (T := 1000) (Θ_star := Θ_star)
    (Γbar := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (δ := 1 / 4) (fun _ _ _ ↦ rfl) hw hx
    (by simp only [sub_self]; exact Matrix.PosSemidef.zero) hub
    (by norm_num) (by norm_num) hT_bound hlse
  refine ⟨ℕ → Bool, inferInstance, μ, evenOddFiltration, x, y, w, Θ_star, Θ_hat,
    inferInstance, inferInstance, ⟨fun _ ↦ true, fun h0 ↦ by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
      simp [w, EuclideanSpace.single] at h1⟩, hw, hx, fun _ _ _ ↦ rfl, hlse, ?_⟩
  have hcongr : {ω | Matrix.spectralNorm (Θ_hat ω - Θ_star) ≤ (90 * (1 : ℝ) / (1 / 2)) * Real.sqrt
        ((((1 : ℕ) : ℝ) + Real.log (1 / (1 / 4 : ℝ)) +
          Real.log ((1 : Matrix (Fin 1) (Fin 1) ℝ) * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹).det +
          ((1 : ℕ) : ℝ) * Real.log (10 / (1 / 2 : ℝ))) /
          (((1000 : ℕ) : ℝ) * hx.posDef.isHermitian.minEigenvalue))} =
      {ω | Matrix.spectralNorm (Θ_hat ω - Θ_star) ≤ (90 * (1 : ℝ) / (1 / 2)) * Real.sqrt
        (((1 : ℝ) + Real.log (1 / (1 / 4 : ℝ)) + Real.log 20) / (1000 : ℝ))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hdet1, Real.log_one, Matrix.IsHermitian.minEigenvalue_one]
    push_cast; rw [show (10 / (1 / 2 : ℝ)) = 20 by norm_num]; ring_nf
  rw [← hcongr]; linarith [hmain]

/-- **Necessity of Loewner Gram dominance $(\bar{\Gamma} - \Gamma_{\mathrm{sb}}).PosSemidef`**:
without $\Gamma_{\mathrm{sb}} \preceq \bar{\Gamma}$, the high-probability error bound of
`ProbabilityTheory.lse_spectralNorm_error_bound_of_bmsb_range` can fail even when
$\bar{\Gamma} \succ 0$, $\det(\bar{\Gamma}\Gamma_{\mathrm{sb}}^{-1}) > 0$, the radical numerator
is strictly positive, $\lfloor T / k\rfloor k \ge \frac{56}{57} T$, and all remaining hypotheses
hold simultaneously. -/
theorem exists_counterexample_lse_without_gram_dominance :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (μ : @Measure Ω m₀) (ℱ : Filtration ℕ m₀)
      (x : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (y w : ℕ → Ω → EuclideanSpace ℝ (Fin 100))
      (Θ_star : Matrix (Fin 100) (Fin 1) ℝ) (Θ_hat : Ω → Matrix (Fin 100) (Fin 1) ℝ)
      (Γsb Γbar : Matrix (Fin 1) (Fin 1) ℝ)
      (hx : IsBlockMartingaleSmallBall x ℱ μ 1 Γsb (1 / 10)),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω m₀ μ ∧ Γbar.PosDef ∧ 0 < (Γbar * Γsb⁻¹).det ∧
      0 < (100 : ℝ) + Real.log (1 / (1 / 4 : ℝ)) + Real.log (Γbar * Γsb⁻¹).det +
        (1 : ℝ) * Real.log (10 / (1 / 10 : ℝ)) ∧
      (56 / 57 : ℝ) * (1 : ℝ) ≤ (((1 / 1) * 1 : ℕ) : ℝ) ∧
      (∀ ω, ∀ t ∈ Finset.range 1, y t ω = Θ_star.toEuclideanLin (x t ω) + w t ω) ∧
      IsCondSubgaussianVec w ℱ μ 1 ∧
      μ.real {ω | ¬ (∑ t ∈ Finset.range 1, Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp ≤
          (1 : ℝ) • Γbar)} ≤ (1 / 4 : ℝ) ∧
      (10 * (1 : ℝ) / (1 / 10 : ℝ) ^ 2) * (Real.log (1 / (1 / 4 : ℝ)) +
        Real.log (Γbar * Γsb⁻¹).det + 2 * (1 : ℝ) * Real.log (10 / (1 / 10 : ℝ))) ≤ (1 : ℝ) ∧
      (∀ ω, Matrix.IsMatrixLeastSquaresSol (Matrix.of fun (s : Fin 1) j ↦ (x s ω).ofLp j)
        (Matrix.of fun (s : Fin 1) i ↦ (y s ω).ofLp i) (Θ_hat ω)ᵀ) ∧
      μ.real {ω | Matrix.spectralNorm (Θ_hat ω - Θ_star) ≤ (90 * (1 : ℝ) / (1 / 10 : ℝ)) *
        Real.sqrt (((100 : ℝ) + Real.log (1 / (1 / 4 : ℝ)) + Real.log (Γbar * Γsb⁻¹).det +
          (1 : ℝ) * Real.log (10 / (1 / 10 : ℝ))) /
            ((1 : ℝ) * hx.posDef.isHermitian.minEigenvalue))} < 1 - 3 * (1 / 4 : ℝ) := by
  classical
  let q5 : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
  let P : ℕ → Measure Bool := fun n ↦ if n % 2 = 0 then bernoulliMeasure true false q5
    else bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ by
    dsimp only [P]; split_ifs <;> infer_instance
  let μ : Measure (ℕ → Bool) := Measure.infinitePi P
  let x : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1) := fun t ω ↦
    (if ω (2 * t) then (1 : ℝ) else 0) • EuclideanSpace.single (0 : Fin 1) 1
  let w : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 100) := fun t ω ↦
    (if ω (2 * t + 1) then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 100) 1
  let Θ_star : Matrix (Fin 100) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (10000 : ℝ) else 0
  let y : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 100) := fun t ω ↦
    Θ_star.toEuclideanLin (x t ω) + w t ω
  let Θ_hat : (ℕ → Bool) → Matrix (Fin 100) (Fin 1) ℝ := fun ω ↦
    if ω 0 = true then (((Matrix.of fun (s : Fin 1) j ↦ (x s ω).ofLp j).pinv) *
      (Matrix.of fun (s : Fin 1) i ↦ (y s ω).ofLp i))ᵀ else 0
  let Γsb : Matrix (Fin 1) (Fin 1) ℝ := 1
  set ε : ℝ := Real.exp (-Real.log 4 - 2 * Real.log 100); have hε_pos : 0 < ε := Real.exp_pos _
  let Γbar : Matrix (Fin 1) (Fin 1) ℝ := ε • 1
  have hΓbar_pd : Γbar.PosDef := Matrix.PosDef.one.smul hε_pos
  have hdet_eq : (Γbar * Γsb⁻¹).det = ε := by simp [Γbar, Γsb]
  have hhw : IsCondSubgaussianVec w evenOddFiltration μ 1 :=
    isCondSubgaussianVec_rademacher_odd P fun t ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have heven_prob : ∀ t : ℕ, μ.real {ω : ℕ → Bool | ω (2 * t) = true} = 1 / 5 := fun t ↦
    infinitePi_even_coord_prob (q := q5) (ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h)
  have hhx : IsBlockMartingaleSmallBall x evenOddFiltration μ 1 Γsb (1 / 10) :=
    bmsb_even_single_prob (by norm_num) (by norm_num) (by norm_num) heven_prob (Or.inl rfl)
  have hlog_cancel : Real.log (1 / (1 / 4 : ℝ)) + Real.log (Γbar * Γsb⁻¹).det +
      2 * (1 : ℝ) * Real.log (10 / (1 / 10 : ℝ)) = 0 := by
    rw [hdet_eq, show (1 / (1 / 4 : ℝ)) = 4 by norm_num,
      show (10 / (1 / 10 : ℝ)) = 100 by norm_num]; dsimp only [ε]; rw [Real.log_exp]; ring
  have hlog100_lt : Real.log 100 < 6 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow]; push_cast
    have h10 : Real.log 10 < 3 := log_lt_of_exp_series (by norm_num) 4 (by norm_num) (by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    linarith
  have hnum_eq : (100 : ℝ) + Real.log (1 / (1 / 4 : ℝ)) + Real.log (Γbar * Γsb⁻¹).det +
      (1 : ℝ) * Real.log (10 / (1 / 10 : ℝ)) = 100 - Real.log 100 := by
    have h100 : Real.log (10 / (1 / 10 : ℝ)) = Real.log 100 := by norm_num
    linarith [hlog_cancel, h100]
  have hub : μ.real {ω | ¬ (∑ t ∈ Finset.range 1, Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp ≤
      (1 : ℝ) • Γbar)} ≤ (1 / 4 : ℝ) := by
    have hsub : {ω : ℕ → Bool | ¬ (∑ t ∈ Finset.range 1,
        Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp ≤ (1 : ℝ) • Γbar)} ⊆
        {ω : ℕ → Bool | ω 0 = true} := fun ω hnot ↦ by
      by_contra hf; apply hnot
      rw [show (∑ t ∈ Finset.range 1, Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp) = 0 by
        ext i j; fin_cases i; fin_cases j
        simp [x, Bool.eq_false_iff.mpr hf, Matrix.vecMulVec_apply], one_smul, Matrix.le_iff,
        sub_zero]
      exact hΓbar_pd.posSemidef
    exact ((measureReal_mono hsub (measure_ne_top μ _)).trans_eq
      (by simpa using heven_prob 0)).trans (by norm_num)
  have hlse : ∀ ω, Matrix.IsMatrixLeastSquaresSol (Matrix.of fun (s : Fin 1) j ↦ (x s ω).ofLp j)
      (Matrix.of fun (s : Fin 1) i ↦ (y s ω).ofLp i) (Θ_hat ω)ᵀ := fun ω ↦ by
    dsimp only [Θ_hat]; split_ifs with h0
    · rw [Matrix.transpose_transpose]; exact Matrix.isMatrixLeastSquaresSol_pinv_mul _ _
    · rw [show (Matrix.of fun (s : Fin 1) j ↦ (x s ω).ofLp j) = 0 by
        ext s j; fin_cases s; fin_cases j; simp [x, Bool.eq_false_iff.mpr h0]]
      exact Matrix.isMatrixLeastSquaresSol_zero_left _ _
  refine ⟨ℕ → Bool, inferInstance, μ, evenOddFiltration, x, y, w, Θ_star, Θ_hat, Γsb, Γbar, hhx,
    inferInstance, inferInstance, hΓbar_pd, by linarith [hdet_eq, hε_pos],
    by linarith [hnum_eq, hlog100_lt], by norm_num, fun _ _ _ ↦ rfl, hhw, hub,
    by rw [hlog_cancel, mul_zero]; norm_num, hlse, ?_⟩
  set rhs : ℝ := (90 * (1 : ℝ) / (1 / 10 : ℝ)) * Real.sqrt
    (((100 : ℝ) + Real.log (1 / (1 / 4 : ℝ)) + Real.log (Γbar * Γsb⁻¹).det +
      (1 : ℝ) * Real.log (10 / (1 / 10 : ℝ))) / ((1 : ℝ) * hhx.posDef.isHermitian.minEigenvalue))
  have hrhs_lt : rhs < 10000 := by
    have hle10 : Real.sqrt (100 - Real.log 100) ≤ 10 := by
      rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 100)])
    have hrhs_eq : rhs = 900 * Real.sqrt (100 - Real.log 100) := by
      dsimp only [rhs]; rw [hnum_eq, Matrix.IsHermitian.minEigenvalue_one]; norm_num
    linarith
  have hΘ_norm : (10000 : ℝ) ≤ Matrix.spectralNorm Θ_star := by
    set e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm Θ_star e0
    rw [show Θ_star.toEuclideanLin e0 = (10000 : ℝ) • EuclideanSpace.single (0 : Fin 100) 1 by
        ext i; simp [Θ_star, e0, toEuclideanLin, toLpLin_apply, EuclideanSpace.single],
      norm_smul, Real.norm_of_nonneg (by norm_num), show ‖e0‖ = 1 by simp [e0]] at hle
    simpa using hle
  have hgood_sub : {ω : ℕ → Bool | Matrix.spectralNorm (Θ_hat ω - Θ_star) ≤ rhs} ⊆
      {ω : ℕ → Bool | ω 0 = true} := fun ω hle ↦ by
    by_contra hf; have h0 : Θ_hat ω = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hf
    have hnorm : Matrix.spectralNorm (Θ_hat ω - Θ_star) = Matrix.spectralNorm Θ_star := by
      rw [h0, zero_sub, Matrix.spectralNorm_neg]
    linarith [Set.mem_ofPred.mp hle]
  calc μ.real {ω : ℕ → Bool | Matrix.spectralNorm (Θ_hat ω - Θ_star) ≤ rhs}
      ≤ μ.real {ω : ℕ → Bool | ω 0 = true} := measureReal_mono hgood_sub (measure_ne_top μ _)
    _ = 1 / 5 := by simpa using heven_prob 0
    _ < 1 - 3 * (1 / 4 : ℝ) := by norm_num

end WitnessesAndSharpness
end ProbabilityTheory
