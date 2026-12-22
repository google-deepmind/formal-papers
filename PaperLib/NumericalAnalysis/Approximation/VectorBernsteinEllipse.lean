module

public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.Complex.Laurent.Basic

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Topology.MetricSpace.EBall

/-!
# Vector-Valued Chebyshev Approximation on Bernstein Ellipses and Vandermonde Conditioning
Banach-space Chebyshev series on open Bernstein ellipses `Complex.bernsteinEllipse ρ` ($\rho > 1$),
exterior real-axis growth and exponential decay, low-rank truncation and singular-value decay for
snapshot matrices, Chebyshev-Lobatto nodal aliasing and exact interpolation error bounds, and the
Guido-Kressner-Ricci lower bound on the smallest singular value of equispaced Chebyshev Vandermonde
matrices via Legendre $L^\infty$ and $L^2$ Markov inequalities.

## Main declarations
* **Bernstein ellipse closure and frontier**: `Complex.mem_closure_bernsteinEllipse_iff`,
  `Complex.mem_frontier_bernsteinEllipse_iff`,
  `Complex.image_joukowsky_sphere_eq_frontier_bernsteinEllipse`.
* **Vector-valued Chebyshev series**: `Polynomial.Chebyshev.vectorChebyshevCoeff`,
  `norm_vectorChebyshevCoeff_zero_le`, `norm_vectorChebyshevCoeff_le`,
  `norm_vectorChebyshevCoeff_zero_le_sSup`, `norm_vectorChebyshevCoeff_le_sSup`,
  `hasSum_vectorChebyshevCoeff`, `summable_norm_vectorChebyshevCoeff`.
* **Exterior growth and snapshot SVD decay**: `Polynomial.Chebyshev.exteriorRate`,
  `eval_T_real_le_mul_exteriorRate_pow`, `snapshotMatrix`, `truncatedChebyshevSnapshot`,
  `frobenius_norm_snapshotMatrix_sub_truncatedChebyshevSnapshot_le`,
  `singularValues_snapshotMatrix_le`, `singularValues_snapshotMatrix_pred_le`.
* **Chebyshev-Lobatto aliasing and interpolation**: `chebLobattoNode`, `chebLobattoAlias`,
  `eval_T_chebLobattoNode_eq_alias`, `eval_T_chebLobattoAlias_le_of_one_lt`, `chebLobattoInterp`,
  `chebLobattoInterp_apply_node`, `chebLobattoInterp_mem_span`,
  `norm_sub_chebLobattoInterp_le_Icc`, `norm_sub_chebLobattoInterp_le_Ioo`.
* **Legendre Markov and equispaced Vandermonde conditioning**:
  `Polynomial.eval_sq_le_integral_sq_of_degree_le`,
  `Polynomial.integral_derivative_sq_le_of_degree_le`, `equispacedNode`,
  `equispacedChebyshevMatrix`, `equispacedChebyshevMatrixComplex`,
  `singularValues_equispacedChebyshevMatrix_ge`,
  `singularValues_equispacedChebyshevMatrixComplex_ge`.
* **Witnesses**: `exists_vectorChebyshev_decay_witness`, `exists_equispaced_conditioning_witness`,
  `exists_chebLobattoAlias_disagreement`, `exists_exteriorRate_gt_one`.

## References

* Francesco Hrobat, Yuji Nakatsukasa, *Solving a sequence of eigenvalue problems using snapshot
  and row subsampling*, arXiv:2610.19326 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial ENNReal Topology

/-! ### Closure and frontier of open Bernstein ellipses -/

namespace Complex
private lemma ellipFunc_joukowsky_sphere {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) ρ) : ((joukowsky z).re / bernsteinSemiMajor ρ) ^ 2 +
      ((joukowsky z).im / bernsteinSemiMinor ρ) ^ 2 = 1 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hnsq : normSq z = ρ ^ 2 := by rw [normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp hz]
  have hre : (joukowsky z).re = bernsteinSemiMajor ρ * (z.re / ρ) := by
    rw [joukowsky_def, bernsteinSemiMajor_def]; simp only [div_ofNat_re, add_re, inv_re, hnsq]
    field_simp [hρ0.ne']
  have him : (joukowsky z).im = bernsteinSemiMinor ρ * (z.im / ρ) := by
    rw [joukowsky_def, bernsteinSemiMinor_def]; simp only [div_ofNat_im, add_im, inv_im, hnsq]
    field_simp [hρ0.ne']; ring
  rw [hre, him, mul_div_cancel_left₀ _ (bernsteinSemiMajor_pos hρ0).ne',
    mul_div_cancel_left₀ _ (bernsteinSemiMinor_pos hρ).ne', div_pow, div_pow, ← add_div,
    show z.re ^ 2 + z.im ^ 2 = ρ ^ 2 by rw [← hnsq, normSq_apply]; ring,
    div_self (pow_ne_zero 2 hρ0.ne')]
/-- Closed Cartesian ellipse characterization of `closure (Complex.bernsteinEllipse ρ)`. -/
theorem mem_closure_bernsteinEllipse_iff {ρ : ℝ} (hρ : 1 < ρ) {w : ℂ} :
    w ∈ closure (bernsteinEllipse ρ) ↔
      (w.re / bernsteinSemiMajor ρ) ^ 2 + (w.im / bernsteinSemiMinor ρ) ^ 2 ≤ 1 := by
  let F : ℂ → ℝ := fun z ↦ (z.re / bernsteinSemiMajor ρ) ^ 2 + (z.im / bernsteinSemiMinor ρ) ^ 2
  refine ⟨fun hw ↦ closure_minimal (fun z hz ↦ ((mem_bernsteinEllipse_iff hρ).mp hz).le)
      (isClosed_le (by fun_prop : Continuous F) continuous_const) hw, fun hw ↦ ?_⟩
  rw [Metric.mem_closure_iff]; intro ε hε; by_cases hw0 : w = 0
  · exact ⟨0, zero_mem_bernsteinEllipse hρ, by simpa [hw0] using hε⟩
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let t : ℝ := max 0 (1 - ε / (2 * ‖w‖)); have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : t < 1 := max_lt zero_lt_one (by linarith [div_pos hε (mul_pos two_pos hw_pos)])
    refine ⟨(t : ℂ) * w, (mem_bernsteinEllipse_iff hρ).mpr ?_, ?_⟩
    · have hFmul : F ((t : ℂ) * w) = t ^ 2 * F w := by
        simp only [F, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_im]; ring
      change F ((t : ℂ) * w) < 1; rw [hFmul]
      have hFw0 : 0 ≤ F w := add_nonneg (sq_nonneg _) (sq_nonneg _)
      nlinarith [show t ^ 2 < 1 by nlinarith]
    · rw [dist_eq_norm, show w - (t : ℂ) * w = ((1 - t : ℝ) : ℂ) * w by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht1)]
      exact ((mul_le_mul_of_nonneg_right
        (show 1 - t ≤ ε / (2 * ‖w‖) by linarith [le_max_right (0 : ℝ) (1 - ε / (2 * ‖w‖))])
        hw_pos.le).trans_eq (by field_simp [hw_pos.ne'])).trans_lt (half_lt_self hε)
/-- Boundary Cartesian ellipse characterization of `frontier (Complex.bernsteinEllipse ρ)`. -/
theorem mem_frontier_bernsteinEllipse_iff {ρ : ℝ} (hρ : 1 < ρ) {w : ℂ} :
    w ∈ frontier (bernsteinEllipse ρ) ↔
      (w.re / bernsteinSemiMajor ρ) ^ 2 + (w.im / bernsteinSemiMinor ρ) ^ 2 = 1 := by
  rw [frontier, Set.mem_sdiff, (isOpen_bernsteinEllipse hρ).interior_eq,
    mem_closure_bernsteinEllipse_iff hρ, mem_bernsteinEllipse_iff hρ, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
/-- `Complex.joukowsky` maps `Metric.sphere 0 ρ` onto `frontier (Complex.bernsteinEllipse ρ)`. -/
theorem image_joukowsky_sphere_eq_frontier_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) :
    joukowsky '' Metric.sphere (0 : ℂ) ρ = frontier (bernsteinEllipse ρ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ; ext w; rw [mem_frontier_bernsteinEllipse_iff hρ]
  refine ⟨fun ⟨_, hz, h⟩ ↦ h ▸ ellipFunc_joukowsky_sphere hρ hz, fun hw ↦ ?_⟩
  let z : ℂ := ⟨ρ * (w.re / bernsteinSemiMajor ρ), ρ * (w.im / bernsteinSemiMinor ρ)⟩
  have hnsq : normSq z = ρ ^ 2 := by rw [normSq_apply]; linear_combination ρ ^ 2 * hw
  refine ⟨z, by rw [mem_sphere_zero_iff_norm, norm_def, hnsq, Real.sqrt_sq hρ0.le], ?_⟩
  apply Complex.ext <;> rw [joukowsky_def]
  · simp only [div_ofNat_re, add_re, inv_re, hnsq]
    have ha' : (ρ + ρ⁻¹) / 2 ≠ 0 := bernsteinSemiMajor_def ρ ▸ (bernsteinSemiMajor_pos hρ0).ne'
    change (ρ * (w.re / bernsteinSemiMajor ρ) +
      ρ * (w.re / bernsteinSemiMajor ρ) / ρ ^ 2) / 2 = w.re
    rw [bernsteinSemiMajor_def]; field_simp [hρ0.ne', ha']
  · simp only [div_ofNat_im, add_im, inv_im, hnsq]
    have hb' : (ρ - ρ⁻¹) / 2 ≠ 0 := bernsteinSemiMinor_def ρ ▸ (bernsteinSemiMinor_pos hρ).ne'
    change (ρ * (w.im / bernsteinSemiMinor ρ) +
      -(ρ * (w.im / bernsteinSemiMinor ρ)) / ρ ^ 2) / 2 = w.im
    rw [bernsteinSemiMinor_def]; field_simp [hρ0.ne', hb', show ρ ^ 2 - 1 ≠ 0 by nlinarith]; ring
/-- For $\rho > 1$, `frontier (Complex.bernsteinEllipse ρ)` is compact. -/
theorem isCompact_frontier_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) :
    IsCompact (frontier (bernsteinEllipse ρ)) := by
  rw [← image_joukowsky_sphere_eq_frontier_bernsteinEllipse hρ]
  exact (isCompact_sphere (0 : ℂ) ρ).image_of_continuousOn
    (differentiableOn_joukowsky (by simp [(zero_lt_one.trans hρ).ne])).continuousOn
/-- For $\rho > 1$, `frontier (Complex.bernsteinEllipse ρ)` is nonempty. -/
theorem nonempty_frontier_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) :
    (frontier (bernsteinEllipse ρ)).Nonempty :=
  ⟨(bernsteinSemiMajor ρ : ℂ), (mem_frontier_bernsteinEllipse_iff hρ).mpr <| by
    simp [div_self (bernsteinSemiMajor_pos (zero_lt_one.trans hρ)).ne']⟩

end Complex

/-! ### Vector-valued Chebyshev series on Bernstein ellipses -/

namespace Polynomial.Chebyshev
section VectorChebyshevSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The $k$-th Banach-space Chebyshev coefficient of $f : \mathbb{C} \to E$. -/
noncomputable def vectorChebyshevCoeff (f : ℂ → E) (k : ℕ) : E :=
  if k = 0 then TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 0
  else (2 : ℂ) • TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 (k : ℤ)
/-- Explicit formula for `Polynomial.Chebyshev.vectorChebyshevCoeff`. -/
theorem vectorChebyshevCoeff_def (f : ℂ → E) (k : ℕ) : vectorChebyshevCoeff f k =
    if k = 0 then TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 0
    else (2 : ℂ) • TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 (k : ℤ) := rfl
@[simp, grind =] theorem vectorChebyshevCoeff_zero (f : ℂ → E) :
    vectorChebyshevCoeff f 0 = TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 0 := rfl
@[simp, grind =] theorem vectorChebyshevCoeff_succ (f : ℂ → E) (k : ℕ) :
    vectorChebyshevCoeff f (k + 1) =
      (2 : ℂ) • TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 ((k + 1 : ℕ) : ℤ) := by
  simp [vectorChebyshevCoeff]
private lemma norm_vectorChebyshevCoeff_le_of_laurent {f : ℂ → E} {ρ M : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (h : ‖TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 (k : ℤ)‖ ≤ M * ρ ^ (-(k : ℤ))) :
    ‖vectorChebyshevCoeff f k‖ ≤ 2 * M * ρ ^ (-(k : ℤ)) := by
  rw [vectorChebyshevCoeff_def, ite_eq_right (Nat.pos_iff_ne_zero.mp hk), norm_smul,
    Complex.norm_ofNat]; linarith
private lemma norm_circleLaurentCoeff_comp_joukowsky_le_of_frontier {ρ M : ℝ} (hρ : 1 < ρ)
    {f : ℂ → E} (hf_cont : ContinuousOn f (closure (Complex.bernsteinEllipse ρ)))
    (hf_diff : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ frontier (Complex.bernsteinEllipse ρ), ‖f z‖ ≤ M) (k : ℕ) :
    ‖TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 (k : ℤ)‖ ≤ M * ρ ^ (-(k : ℤ)) := by
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have h0_cl : (0 : ℂ) ∉ Metric.closedBall (0 : ℂ) ρ \ Metric.ball (0 : ℂ) 1 := fun h0 ↦
    (by simpa [Metric.mem_ball] using h0.2 : ¬ (0 : ℝ) < 1) zero_lt_one
  have hmaps_cl : Set.MapsTo Complex.joukowsky (Metric.closedBall (0 : ℂ) ρ \ Metric.ball 0 1)
      (closure (Complex.bernsteinEllipse ρ)) := fun z hz ↦ by
    have hz1 : 1 ≤ ‖z‖ := le_of_not_gt (by simpa [Metric.mem_ball] using hz.2)
    rcases eq_or_lt_of_le (show ‖z‖ ≤ ρ by simpa [Metric.mem_closedBall] using hz.1) with heq | hlt
    · exact frontier_subset_closure <| (Complex.image_joukowsky_sphere_eq_frontier_bernsteinEllipse
        hρ).symm ▸ ⟨z, mem_sphere_zero_iff_norm.mpr heq, rfl⟩
    · exact subset_closure (Complex.joukowsky_mem_bernsteinEllipse (hinv_lt.trans_le hz1) hlt)
  have hdiff_ann : ∀ z ∈ (Metric.ball (0 : ℂ) ρ \ Metric.closedBall (0 : ℂ) 1) \ (∅ : Set ℂ),
      DifferentiableAt ℂ (f ∘ Complex.joukowsky) z := fun z hz ↦ by
    have hz1 : 1 < ‖z‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall] using hz.1.2)
    have hmem := Complex.joukowsky_mem_bernsteinEllipse (hinv_lt.trans hz1)
      (by simpa [Metric.mem_ball] using hz.1.1)
    exact ((hf_diff _ hmem).differentiableAt ((Complex.isOpen_bernsteinEllipse hρ).mem_nhds
      hmem)).comp z (Complex.differentiableAt_joukowsky (norm_ne_zero_iff.mp
        (zero_lt_one.trans hz1).ne'))
  rw [← TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable zero_lt_one hρ.le
    Set.countable_empty
    (hf_cont.comp (Complex.differentiableOn_joukowsky h0_cl).continuousOn hmaps_cl) hdiff_ann k]
  exact TauCeti.norm_circleLaurentCoeff_le (zero_lt_one.trans hρ).le (fun z hz ↦ hbound _ <|
    (Complex.image_joukowsky_sphere_eq_frontier_bernsteinEllipse hρ).symm ▸ ⟨z, hz, rfl⟩) k
/-- Boundary-bound form of $\|c_0\| \le M$ on `frontier (Complex.bernsteinEllipse ρ)`. -/
theorem norm_vectorChebyshevCoeff_zero_le_of_frontier {ρ M : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf_cont : ContinuousOn f (closure (Complex.bernsteinEllipse ρ)))
    (hf_diff : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ frontier (Complex.bernsteinEllipse ρ), ‖f z‖ ≤ M) :
    ‖vectorChebyshevCoeff f 0‖ ≤ M := by
  simpa [vectorChebyshevCoeff_zero] using
    norm_circleLaurentCoeff_comp_joukowsky_le_of_frontier hρ hf_cont hf_diff hbound 0
/-- Boundary-bound form of $\|c_k\| \le 2M\rho^{-k}$ ($k \ge 1$) on
`frontier (Complex.bernsteinEllipse ρ)`. -/
theorem norm_vectorChebyshevCoeff_le_of_frontier {ρ M : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf_cont : ContinuousOn f (closure (Complex.bernsteinEllipse ρ)))
    (hf_diff : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ frontier (Complex.bernsteinEllipse ρ), ‖f z‖ ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    ‖vectorChebyshevCoeff f k‖ ≤ 2 * M * ρ ^ (-(k : ℤ)) :=
  norm_vectorChebyshevCoeff_le_of_laurent hk
    (norm_circleLaurentCoeff_comp_joukowsky_le_of_frontier hρ hf_cont hf_diff hbound k)
omit [NormedSpace ℂ E] in
private lemma norm_le_sSup_frontier {ρ : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf_cont : ContinuousOn f (closure (Complex.bernsteinEllipse ρ)))
    {z : ℂ} (hz : z ∈ frontier (Complex.bernsteinEllipse ρ)) :
    ‖f z‖ ≤ sSup ((fun w ↦ ‖f w‖) '' frontier (Complex.bernsteinEllipse ρ)) :=
  le_csSup (((Complex.isCompact_frontier_bernsteinEllipse hρ).image_of_continuousOn
    ((hf_cont.mono frontier_subset_closure).norm)).bddAbove) ⟨z, hz, rfl⟩
/-- Supremum-norm boundary form of $\|c_0\| \le \kappa_\rho$. -/
theorem norm_vectorChebyshevCoeff_zero_le_sSup {ρ : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf_cont : ContinuousOn f (closure (Complex.bernsteinEllipse ρ)))
    (hf_diff : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ)) :
    ‖vectorChebyshevCoeff f 0‖ ≤ sSup ((fun w ↦ ‖f w‖) '' frontier (Complex.bernsteinEllipse ρ)) :=
  norm_vectorChebyshevCoeff_zero_le_of_frontier hρ hf_cont hf_diff
    (fun _ hz ↦ norm_le_sSup_frontier hρ hf_cont hz)
/-- Supremum-norm boundary form of $\|c_k\| \le 2\kappa_\rho \rho^{-k}$ ($k \ge 1$). -/
theorem norm_vectorChebyshevCoeff_le_sSup {ρ : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf_cont : ContinuousOn f (closure (Complex.bernsteinEllipse ρ)))
    (hf_diff : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ)) {k : ℕ} (hk : 1 ≤ k) :
    ‖vectorChebyshevCoeff f k‖ ≤
      2 * sSup ((fun w ↦ ‖f w‖) '' frontier (Complex.bernsteinEllipse ρ)) * ρ ^ (-(k : ℤ)) :=
  norm_vectorChebyshevCoeff_le_of_frontier hρ hf_cont hf_diff
    (fun _ hz ↦ norm_le_sSup_frontier hρ hf_cont hz) hk

variable [CompleteSpace E]

private lemma hasLaurentSeriesOnAnnulus_comp_joukowsky_vec {ρ : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ)) : Set.MapsTo Complex.joukowsky
        (Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) \ Metric.closedBall (0 : ℂ) ρ⁻¹)
        (Complex.bernsteinEllipse ρ) ∧ TauCeti.HasLaurentSeriesOnAnnulus (f ∘ Complex.joukowsky)
        (TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1) 0 ρ⁻¹ (ENNReal.ofReal ρ) ∧
      ∀ n : ℤ, TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 (-n) =
        TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 n := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  let A : Set ℂ := Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) \ Metric.closedBall (0 : ℂ) ρ⁻¹
  have hA_sub : ∀ z ∈ A, ρ⁻¹ < ‖z‖ ∧ ‖z‖ < ρ := fun z hz ↦ by
    refine ⟨lt_of_not_ge (by simpa [Metric.mem_closedBall] using hz.2), ?_⟩
    have hed : edist z 0 < ENNReal.ofReal ρ := hz.1
    rw [edist_zero_right, eNorm_eq_nnNorm] at hed; exact ENNReal.coe_lt_ofReal.mp hed
  have h0_notMem : (0 : ℂ) ∉ A := fun h0 ↦ by
    have := (hA_sub 0 h0).1; simp only [norm_zero] at this; linarith [inv_pos.mpr hρ0]
  have hmaps : Set.MapsTo Complex.joukowsky A (Complex.bernsteinEllipse ρ) :=
    fun z hz ↦ Complex.joukowsky_mem_bernsteinEllipse (hA_sub z hz).1 (hA_sub z hz).2
  have hser := (hf.comp (Complex.differentiableOn_joukowsky h0_notMem)
    hmaps).hasLaurentSeriesOnAnnulus (inv_nonneg.mpr hρ0.le) (inv_lt_one_of_one_lt₀ hρ)
    ((ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hρ)
  set c := TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1
  have hser_neg : TauCeti.HasLaurentSeriesOnAnnulus (f ∘ Complex.joukowsky) (fun n ↦ c (-n)) 0 ρ⁻¹
      (ENNReal.ofReal ρ) := by
    rw [TauCeti.hasLaurentSeriesOnAnnulus_iff]
    refine ⟨inv_nonneg.mpr hρ0.le, hser.r_lt, fun w hw ↦ ?_⟩
    have hw_b := hA_sub w hw; have hw_pos : 0 < ‖w‖ := (inv_pos.mpr hρ0).trans hw_b.1
    have hwinv : w⁻¹ ∈ A := ⟨by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
        exact ENNReal.coe_lt_ofReal.mpr
          (show ‖w⁻¹‖ < ρ by rw [norm_inv]; exact (inv_lt_comm₀ hρ0 hw_pos).mp hw_b.1),
      by rw [Metric.mem_closedBall, dist_zero_right, norm_inv, not_le]
         exact inv_strictAnti₀ hw_pos hw_b.2⟩
    rw [← show (f ∘ Complex.joukowsky) w⁻¹ = (f ∘ Complex.joukowsky) w by simp,
      ← (Equiv.neg ℤ).hasSum_iff]
    exact (hser.hasSum hwinv).congr_fun fun n ↦ by
      simp only [Function.comp_def, Equiv.neg_apply, neg_neg, sub_zero, inv_zpow, ← zpow_neg]
  exact ⟨hmaps, hser, fun n ↦ congr_fun (hser_neg.coeff_unique hser) n⟩
private lemma norm_circleLaurentCoeff_comp_joukowsky_le {ρ M : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖f z‖ ≤ M) (k : ℕ) :
    ‖TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1 (k : ℤ)‖ ≤ M * ρ ^ (-(k : ℤ)) := by
  obtain ⟨hmaps, hser, -⟩ := hasLaurentSeriesOnAnnulus_comp_joukowsky_vec hρ hf
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hlim : Filter.Tendsto (fun r : ℝ ↦ M * r ^ (-(k : ℤ))) (𝓝[<] ρ) (𝓝 (M * ρ ^ (-(k : ℤ)))) :=
    Filter.Tendsto.const_mul M (((continuousAt_zpow₀ ρ (-(k : ℤ))
      (Or.inl hρ0.ne')).tendsto).mono_left nhdsWithin_le_nhds)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hρ] with r ⟨hr1, hrρ⟩
  have hinv_r : ρ⁻¹ < r := (inv_lt_one_of_one_lt₀ hρ).trans hr1
  have hr_lt : ENNReal.ofReal r < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hrρ
  rw [← hser.circleLaurentCoeff_eq hinv_r hr_lt (k : ℤ)]
  exact TauCeti.norm_circleLaurentCoeff_le (zero_lt_one.trans hr1).le
    (fun z hz ↦ hbound _ (hmaps (TauCeti.sphere_subset_eball_sdiff_closedBall hinv_r hr_lt hz))) k
/-- Interior Cauchy bound $\|c_0\| \le M$ on `Complex.bernsteinEllipse ρ`. -/
theorem norm_vectorChebyshevCoeff_zero_le {ρ M : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖f z‖ ≤ M) : ‖vectorChebyshevCoeff f 0‖ ≤ M := by
  simpa [vectorChebyshevCoeff_zero] using norm_circleLaurentCoeff_comp_joukowsky_le hρ hf hbound 0
/-- Interior Cauchy decay $\|c_k\| \le 2M\rho^{-k}$ ($k \ge 1$) on `Complex.bernsteinEllipse ρ`. -/
theorem norm_vectorChebyshevCoeff_le {ρ M : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖f z‖ ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    ‖vectorChebyshevCoeff f k‖ ≤ 2 * M * ρ ^ (-(k : ℤ)) :=
  norm_vectorChebyshevCoeff_le_of_laurent hk
    (norm_circleLaurentCoeff_comp_joukowsky_le hρ hf hbound k)
/-- **Pointwise convergence of the Banach-space Chebyshev series on `bernsteinEllipse ρ`**. -/
theorem hasSum_vectorChebyshevCoeff {ρ : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    {z : ℂ} (hz : z ∈ Complex.bernsteinEllipse ρ) :
    HasSum (fun k : ℕ ↦ (T ℂ k).eval z • vectorChebyshevCoeff f k) (f z) := by
  obtain ⟨-, hser, hc_even⟩ := hasLaurentSeriesOnAnnulus_comp_joukowsky_vec hρ hf
  rw [Complex.bernsteinEllipse_def] at hz; obtain ⟨w, ⟨hw1, hw2⟩, rfl⟩ := hz
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp ((inv_pos.mpr (zero_lt_one.trans hρ)).trans hw1).ne'
  have hw_ann : w ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) \ Metric.closedBall (0 : ℂ) ρ⁻¹ :=
    ⟨by rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
        exact ENNReal.coe_lt_ofReal.mpr hw2,
      by rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact hw1⟩
  set c := TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1
  have hneg' : HasSum (fun k : ℕ ↦ if k = 0 then (0 : E) else w ^ (-(k : ℤ)) • c k)
      (TauCeti.laurentNegPart c 0 w) := by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, ↓reduceIte, sub_zero,
      Nat.add_eq_zero_iff, one_ne_zero, and_false]
    exact (hser.hasSum_laurentNegPart hw_ann.2).congr_fun fun n ↦ by
      rw [sub_zero, Nat.cast_succ, hc_even ((n : ℤ) + 1)]
  have hcomb := (hser.hasSum_laurentPosPart hw_ann.1).add hneg'
  rw [← hser.eq_laurentPosPart_add_laurentNegPart hw_ann] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [vectorChebyshevCoeff_zero, c]
  · simp only [hk0, ↓reduceIte, sub_zero, vectorChebyshevCoeff_def, c]
    rw [Complex.eval_chebyshevT_joukowsky hw0 (k : ℤ), smul_smul, div_mul_cancel₀ _ two_ne_zero,
      add_smul, zpow_natCast]
/-- **Absolute summability of the Banach-space Chebyshev series on `bernsteinEllipse ρ`**. -/
theorem summable_norm_vectorChebyshevCoeff {ρ : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    {z : ℂ} (hz : z ∈ Complex.bernsteinEllipse ρ) :
    Summable (fun k : ℕ ↦ ‖(T ℂ k).eval z • vectorChebyshevCoeff f k‖) := by
  obtain ⟨-, hser, hc_even⟩ := hasLaurentSeriesOnAnnulus_comp_joukowsky_vec hρ hf
  rw [Complex.bernsteinEllipse_def] at hz; obtain ⟨w, ⟨hw1, hw2⟩, rfl⟩ := hz
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp ((inv_pos.mpr hρ0).trans hw1).ne'
  have hnorm_int := hser.summable_norm_mul_zpow hw1 ((ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hw2)
  set c := TauCeti.circleLaurentCoeff (f ∘ Complex.joukowsky) 0 1
  have hpos_sum : Summable (fun k : ℕ ↦ ‖c k‖ * ‖w‖ ^ (k : ℤ)) :=
    hnorm_int.comp_injective Int.ofNat_injective
  have hneg_sum : Summable (fun k : ℕ ↦ ‖c k‖ * ‖w‖ ^ (-(k : ℤ))) :=
    (hnorm_int.comp_injective (neg_injective.comp Int.ofNat_injective)).congr fun k ↦ by
      change ‖c (-(k : ℤ))‖ * ‖w‖ ^ (-(k : ℤ)) = ‖c k‖ * ‖w‖ ^ (-(k : ℤ)); rw [hc_even]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hpos_sum.add hneg_sum)
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.cast_zero, T_zero, Polynomial.eval_one, one_smul, vectorChebyshevCoeff_zero,
      zpow_zero, mul_one, neg_zero, c]; linarith [norm_nonneg (c 0)]
  · rw [vectorChebyshevCoeff_def, ite_eq_right hk0, Complex.eval_chebyshevT_joukowsky hw0 (k : ℤ),
      smul_smul, div_mul_cancel₀ _ two_ne_zero, norm_smul]
    exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans_eq
      (by rw [norm_zpow, norm_zpow]; ring)

end VectorChebyshevSeries

/-! ### Exterior real-axis Chebyshev growth and snapshot singular-value decay -/

section ExteriorAndSingularValues
/-- The exterior Bernstein decay rate $\delta(\rho, p_*) = (p_* + \sqrt{p_*^2 - 1}) / \rho$. -/
noncomputable def exteriorRate (ρ p : ℝ) : ℝ := (p + Real.sqrt (p ^ 2 - 1)) / ρ
/-- Explicit formula for `Polynomial.Chebyshev.exteriorRate`. -/
theorem exteriorRate_def (ρ p : ℝ) : exteriorRate ρ p = (p + Real.sqrt (p ^ 2 - 1)) / ρ := rfl
/-- For $\rho > 1$ and $p_* > 1$, $\rho \cdot \delta(\rho, p_*) > 1$. -/
theorem one_lt_mul_exteriorRate {ρ p : ℝ} (hρ : 1 < ρ) (hp : 1 < p) : 1 < ρ * exteriorRate ρ p := by
  rw [exteriorRate_def, mul_div_cancel₀ _ (zero_lt_one.trans hρ).ne']
  linarith [Real.sqrt_pos.mpr (show 0 < p ^ 2 - 1 by nlinarith)]
/-- For $\rho > 1$ and $p_* > 1$, $\rho^{-1} < \delta(\rho, p_*)$. -/
theorem inv_lt_exteriorRate {ρ p : ℝ} (hρ : 1 < ρ) (hp : 1 < p) : ρ⁻¹ < exteriorRate ρ p := by
  rw [inv_lt_iff_one_lt_mul₀ (zero_lt_one.trans hρ), mul_comm]; exact one_lt_mul_exteriorRate hρ hp
/-- For $\rho > 1$ and $p_* > 1$, $(\rho \delta + (\rho \delta)^{-1}) / 2 = p_*$. -/
theorem bernsteinSemiMajor_mul_exteriorRate {ρ p : ℝ} (hρ : 1 < ρ) (hp : 1 < p) :
    Complex.bernsteinSemiMajor (ρ * exteriorRate ρ p) = p := by
  have hinv : (p + Real.sqrt (p ^ 2 - 1))⁻¹ = p - Real.sqrt (p ^ 2 - 1) :=
    inv_eq_of_mul_eq_one_right (by nlinarith [Real.sq_sqrt (show 0 ≤ p ^ 2 - 1 by nlinarith)])
  rw [exteriorRate_def, mul_div_cancel₀ _ (zero_lt_one.trans hρ).ne',
    Complex.bernsteinSemiMajor_def, hinv]; ring
/-- For $\rho > 1$ and $1 < p_* < a_\rho$, $\delta(\rho, p_*) < 1$. -/
theorem exteriorRate_lt_one {ρ p : ℝ} (hρ : 1 < ρ) (hp1 : 1 < p)
    (hp2 : p < Complex.bernsteinSemiMajor ρ) : exteriorRate ρ p < 1 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  rw [exteriorRate_def, div_lt_one hρ0]; set w : ℝ := p + Real.sqrt (p ^ 2 - 1)
  have hw1 : 1 < w := by linarith [Real.sqrt_pos.mpr (show 0 < p ^ 2 - 1 by nlinarith)]
  have haw : Complex.bernsteinSemiMajor w = p := by
    have := bernsteinSemiMajor_mul_exteriorRate hρ hp1
    rwa [exteriorRate_def, mul_div_cancel₀ _ hρ0.ne'] at this
  by_contra! hle
  have hdiff : Complex.bernsteinSemiMajor w - Complex.bernsteinSemiMajor ρ =
      (w - ρ) * (w * ρ - 1) / (2 * w * ρ) := by
    rw [Complex.bernsteinSemiMajor_def, Complex.bernsteinSemiMajor_def]
    field_simp [hρ0.ne', (zero_lt_one.trans hw1).ne']; ring
  linarith [div_nonneg (mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ w * ρ - 1 by nlinarith))
    (show 0 ≤ 2 * w * ρ by positivity)]
/-- For $\rho > 1$ and $1 < p_* < a_\rho$, $(p_* : \mathbb{C}) \in \mathcal{E}_\rho$. -/
theorem ofReal_mem_bernsteinEllipse_of_Ioo {ρ p : ℝ} (hρ : 1 < ρ) (hp1 : 1 < p)
    (hp2 : p < Complex.bernsteinSemiMajor ρ) : (p : ℂ) ∈ Complex.bernsteinEllipse ρ := by
  rw [Complex.mem_bernsteinEllipse_iff hρ]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, div_pow,
    div_lt_one (sq_pos_of_pos (Complex.bernsteinSemiMajor_pos (zero_lt_one.trans hρ)))]
  exact pow_lt_pow_left₀ hp2 (by linarith) two_ne_zero
private lemma eval_T_real_eq_half_pow_add_inv_pow {p : ℝ} (hp : 1 < p) (k : ℕ) :
    let w := p + Real.sqrt (p ^ 2 - 1); (T ℝ k).eval p = (w ^ k + (w⁻¹) ^ k) / 2 := by
  intro w; have hw1 : 1 < w := by linarith [Real.sqrt_pos.mpr (show 0 < p ^ 2 - 1 by nlinarith)]
  have hjw : Complex.joukowsky (w : ℂ) = (p : ℂ) := by
    have hinv : w⁻¹ = p - Real.sqrt (p ^ 2 - 1) := inv_eq_of_mul_eq_one_right <| by
      dsimp [w]; nlinarith [Real.sq_sqrt (show 0 ≤ p ^ 2 - 1 by nlinarith)]
    rw [Complex.joukowsky_def, ← Complex.ofReal_inv, hinv]; apply Complex.ext <;> simp [w]
  refine Complex.ofReal_injective ?_
  rw [complex_ofReal_eval_T, ← hjw,
    Complex.eval_chebyshevT_joukowsky (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hw1).ne') k,
    zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]; push_cast; rfl
/-- For $p_* > 1$ and every $k \in \mathbb{N}$, $T_k(p_*) > 0$. -/
theorem eval_T_real_pos_of_one_lt {p : ℝ} (hp : 1 < p) (k : ℕ) : 0 < (T ℝ k).eval p := by
  rw [eval_T_real_eq_half_pow_add_inv_pow hp k]
  have : 0 < p + Real.sqrt (p ^ 2 - 1) := by linarith [Real.sqrt_nonneg (p ^ 2 - 1)]
  positivity
/-- For $p_* > 1$, $k \mapsto T_k(p_*)$ is monotone on $\mathbb{N}$. -/
theorem eval_T_real_mono_of_one_lt {p : ℝ} (hp : 1 < p) {j k : ℕ} (hjk : j ≤ k) :
    (T ℝ j).eval p ≤ (T ℝ k).eval p := by
  rw [eval_T_real_eq_half_pow_add_inv_pow hp j, eval_T_real_eq_half_pow_add_inv_pow hp k]
  set w : ℝ := p + Real.sqrt (p ^ 2 - 1)
  have hw1 : 1 < w := by linarith [Real.sqrt_pos.mpr (show 0 < p ^ 2 - 1 by nlinarith)]
  have hw0 : 0 < w := zero_lt_one.trans hw1
  have hprod : 0 ≤ (w ^ k - w ^ j) * (1 - (w⁻¹) ^ (k + j)) :=
    mul_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ hw1.le hjk))
      (sub_nonneg.mpr (pow_le_one₀ (inv_nonneg.mpr hw0.le) (inv_le_one_of_one_le₀ hw1.le)))
  have hkj : w ^ k * (w⁻¹) ^ (k + j) = (w⁻¹) ^ j := by
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hw0.ne', one_pow, one_mul]
  have hjk' : w ^ j * (w⁻¹) ^ (k + j) = (w⁻¹) ^ k := by
    rw [add_comm, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hw0.ne', one_pow, one_mul]
  linarith [show (w ^ k - w ^ j) * (1 - (w⁻¹) ^ (k + j)) =
    (w ^ k + (w⁻¹) ^ k) - (w ^ j + (w⁻¹) ^ j) by linear_combination -hkj + hjk']
/-- Exterior Chebyshev upper bound $T_k(p_*) \le (\rho \cdot \delta(\rho, p_*))^k$. -/
theorem eval_T_real_le_mul_exteriorRate_pow {ρ p : ℝ} (hρ : 1 < ρ) (hp : 1 < p) (k : ℕ) :
    (T ℝ k).eval p ≤ (ρ * exteriorRate ρ p) ^ k := by
  rw [eval_T_real_eq_half_pow_add_inv_pow hp k, exteriorRate_def,
    mul_div_cancel₀ _ (zero_lt_one.trans hρ).ne']
  set w : ℝ := p + Real.sqrt (p ^ 2 - 1)
  have hw1 : 1 < w := by linarith [Real.sqrt_pos.mpr (show 0 < p ^ 2 - 1 by nlinarith)]
  linarith [pow_le_pow_left₀ (inv_nonneg.mpr (zero_lt_one.trans hw1).le)
    ((inv_le_one_of_one_le₀ hw1.le).trans hw1.le) k]
/-- Exterior Chebyshev term decay $\|T_k(p_*)\,c_k\| \le 2 M \delta(\rho, p_*)^k$ ($k \ge 1$). -/
theorem norm_eval_T_smul_vectorChebyshevCoeff_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {ρ M p : ℝ} (hρ : 1 < ρ) (hp : 1 < p) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖f z‖ ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    ‖(T ℂ k).eval (p : ℂ) • vectorChebyshevCoeff f k‖ ≤ 2 * M * exteriorRate ρ p ^ k := by
  rw [← complex_ofReal_eval_T p (k : ℤ), norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (eval_T_real_pos_of_one_lt hp k)]
  exact (mul_le_mul (eval_T_real_le_mul_exteriorRate_pow hρ hp k)
    (norm_vectorChebyshevCoeff_le hρ hf hbound hk) (norm_nonneg _)
    (pow_nonneg (zero_lt_one.trans (one_lt_mul_exteriorRate hρ hp)).le k)).trans_eq <| by
      rw [mul_pow, zpow_neg, zpow_natCast]; field_simp [pow_ne_zero k (zero_lt_one.trans hρ).ne']
/-- Snapshot matrix $X \in \mathbb{C}^{n \times r}$ whose $i$-th column is $f(p_i)$. -/
noncomputable def snapshotMatrix {n r : ℕ} (f : ℂ → EuclideanSpace ℂ (Fin n)) (p : Fin r → ℝ) :
    Matrix (Fin n) (Fin r) ℂ := Matrix.of fun j i ↦ (f (p i : ℂ)) j
/-- Explicit entry formula for `Polynomial.Chebyshev.snapshotMatrix`. -/
theorem snapshotMatrix_def {n r : ℕ} (f : ℂ → EuclideanSpace ℂ (Fin n)) (p : Fin r → ℝ) :
    snapshotMatrix f p = Matrix.of fun j i ↦ (f (p i : ℂ)) j := rfl
@[simp, grind =] theorem snapshotMatrix_apply {n r : ℕ} (f : ℂ → EuclideanSpace ℂ (Fin n))
    (p : Fin r → ℝ) (j : Fin n) (i : Fin r) : snapshotMatrix f p j i = (f (p i : ℂ)) j := rfl
/-- Rank-$\le k$ Chebyshev-truncated snapshot matrix $X_k \in \mathbb{C}^{n \times r}$. -/
noncomputable def truncatedChebyshevSnapshot {n r : ℕ} (f : ℂ → EuclideanSpace ℂ (Fin n))
    (p : Fin r → ℝ) (k : ℕ) : Matrix (Fin n) (Fin r) ℂ :=
  Matrix.of fun j i ↦ (∑ m ∈ Finset.range k, (T ℂ m).eval (p i : ℂ) • vectorChebyshevCoeff f m) j
/-- Explicit entry formula for `Polynomial.Chebyshev.truncatedChebyshevSnapshot`. -/
theorem truncatedChebyshevSnapshot_def {n r : ℕ} (f : ℂ → EuclideanSpace ℂ (Fin n)) (p : Fin r → ℝ)
    (k : ℕ) : truncatedChebyshevSnapshot f p k = Matrix.of fun j i ↦
      (∑ m ∈ Finset.range k, (T ℂ m).eval (p i : ℂ) • vectorChebyshevCoeff f m) j := rfl
@[simp, grind =] theorem truncatedChebyshevSnapshot_apply {n r : ℕ}
    (f : ℂ → EuclideanSpace ℂ (Fin n)) (p : Fin r → ℝ) (k : ℕ) (j : Fin n) (i : Fin r) :
    truncatedChebyshevSnapshot f p k j i =
      (∑ m ∈ Finset.range k, (T ℂ m).eval (p i : ℂ) • vectorChebyshevCoeff f m) j := rfl
/-- The $k$-term Chebyshev-truncated snapshot matrix has rank at most $k$. -/
theorem rank_truncatedChebyshevSnapshot_le {n r : ℕ} (f : ℂ → EuclideanSpace ℂ (Fin n))
    (p : Fin r → ℝ) (k : ℕ) : (truncatedChebyshevSnapshot f p k).rank ≤ k := by
  let C : Matrix (Fin n) (Fin k) ℂ := Matrix.of fun j m ↦ (vectorChebyshevCoeff f m) j
  let V : Matrix (Fin k) (Fin r) ℂ := Matrix.of fun m i ↦ (T ℂ m).eval (p i : ℂ)
  have hfact : truncatedChebyshevSnapshot f p k = C * V := by
    ext j i
    simp only [truncatedChebyshevSnapshot_apply, Matrix.mul_apply, C, V, Matrix.of_apply,
      Fin.sum_univ_eq_sum_range (fun m ↦ (vectorChebyshevCoeff f m) j * (T ℂ m).eval (p i : ℂ))]
    rw [show (∑ m ∈ Finset.range k, (T ℂ m).eval (p i : ℂ) • vectorChebyshevCoeff f m) j =
      ∑ m ∈ Finset.range k, ((T ℂ m).eval (p i : ℂ) • vectorChebyshevCoeff f m) j by simp]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [mul_comm]
  rw [hfact]; exact (Matrix.rank_mul_le_left C V).trans (Matrix.rank_le_width C)

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius truncation error for holomorphic snapshot matrices**:
$\|X - X_k\|_F \le M \cdot (2\rho\sqrt{r} / (1 - \rho^{-1})) \cdot \rho^{-(k+1)}$. -/
theorem frobenius_norm_snapshotMatrix_sub_truncatedChebyshevSnapshot_le {n r : ℕ} {ρ M : ℝ}
    (hρ : 1 < ρ) {f : ℂ → EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖f z‖ ≤ M)
    {p : Fin r → ℝ} (hp : ∀ i : Fin r, p i ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    ‖snapshotMatrix f p - truncatedChebyshevSnapshot f p k‖ ≤
      M * (2 * ρ * Real.sqrt r / (1 - ρ⁻¹)) * ρ ^ (-((k : ℤ) + 1)) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ; have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have h1inv : 0 < 1 - ρ⁻¹ := sub_pos.mpr hinv_lt
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hbound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  let B : ℝ := 2 * M * (ρ / (1 - ρ⁻¹)) * ρ ^ (-((k : ℤ) + 1))
  have hgeom : HasSum (fun m : ℕ ↦ 2 * M * ρ ^ (-((m + k : ℕ) : ℤ))) B := by
    have hg := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hρ0.le) hinv_lt).mul_left
      (2 * M * (ρ⁻¹) ^ k)
    rw [show 2 * M * (ρ⁻¹) ^ k * (1 - ρ⁻¹)⁻¹ = B by
      dsimp only [B]; rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg,
        zpow_natCast, inv_pow, pow_succ]; field_simp [hρ0.ne', h1inv.ne']] at hg
    exact hg.congr_fun fun m ↦ by rw [zpow_neg, zpow_natCast, inv_pow, pow_add]; ring
  have hcol : ∀ i : Fin r, ‖f (p i : ℂ) -
      ∑ m ∈ Finset.range k, (T ℂ m).eval (p i : ℂ) • vectorChebyshevCoeff f m‖ ≤ B := fun i ↦ by
    refine ((hasSum_nat_add_iff' k).mpr (hasSum_vectorChebyshevCoeff hρ hf
      (Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨p i, hp i, rfl⟩))).norm_le_of_bounded
      hgeom fun m ↦ ?_
    have hT_le : ‖(T ℂ (m + k : ℕ)).eval (p i : ℂ)‖ ≤ 1 := by
      rw [← complex_ofReal_eval_T, Complex.norm_real, Real.norm_eq_abs]
      exact abs_eval_T_real_le_one _ (abs_le.mpr (hp i))
    rw [norm_smul]; refine (mul_le_mul_of_nonneg_right hT_le (norm_nonneg _)).trans <| by
      rw [one_mul]; rcases eq_or_ne (m + k) 0 with h0 | hne
      · rw [h0]; simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]
        linarith [norm_vectorChebyshevCoeff_zero_le hρ hf hbound]
      · exact norm_vectorChebyshevCoeff_le hρ hf hbound (Nat.one_le_iff_ne_zero.mpr hne)
  have hFsq : ‖snapshotMatrix f p - truncatedChebyshevSnapshot f p k‖ ^ 2 ≤ (r : ℝ) * B ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      Finset.sum_comm]
    refine ((Finset.sum_congr rfl fun i _ ↦ ?_).trans_le (Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hcol i) 2)).trans_eq (by simp)
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.rpow_two]; simp
  have hpow : 0 ≤ ρ ^ (-((k : ℤ) + 1)) := zpow_nonneg hρ0.le _
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hFsq.trans_eq ?_)
  dsimp only [B]; (conv_lhs => rw [← Real.sq_sqrt (Nat.cast_nonneg r)]); ring
/-- **Singular-value exponential decay (0-indexed)**:
$\sigma_k(X) \le M \cdot (2\rho\sqrt{r} / (1 - \rho^{-1})) \cdot \rho^{-(k+1)}$. -/
theorem singularValues_snapshotMatrix_le {n r : ℕ} {ρ M : ℝ} (hρ : 1 < ρ)
    {f : ℂ → EuclideanSpace ℂ (Fin n)} (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖f z‖ ≤ M)
    {p : Fin r → ℝ} (hp : ∀ i : Fin r, p i ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    (Matrix.toEuclideanLin (snapshotMatrix f p)).singularValues k ≤
      M * (2 * ρ * Real.sqrt r / (1 - ρ⁻¹)) * ρ ^ (-((k : ℤ) + 1)) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ; have h1inv : 0 < 1 - ρ⁻¹ := sub_pos.mpr
    (inv_lt_one_of_one_lt₀ hρ)
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hbound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  have hpow : 0 ≤ ρ ^ (-((k : ℤ) + 1)) := zpow_nonneg hρ0.le _; by_cases hk : k < min r n
  · open scoped Matrix.Norms.Frobenius in
    have hsingle : ((Matrix.toEuclideanLin (snapshotMatrix f p)).singularValues k) ^ 2 ≤
        ‖snapshotMatrix f p - truncatedChebyshevSnapshot f p k‖ ^ 2 :=
      (Finset.single_le_sum (f := fun j : Fin (min (Fintype.card (Fin r)) (Fintype.card (Fin n))) ↦
          ((Matrix.toEuclideanLin (snapshotMatrix f p)).singularValues j) ^ 2)
        (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨k, by simpa using hk⟩ : Fin _), le_rfl⟩)).trans
        (Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le
          (snapshotMatrix f p) (rank_truncatedChebyshevSnapshot_le f p k))
    exact ((sq_le_sq₀ (LinearMap.singularValues_nonneg _ _) (norm_nonneg _)).mp hsingle).trans
      (frobenius_norm_snapshotMatrix_sub_truncatedChebyshevSnapshot_le hρ hf hbound hp k)
  · rw [not_lt, min_le_iff] at hk
    have hzero : (Matrix.toEuclideanLin (snapshotMatrix f p)).singularValues k = 0 := by
      rcases hk with hkr | hkn
      · exact LinearMap.singularValues_of_finrank_le _ (by simpa [finrank_euclideanSpace_fin])
      · exact LinearMap.singularValues_of_finrank_le_right _ (by simpa [finrank_euclideanSpace_fin])
    rw [hzero]; positivity
/-- **Singular-value exponential decay (1-indexed)**: for $k \ge 1$,
$\sigma_k(X) \le M \cdot (2\rho\sqrt{r} / (1 - \rho^{-1})) \cdot \rho^{-k}$. -/
theorem singularValues_snapshotMatrix_pred_le {n r : ℕ} {ρ M : ℝ} (hρ : 1 < ρ)
    {f : ℂ → EuclideanSpace ℂ (Fin n)} (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖f z‖ ≤ M)
    {p : Fin r → ℝ} (hp : ∀ i : Fin r, p i ∈ Set.Icc (-1 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    (Matrix.toEuclideanLin (snapshotMatrix f p)).singularValues (k - 1) ≤
      M * (2 * ρ * Real.sqrt r / (1 - ρ⁻¹)) * ρ ^ (-(k : ℤ)) := by
  simpa [show -((((k - 1 : ℕ) : ℤ)) + 1) = -(k : ℤ) by omega] using
    singularValues_snapshotMatrix_le hρ hf hbound hp (k - 1)

end ExteriorAndSingularValues

/-! ### Chebyshev-Lobatto aliasing and exact vector interpolation error -/

section ChebLobattoAliasing
/-- The $i$-th Chebyshev-Lobatto node $\cos(i \pi / (r - 1))$ on `Fin r` ($r \ge 2$). -/
noncomputable def chebLobattoNode (r : ℕ) (i : Fin r) : ℝ :=
  Real.cos ((i : ℝ) * Real.pi / ((r : ℝ) - 1))
/-- Explicit cosine formula for `Polynomial.Chebyshev.chebLobattoNode`. -/
theorem chebLobattoNode_def (r : ℕ) (i : Fin r) :
    chebLobattoNode r i = Real.cos ((i : ℝ) * Real.pi / ((r : ℝ) - 1)) := rfl
/-- Every Chebyshev-Lobatto node lies in $[-1, 1]$. -/
theorem chebLobattoNode_mem_Icc (r : ℕ) (i : Fin r) :
    chebLobattoNode r i ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
/-- For $r \ge 2$, the $r$ Chebyshev-Lobatto nodes are strictly decreasing on `Fin r`. -/
theorem strictAnti_chebLobattoNode {r : ℕ} (hr : 2 ≤ r) : StrictAnti (chebLobattoNode r) := by
  intro i j hij
  have hden : 0 < (r : ℝ) - 1 := by have : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr; linarith
  have hlt : (i : ℝ) * Real.pi / ((r : ℝ) - 1) < (j : ℝ) * Real.pi / ((r : ℝ) - 1) := by
    have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; gcongr
  have hle : (j : ℝ) * Real.pi / ((r : ℝ) - 1) ≤ Real.pi := by
    rw [div_le_iff₀ hden]
    have h1 : ((j : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_sub_one_of_lt j.isLt)
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h1; nlinarith [Real.pi_pos]
  exact Real.strictAntiOn_cos ⟨by positivity, hlt.le.trans hle⟩ ⟨by positivity, hle⟩ hlt
/-- For $r \ge 2$, the $r$ Chebyshev-Lobatto nodes are pairwise distinct. -/
theorem injective_chebLobattoNode {r : ℕ} (hr : 2 ≤ r) : Function.Injective (chebLobattoNode r) :=
  (strictAnti_chebLobattoNode hr).injective
/-- Chebyshev-Lobatto aliasing index folding $j$ modulo $2(r - 1)$ into $\{0, \dots, r - 1\}$. -/
def chebLobattoAlias (r j : ℕ) : ℕ :=
  if r ≤ 1 then 0 else let m := j % (2 * (r - 1)); if m ≤ r - 1 then m else 2 * (r - 1) - m
/-- Explicit formula for `Polynomial.Chebyshev.chebLobattoAlias`. -/
theorem chebLobattoAlias_def (r j : ℕ) : chebLobattoAlias r j =
    if r ≤ 1 then 0 else let m := j % (2 * (r - 1)); if m ≤ r - 1 then m else 2 * (r - 1) - m := rfl
/-- For $r \ge 2$ and every $j \in \mathbb{N}$, `chebLobattoAlias r j < r`. -/
theorem chebLobattoAlias_lt {r : ℕ} (hr : 2 ≤ r) (j : ℕ) : chebLobattoAlias r j < r := by
  rw [chebLobattoAlias_def, ite_eq_right (by omega)]; dsimp only
  have := Nat.mod_lt j (show 0 < 2 * (r - 1) by omega); split_ifs <;> omega
/-- For $r \ge 2$ and $j < r$, `chebLobattoAlias r j = j`. -/
theorem chebLobattoAlias_of_lt {r j : ℕ} (hr : 2 ≤ r) (hj : j < r) : chebLobattoAlias r j = j := by
  rw [chebLobattoAlias_def, ite_eq_right (by omega)]; dsimp only
  rw [Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
/-- **Chebyshev-Lobatto aliasing identity**: $T_j(p_i) = T_{\mathrm{alias}_r(j)}(p_i)$. -/
theorem eval_T_chebLobattoNode_eq_alias {r : ℕ} (hr : 2 ≤ r) (j : ℕ) (i : Fin r) :
    (T ℝ j).eval (chebLobattoNode r i) =
      (T ℝ (chebLobattoAlias r j)).eval (chebLobattoNode r i) := by
  rw [chebLobattoNode_def, T_real_cos, T_real_cos, Int.cast_natCast, Int.cast_natCast]
  have hr1 : ((r : ℝ) - 1) ≠ 0 := by have : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr; linarith
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  set N : ℕ := r - 1; set q : ℕ := j / (2 * N); set m : ℕ := j % (2 * N)
  have hdivR : (j : ℝ) = 2 * ((r : ℝ) - 1) * (q : ℝ) + (m : ℝ) := by
    have hcast : ((2 * N * q + m : ℕ) : ℝ) = (j : ℝ) :=
      congr_arg Nat.cast (Nat.div_add_mod j (2 * N))
    push_cast [N, hr1_cast] at hcast; linarith
  have hcos_mod : Real.cos ((j : ℝ) * ((i : ℝ) * Real.pi / ((r : ℝ) - 1))) =
      Real.cos ((m : ℝ) * ((i : ℝ) * Real.pi / ((r : ℝ) - 1))) := by
    rw [show (j : ℝ) * ((i : ℝ) * Real.pi / ((r : ℝ) - 1)) =
        (m : ℝ) * ((i : ℝ) * Real.pi / ((r : ℝ) - 1)) +
          ((2 * (q : ℤ) * (i : ℤ) : ℤ) : ℝ) * Real.pi by
        rw [hdivR]; push_cast; field_simp [hr1]; ring,
      Real.cos_add_int_mul_pi, show (-1 : ℝ) ^ (2 * (q : ℤ) * (i : ℤ)) = 1 by
        rw [mul_assoc, zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow], one_mul]
  rw [hcos_mod, chebLobattoAlias_def, ite_eq_right (by omega)]; dsimp only
  change Real.cos ((m : ℝ) * ((i : ℝ) * Real.pi / ((r : ℝ) - 1))) =
    Real.cos (((if m ≤ N then m else 2 * N - m : ℕ) : ℝ) * ((i : ℝ) * Real.pi / ((r : ℝ) - 1)))
  split_ifs with hm
  · rfl
  · rw [show ((2 * N - m : ℕ) : ℝ) = 2 * ((r : ℝ) - 1) - (m : ℝ) by
        rw [Nat.cast_sub (Nat.mod_lt j (by omega : 0 < 2 * N)).le]; push_cast [N, hr1_cast]; ring,
      show (2 * ((r : ℝ) - 1) - (m : ℝ)) * ((i : ℝ) * Real.pi / ((r : ℝ) - 1)) =
        -((m : ℝ) * ((i : ℝ) * Real.pi / ((r : ℝ) - 1))) + ((2 * (i : ℤ) : ℤ) : ℝ) * Real.pi by
        push_cast; field_simp [hr1]; ring,
      Real.cos_add_int_mul_pi, show (-1 : ℝ) ^ (2 * (i : ℤ)) = 1 by
        rw [zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow], one_mul, Real.cos_neg]
/-- For $p_* > 1$ and $j \ge r \ge 2$, $0 < T_{\mathrm{alias}_r(j)}(p_*) \le T_j(p_*)$. -/
theorem eval_T_chebLobattoAlias_le_of_one_lt {r j : ℕ} (hr : 2 ≤ r) (hj : r ≤ j) {p : ℝ}
    (hp : 1 < p) : 0 < (T ℝ (chebLobattoAlias r j)).eval p ∧
      (T ℝ (chebLobattoAlias r j)).eval p ≤ (T ℝ j).eval p :=
  ⟨eval_T_real_pos_of_one_lt hp _,
    eval_T_real_mono_of_one_lt hp ((chebLobattoAlias_lt hr j).le.trans hj)⟩

section ChebLobattoInterp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Banach-space Chebyshev-Lobatto aliased polynomial interpolant. -/
noncomputable def chebLobattoInterp (f : ℂ → E) (r : ℕ) (z : ℂ) : E :=
  ∑' j : ℕ, (T ℂ (chebLobattoAlias r j)).eval z • vectorChebyshevCoeff f j
/-- Explicit series formula for `Polynomial.Chebyshev.chebLobattoInterp`. -/
theorem chebLobattoInterp_def (f : ℂ → E) (r : ℕ) (z : ℂ) : chebLobattoInterp f r z =
    ∑' j : ℕ, (T ℂ (chebLobattoAlias r j)).eval z • vectorChebyshevCoeff f j := rfl

variable [CompleteSpace E]

private lemma summable_chebLobattoInterp_term {ρ M : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖f z‖ ≤ M) {r : ℕ} (hr : 2 ≤ r) (z : ℂ) :
    Summable (fun j : ℕ ↦ (T ℂ (chebLobattoAlias r j)).eval z • vectorChebyshevCoeff f j) := by
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hbound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  let B : ℝ := ∑ m ∈ Finset.range r, ‖(T ℂ m).eval z‖
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one
    (inv_nonneg.mpr (zero_lt_one.trans hρ).le) (inv_lt_one_of_one_lt₀ hρ)).mul_left (B * (2 * M)))
    fun j ↦ ?_
  rw [norm_smul]; have hT_le : ‖(T ℂ (chebLobattoAlias r j)).eval z‖ ≤ B :=
    Finset.single_le_sum (f := fun m : ℕ ↦ ‖(T ℂ m).eval z‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (chebLobattoAlias_lt hr j))
  have hc_le : ‖vectorChebyshevCoeff f j‖ ≤ 2 * M * (ρ⁻¹) ^ j := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [pow_zero, mul_one]; linarith [norm_vectorChebyshevCoeff_zero_le hρ hf hbound]
    · simpa [zpow_neg, zpow_natCast, inv_pow] using
        norm_vectorChebyshevCoeff_le hρ hf hbound (Nat.one_le_iff_ne_zero.mpr hj0)
  exact (mul_le_mul hT_le hc_le (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (by ring)
/-- Exact interpolation at every Chebyshev-Lobatto node: $p_{\mathrm{vec}}(p_i) = f(p_i)$. -/
theorem chebLobattoInterp_apply_node {ρ : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ)) {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    chebLobattoInterp f r (chebLobattoNode r i : ℂ) = f (chebLobattoNode r i : ℂ) := by
  have hsum := hasSum_vectorChebyshevCoeff hρ hf (Complex.ofReal_Icc_subset_bernsteinEllipse hρ
    ⟨chebLobattoNode r i, chebLobattoNode_mem_Icc r i, rfl⟩)
  rw [chebLobattoInterp_def, ← hsum.tsum_eq]; congr 1 with j
  rw [← complex_ofReal_eval_T, ← complex_ofReal_eval_T, eval_T_chebLobattoNode_eq_alias hr j i]
/-- **Lagrange representation of `chebLobattoInterp`**:
$p_{\mathrm{vec}}(z) = \sum_{i=0}^{r-1} L_i(z)\,f(p_i)$. -/
theorem chebLobattoInterp_eq_lagrange {ρ : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ)) {r : ℕ} (hr : 2 ≤ r) (z : ℂ) :
    chebLobattoInterp f r z = ∑ i : Fin r,
        (Lagrange.basis Finset.univ (fun i : Fin r ↦ (chebLobattoNode r i : ℂ)) i).eval z •
          f (chebLobattoNode r i : ℂ) := by
  let v : Fin r → ℂ := fun i ↦ (chebLobattoNode r i : ℂ)
  have hv : Set.InjOn v (Finset.univ : Finset (Fin r)) :=
    (Complex.ofReal_injective.comp (injective_chebLobattoNode hr)).injOn
  have hrepro : ∀ j : ℕ, (T ℂ (chebLobattoAlias r j)).eval z =
      ∑ i : Fin r, (Lagrange.basis Finset.univ v i).eval z *
        (T ℂ (chebLobattoAlias r j)).eval (v i) := fun j ↦ by
    have hdeg : (T ℂ (chebLobattoAlias r j)).degree < (Finset.univ : Finset (Fin r)).card := by
      rw [degree_T, Int.natAbs_natCast, Finset.card_univ, Fintype.card_fin]
      exact WithBot.coe_lt_coe.mpr (chebLobattoAlias_lt hr j)
    simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_smul,
      smul_eq_mul, mul_comm] using congr_arg (Polynomial.eval z) (Lagrange.eq_interpolate hv hdeg)
  have hcongr : HasSum (fun j : ℕ ↦ (T ℂ (chebLobattoAlias r j)).eval z •
      vectorChebyshevCoeff f j)
      (∑ i : Fin r, (Lagrange.basis Finset.univ v i).eval z • f (v i)) :=
    (hasSum_sum (s := (Finset.univ : Finset (Fin r))) fun i _ ↦ by
      have hnode : HasSum (fun j : ℕ ↦ (T ℂ (chebLobattoAlias r j)).eval (v i) •
          vectorChebyshevCoeff f j) (f (v i)) :=
        (hasSum_vectorChebyshevCoeff hρ hf (Complex.ofReal_Icc_subset_bernsteinEllipse hρ
          ⟨chebLobattoNode r i, chebLobattoNode_mem_Icc r i, rfl⟩)).congr_fun fun j ↦ by
          dsimp only [v]; rw [← complex_ofReal_eval_T, ← complex_ofReal_eval_T,
            eval_T_chebLobattoNode_eq_alias hr j i]
      simpa only [smul_smul] using hnode.const_smul ((Lagrange.basis Finset.univ v i).eval z)
    ).congr_fun fun j ↦ by rw [hrepro j, Finset.sum_smul]
  rw [chebLobattoInterp_def, hcongr.tsum_eq]
/-- Every value of `chebLobattoInterp f r` lies in the $\mathbb{C}$-span of the $r$ snapshots. -/
theorem chebLobattoInterp_mem_span {ρ : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ)) {r : ℕ} (hr : 2 ≤ r) (z : ℂ) :
    chebLobattoInterp f r z ∈
      Submodule.span ℂ (Set.range fun i : Fin r ↦ f (chebLobattoNode r i : ℂ)) := by
  rw [chebLobattoInterp_eq_lagrange hρ hf hr z]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
private lemma hasSum_sub_chebLobattoInterp_tail {ρ M : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖f z‖ ≤ M)
    {r : ℕ} (hr : 2 ≤ r) {z : ℂ} (hz : z ∈ Complex.bernsteinEllipse ρ) :
    HasSum (fun m : ℕ ↦ ((T ℂ (m + r : ℕ)).eval z - (T ℂ (chebLobattoAlias r (m + r))).eval z) •
        vectorChebyshevCoeff f (m + r)) (f z - chebLobattoInterp f r z) := by
  have hdiff : HasSum (fun j : ℕ ↦
      ((T ℂ j).eval z - (T ℂ (chebLobattoAlias r j)).eval z) • vectorChebyshevCoeff f j)
      (f z - chebLobattoInterp f r z) := by
    rw [chebLobattoInterp_def]
    simpa only [sub_smul] using (hasSum_vectorChebyshevCoeff hρ hf hz).sub
      (summable_chebLobattoInterp_term hρ hf hbound hr z).hasSum
  have hvan : ∑ j ∈ Finset.range r,
      ((T ℂ j).eval z - (T ℂ (chebLobattoAlias r j)).eval z) • vectorChebyshevCoeff f j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [chebLobattoAlias_of_lt hr (Finset.mem_range.mp hj), sub_self, zero_smul]
  simpa [hvan] using (hasSum_nat_add_iff' r).mpr hdiff
/-- **Chebyshev-Lobatto interpolation error on $[-1, 1]$**:
$\|f(t) - p_{\mathrm{vec}}(t)\| \le (4 M / (1 - \rho^{-1})) \cdot \rho^{-r}$. -/
theorem norm_sub_chebLobattoInterp_le_Icc {ρ M : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖f z‖ ≤ M)
    {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ‖f (t : ℂ) - chebLobattoInterp f r (t : ℂ)‖ ≤ (4 * M / (1 - ρ⁻¹)) * ρ ^ (-(r : ℤ)) := by
  have hgeom : HasSum (fun m : ℕ ↦ 4 * M * ρ ^ (-((m + r : ℕ) : ℤ)))
      ((4 * M / (1 - ρ⁻¹)) * ρ ^ (-(r : ℤ))) := by
    have hg := (hasSum_geometric_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans hρ).le)
      (inv_lt_one_of_one_lt₀ hρ)).mul_left (4 * M * (ρ⁻¹) ^ r)
    rw [show 4 * M * (ρ⁻¹) ^ r * (1 - ρ⁻¹)⁻¹ = (4 * M / (1 - ρ⁻¹)) * ρ ^ (-(r : ℤ)) by
      rw [zpow_neg, zpow_natCast, inv_pow, div_eq_mul_inv]; ring] at hg
    exact hg.congr_fun fun m ↦ by rw [zpow_neg, zpow_natCast, inv_pow, pow_add]; ring
  refine (hasSum_sub_chebLobattoInterp_tail hρ hf hbound hr
    (Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨t, ht, rfl⟩)).norm_le_of_bounded hgeom
    fun m ↦ ?_
  rw [norm_smul]; have hT_sub : ‖(T ℂ (m + r : ℕ)).eval (t : ℂ) -
      (T ℂ (chebLobattoAlias r (m + r))).eval (t : ℂ)‖ ≤ 2 := (norm_sub_le _ _).trans <| by
    have h1 : ∀ k : ℕ, ‖(T ℂ k).eval (t : ℂ)‖ ≤ 1 := fun k ↦ by
      rw [← complex_ofReal_eval_T, Complex.norm_real, Real.norm_eq_abs]
      exact abs_eval_T_real_le_one _ (abs_le.mpr ht)
    linarith [h1 (m + r), h1 (chebLobattoAlias r (m + r))]
  exact (mul_le_mul hT_sub (norm_vectorChebyshevCoeff_le hρ hf hbound (by omega))
    (norm_nonneg _) zero_le_two).trans_eq (by ring)
/-- **Chebyshev-Lobatto extrapolation error on $(1, a_\rho)$**:
$\|f(p_*) - p_{\mathrm{vec}}(p_*)\| \le 2 M \delta^r / (1 - \delta)$. -/
theorem norm_sub_chebLobattoInterp_le_Ioo {ρ M p : ℝ} (hρ : 1 < ρ) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖f z‖ ≤ M)
    {r : ℕ} (hr : 2 ≤ r) (hp1 : 1 < p) (hp2 : p < Complex.bernsteinSemiMajor ρ) :
    ‖f (p : ℂ) - chebLobattoInterp f r (p : ℂ)‖ ≤
      2 * M * exteriorRate ρ p ^ r / (1 - exteriorRate ρ p) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hδ0 : 0 < exteriorRate ρ p := (inv_pos.mpr hρ0).trans (inv_lt_exteriorRate hρ hp1)
  have hgeom : HasSum (fun m : ℕ ↦ 2 * M * exteriorRate ρ p ^ (m + r))
      (2 * M * exteriorRate ρ p ^ r / (1 - exteriorRate ρ p)) := by
    have hg := (hasSum_geometric_of_lt_one hδ0.le (exteriorRate_lt_one hρ hp1 hp2)).mul_left
      (2 * M * exteriorRate ρ p ^ r)
    rw [← div_eq_mul_inv] at hg; exact hg.congr_fun fun m ↦ by rw [pow_add]; ring
  refine (hasSum_sub_chebLobattoInterp_tail hρ hf hbound hr
    (ofReal_mem_bernsteinEllipse_of_Ioo hρ hp1 hp2)).norm_le_of_bounded hgeom fun m ↦ ?_
  rw [norm_smul]; have halias := eval_T_chebLobattoAlias_le_of_one_lt hr (by omega : r ≤ m + r) hp1
  have hT_sub : ‖(T ℂ (m + r : ℕ)).eval (p : ℂ) -
      (T ℂ (chebLobattoAlias r (m + r))).eval (p : ℂ)‖ ≤ (ρ * exteriorRate ρ p) ^ (m + r) := by
    rw [← complex_ofReal_eval_T, ← complex_ofReal_eval_T, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr halias.2)]
    linarith [eval_T_real_le_mul_exteriorRate_pow hρ hp1 (m + r)]
  exact (mul_le_mul hT_sub (norm_vectorChebyshevCoeff_le hρ hf hbound (by omega)) (norm_nonneg _)
    (pow_nonneg (zero_lt_one.trans (one_lt_mul_exteriorRate hρ hp1)).le _)).trans_eq <| by
      rw [mul_pow, zpow_neg, zpow_natCast]; field_simp [pow_ne_zero (m + r) hρ0.ne']

end ChebLobattoInterp
end ChebLobattoAliasing
end Polynomial.Chebyshev

/-! ### Legendre $L^\infty$ and $L^2$ Markov inequalities -/

namespace Polynomial
section LegendreMarkov
private lemma integral_sum_legendre_sq (n : ℕ) (β : ℕ → ℝ) :
    ∫ t in (-1 : ℝ)..1, ((∑ k ∈ Finset.range n, C (β k) * legendre k).eval t) ^ 2 =
      ∑ k ∈ Finset.range n, (β k) ^ 2 * (2 / (2 * (k : ℝ) + 1)) := by
  have heval : ∀ t : ℝ, ((∑ k ∈ Finset.range n, C (β k) * legendre k).eval t) ^ 2 =
      ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (β k * β j) * ((legendre k).eval t * (legendre j).eval t) := fun t ↦ by
    rw [eval_finsetSum, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [eval_mul, eval_C]; ring
  simp_rw [heval]; rw [intervalIntegral.integral_finsetSum fun k _ ↦
    (by fun_prop : Continuous fun t ↦ _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    (by fun_prop : Continuous fun t ↦ _).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul, integral_legendre_mul_legendre]
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (fun h ↦ absurd hk h)]; simp [sq]
private lemma sum_two_mul_add_one (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
/-- **Legendre $L^\infty$–$L^2$ polynomial inequality**: every real polynomial $q$ of degree at
most $R$ satisfies $|q(x)|^2 \le \frac{(R+1)^2}{2} \int_{-1}^1 q(t)^2\,dt$ on $[-1, 1]$. -/
theorem eval_sq_le_integral_sq_of_degree_le {q : ℝ[X]} {R : ℕ} (hq : q.degree ≤ R)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (q.eval x) ^ 2 ≤ ((R + 1 : ℝ) ^ 2 / 2) * ∫ t in (-1 : ℝ)..1, (q.eval t) ^ 2 := by
  obtain ⟨β, rfl⟩ := exists_eq_sum_legendre
    (lt_of_le_of_lt hq (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self R)))
  rw [integral_sum_legendre_sq, eval_finsetSum]
  have habs : |∑ k ∈ Finset.range (R + 1), (C (β k) * legendre k).eval x| ≤
      ∑ k ∈ Finset.range (R + 1),
        (|β k| * Real.sqrt (2 / (2 * (k : ℝ) + 1))) * Real.sqrt ((2 * (k : ℝ) + 1) / 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      have hk : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
      rw [eval_mul, eval_C, abs_mul, mul_assoc, ← Real.sqrt_mul (by positivity),
        show 2 / (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) / 2) = 1 by field_simp [hk.ne'],
        Real.sqrt_one, mul_one]
      exact (mul_le_mul_of_nonneg_left (abs_legendre_eval_le_one k hx) (abs_nonneg _)).trans_eq
        (mul_one _))
  have hsq1 := ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hA : ∑ k ∈ Finset.range (R + 1), (|β k| * Real.sqrt (2 / (2 * (k : ℝ) + 1))) ^ 2 =
      ∑ k ∈ Finset.range (R + 1), (β k) ^ 2 * (2 / (2 * (k : ℝ) + 1)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
  have hB : ∑ k ∈ Finset.range (R + 1), (Real.sqrt ((2 * (k : ℝ) + 1) / 2)) ^ 2 =
      (R + 1 : ℝ) ^ 2 / 2 := by
    have hsum := sum_two_mul_add_one (R + 1); push_cast at hsum; rw [← hsum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (by positivity)
  rw [hA, hB, mul_comm] at hsq1; exact hsq1
private lemma derivative_legendre_eq_sum (k : ℕ) : derivative (legendre k) =
      ∑ j ∈ Finset.range k, if (k - j) % 2 = 1 then C (2 * (j : ℝ) + 1) * legendre j else 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 | 1 => simp
    | m + 2 =>
      rw [eq_add_of_sub_eq' (derivative_legendre_succ_two_sub m), ih m (by omega),
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hpar : ∑ j ∈ Finset.range m,
            (if (m - j) % 2 = 1 then C (2 * (j : ℝ) + 1) * legendre j else 0) =
          ∑ j ∈ Finset.range m,
            if (m + 2 - j) % 2 = 1 then C (2 * (j : ℝ) + 1) * legendre j else 0 :=
        Finset.sum_congr rfl fun j hj ↦ by
          have := Finset.mem_range.mp hj; rw [show (m + 2 - j) % 2 = (m - j) % 2 by omega]
      rw [hpar, ite_eq_right (by omega), ite_eq_left (by omega), add_zero,
        show (2 : ℝ) * ((m + 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 3 by push_cast; ring]
private lemma two_mul_sum_odd_gap_nat (R : ℕ) :
    2 * ∑ j ∈ Finset.range (R + 1), (if (R + 1 - j) % 2 = 1 then 2 * j + 1 else 0) =
      (R + 1) * (R + 2) := by
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    match R with
    | 0 => simp
    | 1 => rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    | m + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hpar : ∑ j ∈ Finset.range (m + 1), (if (m + 2 + 1 - j) % 2 = 1 then 2 * j + 1 else 0) =
          ∑ j ∈ Finset.range (m + 1), (if (m + 1 - j) % 2 = 1 then 2 * j + 1 else 0) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have := Finset.mem_range.mp hj; rw [show (m + 2 + 1 - j) % 2 = (m + 1 - j) % 2 by omega]
      rw [hpar, ite_eq_right (by omega), ite_eq_left (by omega), add_zero, mul_add, ih m (by omega)]
      ring
private lemma four_mul_double_sum_legendre_markov (R : ℕ) :
    4 * (∑ j ∈ Finset.range R, (2 * (j : ℝ) + 1) *
      ∑ k ∈ Finset.Ico (j + 1) (R + 1), if (k - j) % 2 = 1 then (2 * (k : ℝ) + 1) else 0) =
      (R : ℝ) * (R + 1 : ℝ) ^ 2 * (R + 2 : ℝ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, Nat.Ico_succ_singleton, Finset.sum_singleton, ite_eq_left (by omega)]
    have hsplit : ∀ j ∈ Finset.range R, (2 * (j : ℝ) + 1) * (∑ k ∈ Finset.Ico (j + 1) (R + 1 + 1),
          if (k - j) % 2 = 1 then (2 * (k : ℝ) + 1) else 0) =
        (2 * (j : ℝ) + 1) * (∑ k ∈ Finset.Ico (j + 1) (R + 1),
          if (k - j) % 2 = 1 then (2 * (k : ℝ) + 1) else 0) +
        (2 * (R + 1 : ℝ) + 1) * (if (R + 1 - j) % 2 = 1 then (2 * (j : ℝ) + 1) else 0) :=
      fun j hj ↦ by
        rw [Finset.sum_Ico_succ_top (by have := Finset.mem_range.mp hj; omega)]
        split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]; have hnew : (∑ j ∈ Finset.range R,
          (2 * (R + 1 : ℝ) + 1) * (if (R + 1 - j) % 2 = 1 then (2 * (j : ℝ) + 1) else 0)) +
        (2 * (R : ℝ) + 1) * (2 * ((R + 1 : ℕ) : ℝ) + 1) =
        (2 * (R + 1 : ℝ) + 1) * ∑ j ∈ Finset.range (R + 1),
          (if (R + 1 - j) % 2 = 1 then (2 * (j : ℝ) + 1) else 0) := by
      rw [Finset.sum_range_succ, ← Finset.mul_sum, mul_add, ite_eq_left (by omega)]; push_cast; ring
    have hnatR : 2 * (∑ j ∈ Finset.range (R + 1),
        (if (R + 1 - j) % 2 = 1 then (2 * (j : ℝ) + 1) else 0)) = (R + 1 : ℝ) * (R + 2 : ℝ) := by
      have h := congr_arg (Nat.cast (R := ℝ)) (two_mul_sum_odd_gap_nat R); push_cast at h
      exact (congr_arg (2 * ·) (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp)).trans h
    rw [add_assoc, hnew, mul_add, ih]; push_cast
    linear_combination 2 * (2 * (R : ℝ) + 3) * hnatR
/-- **Legendre $L^2$ Markov inequality**: every real polynomial $q$ of degree at most $R$ satisfies
$\int_{-1}^1 q'(t)^2\,dt \le \frac{R(R+1)^2(R+2)}{4} \int_{-1}^1 q(t)^2\,dt$. -/
theorem integral_derivative_sq_le_of_degree_le {q : ℝ[X]} {R : ℕ} (hq : q.degree ≤ R) :
    ∫ t in (-1 : ℝ)..1, (q.derivative.eval t) ^ 2 ≤
      ((R : ℝ) * (R + 1 : ℝ) ^ 2 * (R + 2 : ℝ) / 4) * ∫ t in (-1 : ℝ)..1, (q.eval t) ^ 2 := by
  obtain ⟨β, rfl⟩ := exists_eq_sum_legendre
    (lt_of_le_of_lt hq (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self R)))
  let γ : ℕ → ℝ := fun j ↦
    (2 * (j : ℝ) + 1) * ∑ k ∈ Finset.Ico (j + 1) (R + 1), if (k - j) % 2 = 1 then β k else 0
  have hderiv : derivative (∑ k ∈ Finset.range (R + 1), C (β k) * legendre k) =
      ∑ j ∈ Finset.range R, C (γ j) * legendre j := by
    rw [derivative_sum]; simp_rw [derivative_C_mul, derivative_legendre_eq_sum, Finset.mul_sum]
    have hswap : ∑ k ∈ Finset.range (R + 1), ∑ j ∈ Finset.range k,
        C (β k) * (if (k - j) % 2 = 1 then C (2 * (j : ℝ) + 1) * legendre j else 0) =
        ∑ k ∈ Finset.range (R + 1), ∑ j ∈ Finset.range R,
          if j < k ∧ (k - j) % 2 = 1 then C (β k * (2 * (j : ℝ) + 1)) * legendre j else 0 :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [← Finset.sum_subset (Finset.range_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
          (fun j _ hj ↦ by simp [show ¬ j < k from fun h ↦ hj (Finset.mem_range.mpr h)])]
        exact Finset.sum_congr rfl fun j hj ↦ by
          by_cases hp : (k - j) % 2 = 1 <;> simp [Finset.mem_range.mp hj, hp, mul_assoc]
    rw [hswap, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [γ]; rw [map_mul, map_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
        (fun k hk hkIco ↦ by
          simp [show ¬ j < k from fun h ↦ hkIco (Finset.mem_Ico.mpr ⟨h, Finset.mem_range.mp hk⟩)])]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hjk : j < k := Nat.lt_of_succ_le (Finset.mem_Ico.mp hk).1; by_cases hp : (k - j) % 2 = 1
      · rw [ite_eq_left ⟨hjk, hp⟩, ite_eq_left hp, map_mul]; ring
      · simp [hp]
  rw [hderiv, integral_sum_legendre_sq, integral_sum_legendre_sq]
  let I : ℝ := ∑ k ∈ Finset.range (R + 1), (β k) ^ 2 * (2 / (2 * (k : ℝ) + 1))
  have hterm : ∀ j ∈ Finset.range R, (γ j) ^ 2 * (2 / (2 * (j : ℝ) + 1)) ≤
      (2 * (j : ℝ) + 1) * (∑ k ∈ Finset.Ico (j + 1) (R + 1),
        if (k - j) % 2 = 1 then (2 * (k : ℝ) + 1) else 0) * I := fun j _ ↦ by
    have hj_pos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico (j + 1) (R + 1))
      (fun k ↦ (if (k - j) % 2 = 1 then β k else 0) * Real.sqrt (2 / (2 * (k : ℝ) + 1)))
      (fun k ↦ (if (k - j) % 2 = 1 then (1 : ℝ) else 0) * Real.sqrt ((2 * (k : ℝ) + 1) / 2))
    have hlhs : ∑ k ∈ Finset.Ico (j + 1) (R + 1),
        ((if (k - j) % 2 = 1 then β k else 0) * Real.sqrt (2 / (2 * (k : ℝ) + 1))) *
          ((if (k - j) % 2 = 1 then (1 : ℝ) else 0) * Real.sqrt ((2 * (k : ℝ) + 1) / 2)) =
        ∑ k ∈ Finset.Ico (j + 1) (R + 1), if (k - j) % 2 = 1 then β k else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        split_ifs
        · have hk : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
          rw [one_mul, mul_assoc, ← Real.sqrt_mul (by positivity),
            show 2 / (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) / 2) = 1 by field_simp [hk.ne'],
            Real.sqrt_one, mul_one]
        · simp
    have hB : ∑ k ∈ Finset.Ico (j + 1) (R + 1),
        ((if (k - j) % 2 = 1 then (1 : ℝ) else 0) * Real.sqrt ((2 * (k : ℝ) + 1) / 2)) ^ 2 =
        (∑ k ∈ Finset.Ico (j + 1) (R + 1),
          if (k - j) % 2 = 1 then (2 * (k : ℝ) + 1) else 0) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; split_ifs <;> simp
    have hA_le : ∑ k ∈ Finset.Ico (j + 1) (R + 1),
        ((if (k - j) % 2 = 1 then β k else 0) * Real.sqrt (2 / (2 * (k : ℝ) + 1))) ^ 2 ≤ I :=
      (Finset.sum_le_sum fun k _ ↦ by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        split_ifs <;> [exact le_rfl; (rw [zero_pow two_ne_zero, zero_mul]; positivity)]).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) (fun _ _ _ ↦ by positivity))
    rw [hlhs, hB] at hcs; have hsq_le := hcs.trans (mul_le_mul_of_nonneg_right hA_le
      (div_nonneg (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity) zero_le_two))
    dsimp only [γ]; rw [mul_pow, show (2 * (j : ℝ) + 1) ^ 2 *
        (∑ k ∈ Finset.Ico (j + 1) (R + 1), if (k - j) % 2 = 1 then β k else 0) ^ 2 *
        (2 / (2 * (j : ℝ) + 1)) = 2 * (2 * (j : ℝ) + 1) *
        (∑ k ∈ Finset.Ico (j + 1) (R + 1), if (k - j) % 2 = 1 then β k else 0) ^ 2 by
      field_simp [hj_pos.ne']]
    exact (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans_eq (by ring)
  exact ((Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm).trans_eq <| by
    rw [← four_mul_double_sum_legendre_markov R]; ring

end LegendreMarkov
end Polynomial

/-! ### Equispaced Chebyshev Vandermonde conditioning (Guido-Kressner-Ricci) -/

namespace Polynomial.Chebyshev
section EquispacedVandermonde
/-- The $i$-th equispaced node $-1 + 2 i / (r - 1)$ on $[-1, 1]$ for `i : Fin r` ($r \ge 2$). -/
noncomputable def equispacedNode (r : ℕ) (i : Fin r) : ℝ := -1 + 2 * (i : ℝ) / ((r : ℝ) - 1)
/-- Explicit formula for `Polynomial.Chebyshev.equispacedNode`. -/
theorem equispacedNode_def (r : ℕ) (i : Fin r) :
    equispacedNode r i = -1 + 2 * (i : ℝ) / ((r : ℝ) - 1) := rfl
/-- For $r \ge 2$, every equispaced node lies in $[-1, 1]$. -/
theorem equispacedNode_mem_Icc {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    equispacedNode r i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hden : 0 < (r : ℝ) - 1 := by have : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr; linarith
  have hi : ((i : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_sub_one_of_lt i.isLt)
  rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hi; rw [equispacedNode_def]
  exact ⟨by linarith [show 0 ≤ 2 * (i : ℝ) / ((r : ℝ) - 1) by positivity],
    by linarith [(div_le_iff₀ hden).mpr (show 2 * (i : ℝ) ≤ 2 * ((r : ℝ) - 1) by linarith)]⟩
/-- Real equispaced Chebyshev Vandermonde matrix $Q_R \in \mathbb{R}^{r \times (R+1)}$. -/
noncomputable def equispacedChebyshevMatrix (r R : ℕ) : Matrix (Fin r) (Fin (R + 1)) ℝ :=
  Matrix.of fun (i : Fin r) (j : Fin (R + 1)) ↦ (T ℝ j).eval (equispacedNode r i)
/-- Explicit entry formula for `Polynomial.Chebyshev.equispacedChebyshevMatrix`. -/
theorem equispacedChebyshevMatrix_def (r R : ℕ) : equispacedChebyshevMatrix r R =
    Matrix.of fun (i : Fin r) (j : Fin (R + 1)) ↦ (T ℝ j).eval (equispacedNode r i) := rfl
@[simp, grind =] theorem equispacedChebyshevMatrix_apply (r R : ℕ) (i : Fin r) (j : Fin (R + 1)) :
    equispacedChebyshevMatrix r R i j = (T ℝ j).eval (equispacedNode r i) := rfl
/-- Complex equispaced Chebyshev Vandermonde matrix $Q_R \in \mathbb{C}^{r \times (R+1)}$. -/
noncomputable def equispacedChebyshevMatrixComplex (r R : ℕ) : Matrix (Fin r) (Fin (R + 1)) ℂ :=
  Matrix.of fun (i : Fin r) (j : Fin (R + 1)) ↦ (T ℂ j).eval (equispacedNode r i : ℂ)
/-- Explicit entry formula for `Polynomial.Chebyshev.equispacedChebyshevMatrixComplex`. -/
theorem equispacedChebyshevMatrixComplex_def (r R : ℕ) : equispacedChebyshevMatrixComplex r R =
    Matrix.of fun (i : Fin r) (j : Fin (R + 1)) ↦ (T ℂ j).eval (equispacedNode r i : ℂ) := rfl
@[simp, grind =] theorem equispacedChebyshevMatrixComplex_apply (r R : ℕ) (i : Fin r)
    (j : Fin (R + 1)) :
    equispacedChebyshevMatrixComplex r R i j = (T ℂ j).eval (equispacedNode r i : ℂ) := rfl
private lemma integral_nonneg_subinterval_le {f : ℝ → ℝ} {a b u v : ℝ} (hau : a ≤ u) (huv : u ≤ v)
    (hvb : v ≤ b) (hf : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hint : ∀ s t, a ≤ s → s ≤ t → t ≤ b → IntervalIntegrable f MeasureTheory.volume s t) :
    ∫ x in u..v, f x ≤ ∫ x in a..b, f x := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hint a u le_rfl hau (huv.trans hvb)) (hint u v hau huv hvb)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hint a v le_rfl (hau.trans huv) hvb) (hint v b (hau.trans huv) hvb le_rfl)
  have hn1 : 0 ≤ ∫ x in a..u, f x := intervalIntegral.integral_nonneg hau fun x hx ↦
    hf x ⟨hx.1, hx.2.trans (huv.trans hvb)⟩
  have hn2 : 0 ≤ ∫ x in v..b, f x := intervalIntegral.integral_nonneg hvb fun x hx ↦
    hf x ⟨(hau.trans huv).trans hx.1, hx.2⟩
  linarith
private lemma integral_sqrt_one_sub_sq_inv_Icc {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∫ x in c..1, Real.sqrt (1 - x ^ 2)⁻¹ = Real.arccos c := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)⁻¹) MeasureTheory.volume c 1 :=
    intervalIntegrable_sqrt_one_sub_sq_inv.mono_set <| by
      rw [Set.uIcc_of_le hc1.le, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc (by linarith) le_rfl
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc1.le
    Real.continuous_arccos.neg.continuousOn (fun x hx ↦
      ((Real.hasDerivAt_arccos (by linarith [hx.1]) hx.2.ne).neg).congr_deriv
        (by rw [neg_neg, one_div, Real.sqrt_inv])) hint
  simp only [Pi.neg_apply, Real.arccos_one] at hftc; linarith
private lemma arccos_one_sub_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    Real.arccos (1 - η) ≤ (Real.pi / 2) * Real.sqrt (2 * η) := by
  set θ : ℝ := Real.arccos (1 - η); have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθpi : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (by linarith)
  have hsin_sq : Real.sin (θ / 2) ^ 2 = η / 2 := by
    have hdouble := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, Real.cos_arccos (by linarith) (by linarith)] at hdouble
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin_eq : Real.sin (θ / 2) = Real.sqrt (η / 2) := by
    rw [← hsin_sq, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [Real.pi_pos]))]
  have hjordan : 2 / Real.pi * (θ / 2) ≤ Real.sqrt (η / 2) :=
    hsin_eq ▸ Real.mul_le_sin (by linarith) (by linarith [Real.pi_pos])
  have hsqrt : Real.sqrt (2 * η) = 2 * Real.sqrt (η / 2) := by
    rw [show 2 * η = 4 * (η / 2) by ring, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have h2 : θ ≤ Real.sqrt (η / 2) * Real.pi := (div_le_iff₀ Real.pi_pos).mp <| by
    have : 2 / Real.pi * (θ / 2) = θ / Real.pi := by field_simp [Real.pi_pos.ne']
    linarith
  rw [hsqrt]; linarith
private lemma degree_sum_C_mul_T_le (R : ℕ) (a : Fin (R + 1) → ℝ) :
    (∑ j : Fin (R + 1), Polynomial.C (a j) * T ℝ j).degree ≤ R :=
  (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦
    (Polynomial.degree_mul_le _ _).trans <| by
      grw [Polynomial.degree_C_le, zero_add, degree_T, Int.natAbs_natCast]
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp j.isLt))
/-- **Chebyshev coefficient $L^2$ control**: $\sum_{j=0}^R a_j^2 \le 2(R + 1) \int_{-1}^1 q^2$. -/
theorem sum_sq_le_mul_integral_sq (R : ℕ) (a : Fin (R + 1) → ℝ) :
    ∑ j : Fin (R + 1), (a j) ^ 2 ≤ 2 * (R + 1 : ℝ) * ∫ x in (-1 : ℝ)..1,
      ((∑ j : Fin (R + 1), Polynomial.C (a j) * T ℝ j).eval x) ^ 2 := by
  let q : ℝ[X] := ∑ j : Fin (R + 1), Polynomial.C (a j) * T ℝ j
  have hq_deg : q.degree ≤ R := degree_sum_C_mul_T_le R a
  have hpars : (Real.pi / 2) * ∑ j : Fin (R + 1), (a j) ^ 2 ≤
      ∫ x in (-1 : ℝ)..1, (q.eval x) ^ 2 * Real.sqrt (1 - x ^ 2)⁻¹ := by
    rw [← integral_measureT]
    have hexp : ∀ x : ℝ, (q.eval x) ^ 2 = ∑ j : Fin (R + 1), ∑ k : Fin (R + 1),
        (a j * a k) * ((T ℝ j).eval x * (T ℝ k).eval x) := fun x ↦ by
      dsimp only [q]; rw [Polynomial.eval_finsetSum, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
          simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring
    simp_rw [hexp]
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_measureT (by fun_prop)]
    have hdiag : ∀ j : Fin (R + 1),
        ∫ x, (∑ k : Fin (R + 1), (a j * a k) * ((T ℝ j).eval x * (T ℝ k).eval x)) ∂measureT =
          (a j) ^ 2 * (if (j : ℕ) = 0 then Real.pi else Real.pi / 2) := fun j ↦ by
      rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ integrable_measureT (by fun_prop),
        Finset.sum_eq_single j (fun k _ hkj ↦ by
            rw [MeasureTheory.integral_const_mul,
              integral_eval_T_real_mul_eval_T_real_measureT_of_ne (Fin.val_ne_of_ne hkj.symm),
              mul_zero]) (fun h ↦ absurd (Finset.mem_univ j) h),
        MeasureTheory.integral_const_mul, ← sq]
      split_ifs with hj0
      · rw [hj0, Nat.cast_zero, integral_eval_T_real_mul_self_measureT_zero]
      · rw [integral_T_real_mul_self_measureT_of_ne_zero hj0]
    simp_rw [hdiag]; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ by
      split_ifs <;> [nlinarith [sq_nonneg (a j), Real.pi_pos]; linarith]
  let η : ℝ := 1 / (2 * (R + 1 : ℝ) ^ 2); have hR1_pos : (0 : ℝ) < (R + 1 : ℝ) := by positivity
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη_half : η ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ (R + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) R]
    exact (div_le_div_iff₀ (by positivity) two_pos).mpr (by nlinarith)
  have hint_all : IntervalIntegrable (fun x : ℝ ↦ (q.eval x) ^ 2 * Real.sqrt (1 - x ^ 2)⁻¹)
      MeasureTheory.volume (-1) 1 := by
    simpa only [mul_comm] using intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul
      (show ContinuousOn (fun x : ℝ ↦ (q.eval x) ^ 2) (Set.uIcc (-1) 1) by fun_prop)
  have hint_sub : ∀ u v : ℝ, -1 ≤ u → u ≤ v → v ≤ 1 → IntervalIntegrable
      (fun x : ℝ ↦ (q.eval x) ^ 2 * Real.sqrt (1 - x ^ 2)⁻¹) MeasureTheory.volume u v :=
    fun u v hu huv hv ↦ hint_all.mono_set <| by
      rw [Set.uIcc_of_le huv, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc hu hv
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_sub (-1) (-(1 - η)) le_rfl (by linarith) (by linarith))
    (hint_sub (-(1 - η)) (1 - η) (by linarith) (by linarith) (by linarith))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_sub (-1) (1 - η) le_rfl (by linarith) (by linarith))
    (hint_sub (1 - η) 1 (by linarith) (by linarith) le_rfl)
  let I : ℝ := ∫ x in (-1 : ℝ)..1, (q.eval x) ^ 2
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hmid : ∫ x in -(1 - η)..(1 - η), (q.eval x) ^ 2 * Real.sqrt (1 - x ^ 2)⁻¹ ≤
      Real.sqrt 2 * (R + 1 : ℝ) * I := by
    have hsub_I : ∫ x in -(1 - η)..(1 - η), (q.eval x) ^ 2 ≤ I :=
      integral_nonneg_subinterval_le (by linarith) (by linarith) (by linarith)
        (fun _ _ ↦ sq_nonneg _) fun s t _ _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable s t
    refine ((intervalIntegral.integral_mono_on (by linarith)
        (hint_sub _ _ (by linarith) (by linarith) (by linarith))
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun x hx ↦ by
        have h1x : η ≤ 1 - x ^ 2 := by have := abs_le.mpr hx; nlinarith [abs_nonneg x, sq_abs x]
        rw [mul_comm (Real.sqrt 2 * (R + 1 : ℝ))]
        exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (inv_anti₀ hη0 h1x)).trans_eq <| by
          dsimp [η]; rw [one_div, inv_inv, Real.sqrt_mul zero_le_two, Real.sqrt_sq hR1_pos.le])
          (sq_nonneg _)).trans_eq (intervalIntegral.integral_const_mul _ _)).trans
      (mul_le_mul_of_nonneg_left hsub_I (by positivity))
  have hedge_sub : ∀ u v : ℝ, -1 ≤ u → u ≤ v → v ≤ 1 →
      ∫ x in u..v, (q.eval x) ^ 2 * Real.sqrt (1 - x ^ 2)⁻¹ ≤
        ((R + 1 : ℝ) ^ 2 / 2 * I) * ∫ x in u..v, Real.sqrt (1 - x ^ 2)⁻¹ := fun u v hu huv hv ↦ by
    have hw : IntervalIntegrable (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)⁻¹) MeasureTheory.volume u v :=
      intervalIntegrable_sqrt_one_sub_sq_inv.mono_set <| by
        rw [Set.uIcc_of_le huv, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Set.Icc_subset_Icc hu hv
    exact (intervalIntegral.integral_mono_on huv (hint_sub u v hu huv hv) (hw.const_mul _)
      fun x hx ↦ mul_le_mul_of_nonneg_right
        (Polynomial.eval_sq_le_integral_sq_of_degree_le hq_deg ⟨hu.trans hx.1, hx.2.trans hv⟩)
        (Real.sqrt_nonneg _)).trans_eq (intervalIntegral.integral_const_mul _ _)
  have hright := (hedge_sub (1 - η) 1 (by linarith) (by linarith) le_rfl).trans_eq <| by
    rw [integral_sqrt_one_sub_sq_inv_Icc (by linarith) (by linarith)]
  have hleft := (hedge_sub (-1) (-(1 - η)) le_rfl (by linarith) (by linarith)).trans_eq <| by
    have h := intervalIntegral.integral_comp_neg
      (f := fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)⁻¹) (a := 1 - η) (b := 1)
    simp only [neg_sq] at h; rw [← h, integral_sqrt_one_sub_sq_inv_Icc (by linarith) (by linarith)]
  have harc : Real.arccos (1 - η) ≤ Real.pi / (2 * (R + 1 : ℝ)) := by
    have h1 := arccos_one_sub_le hη0 (by linarith); rw [show Real.sqrt (2 * η) = 1 / (R + 1 : ℝ) by
      dsimp [η]; rw [show 2 * (1 / (2 * (R + 1 : ℝ) ^ 2)) = (1 / (R + 1 : ℝ)) ^ 2 by
        field_simp [hR1_pos.ne'], Real.sqrt_sq (by positivity)]] at h1
    linarith [show (Real.pi / 2) * (1 / (R + 1 : ℝ)) = Real.pi / (2 * (R + 1 : ℝ)) by
      field_simp [hR1_pos.ne']]
  have hedge : 2 * (((R + 1 : ℝ) ^ 2 / 2 * I) * Real.arccos (1 - η)) ≤
      (Real.pi / 2) * (R + 1 : ℝ) * I :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left harc (by positivity))
      zero_le_two).trans_eq (by field_simp [hR1_pos.ne'])
  have hsqrt2_lt : Real.sqrt 2 < Real.pi / 2 := by
    have : Real.sqrt 2 ^ 2 < (Real.pi / 2) ^ 2 := by
      rw [Real.sq_sqrt zero_le_two]; nlinarith [Real.pi_gt_three]
    nlinarith [Real.sqrt_nonneg 2, Real.pi_pos]
  nlinarith [Real.pi_pos, show 0 ≤ (R + 1 : ℝ) * I by positivity]
private lemma hasDerivAt_eval_sq (q : ℝ[X]) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (q.eval x) ^ 2) (2 * (q.eval t * q.derivative.eval t)) t := by
  have h := (q ^ 2).hasDerivAt t
  rwa [show (fun x : ℝ ↦ (q ^ 2).eval x) = fun x : ℝ ↦ (q.eval x) ^ 2 by funext x; simp,
    show (q ^ 2).derivative.eval t = 2 * (q.eval t * q.derivative.eval t) by
      rw [Polynomial.derivative_pow]; simp; ring] at h
private lemma integral_sq_interval_le_endpoint (q : ℝ[X]) {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    ∫ x in a..b, (q.eval x) ^ 2 ≤ (b - a) * (q.eval c) ^ 2 +
      2 * (b - a) * ∫ t in a..b, |q.eval t * q.derivative.eval t| := by
  have hd_int : ∀ u v : ℝ, IntervalIntegrable (fun t : ℝ ↦ 2 * |q.eval t * q.derivative.eval t|)
      MeasureTheory.volume u v := fun u v ↦ (by fun_prop : Continuous _).intervalIntegrable u v
  have hsub_le : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      ∫ t in u..v, 2 * |q.eval t * q.derivative.eval t| ≤
        2 * ∫ t in a..b, |q.eval t * q.derivative.eval t| := fun {u v} hau huv hvb ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_nonneg_subinterval_le hau huv hvb (fun _ _ ↦ by positivity) fun s t _ _ _ ↦
      hd_int s t
  have hpt : ∀ x ∈ Set.Icc a b, (q.eval x) ^ 2 ≤ (q.eval c) ^ 2 +
      2 * ∫ t in a..b, |q.eval t * q.derivative.eval t| := fun x hx ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c) (b := x)
      (fun t _ ↦ hasDerivAt_eval_sq q t) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rcases le_total c x with hcx | hxc
    · have h1 := intervalIntegral.integral_mono_on hcx
        ((by fun_prop : Continuous _).intervalIntegrable _ _) (hd_int c x)
        fun t _ ↦ mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
      linarith [hsub_le hac hcx hx.2]
    · have h1 : ∫ t in c..x, 2 * (q.eval t * q.derivative.eval t) ≤
          ∫ t in x..c, 2 * |q.eval t * q.derivative.eval t| := by
        rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_mono_on hxc
          ((by fun_prop : Continuous _).intervalIntegrable _ _) (hd_int x c)
          fun t _ ↦ by linarith [neg_le_abs (q.eval t * q.derivative.eval t)]
      linarith [hsub_le hx.1 hxc hcb]
  have hmono := intervalIntegral.integral_mono_on (hac.trans hcb)
    ((by fun_prop : Continuous _).intervalIntegrable a b)
    (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
private lemma integral_sq_le_riemann_sum_add_deriv (q : ℝ[X]) {r : ℕ} (hr : 2 ≤ r) :
    let h : ℝ := 2 / ((r : ℝ) - 1)
    ∫ x in (-1 : ℝ)..1, (q.eval x) ^ 2 ≤ h * (∑ i : Fin r, (q.eval (equispacedNode r i)) ^ 2) +
      h * ∫ t in (-1 : ℝ)..1, |q.eval t * q.derivative.eval t| := by
  intro h
  have hden : 0 < (r : ℝ) - 1 := by have : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr; linarith
  have hh_pos : 0 < h := div_pos two_pos hden; let xpt : ℕ → ℝ := fun k ↦ -1 + (k : ℝ) * h
  have hx0 : xpt 0 = -1 := by simp [xpt]
  have hxr : xpt (r - 1) = 1 := by
    dsimp only [xpt, h]; rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    field_simp [hden.ne']; ring
  have hq_int : ∀ u v : ℝ, IntervalIntegrable (fun x : ℝ ↦ (q.eval x) ^ 2)
      MeasureTheory.volume u v := fun u v ↦ (by fun_prop : Continuous _).intervalIntegrable u v
  have hd_int : ∀ u v : ℝ, IntervalIntegrable (fun t : ℝ ↦ |q.eval t * q.derivative.eval t|)
      MeasureTheory.volume u v := fun u v ↦ (by fun_prop : Continuous _).intervalIntegrable u v
  have hpanel : ∀ k : ℕ, ∫ x in xpt k..xpt (k + 1), (q.eval x) ^ 2 ≤
      (h / 2) * ((q.eval (xpt k)) ^ 2 + (q.eval (xpt (k + 1))) ^ 2) +
        h * ∫ t in xpt k..xpt (k + 1), |q.eval t * q.derivative.eval t| := fun k ↦ by
    let mid : ℝ := xpt k + h / 2
    have hL := integral_sq_interval_le_endpoint q (a := xpt k) (b := mid) (c := xpt k)
      le_rfl (by dsimp [mid]; linarith)
    have hR := integral_sq_interval_le_endpoint q (a := mid) (b := xpt (k + 1)) (c := xpt (k + 1))
      (by dsimp [mid, xpt]; push_cast; linarith) le_rfl
    rw [show mid - xpt k = h / 2 by dsimp [mid]; ring, show 2 * (h / 2) = h by ring] at hL
    rw [show xpt (k + 1) - mid = h / 2 by dsimp [mid, xpt]; push_cast; ring,
      show 2 * (h / 2) = h by ring] at hR
    have hsq := intervalIntegral.integral_add_adjacent_intervals
      (hq_int (xpt k) mid) (hq_int mid (xpt (k + 1)))
    have hsd := intervalIntegral.integral_add_adjacent_intervals
      (hd_int (xpt k) mid) (hd_int mid (xpt (k + 1)))
    rw [← hsq, ← hsd, mul_add h, mul_add (h / 2)]; linarith
  have htele_q : ∑ k ∈ Finset.range (r - 1), ∫ x in xpt k..xpt (k + 1), (q.eval x) ^ 2 =
      ∫ x in (-1 : ℝ)..1, (q.eval x) ^ 2 := hx0 ▸ hxr ▸
    intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      fun _ _ ↦ hq_int _ _
  have htele_d : ∑ k ∈ Finset.range (r - 1),
      ∫ t in xpt k..xpt (k + 1), |q.eval t * q.derivative.eval t| =
      ∫ t in (-1 : ℝ)..1, |q.eval t * q.derivative.eval t| := hx0 ▸ hxr ▸
    intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      fun _ _ ↦ hd_int _ _
  have hsum_eq : ∑ i : Fin r, (q.eval (equispacedNode r i)) ^ 2 =
      ∑ k ∈ Finset.range r, (q.eval (xpt k)) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (q.eval (xpt k)) ^ 2)]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 2; dsimp only [xpt, h, equispacedNode]; ring
  have hsum_pts : ∑ k ∈ Finset.range (r - 1), ((q.eval (xpt k)) ^ 2 + (q.eval (xpt (k + 1))) ^ 2) ≤
      2 * ∑ i : Fin r, (q.eval (equispacedNode r i)) ^ 2 := by
    rw [Finset.sum_add_distrib, hsum_eq]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : r - 1 ≤ r))
      (fun k _ _ ↦ sq_nonneg (q.eval (xpt k)))
    have hshift : ∑ k ∈ Finset.range (r - 1), (q.eval (xpt (k + 1))) ^ 2 + (q.eval (xpt 0)) ^ 2 =
        ∑ k ∈ Finset.range r, (q.eval (xpt k)) ^ 2 := by
      conv_rhs => rw [show r = (r - 1) + 1 by omega, Finset.sum_range_succ']
    linarith [sq_nonneg (q.eval (xpt 0))]
  have hsum_all := Finset.sum_le_sum (s := Finset.range (r - 1)) fun k _ ↦ hpanel k
  rw [htele_q, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htele_d] at hsum_all
  linarith [(mul_le_mul_of_nonneg_left hsum_pts (by positivity)).trans_eq (by ring :
    (h / 2) * (2 * ∑ i : Fin r, (q.eval (equispacedNode r i)) ^ 2) =
      h * ∑ i : Fin r, (q.eval (equispacedNode r i)) ^ 2)]
/-- **Guido-Kressner-Ricci equispaced Chebyshev conditioning inequality (real form)**. -/
theorem sum_sq_le_equispaced_chebyshev_sum_sq_real {r R : ℕ} (hr : 2 ≤ r)
    (hR : (R : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt ((r : ℝ) - 1)) (a : Fin (R + 1) → ℝ) :
    ∑ j : Fin (R + 1), (a j) ^ 2 ≤ (125 / 2 : ℝ) * ((2 * (R : ℝ) + 1) / ((r : ℝ) - 1)) *
      ∑ i : Fin r, (∑ j : Fin (R + 1), (T ℝ j).eval (equispacedNode r i) * a j) ^ 2 := by
  have hden : 0 < (r : ℝ) - 1 := by have : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr; linarith
  rcases eq_or_ne R 0 with rfl | hR0
  · have hcoeff : 1 ≤ (125 / 2 : ℝ) * ((2 * ((0 : ℕ) : ℝ) + 1) / ((r : ℝ) - 1)) * (r : ℝ) := by
      rw [Nat.cast_zero, mul_zero, zero_add,
        show (125 / 2 : ℝ) * (1 / ((r : ℝ) - 1)) * (r : ℝ) =
          125 * (r : ℝ) / (2 * ((r : ℝ) - 1)) by field_simp [hden.ne'],
        one_le_div (by positivity)]; linarith
    simp only [Nat.reduceAdd, Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, T_zero,
      Polynomial.eval_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; nlinarith [sq_nonneg (a 0)]
  · have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hR0)
    let q : ℝ[X] := ∑ j : Fin (R + 1), Polynomial.C (a j) * T ℝ j
    have hq_deg : q.degree ≤ R := degree_sum_C_mul_T_le R a
    have hq_eval : ∀ i : Fin r, q.eval (equispacedNode r i) =
        ∑ j : Fin (R + 1), (T ℝ j).eval (equispacedNode r i) * a j := fun i ↦ by
      dsimp only [q]; rw [Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    let I : ℝ := ∫ x in (-1 : ℝ)..1, (q.eval x) ^ 2
    let S : ℝ := ∑ i : Fin r, (∑ j : Fin (R + 1), (T ℝ j).eval (equispacedNode r i) * a j) ^ 2
    have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    let h : ℝ := 2 / ((r : ℝ) - 1)
    let α : ℝ := Real.sqrt ((R : ℝ) * (R + 1 : ℝ) ^ 2 * (R + 2 : ℝ) / 4)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
    have hα_sq : α ^ 2 = (R : ℝ) * (R + 1 : ℝ) ^ 2 * (R + 2 : ℝ) / 4 := Real.sq_sqrt (by positivity)
    have hamgm : ∫ t in (-1 : ℝ)..1, |q.eval t * q.derivative.eval t| ≤ α * I := by
      have hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |q.eval t * q.derivative.eval t| ≤
          (α / 2) * (q.eval t) ^ 2 + (1 / (2 * α)) * (q.derivative.eval t) ^ 2 := fun t _ ↦ by
        have h1 : 2 * α * |q.eval t * q.derivative.eval t| ≤
            α ^ 2 * (q.eval t) ^ 2 + (q.derivative.eval t) ^ 2 := by
          rw [abs_mul, ← sq_abs (q.eval t), ← sq_abs (q.derivative.eval t)]
          nlinarith [sq_nonneg (α * |q.eval t| - |q.derivative.eval t|)]
        rw [show (α / 2) * (q.eval t) ^ 2 + (1 / (2 * α)) * (q.derivative.eval t) ^ 2 =
          (α ^ 2 * (q.eval t) ^ 2 + (q.derivative.eval t) ^ 2) / (2 * α) by field_simp [hα_pos.ne']]
        exact (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
        (by norm_num : (-1 : ℝ) ≤ 1)
        ((by fun_prop : Continuous fun t ↦ |q.eval t * q.derivative.eval t|).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t ↦
          (α / 2) * (q.eval t) ^ 2 + (1 / (2 * α)) * (q.derivative.eval t) ^ 2).intervalIntegrable
            _ _) hpt
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t ↦ (α / 2) * (q.eval t) ^ 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t ↦
          (1 / (2 * α)) * (q.derivative.eval t) ^ 2).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      have hmarkov := Polynomial.integral_derivative_sq_le_of_degree_le hq_deg
      rw [← hα_sq] at hmarkov
      linarith [mul_le_mul_of_nonneg_left hmarkov (show 0 ≤ 1 / (2 * α) by positivity),
        show (α / 2) * I + (1 / (2 * α)) * (α ^ 2 * I) = α * I by field_simp [hα_pos.ne']; ring]
    have hh_le : h ≤ 1 / (2 * (R : ℝ) ^ 2) := by
      have hsq1 := pow_le_pow_left₀ (by positivity) hR 2; rw [mul_pow, Real.sq_sqrt hden.le] at hsq1
      exact (div_le_div_iff₀ hden (by positivity)).mpr (by linarith)
    have hhα : h * α ≤ Real.sqrt 3 / 2 := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, hα_sq, div_pow (Real.sqrt 3) 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hpoly : (R : ℝ) * (R + 1 : ℝ) ^ 2 * (R + 2 : ℝ) ≤ 12 * (R : ℝ) ^ 4 := by
        have : 0 ≤ (R : ℝ) * ((R : ℝ) - 1) * (11 * (R : ℝ) ^ 2 + 7 * (R : ℝ) + 2) :=
          mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
        linarith [show 12 * (R : ℝ) ^ 4 - (R : ℝ) * (R + 1 : ℝ) ^ 2 * (R + 2 : ℝ) =
          (R : ℝ) * ((R : ℝ) - 1) * (11 * (R : ℝ) ^ 2 + 7 * (R : ℝ) + 2) by ring]
      exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hh_le 2)
        (div_le_div_of_nonneg_right hpoly (by norm_num)) (by positivity) (by positivity)).trans_eq
        (by field_simp [show (R : ℝ) ≠ 0 by positivity]; ring)
    have hriem := integral_sq_le_riemann_sum_add_deriv q hr; simp_rw [hq_eval] at hriem
    have hI_le1 : (1 - Real.sqrt 3 / 2) * I ≤ h * S := by
      have h1 : h * ∫ t in (-1 : ℝ)..1, |q.eval t * q.derivative.eval t| ≤ (Real.sqrt 3 / 2) * I :=
        (mul_le_mul_of_nonneg_left hamgm (by positivity)).trans <|
          (by ring : h * (α * I) = (h * α) * I).trans_le (mul_le_mul_of_nonneg_right hhα hI_nn)
      dsimp only [I, S, h] at h1 hriem ⊢; linarith
    have hgap : (2 : ℝ) / 15 < 1 - Real.sqrt 3 / 2 := by
      have : Real.sqrt 3 < 26 / 15 := (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp <| by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      linarith
    have hI_le : I ≤ (15 / ((r : ℝ) - 1)) * S := by
      have h1 : (2 / 15 : ℝ) * I ≤ 2 / ((r : ℝ) - 1) * S := by dsimp only [h] at hI_le1; nlinarith
      linarith [show (15 / 2 : ℝ) * (2 / ((r : ℝ) - 1) * S) = (15 / ((r : ℝ) - 1)) * S by ring]
    have hcomb : 2 * (R + 1 : ℝ) * (15 / ((r : ℝ) - 1)) ≤
        (125 / 2 : ℝ) * ((2 * (R : ℝ) + 1) / ((r : ℝ) - 1)) := by
      rw [show 2 * (R + 1 : ℝ) * (15 / ((r : ℝ) - 1)) = (30 * (R + 1 : ℝ)) / ((r : ℝ) - 1) by ring,
        show (125 / 2 : ℝ) * ((2 * (R : ℝ) + 1) / ((r : ℝ) - 1)) =
          ((125 / 2 : ℝ) * (2 * (R : ℝ) + 1)) / ((r : ℝ) - 1) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    exact (((sum_sq_le_mul_integral_sq R a).trans (mul_le_mul_of_nonneg_left hI_le
      (by positivity))).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right hcomb hS_nn)
/-- **Guido-Kressner-Ricci equispaced Chebyshev conditioning inequality (complex form)**. -/
theorem sum_sq_le_equispaced_chebyshev_sum_sq_complex {r R : ℕ} (hr : 2 ≤ r)
    (hR : (R : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt ((r : ℝ) - 1)) (a : Fin (R + 1) → ℂ) :
    ∑ j : Fin (R + 1), ‖a j‖ ^ 2 ≤ (125 / 2 : ℝ) * ((2 * (R : ℝ) + 1) / ((r : ℝ) - 1)) *
      ∑ i : Fin r, ‖∑ j : Fin (R + 1), (T ℂ j).eval (equispacedNode r i : ℂ) * a j‖ ^ 2 := by
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [show ∑ j : Fin (R + 1), ‖a j‖ ^ 2 =
        (∑ j : Fin (R + 1), (a j).re ^ 2) + ∑ j : Fin (R + 1), (a j).im ^ 2 by
      simp_rw [hnorm_sq, Finset.sum_add_distrib],
    show ∑ i : Fin r, ‖∑ j : Fin (R + 1), (T ℂ j).eval (equispacedNode r i : ℂ) * a j‖ ^ 2 =
        (∑ i : Fin r, (∑ j : Fin (R + 1), (T ℝ j).eval (equispacedNode r i) * (a j).re) ^ 2) +
        ∑ i : Fin r, (∑ j : Fin (R + 1), (T ℝ j).eval (equispacedNode r i) * (a j).im) ^ 2 by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hnorm_sq, Complex.re_sum, Complex.im_sum]
      have hre_j : ∀ j : Fin (R + 1), ((T ℂ j).eval (equispacedNode r i : ℂ) * a j).re =
          (T ℝ j).eval (equispacedNode r i) * (a j).re := fun j ↦ by
        rw [← complex_ofReal_eval_T (equispacedNode r i) (j : ℕ), Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have him_j : ∀ j : Fin (R + 1), ((T ℂ j).eval (equispacedNode r i : ℂ) * a j).im =
          (T ℝ j).eval (equispacedNode r i) * (a j).im := fun j ↦ by
        rw [← complex_ofReal_eval_T (equispacedNode r i) (j : ℕ), Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      simp_rw [hre_j, him_j],
    mul_add]
  exact add_le_add (sum_sq_le_equispaced_chebyshev_sum_sq_real hr hR fun j ↦ (a j).re)
    (sum_sq_le_equispaced_chebyshev_sum_sq_real hr hR fun j ↦ (a j).im)
private lemma singularValues_ge_of_norm_sq_bound {𝕜 : Type*} [RCLike 𝕜] {r R : ℕ}
    (Q : Matrix (Fin r) (Fin (R + 1)) 𝕜) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ x : EuclideanSpace 𝕜 (Fin (R + 1)),
      c ^ 2 * ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin Q x‖ ^ 2) :
    c ≤ (Matrix.toEuclideanLin Q).singularValues R := by
  let L := Matrix.toEuclideanLin Q
  let idx : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin (R + 1)))) := ⟨R, by simp⟩
  have hsq := hbound (L.rightSingularBasis idx)
  rw [L.rightSingularBasis.orthonormal.1 idx, one_pow, mul_one,
    L.norm_apply_rightSingularBasis idx] at hsq
  exact (sq_le_sq₀ hc (L.singularValues_nonneg R)).mp hsq
private lemma equispaced_lower_const_sq {r R : ℕ} (hr : 2 ≤ r) :
    (Real.sqrt (2 * ((r : ℝ) - 1)) / (5 * Real.sqrt 5 * Real.sqrt (2 * (R : ℝ) + 1))) ^ 2 =
      ((125 / 2 : ℝ) * ((2 * (R : ℝ) + 1) / ((r : ℝ) - 1)))⁻¹ := by
  have hden : 0 < (r : ℝ) - 1 := by have : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr; linarith
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sq_sqrt (by positivity)]
  field_simp [hden.ne', show (2 * (R : ℝ) + 1) ≠ 0 by positivity]; ring
/-- **Guido-Kressner-Ricci singular-value lower bound (real matrix)**. -/
theorem singularValues_equispacedChebyshevMatrix_ge {r R : ℕ} (hr : 2 ≤ r)
    (hR : (R : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt ((r : ℝ) - 1)) :
    Real.sqrt (2 * ((r : ℝ) - 1)) / (5 * Real.sqrt 5 * Real.sqrt (2 * (R : ℝ) + 1)) ≤
      (Matrix.toEuclideanLin (equispacedChebyshevMatrix r R)).singularValues R := by
  have hden : 0 < (r : ℝ) - 1 := by have : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr; linarith
  refine singularValues_ge_of_norm_sq_bound _ (by positivity) fun x ↦ ?_
  rw [equispaced_lower_const_sq hr,
    show ‖x‖ ^ 2 = ∑ j : Fin (R + 1), (x.ofLp j) ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by simp,
    show ‖Matrix.toEuclideanLin (equispacedChebyshevMatrix r R) x‖ ^ 2 =
        ∑ i : Fin r, (∑ j : Fin (R + 1), (T ℝ j).eval (equispacedNode r i) * x.ofLp j) ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
  exact (inv_mul_le_iff₀ (by positivity)).mpr
    (sum_sq_le_equispaced_chebyshev_sum_sq_real hr hR fun j ↦ x.ofLp j)
/-- **Guido-Kressner-Ricci singular-value lower bound (complex matrix)**. -/
theorem singularValues_equispacedChebyshevMatrixComplex_ge {r R : ℕ} (hr : 2 ≤ r)
    (hR : (R : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt ((r : ℝ) - 1)) :
    Real.sqrt (2 * ((r : ℝ) - 1)) / (5 * Real.sqrt 5 * Real.sqrt (2 * (R : ℝ) + 1)) ≤
      (Matrix.toEuclideanLin (equispacedChebyshevMatrixComplex r R)).singularValues R := by
  have hden : 0 < (r : ℝ) - 1 := by have : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr; linarith
  refine singularValues_ge_of_norm_sq_bound _ (by positivity) fun x ↦ ?_
  rw [equispaced_lower_const_sq hr, EuclideanSpace.norm_sq_eq,
    show ‖Matrix.toEuclideanLin (equispacedChebyshevMatrixComplex r R) x‖ ^ 2 =
        ∑ i : Fin r, ‖∑ j : Fin (R + 1), (T ℂ j).eval (equispacedNode r i : ℂ) * x.ofLp j‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
  exact (inv_mul_le_iff₀ (by positivity)).mpr
    (sum_sq_le_equispaced_chebyshev_sum_sq_complex hr hR fun j ↦ x.ofLp j)

end EquispacedVandermonde

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses
/-- Positive witness on `EuclideanSpace ℂ (Fin 2)` with $\rho = 2$. -/
theorem exists_vectorChebyshev_decay_witness : ∃ (f : ℂ → EuclideanSpace ℂ (Fin 2)),
      DifferentiableOn ℂ f (Complex.bernsteinEllipse 2) ∧
        (∀ z ∈ Complex.bernsteinEllipse 2, ‖f z‖ ≤ Real.sqrt 2) ∧
        0 < ‖vectorChebyshevCoeff f 0‖ ∧ ‖vectorChebyshevCoeff f 0‖ ≤ Real.sqrt 2 := by
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]; have hv_norm : ‖v‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [v]; norm_num
  have hc0 : vectorChebyshevCoeff (fun _ : ℂ ↦ v) 0 = v := by
    rw [vectorChebyshevCoeff_zero,
      show ((fun _ : ℂ ↦ v) ∘ Complex.joukowsky) = fun z : ℂ ↦ (z - 0) ^ (0 : ℤ) • v by
        ext z; simp, TauCeti.circleLaurentCoeff_sub_zpow_smul v 0 zero_lt_one 0 0]; simp
  exact ⟨fun _ ↦ v, differentiableOn_const v, fun _ _ ↦ hv_norm.le,
    by rw [hc0, hv_norm]; positivity,
    norm_vectorChebyshevCoeff_zero_le (by norm_num : (1 : ℝ) < 2)
      (differentiableOn_const v) (fun _ _ ↦ hv_norm.le)⟩
/-- Positive witness for equispaced Chebyshev Vandermonde conditioning at $r = 5$, $R = 1$. -/
theorem exists_equispaced_conditioning_witness : (1 : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt ((5 : ℝ) - 1) ∧
      0 < (Matrix.toEuclideanLin (equispacedChebyshevMatrix 5 1)).singularValues 1 := by
  have hcond : (1 : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt ((5 : ℝ) - 1) := by
    rw [show (5 : ℝ) - 1 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num
  exact ⟨hcond, lt_of_lt_of_le (by positivity)
    (singularValues_equispacedChebyshevMatrix_ge (r := 5) (R := 1) (by omega)
      (by simpa using hcond))⟩
/-- Negative/aliasing witness: at $r = 2$, $T_2$ aliases to $T_0$ while $T_2(0) \neq T_0(0)$. -/
theorem exists_chebLobattoAlias_disagreement : chebLobattoAlias 2 2 = 0 ∧
      (∀ i : Fin 2, (T ℝ 2).eval (chebLobattoNode 2 i) =
        (T ℝ (chebLobattoAlias 2 2)).eval (chebLobattoNode 2 i)) ∧
      (T ℝ 2).eval 0 ≠ (T ℝ (chebLobattoAlias 2 2)).eval 0 := by
  have hal : chebLobattoAlias 2 2 = 0 := by rw [chebLobattoAlias_def]; decide
  exact ⟨hal, fun i ↦ eval_T_chebLobattoNode_eq_alias (by omega) 2 i,
    by rw [hal]; norm_num [T_two, T_zero]⟩
/-- Negative/exterior-boundary witness: for $\rho = 2$, $p_* = 2 \notin \mathcal{E}_2$ and
$\delta(2, 2) > 1$. -/
theorem exists_exteriorRate_gt_one :
    Complex.bernsteinSemiMajor 2 < 2 ∧ (2 : ℂ) ∉ Complex.bernsteinEllipse 2 ∧
      1 < exteriorRate 2 2 := by
  refine ⟨by rw [Complex.bernsteinSemiMajor_def]; norm_num,
    by rw [Complex.mem_bernsteinEllipse_iff (by norm_num : (1 : ℝ) < 2),
        Complex.bernsteinSemiMajor_def]; norm_num, ?_⟩
  rw [exteriorRate_def]
  have hsq : 0 < Real.sqrt ((2 : ℝ) ^ 2 - 1) := Real.sqrt_pos.mpr (by norm_num)
  exact (one_lt_div two_pos).mpr (by linarith)

end Witnesses
end Polynomial.Chebyshev
