module

public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import PaperLib.Optimization.Control.Riccati.Kleinman
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import TauCeti.Analysis.Complex.Laurent.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.Topology.MetricSpace.EBall

/-!
# Bernstein-Ellipse Off-Diagonal Decay for Banded Matrix Functions and Closed-Form CARE

This module proves exponential off-diagonal entry decay for analytic functions of banded Hermitian
and real symmetric matrices via Chebyshev approximation on Bernstein ellipses, together with the
closed-form symmetric scalar-cost continuous-time algebraic Riccati equation (CARE) solution and
its exact Bernstein-ellipse decay bound:

1. **Closed Bernstein ellipses and complex Chebyshev truncation (`Complex`,
   `Polynomial.Chebyshev`)**: Cartesian characterization and compactness of
   `closure (Complex.bernsteinEllipse χ)` ($\chi > 1$), attainment of
   $M(\chi) = \sup_{z \in \overline{\mathcal{E}_\chi}} \|g(z)\|$, and the degree-$\le k$ polynomial
   `Polynomial.Chebyshev.complexBernsteinChebyshevPartialSum` with uniform error bound
   $2 M \chi^{-k} / (\chi - 1)$ on $[-1, 1]$.
2. **Benzi–Golub off-diagonal decay, diagonalizable bridge, and affine rescaling (`Matrix`)**:
   off-diagonal decay $\|(g(A))_{i, j}\| \le \frac{2 \chi M}{\chi - 1} (\chi^{-1 / p})^{|i - j|}$
   for $(p, p)$-banded Hermitian complex and symmetric real matrices with spectrum in $[-1, 1]$,
   similarity diagonalization bridge for `cfc`, and affine shift `Matrix.affineShiftToUnit`.
3. **Closed-form scalar-cost CARE solution and exact Bernstein-ellipse decay (`Matrix`)**:
   `Matrix.closedFormCARE`, `cfc` representation, symmetry, positive definiteness, stabilizing CARE
   solvability and PSD uniqueness, Bernstein parameters (`Matrix.careDecayTheta`,
   `Matrix.careDecayChi`, `Matrix.careDecayRho`, `Matrix.careShiftedComplexFun`), exact maximum at
   $z = \sqrt{\theta + 1}$, and off-diagonal decay `Matrix.abs_closedFormCARE_apply_le`.
4. **Witnesses and sharpness (`Matrix`)**: `Fin 3` banded CARE witness and complex-symmetric
   counterexample `Matrix.not_benzi_golub_of_isSymm_complex`.

## Main declarations

* `Complex.isCompact_closure_bernsteinEllipse`,
  `Polynomial.Chebyshev.complexBernsteinChebyshevPartialSum`,
  `Polynomial.Chebyshev.norm_sub_eval_complexBernsteinChebyshevPartialSum_le`.
* `Matrix.norm_cfc_apply_le_of_bernsteinEllipse`, `Matrix.abs_cfc_apply_le_of_bernsteinEllipse`,
  `Matrix.map_ofReal_cfc_eq_mul_diagonal_mul_inv`, `Matrix.affineShiftToUnit`,
  `Matrix.IsHermitian.cfc_eq_cfc_affineShiftToUnit`, `Matrix.IsSymm.cfc_eq_cfc_affineShiftToUnit`.
* `Matrix.closedFormCARE`, `Matrix.closedFormCARE_eq_cfc`, `Matrix.posDef_closedFormCARE`,
  `Matrix.isStabilizingCARE_closedFormCARE`,
  `Matrix.eq_closedFormCARE_of_posSemidef_isContinuousARE`,
  `Matrix.careDecayTheta`, `Matrix.careDecayChi`, `Matrix.careDecayRho`,
  `Matrix.careShiftedComplexFun`, `Matrix.sSup_norm_careShiftedComplexFun_eq`,
  `Matrix.abs_closedFormCARE_apply_le`, `Matrix.exists_closedFormCARE_banded_decay_fin_three`,
  `Matrix.not_benzi_golub_of_isSymm_complex`.

## References

* Mario Sperl, Luca Saluzzi, Dante Kalise, Lars Grüne, *Separable Approximations of Optimal
  Value Functions and Their Representation by Neural Networks*, arXiv:2502.08559 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial ENNReal Topology

/-! ### 1. Closed Bernstein ellipses and complex Chebyshev truncation -/

namespace Complex

private theorem mem_closure_bernsteinEllipse_iff {χ : ℝ} (hχ : 1 < χ) {w : ℂ} :
    w ∈ closure (bernsteinEllipse χ) ↔
      (w.re / bernsteinSemiMajor χ) ^ 2 + (w.im / bernsteinSemiMinor χ) ^ 2 ≤ 1 := by
  let q : ℂ → ℝ := fun z ↦ (z.re / bernsteinSemiMajor χ) ^ 2 + (z.im / bernsteinSemiMinor χ) ^ 2
  refine ⟨fun hw ↦ closure_minimal (fun z hz ↦ le_of_lt ((mem_bernsteinEllipse_iff hχ).mp hz))
    (isClosed_le (by fun_prop) continuous_const) hw, fun hle ↦ ?_⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact subset_closure ((mem_bernsteinEllipse_iff hχ).mpr hlt)
  · rw [Metric.mem_closure_iff]; intro ε hε
    by_cases hw0 : w = 0
    · exact ⟨0, zero_mem_bernsteinEllipse hχ, by simp [hw0, hε]⟩
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let t : ℝ := max (1 / 2) (1 - ε / (2 * ‖w‖))
      have ht_lt : t < 1 := max_lt (by norm_num) (by linarith [div_pos hε (mul_pos two_pos hwn)])
      have ht_nn : 0 ≤ t := le_trans (by norm_num) (le_max_left _ _)
      refine ⟨(t : ℂ) * w, (mem_bernsteinEllipse_iff hχ).mpr ?_, ?_⟩
      · have hqt : q ((t : ℂ) * w) = t ^ 2 * q w := by
          simp only [q, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]; ring
        have hqw : q w = 1 := heq; change q ((t : ℂ) * w) < 1; rw [hqt, hqw, mul_one]; nlinarith
      · rw [dist_eq_norm, show w - (t : ℂ) * w = ((1 - t : ℝ) : ℂ) * w by push_cast; ring,
          norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht_lt)]
        calc (1 - t) * ‖w‖ ≤ (ε / (2 * ‖w‖)) * ‖w‖ := mul_le_mul_of_nonneg_right
              (by linarith [le_max_right (1 / 2 : ℝ) (1 - ε / (2 * ‖w‖))]) hwn.le
          _ < ε := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hwn.ne']; linarith

/-- For $\chi > 1$, `closure (Complex.bernsteinEllipse χ)` is nonempty. -/
theorem nonempty_closure_bernsteinEllipse {χ : ℝ} (hχ : 1 < χ) :
    (closure (bernsteinEllipse χ)).Nonempty :=
  ⟨0, subset_closure (zero_mem_bernsteinEllipse hχ)⟩

/-- For $\chi > 1$, `closure (Complex.bernsteinEllipse χ)` is compact in $\mathbb{C}$. -/
theorem isCompact_closure_bernsteinEllipse {χ : ℝ} (hχ : 1 < χ) :
    IsCompact (closure (bernsteinEllipse χ)) := by
  have ha := bernsteinSemiMajor_pos (zero_lt_one.trans hχ); have hb := bernsteinSemiMinor_pos hχ
  let R := bernsteinSemiMajor χ + bernsteinSemiMinor χ
  refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure fun w hw ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle := (mem_closure_bernsteinEllipse_iff hχ).mp hw
  have hre : |w.re| ≤ bernsteinSemiMajor χ := by
    have h1 : |w.re / bernsteinSemiMajor χ| ≤ 1 := by
      nlinarith [sq_nonneg (w.im / bernsteinSemiMinor χ), sq_abs (w.re / bernsteinSemiMajor χ),
        abs_nonneg (w.re / bernsteinSemiMajor χ)]
    rwa [abs_div, abs_of_pos ha, div_le_one ha] at h1
  have him : |w.im| ≤ bernsteinSemiMinor χ := by
    have h1 : |w.im / bernsteinSemiMinor χ| ≤ 1 := by
      nlinarith [sq_nonneg (w.re / bernsteinSemiMajor χ), sq_abs (w.im / bernsteinSemiMinor χ),
        abs_nonneg (w.im / bernsteinSemiMinor χ)]
    rwa [abs_div, abs_of_pos hb, div_le_one hb] at h1
  exact (norm_le_abs_re_add_abs_im w).trans (add_le_add hre him)

/-- Boundedness above of `‖g ·‖` on `closure (Complex.bernsteinEllipse χ)` ($\chi > 1$). -/
theorem bddAbove_image_norm_closure_bernsteinEllipse {χ : ℝ} (hχ : 1 < χ) {g : ℂ → ℂ}
    (hg : ContinuousOn g (closure (bernsteinEllipse χ))) :
    BddAbove ((fun z ↦ ‖g z‖) '' closure (bernsteinEllipse χ)) :=
  ((isCompact_closure_bernsteinEllipse hχ).image_of_continuousOn hg.norm).bddAbove

/-- Attainment of the maximum of `‖g ·‖` on `closure (Complex.bernsteinEllipse χ)` ($\chi > 1$). -/
theorem exists_isGreatest_norm_closure_bernsteinEllipse {χ : ℝ} (hχ : 1 < χ) {g : ℂ → ℂ}
    (hg : ContinuousOn g (closure (bernsteinEllipse χ))) :
    ∃ z₀ ∈ closure (bernsteinEllipse χ),
      IsGreatest ((fun z ↦ ‖g z‖) '' closure (bernsteinEllipse χ)) ‖g z₀‖ := by
  obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hy_ub⟩ :=
    ((isCompact_closure_bernsteinEllipse hχ).image_of_continuousOn hg.norm).exists_isGreatest
      ((nonempty_closure_bernsteinEllipse hχ).image (fun z ↦ ‖g z‖))
  exact ⟨z₀, hz₀, ⟨⟨z₀, hz₀, rfl⟩, hy_ub⟩⟩

/-- Pointwise `sSup` bound on `closure (Complex.bernsteinEllipse χ)` ($\chi > 1$). -/
theorem norm_le_sSup_closure_bernsteinEllipse {χ : ℝ} (hχ : 1 < χ) {g : ℂ → ℂ}
    (hg : ContinuousOn g (closure (bernsteinEllipse χ))) {w : ℂ}
    (hw : w ∈ closure (bernsteinEllipse χ)) :
    ‖g w‖ ≤ sSup ((fun z ↦ ‖g z‖) '' closure (bernsteinEllipse χ)) :=
  le_csSup (bddAbove_image_norm_closure_bernsteinEllipse hχ hg) ⟨w, hw, rfl⟩

/-- Pointwise `sSup` bound on `Complex.bernsteinEllipse χ` ($\chi > 1$) from boundary continuity. -/
theorem norm_le_sSup_closure_of_mem_bernsteinEllipse {χ : ℝ} (hχ : 1 < χ) {g : ℂ → ℂ}
    (hg : ContinuousOn g (closure (bernsteinEllipse χ))) {w : ℂ} (hw : w ∈ bernsteinEllipse χ) :
    ‖g w‖ ≤ sSup ((fun z ↦ ‖g z‖) '' closure (bernsteinEllipse χ)) :=
  norm_le_sSup_closure_bernsteinEllipse hχ hg (subset_closure hw)

end Complex

namespace Polynomial.Chebyshev

/-- Complex Chebyshev coefficients $a_k \in \mathbb{C}$ extracted from unit-circle Laurent
coefficients $c_k$ of $g \circ J$: $a_0 = c_0$ and $a_k = 2 c_k$ ($k \ge 1$). -/
noncomputable def complexBernsteinChebyshevCoeff (g : ℂ → ℂ) (k : ℕ) : ℂ :=
  if k = 0 then TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1 0
  else 2 * TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1 (k : ℤ)

/-- Explicit formula for `Polynomial.Chebyshev.complexBernsteinChebyshevCoeff`. -/
theorem complexBernsteinChebyshevCoeff_def (g : ℂ → ℂ) (k : ℕ) :
    complexBernsteinChebyshevCoeff g k =
      if k = 0 then TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1 0
      else 2 * TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1 (k : ℤ) := rfl

@[simp, grind =] theorem complexBernsteinChebyshevCoeff_zero (g : ℂ → ℂ) :
    complexBernsteinChebyshevCoeff g 0 =
      TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1 0 := rfl

@[simp, grind =] theorem complexBernsteinChebyshevCoeff_succ (g : ℂ → ℂ) (k : ℕ) :
    complexBernsteinChebyshevCoeff g (k + 1) =
      2 * TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1 ((k + 1 : ℕ) : ℤ) := by
  simp [complexBernsteinChebyshevCoeff]

/-- Degree-$\le k$ complex Chebyshev partial sum $P_k(g) = \sum_{m=0}^k a_m T_m \in \mathbb{C}[X]$.
-/
noncomputable def complexBernsteinChebyshevPartialSum (g : ℂ → ℂ) (k : ℕ) : ℂ[X] :=
  ∑ m ∈ Finset.range (k + 1), complexBernsteinChebyshevCoeff g m • T ℂ m

/-- Explicit finite-sum formula for `Polynomial.Chebyshev.complexBernsteinChebyshevPartialSum`. -/
theorem complexBernsteinChebyshevPartialSum_def (g : ℂ → ℂ) (k : ℕ) :
    complexBernsteinChebyshevPartialSum g k =
      ∑ m ∈ Finset.range (k + 1), complexBernsteinChebyshevCoeff g m • T ℂ m := rfl

/-- `complexBernsteinChebyshevPartialSum g k` belongs to `Polynomial.degreeLE ℂ k`. -/
theorem complexBernsteinChebyshevPartialSum_mem_degreeLE (g : ℂ → ℂ) (k : ℕ) :
    complexBernsteinChebyshevPartialSum g k ∈ Polynomial.degreeLE ℂ k := by
  rw [complexBernsteinChebyshevPartialSum_def]
  refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
  rw [Polynomial.mem_degreeLE, degree_T, Int.natAbs_natCast]
  exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))

/-- `complexBernsteinChebyshevPartialSum g k` has `natDegree` at most $k$. -/
theorem natDegree_complexBernsteinChebyshevPartialSum_le (g : ℂ → ℂ) (k : ℕ) :
    (complexBernsteinChebyshevPartialSum g k).natDegree ≤ k :=
  Polynomial.natDegree_le_of_degree_le
    (Polynomial.mem_degreeLE.mp (complexBernsteinChebyshevPartialSum_mem_degreeLE g k))

@[simp, grind =] theorem eval_complexBernsteinChebyshevPartialSum (g : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    (complexBernsteinChebyshevPartialSum g k).eval z =
      ∑ m ∈ Finset.range (k + 1), complexBernsteinChebyshevCoeff g m * (T ℂ m).eval z := by
  simp [complexBernsteinChebyshevPartialSum_def, Polynomial.eval_finsetSum]

private lemma hasLaurent_comp_joukowsky {χ : ℝ} (hχ : 1 < χ) {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Complex.bernsteinEllipse χ)) :
    Set.MapsTo Complex.joukowsky
        (Metric.eball (0 : ℂ) (ENNReal.ofReal χ) \ Metric.closedBall (0 : ℂ) χ⁻¹)
        (Complex.bernsteinEllipse χ) ∧
      TauCeti.HasLaurentSeriesOnAnnulus (g ∘ Complex.joukowsky)
        (TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1) 0 χ⁻¹ (ENNReal.ofReal χ) ∧
      ∀ n : ℤ, TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1 (-n) =
        TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1 n := by
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have hinv_lt : χ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hχ
  have hone_lt : ENNReal.ofReal 1 < ENNReal.ofReal χ := (ENNReal.ofReal_lt_ofReal_iff hχ0).mpr hχ
  let A : Set ℂ := Metric.eball (0 : ℂ) (ENNReal.ofReal χ) \ Metric.closedBall (0 : ℂ) χ⁻¹
  have hA_sub : ∀ z ∈ A, χ⁻¹ < ‖z‖ ∧ ‖z‖ < χ := fun z hz ↦ by
    have hncb : ¬ dist z 0 ≤ χ⁻¹ := hz.2; have hed : edist z 0 < ENNReal.ofReal χ := hz.1
    rw [dist_zero_right] at hncb; rw [edist_zero_right, eNorm_eq_nnNorm] at hed
    exact ⟨lt_of_not_ge hncb, ENNReal.coe_lt_ofReal.mp hed⟩
  have h0_notMem : (0 : ℂ) ∉ A := fun h0 ↦ by
    have := (hA_sub 0 h0).1; simp only [norm_zero] at this; linarith [inv_pos.mpr hχ0]
  have hmaps : Set.MapsTo Complex.joukowsky A (Complex.bernsteinEllipse χ) :=
    fun z hz ↦ Complex.joukowsky_mem_bernsteinEllipse (hA_sub z hz).1 (hA_sub z hz).2
  have hser := (hg_diff.comp (Complex.differentiableOn_joukowsky h0_notMem)
    hmaps).hasLaurentSeriesOnAnnulus (inv_nonneg.mpr hχ0.le) hinv_lt hone_lt
  set c := TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1
  have hser_neg : TauCeti.HasLaurentSeriesOnAnnulus (g ∘ Complex.joukowsky) (fun n ↦ c (-n)) 0 χ⁻¹
      (ENNReal.ofReal χ) := by
    rw [TauCeti.hasLaurentSeriesOnAnnulus_iff]
    refine ⟨inv_nonneg.mpr hχ0.le, hser.r_lt, fun w hw ↦ ?_⟩
    have hwb := hA_sub w hw; have hw_pos : 0 < ‖w‖ := (inv_pos.mpr hχ0).trans hwb.1
    have hwinv : w⁻¹ ∈ A := ⟨by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]; refine ENNReal.coe_lt_ofReal.mpr ?_
      change ‖w⁻¹‖ < χ; rw [norm_inv]; exact (inv_lt_comm₀ hχ0 hw_pos).mp hwb.1, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_inv, not_le]
      exact inv_strictAnti₀ hw_pos hwb.2⟩
    rw [← (show (g ∘ Complex.joukowsky) w⁻¹ = (g ∘ Complex.joukowsky) w by
      simp [Function.comp_apply]), ← (Equiv.neg ℤ).hasSum_iff]
    exact (hser.hasSum hwinv).congr_fun fun n ↦ by
      simp only [Function.comp_def, Equiv.neg_apply, neg_neg, sub_zero, smul_eq_mul, inv_zpow,
        ← zpow_neg]
  exact ⟨hmaps, hser, fun n ↦ congr_fun (hser_neg.coeff_unique hser) n⟩

private lemma norm_laurent_comp_joukowsky_le {χ M : ℝ} (hχ : 1 < χ) {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Complex.bernsteinEllipse χ))
    (hg_bound : ∀ w ∈ Complex.bernsteinEllipse χ, ‖g w‖ ≤ M) (k : ℕ) :
    ‖TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1 (k : ℤ)‖ ≤ M * χ ^ (-(k : ℤ)) := by
  obtain ⟨hmaps, hser, -⟩ := hasLaurent_comp_joukowsky hχ hg_diff
  have hχ0 : 0 < χ := zero_lt_one.trans hχ; have hinv_lt : χ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hχ
  have hlim : Filter.Tendsto (fun r : ℝ ↦ M * r ^ (-(k : ℤ))) (𝓝[<] χ) (𝓝 (M * χ ^ (-(k : ℤ)))) :=
    Filter.Tendsto.const_mul M <|
      ((continuousAt_zpow₀ χ (-(k : ℤ)) (Or.inl hχ0.ne')).tendsto).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hχ] with r ⟨hr1, hrχ⟩
  have hinv_r : χ⁻¹ < r := hinv_lt.trans hr1
  have hr_lt : ENNReal.ofReal r < ENNReal.ofReal χ := (ENNReal.ofReal_lt_ofReal_iff hχ0).mpr hrχ
  rw [← hser.circleLaurentCoeff_eq hinv_r hr_lt (k : ℤ)]
  exact TauCeti.norm_circleLaurentCoeff_le (zero_lt_one.trans hr1).le (fun z hz ↦ hg_bound
    (Complex.joukowsky z) (hmaps (TauCeti.sphere_subset_eball_sdiff_closedBall hinv_r hr_lt hz))) _

/-- Cauchy bound $\|a_0\| \le M$ on the zeroth complex Chebyshev coefficient. -/
theorem norm_complexBernsteinChebyshevCoeff_zero_le {χ M : ℝ} (hχ : 1 < χ) {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Complex.bernsteinEllipse χ))
    (hg_bound : ∀ w ∈ Complex.bernsteinEllipse χ, ‖g w‖ ≤ M) :
    ‖complexBernsteinChebyshevCoeff g 0‖ ≤ M := by
  simpa [complexBernsteinChebyshevCoeff_def] using
    norm_laurent_comp_joukowsky_le hχ hg_diff hg_bound 0

/-- Cauchy exponential decay $\|a_k\| \le 2 M \chi^{-k}$ ($k \ge 1$) on complex Chebyshev
coefficients. -/
theorem norm_complexBernsteinChebyshevCoeff_le {χ M : ℝ} (hχ : 1 < χ) {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Complex.bernsteinEllipse χ))
    (hg_bound : ∀ w ∈ Complex.bernsteinEllipse χ, ‖g w‖ ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    ‖complexBernsteinChebyshevCoeff g k‖ ≤ 2 * M * χ ^ (-(k : ℤ)) := by
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hc := norm_laurent_comp_joukowsky_le hχ hg_diff hg_bound k
  calc ‖complexBernsteinChebyshevCoeff g k‖
      = 2 * ‖TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1 (k : ℤ)‖ := by
        simp [complexBernsteinChebyshevCoeff_def, hk0]
    _ ≤ 2 * (M * χ ^ (-(k : ℤ))) := by gcongr
    _ = 2 * M * χ ^ (-(k : ℤ)) := by ring

/-- Pointwise Chebyshev series convergence $\sum_{m=0}^\infty a_m T_m(x) = g(x)$ on $[-1, 1]$. -/
theorem hasSum_complexBernsteinChebyshevCoeff {χ : ℝ} (hχ : 1 < χ) {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Complex.bernsteinEllipse χ)) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ complexBernsteinChebyshevCoeff g m * (T ℂ m).eval (x : ℂ)) (g (x : ℂ)) := by
  obtain ⟨-, hser, hc_even⟩ := hasLaurent_comp_joukowsky hχ hg_diff
  have hχ0 : 0 < χ := zero_lt_one.trans hχ; have hinv_lt : χ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hχ
  have hone_lt : ENNReal.ofReal 1 < ENNReal.ofReal χ := (ENNReal.ofReal_lt_ofReal_iff hχ0).mpr hχ
  have hx_mem : (x : ℂ) ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := ⟨x, hx, rfl⟩
  rw [← Complex.image_joukowsky_sphere_one] at hx_mem; obtain ⟨z, hz_sph, hzx⟩ := hx_mem
  have hz_ann := TauCeti.sphere_subset_eball_sdiff_closedBall hinv_lt hone_lt hz_sph
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz_sph).symm ▸ one_ne_zero)
  set c := TauCeti.circleLaurentCoeff (g ∘ Complex.joukowsky) 0 1
  have hneg' : HasSum (fun m : ℕ ↦ if m = 0 then (0 : ℂ) else z ^ (-(m : ℤ)) * c m)
      (TauCeti.laurentNegPart c 0 z) := by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, ↓reduceIte, sub_zero,
      Nat.add_eq_zero_iff, one_ne_zero, and_false]
    exact (hser.hasSum_laurentNegPart hz_ann.2).congr_fun fun n ↦ by
      rw [sub_zero, smul_eq_mul, Nat.cast_succ n, hc_even ((n : ℤ) + 1)]
  have hcomb := (hser.hasSum_laurentPosPart hz_ann.1).add hneg'
  rw [← hser.eq_laurentPosPart_add_laurentNegPart hz_ann,
    show (g ∘ Complex.joukowsky) z = g (x : ℂ) by simp [Function.comp_apply, hzx]] at hcomb
  refine hcomb.congr_fun fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [complexBernsteinChebyshevCoeff_def, c]
  · simp only [complexBernsteinChebyshevCoeff_def, hm0, ↓reduceIte, sub_zero, smul_eq_mul, c]
    rw [← hzx, Complex.eval_chebyshevT_joukowsky hz0 (m : ℤ), ← zpow_natCast z m]; ring

private lemma hasSum_geometric_tail_complex {χ : ℝ} (hχ : 1 < χ) (C : ℝ) (k : ℕ) :
    HasSum (fun m : ℕ ↦ C * χ ^ (-((m + (k + 1) : ℕ) : ℤ))) (C * χ ^ (-(k : ℤ)) / (χ - 1)) := by
  have hχ0 : 0 < χ := zero_lt_one.trans hχ; have hinv_lt : χ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hχ
  have hgeom := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hχ0.le) hinv_lt).mul_left
    (C * (χ⁻¹) ^ (k + 1))
  have hrhs : C * (χ⁻¹) ^ (k + 1) * (1 - χ⁻¹)⁻¹ = C * χ ^ (-(k : ℤ)) / (χ - 1) := by
    have hχ1 : χ - 1 ≠ 0 := sub_ne_zero.mpr hχ.ne'
    have h1inv : 1 - χ⁻¹ ≠ 0 := sub_ne_zero.mpr hinv_lt.ne'
    rw [zpow_neg, zpow_natCast, inv_pow, pow_succ]; field_simp
  rw [hrhs] at hgeom
  exact hgeom.congr_fun fun m ↦ by rw [zpow_neg, zpow_natCast, inv_pow, pow_add]; ring

/-- **Complex Chebyshev truncation bound on Bernstein ellipses**: $\|g(x) - P_k(g)(x)\| \le
2 M \chi^{-k} / (\chi - 1)$ for all $x \in [-1, 1]$. -/
theorem norm_sub_eval_complexBernsteinChebyshevPartialSum_le {χ M : ℝ} (hχ : 1 < χ) {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Complex.bernsteinEllipse χ))
    (hg_bound : ∀ w ∈ Complex.bernsteinEllipse χ, ‖g w‖ ≤ M) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖g (x : ℂ) - (complexBernsteinChebyshevPartialSum g k).eval (x : ℂ)‖ ≤
      2 * M * χ ^ (-(k : ℤ)) / (χ - 1) := by
  rw [eval_complexBernsteinChebyshevPartialSum]
  refine ((hasSum_nat_add_iff' (k + 1)).mpr
    (hasSum_complexBernsteinChebyshevCoeff hχ hg_diff hx)).norm_le_of_bounded
    (hasSum_geometric_tail_complex hχ (2 * M) k) fun m ↦ ?_
  rw [norm_mul]
  have hTm : ‖(T ℂ (m + (k + 1) : ℕ)).eval (x : ℂ)‖ ≤ 1 := by
    rw [← complex_ofReal_eval_T, Complex.norm_real, Real.norm_eq_abs]
    exact abs_eval_T_real_le_one (m + (k + 1) : ℕ) (abs_le.mpr hx)
  calc ‖complexBernsteinChebyshevCoeff g (m + (k + 1))‖ * ‖(T ℂ (m + (k + 1) : ℕ)).eval (x : ℂ)‖
      ≤ ‖complexBernsteinChebyshevCoeff g (m + (k + 1))‖ * 1 := by gcongr
    _ ≤ 2 * M * χ ^ (-((m + (k + 1) : ℕ) : ℤ)) := by
        rw [mul_one]; exact norm_complexBernsteinChebyshevCoeff_le hχ hg_diff hg_bound (by omega)

end Polynomial.Chebyshev

/-! ### 2. Benzi–Golub off-diagonal decay, diagonalizable bridge, and affine rescaling -/

namespace Matrix

private lemma isHermitian_of_isSymm_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]

private lemma eval_map_ofReal (q : ℝ[X]) (t : ℝ) :
    (q.map Complex.ofRealHom).eval (t : ℂ) = ((q.eval t : ℝ) : ℂ) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | monomial m c => simp

private lemma benzi_golub_zpow_bound {p d : ℕ} {χ M : ℝ} (hp : 1 ≤ p) (hd : 1 ≤ d)
    (hχ : 1 < χ) (hM : 0 ≤ M) :
    2 * M * χ ^ (-(((d - 1) / p : ℕ) : ℤ)) / (χ - 1) ≤
      (2 * χ * M / (χ - 1)) * (χ ^ (-(1 : ℝ) / (p : ℝ))) ^ d := by
  set k : ℕ := (d - 1) / p; have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have hd_le : d ≤ (k + 1) * p := by
    have hdiv : p * k + (d - 1) % p = d - 1 := Nat.div_add_mod (d - 1) p
    have hmod : (d - 1) % p < p := Nat.mod_lt (d - 1) hp
    have hmul : (k + 1) * p = p * k + p := by ring
    omega
  have hexp : -(k : ℝ) ≤ 1 - (d : ℝ) / (p : ℝ) := by
    linarith [(div_le_iff₀ (Nat.cast_pos.mpr hp : (0 : ℝ) < p)).mpr
      (by exact_mod_cast hd_le : (d : ℝ) ≤ ((k : ℝ) + 1) * p)]
  have hrpow : χ ^ (-(k : ℤ)) ≤ χ * (χ ^ (-(1 : ℝ) / (p : ℝ))) ^ d := calc
    χ ^ (-(k : ℤ)) = χ ^ (-(k : ℝ)) := by
      rw [← Real.rpow_intCast χ (-(k : ℤ)), Int.cast_neg, Int.cast_natCast]
    _ ≤ χ ^ (1 - (d : ℝ) / (p : ℝ)) := Real.rpow_le_rpow_of_exponent_le hχ.le hexp
    _ = χ ^ ((1 : ℝ) + (-(1 : ℝ) / (p : ℝ)) * (d : ℝ)) := by congr 1; ring
    _ = χ * (χ ^ (-(1 : ℝ) / (p : ℝ))) ^ d := by
      rw [Real.rpow_add hχ0, Real.rpow_one, Real.rpow_mul hχ0.le, Real.rpow_natCast]
  have hχ1 : 0 < χ - 1 := sub_pos.mpr hχ
  calc 2 * M * χ ^ (-(k : ℤ)) / (χ - 1)
      ≤ (2 * M / (χ - 1)) * (χ * (χ ^ (-(1 : ℝ) / (p : ℝ))) ^ d) := by
        rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = (2 * χ * M / (χ - 1)) * (χ ^ (-(1 : ℝ) / (p : ℝ))) ^ d := by ring

open scoped Matrix.Norms.L2Operator in
/-- **Benzi–Golub off-diagonal decay for banded Hermitian matrix functions**. -/
theorem norm_cfc_apply_le_of_bernsteinEllipse {n p : ℕ} {χ M : ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} {g : ℂ → ℂ} (hA : A.IsHermitian) (hp : 1 ≤ p)
    (hB : A.IsBanded p p) (hspec : spectrum ℝ A ⊆ Set.Icc (-1 : ℝ) 1) (hχ : 1 < χ)
    (hg_diff : DifferentiableOn ℂ g (Complex.bernsteinEllipse χ))
    (hg_bound : ∀ w ∈ Complex.bernsteinEllipse χ, ‖g w‖ ≤ M) {i j : Fin n} (hij : i ≠ j) :
    ‖(cfc g A) i j‖ ≤
      (2 * χ * M / (χ - 1)) * (χ ^ (-(1 : ℝ) / (p : ℝ))) ^ ((i : ℤ) - (j : ℤ)).natAbs := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg_bound 0 (Complex.zero_mem_bernsteinEllipse hχ))
  set d : ℕ := ((i : ℤ) - (j : ℤ)).natAbs
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr <|
    Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hij (Fin.ext (Int.ofNat.inj h)))
  set k : ℕ := (d - 1) / p
  let P : ℂ[X] := Polynomial.Chebyshev.complexBernsteinChebyshevPartialSum g k
  have hdeg := Polynomial.Chebyshev.natDegree_complexBernsteinChebyshevPartialSum_le g k
  have hBP : (Polynomial.aeval A P).IsBanded (k * p) (k * p) :=
    (hB.aeval P).mono (Nat.mul_le_mul_right p hdeg) (Nat.mul_le_mul_right p hdeg)
  have hkp_lt : k * p < d := by
    have hle : k * p ≤ d - 1 := by simpa only [Nat.mul_comm] using Nat.mul_div_le (d - 1) p
    omega
  have hPij : (Polynomial.aeval A P) i j = 0 :=
    (isBanded_def _ _ _).mp hBP i j (by have : d = ((i : ℤ) - (j : ℤ)).natAbs := rfl; omega)
  have hnormA : IsStarNormal A := hA.isSelfAdjoint.isStarNormal
  have hsub_cfc : cfc g A - Polynomial.aeval A P = cfc (fun z : ℂ ↦ g z - P.eval z) A := by
    rw [← cfc_polynomial P A,
      ← cfc_sub g P.eval A (A.finite_spectrum.continuousOn g) (A.finite_spectrum.continuousOn _)]
  have hc_nn : 0 ≤ 2 * M * χ ^ (-(k : ℤ)) / (χ - 1) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hM) (zpow_nonneg (zero_lt_one.trans hχ).le _))
      (sub_pos.mpr hχ).le
  have hop : ‖cfc (fun z : ℂ ↦ g z - P.eval z) A‖ ≤ 2 * M * χ ^ (-(k : ℤ)) / (χ - 1) := by
    refine norm_cfc_le hc_nn fun z hz ↦ ?_
    rw [hA.spectrum_eq_image_range] at hz; rcases hz with ⟨_, ⟨r, rfl⟩, rfl⟩
    simpa only [RCLike.ofReal_eq_complex_ofReal] using
      Polynomial.Chebyshev.norm_sub_eval_complexBernsteinChebyshevPartialSum_le hχ hg_diff hg_bound
        k (hspec (hA.eigenvalues_mem_spectrum_real r))
  calc ‖(cfc g A) i j‖ = ‖(cfc g A - Polynomial.aeval A P) i j‖ := by simp [hPij]
    _ ≤ ‖cfc g A - Polynomial.aeval A P‖ := norm_apply_le_l2_opNorm _ i j
    _ ≤ 2 * M * χ ^ (-(k : ℤ)) / (χ - 1) := hsub_cfc ▸ hop
    _ ≤ (2 * χ * M / (χ - 1)) * (χ ^ (-(1 : ℝ) / (p : ℝ))) ^ d :=
        benzi_golub_zpow_bound hp hd hχ hM

open scoped Matrix.Norms.L2Operator in
/-- **Benzi–Golub off-diagonal decay on closed Bernstein ellipses**. -/
theorem norm_cfc_apply_le_of_continuousOn_closure_bernsteinEllipse {n p : ℕ} {χ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} {g : ℂ → ℂ} (hA : A.IsHermitian) (hp : 1 ≤ p)
    (hB : A.IsBanded p p) (hspec : spectrum ℝ A ⊆ Set.Icc (-1 : ℝ) 1) (hχ : 1 < χ)
    (hg_diff : DifferentiableOn ℂ g (Complex.bernsteinEllipse χ))
    (hg_cont : ContinuousOn g (closure (Complex.bernsteinEllipse χ))) {i j : Fin n} (hij : i ≠ j) :
    let M := sSup ((fun z ↦ ‖g z‖) '' closure (Complex.bernsteinEllipse χ))
    ‖(cfc g A) i j‖ ≤
      (2 * χ * M / (χ - 1)) * (χ ^ (-(1 : ℝ) / (p : ℝ))) ^ ((i : ℤ) - (j : ℤ)).natAbs :=
  norm_cfc_apply_le_of_bernsteinEllipse hA hp hB hspec hχ hg_diff
    (fun _ hw ↦ Complex.norm_le_sSup_closure_of_mem_bernsteinEllipse hχ hg_cont hw) hij

private lemma spectrum_real_map_ofReal_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    spectrum ℝ (A.map Complex.ofReal) = spectrum ℝ A := by
  ext x; simp only [spectrum.mem_iff, not_iff_not]
  let M : Matrix (Fin n) (Fin n) ℝ := algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) x - A
  have hmap : algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) x - A.map Complex.ofReal =
      Complex.ofRealHom.mapMatrix M := by
    ext i j; by_cases hij : i = j <;> simp [M, Algebra.algebraMap_eq_smul_one, hij]
  rw [hmap, isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero]
  exact Complex.ofReal_ne_zero

/-- **Real symmetric Benzi–Golub off-diagonal decay**. -/
theorem abs_cfc_apply_le_of_bernsteinEllipse {n p : ℕ} {χ M : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {g_ℝ : ℝ → ℝ} {g : ℂ → ℂ} (hA : A.IsSymm) (hp : 1 ≤ p)
    (hB : A.IsBanded p p) (hspec : spectrum ℝ A ⊆ Set.Icc (-1 : ℝ) 1) (hχ : 1 < χ)
    (hg_diff : DifferentiableOn ℂ g (Complex.bernsteinEllipse χ))
    (hg_bound : ∀ w ∈ Complex.bernsteinEllipse χ, ‖g w‖ ≤ M)
    (hagree : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (g_ℝ x : ℂ) = g (x : ℂ)) {i j : Fin n} (hij : i ≠ j) :
    |(cfc g_ℝ A) i j| ≤
      (2 * χ * M / (χ - 1)) * (χ ^ (-(1 : ℝ) / (p : ℝ))) ^ ((i : ℤ) - (j : ℤ)).natAbs := by
  open scoped Matrix.Norms.L2Operator in
  let Aℂ : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  have hAℂ : Aℂ.IsHermitian := by ext r s; simp [Aℂ, hA.apply s r]
  have hBℂ : Aℂ.IsBanded p p := fun r s hrs ↦ by simp [Aℂ, (isBanded_def _ _ _).mp hB r s hrs]
  have hspecℂ : spectrum ℝ Aℂ ⊆ Set.Icc (-1 : ℝ) 1 := by rwa [spectrum_real_map_ofReal_eq]
  classical
  let s : Finset ℝ := A.finite_real_spectrum.toFinset
  let q : ℝ[X] := Lagrange.interpolate s id g_ℝ
  have hq : ∀ t ∈ s, q.eval t = g_ℝ t := fun t ht ↦
    Lagrange.eval_interpolate_at_node g_ℝ (Set.injOn_id _) ht
  have hcfc_real : cfc g_ℝ A = Polynomial.aeval A q := by
    rw [← cfc_polynomial q A (isHermitian_of_isSymm_real hA).isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have hmap_cfc : (cfc g_ℝ A).map Complex.ofReal = cfc g Aℂ := by
    have hnorm : IsStarNormal Aℂ := hAℂ.isSelfAdjoint.isStarNormal
    calc (cfc g_ℝ A).map Complex.ofReal
        = Polynomial.aeval Aℂ (q.map Complex.ofRealHom) := by
            rw [hcfc_real]; exact (aeval_map A Complex.ofRealHom q).symm
      _ = cfc (q.map Complex.ofRealHom).eval Aℂ := (cfc_polynomial _ Aℂ).symm
      _ = cfc g Aℂ := cfc_congr fun z hz ↦ by
            rw [hAℂ.spectrum_eq_image_range] at hz; rcases hz with ⟨_, ⟨r, rfl⟩, rfl⟩
            have hmem : hAℂ.eigenvalues r ∈ spectrum ℝ A :=
              (spectrum_real_map_ofReal_eq A) ▸ hAℂ.eigenvalues_mem_spectrum_real r
            simp only [RCLike.ofReal_eq_complex_ofReal]
            rw [eval_map_ofReal, hq _ (by simp [s, hmem]), hagree _ (hspec hmem)]
  rw [← Real.norm_eq_abs, ← Complex.norm_real,
    (by simpa [Matrix.map_apply] using congr_fun₂ hmap_cfc i j : ((cfc g_ℝ A) i j : ℂ) = _)]
  exact norm_cfc_apply_le_of_bernsteinEllipse hAℂ hp hBℂ hspecℂ hχ hg_diff hg_bound hij

/-- **Real symmetric Benzi–Golub off-diagonal decay on closed Bernstein ellipses**. -/
theorem abs_cfc_apply_le_of_continuousOn_closure_bernsteinEllipse {n p : ℕ} {χ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {g_ℝ : ℝ → ℝ} {g : ℂ → ℂ} (hA : A.IsSymm) (hp : 1 ≤ p)
    (hB : A.IsBanded p p) (hspec : spectrum ℝ A ⊆ Set.Icc (-1 : ℝ) 1) (hχ : 1 < χ)
    (hg_diff : DifferentiableOn ℂ g (Complex.bernsteinEllipse χ))
    (hg_cont : ContinuousOn g (closure (Complex.bernsteinEllipse χ)))
    (hagree : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (g_ℝ x : ℂ) = g (x : ℂ)) {i j : Fin n} (hij : i ≠ j) :
    let M := sSup ((fun z ↦ ‖g z‖) '' closure (Complex.bernsteinEllipse χ))
    |(cfc g_ℝ A) i j| ≤
      (2 * χ * M / (χ - 1)) * (χ ^ (-(1 : ℝ) / (p : ℝ))) ^ ((i : ℤ) - (j : ℤ)).natAbs :=
  abs_cfc_apply_le_of_bernsteinEllipse hA hp hB hspec hχ hg_diff
    (fun _ hw ↦ Complex.norm_le_sSup_closure_of_mem_bernsteinEllipse hχ hg_cont hw) hagree hij

/-- Every diagonal entry `d r` in a similarity diagonalization `H = V * diagonal d * V⁻¹` of a
Hermitian matrix `H` is real. -/
theorem im_eq_zero_of_isHermitian_eq_mul_diagonal_mul_inv {n : ℕ}
    {H V : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ} (hH : H.IsHermitian) (hV : IsUnit V)
    (hdiag : H = V * diagonal d * V⁻¹) (r : Fin n) : (d r).im = 0 := by
  have hinv_mul : V⁻¹ * V = 1 := nonsing_inv_mul V ((isUnit_iff_isUnit_det V).mp hV)
  have hHV : H * V = V * diagonal d := by
    rw [hdiag, Matrix.mul_assoc, Matrix.mul_assoc, hinv_mul, Matrix.mul_one]
  let v : Fin n → ℂ := V *ᵥ Pi.single r 1
  have hv_ne : v ≠ 0 := fun hv0 ↦ one_ne_zero (α := ℂ) <| by
    have h1 : (V⁻¹ *ᵥ v) r = 0 := by simp [hv0]
    rwa [show V⁻¹ *ᵥ v = Pi.single r 1 by dsimp [v]; rw [mulVec_mulVec, hinv_mul, one_mulVec],
      Pi.single_eq_same] at h1
  have hHv : H *ᵥ v = d r • v := by
    have hs : Pi.single r (d r) = d r • Pi.single r (1 : ℂ) := by
      funext i; by_cases hi : i = r <;> simp [hi]
    dsimp [v]; rw [mulVec_mulVec, hHV, ← mulVec_mulVec, diagonal_mulVec_single, mul_one, hs,
      mulVec_smul]
  have him0 : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := hH.im_star_dotProduct_mulVec_self v
  have hvv : star v ⬝ᵥ v = ((∑ i : Fin n, Complex.normSq (v i) : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  have hS_pos : 0 < ∑ i : Fin n, Complex.normSq (v i) := lt_of_lt_of_le
    (Complex.normSq_pos.mpr hi₀)
    (Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg (v i)) (Finset.mem_univ i₀))
  rw [hHv, dotProduct_smul, smul_eq_mul, hvv, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add] at him0
  exact (mul_eq_zero.mp him0).resolve_right hS_pos.ne'

/-- **Spectral/diagonalizable matrix function bridge** for real symmetric matrices. -/
theorem map_ofReal_cfc_eq_mul_diagonal_mul_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ} (hA : A.IsSymm) (hV : IsUnit V)
    (hdiag : A.map Complex.ofReal = V * diagonal d * V⁻¹) (f : ℝ → ℝ) :
    (cfc f A).map Complex.ofReal = V * diagonal (fun r ↦ (f (d r).re : ℂ)) * V⁻¹ := by
  let H : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  have hH : H.IsHermitian := by ext i j; simp [H, hA.apply j i]
  have hd_re : ∀ r : Fin n, d r = ((d r).re : ℂ) := fun r ↦
    Complex.ext rfl ((im_eq_zero_of_isHermitian_eq_mul_diagonal_mul_inv hH hV hdiag r).trans
      (Complex.ofReal_im _).symm)
  have hdet : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
  have hHV : H * V = V * diagonal d := by
    change A.map Complex.ofReal * V = _; rw [hdiag, Matrix.mul_assoc, Matrix.mul_assoc,
      nonsing_inv_mul V hdet, Matrix.mul_one]
  classical
  let s : Finset ℝ := A.finite_real_spectrum.toFinset ∪ Finset.univ.image (fun r ↦ (d r).re)
  let q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hcfc : cfc f A = Polynomial.aeval A q := by
    rw [← cfc_polynomial q A (isHermitian_of_isSymm_real hA).isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have hfun : (fun r : Fin n ↦ (q.map Complex.ofRealHom).eval (d r)) =
      (fun r : Fin n ↦ (f (d r).re : ℂ)) := funext fun r ↦ by
    nth_rw 1 [hd_re r]; rw [eval_map_ofReal, hq (d r).re (by simp [s])]
  calc (cfc f A).map Complex.ofReal
      = (Polynomial.aeval A q).map Complex.ofRealHom := by rw [hcfc]; rfl
    _ = Polynomial.aeval H (q.map Complex.ofRealHom) := (aeval_map A Complex.ofRealHom q).symm
    _ = Polynomial.aeval H (q.map Complex.ofRealHom) * V * V⁻¹ := by
          rw [Matrix.mul_assoc, mul_nonsing_inv V hdet, Matrix.mul_one]
    _ = V * diagonal (fun r ↦ (f (d r).re : ℂ)) * V⁻¹ := by
          rw [aeval_mul_eq_mul_aeval hHV (q.map Complex.ofRealHom), aeval_diagonal, hfun]

/-- Affine interval rescaling $\psi_{a, b}(A) = \frac{2}{b - a} A - \frac{a + b}{b - a} I_n$. -/
noncomputable def affineShiftToUnit {n : ℕ} {R : Type*} [AddCommGroup R] [One R] [Module ℝ R]
    (a b : ℝ) (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  (2 / (b - a)) • A - ((a + b) / (b - a)) • 1

/-- Definitional formula for `Matrix.affineShiftToUnit`. -/
theorem affineShiftToUnit_def {n : ℕ} {R : Type*} [AddCommGroup R] [One R] [Module ℝ R]
    (a b : ℝ) (A : Matrix (Fin n) (Fin n) R) :
    affineShiftToUnit a b A = (2 / (b - a)) • A - ((a + b) / (b - a)) • 1 := rfl

@[simp, grind =] theorem affineShiftToUnit_apply {n : ℕ} {R : Type*} [AddCommGroup R] [One R]
    [Module ℝ R] (a b : ℝ) (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    affineShiftToUnit a b A i j =
      (2 / (b - a)) • A i j - ((a + b) / (b - a)) • (1 : Matrix (Fin n) (Fin n) R) i j := by
  simp [affineShiftToUnit_def]

@[simp, grind =] theorem affineShiftToUnit_self {n : ℕ} {R : Type*} [AddCommGroup R] [One R]
    [Module ℝ R] (a : ℝ) (A : Matrix (Fin n) (Fin n) R) : affineShiftToUnit a a A = 0 := by
  simp [affineShiftToUnit_def]

/-- `Matrix.affineShiftToUnit` preserves symmetry. -/
theorem IsSymm.affineShiftToUnit {n : ℕ} {R : Type*} [AddCommGroup R] [One R] [Module ℝ R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSymm) (a b : ℝ) :
    (Matrix.affineShiftToUnit a b A).IsSymm := by
  rw [affineShiftToUnit_def, IsSymm, transpose_sub, transpose_smul, transpose_smul, transpose_one,
    hA.eq]

/-- `Matrix.affineShiftToUnit` preserves Hermiticity over any `RCLike` field. -/
theorem IsHermitian.affineShiftToUnit {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (a b : ℝ) :
    (Matrix.affineShiftToUnit a b A).IsHermitian := by
  rw [IsHermitian, affineShiftToUnit_def, conjTranspose_sub, conjTranspose_smul,
    conjTranspose_smul, conjTranspose_one, star_trivial, star_trivial, hA.eq]

/-- `Matrix.affineShiftToUnit` preserves `(l, u)`-bandedness for all `l, u : ℕ`. -/
theorem IsBanded.affineShiftToUnit {n l u : ℕ} {R : Type*} [AddCommGroup R] [One R] [Module ℝ R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsBanded l u) (a b : ℝ) :
    (Matrix.affineShiftToUnit a b A).IsBanded l u := by
  rw [affineShiftToUnit_def, sub_eq_add_neg, ← neg_smul]
  exact (hA.smul _).add ((IsBanded.one n l u).smul _)

/-- Inverse reconstruction identity $A = \frac{b - a}{2} \psi_{a, b}(A) + \frac{a + b}{2} I_n$
for $a < b$. -/
theorem eq_smul_affineShiftToUnit_add_smul_one {n : ℕ} {R : Type*} [AddCommGroup R] [One R]
    [Module ℝ R] {a b : ℝ} (hab : a < b) (A : Matrix (Fin n) (Fin n) R) :
    ((b - a) / 2) • affineShiftToUnit a b A + ((a + b) / 2) • 1 = A := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [affineShiftToUnit_def, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul,
    add_assoc, ← add_smul]
  rw [show (b - a) / 2 * (2 / (b - a)) = 1 by field_simp,
    show -((b - a) / 2 * ((a + b) / (b - a))) + (a + b) / 2 = 0 by field_simp; ring,
    one_smul, zero_smul, add_zero]

/-- Exact spectral mapping under `Matrix.affineShiftToUnit` for $a < b$. -/
theorem mem_spectrum_affineShiftToUnit_iff {n : ℕ} {R : Type*} [Ring R] [Algebra ℝ R]
    {a b : ℝ} (hab : a < b) (A : Matrix (Fin n) (Fin n) R) (x : ℝ) :
    x ∈ spectrum ℝ (affineShiftToUnit a b A) ↔
      (b - a) / 2 * x + (a + b) / 2 ∈ spectrum ℝ A := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  let u : ℝˣ := Units.mk0 (2 / (b - a)) (div_ne_zero two_ne_zero hba)
  rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not]
  let M := algebraMap ℝ (Matrix (Fin n) (Fin n) R) ((b - a) / 2 * x + (a + b) / 2) - A
  have hrel : algebraMap ℝ (Matrix (Fin n) (Fin n) R) x - affineShiftToUnit a b A =
      algebraMap ℝ (Matrix (Fin n) (Fin n) R) (u : ℝ) * M := by
    simp only [M, u, Units.val_mk0, affineShiftToUnit_def, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, Matrix.one_mul, smul_sub, smul_smul]
    rw [show 2 / (b - a) * ((b - a) / 2 * x + (a + b) / 2) = x + (a + b) / (b - a) by field_simp,
      add_smul]; abel
  rw [hrel]; exact (u.isUnit.map (algebraMap ℝ (Matrix (Fin n) (Fin n) R))).mul_left_iff

/-- If $a < b$ and `spectrum ℝ A ⊆ Set.Icc a b`, then
`spectrum ℝ (affineShiftToUnit a b A) ⊆ Set.Icc (-1) 1`. -/
theorem spectrum_affineShiftToUnit_subset_Icc {n : ℕ} {R : Type*} [Ring R] [Algebra ℝ R]
    {a b : ℝ} (hab : a < b) {A : Matrix (Fin n) (Fin n) R}
    (hspec : spectrum ℝ A ⊆ Set.Icc a b) :
    spectrum ℝ (affineShiftToUnit a b A) ⊆ Set.Icc (-1 : ℝ) 1 := fun x hx ↦ by
  rcases hspec ((mem_spectrum_affineShiftToUnit_iff hab A x).mp hx) with ⟨hya, hyb⟩
  have hba : 0 < b - a := sub_pos.mpr hab; exact ⟨by nlinarith, by nlinarith⟩

/-- Continuous functional calculus under `Matrix.affineShiftToUnit` for Hermitian matrices. -/
theorem IsHermitian.cfc_eq_cfc_affineShiftToUnit {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    cfc f A =
      cfc (fun x : ℝ ↦ f ((b - a) / 2 * x + (a + b) / 2)) (Matrix.affineShiftToUnit a b A) := by
  set B := Matrix.affineShiftToUnit a b A; have hB : B.IsHermitian := hA.affineShiftToUnit a b
  let φ : ℝ → ℝ := fun x ↦ (b - a) / 2 * x + (a + b) / 2
  have hcfc_φ : cfc φ B = A := by
    rw [cfc_add B (fun x : ℝ ↦ (b - a) / 2 * x) (fun _ : ℝ ↦ (a + b) / 2)
        (B.finite_real_spectrum.continuousOn _) (B.finite_real_spectrum.continuousOn _),
      cfc_const_mul_id ((b - a) / 2) B hB.isSelfAdjoint, cfc_const ((a + b) / 2) B hB.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
    exact eq_smul_affineShiftToUnit_add_smul_one hab A
  rw [← hcfc_φ, ← cfc_comp' f φ B ((B.finite_real_spectrum.image φ).continuousOn f)
    (B.finite_real_spectrum.continuousOn φ) hB.isSelfAdjoint]

/-- Continuous functional calculus under `Matrix.affineShiftToUnit` for real symmetric matrices. -/
theorem IsSymm.cfc_eq_cfc_affineShiftToUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    cfc f A =
      cfc (fun x : ℝ ↦ f ((b - a) / 2 * x + (a + b) / 2)) (Matrix.affineShiftToUnit a b A) :=
  (isHermitian_of_isSymm_real hA).cfc_eq_cfc_affineShiftToUnit hab f

/-! ### 3. Closed-form scalar-cost CARE solution and exact Bernstein-ellipse decay -/

open scoped MatrixOrder in
/-- Closed-form scalar-cost CARE solution matrix
$P_{c, \gamma}(A) = \gamma \bigl(\sqrt{A^2 + (c / \gamma) I_n} + A\bigr)$. -/
noncomputable def closedFormCARE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c γ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := γ • (CFC.sqrt (A ^ 2 + (c / γ) • 1) + A)

open scoped MatrixOrder in
/-- Definitional formula for `Matrix.closedFormCARE`. -/
theorem closedFormCARE_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c γ : ℝ) :
    closedFormCARE A c γ = γ • (CFC.sqrt (A ^ 2 + (c / γ) • 1) + A) := rfl

/-- Symmetry of `Matrix.closedFormCARE` for any symmetric `A`. -/
theorem IsSymm.closedFormCARE {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (c γ : ℝ) :
    (Matrix.closedFormCARE A c γ).IsSymm := by
  open scoped MatrixOrder in
  rw [closedFormCARE_def]
  exact ((Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.isSymm.add hA).smul γ

/-- `cfc` representation of `Matrix.closedFormCARE` for symmetric `A` and $c, \gamma > 0$. -/
theorem closedFormCARE_eq_cfc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c γ : ℝ}
    (hA : A.IsSymm) (hc : 0 < c) (hγ : 0 < γ) :
    closedFormCARE A c γ = cfc (fun x : ℝ ↦ γ * (Real.sqrt (x ^ 2 + c / γ) + x)) A := by
  open scoped MatrixOrder in
  have hAH := isHermitian_of_isSymm_real hA
  have hA2_psd : (A ^ 2).PosSemidef := by
    rw [sq]; nth_rw 1 [← hA.eq]; rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self A
  have hsum_psd := hA2_psd.add ((PosDef.one.smul (div_pos hc hγ)).posSemidef)
  let S := cfc (fun x : ℝ ↦ Real.sqrt (x ^ 2 + c / γ)) A
  have hS_nn : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ S :=
    cfc_nonneg fun x _ ↦ Real.sqrt_nonneg (x ^ 2 + c / γ)
  have hS_sq : S * S = A ^ 2 + (c / γ) • 1 := by
    dsimp only [S]; rw [← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _)]
    have heq : (spectrum ℝ A).EqOn
        (fun x : ℝ ↦ Real.sqrt (x ^ 2 + c / γ) * Real.sqrt (x ^ 2 + c / γ))
        (fun x : ℝ ↦ x ^ 2 + c / γ) := fun x _ ↦ by
      have hpos : 0 < c / γ := div_pos hc hγ; exact Real.mul_self_sqrt (by positivity)
    rw [cfc_congr heq, cfc_add A (fun x : ℝ ↦ x ^ 2) (fun _ : ℝ ↦ c / γ)
        (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
      cfc_pow_id A 2 hAH.isSelfAdjoint, cfc_const (c / γ) A hAH.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  have hsqrt : CFC.sqrt (A ^ 2 + (c / γ) • 1) = S :=
    (CFC.sqrt_eq_iff _ _ hsum_psd.nonneg hS_nn).mpr hS_sq
  have hid : A = cfc (fun x : ℝ ↦ x) A := (cfc_id' ℝ A hAH.isSelfAdjoint).symm
  have hSA : S + A = cfc (fun x : ℝ ↦ Real.sqrt (x ^ 2 + c / γ) + x) A := by
    conv_lhs => rhs; rw [hid]
    exact (cfc_add A _ _ (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _)).symm
  rw [closedFormCARE_def, hsqrt, hSA,
    ← cfc_const_mul γ _ A (A.finite_real_spectrum.continuousOn _)]

/-- For symmetric `A` and $c, \gamma > 0$, `closedFormCARE A c γ` is strictly positive definite. -/
theorem posDef_closedFormCARE {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c γ : ℝ}
    (hA : A.IsSymm) (hc : 0 < c) (hγ : 0 < γ) : (closedFormCARE A c γ).PosDef := by
  open scoped MatrixOrder in
  rw [closedFormCARE_eq_cfc hA hc hγ, ← isStrictlyPositive_iff_posDef]
  refine (cfc_isStrictlyPositive_iff _ A (A.finite_real_spectrum.continuousOn _)
    (isHermitian_of_isSymm_real hA).isSelfAdjoint).mpr fun x _ ↦ ?_
  have hα : 0 < c / γ := div_pos hc hγ
  have hlt : |x| < Real.sqrt (x ^ 2 + c / γ) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  exact mul_pos hγ (by linarith [neg_le_abs x])

private lemma inv_smul_one_real {n : ℕ} {γ : ℝ} (hγ : γ ≠ 0) :
    (γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = γ⁻¹ • 1 :=
  inv_eq_right_inv <| by rw [smul_mul_smul_comm, mul_inv_cancel₀ hγ, Matrix.mul_one, one_smul]

/-- For symmetric `A` and $c, \gamma > 0$, `closedFormCARE A c γ` solves the algebraic Riccati
equation `IsContinuousARE A 1 (γ • 1) (c • 1)`. -/
theorem isContinuousARE_closedFormCARE {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c γ : ℝ}
    (hA : A.IsSymm) (hc : 0 < c) (hγ : 0 < γ) :
    IsContinuousARE A (1 : Matrix (Fin n) (Fin n) ℝ) (γ • 1) (c • 1) (closedFormCARE A c γ) := by
  have hAH := isHermitian_of_isSymm_real hA
  refine isContinuousARE_iff.mpr ⟨hA.closedFormCARE c γ, ?_⟩
  let f : ℝ → ℝ := fun x ↦ γ * (Real.sqrt (x ^ 2 + c / γ) + x)
  have hcont (h : ℝ → ℝ) : ContinuousOn h (spectrum ℝ A) := A.finite_real_spectrum.continuousOn h
  simp only [careResidual_def, inv_smul_one_real hγ.ne', transpose_one, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, hA.eq, closedFormCARE_eq_cfc hA hc hγ]
  change A * cfc f A + cfc f A * A - γ⁻¹ • (cfc f A * cfc f A) + c • 1 = 0
  have hid : A = cfc (fun x : ℝ ↦ x) A := (cfc_id' ℝ A hAH.isSelfAdjoint).symm
  have h1 := (congr_arg (· * cfc f A) hid).trans (cfc_mul _ _ A (hcont _) (hcont _)).symm
  have h2 := (congr_arg (cfc f A * ·) hid).trans (cfc_mul _ _ A (hcont _) (hcont _)).symm
  have h3 : γ⁻¹ • (cfc f A * cfc f A) = cfc (fun x : ℝ ↦ γ⁻¹ * (f x * f x)) A := by
    rw [← cfc_mul _ _ A (hcont _) (hcont _), ← cfc_const_mul _ _ A (hcont _)]
  have h4 : (c • (1 : Matrix (Fin n) (Fin n) ℝ)) = cfc (fun _ : ℝ ↦ c) A := by
    rw [cfc_const c A hAH.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rw [h1, h2, h3, h4, ← cfc_add A _ _ (hcont _) (hcont _), ← cfc_sub _ _ A (hcont _) (hcont _),
    ← cfc_add A _ _ (hcont _) (hcont _)]
  have hzero : (spectrum ℝ A).EqOn
      (fun x : ℝ ↦ x * f x + f x * x - γ⁻¹ * (f x * f x) + c) (fun _ : ℝ ↦ 0) := fun x _ ↦ by
    dsimp only [f]; have hα : 0 < c / γ := div_pos hc hγ; set s := Real.sqrt (x ^ 2 + c / γ)
    have hs : γ * s ^ 2 = γ * x ^ 2 + c := by
      have hsq : s ^ 2 = x ^ 2 + c / γ := Real.sq_sqrt (by positivity)
      have hγ0 : γ ≠ 0 := hγ.ne'; rw [hsq]; field_simp
    have hγ0 : γ ≠ 0 := hγ.ne'
    calc x * (γ * (s + x)) + (γ * (s + x)) * x - γ⁻¹ * (γ * (s + x) * (γ * (s + x))) + c
        = -(γ * s ^ 2) + γ * x ^ 2 + c := by field_simp; ring
      _ = 0 := by linarith
  rw [cfc_congr hzero, cfc_const_zero]

private lemma isStabilizingCARE_of_posSemidef_scalar {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hP : P.PosSemidef)
    (hcare : IsContinuousARE A (1 : Matrix (Fin n) (Fin n) ℝ) (γ • 1) (c • 1) P) :
    IsStabilizingCARE A (1 : Matrix (Fin n) (Fin n) ℝ) (γ • 1) (c • 1) P := by
  obtain ⟨hPsymm, hres⟩ := isContinuousARE_iff.mp hcare
  set M := careClosedLoop A (1 : Matrix (Fin n) (Fin n) ℝ) (γ • 1) P
  have hM : M = A - γ⁻¹ • P := by
    simp [M, careClosedLoop_def, careGain_def, inv_smul_one_real hγ.ne']
  let C : Matrix (Fin n) (Fin n) ℝ := Real.sqrt c • 1
  have hDet : M.IsHurwitzDetectable C := isHurwitzDetectable_of_isUnit_right M <|
    (isUnit_iff_isUnit_det C).mpr
      (by simp [C, isUnit_iff_ne_zero, pow_ne_zero n (Real.sqrt_pos.mpr hc).ne'])
  let G : Matrix (Fin n) (Fin n) ℝ := γ⁻¹ • (Pᵀ * P)
  have hG_psd : G.PosSemidef := by
    dsimp only [G]; rw [← conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_conjTranspose_mul_self P).smul (inv_pos.mpr hγ).le
  have hres' : Aᵀ * P + P * A - γ⁻¹ • (P * P) + c • 1 = 0 := by
    simpa only [careResidual_def, inv_smul_one_real hγ.ne', transpose_one, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul] using hres
  have hLyap : Mᵀ * P + P * M = -(Cᵀ * C + G) := by
    have hCTC : Cᵀ * C = c • 1 := by
      dsimp only [C]; rw [transpose_smul, transpose_one, smul_mul_smul_comm, Matrix.mul_one,
        Real.mul_self_sqrt hc.le]
    rw [hM, hCTC, show G = γ⁻¹ • (P * P) by dsimp [G]; rw [hPsymm.eq], transpose_sub,
      transpose_smul, hPsymm.eq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    calc Aᵀ * P - γ⁻¹ • (P * P) + (P * A - γ⁻¹ • (P * P))
        = (Aᵀ * P + P * A - γ⁻¹ • (P * P) + c • 1) - (c • 1 + γ⁻¹ • (P * P)) := by abel
      _ = -(c • 1 + γ⁻¹ • (P * P)) := by rw [hres', zero_sub]
  exact isStabilizingCARE_iff.mpr
    ⟨hcare, isHurwitzStable_of_lyapunov_of_isHurwitzDetectable hDet hP hG_psd hLyap⟩

/-- **Stabilizing CARE property of `Matrix.closedFormCARE`**. -/
theorem isStabilizingCARE_closedFormCARE {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c γ : ℝ}
    (hA : A.IsSymm) (hc : 0 < c) (hγ : 0 < γ) :
    IsStabilizingCARE A (1 : Matrix (Fin n) (Fin n) ℝ) (γ • 1) (c • 1) (closedFormCARE A c γ) :=
  isStabilizingCARE_of_posSemidef_scalar hc hγ (posDef_closedFormCARE hA hc hγ).posSemidef
    (isContinuousARE_closedFormCARE hA hc hγ)

/-- **Uniqueness of `Matrix.closedFormCARE` among symmetric positive semidefinite CARE solutions**.
-/
theorem eq_closedFormCARE_of_posSemidef_isContinuousARE {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    {c γ : ℝ} (hA : A.IsSymm) (hc : 0 < c) (hγ : 0 < γ) (hP : P.PosSemidef)
    (hcare : IsContinuousARE A (1 : Matrix (Fin n) (Fin n) ℝ) (γ • 1) (c • 1) P) :
    P = closedFormCARE A c γ :=
  eq_of_isStabilizingCARE (isSymm_one.smul γ)
    (isStabilizingCARE_of_posSemidef_scalar hc hγ hP hcare)
    (isStabilizingCARE_closedFormCARE hA hc hγ)

/-- Bernstein-ellipse parameter $\theta(a, b, c, \gamma)$ for scalar-cost CARE decay. -/
noncomputable def careDecayTheta (a b c γ : ℝ) : ℝ :=
  (2 / (γ * (b - a) ^ 2)) * (Real.sqrt ((a ^ 2 * γ + c) * (b ^ 2 * γ + c)) + a * b * γ + c)

/-- Definitional formula for `Matrix.careDecayTheta`. -/
theorem careDecayTheta_def (a b c γ : ℝ) :
    careDecayTheta a b c γ = (2 / (γ * (b - a) ^ 2)) *
      (Real.sqrt ((a ^ 2 * γ + c) * (b ^ 2 * γ + c)) + a * b * γ + c) := rfl

/-- For $a < b$ and $c, \gamma > 0$, `careDecayTheta a b c γ` is strictly positive. -/
theorem careDecayTheta_pos {a b c γ : ℝ} (hab : a < b) (hc : 0 < c) (hγ : 0 < γ) :
    0 < careDecayTheta a b c γ := by
  rw [careDecayTheta_def]; have hba : 0 < b - a := sub_pos.mpr hab
  have hdisc : (a ^ 2 * γ + c) * (b ^ 2 * γ + c) - (a * b * γ + c) ^ 2 = c * γ * (b - a) ^ 2 := by
    ring
  have hlt : |a * b * γ + c| < Real.sqrt ((a ^ 2 * γ + c) * (b ^ 2 * γ + c)) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _)
      (by nlinarith [mul_pos (mul_pos hc hγ) (sq_pos_of_pos hba)])
  exact mul_pos (by positivity) (by linarith [neg_le_abs (a * b * γ + c)])

/-- Bernstein-ellipse sum of semi-axes $\chi(a, b, c, \gamma) = \sqrt{\theta} + \sqrt{\theta + 1}$.
-/
noncomputable def careDecayChi (a b c γ : ℝ) : ℝ :=
  Real.sqrt (careDecayTheta a b c γ) + Real.sqrt (careDecayTheta a b c γ + 1)

/-- Definitional formula for `Matrix.careDecayChi`. -/
theorem careDecayChi_def (a b c γ : ℝ) :
    careDecayChi a b c γ =
      Real.sqrt (careDecayTheta a b c γ) + Real.sqrt (careDecayTheta a b c γ + 1) := rfl

/-- For $a < b$ and $c, \gamma > 0$, `1 < careDecayChi a b c γ`. -/
theorem one_lt_careDecayChi {a b c γ : ℝ} (hab : a < b) (hc : 0 < c) (hγ : 0 < γ) :
    1 < careDecayChi a b c γ := by
  have hθ := careDecayTheta_pos hab hc hγ
  have h1 := Real.lt_sqrt_of_sq_lt (by linarith : 1 ^ 2 < careDecayTheta a b c γ + 1)
  rw [careDecayChi_def]; linarith [Real.sqrt_pos.mpr hθ]

/-- Off-diagonal geometric decay rate $\rho(a, b, c, \gamma, p) = \chi^{-1 / p}$. -/
noncomputable def careDecayRho (a b c γ : ℝ) (p : ℕ) : ℝ :=
  (careDecayChi a b c γ) ^ (-(1 : ℝ) / (p : ℝ))

/-- Definitional formula for `Matrix.careDecayRho`. -/
theorem careDecayRho_def (a b c γ : ℝ) (p : ℕ) :
    careDecayRho a b c γ p = (careDecayChi a b c γ) ^ (-(1 : ℝ) / (p : ℝ)) := rfl

/-- For $a < b$, $c, \gamma > 0$, and $p \ge 1$, `careDecayRho a b c γ p ∈ Set.Ioo 0 1`. -/
theorem careDecayRho_mem_Ioo {a b c γ : ℝ} {p : ℕ} (hab : a < b) (hc : 0 < c) (hγ : 0 < γ)
    (hp : 1 ≤ p) : careDecayRho a b c γ p ∈ Set.Ioo 0 1 := by
  have hχ := one_lt_careDecayChi hab hc hγ; rw [careDecayRho_def]
  exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans hχ) _, Real.rpow_lt_one_of_one_lt_of_neg hχ
    (div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr hp))⟩

private lemma inv_careDecayChi {a b c γ : ℝ} (hab : a < b) (hc : 0 < c) (hγ : 0 < γ) :
    (careDecayChi a b c γ)⁻¹ =
      Real.sqrt (careDecayTheta a b c γ + 1) - Real.sqrt (careDecayTheta a b c γ) := by
  have hθ := careDecayTheta_pos hab hc hγ; refine inv_eq_of_mul_eq_one_right ?_
  rw [careDecayChi_def]; nlinarith [Real.sq_sqrt hθ.le,
    Real.sq_sqrt (show 0 ≤ careDecayTheta a b c γ + 1 by linarith)]

/-- Semi-major axis of `careDecayChi a b c γ`: $a_\chi = \sqrt{\theta + 1}$. -/
theorem bernsteinSemiMajor_careDecayChi {a b c γ : ℝ} (hab : a < b) (hc : 0 < c) (hγ : 0 < γ) :
    Complex.bernsteinSemiMajor (careDecayChi a b c γ) = Real.sqrt (careDecayTheta a b c γ + 1) := by
  rw [Complex.bernsteinSemiMajor_def, inv_careDecayChi hab hc hγ, careDecayChi_def]; ring

/-- Semi-minor axis of `careDecayChi a b c γ`: $b_\chi = \sqrt{\theta}$. -/
theorem bernsteinSemiMinor_careDecayChi {a b c γ : ℝ} (hab : a < b) (hc : 0 < c) (hγ : 0 < γ) :
    Complex.bernsteinSemiMinor (careDecayChi a b c γ) = Real.sqrt (careDecayTheta a b c γ) := by
  rw [Complex.bernsteinSemiMinor_def, inv_careDecayChi hab hc hγ, careDecayChi_def]; ring

/-- Shifted complex CARE symbol $F_{a, b, c, \gamma}(z)$. -/
noncomputable def careShiftedComplexFun (a b c γ : ℝ) (z : ℂ) : ℂ :=
  (γ : ℂ) * (((((b - a : ℝ) / 2 : ℂ) * z + ((a + b : ℝ) / 2 : ℂ)) ^ 2 + ((c / γ : ℝ) : ℂ)) ^
    (1 / 2 : ℂ) + (((b - a : ℝ) / 2 : ℂ) * z + ((a + b : ℝ) / 2 : ℂ)))

/-- Definitional formula for `Matrix.careShiftedComplexFun`. -/
theorem careShiftedComplexFun_def (a b c γ : ℝ) (z : ℂ) :
    careShiftedComplexFun a b c γ z =
      (γ : ℂ) * (((((b - a : ℝ) / 2 : ℂ) * z + ((a + b : ℝ) / 2 : ℂ)) ^ 2 + ((c / γ : ℝ) : ℂ)) ^
        (1 / 2 : ℂ) + (((b - a : ℝ) / 2 : ℂ) * z + ((a + b : ℝ) / 2 : ℂ))) := rfl

/-- On $\mathbb{R}$, `careShiftedComplexFun` agrees with the real CARE symbol ($c, \gamma > 0$). -/
theorem careShiftedComplexFun_ofReal {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (a b x : ℝ) :
    careShiftedComplexFun a b c γ (x : ℂ) =
      ((γ * (Real.sqrt (((b - a) / 2 * x + (a + b) / 2) ^ 2 + c / γ) +
        ((b - a) / 2 * x + (a + b) / 2)) : ℝ) : ℂ) := by
  set y : ℝ := (b - a) / 2 * x + (a + b) / 2
  have hy_nn : 0 ≤ y ^ 2 + c / γ := add_nonneg (sq_nonneg y) (div_pos hc hγ).le
  rw [careShiftedComplexFun_def,
    show ((b - a : ℝ) / 2 : ℂ) * (x : ℂ) + ((a + b : ℝ) / 2 : ℂ) = (y : ℂ) by
      simp only [y]; push_cast; ring,
    show (y : ℂ) ^ 2 + ((c / γ : ℝ) : ℂ) = ((y ^ 2 + c / γ : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hy_nn (1 / 2 : ℝ), ← Real.sqrt_eq_rpow]
  simp only [y]; push_cast; ring

private lemma care_ellipse_focal_identity {a b c γ : ℝ} (hab : a < b) (hc : 0 < c) (hγ : 0 < γ) :
    (Real.sqrt γ * (a + b) / (2 * Real.sqrt c)) ^ 2 /
        (Real.sqrt γ * (b - a) / (2 * Real.sqrt c) * Real.sqrt (careDecayTheta a b c γ + 1)) ^ 2 +
      1 / (Real.sqrt γ * (b - a) / (2 * Real.sqrt c) * Real.sqrt (careDecayTheta a b c γ)) ^ 2 =
      1 := by
  set θ := careDecayTheta a b c γ; have hba : 0 < b - a := sub_pos.mpr hab
  have hθ : 0 < θ := careDecayTheta_pos hab hc hγ; have hθ1 : 0 < θ + 1 := by linarith
  let S := Real.sqrt ((a ^ 2 * γ + c) * (b ^ 2 * γ + c))
  have hS_sq : S ^ 2 = (a ^ 2 * γ + c) * (b ^ 2 * γ + c) := Real.sq_sqrt (by positivity)
  have hθ_def : γ * (b - a) ^ 2 * θ = 2 * (S + a * b * γ + c) := by
    have hne : γ * (b - a) ^ 2 ≠ 0 := (mul_pos hγ (sq_pos_of_pos hba)).ne'
    change γ * (b - a) ^ 2 * careDecayTheta a b c γ = 2 * (S + a * b * γ + c)
    rw [careDecayTheta_def]; dsimp only [S]; field_simp
  have hquad : γ * (b - a) ^ 2 * θ ^ 2 - 4 * (a * b * γ + c) * θ - 4 * c = 0 := by
    have hsq : (γ * (b - a) ^ 2 * θ - 2 * (a * b * γ + c)) ^ 2 = 4 * S ^ 2 := by
      rw [show γ * (b - a) ^ 2 * θ - 2 * (a * b * γ + c) = 2 * S by linarith]; ring
    exact (mul_eq_zero.mp (by linear_combination hsq + 4 * hS_sq :
      γ * (b - a) ^ 2 * (γ * (b - a) ^ 2 * θ ^ 2 - 4 * (a * b * γ + c) * θ - 4 * c) = 0)
      ).resolve_left (mul_pos hγ (sq_pos_of_pos hba)).ne'
  have hc0 := hc.ne'; have hγ0 := hγ.ne'; have hba0 := hba.ne'
  have hθ0 := hθ.ne'; have hθ10 := hθ1.ne'
  have ht1 : (Real.sqrt γ * (a + b) / (2 * Real.sqrt c)) ^ 2 /
      (Real.sqrt γ * (b - a) / (2 * Real.sqrt c) * Real.sqrt (θ + 1)) ^ 2 =
      (a + b) ^ 2 / ((b - a) ^ 2 * (θ + 1)) := by
    simp only [mul_pow, div_pow, Real.sq_sqrt hγ.le, Real.sq_sqrt hc.le, Real.sq_sqrt hθ1.le]
    field_simp
  have ht2 : 1 / (Real.sqrt γ * (b - a) / (2 * Real.sqrt c) * Real.sqrt θ) ^ 2 =
      (4 * c) / (γ * (b - a) ^ 2 * θ) := by
    simp only [mul_pow, div_pow, Real.sq_sqrt hγ.le, Real.sq_sqrt hc.le, Real.sq_sqrt hθ.le]
    field_simp; ring
  rw [ht1, ht2]; field_simp; linear_combination -hquad

private lemma cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  by_cases hw : w = 0
  · rw [hw, Complex.zero_cpow (by norm_num), zero_pow two_ne_zero]
  · rw [sq, ← Complex.cpow_add _ _ hw, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.cpow_one]

private lemma cpow_half_re_nonneg (w : ℂ) : 0 ≤ (w ^ (1 / 2 : ℂ)).re := by
  by_cases hw : w = 0
  · rw [hw, Complex.zero_cpow (by norm_num), Complex.zero_re]
  · rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re,
      show (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, mul_comm,
          Complex.im_ofReal_mul, Complex.log_im]; ring]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith [Complex.arg_le_pi w]⟩)

private lemma ofReal_pos_mul_cpow_half {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ((r : ℂ) * w) ^ (1 / 2 : ℂ) = ((Real.sqrt r : ℝ) : ℂ) * w ^ (1 / 2 : ℂ) := by
  by_cases hw : w = 0
  · simp [hw]
  · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hw), Complex.log_ofReal_mul hr hw, add_mul,
      Complex.exp_add, ← Complex.cpow_def_of_ne_zero hw, Complex.ofReal_log hr.le,
      ← Complex.cpow_def_of_ne_zero hr0, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hr.le (1 / 2 : ℝ), ← Real.sqrt_eq_rpow]

private lemma care_rescaled_radicand {a b c γ : ℝ} (hab : a < b) (hc : 0 < c) (hγ : 0 < γ)
    (z : ℂ) :
    let θ := careDecayTheta a b c γ
    let m := Real.sqrt γ * (b - a) / (2 * Real.sqrt c)
    let q := Real.sqrt γ * (a + b) / (2 * Real.sqrt c)
    let ζ : ℂ := (m : ℂ) * z + (q : ℂ)
    (((b - a : ℝ) / 2 : ℂ) * z + ((a + b : ℝ) / 2 : ℂ)) = ((Real.sqrt (c / γ) : ℝ) : ℂ) * ζ ∧
      (((b - a : ℝ) / 2 : ℂ) * z + ((a + b : ℝ) / 2 : ℂ)) ^ 2 + ((c / γ : ℝ) : ℂ) =
        ((c / γ : ℝ) : ℂ) * (ζ ^ 2 + 1) ∧
      (ζ.re - q) ^ 2 / (m * Real.sqrt (θ + 1)) ^ 2 + ζ.im ^ 2 / (m * Real.sqrt θ) ^ 2 =
        (z.re / Complex.bernsteinSemiMajor (careDecayChi a b c γ)) ^ 2 +
          (z.im / Complex.bernsteinSemiMinor (careDecayChi a b c γ)) ^ 2 := by
  intro θ m q ζ
  have hm : 0 < m := div_pos (mul_pos (Real.sqrt_pos.mpr hγ) (sub_pos.mpr hab))
    (mul_pos two_pos (Real.sqrt_pos.mpr hc))
  have hy : ((b - a : ℝ) / 2 : ℂ) * z + ((a + b : ℝ) / 2 : ℂ) =
      ((Real.sqrt (c / γ) : ℝ) : ℂ) * ζ := by
    rw [Real.sqrt_div hc.le γ]; dsimp only [ζ, m, q]
    have hc0 : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
    have hγ0 : (Real.sqrt γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hγ).ne'
    push_cast; field_simp
  have hs2 : ((Real.sqrt (c / γ) : ℝ) : ℂ) ^ 2 = ((c / γ : ℝ) : ℂ) := by
    norm_cast; exact Real.sq_sqrt (div_pos hc hγ).le
  refine ⟨hy, ?_, ?_⟩
  · calc (((b - a : ℝ) / 2 : ℂ) * z + ((a + b : ℝ) / 2 : ℂ)) ^ 2 + ((c / γ : ℝ) : ℂ)
        = ((Real.sqrt (c / γ) : ℝ) : ℂ) ^ 2 * ζ ^ 2 + ((c / γ : ℝ) : ℂ) := by rw [hy]; ring
      _ = ((c / γ : ℝ) : ℂ) * (ζ ^ 2 + 1) := by rw [hs2]; ring
  · rw [bernsteinSemiMajor_careDecayChi hab hc hγ, bernsteinSemiMinor_careDecayChi hab hc hγ,
      show ζ.re - q = m * z.re by simp [ζ], show ζ.im = m * z.im by simp [ζ], ← div_pow, ← div_pow,
      mul_div_mul_left _ _ hm.ne', mul_div_mul_left _ _ hm.ne']

private lemma slit_cond_of_focal_ellipse {A_e B_e q : ℝ} {ζ : ℂ} (hB : 0 < B_e)
    (hfoc : q ^ 2 / A_e ^ 2 + 1 / B_e ^ 2 = 1) :
    ((ζ.re - q) ^ 2 / A_e ^ 2 + ζ.im ^ 2 / B_e ^ 2 < 1 →
        0 < (ζ ^ 2 + 1).re ∨ (ζ ^ 2 + 1).im ≠ 0) ∧
      ((ζ.re - q) ^ 2 / A_e ^ 2 + ζ.im ^ 2 / B_e ^ 2 ≤ 1 →
        0 ≤ (ζ ^ 2 + 1).re ∨ (ζ ^ 2 + 1).im ≠ 0) := by
  have him_eq : (ζ ^ 2 + 1).im = 2 * ζ.re * ζ.im := by
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, add_zero]; ring
  have hre_eq : (ζ ^ 2 + 1).re = ζ.re ^ 2 - ζ.im ^ 2 + 1 := by
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re]
  refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · by_cases him0 : (ζ ^ 2 + 1).im = 0
    · refine Or.inl ?_; rw [hre_eq]
      rcases mul_eq_zero.mp (him_eq ▸ him0) with h2u | hv0
      · have hu0 : ζ.re = 0 := (mul_eq_zero.mp h2u).resolve_left two_ne_zero
        rw [hu0, zero_sub, neg_sq] at hlt
        have := (div_lt_div_iff_of_pos_right (sq_pos_of_pos hB)).mp (by linarith :
          ζ.im ^ 2 / B_e ^ 2 < 1 / B_e ^ 2)
        rw [hu0]; linarith
      · rw [hv0]; nlinarith [sq_nonneg ζ.re]
    · exact Or.inr him0
  · by_cases him0 : (ζ ^ 2 + 1).im = 0
    · refine Or.inl ?_; rw [hre_eq]
      rcases mul_eq_zero.mp (him_eq ▸ him0) with h2u | hv0
      · have hu0 : ζ.re = 0 := (mul_eq_zero.mp h2u).resolve_left two_ne_zero
        rw [hu0, zero_sub, neg_sq] at hle
        have := (div_le_div_iff_of_pos_right (sq_pos_of_pos hB)).mp (by linarith :
          ζ.im ^ 2 / B_e ^ 2 ≤ 1 / B_e ^ 2)
        rw [hu0]; linarith
      · rw [hv0]; nlinarith [sq_nonneg ζ.re]
    · exact Or.inr him0

/-- On `Complex.bernsteinEllipse (careDecayChi a b c γ)`, the radicand of `careShiftedComplexFun`
lies in `Complex.slitPlane`. -/
theorem care_radicand_mem_slitPlane {a b c γ : ℝ} (hab : a < b) (hc : 0 < c) (hγ : 0 < γ)
    {z : ℂ} (hz : z ∈ Complex.bernsteinEllipse (careDecayChi a b c γ)) :
    ((((b - a : ℝ) / 2 : ℂ) * z + ((a + b : ℝ) / 2 : ℂ)) ^ 2 + ((c / γ : ℝ) : ℂ)) ∈
      Complex.slitPlane := by
  obtain ⟨-, hrad, hell⟩ := care_rescaled_radicand hab hc hγ z
  have hm : 0 < Real.sqrt γ * (b - a) / (2 * Real.sqrt c) := div_pos
    (mul_pos (Real.sqrt_pos.mpr hγ) (sub_pos.mpr hab)) (mul_pos two_pos (Real.sqrt_pos.mpr hc))
  have hB := mul_pos hm (Real.sqrt_pos.mpr (careDecayTheta_pos hab hc hγ))
  have hα : 0 < c / γ := div_pos hc hγ
  rw [hrad, Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  rcases (slit_cond_of_focal_ellipse hB (care_ellipse_focal_identity hab hc hγ)).1
    (hell.trans_lt ((Complex.mem_bernsteinEllipse_iff (one_lt_careDecayChi hab hc hγ)).mp hz))
    with hpos | hne
  · exact Or.inl (mul_pos hα hpos)
  · exact Or.inr (mul_ne_zero hα.ne' hne)

/-- `careShiftedComplexFun` is complex differentiable on `Complex.bernsteinEllipse χ`. -/
theorem differentiableOn_careShiftedComplexFun {a b c γ : ℝ} (hab : a < b) (hc : 0 < c)
    (hγ : 0 < γ) :
    DifferentiableOn ℂ (careShiftedComplexFun a b c γ)
      (Complex.bernsteinEllipse (careDecayChi a b c γ)) := by
  let g : ℂ → ℂ := fun z ↦
    (((b - a : ℝ) / 2 : ℂ) * z + ((a + b : ℝ) / 2 : ℂ)) ^ 2 + ((c / γ : ℝ) : ℂ)
  have hg : DifferentiableOn ℂ g (Complex.bernsteinEllipse (careDecayChi a b c γ)) := by fun_prop
  exact DifferentiableOn.const_mul
    ((hg.cpow (differentiableOn_const _) fun _ hz ↦
      care_radicand_mem_slitPlane hab hc hγ hz).add (by fun_prop)) (γ : ℂ)

/-- `careShiftedComplexFun` is continuous on `closure (Complex.bernsteinEllipse χ)`. -/
theorem continuousOn_closure_careShiftedComplexFun {a b c γ : ℝ} (hab : a < b) (hc : 0 < c)
    (hγ : 0 < γ) :
    ContinuousOn (careShiftedComplexFun a b c γ)
      (closure (Complex.bernsteinEllipse (careDecayChi a b c γ))) := by
  let rad : ℂ → ℂ := fun z ↦
    (((b - a : ℝ) / 2 : ℂ) * z + ((a + b : ℝ) / 2 : ℂ)) ^ 2 + ((c / γ : ℝ) : ℂ)
  have hrad_cont : Continuous rad := by fun_prop
  refine ContinuousOn.mul continuousOn_const (ContinuousOn.add (fun z hz ↦ ?_) (by fun_prop))
  obtain ⟨-, hrad, hell⟩ := care_rescaled_radicand hab hc hγ z
  have hm : 0 < Real.sqrt γ * (b - a) / (2 * Real.sqrt c) := div_pos
    (mul_pos (Real.sqrt_pos.mpr hγ) (sub_pos.mpr hab)) (mul_pos two_pos (Real.sqrt_pos.mpr hc))
  have hB := mul_pos hm (Real.sqrt_pos.mpr (careDecayTheta_pos hab hc hγ))
  have hα : 0 < c / γ := div_pos hc hγ
  have hcond : 0 ≤ (rad z).re ∨ (rad z).im ≠ 0 := by
    rw [show rad z = _ from hrad, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rcases (slit_cond_of_focal_ellipse hB (care_ellipse_focal_identity hab hc hγ)).2
      (hell.trans_le
        ((Complex.mem_closure_bernsteinEllipse_iff (one_lt_careDecayChi hab hc hγ)).mp hz))
      with hnn | hne
    · exact Or.inl (mul_nonneg hα.le hnn)
    · exact Or.inr (mul_ne_zero hα.ne' hne)
  exact ((Complex.continuousAt_cpow_const_of_re_pos hcond (by norm_num)).comp
    hrad_cont.continuousAt).continuousWithinAt

private lemma conf_ellipse_minor_le {u v b₁ b₂ : ℝ} (hu : 0 < u) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (h1 : u ^ 2 / b₁ ^ 2 + v ^ 2 / (b₁ ^ 2 + 1) = 1)
    (h2 : u ^ 2 / b₂ ^ 2 + v ^ 2 / (b₂ ^ 2 + 1) ≤ 1) : b₁ ≤ b₂ := by
  by_contra! hgt
  have hlt1 : u ^ 2 / b₁ ^ 2 < u ^ 2 / b₂ ^ 2 :=
    div_lt_div_of_pos_left (sq_pos_of_pos hu) (sq_pos_of_pos hb₂)
      (pow_lt_pow_left₀ hgt hb₂.le two_ne_zero)
  have hle2 : v ^ 2 / (b₁ ^ 2 + 1) ≤ v ^ 2 / (b₂ ^ 2 + 1) :=
    div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) (by nlinarith)
  have := hb₁; linarith

private lemma conf_ellipse_upper_bound {A_e B_e q u v : ℝ} (hA : 0 < A_e) (hB : 0 < B_e)
    (hBA : B_e < A_e) (hup : 0 < A_e + q) (hu0 : 0 < u)
    (hfoc : q ^ 2 / A_e ^ 2 + 1 / B_e ^ 2 = 1)
    (hζ : (u - q) ^ 2 / A_e ^ 2 + v ^ 2 / B_e ^ 2 ≤ 1) :
    u ^ 2 / (A_e + q) ^ 2 + v ^ 2 / ((A_e + q) ^ 2 + 1) ≤ 1 := by
  have hu_le : u ≤ A_e + q := by
    have h1 : (u - q) ^ 2 ≤ A_e ^ 2 := (div_le_one (sq_pos_of_pos hA)).mp
      (by linarith [div_nonneg (sq_nonneg v) (sq_nonneg B_e)])
    have h2 : |u - q| ≤ A_e := by rw [← sq_abs] at h1; nlinarith [abs_nonneg (u - q)]
    linarith [(abs_le.mp h2).2]
  have hBA_lt : B_e ^ 2 / A_e ^ 2 < 1 :=
    (div_lt_one (sq_pos_of_pos hA)).mpr (pow_lt_pow_left₀ hBA hB.le two_ne_zero)
  have hA0 := hA.ne'; have hB0 := hB.ne'; have hup0 := hup.ne'
  have hfoc_poly : B_e ^ 2 * (A_e ^ 2 - q ^ 2) - A_e ^ 2 = 0 := by field_simp at hfoc; linarith
  have hv_bd : v ^ 2 ≤ (B_e ^ 2 / A_e ^ 2) * (A_e ^ 2 - (u - q) ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_left (by linarith : v ^ 2 / B_e ^ 2 ≤ 1 - (u - q) ^ 2 / A_e ^ 2)
      (sq_pos_of_pos hB).le
    calc v ^ 2 = B_e ^ 2 * (v ^ 2 / B_e ^ 2) := by field_simp
      _ ≤ B_e ^ 2 * (1 - (u - q) ^ 2 / A_e ^ 2) := h2
      _ = (B_e ^ 2 / A_e ^ 2) * (A_e ^ 2 - (u - q) ^ 2) := by field_simp
  have hfact : (((A_e + q) ^ 2 + 1) / (A_e + q) ^ 2) * ((A_e + q) ^ 2 - u ^ 2) -
        (B_e ^ 2 / A_e ^ 2) * (A_e ^ 2 - (u - q) ^ 2) =
      (A_e + q - u) * (A_e + q + (1 + 1 / (A_e + q) ^ 2 - B_e ^ 2 / A_e ^ 2) * u) := by
    field_simp; linear_combination (A_e + q) * (u - (A_e + q)) * hfoc_poly
  have hgap_nn : 0 ≤ (((A_e + q) ^ 2 + 1) / (A_e + q) ^ 2) * ((A_e + q) ^ 2 - u ^ 2) -
      (B_e ^ 2 / A_e ^ 2) * (A_e ^ 2 - (u - q) ^ 2) := by
    rw [hfact]; have : 0 < 1 + 1 / (A_e + q) ^ 2 - B_e ^ 2 / A_e ^ 2 := by
      have : 0 < 1 / (A_e + q) ^ 2 := by positivity
      linarith
    exact mul_nonneg (sub_nonneg.mpr hu_le) (by positivity)
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  have hrhs : (1 - u ^ 2 / (A_e + q) ^ 2) * ((A_e + q) ^ 2 + 1) =
      (((A_e + q) ^ 2 + 1) / (A_e + q) ^ 2) * ((A_e + q) ^ 2 - u ^ 2) := by field_simp
  linarith

private lemma norm_W_le_of_ellipse {A_e B_e q : ℝ} {ζ : ℂ} (hA : 0 < A_e) (hB : 0 < B_e)
    (hBA : B_e < A_e) (hfoc : q ^ 2 / A_e ^ 2 + 1 / B_e ^ 2 = 1)
    (hζ : (ζ.re - q) ^ 2 / A_e ^ 2 + ζ.im ^ 2 / B_e ^ 2 ≤ 1) :
    ‖(ζ ^ 2 + 1) ^ (1 / 2 : ℂ) + ζ‖ ≤ Real.sqrt ((A_e + q) ^ 2 + 1) + (A_e + q) := by
  have hup_pos : 0 < A_e + q := by
    have : |q| ^ 2 < A_e ^ 2 := by
      rw [sq_abs, ← div_lt_one (sq_pos_of_pos hA)]
      have : 0 < 1 / B_e ^ 2 := by positivity
      linarith
    have : |q| < A_e := by nlinarith [abs_nonneg q]
    linarith [neg_le_abs q]
  let R : ℝ := Real.sqrt ((A_e + q) ^ 2 + 1) + (A_e + q)
  have hR_gt : 1 < R := by
    dsimp [R]; linarith [Real.lt_sqrt_of_sq_lt (by nlinarith : 1 ^ 2 < (A_e + q) ^ 2 + 1)]
  let S : ℂ := (ζ ^ 2 + 1) ^ (1 / 2 : ℂ); let W : ℂ := S + ζ
  have hmul : W * (S - ζ) = 1 := by dsimp [W, S]; linear_combination cpow_half_sq (ζ ^ 2 + 1)
  have hWinv : W⁻¹ = S - ζ := inv_eq_of_mul_eq_one_right hmul
  set r : ℝ := ‖W‖; have hr_pos : 0 < r := norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one hmul)
  have hnsq : Complex.normSq W = r ^ 2 := Complex.normSq_eq_norm_sq W
  have hW_re_nn : 0 ≤ W.re := by
    have hsum : W.re + (W⁻¹).re = 2 * S.re := by
      simpa using congr_arg Complex.re (show W + W⁻¹ = 2 * S by rw [hWinv]; dsimp [W]; ring)
    rw [Complex.inv_re, hnsq] at hsum
    have h1 : W.re * (r ^ 2 + 1) = 2 * S.re * r ^ 2 := by field_simp at hsum; linarith
    have := cpow_half_re_nonneg (ζ ^ 2 + 1)
    exact nonneg_of_mul_nonneg_left (by rw [h1]; positivity) (by positivity : 0 < r ^ 2 + 1)
  have hdiff : W - W⁻¹ = 2 * ζ := by rw [hWinv]; dsimp [W]; ring
  have hre_eq : W.re * (r ^ 2 - 1) = 2 * ζ.re * r ^ 2 := by
    have h : W.re - W.re / r ^ 2 = 2 * ζ.re := by
      simpa [Complex.inv_re, hnsq] using congr_arg Complex.re hdiff
    field_simp at h; linarith
  have him_eq : W.im * (r ^ 2 + 1) = 2 * ζ.im * r ^ 2 := by
    have h : W.im - (-W.im / r ^ 2) = 2 * ζ.im := by
      simpa [Complex.inv_im, hnsq] using congr_arg Complex.im hdiff
    field_simp at h; linarith
  change r ≤ R
  rcases lt_trichotomy ζ.re 0 with hu_neg | hu_zero | hu_pos
  · have hlt0 : W.re * (r ^ 2 - 1) < 0 := by
      rw [hre_eq]; exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hr_pos)
    have hr2 : r ^ 2 - 1 < 0 := by by_contra! hge; linarith [mul_nonneg hW_re_nn hge]
    exact (show r < 1 by nlinarith).le.trans hR_gt.le
  · rw [hu_zero, zero_sub, neg_sq] at hζ
    have hv_sq : ζ.im ^ 2 ≤ 1 := (div_le_div_iff_of_pos_right (sq_pos_of_pos hB)).mp (by linarith)
    have hS_eq : S = ((Real.sqrt (1 - ζ.im ^ 2) : ℝ) : ℂ) := by
      dsimp [S]; rw [show ζ ^ 2 + 1 = ((1 - ζ.im ^ 2 : ℝ) : ℂ) by
        apply Complex.ext <;> simp [sq, Complex.mul_re, Complex.mul_im, hu_zero]; ring,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by linarith) (1 / 2 : ℝ), ← Real.sqrt_eq_rpow]
    have hW_nsq : Complex.normSq W = 1 := by
      rw [Complex.normSq_apply, show W.re = Real.sqrt (1 - ζ.im ^ 2) by simp [W, hS_eq, hu_zero],
        show W.im = ζ.im by simp [W, hS_eq], ← sq, Real.sq_sqrt (by linarith)]; ring
    exact (show r = 1 by simp only [r]; rw [Complex.norm_def, hW_nsq, Real.sqrt_one]).le.trans
      hR_gt.le
  · have hgt0 : 0 < W.re * (r ^ 2 - 1) := by
      rw [hre_eq]; exact mul_pos (by linarith) (sq_pos_of_pos hr_pos)
    have hr2_gt : 1 < r ^ 2 := by
      by_contra! hle; linarith [mul_nonpos_of_nonneg_of_nonpos hW_re_nn (sub_nonpos.mpr hle)]
    let b_r : ℝ := (r ^ 2 - 1) / (2 * r); let a_r : ℝ := (r ^ 2 + 1) / (2 * r)
    have hbr_pos : 0 < b_r := div_pos (by linarith) (by positivity)
    have hr0 := hr_pos.ne'
    have har_sq : a_r ^ 2 = b_r ^ 2 + 1 := by dsimp [a_r, b_r]; field_simp; ring
    have hbr_ell : ζ.re ^ 2 / b_r ^ 2 + ζ.im ^ 2 / (b_r ^ 2 + 1) = 1 := by
      have hWc : W.re ^ 2 + W.im ^ 2 = r ^ 2 := by
        simpa only [sq] using (Complex.normSq_apply W).symm.trans hnsq
      have h1 : W.re = ζ.re * r / b_r := by
        dsimp [b_r]; have : r ^ 2 - 1 ≠ 0 := by linarith
        field_simp; linarith
      have h2 : W.im = ζ.im * r / a_r := by
        dsimp [a_r]; have : r ^ 2 + 1 ≠ 0 := by positivity
        field_simp; linarith
      rw [h1, h2, show (ζ.re * r / b_r) ^ 2 + (ζ.im * r / a_r) ^ 2 =
        r ^ 2 * (ζ.re ^ 2 / b_r ^ 2 + ζ.im ^ 2 / a_r ^ 2) by simp only [mul_pow, div_pow]; ring]
        at hWc
      rw [← har_sq]; nlinarith [sq_pos_of_pos hr_pos]
    have hbr_le := conf_ellipse_minor_le hu_pos hbr_pos hup_pos hbr_ell
      (conf_ellipse_upper_bound hA hB hBA hup_pos hu_pos hfoc hζ)
    have hquad_r : (r - (A_e + q)) ^ 2 ≤ (A_e + q) ^ 2 + 1 := by
      have := (div_le_iff₀ (by positivity)).mp hbr_le; nlinarith
    have h1 : |r - (A_e + q)| ≤ Real.sqrt ((A_e + q) ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hquad_r
    dsimp [R]; linarith [le_abs_self (r - (A_e + q))]

/-- **Exact upper bound on `careShiftedComplexFun` over the closed Bernstein ellipse**. -/
theorem norm_careShiftedComplexFun_le {a b c γ : ℝ} (hab : a < b) (hc : 0 < c) (hγ : 0 < γ)
    {z : ℂ} (hz : z ∈ closure (Complex.bernsteinEllipse (careDecayChi a b c γ))) :
    let θ := careDecayTheta a b c γ
    ‖careShiftedComplexFun a b c γ z‖ ≤
      γ * (Real.sqrt (((b - a) / 2 * Real.sqrt (θ + 1) + (a + b) / 2) ^ 2 + c / γ) +
        ((b - a) / 2 * Real.sqrt (θ + 1) + (a + b) / 2)) := by
  intro θ; have hθ : 0 < θ := careDecayTheta_pos hab hc hγ
  let s : ℝ := Real.sqrt (c / γ); have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hc hγ)
  set m : ℝ := Real.sqrt γ * (b - a) / (2 * Real.sqrt c)
  set q : ℝ := Real.sqrt γ * (a + b) / (2 * Real.sqrt c)
  set A_e : ℝ := m * Real.sqrt (θ + 1); set B_e : ℝ := m * Real.sqrt θ
  have hm : 0 < m := div_pos (mul_pos (Real.sqrt_pos.mpr hγ) (sub_pos.mpr hab))
    (mul_pos two_pos (Real.sqrt_pos.mpr hc))
  have hA_pos : 0 < A_e := mul_pos hm (Real.sqrt_pos.mpr (by linarith))
  have hB_pos : 0 < B_e := mul_pos hm (Real.sqrt_pos.mpr hθ)
  have hBA : B_e < A_e := mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hθ.le (by linarith)) hm
  let ζ : ℂ := (m : ℂ) * z + (q : ℂ)
  obtain ⟨hy_eq, hrad_eq, hell⟩ := care_rescaled_radicand hab hc hγ z
  have hζ_ell : (ζ.re - q) ^ 2 / A_e ^ 2 + ζ.im ^ 2 / B_e ^ 2 ≤ 1 :=
    hell.trans_le ((Complex.mem_closure_bernsteinEllipse_iff (one_lt_careDecayChi hab hc hγ)).mp hz)
  have hF_eq : careShiftedComplexFun a b c γ z =
      ((γ * s : ℝ) : ℂ) * ((ζ ^ 2 + 1) ^ (1 / 2 : ℂ) + ζ) := by
    rw [careShiftedComplexFun_def, hrad_eq, ofReal_pos_mul_cpow_half (div_pos hc hγ), hy_eq]
    dsimp [s, ζ, m, q]; push_cast; ring
  have hW := norm_W_le_of_ellipse hA_pos hB_pos hBA (care_ellipse_focal_identity hab hc hγ) hζ_ell
  have hsup : s * (A_e + q) = (b - a) / 2 * Real.sqrt (θ + 1) + (a + b) / 2 := by
    dsimp [s]; rw [Real.sqrt_div hc.le γ]; simp only [A_e, m, q]
    have := (Real.sqrt_pos.mpr hc).ne'; have := (Real.sqrt_pos.mpr hγ).ne'; field_simp
  have hsqrt_up : s * Real.sqrt ((A_e + q) ^ 2 + 1) =
      Real.sqrt (((b - a) / 2 * Real.sqrt (θ + 1) + (a + b) / 2) ^ 2 + c / γ) := by
    rw [← Real.sqrt_sq hs.le, ← Real.sqrt_mul (sq_nonneg s)]; congr 1
    calc s ^ 2 * ((A_e + q) ^ 2 + 1) = (s * (A_e + q)) ^ 2 + s ^ 2 := by ring
      _ = _ := by rw [hsup]; dsimp [s]; rw [Real.sq_sqrt (div_pos hc hγ).le]
  rw [hF_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hγ hs)]
  calc (γ * s) * ‖(ζ ^ 2 + 1) ^ (1 / 2 : ℂ) + ζ‖
      ≤ (γ * s) * (Real.sqrt ((A_e + q) ^ 2 + 1) + (A_e + q)) :=
        mul_le_mul_of_nonneg_left hW (mul_pos hγ hs).le
    _ = _ := by rw [← hsqrt_up, ← hsup]; ring

/-- **Exact maximum of `careShiftedComplexFun` on the closed Bernstein ellipse**. -/
theorem sSup_norm_careShiftedComplexFun_eq {a b c γ : ℝ} (hab : a < b) (hc : 0 < c) (hγ : 0 < γ) :
    let θ := careDecayTheta a b c γ
    let χ := careDecayChi a b c γ
    sSup ((fun z ↦ ‖careShiftedComplexFun a b c γ z‖) '' closure (Complex.bernsteinEllipse χ)) =
      γ * (Real.sqrt (((b - a) / 2 * Real.sqrt (θ + 1) + (a + b) / 2) ^ 2 + c / γ) +
        ((b - a) / 2 * Real.sqrt (θ + 1) + (a + b) / 2)) := by
  intro θ χ; have hχ := one_lt_careDecayChi hab hc hγ; have hθ := careDecayTheta_pos hab hc hγ
  have hθ1 : 0 < Real.sqrt (θ + 1) := Real.sqrt_pos.mpr (by linarith)
  set y : ℝ := (b - a) / 2 * Real.sqrt (θ + 1) + (a + b) / 2
  let M_F := γ * (Real.sqrt (y ^ 2 + c / γ) + y)
  have hz₀_mem : ((Real.sqrt (θ + 1) : ℝ) : ℂ) ∈ closure (Complex.bernsteinEllipse χ) := by
    rw [Complex.mem_closure_bernsteinEllipse_iff hχ, bernsteinSemiMajor_careDecayChi hab hc hγ,
      Complex.ofReal_re, Complex.ofReal_im, div_self hθ1.ne']; norm_num
  have hM_pos : 0 < M_F := by
    have hα : 0 < c / γ := div_pos hc hγ
    have hlt : |y| < Real.sqrt (y ^ 2 + c / γ) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)
    dsimp [M_F]; exact mul_pos hγ (by linarith [neg_le_abs y])
  exact (show IsGreatest
      ((fun z ↦ ‖careShiftedComplexFun a b c γ z‖) '' closure (Complex.bernsteinEllipse χ)) M_F from
    ⟨⟨(Real.sqrt (θ + 1) : ℂ), hz₀_mem, by
      dsimp only
      rw [careShiftedComplexFun_ofReal hc hγ, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hM_pos]⟩,
      by rintro _ ⟨z, hz, rfl⟩; exact norm_careShiftedComplexFun_le hab hc hγ hz⟩).csSup_eq

/-- **Bernstein-ellipse off-diagonal decay for `Matrix.closedFormCARE`**. -/
theorem abs_closedFormCARE_apply_le {n p : ℕ} {a b c γ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hp : 1 ≤ p) (hB : A.IsBanded p p) (hab : a < b)
    (hspec : spectrum ℝ A ⊆ Set.Icc a b) (hc : 0 < c) (hγ : 0 < γ) {i j : Fin n} (hij : i ≠ j) :
    let θ := careDecayTheta a b c γ
    let χ := careDecayChi a b c γ
    let ρ := careDecayRho a b c γ p
    let M_F := γ * (Real.sqrt (((b - a) / 2 * Real.sqrt (θ + 1) + (a + b) / 2) ^ 2 + c / γ) +
      ((b - a) / 2 * Real.sqrt (θ + 1) + (a + b) / 2))
    |(closedFormCARE A c γ) i j| ≤
      (2 * χ * M_F / (χ - 1)) * ρ ^ ((i : ℤ) - (j : ℤ)).natAbs := by
  intro θ χ ρ M_F
  rw [closedFormCARE_eq_cfc hA hc hγ, hA.cfc_eq_cfc_affineShiftToUnit hab]
  exact abs_cfc_apply_le_of_bernsteinEllipse (hA.affineShiftToUnit a b) hp
    (hB.affineShiftToUnit a b) (spectrum_affineShiftToUnit_subset_Icc hab hspec)
    (one_lt_careDecayChi hab hc hγ) (differentiableOn_careShiftedComplexFun hab hc hγ)
    (fun w hw ↦ norm_careShiftedComplexFun_le hab hc hγ (subset_closure hw))
    (fun x _ ↦ (careShiftedComplexFun_ofReal hc hγ a b x).symm) hij

/-! ### 4. Nontrivial witnesses and complex-symmetric sharpness counterexample -/

/-- **Nontrivial `Fin 3` tridiagonal CARE witness**. -/
theorem exists_closedFormCARE_banded_decay_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      Nontrivial (Matrix (Fin 3) (Fin 3) ℝ) ∧
      A.IsSymm ∧ A.IsBanded 1 1 ∧ ¬ A.IsBanded 0 0 ∧
      spectrum ℝ A ⊆ Set.Icc (-1 : ℝ) 1 ∧
      (closedFormCARE A 1 1).PosDef ∧
      IsStabilizingCARE A (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 (closedFormCARE A 1 1) ∧
      ¬ IsStabilizingCARE A (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 (-(closedFormCARE A 1 1)) ∧
      |(closedFormCARE A 1 1) 0 2| ≤
        (2 * careDecayChi (-1) 1 1 1 *
            (Real.sqrt (careDecayTheta (-1) 1 1 1 + 2) +
              Real.sqrt (careDecayTheta (-1) 1 1 1 + 1)) /
          (careDecayChi (-1) 1 1 1 - 1)) *
          (careDecayRho (-1) 1 1 1 1) ^ 2 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 1 / 4, 0], ![1 / 4, 0, 1 / 4], ![0, 1 / 4, 0]]
  have hA_symm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hA_band1 : A.IsBanded 1 1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  have hA_not_band0 : ¬ A.IsBanded 0 0 := fun h0 ↦ by
    have h01 : A 0 1 = 0 := h0 0 1 (by decide); norm_num [A] at h01
  have hspec : spectrum ℝ A ⊆ Set.Icc (-1 : ℝ) 1 := fun x hx ↦ by
    rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hx
    have hdet : (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) x - A).det = x * (x ^ 2 - 1 / 8) := by
      rw [det_fin_three]; simp [A, Algebra.algebraMap_eq_smul_one]; ring
    rcases mul_eq_zero.mp (hdet ▸ hx) with rfl | hx2
    · constructor <;> norm_num
    · exact abs_le.mp (by have : |x| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
                          nlinarith [abs_nonneg x])
  have hpos := posDef_closedFormCARE hA_symm zero_lt_one zero_lt_one
  have hstab : IsStabilizingCARE A (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 (closedFormCARE A 1 1) := by
    simpa only [one_smul] using isStabilizingCARE_closedFormCARE hA_symm zero_lt_one zero_lt_one
  have hnot_stab : ¬ IsStabilizingCARE A (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1
      (-(closedFormCARE A 1 1)) := fun hneg ↦ by
    have hdet := congr_arg Matrix.det (eq_of_isStabilizingCARE isSymm_one hneg hstab)
    rw [det_neg, Fintype.card_fin] at hdet; linarith [hpos.det_pos]
  have hdecay := abs_closedFormCARE_apply_le hA_symm (le_refl 1) hA_band1
    (by norm_num : (-1 : ℝ) < 1) hspec zero_lt_one zero_lt_one (by decide : (0 : Fin 3) ≠ 2)
  have hθ1 : 0 ≤ careDecayTheta (-1) 1 1 1 + 1 := by
    linarith [careDecayTheta_pos (by norm_num : (-1 : ℝ) < 1) zero_lt_one zero_lt_one]
  refine ⟨A, inferInstance, hA_symm, hA_band1, hA_not_band0, hspec, hpos, hstab, hnot_stab,
    hdecay.trans_eq ?_⟩
  rw [show (((0 : Fin 3) : ℤ) - ((2 : Fin 3) : ℤ)).natAbs = 2 by decide,
    show ((1 - -1) / 2 * Real.sqrt (careDecayTheta (-1) 1 1 1 + 1) + (-1 + 1) / 2) ^ 2 + 1 / 1 =
      careDecayTheta (-1) 1 1 1 + 2 by
      rw [show (1 - -1) / 2 * Real.sqrt (careDecayTheta (-1) 1 1 1 + 1) + (-1 + 1) / 2 =
        Real.sqrt (careDecayTheta (-1) 1 1 1 + 1) by ring, Real.sq_sqrt hθ1]; ring]
  congr 2; ring

/-- **Sharpness counterexample (`IsSymm` vs `IsHermitian` over `ℂ`)**: for $n = 2$, $p = 1$,
$\chi = 2$, and $g = \mathrm{id}$, `A = ![![101/20, 99/20 * I], ![99/20 * I, -101/20]]` is
complex-symmetric, `(1, 1)`-banded, diagonalizable over `ℂ` with eigenvalues `±1 ∈ [-1, 1]`, and
has `M = 5 / 4`, yet `‖A 0 1‖ = 99 / 20 > 5 / 2`. -/
theorem not_benzi_golub_of_isSymm_complex :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![(101 : ℂ) / 20, (99 : ℂ) / 20 * Complex.I],
        ![(99 : ℂ) / 20 * Complex.I, -(101 : ℂ) / 20]]
    let M : ℝ := sSup ((fun z : ℂ ↦ ‖z‖) '' closure (Complex.bernsteinEllipse 2))
    A.IsSymm ∧ ¬ A.IsHermitian ∧ A.IsBanded 1 1 ∧ A ^ 2 = 1 ∧
      (∃ V : Matrix (Fin 2) (Fin 2) ℂ, IsUnit V ∧ A = V * diagonal ![1, -1] * V⁻¹) ∧
      spectrum ℝ A ⊆ Set.Icc (-1 : ℝ) 1 ∧ M = 5 / 4 ∧
      ¬ (‖A 0 1‖ ≤ (2 * 2 * M / (2 - 1)) *
          ((2 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ))) ^ (((0 : Fin 2) : ℤ) - ((1 : Fin 2) : ℤ)).natAbs) := by
  intro A M
  have hsymm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hnot_herm : ¬ A.IsHermitian := fun hH ↦ by
    have h01 := congr_arg (fun B : Matrix (Fin 2) (Fin 2) ℂ ↦ (B 0 1).im) hH.eq
    simp [A] at h01; norm_num at h01
  have hband : A.IsBanded 1 1 := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> omega
  have hsq : A ^ 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  have hdiag : ∃ V : Matrix (Fin 2) (Fin 2) ℂ, IsUnit V ∧ A = V * diagonal ![1, -1] * V⁻¹ := by
    let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![11, -9 * Complex.I], ![9 * Complex.I, 11]]
    let Y : Matrix (Fin 2) (Fin 2) ℂ :=
      ((1 / 40 : ℂ)) • Matrix.of ![![11, 9 * Complex.I], ![-9 * Complex.I, 11]]
    have hdetV : V.det = 40 := by rw [det_fin_two]; simp [V]; ring_nf; rw [Complex.I_sq]; norm_num
    have hVY : V * Y = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [V, Y, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;> norm_num [Complex.I_sq]
    refine ⟨V, (isUnit_iff_isUnit_det V).mpr (by rw [hdetV]; norm_num), ?_⟩
    rw [inv_eq_right_inv hVY]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, V, Y, Matrix.vecMul_diagonal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      norm_num [Complex.I_sq]
  have hspec : spectrum ℝ A ⊆ Set.Icc (-1 : ℝ) 1 := fun x hx ↦ by
    rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hx
    have hdet : (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) x - A).det = (x : ℂ) ^ 2 - 1 := by
      rw [det_fin_two]; simp [A, Algebra.algebraMap_eq_smul_one]; ring_nf; rw [Complex.I_sq]; ring
    rw [hdet] at hx
    have hx_re : x ^ 2 - 1 = 0 := by simpa [sq] using congr_arg Complex.re hx
    exact abs_le.mp (by nlinarith [sq_abs x, abs_nonneg x])
  have hM : M = 5 / 4 := by
    have h2 : (1 : ℝ) < 2 := by norm_num
    have ha2 : Complex.bernsteinSemiMajor 2 = 5 / 4 := by
      rw [Complex.bernsteinSemiMajor_def]; norm_num
    have hb2 : Complex.bernsteinSemiMinor 2 = 3 / 4 := by
      rw [Complex.bernsteinSemiMinor_def]; norm_num
    refine (IsGreatest.csSup_eq ⟨⟨((5 / 4 : ℝ) : ℂ), by
      rw [Complex.mem_closure_bernsteinEllipse_iff h2, ha2, hb2]; norm_num, by norm_num⟩, ?_⟩)
    rintro _ ⟨z, hz, rfl⟩
    have hcl := (Complex.mem_closure_bernsteinEllipse_iff h2).mp hz; rw [ha2, hb2] at hcl
    have hn : ‖z‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simpa only [sq] using (by nlinarith [sq_nonneg z.im] : z.re ^ 2 + z.im ^ 2 ≤ (5 / 4 : ℝ) ^ 2)
    nlinarith [norm_nonneg z]
  have hfail : ¬ (‖A 0 1‖ ≤ (2 * 2 * M / (2 - 1)) *
      ((2 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ))) ^ (((0 : Fin 2) : ℤ) - ((1 : Fin 2) : ℤ)).natAbs) := by
    rw [show ‖A 0 1‖ = 99 / 20 by simp [A], hM,
      show (((0 : Fin 2) : ℤ) - ((1 : Fin 2) : ℤ)).natAbs = 1 by decide, pow_one,
      show (2 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)) = 1 / 2 by
        rw [show -(1 : ℝ) / (1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num]
    norm_num
  exact ⟨hsymm, hnot_herm, hband, hsq, hdiag, hspec, hM, hfail⟩

end Matrix
