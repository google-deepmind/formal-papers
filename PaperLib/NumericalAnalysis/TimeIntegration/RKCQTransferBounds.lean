module

public import PaperLib.NumericalAnalysis.TimeIntegration.RKCQStability
public import PaperLib.NumericalAnalysis.TimeIntegration.RKCQKernelBounds
public import PaperLib.NumericalAnalysis.TimeIntegration.RKCQPeanoKernel

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Cycle.Polygon
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Cycle

/-!
# Runge--Kutta Convolution Quadrature Transfer-Error Vertical Integral Bounds

This module combines the spectral inclusion and rank-one splitting of `RKCQStability`, the
holomorphic functional calculus bounds of `RKCQKernelBounds`, and the transfer-error operator of
`RKCQPeanoKernel` to prove uniform exponential-circle bounds on the RKCQ kernel symbol and the
uniform vertical-line integral bound on the scalar RKCQ transfer error.

## Main results

* `PaperLib.NumericalAnalysis.exists_norm_holomorphicCalculusOn_smul_le_of_norm_and_spectrum`:
  uniform norm bound `‖K(h⁻¹ • M)‖ ≤ C * h ^ (-μ)` over all complex `s × s` matrices `M` with
  uniformly bounded operator norm and spectrum confined to a right-half-plane box.
* `PaperLib.NumericalAnalysis.exists_norm_rkcqKernelSymbol_expCircle_le`: uniform
  exponential-circle norm bound `‖K(γ(ζ)/h)‖ ≤ C * (1 + h ^ (-μ))` on `‖ζ‖ = exp(-σ₁ h)`.
* `PaperLib.NumericalAnalysis.exists_integral_rkcqTransferError_le`: integrability and uniform
  convergence bound on `∫ y, ‖rkcqTransferError ... (σ₁ + i y)‖ / ‖σ₁ + i y‖ ^ (r + 1)`.

All results are proved under standard Lean axioms.

## References

* Khaled Hariz, Sina Ober-Blöbaum, Fernando Jimenez, *On Runge-Kutta convolution quadrature
  based fractional variational integrators*, arXiv:2510.11082 (2025) (source licensed under CC
  BY 4.0).
-/

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Real Matrix Matrix.Norms.Operator

public section

open NumericalAnalysis PaperLib.ButcherTableau

namespace PaperLib.NumericalAnalysis

private abbrev CMat (s : ℕ) := Matrix (Fin s) (Fin s) ℂ

private abbrev CVec (s : ℕ) := Fin s → ℂ

private abbrev rhp (σ : ℝ) : TopologicalSpace.Opens ℂ :=
  ⟨{w : ℂ | σ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩

private noncomputable abbrev vnorm (σ₁ y : ℝ) : ℝ := ‖(σ₁ : ℂ) + (y : ℂ) * Complex.I‖

private noncomputable abbrev rkcqPref {s : ℕ} (T : ButcherTableau s) (ζ : ℂ) : ℂ :=
  ζ / (1 - (T.stabilityAtInfinity : ℂ) * ζ)

private noncomputable abbrev rkcqTailOp {s : ℕ} (T : ButcherTableau s) (y : CVec s) : ℂ :=
  dotProduct T.complexWeights (T.complexMatrix⁻¹ *ᵥ y)

private noncomputable abbrev rkcqDefl {s : ℕ} (T : ButcherTableau s) (α₀ : ℝ) (ζ w : ℂ) :
    CMat s :=
  T.rkcqSymbol ζ * (1 - rkcqRankOneProj T w) + (α₀ : ℂ) • rkcqRankOneProj T w

private noncomputable def rkcqPrefBound {s : ℕ} (T : ButcherTableau s) : ℝ :=
  (1 - ‖T.stabilityAtInfinity‖)⁻¹

private noncomputable def rkcqWeightsNorm {s : ℕ} (T : ButcherTableau s) : ℝ :=
  (∑ i : Fin s, ‖T.complexWeights i‖) * ‖T.complexMatrix⁻¹‖

private noncomputable def rkcqSymbolBound {s : ℕ} (T : ButcherTableau s) : ℝ :=
  ‖T.complexMatrix⁻¹‖ + rkcqPrefBound T *
    ‖T.complexMatrix⁻¹ * Matrix.vecMulVec (fun _ ↦ 1) T.complexWeights * T.complexMatrix⁻¹‖

private lemma rkcqPrefBound_nonneg {s : ℕ} {T : ButcherTableau s}
    (hinf : ‖T.stabilityAtInfinity‖ < 1) : 0 ≤ rkcqPrefBound T :=
  inv_nonneg.mpr (sub_pos.mpr hinf).le

private lemma rkcqWeightsNorm_nonneg {s : ℕ} (T : ButcherTableau s) : 0 ≤ rkcqWeightsNorm T :=
  mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)

private lemma rkcqSymbolBound_nonneg {s : ℕ} {T : ButcherTableau s}
    (hinf : ‖T.stabilityAtInfinity‖ < 1) : 0 ≤ rkcqSymbolBound T :=
  add_nonneg (norm_nonneg _) (mul_nonneg (rkcqPrefBound_nonneg hinf) (norm_nonneg _))

/-! ### 1. Uniform Matrix Functional-Calculus Bound via Norm and Spectral Box -/

section UniformMatrixBound
private lemma rpow_le_max_endpoints {x a b μ : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    x ^ μ ≤ max (a ^ μ) (b ^ μ) := by
  by_cases hμ : 0 ≤ μ
  · exact (Real.rpow_le_rpow (ha.le.trans hax) hxb hμ).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hax (le_of_not_ge hμ)).trans (le_max_left _ _)

private lemma eval_charpoly_eq_det_sub {s : ℕ} (M : CMat s) (ζ : ℂ) :
    M.charpoly.eval ζ = (ζ • (1 : CMat s) - M).det := by
  rw [Matrix.charpoly]; change Polynomial.evalRingHom ζ M.charmatrix.det = _
  rw [RingHom.map_det]; congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Polynomial.coe_evalRingHom]
  split_ifs <;> simp

private lemma mem_spectrum_of_isRoot_charpoly {s : ℕ} {M : CMat s} {μ : ℂ}
    (hroot : M.charpoly.IsRoot μ) : μ ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one, ← eval_charpoly_eq_det_sub]; exact hroot

private lemma pow_le_norm_multiset_prod {δ : ℝ} (hδ : 0 ≤ δ) (m : Multiset ℂ)
    (hm : ∀ z ∈ m, δ ≤ ‖z‖) : δ ^ m.card ≤ ‖m.prod‖ := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.prod_cons, norm_mul]
    exact mul_le_mul (hm a (Multiset.mem_cons_self a t))
      (ih fun z hz ↦ hm z (Multiset.mem_cons_of_mem hz)) (pow_nonneg hδ _) (norm_nonneg a)

private lemma continuous_matrix_adjugate (s : ℕ) :
    Continuous (Matrix.adjugate : CMat s → CMat s) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rw [show (fun A : CMat s ↦ A.adjugate i j) = fun A ↦ (A.updateRow j (Pi.single i 1)).det by
    ext A; exact Matrix.adjugate_apply A i j]
  refine Continuous.matrix_det (continuous_pi fun a ↦ continuous_pi fun b ↦ ?_)
  by_cases hab : a = j
  · subst hab; simp only [Matrix.updateRow_self]; exact continuous_const
  · simp only [Matrix.updateRow_ne hab]; exact (continuous_apply b).comp (continuous_apply a)

private lemma resolvent_eq_det_inv_smul_adjugate {s : ℕ} {M : CMat s} {ζ : ℂ}
    (hdet : (ζ • (1 : CMat s) - M).det ≠ 0) :
    resolvent M ζ = (ζ • (1 : CMat s) - M).det⁻¹ • (ζ • (1 : CMat s) - M).adjugate := by
  set A : CMat s := ζ • 1 - M
  have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hres : resolvent M ζ = A⁻¹ := by
    rw [resolvent, Algebra.algebraMap_eq_smul_one]; change Ring.inverse A = A⁻¹
    have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
    rw [← mul_one (Ring.inverse A), ← hmul, ← mul_assoc, Ring.inverse_mul_cancel A hA_unit, one_mul]
  rw [hres, Matrix.inv_def, Ring.inverse_eq_inv']

/-- Uniform functional-calculus norm bound `‖K(h⁻¹ • M)‖ ≤ C * h ^ (-μ)` for all complex `s × s`
matrices `M` with operator norm at most `M_B` and spectrum contained in `{lam | c₁ ≤ lam.re ∧
‖lam‖ ≤ C₁}` (`0 < c₁ < C₁`). -/
theorem exists_norm_holomorphicCalculusOn_smul_le_of_norm_and_spectrum
    {s : ℕ} {M_B c₁ C₁ : ℝ} (hM_B : 0 ≤ M_B) (hc₁ : 0 < c₁) (hC₁ : c₁ < C₁)
    {K : ℂ → ℂ} {σ₀ C_K μ : ℝ} (hσ₀ : 0 < σ₀)
    (hK : DifferentiableOn ℂ K {w : ℂ | σ₀ < w.re})
    (hC_K : 0 ≤ C_K) (hK_bound : ∀ w : ℂ, σ₀ < w.re → ‖K w‖ ≤ C_K * ‖w‖ ^ μ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ h ∈ Set.Ioc 0 h₀, ∀ M : Matrix (Fin s) (Fin s) ℂ, ‖M‖ ≤ M_B →
        (∀ lam ∈ spectrum ℂ M, c₁ ≤ lam.re ∧ ‖lam‖ ≤ C₁) →
        ∀ hsp : spectrum ℂ ((h⁻¹ : ℂ) • M) ⊆ {w : ℂ | σ₀ < w.re},
          ‖TauCeti.holomorphicCalculusOn ((h⁻¹ : ℂ) • M)
            ⟨{w : ℂ | σ₀ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
            hsp (TauCeti.HolomorphicFunctions.of _ K hK)‖ ≤ C * h ^ (-μ) := by
  let Rbox : ℝ := C₁ + 1; have hRbox_pos : 0 < Rbox := by dsimp [Rbox]; linarith
  let z₀ : ℂ := ((c₁ / 2 : ℝ) : ℂ) + ((-Rbox : ℝ) : ℂ) * Complex.I
  let w₀ : ℂ := (Rbox : ℂ) + (Rbox : ℂ) * Complex.I
  have hz₀_re : z₀.re = c₁ / 2 := by simp [z₀]
  have hz₀_im : z₀.im = -Rbox := by simp [z₀]
  have hw₀_re : w₀.re = Rbox := by simp [w₀]
  have hw₀_im : w₀.im = Rbox := by simp [w₀]
  have hz₀w₀_re : z₀.re ≤ w₀.re := by dsimp [Rbox] at *; linarith
  have hz₀w₀_im : z₀.im ≤ w₀.im := by linarith
  let poly := Complex.rectPolygon z₀ w₀; let Γ : TauCeti.Contour.Cycle := poly.contourCycle
  have htrace : TauCeti.Contour.Cycle.trace Γ = frontier (Complex.Rectangle z₀ w₀) :=
    (Polygon.trace_contourCycle poly).trans (Complex.boundary_rectPolygon z₀ w₀)
  have hrect_mem : ∀ z ∈ Complex.Rectangle z₀ w₀,
      c₁ / 2 ≤ z.re ∧ z.re ≤ Rbox ∧ -Rbox ≤ z.im ∧ z.im ≤ Rbox := fun z hz ↦ by
    rw [Complex.mem_rectangle_iff hz₀w₀_re hz₀w₀_im, hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩
  have htrace_sub_rect : TauCeti.Contour.Cycle.trace Γ ⊆ Complex.Rectangle z₀ w₀ :=
    htrace ▸ (Complex.isClosed_rectangle z₀ w₀).frontier_subset
  let δ_box : ℝ := min (c₁ / 2) 1; have hδ_box_pos : 0 < δ_box := lt_min (half_pos hc₁) zero_lt_one
  have hdist_box : ∀ ζ ∈ TauCeti.Contour.Cycle.trace Γ, ∀ lam : ℂ,
      c₁ ≤ lam.re ∧ ‖lam‖ ≤ C₁ → δ_box ≤ ‖ζ - lam‖ := fun ζ hζ lam ⟨hre, hn⟩ ↦ by
    have hre_hi : lam.re ≤ C₁ := (Complex.re_le_norm lam).trans hn
    have him := abs_le.mp ((Complex.abs_im_le_norm lam).trans hn); rw [htrace] at hζ
    have hre_s : |ζ.re - lam.re| ≤ ‖ζ - lam‖ := by simpa using Complex.abs_re_le_norm (ζ - lam)
    have him_s : |ζ.im - lam.im| ≤ ‖ζ - lam‖ := by simpa using Complex.abs_im_le_norm (ζ - lam)
    by_cases h1 : ζ.re ≤ c₁ / 2
    · exact (min_le_left _ _).trans
        ((by rw [abs_of_nonpos (by linarith)]; linarith : c₁ / 2 ≤ |ζ.re - lam.re|).trans hre_s)
    · by_cases h2 : C₁ + 1 ≤ ζ.re
      · exact (min_le_right _ _).trans
          ((by rw [abs_of_nonneg (by linarith)]; linarith : (1 : ℝ) ≤ |ζ.re - lam.re|).trans hre_s)
      · by_cases h3 : ζ.im ≤ -(C₁ + 1)
        · exact (min_le_right _ _).trans ((by rw [abs_of_nonpos (by linarith)]; linarith :
            (1 : ℝ) ≤ |ζ.im - lam.im|).trans him_s)
        · have h4 : C₁ + 1 ≤ ζ.im := by
            by_contra hlt; push Not at h1 h2 h3 hlt
            exact hζ.2 ((Complex.interior_rectangle hz₀w₀_re hz₀w₀_im).symm ▸
              ⟨⟨by dsimp [Rbox] at *; linarith, by dsimp [Rbox] at *; linarith⟩,
               ⟨by dsimp [Rbox] at *; linarith, by dsimp [Rbox] at *; linarith⟩⟩)
          exact (min_le_right _ _).trans ((by rw [abs_of_nonneg (by linarith)]; linarith :
            (1 : ℝ) ≤ |ζ.im - lam.im|).trans him_s)
  let R_mat : ℝ := 2 * Rbox * ‖(1 : CMat s)‖ + M_B
  have h0_mem : (0 : CMat s) ∈ Metric.closedBall (0 : CMat s) R_mat := by
    rw [Metric.mem_closedBall, dist_self]; exact add_nonneg (by positivity) hM_B
  obtain ⟨C_adj, hC_adj⟩ := (isCompact_closedBall (0 : CMat s) R_mat).exists_bound_of_continuousOn
    (continuous_matrix_adjugate s).continuousOn
  have hC_adj_nn : 0 ≤ C_adj := (norm_nonneg _).trans (hC_adj 0 h0_mem)
  let Rres : ℝ := (δ_box ^ s)⁻¹ * C_adj
  let LΓ : ℝ := ∑ γ ∈ FreeAddCommGroup.support Γ,
    |(FreeAddCommGroup.coeff γ Γ : ℝ)| * ∫ t in Set.uIoc γ.a γ.b, ‖deriv γ t‖
  have hLΓ_nn : 0 ≤ LΓ := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
  let h₀ : ℝ := c₁ / (4 * σ₀); let M_end : ℝ := max ((c₁ / 2) ^ μ) ((2 * Rbox) ^ μ)
  have hM_end_nn : 0 ≤ M_end := le_trans (Real.rpow_nonneg (by positivity) μ) (le_max_left _ _)
  let C : ℝ := ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * (LΓ * (C_K * M_end * Rres)) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ Rres := by positivity
    have : 0 ≤ C - 1 := by dsimp [C]; rw [add_sub_cancel_right]; positivity
    linarith
  have hwind_eq : ∀ p : ℂ, TauCeti.Contour.Cycle.windingNumber p Γ =
      TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 p := fun p ↦ by
    rw [show Γ = FreeAddCommGroup.of poly.contourCurve from Polygon.contourCycle_def poly,
      Polygon.contourCurve_def, TauCeti.Contour.Cycle.windingNumber_of_raw]
    simp only [Nat.cast_ofNat]; rw [← Complex.rectBoundary_def]
  refine ⟨h₀, div_pos hc₁ (by positivity), C, hC_pos, fun h hh M hM_norm hM_spec hsp ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hσh_lt : σ₀ * h < c₁ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hh.2 hσ₀.le
    have h2 : σ₀ * (c₁ / (4 * σ₀)) = c₁ / 4 := by field_simp [hσ₀.ne']
    linarith
  have hM_scaled : spectrum ℂ M ⊆ {w : ℂ | σ₀ * h < w.re} :=
    fun lam hlam ↦ lt_of_lt_of_le (by linarith) (hM_spec lam hlam).1
  rw [holomorphicCalculusOn_smul_eq_comp hh_pos hK hsp hM_scaled]
  let Uh := rhp (σ₀ * h)
  let fh : TauCeti.holomorphicFunctions Uh := TauCeti.HolomorphicFunctions.of Uh
    (fun z ↦ K ((h⁻¹ : ℂ) * z)) (differentiableOn_comp_inv_mul_halfPlane hh_pos hK)
  have hrect_sub_Uh : Complex.Rectangle z₀ w₀ ⊆ (Uh : Set ℂ) :=
    fun z hz ↦ lt_of_lt_of_le hσh_lt (hrect_mem z hz).1
  have hspec_int : ∀ lam ∈ spectrum ℂ M,
      lam ∈ Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im := fun lam hlam ↦ by
    obtain ⟨hre, hnorm⟩ := hM_spec lam hlam
    have hre_le : lam.re ≤ C₁ := (Complex.re_le_norm lam).trans hnorm
    have him := abs_le.mp ((Complex.abs_im_le_norm lam).trans hnorm)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (dsimp [Rbox] at *; linarith)
  have hΓ_in : Γ.IsIn ((Uh : Set ℂ) \ spectrum ℂ M) :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun ζ hζ ↦
      ⟨hrect_sub_Uh (htrace_sub_rect hζ), fun hmem ↦ (htrace ▸ hζ).2
        ((Complex.interior_rectangle hz₀w₀_re hz₀w₀_im).symm ▸ hspec_int ζ hmem)⟩
  have hΓ_null : Γ.IsNullHomologous (Uh : Set ℂ) := by
    rw [show Γ = FreeAddCommGroup.of poly.contourCurve from Polygon.contourCycle_def poly,
      Polygon.contourCurve_def, TauCeti.Contour.Cycle.isNullHomologous_of_raw_iff]
    simp only [Nat.cast_ofNat]; rw [← Complex.rectBoundary_def]
    exact TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub_Uh
  have hΓ_wind : ∀ lam ∈ spectrum ℂ M, TauCeti.Contour.Cycle.windingNumber lam Γ = 1 :=
    fun lam hlam ↦ hwind_eq lam ▸ TauCeti.Contour.windingNumber_rectBoundary_eq_one
      (hspec_int lam hlam)
  have hζ_norm_hi : ∀ ζ ∈ TauCeti.Contour.Cycle.trace Γ, ‖ζ‖ ≤ 2 * Rbox := fun ζ hζ ↦ by
    have hr := hrect_mem ζ (htrace_sub_rect hζ)
    linarith [Complex.norm_le_abs_re_add_abs_im ζ, abs_le.mpr ⟨by linarith, hr.2.1⟩,
      abs_le.mpr ⟨hr.2.2.1, hr.2.2.2⟩]
  have hf_bound : ∀ ζ ∈ TauCeti.Contour.Cycle.trace Γ,
      ‖TauCeti.HolomorphicFunctions.extend fh ζ‖ ≤ (C_K * M_end) * h ^ (-μ) := fun ζ hζ ↦ by
    have hζ_rect := hrect_mem ζ (htrace_sub_rect hζ)
    rw [TauCeti.HolomorphicFunctions.extend_apply fh ⟨ζ, hrect_sub_Uh (htrace_sub_rect hζ)⟩,
      TauCeti.HolomorphicFunctions.of_apply]
    have hre_scaled : σ₀ < ((h⁻¹ : ℂ) * ζ).re := by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
      have hmul := mul_lt_mul_of_pos_left (lt_of_lt_of_le hσh_lt hζ_rect.1) (inv_pos.mpr hh_pos)
      rwa [← mul_assoc, mul_comm h⁻¹ σ₀, mul_assoc, inv_mul_cancel₀ hh_pos.ne', mul_one] at hmul
    have hrpow : ‖(h⁻¹ : ℂ) * ζ‖ ^ μ = h ^ (-μ) * ‖ζ‖ ^ μ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh_pos.le,
        Real.mul_rpow (inv_nonneg.mpr hh_pos.le) (norm_nonneg _), Real.inv_rpow hh_pos.le μ,
        ← Real.rpow_neg hh_pos.le μ]
    have hζ_rpow : ‖ζ‖ ^ μ ≤ M_end := rpow_le_max_endpoints (by positivity)
      (hζ_rect.1.trans (Complex.re_le_norm ζ)) (hζ_norm_hi ζ hζ)
    exact (hK_bound _ hre_scaled).trans <| by
      rw [hrpow, show (C_K * M_end) * h ^ (-μ) = C_K * (h ^ (-μ) * M_end) by ring]; gcongr
  have hres_bound : ∀ ζ ∈ TauCeti.Contour.Cycle.trace Γ, ‖resolvent M ζ‖ ≤ Rres := fun ζ hζ ↦ by
    have hcard_deg : M.charpoly.roots.card = M.charpoly.natDegree :=
      (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits M.charpoly)).symm
    have hdet_eq : (ζ • (1 : CMat s) - M).det = (M.charpoly.roots.map fun lam ↦ ζ - lam).prod := by
      rw [← eval_charpoly_eq_det_sub,
        ← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq M.charpoly_monic hcard_deg,
        Polynomial.eval_multiset_prod]; congr 1; simp [Multiset.map_map]
    have hdet_norm : δ_box ^ s ≤ ‖(ζ • (1 : CMat s) - M).det‖ := by
      have hcard : (M.charpoly.roots.map fun lam ↦ ζ - lam).card = s := by
        rw [Multiset.card_map, hcard_deg, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      rw [hdet_eq]; exact (congrArg (δ_box ^ ·) hcard.symm).trans_le <|
        pow_le_norm_multiset_prod hδ_box_pos.le _ fun z hz ↦ by
          rcases Multiset.mem_map.mp hz with ⟨lam, hlam, rfl⟩
          exact hdist_box ζ hζ lam
            (hM_spec lam (mem_spectrum_of_isRoot_charpoly (Polynomial.isRoot_of_mem_roots hlam)))
    have hA_ball : ζ • (1 : CMat s) - M ∈ Metric.closedBall (0 : CMat s) R_mat := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((norm_sub_le _ _).trans_eq (by rw [norm_smul])).trans
        (by dsimp [R_mat]; gcongr; exact hζ_norm_hi ζ hζ)
    rw [resolvent_eq_det_inv_smul_adjugate
      (norm_pos_iff.mp (lt_of_lt_of_le (pow_pos hδ_box_pos s) hdet_norm)), norm_smul, norm_inv]
    exact mul_le_mul (inv_anti₀ (pow_pos hδ_box_pos s) hdet_norm) (hC_adj _ hA_ball)
      (norm_nonneg _) (inv_nonneg.mpr (pow_nonneg hδ_box_pos.le s))
  have hnorm_le : ‖TauCeti.holomorphicCalculusOn M Uh hM_scaled fh‖ ≤
      (‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * (LΓ * (C_K * M_end * Rres))) * h ^ (-μ) :=
    (TauCeti.norm_holomorphicCalculusOn_le M Uh hM_scaled fh Γ hΓ_in hΓ_null hΓ_wind
      hf_bound hres_bound).trans_eq (by ring)
  exact hnorm_le.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
    (Real.rpow_pos_of_pos hh_pos (-μ)).le)

end UniformMatrixBound

/-! ### 2. Uniform Exponential-Circle Bound on `rkcqKernelSymbol` -/

section ExpCircleBound
private lemma mem_spectrum_of_mulVec_eq_smul {s : ℕ} {M : CMat s} {lam₀ : ℂ} {v : CVec s}
    (hv : v ≠ 0) (heig : M *ᵥ v = lam₀ • v) : lam₀ ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff]; rintro ⟨u, hu⟩
  have hzero : (algebraMap ℂ (CMat s) lam₀ - M) *ᵥ v = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, heig, sub_self]
  exact hv <| (show v = ((u⁻¹ : (CMat s)ˣ) : CMat s) *ᵥ ((u : CMat s) *ᵥ v) by
    rw [Matrix.mulVec_mulVec]; simp).trans (by rw [hu, hzero, Matrix.mulVec_zero])

private lemma mul_rkcqRankOneProj_eq_smul {s : ℕ} {T : ButcherTableau s} {w α : ℂ} {X : CMat s}
    (heig : X *ᵥ rkcqRightEigvec T w = α • rkcqRightEigvec T w) :
    X * rkcqRankOneProj T w = α • rkcqRankOneProj T w := by
  ext i j
  simp only [Matrix.mul_apply, rkcqRankOneProj_apply, Matrix.smul_apply, smul_eq_mul]
  have hi : ∑ k : Fin s, X i k * rkcqRightEigvec T w k = α * rkcqRightEigvec T w i := by
    simpa [Matrix.mulVec, dotProduct] using congrFun heig i
  calc ∑ k : Fin s, X i k * ((rkcqLeftEigvec T w ⬝ᵥ rkcqRightEigvec T w)⁻¹ *
          (rkcqRightEigvec T w k * rkcqLeftEigvec T w j))
      = (rkcqLeftEigvec T w ⬝ᵥ rkcqRightEigvec T w)⁻¹ *
          ((∑ k : Fin s, X i k * rkcqRightEigvec T w k) * rkcqLeftEigvec T w j) := by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [hi]; ring

private lemma rkcqRankOneProj_mulVec {s : ℕ} (T : ButcherTableau s) (w : ℂ) (d : CVec s) :
    rkcqRankOneProj T w *ᵥ d =
      ((rkcqLeftEigvec T w ⬝ᵥ rkcqRightEigvec T w)⁻¹ * (rkcqLeftEigvec T w ⬝ᵥ d)) •
        rkcqRightEigvec T w := by
  ext i
  simp only [Matrix.mulVec, dotProduct, rkcqRankOneProj_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_one_sub_mul_stabilityAtInfinity_ge {s : ℕ} {T : ButcherTableau s}
    {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    1 - ‖T.stabilityAtInfinity‖ ≤ ‖(1 : ℂ) - ζ * (T.stabilityAtInfinity : ℂ)‖ := by
  have hprod : ‖ζ * (T.stabilityAtInfinity : ℂ)‖ ≤ ‖T.stabilityAtInfinity‖ := by
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_right hζ.le (norm_nonneg _)).trans (by simp)
  linarith [norm_one (α := ℂ) ▸ norm_sub_norm_le (1 : ℂ) (ζ * (T.stabilityAtInfinity : ℂ))]

private lemma norm_prefactor_le {s : ℕ} {T : ButcherTableau s}
    (hinf : ‖T.stabilityAtInfinity‖ < 1) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    ‖rkcqPref T ζ‖ ≤ rkcqPrefBound T := by
  rw [rkcqPrefBound, norm_div, div_eq_mul_inv, mul_comm (T.stabilityAtInfinity : ℂ) ζ]
  simpa using mul_le_mul hζ.le (inv_anti₀ (sub_pos.mpr hinf)
    (norm_one_sub_mul_stabilityAtInfinity_ge (T := T) hζ))
    (inv_nonneg.mpr (norm_nonneg _)) zero_le_one

private lemma norm_rkcqSymbol_le_of_norm_lt_one {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    ‖T.rkcqSymbol ζ‖ ≤ rkcqSymbolBound T := by
  rw [rkcqSymbolBound, T.rkcqSymbol_eq_shermanMorrison hA hinf hζ]
  have hquot : ‖ζ / (1 - ζ * (T.stabilityAtInfinity : ℂ))‖ ≤ rkcqPrefBound T := by
    rw [mul_comm ζ]; exact norm_prefactor_le hinf hζ
  exact ((norm_sub_le _ _).trans_eq (by rw [norm_smul])).trans (by gcongr)

private lemma norm_rkcqB_le {s : ℕ} {T : ButcherTableau s} {M_γ C_proj α₀ : ℝ}
    (hα₀ : 0 ≤ α₀) {ζ w : ℂ} (hγ : ‖T.rkcqSymbol ζ‖ ≤ M_γ)
    (hQ : ‖rkcqRankOneProj T w‖ ≤ C_proj) (h1Q : ‖(1 : CMat s) - rkcqRankOneProj T w‖ ≤ C_proj) :
    ‖rkcqDefl T α₀ ζ w‖ ≤ M_γ * C_proj + α₀ * C_proj := by
  have hM_γ : 0 ≤ M_γ := (norm_nonneg _).trans hγ
  exact ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (by rw [norm_smul]))).trans <| by
    rw [Complex.norm_real, Real.norm_of_nonneg hα₀]; gcongr

private lemma spectrum_rkcqB_subset {s : ℕ} {B : CMat s} {σ₀ c₂ C₂ h : ℝ}
    (hσ₀ : 0 < σ₀) (hc₂ : 0 < c₂) (hh_pos : 0 < h) (hh_c₂ : h ≤ c₂ / σ₀)
    (hB_spec : ∀ lam ∈ spectrum ℂ B, 2 * c₂ ≤ lam.re ∧ ‖lam‖ ≤ C₂) :
    spectrum ℂ ((h⁻¹ : ℂ) • B) ⊆ {w : ℂ | σ₀ < w.re} := by
  rw [spectrum_inv_smul_subset_halfPlane_iff hh_pos]; intro lam hlam
  have hσh : σ₀ * h ≤ c₂ := by
    have := mul_le_mul_of_nonneg_left hh_c₂ hσ₀.le; rwa [mul_div_cancel₀ c₂ hσ₀.ne'] at this
  change σ₀ * h < lam.re; linarith [(hB_spec lam hlam).1]

private lemma rkcqKernelSymbol_mul_one_sub_proj_eq {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {K : ℂ → ℂ} {U : TopologicalSpace.Opens ℂ} (hK : DifferentiableOn ℂ K (U : Set ℂ))
    {α₀ h : ℝ} {ζ w : ℂ} (hζ_lt1 : ‖ζ‖ < 1) (hRlam : T.stabilityFunction w = ζ⁻¹)
    (hdet : (T.stabilityPencil w).det ≠ 0) (hRne : T.stabilityFunction w ≠ 0)
    (hdot : dotProduct (rkcqLeftEigvec T w) (rkcqRightEigvec T w) ≠ 0)
    (hsp_M : spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol ζ) ⊆ (U : Set ℂ))
    (hsp_B : spectrum ℂ ((h⁻¹ : ℂ) • rkcqDefl T α₀ ζ w) ⊆ (U : Set ℂ)) :
    rkcqKernelSymbol T K U hK h ζ * (1 - rkcqRankOneProj T w) =
      TauCeti.holomorphicCalculusOn ((h⁻¹ : ℂ) • rkcqDefl T α₀ ζ w) U hsp_B
        (TauCeti.HolomorphicFunctions.of U K hK) * (1 - rkcqRankOneProj T w) := by
  let Q : CMat s := rkcqRankOneProj T w
  have hζ_inv : (T.stabilityFunction w)⁻¹ = ζ := by rw [hRlam, inv_inv]
  have hcomm_M : Commute ((h⁻¹ : ℂ) • T.rkcqSymbol ζ) (1 - Q) := by
    have hcomm_γ := commute_rkcqSymbol_rkcqRankOneProj hA hinf (by rwa [hζ_inv]) hdet hRne
    rw [hζ_inv] at hcomm_γ
    exact (Commute.sub_right (Commute.one_right _) hcomm_γ).smul_left (h⁻¹ : ℂ)
  have hMB_eq : ((h⁻¹ : ℂ) • T.rkcqSymbol ζ) * (1 - Q) =
      ((h⁻¹ : ℂ) • rkcqDefl T α₀ ζ w) * (1 - Q) := by
    have hQ1Q : Q * (1 - Q) = 0 := by rw [mul_sub, mul_one, rkcqRankOneProj_idem hdot, sub_self]
    have h1Q1Q : (1 - Q) * (1 - Q) = 1 - Q := by rw [sub_mul, one_mul, hQ1Q, sub_zero]
    rw [rkcqDefl, Matrix.smul_mul, Matrix.smul_mul, add_mul, Matrix.mul_assoc, h1Q1Q,
      Matrix.smul_mul, hQ1Q, smul_zero, add_zero]
  rw [rkcqKernelSymbol_eq_of_subset hsp_M]
  exact holomorphicCalculusOn_mul_right_eq_of_commute hsp_M hsp_B K hK hcomm_M hMB_eq

/-- Uniform norm bound `‖K(γ(ζ)/h)‖ ≤ C * (1 + h ^ (-μ))` for the RKCQ kernel symbol on the
exponential circle `‖ζ‖ = exp(-σ₁ h)`. -/
theorem exists_norm_rkcqKernelSymbol_expCircle_le
    {s p q : ℕ} {T : ButcherTableau s}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hord : T.IsOrder p) (hstage : T.HasStageOrder q)
    (hA : IsUnit T.matrix.det) (hast : T.IsAStable)
    (hinf : ‖T.stabilityAtInfinity‖ < 1)
    (himag : ∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (Complex.I * y)‖ < 1)
    {K : ℂ → ℂ} {σ₀ σ₁ C_K μ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : σ₀ < σ₁)
    (hK_diff : DifferentiableOn ℂ K {w : ℂ | σ₀ < w.re})
    (hC_K : 0 ≤ C_K) (hK_bound : ∀ w : ℂ, σ₀ < w.re → ‖K w‖ ≤ C_K * ‖w‖ ^ μ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ h ∈ Set.Ioc 0 h₀, ∀ ζ : ℂ, ‖ζ‖ = Real.exp (-σ₁ * h) →
        ‖rkcqKernelSymbol T K
          ⟨{w : ℂ | σ₀ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
          hK_diff h ζ‖ ≤ C * (1 + h ^ (-μ)) := by
  let σ₀' : ℝ := (σ₀ + σ₁) / 2
  have hσ₀'_pos : 0 < σ₀' := by dsimp [σ₀']; linarith
  have hσ₀_lt' : σ₀ < σ₀' := by dsimp [σ₀']; linarith
  have hσ₀'_lt : σ₀' < σ₁ := by dsimp [σ₀']; linarith
  obtain ⟨δ₁, _, c₂, C₂, α₀, _, _, C_proj, lam, hδ₁, _, hc₂, _, h2c₂_lt_α₀, hα₀_lt_C₂,
    _, _, hC_proj, hnear_br, _⟩ :=
    exists_rkcqLocalBranch hp hq hqp hord hstage hA hast hinf himag
  obtain ⟨h_sp, hh_sp, hsp_exp⟩ :=
    exists_step_spectrum_rkcqSymbol_expCircle hp hord hA hast hinf himag hσ₀'_pos hσ₀'_lt
  have hM_γ_nn := rkcqSymbolBound_nonneg hinf; have hα₀_pos : 0 < α₀ := by linarith
  obtain ⟨c₁, C₁, hc₁, hC₁, haway_spec⟩ :=
    exists_pos_re_bound_spectrum_rkcqSymbol_away_one hp hord hA hast hinf himag hδ₁
  obtain ⟨h_away, hh_away, C_away, hC_away, haway_bound⟩ :=
    exists_norm_holomorphicCalculusOn_smul_le_of_norm_and_spectrum (s := s)
      hM_γ_nn hc₁ hC₁ hσ₀ hK_diff hC_K hK_bound
  obtain ⟨h_near, hh_near, C_near, hC_near, hnear_bound⟩ :=
    exists_norm_holomorphicCalculusOn_smul_le_of_norm_and_spectrum (s := s)
      (add_nonneg (mul_nonneg hM_γ_nn hC_proj.le) (mul_nonneg hα₀_pos.le hC_proj.le))
      (by positivity : 0 < 2 * c₂) (h2c₂_lt_α₀.trans hα₀_lt_C₂) hσ₀ hK_diff hC_K hK_bound
  let h₀ : ℝ := min h_sp (min h_away (min h_near (c₂ / σ₀)))
  let C_loc : ℝ := C_K * (σ₀' ^ μ + c₂ ^ μ) * C_proj + C_near * C_proj
  let C : ℝ := max C_away C_loc + 1
  refine ⟨h₀, lt_min hh_sp (lt_min hh_away (lt_min hh_near (div_pos hc₂ hσ₀))), C,
    by dsimp [C]; linarith [hC_away, le_max_left C_away C_loc], fun h hh ζ hζ_eq ↦ ?_⟩
  have hh_pos : 0 < h := hh.1; have hhr_pos : 0 < h ^ (-μ) := Real.rpow_pos_of_pos hh_pos (-μ)
  have hζ_lt1 : ‖ζ‖ < 1 := by rw [hζ_eq]; exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have hsp_M' : spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol ζ) ⊆ {w : ℂ | σ₀' < w.re} :=
    hsp_exp h ⟨hh_pos, hh.2.trans (min_le_left _ _)⟩ ζ hζ_eq.le
  have hsp_M : spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol ζ) ⊆ (rhp σ₀ : Set ℂ) :=
    fun w hw ↦ hσ₀_lt'.trans (hsp_M' hw)
  have hMγ_le := norm_rkcqSymbol_le_of_norm_lt_one hA hinf hζ_lt1
  by_cases hfar : δ₁ ≤ ‖ζ - 1‖
  · rw [rkcqKernelSymbol_eq_of_subset hsp_M]
    exact ((haway_bound h ⟨hh_pos, hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
      (T.rkcqSymbol ζ) hMγ_le (haway_spec ζ hζ_lt1.le hfar) hsp_M).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC_away.le)).trans
      (mul_le_mul_of_nonneg_right
        (by dsimp [C]; linarith [le_max_left C_away C_loc]) (by linarith))
  · obtain ⟨hRlam, hdet, hRne, hlam_le, hdot, hQ_le, h1Q_le, hB_spec⟩ :=
      hnear_br ζ (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith) hζ_lt1
    let w : ℂ := lam ζ; let Q : CMat s := rkcqRankOneProj T w; let v : CVec s := rkcqRightEigvec T w
    let Ksym : CMat s := rkcqKernelSymbol T K (rhp σ₀) hK_diff h ζ
    have hsp_B : spectrum ℂ ((h⁻¹ : ℂ) • rkcqDefl T α₀ ζ w) ⊆ {z : ℂ | σ₀ < z.re} :=
      spectrum_rkcqB_subset hσ₀ hc₂ hh_pos
        (hh.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        hB_spec
    have hKBh_le := hnear_bound h ⟨hh_pos, hh.2.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))⟩ _
      (norm_rkcqB_le hα₀_pos.le hMγ_le hQ_le h1Q_le) hB_spec hsp_B
    have hζ_inv : (T.stabilityFunction w)⁻¹ = ζ := by rw [hRlam, inv_inv]
    have hv_ne : v ≠ 0 :=
      fun hv0 ↦ hdot (by rw [show rkcqRightEigvec T w = 0 from hv0, dotProduct_zero])
    have hMeig : ((h⁻¹ : ℂ) • T.rkcqSymbol ζ) *ᵥ v = ((h⁻¹ : ℂ) * w) • v := by
      have hγeig := rkcqSymbol_mulVec_rkcqRightEigvec hA hinf (by rwa [hζ_inv]) hdet hRne
      rw [hζ_inv] at hγeig; dsimp [v]; rw [Matrix.smul_mulVec, hγeig, smul_smul]
    have hKM_Q : Ksym * Q = K ((h⁻¹ : ℂ) * w) • Q := by
      dsimp [Ksym]; rw [rkcqKernelSymbol_eq_of_subset hsp_M]
      exact mul_rkcqRankOneProj_eq_smul
        (holomorphicCalculusOn_mulVec_of_eigenvector hsp_M K hK_diff hv_ne hMeig)
    have hw_re : σ₀' < ((h⁻¹ : ℂ) * w).re := hsp_M' (mem_spectrum_of_mulVec_eq_smul hv_ne hMeig)
    have hσ_rpow : 0 ≤ σ₀' ^ μ := Real.rpow_nonneg hσ₀'_pos.le μ
    have hc₂_rpow : 0 ≤ c₂ ^ μ := Real.rpow_nonneg hc₂.le μ
    have hrpow_w : ‖(h⁻¹ : ℂ) * w‖ ^ μ ≤ (σ₀' ^ μ + c₂ ^ μ) * (1 + h ^ (-μ)) := by
      by_cases hμ : 0 ≤ μ
      · have hw_hi : ‖(h⁻¹ : ℂ) * w‖ ≤ c₂ * h⁻¹ := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh_pos.le, mul_comm]
          exact mul_le_mul_of_nonneg_right hlam_le (inv_nonneg.mpr hh_pos.le)
        exact ((Real.rpow_le_rpow (norm_nonneg _) hw_hi hμ).trans_eq <| by
          rw [Real.mul_rpow hc₂.le (inv_nonneg.mpr hh_pos.le), Real.inv_rpow hh_pos.le μ,
            ← Real.rpow_neg hh_pos.le μ]).trans (mul_le_mul (le_add_of_nonneg_left hσ_rpow)
              (le_add_of_nonneg_left zero_le_one) hhr_pos.le (add_nonneg hσ_rpow hc₂_rpow))
      · have h2 := mul_le_mul (le_add_of_nonneg_right hc₂_rpow)
          (le_add_of_nonneg_right hhr_pos.le) zero_le_one (add_nonneg hσ_rpow hc₂_rpow)
        rw [mul_one] at h2; exact (Real.rpow_le_rpow_of_nonpos hσ₀'_pos
          (hw_re.le.trans (Complex.re_le_norm _)) (le_of_not_ge hμ)).trans h2
    have hpart1 : ‖Ksym * Q‖ ≤ C_K * (σ₀' ^ μ + c₂ ^ μ) * C_proj * (1 + h ^ (-μ)) := by
      rw [hKM_Q, norm_smul]
      exact (mul_le_mul ((hK_bound _ (hσ₀_lt'.trans hw_re)).trans
        (mul_le_mul_of_nonneg_left hrpow_w hC_K)) hQ_le (norm_nonneg _)
        (mul_nonneg hC_K (mul_nonneg (add_nonneg hσ_rpow hc₂_rpow) (by linarith)))).trans_eq
          (by ring)
    have hpart2 : ‖Ksym * (1 - Q)‖ ≤ C_near * C_proj * (1 + h ^ (-μ)) := by
      dsimp [Ksym]
      rw [rkcqKernelSymbol_mul_one_sub_proj_eq hA hinf hK_diff hζ_lt1 hRlam hdet hRne hdot
        hsp_M hsp_B]
      exact ((norm_mul_le _ _).trans (mul_le_mul hKBh_le h1Q_le (norm_nonneg _)
        (mul_nonneg hC_near.le hhr_pos.le))).trans <| by
          rw [show C_near * h ^ (-μ) * C_proj = (C_near * C_proj) * h ^ (-μ) by ring]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
            (mul_nonneg hC_near.le hC_proj.le)
    have hloc : ‖Ksym‖ ≤ C_loc * (1 + h ^ (-μ)) := by
      rw [show Ksym = Ksym * Q + Ksym * (1 - Q) by rw [← mul_add, add_sub_cancel, mul_one]]
      exact (norm_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp [C_loc]; ring))
    exact hloc.trans (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith [le_max_right C_away C_loc]) (by linarith))

end ExpCircleBound

/-! ### 3. Vertical-Line Integral Helpers and Main Transfer-Error Integral Bound -/

section TransferIntegralBound
private lemma norm_vert_ge_re {σ₁ : ℝ} (y : ℝ) : σ₁ ≤ vnorm σ₁ y := by
  simpa [vnorm, Complex.add_re] using Complex.re_le_norm ((σ₁ : ℂ) + (y : ℂ) * Complex.I)

private lemma norm_vert_ge_abs (σ₁ y : ℝ) : |y| ≤ vnorm σ₁ y := by
  simpa [vnorm, Complex.add_im] using Complex.abs_im_le_norm ((σ₁ : ℂ) + (y : ℂ) * Complex.I)

private lemma norm_vert_neg (σ₁ y : ℝ) : vnorm σ₁ (-y) = vnorm σ₁ y := by
  dsimp [vnorm]
  rw [show (σ₁ : ℂ) + ((-y : ℝ) : ℂ) * Complex.I =
    starRingEnd ℂ ((σ₁ : ℂ) + (y : ℂ) * Complex.I) by simp, Complex.norm_conj]

private lemma integrable_norm_vert_rpow_neg {σ₁ α : ℝ} (hσ₁ : 0 < σ₁) (hα : 1 < α) :
    Integrable (fun y : ℝ ↦ vnorm σ₁ y ^ (-α)) := by
  have hcont : Continuous (fun y : ℝ ↦ vnorm σ₁ y ^ (-α)) :=
    (continuous_norm.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const))).rpow_const
      fun y ↦ Or.inl (lt_of_lt_of_le hσ₁ (norm_vert_ge_re y)).ne'
  have h_Ioi : IntegrableOn (fun y : ℝ ↦ vnorm σ₁ y ^ (-α)) (Set.Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one).mono'
      hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy_pos : 0 < y := zero_lt_one.trans hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow_of_nonpos hy_pos
      (by simpa [abs_of_pos hy_pos] using norm_vert_ge_abs σ₁ y) (by linarith)
  have h_Iio : IntegrableOn (fun y : ℝ ↦ vnorm σ₁ y ^ (-α)) (Set.Iio (-1)) := by
    have hcomp := h_Ioi.comp_neg; rw [Set.neg_Ioi] at hcomp
    exact hcomp.congr_fun (fun y _ ↦ by dsimp; rw [norm_vert_neg]) measurableSet_Iio
  have hunion : (Set.Iio (-1 : ℝ) ∪ Set.Icc (-1) 1) ∪ Set.Ioi 1 = Set.univ := by
    ext y; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge y (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact (le_or_gt y 1).imp (fun h2 ↦ Or.inr ⟨h1, h2⟩) id
  rw [← integrableOn_univ, ← hunion]; exact (h_Iio.union hcont.integrableOn_Icc).union h_Ioi

private lemma integral_indicator_norm_vert_ge_le {σ₁ α : ℝ} (hσ₁ : 0 < σ₁) (hα : 1 < α) :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ M : ℝ, 0 < M →
      (∫ y : ℝ, Set.indicator {y : ℝ | M ≤ vnorm σ₁ y} (fun y : ℝ ↦ vnorm σ₁ y ^ (-α)) y) ≤
        C_tail * M ^ (1 - α) := by
  let f : ℝ → ℝ := fun y ↦ vnorm σ₁ y ^ (-α)
  have hf_int : Integrable f := integrable_norm_vert_rpow_neg hσ₁ hα
  have hf_nn : ∀ y, 0 ≤ f y := fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  let I_tot : ℝ := ∫ y : ℝ, f y; have hI_tot_nn : 0 ≤ I_tot := integral_nonneg hf_nn
  let C_tail : ℝ := max (I_tot * (2 * σ₁) ^ (α - 1)) (2 ^ α / (α - 1)) + 1
  have hC_tail_pos : 0 < C_tail := by
    have h1 : 0 < 2 ^ α / (α - 1) := div_pos (Real.rpow_pos_of_pos two_pos α) (by linarith)
    have h2 := le_max_right (I_tot * (2 * σ₁) ^ (α - 1)) (2 ^ α / (α - 1))
    dsimp [C_tail]; linarith
  refine ⟨C_tail, hC_tail_pos, fun M hM ↦ ?_⟩
  have hmeas : MeasurableSet {y : ℝ | M ≤ vnorm σ₁ y} :=
    (isClosed_le continuous_const (continuous_norm.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).measurableSet
  by_cases hM_le : M ≤ 2 * σ₁
  · have h1 : (∫ y : ℝ, Set.indicator {y : ℝ | M ≤ vnorm σ₁ y} f y) ≤ I_tot :=
      integral_mono (hf_int.indicator hmeas) hf_int fun y ↦ by
        by_cases hy : y ∈ {y : ℝ | M ≤ vnorm σ₁ y} <;> simp [hy, hf_nn y]
    have hpow : (1 : ℝ) ≤ (2 * σ₁) ^ (α - 1) * M ^ (1 - α) := by
      have hm := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hM.le hM_le (sub_nonneg.mpr hα.le)) (Real.rpow_nonneg hM.le (1 - α))
      rwa [← Real.rpow_add hM, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero] at hm
    have h2 : I_tot ≤ (I_tot * (2 * σ₁) ^ (α - 1)) * M ^ (1 - α) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hpow hI_tot_nn
    have hle := le_max_left (I_tot * (2 * σ₁) ^ (α - 1)) (2 ^ α / (α - 1))
    exact (h1.trans h2).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C_tail]; linarith) (Real.rpow_nonneg hM.le _))
  · push Not at hM_le; have hM2_pos : 0 < M / 2 := half_pos hM
    have hsub : {y : ℝ | M ≤ vnorm σ₁ y} ⊆ Set.Ioi (M / 2) ∪ Set.Iic (-(M / 2)) := fun y hy ↦ by
      have hnorm_le : vnorm σ₁ y ≤ σ₁ + |y| :=
        (norm_add_le _ _).trans_eq (by simp [Real.norm_of_nonneg hσ₁.le])
      exact (lt_abs.mp (by linarith [show M ≤ vnorm σ₁ y from hy] : M / 2 < |y|)).imp id
        fun hneg ↦ show y ≤ -(M / 2) by linarith
    have h_Ioi_int : (∫ y in Set.Ioi (M / 2), y ^ (-α)) = (M / 2) ^ (1 - α) / (α - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith : -α < -1) hM2_pos, show -α + 1 = 1 - α by ring]
      field_simp [show (1 - α) ≠ 0 by linarith, show (α - 1) ≠ 0 by linarith]; ring
    have h_Iic_eq : (∫ y in Set.Iic (-(M / 2)), f y) = ∫ y in Set.Ioi (M / 2), f y := by
      rw [← integral_comp_neg_Ioi (M / 2) f]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by dsimp [f]; rw [norm_vert_neg]
    have h_Ioi_f_le : (∫ y in Set.Ioi (M / 2), f y) ≤ ∫ y in Set.Ioi (M / 2), y ^ (-α) :=
      setIntegral_mono_on hf_int.integrableOn
        (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) hM2_pos) measurableSet_Ioi
        fun y hy ↦ Real.rpow_le_rpow_of_nonpos (hM2_pos.trans hy)
          (by simpa [abs_of_pos (hM2_pos.trans hy)] using norm_vert_ge_abs σ₁ y) (by linarith)
    have hind_le : (∫ y : ℝ, Set.indicator {y : ℝ | M ≤ vnorm σ₁ y} f y) ≤
        (∫ y in Set.Ioi (M / 2), f y) + ∫ y in Set.Iic (-(M / 2)), f y := by
      rw [integral_indicator hmeas, ← setIntegral_union
        (Set.disjoint_left.mpr fun y h1 h2 ↦ by linarith [Set.mem_Ioi.mp h1, Set.mem_Iic.mp h2])
        measurableSet_Iic hf_int.integrableOn hf_int.integrableOn]
      exact setIntegral_mono_set hf_int.integrableOn
        (Filter.Eventually.of_forall hf_nn) (Filter.Eventually.of_forall hsub)
    have hpow_M2 : 2 * ((M / 2) ^ (1 - α) / (α - 1)) = (2 ^ α / (α - 1)) * M ^ (1 - α) := by
      rw [Real.div_rpow hM.le two_pos.le]
      have h2pow : (2 : ℝ) / (2 : ℝ) ^ (1 - α) = (2 : ℝ) ^ α := by
        rw [div_eq_mul_inv, ← Real.rpow_neg two_pos.le,
          ← Real.rpow_one_add' two_pos.le (by linarith)]; congr 1; ring
      rw [show 2 * (M ^ (1 - α) / 2 ^ (1 - α) / (α - 1)) =
        (2 / 2 ^ (1 - α)) / (α - 1) * M ^ (1 - α) by ring, h2pow]
    have hle := le_max_right (I_tot * (2 * σ₁) ^ (α - 1)) (2 ^ α / (α - 1))
    exact (show (∫ y : ℝ, Set.indicator {y : ℝ | M ≤ vnorm σ₁ y} f y) ≤
      (2 ^ α / (α - 1)) * M ^ (1 - α) by
        linarith [hind_le, h_Iic_eq, h_Ioi_f_le, h_Ioi_int, hpow_M2]).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C_tail]; linarith) (Real.rpow_nonneg hM.le _))

private lemma integral_rkcqMajorant_le {p q r : ℕ} {σ₁ μ δ₀' C_A C_B2 C_K C_hi : ℝ}
    (hp : 1 ≤ p) (hσ₁ : 0 < σ₁) (hδ₀' : 0 < δ₀')
    (hC_A : 0 ≤ C_A) (hC_B2 : 0 ≤ C_B2) (hC_K : 0 ≤ C_K) (hC_hi : 0 ≤ C_hi)
    (hr : max ((p : ℝ) + μ + 1) (max (p : ℝ) ((q : ℝ) + 1)) < (r : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ F : ℝ → ℝ,
      Continuous F → (∀ y : ℝ, 0 ≤ F y) →
      (∀ y : ℝ, vnorm σ₁ y < δ₀' / h →
        F y ≤ ((C_A * h ^ (p : ℝ)) * vnorm σ₁ y ^ ((p : ℝ) + μ + 1) +
          (C_B2 * h ^ ((q : ℝ) + 1 - μ)) * vnorm σ₁ y ^ ((q : ℝ) + 1)) /
          vnorm σ₁ y ^ (r + 1)) →
      (∀ y : ℝ, δ₀' / h ≤ vnorm σ₁ y →
        F y ≤ (C_K * vnorm σ₁ y ^ μ + C_hi * (1 + h ^ (-μ))) / vnorm σ₁ y ^ (r + 1)) →
      Integrable F ∧ (∫ y : ℝ, F y) ≤ C * h ^ min (p : ℝ) ((q : ℝ) + 1 - μ) := by
  have hr_pμ : (p : ℝ) + μ + 1 < (r : ℝ) := lt_of_le_of_lt (le_max_left _ _) hr
  have hr_p : (p : ℝ) < (r : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hr
  have hr_q : (q : ℝ) + 1 < (r : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hr
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  let α_A : ℝ := (r : ℝ) - ((p : ℝ) + μ); let α_B2 : ℝ := (r : ℝ) - (q : ℝ)
  let α_K : ℝ := (r : ℝ) + 1 - μ; let α_D : ℝ := (r : ℝ) + 1
  have hint_A := integrable_norm_vert_rpow_neg hσ₁ (α := α_A) (by dsimp [α_A]; linarith)
  have hint_B2 := integrable_norm_vert_rpow_neg hσ₁ (α := α_B2) (by dsimp [α_B2]; linarith)
  have hint_K := integrable_norm_vert_rpow_neg hσ₁ (α := α_K) (by dsimp [α_K]; linarith)
  have hint_D := integrable_norm_vert_rpow_neg hσ₁ (α := α_D) (by dsimp [α_D]; linarith)
  obtain ⟨Ct_K, hCt_K, htail_K⟩ :=
    integral_indicator_norm_vert_ge_le hσ₁ (α := α_K) (by dsimp [α_K]; linarith)
  obtain ⟨Ct_D, hCt_D, htail_D⟩ :=
    integral_indicator_norm_vert_ge_le hσ₁ (α := α_D) (by dsimp [α_D]; linarith)
  let I_A : ℝ := ∫ y : ℝ, vnorm σ₁ y ^ (-α_A); let I_B2 : ℝ := ∫ y : ℝ, vnorm σ₁ y ^ (-α_B2)
  have hI_A_nn : 0 ≤ I_A := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hI_B2_nn : 0 ≤ I_B2 := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  let C : ℝ := C_A * I_A + C_B2 * I_B2 +
    C_K * Ct_K * δ₀' ^ (1 - α_K) + 2 * (C_hi * Ct_D * δ₀' ^ (1 - α_D)) + 1
  refine ⟨C, by have : 0 ≤ C - 1 := by dsimp [C]; rw [add_sub_cancel_right]; positivity
                linarith, fun h hh F hF_cont hF_nn hF_lo hF_hi ↦ ?_⟩
  have hh_pos : 0 < h := hh.1; have hh_le1 : h ≤ 1 := hh.2
  let S_hi : Set ℝ := {y : ℝ | δ₀' / h ≤ vnorm σ₁ y}
  have hS_hi_meas : MeasurableSet S_hi := (isClosed_le continuous_const (continuous_norm.comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).measurableSet
  let f1 : ℝ → ℝ := fun y ↦ (C_A * h ^ (p : ℝ)) * vnorm σ₁ y ^ (-α_A)
  let f2 : ℝ → ℝ := fun y ↦ (C_B2 * h ^ ((q : ℝ) + 1 - μ)) * vnorm σ₁ y ^ (-α_B2)
  let f3 : ℝ → ℝ := fun y ↦ C_K * Set.indicator S_hi (fun y ↦ vnorm σ₁ y ^ (-α_K)) y
  let f4 : ℝ → ℝ := fun y ↦
    (C_hi * (1 + h ^ (-μ))) * Set.indicator S_hi (fun y ↦ vnorm σ₁ y ^ (-α_D)) y
  have hi1 : Integrable f1 := hint_A.const_mul _; have hi2 : Integrable f2 := hint_B2.const_mul _
  have hi3 : Integrable f3 := (hint_K.indicator hS_hi_meas).const_mul _
  have hi4 : Integrable f4 := (hint_D.indicator hS_hi_meas).const_mul _
  let g : ℝ → ℝ := fun y ↦ f1 y + f2 y + f3 y + f4 y
  have hg_int : Integrable g := ((hi1.add hi2).add hi3).add hi4
  have hdom : ∀ y : ℝ, F y ≤ g y := fun y ↦ by
    have hsv_pos : 0 < vnorm σ₁ y := lt_of_lt_of_le hσ₁ (norm_vert_ge_re y)
    have hpow_r1 : vnorm σ₁ y ^ (r + 1) = vnorm σ₁ y ^ ((r : ℝ) + 1) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    have hrpow_mul : ∀ a : ℝ, vnorm σ₁ y ^ (-a) * vnorm σ₁ y ^ ((r : ℝ) + 1) =
        vnorm σ₁ y ^ ((r : ℝ) + 1 - a) := fun a ↦ by rw [← Real.rpow_add hsv_pos]; congr 1; ring
    by_cases hlow : vnorm σ₁ y < δ₀' / h
    · have hA_p := (hrpow_mul α_A).trans (by congr 1; dsimp [α_A]; ring :
        vnorm σ₁ y ^ ((r : ℝ) + 1 - α_A) = vnorm σ₁ y ^ ((p : ℝ) + μ + 1))
      have hB2_p := (hrpow_mul α_B2).trans (by congr 1; dsimp [α_B2]; ring :
        vnorm σ₁ y ^ ((r : ℝ) + 1 - α_B2) = vnorm σ₁ y ^ ((q : ℝ) + 1))
      have h12 : F y ≤ f1 y + f2 y := (hF_lo y hlow).trans_eq <|
        (div_eq_iff (pow_pos hsv_pos (r + 1)).ne').mpr <| by
          dsimp [f1, f2]; rw [hpow_r1, ← hA_p, ← hB2_p]; ring
      have hf34 : 0 ≤ f3 y + f4 y := add_nonneg
        (mul_nonneg hC_K (Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _))
        (mul_nonneg (mul_nonneg hC_hi (by linarith [Real.rpow_pos_of_pos hh_pos (-μ)]))
          (Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _))
      dsimp [g]; linarith
    · have hy_hi : y ∈ S_hi := not_lt.mp hlow
      have hK_p := (hrpow_mul α_K).trans (by congr 1; dsimp [α_K]; ring :
        vnorm σ₁ y ^ ((r : ℝ) + 1 - α_K) = vnorm σ₁ y ^ μ)
      have hD_p : vnorm σ₁ y ^ (-α_D) * vnorm σ₁ y ^ ((r : ℝ) + 1) = 1 :=
        (hrpow_mul α_D).trans <| by
          rw [show (r : ℝ) + 1 - α_D = 0 by dsimp [α_D]; ring, Real.rpow_zero]
      have h34 : F y ≤ f3 y + f4 y := (hF_hi y hy_hi).trans_eq <|
        (div_eq_iff (pow_pos hsv_pos (r + 1)).ne').mpr <| by
          dsimp [f3, f4]; rw [Set.indicator_of_mem hy_hi, Set.indicator_of_mem hy_hi, hpow_r1,
            ← hK_p, show (C_K * vnorm σ₁ y ^ (-α_K) + C_hi * (1 + h ^ (-μ)) * vnorm σ₁ y ^ (-α_D)) *
              vnorm σ₁ y ^ ((r : ℝ) + 1) =
              C_K * (vnorm σ₁ y ^ (-α_K) * vnorm σ₁ y ^ ((r : ℝ) + 1)) +
              C_hi * (1 + h ^ (-μ)) * (vnorm σ₁ y ^ (-α_D) * vnorm σ₁ y ^ ((r : ℝ) + 1)) by ring,
            hD_p, mul_one]
      have hf12 : 0 ≤ f1 y + f2 y := by dsimp [f1, f2]; positivity
      dsimp [g]; linarith
  have hF_int : Integrable F := hg_int.mono' hF_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hF_nn y)]; exact hdom y)
  refine ⟨hF_int, ?_⟩
  let e_min : ℝ := min (p : ℝ) ((q : ℝ) + 1 - μ)
  have hpow : ∀ {e : ℝ}, e_min ≤ e → h ^ e ≤ h ^ e_min :=
    fun he ↦ Real.rpow_le_rpow_of_exponent_ge hh_pos hh_le1 he
  have htail_pow : ∀ a : ℝ, (δ₀' / h) ^ (1 - a) = δ₀' ^ (1 - a) * h ^ (a - 1) := fun a ↦ by
    rw [Real.div_rpow hδ₀'.le hh_pos.le, div_eq_mul_inv, ← Real.rpow_neg hh_pos.le]; congr 2; ring
  have hI1 : (∫ y : ℝ, f1 y) ≤ (C_A * I_A) * h ^ e_min := by
    dsimp [f1, I_A]; rw [integral_const_mul, mul_comm C_A, mul_assoc, mul_comm (h ^ (p : ℝ))]
    exact mul_le_mul_of_nonneg_left (hpow (min_le_left _ _)) (mul_nonneg hC_A hI_A_nn)
  have hI2 : (∫ y : ℝ, f2 y) ≤ (C_B2 * I_B2) * h ^ e_min := by
    dsimp [f2, I_B2]
    rw [integral_const_mul, mul_comm C_B2, mul_assoc, mul_comm (h ^ ((q : ℝ) + 1 - μ))]
    exact mul_le_mul_of_nonneg_left (hpow (min_le_right _ _)) (mul_nonneg hC_B2 hI_B2_nn)
  have hI3 : (∫ y : ℝ, f3 y) ≤ (C_K * Ct_K * δ₀' ^ (1 - α_K)) * h ^ e_min := by
    dsimp [f3]; rw [integral_const_mul]
    have h1 := htail_K (δ₀' / h) (div_pos hδ₀' hh_pos); rw [htail_pow] at h1
    have h2 : C_K * (∫ y : ℝ, Set.indicator S_hi (fun y ↦ vnorm σ₁ y ^ (-α_K)) y) ≤
        (C_K * Ct_K * δ₀' ^ (1 - α_K)) * h ^ (α_K - 1) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left h1 hC_K
    exact h2.trans (mul_le_mul_of_nonneg_left
      (hpow ((min_le_left _ _).trans (by dsimp [α_K]; linarith))) (by positivity))
  have hI4 : (∫ y : ℝ, f4 y) ≤ (2 * (C_hi * Ct_D * δ₀' ^ (1 - α_D))) * h ^ e_min := by
    dsimp [f4]; rw [integral_const_mul]
    have h1 := htail_D (δ₀' / h) (div_pos hδ₀' hh_pos); rw [htail_pow] at h1
    have hsum_h : (1 + h ^ (-μ)) * h ^ (α_D - 1) ≤ 2 * h ^ e_min := by
      rw [add_mul, one_mul, ← Real.rpow_add hh_pos]
      linarith [hpow ((min_le_left _ _).trans (by dsimp [α_D]; linarith) : e_min ≤ α_D - 1),
        hpow ((min_le_left _ _).trans (by dsimp [α_D]; linarith) : e_min ≤ -μ + (α_D - 1))]
    have h2 : (C_hi * (1 + h ^ (-μ))) *
          (∫ y : ℝ, Set.indicator S_hi (fun y ↦ vnorm σ₁ y ^ (-α_D)) y) ≤
        (C_hi * Ct_D * δ₀' ^ (1 - α_D)) * ((1 + h ^ (-μ)) * h ^ (α_D - 1)) :=
      (mul_le_mul_of_nonneg_left h1
        (mul_nonneg hC_hi (by linarith [Real.rpow_pos_of_pos hh_pos (-μ)]))).trans_eq (by ring)
    exact h2.trans ((mul_le_mul_of_nonneg_left hsum_h (by positivity)).trans_eq (by ring))
  have hg_split : (∫ y : ℝ, g y) =
      (∫ y : ℝ, f1 y) + (∫ y : ℝ, f2 y) + (∫ y : ℝ, f3 y) + ∫ y : ℝ, f4 y := by
    have h12 : Integrable (fun y ↦ f1 y + f2 y) := hi1.add hi2
    have h123 : Integrable (fun y ↦ f1 y + f2 y + f3 y) := h12.add hi3
    dsimp [g]; rw [integral_add h123 hi4, integral_add h12 hi3, integral_add hi1 hi2]
  have hsum_le : (∫ y : ℝ, f1 y) + (∫ y : ℝ, f2 y) + (∫ y : ℝ, f3 y) + (∫ y : ℝ, f4 y) ≤
      (C_A * I_A + C_B2 * I_B2 + C_K * Ct_K * δ₀' ^ (1 - α_K) +
        2 * (C_hi * Ct_D * δ₀' ^ (1 - α_D))) * h ^ e_min :=
    (add_le_add (add_le_add (add_le_add hI1 hI2) hI3) hI4).trans_eq (by ring)
  exact (((integral_mono hF_int hg_int hdom).trans_eq hg_split).trans hsum_le).trans
    (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_pos_of_pos hh_pos e_min).le)

private lemma norm_dotProduct_invWeights_le {s : ℕ} (T : ButcherTableau s) (y : CVec s) :
    ‖rkcqTailOp T y‖ ≤ rkcqWeightsNorm T * ‖y‖ := by
  rw [rkcqWeightsNorm]
  have h1 : ‖rkcqTailOp T y‖ ≤ ∑ i : Fin s, ‖T.complexWeights i‖ * ‖(T.complexMatrix⁻¹ *ᵥ y) i‖ :=
    (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
  have h2 : (∑ i : Fin s, ‖T.complexWeights i‖ * ‖(T.complexMatrix⁻¹ *ᵥ y) i‖) ≤
      (∑ i : Fin s, ‖T.complexWeights i‖) * ‖T.complexMatrix⁻¹ *ᵥ y‖ := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg _)
  exact (h1.trans h2).trans <| (mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (by ring)

private lemma continuous_sum_univ {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]
    (f : ι → X → ℂ) (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  exact Finset.induction_on (Finset.univ : Finset ι) continuous_const fun a t ha ih ↦
    ((hf a).add ih).congr fun x ↦ (Finset.sum_insert (f := fun i ↦ f i x) ha).symm

private lemma continuous_rkcqTransferError_vert {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {K : ℂ → ℂ} {σ₀ σ₂ σ₁ h : ℝ} (hσ₀ : 0 < σ₀) (hσ₂ : σ₀ < σ₂) (hσ₁ : σ₂ < σ₁)
    (hh : 0 < h) (hK_diff : DifferentiableOn ℂ K {w : ℂ | σ₀ < w.re})
    (hsp_ball : ∀ ζ ∈ Metric.ball (0 : ℂ) (Real.exp (-σ₂ * h)),
      spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol ζ) ⊆ {w : ℂ | σ₀ < w.re}) :
    Continuous (fun y : ℝ ↦
      rkcqTransferError T K (rhp σ₀) hK_diff h ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) := by
  let f_vert : ℝ → ℂ := fun y ↦ (σ₁ : ℂ) + (y : ℂ) * Complex.I
  let g_exp : ℝ → ℂ := fun y ↦ Complex.exp (-f_vert y * (h : ℂ))
  let Ksym : ℂ → CMat s := rkcqKernelSymbol T K (rhp σ₀) hK_diff h
  let ec : ℝ → CVec s := fun y j ↦ Complex.exp (f_vert y * (h : ℂ) * (T.nodes j : ℂ))
  have hf_vert : Continuous f_vert :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hg_exp : Continuous g_exp := Complex.continuous_exp.comp (hf_vert.neg.mul continuous_const)
  have hg_norm : ∀ y : ℝ, ‖g_exp y‖ = Real.exp (-σ₁ * h) := fun y ↦ by
    simp [g_exp, f_vert, Complex.norm_exp]
  have hK_vert : Continuous (fun y : ℝ ↦ K (f_vert y)) :=
    hK_diff.continuousOn.comp_continuous hf_vert fun y ↦ by
      change σ₀ < (f_vert y).re; simp [f_vert]; linarith
  have hsym_vert : Continuous (fun y : ℝ ↦ Ksym (g_exp y)) :=
    (differentiableOn_rkcqKernelSymbol (U := rhp σ₀) hA hinf hK_diff Metric.isOpen_ball
      (Metric.ball_subset_ball (Real.exp_lt_one_iff.mpr (by nlinarith)).le)
      hsp_ball).continuousOn.comp_continuous hg_exp fun y ↦ by
      rw [Metric.mem_ball, dist_zero_right, hg_norm y]; exact Real.exp_lt_exp.mpr (by nlinarith)
  have hpref : Continuous (fun y : ℝ ↦ rkcqPref T (g_exp y)) :=
    hg_exp.div (continuous_const.sub (continuous_const.mul hg_exp)) fun y ↦ by
      have hlt : ‖g_exp y‖ < 1 := by rw [hg_norm y]; exact Real.exp_lt_one_iff.mpr (by nlinarith)
      rw [mul_comm]; exact norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr hinf)
        (norm_one_sub_mul_stabilityAtInfinity_ge (T := T) hlt))
  have hec : Continuous ec := continuous_pi fun j ↦
    Complex.continuous_exp.comp ((hf_vert.mul continuous_const).mul continuous_const)
  have hent_cont : ∀ i j : Fin s, Continuous (fun y : ℝ ↦ Ksym (g_exp y) i j) := fun i j ↦ by
    rw [show (fun y : ℝ ↦ Ksym (g_exp y) i j) =
        fun y ↦ ((Matrix.ofContinuousLinearEquiv ℂ).symm (Ksym (g_exp y))) i j by
      ext y; simp [Matrix.coe_ofContinuousLinearEquiv_symm]]
    exact ((continuous_apply j).comp (continuous_apply i)).comp
      ((Matrix.ofContinuousLinearEquiv ℂ).symm.continuous.comp hsym_vert)
  have hmv : Continuous (fun y : ℝ ↦ Ksym (g_exp y) *ᵥ ec y) :=
    continuous_pi fun i ↦ continuous_sum_univ _ fun j ↦
      (hent_cont i j).mul ((continuous_apply j).comp hec)
  have hdot : Continuous (fun y : ℝ ↦ rkcqTailOp T (Ksym (g_exp y) *ᵥ ec y)) :=
    continuous_sum_univ _ fun i ↦ continuous_const.mul <|
      continuous_sum_univ _ fun j ↦ continuous_const.mul ((continuous_apply j).comp hmv)
  rw [show (fun y : ℝ ↦ rkcqTransferError T K (rhp σ₀) hK_diff h (f_vert y)) =
      fun y ↦ K (f_vert y) - rkcqPref T (g_exp y) * rkcqTailOp T (Ksym (g_exp y) *ᵥ ec y) by
    ext y; exact rkcqTransferError_def T K (rhp σ₀) hK_diff h (f_vert y)]
  exact hK_vert.sub (hpref.mul hdot)

private lemma rkcqTransferError_lowFreq_bound {s p q : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {K : ℂ → ℂ} {σ₀ σ₀' σ₁ C_K μ α₀ C_ord C_stg C_proj C_lip C_near δ₀' h : ℝ}
    (hσ₀_lt' : σ₀ < σ₀') (hσ₀'_lt : σ₀' < σ₁) (hσ₁_pos : 0 < σ₁) (hC_K : 0 ≤ C_K)
    (hC_ord : 0 < C_ord) (hC_proj : 0 < C_proj) (hC_lip : 0 < C_lip) (hC_near : 0 < C_near)
    (hh_pos : 0 < h) (hδ₀'_ord : C_ord * δ₀' ^ p ≤ 1 / 2)
    (hK_diff : DifferentiableOn ℂ K {w : ℂ | σ₀ < w.re})
    (hK_bound : ∀ w : ℂ, σ₀ < w.re → ‖K w‖ ≤ C_K * ‖w‖ ^ μ)
    (hlip_bound : ∀ s1 s2 : ℂ, σ₀' ≤ s1.re → σ₀' ≤ s2.re →
      ‖s2 - s1‖ ≤ ‖s1‖ / 2 → ‖K s1 - K s2‖ ≤ C_lip * ‖s1‖ ^ μ * ‖s1 - s2‖)
    {sv w : ℂ} (hsv_re : sv.re = σ₁) (hz_le' : ‖sv * (h : ℂ)‖ ≤ δ₀')
    (hRlam : T.stabilityFunction w = (Complex.exp (-(sv * (h : ℂ))))⁻¹)
    (hdet : (T.stabilityPencil w).det ≠ 0) (hRne : T.stabilityFunction w ≠ 0)
    (hdot_ne : dotProduct (rkcqLeftEigvec T w) (rkcqRightEigvec T w) ≠ 0)
    (h1Q_le : ‖(1 : CMat s) - rkcqRankOneProj T w‖ ≤ C_proj)
    (hlam_diff : ‖w - sv * (h : ℂ)‖ ≤ C_ord * ‖sv * (h : ℂ)‖ ^ (p + 1))
    (hstg_diff : ‖(fun j : Fin s ↦ Complex.exp (sv * (h : ℂ) * (T.nodes j : ℂ))) -
      rkcqRightEigvec T w‖ ≤ C_stg * ‖sv * (h : ℂ)‖ ^ (q + 1))
    (hdot_diff : ‖dotProduct (rkcqLeftEigvec T w)
      ((fun j : Fin s ↦ Complex.exp (sv * (h : ℂ) * (T.nodes j : ℂ))) -
        rkcqRightEigvec T w)‖ ≤ C_ord * ‖sv * (h : ℂ)‖ ^ p)
    (hdot_inv_le : ‖(dotProduct (rkcqLeftEigvec T w) (rkcqRightEigvec T w))⁻¹‖ ≤ C_proj)
    (hsp_M' : spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol (Complex.exp (-(sv * (h : ℂ))))) ⊆
      {z : ℂ | σ₀' < z.re})
    (hsp_B : spectrum ℂ ((h⁻¹ : ℂ) • rkcqDefl T α₀ (Complex.exp (-(sv * (h : ℂ)))) w) ⊆
      {z : ℂ | σ₀ < z.re})
    (hKBh_le : ‖TauCeti.holomorphicCalculusOn
      ((h⁻¹ : ℂ) • rkcqDefl T α₀ (Complex.exp (-(sv * (h : ℂ)))) w)
      (rhp σ₀) hsp_B (TauCeti.HolomorphicFunctions.of _ K hK_diff)‖ ≤ C_near * h ^ (-μ)) :
    ‖rkcqTransferError T K (rhp σ₀) hK_diff h sv‖ ≤
      ((C_lip * C_ord + C_proj * C_ord * C_K *
          max ((1 / 2 : ℝ) ^ μ) ((3 / 2 : ℝ) ^ μ) * σ₁⁻¹) * h ^ (p : ℝ)) *
        ‖sv‖ ^ ((p : ℝ) + μ + 1) +
      ((rkcqPrefBound T * rkcqWeightsNorm T * (C_near * C_proj) * C_stg) *
        h ^ ((q : ℝ) + 1 - μ)) * ‖sv‖ ^ ((q : ℝ) + 1) := by
  let z : ℂ := sv * (h : ℂ); let ζ : ℂ := Complex.exp (-z); let s' : ℂ := (h⁻¹ : ℂ) * w
  let v : CVec s := rkcqRightEigvec T w; let u : CVec s := rkcqLeftEigvec T w
  let Q : CMat s := rkcqRankOneProj T w; let M : CMat s := (h⁻¹ : ℂ) • T.rkcqSymbol ζ
  let ec : CVec s := fun j ↦ Complex.exp (z * (T.nodes j : ℂ)); let d : CVec s := ec - v
  let Ksym : CMat s := rkcqKernelSymbol T K (rhp σ₀) hK_diff h ζ
  let M_fac : ℝ := max ((1 / 2 : ℝ) ^ μ) ((3 / 2 : ℝ) ^ μ)
  have hM_fac_pos : 0 < M_fac := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) μ)
    (le_max_left _ _)
  have hsv_ge : σ₁ ≤ ‖sv‖ := hsv_re ▸ Complex.re_le_norm sv
  have hsv_pos : 0 < ‖sv‖ := lt_of_lt_of_le hσ₁_pos hsv_ge
  have hz_norm : ‖z‖ = ‖sv‖ * h := by simp [z, Real.norm_of_nonneg hh_pos.le]
  have hζ_lt1 : ‖ζ‖ < 1 := by
    rw [show ζ = Complex.exp (-z) from rfl, Complex.norm_exp,
      show (-z).re = -σ₁ * h by simp [z, hsv_re]]
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have hsp_M : spectrum ℂ M ⊆ (rhp σ₀ : Set ℂ) := fun z' hz' ↦ hσ₀_lt'.trans (hsp_M' hz')
  have hζ_inv : (T.stabilityFunction w)⁻¹ = ζ := by rw [hRlam, inv_inv]
  have hv_ne : v ≠ 0 :=
    fun hv0 ↦ hdot_ne (by rw [show rkcqRightEigvec T w = 0 from hv0, dotProduct_zero])
  have hMeig : M *ᵥ v = s' • v := by
    have hγeig := rkcqSymbol_mulVec_rkcqRightEigvec hA hinf (by rwa [hζ_inv]) hdet hRne
    rw [hζ_inv] at hγeig; dsimp [M, s', v]; rw [Matrix.smul_mulVec, hγeig, smul_smul]
  have hKM_v : Ksym *ᵥ v = K s' • v := by
    dsimp [Ksym]; rw [rkcqKernelSymbol_eq_of_subset hsp_M]
    exact holomorphicCalculusOn_mulVec_of_eigenvector hsp_M K hK_diff hv_ne hMeig
  have hpref_v : rkcqPref T ζ * rkcqTailOp T (Ksym *ᵥ v) = K s' := by
    rw [rkcqTailOp, hKM_v, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_invWeights_rkcqRightEigvec hA hdet, hRlam]
    have h1_ne : 1 - (T.stabilityAtInfinity : ℂ) * ζ ≠ 0 := by
      rw [mul_comm]; exact norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr hinf)
        (norm_one_sub_mul_stabilityAtInfinity_ge (T := T) hζ_lt1))
    have hfrac : rkcqPref T ζ * (ζ⁻¹ - (T.stabilityAtInfinity : ℂ)) = 1 := by
      rw [rkcqPref, div_mul_eq_mul_div, mul_sub, mul_inv_cancel₀ (Complex.exp_ne_zero _),
        mul_comm ζ, div_self h1_ne]
    rw [← mul_assoc, mul_comm (rkcqPref T ζ) (K s'), mul_assoc, hfrac, mul_one]
  have hpref_Qd : rkcqPref T ζ * rkcqTailOp T (Ksym *ᵥ (Q *ᵥ d)) =
      ((u ⬝ᵥ v)⁻¹ * (u ⬝ᵥ d)) * K s' := by
    rw [rkcqTailOp, rkcqRankOneProj_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, ← mul_assoc, mul_comm (rkcqPref T ζ), mul_assoc, hpref_v]
  have herr_eq : rkcqTransferError T K (rhp σ₀) hK_diff h sv =
      (K sv - K s') - ((u ⬝ᵥ v)⁻¹ * (u ⬝ᵥ d)) * K s' -
      rkcqPref T ζ * rkcqTailOp T ((Ksym * (1 - Q)) *ᵥ d) := by
    have hec_decomp : ec = v + Q *ᵥ d + (1 - Q) *ᵥ d := by
      rw [add_assoc, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]; dsimp [d]; abel
    rw [rkcqTransferError_def, show -sv * (h : ℂ) = -z by dsimp [z]; ring]
    change K sv - rkcqPref T ζ * rkcqTailOp T (Ksym *ᵥ ec) = _
    conv_lhs => rw [hec_decomp]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, rkcqTailOp, Matrix.mulVec_add, Matrix.mulVec_add,
      dotProduct_add, dotProduct_add, mul_add, mul_add, hpref_v, hpref_Qd,
      ← Matrix.mulVec_mulVec d Ksym (1 - Q)]; ring
  have hs'_re : σ₀' ≤ s'.re := (hsp_M' (mem_spectrum_of_mulVec_eq_smul hv_ne hMeig)).le
  have hs'_diff : ‖s' - sv‖ ≤ C_ord * h ^ (p : ℝ) * ‖sv‖ ^ (p + 1) := by
    rw [show s' - sv = (h⁻¹ : ℂ) * (w - z) by
        dsimp [s', z]; field_simp [Complex.ofReal_ne_zero.mpr hh_pos.ne'],
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh_pos.le]
    exact (mul_le_mul_of_nonneg_left hlam_diff (inv_nonneg.mpr hh_pos.le)).trans_eq <| by
      rw [hz_norm, mul_pow, pow_succ h p, Real.rpow_natCast]; field_simp [hh_pos.ne']
  have hs'_half : ‖s' - sv‖ ≤ ‖sv‖ / 2 :=
    (hs'_diff.trans_eq (by rw [hz_norm, Real.rpow_natCast, mul_pow, pow_succ]; ring)).trans <|
      (show (C_ord * ‖z‖ ^ p) * ‖sv‖ ≤ (C_ord * δ₀' ^ p) * ‖sv‖ by gcongr).trans <|
        (mul_le_mul_of_nonneg_right hδ₀'_ord hsv_pos.le).trans_eq (by ring)
  have hTermA : ‖K sv - K s'‖ ≤ (C_lip * C_ord) * h ^ (p : ℝ) * ‖sv‖ ^ ((p : ℝ) + μ + 1) := by
    have hlip := hlip_bound sv s' (by linarith) hs'_re hs'_half
    rw [norm_sub_rev sv s'] at hlip
    exact (hlip.trans (mul_le_mul_of_nonneg_left hs'_diff
      (mul_nonneg hC_lip.le (Real.rpow_nonneg hsv_pos.le μ)))).trans_eq <| by
        rw [← Real.rpow_natCast ‖sv‖ (p + 1),
          show C_lip * ‖sv‖ ^ μ * (C_ord * h ^ (p : ℝ) * ‖sv‖ ^ ((p + 1 : ℕ) : ℝ)) =
            (C_lip * C_ord) * h ^ (p : ℝ) * (‖sv‖ ^ μ * ‖sv‖ ^ ((p : ℝ) + 1)) by push_cast; ring,
          ← Real.rpow_add hsv_pos]; congr 2; ring
  have hs'_rpow : ‖s'‖ ^ μ ≤ M_fac * ‖sv‖ ^ μ := by
    have hsub : ‖sv‖ ≤ ‖s'‖ + ‖s' - sv‖ := by simpa [sub_sub_cancel] using norm_sub_le s' (s' - sv)
    have hadd : ‖s'‖ ≤ ‖s' - sv‖ + ‖sv‖ := by simpa using norm_add_le (s' - sv) sv
    rw [show ‖s'‖ ^ μ = (‖s'‖ / ‖sv‖) ^ μ * ‖sv‖ ^ μ by
      rw [← Real.mul_rpow (div_nonneg (norm_nonneg _) hsv_pos.le) hsv_pos.le,
        div_mul_cancel₀ _ hsv_pos.ne']]
    exact mul_le_mul_of_nonneg_right (rpow_le_max_endpoints (μ := μ) (by norm_num : (0 : ℝ) < 1 / 2)
      ((le_div_iff₀ hsv_pos).mpr (by linarith)) ((div_le_iff₀ hsv_pos).mpr (by linarith)))
      (Real.rpow_nonneg hsv_pos.le μ)
  have hTermB1 : ‖((u ⬝ᵥ v)⁻¹ * (u ⬝ᵥ d)) * K s'‖ ≤
      (C_proj * C_ord * C_K * M_fac * σ₁⁻¹) * h ^ (p : ℝ) * ‖sv‖ ^ ((p : ℝ) + μ + 1) := by
    have hKs' : ‖K s'‖ ≤ C_K * (M_fac * ‖sv‖ ^ μ) :=
      (hK_bound s' (hσ₀_lt'.trans_le hs'_re)).trans (mul_le_mul_of_nonneg_left hs'_rpow hC_K)
    have h1_le : (1 : ℝ) ≤ σ₁⁻¹ * ‖sv‖ := by rw [inv_mul_eq_div, one_le_div hσ₁_pos]; exact hsv_ge
    calc ‖((u ⬝ᵥ v)⁻¹ * (u ⬝ᵥ d)) * K s'‖
        = ‖(u ⬝ᵥ v)⁻¹‖ * ‖u ⬝ᵥ d‖ * ‖K s'‖ := by rw [norm_mul, norm_mul]
      _ ≤ C_proj * (C_ord * ‖z‖ ^ p) * (C_K * (M_fac * ‖sv‖ ^ μ)) := by gcongr
      _ = (C_proj * C_ord * C_K * M_fac) * h ^ (p : ℝ) * (‖sv‖ ^ (p : ℝ) * ‖sv‖ ^ μ) * 1 := by
          rw [hz_norm, mul_pow, ← Real.rpow_natCast ‖sv‖ p, ← Real.rpow_natCast h p]; ring
      _ ≤ (C_proj * C_ord * C_K * M_fac) * h ^ (p : ℝ) * (‖sv‖ ^ (p : ℝ) * ‖sv‖ ^ μ) *
            (σ₁⁻¹ * ‖sv‖) := mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = _ := by
          rw [show (C_proj * C_ord * C_K * M_fac) * h ^ (p : ℝ) * (‖sv‖ ^ (p : ℝ) * ‖sv‖ ^ μ) *
              (σ₁⁻¹ * ‖sv‖) = (C_proj * C_ord * C_K * M_fac * σ₁⁻¹) * h ^ (p : ℝ) *
              ((‖sv‖ ^ (p : ℝ) * ‖sv‖ ^ μ) * ‖sv‖ ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
            ← Real.rpow_add hsv_pos, ← Real.rpow_add hsv_pos]
  have hKM1Q_norm : ‖Ksym * (1 - Q)‖ ≤ (C_near * C_proj) * h ^ (-μ) := by
    dsimp [Ksym]
    rw [rkcqKernelSymbol_mul_one_sub_proj_eq hA hinf hK_diff hζ_lt1 hRlam hdet hRne hdot_ne
      hsp_M hsp_B]
    exact ((norm_mul_le _ _).trans (mul_le_mul hKBh_le h1Q_le (norm_nonneg _)
      (mul_nonneg hC_near.le (Real.rpow_nonneg hh_pos.le _)))).trans_eq (by ring)
  have hTermB2 : ‖rkcqPref T ζ * rkcqTailOp T ((Ksym * (1 - Q)) *ᵥ d)‖ ≤
      (rkcqPrefBound T * rkcqWeightsNorm T * (C_near * C_proj) * C_stg) *
        h ^ ((q : ℝ) + 1 - μ) * ‖sv‖ ^ ((q : ℝ) + 1) := by
    have hpref_nn := rkcqPrefBound_nonneg hinf; have hwn_nn := rkcqWeightsNorm_nonneg T
    rw [norm_mul]
    calc ‖rkcqPref T ζ‖ * ‖rkcqTailOp T ((Ksym * (1 - Q)) *ᵥ d)‖
        ≤ rkcqPrefBound T * (rkcqWeightsNorm T * ‖(Ksym * (1 - Q)) *ᵥ d‖) :=
          mul_le_mul (norm_prefactor_le hinf hζ_lt1) (norm_dotProduct_invWeights_le T _)
            (norm_nonneg _) hpref_nn
      _ ≤ rkcqPrefBound T * (rkcqWeightsNorm T * (‖Ksym * (1 - Q)‖ * ‖d‖)) := by
          gcongr; exact Matrix.linfty_opNorm_mulVec _ _
      _ ≤ rkcqPrefBound T * (rkcqWeightsNorm T *
            (((C_near * C_proj) * h ^ (-μ)) * (C_stg * ‖z‖ ^ (q + 1)))) := by gcongr
      _ = _ := by
          rw [hz_norm, mul_pow, ← Real.rpow_natCast ‖sv‖ (q + 1), ← Real.rpow_natCast h (q + 1),
            show rkcqPrefBound T * (rkcqWeightsNorm T * (C_near * C_proj * h ^ (-μ) *
              (C_stg * (‖sv‖ ^ ((q + 1 : ℕ) : ℝ) * h ^ ((q + 1 : ℕ) : ℝ))))) =
              (rkcqPrefBound T * rkcqWeightsNorm T * (C_near * C_proj) * C_stg) *
              (h ^ (-μ) * h ^ ((q : ℝ) + 1)) * ‖sv‖ ^ ((q : ℝ) + 1) by push_cast; ring,
            ← Real.rpow_add hh_pos]; congr 2; ring
  rw [herr_eq]
  have htri := (norm_sub_le ((K sv - K s') - ((u ⬝ᵥ v)⁻¹ * (u ⬝ᵥ d)) * K s')
    (rkcqPref T ζ * rkcqTailOp T ((Ksym * (1 - Q)) *ᵥ d))).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
  linarith [htri, hTermA, hTermB1, hTermB2]

/-- Uniform vertical-line integrability and `O(h ^ min p (q + 1 - μ))` error bound for the scalar
RKCQ transfer error `rkcqTransferError` along `Re s = σ₁ > σ₀`. -/
theorem exists_integral_rkcqTransferError_le
    {s p q r : ℕ} {T : ButcherTableau s}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hord : T.IsOrder p) (hstage : T.HasStageOrder q)
    (hA : IsUnit T.matrix.det) (hast : T.IsAStable)
    (hinf : ‖T.stabilityAtInfinity‖ < 1)
    (himag : ∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (Complex.I * y)‖ < 1)
    (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1)
    {K : ℂ → ℂ} {σ₀ σ₁ C_K μ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : σ₀ < σ₁)
    (hK_diff : DifferentiableOn ℂ K {w : ℂ | σ₀ < w.re})
    (hC_K : 0 ≤ C_K) (hK_bound : ∀ w : ℂ, σ₀ < w.re → ‖K w‖ ≤ C_K * ‖w‖ ^ μ)
    (hr : max ((p : ℝ) + μ + 1) (max (p : ℝ) ((q : ℝ) + 1)) < (r : ℝ)) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ h ∈ Set.Ioc 0 h₀,
        Integrable (fun y : ℝ ↦
          ‖rkcqTransferError T K
            ⟨{w : ℂ | σ₀ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
            hK_diff h ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ /
            ‖(σ₁ : ℂ) + (y : ℂ) * Complex.I‖ ^ (r + 1)) ∧
        (∫ y : ℝ,
          ‖rkcqTransferError T K
            ⟨{w : ℂ | σ₀ < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
            hK_diff h ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ /
            ‖(σ₁ : ℂ) + (y : ℂ) * Complex.I‖ ^ (r + 1)) ≤
          C * h ^ min (p : ℝ) ((q : ℝ) + 1 - μ) := by
  let σ₀' : ℝ := (σ₀ + σ₁) / 2; have hσ₁_pos : 0 < σ₁ := hσ₀.trans hσ₁
  have hσ₀'_pos : 0 < σ₀' := by dsimp [σ₀']; linarith
  have hσ₀_lt' : σ₀ < σ₀' := by dsimp [σ₀']; linarith
  have hσ₀'_lt : σ₀' < σ₁ := by dsimp [σ₀']; linarith
  obtain ⟨_, δ₀, c₂, C₂, α₀, C_ord, C_stg, C_proj, lam, _, hδ₀, hc₂, _, h2c₂_lt_α₀, hα₀_lt_C₂,
    hC_ord, hC_stg, hC_proj, hnear_br, hlow_br⟩ :=
    exists_rkcqLocalBranch hp hq hqp hord hstage hA hast hinf himag
  obtain ⟨h_sp1, hh_sp1, hsp_exp1⟩ :=
    exists_step_spectrum_rkcqSymbol_expCircle hp hord hA hast hinf himag hσ₀'_pos hσ₀'_lt
  obtain ⟨h_sp2, hh_sp2, hsp_exp2⟩ :=
    exists_step_spectrum_rkcqSymbol_expCircle hp hord hA hast hinf himag hσ₀ hσ₀_lt'
  obtain ⟨h_exp, hh_exp, C_exp, hC_exp, hexp_bound⟩ :=
    exists_norm_rkcqKernelSymbol_expCircle_le hp hq hqp hord hstage hA hast hinf himag
      hσ₀ hσ₁ hK_diff hC_K hK_bound
  obtain ⟨C_lip, hC_lip, hlip_bound⟩ :=
    exists_norm_sub_le_of_halfPlane_bound hσ₀ hσ₀_lt' hK_diff hC_K hK_bound
  have hpref_nn := rkcqPrefBound_nonneg hinf; have hwn_nn := rkcqWeightsNorm_nonneg T
  have hM_γ_nn := rkcqSymbolBound_nonneg hinf; have hα₀_pos : 0 < α₀ := by linarith
  obtain ⟨h_near, hh_near, C_near, hC_near, hnear_bound⟩ :=
    exists_norm_holomorphicCalculusOn_smul_le_of_norm_and_spectrum (s := s)
      (add_nonneg (mul_nonneg hM_γ_nn hC_proj.le) (mul_nonneg hα₀_pos.le hC_proj.le))
      (by positivity : 0 < 2 * c₂) (h2c₂_lt_α₀.trans hα₀_lt_C₂) hσ₀ hK_diff hC_K hK_bound
  let δ₀' : ℝ := min δ₀ (min (1 / 2 : ℝ) (1 / (2 * C_ord + 1)))
  have hδ₀'_pos : 0 < δ₀' := lt_min hδ₀ (lt_min (by norm_num) (by positivity))
  have hδ₀'_ord : C_ord * δ₀' ^ p ≤ 1 / 2 := by
    have hpow : δ₀' ^ p ≤ δ₀' := by
      have hhalf : δ₀' ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      simpa using pow_le_pow_of_le_one hδ₀'_pos.le (by linarith : δ₀' ≤ 1) hp
    have hmul : C_ord * (1 / (2 * C_ord + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity : 0 < 2 * C_ord + 1) two_pos]; linarith
    exact (mul_le_mul_of_nonneg_left
      (hpow.trans ((min_le_right _ _).trans (min_le_right _ _))) hC_ord.le).trans hmul
  let M_fac : ℝ := max ((1 / 2 : ℝ) ^ μ) ((3 / 2 : ℝ) ^ μ)
  have hM_fac_pos : 0 < M_fac := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) μ)
    (le_max_left _ _)
  let C_A : ℝ := C_lip * C_ord + C_proj * C_ord * C_K * M_fac * σ₁⁻¹
  let C_B2 : ℝ := rkcqPrefBound T * rkcqWeightsNorm T * (C_near * C_proj) * C_stg
  let C_hi : ℝ := rkcqPrefBound T * rkcqWeightsNorm T * C_exp * Real.exp σ₁
  obtain ⟨C, hC_pos, hmaj⟩ := integral_rkcqMajorant_le hp hσ₁_pos hδ₀'_pos
    (by positivity : 0 ≤ C_A) (by positivity : 0 ≤ C_B2) hC_K (by positivity : 0 ≤ C_hi) hr
  let h₀ : ℝ := min 1 (min h_sp1 (min h_sp2 (min h_exp (min h_near (c₂ / σ₀)))))
  refine ⟨h₀, lt_min one_pos (lt_min hh_sp1 (lt_min hh_sp2 (lt_min hh_exp
    (lt_min hh_near (div_pos hc₂ hσ₀))))), C, hC_pos, fun h hh ↦ ?_⟩
  have hh_pos : 0 < h := hh.1; have hh_le1 : h ≤ 1 := hh.2.trans (min_le_left _ _)
  refine hmaj h ⟨hh_pos, hh_le1⟩ _ ?_
    (fun _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)) ?_ ?_
  · exact (continuous_norm.comp (continuous_rkcqTransferError_vert hA hinf hσ₀ hσ₀_lt' hσ₀'_lt
      hh_pos hK_diff fun ζ hζ ↦ hsp_exp2 h
        ⟨hh_pos, hh.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
        ζ (by rw [Metric.mem_ball, dist_zero_right] at hζ; exact hζ.le))).div
      ((continuous_norm.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).pow (r + 1))
      fun y ↦ pow_ne_zero (r + 1) (lt_of_lt_of_le hσ₁_pos (norm_vert_ge_re y)).ne'
  · intro y hlow
    let sv : ℂ := (σ₁ : ℂ) + (y : ℂ) * Complex.I
    let z : ℂ := sv * (h : ℂ); let ζ : ℂ := Complex.exp (-z)
    have hsv_re : sv.re = σ₁ := by simp [sv]
    have hz_le' : ‖z‖ ≤ δ₀' := by
      rw [show ‖z‖ = ‖sv‖ * h by simp [z, Real.norm_of_nonneg hh_pos.le]]
      exact ((lt_div_iff₀ hh_pos).mp hlow).le
    have hζ_norm : ‖ζ‖ = Real.exp (-σ₁ * h) := by simp [ζ, z, sv, Complex.norm_exp]
    have hζ_lt1 : ‖ζ‖ < 1 := by rw [hζ_norm]; exact Real.exp_lt_one_iff.mpr (by nlinarith)
    obtain ⟨hζ_ball, _, hlam_diff, hstg_diff, hdot_diff, hdot_inv_le⟩ := hlow_br z
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact hz_le'.trans (min_le_left _ _))
      (by rw [show z.re = σ₁ * h by simp [z, sv]]; positivity)
    obtain ⟨hRlam, hdet, hRne, _, hdot_ne, hQ_le, h1Q_le, hB_spec⟩ := hnear_br ζ hζ_ball hζ_lt1
    have hsp_B : spectrum ℂ ((h⁻¹ : ℂ) • rkcqDefl T α₀ ζ (lam ζ)) ⊆ {w : ℂ | σ₀ < w.re} :=
      spectrum_rkcqB_subset hσ₀ hc₂ hh_pos (hh.2.trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))))) hB_spec
    exact div_le_div_of_nonneg_right
      (rkcqTransferError_lowFreq_bound (p := p) (q := q) hA hinf hσ₀_lt' hσ₀'_lt hσ₁_pos hC_K
        hC_ord hC_proj hC_lip hC_near hh_pos hδ₀'_ord hK_diff hK_bound hlip_bound hsv_re hz_le'
        hRlam hdet hRne hdot_ne h1Q_le hlam_diff hstg_diff hdot_diff hdot_inv_le
        (hsp_exp1 h ⟨hh_pos, hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ ζ hζ_norm.le)
        hsp_B (hnear_bound h ⟨hh_pos, hh.2.trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _)))))⟩ _
          (norm_rkcqB_le hα₀_pos.le (norm_rkcqSymbol_le_of_norm_lt_one hA hinf hζ_lt1) hQ_le h1Q_le)
          hB_spec hsp_B)) (pow_nonneg (norm_nonneg _) _)
  · intro y _
    let sv : ℂ := (σ₁ : ℂ) + (y : ℂ) * Complex.I; let ζ : ℂ := Complex.exp (-sv * (h : ℂ))
    let ec : CVec s := fun j ↦ Complex.exp (sv * (h : ℂ) * (T.nodes j : ℂ))
    let Ksym : CMat s := rkcqKernelSymbol T K (rhp σ₀) hK_diff h ζ
    have hsv_re : sv.re = σ₁ := by simp [sv]
    have hζ_norm : ‖ζ‖ = Real.exp (-σ₁ * h) := by simp [ζ, sv, Complex.norm_exp]
    have hζ_lt1 : ‖ζ‖ < 1 := by rw [hζ_norm]; exact Real.exp_lt_one_iff.mpr (by nlinarith)
    have hKsym_bd : ‖Ksym‖ ≤ C_exp * (1 + h ^ (-μ)) :=
      hexp_bound h ⟨hh_pos, hh.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))⟩ ζ hζ_norm
    have hec_norm : ‖ec‖ ≤ Real.exp σ₁ := by
      rw [pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]; intro j; rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      rw [show (sv * (h : ℂ) * (T.nodes j : ℂ)).re = σ₁ * h * T.nodes j by simp [hsv_re]]
      nlinarith [mul_le_mul_of_nonneg_left (hnodes j).2 (by positivity : 0 ≤ σ₁ * h)]
    have hCe_nn : 0 ≤ C_exp * (1 + h ^ (-μ)) :=
      mul_nonneg hC_exp.le (by linarith [Real.rpow_pos_of_pos hh_pos (-μ)])
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
    rw [rkcqTransferError_def]; change ‖K sv - rkcqPref T ζ * rkcqTailOp T (Ksym *ᵥ ec)‖ ≤ _
    calc ‖K sv - rkcqPref T ζ * rkcqTailOp T (Ksym *ᵥ ec)‖
        ≤ ‖K sv‖ + ‖rkcqPref T ζ‖ * ‖rkcqTailOp T (Ksym *ᵥ ec)‖ :=
          (norm_sub_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ C_K * ‖sv‖ ^ μ + rkcqPrefBound T * (rkcqWeightsNorm T * ‖Ksym *ᵥ ec‖) :=
          add_le_add (hK_bound sv (by linarith)) (mul_le_mul (norm_prefactor_le hinf hζ_lt1)
            (norm_dotProduct_invWeights_le T _) (norm_nonneg _) hpref_nn)
      _ ≤ C_K * ‖sv‖ ^ μ + rkcqPrefBound T * (rkcqWeightsNorm T * (‖Ksym‖ * ‖ec‖)) := by
          gcongr; exact Matrix.linfty_opNorm_mulVec _ _
      _ ≤ _ := by
          rw [show C_hi * (1 + h ^ (-μ)) =
            rkcqPrefBound T * (rkcqWeightsNorm T * ((C_exp * (1 + h ^ (-μ))) * Real.exp σ₁)) by
              dsimp [C_hi]; ring]; gcongr

end TransferIntegralBound

end PaperLib.NumericalAnalysis
