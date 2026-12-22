module

public import PaperLib.Analysis.HarmonicAnalysis.ConeDecoupling
public import PaperLib.Analysis.HarmonicAnalysis.FourierLocalization
public import PaperLib.MeasureTheory.Geometric.RestrictedProjectionPackets

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Dyadic Littlewood–Paley Cutoffs and Cone Geometry for Restricted Projections

Under standard Lean axioms, this module provides the dyadic Littlewood–Paley frequency
decomposition and circular-to-parabolic cone geometry used in restricted projection theorems
on $\mathbb{R}^3$:

* Smooth radial low-frequency and directional dyadic shell cutoffs `lpLowCutoff`,
  `lpUpperShellCutoff`, and `lpLowerShellCutoff`, with support bounds, conjugate symmetry
  (`schwartzFreqMult_lpLowerShellCutoff_eq_star`), dyadic decomposition of slab wave packets
  (`slabPacket_dyadic_decomp`), integral triangle inequality
  (`norm_integral_slabPacket_le_low_add_upper`), and scale-invariant $L^\infty$ and $L^2$ bounds
  (`exists_norm_slabPacket_upperShell_le`, `exists_eLpNorm_two_slabPacket_upperShell_le`).
* The circular-to-parabolic cone linear equivalence `kovConeLinearEquiv`, its dyadic rescaling
  `kovConeScaledEquiv`, the stereographic slope `kovConeSlope`, angular separation disjointness
  (`disjoint_tsupport_fourier_upperShell_of_sep`), and sector neighborhood containment
  (`tsupport_fourier_freqAff_upperShell_subset_coneSectorNbhd`).

## Main declarations

* `PaperLib.MeasureTheory.lpLowCutoff`, `PaperLib.MeasureTheory.tsupport_lpLowCutoff_subset`,
  `PaperLib.MeasureTheory.norm_lpLowCutoff_le_one`
* `PaperLib.MeasureTheory.lpUpperShellCutoff`, `PaperLib.MeasureTheory.lpLowerShellCutoff`,
  `PaperLib.MeasureTheory.tsupport_lpUpperShellCutoff_subset`,
  `PaperLib.MeasureTheory.tsupport_lpUpperShellCutoff_subset_closedBall`
* `PaperLib.MeasureTheory.schwartzFreqMult_lpLowerShellCutoff_eq_star`,
  `PaperLib.MeasureTheory.slabPacket_dyadic_decomp`,
  `PaperLib.MeasureTheory.norm_integral_slabPacket_le_low_add_upper`
* `PaperLib.MeasureTheory.exists_norm_slabPacket_upperShell_le`,
  `PaperLib.MeasureTheory.exists_eLpNorm_two_slabPacket_upperShell_le`
* `PaperLib.MeasureTheory.kovConeLinearEquiv`, `PaperLib.MeasureTheory.kovConeScaledEquiv`,
  `PaperLib.MeasureTheory.kovConeSlope`, `PaperLib.MeasureTheory.abs_kovConeSlope_le_one`,
  `PaperLib.MeasureTheory.kovConeSlope_sub_ge`
* `PaperLib.MeasureTheory.kovConeSepConst`, `PaperLib.MeasureTheory.kovConeAperture`,
  `PaperLib.MeasureTheory.kovConeMinScale`
* `PaperLib.MeasureTheory.disjoint_tsupport_fourier_upperShell_of_sep`,
  `PaperLib.MeasureTheory.tsupport_fourier_freqAff_upperShell_subset_coneSectorNbhd`
-/

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

open Complex Real FourierTransform
open scoped ENNReal NNReal ContDiff SchwartzMap RealInnerProductSpace

/-! ### Section 1: Littlewood–Paley Cutoffs and Dyadic Decomposition -/

section LittlewoodPaley

private noncomputable def shellScaleCLE {a : ℝ} (ha : a ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
    (a⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
    (by simp [smul_smul, inv_mul_cancel₀ ha])
    (by simp [smul_smul, mul_inv_cancel₀ ha])

private lemma shellScaleCLE_apply {a : ℝ} (ha : a ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    shellScaleCLE ha x = a • x := rfl

private lemma shellScaleCLE_symm_apply {a : ℝ} (ha : a ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    (shellScaleCLE ha).symm x = a⁻¹ • x := rfl

private def lpRadialBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def lpUpperDirBump : ContDiffBump (5 / 2 : ℝ) where
  rIn := 9 / 4
  rOut := 12 / 5
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma lpLowBase_hasCompactSupport :
    HasCompactSupport (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ((lpRadialBump ξ : ℝ) : ℂ)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) 2)
    (fun ξ hξ ↦ ?_)
  rw [Function.mem_support, Complex.ofReal_ne_zero] at hξ
  have hlt : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
    simpa [lpRadialBump] using lpRadialBump.support_eq.subset (Function.mem_support.mpr hξ)
  exact Metric.ball_subset_closedBall hlt

private lemma lpLowBase_contDiff :
    ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ((lpRadialBump ξ : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (lpRadialBump.contDiff (n := (⊤ : ℕ∞)))

private noncomputable def lpLowBase : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  lpLowBase_hasCompactSupport.toSchwartzMap lpLowBase_contDiff

private lemma lpLowBase_apply (ξ : EuclideanSpace ℝ (Fin 3)) :
    lpLowBase ξ = ((lpRadialBump ξ : ℝ) : ℂ) := rfl

/-- Smooth radial low-frequency Littlewood–Paley cutoff at scale `R > 0`, equal to `1` on
`‖ξ‖ ≤ R` and supported in `‖ξ‖ ≤ 2 * R`. -/
noncomputable def lpLowCutoff (R : ℝ) (hR : 0 < R) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  schwartzAffine (shellScaleCLE (inv_ne_zero hR.ne')) 0 lpLowBase

private lemma lpLowCutoff_apply (R : ℝ) (hR : 0 < R) (ξ : EuclideanSpace ℝ (Fin 3)) :
    lpLowCutoff R hR ξ = ((lpRadialBump (R⁻¹ • ξ) : ℝ) : ℂ) := by
  simp [lpLowCutoff, schwartzAffine_apply, shellScaleCLE_apply, lpLowBase_apply]

/-- The topological support of `lpLowCutoff R hR` is contained in the closed ball of radius
`2 * R`. -/
theorem tsupport_lpLowCutoff_subset {R : ℝ} (hR : 0 < R) :
    ∀ ξ ∈ tsupport (lpLowCutoff R hR : EuclideanSpace ℝ (Fin 3) → ℂ), ‖ξ‖ ≤ 2 * R := by
  have hclosed : IsClosed {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ 2 * R} :=
    isClosed_le continuous_norm continuous_const
  refine closure_minimal (fun ξ hξ ↦ ?_) hclosed
  rw [Function.mem_support, lpLowCutoff_apply, Complex.ofReal_ne_zero] at hξ
  have hlt : R⁻¹ • ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
    simpa [lpRadialBump] using lpRadialBump.support_eq.subset (Function.mem_support.mpr hξ)
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    at hlt
  have hle : R⁻¹ * ‖ξ‖ ≤ 2 := hlt.le
  calc ‖ξ‖ = R * (R⁻¹ * ‖ξ‖) := by field_simp [hR.ne']
    _ ≤ R * 2 := mul_le_mul_of_nonneg_left hle hR.le
    _ = 2 * R := mul_comm _ _

/-- Pointwise uniform bound `‖lpLowCutoff R hR ξ‖ ≤ 1`. -/
theorem norm_lpLowCutoff_le_one {R : ℝ} (hR : 0 < R) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖lpLowCutoff R hR ξ‖ ≤ 1 := by
  rw [lpLowCutoff_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg lpRadialBump.nonneg]
  exact lpRadialBump.le_one

private noncomputable def lpUpperShellFn (ζ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (((lpRadialBump ((2 : ℝ)⁻¹ • ζ) - lpRadialBump ζ) * lpUpperDirBump (ζ 2) : ℝ) : ℂ)

private lemma lpUpperShellFn_hasCompactSupport : HasCompactSupport lpUpperShellFn := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) 4)
    (fun ζ hζ ↦ ?_)
  rw [Function.mem_support, lpUpperShellFn, Complex.ofReal_ne_zero] at hζ
  have hdiff : lpRadialBump ((2 : ℝ)⁻¹ • ζ) - lpRadialBump ζ ≠ 0 := (mul_ne_zero_iff.mp hζ).1
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  have h1 : lpRadialBump ((2 : ℝ)⁻¹ • ζ) = 0 := by
    apply lpRadialBump.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    change (2 : ℝ) ≤ 2⁻¹ * ‖ζ‖
    linarith
  have h2 : lpRadialBump ζ = 0 := by
    apply lpRadialBump.zero_of_le_dist
    rw [dist_zero_right]
    change (2 : ℝ) ≤ ‖ζ‖
    linarith
  exact hdiff (by rw [h1, h2, sub_self])

private lemma lpUpperShellFn_contDiff : ContDiff ℝ ∞ lpUpperShellFn := by
  have hhalf : ContDiff ℝ ∞ (fun ζ : EuclideanSpace ℝ (Fin 3) ↦ lpRadialBump ((2 : ℝ)⁻¹ • ζ)) :=
    (lpRadialBump.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul (2 : ℝ)⁻¹)
  have hdir : ContDiff ℝ ∞ (fun ζ : EuclideanSpace ℝ (Fin 3) ↦ lpUpperDirBump (ζ 2)) :=
    (lpUpperDirBump.contDiff (n := (⊤ : ℕ∞))).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact Complex.ofRealCLM.contDiff.comp
    ((hhalf.sub (lpRadialBump.contDiff (n := (⊤ : ℕ∞)))).mul hdir)

private noncomputable def lpUpperShellBase : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  lpUpperShellFn_hasCompactSupport.toSchwartzMap lpUpperShellFn_contDiff

private lemma lpUpperShellBase_apply (ζ : EuclideanSpace ℝ (Fin 3)) :
    lpUpperShellBase ζ = lpUpperShellFn ζ := rfl

/-- Smooth upper-hemisphere dyadic Littlewood–Paley shell cutoff at frequency scale `ρ > 0`. -/
noncomputable def lpUpperShellCutoff (ρ : ℝ) (hρ : 0 < ρ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  schwartzAffine (shellScaleCLE (inv_ne_zero hρ.ne')) 0 lpUpperShellBase

/-- Smooth lower-hemisphere dyadic Littlewood–Paley shell cutoff at frequency scale `ρ > 0`,
given by reflecting `lpUpperShellCutoff ρ hρ` through the origin. -/
noncomputable def lpLowerShellCutoff (ρ : ℝ) (hρ : 0 < ρ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  schwartzAffine (shellScaleCLE (neg_ne_zero.mpr (inv_ne_zero hρ.ne'))) 0 lpUpperShellBase

private lemma lpUpperShellCutoff_apply (ρ : ℝ) (hρ : 0 < ρ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    lpUpperShellCutoff ρ hρ ξ = lpUpperShellFn (ρ⁻¹ • ξ) := by
  simp [lpUpperShellCutoff, schwartzAffine_apply, shellScaleCLE_apply, lpUpperShellBase_apply]

private lemma lpLowerShellCutoff_apply (ρ : ℝ) (hρ : 0 < ρ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    lpLowerShellCutoff ρ hρ ξ = lpUpperShellCutoff ρ hρ (-ξ) := by
  simp [lpLowerShellCutoff, lpUpperShellCutoff, schwartzAffine_apply, shellScaleCLE_apply,
    neg_smul, smul_neg]

/-- The topological support of `lpUpperShellCutoff ρ hρ` lies in the upper dyadic shell
`ρ ≤ ‖ξ‖ ≤ 4 * ρ` with `(1 / 10) * ρ ≤ ξ 2`. -/
theorem tsupport_lpUpperShellCutoff_subset {ρ : ℝ} (hρ : 0 < ρ) :
    tsupport (lpUpperShellCutoff ρ hρ : EuclideanSpace ℝ (Fin 3) → ℂ) ⊆
      {ξ | ρ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4 * ρ ∧ (1 / 10 : ℝ) * ρ ≤ ξ 2} := by
  have hclosed : IsClosed
      {ξ : EuclideanSpace ℝ (Fin 3) | ρ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4 * ρ ∧ (1 / 10 : ℝ) * ρ ≤ ξ 2} := by
    have h1 : IsClosed {ξ : EuclideanSpace ℝ (Fin 3) | ρ ≤ ‖ξ‖} :=
      isClosed_le continuous_const continuous_norm
    have h2 : IsClosed {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ 4 * ρ} :=
      isClosed_le continuous_norm continuous_const
    have h3 : IsClosed {ξ : EuclideanSpace ℝ (Fin 3) | (1 / 10 : ℝ) * ρ ≤ ξ 2} :=
      isClosed_le continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
    simpa [Set.inter_def] using h1.inter (h2.inter h3)
  refine closure_minimal (fun ξ hξ ↦ ?_) hclosed
  rw [Function.mem_support, lpUpperShellCutoff_apply, lpUpperShellFn, Complex.ofReal_ne_zero] at hξ
  obtain ⟨hdiff, hdir⟩ := mul_ne_zero_iff.mp hξ
  have hρ_inv : 0 < ρ⁻¹ := inv_pos.mpr hρ
  have hnorm_ge : ρ ≤ ‖ξ‖ := by
    by_contra hlt
    push Not at hlt
    have h1 : lpRadialBump ((2 : ℝ)⁻¹ • (ρ⁻¹ • ξ)) = 1 := by
      apply lpRadialBump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), abs_of_pos hρ_inv]
      have : ρ⁻¹ * ‖ξ‖ ≤ 1 := by
        rw [inv_mul_le_iff₀ hρ, mul_one]
        exact hlt.le
      change 2⁻¹ * (ρ⁻¹ * ‖ξ‖) ≤ 1
      linarith
    have h2 : lpRadialBump (ρ⁻¹ • ξ) = 1 := by
      apply lpRadialBump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_inv]
      change ρ⁻¹ * ‖ξ‖ ≤ 1
      rw [inv_mul_le_iff₀ hρ, mul_one]
      exact hlt.le
    exact hdiff (by rw [h1, h2, sub_self])
  have hnorm_le : ‖ξ‖ ≤ 4 * ρ := by
    by_contra hgt
    push Not at hgt
    have h1 : lpRadialBump ((2 : ℝ)⁻¹ • (ρ⁻¹ • ξ)) = 0 := by
      apply lpRadialBump.zero_of_le_dist
      rw [dist_zero_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), abs_of_pos hρ_inv]
      have : 4 ≤ ρ⁻¹ * ‖ξ‖ := by
        rw [le_inv_mul_iff₀ hρ]
        linarith
      change (2 : ℝ) ≤ 2⁻¹ * (ρ⁻¹ * ‖ξ‖)
      linarith
    have h2 : lpRadialBump (ρ⁻¹ • ξ) = 0 := by
      apply lpRadialBump.zero_of_le_dist
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_inv]
      change (2 : ℝ) ≤ ρ⁻¹ * ‖ξ‖
      rw [le_inv_mul_iff₀ hρ]
      linarith
    exact hdiff (by rw [h1, h2, sub_self])
  have hξ2 : (1 / 10 : ℝ) * ρ ≤ ξ 2 := by
    have hball : (ρ⁻¹ • ξ) 2 ∈ Metric.ball (5 / 2 : ℝ) (12 / 5) := by
      simpa [lpUpperDirBump] using lpUpperDirBump.support_eq.subset (Function.mem_support.mpr hdir)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
    have hge : (1 / 10 : ℝ) ≤ ρ⁻¹ * ξ 2 := by
      have : (ρ⁻¹ • ξ) 2 = ρ⁻¹ * ξ 2 := rfl
      linarith
    calc (1 / 10 : ℝ) * ρ ≤ (ρ⁻¹ * ξ 2) * ρ := mul_le_mul_of_nonneg_right hge hρ.le
      _ = ξ 2 := by field_simp [hρ.ne']
  exact ⟨hnorm_ge, hnorm_le, hξ2⟩

/-- The topological support of `lpUpperShellCutoff ρ hρ` lies in `Metric.closedBall 0 (4 * ρ)`. -/
theorem tsupport_lpUpperShellCutoff_subset_closedBall {ρ : ℝ} (hρ : 0 < ρ) :
    tsupport (lpUpperShellCutoff ρ hρ : EuclideanSpace ℝ (Fin 3) → ℂ) ⊆
      Metric.closedBall 0 (4 * ρ) := fun ξ hξ ↦ by
  have h := tsupport_lpUpperShellCutoff_subset hρ hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  exact h.2.1

/-- Conjugate symmetry between the lower and upper dyadic shell multipliers on real-valued
Schwartz functions. -/
theorem schwartzFreqMult_lpLowerShellCutoff_eq_star {ρ : ℝ} (hρ : 0 < ρ)
    {f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)} (hreal : ∀ x, (f x).im = 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    schwartzFreqMult (lpLowerShellCutoff ρ hρ) f x =
      star (schwartzFreqMult (lpUpperShellCutoff ρ hρ) f x) := by
  have hker : ∀ z : EuclideanSpace ℝ (Fin 3),
      (𝓕⁻ (lpLowerShellCutoff ρ hρ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) z =
        star ((𝓕⁻ (lpUpperShellCutoff ρ hρ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) z) := by
    intro z
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq,
      Real.fourierInv_eq]
    change _ = starRingEnd ℂ _
    rw [← integral_conj]
    have hneg := integral_neg_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        𝐞 ⟪ξ, z⟫ • (lpLowerShellCutoff ρ hρ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ)
    rw [← hneg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have hlow : (lpLowerShellCutoff ρ hρ : EuclideanSpace ℝ (Fin 3) → ℂ) (-ξ) =
        (lpUpperShellCutoff ρ hρ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ := by
      simp [lpLowerShellCutoff_apply]
    have hstar_m : starRingEnd ℂ ((lpUpperShellCutoff ρ hρ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) =
        (lpUpperShellCutoff ρ hρ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ := by
      rw [lpUpperShellCutoff_apply, lpUpperShellFn, Complex.conj_ofReal]
    rw [hlow]
    simp only [Circle.smul_def, smul_eq_mul, map_mul, hstar_m, Real.fourierChar_apply,
      ← Complex.exp_conj, Complex.conj_I, inner_neg_left, Complex.conj_ofReal]
    push_cast
    ring_nf
  rw [schwartzFreqMult_apply, schwartzFreqMult_apply]
  change _ = starRingEnd ℂ _
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hf : starRingEnd ℂ (f y) = f y := Complex.conj_eq_iff_im.mpr (hreal y)
  rw [map_mul, hf]
  simpa using congr_arg (· * f y) (hker (x - y))

private lemma norm_cone_curve_eq_one {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ θ, γ θ 0 = Real.cos θ / √2 ∧ γ θ 1 = Real.sin θ / √2 ∧ γ θ 2 = 1 / √2) (θ : ℝ) :
    ‖γ θ‖ = 1 := by
  have hsq : ‖γ θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    obtain ⟨h0, h1, h2⟩ := hγ θ
    simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2]
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt h2pos.le
    calc (Real.cos θ / √2) ^ 2 + (Real.sin θ / √2) ^ 2 + (1 / √2) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2 + 1) / (√2) ^ 2 := by ring
      _ = (1 + 1) / 2 := by rw [Real.cos_sq_add_sin_sq, hsq2]
      _ = 1 := by norm_num
  nlinarith [norm_nonneg (γ θ)]

/-- Dyadic Littlewood–Paley decomposition of a slab wave packet `slabPacket (γ θ) A δ` aligned
with the circular cone curve `γ(θ) = (cos θ, sin θ, 1) / √2`. -/
theorem slabPacket_dyadic_decomp
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ θ, γ θ 0 = Real.cos θ / √2 ∧ γ θ 1 = Real.sin θ / √2 ∧ γ θ 2 = 1 / √2)
    (θ : ℝ) (A : Finset ℤ) {δ R : ℝ} (hδ : 0 < δ) (hR : 16 * slabFreqRadius3 ≤ R)
    (J : ℕ) (hJ : slabFreqRadius1 / δ + slabFreqRadius3 ≤ (2 : ℝ) ^ J * R) :
    slabPacket (γ θ) A δ =
      schwartzFreqMult (lpLowCutoff R (by linarith [slabFreqRadius3_pos]))
        (slabPacket (γ θ) A δ) +
      ∑ j : Fin J,
        (schwartzFreqMult
          (lpUpperShellCutoff ((2 : ℝ) ^ (j : ℕ) * R)
            (mul_pos (by positivity) (by linarith [slabFreqRadius3_pos])))
          (slabPacket (γ θ) A δ) +
         schwartzFreqMult
          (lpLowerShellCutoff ((2 : ℝ) ^ (j : ℕ) * R)
            (mul_pos (by positivity) (by linarith [slabFreqRadius3_pos])))
          (slabPacket (γ θ) A δ)) := by
  have hRpos : 0 < R := by linarith [slabFreqRadius3_pos]
  set f := slabPacket (γ θ) A δ
  set M : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
    lpLowCutoff R hRpos +
      ∑ j : Fin J,
        (lpUpperShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity) +
          lpLowerShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity))
  have hM_one : ∀ ξ ∈ tsupport (𝓕 (f : EuclideanSpace ℝ (Fin 3) → ℂ)), M ξ = 1 := by
    intro ξ hξ
    obtain ⟨t, ht_abs, hdist⟩ := tsupport_fourier_slabPacket_subset hδ hξ
    have hnormγ : ‖γ θ‖ = 1 := norm_cone_curve_eq_one hγ θ
    have hξ_le : ‖ξ‖ ≤ (2 : ℝ) ^ J * R := by
      calc ‖ξ‖ = ‖(ξ - t • γ θ) + t • γ θ‖ := by abel_nf
        _ ≤ ‖ξ - t • γ θ‖ + ‖t • γ θ‖ := norm_add_le _ _
        _ = ‖ξ - t • γ θ‖ + |t| := by rw [norm_smul, Real.norm_eq_abs, hnormγ, mul_one]
        _ ≤ slabFreqRadius3 + slabFreqRadius1 / δ := add_le_add hdist ht_abs
        _ ≤ (2 : ℝ) ^ J * R := by linarith
    have hterm : ∀ j : Fin J,
        (lpUpperShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity) ξ +
          lpLowerShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity) ξ) =
          (((lpRadialBump (((2 : ℝ) ^ ((j : ℕ) + 1) * R)⁻¹ • ξ) -
              lpRadialBump (((2 : ℝ) ^ (j : ℕ) * R)⁻¹ • ξ)) : ℝ) : ℂ) := by
      intro j
      set ρ : ℝ := (2 : ℝ) ^ (j : ℕ) * R
      have hρ_pos : 0 < ρ := by positivity
      have hρ_ge_R : R ≤ ρ := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j : ℕ) := one_le_pow₀ (by norm_num)
        nlinarith
      have h16r : 16 * slabFreqRadius3 ≤ ρ := hR.trans hρ_ge_R
      have hhalf : (2 : ℝ)⁻¹ • (ρ⁻¹ • ξ) = ((2 : ℝ) ^ ((j : ℕ) + 1) * R)⁻¹ • ξ := by
        rw [smul_smul]
        congr 1
        have h2ρ : (2 : ℝ) ^ ((j : ℕ) + 1) * R = 2 * ρ := by simp [ρ, pow_succ]; ring
        rw [h2ρ]
        exact (mul_inv (2 : ℝ) ρ).symm
      have heven1 : lpRadialBump ((2 : ℝ)⁻¹ • (ρ⁻¹ • (-ξ))) =
          lpRadialBump ((2 : ℝ)⁻¹ • (ρ⁻¹ • ξ)) := by
        rw [smul_neg, smul_neg]
        simpa using lpRadialBump.neg ((2 : ℝ)⁻¹ • (ρ⁻¹ • ξ))
      have heven2 : lpRadialBump (ρ⁻¹ • (-ξ)) = lpRadialBump (ρ⁻¹ • ξ) := by
        rw [smul_neg]
        simpa using lpRadialBump.neg (ρ⁻¹ • ξ)
      have hsum_eq :
          lpUpperShellCutoff ρ hρ_pos ξ + lpLowerShellCutoff ρ hρ_pos ξ =
            (((lpRadialBump ((2 : ℝ)⁻¹ • (ρ⁻¹ • ξ)) - lpRadialBump (ρ⁻¹ • ξ)) *
              (lpUpperDirBump (ρ⁻¹ * ξ 2) + lpUpperDirBump (-(ρ⁻¹ * ξ 2))) : ℝ) : ℂ) := by
        rw [lpLowerShellCutoff_apply, lpUpperShellCutoff_apply, lpUpperShellCutoff_apply,
          lpUpperShellFn, lpUpperShellFn, heven1, heven2]
        have hneg2 : (ρ⁻¹ • (-ξ)) 2 = -(ρ⁻¹ * ξ 2) := by
          change ρ⁻¹ * (-ξ 2) = -(ρ⁻¹ * ξ 2)
          ring
        have hpos2 : (ρ⁻¹ • ξ) 2 = ρ⁻¹ * ξ 2 := rfl
        rw [hneg2, hpos2, ← Complex.ofReal_add]
        congr 1
        ring
      rw [hsum_eq, hhalf]
      by_cases hdiff :
          lpRadialBump (((2 : ℝ) ^ ((j : ℕ) + 1) * R)⁻¹ • ξ) - lpRadialBump (ρ⁻¹ • ξ) = 0
      · rw [hdiff, zero_mul]
      · have hρ_lt : ρ < ‖ξ‖ := by
          by_contra hle
          push Not at hle
          have h1 : lpRadialBump (((2 : ℝ) ^ ((j : ℕ) + 1) * R)⁻¹ • ξ) = 1 := by
            rw [← hhalf]
            apply lpRadialBump.one_of_mem_closedBall
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_smul, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
              abs_of_pos (inv_pos.mpr hρ_pos)]
            have : ρ⁻¹ * ‖ξ‖ ≤ 1 := by rw [inv_mul_le_iff₀ hρ_pos, mul_one]; exact hle
            change 2⁻¹ * (ρ⁻¹ * ‖ξ‖) ≤ 1
            linarith
          have h2 : lpRadialBump (ρ⁻¹ • ξ) = 1 := by
            apply lpRadialBump.one_of_mem_closedBall
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hρ_pos)]
            change ρ⁻¹ * ‖ξ‖ ≤ 1
            rw [inv_mul_le_iff₀ hρ_pos, mul_one]
            exact hle
          exact hdiff (by rw [h1, h2, sub_self])
        have hlt_4ρ : ‖ξ‖ < 4 * ρ := by
          by_contra hge
          push Not at hge
          have h1 : lpRadialBump (((2 : ℝ) ^ ((j : ℕ) + 1) * R)⁻¹ • ξ) = 0 := by
            rw [← hhalf]
            apply lpRadialBump.zero_of_le_dist
            rw [dist_zero_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), abs_of_pos (inv_pos.mpr hρ_pos)]
            have : 4 ≤ ρ⁻¹ * ‖ξ‖ := by rw [le_inv_mul_iff₀ hρ_pos]; linarith
            change (2 : ℝ) ≤ 2⁻¹ * (ρ⁻¹ * ‖ξ‖)
            linarith
          have h2 : lpRadialBump (ρ⁻¹ • ξ) = 0 := by
            apply lpRadialBump.zero_of_le_dist
            rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
            change (2 : ℝ) ≤ ρ⁻¹ * ‖ξ‖
            rw [le_inv_mul_iff₀ hρ_pos]
            linarith
          exact hdiff (by rw [h1, h2, sub_self])
        have ht_lb : (15 / 16 : ℝ) * ρ ≤ |t| := by
          have htri : ‖ξ‖ ≤ ‖ξ - t • γ θ‖ + |t| := by
            calc ‖ξ‖ = ‖(ξ - t • γ θ) + t • γ θ‖ := by abel_nf
              _ ≤ ‖ξ - t • γ θ‖ + ‖t • γ θ‖ := norm_add_le _ _
              _ = ‖ξ - t • γ θ‖ + |t| := by rw [norm_smul, Real.norm_eq_abs, hnormγ, mul_one]
          linarith
        have hξ2_dist : |ξ 2 - t / √2| ≤ slabFreqRadius3 := by
          have h2 := (hγ θ).2.2
          have hcoord : |ξ 2 - t * γ θ 2| ≤ ‖ξ - t • γ θ‖ := by
            have := PiLp.norm_apply_le (ξ - t • γ θ) (2 : Fin 3)
            simpa [Real.norm_eq_abs] using this
          rw [h2, mul_one_div] at hcoord
          exact hcoord.trans hdist
        have hsqrt2_lt : √2 < (3 / 2 : ℝ) := by
          have : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
          exact (Real.sqrt_lt' (by norm_num)).mpr this
        have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
        have hinv_sqrt2 : (2 / 3 : ℝ) < (√2)⁻¹ := by
          rw [lt_inv_comm₀ (by norm_num) hsqrt2_pos]
          linarith
        have habs_ξ2_lb : (1 / 4 : ℝ) * ρ ≤ |ξ 2| := by
          have h1 : |t / √2| - |ξ 2| ≤ |ξ 2 - t / √2| := by
            simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (t / √2) (ξ 2)
          have h2 : |t / √2| = |t| * (√2)⁻¹ := by
            rw [abs_div, abs_of_pos hsqrt2_pos, div_eq_mul_inv]
          have h3 : (15 / 16 : ℝ) * ρ * (2 / 3 : ℝ) ≤ |t| * (√2)⁻¹ :=
            mul_le_mul ht_lb hinv_sqrt2.le (by norm_num) (abs_nonneg _)
          linarith
        have habs_ξ2_ub : |ξ 2| ≤ 4 * ρ := by
          have hcoord : |ξ 2| ≤ ‖ξ‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ (2 : Fin 3)
          linarith
        have hdir_pos : lpUpperDirBump (ρ⁻¹ * |ξ 2|) = 1 := by
          apply lpUpperDirBump.one_of_mem_closedBall
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          have hlo : (1 / 4 : ℝ) ≤ ρ⁻¹ * |ξ 2| := by
            rw [le_inv_mul_iff₀ hρ_pos]; linarith
          have hhi : ρ⁻¹ * |ξ 2| ≤ 4 := by
            rw [inv_mul_le_iff₀ hρ_pos]; linarith
          change -(9 / 4 : ℝ) ≤ ρ⁻¹ * |ξ 2| - 5 / 2 ∧ ρ⁻¹ * |ξ 2| - 5 / 2 ≤ 9 / 4
          constructor <;> linarith
        have hdir_neg : lpUpperDirBump (-(ρ⁻¹ * |ξ 2|)) = 0 := by
          apply lpUpperDirBump.zero_of_le_dist
          rw [Real.dist_eq]
          have hlo : (1 / 4 : ℝ) ≤ ρ⁻¹ * |ξ 2| := by
            rw [le_inv_mul_iff₀ hρ_pos]; linarith
          change (12 / 5 : ℝ) ≤ |-(ρ⁻¹ * |ξ 2|) - 5 / 2|
          rw [abs_of_nonpos (by linarith)]
          linarith
        have hdir_sum : lpUpperDirBump (ρ⁻¹ * ξ 2) + lpUpperDirBump (-(ρ⁻¹ * ξ 2)) = 1 := by
          rcases le_total 0 (ξ 2) with hpos | hneg
          · rw [abs_of_nonneg hpos] at hdir_pos hdir_neg
            rw [hdir_pos, hdir_neg, add_zero]
          · rw [abs_of_nonpos hneg] at hdir_pos hdir_neg
            have h1 : -(ρ⁻¹ * ξ 2) = ρ⁻¹ * -ξ 2 := by ring
            have h2 : ρ⁻¹ * ξ 2 = -(ρ⁻¹ * -ξ 2) := by ring
            rw [h1, h2, hdir_neg, hdir_pos, zero_add]
        rw [hdir_sum, mul_one]
    have hM_eval : M ξ = ((lpRadialBump (((2 : ℝ) ^ J * R)⁻¹ • ξ) : ℝ) : ℂ) := by
      simp only [M, add_apply, sum_apply, hterm, lpLowCutoff_apply]
      rw [← Complex.ofReal_sum, ← Complex.ofReal_add]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        lpRadialBump (((2 : ℝ) ^ (k + 1) * R)⁻¹ • ξ) - lpRadialBump (((2 : ℝ) ^ k * R)⁻¹ • ξ)) J]
      rw [Finset.sum_range_sub (fun k : ℕ ↦ lpRadialBump (((2 : ℝ) ^ k * R)⁻¹ • ξ)) J]
      simp
    rw [hM_eval]
    have hball :
        (((2 : ℝ) ^ J * R)⁻¹ • ξ) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      have hJR_pos : 0 < (2 : ℝ) ^ J * R := by positivity
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hJR_pos), inv_mul_le_iff₀ hJR_pos, mul_one]
      exact hξ_le
    rw [lpRadialBump.one_of_mem_closedBall hball, Complex.ofReal_one]
  have hF : (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) =
      𝓕 (schwartzFreqMult (lpLowCutoff R hRpos) f +
        ∑ j : Fin J,
          (schwartzFreqMult (lpUpperShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f +
           schwartzFreqMult (lpLowerShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f)) := by
    have hself := congr_arg (𝓕 : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) → _)
      (schwartzFreqMult_eq_self_of_eq_one_on_tsupport hM_one).symm
    refine hself.trans ?_
    have hF_add : ∀ u v : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
        (𝓕 (u + v) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) = 𝓕 u + 𝓕 v := fun u v ↦
      map_add (SchwartzMap.fourierTransformCLM ℝ) u v
    have hF_sum : ∀ u : Fin J → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
        (𝓕 (∑ j : Fin J, u j) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) = ∑ j : Fin J, 𝓕 (u j) :=
      fun u ↦ map_sum (SchwartzMap.fourierTransformCLM ℝ) u Finset.univ
    rw [hF_add, hF_sum]
    ext ξ
    simp only [M, hF_add, add_apply, sum_apply, fourier_schwartzFreqMult_apply, add_mul,
      Finset.sum_mul]
  have hinv := congr_arg (𝓕⁻ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) → _) hF
  simpa only [FourierTransform.fourierInv_fourier_eq] using hinv

private lemma integrable_schwartz_of_isFiniteMeasure
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} [IsFiniteMeasure μ]
    (g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) : Integrable g μ := by
  refine Integrable.of_bound g.continuous.aestronglyMeasurable
    (SchwartzMap.seminorm ℝ 0 0 g) (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa using SchwartzMap.norm_le_seminorm ℝ g x

private lemma integrable_finset_sum_aux {ι : Type*}
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} (s : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin 3) → ℂ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : Integrable (g a) μ := hg a (Finset.mem_insert_self a t)
    have ht : Integrable (fun x ↦ ∑ i ∈ t, g i x) μ :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hadd : Integrable (fun x ↦ g a x + ∑ i ∈ t, g i x) μ := ha.add ht
    simpa [Finset.sum_insert hat] using hadd

private lemma integral_finset_sum_aux {ι : Type*}
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} (s : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin 3) → ℂ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : Integrable (g a) μ := hg a (Finset.mem_insert_self a t)
    have ht : Integrable (fun x ↦ ∑ i ∈ t, g i x) μ :=
      integrable_finset_sum_aux t fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    rw [integral_add ha ht, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Bound on the `μ`-integral of a slab wave packet in terms of its low-frequency part and twice
the sum of its upper-shell dyadic pieces, for any finite (in particular probability) measure `μ`. -/
theorem norm_integral_slabPacket_le_low_add_upper
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} [IsFiniteMeasure μ]
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ θ, γ θ 0 = Real.cos θ / √2 ∧ γ θ 1 = Real.sin θ / √2 ∧ γ θ 2 = 1 / √2)
    (θ : ℝ) (A : Finset ℤ) {δ R : ℝ} (hδ : 0 < δ) (hR : 16 * slabFreqRadius3 ≤ R)
    (J : ℕ) (hJ : slabFreqRadius1 / δ + slabFreqRadius3 ≤ (2 : ℝ) ^ J * R) :
    ‖∫ x, slabPacket (γ θ) A δ x ∂μ‖ ≤
      ‖∫ x, schwartzFreqMult
        (lpLowCutoff R (by linarith [slabFreqRadius3_pos]))
        (slabPacket (γ θ) A δ) x ∂μ‖ +
      2 * ∑ j : Fin J,
        ‖∫ x, schwartzFreqMult
          (lpUpperShellCutoff ((2 : ℝ) ^ (j : ℕ) * R)
            (mul_pos (by positivity) (by linarith [slabFreqRadius3_pos])))
          (slabPacket (γ θ) A δ) x ∂μ‖ := by
  have hRpos : 0 < R := by linarith [slabFreqRadius3_pos]
  set f := slabPacket (γ θ) A δ
  have hdecomp := slabPacket_dyadic_decomp hγ θ A hδ hR J hJ
  have hpt : (f : EuclideanSpace ℝ (Fin 3) → ℂ) =
      fun x ↦ schwartzFreqMult (lpLowCutoff R hRpos) f x +
        ∑ j : Fin J,
          (schwartzFreqMult (lpUpperShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f x +
           schwartzFreqMult (lpLowerShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f x) := by
    ext x
    have := congr_arg (fun g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) ↦ g x) hdecomp
    simpa only [add_apply, sum_apply] using this
  have hint_low : Integrable (fun x ↦ schwartzFreqMult (lpLowCutoff R hRpos) f x) μ :=
    integrable_schwartz_of_isFiniteMeasure _
  have hint_up : ∀ j : Fin J,
      Integrable (fun x ↦ schwartzFreqMult
        (lpUpperShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f x) μ :=
    fun _ ↦ integrable_schwartz_of_isFiniteMeasure _
  have hint_lo : ∀ j : Fin J,
      Integrable (fun x ↦ schwartzFreqMult
        (lpLowerShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f x) μ :=
    fun _ ↦ integrable_schwartz_of_isFiniteMeasure _
  have hint_pair : ∀ j : Fin J,
      Integrable (fun x ↦
        schwartzFreqMult (lpUpperShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f x +
        schwartzFreqMult (lpLowerShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f x) μ :=
    fun j ↦ (hint_up j).add (hint_lo j)
  have hint_sum :
      Integrable (fun x ↦ ∑ j : Fin J,
        (schwartzFreqMult (lpUpperShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f x +
         schwartzFreqMult (lpLowerShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f x)) μ :=
    integrable_finset_sum_aux Finset.univ (fun j _ ↦ hint_pair j)
  have hreal : ∀ x, (f x).im = 0 := fun x ↦ (slabPacket_real_nonneg (γ θ) A δ x).2
  have hconj_norm : ∀ j : Fin J,
      ‖∫ x, schwartzFreqMult (lpLowerShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f x ∂μ‖ =
        ‖∫ x, schwartzFreqMult
          (lpUpperShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f x ∂μ‖ := by
    intro j
    have heq : (fun x ↦ schwartzFreqMult
          (lpLowerShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f x) =
        fun x ↦ starRingEnd ℂ (schwartzFreqMult
          (lpUpperShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f x) :=
      funext fun x ↦ schwartzFreqMult_lpLowerShellCutoff_eq_star (by positivity) hreal x
    rw [heq, integral_conj, Complex.norm_conj]
  calc ‖∫ x, f x ∂μ‖
      = ‖(∫ x, schwartzFreqMult (lpLowCutoff R hRpos) f x ∂μ) +
          ∑ j : Fin J,
            ((∫ x, schwartzFreqMult
                (lpUpperShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f x ∂μ) +
             (∫ x, schwartzFreqMult
                (lpLowerShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f x ∂μ))‖ := by
          rw [hpt, integral_add hint_low hint_sum,
            integral_finset_sum_aux Finset.univ (fun j _ ↦ hint_pair j)]
          congr 2
          refine Finset.sum_congr rfl fun j _ ↦ integral_add (hint_up j) (hint_lo j)
    _ ≤ ‖∫ x, schwartzFreqMult (lpLowCutoff R hRpos) f x ∂μ‖ +
          ∑ j : Fin J,
            (‖∫ x, schwartzFreqMult
                (lpUpperShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f x ∂μ‖ +
             ‖∫ x, schwartzFreqMult
                (lpLowerShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f x ∂μ‖) := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_add_le _ _)
    _ = ‖∫ x, schwartzFreqMult (lpLowCutoff R hRpos) f x ∂μ‖ +
          2 * ∑ j : Fin J,
            ‖∫ x, schwartzFreqMult
              (lpUpperShellCutoff ((2 : ℝ) ^ (j : ℕ) * R) (by positivity)) f x ∂μ‖ := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hconj_norm j]
          ring

/-- Scale-invariant uniform $L^\infty$ bound for upper-shell frequency-localized slab packets. -/
theorem exists_norm_slabPacket_upperShell_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : EuclideanSpace ℝ (Fin 3)) (A : Finset ℤ) {δ ρ : ℝ},
      0 < δ → (hρ : 0 < ρ) → ∀ x,
        ‖schwartzFreqMult (lpUpperShellCutoff ρ hρ) (slabPacket v A δ) x‖ ≤ C := by
  obtain ⟨C_pkt, hC_pkt, hpkt⟩ := exists_norm_slabPacket_le
  set K : ℝ := ∫ z, ‖(𝓕⁻ lpUpperShellBase : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) z‖
  have hK_nn : 0 ≤ K := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨max 1 (C_pkt * K), by positivity, fun v A {δ ρ} hδ hρ x ↦ ?_⟩
  rw [schwartzFreqMult_apply]
  have hker_int : Integrable
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ‖(𝓕⁻ (lpUpperShellCutoff ρ hρ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (x - y)‖) volume :=
    ((𝓕⁻ (lpUpperShellCutoff ρ hρ)).integrable.norm).comp_sub_left x
  have hL1 : ∫ z, ‖(𝓕⁻ (lpUpperShellCutoff ρ hρ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) z‖ = K :=
    integral_norm_fourierInv_schwartzAffine (shellScaleCLE (inv_ne_zero hρ.ne')) 0 lpUpperShellBase
  calc ‖∫ y, (𝓕⁻ (lpUpperShellCutoff ρ hρ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (x - y) *
          slabPacket v A δ y‖
      ≤ ∫ y, ‖(𝓕⁻ (lpUpperShellCutoff ρ hρ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (x - y) *
          slabPacket v A δ y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖(𝓕⁻ (lpUpperShellCutoff ρ hρ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (x - y)‖ * C_pkt := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hker_int.mul_const C_pkt) (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hpkt v A hδ y) (norm_nonneg _)
    _ = (∫ y, ‖(𝓕⁻ (lpUpperShellCutoff ρ hρ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (x - y)‖) *
          C_pkt := integral_mul_const _ _
    _ = C_pkt * K := by
          rw [integral_sub_left_eq_self
            (fun z ↦ ‖(𝓕⁻ (lpUpperShellCutoff ρ hρ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) z‖)
            volume x, hL1, mul_comm]
    _ ≤ max 1 (C_pkt * K) := le_max_right _ _

/-- Scale-invariant $L^2$ norm estimate for upper-shell frequency-localized slab packets. -/
theorem exists_eLpNorm_two_slabPacket_upperShell_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : EuclideanSpace ℝ (Fin 3)}, ‖v‖ = 1 →
      ∀ (A : Finset ℤ) {δ ρ : ℝ}, 0 < δ → (hρ : 0 < ρ) →
        eLpNorm (schwartzFreqMult (lpUpperShellCutoff ρ hρ) (slabPacket v A δ) :
            EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume ≤
          ENNReal.ofReal (C * Real.sqrt ((A.card : ℝ) * δ)) := by
  obtain ⟨C₂, hC₂, hL2⟩ := exists_eLpNorm_two_slabPacket_le
  set K : ℝ := ∫ z, ‖(𝓕⁻ lpUpperShellBase : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) z‖
  have hK_nn : 0 ≤ K := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨max 1 (K * C₂), by positivity, fun {v} hv A {δ ρ} hδ hρ ↦ ?_⟩
  have hL1 : ∫ z, ‖(𝓕⁻ (lpUpperShellCutoff ρ hρ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) z‖ = K :=
    integral_norm_fourierInv_schwartzAffine (shellScaleCLE (inv_ne_zero hρ.ne')) 0 lpUpperShellBase
  calc eLpNorm (schwartzFreqMult (lpUpperShellCutoff ρ hρ) (slabPacket v A δ) :
          EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume
      ≤ ENNReal.ofReal
          (∫ z, ‖(𝓕⁻ (lpUpperShellCutoff ρ hρ) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) z‖) *
        eLpNorm (slabPacket v A δ : EuclideanSpace ℝ (Fin 3) → ℂ) 2 volume :=
          eLpNorm_schwartzFreqMult_le (lpUpperShellCutoff ρ hρ) (slabPacket v A δ) (by norm_num)
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (C₂ * Real.sqrt ((A.card : ℝ) * δ)) := by
          rw [hL1]
          exact mul_le_mul_right (hL2 hv A hδ) _
    _ = ENNReal.ofReal ((K * C₂) * Real.sqrt ((A.card : ℝ) * δ)) := by
          rw [← ENNReal.ofReal_mul hK_nn, mul_assoc]
    _ ≤ ENNReal.ofReal (max 1 (K * C₂) * Real.sqrt ((A.card : ℝ) * δ)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.sqrt_nonneg _))

end LittlewoodPaley

/-! ### Section 2: Circular-to-Parabolic Cone Geometry, Separation, and Sector Containment -/

section ConeGeometry

private noncomputable def kovConeLinearMap :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ WithLp.toLp 2 ![ξ 0, ξ 2 + ξ 1, (ξ 2 - ξ 1) / 2]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp <;> ring }

private noncomputable def kovConeInvLinearMap :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun η ↦ WithLp.toLp 2 ![η 0, η 1 / 2 - η 2, η 1 / 2 + η 2]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp <;> ring }

/-- Linear equivalence on $\mathbb{R}^3$ mapping the circular light cone $\xi_0^2 + \xi_1^2 =
\xi_2^2$ onto the parabolic cone $\eta_2 = \eta_0^2 / (2 \eta_1)$ via
$(\xi_0, \xi_1, \xi_2) \mapsto (\xi_0, \xi_2 + \xi_1, (\xi_2 - \xi_1)/2)$. -/
noncomputable def kovConeLinearEquiv :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.ofContinuousLinearMap kovConeLinearMap kovConeInvLinearMap
    (by
      ext η i
      fin_cases i
      · simp [kovConeLinearMap, kovConeInvLinearMap]
      · simp [kovConeLinearMap, kovConeInvLinearMap]
      · simp [kovConeLinearMap, kovConeInvLinearMap])
    (by ext ξ i; fin_cases i <;> simp [kovConeLinearMap, kovConeInvLinearMap] <;> ring)

/-- Coordinate formula for `kovConeLinearEquiv`. -/
@[simp]
theorem kovConeLinearEquiv_apply (ξ : EuclideanSpace ℝ (Fin 3)) :
    kovConeLinearEquiv ξ = WithLp.toLp 2 ![ξ 0, ξ 2 + ξ 1, (ξ 2 - ξ 1) / 2] := by rfl

/-- Coordinate formula for `kovConeLinearEquiv.symm`. -/
@[simp]
theorem kovConeLinearEquiv_symm_apply (η : EuclideanSpace ℝ (Fin 3)) :
    kovConeLinearEquiv.symm η = WithLp.toLp 2 ![η 0, η 1 / 2 - η 2, η 1 / 2 + η 2] := by rfl

/-- Dyadically rescaled circular-to-parabolic cone equivalence
`ξ ↦ (2 * ρ)⁻¹ • kovConeLinearEquiv ξ` at scale `ρ > 0`. -/
noncomputable def kovConeScaledEquiv {ρ : ℝ} (hρ : 0 < ρ) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  kovConeLinearEquiv.trans (shellScaleCLE (inv_ne_zero (by positivity : (2 * ρ) ≠ 0)))

/-- Evaluation formula for `kovConeScaledEquiv`. -/
theorem kovConeScaledEquiv_apply {ρ : ℝ} (hρ : 0 < ρ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    kovConeScaledEquiv hρ ξ = (2 * ρ)⁻¹ • kovConeLinearEquiv ξ := by rfl

/-- Inverse evaluation formula for `kovConeScaledEquiv`. -/
theorem kovConeScaledEquiv_symm_apply {ρ : ℝ} (hρ : 0 < ρ) (η : EuclideanSpace ℝ (Fin 3)) :
    (kovConeScaledEquiv hρ).symm η = kovConeLinearEquiv.symm ((2 * ρ) • η) := by
  simp [kovConeScaledEquiv, shellScaleCLE_symm_apply]

/-- Stereographic slope `cos θ / (1 + sin θ)` parametrizing the upper semicircle `[0, π]` into
`[-1, 1]`. -/
noncomputable def kovConeSlope (θ : ℝ) : ℝ :=
  Real.cos θ / (1 + Real.sin θ)

/-- Definitional formula for `kovConeSlope`. -/
theorem kovConeSlope_def (θ : ℝ) : kovConeSlope θ = Real.cos θ / (1 + Real.sin θ) := by rfl

/-- On `[0, π]`, the stereographic slope `kovConeSlope θ` lies in `[-1, 1]`. -/
theorem abs_kovConeSlope_le_one {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    |kovConeSlope θ| ≤ 1 := by
  rw [kovConeSlope_def]
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
  have hden : 0 < 1 + Real.sin θ := by linarith
  rw [abs_div, abs_of_pos hden, div_le_one hden]
  have hsq : (Real.cos θ) ^ 2 ≤ (1 + Real.sin θ) ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  exact abs_le_of_sq_le_sq hsq hden.le

/-- Quantitative monotonicity of `kovConeSlope` on `[0, π]`:
`(θ₂ - θ₁) / 2 ≤ kovConeSlope θ₁ - kovConeSlope θ₂` whenever `0 ≤ θ₁ ≤ θ₂ ≤ π`. -/
theorem kovConeSlope_sub_ge {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂) (hπ : θ₂ ≤ Real.pi) :
    (θ₂ - θ₁) / 2 ≤ kovConeSlope θ₁ - kovConeSlope θ₂ := by
  let g : ℝ → ℝ := fun θ ↦ kovConeSlope θ + θ / 2
  have hderiv : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      HasDerivAt g (-(1 / (1 + Real.sin θ)) + 1 / 2) θ := by
    intro θ hθ
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hden : 1 + Real.sin θ ≠ 0 := by linarith
    have hden_d : HasDerivAt (fun t : ℝ ↦ 1 + Real.sin t) (Real.cos θ) θ := by
      simpa using (hasDerivAt_const θ (1 : ℝ)).fun_add (Real.hasDerivAt_sin θ)
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos t / (1 + Real.sin t))
        (((-Real.sin θ) * (1 + Real.sin θ) - Real.cos θ * Real.cos θ) / (1 + Real.sin θ) ^ 2)
        θ :=
      (Real.hasDerivAt_cos θ).fun_div hden_d hden
    have hsimp : ((-Real.sin θ) * (1 + Real.sin θ) - Real.cos θ * Real.cos θ) /
        (1 + Real.sin θ) ^ 2 = -(1 / (1 + Real.sin θ)) := by
      have hcs : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
        simpa [sq] using Real.cos_sq_add_sin_sq θ
      have hnum : (-Real.sin θ) * (1 + Real.sin θ) - Real.cos θ * Real.cos θ =
          -(1 + Real.sin θ) := by nlinarith
      rw [hnum]
      field_simp [hden]
    rw [hsimp] at h1
    have h2 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ :=
      (hasDerivAt_id θ).div_const (2 : ℝ)
    have h12_d : HasDerivAt (fun t : ℝ ↦ Real.cos t / (1 + Real.sin t) + t / 2)
        (-(1 / (1 + Real.sin θ)) + 1 / 2) θ :=
      h1.fun_add h2
    exact h12_d
  have hanti : AntitoneOn g (Set.Icc 0 Real.pi) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi)
      (fun θ hθ ↦ (hderiv θ hθ).continuousAt.continuousWithinAt)
      (fun θ hθ ↦ (hderiv θ (interior_subset hθ)).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ ?_)
    have hmem : θ ∈ Set.Icc (0 : ℝ) Real.pi := interior_subset hθ
    rw [(hderiv θ hmem).deriv]
    have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hmem.1 hmem.2
    have h12_pos : 0 < 1 + Real.sin θ := by linarith
    have hle : (1 / 2 : ℝ) ≤ 1 / (1 + Real.sin θ) := by
      rw [div_le_div_iff₀ (by norm_num) h12_pos]
      linarith
    linarith
  have hgle : g θ₂ ≤ g θ₁ := hanti ⟨h0, h12.trans hπ⟩ ⟨h0.trans h12, hπ⟩ h12
  change kovConeSlope θ₂ + θ₂ / 2 ≤ kovConeSlope θ₁ + θ₁ / 2 at hgle
  linarith

/-- Angular separation constant ensuring Fourier disjointness of upper-shell slab packets. -/
noncomputable def kovConeSepConst : ℝ :=
  5 * Real.pi * slabFreqRadius3

/-- Definitional formula for `kovConeSepConst`. -/
theorem kovConeSepConst_def : kovConeSepConst = 5 * Real.pi * slabFreqRadius3 := by rfl

/-- Positivity of `kovConeSepConst`. -/
theorem kovConeSepConst_pos : 0 < kovConeSepConst := by
  rw [kovConeSepConst_def]
  have := slabFreqRadius3_pos
  have := Real.pi_pos
  positivity

/-- Cone sector aperture constant for transformed upper-shell slab packets. -/
noncomputable def kovConeAperture : ℝ :=
  max 1 (14 * slabFreqRadius3)

/-- Definitional formula for `kovConeAperture`. -/
theorem kovConeAperture_def : kovConeAperture = max 1 (14 * slabFreqRadius3) := by rfl

/-- The aperture constant `kovConeAperture` is at least `1`. -/
theorem one_le_kovConeAperture : 1 ≤ kovConeAperture :=
  le_max_left _ _

/-- Minimum dyadic frequency scale for parabolic cone sector containment. -/
noncomputable def kovConeMinScale : ℝ :=
  max 16 (max (20 * slabFreqRadius3) ((6 * slabFreqRadius3) ^ 2 + 1))

/-- Definitional formula for `kovConeMinScale`. -/
theorem kovConeMinScale_def :
    kovConeMinScale = max 16 (max (20 * slabFreqRadius3) ((6 * slabFreqRadius3) ^ 2 + 1)) := by
  rfl

/-- The minimum dyadic scale `kovConeMinScale` is at least `1`. -/
theorem one_le_kovConeMinScale : 1 ≤ kovConeMinScale :=
  le_trans (by norm_num) (le_max_left _ _)

private lemma pos_param_of_upperShell_tube
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ θ, γ θ 0 = Real.cos θ / √2 ∧ γ θ 1 = Real.sin θ / √2 ∧ γ θ 2 = 1 / √2)
    {θ ρ t : ℝ} (hρ : 0 < ρ) (hρ_lb : 2 * slabFreqRadius3 ≤ ρ)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hnorm : ρ ≤ ‖ξ‖) (hξ2 : 0 ≤ ξ 2)
    (hdist : ‖ξ - t • γ θ‖ ≤ slabFreqRadius3) : 0 < t := by
  by_contra hle
  push Not at hle
  have hnormγ : ‖γ θ‖ = 1 := norm_cone_curve_eq_one hγ θ
  have hcs_xy : -(ξ 0 * Real.cos θ + ξ 1 * Real.sin θ) ≤ ‖ξ‖ := by
    have hsq1 : (ξ 0 * Real.cos θ + ξ 1 * Real.sin θ) ^ 2 ≤
        (ξ 0 ^ 2 + ξ 1 ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
      nlinarith [sq_nonneg (ξ 0 * Real.sin θ - ξ 1 * Real.cos θ)]
    have hsq2 : ξ 0 ^ 2 + ξ 1 ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (ξ 2)]
    rw [Real.cos_sq_add_sin_sq, mul_one] at hsq1
    have hle_abs : |ξ 0 * Real.cos θ + ξ 1 * Real.sin θ| ≤ ‖ξ‖ :=
      abs_le_of_sq_le_sq (hsq1.trans hsq2) (norm_nonneg ξ)
    linarith [neg_le_abs (ξ 0 * Real.cos θ + ξ 1 * Real.sin θ)]
  have hinner_ge : -(‖ξ‖ / √2) ≤ inner ℝ ξ (γ θ) := by
    have hsqrt2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    obtain ⟨h0, h1, h2⟩ := hγ θ
    have hinner : inner ℝ ξ (γ θ) = (ξ 0 * Real.cos θ + ξ 1 * Real.sin θ + ξ 2) / √2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial, h0, h1, h2]
      ring
    rw [hinner, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) hsqrt2.le
  have hexpand : ‖ξ - t • γ θ‖ ^ 2 =
      ‖ξ‖ ^ 2 - 2 * t * inner ℝ ξ (γ θ) + t ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hnormγ, mul_one, sq_abs,
      inner_smul_right]
    ring
  have hsq_ge : ‖ξ‖ ^ 2 / 2 ≤ ‖ξ - t • γ θ‖ ^ 2 := by
    have hsqrt2_sq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hterm : 2 * t * (‖ξ‖ / √2) ≤ -(2 * t * inner ℝ ξ (γ θ)) := by
      have : 0 ≤ -t := by linarith
      nlinarith
    have hcompl : ‖ξ‖ ^ 2 / 2 ≤ ‖ξ‖ ^ 2 + 2 * t * (‖ξ‖ / √2) + t ^ 2 := by
      have hnonneg : 0 ≤ (t + ‖ξ‖ / √2) ^ 2 := sq_nonneg _
      have hdiv_sq : (‖ξ‖ / √2) ^ 2 = ‖ξ‖ ^ 2 / 2 := by
        rw [div_pow, hsqrt2_sq]
      have : (t + ‖ξ‖ / √2) ^ 2 + ‖ξ‖ ^ 2 / 2 = ‖ξ‖ ^ 2 + 2 * t * (‖ξ‖ / √2) + t ^ 2 := by
        linarith [show (t + ‖ξ‖ / √2) ^ 2 = t ^ 2 + 2 * t * (‖ξ‖ / √2) + (‖ξ‖ / √2) ^ 2 by ring]
      linarith
    linarith
  have hsq_le : ‖ξ - t • γ θ‖ ^ 2 ≤ ρ ^ 2 / 4 := by
    have hr3 : ‖ξ - t • γ θ‖ ≤ ρ / 2 := by linarith
    have : ‖ξ - t • γ θ‖ ^ 2 ≤ (ρ / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hr3 2
    linarith
  have hρ_sq : ρ ^ 2 / 2 ≤ ‖ξ‖ ^ 2 / 2 := by
    have : ρ ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hρ.le hnorm 2
    linarith
  nlinarith [sq_pos_of_pos hρ]

/-- Angular separation of at least `kovConeSepConst / ρ` forces the Fourier supports of
upper-shell frequency-localized slab packets at scale `ρ ≥ 2 * slabFreqRadius3` to be disjoint. -/
theorem disjoint_tsupport_fourier_upperShell_of_sep
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ θ, γ θ 0 = Real.cos θ / √2 ∧ γ θ 1 = Real.sin θ / √2 ∧ γ θ 2 = 1 / √2)
    {θ₁ θ₂ : ℝ} (hθ₁0 : 0 ≤ θ₁) (hθ₁π : θ₁ ≤ Real.pi)
    (hθ₂0 : 0 ≤ θ₂) (hθ₂π : θ₂ ≤ Real.pi)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hρ_lb : 2 * slabFreqRadius3 ≤ ρ) (hδ : 0 < δ)
    (hsep : kovConeSepConst / ρ ≤ |θ₁ - θ₂|) (A₁ A₂ : Finset ℤ) :
    Disjoint
      (tsupport (𝓕 (schwartzFreqMult (lpUpperShellCutoff ρ hρ)
        (slabPacket (γ θ₁) A₁ δ) : EuclideanSpace ℝ (Fin 3) → ℂ)))
      (tsupport (𝓕 (schwartzFreqMult (lpUpperShellCutoff ρ hρ)
        (slabPacket (γ θ₂) A₂ δ) : EuclideanSpace ℝ (Fin 3) → ℂ))) := by
  rw [Set.disjoint_left]
  intro ξ hξ₁ hξ₂
  obtain ⟨hξ_shell, hξ_pkt₁⟩ := tsupport_fourier_schwartzFreqMult_subset _ _ hξ₁
  obtain ⟨_, hξ_pkt₂⟩ := tsupport_fourier_schwartzFreqMult_subset _ _ hξ₂
  obtain ⟨hρ_le, _, hξ2_ge⟩ := tsupport_lpUpperShellCutoff_subset hρ hξ_shell
  obtain ⟨t₁, _, hdist₁⟩ := tsupport_fourier_slabPacket_subset hδ hξ_pkt₁
  obtain ⟨t₂, _, hdist₂⟩ := tsupport_fourier_slabPacket_subset hδ hξ_pkt₂
  have hξ2_nn : 0 ≤ ξ 2 := by linarith
  have ht₁_pos : 0 < t₁ := pos_param_of_upperShell_tube hγ hρ hρ_lb hρ_le hξ2_nn hdist₁
  have ht₂_pos : 0 < t₂ := pos_param_of_upperShell_tube hγ hρ hρ_lb hρ_le hξ2_nn hdist₂
  have hnormγ₁ : ‖γ θ₁‖ = 1 := norm_cone_curve_eq_one hγ θ₁
  have hnormγ₂ : ‖γ θ₂‖ = 1 := norm_cone_curve_eq_one hγ θ₂
  have ht₁_ge : ρ / 2 ≤ t₁ := by
    have htri : ‖ξ‖ ≤ ‖ξ - t₁ • γ θ₁‖ + t₁ := by
      calc ‖ξ‖ = ‖(ξ - t₁ • γ θ₁) + t₁ • γ θ₁‖ := by abel_nf
        _ ≤ ‖ξ - t₁ • γ θ₁‖ + ‖t₁ • γ θ₁‖ := norm_add_le _ _
        _ = ‖ξ - t₁ • γ θ₁‖ + t₁ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht₁_pos, hnormγ₁, mul_one]
    linarith
  have ht₂_ge : ρ / 2 ≤ t₂ := by
    have htri : ‖ξ‖ ≤ ‖ξ - t₂ • γ θ₂‖ + t₂ := by
      calc ‖ξ‖ = ‖(ξ - t₂ • γ θ₂) + t₂ • γ θ₂‖ := by abel_nf
        _ ≤ ‖ξ - t₂ • γ θ₂‖ + ‖t₂ • γ θ₂‖ := norm_add_le _ _
        _ = ‖ξ - t₂ • γ θ₂‖ + t₂ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht₂_pos, hnormγ₂, mul_one]
    linarith
  have hdiff_le : ‖t₁ • γ θ₁ - t₂ • γ θ₂‖ ≤ 2 * slabFreqRadius3 := by
    calc ‖t₁ • γ θ₁ - t₂ • γ θ₂‖
        = ‖(ξ - t₂ • γ θ₂) - (ξ - t₁ • γ θ₁)‖ := by abel_nf
      _ ≤ ‖ξ - t₂ • γ θ₂‖ + ‖ξ - t₁ • γ θ₁‖ := norm_sub_le _ _
      _ ≤ slabFreqRadius3 + slabFreqRadius3 := add_le_add hdist₂ hdist₁
      _ = 2 * slabFreqRadius3 := by ring
  have hinner_γ : inner ℝ (γ θ₁) (γ θ₂) = (Real.cos (θ₁ - θ₂) + 1) / 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    obtain ⟨h10, h11, h12⟩ := hγ θ₁
    obtain ⟨h20, h21, h22⟩ := hγ θ₂
    simp only [star_trivial, h10, h11, h12, h20, h21, h22]
    have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [Real.cos_sub]
    calc Real.cos θ₂ / √2 * (Real.cos θ₁ / √2) + Real.sin θ₂ / √2 * (Real.sin θ₁ / √2) +
          1 / √2 * (1 / √2)
        = (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ + 1) / (√2) ^ 2 := by ring
      _ = (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ + 1) / 2 := by rw [hsq2]
  have hsq_eq : ‖t₁ • γ θ₁ - t₂ • γ θ₂‖ ^ 2 =
      (t₁ - t₂) ^ 2 + 2 * t₁ * t₂ * (Real.sin ((θ₁ - θ₂) / 2)) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ht₁_pos, abs_of_pos ht₂_pos, hnormγ₁, hnormγ₂, mul_one, mul_one,
      inner_smul_left, inner_smul_right, conj_trivial, hinner_γ]
    have hcos_half : Real.cos (θ₁ - θ₂) = 1 - 2 * (Real.sin ((θ₁ - θ₂) / 2)) ^ 2 := by
      have h := Real.cos_two_mul' ((θ₁ - θ₂) / 2)
      have h2 : 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ := by ring
      rw [h2] at h
      have hcs := Real.cos_sq_add_sin_sq ((θ₁ - θ₂) / 2)
      linarith
    rw [hcos_half]
    ring
  have habs_half_le : |θ₁ - θ₂| / 2 ≤ Real.pi / 2 := by
    have : |θ₁ - θ₂| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hsin_lb : |θ₁ - θ₂| / Real.pi ≤ |Real.sin ((θ₁ - θ₂) / 2)| := by
    have h1 := Real.mul_le_sin (div_nonneg (abs_nonneg _) (by norm_num)) habs_half_le
    have h2 : |Real.sin ((θ₁ - θ₂) / 2)| = Real.sin (|θ₁ - θ₂| / 2) := by
      rcases le_total 0 (θ₁ - θ₂) with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      · rw [abs_of_nonpos hneg]
        have hneg_div : -(θ₁ - θ₂) / 2 = -((θ₁ - θ₂) / 2) := by ring
        rw [hneg_div, Real.sin_neg, abs_of_nonpos]
        have := Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith : 0 ≤ -(θ₁ - θ₂) / 2) (by linarith : -(θ₁ - θ₂) / 2 ≤ Real.pi)
        rw [hneg_div, Real.sin_neg] at this
        linarith
    rw [h2]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have heq : 2 / Real.pi * (|θ₁ - θ₂| / 2) = |θ₁ - θ₂| / Real.pi := by field_simp [hpi]
    linarith
  have hsin_ge_r3 : 5 * slabFreqRadius3 / ρ ≤ |Real.sin ((θ₁ - θ₂) / 2)| := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsep' : 5 * slabFreqRadius3 / ρ ≤ |θ₁ - θ₂| / Real.pi := by
      rw [kovConeSepConst_def] at hsep
      calc 5 * slabFreqRadius3 / ρ = (5 * Real.pi * slabFreqRadius3 / ρ) / Real.pi := by
              field_simp [hpi.ne']
        _ ≤ |θ₁ - θ₂| / Real.pi := div_le_div_of_nonneg_right hsep hpi.le
    exact hsep'.trans hsin_lb
  have hr3_pos : 0 < slabFreqRadius3 := slabFreqRadius3_pos
  have hsin_sq : (5 * slabFreqRadius3 / ρ) ^ 2 ≤ (Real.sin ((θ₁ - θ₂) / 2)) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hsin_ge_r3 2
    simpa [sq_abs] using this
  have hprod : ρ ^ 2 / 2 ≤ 2 * t₁ * t₂ := by nlinarith
  have hlb_sq : (25 / 2 : ℝ) * slabFreqRadius3 ^ 2 ≤ ‖t₁ • γ θ₁ - t₂ • γ θ₂‖ ^ 2 := by
    have h1 : (ρ ^ 2 / 2) * (5 * slabFreqRadius3 / ρ) ^ 2 ≤
        (2 * t₁ * t₂) * (Real.sin ((θ₁ - θ₂) / 2)) ^ 2 :=
      mul_le_mul hprod hsin_sq (by positivity) (by positivity)
    have h2 : (ρ ^ 2 / 2) * (5 * slabFreqRadius3 / ρ) ^ 2 = (25 / 2 : ℝ) * slabFreqRadius3 ^ 2 := by
      field_simp [hρ.ne']
      ring
    rw [hsq_eq]
    nlinarith [sq_nonneg (t₁ - t₂)]
  have hub_sq : ‖t₁ • γ θ₁ - t₂ • γ θ₂‖ ^ 2 ≤ 4 * slabFreqRadius3 ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2
    linarith
  nlinarith [sq_pos_of_pos hr3_pos]

/-- Under the circular-to-parabolic cone equivalence `kovConeScaledEquiv hρ`, an upper-shell
slab wave packet at scale `ρ ≥ kovConeMinScale` whose direction slope `kovConeSlope θ` lies
within `1 / N` of `coneSlopeCenter N i` has its transformed Fourier support contained in the
parabolic cone sector neighborhood `coneSectorNbhd (coneSlopeCenter N i) (2 / N) (N ^ 2)⁻¹
kovConeAperture`. -/
theorem tsupport_fourier_freqAff_upperShell_subset_coneSectorNbhd
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ θ, γ θ 0 = Real.cos θ / √2 ∧ γ θ 1 = Real.sin θ / √2 ∧ γ θ 2 = 1 / √2)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hρ_min : kovConeMinScale ≤ ρ) (hδ : 0 < δ)
    {N : ℕ} (hN1 : 1 ≤ N) (hN_le : (N : ℝ) ≤ Real.sqrt ρ) (i : Fin N)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (hslope : |kovConeSlope θ - coneSlopeCenter N i| ≤ 1 / (N : ℝ))
    (A : Finset ℤ) :
    tsupport (𝓕 (sepSchFreqAff (kovConeScaledEquiv hρ).symm 0
      (schwartzFreqMult (lpUpperShellCutoff ρ hρ) (slabPacket (γ θ) A δ)) :
        EuclideanSpace ℝ (Fin 3) → ℂ)) ⊆
      coneSectorNbhd (coneSlopeCenter N i) (2 / (N : ℝ)) (((N : ℝ) ^ 2)⁻¹) kovConeAperture := by
  intro η hη
  have hpre := tsupport_fourier_schwartzFreqAffine_subset (kovConeScaledEquiv hρ).symm 0
    (schwartzFreqMult (lpUpperShellCutoff ρ hρ) (slabPacket (γ θ) A δ)) hη
  simp only [Set.mem_preimage, add_zero] at hpre
  set ξ : EuclideanSpace ℝ (Fin 3) := (kovConeScaledEquiv hρ).symm η
  have hη_eq : η = kovConeScaledEquiv hρ ξ := ((kovConeScaledEquiv hρ).apply_symm_apply η).symm
  obtain ⟨hξ_shell, hξ_pkt⟩ := tsupport_fourier_schwartzFreqMult_subset _ _ hpre
  obtain ⟨hρ_le, hle_4ρ, hξ2_ge⟩ := tsupport_lpUpperShellCutoff_subset hρ hξ_shell
  obtain ⟨t, _, hdist⟩ := tsupport_fourier_slabPacket_subset hδ hξ_pkt
  rw [kovConeMinScale_def] at hρ_min
  have h20r : 20 * slabFreqRadius3 ≤ ρ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hρ_min)
  have h36r : (6 * slabFreqRadius3) ^ 2 + 1 ≤ ρ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hρ_min)
  have hr3_pos : 0 < slabFreqRadius3 := slabFreqRadius3_pos
  have hρ_lb2 : 2 * slabFreqRadius3 ≤ ρ := by linarith
  have ht_pos : 0 < t :=
    pos_param_of_upperShell_tube hγ hρ hρ_lb2 hρ_le (by linarith) hdist
  have hnormγ : ‖γ θ‖ = 1 := norm_cone_curve_eq_one hγ θ
  have ht_ge : (19 / 20 : ℝ) * ρ ≤ t := by
    have htri : ‖ξ‖ ≤ ‖ξ - t • γ θ‖ + t := by
      calc ‖ξ‖ = ‖(ξ - t • γ θ) + t • γ θ‖ := by abel_nf
        _ ≤ ‖ξ - t • γ θ‖ + ‖t • γ θ‖ := norm_add_le _ _
        _ = ‖ξ - t • γ θ‖ + t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hnormγ, mul_one]
    linarith
  have ht_le : t ≤ (81 / 20 : ℝ) * ρ := by
    have htri : t ≤ ‖ξ‖ + ‖ξ - t • γ θ‖ := by
      calc t = ‖t • γ θ‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hnormγ, mul_one]
        _ = ‖ξ - (ξ - t • γ θ)‖ := by abel_nf
        _ ≤ ‖ξ‖ + ‖ξ - t • γ θ‖ := norm_sub_le _ _
    linarith
  set e : EuclideanSpace ℝ (Fin 3) := ξ - t • γ θ
  have he_norm : ‖e‖ ≤ slabFreqRadius3 := hdist
  have he_coord : ∀ k : Fin 3, |e k| ≤ slabFreqRadius3 := fun k ↦ by
    have hle : |e k| ≤ ‖e‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le e k
    exact hle.trans he_norm
  have hξ_coord : ∀ k : Fin 3, ξ k = t * γ θ k + e k := fun k ↦ by
    change ξ k = t * γ θ k + (ξ k - t * γ θ k)
    ring
  have hη0 : η 0 = ξ 0 / (2 * ρ) := by
    rw [hη_eq, kovConeScaledEquiv_apply, kovConeLinearEquiv_apply]
    change (2 * ρ)⁻¹ * ξ 0 = ξ 0 / (2 * ρ)
    ring
  have hη1 : η 1 = (ξ 2 + ξ 1) / (2 * ρ) := by
    rw [hη_eq, kovConeScaledEquiv_apply, kovConeLinearEquiv_apply]
    change (2 * ρ)⁻¹ * (ξ 2 + ξ 1) = (ξ 2 + ξ 1) / (2 * ρ)
    ring
  have hη2 : η 2 = (ξ 2 - ξ 1) / (4 * ρ) := by
    rw [hη_eq, kovConeScaledEquiv_apply, kovConeLinearEquiv_apply]
    change (2 * ρ)⁻¹ * ((ξ 2 - ξ 1) / 2) = (ξ 2 - ξ 1) / (4 * ρ)
    ring
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_sqrt2 : (2 / 3 : ℝ) < (√2)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hsqrt2_pos]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hξ21_ge : ρ / 2 ≤ ξ 2 + ξ 1 := by
    obtain ⟨_, h1, h2⟩ := hγ θ
    have hsum : ξ 2 + ξ 1 = t * (1 + Real.sin θ) * (√2)⁻¹ + (e 2 + e 1) := by
      rw [hξ_coord 2, hξ_coord 1, h1, h2]
      field_simp [hsqrt2_pos.ne']
      ring
    have h1sin : 1 ≤ 1 + Real.sin θ := by linarith
    have ht_sin : (19 / 20 : ℝ) * ρ * (2 / 3 : ℝ) ≤ t * (1 + Real.sin θ) * (√2)⁻¹ := by
      have hstep1 : (19 / 20 : ℝ) * ρ ≤ t * (1 + Real.sin θ) := by nlinarith
      exact mul_le_mul hstep1 hinv_sqrt2.le (by norm_num) (by positivity)
    have he1 := (abs_le.mp (he_coord 1)).1
    have he2 := (abs_le.mp (he_coord 2)).1
    linarith
  have hξ21_pos : 0 < ξ 2 + ξ 1 := by linarith
  have hη1_mem : η 1 ∈ Set.Icc (1 / 4 : ℝ) 4 := by
    rw [hη1, Set.mem_Icc]
    have hle1 : ξ 1 ≤ 4 * ρ := by
      have h1 : |ξ 1| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 1
      exact (le_abs_self _).trans (h1.trans hle_4ρ)
    have hle2 : ξ 2 ≤ 4 * ρ := by
      have h2 : |ξ 2| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 2
      exact (le_abs_self _).trans (h2.trans hle_4ρ)
    constructor
    · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ρ)]
      linarith
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ρ)]
      linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN1)
  have hslope_diff : |η 0 / η 1 - kovConeSlope θ| ≤ 1 / (N : ℝ) := by
    have hratio : η 0 / η 1 = ξ 0 / (ξ 2 + ξ 1) := by
      rw [hη0, hη1]
      field_simp [hρ.ne', hξ21_pos.ne']
    have hnum : ξ 0 - kovConeSlope θ * (ξ 2 + ξ 1) = e 0 - kovConeSlope θ * (e 2 + e 1) := by
      obtain ⟨h0, h1, h2⟩ := hγ θ
      rw [hξ_coord 0, hξ_coord 1, hξ_coord 2, h0, h1, h2, kovConeSlope_def]
      have hden : 1 + Real.sin θ ≠ 0 := by linarith
      field_simp [hden, hsqrt2_pos.ne']
      ring
    have habs_s : |kovConeSlope θ| ≤ 1 := abs_kovConeSlope_le_one hθ0 hθπ
    have hnum_le : |ξ 0 - kovConeSlope θ * (ξ 2 + ξ 1)| ≤ 3 * slabFreqRadius3 := by
      rw [hnum]
      calc |e 0 - kovConeSlope θ * (e 2 + e 1)|
          ≤ |e 0| + |kovConeSlope θ * (e 2 + e 1)| := abs_sub _ _
        _ = |e 0| + |kovConeSlope θ| * |e 2 + e 1| := by rw [abs_mul]
        _ ≤ |e 0| + 1 * (|e 2| + |e 1|) := by
            gcongr
            exact abs_add_le _ _
        _ ≤ 3 * slabFreqRadius3 := by linarith [he_coord 0, he_coord 1, he_coord 2]
    have hle_6r : |η 0 / η 1 - kovConeSlope θ| ≤ 6 * slabFreqRadius3 / ρ := by
      rw [hratio, div_sub' hξ21_pos.ne', abs_div, abs_of_pos hξ21_pos, mul_comm (ξ 2 + ξ 1)]
      calc |ξ 0 - kovConeSlope θ * (ξ 2 + ξ 1)| / (ξ 2 + ξ 1)
          ≤ (3 * slabFreqRadius3) / (ρ / 2) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hξ21_ge
        _ = 6 * slabFreqRadius3 / ρ := by field_simp [hρ.ne']; ring
    have h6r_sqrt : 6 * slabFreqRadius3 ≤ Real.sqrt ρ := by
      rw [Real.le_sqrt (by positivity) hρ.le]
      linarith
    have h6rN : 6 * slabFreqRadius3 * (N : ℝ) ≤ ρ := by
      calc 6 * slabFreqRadius3 * (N : ℝ) ≤ Real.sqrt ρ * Real.sqrt ρ :=
            mul_le_mul h6r_sqrt hN_le hN_pos.le (Real.sqrt_nonneg _)
        _ = ρ := Real.mul_self_sqrt hρ.le
    refine hle_6r.trans ?_
    rw [div_le_div_iff₀ hρ hN_pos, one_mul]
    exact h6rN
  have hslope_mem : |η 0 / η 1 - coneSlopeCenter N i| ≤ 2 / (N : ℝ) := by
    calc |η 0 / η 1 - coneSlopeCenter N i|
        = |(η 0 / η 1 - kovConeSlope θ) + (kovConeSlope θ - coneSlopeCenter N i)| := by ring_nf
      _ ≤ |η 0 / η 1 - kovConeSlope θ| + |kovConeSlope θ - coneSlopeCenter N i| := abs_add_le _ _
      _ ≤ 1 / (N : ℝ) + 1 / (N : ℝ) := add_le_add hslope_diff hslope
      _ = 2 / (N : ℝ) := by ring
  have hvert_mem : |η 2 - (η 0) ^ 2 / (2 * η 1)| ≤ kovConeAperture * ((N : ℝ) ^ 2)⁻¹ := by
    have hη1_ne : η 1 ≠ 0 := by linarith [hη1_mem.1]
    have hident : η 2 - (η 0) ^ 2 / (2 * η 1) =
        (ξ 2 ^ 2 - ξ 1 ^ 2 - ξ 0 ^ 2) / (4 * ρ * (ξ 2 + ξ 1)) := by
      rw [hη0, hη1, hη2]
      field_simp [hρ.ne', hξ21_pos.ne']
      ring
    have hcone_quad : ξ 2 ^ 2 - ξ 1 ^ 2 - ξ 0 ^ 2 =
        2 * t * (γ θ 2 * e 2 - γ θ 1 * e 1 - γ θ 0 * e 0) + (e 2 ^ 2 - e 1 ^ 2 - e 0 ^ 2) := by
      obtain ⟨h0, h1, h2⟩ := hγ θ
      have hγ_cone : (γ θ 2) ^ 2 - (γ θ 1) ^ 2 - (γ θ 0) ^ 2 = 0 := by
        rw [h0, h1, h2]
        have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hcs := Real.cos_sq_add_sin_sq θ
        calc (1 / √2) ^ 2 - (Real.sin θ / √2) ^ 2 - (Real.cos θ / √2) ^ 2
            = (1 - (Real.cos θ ^ 2 + Real.sin θ ^ 2)) / (√2) ^ 2 := by ring
          _ = (1 - 1) / 2 := by rw [hcs, hsq2]
          _ = 0 := by norm_num
      have halg : (t * γ θ 2 + e 2) ^ 2 - (t * γ θ 1 + e 1) ^ 2 - (t * γ θ 0 + e 0) ^ 2 =
          t ^ 2 * ((γ θ 2) ^ 2 - (γ θ 1) ^ 2 - (γ θ 0) ^ 2) +
            2 * t * (γ θ 2 * e 2 - γ θ 1 * e 1 - γ θ 0 * e 0) +
            (e 2 ^ 2 - e 1 ^ 2 - e 0 ^ 2) := by ring
      rw [hξ_coord 0, hξ_coord 1, hξ_coord 2, halg, hγ_cone, mul_zero, zero_add]
    have hlin_le : |γ θ 2 * e 2 - γ θ 1 * e 1 - γ θ 0 * e 0| ≤ 3 * slabFreqRadius3 := by
      have hγ_coord : ∀ k : Fin 3, |γ θ k| ≤ 1 := fun k ↦ by
        have := PiLp.norm_apply_le (γ θ) k
        simpa [Real.norm_eq_abs, hnormγ] using this
      calc |γ θ 2 * e 2 - γ θ 1 * e 1 - γ θ 0 * e 0|
          ≤ |γ θ 2 * e 2 - γ θ 1 * e 1| + |γ θ 0 * e 0| := abs_sub _ _
        _ ≤ |γ θ 2 * e 2| + |γ θ 1 * e 1| + |γ θ 0 * e 0| :=
            add_le_add (abs_sub _ _) le_rfl
        _ = |γ θ 2| * |e 2| + |γ θ 1| * |e 1| + |γ θ 0| * |e 0| := by
            simp only [abs_mul]
        _ ≤ 1 * slabFreqRadius3 + 1 * slabFreqRadius3 + 1 * slabFreqRadius3 := by
            gcongr
            · exact hγ_coord 2
            · exact he_coord 2
            · exact hγ_coord 1
            · exact he_coord 1
            · exact hγ_coord 0
            · exact he_coord 0
        _ = 3 * slabFreqRadius3 := by ring
    have hquad_le : |e 2 ^ 2 - e 1 ^ 2 - e 0 ^ 2| ≤ slabFreqRadius3 ^ 2 := by
      have hsq_e : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 ≤ slabFreqRadius3 ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg e) he_norm 2
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      rw [abs_le]
      constructor <;> linarith only [hsq_e, sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2)]
    have hnum_le : |ξ 2 ^ 2 - ξ 1 ^ 2 - ξ 0 ^ 2| ≤ 28 * ρ * slabFreqRadius3 := by
      rw [hcone_quad]
      have hr_sq : slabFreqRadius3 ^ 2 ≤ ρ * slabFreqRadius3 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by linarith only [h20r, hr3_pos]) hr3_pos.le
      calc |2 * t * (γ θ 2 * e 2 - γ θ 1 * e 1 - γ θ 0 * e 0) + (e 2 ^ 2 - e 1 ^ 2 - e 0 ^ 2)|
          ≤ |2 * t * (γ θ 2 * e 2 - γ θ 1 * e 1 - γ θ 0 * e 0)| +
              |e 2 ^ 2 - e 1 ^ 2 - e 0 ^ 2| := abs_add_le _ _
        _ = 2 * t * |γ θ 2 * e 2 - γ θ 1 * e 1 - γ θ 0 * e 0| +
              |e 2 ^ 2 - e 1 ^ 2 - e 0 ^ 2| := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * t)]
        _ ≤ 2 * ((81 / 20 : ℝ) * ρ) * (3 * slabFreqRadius3) + slabFreqRadius3 ^ 2 := by
            gcongr
        _ ≤ 28 * ρ * slabFreqRadius3 := by
            have hρr : 0 ≤ ρ * slabFreqRadius3 := mul_nonneg hρ.le hr3_pos.le
            linarith only [hr_sq, hρr]
    have hden_ge : 2 * ρ ^ 2 ≤ 4 * ρ * (ξ 2 + ξ 1) := by
      have hmul := mul_le_mul_of_nonneg_left hξ21_ge (by positivity : (0 : ℝ) ≤ 4 * ρ)
      linarith only [hmul]
    have hN2_le : (N : ℝ) ^ 2 ≤ ρ := by
      have := pow_le_pow_left₀ hN_pos.le hN_le 2
      rwa [Real.sq_sqrt hρ.le] at this
    have hinv_le : ρ⁻¹ ≤ ((N : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hN_pos) hN2_le
    have hap : 14 * slabFreqRadius3 ≤ kovConeAperture := by
      rw [kovConeAperture_def]
      exact le_max_right _ _
    rw [hident, abs_div, abs_of_pos (by positivity : 0 < 4 * ρ * (ξ 2 + ξ 1))]
    calc |ξ 2 ^ 2 - ξ 1 ^ 2 - ξ 0 ^ 2| / (4 * ρ * (ξ 2 + ξ 1))
        ≤ (28 * ρ * slabFreqRadius3) / (2 * ρ ^ 2) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = (14 * slabFreqRadius3) * ρ⁻¹ := by field_simp [hρ.ne']; ring
      _ ≤ kovConeAperture * ((N : ℝ) ^ 2)⁻¹ :=
          mul_le_mul hap hinv_le (inv_nonneg.mpr hρ.le) (by linarith [one_le_kovConeAperture])
  rw [mem_coneSectorNbhd_iff]
  exact ⟨hη1_mem, hslope_mem, hvert_mem⟩

end ConeGeometry

end PaperLib.MeasureTheory
