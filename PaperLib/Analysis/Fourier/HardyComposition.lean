module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.PDE.Harnack.Planar

/-!
# Composition Operators and Berezin Range on the Hardy Space of the Unit Disk

This module develops composition operators `C_φ` on the boundary Hardy Hilbert space
`TauCeti.HardySpace` (`H²`) induced by holomorphic self-maps `φ : ℂ → ℂ` of the open unit disk
`Metric.ball (0 : ℂ) 1`, together with the Berezin transform, Berezin range, and Berezin radius
of bounded linear operators on `H²`.

## Main declarations

- `TauCeti.HardySpace.compositionOp`: the bounded composition operator
  `C_φ : HardySpace →L[ℂ] HardySpace` associated to a holomorphic self-map `φ` of `Metric.ball 0 1`,
  constructed via the Littlewood Subordination Principle.
- `TauCeti.HardySpace.diskFunction_compositionOp`, `TauCeti.HardySpace.norm_compositionOp_le`,
  `TauCeti.HardySpace.compositionOp_id`, `TauCeti.HardySpace.compositionOp_comp`,
  `TauCeti.HardySpace.compositionOp_congr`,
  `TauCeti.HardySpace.adjoint_compositionOp_reproducingKernel`: action on disk functions,
  Littlewood norm bound `‖C_φ‖ ≤ √((1 + ‖φ 0‖) / (1 - ‖φ 0‖))`, functoriality, congruence, and
  adjoint action on Szegő reproducing kernels.
- `TauCeti.HardySpace.compositionOpRotation`: unitary composition operator
  `HardySpace ≃ₗᵢ[ℂ] HardySpace` for a rotation `z ↦ ζ * z` with `‖ζ‖ = 1`.
- `TauCeti.HardySpace.berezinTransform`, `TauCeti.HardySpace.berezinRange`,
  `TauCeti.HardySpace.berezinRadius`: the Berezin symbol, Berezin range, and Berezin radius of a
  bounded operator `T : HardySpace →L[ℂ] HardySpace`.
- `TauCeti.HardySpace.berezinRange_subset_numericalRange`,
  `TauCeti.HardySpace.berezinRadius_le_numericalRadius`,
  `TauCeti.HardySpace.berezinRadius_le_opNorm`,
  `TauCeti.HardySpace.berezinRange_unitary_conj`,
  `TauCeti.HardySpace.continuousOn_berezinTransform`:
  comparison with numerical range/radius and operator norm, rotational unitary conjugation
  invariance, and continuity on the open unit disk.
- `TauCeti.HardySpace.berezinTransform_compositionOp`,
  `TauCeti.HardySpace.re_berezinTransform_compositionOp_pos`,
  `TauCeti.HardySpace.zero_notMem_berezinRange_compositionOp`,
  `TauCeti.HardySpace.isConnected_berezinRange_compositionOp`,
  `TauCeti.HardySpace.isBounded_berezinRange_compositionOp`,
  `TauCeti.HardySpace.one_mem_berezinRange_compositionOp`,
  `TauCeti.HardySpace.one_le_berezinRadius_compositionOp`,
  `TauCeti.HardySpace.berezinRange_compositionOp_id`,
  `TauCeti.HardySpace.berezinRange_compositionOp_zero`,
  `TauCeti.HardySpace.exists_berezinRange_compositionOp_ne`:
  explicit Berezin transform formula, right-half-plane positivity, connectedness, boundedness,
  lower radius bound, and separating witnesses for `C_id` and `C_0`.

## References

* Jessica Doctor, Timothy Hodges, Scott Kaschner, Alexander McFarland, Derek Thompson, *Spectra
  of Weighted Composition Operators with Quadratic Symbols*, arXiv:2111.07853 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti.HardySpace

/-! ### Littlewood Subordination Principle and Composition Operators -/

section LittlewoodSubordination

/-- Pointwise Poisson majorization for squared modulus of a holomorphic function:
if `f` is complex differentiable on `ball 0 1`, then for every `0 < R < 1` and `w ∈ ball 0 R`,
`‖f w‖ ^ 2 ≤ planarPoissonIntegral (fun ζ ↦ ‖f ζ‖ ^ 2) 0 R w`. -/
private lemma norm_sq_le_planarPoissonIntegral_of_differentiableOn
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    ‖f w‖ ^ 2 ≤ planarPoissonIntegral (fun ζ ↦ ‖f ζ‖ ^ 2) 0 R w := by
  have hcl : closure (ball (0 : ℂ) R) ⊆ ball 0 1 :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball hR1)
  have hfcl : DiffContOnCl ℂ f (ball 0 R) := (hf.mono hcl).diffContOnCl
  have hP : circleAverage (poissonKernel 0 w • f) 0 R = f w :=
    hfcl.circleAverage_poissonKernel_smul hw
  have hRabs : |R| = R := abs_of_pos hR0
  have hw_abs : w ∈ ball (0 : ℂ) |R| := hRabs.symm ▸ hw
  have hK_cont : ContinuousOn (poissonKernel 0 w) (sphere 0 |R|) :=
    continuousOn_poissonKernel (Set.disjoint_right.mp sphere_disjoint_ball hw_abs)
  have hf_cont : ContinuousOn f (sphere 0 |R|) :=
    hf.continuousOn.mono (sphere_subset_closedBall.trans (hRabs.symm ▸ closedBall_subset_ball hR1))
  have hK_nonneg : ∀ ζ ∈ sphere (0 : ℂ) |R|, 0 ≤ poissonKernel 0 w ζ := fun ζ hζ ↦
    poissonKernel_nonneg ((mem_ball_iff_norm.1 hw_abs).le.trans (mem_sphere_iff_norm.1 hζ).ge)
  -- By the triangle inequality, `‖f w‖ ≤ circleAverage (fun ζ ↦ P(w, ζ) * ‖f ζ‖) 0 R`.
  have hnorm_le : ‖f w‖ ≤ circleAverage (fun ζ ↦ poissonKernel 0 w ζ * ‖f ζ‖) 0 R := by
    rw [← hP]
    refine norm_circleAverage_le_circleAverage_norm.trans_eq ?_
    refine circleAverage_congr_sphere fun ζ hζ ↦ ?_
    rw [Pi.smul_apply', Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hK_nonneg ζ hζ)]
  -- By Cauchy–Schwarz for the probability density `P(w, ζ) dθ / (2π)`,
  -- `(circleAverage (P * ‖f‖)) ^ 2 ≤ circleAverage (P * ‖f‖^2)`.
  set I1 := circleAverage (fun ζ ↦ poissonKernel 0 w ζ * ‖f ζ‖) 0 R
  have h1 : CircleIntegrable (fun ζ ↦ poissonKernel 0 w ζ * ‖f ζ‖ ^ 2) 0 R :=
    (hK_cont.mul (hf_cont.norm.pow 2)).circleIntegrable'
  have h2 : CircleIntegrable (fun ζ ↦ poissonKernel 0 w ζ * ‖f ζ‖) 0 R :=
    (hK_cont.mul hf_cont.norm).circleIntegrable'
  have h3 : CircleIntegrable (fun ζ ↦ poissonKernel 0 w ζ) 0 R := hK_cont.circleIntegrable'
  have hquad_nonneg :
      0 ≤ circleAverage (fun ζ ↦ poissonKernel 0 w ζ * (‖f ζ‖ - I1) ^ 2) 0 R :=
    circleAverage_nonneg_of_nonneg fun ζ hζ ↦ mul_nonneg (hK_nonneg ζ hζ) (sq_nonneg _)
  have hquad_eq :
      circleAverage (fun ζ ↦ poissonKernel 0 w ζ * (‖f ζ‖ - I1) ^ 2) 0 R =
        circleAverage (fun ζ ↦ poissonKernel 0 w ζ * ‖f ζ‖ ^ 2) 0 R - I1 ^ 2 := by
    have hexp : (fun ζ ↦ poissonKernel 0 w ζ * (‖f ζ‖ - I1) ^ 2) =
        ((fun ζ ↦ poissonKernel 0 w ζ * ‖f ζ‖ ^ 2) -
          (2 * I1) • fun ζ ↦ poissonKernel 0 w ζ * ‖f ζ‖) +
          I1 ^ 2 • fun ζ ↦ poissonKernel 0 w ζ := by
      ext ζ; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h2s : CircleIntegrable ((2 * I1) • fun ζ ↦ poissonKernel 0 w ζ * ‖f ζ‖) 0 R :=
      h2.const_smul
    have h3s : CircleIntegrable (I1 ^ 2 • fun ζ ↦ poissonKernel 0 w ζ) 0 R :=
      h3.const_smul
    rw [hexp, circleAverage_add (h1.sub h2s) h3s, circleAverage_sub h1 h2s,
      circleAverage_smul, circleAverage_smul, circleAverage_poissonKernel hw_abs]
    simp only [smul_eq_mul, mul_one]
    change circleAverage (fun ζ ↦ poissonKernel 0 w ζ * ‖f ζ‖ ^ 2) 0 R - 2 * I1 * I1 + I1 ^ 2 = _
    ring
  have hcs : I1 ^ 2 ≤ planarPoissonIntegral (fun ζ ↦ ‖f ζ‖ ^ 2) 0 R w := by
    rw [planarPoissonIntegral_def]
    change I1 ^ 2 ≤ circleAverage (fun ζ ↦ poissonKernel 0 w ζ * ‖f ζ‖ ^ 2) 0 R
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs

/-- **Littlewood Subordination Inequality** on circles: for every `x : HardySpace`, every
holomorphic self-map `φ` of `ball 0 1`, and every `r ∈ [0, 1)`,
`circleAverage (fun z ↦ ‖x.diskFunction (φ z)‖ ^ 2) 0 r ≤ ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖x‖ ^ 2`. -/
private lemma circleAverage_norm_sq_comp_le
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (ball 0 1))
    (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) (x : HardySpace)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    circleAverage (fun z ↦ ‖x.diskFunction (φ z)‖ ^ 2) 0 r ≤
      ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖x‖ ^ 2 := by
  -- Find `R₀ < 1` such that `φ` maps `closedBall 0 r` into `ball 0 R₀`.
  have hφ_cont : ContinuousOn φ (closedBall 0 r) :=
    hφdiff.continuousOn.mono (closedBall_subset_ball hr1)
  have hcomp_ne : (closedBall (0 : ℂ) r).Nonempty := ⟨0, mem_closedBall_self hr0⟩
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn hcomp_ne hφ_cont.norm
  have hR0_lt : ‖φ z₀‖ < 1 := mem_ball_zero_iff.mp (hφmaps (closedBall_subset_ball hr1 hz₀))
  -- For every `R ∈ (‖φ z₀‖, 1)`, apply harmonic majorization via the Herglotz–Riesz integral.
  have hR_bound : ∀ᶠ R : ℝ in 𝓝[<] 1,
      circleAverage (fun z ↦ ‖x.diskFunction (φ z)‖ ^ 2) 0 r ≤
        ((R + ‖φ 0‖) / (R - ‖φ 0‖)) *
          circleAverage (fun ζ ↦ ‖x.diskFunction ζ‖ ^ 2) 0 R := by
    filter_upwards [Ioo_mem_nhdsLT hR0_lt] with R ⟨hR0, hR1⟩
    have hRpos : 0 < R := (norm_nonneg _).trans_lt hR0
    have hRabs : |R| = R := abs_of_pos hRpos
    have hmapsR : MapsTo φ (closedBall 0 r) (ball 0 R) := fun z hz ↦
      mem_ball_zero_iff.mpr ((hmax hz).trans_lt hR0)
    have hg_cont : ContinuousOn (fun ζ ↦ ‖x.diskFunction ζ‖ ^ 2) (sphere 0 |R|) :=
      ((x.analyticOnNhd_diskFunction.continuousOn.mono
        (sphere_subset_closedBall.trans (hRabs.symm ▸ closedBall_subset_ball hR1))).norm).pow 2
    have hg_int : CircleIntegrable (fun ζ ↦ ‖x.diskFunction ζ‖ ^ 2) 0 R := hg_cont.circleIntegrable'
    have hgc_int : CircleIntegrable (fun ζ ↦ ((‖x.diskFunction ζ‖ ^ 2 : ℝ) : ℂ)) 0 R := by
      simp only [CircleIntegrable, intervalIntegrable_iff] at hg_int ⊢
      exact Complex.ofRealCLM.integrable_comp hg_int
    let H : ℂ → ℂ := fun w ↦
      circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • ((‖x.diskFunction ζ‖ ^ 2 : ℝ) : ℂ)) 0 R
    have hH_ana : AnalyticOnNhd ℂ H (ball 0 R) :=
      (analyticOnNhd_circleAverage_herglotzRieszKernel_smul hgc_int).mono fun w hw ↦ by
        rw [mem_compl_iff, hRabs]
        exact Set.disjoint_right.mp sphere_disjoint_ball hw
    have hH_re : ∀ w ∈ ball (0 : ℂ) R,
        (H w).re = planarPoissonIntegral (fun ζ ↦ ‖x.diskFunction ζ‖ ^ 2) 0 R w := fun w hw ↦ by
      have hw' : w ∉ sphere (0 : ℂ) |R| := by
        rw [hRabs]; exact Set.disjoint_right.mp sphere_disjoint_ball hw
      rw [planarPoissonIntegral_def, poissonKernel_eq_re_herglotzRieszKernel]
      exact re_circleAverage_herglotzRieszKernel_smul hg_int hw'
    have hφ_ana : AnalyticOnNhd ℂ φ (ball 0 1) := hφdiff.analyticOnNhd isOpen_ball
    have hHφ_ana : AnalyticOnNhd ℂ (H ∘ φ) (closedBall 0 r) := fun z hz ↦
      (hH_ana (φ z) (hmapsR hz)).comp (hφ_ana z (closedBall_subset_ball hr1 hz))
    have hHφ_harm : InnerProductSpace.HarmonicOnNhd (fun z ↦ (H (φ z)).re) (closedBall 0 |r|) := by
      rw [abs_of_nonneg hr0]
      exact fun z hz ↦ (hHφ_ana z hz).harmonicAt_re
    have hcomp_cont : ContinuousOn (fun z ↦ ‖x.diskFunction (φ z)‖ ^ 2) (sphere 0 |r|) := by
      have hsub : sphere (0 : ℂ) |r| ⊆ closedBall 0 r := by
        rw [abs_of_nonneg hr0]; exact sphere_subset_closedBall
      exact (((x.analyticOnNhd_diskFunction.continuousOn.comp hφ_cont
        (fun z hz ↦ hφmaps (closedBall_subset_ball hr1 hz))).mono hsub).norm).pow 2
    have hstep1 : circleAverage (fun z ↦ ‖x.diskFunction (φ z)‖ ^ 2) 0 r ≤ (H (φ 0)).re := by
      rw [← hHφ_harm.circleAverage_eq (R := r)]
      refine circleAverage_mono hcomp_cont.circleIntegrable'
        (hHφ_harm.continuousOn.mono sphere_subset_closedBall).circleIntegrable' fun z hz ↦ ?_
      have hz' : z ∈ closedBall (0 : ℂ) r := by
        rw [abs_of_nonneg hr0] at hz; exact sphere_subset_closedBall hz
      rw [hH_re (φ z) (hmapsR hz')]
      exact norm_sq_le_planarPoissonIntegral_of_differentiableOn x.differentiableOn_diskFunction
        hRpos hR1 (hmapsR hz')
    have hφ0_ball : φ 0 ∈ ball (0 : ℂ) R := hmapsR (mem_closedBall_self hr0)
    have hstep2 : (H (φ 0)).re ≤
        ((R + ‖φ 0‖) / (R - ‖φ 0‖)) * circleAverage (fun ζ ↦ ‖x.diskFunction ζ‖ ^ 2) 0 R := by
      rw [hH_re (φ 0) hφ0_ball, planarPoissonIntegral_def, ← smul_eq_mul, ← circleAverage_smul]
      have hK_cont : ContinuousOn (poissonKernel 0 (φ 0)) (sphere 0 |R|) :=
        continuousOn_poissonKernel
          (hRabs.symm ▸ Set.disjoint_right.mp sphere_disjoint_ball hφ0_ball)
      refine circleAverage_mono (hg_int.continuousOn_smul hK_cont) hg_int.const_smul
        fun ζ hζ ↦ ?_
      have hζR : ζ ∈ sphere (0 : ℂ) R := hRabs ▸ hζ
      simp only [Pi.smul_apply, smul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hle := re_herglotzRieszKernel_le hζR hφ0_ball
      simpa only [sub_zero, poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply,
        herglotzRieszKernel_def] using hle
    exact hstep1.trans hstep2
  -- Let `R → 1⁻` using `x.tendsto_circleAverage_norm_sq_diskFunction`.
  have h1φ : 1 - ‖φ 0‖ ≠ 0 := (sub_pos.mpr (mem_ball_zero_iff.mp
    (hφmaps (mem_ball_self one_pos)))).ne'
  have hfac : Tendsto (fun R : ℝ ↦ (R + ‖φ 0‖) / (R - ‖φ 0‖)) (𝓝[<] 1)
      (𝓝 ((1 + ‖φ 0‖) / (1 - ‖φ 0‖))) :=
    (ContinuousAt.tendsto (by fun_prop (disch := exact h1φ))).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto (hfac.mul x.tendsto_circleAverage_norm_sq_diskFunction) hR_bound

/-- Orthogonality of monomials under `circleAverage`: for `m, n : ℕ` and `r : ℝ`,
`circleAverage (fun z ↦ conj (z ^ m) * z ^ n) 0 r = if m = n then (r ^ (2 * n) : ℂ) else 0`. -/
private lemma circleAverage_conj_pow_mul_pow {r : ℝ} (m n : ℕ) :
    circleAverage (fun z : ℂ ↦ starRingEnd ℂ (z ^ m) * z ^ n) 0 r =
      if m = n then ((r ^ (2 * n) : ℝ) : ℂ) else 0 := by
  have hhaar := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
    (fun z : ℂ ↦ starRingEnd ℂ (z ^ m) * z ^ n) 0 r
  rw [← hhaar]
  have hfun : (fun t : UnitAddCircle ↦
      starRingEnd ℂ (((r : ℂ) * (AddCircle.toCircle t : ℂ) + 0) ^ m) *
        ((r : ℂ) * (AddCircle.toCircle t : ℂ) + 0) ^ n) =
      fun t : UnitAddCircle ↦
        ((r ^ (m + n) : ℝ) : ℂ) * (AddCircle.fourier (T := 1) ((n : ℤ) - (m : ℤ)) t) := by
    funext t
    have htoC : (AddCircle.toCircle (((n : ℤ) - (m : ℤ)) • t) : ℂ) =
        (starRingEnd ℂ (AddCircle.toCircle t : ℂ)) ^ m * (AddCircle.toCircle t : ℂ) ^ n := by
      have hsub : ((n : ℤ) - (m : ℤ)) • t = (n • t) + -(m • t) := by
        rw [sub_zsmul, natCast_zsmul, natCast_zsmul]
      rw [hsub, AddCircle.toCircle_add, AddCircle.toCircle_neg, AddCircle.toCircle_nsmul,
        AddCircle.toCircle_nsmul, Circle.coe_mul, Circle.coe_inv_eq_conj, Circle.coe_pow,
        Circle.coe_pow, map_pow, mul_comm]
    rw [AddCircle.fourier_apply, htoC, add_zero, mul_pow, mul_pow, map_mul, map_pow, map_pow,
        conj_ofReal,
      Complex.ofReal_pow, pow_add]
    ring
  rw [hfun, integral_const_mul]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, AddCircle.fourier_zero, integral_const, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_smul, mul_one, ↓reduceIte, two_mul]
  · simp only [hmn, ↓reduceIte]
    have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
    have hzero : (∫ t : UnitAddCircle, AddCircle.fourier (T := 1) ((n : ℤ) - (m : ℤ)) t
        ∂AddCircle.haarAddCircle) = 0 := by
      have h1 := orthonormal_iff_ite.mp (AddCircle.fourierBasis (T :=
          1)).orthonormal 0 ((n : ℤ) - (m : ℤ))
      rw [ite_eq_right hne.symm, L2.inner_def] at h1
      have hae : (fun t : UnitAddCircle ↦
          ⟪(AddCircle.fourierBasis (T := 1) 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t,
            (AddCircle.fourierBasis (T := 1) ((n : ℤ) - (m : ℤ)) :
              Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t⟫_ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun t : UnitAddCircle ↦ AddCircle.fourier (T := 1) ((n : ℤ) - (m : ℤ)) t := by
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle
            (AddCircle.fourier (T := 1) 0),
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle
            (AddCircle.fourier (T := 1) ((n : ℤ) - (m : ℤ)))] with t ht0 ht1
        simp only [AddCircle.coe_fourierBasis, ht0, ht1, AddCircle.fourier_zero]
        rw [RCLike.inner_apply, map_one, mul_one]
      exact (integral_congr_ae hae).symm.trans h1
    rw [hzero, mul_zero]

/-- **Parseval identity for finite trigonometric polynomials on circles**:
for `b : ℕ → ℂ`, `N : ℕ`, and `r : ℝ`, `circleAverage (‖∑ n < N, b n * z ^ n‖ ^ 2) 0 r` equals
`∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n)`. -/
private lemma circleAverage_norm_sq_finset_sum (b : ℕ → ℂ) (N : ℕ) (r : ℝ) :
    circleAverage (fun z : ℂ ↦ ‖∑ n ∈ Finset.range N, b n * z ^ n‖ ^ 2) 0 r =
      ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n) := by
  -- Lift to `ℂ` via `Complex.reCLM`.
  have hint : CircleIntegrable
      (fun z : ℂ ↦ ((‖∑ n ∈ Finset.range N, b n * z ^ n‖ ^ 2 : ℝ) : ℂ)) 0 r := by
    refine ContinuousOn.circleIntegrable' ?_
    fun_prop
  have hre : circleAverage (fun z : ℂ ↦ ‖∑ n ∈ Finset.range N, b n * z ^ n‖ ^ 2) 0 r =
      (circleAverage (fun z : ℂ ↦ ((‖∑ n ∈ Finset.range N, b n * z ^ n‖ ^ 2 : ℝ) : ℂ)) 0 r).re := by
    have h := (Complex.reCLM.circleAverage_comp_comm hint).symm
    simpa only [Function.comp_def, reCLM_apply, ofReal_re] using h.symm
  rw [hre]
  have hexp : (fun z : ℂ ↦ ((‖∑ n ∈ Finset.range N, b n * z ^ n‖ ^ 2 : ℝ) : ℂ)) =
      fun z : ℂ ↦ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (starRingEnd ℂ (b m) * b n) * (starRingEnd ℂ (z ^ m) * z ^ n) := by
    funext z
    rw [show ((‖∑ n ∈ Finset.range N, b n * z ^ n‖ ^ 2 : ℝ) : ℂ) =
        starRingEnd ℂ (∑ m ∈ Finset.range N, b m * z ^ m) *
          (∑ n ∈ Finset.range N, b n * z ^ n) by rw [conj_mul', ofReal_pow]]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul]; ring
  rw [hexp, circleAverage_fun_sum (fun m _ ↦ ContinuousOn.circleIntegrable' (by fun_prop))]
  have hinner : ∀ m ∈ Finset.range N,
      circleAverage (fun z : ℂ ↦ ∑ n ∈ Finset.range N,
        (starRingEnd ℂ (b m) * b n) * (starRingEnd ℂ (z ^ m) * z ^ n)) 0 r =
      ((‖b m‖ ^ 2 * r ^ (2 * m) : ℝ) : ℂ) := fun m hm ↦ by
    rw [circleAverage_fun_sum (fun n _ ↦ ContinuousOn.circleIntegrable' (by fun_prop))]
    have hterm : ∀ n ∈ Finset.range N,
        circleAverage (fun z : ℂ ↦ (starRingEnd ℂ (b m) * b n) * (starRingEnd ℂ (z ^ m) * z ^ n))
          0 r =
          if m = n then ((‖b m‖ ^ 2 * r ^ (2 * m) : ℝ) : ℂ) else 0 := fun n _ ↦ by
      have hsmul := circleAverage_fun_smul (a := starRingEnd ℂ (b m) * b n)
        (f := fun z : ℂ ↦ starRingEnd ℂ (z ^ m) * z ^ n) (c := 0) (R := r)
      simp only [smul_eq_mul] at hsmul
      rw [hsmul, circleAverage_conj_pow_mul_pow m n]
      split_ifs with hmn
      · subst hmn; rw [conj_mul']; push_cast; ring
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left hm]
  rw [Finset.sum_congr rfl hinner, re_sum]
  exact Finset.sum_congr rfl fun m _ ↦ ofReal_re _

/-- **Parseval identity for holomorphic functions on the open unit disk**: if `f` is complex
differentiable on `ball 0 1`, with Taylor coefficients `b n = iteratedDeriv n f 0 / n!`, then for
every `0 ≤ r < 1` and every `N : ℕ`,
`∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n) ≤ circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r`. -/
private lemma sum_norm_sq_taylor_mul_pow_le_circleAverage
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ^ 2 * r ^ (2 * n) ≤
      circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r := by
  set b : ℕ → ℂ := fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)
  -- Pick `r < r' < R < 1` so `sphere 0 r ⊆ ball 0 r'` and Taylor partial sums converge uniformly
  -- on `ball 0 r'`.
  obtain ⟨r', hrr', hr'1⟩ := exists_between hr1
  obtain ⟨R, hr'R, hR1⟩ := exists_between hr'1
  have hr'pos : 0 < r' := hr0.trans_lt hrr'
  have hRpos : 0 < R := hr'pos.trans hr'R
  lift r' to ℝ≥0 using hr'pos.le
  lift R to ℝ≥0 using hRpos.le
  have hf_ps := (hf.mono (closedBall_subset_ball hR1)).hasFPowerSeriesOnBall hRpos
  have h_unif := hf_ps.tendstoUniformlyOn (r' := r') (by exact_mod_cast hr'R)
  have hpartial_eq : ∀ (M : ℕ) (z : ℂ),
      (cauchyPowerSeries f 0 R).partialSum M (z - 0) = ∑ n ∈ Finset.range M, b n * z ^ n := by
    intro M z
    rw [FormalMultilinearSeries.partialSum, sub_zero]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcoeff : cauchyPowerSeries f 0 R n (fun _ ↦ z) = b n * z ^ n := by
      have h1 : cauchyPowerSeries f 0 R n (fun _ ↦ 1) = b n := by
        have hfac := hf_ps.factorial_smul (1 : ℂ) n
        rw [← iteratedDeriv_eq_iteratedFDeriv] at hfac
        simp only [b, nsmul_eq_mul] at hfac ⊢
        rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_comm]
        exact hfac
      have h2 := (cauchyPowerSeries f 0 R n).map_smul_univ (fun _ : Fin n ↦ z) (fun _ : Fin n ↦ 1)
      simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] at h2
      rw [h2, h1, mul_comm]
    exact hcoeff
  -- Partial sums converge uniformly on `sphere 0 |r|` to `f`.
  have h_unif_sphere : TendstoUniformlyOn (fun M z ↦ ∑ n ∈ Finset.range M, b n * z ^ n) f
      atTop (sphere 0 |r|) := by
    have hsub : sphere (0 : ℂ) |r| ⊆ Metric.ball 0 (r' : ℝ) := by
      rw [abs_of_nonneg hr0]; exact sphere_subset_ball hrr'
    have h1 := (h_unif.mono hsub).congr (F' := fun M z ↦ ∑ n ∈ Finset.range M, b n * z ^ n) <| by
      filter_upwards with M z _
      simpa only [sub_zero] using hpartial_eq M z
    exact h1.congr_right fun z _ ↦ by dsimp only; rw [zero_add]
  -- Consequently, `circleAverage (‖S_M‖^2) 0 r → circleAverage (‖f‖^2) 0 r`.
  have h_tendsto : Tendsto
      (fun M ↦ circleAverage (fun z ↦ ‖∑ n ∈ Finset.range M, b n * z ^ n‖ ^ 2) 0 r)
      atTop (𝓝 (circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r)) := by
    have hsp_sub : sphere (0 : ℂ) |r| ⊆ ball 0 1 := by
      rw [abs_of_nonneg hr0]; exact sphere_subset_ball hr1
    have hf_cont : ContinuousOn f (sphere 0 |r|) := hf.continuousOn.mono hsp_sub
    have hf2_int : CircleIntegrable (fun z ↦ ‖f z‖ ^ 2) 0 r :=
      (hf_cont.norm.pow 2).circleIntegrable'
    obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) |r|).exists_bound_of_continuousOn hf_cont
    have hC0 : 0 ≤ C := (norm_nonneg (f (circleMap 0 |r| 0))).trans
      (hC _ (circleMap_mem_sphere 0 (abs_nonneg r) 0))
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ := min 1 (ε / (2 * C + 2))
    have hδ : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
    have hev := Metric.tendstoUniformlyOn_iff.mp h_unif_sphere δ hδ
    filter_upwards [hev] with M hM
    rw [Real.dist_eq]
    have hSM_int : CircleIntegrable (fun z ↦ ‖∑ n ∈ Finset.range M, b n * z ^ n‖ ^ 2) 0 r :=
      ContinuousOn.circleIntegrable' (by fun_prop)
    have hdiff_int : CircleIntegrable
        (fun z ↦ ‖∑ n ∈ Finset.range M, b n * z ^ n‖ ^ 2 - ‖f z‖ ^ 2) 0 r :=
      hSM_int.sub hf2_int
    rw [← circleAverage_fun_sub hSM_int hf2_int]
    refine (abs_circleAverage_le_circleAverage_abs).trans_lt ?_
    have hpt : ∀ z ∈ sphere (0 : ℂ) |r|,
        |‖∑ n ∈ Finset.range M, b n * z ^ n‖ ^ 2 - ‖f z‖ ^ 2| ≤ δ * (2 * C + 1) := fun z hz ↦ by
      have hMz : ‖f z - ∑ n ∈ Finset.range M, b n * z ^ n‖ < δ := by
        simpa [dist_eq_norm] using hM z hz
      have hfz : ‖f z‖ ≤ C := hC z hz
      have hdiff_norm : |‖∑ n ∈ Finset.range M, b n * z ^ n‖ - ‖f z‖| ≤ δ := by
        rw [abs_sub_comm]
        exact (abs_norm_sub_norm_le _ _).trans hMz.le
      have hsum_norm : ‖∑ n ∈ Finset.range M, b n * z ^ n‖ + ‖f z‖ ≤ 2 * C + 1 := by
        have h1 : ‖∑ n ∈ Finset.range M, b n * z ^ n‖ ≤ ‖f z‖ + δ := by
          linarith [(le_abs_self _).trans hdiff_norm]
        linarith [min_le_left (1 : ℝ) (ε / (2 * C + 2))]
      rw [show ‖∑ n ∈ Finset.range M, b n * z ^ n‖ ^ 2 - ‖f z‖ ^ 2 =
        (‖∑ n ∈ Finset.range M, b n * z ^ n‖ - ‖f z‖) *
          (‖∑ n ∈ Finset.range M, b n * z ^ n‖ + ‖f z‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul hdiff_norm hsum_norm (add_nonneg (norm_nonneg _) (norm_nonneg _)) hδ.le
    calc circleAverage (fun z ↦ |‖∑ n ∈ Finset.range M, b n * z ^ n‖ ^ 2 - ‖f z‖ ^ 2|) 0 r
        ≤ δ * (2 * C + 1) :=
          circleAverage_mono_on_of_le_circle hdiff_int.fun_abs hpt
      _ ≤ (ε / (2 * C + 2)) * (2 * C + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith
  -- Since `M ↦ ∑ n ∈ range M, ‖b n‖^2 r^(2n)` is monotone and tends to `circleAverage (‖f‖^2) 0 r`,
  -- its value at `N` is bounded by the limit.
  have hmono : ∀ M ≥ N,
      ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n) ≤
        circleAverage (fun z ↦ ‖∑ n ∈ Finset.range M, b n * z ^ n‖ ^ 2) 0 r := fun M hMN ↦ by
    rw [circleAverage_norm_sq_finset_sum b M r]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun _ _ _ ↦ by positivity
  exact ge_of_tendsto h_tendsto (Filter.eventually_atTop.mpr ⟨N, hmono⟩)

/-- **Littlewood `ℓ²` coefficient bound**: for `x : HardySpace` and a holomorphic self-map `φ` of
`ball 0 1`, the Taylor coefficients `b n = iteratedDeriv n (x.diskFunction ∘ φ) 0 / n!` are
square-summable with `∑' n, ‖b n‖ ^ 2 ≤ ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖x‖ ^ 2`. -/
private lemma summable_norm_sq_taylor_comp_and_tsum_le
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (ball 0 1))
    (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) (x : HardySpace) :
    let b : ℕ → ℂ := fun n ↦ iteratedDeriv n (x.diskFunction ∘ φ) 0 / (n.factorial : ℂ)
    Summable (fun n : ℕ ↦ ‖b n‖ ^ 2) ∧
      ∑' n : ℕ, ‖b n‖ ^ 2 ≤ ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖x‖ ^ 2 := by
  intro b
  have hcomp_diff : DifferentiableOn ℂ (x.diskFunction ∘ φ) (ball 0 1) :=
    x.differentiableOn_diskFunction.comp hφdiff hφmaps
  have hfin : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 ≤ ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖x‖ ^ 2 := fun N ↦ by
    have hcont : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n))
        (𝓝[<] 1) (𝓝 (∑ n ∈ Finset.range N, ‖b n‖ ^ 2)) := by
      have hc : Continuous fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n) := by
        fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hcont ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r ⟨hr0, hr1⟩
    exact (sum_norm_sq_taylor_mul_pow_le_circleAverage hcomp_diff hr0.le hr1 N).trans
      (circleAverage_norm_sq_comp_le hφdiff hφmaps x hr0.le hr1)
  have hsum : Summable fun n : ℕ ↦ ‖b n‖ ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hfin⟩

/-- Underlying Hardy vector `C_φ x` constructed from the `ℓ²` Taylor coefficients of
`x.diskFunction ∘ φ`. -/
private def compositionOpFun
    (φ : ℂ → ℂ) (hφdiff : DifferentiableOn ℂ φ (ball 0 1))
    (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) (x : HardySpace) : HardySpace :=
  hardyBasis.repr.symm
    ⟨fun n ↦ iteratedDeriv n (x.diskFunction ∘ φ) 0 / (n.factorial : ℂ),
      memℓp_gen (by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (summable_norm_sq_taylor_comp_and_tsum_le hφdiff hφmaps x).1)⟩

private lemma diskFunction_compositionOpFun
    (φ : ℂ → ℂ) (hφdiff : DifferentiableOn ℂ φ (ball 0 1))
    (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) (x : HardySpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (compositionOpFun φ hφdiff hφmaps x).diskFunction z = x.diskFunction (φ z) := by
  have hcomp_diff : DifferentiableOn ℂ (x.diskFunction ∘ φ) (ball 0 1) :=
    x.differentiableOn_diskFunction.comp hφdiff hφmaps
  rw [diskFunction_def]
  have hcoeff : ∀ n : ℕ,
      AddCircle.fourierCoeff ((compositionOpFun φ hφdiff hφmaps x : HardySpace) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ) =
      iteratedDeriv n (x.diskFunction ∘ φ) 0 / (n.factorial : ℂ) := fun n ↦ by
    rw [← hardyBasis_repr, compositionOpFun, LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
  simp_rw [hcoeff]
  have htaylor := Complex.taylorSeries_eq_on_ball' hz hcomp_diff
  simpa only [sub_zero, div_eq_inv_mul, Function.comp_apply] using htaylor

private lemma norm_compositionOpFun_le
    (φ : ℂ → ℂ) (hφdiff : DifferentiableOn ℂ φ (ball 0 1))
    (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) (x : HardySpace) :
    ‖compositionOpFun φ hφdiff hφmaps x‖ ≤
      √((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖x‖ := by
  have hfac_nonneg : 0 ≤ (1 + ‖φ 0‖) / (1 - ‖φ 0‖) :=
    div_nonneg (by linarith [norm_nonneg (φ 0)])
      (sub_pos.mpr (mem_ball_zero_iff.mp (hφmaps (mem_ball_self one_pos)))).le
  have hsq : ‖compositionOpFun φ hφdiff hφmaps x‖ ^ 2 ≤
      ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖x‖ ^ 2 := by
    rw [compositionOpFun, LinearIsometryEquiv.norm_map]
    have hnorm := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (⟨fun n ↦ iteratedDeriv n (x.diskFunction ∘ φ) 0 / (n.factorial : ℂ),
        memℓp_gen (by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            (summable_norm_sq_taylor_comp_and_tsum_le hφdiff hφmaps x).1)⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
    rw [hnorm]
    exact (summable_norm_sq_taylor_comp_and_tsum_le hφdiff hφmaps x).2
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hfac_nonneg,
    Real.sqrt_sq (norm_nonneg x)] at hsqrt

/-- **Composition operator on the Hardy space `H²`** (constructed via the Littlewood Subordination
Principle). Given a holomorphic self-map `φ : ℂ → ℂ` of `Metric.ball (0 : ℂ) 1`,
`compositionOp φ hφdiff hφmaps : HardySpace →L[ℂ] HardySpace` is the unique bounded linear operator
satisfying `(C_φ x).diskFunction z = x.diskFunction (φ z)` for all `z ∈ Metric.ball 0 1`. -/
def compositionOp (φ : ℂ → ℂ) (hφdiff : DifferentiableOn ℂ φ (ball 0 1))
    (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) : HardySpace →L[ℂ] HardySpace :=
  LinearMap.mkContinuous
    { toFun := compositionOpFun φ hφdiff hφmaps
      map_add' := fun x y ↦ by
        rw [← sub_eq_zero, ← eqOn_diskFunction_zero_iff]
        intro z hz
        have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        have hφz_norm : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hφmaps hz)
        have hsub : ∀ u v : HardySpace,
            (u - v).diskFunction z = u.diskFunction z - v.diskFunction z := fun u v ↦ by
          rw [sub_eq_add_neg, diskFunction_add _ _ hz_norm, ← neg_one_smul ℂ v,
            diskFunction_smul, neg_one_mul, ← sub_eq_add_neg]
        simp only [Pi.zero_apply, hsub, diskFunction_add _ _ hz_norm,
          diskFunction_compositionOpFun _ _ _ _ hz, diskFunction_add _ _ hφz_norm, sub_self]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← sub_eq_zero, ← eqOn_diskFunction_zero_iff]
        intro z hz
        have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        have hsub : ∀ u v : HardySpace,
            (u - v).diskFunction z = u.diskFunction z - v.diskFunction z := fun u v ↦ by
          rw [sub_eq_add_neg, diskFunction_add _ _ hz_norm, ← neg_one_smul ℂ v,
            diskFunction_smul, neg_one_mul, ← sub_eq_add_neg]
        simp only [Pi.zero_apply, hsub, diskFunction_smul,
          diskFunction_compositionOpFun _ _ _ _ hz, sub_self] }
    (√((1 + ‖φ 0‖) / (1 - ‖φ 0‖)))
    (fun x ↦ norm_compositionOpFun_le φ hφdiff hφmaps x)

/-- Evaluation of the holomorphic disk function of `compositionOp φ hφdiff hφmaps x` at any point
of the open unit disk: `(C_φ x).diskFunction z = x.diskFunction (φ z)`. -/
@[simp]
theorem diskFunction_compositionOp {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (ball 0 1))
    (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) (x : HardySpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (compositionOp φ hφdiff hφmaps x).diskFunction z = x.diskFunction (φ z) :=
  diskFunction_compositionOpFun φ hφdiff hφmaps x hz

/-- **Littlewood Subordination norm bound**: for every holomorphic self-map `φ` of `ball 0 1`,
`‖compositionOp φ hφdiff hφmaps‖ ≤ √((1 + ‖φ 0‖) / (1 - ‖φ 0‖))`. -/
theorem norm_compositionOp_le {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (ball 0 1))
    (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    ‖compositionOp φ hφdiff hφmaps‖ ≤ √((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Extensionality for `HardySpace` via `diskFunction` on `ball 0 1`. -/
private lemma ext_diskFunction {x y : HardySpace}
    (h : ∀ z ∈ ball (0 : ℂ) 1, x.diskFunction z = y.diskFunction z) : x = y := by
  rw [← sub_eq_zero, ← eqOn_diskFunction_zero_iff]
  intro z hz
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [sub_eq_add_neg, diskFunction_add _ _ hz_norm, ← neg_one_smul ℂ y, diskFunction_smul,
    neg_one_mul, ← sub_eq_add_neg, Pi.zero_apply, h z hz, sub_self]

/-- Congruence of `compositionOp`: symbols agreeing on `Metric.ball 0 1` induce equal composition
operators. -/
theorem compositionOp_congr {φ ψ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    (hψdiff : DifferentiableOn ℂ ψ (ball 0 1)) (hψmaps : MapsTo ψ (ball 0 1) (ball 0 1))
    (h : EqOn φ ψ (ball 0 1)) :
    compositionOp φ hφdiff hφmaps = compositionOp ψ hψdiff hψmaps := by
  ext1 x
  refine ext_diskFunction fun z hz ↦ ?_
  rw [diskFunction_compositionOp _ _ _ hz, diskFunction_compositionOp _ _ _ hz, h hz]

/-- The composition operator induced by the identity map on `ball 0 1` is the identity operator. -/
@[simp]
theorem compositionOp_id :
    compositionOp id differentiableOn_id (mapsTo_id (ball 0 1)) =
      ContinuousLinearMap.id ℂ HardySpace := by
  ext1 x
  refine ext_diskFunction fun z hz ↦ ?_
  simp [hz]

/-- Contravariant functoriality of composition operators: `C_{φ ∘ ψ} = C_ψ ∘L C_φ`. -/
theorem compositionOp_comp {φ ψ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    (hψdiff : DifferentiableOn ℂ ψ (ball 0 1)) (hψmaps : MapsTo ψ (ball 0 1) (ball 0 1)) :
    compositionOp (φ ∘ ψ) (hφdiff.comp hψdiff hψmaps) (hφmaps.comp hψmaps) =
      (compositionOp ψ hψdiff hψmaps).comp (compositionOp φ hφdiff hφmaps) := by
  ext1 x
  refine ext_diskFunction fun z hz ↦ ?_
  simp [hz, hψmaps hz]

/-- Adjoint action on Szegő reproducing kernels: `C_φ^* k_α = k_{φ(α)}` for every `α ∈ ball 0 1`. -/
@[simp]
theorem adjoint_compositionOp_reproducingKernel {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    (α : ball (0 : ℂ) 1) :
    (compositionOp φ hφdiff hφmaps).adjoint (reproducingKernel α) =
      reproducingKernel ⟨φ α, hφmaps α.property⟩ := by
  rw [eq_reproducingKernel_iff]
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left, inner_reproducingKernel,
    diskFunction_compositionOp hφdiff hφmaps x α.property]

/-- Action of a composition operator on the `n`-th Hardy basis monomial:
`(C_φ e_n)(z) = (φ z)^n`. -/
theorem diskFunction_compositionOp_hardyBasis {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (compositionOp φ hφdiff hφmaps (hardyBasis n)).diskFunction z = (φ z) ^ n := by
  rw [diskFunction_compositionOp hφdiff hφmaps _ hz, diskFunction_hardyBasis]

/-! ### Unitary Rotation Composition Operators -/

private lemma differentiableOn_rotation (ζ : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ζ * z) (ball 0 1) :=
  (differentiable_const ζ |>.mul differentiable_id).differentiableOn

private lemma mapsTo_rotation {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    MapsTo (fun z : ℂ ↦ ζ * z) (ball 0 1) (ball 0 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, norm_mul, hζ, one_mul]
  exact mem_ball_zero_iff.mp hz

/-- Unitary composition operator `C_{ζ ·}` on `HardySpace` for a unit-modulus rotation `‖ζ‖ = 1`,
bundled as a linear isometric equivalence `HardySpace ≃ₗᵢ[ℂ] HardySpace`. -/
def compositionOpRotation (ζ : ℂ) (hζ : ‖ζ‖ = 1) : HardySpace ≃ₗᵢ[ℂ] HardySpace :=
  have hζ' : ‖starRingEnd ℂ ζ‖ = 1 := by simpa [Complex.norm_conj] using hζ
  have hmul : starRingEnd ℂ ζ * ζ = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hζ]; simp
  have hmul' : ζ * starRingEnd ℂ ζ = 1 := by rw [mul_comm]; exact hmul
  have hleft :
      (compositionOp (fun z ↦ starRingEnd ℂ ζ * z) (differentiableOn_rotation _)
        (mapsTo_rotation hζ')).comp
      (compositionOp (fun z ↦ ζ * z) (differentiableOn_rotation _) (mapsTo_rotation hζ)) =
      ContinuousLinearMap.id ℂ HardySpace := by
    rw [← compositionOp_comp]
    refine (compositionOp_congr _ _ differentiableOn_id (mapsTo_id _) fun z _ ↦ ?_).trans
      compositionOp_id
    simp [Function.comp_apply, ← mul_assoc, hmul']
  have hright :
      (compositionOp (fun z ↦ ζ * z) (differentiableOn_rotation _) (mapsTo_rotation hζ)).comp
      (compositionOp (fun z ↦ starRingEnd ℂ ζ * z) (differentiableOn_rotation _)
        (mapsTo_rotation hζ')) =
      ContinuousLinearMap.id ℂ HardySpace := by
    rw [← compositionOp_comp]
    refine (compositionOp_congr _ _ differentiableOn_id (mapsTo_id _) fun z _ ↦ ?_).trans
      compositionOp_id
    simp [Function.comp_apply, ← mul_assoc, hmul]
  have hnorm_le : ∀ (ω : ℂ) (hω : ‖ω‖ = 1) (x : HardySpace),
      ‖compositionOp (fun z ↦ ω * z) (differentiableOn_rotation ω) (mapsTo_rotation hω) x‖ ≤ ‖x‖ :=
    fun ω hω x ↦ by
      have h1 := (compositionOp (fun z ↦ ω * z) (differentiableOn_rotation ω)
        (mapsTo_rotation hω)).le_opNorm x
      have h2 := norm_compositionOp_le (differentiableOn_rotation ω) (mapsTo_rotation hω)
      simp only [mul_zero, norm_zero, add_zero, sub_zero, div_one, Real.sqrt_one] at h2
      exact h1.trans (by simpa using mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
  { toLinearEquiv :=
      { toFun := compositionOp (fun z ↦ ζ * z) (differentiableOn_rotation ζ) (mapsTo_rotation hζ)
        invFun := compositionOp (fun z ↦ starRingEnd ℂ ζ * z) (differentiableOn_rotation _)
          (mapsTo_rotation hζ')
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := fun x ↦ by
          have := DFunLike.congr_fun hleft x
          simpa using this
        right_inv := fun x ↦ by
          have := DFunLike.congr_fun hright x
          simpa using this }
    norm_map' := fun x ↦ le_antisymm (hnorm_le ζ hζ x) <| by
      have h := hnorm_le (starRingEnd ℂ ζ) hζ'
        (compositionOp (fun z ↦ ζ * z) (differentiableOn_rotation ζ) (mapsTo_rotation hζ) x)
      have hl := DFunLike.congr_fun hleft x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hl
      change ‖x‖ ≤ ‖compositionOp (fun z ↦ ζ * z) (differentiableOn_rotation ζ)
        (mapsTo_rotation hζ) x‖
      rwa [hl] at h }

/-- The underlying continuous linear map of `compositionOpRotation ζ hζ` is the composition
operator `C_{ζ ·}` for any differentiability and self-map proofs of `z ↦ ζ * z`. -/
theorem toContinuousLinearMap_compositionOpRotation (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ ζ * z) (ball 0 1))
    (hmaps : MapsTo (fun z : ℂ ↦ ζ * z) (ball 0 1) (ball 0 1)) :
    (compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace) =
      compositionOp (fun z ↦ ζ * z) hdiff hmaps := by
  ext1 x
  rfl

/-- The inverse of `compositionOpRotation ζ hζ` is `compositionOpRotation (conj ζ)`. -/
@[simp]
theorem symm_compositionOpRotation (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    (compositionOpRotation ζ hζ).symm =
      compositionOpRotation (starRingEnd ℂ ζ) (by simpa [Complex.norm_conj] using hζ) := by
  ext1 x
  rfl

/-- The Hilbert-space adjoint of `compositionOpRotation ζ hζ` is the conjugate rotation
`compositionOpRotation (conj ζ)`. -/
theorem adjoint_compositionOpRotation (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    (compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace).adjoint =
      (compositionOpRotation (starRingEnd ℂ ζ)
        (by simpa [Complex.norm_conj] using hζ) : HardySpace →L[ℂ] HardySpace) := by
  ext1 x
  exact ext_inner_right ℂ fun y ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hU := (compositionOpRotation ζ hζ).inner_map_map
      ((compositionOpRotation ζ hζ).symm x) y
    rw [LinearIsometryEquiv.apply_symm_apply, symm_compositionOpRotation] at hU
    exact hU

/-- `compositionOpRotation ζ hζ` sends the Szegő kernel `k_α` to `k_{conj(ζ) * α}`. -/
@[simp]
theorem compositionOpRotation_reproducingKernel (ζ : ℂ) (hζ : ‖ζ‖ = 1) (α : ball (0 : ℂ) 1) :
    compositionOpRotation ζ hζ (reproducingKernel α) =
      reproducingKernel ⟨starRingEnd ℂ ζ * α, by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hζ, one_mul]
        exact mem_ball_zero_iff.mp α.property⟩ := by
  have hζ' : ‖starRingEnd ℂ ζ‖ = 1 := by simpa [Complex.norm_conj] using hζ
  have h1 : (compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace) =
      (compositionOp (fun z ↦ starRingEnd ℂ ζ * z) (differentiableOn_rotation _)
        (mapsTo_rotation hζ')).adjoint := by
    rw [← toContinuousLinearMap_compositionOpRotation (starRingEnd ℂ ζ) hζ'
        (differentiableOn_rotation _) (mapsTo_rotation hζ'),
      adjoint_compositionOpRotation (starRingEnd ℂ ζ) hζ']
    ext1 x
    refine ext_diskFunction fun z hz ↦ ?_
    rw [toContinuousLinearMap_compositionOpRotation ζ hζ (differentiableOn_rotation _)
        (mapsTo_rotation hζ),
      toContinuousLinearMap_compositionOpRotation (starRingEnd ℂ (starRingEnd ℂ ζ))
        (by simpa [Complex.norm_conj] using hζ)
        (differentiableOn_rotation _) (mapsTo_rotation (by simpa [Complex.norm_conj] using hζ)),
      diskFunction_compositionOp _ _ _ hz, diskFunction_compositionOp _ _ _ hz]
    simp
  change (compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace) (reproducingKernel α) = _
  rw [h1, adjoint_compositionOp_reproducingKernel]

/-- `compositionOpRotation ζ hζ` sends the normalized Szegő kernel `k̂_α` to `k̂_{conj(ζ) * α}`. -/
@[simp↓]
theorem compositionOpRotation_normalize_reproducingKernel (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (α : ball (0 : ℂ) 1) :
    compositionOpRotation ζ hζ (NormedSpace.normalize (reproducingKernel α)) =
      NormedSpace.normalize (reproducingKernel ⟨starRingEnd ℂ ζ * α, by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hζ, one_mul]
        exact mem_ball_zero_iff.mp α.property⟩) := by
  rw [normalize_reproducingKernel, normalize_reproducingKernel, map_smul,
    compositionOpRotation_reproducingKernel]
  have hnorm : ‖starRingEnd ℂ ζ * (α : ℂ)‖ = ‖(α : ℂ)‖ := by
    rw [norm_mul, Complex.norm_conj, hζ, one_mul]
  simp only [hnorm]

end LittlewoodSubordination

/-! ### Berezin Transform, Berezin Range, and Berezin Radius -/

section Berezin

/-- The **Berezin transform** (or Berezin symbol) of a bounded linear operator
`T : HardySpace →L[ℂ] HardySpace`, defined at `α ∈ Metric.ball (0 : ℂ) 1` as
`⟪k̂_α, T k̂_α⟫_ℂ` where `k̂_α = NormedSpace.normalize (reproducingKernel α)`, and `0` outside
the open unit disk. -/
def berezinTransform (T : HardySpace →L[ℂ] HardySpace) (α : ℂ) : ℂ :=
  by
    classical
    exact if h : α ∈ ball (0 : ℂ) 1 then
      ⟪NormedSpace.normalize (reproducingKernel ⟨α, h⟩),
        T (NormedSpace.normalize (reproducingKernel ⟨α, h⟩))⟫_ℂ
    else 0

/-- Definitional formula for `TauCeti.HardySpace.berezinTransform`. -/
theorem berezinTransform_def (T : HardySpace →L[ℂ] HardySpace) (α : ℂ) :
    berezinTransform T α =
      by
        classical
        exact if h : α ∈ ball (0 : ℂ) 1 then
          ⟪NormedSpace.normalize (reproducingKernel ⟨α, h⟩),
            T (NormedSpace.normalize (reproducingKernel ⟨α, h⟩))⟫_ℂ
        else 0 := by
  rw [berezinTransform]

/-- Evaluation of the Berezin transform inside `Metric.ball 0 1`. -/
@[simp, grind =]
theorem berezinTransform_apply_of_mem_ball (T : HardySpace →L[ℂ] HardySpace)
    {α : ℂ} (hα : α ∈ ball (0 : ℂ) 1) :
    berezinTransform T α =
      ⟪NormedSpace.normalize (reproducingKernel ⟨α, hα⟩),
        T (NormedSpace.normalize (reproducingKernel ⟨α, hα⟩))⟫_ℂ := by
  classical
  rw [berezinTransform, dite_eq_left hα]

/-- Evaluation of the Berezin transform outside `Metric.ball 0 1`. -/
@[simp]
theorem berezinTransform_apply_of_notMem_ball (T : HardySpace →L[ℂ] HardySpace)
    {α : ℂ} (hα : α ∉ ball (0 : ℂ) 1) :
    berezinTransform T α = 0 := by
  classical
  rw [berezinTransform, dite_eq_right hα]

/-- The **Berezin range** `Ber(T)` of `T : HardySpace →L[ℂ] HardySpace`: the set of values of its
Berezin transform over the open unit disk `Metric.ball 0 1`. -/
def berezinRange (T : HardySpace →L[ℂ] HardySpace) : Set ℂ :=
  Set.range fun α : ball (0 : ℂ) 1 ↦ berezinTransform T α

/-- Definitional formula for `TauCeti.HardySpace.berezinRange`. -/
theorem berezinRange_def (T : HardySpace →L[ℂ] HardySpace) :
    berezinRange T = Set.range fun α : ball (0 : ℂ) 1 ↦ berezinTransform T α := by
  rw [berezinRange]

/-- Membership characterization of `TauCeti.HardySpace.berezinRange`. -/
@[simp, grind =]
theorem mem_berezinRange_iff {T : HardySpace →L[ℂ] HardySpace} {z : ℂ} :
    z ∈ berezinRange T ↔ ∃ α ∈ ball (0 : ℂ) 1, berezinTransform T α = z := by
  rw [berezinRange_def, Set.mem_range]
  exact ⟨fun ⟨α, hα⟩ ↦ ⟨α.val, α.property, hα⟩, fun ⟨α, hα, hz⟩ ↦ ⟨⟨α, hα⟩, hz⟩⟩

/-- The **Berezin radius** `ber(T)` of `T : HardySpace →L[ℂ] HardySpace`: the supremum of
`‖z‖` over `z ∈ berezinRange T`. -/
def berezinRadius (T : HardySpace →L[ℂ] HardySpace) : ℝ :=
  sSup (norm '' berezinRange T)

/-- Definitional formula for `TauCeti.HardySpace.berezinRadius`. -/
theorem berezinRadius_def (T : HardySpace →L[ℂ] HardySpace) :
    berezinRadius T = sSup (norm '' berezinRange T) := by
  rw [berezinRadius]

/-- The Berezin range of any bounded operator is nonempty (it contains `berezinTransform T 0`). -/
theorem berezinRange_nonempty (T : HardySpace →L[ℂ] HardySpace) :
    (berezinRange T).Nonempty :=
  ⟨berezinTransform T 0, mem_berezinRange_iff.mpr ⟨0, mem_ball_self one_pos, rfl⟩⟩

/-- The Berezin range of `T` is contained in its numerical range `T.numericalRange`. -/
theorem berezinRange_subset_numericalRange (T : HardySpace →L[ℂ] HardySpace) :
    berezinRange T ⊆ T.numericalRange := by
  intro z hz
  obtain ⟨α, hα, rfl⟩ := mem_berezinRange_iff.mp hz
  rw [berezinTransform_apply_of_mem_ball T hα]
  exact T.inner_apply_self_mem_numericalRange
    (norm_normalize_reproducingKernel ⟨α, hα⟩)

/-- The Berezin range of every bounded operator on `HardySpace` is metrically bounded. -/
theorem isBounded_berezinRange (T : HardySpace →L[ℂ] HardySpace) :
    Bornology.IsBounded (berezinRange T) :=
  T.isBounded_numericalRange.subset (berezinRange_subset_numericalRange T)

/-- The set of norms of elements of `berezinRange T` is bounded above. -/
theorem bddAbove_norm_image_berezinRange (T : HardySpace →L[ℂ] HardySpace) :
    BddAbove (norm '' berezinRange T) :=
  T.bddAbove_norm_image_numericalRange.mono
    (Set.image_mono (berezinRange_subset_numericalRange T))

/-- The Berezin radius is nonnegative. -/
theorem berezinRadius_nonneg (T : HardySpace →L[ℂ] HardySpace) : 0 ≤ berezinRadius T :=
  Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg z)

/-- Every value of the Berezin transform on `ball 0 1` has norm at most `berezinRadius T`. -/
theorem norm_berezinTransform_le_berezinRadius (T : HardySpace →L[ℂ] HardySpace)
    {α : ℂ} (hα : α ∈ ball (0 : ℂ) 1) :
    ‖berezinTransform T α‖ ≤ berezinRadius T :=
  le_csSup (bddAbove_norm_image_berezinRange T)
    ⟨berezinTransform T α, mem_berezinRange_iff.mpr ⟨α, hα, rfl⟩, rfl⟩

/-- The Berezin radius is bounded above by the numerical radius: `ber(T) ≤ w(T)`. -/
theorem berezinRadius_le_numericalRadius (T : HardySpace →L[ℂ] HardySpace) :
    berezinRadius T ≤ T.numericalRadius :=
  csSup_le_csSup T.bddAbove_norm_image_numericalRange
    ((berezinRange_nonempty T).image norm)
    (Set.image_mono (berezinRange_subset_numericalRange T))

/-- The Berezin radius is bounded above by the operator norm: `ber(T) ≤ ‖T‖`. -/
theorem berezinRadius_le_opNorm (T : HardySpace →L[ℂ] HardySpace) :
    berezinRadius T ≤ ‖T‖ :=
  (berezinRadius_le_numericalRadius T).trans T.numericalRadius_le_opNorm

/-- Rotational unitary conjugation preserves the Berezin range:
`Ber(C_ζ T C_ζ^*) = Ber(T)` for every `‖ζ‖ = 1`. -/
theorem berezinRange_unitary_conj (T : HardySpace →L[ℂ] HardySpace) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    berezinRange
      ((compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace) ∘L T ∘L
        (compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace).adjoint) =
      berezinRange T := by
  have hζ' : ‖starRingEnd ℂ ζ‖ = 1 := by simpa [Complex.norm_conj] using hζ
  have hmul : ζ * starRingEnd ℂ ζ = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hζ]; simp
  have heval : ∀ {α : ℂ} (hα : α ∈ ball (0 : ℂ) 1),
      berezinTransform
        ((compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace) ∘L T ∘L
          (compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace).adjoint) α =
        berezinTransform T (ζ * α) := fun {α} hα ↦ by
    have hζα : ζ * α ∈ ball (0 : ℂ) 1 := mapsTo_rotation hζ hα
    rw [berezinTransform_apply_of_mem_ball _ hα, berezinTransform_apply_of_mem_ball _ hζα,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, adjoint_compositionOpRotation]
    have hrot : (compositionOpRotation (starRingEnd ℂ ζ) hζ' : HardySpace →L[ℂ] HardySpace)
        (NormedSpace.normalize (reproducingKernel ⟨α, hα⟩)) =
        NormedSpace.normalize (reproducingKernel ⟨ζ * α, hζα⟩) := by
      simpa only [LinearIsometryEquiv.coe_coe'', RingHomCompTriple.comp_apply,
        RingHom.id_apply] using
        compositionOpRotation_normalize_reproducingKernel (starRingEnd ℂ ζ) hζ' ⟨α, hα⟩
    rw [hrot]
  ext z
  simp only [mem_berezinRange_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact ⟨ζ * α, mapsTo_rotation hζ hα, (heval hα).symm⟩
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨starRingEnd ℂ ζ * β, mapsTo_rotation hζ' hβ, ?_⟩
    rw [heval (mapsTo_rotation hζ' hβ), ← mul_assoc, hmul, one_mul]

/-- Continuity of the Szegő reproducing kernel map `α ↦ reproducingKernel α` on `ball 0 1`. -/
private lemma continuous_reproducingKernel :
    Continuous (fun α : ball (0 : ℂ) 1 ↦ reproducingKernel α) := by
  rw [Metric.continuous_iff]
  intro α ε hε
  -- For `β` near `α`, `‖k_β - k_α‖^2` expands into a continuous rational function of `β`.
  have hval : ∀ β : ball (0 : ℂ) 1,
      ‖reproducingKernel β - reproducingKernel α‖ ^ 2 =
        ((1 - starRingEnd ℂ (β : ℂ) * (β : ℂ))⁻¹ -
         (1 - starRingEnd ℂ (β : ℂ) * (α : ℂ))⁻¹ -
         (1 - starRingEnd ℂ (α : ℂ) * (β : ℂ))⁻¹ +
         (1 - starRingEnd ℂ (α : ℂ) * (α : ℂ))⁻¹).re := fun β ↦ by
    have hβ : ‖(β : ℂ)‖ < 1 := mem_ball_zero_iff.mp β.property
    have hα : ‖(α : ℂ)‖ < 1 := mem_ball_zero_iff.mp α.property
    have hsq : (‖reproducingKernel β - reproducingKernel α‖ ^ 2 : ℝ) =
        (⟪reproducingKernel β - reproducingKernel α,
          reproducingKernel β - reproducingKernel α⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [hsq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_reproducingKernel, inner_reproducingKernel,
      inner_reproducingKernel, inner_reproducingKernel,
      diskFunction_reproducingKernel β hβ, diskFunction_reproducingKernel β hα,
      diskFunction_reproducingKernel α hβ, diskFunction_reproducingKernel α hα]
    congr 1; ring
  let g : ball (0 : ℂ) 1 → ℝ := fun β ↦
    ((1 - starRingEnd ℂ (β : ℂ) * (β : ℂ))⁻¹ -
     (1 - starRingEnd ℂ (β : ℂ) * (α : ℂ))⁻¹ -
     (1 - starRingEnd ℂ (α : ℂ) * (β : ℂ))⁻¹ +
     (1 - starRingEnd ℂ (α : ℂ) * (α : ℂ))⁻¹).re
  have hne : ∀ (u v : ball (0 : ℂ) 1), 1 - starRingEnd ℂ (u : ℂ) * (v : ℂ) ≠ 0 := fun u v ↦ by
    have hu : ‖(u : ℂ)‖ < 1 := mem_ball_zero_iff.mp u.property
    have hv : ‖(v : ℂ)‖ < 1 := mem_ball_zero_iff.mp v.property
    have hmul : ‖starRingEnd ℂ (u : ℂ) * (v : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg (u : ℂ), norm_nonneg (v : ℂ)]
    exact (isUnit_one_sub_of_norm_lt_one hmul).ne_zero
  have hg_cont : Continuous g := by
    dsimp only [g]
    refine Complex.continuous_re.comp ?_
    refine (((Continuous.inv₀ (by fun_prop) (fun β ↦ hne β β)).sub
      (Continuous.inv₀ (by fun_prop) (fun β ↦ hne β α))).sub
      (Continuous.inv₀ (by fun_prop) (fun β ↦ hne α β))).add continuous_const
  have hgα : g α = 0 := by simp [g]
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun β hβ ↦ ?_⟩
  have h1 := hδg hβ
  have hgβ : g β = ‖reproducingKernel β - reproducingKernel α‖ ^ 2 := (hval β).symm
  rw [hgα, Real.dist_eq, sub_zero, hgβ, abs_of_nonneg (sq_nonneg _)] at h1
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h1

/-- Continuity of the Berezin transform `berezinTransform T` on the open unit disk `ball 0 1`. -/
theorem continuousOn_berezinTransform (T : HardySpace →L[ℂ] HardySpace) :
    ContinuousOn (berezinTransform T) (ball 0 1) := by
  have hnorm_cont : Continuous (fun α : ball (0 : ℂ) 1 ↦
      NormedSpace.normalize (reproducingKernel α)) := by
    have hfun : (fun α : ball (0 : ℂ) 1 ↦ NormedSpace.normalize (reproducingKernel α)) =
        fun α : ball (0 : ℂ) 1 ↦ (√(1 - ‖(α : ℂ)‖ ^ 2) : ℂ) • reproducingKernel α :=
      funext fun α ↦ normalize_reproducingKernel α
    rw [hfun]
    exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_subtypeVal.norm.pow 2)))).smul
      continuous_reproducingKernel
  have hsub_cont : Continuous (fun α : ball (0 : ℂ) 1 ↦ berezinTransform T α) := by
    have hfun : (fun α : ball (0 : ℂ) 1 ↦ berezinTransform T α) =
        fun α : ball (0 : ℂ) 1 ↦
          ⟪NormedSpace.normalize (reproducingKernel α),
            T (NormedSpace.normalize (reproducingKernel α))⟫_ℂ :=
      funext fun α ↦ berezinTransform_apply_of_mem_ball T α.property
    rw [hfun]
    exact Continuous.inner hnorm_cont (T.continuous.comp hnorm_cont)
  exact continuousOn_iff_continuous_domRestrict.mpr hsub_cont

/-- Connectedness of the Berezin range `berezinRange T` of any bounded operator on `HardySpace`. -/
theorem isConnected_berezinRange (T : HardySpace →L[ℂ] HardySpace) :
    IsConnected (berezinRange T) := by
  have hball_conn : IsConnected (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.mpr one_pos)
  have hrange : berezinRange T = berezinTransform T '' ball (0 : ℂ) 1 := by
    ext z; simp [mem_berezinRange_iff]
  rw [hrange]
  exact hball_conn.image _ (continuousOn_berezinTransform T)

/-! ### Berezin Transform and Berezin Range of Composition Operators -/

/-- **Explicit Berezin transform formula for composition operators**: for every holomorphic
self-map `φ` of `ball 0 1` and every `α ∈ ball 0 1`,
`berezinTransform (compositionOp φ hφdiff hφmaps) α = (1 - ‖α‖ ^ 2) / (1 - conj α * φ α)`. -/
theorem berezinTransform_compositionOp {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {α : ℂ} (hα : α ∈ ball (0 : ℂ) 1) :
    berezinTransform (compositionOp φ hφdiff hφmaps) α =
      ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ α * φ α) := by
  have hα_norm : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
  have hpos : 0 < 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
  have hφ_norm : ‖φ α‖ < 1 := mem_ball_zero_iff.mp (hφmaps hα)
  rw [berezinTransform_apply_of_mem_ball _ hα, inner_normalize_reproducingKernel,
    diskFunction_compositionOp hφdiff hφmaps _ hα,
    diskFunction_normalize_reproducingKernel ⟨α, hα⟩ hφ_norm,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, div_eq_mul_inv]

/-- Strict positivity of the real part of the Berezin transform of every composition operator:
`0 < (berezinTransform (compositionOp φ hφdiff hφmaps) α).re` for all `α ∈ ball 0 1`. -/
theorem re_berezinTransform_compositionOp_pos {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {α : ℂ} (hα : α ∈ ball (0 : ℂ) 1) :
    0 < (berezinTransform (compositionOp φ hφdiff hφmaps) α).re := by
  have hα_norm : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
  have hφ_norm : ‖φ α‖ < 1 := mem_ball_zero_iff.mp (hφmaps hα)
  have h1α : 0 < 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
  have hprod : ‖starRingEnd ℂ α * φ α‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg α, norm_nonneg (φ α)]
  have hden_re : 0 < (1 - starRingEnd ℂ α * φ α).re := by
    have hle := (re_le_norm (starRingEnd ℂ α * φ α)).trans_lt hprod
    simp only [sub_re, one_re]; linarith
  have hden_ne : 1 - starRingEnd ℂ α * φ α ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one hprod).ne_zero
  rw [berezinTransform_compositionOp hφdiff hφmaps hα, div_eq_mul_inv, re_ofReal_mul, inv_re]
  exact mul_pos h1α (div_pos hden_re (normSq_pos.mpr hden_ne))

/-- Zero never belongs to the Berezin range of a composition operator on `H²`. -/
theorem zero_notMem_berezinRange_compositionOp {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    (0 : ℂ) ∉ berezinRange (compositionOp φ hφdiff hφmaps) := by
  intro h0
  obtain ⟨α, hα, hα0⟩ := mem_berezinRange_iff.mp h0
  have hpos := re_berezinTransform_compositionOp_pos hφdiff hφmaps hα
  rw [hα0, zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- The Berezin range of every composition operator on `H²` is connected. -/
theorem isConnected_berezinRange_compositionOp {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    IsConnected (berezinRange (compositionOp φ hφdiff hφmaps)) :=
  isConnected_berezinRange _

/-- The Berezin range of every composition operator on `H²` is metrically bounded. -/
theorem isBounded_berezinRange_compositionOp {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    Bornology.IsBounded (berezinRange (compositionOp φ hφdiff hφmaps)) :=
  isBounded_berezinRange _

/-- `1` always belongs to the Berezin range of a composition operator (attained at `α = 0`). -/
theorem one_mem_berezinRange_compositionOp {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    (1 : ℂ) ∈ berezinRange (compositionOp φ hφdiff hφmaps) := by
  refine mem_berezinRange_iff.mpr ⟨0, mem_ball_self one_pos, ?_⟩
  rw [berezinTransform_compositionOp hφdiff hφmaps (mem_ball_self one_pos)]
  simp

/-- The Berezin radius of every composition operator on `H²` is at least `1`. -/
theorem one_le_berezinRadius_compositionOp {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    1 ≤ berezinRadius (compositionOp φ hφdiff hφmaps) := by
  have h1 := norm_berezinTransform_le_berezinRadius (compositionOp φ hφdiff hφmaps)
    (mem_ball_self one_pos)
  rw [berezinTransform_compositionOp hφdiff hφmaps (mem_ball_self one_pos)] at h1
  simpa using h1

/-- The Berezin range of the identity operator on `HardySpace` is `{1}`. -/
@[simp]
theorem berezinRange_id :
    berezinRange (ContinuousLinearMap.id ℂ HardySpace) = {1} := by
  refine Set.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨berezinRange_nonempty _, fun z hz ↦ ?_⟩
  obtain ⟨α, hα, rfl⟩ := mem_berezinRange_iff.mp hz
  rw [berezinTransform_apply_of_mem_ball _ hα, ContinuousLinearMap.id_apply,
    inner_self_eq_norm_sq_to_K, norm_normalize_reproducingKernel]
  simp

/-- The Berezin range of the identity composition operator `C_id` is `{1}`. -/
theorem berezinRange_compositionOp_id :
    berezinRange (compositionOp id differentiableOn_id (mapsTo_id (ball 0 1))) = {1} := by
  rw [compositionOp_id, berezinRange_id]

/-- Separation witness: the Berezin range of the constant-zero composition operator `C_0` is the
half-open real segment `(0, 1]` embedded in `ℂ`. -/
theorem berezinRange_compositionOp_zero :
    berezinRange (compositionOp (fun _ ↦ (0 : ℂ)) (differentiableOn_const 0)
      (fun _ _ ↦ mem_ball_self one_pos)) =
      ((↑) : ℝ → ℂ) '' Set.Ioc (0 : ℝ) 1 := by
  set hmaps : MapsTo (fun _ : ℂ ↦ (0 : ℂ)) (ball 0 1) (ball 0 1) :=
    fun _ _ ↦ mem_ball_self one_pos
  ext z
  simp only [mem_berezinRange_iff, Set.mem_image, Set.mem_Ioc]
  constructor
  · rintro ⟨α, hα, rfl⟩
    rw [berezinTransform_compositionOp (differentiableOn_const 0) hmaps hα]
    simp only [mul_zero, sub_zero, div_one]
    have hα_norm : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
    exact ⟨1 - ‖α‖ ^ 2, ⟨by nlinarith [norm_nonneg α], by nlinarith [norm_nonneg α]⟩, rfl⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hsub : 0 ≤ 1 - t := by linarith
    have hmem : ((√(1 - t) : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_lt' one_pos]
      linarith
    refine ⟨((√(1 - t) : ℝ) : ℂ), hmem, ?_⟩
    rw [berezinTransform_compositionOp (differentiableOn_const 0) hmaps hmem]
    simp only [mul_zero, sub_zero, div_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hsub, sub_sub_cancel]

/-- Non-vacuity and separation witness: `HardySpace` is nontrivial and `C_0` and `C_id` have
distinct Berezin ranges (`1 / 2 ∈ Ber(C_0)` while `1 / 2 ∉ Ber(C_id)`). -/
theorem exists_berezinRange_compositionOp_ne :
    Nontrivial HardySpace ∧
      berezinRange (compositionOp (fun _ ↦ (0 : ℂ)) (differentiableOn_const 0)
        (fun _ _ ↦ mem_ball_self one_pos)) ≠
      berezinRange (compositionOp id differentiableOn_id (mapsTo_id (ball 0 1))) := by
  refine ⟨⟨⟨hardyBasis 0, 0, fun h ↦ by
    have h1 := hardyBasis.orthonormal.1 0
    rw [h, norm_zero] at h1
    exact zero_ne_one h1⟩⟩, fun heq ↦ ?_⟩
  rw [berezinRange_compositionOp_zero, berezinRange_compositionOp_id] at heq
  have hmem : ((1 / 2 : ℝ) : ℂ) ∈ ((↑) : ℝ → ℂ) '' Set.Ioc (0 : ℝ) 1 :=
    ⟨1 / 2, by constructor <;> norm_num, rfl⟩
  rw [heq, Set.mem_singleton_iff] at hmem
  have hre := congrArg Complex.re hmem
  norm_num at hre

end Berezin

end TauCeti.HardySpace

end
