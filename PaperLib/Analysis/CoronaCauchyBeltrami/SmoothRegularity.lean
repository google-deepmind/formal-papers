module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPrincipal

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Complex.Pompeiu.Holder.Gain
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Cauchy
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Morrey
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# `C¹` Regularity of the Principal Beltrami Map for Smooth Compactly Supported Coefficients

This module proves that when the Beltrami coefficient `μ : ℂ → ℂ` is smooth and compactly
supported with `‖μ‖_∞ ≤ k` and `k * ‖B_p‖ < 1` (`p > 2`), the principal Beltrami map
`f = principalBeltramiMap ...` is globally `C¹`, satisfies the Beltrami equation pointwise
everywhere on `ℂ`, and has nonnegative real Jacobian determinant `(fderiv ℝ f z).det =
complexJacobian f z = (1 - ‖μ z‖ ^ 2) * ‖planarWirtingerDeriv f z‖ ^ 2 ≥ 0` everywhere.

The argument proceeds in four steps:
1. Translation equivariance of the `L^p` Beurling operator `TauCeti.beurlingLp`.
2. Strong `L^p` convergence of difference quotients of `beltramiSourceLp` via the stability
   estimate `norm_le_of_sub_mulBeltrami_beurling`.
3. Identification of weak derivatives (`HasWeakFDerivOn`) and Sobolev Morrey embedding
   (`W1p.exists_holderWith_ae_eq_value`), producing a globally `α`-Hölder compactly supported
   representative `hReg =ᵐ beltramiSource`.
4. Schauder / Cauchy Hölder gain
   (`TauCeti.exists_contDiffOn_holderOnWith_fderiv_pi_inv_smul_integral_sub_inv_smul`),
   yielding global `ContDiff ℝ 1` regularity and pointwise Beltrami / Jacobian identities.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal ContDiff Distributions BoundedContinuousFunction Convolution

namespace Complex

/-! ### Step 0: Real Jacobian determinant equals `complexJacobian` -/

/-- For any real-linear endomorphism `L : ℂ →L[ℝ] ℂ`, its real determinant equals
`‖∂ L‖² - ‖∂̄ L‖²`. -/
theorem det_clm_eq_norm_wirtinger_sub_norm_conjWirtinger (L : ℂ →L[ℝ] ℂ) :
    L.det = ‖((2 : ℂ)⁻¹ * (L 1 - I * L I))‖ ^ 2 - ‖((2 : ℂ)⁻¹ * (L 1 + I * L I))‖ ^ 2 := by
  have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap =
      !![(L 1).re, (L I).re; (L 1).im, (L I).im] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  have hdet : L.det = (L 1).re * (L I).im - (L 1).im * (L I).re := by
    change LinearMap.det L.toLinearMap = _
    rw [← LinearMap.det_toMatrix Complex.basisOneI, hmat, Matrix.det_fin_two_of]
    ring
  rw [hdet, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, mul_re, mul_im, sub_re, sub_im, add_re, add_im,
    I_re, I_im, inv_re, inv_im, re_ofNat, im_ofNat]
  ring

/-- At any point `z`, `(fderiv ℝ f z).det = complexJacobian f z`. -/
theorem det_fderiv_eq_complexJacobian_smooth (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det = complexJacobian f z := by
  rw [det_clm_eq_norm_wirtinger_sub_norm_conjWirtinger, complexJacobian_apply,
    planarWirtingerDeriv_eq_fderiv f z, planarWirtingerDerivBar_eq_fderiv f z]

/-! ### Step 1: Translation equivariance of `TauCeti.beurlingLp` -/

private theorem cauchyTransform_comp_add_right {φ : ℂ → ℂ} (a w : ℂ) :
    TauCeti.cauchyTransform (fun z ↦ φ (z + a)) w = TauCeti.cauchyTransform φ (w + a) := by
  rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply]
  congr 1
  rw [← integral_add_right_eq_self (μ := (volume : Measure ℂ))
    (fun z : ℂ ↦ ((w + a) - z)⁻¹ • φ z) a]
  congr 1
  ext z
  rw [add_sub_add_right_eq_sub]

private theorem beurlingLp_translateLp_of_smooth {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ⊤) (a : ℂ) {φ : ℂ → ℂ} (hφc : HasCompactSupport φ)
    (hφs : ContDiff ℝ ∞ φ) :
    TauCeti.beurlingLp (F := ℂ) p hp hp_top
        (Measure.translateLp volume p a
          ((hφs.continuous.memLp_of_hasCompactSupport hφc).toLp φ)) =
      Measure.translateLp volume p a
        (TauCeti.beurlingLp (F := ℂ) p hp hp_top
          ((hφs.continuous.memLp_of_hasCompactSupport hφc).toLp φ)) := by
  let φa : ℂ → ℂ := fun z ↦ φ (z + a)
  have hφac : HasCompactSupport φa := hφc.comp_homeomorph (Homeomorph.addRight a)
  have hφas : ContDiff ℝ ∞ φa := hφs.comp (contDiff_id.add contDiff_const)
  have hmem : MemLp φ p volume := hφs.continuous.memLp_of_hasCompactSupport hφc
  have hmema : MemLp φa p volume := hφas.continuous.memLp_of_hasCompactSupport hφac
  have htr_eq : Measure.translateLp volume p a (hmem.toLp φ) = hmema.toLp φa := by
    apply Lp.ext
    filter_upwards [Measure.coeFn_translateLp a (hmem.toLp φ),
      (measurePreserving_add_right (volume : Measure ℂ) a).quasiMeasurePreserving.ae_eq_comp
        hmem.coeFn_toLp, hmema.coeFn_toLp] with z h1 h2 h3
    rw [h1, h2, h3]
    rfl
  have hwirt (w : ℂ) :
      TauCeti.wirtingerDeriv (TauCeti.cauchyTransform φa) w 1 =
        TauCeti.wirtingerDeriv (TauCeti.cauchyTransform φ) (w + a) 1 := by
    have hcomp : TauCeti.cauchyTransform φa = fun u ↦ TauCeti.cauchyTransform φ (u + a) :=
      funext (cauchyTransform_comp_add_right a)
    have hdiff : DifferentiableAt ℝ (TauCeti.cauchyTransform φ) (w + a) :=
      (hφc.contDiff_cauchyTransform hφs).differentiable (by simp) (w + a)
    have hfd : fderiv ℝ (TauCeti.cauchyTransform φa) w =
        fderiv ℝ (TauCeti.cauchyTransform φ) (w + a) := by
      rw [hcomp]
      have h1 := hdiff.hasFDerivAt.comp w ((hasFDerivAt_id w).add_const a)
      change fderiv ℝ (TauCeti.cauchyTransform φ ∘ fun x ↦ x + a) w = _
      simpa using h1.fderiv
    simp only [TauCeti.wirtingerDeriv_apply, hfd]
  rw [htr_eq]
  apply Lp.ext
  have h1 := hφac.wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp hφas hp hp_top
  have h2 := (measurePreserving_add_right (volume : Measure ℂ) a).quasiMeasurePreserving.ae_eq_comp
    (hφc.wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp hφs hp hp_top)
  have h3 := Measure.coeFn_translateLp a (TauCeti.beurlingLp (F := ℂ) p hp hp_top (hmem.toLp φ))
  filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
  rw [← hw1, hwirt w, hw3, Function.comp_apply]
  exact hw2

/-- The `L^p` Beurling operator commutes with translations on `L^p(ℂ)`. -/
private theorem beurlingLp_translateLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (a : ℂ) (g : Lp ℂ p (volume : Measure ℂ)) :
    TauCeti.beurlingLp (F := ℂ) p hp hp_top (Measure.translateLp volume p a g) =
      Measure.translateLp volume p a (TauCeti.beurlingLp (F := ℂ) p hp hp_top g) := by
  set B := TauCeti.beurlingLp (F := ℂ) p hp hp_top
  set τ := Measure.translateLp (F := ℂ) (volume : Measure ℂ) p a
  suffices hnorm : ‖B (τ g) - τ (B g)‖ = 0 from sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hCpos : 0 < 2 * ‖B‖ + 1 := by positivity
  set δ : ℝ := ε / (2 * ‖B‖ + 1)
  have hδ : 0 < δ := div_pos hε hCpos
  have hδ2 : (ENNReal.ofReal (δ / 2) : ℝ≥0∞) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le.mpr (half_pos hδ)]
  obtain ⟨ψ, hψc, hψ_dist, hψ_cont, hψ_mem⟩ :=
    (Lp.memLp g).exists_hasCompactSupport_eLpNorm_sub_le hp_top hδ2
  let ρ : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking one_pos
  let φn (n : ℕ) : ℂ → ℂ := (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
  have hφn_tend : Tendsto (fun n ↦ eLpNorm (φn n - ψ) p volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub hp_top
      (ContDiffBump.tendsto_rOut_shrinking one_pos) hψ_mem
  have hφn_ev : ∀ᶠ n in atTop, eLpNorm (φn n - ψ) p volume < ENNReal.ofReal (δ / 2) :=
    hφn_tend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ)))
  obtain ⟨n, hn⟩ := hφn_ev.exists
  have hφs : ContDiff ℝ ∞ (φn n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
      (hψ_mem.locallyIntegrable Fact.out)
  have hφc : HasCompactSupport (φn n) :=
    (ρ n).hasCompactSupport_normed.convolution _ hψc
  have hφ_mem : MemLp (φn n) p volume := hφs.continuous.memLp_of_hasCompactSupport hφc
  set u : Lp ℂ p (volume : Measure ℂ) := hφ_mem.toLp (φn n)
  have hgu : ‖g - u‖ ≤ δ := by
    have heq : ‖g - u‖ = (eLpNorm ((g : ℂ → ℂ) - φn n) p volume).toReal := by
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub g u, hφ_mem.coeFn_toLp] with z h1 h2
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
    rw [heq]
    have htri : eLpNorm ((g : ℂ → ℂ) - φn n) p volume ≤ ENNReal.ofReal δ := by
      have hsplit : ((g : ℂ → ℂ) - φn n) = ((g : ℂ → ℂ) - ψ) + -(φn n - ψ) := by
        ext z; simp
      rw [hsplit]
      calc eLpNorm (((g : ℂ → ℂ) - ψ) + -(φn n - ψ)) p volume
          ≤ eLpNorm ((g : ℂ → ℂ) - ψ) p volume + eLpNorm (-(φn n - ψ)) p volume :=
            eLpNorm_add_le Fact.out
        _ = eLpNorm ((g : ℂ → ℂ) - ψ) p volume + eLpNorm (φn n - ψ) p volume := by
            rw [eLpNorm_neg]
        _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hψ_dist hn.le
        _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]
    exact ENNReal.toReal_le_of_le_ofReal hδ.le htri
  have hcomm : B (τ u) = τ (B u) := beurlingLp_translateLp_of_smooth hp hp_top a hφc hφs
  have hdiff : B (τ g) - τ (B g) = B (τ (g - u)) - τ (B (g - u)) := by
    rw [map_sub, map_sub, map_sub, map_sub, hcomm]
    abel
  rw [hdiff]
  calc ‖B (τ (g - u)) - τ (B (g - u))‖
      ≤ ‖B (τ (g - u))‖ + ‖τ (B (g - u))‖ := norm_sub_le _ _
    _ ≤ ‖B‖ * ‖τ (g - u)‖ + ‖B (g - u)‖ := by
        rw [τ.norm_map]; exact add_le_add (B.le_opNorm _) le_rfl
    _ ≤ ‖B‖ * ‖g - u‖ + ‖B‖ * ‖g - u‖ := by
        rw [τ.norm_map]; exact add_le_add le_rfl (B.le_opNorm _)
    _ = 2 * ‖B‖ * ‖g - u‖ := by ring
    _ ≤ (2 * ‖B‖ + 1) * δ := by
        have h1 : 2 * ‖B‖ * ‖g - u‖ ≤ 2 * ‖B‖ * δ :=
          mul_le_mul_of_nonneg_left hgu (by positivity)
        nlinarith [hδ]
    _ = ε := mul_div_cancel₀ ε hCpos.ne'

/-! ### Step 2: Strong `L^p` convergence of difference quotients for smooth `μ` -/

private theorem exists_lipschitz_bound_of_smooth_compact {μ : ℂ → ℂ}
    (hμs : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ) :
    ∃ L₁ L₂ : ℝ, 0 ≤ L₁ ∧ 0 ≤ L₂ ∧
      (∀ z a : ℂ, ‖μ (z + a) - μ z‖ ≤ L₁ * ‖a‖) ∧
      (∀ (z v : ℂ) (t : ℝ), t ≠ 0 →
        ‖(t⁻¹ : ℝ) • (μ (z + t • v) - μ z) - fderiv ℝ μ z v‖ ≤ L₂ * |t| * ‖v‖ ^ 2) := by
  have hfd_cont : Continuous (fderiv ℝ μ) := hμs.continuous_fderiv (by simp)
  have hfd_cpt : HasCompactSupport (fderiv ℝ μ) := hμc.fderiv ℝ
  obtain ⟨L₁₀, hL₁₀⟩ := hfd_cont.bounded_above_of_compact_support hfd_cpt
  set L₁ := max L₁₀ 0
  have hL₁ : 0 ≤ L₁ := le_max_right _ _
  have hfd_bd (x : ℂ) : ‖fderiv ℝ μ x‖ ≤ L₁ := (hL₁₀ x).trans (le_max_left _ _)
  have hfd_smooth : ContDiff ℝ ∞ (fderiv ℝ μ) :=
    (hμs.fderiv_right (m := ∞) (by simp))
  have hfd2_cont : Continuous (fderiv ℝ (fderiv ℝ μ)) := hfd_smooth.continuous_fderiv (by simp)
  have hfd2_cpt : HasCompactSupport (fderiv ℝ (fderiv ℝ μ)) := hfd_cpt.fderiv ℝ
  obtain ⟨L₂₀, hL₂₀⟩ := hfd2_cont.bounded_above_of_compact_support hfd2_cpt
  set L₂ := max L₂₀ 0
  have hL₂ : 0 ≤ L₂ := le_max_right _ _
  have hfd2_bd (x : ℂ) : ‖fderiv ℝ (fderiv ℝ μ) x‖ ≤ L₂ := (hL₂₀ x).trans (le_max_left _ _)
  refine ⟨L₁, L₂, hL₁, hL₂, fun z a ↦ ?_, fun z v t ht ↦ ?_⟩
  · have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ hμs.differentiable (by simp) x) (fun x _ ↦ hfd_bd x)
      (mem_univ z) (mem_univ (z + a))
    simpa [add_sub_cancel_left] using h
  · set S := closedBall z (|t| * ‖v‖)
    have hS_conv : Convex ℝ S := convex_closedBall z (|t| * ‖v‖)
    have hzS : z ∈ S := mem_closedBall_self (by positivity)
    have hztS : z + t • v ∈ S := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hbound :
        ∀ x ∈ S, ‖fderiv ℝ μ x - fderiv ℝ μ z‖ ≤ L₂ * (|t| * ‖v‖) := by
      intro x hx
      have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun w _ ↦ hfd_smooth.differentiable (by simp) w) (fun w _ ↦ hfd2_bd w)
        (mem_univ z) (mem_univ x)
      have hx' : ‖x - z‖ ≤ |t| * ‖v‖ := by rwa [mem_closedBall, dist_eq_norm] at hx
      exact h1.trans (mul_le_mul_of_nonneg_left hx' hL₂)
    have hmvt := hS_conv.norm_image_sub_le_of_norm_fderiv_le'
      (fun x _ ↦ hμs.differentiable (by simp) x) hbound hzS hztS
    have hrew : (t⁻¹ : ℝ) • (μ (z + t • v) - μ z) - fderiv ℝ μ z v =
        (t⁻¹ : ℝ) • (μ (z + t • v) - μ z - fderiv ℝ μ z ((z + t • v) - z)) := by
      conv_rhs =>
        rw [add_sub_cancel_left, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_inv]
    have habs : 0 < |t| := abs_pos.mpr ht
    calc |t|⁻¹ * ‖μ (z + t • v) - μ z - fderiv ℝ μ z (z + t • v - z)‖
        ≤ |t|⁻¹ * (L₂ * (|t| * ‖v‖) * ‖z + t • v - z‖) :=
          mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr habs.le)
      _ = |t|⁻¹ * (L₂ * (|t| * ‖v‖) * (|t| * ‖v‖)) := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      _ = L₂ * |t| * ‖v‖ ^ 2 := by
          field_simp [habs.ne']

/-- For smooth compactly supported `μ` with `k * ‖B_p‖ < 1`, the difference quotients of
`beltramiSourceLp` in any direction `v` converge strongly in `L^p(ℂ)` as `t → 0` (`t ≠ 0`). -/
private theorem exists_tendsto_diffQuot_beltramiSourceLp {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k)
    (hμs : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ)
    (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) (v : ℂ) :
    ∃ w : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ),
      Tendsto (fun t : ℝ ↦
        (t⁻¹ : ℝ) • (Measure.translateLp volume (p : ℝ≥0∞) (t • v)
          (beltramiSourceLp hp2 hk hμs.continuous.aestronglyMeasurable hμc hμk hcontr) -
          beltramiSourceLp hp2 hk hμs.continuous.aestronglyMeasurable hμc hμk hcontr))
        (𝓝[≠] (0 : ℝ)) (𝓝 w) := by
  set B := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
  set hμm := hμs.continuous.aestronglyMeasurable
  set hLp := beltramiSourceLp hp2 hk hμm hμc hμk hcontr
  set M := mulBeltramiCLM (p := (p : ℝ≥0∞)) hk hμm hμk
  have hμ_mem : MemLp μ (p : ℝ≥0∞) volume := memLp_of_hasCompactSupport_ae_bound hμm hμc hμk
  -- Construct the limit `w` as the unique fixed point of `u ↦ D_v μ + M_{D_v μ}(B hLp) + M_μ(B u)`.
  let Dμ : ℂ → ℂ := fun z ↦ fderiv ℝ μ z v
  have hDμ_cont : Continuous Dμ :=
    (hμs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDμ_cpt : HasCompactSupport Dμ := by
    refine (hμc.fderiv ℝ).mono' fun z hz ↦ subset_tsupport _ ?_
    intro h0
    exact hz (by simp [Dμ, h0])
  obtain ⟨MD₀, hMD₀⟩ := hDμ_cont.bounded_above_of_compact_support hDμ_cpt
  set MD := max MD₀ 0
  have hMD : 0 ≤ MD := le_max_right _ _
  have hDμ_bd : ∀ᵐ z : ℂ ∂volume, ‖Dμ z‖ ≤ MD :=
    ae_of_all _ fun z ↦ (hMD₀ z).trans (le_max_left _ _)
  have hDμ_mem : MemLp Dμ (p : ℝ≥0∞) volume :=
    hDμ_cont.memLp_of_hasCompactSupport hDμ_cpt
  let M_D := mulBeltramiCLM (p := (p : ℝ≥0∞)) hMD hDμ_cont.aestronglyMeasurable hDμ_bd
  let rhs : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) := hDμ_mem.toLp Dμ + M_D (B hLp)
  let step : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) → Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) :=
    fun u ↦ rhs + M (B u)
  let K : ℝ≥0 := ⟨k * ‖B‖, mul_nonneg hk (norm_nonneg B)⟩
  have hK : K < 1 := by exact_mod_cast hcontr
  have hstep : ContractingWith K step := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : step g₁ - step g₂ = M (B (g₁ - g₂)) := by
      simp only [step, add_sub_add_left_eq_sub, ← map_sub]
    rw [hsub]
    calc ‖M (B (g₁ - g₂))‖ ≤ ‖M‖ * ‖B (g₁ - g₂)‖ := M.le_opNorm _
      _ ≤ k * (‖B‖ * ‖g₁ - g₂‖) :=
          mul_le_mul (norm_mulBeltramiCLM_le hk hμm hμk) (B.le_opNorm _) (norm_nonneg _) hk
      _ = (K : ℝ) * ‖g₁ - g₂‖ := by
          change k * (‖B‖ * ‖g₁ - g₂‖) = (k * ‖B‖) * ‖g₁ - g₂‖; ring
  set w : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) := ContractingWith.fixedPoint step hstep
  have hw_eq : w = rhs + M (B w) := (ContractingWith.fixedPoint_isFixedPt hstep).symm
  refine ⟨w, ?_⟩
  -- Support radius for `μ` and Lipschitz bounds `L₁, L₂`.
  obtain ⟨R₀, hR₀⟩ := hμc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R := max R₀ 0
  have hsupp_μ : Function.support μ ⊆ closedBall (0 : ℂ) R :=
    (subset_tsupport μ).trans (hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0)))
  have hsupp_Dμ : Function.support Dμ ⊆ closedBall (0 : ℂ) R := by
    intro z hz
    have hts : z ∈ tsupport μ := by
      by_contra hnot
      have hfd0 : fderiv ℝ μ z = 0 := by
        have hev : μ =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport μ).isOpen_compl.mem_nhds hnot] with x hx
          exact image_eq_zero_of_notMem_tsupport hx
        rw [hev.fderiv_eq]
        exact fderiv_const_apply (0 : ℂ)
      exact hz (by simp [Dμ, hfd0])
    exact hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0)) hts
  obtain ⟨L₁, L₂, hL₁, hL₂, hLip1, hLip2⟩ :=
    exists_lipschitz_bound_of_smooth_compact hμs hμc
  -- Uniform bound on `‖Δ_t hLp - w‖` for small nonzero `t`.
  have hCpos : 0 < 1 - k * ‖B‖ := by linarith
  set C₀ : ℝ := (1 - k * ‖B‖)⁻¹
  have hC₀ : 0 ≤ C₀ := inv_nonneg.mpr hCpos.le
  set V : ℝ := (volume (closedBall (0 : ℂ) (R + 1)) ^ (1 / (p : ℝ))).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  have hvol_ne : volume (closedBall (0 : ℂ) (R + 1)) ^ (1 / (p : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne
  -- Show `‖Δ_t hLp - w‖ ≤ C₀ * (L₂ * |t| * ‖v‖^2 * (V + ‖B hLp‖) + L₁ * |t| * ‖v‖ * ‖B w‖)`.
  have hbound : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      ‖(t⁻¹ : ℝ) • (Measure.translateLp volume (p : ℝ≥0∞) (t • v) hLp - hLp) - w‖ ≤
        C₀ * (L₂ * |t| * ‖v‖ ^ 2 * (V + ‖B hLp‖) + L₁ * |t| * ‖v‖ * ‖B w‖) := by
    have hsmall : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| * ‖v‖ ≤ 1 := by
      have ht : Tendsto (fun t : ℝ ↦ |t| * ‖v‖) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto 0).mul_const ‖v‖
      exact ht.eventually (Iic_mem_nhds zero_lt_one)
    filter_upwards [nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with t ht1 ht0
    set τ := Measure.translateLp (F := ℂ) (volume : Measure ℂ) (p : ℝ≥0∞) (t • v)
    set Δh := (t⁻¹ : ℝ) • (τ hLp - hLp)
    let μt : ℂ → ℂ := fun z ↦ μ (z + t • v)
    have hμt_cont : Continuous μt := hμs.continuous.comp (continuous_id.add continuous_const)
    have hμt_k' : ∀ᵐ z : ℂ ∂volume, ‖μt z‖ ≤ k :=
      (measurePreserving_add_right (volume : Measure ℂ) (t • v))
        |>.quasiMeasurePreserving.tendsto_ae.eventually hμk
    set Mt := mulBeltramiCLM (p := (p : ℝ≥0∞)) hk hμt_cont.aestronglyMeasurable hμt_k'
    -- Define the difference functions `δμ = Δ_t μ - Dμ` and `eμ = μt - μ`.
    let Δμ : ℂ → ℂ := fun z ↦ (t⁻¹ : ℝ) • (μ (z + t • v) - μ z)
    let δμ : ℂ → ℂ := fun z ↦ Δμ z - Dμ z
    let eμ : ℂ → ℂ := fun z ↦ μt z - μ z
    have hδμ_cont : Continuous δμ :=
      ((continuous_const (y := (t⁻¹ : ℝ))).smul (hμt_cont.sub hμs.continuous)).sub hDμ_cont
    have heμ_cont : Continuous eμ := hμt_cont.sub hμs.continuous
    have hδμ_bd : ∀ z : ℂ, ‖δμ z‖ ≤ L₂ * |t| * ‖v‖ ^ 2 := fun z ↦ hLip2 z v t ht0
    have heμ_bd : ∀ z : ℂ, ‖eμ z‖ ≤ L₁ * |t| * ‖v‖ := fun z ↦ by
      simpa [eμ, μt, norm_smul, Real.norm_eq_abs, mul_assoc] using hLip1 z (t • v)
    have hδμ_supp : Function.support δμ ⊆ closedBall (0 : ℂ) (R + 1) := by
      intro z hz
      rw [Function.mem_support] at hz
      by_contra hnot
      rw [mem_closedBall, dist_zero_right, not_le] at hnot
      have h1 : μ z = 0 := Function.notMem_support.mp fun hm ↦ by
        have := hsupp_μ hm; rw [mem_closedBall, dist_zero_right] at this; linarith
      have h2 : μ (z + t • v) = 0 := Function.notMem_support.mp fun hm ↦ by
        have := hsupp_μ hm; rw [mem_closedBall, dist_zero_right] at this
        have htri : ‖z‖ ≤ ‖z + t • v‖ + ‖t • v‖ := by
          simpa [add_sub_cancel_right] using norm_sub_le (z + t • v) (t • v)
        rw [norm_smul, Real.norm_eq_abs] at htri
        linarith
      have h3 : Dμ z = 0 := Function.notMem_support.mp fun hm ↦ by
        have := hsupp_Dμ hm; rw [mem_closedBall, dist_zero_right] at this; linarith
      exact hz (by change (t⁻¹ : ℝ) • (μ (z + t • v) - μ z) - Dμ z = 0; rw [h1, h2, h3]; simp)
    have hδμ_cpt : HasCompactSupport δμ :=
      HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (R + 1)) fun z hz ↦
        Function.notMem_support.mp fun hm ↦ hz (hδμ_supp hm)
    have hδμ_mem : MemLp δμ (p : ℝ≥0∞) volume := hδμ_cont.memLp_of_hasCompactSupport hδμ_cpt
    set M_δ := mulBeltramiCLM (p := (p : ℝ≥0∞)) (by positivity : 0 ≤ L₂ * |t| * ‖v‖ ^ 2)
      hδμ_cont.aestronglyMeasurable (ae_of_all _ hδμ_bd)
    set M_e := mulBeltramiCLM (p := (p : ℝ≥0∞)) (by positivity : 0 ≤ L₁ * |t| * ‖v‖)
      heμ_cont.aestronglyMeasurable (ae_of_all _ heμ_bd)
    -- Algebraic identity: `(Δh - w) - Mt (B (Δh - w)) = toLp δμ + M_δ (B hLp) + M_e (B w)`.
    have hresid : (Δh - w) - Mt (B (Δh - w)) =
        hδμ_mem.toLp δμ + M_δ (B hLp) + M_e (B w) := by
      -- First prove `τ hLp = τ (hμ_mem.toLp μ) + Mt (B (τ hLp))`.
      have hfix : hLp = hμ_mem.toLp μ + M (B hLp) :=
        beltramiSourceLp_eq hp2 hk hμm hμc hμk hcontr
      have hτ_MB : τ (M (B hLp)) = Mt (B (τ hLp)) := by
        rw [beurlingLp_translateLp (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top]
        apply Lp.ext
        filter_upwards [Measure.coeFn_translateLp (t • v) (M (B hLp)),
          (measurePreserving_add_right (volume : Measure ℂ) (t • v))
            |>.quasiMeasurePreserving.ae_eq_comp
            (coeFn_mulBeltramiCLM hk hμm hμk (B hLp)),
          coeFn_mulBeltramiCLM hk hμt_cont.aestronglyMeasurable hμt_k' (τ (B hLp)),
          Measure.coeFn_translateLp (t • v) (B hLp)] with z h1 h2 h3 h4
        rw [h1, h2, h3, h4]
        rfl
      -- Now verify the identity a.e. via `Lp.ext`.
      apply Lp.ext
      have hsub_ae : (((Δh - w) - Mt (B (Δh - w)) : Lp ℂ (p : ℝ≥0∞) volume) : ℂ → ℂ) =ᵐ[volume]
          fun z ↦ (t⁻¹ : ℝ) • ((τ hLp : ℂ → ℂ) z - (hLp : ℂ → ℂ) z) - (w : ℂ → ℂ) z -
            μt z * ((t⁻¹ : ℝ) • ((B (τ hLp) : ℂ → ℂ) z - (B hLp : ℂ → ℂ) z) - (B w : ℂ → ℂ) z) := by
        have hBΔ : B (Δh - w) = (t⁻¹ : ℝ) • (B (τ hLp) - B hLp) - B w := by
          simp only [Δh, map_sub]
          rw [← algebraMap_smul ℂ (t⁻¹ : ℝ), map_smul, algebraMap_smul, map_sub]
        have hBΔ_ae : (B (Δh - w) : ℂ → ℂ) =ᵐ[volume]
            (((t⁻¹ : ℝ) • (B (τ hLp) - B hLp) : Lp ℂ (p : ℝ≥0∞) volume) : ℂ → ℂ) -
              (B w : ℂ → ℂ) := by
          rw [hBΔ]; exact Lp.coeFn_sub ((t⁻¹ : ℝ) • (B (τ hLp) - B hLp)) (B w)
        filter_upwards [Lp.coeFn_sub (Δh - w) (Mt (B (Δh - w))),
          Lp.coeFn_sub Δh w, Lp.coeFn_smul (t⁻¹ : ℝ) (τ hLp - hLp),
          Lp.coeFn_sub (τ hLp) hLp,
          coeFn_mulBeltramiCLM hk hμt_cont.aestronglyMeasurable hμt_k' (B (Δh - w)),
          hBΔ_ae,
          Lp.coeFn_smul (t⁻¹ : ℝ) (B (τ hLp) - B hLp),
          Lp.coeFn_sub (B (τ hLp)) (B hLp)] with z h1 h2 h3 h4 h5 h6 h7 h8
        rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, Pi.sub_apply,
          h5, h6, Pi.sub_apply, h7, Pi.smul_apply, h8, Pi.sub_apply]
      have hτh_ae : (τ hLp : ℂ → ℂ) =ᵐ[volume] fun z ↦ μt z + μt z * (B (τ hLp) : ℂ → ℂ) z := by
        have hτfix : τ hLp = τ (hμ_mem.toLp μ) + Mt (B (τ hLp)) := by
          conv_lhs => rw [hfix]
          rw [map_add, hτ_MB]
        have hτfix_ae : (τ hLp : ℂ → ℂ) =ᵐ[volume]
            (τ (hμ_mem.toLp μ) : ℂ → ℂ) + (Mt (B (τ hLp)) : ℂ → ℂ) := by
          conv_lhs => rw [hτfix]
          exact Lp.coeFn_add (τ (hμ_mem.toLp μ)) (Mt (B (τ hLp)))
        filter_upwards [hτfix_ae,
          Measure.coeFn_translateLp (t • v) (hμ_mem.toLp μ),
          (measurePreserving_add_right (volume : Measure ℂ) (t • v))
            |>.quasiMeasurePreserving.ae_eq_comp hμ_mem.coeFn_toLp,
          coeFn_mulBeltramiCLM hk hμt_cont.aestronglyMeasurable hμt_k' (B (τ hLp))]
          with z h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, h3, h4]
        rfl
      have hh_ae : (hLp : ℂ → ℂ) =ᵐ[volume] fun z ↦ μ z + μ z * (B hLp : ℂ → ℂ) z := by
        have hfix_ae : (hLp : ℂ → ℂ) =ᵐ[volume]
            (hμ_mem.toLp μ : ℂ → ℂ) + (M (B hLp) : ℂ → ℂ) := by
          conv_lhs => rw [hfix]
          exact Lp.coeFn_add (hμ_mem.toLp μ) (M (B hLp))
        filter_upwards [hfix_ae, hμ_mem.coeFn_toLp,
          coeFn_mulBeltramiCLM hk hμm hμk (B hLp)] with z h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3]
      have hw_ae : (w : ℂ → ℂ) =ᵐ[volume] fun z ↦ Dμ z + Dμ z * (B hLp : ℂ → ℂ) z +
          μ z * (B w : ℂ → ℂ) z := by
        have hw_add : (w : ℂ → ℂ) =ᵐ[volume] (rhs : ℂ → ℂ) + (M (B w) : ℂ → ℂ) := by
          conv_lhs => rw [hw_eq]
          exact Lp.coeFn_add rhs (M (B w))
        filter_upwards [hw_add,
          Lp.coeFn_add (hDμ_mem.toLp Dμ) (M_D (B hLp)), hDμ_mem.coeFn_toLp,
          coeFn_mulBeltramiCLM hMD hDμ_cont.aestronglyMeasurable hDμ_bd (B hLp),
          coeFn_mulBeltramiCLM hk hμm hμk (B w)] with z h1 h2 h3 h4 h5
        rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5]
      have hrhs_ae : ((hδμ_mem.toLp δμ + M_δ (B hLp) + M_e (B w) : Lp ℂ (p : ℝ≥0∞) volume) :
            ℂ → ℂ) =ᵐ[volume]
          fun z ↦ δμ z + δμ z * (B hLp : ℂ → ℂ) z + eμ z * (B w : ℂ → ℂ) z := by
        filter_upwards [Lp.coeFn_add (hδμ_mem.toLp δμ + M_δ (B hLp)) (M_e (B w)),
          Lp.coeFn_add (hδμ_mem.toLp δμ) (M_δ (B hLp)), hδμ_mem.coeFn_toLp,
          coeFn_mulBeltramiCLM (by positivity : 0 ≤ L₂ * |t| * ‖v‖ ^ 2)
            hδμ_cont.aestronglyMeasurable (ae_of_all _ hδμ_bd) (B hLp),
          coeFn_mulBeltramiCLM (by positivity : 0 ≤ L₁ * |t| * ‖v‖)
            heμ_cont.aestronglyMeasurable (ae_of_all _ heμ_bd) (B w)] with z h1 h2 h3 h4 h5
        rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5]
      filter_upwards [hsub_ae, hτh_ae, hh_ae, hw_ae, hrhs_ae] with z hsub hτh hh hw hrhs
      rw [hsub, hτh, hh, hw, hrhs]
      simp only [δμ, Δμ, eμ, μt, Complex.real_smul]
      ring
    -- Apply stability estimate `norm_le_of_sub_mulBeltrami_beurling` for `μt`.
    have hstab := norm_le_of_sub_mulBeltrami_beurling hp2 hk hμt_cont.aestronglyMeasurable
      hμt_k' hcontr (Δh - w)
    refine hstab.trans ?_
    change C₀ * ‖(Δh - w) - Mt (B (Δh - w))‖ ≤ _
    rw [hresid]
    refine mul_le_mul_of_nonneg_left ?_ hC₀
    have h1 : ‖hδμ_mem.toLp δμ‖ ≤ L₂ * |t| * ‖v‖ ^ 2 * V := by
      rw [Lp.norm_toLp]
      have hel := eLpNorm_le_of_support_subset_closedBall hp2
        (by positivity : 0 ≤ L₂ * |t| * ‖v‖ ^ 2) hδμ_cont.aestronglyMeasurable
        hδμ_supp (ae_of_all _ hδμ_bd)
      have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := L₂ * |t| * ‖v‖ ^ 2)) hvol_ne
      calc (eLpNorm δμ (p : ℝ≥0∞) volume).toReal
          ≤ (ENNReal.ofReal (L₂ * |t| * ‖v‖ ^ 2) *
              volume (closedBall (0 : ℂ) (R + 1)) ^ (1 / (p : ℝ))).toReal :=
            ENNReal.toReal_mono hfin hel
        _ = L₂ * |t| * ‖v‖ ^ 2 * V := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have h2 : ‖M_δ (B hLp)‖ ≤ L₂ * |t| * ‖v‖ ^ 2 * ‖B hLp‖ :=
      (M_δ.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (norm_mulBeltramiCLM_le (by positivity) hδμ_cont.aestronglyMeasurable (ae_of_all _ hδμ_bd))
        (norm_nonneg _))
    have h3 : ‖M_e (B w)‖ ≤ L₁ * |t| * ‖v‖ * ‖B w‖ :=
      (M_e.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (norm_mulBeltramiCLM_le (by positivity) heμ_cont.aestronglyMeasurable (ae_of_all _ heμ_bd))
        (norm_nonneg _))
    calc ‖hδμ_mem.toLp δμ + M_δ (B hLp) + M_e (B w)‖
        ≤ ‖hδμ_mem.toLp δμ + M_δ (B hLp)‖ + ‖M_e (B w)‖ := norm_add_le _ _
      _ ≤ ‖hδμ_mem.toLp δμ‖ + ‖M_δ (B hLp)‖ + ‖M_e (B w)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ L₂ * |t| * ‖v‖ ^ 2 * V + L₂ * |t| * ‖v‖ ^ 2 * ‖B hLp‖ + L₁ * |t| * ‖v‖ * ‖B w‖ := by
          linarith
      _ = L₂ * |t| * ‖v‖ ^ 2 * (V + ‖B hLp‖) + L₁ * |t| * ‖v‖ * ‖B w‖ := by ring
  -- Squeeze to 0 as `t → 0`.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
  have ht0 : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun t : ℝ ↦ C₀ * (L₂ * |t| * ‖v‖ ^ 2 * (V + ‖B hLp‖) + L₁ * |t| * ‖v‖ * ‖B w‖))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (C₀ * (L₂ * 0 * ‖v‖ ^ 2 * (V + ‖B hLp‖) + L₁ * 0 * ‖v‖ * ‖B w‖))) :=
    ((((ht0.const_mul L₂).mul_const (‖v‖ ^ 2)).mul_const (V + ‖B hLp‖)).add
      (((ht0.const_mul L₁).mul_const ‖v‖).mul_const ‖B w‖)).const_mul C₀
  simpa using hlim

/-! ### Step 3: Weak derivatives and Sobolev–Morrey Hölder representative -/

/-- Pairing an `L^p` function `u : ℂ → ℝ` (`p ≥ 1`) with a real test function `φ` is bounded by
`C(φ, p) * eLpNorm u p volume`. -/
private theorem abs_integral_mul_testFunction_le {p : ℝ≥0} (hp1 : 1 ≤ (p : ℝ≥0∞))
    (φ : 𝓓((⊤ : Opens ℂ), ℝ)) {u : ℂ → ℝ} (hu : MemLp u (p : ℝ≥0∞) volume) :
    |∫ x, u x * (φ : ℂ → ℝ) x ∂volume| ≤
      ‖φ.toBoundedContinuousFunction‖ *
        (volume (tsupport (φ : ℂ → ℝ)) ^ (1 - 1 / (p : ℝ))).toReal *
        (eLpNorm u (p : ℝ≥0∞) volume).toReal := by
  set K := tsupport (φ : ℂ → ℝ)
  have hK : IsCompact K := φ.hasCompactSupport
  set M := ‖φ.toBoundedContinuousFunction‖
  have hM : 0 ≤ M := norm_nonneg _
  have hφ_bd (x : ℂ) : |(φ : ℂ → ℝ) x| ≤ M := by
    simpa [Real.norm_eq_abs, TestFunction.coe_toBoundedContinuousFunction] using
      BoundedContinuousFunction.norm_coe_le_norm φ.toBoundedContinuousFunction x
  have hset : ∫ x, u x * (φ : ℂ → ℝ) x ∂volume = ∫ x in K, u x * (φ : ℂ → ℝ) x ∂volume :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]).symm
  rw [hset, ← Real.norm_eq_abs]
  have h1 : ‖∫ x in K, u x * (φ : ℂ → ℝ) x ∂volume‖ₑ ≤
      ENNReal.ofReal M * volume K ^ (1 - 1 / (p : ℝ)) * eLpNorm u (p : ℝ≥0∞) volume := by
    calc ‖∫ x in K, u x * (φ : ℂ → ℝ) x ∂volume‖ₑ
        ≤ ∫⁻ x in K, ‖u x * (φ : ℂ → ℝ) x‖ₑ ∂volume := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x in K, ENNReal.ofReal M * ‖u x‖ₑ ∂volume := by
          refine lintegral_mono fun x ↦ ?_
          rw [eNorm_mul, mul_comm]
          refine mul_le_mul_left ?_ _
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hφ_bd x)
      _ = ENNReal.ofReal M * ∫⁻ x in K, ‖u x‖ₑ ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal M * eLpNorm u 1 (volume.restrict K) := by
          rw [eLpNorm_one_eq_lintegral_eNorm (hu.restrict K).aestronglyMeasurable]
      _ ≤ ENNReal.ofReal M * (eLpNorm u (p : ℝ≥0∞) (volume.restrict K) *
            (volume.restrict K) Set.univ ^
              (1 / (1 : ℝ≥0∞).toReal - 1 / ((p : ℝ≥0∞)).toReal)) := by
          gcongr
          exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 (hu.restrict K).aestronglyMeasurable
      _ ≤ ENNReal.ofReal M * (eLpNorm u (p : ℝ≥0∞) volume * volume K ^ (1 - 1 / (p : ℝ))) := by
          rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one, ENNReal.coe_toReal]
          gcongr
          exact Measure.restrict_le_self
      _ = ENNReal.ofReal M * volume K ^ (1 - 1 / (p : ℝ)) * eLpNorm u (p : ℝ≥0∞) volume := by
          ring
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : (1 : ℝ≥0∞) ≤ p := hp1
    have : (1 : ℝ≥0) ≤ p := by exact_mod_cast this
    exact lt_of_lt_of_le zero_lt_one (by exact_mod_cast this)
  have hexp_nonneg : 0 ≤ 1 - 1 / (p : ℝ) := by
    have : (1 : ℝ≥0) ≤ p := by exact_mod_cast hp1
    have h1p : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
    have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ h1p hp_pos.le
    linarith
  have hvol_ne : volume K ^ (1 - 1 / (p : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hexp_nonneg hK.measure_lt_top.ne
  have hfin :
      ENNReal.ofReal M * volume K ^ (1 - 1 / (p : ℝ)) * eLpNorm u (p : ℝ≥0∞) volume ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_ne) hu.eLpNorm_ne_top
  rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
  refine (ENNReal.toReal_mono hfin h1).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

/-- Strong `L^p` convergence of difference quotients yields `HasWeakLineDerivOn` on `⊤` for both
the real and imaginary parts of `h`. -/
private theorem hasWeakLineDerivOn_re_im_of_tendsto_diffQuot {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 < p) {h : ℂ → ℂ} (hh : MemLp h (p : ℝ≥0∞) volume) (v : ℂ)
    {w : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ)}
    (htend : Tendsto (fun t : ℝ ↦
      (t⁻¹ : ℝ) •
        (Measure.translateLp volume (p : ℝ≥0∞) (t • v) (hh.toLp h) - hh.toLp h))
      (𝓝[≠] (0 : ℝ)) (𝓝 w)) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (fun z ↦ (h z).re) (fun z ↦ (w z).re) v ∧
    TauCeti.HasWeakLineDerivOn volume ⊤ (fun z ↦ (h z).im) (fun z ↦ (w z).im) v := by
  have hp1 : 1 ≤ (p : ℝ≥0∞) := one_le_coe_of_two_lt hp2
  -- Generic helper for any `ℝ`-linear functional `L : ℂ →L[ℝ] ℝ` (`reCLM`, `imCLM`).
  have hcomp (L : ℂ →L[ℝ] ℝ) :
      TauCeti.HasWeakLineDerivOn volume ⊤ (fun z ↦ L (h z)) (fun z ↦ L (w z)) v := by
    have hLh_mem : MemLp (fun z ↦ L (h z)) (p : ℝ≥0∞) volume := L.comp_memLp' hh
    have hLw_mem : MemLp (fun z ↦ L (w z)) (p : ℝ≥0∞) volume := L.comp_memLp' (Lp.memLp w)
    have hLh_loc : LocallyIntegrableOn (fun z ↦ L (h z)) (⊤ : Opens ℂ) volume :=
      (hLh_mem.locallyIntegrable hp1).locallyIntegrableOn _
    have hLw_loc : LocallyIntegrableOn (fun z ↦ L (w z)) (⊤ : Opens ℂ) volume :=
      (hLw_mem.locallyIntegrable hp1).locallyIntegrableOn _
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, hLh_loc, hLw_loc, fun φ ↦ ?_⟩
    have h1 := TauCeti.integral_inv_mul_sub_mul_tendsto_neg_integral_lineDeriv_mul hLh_loc φ v
    have h2 : Tendsto
        (fun t : ℝ ↦ ∫ x, t⁻¹ * (L (h (x + t • v)) - L (h x)) * (φ : ℂ → ℝ) x ∂volume)
        (𝓝[≠] (0 : ℝ)) (𝓝 (∫ x, (φ : ℂ → ℝ) x * L (w x) ∂volume)) := by
      have hdiff_tend : Tendsto (fun t : ℝ ↦
          ∫ x, (t⁻¹ * (L (h (x + t • v)) - L (h x)) - L (w x)) * (φ : ℂ → ℝ) x ∂volume)
          (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        simp only [sub_zero, Real.norm_eq_abs]
        set K := tsupport (φ : ℂ → ℝ)
        set Cφ := ‖φ.toBoundedContinuousFunction‖ * (volume K ^ (1 - 1 / (p : ℝ))).toReal
        have hCφ : 0 ≤ Cφ := mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
        refine squeeze_zero
          (g := fun t : ℝ ↦ Cφ * (‖L‖ *
            ‖(t⁻¹ : ℝ) •
              (Measure.translateLp volume (p : ℝ≥0∞) (t • v) (hh.toLp h) - hh.toLp h) - w‖))
          (fun _ ↦ abs_nonneg _) (fun t ↦ ?_) ?_
        · set Δt : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) :=
            (t⁻¹ : ℝ) •
              (Measure.translateLp volume (p : ℝ≥0∞) (t • v) (hh.toLp h) - hh.toLp h)
          have hae : (fun x ↦ t⁻¹ * (L (h (x + t • v)) - L (h x)) - L (w x)) =ᵐ[volume]
              fun x ↦ L ((Δt - w : Lp ℂ (p : ℝ≥0∞) volume) x) := by
            filter_upwards [Lp.coeFn_sub Δt w,
              Lp.coeFn_smul t⁻¹
                (Measure.translateLp volume (p : ℝ≥0∞) (t • v) (hh.toLp h) - hh.toLp h),
              Lp.coeFn_sub
                (Measure.translateLp volume (p : ℝ≥0∞) (t • v) (hh.toLp h)) (hh.toLp h),
              Measure.coeFn_translateLp (t • v) (hh.toLp h),
              (measurePreserving_add_right (volume : Measure ℂ) (t • v))
                |>.quasiMeasurePreserving.ae_eq_comp hh.coeFn_toLp,
              hh.coeFn_toLp] with x h1' h2' h3' h4' h5' h6'
            rw [h1', Pi.sub_apply, h2', Pi.smul_apply, h3', Pi.sub_apply, h4', h5',
              Function.comp_apply, h6', map_sub, map_smul, map_sub, smul_eq_mul]
          have hmem_u : MemLp (fun x ↦ t⁻¹ * (L (h (x + t • v)) - L (h x)) - L (w x))
              (p : ℝ≥0∞) volume := (L.comp_memLp' (Lp.memLp (Δt - w))).ae_eq hae.symm
          have hbd := abs_integral_mul_testFunction_le hp1 φ hmem_u
          refine hbd.trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hCφ
          rw [eLpNorm_congr_ae hae]
          have hLe :
              eLpNorm (fun x ↦ L ((Δt - w : Lp ℂ (p : ℝ≥0∞) volume) x)) (p : ℝ≥0∞) volume ≤
                ENNReal.ofReal ‖L‖ * eLpNorm (Δt - w) (p : ℝ≥0∞) volume := by
            calc eLpNorm (fun x ↦ L ((Δt - w : Lp ℂ (p : ℝ≥0∞) volume) x)) (p : ℝ≥0∞) volume
                ≤ eLpNorm (‖L‖ • fun x ↦ ‖(Δt - w : Lp ℂ (p : ℝ≥0∞) volume) x‖)
                    (p : ℝ≥0∞) volume :=
                  eLpNorm_mono_ae (L.comp_memLp' (Lp.memLp (Δt - w))).aestronglyMeasurable
                    (ae_of_all _ fun x ↦ by
                      rw [Pi.smul_apply, smul_eq_mul,
                        Real.norm_of_nonneg (mul_nonneg (norm_nonneg L) (norm_nonneg _))]
                      exact L.le_opNorm _)
              _ = ENNReal.ofReal ‖L‖ * eLpNorm (Δt - w) (p : ℝ≥0∞) volume := by
                  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg L),
                    eLpNorm_norm _ (Lp.aestronglyMeasurable (Δt - w))]
          have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := ‖L‖))
            (Lp.memLp (Δt - w)).eLpNorm_ne_top
          calc (eLpNorm (fun x ↦ L ((Δt - w : Lp ℂ (p : ℝ≥0∞) volume) x))
                  (p : ℝ≥0∞) volume).toReal
              ≤ (ENNReal.ofReal ‖L‖ * eLpNorm (Δt - w) (p : ℝ≥0∞) volume).toReal :=
                ENNReal.toReal_mono hfin hLe
            _ = ‖L‖ * ‖Δt - w‖ := by
                rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg L), Lp.norm_def]
        · have h0 : Tendsto (fun t : ℝ ↦
              ‖(t⁻¹ : ℝ) •
                (Measure.translateLp volume (p : ℝ≥0∞) (t • v) (hh.toLp h) - hh.toLp h) - w‖)
              (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
            tendsto_iff_norm_sub_tendsto_zero.mp htend
          simpa using (h0.const_mul ‖L‖).const_mul Cφ
      have hadd := hdiff_tend.add
        (tendsto_const_nhds (x := ∫ x, (φ : ℂ → ℝ) x * L (w x) ∂volume))
      rw [zero_add] at hadd
      refine hadd.congr fun t ↦ ?_
      have hint1 : Integrable (fun x ↦ t⁻¹ * (L (h (x + t • v)) - L (h x)) *
          (φ : ℂ → ℝ) x) volume := by
        have hloc_t : LocallyIntegrableOn (fun x ↦ t⁻¹ * (L (h (x + t • v)) - L (h x)))
            (⊤ : Opens ℂ) volume := by
          have htr : MemLp (fun x ↦ L (h (x + t • v))) (p : ℝ≥0∞) volume :=
            hLh_mem.comp_measurePreserving (measurePreserving_add_right volume (t • v))
          exact (((htr.sub hLh_mem).const_mul t⁻¹).locallyIntegrable hp1).locallyIntegrableOn _
        simpa [mul_comm, smul_eq_mul] using φ.integrable_smul hloc_t
      have hint2 : Integrable (fun x ↦ L (w x) * (φ : ℂ → ℝ) x) volume := by
        simpa [mul_comm, smul_eq_mul] using φ.integrable_smul hLw_loc
      have hsub_int : ∫ x, (t⁻¹ * (L (h (x + t • v)) - L (h x)) - L (w x)) *
            (φ : ℂ → ℝ) x ∂volume =
          (∫ x, t⁻¹ * (L (h (x + t • v)) - L (h x)) * (φ : ℂ → ℝ) x ∂volume) -
            ∫ x, (φ : ℂ → ℝ) x * L (w x) ∂volume := by
        have heq :
            (fun x ↦ (t⁻¹ * (L (h (x + t • v)) - L (h x)) - L (w x)) * (φ : ℂ → ℝ) x) =
            fun x ↦ t⁻¹ * (L (h (x + t • v)) - L (h x)) * (φ : ℂ → ℝ) x -
              L (w x) * (φ : ℂ → ℝ) x := by ext x; ring
        rw [heq, integral_sub hint1 hint2]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
      rw [hsub_int, sub_add_cancel]
    have huniq := tendsto_nhds_unique h1 h2
    have heq := neg_eq_iff_eq_neg.mp huniq
    simpa [smul_eq_mul] using heq
  exact ⟨hcomp Complex.reCLM, hcomp Complex.imCLM⟩

/-- For smooth compactly supported `μ` with `k * ‖B_p‖ < 1` (`p > 2`), the Beltrami source `h`
admits a globally `α`-Hölder (`α = 1 - 2 / p`), bounded, compactly supported representative
`hReg` agreeing with `h` almost everywhere. -/
private theorem exists_holder_rep_beltramiSource {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k)
    (hμs : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ)
    (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ∃ (hReg : ℂ → ℂ) (H M : ℝ≥0),
      hReg =ᵐ[volume]
        beltramiSource hp2 hk hμs.continuous.aestronglyMeasurable hμc hμk hcontr ∧
      HolderWith H (1 - (Module.finrank ℝ ℂ : ℝ≥0) / p) hReg ∧
      (∀ z : ℂ, ‖hReg z‖ ≤ M) ∧
      Function.support hReg ⊆ tsupport μ := by
  set hμm := hμs.continuous.aestronglyMeasurable
  set h := beltramiSource hp2 hk hμm hμc hμk hcontr
  have hh_mem : MemLp h (p : ℝ≥0∞) volume := memLp_beltramiSource hp2 hk hμm hμc hμk hcontr
  have htoLp : hh_mem.toLp h = beltramiSourceLp hp2 hk hμm hμc hμk hcontr :=
    toLp_beltramiSource hp2 hk hμm hμc hμk hcontr
  obtain ⟨w₁, hw₁⟩ :=
    exists_tendsto_diffQuot_beltramiSourceLp hp2 hk hμs hμc hμk hcontr (1 : ℂ)
  obtain ⟨wᵢ, hwᵢ⟩ :=
    exists_tendsto_diffQuot_beltramiSourceLp hp2 hk hμs hμc hμk hcontr Complex.I
  rw [← htoLp] at hw₁ hwᵢ
  obtain ⟨h1_re, h1_im⟩ :=
    hasWeakLineDerivOn_re_im_of_tendsto_diffQuot hp2 hh_mem (1 : ℂ) hw₁
  obtain ⟨hi_re, hi_im⟩ :=
    hasWeakLineDerivOn_re_im_of_tendsto_diffQuot hp2 hh_mem Complex.I hwᵢ
  -- Assemble weak Fréchet derivatives for the real and imaginary parts of `h`.
  let W_re (z : ℂ) : ℂ →L[ℝ] ℝ :=
    (w₁ z).re • Complex.reCLM + (wᵢ z).re • Complex.imCLM
  let W_im (z : ℂ) : ℂ →L[ℝ] ℝ :=
    (w₁ z).im • Complex.reCLM + (wᵢ z).im • Complex.imCLM
  have hW_re_weak : TauCeti.HasWeakFDerivOn volume ⊤ (fun z ↦ (h z).re) W_re := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      simp [Complex.real_smul]
    have hcomb := (h1_re.smul_direction v.re).add_direction (hi_re.smul_direction v.im)
    rw [← hv] at hcomb
    refine hcomb.congr_ae_deriv (ae_of_all _ fun z ↦ ?_)
    simp [W_re, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hW_im_weak : TauCeti.HasWeakFDerivOn volume ⊤ (fun z ↦ (h z).im) W_im := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      simp [Complex.real_smul]
    have hcomb := (h1_im.smul_direction v.re).add_direction (hi_im.smul_direction v.im)
    rw [← hv] at hcomb
    refine hcomb.congr_ae_deriv (ae_of_all _ fun z ↦ ?_)
    simp [W_im, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- `L^p` membership of `W_re` and `W_im`.
  let S_re : ℝ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.reCLM
  let S_im : ℝ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.imCLM
  have hW_re_mem : MemLp W_re (p : ℝ≥0∞) (volume.restrict ((⊤ : Opens ℂ) : Set ℂ)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (S_re.comp_memLp' (Complex.reCLM.comp_memLp' (Lp.memLp w₁))).add
      (S_im.comp_memLp' (Complex.reCLM.comp_memLp' (Lp.memLp wᵢ)))
  have hW_im_mem : MemLp W_im (p : ℝ≥0∞) (volume.restrict ((⊤ : Opens ℂ) : Set ℂ)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (S_re.comp_memLp' (Complex.imCLM.comp_memLp' (Lp.memLp w₁))).add
      (S_im.comp_memLp' (Complex.imCLM.comp_memLp' (Lp.memLp wᵢ)))
  have hh_re_mem :
      MemLp (fun z ↦ (h z).re) (p : ℝ≥0∞) (volume.restrict ((⊤ : Opens ℂ) : Set ℂ)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact Complex.reCLM.comp_memLp' hh_mem
  have hh_im_mem :
      MemLp (fun z ↦ (h z).im) (p : ℝ≥0∞) (volume.restrict ((⊤ : Opens ℂ) : Set ℂ)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact Complex.imCLM.comp_memLp' hh_mem
  -- Construct `W^{1,p}(ℂ)` classes and apply Morrey's embedding.
  obtain ⟨u_re, hu_re, -⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hh_re_mem hW_re_mem hW_re_weak
  obtain ⟨u_im, hu_im, -⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hh_im_mem hW_im_mem hW_im_weak
  have hfin : (Module.finrank ℝ ℂ : ℝ≥0) < p := by
    simpa [Complex.finrank_real_complex] using hp2
  obtain ⟨g_re, hg_re_H, hg_re_ae⟩ := TauCeti.W1p.exists_holderWith_ae_eq_value hfin u_re
  obtain ⟨g_im, hg_im_H, hg_im_ae⟩ := TauCeti.W1p.exists_holderWith_ae_eq_value hfin u_im
  have hu_re' : ∀ᵐ z ∂volume, (TauCeti.W1p.value u_re : ℂ → ℝ) z = (h z).re := by
    change ∀ᵐ z ∂(volume.restrict ((⊤ : Opens ℂ) : Set ℂ)), _ at hu_re
    rw [ae_iff] at hu_re ⊢; simpa using hu_re
  have hu_im' : ∀ᵐ z ∂volume, (TauCeti.W1p.value u_im : ℂ → ℝ) z = (h z).im := by
    change ∀ᵐ z ∂(volume.restrict ((⊤ : Opens ℂ) : Set ℂ)), _ at hu_im
    rw [ae_iff] at hu_im ⊢; simpa using hu_im
  let hReg : ℂ → ℂ := fun z ↦ ⟨g_re z, g_im z⟩
  have hhReg_ae : hReg =ᵐ[volume] h := by
    filter_upwards [hu_re', hg_re_ae, hu_im', hg_im_ae] with z h1 h2 h3 h4
    apply Complex.ext
    · exact h2.symm.trans h1
    · exact h4.symm.trans h3
  set α : ℝ≥0 := 1 - (Module.finrank ℝ ℂ : ℝ≥0) / p
  have hα : 0 < α := tsub_pos_of_lt ((div_lt_one (zero_le.trans_lt hfin)).2 hfin)
  obtain ⟨C_re, hC_re⟩ : ∃ C : ℝ≥0, HolderWith C α g_re := ⟨_, hg_re_H⟩
  obtain ⟨C_im, hC_im⟩ : ∃ C : ℝ≥0, HolderWith C α g_im := ⟨_, hg_im_H⟩
  have hhReg_H : HolderWith (C_re + C_im) α hReg := by
    intro x y
    rw [edist_dist, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
      ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg (C_re + C_im))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm]
    have hsplit : hReg x - hReg y =
        ((g_re x - g_re y : ℝ) : ℂ) + ((g_im x - g_im y : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hReg]
    rw [hsplit]
    have hre := hC_re.dist_le x y
    have him := hC_im.dist_le x y
    rw [Real.dist_eq] at hre him
    calc ‖((g_re x - g_re y : ℝ) : ℂ) + ((g_im x - g_im y : ℝ) : ℂ) * I‖
        ≤ ‖((g_re x - g_re y : ℝ) : ℂ)‖ + ‖((g_im x - g_im y : ℝ) : ℂ) * I‖ :=
          norm_add_le _ _
      _ = |g_re x - g_re y| + |g_im x - g_im y| := by
          simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (C_re : ℝ) * dist x y ^ (α : ℝ) + (C_im : ℝ) * dist x y ^ (α : ℝ) :=
          add_le_add hre him
      _ = ((C_re + C_im : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring
  have hhReg_cont : Continuous hReg := hhReg_H.continuous hα
  -- `hReg` vanishes everywhere outside the closed set `tsupport μ`.
  have hhReg_supp : Function.support hReg ⊆ tsupport μ := by
    intro z hz
    by_contra hnot
    let U : Set ℂ := (tsupport μ)ᶜ ∩ {w : ℂ | hReg w ≠ 0}
    have hU_open : IsOpen U :=
      (isClosed_tsupport μ).isOpen_compl.inter (isOpen_ne_fun hhReg_cont continuous_const)
    have hU_ne : U.Nonempty := ⟨z, hnot, hz⟩
    have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
    have hU_zero : volume U = 0 := by
      refine measure_mono_null (fun w hw ↦ ?_) hhReg_ae
      intro heq
      have h0 : h w = 0 := Function.notMem_support.mp fun hm ↦
        hw.1 (subset_tsupport μ (support_beltramiSource_subset hp2 hk hμm hμc hμk hcontr hm))
      exact hw.2 (heq.trans h0)
    exact hU_pos.ne' hU_zero
  have hhReg_cpt : HasCompactSupport hReg := hμc.mono' hhReg_supp
  obtain ⟨M₀, hM₀⟩ := hhReg_cont.bounded_above_of_compact_support hhReg_cpt
  exact ⟨hReg, C_re + C_im, M₀.toNNReal, hhReg_ae, hhReg_H,
    fun z ↦ (hM₀ z).trans (Real.le_coe_toNNReal M₀), hhReg_supp⟩

/-! ### Step 4: Global `C¹` regularity and pointwise Beltrami & Jacobian equations -/

/-- For smooth compactly supported `μ` with `k * ‖B_p‖ < 1` (`p > 2`), the principal Beltrami
map `principalBeltramiMap` is globally `C¹` on `ℂ`. -/
theorem contDiff_one_principalBeltramiMap {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k)
    (hμs : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ)
    (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ContDiff ℝ 1
      (principalBeltramiMap hp2 hk hμs.continuous.aestronglyMeasurable hμc hμk hcontr) := by
  set hμm := hμs.continuous.aestronglyMeasurable
  set h := beltramiSource hp2 hk hμm hμc hμk hcontr
  obtain ⟨hReg, H, M, hhReg_ae, hhReg_H, hhReg_bd, hhReg_supp⟩ :=
    exists_holder_rep_beltramiSource hp2 hk hμs hμc hμk hcontr
  have hT_eq : TauCeti.cauchyTransform h =
      fun w ↦ (Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • hReg z := by
    ext w
    rw [TauCeti.cauchyTransform_apply]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hhReg_ae] with z hz
    rw [hz]
  obtain ⟨r₀, hr₀⟩ := hμc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set r := max r₀ 0
  have hr : 0 ≤ r := le_max_right _ _
  have hhReg_ball : Function.support hReg ⊆ closedBall (0 : ℂ) r :=
    hhReg_supp.trans (hr₀.trans (closedBall_subset_closedBall (le_max_left r₀ 0)))
  set α : ℝ≥0 := 1 - (Module.finrank ℝ ℂ : ℝ≥0) / p
  have hfin : (Module.finrank ℝ ℂ : ℝ≥0) < p := by
    simpa [Complex.finrank_real_complex] using hp2
  have hα : 0 < α := tsub_pos_of_lt ((div_lt_one (zero_le.trans_lt hfin)).2 hfin)
  have hα1 : α < 1 := by
    refine tsub_lt_self zero_lt_one ?_
    have h2 : (0 : ℝ≥0) < (Module.finrank ℝ ℂ : ℝ≥0) := by
      simp [Complex.finrank_real_complex]
    exact div_pos h2 (zero_le.trans_lt hfin)
  have hT_cd : ContDiff ℝ 1 (TauCeti.cauchyTransform h) := by
    rw [contDiff_iff_contDiffAt]
    intro w
    obtain ⟨C, hC⟩ :=
      TauCeti.exists_contDiffOn_holderOnWith_fderiv_pi_inv_smul_integral_sub_inv_smul
        (F := ℂ) hα hα1 (0 : ℂ) hr (norm_nonneg w)
    obtain ⟨hcd, -, -, -⟩ := hC hhReg_ball hhReg_H hhReg_bd
    rw [hT_eq]
    exact hcd.contDiffAt (isOpen_ball.mem_nhds (by
      rw [mem_ball, dist_zero_right]; linarith))
  exact contDiff_id.add hT_cd

/-- For smooth compactly supported `μ` with `k * ‖B_p‖ < 1` (`p > 2`), the principal Beltrami
map satisfies the Beltrami equation `planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z`
at **every** point `z : ℂ`. -/
theorem beltrami_principalBeltramiMap_everywhere {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k)
    (hμs : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ)
    (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) (z : ℂ) :
    planarWirtingerDerivBar
        (principalBeltramiMap hp2 hk hμs.continuous.aestronglyMeasurable hμc hμk hcontr) z =
      μ z * planarWirtingerDeriv
        (principalBeltramiMap hp2 hk hμs.continuous.aestronglyMeasurable hμc hμk hcontr) z := by
  set hμm := hμs.continuous.aestronglyMeasurable
  set f := principalBeltramiMap hp2 hk hμm hμc hμk hcontr
  have hf_cd : ContDiff ℝ 1 f := contDiff_one_principalBeltramiMap hp2 hk hμs hμc hμk hcontr
  have hfd_cont : Continuous (fderiv ℝ f) := hf_cd.continuous_fderiv one_ne_zero
  have hdz_cont : Continuous (planarWirtingerDeriv f) := by
    have heq : planarWirtingerDeriv f =
        fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 - I * fderiv ℝ f w I) :=
      funext fun w ↦ planarWirtingerDeriv_eq_fderiv f w
    rw [heq]
    exact continuous_const.mul ((hfd_cont.clm_apply continuous_const).sub
      (continuous_const.mul (hfd_cont.clm_apply continuous_const)))
  have hdzb_cont : Continuous (planarWirtingerDerivBar f) := by
    have heq : planarWirtingerDerivBar f =
        fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + I * fderiv ℝ f w I) :=
      funext fun w ↦ planarWirtingerDerivBar_eq_fderiv f w
    rw [heq]
    exact continuous_const.mul ((hfd_cont.clm_apply continuous_const).add
      (continuous_const.mul (hfd_cont.clm_apply continuous_const)))
  have hae := ae_beltrami_principalBeltramiMap hp2 hk hμm hμc hμk hcontr
  exact congrFun (hdzb_cont.ae_eq_iff_eq volume (hμs.continuous.mul hdz_cont) |>.mp hae) z

/-- Pointwise real Jacobian formula for smooth `μ` with `‖μ z‖ ≤ k < 1`. -/
theorem det_fderiv_principalBeltramiMap {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k)
    (hμs : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ)
    (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) (z : ℂ) :
    (fderiv ℝ
        (principalBeltramiMap hp2 hk hμs.continuous.aestronglyMeasurable hμc hμk hcontr) z).det =
      (1 - ‖μ z‖ ^ 2) *
        ‖planarWirtingerDeriv
          (principalBeltramiMap hp2 hk hμs.continuous.aestronglyMeasurable hμc hμk hcontr)
          z‖ ^ 2 := by
  set hμm := hμs.continuous.aestronglyMeasurable
  set f := principalBeltramiMap hp2 hk hμm hμc hμk hcontr
  rw [det_fderiv_eq_complexJacobian_smooth f z, complexJacobian_apply,
    beltrami_principalBeltramiMap_everywhere hp2 hk hμs hμc hμk hcontr z,
    norm_mul, mul_pow]
  ring

/-- For smooth compactly supported `μ` with `‖μ z‖ ≤ k` everywhere and `k < 1`, the real
Jacobian determinant of `principalBeltramiMap` is nonnegative everywhere. -/
theorem det_fderiv_principalBeltramiMap_nonneg {k : ℝ} {μ : ℂ → ℂ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 < p) (hk : 0 ≤ k) (hk1 : k < 1)
    (hμs : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ)
    (hμk : ∀ z : ℂ, ‖μ z‖ ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) (z : ℂ) :
    0 ≤ (fderiv ℝ
        (principalBeltramiMap hp2 hk hμs.continuous.aestronglyMeasurable hμc
          (ae_of_all _ hμk) hcontr) z).det := by
  rw [det_fderiv_principalBeltramiMap hp2 hk hμs hμc (ae_of_all _ hμk) hcontr z]
  have h1 : 0 ≤ 1 - ‖μ z‖ ^ 2 := by
    have hlt : ‖μ z‖ < 1 := (hμk z).trans_lt hk1
    nlinarith [norm_nonneg (μ z)]
  exact mul_nonneg h1 (sq_nonneg _)

end Complex
