module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyTransformLp

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.Wirtinger.Regularity
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.Local.Morrey
import TauCeti.Analysis.Sobolev.TestFunctionLp.Representation
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical

/-!
# Smooth Compactly Supported Beltrami Diffeomorphisms

This module constructs global `C¹` diffeomorphisms `ψ : ℂ ≃ₜ ℂ` solving the Beltrami equation
`∂̄ ψ = ν * ∂ ψ` with hydrodynamic normalization `ψ z - z → 0` at `∞` for smooth compactly
supported Beltrami coefficients `ν ∈ C_c^∞(ℂ)` satisfying `‖ν z‖ ≤ k < 1`, together with
uniform `L^p` and inverse Morrey bounds depending only on `(k, p, R)`.

## Main declarations

- `Complex.eq_zero_of_differentiable_tendsto_cobounded_zero`: Liouville vanishing theorem for
  entire functions tending to `0` along `cobounded ℂ`.
- `Complex.det_wirtingerFDeriv`, `Complex.det_fderiv_eq_complexJacobian_sb`: real Jacobian
  determinant equals `‖∂ f‖² - ‖∂̄ f‖²`.
- `Complex.planarWirtingerDeriv_mul`, `Complex.planarWirtingerDerivBar_mul`: product rules for
  planar Wirtinger derivatives.
- `Complex.homeomorph_of_contDiff_pos_det_tendsto_sub`: Hadamard global `C¹` diffeomorphism
  theorem on `ℂ` via covering-space lifting.
- `Complex.memWkpLoc_one_of_diffQuot_eLpNorm_le`: `L^p` difference-quotient criterion for
  `W^{1,p}_loc(ℂ, ℂ)`.
- `Complex.exists_smooth_beltrami_diffeo`: existence of a global `C¹` Beltrami diffeomorphism
  solving `∂̄ ψ = ν * ∂ ψ` for smooth compactly supported `ν`.
- `Complex.exists_uniform_smooth_beltrami_bounds`: uniform displacement and inverse Morrey
  estimates independent of `ν`.
-/

public section

noncomputable section

namespace Complex

open MeasureTheory Metric Set Filter TopologicalSpace Bornology
open scoped ComplexConjugate Topology ENNReal NNReal Real ContDiff Distributions

/-! ### Section 1: Algebraic, Liouville, and Wirtinger calculus helpers -/

section Helpers

/-- Any entire function `f : ℂ → ℂ` tending to `0` along `cobounded ℂ` vanishes identically. -/
theorem eq_zero_of_differentiable_tendsto_cobounded_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hlim : Tendsto f (cobounded ℂ) (𝓝 0)) (z : ℂ) : f z = 0 := by
  have hbdd : Bornology.IsBounded (range f) := by
    have hev : ∀ᶠ w in cobounded ℂ, ‖f w‖ < 1 := by
      simpa [mem_ball_zero_iff] using hlim.eventually (ball_mem_nhds (0 : ℂ) one_pos)
    obtain ⟨r₁, -, hr₁⟩ :=
      (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 hev
    obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) r₁).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max M₁ 1, ?_⟩
    rintro _ ⟨w, rfl⟩
    rw [mem_closedBall_zero_iff]
    by_cases hw : ‖w‖ ≤ r₁
    · exact (hM₁ w (mem_closedBall_zero_iff.2 hw)).trans (le_max_left _ _)
    · exact (hr₁ (by simpa [mem_closedBall_zero_iff] using not_le.1 hw)).le.trans
        (le_max_right _ _)
  have hconst := hf.apply_eq_apply_of_bounded hbdd
  have hlim_const : Tendsto (fun _ : ℂ ↦ f z) (cobounded ℂ) (𝓝 0) :=
    hlim.congr fun w ↦ hconst w z
  exact tendsto_nhds_unique tendsto_const_nhds hlim_const

/-- The real determinant of `wirtingerFDeriv a b` equals `‖a‖ ^ 2 - ‖b‖ ^ 2`. -/
theorem det_wirtingerFDeriv (a b : ℂ) :
    LinearMap.det (wirtingerFDeriv a b).toLinearMap = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (wirtingerFDeriv a b).toLinearMap 0 0 = a.re + b.re := by
    simp [LinearMap.toMatrix_apply, wirtingerFDeriv_apply, Complex.coe_basisOneI,
      Complex.coe_basisOneI_repr]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (wirtingerFDeriv a b).toLinearMap 1 0 = a.im + b.im := by
    simp [LinearMap.toMatrix_apply, wirtingerFDeriv_apply, Complex.coe_basisOneI,
      Complex.coe_basisOneI_repr]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (wirtingerFDeriv a b).toLinearMap 0 1 = b.im - a.im := by
    simp [LinearMap.toMatrix_apply, wirtingerFDeriv_apply, Complex.coe_basisOneI,
      Complex.coe_basisOneI_repr]
    ring
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (wirtingerFDeriv a b).toLinearMap 1 1 = a.re - b.re := by
    simp [LinearMap.toMatrix_apply, wirtingerFDeriv_apply, Complex.coe_basisOneI,
      Complex.coe_basisOneI_repr]
    ring
  rw [h00, h10, h01, h11, ← Complex.normSq_eq_norm_sq a, ← Complex.normSq_eq_norm_sq b,
    Complex.normSq_apply, Complex.normSq_apply]
  ring

/-- The real Jacobian determinant of `f : ℂ → ℂ` at `z` equals `complexJacobian f z`. -/
theorem det_fderiv_eq_complexJacobian_sb (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det = complexJacobian f z := by
  change LinearMap.det (fderiv ℝ f z).toLinearMap = _
  rw [← wirtingerFDeriv_eq_fderiv f z, det_wirtingerFDeriv, complexJacobian_apply]

/-- Product rule for `planarWirtingerDeriv`. -/
theorem planarWirtingerDeriv_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDeriv (fun w ↦ f w * g w) z =
      planarWirtingerDeriv f z * g z + f z * planarWirtingerDeriv g z := by
  have hfd : HasFDerivAt (fun w ↦ f w * g w)
      (f z • fderiv ℝ g z + g z • fderiv ℝ f z) z :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv,
    planarWirtingerDeriv_eq_fderiv, hfd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Product rule for `planarWirtingerDerivBar`. -/
theorem planarWirtingerDerivBar_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDerivBar (fun w ↦ f w * g w) z =
      planarWirtingerDerivBar f z * g z + f z * planarWirtingerDerivBar g z := by
  have hfd : HasFDerivAt (fun w ↦ f w * g w)
      (f z • fderiv ℝ g z + g z • fderiv ℝ f z) z :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv,
    planarWirtingerDerivBar_eq_fderiv, hfd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The Wirtinger `∂` derivative of `cauchyTransform h` for compactly supported `C¹` `h` equals
`cauchyTransform (planarWirtingerDeriv h)`. -/
private lemma planarWirtingerDeriv_cauchyTransform_eq {h : ℂ → ℂ}
    (hc : HasCompactSupport h) (hh : ContDiff ℝ 1 h) (w : ℂ) :
    planarWirtingerDeriv (TauCeti.cauchyTransform h) w =
      TauCeti.cauchyTransform (planarWirtingerDeriv h) w := by
  have h1c : Continuous (fun z ↦ fderiv ℝ h z 1) :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hIc : Continuous (fun z ↦ fderiv ℝ h z I) :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h1s : HasCompactSupport (fun z ↦ fderiv ℝ h z 1) :=
    (hc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L 1) rfl
  have hIs : HasCompactSupport (fun z ↦ fderiv ℝ h z I) :=
    (hc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L I) rfl
  have heq : planarWirtingerDeriv h =
      (2 : ℂ)⁻¹ • ((fun z ↦ fderiv ℝ h z 1) + (-I) • (fun z ↦ fderiv ℝ h z I)) := by
    funext z
    rw [planarWirtingerDeriv_eq_fderiv]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg]
  rw [heq, TauCeti.cauchyTransform_smul,
    TauCeti.cauchyTransform_add h1c h1s (hIc.const_smul (-I)) (hIs.smul_left),
    TauCeti.cauchyTransform_smul]
  rw [planarWirtingerDeriv_eq_fderiv, hc.fderiv_cauchyTransform_apply hh w 1,
    hc.fderiv_cauchyTransform_apply hh w I]
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg]

end Helpers

/-! ### Section 2: Hadamard global `C¹` diffeomorphism theorem on `ℂ` -/

section GlobalDiffeomorphism

/-- **Hadamard global `C¹` diffeomorphism theorem on `ℂ`**: any `C¹` map `ψ : ℂ → ℂ` with
strictly positive Jacobian determinant everywhere and `ψ z - z → 0` at `∞` is a global
homeomorphism `e : ℂ ≃ₜ ℂ` with `C¹` inverse `e.symm`. -/
theorem homeomorph_of_contDiff_pos_det_tendsto_sub {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hdet : ∀ z : ℂ, 0 < (fderiv ℝ ψ z).det)
    (htend : Tendsto (fun z : ℂ ↦ ψ z - z) (cocompact ℂ) (𝓝 0)) :
    ∃ e : ℂ ≃ₜ ℂ, (e : ℂ → ℂ) = ψ ∧ ContDiff ℝ 1 (e.symm : ℂ → ℂ) := by
  -- Step 1: `ψ` is proper since `ψ z - z → 0` along `cocompact ℂ`.
  have hψ_co : Tendsto ψ (cocompact ℂ) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact] at htend ⊢
    rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).tendsto_right_iff]
    intro R _
    have h1 : ∀ᶠ z in cobounded ℂ, ‖ψ z - z‖ < 1 := by
      simpa [mem_ball_zero_iff] using htend.eventually (ball_mem_nhds (0 : ℂ) one_pos)
    have h2 : ∀ᶠ z in cobounded ℂ, R + 1 < ‖z‖ :=
      tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (R + 1))
    filter_upwards [h1, h2] with z hz1 hz2
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    have htri : ‖z‖ - ‖ψ z - z‖ ≤ ‖ψ z‖ := by
      have := norm_sub_le (ψ z) (ψ z - z)
      simpa using this
    linarith
  have hprop : IsProperMap ψ :=
    isProperMap_iff_tendsto_cocompact.2 ⟨hψ.continuous, hψ_co⟩
  -- Step 2: `ψ` is a local `C¹` diffeomorphism at every point.
  let f' : ℂ → (ℂ ≃L[ℝ] ℂ) := fun z ↦
    (fderiv ℝ ψ z).toContinuousLinearEquivOfDetNeZero (hdet z).ne'
  have hf' : ∀ z : ℂ, HasFDerivAt ψ (f' z : ℂ →L[ℝ] ℂ) z := fun z ↦ by
    simpa only [f', ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using
      (hψ.differentiable one_ne_zero z).hasFDerivAt
  let eloc : ℂ → OpenPartialHomeomorph ℂ ℂ := fun z ↦
    (hψ.contDiffAt (x := z)).toOpenPartialHomeomorph ψ (hf' z) one_ne_zero
  have heloc_coe : ∀ z : ℂ, (eloc z : ℂ → ℂ) = ψ := fun z ↦
    (hψ.contDiffAt (x := z)).toOpenPartialHomeomorph_coe (hf' z) one_ne_zero
  have heloc_mem : ∀ z : ℂ, z ∈ (eloc z).source := fun z ↦
    (hψ.contDiffAt (x := z)).mem_toOpenPartialHomeomorph_source (hf' z) one_ne_zero
  have hloc : IsLocalHomeomorphOn ψ (ψ ⁻¹' Set.univ) := fun z _ ↦
    ⟨eloc z, heloc_mem z, (heloc_coe z).symm⟩
  -- Step 3: Compact discrete fibers are finite, so `ψ` is a global covering map.
  have hfin : ∀ w ∈ (Set.univ : Set ℂ), (ψ ⁻¹' {w}).Finite := fun w _ ↦ by
    have hcpt : IsCompact (ψ ⁻¹' {w}) := hprop.isCompact_preimage isCompact_singleton
    have hdisc : IsDiscrete (ψ ⁻¹' {w}) :=
      IsDiscrete.of_openPartialHomeomorph ψ subset_rfl fun z _ ↦
        ⟨eloc z, heloc_mem z, heloc_coe z⟩
    exact hcpt.finite hdisc
  have hcov : IsCoveringMap ψ :=
    isCoveringMap_iff_isCoveringMapOn_univ.2
      (hprop.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hfin hloc)
  -- Step 4: Since `ℂ` is simply connected, lift `id` through `ψ` to obtain the global inverse.
  obtain ⟨φ, ⟨hφ0, hψφ⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id ℂ) (ψ 0) 0 rfl
  let ψcm : C(ℂ, ℂ) := ⟨ψ, hψ.continuous⟩
  obtain ⟨w0, -, huniq⟩ := hcov.existsUnique_continuousMap_lifts ψcm 0 0 rfl
  have hcomp_eq : φ.comp ψcm = ContinuousMap.id ℂ := by
    have h1 : φ.comp ψcm = w0 :=
      huniq (φ.comp ψcm) ⟨by simpa [ψcm] using hφ0, by
        ext z
        exact congrFun hψφ (ψ z)⟩
    have h2 : ContinuousMap.id ℂ = w0 :=
      huniq (ContinuousMap.id ℂ) ⟨rfl, rfl⟩
    exact h1.trans h2.symm
  let e : ℂ ≃ₜ ℂ :=
    { toFun := ψ
      invFun := φ
      left_inv := fun z ↦ by
        have := DFunLike.congr_fun hcomp_eq z
        simpa [ψcm] using this
      right_inv := fun w ↦ congrFun hψφ w
      continuous_toFun := hψ.continuous
      continuous_invFun := φ.continuous }
  -- Step 5: `e.symm` is `C¹` because it agrees locally with `eloc (e.symm w) |>.symm`.
  have hsymm_cd : ContDiff ℝ 1 (e.symm : ℂ → ℂ) := by
    rw [contDiff_iff_contDiffAt]
    intro w
    set z : ℂ := e.symm w
    have hzw : ψ z = w := e.apply_symm_apply w
    have hloc_inv : ContDiffAt ℝ 1 (eloc z).symm w := by
      have h := (hψ.contDiffAt (x := z)).to_localInverse (hf' z) one_ne_zero
      rwa [hzw] at h
    have hev : (e.symm : ℂ → ℂ) =ᶠ[𝓝 w] (eloc z).symm := by
      have hmem : w ∈ (eloc z).target := by
        rw [← hzw]
        exact (hψ.contDiffAt (x := z)).image_mem_toOpenPartialHomeomorph_target (hf' z) one_ne_zero
      filter_upwards [(eloc z).open_target.mem_nhds hmem] with y hy
      have hmap : ψ ((eloc z).symm y) = y := by
        rw [← heloc_coe z]
        exact (eloc z).right_inv hy
      have hleft : e.symm (ψ ((eloc z).symm y)) = (eloc z).symm y := e.symm_apply_apply _
      rw [hmap] at hleft
      exact hleft
    exact hloc_inv.congr_of_eventuallyEq hev
  exact ⟨e, rfl, hsymm_cd⟩

end GlobalDiffeomorphism

/-! ### Section 3: `L^p` difference-quotient criterion for `W^{1,p}_loc(ℂ, ℂ)` -/

section DiffQuotReg

/-- If `u ∈ L^p(ℂ, ℂ)` (`1 < p < ∞`) has uniformly `L^p`-bounded difference quotients along
directions `1` and `I` for small `t ≠ 0`, then `u ∈ W^{1,p}_loc(ℂ, ℂ)`. -/
theorem memWkpLoc_one_of_diffQuot_eLpNorm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) {u : ℂ → ℂ} (hu : MemLp u p volume)
    (hdiff : ∀ v : ℂ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[≠] 0,
      eLpNorm (fun z ↦ t⁻¹ • (u (z + t • v) - u z)) p volume ≤ ENNReal.ofReal C) :
    TauCeti.MemWkpLoc p ⊤ 1 u := by
  set q : ℝ≥0∞ := p.conjExponent
  have hconj : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp1.le
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  have hfact_q : Fact (1 ≤ q) := ⟨hq1.le⟩
  have hloc : LocallyIntegrableOn u (⊤ : Opens ℂ) volume := by
    rw [Opens.coe_top, locallyIntegrableOn_univ]
    exact hu.locallyIntegrable hp1.le
  have hre_loc : LocallyIntegrableOn (fun z ↦ (u z).re) (⊤ : Opens ℂ) volume :=
    Complex.reCLM.locallyIntegrableOn_comp hloc
  have him_loc : LocallyIntegrableOn (fun z ↦ (u z).im) (⊤ : Opens ℂ) volume :=
    Complex.imCLM.locallyIntegrableOn_comp hloc
  -- Step 1: Bound the distributional directional derivative against `eLpNorm φ q volume`.
  have hdist_bound : ∀ v : ℂ, ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓((⊤ : Opens ℂ), ℝ),
      ‖∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • u z‖ₑ ≤
        ENNReal.ofReal C * eLpNorm (φ : ℂ → ℝ) q volume := by
    intro v
    obtain ⟨C, hC0, hC⟩ := hdiff v
    refine ⟨C, hC0, fun φ ↦ ?_⟩
    have hφ_mem : MemLp (φ : ℂ → ℝ) q volume :=
      φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    have hre_lim :=
      TauCeti.integral_inv_mul_sub_mul_tendsto_neg_integral_lineDeriv_mul hre_loc φ v
    have him_lim :=
      TauCeti.integral_inv_mul_sub_mul_tendsto_neg_integral_lineDeriv_mul him_loc φ v
    -- Combine real and imaginary parts into the `ℂ`-valued integral limit.
    have hcomb_lim : Tendsto
        (fun t : ℝ ↦ ∫ z, (φ : ℂ → ℝ) z • (t⁻¹ • (u (z + t • v) - u z))) (𝓝[≠] 0)
        (𝓝 (-∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • u z)) := by
      have h1 : Tendsto (fun t : ℝ ↦
          (∫ z, t⁻¹ * ((u (z + t • v)).re - (u z).re) * (φ : ℂ → ℝ) z) • (1 : ℂ) +
          (∫ z, t⁻¹ * ((u (z + t • v)).im - (u z).im) * (φ : ℂ → ℝ) z) • Complex.I)
          (𝓝[≠] 0)
          (𝓝 ((-∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v * (u z).re) • (1 : ℂ) +
            (-∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v * (u z).im) • Complex.I)) :=
        (hre_lim.smul_const (1 : ℂ)).add (him_lim.smul_const Complex.I)
      have hrhs : (-∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v * (u z).re) • (1 : ℂ) +
          (-∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v * (u z).im) • Complex.I =
          -∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • u z := by
        have hint_d : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z v • u z) volume :=
          TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hloc φ v
        have hre_eq : ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v * (u z).re =
            Complex.reCLM (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • u z) := by
          rw [← Complex.reCLM.integral_comp_comm hint_d]
          congr 1 with z
          simp
        have him_eq : ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v * (u z).im =
            Complex.imCLM (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • u z) := by
          rw [← Complex.imCLM.integral_comp_comm hint_d]
          congr 1 with z
          simp
        rw [hre_eq, him_eq]
        apply Complex.ext <;> simp
      rw [hrhs] at h1
      refine h1.congr fun t ↦ ?_
      have hu_t : MemLp (fun z ↦ t⁻¹ • (u (z + t • v) - u z)) p volume :=
        ((hu.comp_measurePreserving (measurePreserving_add_right volume (t • v))).sub hu).const_smul
          t⁻¹
      have hint_t : Integrable (fun z ↦ (φ : ℂ → ℝ) z • (t⁻¹ • (u (z + t • v) - u z))) volume := by
        let _ : ENNReal.HolderTriple q p 1 := ⟨by
          rw [add_comm, hconj.inv_add_inv_eq_one, inv_one]⟩
        rw [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_pos one_pos]
        have hle' : eLpNorm (fun z ↦ (φ : ℂ → ℝ) z • (t⁻¹ • (u (z + t • v) - u z))) 1 volume ≤
            eLpNorm (φ : ℂ → ℝ) q volume *
              eLpNorm (fun z ↦ t⁻¹ • (u (z + t • v) - u z)) p volume := by
          simpa using eLpNorm_le_eLpNorm_mul_eLpNorm (p := q) (q := p) (r := 1)
            (fun (a : ℝ) (b : ℂ) ↦ a • b) 1 continuous_smul
            hφ_mem.aestronglyMeasurable hu_t.aestronglyMeasurable
            (ae_of_all _ fun _ ↦ by simp)
        exact hle'.trans_lt (ENNReal.mul_lt_top hφ_mem.eLpNorm_lt_top hu_t.eLpNorm_lt_top)
      have hre_t : ∫ z, t⁻¹ * ((u (z + t • v)).re - (u z).re) * (φ : ℂ → ℝ) z =
          Complex.reCLM (∫ z, (φ : ℂ → ℝ) z • (t⁻¹ • (u (z + t • v) - u z))) := by
        rw [← Complex.reCLM.integral_comp_comm hint_t]
        congr 1 with z
        simp only [Complex.reCLM_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re]
        ring
      have him_t : ∫ z, t⁻¹ * ((u (z + t • v)).im - (u z).im) * (φ : ℂ → ℝ) z =
          Complex.imCLM (∫ z, (φ : ℂ → ℝ) z • (t⁻¹ • (u (z + t • v) - u z))) := by
        rw [← Complex.imCLM.integral_comp_comm hint_t]
        congr 1 with z
        simp only [Complex.imCLM_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im]
        ring
      rw [hre_t, him_t]
      apply Complex.ext <;> simp
    -- Pass the Hölder bound to the limit as `t → 0` (`t ≠ 0`).
    have henorm_lim : Tendsto
        (fun t : ℝ ↦ ‖∫ z, (φ : ℂ → ℝ) z • (t⁻¹ • (u (z + t • v) - u z))‖ₑ) (𝓝[≠] 0)
        (𝓝 ‖∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • u z‖ₑ) := by
      have h := ((continuous_eNorm (E := ℂ)).tendsto _).comp hcomb_lim
      simpa [Function.comp_def, eNorm_neg] using h
    refine le_of_tendsto henorm_lim ?_
    filter_upwards [hC] with t ht
    have hu_t : MemLp (fun z ↦ t⁻¹ • (u (z + t • v) - u z)) p volume :=
      ((hu.comp_measurePreserving (measurePreserving_add_right volume (t • v))).sub hu).const_smul
        t⁻¹
    let _ : ENNReal.HolderTriple q p 1 := ⟨by
      rw [add_comm, hconj.inv_add_inv_eq_one, inv_one]⟩
    have hprod_meas : AEStronglyMeasurable
        (fun z ↦ (φ : ℂ → ℝ) z • (t⁻¹ • (u (z + t • v) - u z))) volume :=
      hφ_mem.aestronglyMeasurable.smul hu_t.aestronglyMeasurable
    calc ‖∫ z, (φ : ℂ → ℝ) z • (t⁻¹ • (u (z + t • v) - u z))‖ₑ
        ≤ ∫⁻ z, ‖(φ : ℂ → ℝ) z • (t⁻¹ • (u (z + t • v) - u z))‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ = eLpNorm (fun z ↦ (φ : ℂ → ℝ) z • (t⁻¹ • (u (z + t • v) - u z))) 1 volume :=
          (eLpNorm_one_eq_lintegral_eNorm hprod_meas).symm
      _ ≤ eLpNorm (φ : ℂ → ℝ) q volume *
            eLpNorm (fun z ↦ t⁻¹ • (u (z + t • v) - u z)) p volume := by
          simpa using eLpNorm_le_eLpNorm_mul_eLpNorm (p := q) (q := p) (r := 1)
            (fun (a : ℝ) (b : ℂ) ↦ a • b) 1 continuous_smul
            hφ_mem.aestronglyMeasurable hu_t.aestronglyMeasurable
            (ae_of_all _ fun _ ↦ by simp)
      _ ≤ eLpNorm (φ : ℂ → ℝ) q volume * ENNReal.ofReal C := by gcongr
      _ = ENNReal.ofReal C * eLpNorm (φ : ℂ → ℝ) q volume := mul_comm _ _
  -- Step 2: Represent the weak directional derivatives in `L^p(ℂ)` and glue to `HasWeakFDerivOn`.
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.exists_eLpNorm_le_hasWeakLineDerivOn_of_enorm_integral_lineDeriv_smul_le
      (μ := volume) (Ω := (⊤ : Opens ℂ)) (G := ℂ) (p := p) (q := q) hq_top
  obtain ⟨C₁, _, hC₁⟩ := hdist_bound 1
  obtain ⟨CI, _, hCI⟩ := hdist_bound I
  obtain ⟨g₁, hg₁, hg₁n⟩ := hC₀ u hloc 1 (ENNReal.ofReal C₁) ENNReal.ofReal_ne_top hC₁
  obtain ⟨gI, hgI, hgIn⟩ := hC₀ u hloc I (ENNReal.ofReal CI) ENNReal.ofReal_ne_top hCI
  let D : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
    Complex.reCLM.smulRight (g₁ z) + Complex.imCLM.smulRight (gI z)
  have hD : TauCeti.HasWeakFDerivOn volume ⊤ u D := by
    refine Complex.basisOneI.hasWeakFDerivOn_of_forall hloc fun i ↦ ?_
    fin_cases i
    · simpa [D] using hg₁
    · simpa [D] using hgI
  have hg₁_p : MemLp g₁ p volume := by
    have : eLpNorm g₁ p (volume.restrict ((⊤ : Opens ℂ) : Set ℂ)) < ⊤ :=
      hg₁n.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
    simpa [memLp_iff_eLpNorm_of_pos hp1.bot_lt] using this
  have hgI_p : MemLp gI p volume := by
    have : eLpNorm gI p (volume.restrict ((⊤ : Opens ℂ) : Set ℂ)) < ⊤ :=
      hgIn.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
    simpa [memLp_iff_eLpNorm_of_pos hp1.bot_lt] using this
  have hD_p : MemLp D p volume := by
    have hmD : AEStronglyMeasurable D volume :=
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ ℂ
        Complex.reCLM).continuous.comp_aestronglyMeasurable
          hg₁_p.aestronglyMeasurable).add
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ ℂ
          Complex.imCLM).continuous.comp_aestronglyMeasurable
            hgI_p.aestronglyMeasurable)
    refine (hg₁_p.norm.add hgI_p.norm).mono' hmD (ae_of_all _ fun z ↦ ?_)
    have hre_le : ‖Complex.reCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        simpa [Complex.reCLM_apply, Real.norm_eq_abs] using Complex.abs_re_le_norm w
    have him_le : ‖Complex.imCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        simpa [Complex.imCLM_apply, Real.norm_eq_abs] using Complex.abs_im_le_norm w
    calc ‖D z‖
        ≤ ‖Complex.reCLM.smulRight (g₁ z)‖ + ‖Complex.imCLM.smulRight (gI z)‖ := norm_add_le _ _
      _ = ‖Complex.reCLM‖ * ‖g₁ z‖ + ‖Complex.imCLM‖ * ‖gI z‖ := by
          simp [ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ 1 * ‖g₁ z‖ + 1 * ‖gI z‖ := by gcongr
      _ = ‖g₁ z‖ + ‖gI z‖ := by ring
  change TauCeti.MemWkpLoc p ((⊤ : Opens ℂ) : Set ℂ) (0 + 1) u
  rw [TauCeti.memWkpLoc_succ_iff_of_isOpen]
  refine ⟨TauCeti.memLpLoc_iff.2 fun K _ _ ↦ hu.mono_measure Measure.restrict_le_self,
    D, hD, TauCeti.memWkpLoc_zero_iff.2 (TauCeti.memLpLoc_iff.2 fun K _ _ ↦
      hD_p.mono_measure Measure.restrict_le_self)⟩

end DiffQuotReg

/-! ### Section 4: Smooth Beltrami diffeomorphisms and uniform inverse Morrey bounds -/

section SmoothBeltrami

/-- For any smooth compactly supported Beltrami coefficient `ν ∈ C_c^∞(ℂ)` with `‖ν z‖ ≤ k < 1`,
`support ν ⊆ closedBall 0 R`, and `2 < p < ∞` satisfying `k * ‖beurlingLp p‖ < 1`, there exists
a global `C¹` diffeomorphism `ψ : ℂ ≃ₜ ℂ` with `C¹` inverse solving `∂̄ ψ = ν * ∂ ψ` everywhere
and normalized by `ψ z = z + cauchyTransform (∂̄ ψ) z`. -/
theorem exists_smooth_beltrami_diffeo {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    {ν : ℂ → ℂ} (hν_cd : ContDiff ℝ ∞ ν) (hν_supp : Function.support ν ⊆ closedBall 0 R)
    (hν_le : ∀ z : ℂ, ‖ν z‖ ≤ k)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hp_gt2 : 2 < p)
    (hkB : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1) :
    ∃ ψ : ℂ ≃ₜ ℂ,
      ContDiff ℝ 1 (ψ : ℂ → ℂ) ∧
      ContDiff ℝ 1 (ψ.symm : ℂ → ℂ) ∧
      (∀ z : ℂ, 0 < complexJacobian ψ z) ∧
      (∀ z : ℂ, planarWirtingerDerivBar ψ z = ν z * planarWirtingerDeriv ψ z) ∧
      Tendsto (fun z : ℂ ↦ ψ z - z) (cocompact ℂ) (𝓝 0) ∧
      (∀ z : ℂ, ψ z = z + TauCeti.cauchyTransform (planarWirtingerDerivBar ψ) z) ∧
      Function.support (planarWirtingerDerivBar ψ) ⊆ closedBall 0 R ∧
      (∃ hbar_p : MemLp (planarWirtingerDerivBar ψ) p volume,
        ∀ᵐ z : ℂ ∂volume, planarWirtingerDerivBar ψ z =
          ν z * (1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
            (hbar_p.toLp (planarWirtingerDerivBar ψ)) z)) ∧
      (∀ w : ℂ, ψ.symm w = w + TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm) w) ∧
      (∀ w : ℂ, ‖planarWirtingerDerivBar ψ.symm w‖ ≤ k * ‖planarWirtingerDeriv ψ.symm w‖) ∧
      (∀ w : ℂ, ψ.symm w ∉ closedBall 0 R → planarWirtingerDerivBar ψ.symm w = 0) := by
  have hν_cpt : HasCompactSupport ν :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hν_supp
  -- Step 1: Set `g = ∂ ν` and solve `u = g + ν * B_p u` in `Lp ℂ p volume`.
  let g : ℂ → ℂ := planarWirtingerDeriv ν
  have hg_cd : ContDiff ℝ ∞ g := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ ν) := hν_cd.fderiv_right (by simp)
    have h1 : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ ν z 1) :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp hfd
    have hI : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ ν z I) :=
      (ContinuousLinearMap.apply ℝ ℂ I).contDiff.comp hfd
    have heq : g = fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ ν z 1 - I * fderiv ℝ ν z I) :=
      funext (planarWirtingerDeriv_eq_fderiv ν)
    rw [heq]
    exact contDiff_const.mul (h1.sub (contDiff_const.mul hI))
  have hg_supp : Function.support g ⊆ closedBall 0 R := fun z hz ↦ by
    by_contra hnot
    apply hz
    have h0 : ν =ᶠ[𝓝 z] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
      exact Function.notMem_support.1 fun h' ↦ hw (hν_supp h')
    simpa [g] using h0.planarWirtingerDeriv
  have hg_cpt : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hg_supp
  have hg_p : MemLp g p volume := hg_cd.continuous.memLp_of_hasCompactSupport hg_cpt
  have hν_top : MemLp ν ∞ volume :=
    memLp_top_of_bound hν_cd.continuous.aestronglyMeasurable k (ae_of_all _ hν_le)
  set ν_inf : Lp ℂ ∞ (volume : Measure ℂ) := hν_top.toLp ν
  have hν_inf_norm : ‖ν_inf‖ ≤ k := by
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal hk0 ?_
    rw [eLpNorm_exponent_top hν_cd.continuous.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ hν_le)
  set mul_ν : Lp ℂ p (volume : Measure ℂ) →L[ℂ] Lp ℂ p (volume : Measure ℂ) :=
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ p p ν_inf
  have hmul_le : ∀ w : Lp ℂ p (volume : Measure ℂ), ‖mul_ν w‖ ≤ k * ‖w‖ := fun w ↦ by
    have hcoe : (mul_ν w : ℂ → ℂ) =ᵐ[volume] (ν_inf • w : Lp ℂ p (volume : Measure ℂ)) := by
      filter_upwards [
        (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := p) ν_inf w,
        MeasureTheory.Lp.coeFn_lpSMul (r := p) ν_inf w] with z h1 h2
      dsimp only [mul_ν]
      rw [ContinuousLinearMap.holderL_apply_apply, h1, h2]
      rfl
    have hEq : mul_ν w = (ν_inf • w : Lp ℂ p (volume : Measure ℂ)) := Lp.ext hcoe
    rw [hEq]
    exact (MeasureTheory.Lp.norm_smul_le ν_inf w).trans
      (mul_le_mul_of_nonneg_right hν_inf_norm (norm_nonneg w))
  set K_p : ℝ≥0 := ⟨k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖, by positivity⟩
  have hKp_lt : K_p < 1 := by exact_mod_cast hkB
  let Φ : Lp ℂ p (volume : Measure ℂ) → Lp ℂ p (volume : Measure ℂ) :=
    fun v ↦ hg_p.toLp g + mul_ν (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top v)
  have hΦ_contr : ContractingWith K_p Φ := by
    refine ⟨hKp_lt, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : Φ v₁ - Φ v₂ =
        mul_ν (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (v₁ - v₂)) := by
      simp [Φ, map_sub]
    rw [hsub]
    calc ‖mul_ν (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (v₁ - v₂))‖
        ≤ k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (v₁ - v₂)‖ := hmul_le _
      _ ≤ k * (‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ * ‖v₁ - v₂‖) := by
          gcongr
          exact (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top).le_opNorm _
      _ = (K_p : ℝ) * ‖v₁ - v₂‖ := by
          change k * (‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ * ‖v₁ - v₂‖) =
            (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) * ‖v₁ - v₂‖
          ring
  set u : Lp ℂ p (volume : Measure ℂ) := hΦ_contr.fixedPoint Φ
  have hu_fix : Φ u = u := hΦ_contr.fixedPoint_isFixedPt
  have hu_ae : (u : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ g z + ν z * TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u z := by
    have h1 : (Φ u : ℂ → ℂ) =ᵐ[volume] u := by rw [hu_fix]
    filter_upwards [h1,
      Lp.coeFn_add (hg_p.toLp g) (mul_ν (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u)),
      hg_p.coeFn_toLp,
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := p) ν_inf
        (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u),
      hν_top.coeFn_toLp] with z h1 h2 h3 h4 h5
    rw [← h1, h2, Pi.add_apply, h3]
    dsimp only [mul_ν]
    rw [ContinuousLinearMap.holderL_apply_apply, h4, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, h5]
  -- Define `u₀` supported in `closedBall 0 R` and equal to `u` a.e.
  let u₀ : ℂ → ℂ := (closedBall 0 R).indicator (u : ℂ → ℂ)
  have hu₀_ae : u₀ =ᵐ[volume] (u : ℂ → ℂ) := by
    filter_upwards [hu_ae] with z hz
    by_cases hzm : z ∈ closedBall 0 R
    · exact indicator_of_mem hzm _
    · dsimp only [u₀]
      rw [indicator_of_notMem hzm, hz]
      have hg0 : g z = 0 := Function.notMem_support.1 fun h' ↦ hzm (hg_supp h')
      have hν0 : ν z = 0 := Function.notMem_support.1 fun h' ↦ hzm (hν_supp h')
      simp [hg0, hν0]
  have hu₀_p : MemLp u₀ p volume := (Lp.memLp u).ae_eq hu₀_ae.symm
  have hu₀_supp : Function.support u₀ ⊆ closedBall 0 R := fun z hz ↦ by
    by_contra hnot
    exact hz (indicator_of_notMem hnot _)
  -- Step 2: Uniform `L^p` bound on difference quotients of `u₀`, hence `u₀ ∈ W^{1,p}_loc(ℂ)`.
  obtain ⟨Lν, hLν⟩ := hν_cd.lipschitzWith_of_hasCompactSupport hν_cpt (by simp)
  obtain ⟨Lg, hLg⟩ := hg_cd.lipschitzWith_of_hasCompactSupport hg_cpt (by simp)
  have hu₀_w1p : TauCeti.MemWkpLoc p ⊤ 1 u₀ := by
    refine memWkpLoc_one_of_diffQuot_eLpNorm_le hp1 hp_top hu₀_p fun v ↦ ?_
    set Bg : ℝ := (Lg : ℝ) * ‖v‖ * (volume (closedBall (0 : ℂ) (R + ‖v‖))).toReal ^ (1 / p.toReal)
    set Bν : ℝ := (Lν : ℝ) * ‖v‖ * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u‖
    set C : ℝ := (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖)⁻¹ * (Bg + Bν)
    have hdenom : 0 < 1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ := sub_pos.2 hkB
    have hC0 : 0 ≤ C := by positivity
    refine ⟨C, hC0, ?_⟩
    have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ |t| ≤ 1 := by
      refine eventually_nhdsWithin_iff.2 ?_
      filter_upwards [closedBall_mem_nhds (0 : ℝ) zero_lt_one] with t ht ht0
      exact ⟨ht0, by simpa [Real.dist_eq] using ht⟩
    filter_upwards [hsmall] with t ⟨ht0, ht1⟩
    set h : ℂ := t • v
    set wt : Lp ℂ p (volume : Measure ℂ) := t⁻¹ • (volume.translateLp p h u - u)
    -- Show `eLpNorm (Δ_t u₀) p = ENNReal.ofReal ‖wt‖`.
    have hwt_eq : eLpNorm (fun z ↦ t⁻¹ • (u₀ (z + t • v) - u₀ z)) p volume =
        ENNReal.ofReal ‖wt‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top wt)]
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_smul t⁻¹ (volume.translateLp p h u - u),
        Lp.coeFn_sub (volume.translateLp p h u) u,
        Measure.coeFn_translateLp h u,
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hu₀_ae,
        hu₀_ae] with z h1 h2 h3 h4 h5
      rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, Function.comp_apply, h4, h5]
    rw [hwt_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    -- Compute the `L^p` difference-quotient equation for `wt`.
    let Δg : ℂ → ℂ := fun z ↦ t⁻¹ • (g (z + h) - g z)
    let Δν : ℂ → ℂ := fun z ↦ t⁻¹ • (ν (z + h) - ν z)
    have hΔg_bd : ∀ z, ‖Δg z‖ ≤ (Lg : ℝ) * ‖v‖ := fun z ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      have hlip := hLg.norm_sub_le (z + h) z
      simp only [add_sub_cancel_left, h, norm_smul, Real.norm_eq_abs] at hlip
      have : |t|⁻¹ * ‖g (z + t • v) - g z‖ ≤ |t|⁻¹ * ((Lg : ℝ) * (|t| * ‖v‖)) := by
        gcongr
      calc |t|⁻¹ * ‖g (z + t • v) - g z‖
          ≤ |t|⁻¹ * ((Lg : ℝ) * (|t| * ‖v‖)) := this
        _ = (Lg : ℝ) * ‖v‖ := by field_simp [abs_ne_zero.2 ht0]
    have hΔg_supp : Function.support Δg ⊆ closedBall 0 (R + ‖v‖) := fun z hz ↦ by
      by_contra hnot
      apply hz
      have hzR : z ∉ closedBall 0 R := fun h' ↦
        hnot (closedBall_subset_closedBall (by linarith [norm_nonneg v]) h')
      have hzhR : z + h ∉ closedBall 0 R := by
        rw [mem_closedBall_zero_iff, not_le] at hnot ⊢
        have hhn : ‖h‖ ≤ ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg v) ht1
        have := norm_sub_le (z + h) h
        simp only [add_sub_cancel_right] at this
        linarith
      simp [Δg, Function.notMem_support.1 fun h' ↦ hzR (hg_supp h'),
        Function.notMem_support.1 fun h' ↦ hzhR (hg_supp h')]
    have hΔg_p : MemLp Δg p volume := by
      have hm : AEStronglyMeasurable Δg volume :=
        (((hg_cd.continuous.comp (continuous_id.add continuous_const)).sub
          hg_cd.continuous).const_smul t⁻¹).aestronglyMeasurable
      have hind : MemLp ((closedBall (0 : ℂ) (R + ‖v‖)).indicator fun _ ↦ (Lg : ℝ) * ‖v‖) p
          volume :=
        memLp_indicator_const _ isClosed_closedBall.measurableSet.nullMeasurableSet _
          (.inr measure_closedBall_lt_top.ne)
      refine hind.mono' hm (ae_of_all _ fun z ↦ ?_)
      by_cases hzm : z ∈ closedBall 0 (R + ‖v‖)
      · simpa [hzm] using hΔg_bd z
      · simp [hzm, Function.notMem_support.1 fun h' ↦ hzm (hΔg_supp h')]
    have hΔg_norm : ‖hΔg_p.toLp Δg‖ ≤ Bg := by
      rw [Lp.norm_toLp]
      have hle : eLpNorm Δg p volume ≤
          ENNReal.ofReal ((Lg : ℝ) * ‖v‖) *
            volume (closedBall (0 : ℂ) (R + ‖v‖)) ^ (1 / p.toReal) := by
        have hind_norm : eLpNorm ((closedBall (0 : ℂ) (R + ‖v‖)).indicator
            fun _ ↦ (Lg : ℝ) * ‖v‖) p volume =
            ENNReal.ofReal ((Lg : ℝ) * ‖v‖) *
              volume (closedBall (0 : ℂ) (R + ‖v‖)) ^ (1 / p.toReal) := by
          rw [eLpNorm_indicator_const isClosed_closedBall.measurableSet.nullMeasurableSet
            hp1.ne_bot hp_top]
          simp [Real.eNorm_eq_ofReal (by positivity : (0 : ℝ) ≤ (Lg : ℝ) * ‖v‖)]
        rw [← hind_norm]
        refine eLpNorm_mono_ae hΔg_p.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
        by_cases hzm : z ∈ closedBall 0 (R + ‖v‖)
        · simpa [hzm, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (Lg : ℝ) * ‖v‖)] using
            hΔg_bd z
        · simp [hzm, Function.notMem_support.1 fun h' ↦ hzm (hΔg_supp h')]
      have hfin : ENNReal.ofReal ((Lg : ℝ) * ‖v‖) *
          volume (closedBall (0 : ℂ) (R + ‖v‖)) ^ (1 / p.toReal) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne)
      refine (ENNReal.toReal_mono hfin hle).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow]
    have hΔν_bd : ∀ z, ‖Δν z‖ ≤ (Lν : ℝ) * ‖v‖ := fun z ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      have hlip := hLν.norm_sub_le (z + h) z
      simp only [add_sub_cancel_left, h, norm_smul, Real.norm_eq_abs] at hlip
      have : |t|⁻¹ * ‖ν (z + t • v) - ν z‖ ≤ |t|⁻¹ * ((Lν : ℝ) * (|t| * ‖v‖)) := by gcongr
      calc |t|⁻¹ * ‖ν (z + t • v) - ν z‖
          ≤ |t|⁻¹ * ((Lν : ℝ) * (|t| * ‖v‖)) := this
        _ = (Lν : ℝ) * ‖v‖ := by field_simp [abs_ne_zero.2 ht0]
    have hΔν_top : MemLp Δν ∞ volume :=
      memLp_top_of_bound
        ((((hν_cd.continuous.comp (continuous_id.add continuous_const)).sub
          hν_cd.continuous).const_smul t⁻¹).aestronglyMeasurable)
        ((Lν : ℝ) * ‖v‖) (ae_of_all _ hΔν_bd)
    set Δν_inf : Lp ℂ ∞ (volume : Measure ℂ) := hΔν_top.toLp Δν
    have hΔν_inf_norm : ‖Δν_inf‖ ≤ (Lν : ℝ) * ‖v‖ := by
      rw [Lp.norm_toLp]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [eLpNorm_exponent_top hΔν_top.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ hΔν_bd)
    set Btr : Lp ℂ p (volume : Measure ℂ) :=
      volume.translateLp p h (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u)
    have hBtr_norm : ‖Btr‖ = ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u‖ :=
      (volume.translateLp p h).norm_map _
    -- Algebraic `Lp` identity: `wt = Δg + Δν_inf • Btr + mul_ν (B_p wt)`.
    have hwt_id : wt = hΔg_p.toLp Δg + (Δν_inf • Btr : Lp ℂ p (volume : Measure ℂ)) +
        mul_ν (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top wt) := by
      have hB_wt : TauCeti.beurlingLp (F := ℂ) p hp1 hp_top wt =
          t⁻¹ • (Btr - TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u) := by
        dsimp only [wt, Btr]
        have hsm : TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
            (t⁻¹ • (volume.translateLp p h u - u)) =
            t⁻¹ • TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (volume.translateLp p h u - u) :=
          ((TauCeti.beurlingLp (F := ℂ) p hp1 hp_top).restrictScalars ℝ).map_smul t⁻¹ _
        rw [hsm, map_sub, beurlingLp_translateLp]
      apply Lp.ext
      filter_upwards [
        Lp.coeFn_smul t⁻¹ (volume.translateLp p h u - u),
        Lp.coeFn_sub (volume.translateLp p h u) u,
        Measure.coeFn_translateLp h u,
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hu_ae,
        hu_ae,
        Lp.coeFn_add (hΔg_p.toLp Δg + (Δν_inf • Btr : Lp ℂ p (volume : Measure ℂ)))
          (mul_ν (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top wt)),
        Lp.coeFn_add (hΔg_p.toLp Δg) (Δν_inf • Btr : Lp ℂ p (volume : Measure ℂ)),
        hΔg_p.coeFn_toLp,
        MeasureTheory.Lp.coeFn_lpSMul (r := p) Δν_inf Btr,
        hΔν_top.coeFn_toLp,
        Measure.coeFn_translateLp h (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u),
        (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := p) ν_inf
          (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top wt),
        hν_top.coeFn_toLp,
        (show (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top wt : ℂ → ℂ) =ᵐ[volume]
            (t⁻¹ • (Btr - TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u) :
              Lp ℂ p (volume : Measure ℂ)) by rw [hB_wt]),
        Lp.coeFn_smul t⁻¹ (Btr - TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u),
        Lp.coeFn_sub Btr (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u)] with
          z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
      rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, Function.comp_apply, h4, h5,
        h6, Pi.add_apply, h7, Pi.add_apply, h8, h9, Pi.smul_apply', h10]
      dsimp only [mul_ν]
      rw [ContinuousLinearMap.holderL_apply_apply, h12, ContinuousLinearMap.lsmul_apply,
        smul_eq_mul, h13, h14, h15, Pi.smul_apply, h16, Pi.sub_apply, h11, Function.comp_apply]
      simp only [Δg, Δν, Complex.real_smul, smul_eq_mul]
      ring
    -- Take norms and solve the contraction inequality for `‖wt‖`.
    have hwt_le : ‖wt‖ ≤ Bg + Bν +
        (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) * ‖wt‖ := by
      have htri : ‖wt‖ ≤ ‖hΔg_p.toLp Δg‖ + ‖(Δν_inf • Btr : Lp ℂ p (volume : Measure ℂ))‖ +
          ‖mul_ν (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top wt)‖ := by
        calc ‖wt‖
            = ‖hΔg_p.toLp Δg + (Δν_inf • Btr : Lp ℂ p (volume : Measure ℂ)) +
                mul_ν (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top wt)‖ := by conv_lhs => rw [hwt_id]
          _ ≤ ‖hΔg_p.toLp Δg + (Δν_inf • Btr : Lp ℂ p (volume : Measure ℂ))‖ +
                ‖mul_ν (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top wt)‖ := norm_add_le _ _
          _ ≤ ‖hΔg_p.toLp Δg‖ + ‖(Δν_inf • Btr : Lp ℂ p (volume : Measure ℂ))‖ +
                ‖mul_ν (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top wt)‖ := by
              gcongr; exact norm_add_le _ _
      have hterm2 : ‖(Δν_inf • Btr : Lp ℂ p (volume : Measure ℂ))‖ ≤ Bν := by
        calc ‖(Δν_inf • Btr : Lp ℂ p (volume : Measure ℂ))‖
            ≤ ‖Δν_inf‖ * ‖Btr‖ := MeasureTheory.Lp.norm_smul_le Δν_inf Btr
          _ ≤ ((Lν : ℝ) * ‖v‖) * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u‖ := by
              rw [hBtr_norm]; gcongr
          _ = Bν := rfl
      have hterm3 : ‖mul_ν (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top wt)‖ ≤
          (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) * ‖wt‖ := by
        calc ‖mul_ν (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top wt)‖
            ≤ k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top wt‖ := hmul_le _
          _ ≤ k * (‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ * ‖wt‖) := by
              gcongr; exact (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top).le_opNorm _
          _ = (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) * ‖wt‖ := by ring
      linarith
    have hmul_wt : (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) * ‖wt‖ ≤ Bg + Bν := by
      linarith
    rw [show C = (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖)⁻¹ * (Bg + Bν) from rfl,
      ← div_eq_inv_mul, le_div_iff₀' hdenom]
    exact hmul_wt
  -- Step 3: Set `σ = cauchyTransform u₀`; elliptic regularity + Morrey give `ContDiff ℝ 1 σ`.
  let σ : ℂ → ℂ := TauCeti.cauchyTransform u₀
  have hσ_cont : Continuous σ := continuous_cauchyTransform_of_memLp_sb hp_gt2 hp_top hu₀_p hu₀_supp
  have hσ_lim : Tendsto σ (cobounded ℂ) (𝓝 0) :=
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      hu₀_supp).tendsto_cauchyTransform_cobounded
      (integrable_of_memLp_of_support_subset hp1.le hu₀_p hu₀_supp)
  have hσ_bar : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ σ u₀ :=
    hasWeakConjWirtingerDerivOn_cauchyTransform_of_memLp hp1 hu₀_p hu₀_supp
  have hσ_loc_p : TauCeti.MemLpLoc p (⊤ : Opens ℂ) σ := by
    refine TauCeti.memLpLoc_iff.2 fun K _ hK ↦ ?_
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hσ_cont.continuousOn
    have hind : MemLp (K.indicator fun _ ↦ M) p (volume.restrict K) :=
      (memLp_indicator_const p hK.measurableSet.nullMeasurableSet M
        (.inr hK.measure_lt_top.ne)).mono_measure Measure.restrict_le_self
    refine hind.mono' hσ_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    simpa [hz] using hM z hz
  have hσ_w2p : TauCeti.MemWkpLoc p (⊤ : Opens ℂ) 2 σ :=
    hσ_bar.memWkpLoc_succ hp1 hp_top hσ_loc_p hu₀_w1p
  have hσ_cd : ContDiff ℝ 1 σ := by
    have hσ_w2p' : TauCeti.MemWkpLoc p ((⊤ : Opens ℂ) : Set ℂ) (1 + 1) σ := hσ_w2p
    rw [TauCeti.memWkpLoc_succ_iff_of_isOpen] at hσ_w2p'
    obtain ⟨_, Dσ, hDσ_weak, hDσ_w1p⟩ := hσ_w2p'
    set Dσ_pr : ℂ → ℂ →L[ℝ] ℂ := TauCeti.MeasureTheory.preciseRepresentative volume Dσ
    have hDσ_cont : ContinuousOn Dσ_pr (⊤ : Opens ℂ) :=
      hDσ_w1p.continuousOn_preciseRepresentative hp_gt2
    have hDσ_ae : Dσ =ᵐ[volume.restrict ((⊤ : Opens ℂ) : Set ℂ)] Dσ_pr :=
      hDσ_w1p.memLpLoc.ae_eq_preciseRepresentative hp1.le
    have hDσ_weak_pr : TauCeti.HasWeakFDerivOn volume ⊤ σ Dσ_pr :=
      hDσ_weak.congr_ae_deriv hDσ_ae
    have hcd_on : ContDiffOn ℝ ((0 : ℕ∞) + 1 : ℕ∞ω) σ (⊤ : Opens ℂ) :=
      hDσ_weak_pr.contDiffOn_succ hσ_cont.continuousOn (contDiffOn_zero.2 hDσ_cont)
    simpa [Opens.coe_top, contDiffOn_univ] using hcd_on
  -- Identify `∂̄ σ = g + ν * ∂ σ` everywhere (by continuity from the a.e. identity).
  have hσ_eq : ∀ z : ℂ, planarWirtingerDerivBar σ z = g z + ν z * planarWirtingerDeriv σ z := by
    have hweak_cl : TauCeti.HasWeakFDerivOn volume ⊤ σ (fderiv ℝ σ) :=
      TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := ⊤)
        ((hσ_cd.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
        (fun z _ ↦ hσ_cd.differentiable one_ne_zero z)
    have hweak_T := hasWeakFDerivOn_cauchyTransform_of_memLp hp1 hp_top hu₀_p hu₀_supp
    have hD_ae : fderiv ℝ σ =ᵐ[volume] fun z ↦
        wirtingerFDeriv (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hu₀_p.toLp u₀) z) (u₀ z) := by
      simpa using hweak_cl.ae_eq hweak_T
    have hto_eq : hu₀_p.toLp u₀ = u := Lp.ext (hu₀_p.coeFn_toLp.trans hu₀_ae)
    rw [hto_eq] at hD_ae
    have hae_eq : planarWirtingerDerivBar σ =ᵐ[volume]
        fun z ↦ g z + ν z * planarWirtingerDeriv σ z := by
      filter_upwards [hD_ae, hu₀_ae, hu_ae] with z hz hu₀z huz
      have h1 := ContinuousLinearMap.ext_iff.1 hz 1
      have hI := ContinuousLinearMap.ext_iff.1 hz I
      simp only [wirtingerFDeriv_apply, map_one, Complex.conj_I] at h1 hI
      have hbar_z : planarWirtingerDerivBar σ z = u₀ z := by
        rw [planarWirtingerDerivBar_eq_fderiv, h1, hI]
        ring_nf
        simp
        ring
      have hpart_z : planarWirtingerDeriv σ z = TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u z := by
        rw [planarWirtingerDeriv_eq_fderiv, h1, hI]
        ring_nf
        simp
        ring
      rw [hbar_z, hpart_z, hu₀z, huz]
    have hcL : Continuous (planarWirtingerDerivBar σ) := by
      have heq : planarWirtingerDerivBar σ =
          fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ σ z 1 + I * fderiv ℝ σ z I) :=
        funext (planarWirtingerDerivBar_eq_fderiv σ)
      rw [heq]
      have hfd := hσ_cd.continuous_fderiv one_ne_zero
      exact continuous_const.mul ((hfd.clm_apply continuous_const).add
        (continuous_const.mul (hfd.clm_apply continuous_const)))
    have hcR : Continuous (fun z ↦ g z + ν z * planarWirtingerDeriv σ z) := by
      have hpart_c : Continuous (planarWirtingerDeriv σ) := by
        have heq : planarWirtingerDeriv σ =
            fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ σ z 1 - I * fderiv ℝ σ z I) :=
          funext (planarWirtingerDeriv_eq_fderiv σ)
        rw [heq]
        have hfd := hσ_cd.continuous_fderiv one_ne_zero
        exact continuous_const.mul ((hfd.clm_apply continuous_const).sub
          (continuous_const.mul (hfd.clm_apply continuous_const)))
      exact hg_cd.continuous.add (hν_cd.continuous.mul hpart_c)
    exact congrFun ((Continuous.ae_eq_iff_eq volume hcL hcR).1 hae_eq)
  -- Step 4: Define `h z = ν z * exp (σ z)` and `ψ₀ z = z + T h z`.
  let h : ℂ → ℂ := fun z ↦ ν z * Complex.exp (σ z)
  have hh_cd : ContDiff ℝ 1 h :=
    (hν_cd.of_le (by simp)).mul
      (((Complex.contDiff_exp : ContDiff ℂ 1 Complex.exp).restrict_scalars ℝ).comp hσ_cd)
  have hh_supp : Function.support h ⊆ closedBall 0 R := fun z hz ↦
    hν_supp fun h0 ↦ hz (by simp [h, h0])
  have hh_cpt : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hh_supp
  let ψ₀ : ℂ → ℂ := fun z ↦ z + TauCeti.cauchyTransform h z
  have hψ₀_cd : ContDiff ℝ 1 ψ₀ :=
    contDiff_id.add (hh_cpt.contDiff_cauchyTransform hh_cd)
  have hψ₀_tend : Tendsto (fun z : ℂ ↦ ψ₀ z - z) (cocompact ℂ) (𝓝 0) := by
    have heq : (fun z : ℂ ↦ ψ₀ z - z) = TauCeti.cauchyTransform h := funext fun z ↦ by
      simp [ψ₀]
    rw [heq, ← Metric.cobounded_eq_cocompact]
    exact hh_cpt.tendsto_cauchyTransform_cobounded
      (hh_cd.continuous.integrable_of_hasCompactSupport hh_cpt)
  have hψ₀_bar : ∀ z : ℂ, planarWirtingerDerivBar ψ₀ z = h z := fun z ↦ by
    have hT_diff : DifferentiableAt ℝ (TauCeti.cauchyTransform h) z :=
      (hh_cpt.contDiff_cauchyTransform hh_cd).differentiable one_ne_zero z
    dsimp only [ψ₀]
    rw [planarWirtingerDerivBar_add differentiableAt_fun_id hT_diff,
      planarWirtingerDerivBar_id, zero_add, planarWirtingerDerivBar_apply,
      hh_cpt.conjWirtingerDeriv_cauchyTransform hh_cd z]
  -- Show `∂ (T h) z = exp (σ z) - 1` everywhere via Weyl + Liouville.
  have hT_part : ∀ z : ℂ,
      planarWirtingerDeriv (TauCeti.cauchyTransform h) z = Complex.exp (σ z) - 1 := by
    let f : ℂ → ℂ := fun z ↦
      Complex.exp (σ z) - 1 - planarWirtingerDeriv (TauCeti.cauchyTransform h) z
    have hdh_cont : Continuous (planarWirtingerDeriv h) := by
      have heq : planarWirtingerDeriv h =
          fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ h z 1 - I * fderiv ℝ h z I) :=
        funext (planarWirtingerDeriv_eq_fderiv h)
      rw [heq]
      have hfd := hh_cd.continuous_fderiv one_ne_zero
      exact continuous_const.mul ((hfd.clm_apply continuous_const).sub
        (continuous_const.mul (hfd.clm_apply continuous_const)))
    have hdh_supp : Function.support (planarWirtingerDeriv h) ⊆ closedBall 0 R := fun z hz ↦ by
      by_contra hnot
      apply hz
      have h0 : h =ᶠ[𝓝 z] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
        exact Function.notMem_support.1 fun h' ↦ hw (hh_supp h')
      simpa using h0.planarWirtingerDeriv
    have hdh_cpt : HasCompactSupport (planarWirtingerDeriv h) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hdh_supp
    have hdh_int : Integrable (planarWirtingerDeriv h) volume :=
      hdh_cont.integrable_of_hasCompactSupport hdh_cpt
    have hdh_eq : ∀ z : ℂ, planarWirtingerDeriv h z =
        planarWirtingerDerivBar (fun w ↦ Complex.exp (σ w) - 1) z := fun z ↦ by
      have hσz : DifferentiableAt ℝ σ z := hσ_cd.differentiable one_ne_zero z
      have hνz : DifferentiableAt ℝ ν z := (hν_cd.of_le (by simp)).differentiable one_ne_zero z
      have hexp_c : DifferentiableAt ℂ Complex.exp (σ z) := Complex.differentiable_exp (σ z)
      have hexp_σ : DifferentiableAt ℝ (fun w ↦ Complex.exp (σ w)) z :=
        (hexp_c.restrictScalars ℝ).comp z hσz
      dsimp only [h]
      have hcomp_eq : (fun w ↦ Complex.exp (σ w)) = Complex.exp ∘ σ := rfl
      rw [planarWirtingerDeriv_mul hνz hexp_σ, planarWirtingerDerivBar_sub_const, hcomp_eq,
        planarWirtingerDeriv_comp_of_differentiableAt_left hexp_c hσz,
        Complex.deriv_exp,
        planarWirtingerDerivBar_comp_of_differentiableAt_left hexp_c hσz,
        Complex.deriv_exp, hσ_eq z]
      dsimp only [g]
      ring
    have hexp_weak : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤
        (fun w ↦ Complex.exp (σ w) - 1) (planarWirtingerDeriv h) := by
      have hexp_cd : ContDiff ℝ 1 (fun w ↦ Complex.exp (σ w) - 1) :=
        (((Complex.contDiff_exp : ContDiff ℂ 1 Complex.exp).restrict_scalars ℝ).comp hσ_cd).sub
          contDiff_const
      have hweak_fd : TauCeti.HasWeakFDerivOn volume ⊤ (fun w ↦ Complex.exp (σ w) - 1)
          (fderiv ℝ (fun w ↦ Complex.exp (σ w) - 1)) :=
        TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := ⊤)
          ((hexp_cd.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
          (fun z _ ↦ hexp_cd.differentiable one_ne_zero z)
      exact (TauCeti.HasWeakFDerivOn.hasWeakConjWirtingerDerivOn hweak_fd).congr_ae_deriv
        (ae_of_all _ fun z ↦ by
          dsimp only
          simp only [smul_eq_mul]
          rw [← planarWirtingerDerivBar_eq_fderiv]
          exact (hdh_eq z).symm)
    have hTdh_weak : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤
        (planarWirtingerDeriv (TauCeti.cauchyTransform h)) (planarWirtingerDeriv h) := by
      have heq : planarWirtingerDeriv (TauCeti.cauchyTransform h) =
          TauCeti.cauchyTransform (planarWirtingerDeriv h) :=
        funext (planarWirtingerDeriv_cauchyTransform_eq hh_cpt hh_cd)
      rw [heq]
      exact hasWeakConjWirtingerDerivOn_cauchyTransform_of_memLp hp1
        (hdh_cont.memLp_of_hasCompactSupport hdh_cpt) hdh_supp
    have hf_weak : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ f 0 := by
      have hsub := hexp_weak.sub hTdh_weak
      have hf_eq : (fun w ↦ Complex.exp (σ w) - 1) -
          planarWirtingerDeriv (TauCeti.cauchyTransform h) = f := rfl
      rw [hf_eq, sub_self] at hsub
      exact hsub
    have hf_cont : Continuous f :=
      ((Complex.continuous_exp.comp hσ_cont).sub continuous_const).sub
        (by
          have hT_cd : ContDiff ℝ 1 (TauCeti.cauchyTransform h) :=
            hh_cpt.contDiff_cauchyTransform hh_cd
          have heq : planarWirtingerDeriv (TauCeti.cauchyTransform h) =
              fun z ↦ (2 : ℂ)⁻¹ *
                (fderiv ℝ (TauCeti.cauchyTransform h) z 1 -
                  I * fderiv ℝ (TauCeti.cauchyTransform h) z I) :=
            funext (planarWirtingerDeriv_eq_fderiv _)
          rw [heq]
          have hfd := hT_cd.continuous_fderiv one_ne_zero
          exact continuous_const.mul ((hfd.clm_apply continuous_const).sub
            (continuous_const.mul (hfd.clm_apply continuous_const))))
    have hf_diff : Differentiable ℂ f :=
      differentiableOn_univ.1 (hf_weak.differentiableOn hf_cont.continuousOn)
    have hf_lim : Tendsto f (cobounded ℂ) (𝓝 0) := by
      have h1 : Tendsto (fun z ↦ Complex.exp (σ z) - 1) (cobounded ℂ) (𝓝 0) := by
        simpa [Complex.exp_zero, sub_self] using
          ((Complex.continuous_exp.tendsto 0).comp hσ_lim).sub (tendsto_const_nhds (x := (1 : ℂ)))
      have h2 : Tendsto (planarWirtingerDeriv (TauCeti.cauchyTransform h))
          (cobounded ℂ) (𝓝 0) := by
        have heq : planarWirtingerDeriv (TauCeti.cauchyTransform h) =
            TauCeti.cauchyTransform (planarWirtingerDeriv h) :=
          funext (planarWirtingerDeriv_cauchyTransform_eq hh_cpt hh_cd)
        rw [heq]
        exact hdh_cpt.tendsto_cauchyTransform_cobounded hdh_int
      simpa [f] using h1.sub h2
    intro z
    have hfz := eq_zero_of_differentiable_tendsto_cobounded_zero hf_diff hf_lim z
    dsimp only [f] at hfz
    exact (sub_eq_zero.1 hfz).symm
  have hψ₀_part : ∀ z : ℂ, planarWirtingerDeriv ψ₀ z = Complex.exp (σ z) := fun z ↦ by
    have hT_diff : DifferentiableAt ℝ (TauCeti.cauchyTransform h) z :=
      (hh_cpt.contDiff_cauchyTransform hh_cd).differentiable one_ne_zero z
    dsimp only [ψ₀]
    rw [planarWirtingerDeriv_add differentiableAt_fun_id hT_diff, planarWirtingerDeriv_id,
      hT_part z]
    ring
  have hψ₀_beltrami : ∀ z : ℂ, planarWirtingerDerivBar ψ₀ z = ν z * planarWirtingerDeriv ψ₀ z :=
    fun z ↦ by rw [hψ₀_bar z, hψ₀_part z]
  have hψ₀_jac : ∀ z : ℂ, 0 < complexJacobian ψ₀ z := fun z ↦ by
    rw [complexJacobian_apply, hψ₀_beltrami z, hψ₀_part z, norm_mul, mul_pow]
    have hexp_pos : 0 < ‖Complex.exp (σ z)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 (Complex.exp_ne_zero _))
    have hν2 : ‖ν z‖ ^ 2 < 1 := by
      have h1 : ‖ν z‖ < 1 := (hν_le z).trans_lt hk1
      nlinarith [norm_nonneg (ν z)]
    nlinarith
  -- Step 5: Promote `ψ₀` to a global `C¹` diffeomorphism `ψ : ℂ ≃ₜ ℂ`.
  obtain ⟨ψ, hψ_coe, hψ_symm_cd⟩ := homeomorph_of_contDiff_pos_det_tendsto_sub hψ₀_cd
    (fun z ↦ by rw [det_fderiv_eq_complexJacobian_sb]; exact hψ₀_jac z) hψ₀_tend
  have hψ_cd : ContDiff ℝ 1 (ψ : ℂ → ℂ) := by rwa [hψ_coe]
  have hψ_bar : ∀ z : ℂ, planarWirtingerDerivBar ψ z = h z := by
    intro z; rw [hψ_coe]; exact hψ₀_bar z
  have hψ_part : ∀ z : ℂ, planarWirtingerDeriv ψ z = Complex.exp (σ z) := by
    intro z; rw [hψ_coe]; exact hψ₀_part z
  have hψ_beltrami : ∀ z : ℂ, planarWirtingerDerivBar ψ z = ν z * planarWirtingerDeriv ψ z := by
    intro z; rw [hψ_coe]; exact hψ₀_beltrami z
  have hψ_jac : ∀ z : ℂ, 0 < complexJacobian ψ z := by
    intro z; rw [hψ_coe]; exact hψ₀_jac z
  have hψ_supp : Function.support (planarWirtingerDerivBar ψ) ⊆ closedBall 0 R := by
    intro z hz
    rw [Function.mem_support, hψ_bar z] at hz
    exact hh_supp hz
  have hψ_eq_T : ∀ z : ℂ, ψ z = z + TauCeti.cauchyTransform (planarWirtingerDerivBar ψ) z := by
    intro z
    have hbar_fun : planarWirtingerDerivBar ψ = h := funext hψ_bar
    rw [hbar_fun]
    exact congrFun hψ_coe z
  -- Step 6: Verify the `L^p` Beltrami fixed-point equation for `∂̄ ψ`.
  have hbar_p : MemLp (planarWirtingerDerivBar ψ) p volume := by
    have hbar_fun : planarWirtingerDerivBar ψ = h := funext hψ_bar
    rw [hbar_fun]
    exact hh_cd.continuous.memLp_of_hasCompactSupport hh_cpt
  have hbar_fix : ∀ᵐ z : ℂ ∂volume, planarWirtingerDerivBar ψ z =
      ν z * (1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
        (hbar_p.toLp (planarWirtingerDerivBar ψ)) z) := by
    have hweak_T := hasWeakFDerivOn_cauchyTransform_of_memLp hp1 hp_top hbar_p hψ_supp
    have hT_cd : ContDiff ℝ 1 (TauCeti.cauchyTransform (planarWirtingerDerivBar ψ)) := by
      have hbar_fun : planarWirtingerDerivBar ψ = h := funext hψ_bar
      rw [hbar_fun]
      exact hh_cpt.contDiff_cauchyTransform hh_cd
    have hweak_cl : TauCeti.HasWeakFDerivOn volume ⊤
        (TauCeti.cauchyTransform (planarWirtingerDerivBar ψ))
        (fderiv ℝ (TauCeti.cauchyTransform (planarWirtingerDerivBar ψ))) :=
      TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := ⊤)
        ((hT_cd.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
        (fun z _ ↦ hT_cd.differentiable one_ne_zero z)
    have hD_ae : fderiv ℝ (TauCeti.cauchyTransform (planarWirtingerDerivBar ψ)) =ᵐ[volume]
        fun z ↦ wirtingerFDeriv
          (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hbar_p.toLp (planarWirtingerDerivBar ψ)) z)
          (planarWirtingerDerivBar ψ z) := by
      simpa using hweak_cl.ae_eq hweak_T
    filter_upwards [hD_ae] with z hz
    have h1 := ContinuousLinearMap.ext_iff.1 hz 1
    have hI := ContinuousLinearMap.ext_iff.1 hz I
    simp only [wirtingerFDeriv_apply, map_one, Complex.conj_I] at h1 hI
    have hpart_T : planarWirtingerDeriv (TauCeti.cauchyTransform (planarWirtingerDerivBar ψ)) z =
        TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
          (hbar_p.toLp (planarWirtingerDerivBar ψ)) z := by
      rw [planarWirtingerDeriv_eq_fderiv, h1, hI]
      ring_nf
      simp
      ring
    have hbar_fun : planarWirtingerDerivBar ψ = h := funext hψ_bar
    rw [hψ_beltrami z, hψ_part z]
    have hT_part_z := hT_part z
    rw [← hbar_fun] at hT_part_z
    rw [← hpart_T, hT_part_z]
    ring
  -- Step 7: Inverse `∂̄` relation, compact support of `∂̄ (ψ.symm)`, and Cauchy representation.
  have hinv_bar_eq : ∀ w : ℂ,
      planarWirtingerDerivBar ψ.symm w =
        -(ν (ψ.symm w)) * conj (planarWirtingerDeriv ψ.symm w) := fun w ↦ by
    have hcomp_id : (ψ : ℂ → ℂ) ∘ (ψ.symm : ℂ → ℂ) = id := funext ψ.apply_symm_apply
    have h0 : planarWirtingerDerivBar ((ψ : ℂ → ℂ) ∘ (ψ.symm : ℂ → ℂ)) w = 0 := by
      rw [hcomp_id]; exact planarWirtingerDerivBar_id' w
    rw [planarWirtingerDerivBar_comp (hψ_cd.differentiable one_ne_zero _)
      (hψ_symm_cd.differentiable one_ne_zero w), hψ_beltrami (ψ.symm w)] at h0
    have hpart_ne : planarWirtingerDeriv ψ (ψ.symm w) ≠ 0 := by
      rw [hψ_part]; exact Complex.exp_ne_zero _
    have hfac : planarWirtingerDeriv ψ (ψ.symm w) *
        (planarWirtingerDerivBar ψ.symm w +
          ν (ψ.symm w) * conj (planarWirtingerDeriv ψ.symm w)) = 0 := by
      linear_combination h0
    have hsum := (mul_eq_zero.1 hfac).resolve_left hpart_ne
    linear_combination hsum
  have hinv_le : ∀ w : ℂ,
      ‖planarWirtingerDerivBar ψ.symm w‖ ≤ k * ‖planarWirtingerDeriv ψ.symm w‖ := fun w ↦ by
    rw [hinv_bar_eq w, norm_mul, norm_neg, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hν_le _) (norm_nonneg _)
  have hinv_out : ∀ w : ℂ, ψ.symm w ∉ closedBall 0 R →
      planarWirtingerDerivBar ψ.symm w = 0 := fun w hw ↦ by
    rw [hinv_bar_eq w, Function.notMem_support.1 fun h' ↦ hw (hν_supp h')]
    simp
  have hinv_tend : Tendsto (fun w : ℂ ↦ ψ.symm w - w) (cocompact ℂ) (𝓝 0) := by
    have hco_symm : Tendsto (ψ.symm : ℂ → ℂ) (cocompact ℂ) (cocompact ℂ) :=
      (isProperMap_iff_tendsto_cocompact.1 ψ.symm.isProperMap).2
    have hcomp : Tendsto (fun w : ℂ ↦ -(ψ (ψ.symm w) - ψ.symm w)) (cocompact ℂ) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℂ ↦ ψ z - z) (cocompact ℂ) (𝓝 0) := by
        simpa [hψ_coe] using hψ₀_tend
      simpa using (h1.comp hco_symm).neg
    refine hcomp.congr fun w ↦ ?_
    simp [ψ.apply_symm_apply]
  have hinv_supp_cpt : HasCompactSupport (planarWirtingerDerivBar ψ.symm) := by
    have hsub : Function.support (planarWirtingerDerivBar ψ.symm) ⊆ ψ '' closedBall 0 R := by
      intro w hw
      by_contra hnot
      apply hw
      exact hinv_out w fun hm ↦ hnot ⟨ψ.symm w, hm, ψ.apply_symm_apply w⟩
    exact HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : ℂ) R).image ψ.continuous) hsub
  have hinv_bar_cont : Continuous (planarWirtingerDerivBar ψ.symm) := by
    have heq : planarWirtingerDerivBar ψ.symm =
        fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (ψ.symm : ℂ → ℂ) w 1 +
          I * fderiv ℝ (ψ.symm : ℂ → ℂ) w I) :=
      funext (planarWirtingerDerivBar_eq_fderiv _)
    rw [heq]
    have hfd := hψ_symm_cd.continuous_fderiv one_ne_zero
    exact continuous_const.mul ((hfd.clm_apply continuous_const).add
      (continuous_const.mul (hfd.clm_apply continuous_const)))
  have hinv_eq_T : ∀ w : ℂ,
      ψ.symm w = w + TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm) w := by
    let f : ℂ → ℂ := fun w ↦
      (ψ.symm w - w) - TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm) w
    have hinv_bar_int : Integrable (planarWirtingerDerivBar ψ.symm) volume :=
      hinv_bar_cont.integrable_of_hasCompactSupport hinv_supp_cpt
    have hinv_bar_p : MemLp (planarWirtingerDerivBar ψ.symm) p volume :=
      hinv_bar_cont.memLp_of_hasCompactSupport hinv_supp_cpt
    obtain ⟨Rinv, hRinv⟩ := hinv_supp_cpt.isCompact.isBounded.subset_closedBall (0 : ℂ)
    have hT_cont : Continuous (TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm)) :=
      continuous_cauchyTransform_of_memLp_sb hp_gt2 hp_top hinv_bar_p
        ((subset_tsupport _).trans hRinv)
    have hf_cont : Continuous f := (ψ.symm.continuous.sub continuous_id).sub hT_cont
    have hsub_weak : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤
        (fun w ↦ ψ.symm w - w) (planarWirtingerDerivBar ψ.symm) := by
      have hcd : ContDiff ℝ 1 (fun w ↦ ψ.symm w - w) := hψ_symm_cd.sub contDiff_id
      have hfd : TauCeti.HasWeakFDerivOn volume ⊤ (fun w ↦ ψ.symm w - w)
          (fderiv ℝ (fun w ↦ ψ.symm w - w)) :=
        TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := ⊤)
          ((hcd.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
          (fun w _ ↦ hcd.differentiable one_ne_zero w)
      exact (TauCeti.HasWeakFDerivOn.hasWeakConjWirtingerDerivOn hfd).congr_ae_deriv
        (ae_of_all _ fun w ↦ by
          dsimp only
          simp only [smul_eq_mul]
          rw [← planarWirtingerDerivBar_eq_fderiv]
          have hd := hψ_symm_cd.differentiable one_ne_zero w
          have hneg : DifferentiableAt ℂ (fun x : ℂ ↦ (-1 : ℂ) * x) w :=
            (differentiableAt_const (-1 : ℂ)).mul (differentiableAt_id (x := w))
          have heq : (fun x ↦ ψ.symm x - x) = fun x ↦ ψ.symm x + (-1 : ℂ) * x := by
            funext x; ring
          rw [heq, planarWirtingerDerivBar_add hd (hneg.restrictScalars ℝ),
            planarWirtingerDerivBar_of_differentiableAt hneg, add_zero])
    have hT_weak : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤
        (TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm))
        (planarWirtingerDerivBar ψ.symm) :=
      hasWeakConjWirtingerDerivOn_cauchyTransform_of_memLp hp1 hinv_bar_p
        ((subset_tsupport _).trans hRinv)
    have hf_weak : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ f 0 := by
      have hsub := hsub_weak.sub hT_weak
      have hf_eq : (fun w ↦ ψ.symm w - w) -
          TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm) = f := rfl
      rw [hf_eq, sub_self] at hsub
      exact hsub
    have hf_diff : Differentiable ℂ f :=
      differentiableOn_univ.1 (hf_weak.differentiableOn hf_cont.continuousOn)
    have hf_lim : Tendsto f (cobounded ℂ) (𝓝 0) := by
      have h1 : Tendsto (fun w : ℂ ↦ ψ.symm w - w) (cobounded ℂ) (𝓝 0) := by
        rwa [Metric.cobounded_eq_cocompact]
      have h2 := hinv_supp_cpt.tendsto_cauchyTransform_cobounded hinv_bar_int
      simpa [f] using h1.sub h2
    intro w
    have hfw := eq_zero_of_differentiable_tendsto_cobounded_zero hf_diff hf_lim w
    dsimp only [f] at hfw
    linear_combination hfw
  exact ⟨ψ, hψ_cd, hψ_symm_cd, hψ_jac, hψ_beltrami, by simpa [hψ_coe] using hψ₀_tend,
    hψ_eq_T, hψ_supp, ⟨hbar_p, hbar_fix⟩, hinv_eq_T, hinv_le, hinv_out⟩

/-- Uniform displacement and inverse Morrey constants depending only on `(k, R, p)`, valid for
every smooth Beltrami diffeomorphism `ψ` solving a coefficient `ν` with `support ν ⊆ closedBall 0 R`
and `‖ν z‖ ≤ k`. -/
theorem exists_uniform_smooth_beltrami_bounds {k R : ℝ} (hk0 : 0 ≤ k) (hR : 0 < R)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hp_gt2 : 2 < p)
    (hkB : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1) :
    ∃ (M_disp M_inv : ℝ), 0 < M_disp ∧ 0 < M_inv ∧
      ∀ (ψ : ℂ ≃ₜ ℂ) (ν : ℂ → ℂ),
        ContDiff ℝ 1 (ψ.symm : ℂ → ℂ) →
        (∀ z : ℂ, ‖ν z‖ ≤ k) →
        (∀ z : ℂ, ψ z = z + TauCeti.cauchyTransform (planarWirtingerDerivBar ψ) z) →
        Function.support (planarWirtingerDerivBar ψ) ⊆ closedBall 0 R →
        (∃ hbar_p : MemLp (planarWirtingerDerivBar ψ) p volume,
          ∀ᵐ z : ℂ ∂volume, planarWirtingerDerivBar ψ z =
            ν z * (1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
              (hbar_p.toLp (planarWirtingerDerivBar ψ)) z)) →
        (∀ w : ℂ, ψ.symm w = w + TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm) w) →
        (∀ w : ℂ, ‖planarWirtingerDerivBar ψ.symm w‖ ≤ k * ‖planarWirtingerDeriv ψ.symm w‖) →
        (∀ w : ℂ, ψ.symm w ∉ closedBall 0 R → planarWirtingerDerivBar ψ.symm w = 0) →
        (∀ z : ℂ, ‖ψ z - z‖ ≤ M_disp) ∧
        (∀ w₁ w₂ : ℂ, dist (ψ.symm w₁) (ψ.symm w₂) ≤
          dist w₁ w₂ + M_inv * dist w₁ w₂ ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ)) := by
  have hdenom : 0 < 1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ := sub_pos.2 hkB
  obtain ⟨C_T, hC_T_pos, hC_T⟩ := exists_norm_cauchyTransform_le_of_memLp hp_gt2 hp_top hR
  obtain ⟨C_M, hC_M_pos, hC_M⟩ := exists_dist_cauchyTransform_le_of_memLp hp_gt2 hp_top
  set VR : ℝ := (volume (closedBall (0 : ℂ) R)).toReal ^ (1 / p.toReal)
  set M_hbar : ℝ := (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖)⁻¹ * (k * VR)
  set M_disp : ℝ := C_T * M_hbar + 1
  set R' : ℝ := R + M_disp
  set VR' : ℝ := (volume (closedBall (0 : ℂ) R')).toReal ^ (1 / p.toReal)
  set M_inv_lp : ℝ := (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖)⁻¹ * (k * VR')
  set M_inv : ℝ := C_M * M_inv_lp + 1
  have hM_disp_pos : 0 < M_disp := by positivity
  have hM_inv_pos : 0 < M_inv := by positivity
  refine ⟨M_disp, M_inv, hM_disp_pos, hM_inv_pos, fun ψ ν hsymm_cd hν_le hψ_T hψ_supp
      ⟨hbar_p, hbar_fix⟩ hinv_T hinv_le hinv_out ↦ ?_⟩
  -- Part 1: Uniform `L^p` bound on `∂̄ ψ`, giving `‖ψ z - z‖ ≤ M_disp`.
  have hbar_lp_le : (eLpNorm (planarWirtingerDerivBar ψ) p volume).toReal ≤ M_hbar := by
    set Bbar : Lp ℂ p (volume : Measure ℂ) :=
      TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hbar_p.toLp (planarWirtingerDerivBar ψ))
    have hind_mem : MemLp ((closedBall (0 : ℂ) R).indicator fun _ ↦ k) p volume :=
      memLp_indicator_const _ isClosed_closedBall.measurableSet.nullMeasurableSet k
        (.inr measure_closedBall_lt_top.ne)
    have hind_norm : eLpNorm ((closedBall (0 : ℂ) R).indicator fun _ ↦ k) p volume =
        ENNReal.ofReal k * volume (closedBall (0 : ℂ) R) ^ (1 / p.toReal) := by
      rw [eLpNorm_indicator_const isClosed_closedBall.measurableSet.nullMeasurableSet
        hp1.ne_bot hp_top]
      simp [Real.eNorm_eq_ofReal hk0]
    have hpt : ∀ᵐ z : ℂ ∂volume,
        ‖planarWirtingerDerivBar ψ z‖ ≤
          ((closedBall (0 : ℂ) R).indicator (fun _ ↦ k) z) + k * ‖Bbar z‖ := by
      filter_upwards [hbar_fix] with z hz
      by_cases hzm : z ∈ closedBall 0 R
      · rw [indicator_of_mem hzm, hz, norm_mul]
        calc ‖ν z‖ * ‖1 + Bbar z‖
            ≤ k * (‖(1 : ℂ)‖ + ‖Bbar z‖) := by
              gcongr
              · exact hν_le z
              · exact norm_add_le _ _
          _ = k + k * ‖Bbar z‖ := by simp [mul_add]
      · have hz0 : planarWirtingerDerivBar ψ z = 0 :=
          Function.notMem_support.1 fun h' ↦ hzm (hψ_supp h')
        rw [hz0, norm_zero, indicator_of_notMem hzm, zero_add]
        positivity
    have hle_eLp : eLpNorm (planarWirtingerDerivBar ψ) p volume ≤
        ENNReal.ofReal k * volume (closedBall (0 : ℂ) R) ^ (1 / p.toReal) +
          ENNReal.ofReal (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
            eLpNorm (planarWirtingerDerivBar ψ) p volume := by
      have hB_le : eLpNorm (fun z ↦ k * ‖Bbar z‖) p volume ≤
          ENNReal.ofReal (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
            eLpNorm (planarWirtingerDerivBar ψ) p volume := by
        have h1 : eLpNorm (fun z ↦ k * ‖Bbar z‖) p volume =
            ENNReal.ofReal k * eLpNorm Bbar p volume := by
          calc eLpNorm (fun z ↦ k * ‖Bbar z‖) p volume
              = ‖k‖ₑ * eLpNorm (fun z ↦ ‖Bbar z‖) p volume :=
                eLpNorm_const_smul k (fun z ↦ ‖Bbar z‖) p volume
            _ = ENNReal.ofReal k * eLpNorm Bbar p volume := by
                rw [Real.eNorm_eq_ofReal hk0, eLpNorm_norm _ (Lp.aestronglyMeasurable Bbar)]
        have h2 : eLpNorm Bbar p volume ≤
            ENNReal.ofReal ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ *
              eLpNorm (planarWirtingerDerivBar ψ) p volume := by
          have hn := (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top).le_opNorm
            (hbar_p.toLp (planarWirtingerDerivBar ψ))
          have h3 := ENNReal.ofReal_le_ofReal hn
          rw [Lp.norm_def, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top Bbar),
            ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
            eLpNorm_congr_ae hbar_p.coeFn_toLp] at h3
          exact h3
        rw [h1, ENNReal.ofReal_mul hk0, mul_assoc]
        gcongr
      calc eLpNorm (planarWirtingerDerivBar ψ) p volume
          ≤ eLpNorm (fun z ↦ (closedBall (0 : ℂ) R).indicator (fun _ ↦ k) z + k * ‖Bbar z‖)
              p volume :=
            eLpNorm_mono_ae_real hbar_p.aestronglyMeasurable hpt
        _ ≤ eLpNorm ((closedBall (0 : ℂ) R).indicator (fun _ ↦ k)) p volume +
              eLpNorm (fun z ↦ k * ‖Bbar z‖) p volume :=
            eLpNorm_add_le hp1.le
        _ ≤ _ := by rw [hind_norm]; gcongr
    have hfin_rhs : ENNReal.ofReal k * volume (closedBall (0 : ℂ) R) ^ (1 / p.toReal) +
        ENNReal.ofReal (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
          eLpNorm (planarWirtingerDerivBar ψ) p volume ≠ ⊤ :=
      ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbar_p.eLpNorm_ne_top⟩
    have hreal : (eLpNorm (planarWirtingerDerivBar ψ) p volume).toReal ≤
        k * VR + (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
          (eLpNorm (planarWirtingerDerivBar ψ) p volume).toReal := by
      refine (ENNReal.toReal_mono hfin_rhs hle_eLp).trans_eq ?_
      rw [ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbar_p.eLpNorm_ne_top),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hk0, ← ENNReal.toReal_rpow,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hmul_le : (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
        (eLpNorm (planarWirtingerDerivBar ψ) p volume).toReal ≤ k * VR := by linarith
    rw [show M_hbar = (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖)⁻¹ * (k * VR) from rfl,
      ← div_eq_inv_mul, le_div_iff₀' hdenom]
    exact hmul_le
  have hdisp : ∀ z : ℂ, ‖ψ z - z‖ ≤ M_disp := fun z ↦ by
    have heq : ψ z - z = TauCeti.cauchyTransform (planarWirtingerDerivBar ψ) z := by
      linear_combination hψ_T z
    rw [heq]
    calc ‖TauCeti.cauchyTransform (planarWirtingerDerivBar ψ) z‖
        ≤ C_T * (eLpNorm (planarWirtingerDerivBar ψ) p volume).toReal :=
          hC_T (planarWirtingerDerivBar ψ) hbar_p hψ_supp z
      _ ≤ C_T * M_hbar := by gcongr
      _ ≤ M_disp := by dsimp [M_disp]; linarith
  -- Part 2: `support (∂̄ ψ.symm) ⊆ closedBall 0 R'` and uniform `L^p` bound on `∂̄ ψ.symm`.
  have hinv_supp : Function.support (planarWirtingerDerivBar ψ.symm) ⊆ closedBall 0 R' := by
    intro w hw
    by_contra hnot
    apply hw
    refine hinv_out w fun hmem ↦ hnot ?_
    rw [mem_closedBall_zero_iff] at hmem ⊢
    have htri : ‖w‖ ≤ ‖ψ (ψ.symm w) - ψ.symm w‖ + ‖ψ.symm w‖ := by
      have := norm_add_le (ψ (ψ.symm w) - ψ.symm w) (ψ.symm w)
      simpa [ψ.apply_symm_apply] using this
    have hd := hdisp (ψ.symm w)
    dsimp [R']
    linarith
  have hinv_bar_cont : Continuous (planarWirtingerDerivBar ψ.symm) := by
    have heq : planarWirtingerDerivBar ψ.symm =
        fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (ψ.symm : ℂ → ℂ) w 1 +
          I * fderiv ℝ (ψ.symm : ℂ → ℂ) w I) :=
      funext (planarWirtingerDerivBar_eq_fderiv _)
    rw [heq]
    have hfd := hsymm_cd.continuous_fderiv one_ne_zero
    exact continuous_const.mul ((hfd.clm_apply continuous_const).add
      (continuous_const.mul (hfd.clm_apply continuous_const)))
  have hinv_bar_p : MemLp (planarWirtingerDerivBar ψ.symm) p volume :=
    hinv_bar_cont.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R') hinv_supp)
  have hinv_part_ae : planarWirtingerDeriv ψ.symm =ᵐ[volume]
      fun w ↦ 1 + TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
        (hinv_bar_p.toLp (planarWirtingerDerivBar ψ.symm)) w := by
    have hweak_T := hasWeakFDerivOn_cauchyTransform_of_memLp hp1 hp_top hinv_bar_p hinv_supp
    have hsub_cd : ContDiff ℝ 1 (fun w ↦ ψ.symm w - w) := hsymm_cd.sub contDiff_id
    have hsub_eq : (fun w ↦ ψ.symm w - w) =
        TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm) := funext fun w ↦ by
      linear_combination hinv_T w
    have hweak_cl : TauCeti.HasWeakFDerivOn volume ⊤
        (TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm))
        (fderiv ℝ (fun w ↦ ψ.symm w - w)) := by
      rw [← hsub_eq]
      exact TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := ⊤)
        ((hsub_cd.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
        (fun w _ ↦ hsub_cd.differentiable one_ne_zero w)
    have hD_ae : fderiv ℝ (fun w ↦ ψ.symm w - w) =ᵐ[volume]
        fun w ↦ wirtingerFDeriv
          (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
            (hinv_bar_p.toLp (planarWirtingerDerivBar ψ.symm)) w)
          (planarWirtingerDerivBar ψ.symm w) := by
      simpa using hweak_cl.ae_eq hweak_T
    filter_upwards [hD_ae] with w hw
    have h1 := ContinuousLinearMap.ext_iff.1 hw 1
    have hI := ContinuousLinearMap.ext_iff.1 hw I
    simp only [wirtingerFDeriv_apply, map_one, Complex.conj_I] at h1 hI
    have hsub_fd : fderiv ℝ (fun x ↦ ψ.symm x - x) w =
        fderiv ℝ (ψ.symm : ℂ → ℂ) w - ContinuousLinearMap.id ℝ ℂ :=
      ((hsymm_cd.differentiable one_ne_zero w).hasFDerivAt.sub (hasFDerivAt_id w)).fderiv
    rw [hsub_fd] at h1 hI
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply] at h1 hI
    have hpart_w : planarWirtingerDeriv ψ.symm w - 1 =
        TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
          (hinv_bar_p.toLp (planarWirtingerDerivBar ψ.symm)) w := by
      rw [planarWirtingerDeriv_eq_fderiv]
      have h1' : fderiv ℝ (ψ.symm : ℂ → ℂ) w 1 =
          TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
            (hinv_bar_p.toLp (planarWirtingerDerivBar ψ.symm)) w +
            planarWirtingerDerivBar ψ.symm w + 1 := by linear_combination h1
      have hI' : fderiv ℝ (ψ.symm : ℂ → ℂ) w I =
          TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
            (hinv_bar_p.toLp (planarWirtingerDerivBar ψ.symm)) w * I +
            planarWirtingerDerivBar ψ.symm w * -I + I := by linear_combination hI
      rw [h1', hI']
      ring_nf
      simp
      ring
    linear_combination hpart_w
  have hinv_lp_le : (eLpNorm (planarWirtingerDerivBar ψ.symm) p volume).toReal ≤ M_inv_lp := by
    set Binv : Lp ℂ p (volume : Measure ℂ) :=
      TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hinv_bar_p.toLp (planarWirtingerDerivBar ψ.symm))
    have hind_norm : eLpNorm ((closedBall (0 : ℂ) R').indicator fun _ ↦ k) p volume =
        ENNReal.ofReal k * volume (closedBall (0 : ℂ) R') ^ (1 / p.toReal) := by
      rw [eLpNorm_indicator_const isClosed_closedBall.measurableSet.nullMeasurableSet
        hp1.ne_bot hp_top]
      simp [Real.eNorm_eq_ofReal hk0]
    have hpt : ∀ᵐ w : ℂ ∂volume,
        ‖planarWirtingerDerivBar ψ.symm w‖ ≤
          ((closedBall (0 : ℂ) R').indicator (fun _ ↦ k) w) + k * ‖Binv w‖ := by
      filter_upwards [hinv_part_ae] with w hw
      by_cases hwm : w ∈ closedBall 0 R'
      · rw [indicator_of_mem hwm]
        calc ‖planarWirtingerDerivBar ψ.symm w‖
            ≤ k * ‖planarWirtingerDeriv ψ.symm w‖ := hinv_le w
          _ = k * ‖1 + Binv w‖ := by rw [hw]
          _ ≤ k * (‖(1 : ℂ)‖ + ‖Binv w‖) := by gcongr; exact norm_add_le _ _
          _ = k + k * ‖Binv w‖ := by simp [mul_add]
      · have hw0 : planarWirtingerDerivBar ψ.symm w = 0 :=
          Function.notMem_support.1 fun h' ↦ hwm (hinv_supp h')
        rw [hw0, norm_zero, indicator_of_notMem hwm, zero_add]
        positivity
    have hle_eLp : eLpNorm (planarWirtingerDerivBar ψ.symm) p volume ≤
        ENNReal.ofReal k * volume (closedBall (0 : ℂ) R') ^ (1 / p.toReal) +
          ENNReal.ofReal (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
            eLpNorm (planarWirtingerDerivBar ψ.symm) p volume := by
      have hB_le : eLpNorm (fun w ↦ k * ‖Binv w‖) p volume ≤
          ENNReal.ofReal (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
            eLpNorm (planarWirtingerDerivBar ψ.symm) p volume := by
        have h1 : eLpNorm (fun w ↦ k * ‖Binv w‖) p volume =
            ENNReal.ofReal k * eLpNorm Binv p volume := by
          calc eLpNorm (fun w ↦ k * ‖Binv w‖) p volume
              = ‖k‖ₑ * eLpNorm (fun w ↦ ‖Binv w‖) p volume :=
                eLpNorm_const_smul k (fun w ↦ ‖Binv w‖) p volume
            _ = ENNReal.ofReal k * eLpNorm Binv p volume := by
                rw [Real.eNorm_eq_ofReal hk0, eLpNorm_norm _ (Lp.aestronglyMeasurable Binv)]
        have h2 : eLpNorm Binv p volume ≤
            ENNReal.ofReal ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ *
              eLpNorm (planarWirtingerDerivBar ψ.symm) p volume := by
          have hn := (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top).le_opNorm
            (hinv_bar_p.toLp (planarWirtingerDerivBar ψ.symm))
          have h3 := ENNReal.ofReal_le_ofReal hn
          rw [Lp.norm_def, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top Binv),
            ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
            eLpNorm_congr_ae hinv_bar_p.coeFn_toLp] at h3
          exact h3
        rw [h1, ENNReal.ofReal_mul hk0, mul_assoc]
        gcongr
      calc eLpNorm (planarWirtingerDerivBar ψ.symm) p volume
          ≤ eLpNorm (fun w ↦ (closedBall (0 : ℂ) R').indicator (fun _ ↦ k) w + k * ‖Binv w‖)
              p volume :=
            eLpNorm_mono_ae_real hinv_bar_p.aestronglyMeasurable hpt
        _ ≤ eLpNorm ((closedBall (0 : ℂ) R').indicator (fun _ ↦ k)) p volume +
              eLpNorm (fun w ↦ k * ‖Binv w‖) p volume :=
            eLpNorm_add_le hp1.le
        _ ≤ _ := by rw [hind_norm]; gcongr
    have hfin_rhs : ENNReal.ofReal k * volume (closedBall (0 : ℂ) R') ^ (1 / p.toReal) +
        ENNReal.ofReal (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
          eLpNorm (planarWirtingerDerivBar ψ.symm) p volume ≠ ⊤ :=
      ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hinv_bar_p.eLpNorm_ne_top⟩
    have hreal : (eLpNorm (planarWirtingerDerivBar ψ.symm) p volume).toReal ≤
        k * VR' + (k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
          (eLpNorm (planarWirtingerDerivBar ψ.symm) p volume).toReal := by
      refine (ENNReal.toReal_mono hfin_rhs hle_eLp).trans_eq ?_
      rw [ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hinv_bar_p.eLpNorm_ne_top),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hk0, ← ENNReal.toReal_rpow,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hmul_le : (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖) *
        (eLpNorm (planarWirtingerDerivBar ψ.symm) p volume).toReal ≤ k * VR' := by linarith
    rw [show M_inv_lp = (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖)⁻¹ * (k * VR')
          from rfl,
      ← div_eq_inv_mul, le_div_iff₀' hdenom]
    exact hmul_le
  refine ⟨hdisp, fun w₁ w₂ ↦ ?_⟩
  have hT_dist := hC_M (planarWirtingerDerivBar ψ.symm) R' hinv_bar_p hinv_supp w₁ w₂
  rw [dist_eq_norm, hinv_T w₁, hinv_T w₂]
  have hsub_eq : (w₁ + TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm) w₁) -
      (w₂ + TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm) w₂) =
      (w₁ - w₂) + (TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm) w₁ -
        TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm) w₂) := by ring
  rw [hsub_eq]
  calc ‖(w₁ - w₂) + (TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm) w₁ -
          TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm) w₂)‖
      ≤ ‖w₁ - w₂‖ + ‖TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm) w₁ -
          TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm) w₂‖ := norm_add_le _ _
    _ = dist w₁ w₂ + dist (TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm) w₁)
          (TauCeti.cauchyTransform (planarWirtingerDerivBar ψ.symm) w₂) := by
        rw [dist_eq_norm, dist_eq_norm]
    _ ≤ dist w₁ w₂ + C_M * (eLpNorm (planarWirtingerDerivBar ψ.symm) p volume).toReal *
          dist w₁ w₂ ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) := by gcongr
    _ ≤ dist w₁ w₂ + C_M * M_inv_lp * dist w₁ w₂ ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) := by
        gcongr
    _ ≤ dist w₁ w₂ + M_inv * dist w₁ w₂ ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) := by
        have hpow_nn : 0 ≤ dist w₁ w₂ ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) :=
          Real.rpow_nonneg dist_nonneg _
        have hM : C_M * M_inv_lp ≤ M_inv := by dsimp [M_inv]; linarith
        nlinarith

end SmoothBeltrami

end Complex
