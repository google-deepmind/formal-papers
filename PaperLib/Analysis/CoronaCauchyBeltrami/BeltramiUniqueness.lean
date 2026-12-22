module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Cauchy
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Uniqueness of Compactly Supported Beltrami Solutions

This module establishes (under standard Lean axioms) uniqueness for compactly supported `k`-Beltrami
solutions
conformal at `∞` (`Complex.eq_zero_of_compactBeltrami_vanishing`).

Given a continuous ACL map `u : ℂ → ℂ` with locally `L²` real derivative, differentiable almost
everywhere, holomorphic outside `tsupport μ`, tending to `0` at `∞`, and solving
`∂_{\bar z} u = μ * ∂_z u` a.e. with `‖μ‖ ≤ k < 1` a.e. and compact support:

1. **ACL implies weak derivative**: Fubini's theorem and 1D integration by parts on absolutely
   continuous slices show `HasWeakFDerivOn volume ⊤ u (fderiv ℝ u)`.
2. **Decay at infinity**: Riemann's removable singularity theorem applied to `w ↦ u(w⁻¹)` gives
   `‖fderiv ℝ u z‖ = O(‖z‖⁻²)`, hence `fderiv ℝ u ∈ L²(ℂ)`.
3. **Global `L²` Beurling identity**: smooth cutoff and mollification transfer
   `beurlingL2 ℂ (∂_{\bar z} φ) = ∂_z φ` from Schwartz functions to `u`, using `u(z) → 0` at `∞`
   so the cutoff error `‖(Dχ_M) u‖_{L²}` vanishes as `M → ∞`.
4. **Contraction, Weyl's lemma, and Liouville**:
   `‖∂_{\bar z} u‖₂ ≤ k ‖∂_z u‖₂ = k ‖B₂(∂_{\bar z} u)‖₂ ≤ k ‖∂_{\bar z} u‖₂` forces
   `∂_{\bar z} u = 0` a.e.; Weyl's lemma makes `u` entire; Liouville's theorem forces `u = 0`.

## Main declarations

- `Complex.hasWeakFDerivOn_of_isACLOn`: every continuous ACL map on `ℂ` with locally integrable
  almost-everywhere real derivative has weak Fréchet derivative `fderiv ℝ u`.
- `Complex.memLp_fderiv_two_of_differentiableOn_compl_compact`: decay `O(‖z‖⁻²)` and global `L²`
  gradient membership for maps holomorphic off a compact set and vanishing at `∞`.
- `Complex.eq_zero_of_compactBeltrami_vanishing`: uniqueness for compactly supported Beltrami
  differences.
-/

@[expose] public section

namespace Complex

open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ComplexConjugate Topology ContDiff ENNReal NNReal Distributions Convolution SchwartzMap

/-! ### Step 1: ACL implies weak Fréchet derivative -/

/-- Helper: applying a continuous linear map to a locally integrable function yields a locally
integrable function. -/
private lemma locallyIntegrable_apply_fderiv {u : ℂ → ℂ}
    (hu_loc : LocallyIntegrable (fderiv ℝ u) volume)
    (v : ℂ) : LocallyIntegrable (fun z ↦ fderiv ℝ u z v) volume :=
  locallyIntegrable_iff.mpr fun _ hK ↦
    (ContinuousLinearMap.apply ℝ ℂ v).integrable_comp (hu_loc.integrableOn_isCompact hK)

/-- Horizontal slice weak integration by parts from `IsACLOn Set.univ u`. -/
private lemma hasWeakLineDerivOn_one_of_isACLOn {u : ℂ → ℂ} (hu_cont : Continuous u)
    (hu_acl : IsACLOn Set.univ u) (hu_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ u z)
    (hu_loc : LocallyIntegrable (fderiv ℝ u) volume) :
    TauCeti.HasWeakLineDerivOn volume ⊤ u (fun z ↦ fderiv ℝ u z 1) 1 := by
  have hu_loc_u : LocallyIntegrableOn u (⊤ : Opens ℂ) volume :=
    hu_cont.locallyIntegrable.locallyIntegrableOn _
  have hu_loc_d : LocallyIntegrableOn (fun z ↦ fderiv ℝ u z 1) (⊤ : Opens ℂ) volume :=
    (locallyIntegrable_apply_fderiv hu_loc 1).locallyIntegrableOn _
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, hu_loc_u, hu_loc_d, fun φ ↦ ?_⟩
  obtain ⟨r₀, hr₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max r₀ 0 + 2
  have hR_pos : 0 < R := by dsimp [R]; linarith [le_max_right r₀ 0]
  have hsupp_rect : tsupport (φ : ℂ → ℝ) ⊆
      closedComplexRect (-(R - 1)) (R - 1) (-(R - 1)) (R - 1) := by
    intro z hz
    have hzn : ‖z‖ ≤ max r₀ 0 :=
      (mem_closedBall_zero_iff.mp (hr₀ hz)).trans (le_max_left r₀ 0)
    have hre : |z.re| ≤ R - 1 := (abs_re_le_norm z).trans (by dsimp [R]; linarith)
    have him : |z.im| ≤ R - 1 := (abs_im_le_norm z).trans (by dsimp [R]; linarith)
    exact ⟨abs_le.mp hre, abs_le.mp him⟩
  let e : ℝ × ℝ → ℂ := Complex.measurableEquivRealProd.symm
  have he_mp : MeasurePreserving e volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  have he_apply (p : ℝ × ℝ) : e p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
    apply Complex.ext <;> simp [e]
  have he_pair (x y : ℝ) : e (x, y) = (x : ℂ) + (y : ℂ) * I := he_apply (x, y)
  have hint_lhs : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z) volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc_u φ 1
  have hint_rhs : Integrable (fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ u z 1) volume :=
    φ.integrable_smul hu_loc_d
  have hint_lhs_prod : Integrable (fun p : ℝ × ℝ ↦
      lineDeriv ℝ (φ : ℂ → ℝ) (e p) 1 • u (e p)) (volume.prod volume) :=
    he_mp.integrable_comp_of_integrable hint_lhs
  have hint_rhs_prod : Integrable (fun p : ℝ × ℝ ↦
      (φ : ℂ → ℝ) (e p) • fderiv ℝ u (e p) 1) (volume.prod volume) :=
    he_mp.integrable_comp_of_integrable hint_rhs
  have hL_eq : (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z) =
      ∫ y : ℝ, ∫ x : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 •
        u ((x : ℂ) + (y : ℂ) * I) := by
    rw [← he_mp.integral_comp' (g := fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z),
      Measure.volume_eq_prod,
      integral_prod_symm (fun p : ℝ × ℝ ↦ lineDeriv ℝ (φ : ℂ → ℝ) (e p) 1 • u (e p)) hint_lhs_prod]
    simp_rw [he_pair]
  have hR_eq : (∫ z, (φ : ℂ → ℝ) z • fderiv ℝ u z 1) =
      ∫ y : ℝ, ∫ x : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
        fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) 1 := by
    rw [← he_mp.integral_comp' (g := fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ u z 1),
      Measure.volume_eq_prod,
      integral_prod_symm (fun p : ℝ × ℝ ↦ (φ : ℂ → ℝ) (e p) • fderiv ℝ u (e p) 1) hint_rhs_prod]
    simp_rw [he_pair]
  rw [hL_eq, hR_eq, ← integral_neg]
  have hac_h : ∀ᵐ y : ℝ ∂volume.restrict (Icc (-R) R),
      AbsolutelyContinuousOnInterval (fun x : ℝ ↦ u ((x : ℂ) + (y : ℂ) * I)) (-R) R :=
    ((isACLOn_iff.mp hu_acl) (-R) R (-R) R (by linarith) (by linarith) (subset_univ _)).1
  have hdiff_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), DifferentiableAt ℝ u (e p) :=
    he_mp.quasiMeasurePreserving.ae hu_diff
  have hdiff_swap : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), DifferentiableAt ℝ u (e p.swap) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hdiff_prod
  have hdiff_y : ∀ᵐ y : ℝ ∂volume, ∀ᵐ x : ℝ ∂volume,
      DifferentiableAt ℝ u ((x : ℂ) + (y : ℂ) * I) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hdiff_swap] with y hy
    filter_upwards [hy] with x hx
    simpa only [Prod.swap_prod_mk, he_pair] using hx
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hac_h, hdiff_y] with y hy_ac hy_diff
  by_cases hy : y ∈ Icc (-R) R
  · let γ : ℝ → ℂ := fun x ↦ (x : ℂ) + (y : ℂ) * I
    have hγ_smooth : ContDiff ℝ ∞ γ := (ofRealCLM.contDiff).add contDiff_const
    have hγ_deriv (x : ℝ) : HasDerivAt γ 1 x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
        simpa using (hasDerivAt_id x).ofReal_comp
      exact h1.add_const ((y : ℂ) * I)
    let ψ_fun : ℝ → ℝ := fun x ↦ (φ : ℂ → ℝ) (γ x)
    have hψ_smooth : ContDiff ℝ ∞ ψ_fun := φ.contDiff.comp hγ_smooth
    have hψ_tsupp : tsupport ψ_fun ⊆ Icc (-(R - 1)) (R - 1) := by
      refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
      have hmem : γ x ∈ tsupport (φ : ℂ → ℝ) := subset_tsupport _ hx
      have hrect := hsupp_rect hmem
      simpa [γ] using hrect.1
    have hψ_cpt : HasCompactSupport ψ_fun :=
      IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hψ_tsupp
    have hψ_sub : tsupport ψ_fun ⊆ (⟨Ioo (-R) R, isOpen_Ioo⟩ : Opens ℝ) :=
      hψ_tsupp.trans (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    let ψ : 𝓓(⟨Ioo (-R) R, isOpen_Ioo⟩, ℝ) := ⟨ψ_fun, hψ_smooth, hψ_cpt, hψ_sub⟩
    have hweak1 := (hy_ac hy).hasWeakLineDerivOn
    have hibp := hweak1.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hl_match : ∀ x : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) x 1 = lineDeriv ℝ (φ : ℂ → ℝ) (γ x) 1 := by
      intro x
      have hdφ : HasFDerivAt (φ : ℂ → ℝ) (fderiv ℝ (φ : ℂ → ℝ) (γ x)) (γ x) :=
        (φ.contDiff.differentiable (by simp) (γ x)).hasFDerivAt
      have hdγ : HasFDerivAt γ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℂ)) x :=
        (hγ_deriv x).hasFDerivAt
      have hcomp := (hdφ.comp x hdγ).hasLineDerivAt 1
      have hφ1 : HasLineDerivAt ℝ (φ : ℂ → ℝ) (fderiv ℝ (φ : ℂ → ℝ) (γ x) 1) (γ x) 1 :=
        hdφ.hasLineDerivAt 1
      change lineDeriv ℝ ((φ : ℂ → ℝ) ∘ γ) x 1 = _
      rw [hcomp.lineDeriv, hφ1.lineDeriv]
      simp
    have hr_match : ∀ᵐ x : ℝ ∂volume,
        (ψ : ℝ → ℝ) x • deriv (fun t : ℝ ↦ u (γ t)) x =
          (φ : ℂ → ℝ) (γ x) • fderiv ℝ u (γ x) 1 := by
      filter_upwards [hy_diff] with x hx
      have hcomp := (hx.hasFDerivAt.comp x (hγ_deriv x).hasFDerivAt).hasDerivAt
      change ψ_fun x • deriv (u ∘ γ) x = _
      rw [hcomp.deriv]
      simp [ψ_fun, γ]
    have hl_int : (∫ x, lineDeriv ℝ (φ : ℂ → ℝ) (γ x) 1 • u (γ x)) =
        ∫ x, lineDeriv ℝ (ψ : ℝ → ℝ) x 1 • u (γ x) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hl_match x])
    rw [hl_int, hibp, integral_congr_ae hr_match]
  · have hnot : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ∉ tsupport (φ : ℂ → ℝ) := fun x hmem ↦ by
      have him := (hsupp_rect hmem).2
      simp only [add_im, ofReal_im, ofReal_re, mul_im, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add, mem_Icc] at him
      exact hy ⟨by linarith [him.1], by linarith [him.2]⟩
    have h1 : (fun x : ℝ ↦ lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 •
        u ((x : ℂ) + (y : ℂ) * I)) = 0 := by
      ext x
      have h0 : lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 = 0 := by
        have hev : (φ : ℂ → ℝ) =ᶠ[𝓝 ((x : ℂ) + (y : ℂ) * I)] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp (hnot x)
        rw [hev.lineDeriv_eq]
        exact (hasFDerivAt_const (0 : ℝ) _).hasLineDerivAt 1 |>.lineDeriv
      simp [h0]
    have h2 : (fun x : ℝ ↦ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
        fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) 1) = 0 := by
      ext x; simp [image_eq_zero_of_notMem_tsupport (hnot x)]
    rw [h1, h2]
    simp

/-- Vertical slice weak integration by parts from `IsACLOn Set.univ u`. -/
private lemma hasWeakLineDerivOn_I_of_isACLOn {u : ℂ → ℂ} (hu_cont : Continuous u)
    (hu_acl : IsACLOn Set.univ u) (hu_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ u z)
    (hu_loc : LocallyIntegrable (fderiv ℝ u) volume) :
    TauCeti.HasWeakLineDerivOn volume ⊤ u (fun z ↦ fderiv ℝ u z I) I := by
  have hu_loc_u : LocallyIntegrableOn u (⊤ : Opens ℂ) volume :=
    hu_cont.locallyIntegrable.locallyIntegrableOn _
  have hu_loc_d : LocallyIntegrableOn (fun z ↦ fderiv ℝ u z I) (⊤ : Opens ℂ) volume :=
    (locallyIntegrable_apply_fderiv hu_loc I).locallyIntegrableOn _
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, hu_loc_u, hu_loc_d, fun φ ↦ ?_⟩
  obtain ⟨r₀, hr₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max r₀ 0 + 2
  have hsupp_rect : tsupport (φ : ℂ → ℝ) ⊆
      closedComplexRect (-(R - 1)) (R - 1) (-(R - 1)) (R - 1) := by
    intro z hz
    have hzn : ‖z‖ ≤ max r₀ 0 :=
      (mem_closedBall_zero_iff.mp (hr₀ hz)).trans (le_max_left r₀ 0)
    have hre : |z.re| ≤ R - 1 := (abs_re_le_norm z).trans (by dsimp [R]; linarith)
    have him : |z.im| ≤ R - 1 := (abs_im_le_norm z).trans (by dsimp [R]; linarith)
    exact ⟨abs_le.mp hre, abs_le.mp him⟩
  let e : ℝ × ℝ → ℂ := Complex.measurableEquivRealProd.symm
  have he_mp : MeasurePreserving e volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  have he_apply (p : ℝ × ℝ) : e p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
    apply Complex.ext <;> simp [e]
  have he_pair (x y : ℝ) : e (x, y) = (x : ℂ) + (y : ℂ) * I := he_apply (x, y)
  have hint_lhs : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z I • u z) volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc_u φ I
  have hint_rhs : Integrable (fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ u z I) volume :=
    φ.integrable_smul hu_loc_d
  have hint_lhs_prod : Integrable (fun p : ℝ × ℝ ↦
      lineDeriv ℝ (φ : ℂ → ℝ) (e p) I • u (e p)) (volume.prod volume) :=
    he_mp.integrable_comp_of_integrable hint_lhs
  have hint_rhs_prod : Integrable (fun p : ℝ × ℝ ↦
      (φ : ℂ → ℝ) (e p) • fderiv ℝ u (e p) I) (volume.prod volume) :=
    he_mp.integrable_comp_of_integrable hint_rhs
  have hL_eq : (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z I • u z) =
      ∫ x : ℝ, ∫ y : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I •
        u ((x : ℂ) + (y : ℂ) * I) := by
    rw [← he_mp.integral_comp' (g := fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z I • u z),
      Measure.volume_eq_prod,
      integral_prod (fun p : ℝ × ℝ ↦ lineDeriv ℝ (φ : ℂ → ℝ) (e p) I • u (e p)) hint_lhs_prod]
    simp_rw [he_pair]
  have hR_eq : (∫ z, (φ : ℂ → ℝ) z • fderiv ℝ u z I) =
      ∫ x : ℝ, ∫ y : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
        fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) I := by
    rw [← he_mp.integral_comp' (g := fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ u z I),
      Measure.volume_eq_prod,
      integral_prod (fun p : ℝ × ℝ ↦ (φ : ℂ → ℝ) (e p) • fderiv ℝ u (e p) I) hint_rhs_prod]
    simp_rw [he_pair]
  rw [hL_eq, hR_eq, ← integral_neg]
  have hac_v : ∀ᵐ x : ℝ ∂volume.restrict (Icc (-R) R),
      AbsolutelyContinuousOnInterval (fun y : ℝ ↦ u ((x : ℂ) + (y : ℂ) * I)) (-R) R :=
    ((isACLOn_iff.mp hu_acl) (-R) R (-R) R (by dsimp [R]; linarith [le_max_right r₀ 0])
      (by dsimp [R]; linarith [le_max_right r₀ 0]) (subset_univ _)).2
  have hdiff_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), DifferentiableAt ℝ u (e p) :=
    he_mp.quasiMeasurePreserving.ae hu_diff
  have hdiff_x : ∀ᵐ x : ℝ ∂volume, ∀ᵐ y : ℝ ∂volume,
      DifferentiableAt ℝ u ((x : ℂ) + (y : ℂ) * I) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hdiff_prod] with x hx
    filter_upwards [hx] with y hy
    simpa only [he_pair] using hy
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hac_v, hdiff_x] with x hx_ac hx_diff
  by_cases hx : x ∈ Icc (-R) R
  · let γ : ℝ → ℂ := fun y ↦ (x : ℂ) + (y : ℂ) * I
    have hγ_smooth : ContDiff ℝ ∞ γ :=
      contDiff_const.add ((ofRealCLM.contDiff).mul contDiff_const)
    have hγ_deriv (y : ℝ) : HasDerivAt γ I y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := by
        simpa using (hasDerivAt_id y).ofReal_comp
      have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) I y := by
        simpa using h1.mul_const I
      exact h2.const_add (x : ℂ)
    let ψ_fun : ℝ → ℝ := fun y ↦ (φ : ℂ → ℝ) (γ y)
    have hψ_smooth : ContDiff ℝ ∞ ψ_fun := φ.contDiff.comp hγ_smooth
    have hψ_tsupp : tsupport ψ_fun ⊆ Icc (-(R - 1)) (R - 1) := by
      refine closure_minimal (fun y hy ↦ ?_) isClosed_Icc
      have hmem : γ y ∈ tsupport (φ : ℂ → ℝ) := subset_tsupport _ hy
      have hrect := hsupp_rect hmem
      simpa [γ] using hrect.2
    have hψ_cpt : HasCompactSupport ψ_fun :=
      IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hψ_tsupp
    have hψ_sub : tsupport ψ_fun ⊆ (⟨Ioo (-R) R, isOpen_Ioo⟩ : Opens ℝ) :=
      hψ_tsupp.trans (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    let ψ : 𝓓(⟨Ioo (-R) R, isOpen_Ioo⟩, ℝ) := ⟨ψ_fun, hψ_smooth, hψ_cpt, hψ_sub⟩
    have hweak1 := (hx_ac hx).hasWeakLineDerivOn
    have hibp := hweak1.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hl_match : ∀ y : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) y 1 = lineDeriv ℝ (φ : ℂ → ℝ) (γ y) I := by
      intro y
      have hdφ : HasFDerivAt (φ : ℂ → ℝ) (fderiv ℝ (φ : ℂ → ℝ) (γ y)) (γ y) :=
        (φ.contDiff.differentiable (by simp) (γ y)).hasFDerivAt
      have hdγ : HasFDerivAt γ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I) y :=
        (hγ_deriv y).hasFDerivAt
      have hcomp := (hdφ.comp y hdγ).hasLineDerivAt 1
      have hφI : HasLineDerivAt ℝ (φ : ℂ → ℝ) (fderiv ℝ (φ : ℂ → ℝ) (γ y) I) (γ y) I :=
        hdφ.hasLineDerivAt I
      change lineDeriv ℝ ((φ : ℂ → ℝ) ∘ γ) y 1 = _
      rw [hcomp.lineDeriv, hφI.lineDeriv]
      simp
    have hr_match : ∀ᵐ y : ℝ ∂volume,
        (ψ : ℝ → ℝ) y • deriv (fun t : ℝ ↦ u (γ t)) y =
          (φ : ℂ → ℝ) (γ y) • fderiv ℝ u (γ y) I := by
      filter_upwards [hx_diff] with y hy
      have hcomp := (hy.hasFDerivAt.comp y (hγ_deriv y).hasFDerivAt).hasDerivAt
      change ψ_fun y • deriv (u ∘ γ) y = _
      rw [hcomp.deriv]
      simp [ψ_fun, γ]
    have hl_int : (∫ y, lineDeriv ℝ (φ : ℂ → ℝ) (γ y) I • u (γ y)) =
        ∫ y, lineDeriv ℝ (ψ : ℝ → ℝ) y 1 • u (γ y) :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [hl_match y])
    rw [hl_int, hibp, integral_congr_ae hr_match]
  · have hnot : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ∉ tsupport (φ : ℂ → ℝ) := fun y hmem ↦ by
      have hre := (hsupp_rect hmem).1
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, mem_Icc] at hre
      exact hx ⟨by linarith [hre.1], by linarith [hre.2]⟩
    have h1 : (fun y : ℝ ↦ lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I •
        u ((x : ℂ) + (y : ℂ) * I)) = 0 := by
      ext y
      have h0 : lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I = 0 := by
        have hev : (φ : ℂ → ℝ) =ᶠ[𝓝 ((x : ℂ) + (y : ℂ) * I)] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp (hnot y)
        rw [hev.lineDeriv_eq]
        exact (hasFDerivAt_const (0 : ℝ) _).hasLineDerivAt I |>.lineDeriv
      simp [h0]
    have h2 : (fun y : ℝ ↦ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
        fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) I) = 0 := by
      ext y; simp [image_eq_zero_of_notMem_tsupport (hnot y)]
    rw [h1, h2]
    simp

/-- Every continuous ACL map `u : ℂ → ℂ` that is `ℝ`-differentiable almost everywhere with locally
integrable `fderiv ℝ u` has `fderiv ℝ u` as its weak Fréchet derivative on `ℂ`. -/
theorem hasWeakFDerivOn_of_isACLOn {u : ℂ → ℂ} (hu_cont : Continuous u)
    (hu_acl : IsACLOn Set.univ u) (hu_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ u z)
    (hu_loc : LocallyIntegrable (fderiv ℝ u) volume) :
    TauCeti.HasWeakFDerivOn volume ⊤ u (fderiv ℝ u) := by
  have h1 := hasWeakLineDerivOn_one_of_isACLOn hu_cont hu_acl hu_diff hu_loc
  have hI := hasWeakLineDerivOn_I_of_isACLOn hu_cont hu_acl hu_diff hu_loc
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  have hcomb := (h1.smul_direction v.re).add_direction (hI.smul_direction v.im)
  rw [← hv] at hcomb
  refine hcomb.congr_ae_deriv (Eventually.of_forall fun z ↦ ?_)
  change v.re • fderiv ℝ u z 1 + v.im • fderiv ℝ u z I = fderiv ℝ u z v
  rw [← map_smul, ← map_smul, ← map_add, ← hv]

/-! ### Step 2: Decay at infinity and `fderiv ℝ u ∈ L²(ℂ)` -/

/-- A map `u : ℂ → ℂ` with locally `L²` real derivative that is holomorphic outside a compact set
`K` and vanishes at `∞` has `O(‖z‖⁻²)` derivative decay at `∞`, and hence `fderiv ℝ u ∈ L²(ℂ)`. -/
theorem memLp_fderiv_two_of_differentiableOn_compl_compact {u : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K)
    (hu_l2loc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2) Set.univ volume)
    (hu_hol : DifferentiableOn ℂ u Kᶜ)
    (hu_lim : Tendsto u (cocompact ℂ) (𝓝 0)) :
    MemLp (fderiv ℝ u) 2 volume := by
  obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max r₀ 0 + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [le_max_right r₀ 0]
  have hK_sub : K ⊆ closedBall (0 : ℂ) R :=
    hr₀.trans (closedBall_subset_closedBall (by dsimp [R]; linarith [le_max_left r₀ 0]))
  have hR_inv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
  -- Removable singularity at `0` for `v w = u w⁻¹`.
  let v : ℂ → ℂ := Function.update (fun w : ℂ ↦ u w⁻¹) 0 0
  have hv_hol : DifferentiableOn ℂ v (ball (0 : ℂ) R⁻¹) := by
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds 0 hR_inv_pos)]
    refine ⟨fun w hw ↦ ?_, ?_⟩
    · have hw0 : w ≠ 0 := hw.2
      have hwn : ‖w‖ < R⁻¹ := by simpa [mem_ball, dist_zero_right] using hw.1
      have hinv_gt : R < ‖w⁻¹‖ := by
        rw [norm_inv]
        exact (lt_inv_comm₀ (norm_pos_iff.mpr hw0) hR_pos).mp hwn
      have hinv_compl : w⁻¹ ∈ Kᶜ := fun hmem ↦ by
        have hle : ‖w⁻¹‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hK_sub hmem
        linarith
      have hK_open : IsOpen Kᶜ := hK.isClosed.isOpen_compl
      have hu_at : DifferentiableAt ℂ u w⁻¹ := hu_hol.differentiableAt (hK_open.mem_nhds hinv_compl)
      have hv_ev : v =ᶠ[𝓝 w] fun s : ℂ ↦ u s⁻¹ := by
        filter_upwards [eventually_ne_nhds hw0] with s hs
        exact Function.update_of_ne hs _ _
      exact ((hu_at.comp w (differentiableAt_inv hw0)).congr_of_eventuallyEq
        hv_ev).differentiableWithinAt
    · rw [continuousAt_update_same]
      have hcob : Tendsto (fun w : ℂ ↦ w⁻¹) (𝓝[≠] (0 : ℂ)) (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_nhdsNE_zero
      exact hu_lim.comp hcob
  -- Bound `‖deriv v w‖ ≤ M` on `closedBall 0 (2 * R)⁻¹ ⊆ ball 0 R⁻¹`.
  have h2R_pos : 0 < 2 * R := by positivity
  have hsub_ball : closedBall (0 : ℂ) (2 * R)⁻¹ ⊆ ball (0 : ℂ) R⁻¹ := by
    refine closedBall_subset_ball ?_
    exact inv_strictAnti₀ hR_pos (by linarith)
  have hdv_cont : ContinuousOn (deriv v) (closedBall (0 : ℂ) (2 * R)⁻¹) :=
    (hv_hol.deriv isOpen_ball).continuousOn.mono hsub_ball
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (2 * R)⁻¹).exists_bound_of_continuousOn hdv_cont
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans
    (hM 0 (mem_closedBall_self (inv_nonneg.mpr h2R_pos.le)))
  -- For `‖z‖ ≥ 2 * R`, `‖fderiv ℝ u z‖ ≤ M * ‖z‖ ^ (-2 : ℝ)`.
  have hdecay : ∀ z ∈ (closedBall (0 : ℂ) (2 * R))ᶜ,
      ‖fderiv ℝ u z‖ ≤ M * ‖z‖ ^ (-2 : ℝ) := by
    intro z hz
    have hzn : 2 * R < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (h2R_pos.trans hzn)
    have hzinv_mem : z⁻¹ ∈ closedBall (0 : ℂ) (2 * R)⁻¹ := by
      rw [mem_closedBall, dist_zero_right, norm_inv]
      exact (inv_le_inv₀ (h2R_pos.trans hzn) h2R_pos).mpr hzn.le
    have hv_at : DifferentiableAt ℂ v z⁻¹ :=
      hv_hol.differentiableAt (isOpen_ball.mem_nhds (hsub_ball hzinv_mem))
    have hu_ev : u =ᶠ[𝓝 z] fun s : ℂ ↦ v s⁻¹ := by
      filter_upwards [eventually_ne_nhds hz0] with s hs
      have hs_inv : s⁻¹ ≠ 0 := inv_ne_zero hs
      simp [v, Function.update_of_ne hs_inv]
    have hd_comp : HasDerivAt u (deriv v z⁻¹ * (-(z ^ 2)⁻¹)) z :=
      (hv_at.hasDerivAt.comp z (hasDerivAt_inv hz0)).congr_of_eventuallyEq hu_ev
    have hfd_norm : ‖fderiv ℝ u z‖ = ‖deriv v z⁻¹ * (-(z ^ 2)⁻¹)‖ := by
      have hfd := (hd_comp.hasFDerivAt.restrictScalars ℝ).fderiv
      rw [hfd]
      change ‖((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (deriv v z⁻¹ * -(z ^ 2)⁻¹)).restrictScalars ℝ)‖ = _
      rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_smulRight_apply,
        norm_one, one_mul]
    rw [hfd_norm, norm_mul, norm_neg, norm_inv, norm_pow]
    have hpow : (‖z‖ ^ 2)⁻¹ = ‖z‖ ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (norm_nonneg z), show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
        Real.rpow_natCast]
    rw [hpow]
    exact mul_le_mul_of_nonneg_right (hM z⁻¹ hzinv_mem) (Real.rpow_nonneg (norm_nonneg z) _)
  -- Combine `L²` on `closedBall 0 (2 * R)` and `L²` on `(closedBall 0 (2 * R))ᶜ`.
  have hmeas : AEStronglyMeasurable (fderiv ℝ u) volume :=
    (measurable_fderiv ℝ u).aestronglyMeasurable
  have hin : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2)
      (closedBall (0 : ℂ) (2 * R)) volume :=
    (locallyIntegrableOn_univ.mp hu_l2loc).integrableOn_isCompact (isCompact_closedBall _ _)
  have hout : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2)
      (closedBall (0 : ℂ) (2 * R))ᶜ volume := by
    have hrpow : IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (-4 : ℝ))
        (closedBall (0 : ℂ) (2 * R))ᶜ volume := by
      rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff h2R_pos]
      norm_num [Complex.finrank_real_complex]
    refine Integrable.mono' (hrpow.const_mul (M ^ 2))
      (hmeas.restrict.norm.pow 2) ?_
    rw [ae_restrict_iff' isClosed_closedBall.isOpen_compl.measurableSet]
    refine Eventually.of_forall fun z hz ↦ ?_
    have hle := hdecay z hz
    have hsq : ‖fderiv ℝ u z‖ ^ 2 ≤ (M * ‖z‖ ^ (-2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖fderiv ℝ u z‖ ^ 2 ≤ (M * ‖z‖ ^ (-2 : ℝ)) ^ 2 := hsq
      _ = M ^ 2 * (‖z‖ ^ (-2 : ℝ)) ^ 2 := mul_pow _ _ _
      _ = M ^ 2 * ‖z‖ ^ (-4 : ℝ) := by
        congr 1
        rw [← Real.rpow_natCast (‖z‖ ^ (-2 : ℝ)) 2, ← Real.rpow_mul (norm_nonneg z)]
        norm_num
  have hunion : Integrable (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2) volume := by
    have h := hin.union hout
    rwa [union_compl_self, integrableOn_univ] at h
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hunion

/-! ### Step 3: Global `L²` Beurling identity `B₂(∂_{\bar z} u) = ∂_z u` -/

/-- Continuous `ℝ`-linear map extracting the `∂_{\bar z}` component of a real derivative. -/
private noncomputable def wirtingerBarCLM : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (2 : ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) +
    I • ContinuousLinearMap.apply ℝ ℂ I)

/-- Continuous `ℝ`-linear map extracting the `∂_z` component of a real derivative. -/
private noncomputable def wirtingerCLM : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (2 : ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) -
    I • ContinuousLinearMap.apply ℝ ℂ I)

private lemma wirtingerBarCLM_apply (A : ℂ →L[ℝ] ℂ) :
    wirtingerBarCLM A = (2 : ℂ)⁻¹ * (A 1 + I * A I) := by
  simp [wirtingerBarCLM, smul_eq_mul]
  ring

private lemma wirtingerCLM_apply (A : ℂ →L[ℝ] ℂ) :
    wirtingerCLM A = (2 : ℂ)⁻¹ * (A 1 - I * A I) := by
  simp [wirtingerCLM, smul_eq_mul]

/-- For a compactly supported `W^{1,2}` map `w : ℂ → ℂ`, `beurlingL2 ℂ (∂_{\bar z} w) = ∂_z w`. -/
private lemma beurlingL2_conjWirtinger_eq_wirtinger_of_hasCompactSupport
    {w : ℂ → ℂ} {Dw : ℂ → ℂ →L[ℝ] ℂ}
    (hw_weak : TauCeti.HasWeakFDerivOn volume ⊤ w Dw)
    (hw_cpt : HasCompactSupport w)
    (hw_cont : Continuous w)
    (hDw_mem : MemLp Dw 2 volume) :
    TauCeti.beurlingL2 ℂ (wirtingerBarCLM.compLpL 2 volume (hDw_mem.toLp Dw)) =
      wirtingerCLM.compLpL 2 volume (hDw_mem.toLp Dw) := by
  let ρ : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking one_pos
  have hρ_tend : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  let wn (n : ℕ) : ℂ → ℂ := (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w
  have hwn_smooth (n : ℕ) : ContDiff ℝ ∞ (wn n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
      hw_cont.locallyIntegrable
  have hwn_cpt (n : ℕ) : HasCompactSupport (wn n) := by
    refine IsCompact.of_isClosed_subset
      ((isCompact_closedBall (0 : ℂ) (ρ n).rOut).add hw_cpt.isCompact) (isClosed_tsupport _)
      (ContDiffBump.tsupport_normed_convolution_subset (ρ n))
  have hwn_fderiv (n : ℕ) : fderiv ℝ (wn n) =
      (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Dw := by
    ext z v
    have hflip : wn n = w ⋆[(ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip, volume]
        (ρ n).normed volume :=
      (convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ))).symm
    rw [hflip, hw_weak.fderiv_convolution_right hw_cont.locallyIntegrable
      (hDw_mem.locallyIntegrable one_le_two) ((ρ n).normed volume) (ρ n).contDiff_normed
      (ρ n).hasCompactSupport_normed z (fun _ _ ↦ trivial)]
    have hflipD : (Dw ⋆[(ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ →L[ℝ] ℂ)).flip, volume]
          (ρ n).normed volume) =
        ((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ →L[ℝ] ℂ), volume] Dw) :=
      convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ →L[ℝ] ℂ))
    rw [hflipD]
  have hDw_conv : Tendsto
      (fun n ↦ eLpNorm (fderiv ℝ (wn n) - Dw) 2 volume) atTop (𝓝 0) := by
    simp_rw [hwn_fderiv]
    exact TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top hρ_tend hDw_mem
  have hwn_fd_mem (n : ℕ) : MemLp (fderiv ℝ (wn n)) 2 volume :=
    ((hwn_smooth n).continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hwn_cpt n).fderiv ℝ)
  have hwn_Lp_tend : Tendsto (fun n ↦ (hwn_fd_mem n).toLp (fderiv ℝ (wn n)))
      atTop (𝓝 (hDw_mem.toLp Dw)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hDw_conv.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [(hwn_fd_mem n).coeFn_toLp, hDw_mem.coeFn_toLp] with z h1 h2
    simp [h1, h2]
  have hbar_tend : Tendsto
      (fun n ↦ wirtingerBarCLM.compLpL 2 volume ((hwn_fd_mem n).toLp (fderiv ℝ (wn n))))
      atTop (𝓝 (wirtingerBarCLM.compLpL 2 volume (hDw_mem.toLp Dw))) :=
    (wirtingerBarCLM.compLpL 2 volume).continuous.tendsto _ |>.comp hwn_Lp_tend
  have hdel_tend : Tendsto
      (fun n ↦ wirtingerCLM.compLpL 2 volume ((hwn_fd_mem n).toLp (fderiv ℝ (wn n))))
      atTop (𝓝 (wirtingerCLM.compLpL 2 volume (hDw_mem.toLp Dw))) :=
    (wirtingerCLM.compLpL 2 volume).continuous.tendsto _ |>.comp hwn_Lp_tend
  have hstep (n : ℕ) :
      TauCeti.beurlingL2 ℂ
          (wirtingerBarCLM.compLpL 2 volume ((hwn_fd_mem n).toLp (fderiv ℝ (wn n)))) =
        wirtingerCLM.compLpL 2 volume ((hwn_fd_mem n).toLp (fderiv ℝ (wn n))) := by
    let Wn : 𝓢(ℂ, ℂ) := (hwn_cpt n).toSchwartzMap (hwn_smooth n)
    have hWn_coe : (Wn : ℂ → ℂ) = wn n := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
    have h1 : wirtingerBarCLM.compLpL 2 volume ((hwn_fd_mem n).toLp (fderiv ℝ (wn n))) =
        (SchwartzMap.conjWirtingerDerivCLM ℂ Wn).toLp 2 volume := by
      apply Lp.ext
      filter_upwards [wirtingerBarCLM.coeFn_compLpL ((hwn_fd_mem n).toLp (fderiv ℝ (wn n))),
        (hwn_fd_mem n).coeFn_toLp,
        (SchwartzMap.conjWirtingerDerivCLM ℂ Wn).coeFn_toLp (p := 2) two_ne_zero volume]
        with z hL hfd hS
      rw [hL, hfd, hS, SchwartzMap.conjWirtingerDerivCLM_apply, hWn_coe,
        TauCeti.conjWirtingerDeriv_apply, wirtingerBarCLM_apply]
      simp [smul_eq_mul]
    have h2 : wirtingerCLM.compLpL 2 volume ((hwn_fd_mem n).toLp (fderiv ℝ (wn n))) =
        (SchwartzMap.wirtingerDerivCLM ℂ Wn).toLp 2 volume := by
      apply Lp.ext
      filter_upwards [wirtingerCLM.coeFn_compLpL ((hwn_fd_mem n).toLp (fderiv ℝ (wn n))),
        (hwn_fd_mem n).coeFn_toLp,
        (SchwartzMap.wirtingerDerivCLM ℂ Wn).coeFn_toLp (p := 2) two_ne_zero volume]
        with z hL hfd hS
      rw [hL, hfd, hS, SchwartzMap.wirtingerDerivCLM_apply, hWn_coe,
        TauCeti.wirtingerDeriv_apply, wirtingerCLM_apply]
      simp [smul_eq_mul]
    rw [h1, h2]
    exact TauCeti.beurlingL2_toLp_conjWirtingerDerivCLM Wn
  have hB := ((TauCeti.beurlingL2 ℂ).continuous.tendsto _).comp hbar_tend
  exact tendsto_nhds_unique (hB.congr fun n ↦ hstep n) hdel_tend

/-- Helper: `L²` membership of `planarWirtingerDerivBar u` from `MemLp (fderiv ℝ u) 2 volume`. -/
private lemma memLp_planarWirtingerDerivBar_two {u : ℂ → ℂ} (h : MemLp (fderiv ℝ u) 2 volume) :
    MemLp (planarWirtingerDerivBar u) 2 volume := by
  have hmeas : AEStronglyMeasurable (planarWirtingerDerivBar u) volume :=
    (measurable_planarWirtingerDerivBar u).aestronglyMeasurable
  refine h.of_le hmeas (Eventually.of_forall fun z ↦ ?_)
  rw [planarWirtingerDerivBar_eq_fderiv, norm_mul, norm_inv, norm_ofNat]
  have h1 : ‖fderiv ℝ u z 1‖ ≤ ‖fderiv ℝ u z‖ := by simpa using (fderiv ℝ u z).le_opNorm 1
  have hI : ‖fderiv ℝ u z I‖ ≤ ‖fderiv ℝ u z‖ := by simpa using (fderiv ℝ u z).le_opNorm I
  have htri : ‖fderiv ℝ u z 1 + I * fderiv ℝ u z I‖ ≤ 2 * ‖fderiv ℝ u z‖ := by
    calc ‖fderiv ℝ u z 1 + I * fderiv ℝ u z I‖
        ≤ ‖fderiv ℝ u z 1‖ + ‖I * fderiv ℝ u z I‖ := norm_add_le _ _
      _ = ‖fderiv ℝ u z 1‖ + ‖fderiv ℝ u z I‖ := by rw [norm_mul, norm_I, one_mul]
      _ ≤ 2 * ‖fderiv ℝ u z‖ := by linarith
  linarith

/-- Helper: `L²` membership of `planarWirtingerDeriv u` from `MemLp (fderiv ℝ u) 2 volume`. -/
private lemma memLp_planarWirtingerDeriv_two {u : ℂ → ℂ} (h : MemLp (fderiv ℝ u) 2 volume) :
    MemLp (planarWirtingerDeriv u) 2 volume := by
  have hmeas : AEStronglyMeasurable (planarWirtingerDeriv u) volume :=
    (measurable_planarWirtingerDeriv u).aestronglyMeasurable
  refine h.of_le hmeas (Eventually.of_forall fun z ↦ ?_)
  rw [planarWirtingerDeriv_eq_fderiv, norm_mul, norm_inv, norm_ofNat]
  have h1 : ‖fderiv ℝ u z 1‖ ≤ ‖fderiv ℝ u z‖ := by simpa using (fderiv ℝ u z).le_opNorm 1
  have hI : ‖fderiv ℝ u z I‖ ≤ ‖fderiv ℝ u z‖ := by simpa using (fderiv ℝ u z).le_opNorm I
  have htri : ‖fderiv ℝ u z 1 - I * fderiv ℝ u z I‖ ≤ 2 * ‖fderiv ℝ u z‖ := by
    calc ‖fderiv ℝ u z 1 - I * fderiv ℝ u z I‖
        ≤ ‖fderiv ℝ u z 1‖ + ‖I * fderiv ℝ u z I‖ := norm_sub_le _ _
      _ = ‖fderiv ℝ u z 1‖ + ‖fderiv ℝ u z I‖ := by rw [norm_mul, norm_I, one_mul]
      _ ≤ 2 * ‖fderiv ℝ u z‖ := by linarith
  linarith

/-- Global `L²` Beurling identity: if `u : ℂ → ℂ` is continuous, tends to `0` at `∞`, and has
weak Fréchet derivative `fderiv ℝ u ∈ L²(ℂ)`, then
`beurlingL2 ℂ (∂_{\bar z} u) = ∂_z u` in `L²(ℂ)`. -/
private lemma beurlingL2_conjWirtingerDeriv_eq_wirtingerDeriv {u : ℂ → ℂ}
    (hu_cont : Continuous u)
    (hu_weak : TauCeti.HasWeakFDerivOn volume ⊤ u (fderiv ℝ u))
    (hu_mem : MemLp (fderiv ℝ u) 2 volume)
    (hu_lim : Tendsto u (cocompact ℂ) (𝓝 0)) :
    TauCeti.beurlingL2 ℂ ((memLp_planarWirtingerDerivBar_two hu_mem).toLp
        (planarWirtingerDerivBar u)) =
      (memLp_planarWirtingerDeriv_two hu_mem).toLp (planarWirtingerDeriv u) := by
  obtain ⟨C₀, hC₀, hcut⟩ := TauCeti.exists_cutoff_fderiv_bound (E := ℂ)
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hR (n : ℕ) : 0 < R n := by positivity
  choose χ χ' hχs hχ01 hχ1 hχ0 hχd hχ' using fun n ↦ hcut 0 (R n) (hR n)
  have hχfd (n : ℕ) (z : ℂ) : ‖fderiv ℝ (χ n) z‖ ≤ C₀ * (R n)⁻¹ := by
    rw [(hχd n z).fderiv]; exact (hχ' n).1 z
  have hχ_cpt (n : ℕ) : HasCompactSupport (χ n) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * R n)) fun z hz ↦
      hχ0 n z (by simpa [mem_closedBall] using hz)
  let wn (n : ℕ) : ℂ → ℂ := fun z ↦ χ n z • u z
  let Dn (n : ℕ) : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
    χ n z • fderiv ℝ u z + (fderiv ℝ (χ n) z).smulRight (u z)
  have hwn_weak (n : ℕ) : TauCeti.HasWeakFDerivOn volume ⊤ (wn n) (Dn n) :=
    hu_weak.contDiff_smul (hχs n ⊤)
  have hwn_cpt (n : ℕ) : HasCompactSupport (wn n) := (hχ_cpt n).smul_right
  have hwn_cont (n : ℕ) : Continuous (wn n) := ((hχs n 0).continuous).smul hu_cont
  have hterm1_mem (n : ℕ) : MemLp (fun z ↦ χ n z • fderiv ℝ u z) 2 volume := by
    refine hu_mem.of_le
      (((hχs n 0).continuous.aestronglyMeasurable).smul hu_mem.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hχ01 n z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 n z).2
  have hterm2_cont (n : ℕ) : Continuous (fun z ↦ (fderiv ℝ (χ n) z).smulRight (u z)) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ ℂ).continuous₂.comp₂
      ((hχs n 1).continuous_fderiv one_ne_zero) hu_cont
  have hterm2_cpt (n : ℕ) : HasCompactSupport (fun z ↦ (fderiv ℝ (χ n) z).smulRight (u z)) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) (2 * R n))
      (isClosed_tsupport _) (closure_minimal (fun z hz ↦ ?_) isClosed_closedBall)
    by_contra hnot
    have hzero : fderiv ℝ (χ n) z = 0 := by
      have hev : χ n =ᶠ[𝓝 z] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with y hy
        exact hχ0 n y (by simpa [mem_closedBall] using hy)
      rw [hev.fderiv_eq]
      exact (hasFDerivAt_const (0 : ℝ) z).fderiv
    exact hz (by simp [hzero])
  have hterm2_mem (n : ℕ) : MemLp (fun z ↦ (fderiv ℝ (χ n) z).smulRight (u z)) 2 volume :=
    (hterm2_cont n).memLp_of_hasCompactSupport (hterm2_cpt n)
  have hDn_mem (n : ℕ) : MemLp (Dn n) 2 volume := (hterm1_mem n).add (hterm2_mem n)
  -- Part A: `(χ n - 1) • fderiv ℝ u → 0` in `L²` by dominated convergence.
  have hterm1_tend :
      Tendsto (fun n ↦ eLpNorm (fun z ↦ χ n z • fderiv ℝ u z - fderiv ℝ u z) 2 volume)
      atTop (𝓝 0) := by
    have ht := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := volume) (l := atTop) (q := 2)
      (C := 1) ENNReal.ofNat_ne_top
      (f := fun n z ↦ χ n z • fderiv ℝ u z - fderiv ℝ u z)
      (g := (0 : ℂ → ℂ →L[ℝ] ℂ))
      (Eventually.of_forall fun n ↦ ((hterm1_mem n).sub hu_mem).aestronglyMeasurable)
      hu_mem
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦ by
        rw [Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul, eNorm_le_iff_norm_le]
        have hsub : χ n z • fderiv ℝ u z - fderiv ℝ u z = (χ n z - 1) • fderiv ℝ u z := by
          rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [(hχ01 n z).2])]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχ01 n z).1]))
      (Eventually.of_forall fun z ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
        have hz_mem : z ∈ closedBall (0 : ℂ) (R n) := by
          rw [mem_closedBall, dist_zero_right]
          have := (Nat.le_ceil ‖z‖).trans (Nat.cast_le.mpr hn)
          dsimp [R]; linarith
        simp [hχ1 n z hz_mem])
    simpa [sub_zero] using ht
  -- Part B: `(fderiv ℝ (χ n) ·).smulRight (u ·) → 0` in `L²` using `u → 0` at `∞`.
  have hterm2_tend : Tendsto
      (fun n ↦ eLpNorm (fun z ↦ (fderiv ℝ (χ n) z).smulRight (u z)) 2 volume) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨0, fun _ _ ↦ le_top⟩
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    let K : ℝ := 2 * (C₀ + 1) * √Real.pi
    have hK_pos : 0 < K := by positivity
    let δ : ℝ := ε.toReal / K
    have hδ_pos : 0 < δ := div_pos hε_pos hK_pos
    obtain ⟨S, hS_cpt, hS_sub⟩ := Filter.mem_cocompact.mp (hu_lim (closedBall_mem_nhds 0 hδ_pos))
    obtain ⟨rS, hrS⟩ := hS_cpt.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨⌈max rS 0⌉₊ + 1, fun n hn ↦ ?_⟩
    have hRn_gt : rS < R n := by
      have h1 : rS ≤ max rS 0 := le_max_left rS 0
      have h2 : max rS 0 ≤ (⌈max rS 0⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : ((⌈max rS 0⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      push_cast at h3
      dsimp [R]; linarith
    have hpt : ∀ z : ℂ, ‖(fderiv ℝ (χ n) z).smulRight (u z)‖ ≤
        (closedBall (0 : ℂ) (2 * R n)).indicator (fun _ ↦ (C₀ + 1) * (R n)⁻¹ * δ) z := by
      intro z
      by_cases h1 : z ∈ closedBall (0 : ℂ) (R n)
      · by_cases h1' : z ∈ ball (0 : ℂ) (R n)
        · have hev : χ n =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
            filter_upwards [isOpen_ball.mem_nhds h1'] with y hy
            exact hχ1 n y (ball_subset_closedBall hy)
          have hdz : fderiv ℝ (χ n) z = 0 := by
            rw [hev.fderiv_eq]; exact (hasFDerivAt_const (1 : ℝ) z).fderiv
          rw [hdz]
          simp only [ContinuousLinearMap.zero_smulRight, norm_zero]
          exact indicator_nonneg (fun _ _ ↦ by positivity) z
        · have hz_ge : R n ≤ ‖z‖ := by simpa [mem_ball, dist_zero_right] using h1'
          have hz_notS : z ∉ S := fun hzS ↦ by
            have hle : ‖z‖ ≤ rS := by simpa [mem_closedBall, dist_zero_right] using hrS hzS
            linarith
          have hu_le : ‖u z‖ ≤ δ := by
            simpa [mem_closedBall, dist_zero_right] using hS_sub hz_notS
          have h2mem : z ∈ closedBall (0 : ℂ) (2 * R n) :=
            closedBall_subset_closedBall (by linarith [hR n]) h1
          rw [indicator_of_mem h2mem, ContinuousLinearMap.norm_smulRight_apply]
          calc ‖fderiv ℝ (χ n) z‖ * ‖u z‖ ≤ (C₀ * (R n)⁻¹) * δ :=
                mul_le_mul (hχfd n z) hu_le (norm_nonneg _) (by positivity)
            _ ≤ (C₀ + 1) * (R n)⁻¹ * δ := by
                gcongr; linarith
      · by_cases h2 : z ∈ closedBall (0 : ℂ) (2 * R n)
        · have hz_gt : R n < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using h1
          have hz_notS : z ∉ S := fun hzS ↦ by
            have hle : ‖z‖ ≤ rS := by simpa [mem_closedBall, dist_zero_right] using hrS hzS
            linarith
          have hu_le : ‖u z‖ ≤ δ := by
            simpa [mem_closedBall, dist_zero_right] using hS_sub hz_notS
          rw [indicator_of_mem h2, ContinuousLinearMap.norm_smulRight_apply]
          calc ‖fderiv ℝ (χ n) z‖ * ‖u z‖ ≤ (C₀ * (R n)⁻¹) * δ :=
                mul_le_mul (hχfd n z) hu_le (norm_nonneg _) (by positivity)
            _ ≤ (C₀ + 1) * (R n)⁻¹ * δ := by
                gcongr; linarith
        · have hev : χ n =ᶠ[𝓝 z] 0 := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h2] with y hy
            exact hχ0 n y (by simpa [mem_closedBall] using hy)
          have hdz : fderiv ℝ (χ n) z = 0 := by
            rw [hev.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) z).fderiv
          rw [hdz, indicator_of_notMem h2]
          simp
    have hnorm_le : eLpNorm (fun z ↦ (fderiv ℝ (χ n) z).smulRight (u z)) 2 volume ≤
        eLpNorm ((closedBall (0 : ℂ) (2 * R n)).indicator
          (fun _ ↦ (C₀ + 1) * (R n)⁻¹ * δ)) 2 volume :=
      eLpNorm_mono_real (hterm2_cont n).aestronglyMeasurable hpt
    refine hnorm_le.trans ?_
    rw [Complex.eLpNorm_two_indicator_closedBall_const,
      Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have hcalc : (C₀ + 1) * (R n)⁻¹ * δ * (2 * R n * √Real.pi) = ε.toReal := by
      have hRn0 : R n ≠ 0 := (hR n).ne'
      dsimp [δ, K]
      field_simp [hRn0, hK_pos.ne']
    rw [hcalc, ENNReal.ofReal_toReal hε_top]
  -- Combine Parts A and B: `Dn n → fderiv ℝ u` in `L²(ℂ)`.
  have hDn_tend : Tendsto (fun n ↦ (hDn_mem n).toLp (Dn n))
      atTop (𝓝 (hu_mem.toLp (fderiv ℝ u))) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hsum : Tendsto (fun n ↦ eLpNorm (fun z ↦ χ n z • fderiv ℝ u z - fderiv ℝ u z) 2 volume +
        eLpNorm (fun z ↦ (fderiv ℝ (χ n) z).smulRight (u z)) 2 volume) atTop (𝓝 0) := by
      simpa using hterm1_tend.add hterm2_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
      fun n ↦ ?_
    have hae : (⇑((hDn_mem n).toLp (Dn n)) - ⇑(hu_mem.toLp (fderiv ℝ u))) =ᵐ[volume]
        (fun z ↦ χ n z • fderiv ℝ u z - fderiv ℝ u z) +
          fun z ↦ (fderiv ℝ (χ n) z).smulRight (u z) := by
      filter_upwards [(hDn_mem n).coeFn_toLp, hu_mem.coeFn_toLp] with z h1 h2
      rw [Pi.sub_apply, h1, h2]
      dsimp only [Dn, Pi.add_apply]
      abel
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_add_le one_le_two
  have hbar_tend : Tendsto (fun n ↦ wirtingerBarCLM.compLpL 2 volume ((hDn_mem n).toLp (Dn n)))
      atTop (𝓝 (wirtingerBarCLM.compLpL 2 volume (hu_mem.toLp (fderiv ℝ u)))) :=
    (wirtingerBarCLM.compLpL 2 volume).continuous.tendsto _ |>.comp hDn_tend
  have hdel_tend : Tendsto (fun n ↦ wirtingerCLM.compLpL 2 volume ((hDn_mem n).toLp (Dn n)))
      atTop (𝓝 (wirtingerCLM.compLpL 2 volume (hu_mem.toLp (fderiv ℝ u)))) :=
    (wirtingerCLM.compLpL 2 volume).continuous.tendsto _ |>.comp hDn_tend
  have hstep (n : ℕ) :
      TauCeti.beurlingL2 ℂ (wirtingerBarCLM.compLpL 2 volume ((hDn_mem n).toLp (Dn n))) =
        wirtingerCLM.compLpL 2 volume ((hDn_mem n).toLp (Dn n)) :=
    beurlingL2_conjWirtinger_eq_wirtinger_of_hasCompactSupport
      (hwn_weak n) (hwn_cpt n) (hwn_cont n) (hDn_mem n)
  have hlim_eq :
      TauCeti.beurlingL2 ℂ (wirtingerBarCLM.compLpL 2 volume (hu_mem.toLp (fderiv ℝ u))) =
      wirtingerCLM.compLpL 2 volume (hu_mem.toLp (fderiv ℝ u)) :=
    tendsto_nhds_unique ((((TauCeti.beurlingL2 ℂ).continuous.tendsto _).comp hbar_tend).congr hstep)
      hdel_tend
  have hbar_id : wirtingerBarCLM.compLpL 2 volume (hu_mem.toLp (fderiv ℝ u)) =
      (memLp_planarWirtingerDerivBar_two hu_mem).toLp (planarWirtingerDerivBar u) := by
    apply Lp.ext
    filter_upwards [wirtingerBarCLM.coeFn_compLpL (hu_mem.toLp (fderiv ℝ u)), hu_mem.coeFn_toLp,
      (memLp_planarWirtingerDerivBar_two hu_mem).coeFn_toLp] with z hL hD ht
    rw [hL, hD, ht, wirtingerBarCLM_apply, planarWirtingerDerivBar_eq_fderiv]
  have hdel_id : wirtingerCLM.compLpL 2 volume (hu_mem.toLp (fderiv ℝ u)) =
      (memLp_planarWirtingerDeriv_two hu_mem).toLp (planarWirtingerDeriv u) := by
    apply Lp.ext
    filter_upwards [wirtingerCLM.coeFn_compLpL (hu_mem.toLp (fderiv ℝ u)), hu_mem.coeFn_toLp,
      (memLp_planarWirtingerDeriv_two hu_mem).coeFn_toLp] with z hL hD ht
    rw [hL, hD, ht, wirtingerCLM_apply, planarWirtingerDeriv_eq_fderiv]
  rw [← hbar_id, ← hdel_id]
  exact hlim_eq

/-! ### Step 4: Main uniqueness theorem -/

/-- **Uniqueness for compactly supported Beltrami solutions.** If `u : ℂ → ℂ` is continuous, ACL,
a.e. `ℝ`-differentiable with locally `L²` gradient, holomorphic off `tsupport μ`, tends to `0` at
`∞`, and solves `∂_{\bar z} u = μ * ∂_z u` a.e. for a compactly supported `k`-Beltrami coefficient
(`0 ≤ k < 1`), then `u = 0` everywhere on `ℂ`. -/
theorem eq_zero_of_compactBeltrami_vanishing {k : ℝ} {μ u : ℂ → ℂ}
    (hk : IsBeltramiCoeff k) (hμc : HasCompactSupport μ) (hμk : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hu_cont : Continuous u) (hu_acl : IsACLOn Set.univ u)
    (hu_diff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ u z)
    (hu_l2loc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2) Set.univ volume)
    (hu_bel : ∀ᵐ z : ℂ ∂volume, planarWirtingerDerivBar u z = μ z * planarWirtingerDeriv u z)
    (hu_hol : DifferentiableOn ℂ u (tsupport μ)ᶜ)
    (hu_lim : Tendsto u (cocompact ℂ) (𝓝 0)) :
    ∀ z : ℂ, u z = 0 := by
  have hu_mem : MemLp (fderiv ℝ u) 2 volume :=
    memLp_fderiv_two_of_differentiableOn_compl_compact hμc.isCompact hu_l2loc hu_hol hu_lim
  have hu_weak : TauCeti.HasWeakFDerivOn volume ⊤ u (fderiv ℝ u) :=
    hasWeakFDerivOn_of_isACLOn hu_cont hu_acl hu_diff (hu_mem.locallyIntegrable one_le_two)
  have hbar_mem := memLp_planarWirtingerDerivBar_two hu_mem
  have hdel_mem := memLp_planarWirtingerDeriv_two hu_mem
  let gbar : Lp ℂ 2 volume := hbar_mem.toLp (planarWirtingerDerivBar u)
  let gdel : Lp ℂ 2 volume := hdel_mem.toLp (planarWirtingerDeriv u)
  have hB_eq : TauCeti.beurlingL2 ℂ gbar = gdel :=
    beurlingL2_conjWirtingerDeriv_eq_wirtingerDeriv hu_cont hu_weak hu_mem hu_lim
  -- `‖gbar‖ ≤ k * ‖gdel‖ = k * ‖B₂ gbar‖ ≤ k * ‖gbar‖`.
  have hnorm_le : ‖gbar‖ ≤ k * ‖gdel‖ := by
    have hle_eLp : eLpNorm (planarWirtingerDerivBar u) 2 volume ≤
        ENNReal.ofReal k * eLpNorm (planarWirtingerDeriv u) 2 volume := by
      have h1 : eLpNorm (planarWirtingerDerivBar u) 2 volume ≤
          eLpNorm (k • (fun z ↦ ‖planarWirtingerDeriv u z‖)) 2 volume := by
        refine eLpNorm_mono_ae hbar_mem.aestronglyMeasurable ?_
        filter_upwards [hu_bel, hμk] with z hbel hzk
        rw [hbel, norm_mul, Pi.smul_apply, smul_eq_mul,
          Real.norm_of_nonneg (mul_nonneg hk.nonneg (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right hzk (norm_nonneg _)
      refine h1.trans_eq ?_
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hk.nonneg,
        eLpNorm_norm _ hdel_mem.aestronglyMeasurable]
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hbar_mem.coeFn_toLp,
      eLpNorm_congr_ae hdel_mem.coeFn_toLp]
    have hfin : ENNReal.ofReal k * eLpNorm (planarWirtingerDeriv u) 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdel_mem.eLpNorm_ne_top
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.nonneg] using
      ENNReal.toReal_mono hfin hle_eLp
  have hgdel_le : ‖gdel‖ ≤ ‖gbar‖ := by
    rw [← hB_eq]
    exact ((TauCeti.beurlingL2 ℂ).le_opNorm gbar).trans
      (mul_le_of_le_one_left (norm_nonneg _) TauCeti.norm_beurlingL2_le)
  have hgbar_zero : gbar = 0 := by
    have hle : ‖gbar‖ ≤ k * ‖gbar‖ := hnorm_le.trans (mul_le_mul_of_nonneg_left hgdel_le hk.nonneg)
    have hnorm0 : ‖gbar‖ = 0 := by nlinarith [norm_nonneg gbar, hk.lt_one]
    exact norm_eq_zero.mp hnorm0
  -- Hence `∂_{\bar z} u = 0` a.e., so Weyl's lemma makes `u` entire.
  have hbar_ae_zero : planarWirtingerDerivBar u =ᵐ[volume] 0 := by
    filter_upwards [hbar_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with z h1 h2
    have h0 : gbar z = 0 := by rw [hgbar_zero]; exact h2
    exact h1.symm.trans h0
  have hweak_cr : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ u 0 := by
    have hcr := hu_weak.hasWeakConjWirtingerDerivOn
    refine hcr.congr_ae_deriv ?_
    rw [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [hbar_ae_zero] with z hz
    simpa only [planarWirtingerDerivBar_eq_fderiv, smul_eq_mul] using hz
  have hu_entire : Differentiable ℂ u :=
    differentiableOn_univ.mp (hweak_cr.differentiableOn hu_cont.continuousOn)
  -- Liouville's theorem forces `u = 0`.
  have hu_bdd : Bornology.IsBounded (Set.range u) := by
    obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp (hu_lim (closedBall_mem_nhds 0 one_pos))
    refine ((hK_comp.image hu_cont).isBounded.union
      (isBounded_closedBall (x := (0 : ℂ)) (r := 1))).subset ?_
    rintro _ ⟨z, rfl⟩
    exact (em (z ∈ K)).imp (fun hz ↦ ⟨z, hz, rfl⟩) fun hz ↦ hK_sub hz
  have hu_const : ∀ z : ℂ, u z = u 0 := fun z ↦ hu_entire.apply_eq_apply_of_bounded hu_bdd z 0
  have hu0 : u 0 = 0 := tendsto_nhds_unique tendsto_const_nhds (hu_lim.congr hu_const)
  intro z
  exact (hu_const z).trans hu0

end Complex
