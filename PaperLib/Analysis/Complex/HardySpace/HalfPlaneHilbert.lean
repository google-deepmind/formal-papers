/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HalfPlaneCarleson.VerticalHardy
public import PaperLib.Analysis.Complex.HardySpace.PaleyWiener
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Conjugation
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Hilbert-Space Carrier, Cayley Isomorphism, Conjugation, and Composition Operators on `H²(ℂ_+)`

Hilbert-space carrier `Complex.HalfPlaneHardySpace` of `H²(ℂ_+)` inside `Lp ℂ 2 imagAxisMeasure`
via the Paley–Wiener isometry, holomorphic evaluation, continuous evaluation functional `evalCLM`,
reproducing kernels, vertical-`L²`-bound representations (`mkOfVerticalBound` and
`ofHolomorphicBound`), bounded holomorphic multipliers `mulBoundedHolomorphic`, canonical Borel
measurable extension `canonicalExt`, canonical conjugations `diskConj` and `conj`, unitary Cayley
isomorphism `cayleyEquiv : TauCeti.HardySpace ≃ₗᵢ[ℂ] HalfPlaneHardySpace`, separability, and
bounded composition operators.

## Main declarations

- Carrier & evaluation: `Complex.paleyWienerSub`, `Complex.halfPlaneHardySubmodule`,
  `Complex.mem_halfPlaneHardySubmodule_iff`, `Complex.HalfPlaneHardySpace`,
  `Complex.isClosed_halfPlaneHardySubmodule`, `Complex.paleyWienerEquiv`,
  `Complex.coe_paleyWienerEquiv_ae`, `Complex.HalfPlaneHardySpace.halfPlaneFunction`,
  `Complex.HalfPlaneHardySpace.differentiableOn_halfPlaneFunction`,
  `Complex.HalfPlaneHardySpace.hasHalfPlaneVerticalL2Bound_halfPlaneFunction`,
  `Complex.HalfPlaneHardySpace.ext_halfPlaneFunction`,
  `Complex.HalfPlaneHardySpace.eq_zero_iff_forall_halfPlaneFunction_eq_zero`,
  `Complex.HalfPlaneHardySpace.norm_halfPlaneFunction_le`,
  `Complex.HalfPlaneHardySpace.ofIsInHalfPlaneHardy`.
- Reproducing kernels & evaluation functional: `Complex.HalfPlaneHardySpace.reproducingKernel`,
`Complex.HalfPlaneHardySpace.halfPlaneFunction_reproducingKernel`,
`Complex.HalfPlaneHardySpace.inner_reproducingKernel`,
`Complex.HalfPlaneHardySpace.norm_reproducingKernel_sq`,
`Complex.HalfPlaneHardySpace.norm_reproducingKernel`,
`Complex.HalfPlaneHardySpace.reproducingKernel_ne_zero`,
`Complex.HalfPlaneHardySpace.eq_reproducingKernel_iff`, `Complex.HalfPlaneHardySpace.evalCLM`,
`Complex.HalfPlaneHardySpace.evalCLM_def`, `Complex.HalfPlaneHardySpace.norm_evalCLM`.
- Vertical-`L²` bound, multipliers & canonical extension:
`Complex.HalfPlaneHardySpace.mkOfVerticalBound`,
`Complex.HalfPlaneHardySpace.mkOfVerticalBound_def`,
`Complex.HalfPlaneHardySpace.halfPlaneFunction_mkOfVerticalBound`,
`Complex.HalfPlaneHardySpace.norm_mkOfVerticalBound_sq`,
`Complex.HalfPlaneHardySpace.norm_mkOfVerticalBound_sq_le`,
`Complex.HalfPlaneHardySpace.ofHolomorphicBound`,
`Complex.HalfPlaneHardySpace.halfPlaneFunction_ofHolomorphicBound`,
`Complex.HalfPlaneHardySpace.norm_sq_ofHolomorphicBound_le`,
`Complex.HalfPlaneHardySpace.tendsto_integral_norm_sq_ofHolomorphicBound`,
`Complex.HalfPlaneHardySpace.mulBoundedHolomorphic`,
`Complex.HalfPlaneHardySpace.mulBoundedHolomorphic_def`,
`Complex.HalfPlaneHardySpace.halfPlaneFunction_mulBoundedHolomorphic`,
`Complex.HalfPlaneHardySpace.norm_mulBoundedHolomorphic_le`,
`Complex.HalfPlaneHardySpace.norm_mulBoundedHolomorphic_apply_le`,
`Complex.HalfPlaneHardySpace.canonicalExt`, `Complex.HalfPlaneHardySpace.measurable_canonicalExt`,
`Complex.HalfPlaneHardySpace.canonicalExt_ae_eq_coeLp`,
`Complex.HalfPlaneHardySpace.norm_sq_eq_integral_canonicalExt`,
`Complex.HalfPlaneHardySpace.inner_eq_integral_canonicalExt`,
`Complex.HalfPlaneHardySpace.halfPlaneFunction_eq_integral_inv_sub_canonicalExt`,
`Complex.HalfPlaneHardySpace.halfPlaneFunction_eq_poisson_integral_canonicalExt`,
`Complex.HalfPlaneHardySpace.canonicalExt_eq_of_continuousOn`.
- Conjugations, Cayley & composition operators: `TauCeti.HardySpace.diskConj`,
  `TauCeti.HardySpace.diskFunction_diskConj`, `Complex.HalfPlaneHardySpace.conj`,
  `Complex.HalfPlaneHardySpace.halfPlaneFunction_conj`, `Complex.HalfPlaneHardySpace.cayleyEquiv`,
  `Complex.HalfPlaneHardySpace.halfPlaneFunction_cayleyEquiv`,
  `Complex.HalfPlaneHardySpace.diskFunction_cayleyEquiv_symm`,
  `Complex.HalfPlaneHardySpace.cayleyEquiv_diskConj`,
  `Complex.HalfPlaneHardySpace.IsCompositionOp`, `Complex.HalfPlaneHardySpace.HasBoundedCompOp`,
  `Complex.HalfPlaneHardySpace.compOp`, `Complex.HalfPlaneHardySpace.eq_of_isCompositionOp`,
  `Complex.HalfPlaneHardySpace.adjoint_compOp_reproducingKernel`,
  `Complex.HalfPlaneHardySpace.isCompositionOp_id`,
  `Complex.HalfPlaneHardySpace.isCompositionOp_vertShift`,
  `Complex.HalfPlaneHardySpace.not_hasBoundedCompOp_const`.

## References

* V. V. Fávaro, P. V. Hai, O. R. Severiano, *Complex symmetry of linear fractional composition
  operators on a half-plane*, arXiv:2204.09146 (2022) (source licensed under CC BY 4.0). -/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open PaperLib
open scoped ENNReal FourierTransform InnerProductSpace

namespace Complex

section Helpers

private lemma inner_Lp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F G : Lp ℂ 2 μ) : ⟪F, G⟫_ℂ = ∫ t : α, star (F t) * G t ∂μ :=
  (L2.inner_def F G).trans
    (integral_congr_ae (ae_of_all _ fun t ↦ by simp [RCLike.inner_apply, mul_comm]))
private lemma inner_toLp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ t : α, star (f t) * g t ∂μ := by
  rw [inner_Lp_eq_integral]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t h1 h2; rw [h1, h2]
private lemma integral_norm_sq_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (G : Lp ℂ 2 μ) : ∫ t : α, ‖G t‖ ^ 2 ∂μ = ‖G‖ ^ 2 := by
  have h := inner_Lp_eq_integral G G
  rw [inner_self_eq_norm_sq_to_K, show (fun t : α ↦ star (G t) * G t) =
      fun t : α ↦ ((‖G t‖ ^ 2 : ℝ) : ℂ) by ext t; simp [Complex.conj_mul'],
    integral_complex_ofReal] at h
  simp [← Complex.ofReal_pow] at h; exact h.symm
private lemma integral_norm_sq_eq_norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) : ∫ t : α, ‖f t‖ ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 :=
  (integral_norm_sq_Lp (hf.toLp f)).symm.trans
    (integral_congr_ae (hf.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])) |>.symm
private lemma ofReal_norm_sq_eq_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x : H) : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
  simp [← Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
private lemma norm_sub_sq_eq_zero_of_inner_eq {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : H → K)
    (hT : ∀ x y : H, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) {x : H} {y : K}
    (hxy : ∀ z : H, ⟪T z, y⟫_ℂ = ⟪z, x⟫_ℂ) (hyy : ⟪y, y⟫_ℂ = ⟪x, x⟫_ℂ) : T x = y := by
  apply sub_eq_zero.mp; rw [← norm_eq_zero, ← sq_eq_zero_iff]; apply Complex.ofReal_injective
  rw [ofReal_norm_sq_eq_inner, Complex.ofReal_zero, inner_sub_left, inner_sub_right,
    inner_sub_right, hT x x, hxy x, ← inner_conj_symm y (T x), hxy x, inner_conj_symm, hyy]; ring
private lemma vertical_mem_openRightHalfPlane {x : ℝ} (hx : 0 < x) (ω : ℝ) :
    (x : ℂ) + I * (ω : ℂ) ∈ openRightHalfPlane := by
  rw [mem_openRightHalfPlane_iff]; simp [hx]
private lemma continuous_vertical_slice {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F openRightHalfPlane)
    {x : ℝ} (hx : 0 < x) : Continuous (fun ω : ℝ ↦ F ((x : ℂ) + I * (ω : ℂ))) :=
  hF.continuousOn.comp_continuous (continuous_const.add (continuous_const.mul continuous_ofReal))
    (vertical_mem_openRightHalfPlane hx)
private lemma exists_seq_ae_of_tendsto_integral_sq {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ}
    (hf_mem : ∀ k : ℕ, MemLp (f k) 2 volume) (hg_mem : MemLp g 2 volume)
    (htend : Tendsto (fun k : ℕ ↦ ∫ ω : ℝ, ‖f k ω - g ω‖ ^ 2) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω : ℝ, Tendsto (fun k ↦ f (φ k) ω) atTop (𝓝 (g ω)) := by
  let F : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun k ↦ (hf_mem k).toLp (f k)
  let G : Lp ℂ 2 (volume : Measure ℝ) := hg_mem.toLp g
  have hF_tend : Tendsto F atTop (𝓝 G) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : (fun k : ℕ ↦ ‖F k - G‖) =
        fun k : ℕ ↦ Real.sqrt (∫ ω : ℝ, ‖f k ω - g ω‖ ^ 2) := funext fun k ↦ by
      have hsub_ae : ⇑(F k - G) =ᵐ[volume] fun ω ↦ f k ω - g ω := by
        filter_upwards [Lp.coeFn_sub (F k) G, (hf_mem k).coeFn_toLp, hg_mem.coeFn_toLp]
          with ω h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
      rw [← Real.sqrt_sq (norm_nonneg (F k - G)), ← integral_norm_sq_Lp (F k - G)]
      exact congrArg Real.sqrt (integral_congr_ae (hsub_ae.mono fun _ h ↦ by dsimp only; rw [h]))
    rw [hnorm_eq]; simpa using htend.sqrt
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hF_tend).exists_seq_tendsto_ae
  refine ⟨φ, hφ_mono, ?_⟩
  filter_upwards [hφ_ae, ae_all_iff.mpr fun k ↦ (hf_mem (φ k)).coeFn_toLp,
    hg_mem.coeFn_toLp] with ω hlim hfk hg
  exact (hlim.congr' (Eventually.of_forall fun k ↦ hfk k)).trans (by rw [hg])
end Helpers

/-! ### Hilbert-Space Carrier `Complex.HalfPlaneHardySpace` -/

section Carrier
private def paleyWienerToLp (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    Lp ℂ 2 imagAxisMeasure :=
  (memLp_of_isInHalfPlaneHardy (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ))).toLp
    (halfPlaneLaplaceExt (σ : ℝ → ℂ))
private lemma inner_paleyWienerToLp (σ μ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ⟪paleyWienerToLp μ, paleyWienerToLp σ⟫_ℂ = ⟪μ, σ⟫_ℂ := by
  have hσ := Lp.memLp σ; have hμ := Lp.memLp μ
  rw [paleyWienerToLp, paleyWienerToLp, inner_toLp_eq_integral
      (memLp_of_isInHalfPlaneHardy (isInHalfPlaneHardy_halfPlaneLaplaceExt hμ))
      (memLp_of_isInHalfPlaneHardy (isInHalfPlaneHardy_halfPlaneLaplaceExt hσ)),
    inner_Lp_eq_integral μ σ, integral_imagAxisMeasure_eq, Complex.real_smul,
    integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _),
    integral_halfPlaneLaplaceExt_mul_star_boundary hσ hμ]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _
/-- The Paley–Wiener linear isometry `Lp ℂ 2 (volume.restrict (Ioi 0)) →ₗᵢ[ℂ] Lp ℂ 2
imagAxisMeasure`. -/
def paleyWienerSub : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗᵢ[ℂ] Lp ℂ 2 imagAxisMeasure where
  toFun := paleyWienerToLp
  map_add' σ₁ σ₂ := norm_sub_sq_eq_zero_of_inner_eq paleyWienerToLp
    (fun x y ↦ inner_paleyWienerToLp y x)
    (fun z ↦ by rw [inner_add_right, inner_paleyWienerToLp, inner_paleyWienerToLp, inner_add_right])
    (by simp only [inner_add_left, inner_add_right, inner_paleyWienerToLp])
  map_smul' c σ := norm_sub_sq_eq_zero_of_inner_eq paleyWienerToLp
    (fun x y ↦ inner_paleyWienerToLp y x)
    (fun z ↦ by simp only [RingHom.id_apply, inner_smul_right, inner_paleyWienerToLp])
    (by simp only [RingHom.id_apply, inner_smul_left, inner_smul_right, inner_paleyWienerToLp])
  norm_map' σ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_; apply Complex.ofReal_injective
    change ((‖paleyWienerToLp σ‖ ^ 2 : ℝ) : ℂ) = ((‖σ‖ ^ 2 : ℝ) : ℂ)
    rw [ofReal_norm_sq_eq_inner, ofReal_norm_sq_eq_inner, inner_paleyWienerToLp]
theorem paleyWienerSub_apply_ae (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    (paleyWienerSub σ : ℂ → ℂ) =ᵐ[imagAxisMeasure] halfPlaneLaplaceExt (σ : ℝ → ℂ) :=
  (memLp_of_isInHalfPlaneHardy (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ))).coeFn_toLp
theorem inner_paleyWienerSub (σ μ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ⟪paleyWienerSub σ, paleyWienerSub μ⟫_ℂ = ⟪σ, μ⟫_ℂ := inner_paleyWienerToLp μ σ
/-- The Hardy submodule of `Lp ℂ 2 imagAxisMeasure` defined as the range of `paleyWienerSub`. -/
def halfPlaneHardySubmodule : Submodule ℂ (Lp ℂ 2 imagAxisMeasure) :=
  LinearMap.range paleyWienerSub.toLinearMap
theorem halfPlaneHardySubmodule_def :
    halfPlaneHardySubmodule = LinearMap.range paleyWienerSub.toLinearMap := by rfl
/-- `halfPlaneHardySubmodule` is a closed subspace of `Lp ℂ 2 imagAxisMeasure`. -/
theorem isClosed_halfPlaneHardySubmodule :
    IsClosed (halfPlaneHardySubmodule : Set (Lp ℂ 2 imagAxisMeasure)) :=
  paleyWienerSub.isometry.isClosedEmbedding.isClosed_range
/-- The Hilbert-space carrier of `H²(ℂ_+)`, realized as `halfPlaneHardySubmodule`. -/
abbrev HalfPlaneHardySpace := ↥halfPlaneHardySubmodule
/-- `HalfPlaneHardySpace` is a complete complex Hilbert space. -/
instance : CompleteSpace HalfPlaneHardySpace := isClosed_halfPlaneHardySubmodule.completeSpace_coe
/-- Unitary Paley–Wiener equivalence `Lp ℂ 2 (volume.restrict (Ioi 0)) ≃ₗᵢ[ℂ]
HalfPlaneHardySpace`. -/
def paleyWienerEquiv : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) ≃ₗᵢ[ℂ] HalfPlaneHardySpace where
  __ := LinearEquiv.ofBijective
    (paleyWienerSub.toLinearMap.codRestrict halfPlaneHardySubmodule fun σ ↦ ⟨σ, rfl⟩)
    ⟨fun _ _ h ↦ paleyWienerSub.injective (congrArg Subtype.val h),
      fun ⟨_, σ, hσ⟩ ↦ ⟨σ, Subtype.ext hσ⟩⟩
  norm_map' σ := paleyWienerSub.norm_map σ
@[simp] theorem paleyWienerEquiv_apply (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ((paleyWienerEquiv σ : HalfPlaneHardySpace) : Lp ℂ 2 imagAxisMeasure) =
      paleyWienerSub σ := by rfl
@[simp] theorem paleyWienerEquiv_symm_apply (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))
    (h : paleyWienerSub σ ∈ halfPlaneHardySubmodule) :
    paleyWienerEquiv.symm ⟨paleyWienerSub σ, h⟩ = σ :=
  paleyWienerEquiv.symm_apply_eq.mpr (Subtype.ext rfl)
@[simp] theorem paleyWienerSub_paleyWienerEquiv_symm (f : HalfPlaneHardySpace) :
    paleyWienerSub (paleyWienerEquiv.symm f) = (f : Lp ℂ 2 imagAxisMeasure) := by
  simpa only [← paleyWienerEquiv_apply] using
    congrArg Subtype.val (paleyWienerEquiv.apply_symm_apply f)
theorem coe_paleyWienerEquiv_ae (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ((paleyWienerEquiv σ : Lp ℂ 2 imagAxisMeasure) : ℂ → ℂ) =ᵐ[imagAxisMeasure]
      halfPlaneLaplaceExt (σ : ℝ → ℂ) :=
  paleyWienerSub_apply_ae σ
private lemma toLp_eq_paleyWienerSub_of_isInHalfPlaneHardy {F : ℂ → ℂ}
    (hF : IsInHalfPlaneHardy F) :
    ∃ σ : ℝ → ℂ, ∃ hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))),
      (memLp_of_isInHalfPlaneHardy hF).toLp F = paleyWienerSub (hσ.toLp σ) ∧
      (∀ z ∈ openRightHalfPlane, F z = halfPlaneLaplace σ z) := by
  obtain ⟨σ, hσ, hrep, _, hbdry, _⟩ := paleyWiener_converse hF
  have hF_mem := memLp_of_isInHalfPlaneHardy hF
  have hF_lap := memLp_of_isInHalfPlaneHardy (isInHalfPlaneHardy_halfPlaneLaplaceExt hσ)
  have hzero : hF_mem.toLp F = hF_lap.toLp (halfPlaneLaplaceExt σ) := by
    ext1
    exact (hF_mem.coeFn_toLp.trans (ae_imagAxisMeasure_iff.mpr hbdry)).trans hF_lap.coeFn_toLp.symm
  have hpair : ∀ {a b : ℝ → ℂ} (ha : MemLp a 2 (volume.restrict (Ioi (0 : ℝ))))
      (hb : MemLp b 2 (volume.restrict (Ioi (0 : ℝ))))
      (hFa : MemLp (halfPlaneLaplaceExt a) 2 imagAxisMeasure)
      (hFb : MemLp (halfPlaneLaplaceExt b) 2 imagAxisMeasure),
      ⟪hFa.toLp (halfPlaneLaplaceExt a), hFb.toLp (halfPlaneLaplaceExt b)⟫_ℂ =
        ∫ t in Ioi (0 : ℝ), b t * star (a t) := fun ha hb hFa hFb ↦ by
    rw [inner_toLp_eq_integral hFa hFb, integral_imagAxisMeasure_eq, Complex.real_smul,
      integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)]
    exact integral_halfPlaneLaplaceExt_mul_star_boundary hb ha
  have hlap_eq : hF_lap.toLp (halfPlaneLaplaceExt σ) = paleyWienerSub (hσ.toLp σ) := by
    set F₂ := memLp_of_isInHalfPlaneHardy (isInHalfPlaneHardy_halfPlaneLaplaceExt
      (Lp.memLp (hσ.toLp σ)))
    change hF_lap.toLp (halfPlaneLaplaceExt σ) = F₂.toLp (halfPlaneLaplaceExt (hσ.toLp σ : ℝ → ℂ))
    have hae := hσ.coeFn_toLp
    have hc : ∀ {u v : ℝ → ℂ}, u =ᵐ[volume.restrict (Ioi (0 : ℝ))] σ →
        v =ᵐ[volume.restrict (Ioi (0 : ℝ))] σ →
        ∫ t in Ioi (0 : ℝ), u t * star (v t) = ∫ t in Ioi (0 : ℝ), σ t * star (σ t) :=
      fun hu hv ↦ integral_congr_ae ((hu.and hv).mono fun t ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2])
    apply sub_eq_zero.mp; rw [← norm_eq_zero, ← sq_eq_zero_iff]; apply Complex.ofReal_injective
    rw [ofReal_norm_sq_eq_inner, Complex.ofReal_zero, inner_sub_left, inner_sub_right,
      inner_sub_right, hpair hσ hσ hF_lap hF_lap, hpair hσ (Lp.memLp _) hF_lap F₂,
      hpair (Lp.memLp _) hσ F₂ hF_lap, hpair (Lp.memLp _) (Lp.memLp _) F₂ F₂,
      hc hae .rfl, hc .rfl hae, hc hae hae]; ring
  exact ⟨σ, hσ, hzero.trans hlap_eq, hrep⟩
theorem mem_halfPlaneHardySubmodule_iff {f : Lp ℂ 2 imagAxisMeasure} :
    f ∈ halfPlaneHardySubmodule ↔
      ∃ F : ℂ → ℂ, IsInHalfPlaneHardy F ∧ (f : ℂ → ℂ) =ᵐ[imagAxisMeasure] F := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨halfPlaneLaplaceExt (σ : ℝ → ℂ),
      isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ),
      hσ ▸ paleyWienerSub_apply_ae σ⟩, fun ⟨F, hF, hf⟩ ↦ ?_⟩
  obtain ⟨σ, hσ, heq, _⟩ := toLp_eq_paleyWienerSub_of_isInHalfPlaneHardy hF
  refine ⟨hσ.toLp σ, heq.symm.trans ?_⟩
  ext1; exact (memLp_of_isInHalfPlaneHardy hF).coeFn_toLp.trans hf.symm
end Carrier

/-! ### Holomorphic Evaluation, Embeddings from `IsInHalfPlaneHardy`, and Reproducing Kernels -/

namespace HalfPlaneHardySpace
/-- Holomorphic evaluation of `f : HalfPlaneHardySpace` on `openRightHalfPlane` (`0` outside). -/
def halfPlaneFunction (f : HalfPlaneHardySpace) (w : ℂ) : ℂ :=
  let _ := Classical.propDecidable
  if w ∈ openRightHalfPlane then halfPlaneLaplace (paleyWienerEquiv.symm f : ℝ → ℂ) w else 0
theorem halfPlaneFunction_def (f : HalfPlaneHardySpace) (w : ℂ) :
    f.halfPlaneFunction w = let _ := Classical.propDecidable
      if w ∈ openRightHalfPlane then halfPlaneLaplace (paleyWienerEquiv.symm f : ℝ → ℂ) w
      else 0 := by rfl
@[grind =] theorem halfPlaneFunction_of_mem (f : HalfPlaneHardySpace) {w : ℂ}
    (hw : w ∈ openRightHalfPlane) :
    f.halfPlaneFunction w = halfPlaneLaplace (paleyWienerEquiv.symm f : ℝ → ℂ) w := by
  classical simp [halfPlaneFunction_def, hw]
@[simp] theorem halfPlaneFunction_of_notMem (f : HalfPlaneHardySpace) {w : ℂ}
    (hw : w ∉ openRightHalfPlane) : f.halfPlaneFunction w = 0 := by
  classical simp [halfPlaneFunction_def, hw]
@[simp] theorem halfPlaneFunction_paleyWienerEquiv (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))
    {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    (paleyWienerEquiv σ).halfPlaneFunction w = halfPlaneLaplace (σ : ℝ → ℂ) w := by
  rw [halfPlaneFunction_of_mem _ hw]; simp
@[simp] theorem halfPlaneFunction_zero (w : ℂ) :
    (0 : HalfPlaneHardySpace).halfPlaneFunction w = 0 := by
  by_cases hw : w ∈ openRightHalfPlane
  · rw [halfPlaneFunction_of_mem _ hw, map_zero]
    exact (congrFun (halfPlaneLaplace_congr_ae (Lp.coeFn_zero _ _ _)) w).trans
      (halfPlaneLaplace_zero w)
  · simp [hw]
@[simp] theorem halfPlaneFunction_add (f g : HalfPlaneHardySpace) (w : ℂ) :
    (f + g).halfPlaneFunction w = f.halfPlaneFunction w + g.halfPlaneFunction w := by
  by_cases hw : w ∈ openRightHalfPlane
  · rw [halfPlaneFunction_of_mem _ hw, halfPlaneFunction_of_mem _ hw,
      halfPlaneFunction_of_mem _ hw, map_add,
      congrFun (halfPlaneLaplace_congr_ae (Lp.coeFn_add _ _)) w]
    exact halfPlaneLaplace_add (Lp.memLp _) (Lp.memLp _) hw
  · simp [hw]
@[simp] theorem halfPlaneFunction_smul (c : ℂ) (f : HalfPlaneHardySpace) (w : ℂ) :
    (c • f).halfPlaneFunction w = c * f.halfPlaneFunction w := by
  by_cases hw : w ∈ openRightHalfPlane
  · rw [halfPlaneFunction_of_mem _ hw, halfPlaneFunction_of_mem _ hw, map_smul,
      congrFun (halfPlaneLaplace_congr_ae (Lp.coeFn_smul c _)) w]
    exact halfPlaneLaplace_smul c _ w
  · simp [hw]
@[simp] theorem halfPlaneFunction_neg (f : HalfPlaneHardySpace) (w : ℂ) :
    (-f).halfPlaneFunction w = -f.halfPlaneFunction w := by
  simpa only [neg_one_smul, neg_one_mul] using halfPlaneFunction_smul (-1 : ℂ) f w
@[simp] theorem halfPlaneFunction_sub (f g : HalfPlaneHardySpace) (w : ℂ) :
    (f - g).halfPlaneFunction w = f.halfPlaneFunction w - g.halfPlaneFunction w := by
  simp only [sub_eq_add_neg, halfPlaneFunction_add, halfPlaneFunction_neg]
/-- Every `f.halfPlaneFunction` is holomorphic on `openRightHalfPlane`. -/
theorem differentiableOn_halfPlaneFunction (f : HalfPlaneHardySpace) :
    DifferentiableOn ℂ f.halfPlaneFunction openRightHalfPlane :=
  (differentiableOn_halfPlaneLaplace (Lp.memLp (paleyWienerEquiv.symm f))).congr
    fun _ hw ↦ halfPlaneFunction_of_mem f hw
theorem analyticOnNhd_halfPlaneFunction (f : HalfPlaneHardySpace) :
    AnalyticOnNhd ℂ f.halfPlaneFunction openRightHalfPlane :=
  f.differentiableOn_halfPlaneFunction.analyticOnNhd isOpen_openRightHalfPlane
theorem isInHalfPlaneHardy_halfPlaneLaplaceExt_symm (f : HalfPlaneHardySpace) :
    IsInHalfPlaneHardy (halfPlaneLaplaceExt (paleyWienerEquiv.symm f : ℝ → ℂ)) :=
  isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp _)
theorem halfPlaneHardyNormSq_halfPlaneLaplaceExt_symm (f : HalfPlaneHardySpace) :
    halfPlaneHardyNormSq (halfPlaneLaplaceExt (paleyWienerEquiv.symm f : ℝ → ℂ)) = ‖f‖ ^ 2 := by
  rw [halfPlaneHardyNormSq_halfPlaneLaplaceExt (Lp.memLp _),
    integral_norm_sq_eq_norm_toLp_sq (Lp.memLp _), Lp.toLp_coeFn, LinearIsometryEquiv.norm_map]
/-- Every `f : HalfPlaneHardySpace` satisfies the uniform vertical-`L²` condition on
`openRightHalfPlane`. -/
theorem hasHalfPlaneVerticalL2Bound_halfPlaneFunction (f : HalfPlaneHardySpace) :
    HasHalfPlaneVerticalL2Bound f.halfPlaneFunction :=
  (isInHalfPlaneHardy_halfPlaneLaplaceExt_symm f).hasHalfPlaneVerticalL2Bound.congr fun w hw ↦ by
    rw [halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hw, halfPlaneFunction_of_mem f hw]
/-- Normalized vertical `L²` slices of `f.halfPlaneFunction` converge to `‖f‖ ^ 2` as `x → 0⁺`. -/
theorem tendsto_integral_norm_halfPlaneFunction_sq (f : HalfPlaneHardySpace) :
    Tendsto (fun x : ℝ ↦
        (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖f.halfPlaneFunction ((x : ℂ) + I * (y : ℂ))‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (‖f‖ ^ 2)) := by
  have ht := tendsto_integral_norm_halfPlaneLaplace_sq (Lp.memLp (paleyWienerEquiv.symm f))
  rw [integral_norm_sq_eq_norm_toLp_sq (Lp.memLp _), Lp.toLp_coeFn,
    LinearIsometryEquiv.norm_map] at ht
  refine ht.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
  congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only; symm
  rw [halfPlaneFunction_of_mem f (by simpa [mem_openRightHalfPlane_iff] using hx)]
/-- Vectors in `HalfPlaneHardySpace` are equal if their `halfPlaneFunction`s agree on `ℂ_+`. -/
theorem ext_halfPlaneFunction {f g : HalfPlaneHardySpace}
    (h : ∀ w ∈ openRightHalfPlane, f.halfPlaneFunction w = g.halfPlaneFunction w) : f = g := by
  apply paleyWienerEquiv.symm.injective; apply Lp.ext
  exact ae_eq_Ioi_of_halfPlaneLaplace_eq (Lp.memLp _) (Lp.memLp _) fun w hw ↦ by
    simpa [halfPlaneFunction_of_mem _ hw] using h w hw
/-- An element of `HalfPlaneHardySpace` is zero iff its `halfPlaneFunction` vanishes on `ℂ_+`. -/
theorem eq_zero_iff_forall_halfPlaneFunction_eq_zero (f : HalfPlaneHardySpace) :
    f = 0 ↔ ∀ w ∈ openRightHalfPlane, f.halfPlaneFunction w = 0 :=
  ⟨fun h _ _ ↦ by rw [h, halfPlaneFunction_zero],
    fun h ↦ ext_halfPlaneFunction fun w hw ↦ by rw [h w hw, halfPlaneFunction_zero]⟩
/-- Pointwise evaluation bound `‖f.halfPlaneFunction w‖ ≤ ‖f‖ / √(2 * w.re)` on `ℂ_+`. -/
theorem norm_halfPlaneFunction_le (f : HalfPlaneHardySpace) {w : ℂ}
    (hw : w ∈ openRightHalfPlane) : ‖f.halfPlaneFunction w‖ ≤ ‖f‖ / Real.sqrt (2 * w.re) := by
  have hw0 : 0 < 2 * w.re := by linarith [mem_openRightHalfPlane_iff.mp hw]
  rw [halfPlaneFunction_of_mem f hw]; refine (norm_halfPlaneLaplace_le (Lp.memLp _) hw).trans_eq ?_
  rw [integral_norm_sq_eq_norm_toLp_sq (Lp.memLp _), Lp.toLp_coeFn,
    LinearIsometryEquiv.norm_map, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _),
    Real.rpow_neg hw0.le, ← Real.sqrt_eq_rpow, inv_mul_eq_div]
/-- Embeds any `F : ℂ → ℂ` satisfying `IsInHalfPlaneHardy F` into `HalfPlaneHardySpace`. -/
def ofIsInHalfPlaneHardy {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) : HalfPlaneHardySpace :=
  let hmem := toLp_eq_paleyWienerSub_of_isInHalfPlaneHardy hF
  ⟨(memLp_of_isInHalfPlaneHardy hF).toLp F,
    let ⟨σ, hσ, heq, _⟩ := hmem; ⟨hσ.toLp σ, heq.symm⟩⟩
theorem coe_ofIsInHalfPlaneHardy_ae {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    ((ofIsInHalfPlaneHardy hF : HalfPlaneHardySpace) : ℂ → ℂ) =ᵐ[imagAxisMeasure] F :=
  (memLp_of_isInHalfPlaneHardy hF).coeFn_toLp
@[simp] theorem halfPlaneFunction_ofIsInHalfPlaneHardy {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F)
    {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    (ofIsInHalfPlaneHardy hF).halfPlaneFunction w = F w := by
  obtain ⟨σ, hσ, heq, hrep⟩ := toLp_eq_paleyWienerSub_of_isInHalfPlaneHardy hF
  have hsymm : paleyWienerEquiv.symm (ofIsInHalfPlaneHardy hF) = hσ.toLp σ := by
    apply paleyWienerEquiv.injective; ext1
    rw [paleyWienerEquiv_apply, paleyWienerSub_paleyWienerEquiv_symm]; exact heq
  rw [halfPlaneFunction_of_mem _ hw, hsymm,
    congrFun (halfPlaneLaplace_congr_ae hσ.coeFn_toLp) w, hrep w hw]
/-- Squared norm identity `‖ofIsInHalfPlaneHardy hF‖ ^ 2 = halfPlaneHardyNormSq F`. -/
theorem norm_sq_ofIsInHalfPlaneHardy {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    ‖ofIsInHalfPlaneHardy hF‖ ^ 2 = halfPlaneHardyNormSq F := by
  rw [← Submodule.norm_coe, halfPlaneHardyNormSq_def, ← integral_norm_sq_Lp]
  exact integral_congr_ae ((coe_ofIsInHalfPlaneHardy_ae hF).mono fun s hs ↦ by dsimp only; rw [hs])
/-- The Cauchy reproducing kernel `K_u(s) = (s + star u)⁻¹` at `u : openRightHalfPlane`. -/
def reproducingKernel (u : openRightHalfPlane) : HalfPlaneHardySpace :=
  ofIsInHalfPlaneHardy (show IsInHalfPlaneHardy (fun s : ℂ ↦ (s + star (u : ℂ))⁻¹) from
    (isInHalfPlaneHardy_inv_sub (lam := -star (u : ℂ))
      (neg_star_mem_openRightHalfPlane_iff.mp (by simp))).congr
      (fun s _ ↦ by dsimp only; rw [sub_neg_eq_add]))
@[simp] theorem halfPlaneFunction_reproducingKernel (u : openRightHalfPlane) {w : ℂ}
    (hw : w ∈ openRightHalfPlane) :
    (reproducingKernel u).halfPlaneFunction w = (w + star (u : ℂ))⁻¹ := by
  rw [reproducingKernel, halfPlaneFunction_ofIsInHalfPlaneHardy _ hw]
/-- Reproducing identity `⟪reproducingKernel u, f⟫_ℂ = f.halfPlaneFunction u`. -/
@[simp↓] theorem inner_reproducingKernel (u : openRightHalfPlane) (f : HalfPlaneHardySpace) :
    ⟪reproducingKernel u, f⟫_ℂ = f.halfPlaneFunction u := by
  have hKu_ae : ((reproducingKernel u : HalfPlaneHardySpace) : ℂ → ℂ) =ᵐ[imagAxisMeasure]
      fun s : ℂ ↦ (s + star (u : ℂ))⁻¹ := by
    rw [reproducingKernel]; exact coe_ofIsInHalfPlaneHardy_ae _
  have hf_ae : (f : ℂ → ℂ) =ᵐ[imagAxisMeasure]
      halfPlaneLaplaceExt (paleyWienerEquiv.symm f : ℝ → ℂ) := by
    rw [← paleyWienerSub_paleyWienerEquiv_symm f]; exact paleyWienerSub_apply_ae _
  change ⟪(reproducingKernel u : Lp ℂ 2 imagAxisMeasure), (f : Lp ℂ 2 imagAxisMeasure)⟫_ℂ = _
  rw [inner_Lp_eq_integral]
  have hae : (fun s : ℂ ↦ star ((reproducingKernel u : Lp ℂ 2 imagAxisMeasure) s) *
        (f : Lp ℂ 2 imagAxisMeasure) s) =ᵐ[imagAxisMeasure]
      fun s : ℂ ↦ (star (s - (-star (u : ℂ))))⁻¹ •
        halfPlaneLaplaceExt (paleyWienerEquiv.symm f : ℝ → ℂ) s := by
    filter_upwards [hKu_ae, hf_ae] with s h1 h2; rw [h1, h2, sub_neg_eq_add, star_inv₀, smul_eq_mul]
  rw [integral_congr_ae hae, integral_inv_star_sub_smul_imagAxisMeasure
      (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp _))
      (neg_star_mem_openRightHalfPlane_iff.mp (by simp)),
    star_neg, neg_neg, star_star, halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ u.property,
    halfPlaneFunction_of_mem f u.property]
/-- Squared norm `‖reproducingKernel u‖ ^ 2 = (2 * u.re)⁻¹` of `reproducingKernel u`. -/
theorem norm_reproducingKernel_sq (u : openRightHalfPlane) :
    ‖reproducingKernel u‖ ^ 2 = (2 * (u : ℂ).re)⁻¹ := by
  have hre : ((u : ℂ) + star (u : ℂ)) = ((2 * (u : ℂ).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  apply Complex.ofReal_injective; rw [ofReal_norm_sq_eq_inner, inner_reproducingKernel,
    halfPlaneFunction_reproducingKernel u u.property, hre, ← Complex.ofReal_inv]
/-- Norm `‖reproducingKernel u‖ = (√(2 * u.re))⁻¹` of `reproducingKernel u`. -/
theorem norm_reproducingKernel (u : openRightHalfPlane) :
    ‖reproducingKernel u‖ = (Real.sqrt (2 * (u : ℂ).re))⁻¹ := by
  rw [← Real.sqrt_inv, ← norm_reproducingKernel_sq u, Real.sqrt_sq (norm_nonneg _)]
@[simp] theorem reproducingKernel_ne_zero (u : openRightHalfPlane) : reproducingKernel u ≠ 0 := by
  rw [← norm_pos_iff, norm_reproducingKernel u]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [mem_openRightHalfPlane_iff.mp u.property]))
/-- Uniqueness characterization of `reproducingKernel u` by its reproducing property. -/
theorem eq_reproducingKernel_iff (u : openRightHalfPlane) (k : HalfPlaneHardySpace) :
    k = reproducingKernel u ↔ ∀ f : HalfPlaneHardySpace, ⟪k, f⟫_ℂ = f.halfPlaneFunction u :=
  ⟨fun h f ↦ h ▸ inner_reproducingKernel u f,
    fun h ↦ ext_inner_right ℂ fun f ↦ (h f).trans (inner_reproducingKernel u f).symm⟩
/-- Continuous linear evaluation functional `f ↦ f.halfPlaneFunction w` on `HalfPlaneHardySpace`
(totalized to `0` when `w ∉ openRightHalfPlane`). -/
def evalCLM (w : ℂ) : HalfPlaneHardySpace →L[ℂ] ℂ :=
  let _ := Classical.propDecidable
  if hw : w ∈ openRightHalfPlane then innerSL ℂ (reproducingKernel ⟨w, hw⟩) else 0
theorem evalCLM_def (w : ℂ) :
    evalCLM w = let _ := Classical.propDecidable
      if hw : w ∈ openRightHalfPlane then innerSL ℂ (reproducingKernel ⟨w, hw⟩) else 0 := by
  rfl
@[simp] theorem evalCLM_apply {w : ℂ} (hw : w ∈ openRightHalfPlane) (f : HalfPlaneHardySpace) :
    evalCLM w f = f.halfPlaneFunction w := by
  classical simp only [evalCLM, hw, ↓reduceDIte]; exact inner_reproducingKernel ⟨w, hw⟩ f
@[simp] theorem evalCLM_of_notMem {w : ℂ} (hw : w ∉ openRightHalfPlane) : evalCLM w = 0 := by
  classical simp only [evalCLM, hw, ↓reduceDIte]
/-- Operator norm `‖evalCLM w‖ = (√(2 * w.re))⁻¹` for `w ∈ openRightHalfPlane`. -/
theorem norm_evalCLM {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    ‖evalCLM w‖ = (Real.sqrt (2 * w.re))⁻¹ := by
  classical
  have h : evalCLM w =
      InnerProductSpace.toDual ℂ HalfPlaneHardySpace (reproducingKernel ⟨w, hw⟩) := by
    simp only [evalCLM, hw, ↓reduceDIte]; rfl
  rw [h, (InnerProductSpace.toDual ℂ HalfPlaneHardySpace).norm_map, norm_reproducingKernel]
end HalfPlaneHardySpace

/-! ### Vertical-`L²` Bound, Bounded Multipliers, and Canonical Measurable Extension -/

section HolomorphicBound
namespace HalfPlaneHardySpace
/-- Construct an element of `HalfPlaneHardySpace` from an intrinsic vertical-`L²` bound
(`HasHalfPlaneVerticalL2Bound`). -/
def mkOfVerticalBound {F₀ : ℂ → ℂ} (hF₀ : HasHalfPlaneVerticalL2Bound F₀) :
    HalfPlaneHardySpace :=
  let h := exists_memLp_halfPlaneLaplace_of_vertical_bound
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).1
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.1
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.2
  paleyWienerEquiv (h.choose_spec.1.toLp h.choose)
/-- Definitional expansion of `Complex.HalfPlaneHardySpace.mkOfVerticalBound`. -/
theorem mkOfVerticalBound_def {F₀ : ℂ → ℂ} (hF₀ : HasHalfPlaneVerticalL2Bound F₀) :
    mkOfVerticalBound hF₀ =
      let h := exists_memLp_halfPlaneLaplace_of_vertical_bound
        (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).1
        (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.1
        (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.2
      paleyWienerEquiv (h.choose_spec.1.toLp h.choose) := by
  rw [mkOfVerticalBound]
@[simp] theorem halfPlaneFunction_mkOfVerticalBound {F₀ : ℂ → ℂ}
    (hF₀ : HasHalfPlaneVerticalL2Bound F₀) {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    (mkOfVerticalBound hF₀).halfPlaneFunction w = F₀ w := by
  let h := exists_memLp_halfPlaneLaplace_of_vertical_bound
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).1
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.1
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.2
  change (paleyWienerEquiv (h.choose_spec.1.toLp h.choose)).halfPlaneFunction w = F₀ w
  rw [halfPlaneFunction_paleyWienerEquiv _ hw,
    congrFun (halfPlaneLaplace_congr_ae h.choose_spec.1.coeFn_toLp) w, ← h.choose_spec.2.1 w hw]
/-- Exact vertical supremum squared-norm identity for `mkOfVerticalBound hF₀`. -/
theorem norm_mkOfVerticalBound_sq {F₀ : ℂ → ℂ} (hF₀ : HasHalfPlaneVerticalL2Bound F₀) :
    ‖mkOfVerticalBound hF₀‖ ^ 2 =
      ⨆ x : Ioi (0 : ℝ),
        (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖F₀ (((x : ℝ) : ℂ) + I * (ω : ℂ))‖ ^ 2 := by
  let h := exists_memLp_halfPlaneLaplace_of_vertical_bound
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).1
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.1
    (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.2
  change ‖paleyWienerEquiv (h.choose_spec.1.toLp h.choose)‖ ^ 2 = _
  rw [paleyWienerEquiv.norm_map, ← integral_norm_sq_eq_norm_toLp_sq h.choose_spec.1]
  exact h.choose_spec.2.2.2.2.2.1
/-- Upper bound `‖mkOfVerticalBound hF₀‖ ^ 2 ≤ M / (2π)` from a uniform vertical `L²` bound. -/
theorem norm_mkOfVerticalBound_sq_le {F₀ : ℂ → ℂ} (hF₀ : HasHalfPlaneVerticalL2Bound F₀)
    {M : ℝ} (hM : ∀ x : ℝ, 0 < x → (∫ ω : ℝ, ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) ≤ M) :
    ‖mkOfVerticalBound hF₀‖ ^ 2 ≤ M / (2 * Real.pi) := by
  rw [norm_mkOfVerticalBound_sq hF₀]; refine ciSup_le fun x ↦ ?_
  calc (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖F₀ (((x : ℝ) : ℂ) + I * (ω : ℂ))‖ ^ 2
      ≤ (2 * Real.pi)⁻¹ * M := by gcongr; exact hM x.val x.property
    _ = M / (2 * Real.pi) := by ring
private lemma hasHalfPlaneVerticalL2Bound_of_exists {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F openRightHalfPlane)
    (hM : ∃ M : ℝ, ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ ↦ ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
      ∫ y : ℝ, ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M) : HasHalfPlaneVerticalL2Bound F :=
  hasHalfPlaneVerticalL2Bound_iff.mpr ⟨hdiff, max hM.choose 0, le_max_right _ _,
    fun x hx ↦ ⟨(hM.choose_spec x hx).1, (hM.choose_spec x hx).2.trans (le_max_left _ _)⟩⟩
/-- Constructs the unique element of `HalfPlaneHardySpace` representing a holomorphic function `F`
on `openRightHalfPlane` with uniformly `L²`-bounded vertical slices. -/
def ofHolomorphicBound {F : ℂ → ℂ} (hdiff : DifferentiableOn ℂ F openRightHalfPlane)
    (hM : ∃ M : ℝ, ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ ↦ ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
      ∫ y : ℝ, ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M) : HalfPlaneHardySpace :=
  mkOfVerticalBound (hasHalfPlaneVerticalL2Bound_of_exists hdiff hM)
@[simp] theorem halfPlaneFunction_ofHolomorphicBound {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F openRightHalfPlane)
    (hM : ∃ M : ℝ, ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ ↦ ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
      ∫ y : ℝ, ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M)
    {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    (ofHolomorphicBound hdiff hM).halfPlaneFunction w = F w :=
  halfPlaneFunction_mkOfVerticalBound (hasHalfPlaneVerticalL2Bound_of_exists hdiff hM) hw
/-- Normalized vertical `L²` slices of `F` converge to `‖ofHolomorphicBound hdiff hM‖ ^ 2`. -/
theorem tendsto_integral_norm_sq_ofHolomorphicBound {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F openRightHalfPlane)
    (hM : ∃ M : ℝ, ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ ↦ ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
      ∫ y : ℝ, ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M) :
    Tendsto (fun x : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (‖ofHolomorphicBound hdiff hM‖ ^ 2)) := by
  refine (ofHolomorphicBound hdiff hM).tendsto_integral_norm_halfPlaneFunction_sq.congr'
    (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [halfPlaneFunction_ofHolomorphicBound hdiff hM (vertical_mem_openRightHalfPlane hx y)]
/-- Upper bound `‖ofHolomorphicBound hdiff hM‖ ^ 2 ≤ (2π)⁻¹ * M` from vertical `L²` bounds. -/
theorem norm_sq_ofHolomorphicBound_le {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F openRightHalfPlane)
    (hM : ∃ M : ℝ, ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ ↦ ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
      ∫ y : ℝ, ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M)
    {M : ℝ} (hM_le : ∀ x : ℝ, 0 < x → ∫ y : ℝ, ‖F ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M) :
    ‖ofHolomorphicBound hdiff hM‖ ^ 2 ≤ (2 * Real.pi)⁻¹ * M :=
  le_of_tendsto (tendsto_integral_norm_sq_ofHolomorphicBound hdiff hM)
    (eventually_nhdsWithin_of_forall fun x hx ↦
      mul_le_mul_of_nonneg_left (hM_le x hx) (by positivity))
/-- Bounded holomorphic multiplication on `HalfPlaneHardySpace`: if `m` is holomorphic on
`openRightHalfPlane` and `‖m s‖ ≤ B`, then `G ↦ m · G` is a bounded `ℂ`-linear operator on
`HalfPlaneHardySpace` of norm at most `B`. -/
def mulBoundedHolomorphic {m : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B) :
    HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace :=
  LinearMap.mkContinuous
    { toFun := fun G ↦ mkOfVerticalBound
        ((hasHalfPlaneVerticalL2Bound_halfPlaneFunction G).mul_of_norm_le hm_diff hm_le)
      map_add' := fun G₁ G₂ ↦ ext_halfPlaneFunction fun s hs ↦ by
        simp only [halfPlaneFunction_mkOfVerticalBound _ hs, halfPlaneFunction_add, mul_add]
      map_smul' := fun c G ↦ ext_halfPlaneFunction fun s hs ↦ by
        simp only [RingHom.id_apply, halfPlaneFunction_mkOfVerticalBound _ hs,
          halfPlaneFunction_smul]; ring }
    B fun G ↦ by
      have hB : 0 ≤ B := (norm_nonneg (m 1)).trans (hm_le 1 (by simp))
      have hsq : ‖mkOfVerticalBound
          ((hasHalfPlaneVerticalL2Bound_halfPlaneFunction G).mul_of_norm_le hm_diff hm_le)‖ ^ 2 ≤
          (B * ‖G‖) ^ 2 := by
        calc ‖mkOfVerticalBound ((hasHalfPlaneVerticalL2Bound_halfPlaneFunction G).mul_of_norm_le
                hm_diff hm_le)‖ ^ 2
            ≤ ((B * ‖G‖) ^ 2 * (2 * Real.pi)) / (2 * Real.pi) := by
              refine norm_mkOfVerticalBound_sq_le _ fun x hx ↦ ?_
              have hG_int := ((hasHalfPlaneVerticalL2Bound_iff.mp
                (hasHalfPlaneVerticalL2Bound_halfPlaneFunction G)).2.choose_spec.2 x hx).1
              have hσ_sq : ∫ t in Ioi (0 : ℝ), ‖(paleyWienerEquiv.symm G) t‖ ^ 2 = ‖G‖ ^ 2 := by
                rw [integral_norm_sq_Lp (paleyWienerEquiv.symm G), paleyWienerEquiv.symm.norm_map]
              have hG_le : (2 * Real.pi)⁻¹ *
                  ∫ ω : ℝ, ‖G.halfPlaneFunction ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 ≤ ‖G‖ ^ 2 := by
                have h := integral_norm_halfPlaneLaplace_sq_le
                  (Lp.memLp (paleyWienerEquiv.symm G)) hx
                rw [hσ_sq] at h
                refine le_trans (le_of_eq ?_) h
                congr 1; exact integral_congr_ae (ae_of_all _ fun ω ↦ by
                  dsimp only
                  rw [halfPlaneFunction_of_mem G (vertical_mem_openRightHalfPlane hx ω)])
              have hG_bound : ∫ ω : ℝ, ‖G.halfPlaneFunction ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 ≤
                  2 * Real.pi * ‖G‖ ^ 2 := by
                have h2 := mul_le_mul_of_nonneg_left hG_le Real.two_pi_pos.le
                rwa [mul_inv_cancel_left₀ Real.two_pi_pos.ne'] at h2
              have hmG_int := ((hasHalfPlaneVerticalL2Bound_iff.mp
                ((hasHalfPlaneVerticalL2Bound_halfPlaneFunction G).mul_of_norm_le
                  hm_diff hm_le)).2.choose_spec.2 x hx).1
              calc ∫ ω : ℝ, ‖m ((x : ℂ) + I * (ω : ℂ)) *
                      G.halfPlaneFunction ((x : ℂ) + I * (ω : ℂ))‖ ^ 2
                  ≤ ∫ ω : ℝ, B ^ 2 * ‖G.halfPlaneFunction ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 :=
                    integral_mono hmG_int (hG_int.const_mul (B ^ 2)) fun ω ↦ by
                      rw [norm_mul, mul_pow]
                      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
                        (hm_le _ (vertical_mem_openRightHalfPlane hx ω)) 2) (sq_nonneg _)
                _ = B ^ 2 * ∫ ω : ℝ, ‖G.halfPlaneFunction ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 :=
                    integral_const_mul _ _
                _ ≤ B ^ 2 * (2 * Real.pi * ‖G‖ ^ 2) := by gcongr
                _ = (B * ‖G‖) ^ 2 * (2 * Real.pi) := by ring
          _ = (B * ‖G‖) ^ 2 := by field_simp [Real.pi_pos.ne']
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hB (norm_nonneg G), hsq⟩
/-- Definitional coercion formula for `Complex.HalfPlaneHardySpace.mulBoundedHolomorphic`. -/
theorem mulBoundedHolomorphic_def {m : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B) :
    (mulBoundedHolomorphic hm_diff hm_le : HalfPlaneHardySpace → HalfPlaneHardySpace) =
      fun G ↦ mkOfVerticalBound
        ((hasHalfPlaneVerticalL2Bound_halfPlaneFunction G).mul_of_norm_le hm_diff hm_le) := by
  ext G : 1; rw [mulBoundedHolomorphic]; rfl
@[simp] theorem halfPlaneFunction_mulBoundedHolomorphic {m : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B)
    (G : HalfPlaneHardySpace) {s : ℂ} (hs : s ∈ openRightHalfPlane) :
    (mulBoundedHolomorphic hm_diff hm_le G).halfPlaneFunction s = m s * G.halfPlaneFunction s :=
  halfPlaneFunction_mkOfVerticalBound
    ((hasHalfPlaneVerticalL2Bound_halfPlaneFunction G).mul_of_norm_le hm_diff hm_le) hs
/-- Operator norm bound `‖mulBoundedHolomorphic hm_diff hm_le‖ ≤ B`. -/
theorem norm_mulBoundedHolomorphic_le {m : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B) :
    ‖mulBoundedHolomorphic hm_diff hm_le‖ ≤ B := by
  dsimp only [mulBoundedHolomorphic]
  exact LinearMap.mkContinuous_norm_le _ ((norm_nonneg (m 1)).trans (hm_le 1 (by simp))) _
/-- Pointwise norm bound `‖mulBoundedHolomorphic hm_diff hm_le G‖ ≤ B * ‖G‖`. -/
theorem norm_mulBoundedHolomorphic_apply_le {m : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B) (G : HalfPlaneHardySpace) :
    ‖mulBoundedHolomorphic hm_diff hm_le G‖ ≤ B * ‖G‖ :=
  (ContinuousLinearMap.le_opNorm _ G).trans
    (mul_le_mul_of_nonneg_right (norm_mulBoundedHolomorphic_le hm_diff hm_le) (norm_nonneg G))
/-- The canonical Borel measurable extension of `f : HalfPlaneHardySpace` to `ℂ`. -/
def canonicalExt (f : HalfPlaneHardySpace) (s : ℂ) : ℂ :=
  let _ := Classical.propDecidable
  if s ∈ openRightHalfPlane then f.halfPlaneFunction s
  else if s ∈ imagAxisSet then
    if ∃ c : ℂ, Tendsto (fun n : ℕ ↦ f.halfPlaneFunction (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s))
        atTop (𝓝 c) then
      limUnder atTop (fun n : ℕ ↦ f.halfPlaneFunction (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s))
    else
      (Lp.aestronglyMeasurable (f : Lp ℂ 2 imagAxisMeasure)).mk (f : Lp ℂ 2 imagAxisMeasure) s
  else 0
/-- Definitional expansion of `Complex.HalfPlaneHardySpace.canonicalExt`. -/
theorem canonicalExt_def (f : HalfPlaneHardySpace) (s : ℂ) :
    canonicalExt f s =
      let _ := Classical.propDecidable
      if s ∈ openRightHalfPlane then f.halfPlaneFunction s
      else if s ∈ imagAxisSet then
        if ∃ c : ℂ, Tendsto (fun n : ℕ ↦ f.halfPlaneFunction (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s))
            atTop (𝓝 c) then
          limUnder atTop (fun n : ℕ ↦ f.halfPlaneFunction (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s))
        else
          (Lp.aestronglyMeasurable (f : Lp ℂ 2 imagAxisMeasure)).mk
            (f : Lp ℂ 2 imagAxisMeasure) s
      else 0 := by rw [canonicalExt]
@[simp] theorem canonicalExt_of_mem_openRightHalfPlane (f : HalfPlaneHardySpace) {s : ℂ}
    (hs : s ∈ openRightHalfPlane) : canonicalExt f s = f.halfPlaneFunction s := by
  classical simp only [canonicalExt_def, hs, ↓reduceIte]
@[simp] theorem canonicalExt_of_notMem_closedRightHalfPlane (f : HalfPlaneHardySpace) {s : ℂ}
    (hs : s ∉ closedRightHalfPlane) : canonicalExt f s = 0 := by
  classical
  have hs1 : s ∉ openRightHalfPlane := fun h ↦ hs (openRightHalfPlane_subset_closedRightHalfPlane h)
  have hs2 : s ∉ imagAxisSet := fun h ↦ hs (by
    rw [mem_closedRightHalfPlane_iff]; exact (mem_imagAxisSet_iff.mp h).ge)
  simp only [canonicalExt_def, hs1, hs2, ↓reduceIte]
/-- `canonicalExt f` is Borel measurable on `ℂ`. -/
theorem measurable_canonicalExt (f : HalfPlaneHardySpace) : Measurable (canonicalExt f) := by
  classical
  let g : ℕ → ℂ → ℂ := fun n s ↦
    if s ∈ imagAxisSet then f.halfPlaneFunction (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s) else 0
  have hg_sm : ∀ n : ℕ, StronglyMeasurable (g n) := fun n ↦ by
    change StronglyMeasurable (imagAxisSet.piecewise
      (fun s ↦ f.halfPlaneFunction (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s)) 0)
    exact (ContinuousOn.measurable_piecewise
      ((differentiableOn_halfPlaneFunction f).continuousOn.comp
        (Continuous.continuousOn (by fun_prop)) fun s hs ↦ by
          rw [mem_openRightHalfPlane_iff, add_re, Complex.ofReal_re,
            mem_imagAxisSet_iff.mp hs, add_zero]; positivity)
      continuousOn_const isClosed_imagAxisSet.measurableSet).stronglyMeasurable
  have heq : canonicalExt f = fun s : ℂ ↦
      if s ∈ openRightHalfPlane then (if s ∈ openRightHalfPlane then f.halfPlaneFunction s else 0)
      else if s ∈ imagAxisSet then
        if s ∈ {s : ℂ | ∃ c : ℂ, Tendsto (fun n : ℕ ↦ g n s) atTop (𝓝 c)} then
          limUnder atTop (fun n : ℕ ↦ g n s)
        else (Lp.aestronglyMeasurable (f : Lp ℂ 2 imagAxisMeasure)).mk
          (f : Lp ℂ 2 imagAxisMeasure) s
      else 0 := by
    ext s; by_cases hs1 : s ∈ openRightHalfPlane <;> [simp only [canonicalExt_def, hs1, ↓reduceIte];
      by_cases hs2 : s ∈ imagAxisSet <;>
        simp only [canonicalExt_def, g, hs1, hs2, Set.mem_ofPred_eq, ↓reduceIte]]
  rw [heq]
  have hmeas0 : Measurable (fun s : ℂ ↦
      if s ∈ openRightHalfPlane then f.halfPlaneFunction s else 0) :=
    ContinuousOn.measurable_piecewise (differentiableOn_halfPlaneFunction f).continuousOn
      continuousOn_const isOpen_openRightHalfPlane.measurableSet
  exact Measurable.ite isOpen_openRightHalfPlane.measurableSet hmeas0
    (Measurable.ite isClosed_imagAxisSet.measurableSet
      (Measurable.ite (StronglyMeasurable.measurableSet_exists_tendsto hg_sm)
        (StronglyMeasurable.limUnder hg_sm).measurable
        (Lp.aestronglyMeasurable (f : Lp ℂ 2 imagAxisMeasure)).stronglyMeasurable_mk.measurable)
      measurable_const)
private lemma tendsto_integral_norm_halfPlaneFunction_sub_laplace_sq (f : HalfPlaneHardySpace) :
    Tendsto (fun η : ℝ ↦ ∫ ω : ℝ, ‖f.halfPlaneFunction ((η : ℂ) + I * (ω : ℂ)) -
        halfPlaneLaplaceExt (paleyWienerEquiv.symm f : ℝ → ℂ) (I * (ω : ℂ))‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (isInHalfPlaneHardy_halfPlaneLaplaceExt
    (Lp.memLp (paleyWienerEquiv.symm f))).tendsto_boundary.congr'
    (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦
      integral_congr_ae (ae_of_all _ fun ω ↦ by
        rw [halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ (vertical_mem_openRightHalfPlane hη ω),
          ← halfPlaneFunction_of_mem f (vertical_mem_openRightHalfPlane hη ω)]))
private lemma memLp_vertical_halfPlaneFunction (f : HalfPlaneHardySpace) {x : ℝ} (hx : 0 < x) :
    MemLp (fun ω : ℝ ↦ f.halfPlaneFunction ((x : ℂ) + I * (ω : ℂ))) 2 volume :=
  (memLp_two_iff_integrable_sq_norm
    (continuous_vertical_slice (differentiableOn_halfPlaneFunction f) hx).aestronglyMeasurable).mpr
    ((hasHalfPlaneVerticalL2Bound_iff.mp
      (hasHalfPlaneVerticalL2Bound_halfPlaneFunction f)).2.choose_spec.2 x hx).1
/-- `canonicalExt f` agrees almost everywhere on `imagAxisMeasure` with the boundary `L²` element
`(f : Lp ℂ 2 imagAxisMeasure)`. -/
theorem canonicalExt_ae_eq_coeLp (f : HalfPlaneHardySpace) :
    canonicalExt f =ᵐ[imagAxisMeasure] (f : Lp ℂ 2 imagAxisMeasure) := by
  classical
  let σ := paleyWienerEquiv.symm f; let F_lap := halfPlaneLaplaceExt (σ : ℝ → ℂ)
  have hσ := isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ)
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ inv_pos.mpr (by positivity)
  have hδ_lim : Tendsto δ atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := exists_seq_ae_of_tendsto_integral_sq
    (fun k ↦ memLp_vertical_halfPlaneFunction f (hδ_pos k))
    ((memLp_two_iff_integrable_sq_norm hσ.aestronglyMeasurable_boundary).mpr
      hσ.integrable_sq_boundary)
    ((tendsto_integral_norm_halfPlaneFunction_sub_laplace_sq f).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hδ_lim, Eventually.of_forall hδ_pos⟩))
  have hF_lap_eq : (f : Lp ℂ 2 imagAxisMeasure) =ᵐ[imagAxisMeasure] F_lap := by
    rw [← paleyWienerSub_paleyWienerEquiv_symm f]; exact paleyWienerSub_apply_ae σ
  rw [ae_imagAxisMeasure_iff]
  filter_upwards [hφ_ae,
    ae_imagAxisMeasure_iff.mp
      (((Lp.aestronglyMeasurable (f : Lp ℂ 2 imagAxisMeasure)).ae_eq_mk.symm).trans hF_lap_eq),
    ae_imagAxisMeasure_iff.mp hF_lap_eq] with ω hlim hmk hcoe
  have h1 : I * (ω : ℂ) ∉ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; simp
  have h2 : I * (ω : ℂ) ∈ imagAxisSet := by rw [mem_imagAxisSet_iff]; simp
  simp only [canonicalExt_def, h1, h2, ↓reduceIte]
  split_ifs with hex
  · obtain ⟨c, hc⟩ := hex; rw [hc.limUnder_eq, hcoe]
    exact tendsto_nhds_unique (hc.comp hφ_mono.tendsto_atTop) hlim
  · rw [hmk, hcoe]
/-- Boundary agreement of `canonicalExt f` along the imaginary axis `ω ↦ I * ω`. -/
theorem canonicalExt_imagAxisParam_ae (f : HalfPlaneHardySpace) :
    ∀ᵐ ω : ℝ, canonicalExt f (I * (ω : ℂ)) = (f : Lp ℂ 2 imagAxisMeasure) (I * (ω : ℂ)) :=
  ae_imagAxisMeasure_iff.mp (canonicalExt_ae_eq_coeLp f)
private lemma canonicalExt_imagAxisParam_ae_laplace (f : HalfPlaneHardySpace) :
    (fun ω : ℝ ↦ canonicalExt f (I * (ω : ℂ))) =ᵐ[volume]
      fun ω : ℝ ↦ halfPlaneLaplaceExt (paleyWienerEquiv.symm f : ℝ → ℂ) (I * (ω : ℂ)) :=
  ae_imagAxisMeasure_iff.mp ((canonicalExt_ae_eq_coeLp f).trans (by
    rw [← paleyWienerSub_paleyWienerEquiv_symm f]; exact paleyWienerSub_apply_ae _))
/-- `L²(ℝ)` boundary convergence of vertical slices
`f.halfPlaneFunction (η + iω) → canonicalExt f (iω)` as `η → 0⁺`. -/
theorem tendsto_integral_norm_halfPlaneFunction_sub_canonicalExt_sq (f : HalfPlaneHardySpace) :
    Tendsto (fun η : ℝ ↦ ∫ ω : ℝ,
        ‖f.halfPlaneFunction ((η : ℂ) + I * (ω : ℂ)) - canonicalExt f (I * (ω : ℂ))‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (tendsto_integral_norm_halfPlaneFunction_sub_laplace_sq f).congr'
    (eventually_nhdsWithin_of_forall fun _ _ ↦ integral_congr_ae
      ((canonicalExt_imagAxisParam_ae_laplace f).mono fun _ hω ↦ by
        dsimp only at hω ⊢; rw [← hω]))
/-- Existence of a positive sequence `u k → 0⁺` along which
`f.halfPlaneFunction (u k + iω) → canonicalExt f (iω)` almost everywhere on `ℝ`. -/
theorem exists_seq_tendsto_halfPlaneFunction_canonicalExt_ae (f : HalfPlaneHardySpace) :
    ∃ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) ∧ Tendsto u atTop (𝓝 0) ∧
      ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ f.halfPlaneFunction ((u k : ℂ) + I * (ω : ℂ)))
        atTop (𝓝 (canonicalExt f (I * (ω : ℂ)))) := by
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ inv_pos.mpr (by positivity)
  have hδ_lim : Tendsto δ atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hf_lap := isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp (paleyWienerEquiv.symm f))
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := exists_seq_ae_of_tendsto_integral_sq
    (fun k ↦ memLp_vertical_halfPlaneFunction f (hδ_pos k))
    (((memLp_two_iff_integrable_sq_norm hf_lap.aestronglyMeasurable_boundary).mpr
      hf_lap.integrable_sq_boundary).ae_eq (canonicalExt_imagAxisParam_ae_laplace f).symm)
    ((tendsto_integral_norm_halfPlaneFunction_sub_canonicalExt_sq f).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hδ_lim, Eventually.of_forall hδ_pos⟩))
  exact ⟨fun k ↦ δ (φ k), fun k ↦ hδ_pos (φ k), hδ_lim.comp hφ_mono.tendsto_atTop, hφ_ae⟩
/-- `ω ↦ ‖canonicalExt f (iω)‖²` is Lebesgue integrable on `ℝ`. -/
theorem integrable_norm_canonicalExt_sq (f : HalfPlaneHardySpace) :
    Integrable (fun ω : ℝ ↦ ‖canonicalExt f (I * (ω : ℂ))‖ ^ 2) volume :=
  (isInHalfPlaneHardy_halfPlaneLaplaceExt
    (Lp.memLp (paleyWienerEquiv.symm f))).integrable_sq_boundary.congr
    ((canonicalExt_imagAxisParam_ae_laplace f).symm.mono fun _ hω ↦ by
      dsimp only at hω ⊢; rw [hω])
/-- Exact boundary `L²` norm identity in terms of `canonicalExt`:
`‖f‖² = (2π)⁻¹ ∫_{-∞}^∞ ‖canonicalExt f (iω)‖² dω`. -/
theorem norm_sq_eq_integral_canonicalExt (f : HalfPlaneHardySpace) :
    ‖f‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖canonicalExt f (I * (ω : ℂ))‖ ^ 2 := by
  have hint : ∫ a : ℂ, ‖(f : Lp ℂ 2 imagAxisMeasure) a‖ ^ 2 ∂imagAxisMeasure =
      ∫ a : ℂ, ‖canonicalExt f a‖ ^ 2 ∂imagAxisMeasure :=
    integral_congr_ae ((canonicalExt_ae_eq_coeLp f).symm.mono fun _ h ↦ by dsimp only; rw [h])
  rw [← Submodule.norm_coe, ← integral_norm_sq_Lp (f : Lp ℂ 2 imagAxisMeasure), hint,
    integral_imagAxisMeasure_eq, smul_eq_mul]
/-- Exact boundary `L²` inner product identity in terms of `canonicalExt`. -/
theorem inner_eq_integral_canonicalExt (f g : HalfPlaneHardySpace) :
    ⟪f, g⟫_ℂ = ((2 * Real.pi)⁻¹ : ℝ) *
      ∫ ω : ℝ, star (canonicalExt f (I * (ω : ℂ))) * canonicalExt g (I * (ω : ℂ)) := by
  change ⟪(f : Lp ℂ 2 imagAxisMeasure), (g : Lp ℂ 2 imagAxisMeasure)⟫_ℂ = _
  rw [inner_Lp_eq_integral]
  have hae : (fun s : ℂ ↦ star ((f : Lp ℂ 2 imagAxisMeasure) s) *
        (g : Lp ℂ 2 imagAxisMeasure) s) =ᵐ[imagAxisMeasure]
      fun s : ℂ ↦ star (canonicalExt f s) * canonicalExt g s := by
    filter_upwards [canonicalExt_ae_eq_coeLp f, canonicalExt_ae_eq_coeLp g] with s hf hg
    rw [← hf, ← hg]
  rw [integral_congr_ae hae, integral_imagAxisMeasure_eq, Complex.real_smul]
/-- **Cauchy reproducing integral** in terms of `canonicalExt`: for `s ∈ openRightHalfPlane`,
`f.halfPlaneFunction s = (2π)⁻¹ ∫_{-∞}^∞ (s - iω)⁻¹ canonicalExt f (iω) dω`. -/
theorem halfPlaneFunction_eq_integral_inv_sub_canonicalExt (f : HalfPlaneHardySpace) {s : ℂ}
    (hs : s ∈ openRightHalfPlane) :
    f.halfPlaneFunction s = ((2 * Real.pi)⁻¹ : ℝ) *
      ∫ ω : ℝ, (s - I * (ω : ℂ))⁻¹ * canonicalExt f (I * (ω : ℂ)) := by
  let σ := paleyWienerEquiv.symm f
  have hcauchy := integral_inv_sub_smul_imagAxisMeasure
    (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ)) hs
  rw [halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hs,
    ← halfPlaneFunction_of_mem f hs] at hcauchy
  have h1 : ((f : Lp ℂ 2 imagAxisMeasure) : ℂ → ℂ) =ᵐ[imagAxisMeasure]
      halfPlaneLaplaceExt (σ : ℝ → ℂ) := by
    rw [← paleyWienerSub_paleyWienerEquiv_symm f]; exact paleyWienerSub_apply_ae σ
  have hae : (fun z : ℂ ↦ (s - z)⁻¹ • halfPlaneLaplaceExt (σ : ℝ → ℂ) z) =ᵐ[imagAxisMeasure]
      fun z : ℂ ↦ (s - z)⁻¹ * canonicalExt f z := by
    filter_upwards [h1, (canonicalExt_ae_eq_coeLp f).symm] with z hz1 hz2
    simp only [smul_eq_mul]; rw [← hz1, hz2]
  rw [← hcauchy, integral_congr_ae hae, integral_imagAxisMeasure_eq, Complex.real_smul]
private lemma integrable_inv_sub_mul_canonicalExt (f : HalfPlaneHardySpace) {s : ℂ}
    (hs : s ∈ openRightHalfPlane) :
    Integrable (fun ω : ℝ ↦ (s - I * (ω : ℂ))⁻¹ * canonicalExt f (I * (ω : ℂ))) volume :=
  (integrable_imagAxisMeasure_iff.mp (integrable_inv_sub_smul_imagAxisMeasure
    (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp (paleyWienerEquiv.symm f))) hs)).congr
    ((canonicalExt_imagAxisParam_ae_laplace f).symm.mono fun _ hω ↦ by
      simp only [smul_eq_mul] at *; rw [hω])
private lemma canonicalExt_mulBoundedHolomorphic_ae {m : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_cont : ContinuousOn m closedRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B) (f : HalfPlaneHardySpace) :
    ∀ᵐ ω : ℝ, canonicalExt (mulBoundedHolomorphic hm_diff hm_le f) (I * (ω : ℂ)) =
      m (I * (ω : ℂ)) * canonicalExt f (I * (ω : ℂ)) := by
  let g := mulBoundedHolomorphic hm_diff hm_le f
  obtain ⟨u, hu_pos, hu_lim, hu_ae⟩ := exists_seq_tendsto_halfPlaneFunction_canonicalExt_ae f
  have hg_lap := isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp (paleyWienerEquiv.symm g))
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := exists_seq_ae_of_tendsto_integral_sq
    (fun k ↦ memLp_vertical_halfPlaneFunction g (hu_pos k))
    (((memLp_two_iff_integrable_sq_norm hg_lap.aestronglyMeasurable_boundary).mpr
      hg_lap.integrable_sq_boundary).ae_eq (canonicalExt_imagAxisParam_ae_laplace g).symm)
    ((tendsto_integral_norm_halfPlaneFunction_sub_canonicalExt_sq g).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall hu_pos⟩))
  filter_upwards [hu_ae, hφ_ae] with ω hf_lim hg_lim
  have hm_lim : Tendsto (fun k : ℕ ↦ m ((u (φ k) : ℂ) + I * (ω : ℂ))) atTop
      (𝓝 (m (I * (ω : ℂ)))) :=
    (hm_cont (I * (ω : ℂ)) (by rw [mem_closedRightHalfPlane_iff]; simp)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨by simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp
        (hu_lim.comp hφ_mono.tendsto_atTop)).add tendsto_const_nhds,
        Eventually.of_forall fun k ↦ by
          rw [mem_closedRightHalfPlane_iff]; simp [(hu_pos (φ k)).le]⟩)
  have hprod_lim : Tendsto (fun k : ℕ ↦ g.halfPlaneFunction ((u (φ k) : ℂ) + I * (ω : ℂ))) atTop
      (𝓝 (m (I * (ω : ℂ)) * canonicalExt f (I * (ω : ℂ)))) := by
    rw [show (fun k : ℕ ↦ g.halfPlaneFunction ((u (φ k) : ℂ) + I * (ω : ℂ))) =
        fun k : ℕ ↦ m ((u (φ k) : ℂ) + I * (ω : ℂ)) *
          f.halfPlaneFunction ((u (φ k) : ℂ) + I * (ω : ℂ)) from
      funext fun k ↦ halfPlaneFunction_mulBoundedHolomorphic hm_diff hm_le f
        (vertical_mem_openRightHalfPlane (hu_pos (φ k)) ω)]
    exact hm_lim.mul (hf_lim.comp hφ_mono.tendsto_atTop)
  exact tendsto_nhds_unique hg_lim hprod_lim
/-- **Poisson integral representation** in terms of `canonicalExt`: for `0 < x` and `y : ℝ`,
`f.halfPlaneFunction (x + iy) = π⁻¹ ∫_{-∞}^∞ (x / (x² + (y - ω)²)) canonicalExt f (iω) dω`. -/
theorem halfPlaneFunction_eq_poisson_integral_canonicalExt (f : HalfPlaneHardySpace)
    {x y : ℝ} (hx : 0 < x) :
    f.halfPlaneFunction ((x : ℂ) + I * (y : ℂ)) = Real.pi⁻¹ * ∫ ω : ℝ,
      ((x / (x ^ 2 + (y - ω) ^ 2) : ℝ) : ℂ) * canonicalExt f (I * (ω : ℂ)) := by
  let s : ℂ := (x : ℂ) + I * (y : ℂ)
  have hs : s ∈ openRightHalfPlane := vertical_mem_openRightHalfPlane hx y
  let w : ℂ := star s
  have hw_re : w.re = x := by simp [w, s]
  have hw : w ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff, hw_re]; exact hx
  let m : ℂ → ℂ := fun z ↦ (z + w)⁻¹
  have hne : ∀ z ∈ closedRightHalfPlane, z + w ≠ 0 := fun z hz h0 ↦ by
    have hre := congrArg Complex.re h0
    rw [add_re, hw_re, zero_re] at hre; linarith [mem_closedRightHalfPlane_iff.mp hz]
  have hm_diff : DifferentiableOn ℂ m openRightHalfPlane :=
    (differentiableOn_id.add (differentiableOn_const w)).inv fun z hz ↦
      hne z (openRightHalfPlane_subset_closedRightHalfPlane hz)
  have hm_cont : ContinuousOn m closedRightHalfPlane :=
    (continuousOn_id.add continuousOn_const).inv₀ hne
  have hm_le : ∀ z ∈ openRightHalfPlane, ‖m z‖ ≤ x⁻¹ := fun z hz ↦ by
    rw [norm_inv]; refine inv_anti₀ hx ?_
    have hre : x ≤ (z + w).re := by
      rw [add_re, hw_re]; linarith [mem_openRightHalfPlane_iff.mp hz]
    exact hre.trans (Complex.re_le_norm _)
  let g := mulBoundedHolomorphic hm_diff hm_le f
  have hg_eval : g.halfPlaneFunction w = (2 * w)⁻¹ * f.halfPlaneFunction w := by
    rw [halfPlaneFunction_mulBoundedHolomorphic hm_diff hm_le f hw,
      show m w = (2 * w)⁻¹ by simp [m, two_mul]]
  have hf_cauchy := halfPlaneFunction_eq_integral_inv_sub_canonicalExt f hw
  have hg_cauchy := halfPlaneFunction_eq_integral_inv_sub_canonicalExt g hw
  have hw_ne : w ≠ 0 := fun h0 ↦ hx.ne' (by simpa [hw_re] using congrArg Complex.re h0)
  have hg_pf : (fun ω : ℝ ↦ (w - I * (ω : ℂ))⁻¹ * canonicalExt g (I * (ω : ℂ))) =ᵐ[volume]
      fun ω : ℝ ↦ (2 * w)⁻¹ * ((w - I * (ω : ℂ))⁻¹ * canonicalExt f (I * (ω : ℂ))) +
        (2 * w)⁻¹ * ((w + I * (ω : ℂ))⁻¹ * canonicalExt f (I * (ω : ℂ))) := by
    filter_upwards [canonicalExt_mulBoundedHolomorphic_ae hm_diff hm_cont hm_le f] with ω hω
    rw [hω]
    have hm1 : w - I * (ω : ℂ) ≠ 0 := fun h0 ↦
      hx.ne' (by simpa [hw_re] using congrArg Complex.re h0)
    have hp1 : I * (ω : ℂ) + w ≠ 0 := hne _ (by rw [mem_closedRightHalfPlane_iff]; simp)
    have hp2 : w + I * (ω : ℂ) ≠ 0 := by rwa [add_comm] at hp1
    dsimp only [m]; field_simp [hm1, hp1, hp2, hw_ne]; ring
  have hint_plus : Integrable (fun ω : ℝ ↦
      (w + I * (ω : ℂ))⁻¹ * canonicalExt f (I * (ω : ℂ))) volume := by
    have heq : (fun ω : ℝ ↦ (w + I * (ω : ℂ))⁻¹ * canonicalExt f (I * (ω : ℂ))) =ᵐ[volume]
        fun ω : ℝ ↦ (2 * w) * ((w - I * (ω : ℂ))⁻¹ * canonicalExt g (I * (ω : ℂ)) -
          (2 * w)⁻¹ * ((w - I * (ω : ℂ))⁻¹ * canonicalExt f (I * (ω : ℂ)))) := by
      filter_upwards [hg_pf] with ω hω; rw [hω]; field_simp [hw_ne]; ring
    exact (((integrable_inv_sub_mul_canonicalExt g hw).sub
      ((integrable_inv_sub_mul_canonicalExt f hw).const_mul _)).const_mul (2 * w)).congr heq.symm
  have hzero_int : ∫ ω : ℝ, (w + I * (ω : ℂ))⁻¹ * canonicalExt f (I * (ω : ℂ)) = 0 := by
    rw [integral_congr_ae hg_pf,
      integral_add ((integrable_inv_sub_mul_canonicalExt f hw).const_mul _)
        (hint_plus.const_mul _),
      integral_const_mul, integral_const_mul, hg_eval, hf_cauchy] at hg_cauchy
    have hpi_ne : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (inv_pos.mpr Real.two_pi_pos).ne'
    have hlin : (2 * w)⁻¹ * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ∫ ω : ℝ, (w + I * (ω : ℂ))⁻¹ * canonicalExt f (I * (ω : ℂ))) = 0 := by
      linear_combination -hg_cauchy
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left
      (inv_ne_zero (mul_ne_zero two_ne_zero hw_ne)))).resolve_left hpi_ne
  rw [halfPlaneFunction_eq_integral_inv_sub_canonicalExt f hs]
  have hadd_zero :
      (∫ ω : ℝ, (s - I * (ω : ℂ))⁻¹ * canonicalExt f (I * (ω : ℂ))) +
        (∫ ω : ℝ, (w + I * (ω : ℂ))⁻¹ * canonicalExt f (I * (ω : ℂ))) =
      ∫ ω : ℝ, ((s - I * (ω : ℂ))⁻¹ + (w + I * (ω : ℂ))⁻¹) * canonicalExt f (I * (ω : ℂ)) := by
    rw [← integral_add (integrable_inv_sub_mul_canonicalExt f hs) hint_plus]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [hzero_int, add_zero] at hadd_zero; rw [hadd_zero]
  have hker : ∀ ω : ℝ, (s - I * (ω : ℂ))⁻¹ + (w + I * (ω : ℂ))⁻¹ =
      (2 : ℂ) * ((x / (x ^ 2 + (y - ω) ^ 2) : ℝ) : ℂ) := fun ω ↦ by
    have hs1 : s - I * (ω : ℂ) = (x : ℂ) + I * ((y - ω : ℝ) : ℂ) := by
      dsimp only [s]; push_cast; ring
    have hw1 : w + I * (ω : ℂ) = (x : ℂ) - I * ((y - ω : ℝ) : ℂ) := by
      dsimp only [w, s]; simp; ring
    have hs_ne : s - I * (ω : ℂ) ≠ 0 := fun h0 ↦
      hx.ne' (by simpa [hs1] using congrArg Complex.re h0)
    have hw_ne' : w + I * (ω : ℂ) ≠ 0 := fun h0 ↦
      hx.ne' (by simpa [hw1] using congrArg Complex.re h0)
    have hprod : (s - I * (ω : ℂ)) * (w + I * (ω : ℂ)) = ((x ^ 2 + (y - ω) ^ 2 : ℝ) : ℂ) := by
      rw [hs1, hw1]; push_cast; linear_combination -((y : ℂ) - ω) ^ 2 * I_sq
    rw [inv_add_inv hs_ne hw_ne', hprod, show (s - I * (ω : ℂ)) + (w + I * (ω : ℂ)) =
      (2 : ℂ) * (x : ℂ) by rw [hs1, hw1]; ring, Complex.ofReal_div]
    ring
  simp_rw [hker, mul_assoc]
  rw [integral_const_mul, ← mul_assoc]
  congr 1; exact_mod_cast (by field_simp [Real.pi_pos.ne'] : (2 * Real.pi)⁻¹ * 2 = Real.pi⁻¹)
/-- If `G : ℂ → ℂ` is continuous on `closedRightHalfPlane` and agrees with `f.halfPlaneFunction`
on `openRightHalfPlane`, then `canonicalExt f = G` everywhere on `closedRightHalfPlane`. -/
theorem canonicalExt_eq_of_continuousOn (f : HalfPlaneHardySpace) {G : ℂ → ℂ}
    (hcont : ContinuousOn G closedRightHalfPlane)
    (heval : ∀ s ∈ openRightHalfPlane, f.halfPlaneFunction s = G s)
    {s : ℂ} (hs : s ∈ closedRightHalfPlane) : canonicalExt f s = G s := by
  classical
  by_cases hs_open : s ∈ openRightHalfPlane
  · rw [canonicalExt_of_mem_openRightHalfPlane f hs_open, heval s hs_open]
  · have hs_im : s ∈ imagAxisSet := by
      rw [mem_imagAxisSet_iff]
      linarith [mem_closedRightHalfPlane_iff.mp hs,
        show ¬ 0 < s.re by simpa [mem_openRightHalfPlane_iff] using hs_open]
    have hseq_eq : (fun n : ℕ ↦ f.halfPlaneFunction (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s)) =
        fun n : ℕ ↦ G (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s) := funext fun n ↦
      heval _ (by
        rw [mem_openRightHalfPlane_iff]; simp only [add_re, ofReal_re]
        rw [mem_imagAxisSet_iff.mp hs_im, add_zero]; positivity)
    have hlim_G : Tendsto (fun n : ℕ ↦ G (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s)) atTop (𝓝 (G s)) := by
      refine (hcont s hs).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩)
      · have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp h0).add tendsto_const_nhds
      · rw [mem_closedRightHalfPlane_iff]; simp only [add_re, ofReal_re]
        rw [mem_imagAxisSet_iff.mp hs_im, add_zero]; positivity
    have hex : ∃ c : ℂ, Tendsto (fun n : ℕ ↦
          f.halfPlaneFunction (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s)) atTop (𝓝 c) :=
      ⟨G s, hseq_eq ▸ hlim_G⟩
    simp only [canonicalExt_def, hs_open, hs_im, hex, ↓reduceIte]
    exact (hseq_eq ▸ hlim_G).limUnder_eq
@[simp] theorem canonicalExt_zero (s : ℂ) : canonicalExt (0 : HalfPlaneHardySpace) s = 0 := by
  by_cases hs : s ∈ closedRightHalfPlane
  · exact canonicalExt_eq_of_continuousOn 0 continuousOn_const
      (fun z _ ↦ halfPlaneFunction_zero z) hs
  · exact canonicalExt_of_notMem_closedRightHalfPlane 0 hs
/-- Almost-everywhere additivity of `canonicalExt` on `imagAxisMeasure`. -/
theorem canonicalExt_add_ae (f g : HalfPlaneHardySpace) :
    canonicalExt (f + g) =ᵐ[imagAxisMeasure] fun s ↦ canonicalExt f s + canonicalExt g s := by
  filter_upwards [canonicalExt_ae_eq_coeLp (f + g), canonicalExt_ae_eq_coeLp f,
    canonicalExt_ae_eq_coeLp g, Lp.coeFn_add (f : Lp ℂ 2 imagAxisMeasure)
    (g : Lp ℂ 2 imagAxisMeasure)] with s h1 h2 h3 h4
  simp only [Submodule.coe_add] at h1; rw [h1, h4, Pi.add_apply, h2, h3]
/-- Almost-everywhere subtraction identity for `canonicalExt` on `imagAxisMeasure`. -/
theorem canonicalExt_sub_ae (f g : HalfPlaneHardySpace) :
    canonicalExt (f - g) =ᵐ[imagAxisMeasure] fun s ↦ canonicalExt f s - canonicalExt g s := by
  filter_upwards [canonicalExt_ae_eq_coeLp (f - g), canonicalExt_ae_eq_coeLp f,
    canonicalExt_ae_eq_coeLp g, Lp.coeFn_sub (f : Lp ℂ 2 imagAxisMeasure)
    (g : Lp ℂ 2 imagAxisMeasure)] with s h1 h2 h3 h4
  simp only [Submodule.coe_sub] at h1; rw [h1, h4, Pi.sub_apply, h2, h3]
/-- Almost-everywhere `ℂ`-scalar homogeneity of `canonicalExt` on `imagAxisMeasure`. -/
theorem canonicalExt_smul_ae (c : ℂ) (f : HalfPlaneHardySpace) :
    canonicalExt (c • f) =ᵐ[imagAxisMeasure] fun s ↦ c * canonicalExt f s := by
  filter_upwards [canonicalExt_ae_eq_coeLp (c • f), canonicalExt_ae_eq_coeLp f,
    Lp.coeFn_smul c (f : Lp ℂ 2 imagAxisMeasure)] with s h1 h2 h3
  simp only [Submodule.coe_smul] at h1; rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2]
end HalfPlaneHardySpace
end HolomorphicBound
end Complex

/-! ### Standard Conjugations and Isometric Cayley Isomorphism -/

namespace TauCeti.HardySpace
open Complex Filter
/-- The canonical conjugation `J_U` on `TauCeti.HardySpace` acting as coordinatewise conjugation
in `TauCeti.hardyBasis`. -/
noncomputable def diskConj : TauCeti.HardySpace ≃ₗᵢ⋆[ℂ] TauCeti.HardySpace :=
  InnerProductSpace.conjConjugation TauCeti.hardyBasis.repr.symm (InnerProductSpace.l2CoordConj ℕ)
/-- `TauCeti.HardySpace.diskConj` is an antiunitary involution (`IsConjugation`). -/
theorem isConjugation_diskConj : InnerProductSpace.IsConjugation diskConj :=
  (InnerProductSpace.isConjugation_l2CoordConj ℕ).conjConjugation
@[simp] theorem diskConj_symm : diskConj.symm = diskConj := isConjugation_diskConj.symm_eq
@[simp] theorem diskConj_diskConj (f : TauCeti.HardySpace) : diskConj (diskConj f) = f :=
  isConjugation_diskConj f
@[simp] theorem hardyBasis_repr_diskConj (f : TauCeti.HardySpace) (n : ℕ) :
    TauCeti.hardyBasis.repr (diskConj f) n = star (TauCeti.hardyBasis.repr f n) := by
  simp [diskConj, InnerProductSpace.conjConjugation_apply, InnerProductSpace.l2CoordConj_apply]
@[simp] theorem diskFunction_diskConj (f : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (diskConj f).diskFunction z = star (f.diskFunction (star z)) := by
  have hz' : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hzs : ‖star z‖ < 1 := by simpa only [norm_star] using hz'
  have hsum : HasSum (fun n : ℕ ↦
      AddCircle.fourierCoeff (diskConj f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n * z ^ n)
      (star (f.diskFunction (star z))) := by
    have h0 := (f.hasSum_diskFunction hzs).map (starRingEnd ℂ) Complex.continuous_conj
    refine h0.congr_fun fun n ↦ ?_; dsimp only [Function.comp_apply]
    rw [map_mul, map_pow, Complex.star_def, Complex.conj_conj, ← TauCeti.hardyBasis_repr,
      ← TauCeti.hardyBasis_repr, hardyBasis_repr_diskConj]; rfl
  exact ((diskConj f).hasSum_diskFunction hz').unique hsum
end TauCeti.HardySpace

namespace Complex
namespace HalfPlaneHardySpace
private lemma memLp_star_Ioi (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    MemLp (fun t : ℝ ↦ star (σ t)) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (Lp.memLp σ).mono (Complex.conjCLE.continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable σ)) (ae_of_all _ fun t ↦ by simp)
private noncomputable def l2IoiConj :
    Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) ≃ₗᵢ⋆[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  let J : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗ⋆[ℂ]
      Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
    { toFun := fun σ ↦ (memLp_star_Ioi σ).toLp (fun t : ℝ ↦ star (σ t))
      map_add' := fun σ₁ σ₂ ↦ by
        ext1; filter_upwards [(memLp_star_Ioi (σ₁ + σ₂)).coeFn_toLp, Lp.coeFn_add σ₁ σ₂,
          Lp.coeFn_add ((memLp_star_Ioi σ₁).toLp _) ((memLp_star_Ioi σ₂).toLp _),
          (memLp_star_Ioi σ₁).coeFn_toLp, (memLp_star_Ioi σ₂).coeFn_toLp] with t h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, star_add, h3, Pi.add_apply, h4, h5]
      map_smul' := fun c σ ↦ by
        ext1; filter_upwards [(memLp_star_Ioi (c • σ)).coeFn_toLp, Lp.coeFn_smul c σ,
          Lp.coeFn_smul (starRingEnd ℂ c) ((memLp_star_Ioi σ).toLp _),
          (memLp_star_Ioi σ).coeFn_toLp] with t h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, star_mul, mul_comm, h3, Pi.smul_apply,
          smul_eq_mul, h4]; rfl }
  InnerProductSpace.conjugationOfInvolutiveIsometry J
    (fun σ ↦ by
      ext1; dsimp only [J]
      refine (memLp_star_Ioi ((memLp_star_Ioi σ).toLp (fun t ↦ star (σ t)))).coeFn_toLp.trans ?_
      filter_upwards [(memLp_star_Ioi σ).coeFn_toLp] with t ht; rw [ht, star_star])
    (fun σ ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖(memLp_star_Ioi σ).toLp (fun t : ℝ ↦ star (σ t))‖ ^ 2 = ‖σ‖ ^ 2
      rw [← integral_norm_sq_eq_norm_toLp_sq (memLp_star_Ioi σ), ← integral_norm_sq_Lp σ]; simp)
private lemma l2IoiConj_apply_ae (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    (l2IoiConj σ : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦ star (σ t) :=
  (memLp_star_Ioi σ).coeFn_toLp
/-- The canonical conjugation `J` on `HalfPlaneHardySpace`. -/
def conj : HalfPlaneHardySpace ≃ₗᵢ⋆[ℂ] HalfPlaneHardySpace :=
  InnerProductSpace.conjConjugation paleyWienerEquiv l2IoiConj
/-- `HalfPlaneHardySpace.conj` is an antiunitary involution (`IsConjugation`). -/
theorem isConjugation_conj : InnerProductSpace.IsConjugation conj :=
  InnerProductSpace.IsConjugation.conjConjugation (fun σ ↦ by
    ext1; filter_upwards [l2IoiConj_apply_ae (l2IoiConj σ), l2IoiConj_apply_ae σ] with t h1 h2
    rw [h1, h2, star_star])
@[simp] theorem conj_symm : conj.symm = conj := isConjugation_conj.symm_eq
@[simp] theorem conj_conj (f : HalfPlaneHardySpace) : conj (conj f) = f := isConjugation_conj f
theorem norm_conj (f : HalfPlaneHardySpace) : ‖conj f‖ = ‖f‖ := conj.norm_map f
@[simp] theorem halfPlaneFunction_conj (f : HalfPlaneHardySpace) {w : ℂ}
    (hw : w ∈ openRightHalfPlane) :
    (conj f).halfPlaneFunction w = star (f.halfPlaneFunction (star w)) := by
  have hws : star w ∈ openRightHalfPlane := by simpa [mem_openRightHalfPlane_iff] using hw
  have hsymm : paleyWienerEquiv.symm (conj f) = l2IoiConj (paleyWienerEquiv.symm f) := by
    rw [conj]; simp [InnerProductSpace.conjConjugation_apply]
  rw [halfPlaneFunction_of_mem _ hw, halfPlaneFunction_of_mem _ hws, hsymm,
    congrFun (halfPlaneLaplace_congr_ae (l2IoiConj_apply_ae (paleyWienerEquiv.symm f))) w,
    halfPlaneLaplace_def, halfPlaneLaplace_def]
  simp_rw [Complex.star_def]; rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  change star ((paleyWienerEquiv.symm f : ℝ → ℂ) t) * exp (-w * (t : ℂ)) =
    starRingEnd ℂ ((paleyWienerEquiv.symm f : ℝ → ℂ) t * exp (-star w * (t : ℂ)))
  simp [← Complex.exp_conj]
@[simp] theorem conj_reproducingKernel (u : openRightHalfPlane) :
    conj (reproducingKernel u) =
      reproducingKernel ⟨star (u : ℂ), mem_openRightHalfPlane_iff.mpr
        (by simpa using mem_openRightHalfPlane_iff.mp u.property)⟩ := by
  refine ext_halfPlaneFunction fun w hw ↦ ?_
  have hws : star w ∈ openRightHalfPlane := by simpa [mem_openRightHalfPlane_iff] using hw
  rw [halfPlaneFunction_conj _ hw, halfPlaneFunction_reproducingKernel _ hws,
    halfPlaneFunction_reproducingKernel _ hw]; simp
private def cayleyPt (u : ℂ) : ℂ := (1 - u) / (1 + u)
private lemma one_add_ne_zero_of_openRightHalfPlane {u : ℂ} (hu : u ∈ openRightHalfPlane) :
    1 + u ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0; simp at hre; linarith [mem_openRightHalfPlane_iff.mp hu]
private lemma one_add_ne_zero_of_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 + z ≠ 0 := fun h0 ↦ by
  have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hzn; linarith
private lemma cayleyPt_mem_ball {u : ℂ} (hu : u ∈ openRightHalfPlane) :
    cayleyPt u ∈ ball (0 : ℂ) 1 := by
  have hne : 1 + u ≠ 0 := one_add_ne_zero_of_openRightHalfPlane hu
  have hdiff : 0 < ‖1 + u‖ ^ 2 - ‖1 - u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]; simp; linarith [mem_openRightHalfPlane_iff.mp hu]
  rw [Metric.mem_ball, dist_zero_right, cayleyPt, norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  nlinarith [norm_nonneg (1 - u), norm_nonneg (1 + u)]
private lemma cayleyPt_mem_openRightHalfPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    cayleyPt z ∈ openRightHalfPlane := by
  have hne : 1 + z ≠ 0 := one_add_ne_zero_of_ball hz
  have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [mem_openRightHalfPlane_iff, cayleyPt, div_re, Complex.normSq_eq_norm_sq, ← add_div]
  have hnum : (1 - z).re * (1 + z).re + (1 - z).im * (1 + z).im = 1 - ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [hnum]; exact div_pos (by nlinarith [norm_nonneg z]) (sq_pos_of_pos (norm_pos_iff.mpr hne))
private lemma cayleyPt_cayleyPt {u : ℂ} (hu : 1 + u ≠ 0) : cayleyPt (cayleyPt u) = u := by
  dsimp only [cayleyPt]; have h2 : 1 + (1 - u) / (1 + u) ≠ 0 := by rw [one_add_div hu]; simp [hu]
  field_simp [hu, h2]; ring
private noncomputable def cayleyKer (u : openRightHalfPlane) : TauCeti.HardySpace :=
  ((Real.sqrt 2 : ℂ) / (1 + star (u : ℂ))) •
    TauCeti.HardySpace.reproducingKernel ⟨cayleyPt u, cayleyPt_mem_ball u.property⟩
private lemma inner_cayleyKer (u v : openRightHalfPlane) :
    ⟪cayleyKer u, cayleyKer v⟫_ℂ = ⟪reproducingKernel u, reproducingKernel v⟫_ℂ := by
  have hu_ne : 1 + (u : ℂ) ≠ 0 := one_add_ne_zero_of_openRightHalfPlane u.property
  have hv_ne : 1 + star (v : ℂ) ≠ 0 := one_add_ne_zero_of_openRightHalfPlane
    (mem_openRightHalfPlane_iff.mpr (by simpa using mem_openRightHalfPlane_iff.mp v.property))
  have huv_ne : (u : ℂ) + star (v : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
    linarith [mem_openRightHalfPlane_iff.mp u.property, mem_openRightHalfPlane_iff.mp v.property]
  have hau : ‖cayleyPt u‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using cayleyPt_mem_ball u.property
  rw [inner_reproducingKernel, halfPlaneFunction_reproducingKernel v u.property, cayleyKer,
    cayleyKer, inner_smul_left, inner_smul_right, TauCeti.HardySpace.inner_reproducingKernel,
    TauCeti.HardySpace.diskFunction_reproducingKernel _ hau]
  simp only [starRingEnd_apply, map_div₀, map_add, map_one, star_star]
  have hstar_a : star (cayleyPt v) = (1 - star (v : ℂ)) / (1 + star (v : ℂ)) := by
    rw [cayleyPt, star_div₀, star_sub, star_add, star_one]
  have hs2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  have hsqrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  rw [hstar_a, hs2]; dsimp only [cayleyPt]
  have h1 : 1 - (1 - star (v : ℂ)) / (1 + star (v : ℂ)) * ((1 - (u : ℂ)) / (1 + (u : ℂ))) =
      2 * ((u : ℂ) + star (v : ℂ)) / ((1 + star (v : ℂ)) * (1 + (u : ℂ))) := by
    field_simp [hv_ne, hu_ne]; ring
  rw [h1, inv_div]; field_simp [hu_ne, hv_ne, huv_ne]; exact hsqrt2
private lemma denseRange_span_cayleyKer :
    DenseRange (Submodule.span ℂ (Set.range cayleyKer)).subtype := by
  rw [denseRange_iff_closure_range, Submodule.coe_subtype, Subtype.range_coe,
    ← Submodule.topologicalClosure_coe]
  suffices htop : (Submodule.span ℂ (Set.range cayleyKer)).topologicalClosure = ⊤ by rw [htop]; rfl
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf; refine (TauCeti.HardySpace.eqOn_diskFunction_zero_iff f).mp fun z hz ↦ ?_
  let u : openRightHalfPlane := ⟨cayleyPt z, cayleyPt_mem_openRightHalfPlane hz⟩
  have horth : ⟪cayleyKer u, f⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hf (cayleyKer u) (Submodule.subset_span ⟨u, rfl⟩)
  have hne : star ((Real.sqrt 2 : ℂ) / (1 + star (u : ℂ))) ≠ 0 := by
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, map_add, map_one, Complex.conj_conj]
    exact div_ne_zero (by simp [Real.sqrt_eq_zero (zero_le_two)])
      (one_add_ne_zero_of_openRightHalfPlane u.property)
  dsimp only [cayleyKer] at horth
  rw [inner_smul_left, TauCeti.HardySpace.inner_reproducingKernel] at horth
  have hpt : f.diskFunction (cayleyPt (u : ℂ)) = 0 := (mul_eq_zero.mp horth).resolve_left hne
  rwa [show cayleyPt (u : ℂ) = z from cayleyPt_cayleyPt (one_add_ne_zero_of_ball hz)] at hpt
private lemma denseRange_span_reproducingKernel :
    DenseRange (Submodule.span ℂ (Set.range reproducingKernel)).subtype := by
  rw [denseRange_iff_closure_range, Submodule.coe_subtype, Subtype.range_coe,
    ← Submodule.topologicalClosure_coe]
  suffices htop : (Submodule.span ℂ (Set.range reproducingKernel)).topologicalClosure = ⊤ by
    rw [htop]; rfl
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf; refine ext_halfPlaneFunction fun w hw ↦ ?_
  have horth : ⟪reproducingKernel ⟨w, hw⟩, f⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hf (reproducingKernel ⟨w, hw⟩)
      (Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩)
  simpa only [inner_reproducingKernel, halfPlaneFunction_zero] using horth
private lemma norm_linearCombination_cayleyKer_eq (c : openRightHalfPlane →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ cayleyKer c‖ =
      ‖Finsupp.linearCombination ℂ reproducingKernel c‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_; apply Complex.ofReal_injective
  rw [ofReal_norm_sq_eq_inner, ofReal_norm_sq_eq_inner]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, sum_inner,
    inner_smul_left, inner_smul_right, inner_cayleyKer]
private noncomputable def cayleyL1 :
    (openRightHalfPlane →₀ ℂ) →ₗ[ℂ] Submodule.span ℂ (Set.range cayleyKer) :=
  (Finsupp.linearCombination ℂ cayleyKer).codRestrict _
    (fun c ↦ Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩)
private noncomputable def cayleyL2 :
    (openRightHalfPlane →₀ ℂ) →ₗ[ℂ] Submodule.span ℂ (Set.range reproducingKernel) :=
  (Finsupp.linearCombination ℂ reproducingKernel).codRestrict _
    (fun c ↦ Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩)
private lemma cayleyL1_surjective : Function.Surjective cayleyL1 := fun x ↦
  let ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp x.property; ⟨c, Subtype.ext hc⟩
private lemma cayleyL2_surjective : Function.Surjective cayleyL2 := fun y ↦
  let ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp y.property; ⟨c, Subtype.ext hc⟩
private lemma cayleyL_ker_le : LinearMap.ker cayleyL1 ≤ LinearMap.ker cayleyL2 := fun c hc ↦ by
  rw [LinearMap.mem_ker] at hc ⊢
  have h1 : Finsupp.linearCombination ℂ cayleyKer c = 0 := congrArg Subtype.val hc
  rw [← norm_eq_zero, norm_linearCombination_cayleyKer_eq c, norm_eq_zero] at h1
  exact Subtype.ext h1
private noncomputable def cayleySpanMap :
    Submodule.span ℂ (Set.range cayleyKer) →ₗ[ℂ] Submodule.span ℂ (Set.range reproducingKernel) :=
  (LinearMap.ker cayleyL1 |>.liftQ cayleyL2 cayleyL_ker_le).comp
    (cayleyL1.quotKerEquivOfSurjective cayleyL1_surjective).symm.toLinearMap
private lemma cayleySpanMap_apply (c : openRightHalfPlane →₀ ℂ) :
    cayleySpanMap (cayleyL1 c) = cayleyL2 c := by
  have hsym : (cayleyL1.quotKerEquivOfSurjective cayleyL1_surjective).symm (cayleyL1 c) =
      (LinearMap.ker cayleyL1).mkQ c :=
    (cayleyL1.quotKerEquivOfSurjective cayleyL1_surjective).symm_apply_eq.mpr rfl
  change (LinearMap.ker cayleyL1).liftQ cayleyL2 cayleyL_ker_le
    ((cayleyL1.quotKerEquivOfSurjective cayleyL1_surjective).symm (cayleyL1 c)) = cayleyL2 c
  rw [hsym]; rfl
private lemma cayleySpanMap_norm (x : Submodule.span ℂ (Set.range cayleyKer)) :
    ‖(cayleySpanMap x : HalfPlaneHardySpace)‖ = ‖(x : TauCeti.HardySpace)‖ := by
  obtain ⟨c, rfl⟩ := cayleyL1_surjective x; rw [cayleySpanMap_apply c]
  exact (norm_linearCombination_cayleyKer_eq c).symm
private noncomputable def cayleySpanEquiv :
    Submodule.span ℂ (Set.range cayleyKer) ≃ₗ[ℂ] Submodule.span ℂ (Set.range reproducingKernel) :=
  LinearEquiv.ofBijective cayleySpanMap
    ⟨fun x y hxy ↦ by
      apply sub_eq_zero.mp; rw [← norm_eq_zero]
      have h0' : ‖((x - y : Submodule.span ℂ (Set.range cayleyKer)) : TauCeti.HardySpace)‖ = 0 :=
        (cayleySpanMap_norm (x - y)).symm.trans (by rw [map_sub, hxy, sub_self]; simp)
      simpa using h0',
    fun y ↦ let ⟨c, hc⟩ := cayleyL2_surjective y; ⟨cayleyL1 c, (cayleySpanMap_apply c).trans hc⟩⟩
/-- The unitary Cayley isomorphism `V : TauCeti.HardySpace ≃ₗᵢ[ℂ] HalfPlaneHardySpace`, sending
`(√2 / (1 + star u)) • k_{(1 - u)/(1 + u)}` to `K_u`. -/
def cayleyEquiv : TauCeti.HardySpace ≃ₗᵢ[ℂ] HalfPlaneHardySpace :=
  LinearEquiv.extendOfIsometry cayleySpanEquiv (Submodule.span ℂ (Set.range cayleyKer)).subtype
    (Submodule.span ℂ (Set.range reproducingKernel)).subtype
    denseRange_span_cayleyKer denseRange_span_reproducingKernel cayleySpanMap_norm
private lemma cayleyEquiv_cayleyKer (u : openRightHalfPlane) :
    cayleyEquiv (cayleyKer u) = reproducingKernel u := by
  let x : Submodule.span ℂ (Set.range cayleyKer) := ⟨cayleyKer u, Submodule.subset_span ⟨u, rfl⟩⟩
  have h := LinearEquiv.extendOfIsometry_eq cayleySpanEquiv
    (Submodule.span ℂ (Set.range cayleyKer)).subtype
    (Submodule.span ℂ (Set.range reproducingKernel)).subtype
    denseRange_span_cayleyKer denseRange_span_reproducingKernel cayleySpanMap_norm x
  change cayleyEquiv (x : TauCeti.HardySpace) = (cayleySpanMap x : HalfPlaneHardySpace) at h
  have hx : x = cayleyL1 (Finsupp.single u 1) :=
    Subtype.ext (by simp [x, cayleyL1, Finsupp.linearCombination_single])
  rw [h, hx, cayleySpanMap_apply]; simp [cayleyL2, Finsupp.linearCombination_single]
@[simp] theorem halfPlaneFunction_cayleyEquiv (f : TauCeti.HardySpace) {w : ℂ}
    (hw : w ∈ openRightHalfPlane) :
    (cayleyEquiv f).halfPlaneFunction w =
      (Real.sqrt 2 : ℂ) / (1 + w) * f.diskFunction ((1 - w) / (1 + w)) := by
  let u : openRightHalfPlane := ⟨w, hw⟩
  rw [← inner_reproducingKernel u (cayleyEquiv f), ← cayleyEquiv_cayleyKer u,
    LinearIsometryEquiv.inner_map_map]; dsimp only [cayleyKer]
  rw [inner_smul_left, TauCeti.HardySpace.inner_reproducingKernel]; simp [u, cayleyPt]
@[simp] theorem diskFunction_cayleyEquiv_symm (g : HalfPlaneHardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (cayleyEquiv.symm g).diskFunction z =
      (Real.sqrt 2 : ℂ) / (1 + z) * g.halfPlaneFunction ((1 - z) / (1 + z)) := by
  have hw : (1 - z) / (1 + z) ∈ openRightHalfPlane := cayleyPt_mem_openRightHalfPlane hz
  have h := halfPlaneFunction_cayleyEquiv (cayleyEquiv.symm g) hw
  rw [cayleyEquiv.apply_symm_apply, show (1 - (1 - z) / (1 + z)) / (1 + (1 - z) / (1 + z)) = z from
    cayleyPt_cayleyPt (one_add_ne_zero_of_ball hz)] at h
  have h1z : 1 + z ≠ 0 := one_add_ne_zero_of_ball hz
  have h1w : 1 + (1 - z) / (1 + z) ≠ 0 := one_add_ne_zero_of_openRightHalfPlane hw
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := by simp [Real.sqrt_eq_zero (zero_le_two)]
  have hfac : (Real.sqrt 2 : ℂ) / (1 + (1 - z) / (1 + z)) = (1 + z) / (Real.sqrt 2 : ℂ) := by
    field_simp [h1z, h1w, hsqrt2]
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; push_cast; ring
  rw [h, hfac]; field_simp [h1z, hsqrt2]
/-- `cayleyEquiv` intertwines `TauCeti.HardySpace.diskConj` with `HalfPlaneHardySpace.conj`. -/
theorem cayleyEquiv_diskConj (f : TauCeti.HardySpace) :
    cayleyEquiv (TauCeti.HardySpace.diskConj f) = conj (cayleyEquiv f) := by
  refine ext_halfPlaneFunction fun w hw ↦ ?_
  have hws : star w ∈ openRightHalfPlane := by simpa [mem_openRightHalfPlane_iff] using hw
  rw [halfPlaneFunction_cayleyEquiv _ hw, halfPlaneFunction_conj _ hw,
    halfPlaneFunction_cayleyEquiv _ hws,
    TauCeti.HardySpace.diskFunction_diskConj _ (by simpa [cayleyPt] using cayleyPt_mem_ball hw)]
  simp [star_div₀]
/-- `HalfPlaneHardySpace` is a separable topological space. -/
instance : TopologicalSpace.SeparableSpace HalfPlaneHardySpace :=
  have h1 : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  have h2 : TopologicalSpace.SeparableSpace TauCeti.HardySpace :=
    TauCeti.hardyBasis.repr.symm.surjective.denseRange.separableSpace
      TauCeti.hardyBasis.repr.symm.continuous
  cayleyEquiv.surjective.denseRange.separableSpace cayleyEquiv.continuous

/-! ### Composition Operators on `HalfPlaneHardySpace` -/

/-- `IsCompositionOp φ T` holds when `T` acts on holomorphic representatives via pullback along
`φ`. -/
def IsCompositionOp (φ : ℂ → ℂ) (T : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace) : Prop :=
  ∀ (f : HalfPlaneHardySpace) (w : ℂ), w ∈ openRightHalfPlane →
    (T f).halfPlaneFunction w = f.halfPlaneFunction (φ w)
theorem isCompositionOp_def (φ : ℂ → ℂ) (T : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace) :
    IsCompositionOp φ T ↔ ∀ (f : HalfPlaneHardySpace) (w : ℂ), w ∈ openRightHalfPlane →
      (T f).halfPlaneFunction w = f.halfPlaneFunction (φ w) := by rfl
@[simp, grind =] theorem isCompositionOp_iff {φ : ℂ → ℂ}
    {T : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace} :
    IsCompositionOp φ T ↔ ∀ (f : HalfPlaneHardySpace) (w : ℂ), w ∈ openRightHalfPlane →
      (T f).halfPlaneFunction w = f.halfPlaneFunction (φ w) := Iff.rfl
/-- `HasBoundedCompOp φ` asserts the existence of a bounded linear operator `T` on
`HalfPlaneHardySpace` satisfying `IsCompositionOp φ T`. -/
def HasBoundedCompOp (φ : ℂ → ℂ) : Prop :=
  ∃ T : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace, IsCompositionOp φ T
theorem hasBoundedCompOp_def (φ : ℂ → ℂ) :
    HasBoundedCompOp φ ↔
      ∃ T : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace, IsCompositionOp φ T := by rfl
@[simp, grind =] theorem hasBoundedCompOp_iff {φ : ℂ → ℂ} :
    HasBoundedCompOp φ ↔
      ∃ T : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace, IsCompositionOp φ T := Iff.rfl
/-- Two bounded composition operators on `HalfPlaneHardySpace` with the same symbol coincide. -/
theorem eq_of_isCompositionOp {φ : ℂ → ℂ}
    {T₁ T₂ : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace}
    (h₁ : IsCompositionOp φ T₁) (h₂ : IsCompositionOp φ T₂) : T₁ = T₂ := by
  ext f : 1; exact ext_halfPlaneFunction fun w hw ↦ (h₁ f w hw).trans (h₂ f w hw).symm
/-- Canonical bounded composition operator attached to a symbol `φ` with `HasBoundedCompOp φ`. -/
def compOp {φ : ℂ → ℂ} (hφ : HasBoundedCompOp φ) :
    HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace := Classical.choose hφ
theorem isCompositionOp_compOp {φ : ℂ → ℂ} (hφ : HasBoundedCompOp φ) :
    IsCompositionOp φ (compOp hφ) := Classical.choose_spec hφ
theorem compOp_eq_of_isCompositionOp {φ : ℂ → ℂ} (hφ : HasBoundedCompOp φ)
    {T : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace} (hT : IsCompositionOp φ T) :
    compOp hφ = T := eq_of_isCompositionOp (isCompositionOp_compOp hφ) hT
theorem halfPlaneFunction_compOp {φ : ℂ → ℂ} (hφ : HasBoundedCompOp φ)
    (f : HalfPlaneHardySpace) {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    (compOp hφ f).halfPlaneFunction w = f.halfPlaneFunction (φ w) :=
  isCompositionOp_compOp hφ f w hw
/-- Adjoint action `T.adjoint (reproducingKernel u) = reproducingKernel ⟨φ u, _⟩` for `T = C_φ`. -/
theorem adjoint_compOp_reproducingKernel {φ : ℂ → ℂ}
    (hmaps : MapsTo φ openRightHalfPlane openRightHalfPlane)
    {T : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace} (hT : IsCompositionOp φ T)
    (u : openRightHalfPlane) :
    ContinuousLinearMap.adjoint T (reproducingKernel u) =
      reproducingKernel ⟨φ u, hmaps u.property⟩ := by
  rw [eq_reproducingKernel_iff]; intro f
  rw [ContinuousLinearMap.adjoint_inner_left, inner_reproducingKernel, hT f u u.property]
/-- The identity map `id` induces the identity operator `1` on `HalfPlaneHardySpace`. -/
theorem isCompositionOp_id :
    IsCompositionOp id (1 : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace) := fun _ _ _ ↦ rfl
theorem hasBoundedCompOp_id : HasBoundedCompOp id := ⟨1, isCompositionOp_id⟩
theorem isCompositionOp_comp {φ₁ φ₂ : ℂ → ℂ}
    {T₁ T₂ : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace}
    (hmaps : MapsTo φ₁ openRightHalfPlane openRightHalfPlane)
    (h₁ : IsCompositionOp φ₁ T₁) (h₂ : IsCompositionOp φ₂ T₂) :
    IsCompositionOp (φ₂ ∘ φ₁) (T₁.comp T₂) := fun f w hw ↦ by
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
  rw [h₁ (T₂ f) w hw, h₂ f (φ₁ w) (hmaps hw)]

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- `HalfPlaneHardySpace` is nontrivial, witnessed by `reproducingKernel ⟨1, _⟩ ≠ 0`. -/
instance : Nontrivial HalfPlaneHardySpace :=
  ⟨⟨reproducingKernel ⟨1, by simp⟩, 0, reproducingKernel_ne_zero _⟩⟩
private lemma memLp_vertShift_Ioi (b : ℝ) (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    MemLp (fun t : ℝ ↦ exp (-I * (b : ℂ) * (t : ℂ)) * σ t) 2
      (volume.restrict (Ioi (0 : ℝ))) :=
  (Lp.memLp σ).mono ((Continuous.aestronglyMeasurable (by fun_prop)).mul
    (Lp.aestronglyMeasurable σ)) (ae_of_all _ fun t ↦ by
    rw [norm_mul, show (-I * (b : ℂ) * (t : ℂ)) = ((-b * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul])
private noncomputable def l2IoiVertShift (b : ℝ) :
    Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) where
  toFun σ := (memLp_vertShift_Ioi b σ).toLp (fun t : ℝ ↦ exp (-I * (b : ℂ) * (t : ℂ)) * σ t)
  map_add' σ₁ σ₂ := by
    ext1; filter_upwards [(memLp_vertShift_Ioi b (σ₁ + σ₂)).coeFn_toLp, Lp.coeFn_add σ₁ σ₂,
      Lp.coeFn_add ((memLp_vertShift_Ioi b σ₁).toLp _) ((memLp_vertShift_Ioi b σ₂).toLp _),
      (memLp_vertShift_Ioi b σ₁).coeFn_toLp, (memLp_vertShift_Ioi b σ₂).coeFn_toLp] with
      t h1 h2 h3 h4 h5; rw [h1, h2, Pi.add_apply, mul_add, h3, Pi.add_apply, h4, h5]
  map_smul' c σ := by
    ext1; simp only [RingHom.id_apply]
    filter_upwards [(memLp_vertShift_Ioi b (c • σ)).coeFn_toLp, Lp.coeFn_smul c σ,
      Lp.coeFn_smul c ((memLp_vertShift_Ioi b σ).toLp _),
      (memLp_vertShift_Ioi b σ).coeFn_toLp] with t h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4]; ring
  norm_map' σ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖(memLp_vertShift_Ioi b σ).toLp (fun t : ℝ ↦ exp (-I * (b : ℂ) * (t : ℂ)) * σ t)‖ ^ 2 =
      ‖σ‖ ^ 2
    rw [← integral_norm_sq_eq_norm_toLp_sq (memLp_vertShift_Ioi b σ), ← integral_norm_sq_Lp σ]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
    rw [norm_mul, show (-I * (b : ℂ) * (t : ℂ)) = ((-b * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
private lemma l2IoiVertShift_apply_ae (b : ℝ) (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    (l2IoiVertShift b σ : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ exp (-I * (b : ℂ) * (t : ℂ)) * σ t := (memLp_vertShift_Ioi b σ).coeFn_toLp
/-- Explicit unitary vertical-translation composition operator `f ↦ (w ↦ f (w + ib))` on
`HalfPlaneHardySpace`. -/
def vertShiftOp (b : ℝ) : HalfPlaneHardySpace →L[ℂ] HalfPlaneHardySpace :=
  (paleyWienerEquiv.toLinearIsometry.comp
    ((l2IoiVertShift b).comp paleyWienerEquiv.symm.toLinearIsometry)).toContinuousLinearMap
/-- `vertShiftOp b` acts as the composition operator with symbol `w ↦ w + I * b` on `ℂ_+`. -/
theorem isCompositionOp_vertShift (b : ℝ) :
    IsCompositionOp (fun w : ℂ ↦ w + I * (b : ℂ)) (vertShiftOp b) := by
  intro f w hw
  have hwb : w + I * (b : ℂ) ∈ openRightHalfPlane := by
    rw [mem_openRightHalfPlane_iff]; simpa using mem_openRightHalfPlane_iff.mp hw
  have hsymm : paleyWienerEquiv.symm (vertShiftOp b f) =
      l2IoiVertShift b (paleyWienerEquiv.symm f) := by rw [vertShiftOp]; simp
  rw [halfPlaneFunction_of_mem _ hw, halfPlaneFunction_of_mem _ hwb, hsymm,
    congrFun (halfPlaneLaplace_congr_ae (l2IoiVertShift_apply_ae b (paleyWienerEquiv.symm f))) w,
    halfPlaneLaplace_def, halfPlaneLaplace_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [mul_comm (exp _), mul_assoc, ← Complex.exp_add]; congr 2; ring
theorem hasBoundedCompOp_vertShift (b : ℝ) :
    HasBoundedCompOp (fun w : ℂ ↦ w + I * (b : ℂ)) := ⟨vertShiftOp b, isCompositionOp_vertShift b⟩
/-- The constant map `w ↦ 1` does not induce a bounded composition operator on `H²(ℂ_+)`. -/
theorem not_hasBoundedCompOp_const : ¬ HasBoundedCompOp (fun _ : ℂ ↦ (1 : ℂ)) := by
  rintro ⟨T, hT⟩
  let u1 : openRightHalfPlane := ⟨1, by simp⟩
  let f : HalfPlaneHardySpace := reproducingKernel u1
  have hval : ∀ x : ℝ, 0 < x → (T f).halfPlaneFunction (x : ℂ) = (2 : ℂ)⁻¹ := fun x hx ↦ by
    rw [hT f (x : ℂ) (by simpa [mem_openRightHalfPlane_iff] using hx),
      halfPlaneFunction_reproducingKernel _ (by simp)]
    norm_num [u1]
  have hle : ∀ x : ℝ, 0 < x → (2 : ℝ)⁻¹ ≤ ‖T f‖ / Real.sqrt (2 * x) := fun x hx ↦ by
    have h1 := (T f).norm_halfPlaneFunction_le (w := (x : ℂ))
      (by simpa [mem_openRightHalfPlane_iff] using hx)
    rw [hval x hx] at h1; simpa [norm_inv] using h1
  let R : ℝ := 2 * ‖T f‖ ^ 2 + 1
  have hcontra := hle R (by positivity)
  have hsqrt : 2 * ‖T f‖ < Real.sqrt (2 * R) := by
    rw [Real.lt_sqrt (by positivity)]; nlinarith [norm_nonneg (T f)]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))] at hcontra; linarith
end HalfPlaneHardySpace
end Complex
