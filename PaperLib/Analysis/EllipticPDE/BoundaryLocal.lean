module

public import PaperLib.Analysis.EllipticPDE.BoundaryPullback
public import PaperLib.Analysis.EllipticPDE.NonDivergence

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Trace.OpNorm
import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.Localization
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Local Boundary Calderón–Zygmund Hessian Estimate

This module establishes the local boundary Hessian estimate near any boundary point
`x₀ ∈ frontier Ω` of a `C^{1,1}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), together with Jacobian `Lᵖ`
pullback helpers shared with `PaperLib.Analysis.EllipticPDE.BoundaryInterp`:

* `TauCeti.PDE.lpNorm_comp_restrict_le_of_mapsTo`, `TauCeti.PDE.ae_comp_of_le_abs_det`,
  `TauCeti.PDE.memLp_and_lpNorm_comp_psi_e_le`: Jacobian `Lᵖ` and a.e. pullback utilities.
* `TauCeti.PDE.exists_local_boundary_hessian_estimate`: pulling back a strong `W^{2,p}(Ω)`
  solution with `Wkp.firstOrder 1 u ∈ W^{1,p}_0(Ω)` through a `C^{1,1}` boundary-flattening
  chart and applying the localized flat-boundary Calderón–Zygmund estimate yields an open
  neighborhood `W ∋ x₀` with `‖D²u‖_{Lᵖ(Ω ∩ W)} ≤ C (‖f‖ + ‖∇u‖ + ‖u‖)`.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace Filter InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace Gradient ContDiff Topology

namespace TauCeti.PDE

/-! ### Jacobian `Lᵖ` and a.e. pullback utilities -/

section PullbackHelpers

/-- `lpNorm` pullback bound along a `C¹` diffeomorphism with `|det Df| ≥ c > 0`. -/
theorem lpNorm_comp_restrict_le_of_mapsTo {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G]
    {p : ℝ≥0∞} {U s t : Set E} {f : E → E} {c : ℝ} {g : E → G}
    (hU : IsOpen U) (hf : DifferentiableOn ℝ f U) (hinj : InjOn f s)
    (hsU : s ⊆ U) (hs : MeasurableSet s) (hc : 0 < c)
    (hdet : ∀ x ∈ s, c ≤ |(fderiv ℝ f x).det|) (hmaps : MapsTo f s t)
    (hg : MemLp g p (volume.restrict t)) :
    lpNorm (fun x ↦ g (f x)) p (volume.restrict s) ≤
      ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal).toReal * lpNorm g p (volume.restrict t) := by
  have h1 := eLpNorm_comp_restrict_le (μ := (volume : Measure E)) (p := p)
    hU hf hinj hsU hs hc hdet g
  have h2 : eLpNorm g p (volume.restrict (f '' s)) ≤ eLpNorm g p (volume.restrict t) :=
    eLpNorm_mono_measure g (Measure.restrict_mono hmaps.image_subset le_rfl)
  have h3 : eLpNorm (fun x ↦ g (f x)) p (volume.restrict s) ≤
      (ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal * eLpNorm g p (volume.restrict t) :=
    h1.trans (by gcongr)
  have hcf : (ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')).ne
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hcf hg.eLpNorm_ne_top) h3

/-- Almost-everywhere pullback along a `C¹` diffeomorphism with `|det Df| ≥ c > 0`. -/
theorem ae_comp_of_le_abs_det {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {U s t : Set E} {f : E → E} {c : ℝ} {P : E → Prop}
    (hU : IsOpen U) (hf : DifferentiableOn ℝ f U) (hinj : InjOn f s)
    (hsU : s ⊆ U) (hs : MeasurableSet s) (hc : 0 < c)
    (hdet : ∀ x ∈ s, c ≤ |(fderiv ℝ f x).det|) (hmaps : MapsTo f s t)
    (hP : ∀ᵐ y ∂(volume.restrict t), P y) :
    ∀ᵐ x ∂(volume.restrict s), P (f x) := by
  have hmap := map_restrict_le_smul_restrict_image_of_differentiableOn
    (volume : Measure E) hU hf hinj hsU hs hc hdet
  have hac : Measure.map f (volume.restrict s) ≪ volume.restrict t :=
    (Measure.absolutelyContinuous_of_le_smul hmap).trans
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hmaps.image_subset le_rfl))
  exact ae_of_ae_map ((hf.continuousOn.mono hsU).aemeasurable hs) (hac.ae_le hP)

/-- Pullback `MemLp` and `lpNorm` bound along `Ψ ∘ splitFirstIsometry m : H_z → Ω`. -/
theorem memLp_and_lpNorm_comp_psi_e_le {m : ℕ} {G : Type*} [NormedAddCommGroup G]
    {p : ℝ≥0∞} {Omega V₀ H_V : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {H_z : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))}
    (hH_z : (H_z : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) =
      (splitFirstIsometry m) ⁻¹' (H_V : Set _))
    {Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))} {c : ℝ}
    (hc : 0 < c) (hHV_V₀ : (H_V : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ (V₀ : Set _))
    (hΨ_maps_HV : MapsTo Ψ (H_V : Set _) (Omega : Set _))
    (hΨ_inj : InjOn Ψ (H_V : Set _)) (hΨ_diff : DifferentiableOn ℝ Ψ V₀)
    (hΨ_det_HV : ∀ y ∈ (H_V : Set _), c ≤ |(fderiv ℝ Ψ y).det|)
    (h : Lp G p ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict Omega)) :
    MemLp (fun z ↦ h (Ψ (splitFirstIsometry m z))) p (volume.restrict (H_z : Set _)) ∧
    lpNorm (fun z ↦ h (Ψ (splitFirstIsometry m z))) p (volume.restrict (H_z : Set _)) ≤
      ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal).toReal * ‖h‖ := by
  set e := splitFirstIsometry m
  have hmp_e : MeasurePreserving e (volume.restrict (H_z : Set _))
      (volume.restrict (H_V : Set _)) := by
    rw [hH_z]
    exact e.measurePreserving.restrict_preimage H_V.isOpen.measurableSet
  have hmem_HV : MemLp (fun y ↦ h (Ψ y)) p (volume.restrict (H_V : Set _)) :=
    ((Lp.memLp h).mono_measure
      (Measure.restrict_mono hΨ_maps_HV.image_subset le_rfl)).comp_restrict_of_le_abs_det
      V₀.isOpen hΨ_diff hΨ_inj hHV_V₀ H_V.isOpen.measurableSet hc hΨ_det_HV
  refine ⟨hmem_HV.comp_measurePreserving hmp_e, ?_⟩
  have heq_lp : lpNorm (fun z ↦ h (Ψ (e z))) p (volume.restrict (H_z : Set _)) =
      lpNorm (fun y ↦ h (Ψ y)) p (volume.restrict (H_V : Set _)) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal
      (eLpNorm_comp_measurePreserving (f := e) (g := fun y ↦ h (Ψ y))
        hmem_HV.aestronglyMeasurable hmp_e)
  rw [heq_lp]
  have hle := lpNorm_comp_restrict_le_of_mapsTo (p := p) V₀.isOpen hΨ_diff hΨ_inj hHV_V₀
    H_V.isOpen.measurableSet hc hΨ_det_HV hΨ_maps_HV (Lp.memLp h)
  have hnorm : lpNorm (h : _ → G) p (volume.restrict (Omega : Set _)) = ‖h‖ := by
    rw [Lp.norm_def, toReal_eLpNorm]
  rwa [hnorm] at hle

/-- Any linear isometry equivalence has operator norm at most `1`. -/
theorem norm_linearIsometryEquiv_toCLM_le {F F' : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (e : F ≃ₗᵢ[ℝ] F') : ‖(e : F →L[ℝ] F')‖ ≤ 1 :=
  (e : F →L[ℝ] F').opNorm_le_bound zero_le_one fun v ↦ by
    change ‖e v‖ ≤ 1 * ‖v‖
    rw [one_mul, e.norm_map]

/-- Conjugating an operator by a linear isometry equivalence preserves operator norm. -/
theorem opNorm_conj_linearIsometryEquiv {F F' : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (e : F ≃ₗᵢ[ℝ] F') (T : F' →L[ℝ] F') :
    ‖(e.symm : F' →L[ℝ] F) ∘L T ∘L (e : F →L[ℝ] F')‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
    change ‖e.symm (T (e v))‖ ≤ ‖T‖ * ‖v‖
    rw [e.symm.norm_map, ← e.norm_map v]
    exact T.le_opNorm (e v)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    have h := ((e.symm : F' →L[ℝ] F) ∘L T ∘L (e : F →L[ℝ] F')).le_opNorm (e.symm w)
    change ‖e.symm (T (e (e.symm w)))‖ ≤ _ at h
    rw [e.apply_symm_apply, e.symm.norm_map, e.symm.norm_map] at h
    exact h

/-- Conjugating an endomorphism by a linear isometry equivalence preserves `traceCLM`. -/
private lemma traceCLM_conj_linearIsometryEquiv {F F' : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
    (e : F ≃ₗᵢ[ℝ] F') (T : F' →L[ℝ] F') :
    traceCLM ℝ F ((e.symm : F' →L[ℝ] F) ∘L T ∘L (e : F →L[ℝ] F')) =
      traceCLM ℝ F' T := by
  rw [traceCLM_apply, traceCLM_apply]
  have hconj : ((e.symm : F' →L[ℝ] F) ∘L T ∘L (e : F →L[ℝ] F')).toLinearMap =
      e.symm.toLinearEquiv.conj T.toLinearMap := by
    ext x
    change e.symm (T (e x)) = _
    simp [LinearEquiv.conj_apply]
  rw [hconj]
  exact LinearMap.trace_conj' T.toLinearMap e.symm.toLinearEquiv

end PullbackHelpers

/-! ### Pulled-back elliptic coefficients and PDE right-hand side -/

section PulledBackOp

/-- Pulled-back principal coefficient operator field in flattened `C^{1,1}` coordinates. -/
private def pulledBackCoeff {m : ℕ}
    (Φ Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) :=
  ((splitFirstIsometry m).symm : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) ∘L
    (fderiv ℝ Φ (Ψ (splitFirstIsometry m z)) ∘L
      Matrix.toEuclideanCLM (𝕜 := ℝ) (a (Ψ (splitFirstIsometry m z))) ∘L
      (fderiv ℝ Φ (Ψ (splitFirstIsometry m z))).adjoint) ∘L
    (splitFirstIsometry m : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)))

/-- Continuity and ellipticity of the pulled-back coefficient operator field
`pulledBackCoeff Φ Ψ a` on a flattened `C^{1,1}` chart. -/
private lemma pulledBackCoeff_props {m : ℕ}
    {Omega U₀ V₀ H_V : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {H_z V_z : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))}
    (hH_V : (H_V : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y 0} ∩ (V₀ : Set _))
    (hH_z : (H_z : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) =
      (splitFirstIsometry m) ⁻¹' (H_V : Set _))
    (hV_z : (V_z : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) =
      (splitFirstIsometry m) ⁻¹' (V₀ : Set _))
    {Φ Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))} {L : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hx₀ : x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hx₀U : x₀ ∈ U₀) (hΦx₀V : Φ x₀ ∈ V₀) (hL : 0 < L)
    (hΨmaps : MapsTo Ψ V₀ U₀) (hleft : LeftInvOn Ψ Φ U₀) (hright : RightInvOn Ψ Φ V₀)
    (hΦcd : ContDiffOn ℝ 1 Φ U₀) (hΨcd : ContDiffOn ℝ 1 Ψ V₀)
    (hΦL : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))), ‖fderiv ℝ Φ x‖ ≤ L)
    (hΨL : ∀ y ∈ (V₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))), ‖fderiv ℝ Ψ y‖ ≤ L)
    (hflat : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))) ↔ 0 < Φ x 0)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam Lam : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))) a lam Lam) :
    AEStronglyMeasurable (pulledBackCoeff Φ Ψ a) (volume.restrict (H_z : Set _)) ∧
    (∀ ξ, lam / L ^ 2 * ‖ξ‖ ^ 2 ≤
      ⟪pulledBackCoeff Φ Ψ a ((splitFirstIsometry m).symm (Φ x₀)) ξ, ξ⟫_ℝ) ∧
    (∀ z ∈ (H_z : Set _), ‖pulledBackCoeff Φ Ψ a z‖ ≤ L ^ 2 * Lam) ∧
    ContinuousWithinAt (pulledBackCoeff Φ Ψ a)
      (insert ((splitFirstIsometry m).symm (Φ x₀)) (H_z : Set _))
      ((splitFirstIsometry m).symm (Φ x₀)) := by
  set z₀ := (splitFirstIsometry m).symm (Φ x₀)
  set e := splitFirstIsometry m
  set A_z := pulledBackCoeff Φ Ψ a
  have hLam : 0 ≤ Lam := (uniformlyEllipticOn_iff.1 ha_ell).1.le.trans
    (uniformlyEllipticOn_iff.1 ha_ell).2.1
  have hlam_pos : 0 < lam := (uniformlyEllipticOn_iff.1 ha_ell).1
  have hmaps_Hz_Ω : MapsTo (fun z ↦ Ψ (e z)) (H_z : Set _) (Omega : Set _) := by
    intro z hz
    have hez : e z ∈ (H_V : Set _) := by rwa [hH_z] at hz
    rw [hH_V] at hez
    exact (hflat _ (hΨmaps hez.2)).2 (by rw [hright hez.2]; exact hez.1)
  have hmaps_Hz_Vz : (H_z : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ⊆ (V_z : Set _) := by
    intro z hz
    have hez : e z ∈ (H_V : Set _) := by rwa [hH_z] at hz
    rw [hH_V] at hez
    rw [hV_z]
    exact hez.2
  have hz₀_Vz : z₀ ∈ (V_z : Set _) := by
    rw [hV_z, mem_preimage, e.apply_symm_apply]
    exact hΦx₀V
  have hΨez₀ : Ψ (e z₀) = x₀ := by
    rw [e.apply_symm_apply]
    exact hleft hx₀U
  let toCLMLin : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :=
    { toFun := fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M
      map_add' := fun M N ↦ map_add (Matrix.toEuclideanCLM (𝕜 := ℝ)) M N
      map_smul' := fun r M ↦ map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ)) r M }
  have htoCLM_cont : Continuous (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) M) :=
    toCLMLin.continuous_of_finiteDimensional
  have hadj_cont : Continuous (fun T : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) ↦ T.adjoint) :=
    ContinuousLinearMap.adjoint.continuous
  have hΨe_cont : ContinuousOn (fun z ↦ Ψ (e z)) V_z :=
    hΨcd.continuousOn.comp e.continuous.continuousOn (fun z hz ↦ by rwa [hV_z] at hz)
  have hDΦ_cont : ContinuousOn (fun z ↦ fderiv ℝ Φ (Ψ (e z))) V_z := by
    refine (hΦcd.continuousOn_fderiv_of_isOpen U₀.isOpen le_rfl).comp hΨe_cont ?_
    intro z hz
    exact hΨmaps (by rwa [hV_z] at hz)
  have hAz_cont : ∀ S : Set _, S ⊆ (V_z : Set _) →
      MapsTo (fun z ↦ Ψ (e z)) S (closure (Omega : Set _)) → ContinuousOn A_z S := by
    intro S hSV hScl
    have h1 : ContinuousOn (fun z ↦ fderiv ℝ Φ (Ψ (e z))) S := hDΦ_cont.mono hSV
    have h2 : ContinuousOn (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (a (Ψ (e z)))) S :=
      htoCLM_cont.comp_continuousOn (ha_cont.comp (hΨe_cont.mono hSV) hScl)
    have h3 : ContinuousOn (fun z ↦ (fderiv ℝ Φ (Ψ (e z))).adjoint) S :=
      hadj_cont.comp_continuousOn h1
    exact continuousOn_const.clm_comp ((h1.clm_comp (h2.clm_comp h3)).clm_comp continuousOn_const)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hAz_cont (H_z : Set _) hmaps_Hz_Vz
      (hmaps_Hz_Ω.mono_right subset_closure)).aestronglyMeasurable H_z.isOpen.measurableSet
  · intro ξ
    have hDcomp : fderiv ℝ Φ x₀ ∘L fderiv ℝ Ψ (Φ x₀) = ContinuousLinearMap.id ℝ _ := by
      simpa only [hleft hx₀U] using
        fderiv_comp_fderiv_of_leftInvOn V₀.isOpen U₀.isOpen hΨcd hΦcd hΨmaps hright hΦx₀V
    have hadj_comp : (fderiv ℝ Ψ (Φ x₀)).adjoint ∘L (fderiv ℝ Φ x₀).adjoint =
        ContinuousLinearMap.id ℝ _ := by
      rw [← ContinuousLinearMap.adjoint_comp, hDcomp, ContinuousLinearMap.adjoint_id]
    have hnorm_lb : ‖ξ‖ ≤ L * ‖(fderiv ℝ Φ x₀).adjoint (e ξ)‖ := by
      have h1 : e ξ = (fderiv ℝ Ψ (Φ x₀)).adjoint ((fderiv ℝ Φ x₀).adjoint (e ξ)) := by
        simpa using congrArg (fun T : _ →L[ℝ] _ ↦ T (e ξ)) hadj_comp.symm
      calc ‖ξ‖ = ‖e ξ‖ := (e.norm_map ξ).symm
        _ = ‖(fderiv ℝ Ψ (Φ x₀)).adjoint ((fderiv ℝ Φ x₀).adjoint (e ξ))‖ := by rw [← h1]
        _ ≤ ‖(fderiv ℝ Ψ (Φ x₀)).adjoint‖ * ‖(fderiv ℝ Φ x₀).adjoint (e ξ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ Ψ (Φ x₀)‖ * ‖(fderiv ℝ Φ x₀).adjoint (e ξ)‖ := by
            rw [LinearIsometryEquiv.norm_map]
        _ ≤ L * ‖(fderiv ℝ Φ x₀).adjoint (e ξ)‖ :=
            mul_le_mul_of_nonneg_right (hΨL (Φ x₀) hΦx₀V) (norm_nonneg _)
    have hquad : lam * ‖(fderiv ℝ Φ x₀).adjoint (e ξ)‖ ^ 2 ≤
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (a x₀) ((fderiv ℝ Φ x₀).adjoint (e ξ)),
          (fderiv ℝ Φ x₀).adjoint (e ξ)⟫_ℝ :=
      uniformlyEllipticOn_closure_quadratic ha_cont ha_ell (frontier_subset_closure hx₀) _
    have hinner : ⟪A_z z₀ ξ, ξ⟫_ℝ =
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (a x₀) ((fderiv ℝ Φ x₀).adjoint (e ξ)),
          (fderiv ℝ Φ x₀).adjoint (e ξ)⟫_ℝ := by
      change ⟪e.symm (fderiv ℝ Φ (Ψ (e z₀))
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (a (Ψ (e z₀)))
            ((fderiv ℝ Φ (Ψ (e z₀))).adjoint (e ξ)))), ξ⟫_ℝ = _
      rw [hΨez₀]
      have h1 : ⟪e.symm (fderiv ℝ Φ x₀
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (a x₀) ((fderiv ℝ Φ x₀).adjoint (e ξ)))), ξ⟫_ℝ =
        ⟪fderiv ℝ Φ x₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) (a x₀) ((fderiv ℝ Φ x₀).adjoint (e ξ))),
          e ξ⟫_ℝ := by
        simpa [e.apply_symm_apply] using (e.inner_map_map
          (e.symm (fderiv ℝ Φ x₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) (a x₀)
            ((fderiv ℝ Φ x₀).adjoint (e ξ))))) ξ).symm
      rw [h1, ← ContinuousLinearMap.adjoint_inner_right]
    rw [hinner]
    have hsq : ‖ξ‖ ^ 2 / L ^ 2 ≤ ‖(fderiv ℝ Φ x₀).adjoint (e ξ)‖ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hL)]
      calc ‖ξ‖ ^ 2 ≤ (L * ‖(fderiv ℝ Φ x₀).adjoint (e ξ)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_lb 2
        _ = ‖(fderiv ℝ Φ x₀).adjoint (e ξ)‖ ^ 2 * L ^ 2 := by ring
    calc lam / L ^ 2 * ‖ξ‖ ^ 2 = lam * (‖ξ‖ ^ 2 / L ^ 2) := by ring
      _ ≤ lam * ‖(fderiv ℝ Φ x₀).adjoint (e ξ)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hlam_pos.le
      _ ≤ _ := hquad
  · intro z hz
    have hΨΩ : Ψ (e z) ∈ (Omega : Set _) := hmaps_Hz_Ω hz
    have hΨU : Ψ (e z) ∈ (U₀ : Set _) := hΨmaps (by
      have := hmaps_Hz_Vz hz; rwa [hV_z] at this)
    have h3 : ‖fderiv ℝ Φ (Ψ (e z))‖ ≤ L := hΦL _ hΨU
    have h4 : ‖(fderiv ℝ Φ (Ψ (e z))).adjoint‖ ≤ L := by rwa [LinearIsometryEquiv.norm_map]
    have h5 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (a (Ψ (e z)))‖ ≤ Lam :=
      norm_toEuclideanCLM_le_of_uniformlyEllipticOn ha_ell hΨΩ
    change ‖(e.symm : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) ∘L
      (fderiv ℝ Φ (Ψ (e z)) ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (a (Ψ (e z))) ∘L
        (fderiv ℝ Φ (Ψ (e z))).adjoint) ∘L
      (e : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ L ^ 2 * Lam
    rw [opNorm_conj_linearIsometryEquiv]
    calc _ ≤ ‖fderiv ℝ Φ (Ψ (e z))‖ *
          (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (a (Ψ (e z)))‖ *
            ‖(fderiv ℝ Φ (Ψ (e z))).adjoint‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ L * (Lam * L) := by gcongr
      _ = L ^ 2 * Lam := by ring
  · have hsub : insert z₀ (H_z : Set _) ⊆ (V_z : Set _) := insert_subset hz₀_Vz hmaps_Hz_Vz
    have hcl : MapsTo (fun z ↦ Ψ (e z)) (insert z₀ (H_z : Set _)) (closure (Omega : Set _)) := by
      rintro z (rfl | hz)
      · dsimp only; rw [hΨez₀]; exact frontier_subset_closure hx₀
      · exact subset_closure (hmaps_Hz_Ω hz)
    exact hAz_cont (insert z₀ (H_z : Set _)) hsub hcl z₀ (mem_insert z₀ _)

/-- Right-hand side `Lᵖ(H_z)` estimate for `tr (A_z ∘ D²v₂)` in flattened `C^{1,1}` coordinates. -/
private lemma local_boundary_hessian_rhs_bound {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Omega U₀ V₀ H_V : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {H_z : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))}
    (hH_V : (H_V : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y 0} ∩ (V₀ : Set _))
    (hH_z : (H_z : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) =
      (splitFirstIsometry m) ⁻¹' (H_V : Set _))
    {Φ Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))} {K : ℝ≥0} {L c : ℝ}
    (hL : 0 < L) (hc : 0 < c)
    (hΦmaps : MapsTo Φ U₀ V₀) (hΨmaps : MapsTo Ψ V₀ U₀)
    (hleft : LeftInvOn Ψ Φ U₀) (hright : RightInvOn Ψ Φ V₀)
    (hΦcd : ContDiffOn ℝ 1 Φ U₀) (hΨcd : ContDiffOn ℝ 1 Ψ V₀)
    (hΦL : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))), ‖fderiv ℝ Φ x‖ ≤ L)
    (hΨdet : ∀ y ∈ (V₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))), c ≤ |(fderiv ℝ Ψ y).det|)
    (hflat : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))) ↔ 0 < Φ x 0)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam Lam β γ : ℝ}
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))) a lam Lam)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hbβ : ∀ᵐ x ∂(volume.restrict (Omega : Set _)), ‖b x‖ ≤ β)
    (hcγ : ∀ᵐ x ∂(volume.restrict (Omega : Set _)), |c₀ x| ≤ γ)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Omega p 2)
    (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict Omega))
    (heq : strongNonDivergenceOp a b c₀ u =ᵐ[volume.restrict Omega] f)
    (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) H_V p 2)
    (hv_hess : ∀ᵐ y ∂volume.restrict (H_V : Set _),
      ‖Wkp.iteratedGradient 1 v y -
        (fderiv ℝ Ψ y).adjoint ∘L Wkp.iteratedGradient 1 u (Ψ y) ∘L fderiv ℝ Ψ y‖ ≤
          ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
            ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)‖)
    (v₂ : Wkp (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) H_z p 2)
    (hv₂_hess : Wkp.iteratedGradient 1 v₂ =ᵐ[volume.restrict H_z] fun z ↦
      ((splitFirstIsometry m).symm : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
          WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) ∘L
        Wkp.iteratedGradient 1 v (splitFirstIsometry m z) ∘L
        (splitFirstIsometry m : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
          EuclideanSpace ℝ (Fin (m + 1))))
    (hA_meas : AEStronglyMeasurable (pulledBackCoeff Φ Ψ a) (volume.restrict (H_z : Set _))) :
    ∃ g : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))).restrict H_z),
      (∀ᵐ z ∂volume.restrict (H_z : Set _),
        traceCLM ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
          (pulledBackCoeff Φ Ψ a z ∘L Wkp.iteratedGradient 1 v₂ z) = g z) ∧
      ‖g‖ ≤ ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal).toReal * (‖f‖ +
        (β + ((m + 1 : ℕ) : ℝ) ^ 4 * (K : ℝ) * (L ^ 2 * Lam)) *
          ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
        γ * ‖Wkp.value 2 u‖) := by
  let J := ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal).toReal
  let e := splitFirstIsometry m
  let A_z := pulledBackCoeff Φ Ψ a
  have hLam : 0 ≤ Lam := (uniformlyEllipticOn_iff.1 ha_ell).1.le.trans
    (uniformlyEllipticOn_iff.1 ha_ell).2.1
  have hHV_V₀ : (H_V : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ (V₀ : Set _) :=
    fun y hy ↦ (hH_V ▸ hy).2
  have hΨ_maps_HV : MapsTo Ψ (H_V : Set _) (Omega : Set _) := by
    intro y hy
    rw [hH_V] at hy
    exact (hflat _ (hΨmaps hy.2)).2 (by rw [hright hy.2]; exact hy.1)
  have hΨ_inj : InjOn Ψ (H_V : Set _) := hright.injOn.mono hHV_V₀
  have hΨ_diff : DifferentiableOn ℝ Ψ V₀ := hΨcd.differentiableOn one_ne_zero
  have hΨ_det_HV : ∀ y ∈ (H_V : Set _), c ≤ |(fderiv ℝ Ψ y).det| :=
    fun y hy ↦ hΨdet y (hHV_V₀ hy)
  have hmp_e : MeasurePreserving e (volume.restrict (H_z : Set _))
      (volume.restrict (H_V : Set _)) := by
    rw [hH_z]
    exact e.measurePreserving.restrict_preimage H_V.isOpen.measurableSet
  have hae_HV : ∀ᵐ y ∂volume.restrict (H_V : Set _),
      strongNonDivergenceOp a b c₀ u (Ψ y) = f (Ψ y) ∧
      ‖b (Ψ y)‖ ≤ β ∧ |c₀ (Ψ y)| ≤ γ := by
    refine ae_comp_of_le_abs_det
      (P := fun x ↦ strongNonDivergenceOp a b c₀ u x = f x ∧ ‖b x‖ ≤ β ∧ |c₀ x| ≤ γ)
      V₀.isOpen hΨ_diff hΨ_inj hHV_V₀ H_V.isOpen.measurableSet hc hΨ_det_HV hΨ_maps_HV ?_
    filter_upwards [heq, hbβ, hcγ] with x h1 h2 h3 using ⟨h1, h2, h3⟩
  have hae_Hz : ∀ᵐ z ∂volume.restrict (H_z : Set _),
      strongNonDivergenceOp a b c₀ u (Ψ (e z)) = f (Ψ (e z)) ∧
      ‖b (Ψ (e z))‖ ≤ β ∧ |c₀ (Ψ (e z))| ≤ γ :=
    hmp_e.quasiMeasurePreserving.ae hae_HV
  have hv_hess_Hz : ∀ᵐ z ∂volume.restrict (H_z : Set _),
      ‖Wkp.iteratedGradient 1 v (e z) -
        (fderiv ℝ Ψ (e z)).adjoint ∘L Wkp.iteratedGradient 1 u (Ψ (e z)) ∘L
          fderiv ℝ Ψ (e z)‖ ≤
        ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
          ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ (e z))‖ :=
    hmp_e.quasiMeasurePreserving.ae hv_hess
  let g_fun : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ := fun z ↦
    traceCLM ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
      (A_z z ∘L Wkp.iteratedGradient 1 v₂ z)
  have hg_meas : AEStronglyMeasurable g_fun (volume.restrict (H_z : Set _)) :=
    Continuous.comp_aestronglyMeasurable₂
      (g := fun B M : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        traceCLM ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) (B ∘L M))
      ((traceCLM ℝ _).continuous.comp (continuous_fst.clm_comp continuous_snd))
      hA_meas (Lp.aestronglyMeasurable _)
  let C_g : ℝ := β + ((m + 1 : ℕ) : ℝ) ^ 4 * (K : ℝ) * (L ^ 2 * Lam)
  have hCg0 : 0 ≤ C_g := by positivity
  have hg_pt : ∀ᵐ z ∂volume.restrict (H_z : Set _),
      ‖g_fun z‖ ≤ ‖f (Ψ (e z))‖ +
        C_g * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ (e z))‖ +
        γ * ‖Wkp.value 2 u (Ψ (e z))‖ := by
    filter_upwards [ae_restrict_mem H_z.isOpen.measurableSet, hv₂_hess, hv_hess_Hz, hae_Hz]
      with z hz hD2 hrem ⟨hpde, hb, hc'⟩
    let y := e z
    have hez_HV : y ∈ (H_V : Set _) := by rwa [hH_z] at hz
    have hez_V₀ : y ∈ (V₀ : Set _) := hHV_V₀ hez_HV
    have hΨΩ : Ψ y ∈ (Omega : Set _) := hΨ_maps_HV hez_HV
    have hΨU : Ψ y ∈ (U₀ : Set _) := hΨmaps hez_V₀
    let A_y : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      fderiv ℝ Φ (Ψ y) ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (a (Ψ y)) ∘L
        (fderiv ℝ Φ (Ψ y)).adjoint
    have htr1 : g_fun z = traceCLM ℝ (EuclideanSpace ℝ (Fin (m + 1)))
        (A_y ∘L Wkp.iteratedGradient 1 v y) := by
      have hcomp_eq : A_z z ∘L Wkp.iteratedGradient 1 v₂ z =
          (e.symm : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
              WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) ∘L
            (A_y ∘L Wkp.iteratedGradient 1 v y) ∘L
            (e : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
              EuclideanSpace ℝ (Fin (m + 1))) := by
        rw [hD2]
        ext w
        change e.symm (A_y (e (e.symm (Wkp.iteratedGradient 1 v y (e w))))) =
          e.symm (A_y (Wkp.iteratedGradient 1 v y (e w)))
        rw [e.apply_symm_apply]
      change traceCLM ℝ _ (A_z z ∘L Wkp.iteratedGradient 1 v₂ z) = _
      rw [hcomp_eq]
      exact traceCLM_conj_linearIsometryEquiv e (A_y ∘L Wkp.iteratedGradient 1 v y)
    let P_v : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      (fderiv ℝ Ψ y).adjoint ∘L Wkp.iteratedGradient 1 u (Ψ y) ∘L fderiv ℝ Ψ y
    let R_v := Wkp.iteratedGradient 1 v y - P_v
    change ‖R_v‖ ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
      ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)‖ at hrem
    have hDinv : fderiv ℝ Ψ y ∘L fderiv ℝ Φ (Ψ y) = ContinuousLinearMap.id ℝ _ := by
      simpa only [hright hez_V₀] using
        fderiv_comp_fderiv_of_leftInvOn U₀.isOpen V₀.isOpen hΦcd hΨcd hΦmaps hleft hΨU
    have htr_P : traceCLM ℝ (EuclideanSpace ℝ (Fin (m + 1))) (A_y ∘L P_v) =
        ∑ i, ∑ j, a (Ψ y) i j * ⟪Wkp.iteratedGradient 1 u (Ψ y) (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ := by
      rw [traceCLM_conj_eq (fderiv ℝ Φ (Ψ y)) (fderiv ℝ Ψ y)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (a (Ψ y))) (Wkp.iteratedGradient 1 u (Ψ y)) hDinv,
        traceCLM_toEuclideanCLM_comp]
    have hsum_eq : ∑ i, ∑ j, a (Ψ y) i j *
        ⟪Wkp.iteratedGradient 1 u (Ψ y) (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ =
        f (Ψ y) - ⟪b (Ψ y), Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)⟫_ℝ -
          c₀ (Ψ y) * Wkp.value 2 u (Ψ y) := by
      rw [strongNonDivergenceOp_apply] at hpde
      linarith
    have hAy_norm : ‖A_y‖ ≤ L ^ 2 * Lam := by
      have h1 : ‖fderiv ℝ Φ (Ψ y)‖ ≤ L := hΦL _ hΨU
      have h2 : ‖(fderiv ℝ Φ (Ψ y)).adjoint‖ ≤ L := by rwa [LinearIsometryEquiv.norm_map]
      have h3 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (a (Ψ y))‖ ≤ Lam :=
        norm_toEuclideanCLM_le_of_uniformlyEllipticOn ha_ell hΨΩ
      calc ‖A_y‖
          ≤ ‖fderiv ℝ Φ (Ψ y)‖ *
              (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (a (Ψ y))‖ * ‖(fderiv ℝ Φ (Ψ y)).adjoint‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ L * (Lam * L) := by gcongr
        _ = L ^ 2 * Lam := by ring
    have htr_R : ‖traceCLM ℝ (EuclideanSpace ℝ (Fin (m + 1))) (A_y ∘L R_v)‖ ≤
        ((m + 1 : ℕ) : ℝ) ^ 4 * (K : ℝ) * (L ^ 2 * Lam) *
          ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)‖ := by
      have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
        simp
      calc ‖traceCLM ℝ (EuclideanSpace ℝ (Fin (m + 1))) (A_y ∘L R_v)‖
          ≤ (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) : ℝ) * ‖A_y ∘L R_v‖ :=
            ContinuousLinearMap.norm_traceCLM_le (A_y ∘L R_v)
        _ ≤ ((m + 1 : ℕ) : ℝ) * (‖A_y‖ * ‖R_v‖) := by
            rw [hfr]
            exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
        _ ≤ ((m + 1 : ℕ) : ℝ) * ((L ^ 2 * Lam) *
              (((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
                ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)‖)) := by gcongr
        _ = ((m + 1 : ℕ) : ℝ) ^ 4 * (K : ℝ) * (L ^ 2 * Lam) *
              ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)‖ := by ring
    have hsplit : g_fun z =
        (f (Ψ y) - ⟪b (Ψ y), Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)⟫_ℝ -
          c₀ (Ψ y) * Wkp.value 2 u (Ψ y)) +
        traceCLM ℝ (EuclideanSpace ℝ (Fin (m + 1))) (A_y ∘L R_v) := by
      rw [htr1, show Wkp.iteratedGradient 1 v y = P_v + R_v from (add_sub_cancel _ _).symm,
        ContinuousLinearMap.comp_add, map_add, htr_P, hsum_eq]
    have hb_term : ‖⟪b (Ψ y), Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)⟫_ℝ‖ ≤
        β * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    have hc_term : ‖c₀ (Ψ y) * Wkp.value 2 u (Ψ y)‖ ≤ γ * ‖Wkp.value 2 u (Ψ y)‖ := by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hc' (norm_nonneg _)
    calc ‖g_fun z‖
        ≤ ‖f (Ψ y) - ⟪b (Ψ y), Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)⟫_ℝ -
            c₀ (Ψ y) * Wkp.value 2 u (Ψ y)‖ +
          ‖traceCLM ℝ (EuclideanSpace ℝ (Fin (m + 1))) (A_y ∘L R_v)‖ := by
            rw [hsplit]; exact norm_add_le _ _
      _ ≤ (‖f (Ψ y)‖ + ‖⟪b (Ψ y), Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)⟫_ℝ‖ +
            ‖c₀ (Ψ y) * Wkp.value 2 u (Ψ y)‖) +
          ‖traceCLM ℝ (EuclideanSpace ℝ (Fin (m + 1))) (A_y ∘L R_v)‖ := by
            gcongr
            exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (‖f (Ψ y)‖ + β * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)‖ +
            γ * ‖Wkp.value 2 u (Ψ y)‖) +
          ((m + 1 : ℕ) : ℝ) ^ 4 * (K : ℝ) * (L ^ 2 * Lam) *
            ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)‖ := by gcongr
      _ = ‖f (Ψ y)‖ + C_g * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)‖ +
            γ * ‖Wkp.value 2 u (Ψ y)‖ := by simp only [C_g]; ring
  obtain ⟨hf_mem, hf_lp⟩ := memLp_and_lpNorm_comp_psi_e_le hH_z hc hHV_V₀ hΨ_maps_HV hΨ_inj
    hΨ_diff hΨ_det_HV f
  obtain ⟨hg_u_mem, hg_u_lp⟩ := memLp_and_lpNorm_comp_psi_e_le hH_z hc hHV_V₀ hΨ_maps_HV hΨ_inj
    hΨ_diff hΨ_det_HV (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))
  obtain ⟨hu_mem, hu_lp⟩ := memLp_and_lpNorm_comp_psi_e_le hH_z hc hHV_V₀ hΨ_maps_HV hΨ_inj
    hΨ_diff hΨ_det_HV (Wkp.value 2 u)
  have h1_mem : MemLp (fun z ↦ ‖f (Ψ (e z))‖) p (volume.restrict (H_z : Set _)) := hf_mem.norm
  have h2_mem : MemLp (fun z ↦ C_g * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ (e z))‖) p
      (volume.restrict (H_z : Set _)) := hg_u_mem.norm.const_mul C_g
  have h3_mem : MemLp (fun z ↦ γ * ‖Wkp.value 2 u (Ψ (e z))‖) p (volume.restrict (H_z : Set _)) :=
    hu_mem.norm.const_mul γ
  have hdom_mem : MemLp (fun z ↦ ‖f (Ψ (e z))‖ +
      C_g * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ (e z))‖ +
      γ * ‖Wkp.value 2 u (Ψ (e z))‖) p (volume.restrict (H_z : Set _)) :=
    (h1_mem.add h2_mem).add h3_mem
  have hg_mem : MemLp g_fun p (volume.restrict (H_z : Set _)) :=
    hdom_mem.mono' hg_meas hg_pt
  refine ⟨hg_mem.toLp g_fun, hg_mem.coeFn_toLp.symm, ?_⟩
  let F₁ := h1_mem.toLp _
  let F₂ := h2_mem.toLp _
  let F₃ := h3_mem.toLp _
  have hnorm_le : ‖hg_mem.toLp g_fun‖ ≤ ‖F₁ + F₂ + F₃‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hg_mem.coeFn_toLp, Lp.coeFn_add (F₁ + F₂) F₃, Lp.coeFn_add F₁ F₂,
      h1_mem.coeFn_toLp, h2_mem.coeFn_toLp, h3_mem.coeFn_toLp, hg_pt]
      with z hzg hadd1 hadd2 hf1 hf2 hf3 hpt
    rw [hzg, hadd1, Pi.add_apply, hadd2, Pi.add_apply, hf1, hf2, hf3]
    have hnn : 0 ≤ ‖f (Ψ (e z))‖ +
        C_g * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ (e z))‖ +
        γ * ‖Wkp.value 2 u (Ψ (e z))‖ := by positivity
    rw [Real.norm_of_nonneg hnn]
    exact hpt
  have hF₁ : ‖F₁‖ ≤ J * ‖f‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ hf_mem.aestronglyMeasurable, toReal_eLpNorm]
    exact hf_lp
  have hF₂ : ‖F₂‖ ≤ C_g * (J * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖) := by
    rw [Lp.norm_toLp, toReal_eLpNorm]
    have hsm : lpNorm (fun z ↦ C_g * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ (e z))‖) p
        (volume.restrict (H_z : Set _)) ≤
        C_g * lpNorm (fun z ↦ Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ (e z))) p
          (volume.restrict (H_z : Set _)) := by
      refine lpNorm_le_mul_lpNorm_of_ae_le_mul h2_mem.aestronglyMeasurable hg_u_mem ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (by positivity)]
    exact hsm.trans (mul_le_mul_of_nonneg_left hg_u_lp hCg0)
  have hF₃ : ‖F₃‖ ≤ γ * (J * ‖Wkp.value 2 u‖) := by
    rw [Lp.norm_toLp, toReal_eLpNorm]
    have hsm : lpNorm (fun z ↦ γ * ‖Wkp.value 2 u (Ψ (e z))‖) p
        (volume.restrict (H_z : Set _)) ≤
        γ * lpNorm (fun z ↦ Wkp.value 2 u (Ψ (e z))) p (volume.restrict (H_z : Set _)) := by
      refine lpNorm_le_mul_lpNorm_of_ae_le_mul h3_mem.aestronglyMeasurable hu_mem ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (by positivity)]
    exact hsm.trans (mul_le_mul_of_nonneg_left hu_lp hγ)
  calc ‖hg_mem.toLp g_fun‖
      ≤ ‖F₁ + F₂ + F₃‖ := hnorm_le
    _ ≤ ‖F₁‖ + ‖F₂‖ + ‖F₃‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ J * ‖f‖ + C_g * (J * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖) +
          γ * (J * ‖Wkp.value 2 u‖) := by gcongr
    _ = J * (‖f‖ + C_g * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          γ * ‖Wkp.value 2 u‖) := by ring

/-- Transfer the cutoff Hessian `Lᵖ(H_z)` bound back to `‖D²u‖_{Lᵖ(Ω ∩ W)}` via the `C^{1,1}`
chart inverse `Φ`. -/
private lemma local_boundary_hessian_pullback_bound {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Omega U₀ V₀ H_V : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {H_z : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))}
    (hH_V : (H_V : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y 0} ∩ (V₀ : Set _))
    (hH_z : (H_z : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) =
      (splitFirstIsometry m) ⁻¹' (H_V : Set _))
    {Φ Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))} {K : ℝ≥0} {L c : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hΦmaps : MapsTo Φ U₀ V₀) (hleft : LeftInvOn Ψ Φ U₀)
    (hΦcd : ContDiffOn ℝ 1 Φ U₀) (hΨcd : ContDiffOn ℝ 1 Ψ V₀)
    (hΦL : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))), ‖fderiv ℝ Φ x‖ ≤ L)
    (hΦdet : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))), c ≤ |(fderiv ℝ Φ x).det|)
    (hflat : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))) ↔ 0 < Φ x 0)
    {z₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))} {r : ℝ}
    {ζ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_one : EqOn ζ 1 (closedBall z₀ (r / 2)))
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Omega p 2)
    (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) H_V p 2)
    (hv_hess : ∀ᵐ y ∂volume.restrict (H_V : Set _),
      ‖Wkp.iteratedGradient 1 v y -
        (fderiv ℝ Ψ y).adjoint ∘L Wkp.iteratedGradient 1 u (Ψ y) ∘L fderiv ℝ Ψ y‖ ≤
          ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
            ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)‖)
    (v₂ : Wkp (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) H_z p 2)
    (hv₂_hess : Wkp.iteratedGradient 1 v₂ =ᵐ[volume.restrict H_z] fun z ↦
      ((splitFirstIsometry m).symm : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
          WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) ∘L
        Wkp.iteratedGradient 1 v (splitFirstIsometry m z) ∘L
        (splitFirstIsometry m : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
          EuclideanSpace ℝ (Fin (m + 1)))) :
    lpNorm (Wkp.iteratedGradient 1 u) p
        (volume.restrict ((Omega : Set _) ∩
          ((U₀ : Set _) ∩ Φ ⁻¹' ((splitFirstIsometry m).symm ⁻¹' ball z₀ (r / 2))))) ≤
      L ^ 2 * (((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal).toReal *
        lpNorm (fun z ↦ ζ z • Wkp.iteratedGradient 1 v₂ z) p (volume.restrict (H_z : Set _))) +
      L ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
        ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ := by
  let e := splitFirstIsometry m
  let W : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    (U₀ : Set _) ∩ Φ ⁻¹' (e.symm ⁻¹' ball z₀ (r / 2))
  let J := ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal).toReal
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  have hWo : IsOpen W :=
    hΦcd.continuousOn.isOpen_inter_preimage U₀.isOpen (isOpen_ball.preimage e.symm.continuous)
  let ΩW : Set (EuclideanSpace ℝ (Fin (m + 1))) := (Omega : Set _) ∩ W
  have hΩW_meas : MeasurableSet ΩW := (Omega.isOpen.inter hWo).measurableSet
  have hΩW_U₀ : ΩW ⊆ (U₀ : Set _) := fun x hx ↦ hx.2.1
  have hΦ_maps_ΩW : MapsTo Φ ΩW (H_V : Set _) := by
    intro x hx
    rw [hH_V]
    exact ⟨(hflat x hx.2.1).1 hx.1, hΦmaps hx.2.1⟩
  have hΦ_inj : InjOn Φ ΩW := hleft.injOn.mono hΩW_U₀
  have hΦ_diff : DifferentiableOn ℝ Φ U₀ := hΦcd.differentiableOn one_ne_zero
  have hΦ_det_ΩW : ∀ x ∈ ΩW, c ≤ |(fderiv ℝ Φ x).det| := fun x hx ↦ hΦdet x (hΩW_U₀ hx)
  have hD2u_ae : ∀ᵐ x ∂volume.restrict ΩW,
      ‖Wkp.iteratedGradient 1 u x‖ ≤
        L ^ 2 * ‖Wkp.iteratedGradient 1 v (Φ x)‖ +
        L ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
          ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x‖ := by
    have hrem_x := ae_comp_of_le_abs_det U₀.isOpen hΦ_diff hΦ_inj hΩW_U₀ hΩW_meas hc hΦ_det_ΩW
      hΦ_maps_ΩW hv_hess
    filter_upwards [ae_restrict_mem hΩW_meas, hrem_x] with x hx hrem
    have hxU : x ∈ (U₀ : Set _) := hx.2.1
    rw [hleft hxU] at hrem
    have hDcomp : fderiv ℝ Ψ (Φ x) ∘L fderiv ℝ Φ x = ContinuousLinearMap.id ℝ _ :=
      fderiv_comp_fderiv_of_leftInvOn U₀.isOpen V₀.isOpen hΦcd hΨcd hΦmaps hleft hxU
    have hadj_comp : (fderiv ℝ Φ x).adjoint ∘L (fderiv ℝ Ψ (Φ x)).adjoint =
        ContinuousLinearMap.id ℝ _ := by
      rw [← ContinuousLinearMap.adjoint_comp, hDcomp, ContinuousLinearMap.adjoint_id]
    have hD2u_eq : Wkp.iteratedGradient 1 u x =
        (fderiv ℝ Φ x).adjoint ∘L
          ((fderiv ℝ Ψ (Φ x)).adjoint ∘L Wkp.iteratedGradient 1 u x ∘L fderiv ℝ Ψ (Φ x)) ∘L
          fderiv ℝ Φ x := by
      ext ξ
      have h1 : fderiv ℝ Ψ (Φ x) (fderiv ℝ Φ x ξ) = ξ := by
        simpa using congrArg (fun T : _ →L[ℝ] _ ↦ T ξ) hDcomp
      have h2 : (fderiv ℝ Φ x).adjoint ((fderiv ℝ Ψ (Φ x)).adjoint
          (Wkp.iteratedGradient 1 u x ξ)) = Wkp.iteratedGradient 1 u x ξ := by
        simpa using congrArg (fun T : _ →L[ℝ] _ ↦ T (Wkp.iteratedGradient 1 u x ξ)) hadj_comp
      simp [ContinuousLinearMap.comp_apply, h1, h2]
    let P_x := (fderiv ℝ Ψ (Φ x)).adjoint ∘L Wkp.iteratedGradient 1 u x ∘L fderiv ℝ Ψ (Φ x)
    change ‖Wkp.iteratedGradient 1 v (Φ x) - P_x‖ ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
      ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x‖ at hrem
    have hdiff_eq : Wkp.iteratedGradient 1 u x -
        (fderiv ℝ Φ x).adjoint ∘L Wkp.iteratedGradient 1 v (Φ x) ∘L fderiv ℝ Φ x =
        (fderiv ℝ Φ x).adjoint ∘L (P_x - Wkp.iteratedGradient 1 v (Φ x)) ∘L fderiv ℝ Φ x := by
      conv_lhs => rw [hD2u_eq]
      ext ξ
      simp [P_x, ContinuousLinearMap.comp_apply, map_sub]
    have hΦn : ‖fderiv ℝ Φ x‖ ≤ L := hΦL x hxU
    have hΦan : ‖(fderiv ℝ Φ x).adjoint‖ ≤ L := by rwa [LinearIsometryEquiv.norm_map]
    have hconj_bound : ∀ M : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
        ‖(fderiv ℝ Φ x).adjoint ∘L M ∘L fderiv ℝ Φ x‖ ≤ L ^ 2 * ‖M‖ := fun M ↦ by
      have hL0 : 0 ≤ L := hL.le
      calc _ ≤ ‖(fderiv ℝ Φ x).adjoint‖ * (‖M‖ * ‖fderiv ℝ Φ x‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ L * (‖M‖ * L) := by gcongr
        _ = L ^ 2 * ‖M‖ := by ring
    calc ‖Wkp.iteratedGradient 1 u x‖
        ≤ ‖(fderiv ℝ Φ x).adjoint ∘L Wkp.iteratedGradient 1 v (Φ x) ∘L fderiv ℝ Φ x‖ +
          ‖Wkp.iteratedGradient 1 u x -
            (fderiv ℝ Φ x).adjoint ∘L Wkp.iteratedGradient 1 v (Φ x) ∘L fderiv ℝ Φ x‖ := by
          have := norm_add_le
            ((fderiv ℝ Φ x).adjoint ∘L Wkp.iteratedGradient 1 v (Φ x) ∘L fderiv ℝ Φ x)
            (Wkp.iteratedGradient 1 u x -
              (fderiv ℝ Φ x).adjoint ∘L Wkp.iteratedGradient 1 v (Φ x) ∘L fderiv ℝ Φ x)
          rwa [add_sub_cancel] at this
      _ ≤ L ^ 2 * ‖Wkp.iteratedGradient 1 v (Φ x)‖ +
          L ^ 2 * ‖Wkp.iteratedGradient 1 v (Φ x) - P_x‖ := by
          rw [hdiff_eq]
          refine add_le_add (hconj_bound _) ?_
          rw [norm_sub_rev]
          exact hconj_bound _
      _ ≤ L ^ 2 * ‖Wkp.iteratedGradient 1 v (Φ x)‖ +
          L ^ 2 * (((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
            ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x‖) := by gcongr
      _ = L ^ 2 * ‖Wkp.iteratedGradient 1 v (Φ x)‖ +
          L ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
            ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x‖ := by ring
  let HV_ball : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    (H_V : Set _) ∩ e.symm ⁻¹' ball z₀ (r / 2)
  have hΦ_maps_ball : MapsTo Φ ΩW HV_ball := fun x hx ↦ ⟨hΦ_maps_ΩW hx, hx.2.2⟩
  have hD2v_mem_ball : MemLp (Wkp.iteratedGradient 1 v) p (volume.restrict HV_ball) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hD2v_Φ_mem : MemLp (fun x ↦ Wkp.iteratedGradient 1 v (Φ x)) p (volume.restrict ΩW) :=
    (hD2v_mem_ball.mono_measure
      (Measure.restrict_mono hΦ_maps_ball.image_subset le_rfl)).comp_restrict_of_le_abs_det
      U₀.isOpen hΦ_diff hΦ_inj hΩW_U₀ hΩW_meas hc hΦ_det_ΩW
  have hD2v_Φ_le : lpNorm (fun x ↦ Wkp.iteratedGradient 1 v (Φ x)) p (volume.restrict ΩW) ≤
      J * lpNorm (fun z ↦ ζ z • Wkp.iteratedGradient 1 v₂ z) p (volume.restrict (H_z : Set _)) := by
    have h1 := lpNorm_comp_restrict_le_of_mapsTo (p := p) U₀.isOpen hΦ_diff hΦ_inj hΩW_U₀
      hΩW_meas hc hΦ_det_ΩW hΦ_maps_ball hD2v_mem_ball
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hJ0)
    let Hz_ball : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
      (H_z : Set _) ∩ ball z₀ (r / 2)
    have hHz_ball_pre : Hz_ball = e ⁻¹' HV_ball := by ext z; simp [Hz_ball, HV_ball, hH_z, e]
    have hmp_ball : MeasurePreserving e (volume.restrict Hz_ball) (volume.restrict HV_ball) := by
      rw [hHz_ball_pre]
      exact e.measurePreserving.restrict_preimage
        (H_V.isOpen.inter (isOpen_ball.preimage e.symm.continuous)).measurableSet
    have h2 : lpNorm (Wkp.iteratedGradient 1 v) p (volume.restrict HV_ball) =
        lpNorm (fun z ↦ Wkp.iteratedGradient 1 v (e z)) p (volume.restrict Hz_ball) := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact (congrArg ENNReal.toReal
        (eLpNorm_comp_measurePreserving (f := e) (g := Wkp.iteratedGradient 1 v)
          hD2v_mem_ball.aestronglyMeasurable hmp_ball)).symm
    rw [h2]
    have hζD2_mem : MemLp (fun z ↦ ζ z • Wkp.iteratedGradient 1 v₂ z) p
        (volume.restrict (H_z : Set _)) :=
      (hζ_cd.continuous.memLp_top_of_hasCompactSupport hζ_cpt _).smul (Lp.memLp _)
    have hnorm_ae : ∀ᵐ z ∂volume.restrict Hz_ball,
        ‖Wkp.iteratedGradient 1 v (e z)‖ ≤ ‖ζ z • Wkp.iteratedGradient 1 v₂ z‖ := by
      filter_upwards [ae_restrict_mem (H_z.isOpen.inter isOpen_ball).measurableSet,
        ae_restrict_of_ae_restrict_of_subset inter_subset_left hv₂_hess] with z hz hD2
      have hζ1 : ζ z = 1 := hζ_one (ball_subset_closedBall hz.2)
      rw [hζ1, one_smul, hD2, opNorm_conj_linearIsometryEquiv]
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    refine ENNReal.toReal_mono hζD2_mem.eLpNorm_ne_top ?_
    exact (eLpNorm_mono_ae
      (hD2v_mem_ball.aestronglyMeasurable.comp_measurePreserving hmp_ball) hnorm_ae).trans
      (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl))
  have hgu_ΩW_mem : MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (volume.restrict ΩW) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hD2u_ΩW_mem : MemLp (Wkp.iteratedGradient 1 u) p (volume.restrict ΩW) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have htri := MeasureTheory.Lp.norm_le_add_of_ae_norm_le
    (f := hD2u_ΩW_mem.toLp _) (g := hD2v_Φ_mem.toLp _) (h := hgu_ΩW_mem.toLp _)
    (a := L ^ 2) (b := L ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ)) (by positivity) (by positivity)
    (by
      filter_upwards [hD2u_ΩW_mem.coeFn_toLp, hD2v_Φ_mem.coeFn_toLp, hgu_ΩW_mem.coeFn_toLp,
        hD2u_ae] with x h1 h2 h3 hpt
      rw [h1, h2, h3]; exact hpt)
  rw [Lp.norm_toLp, toReal_eLpNorm, Lp.norm_toLp, toReal_eLpNorm,
    Lp.norm_toLp, toReal_eLpNorm] at htri
  have hgu_le : lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (volume.restrict ΩW) ≤
      ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ :=
    lpNorm_le_norm_of_ae_eq_of_le (Measure.restrict_mono inter_subset_left le_rfl) EventuallyEq.rfl
  calc lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ΩW)
      ≤ L ^ 2 * lpNorm (fun x ↦ Wkp.iteratedGradient 1 v (Φ x)) p (volume.restrict ΩW) +
        L ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
          lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (volume.restrict ΩW) := htri
    _ ≤ L ^ 2 * (J * lpNorm (fun z ↦ ζ z • Wkp.iteratedGradient 1 v₂ z) p
          (volume.restrict (H_z : Set _))) +
        L ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
          ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ := by gcongr

/-- Cutoff `W^{1,p}_0` compatibility in flattened `H_z` coordinates via `C^{1,1}` pullback and
`splitFirstIsometry m`. -/
theorem flat_pullback_cutoff_w1p0 {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {Omega U₀ V₀ H_V : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {H_z V_z : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))}
    (hH_V : (H_V : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y 0} ∩ (V₀ : Set _))
    (hH_z : (H_z : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) =
      (splitFirstIsometry m) ⁻¹' (H_V : Set _))
    (hV_z : (V_z : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) =
      (splitFirstIsometry m) ⁻¹' (V₀ : Set _))
    {Φ Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))} {L c : ℝ}
    (hc : 0 < c) (hΦmaps : MapsTo Φ U₀ V₀) (hΨmaps : MapsTo Ψ V₀ U₀) (hright : RightInvOn Ψ Φ V₀)
    (hΦcd : ContDiffOn ℝ 1 Φ U₀) (hΨcd : ContDiffOn ℝ 1 Ψ V₀)
    (hΨL : ∀ y ∈ (V₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))), ‖fderiv ℝ Ψ y‖ ≤ L)
    (hΨdet : ∀ y ∈ (V₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))), c ≤ |(fderiv ℝ Ψ y).det|)
    (hflat : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))) ↔ 0 < Φ x 0)
    {ζ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ) (hζ_Vz : tsupport ζ ⊆ (V_z : Set _))
    {u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Omega p 2}
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    {v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) H_V p 2}
    (hv_val : (Wkp.value 2 v : _ → ℝ) =ᵐ[volume.restrict H_V] fun y ↦ Wkp.value 2 u (Ψ y))
    {v₂ : Wkp (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) H_z p 2}
    (hv₂_val : (Wkp.value 2 v₂ : _ → ℝ) =ᵐ[volume.restrict H_z]
      fun z ↦ Wkp.value 2 v (splitFirstIsometry m z)) :
    ∃ w : W1p0 volume H_z p,
      W1p.value (w : W1p volume H_z p) =ᵐ[volume.restrict (H_z : Set _)]
        fun z ↦ ζ z * Wkp.value 2 v₂ z := by
  let e := splitFirstIsometry m
  let ζ_y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ ζ (e.symm y)
  have hζy_cd : ContDiff ℝ ∞ ζ_y := hζ_cd.comp e.symm.toContinuousLinearEquiv.contDiff
  have hζy_cpt : HasCompactSupport ζ_y := hζ_cpt.comp_homeomorph e.symm.toHomeomorph
  have hζy_V₀ : tsupport ζ_y ⊆ (V₀ : Set _) := by
    intro y hy
    have h1 : e.symm y ∈ tsupport ζ := by
      have hts_eq : tsupport ζ_y = e.symm ⁻¹' tsupport ζ :=
        tsupport_comp_eq_preimage ζ e.symm.toHomeomorph
      rwa [hts_eq] at hy
    have h2 : e.symm y ∈ (V_z : Set _) := hζ_Vz h1
    rw [hV_z, mem_preimage, e.apply_symm_apply] at h2
    exact h2
  obtain ⟨w₁, hw₁_val⟩ := exists_w1p0_c11_pullback_mul (Nat.succ_pos m) hp_top hH_V hc hΦmaps
    hΨmaps hright hΦcd hΨcd hΨL hΨdet hflat hu0 hv_val hζy_cd hζy_cpt hζy_V₀
  have hw₂_mem : W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hH_z (w₁ : W1p volume H_V p) ∈
      w1p0Submodule volume H_z p :=
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule e.toAffineIsometryEquiv hH_z w₁.property
  have hmp_e : MeasurePreserving e (volume.restrict (H_z : Set _))
      (volume.restrict (H_V : Set _)) := by
    rw [hH_z]
    exact e.measurePreserving.restrict_preimage H_V.isOpen.measurableSet
  refine ⟨⟨_, hw₂_mem⟩, ?_⟩
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hH_z
      (w₁ : W1p volume H_V p),
    hmp_e.quasiMeasurePreserving.ae hw₁_val, hv₂_val] with z h1 h2 h3
  rw [h1]
  change W1p.value (w₁ : W1p volume H_V p) (e z) = _
  rw [h2, h3]
  change ζ (e.symm (e z)) * Wkp.value 2 v (e z) = ζ z * Wkp.value 2 v (e z)
  rw [e.symm_apply_apply]

/-- `Lᵖ(H_z)` value and gradient bounds for the flattened `W^{2,p}` pullback `v₂`. -/
theorem flat_pullback_norm_bounds {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Omega U₀ V₀ H_V : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {H_z : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))}
    (hH_V : (H_V : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y 0} ∩ (V₀ : Set _))
    (hH_z : (H_z : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) =
      (splitFirstIsometry m) ⁻¹' (H_V : Set _))
    {Φ Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))} {L c : ℝ}
    (hL : 0 < L) (hc : 0 < c)
    (hΨmaps : MapsTo Ψ V₀ U₀) (hright : RightInvOn Ψ Φ V₀) (hΨcd : ContDiffOn ℝ 1 Ψ V₀)
    (hΨL : ∀ y ∈ (V₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))), ‖fderiv ℝ Ψ y‖ ≤ L)
    (hΨdet : ∀ y ∈ (V₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))), c ≤ |(fderiv ℝ Ψ y).det|)
    (hflat : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))) ↔ 0 < Φ x 0)
    {u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Omega p 2}
    {v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) H_V p 2}
    (hv_val : (Wkp.value 2 v : _ → ℝ) =ᵐ[volume.restrict H_V] fun y ↦ Wkp.value 2 u (Ψ y))
    (hv_grad : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) =ᵐ[volume.restrict H_V] fun y ↦
      (fderiv ℝ Ψ y).adjoint (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)))
    {v₂ : Wkp (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) H_z p 2}
    (hv₂_val : (Wkp.value 2 v₂ : _ → ℝ) =ᵐ[volume.restrict H_z]
      fun z ↦ Wkp.value 2 v (splitFirstIsometry m z))
    (hv₂_grad : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v₂) =ᵐ[volume.restrict H_z] fun z ↦
      (splitFirstIsometry m).symm
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) (splitFirstIsometry m z))) :
    ‖Wkp.value 2 v₂‖ ≤ ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal).toReal * ‖Wkp.value 2 u‖ ∧
    ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v₂)‖ ≤
      ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal).toReal * L *
        ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ := by
  let e := splitFirstIsometry m
  let J := ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal).toReal
  have hmp_e : MeasurePreserving e (volume.restrict (H_z : Set _))
      (volume.restrict (H_V : Set _)) := by
    rw [hH_z]
    exact e.measurePreserving.restrict_preimage H_V.isOpen.measurableSet
  have hHV_V₀ : (H_V : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ (V₀ : Set _) :=
    fun y hy ↦ (hH_V ▸ hy).2
  have hΨ_maps_HV : MapsTo Ψ (H_V : Set _) (Omega : Set _) := by
    intro y hy
    rw [hH_V] at hy
    exact (hflat _ (hΨmaps hy.2)).2 (by rw [hright hy.2]; exact hy.1)
  have hΨ_inj : InjOn Ψ (H_V : Set _) := hright.injOn.mono hHV_V₀
  have hΨ_diff : DifferentiableOn ℝ Ψ V₀ := hΨcd.differentiableOn one_ne_zero
  have hΨ_det_HV : ∀ y ∈ (H_V : Set _), c ≤ |(fderiv ℝ Ψ y).det| :=
    fun y hy ↦ hΨdet y (hHV_V₀ hy)
  obtain ⟨_, hu_lp_Hz⟩ := memLp_and_lpNorm_comp_psi_e_le hH_z hc hHV_V₀ hΨ_maps_HV
    hΨ_inj hΨ_diff hΨ_det_HV (Wkp.value 2 u)
  obtain ⟨hgu_mem_Hz, hgu_lp_Hz⟩ := memLp_and_lpNorm_comp_psi_e_le hH_z hc hHV_V₀ hΨ_maps_HV
    hΨ_inj hΨ_diff hΨ_det_HV (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))
  refine ⟨?_, ?_⟩
  · have hval_ae : (Wkp.value 2 v₂ : _ → ℝ) =ᵐ[volume.restrict (H_z : Set _)]
        fun z ↦ Wkp.value 2 u (Ψ (e z)) :=
      hv₂_val.trans (hmp_e.quasiMeasurePreserving.ae hv_val)
    rw [Lp.norm_eq_lpNorm_of_ae_eq hval_ae]
    exact hu_lp_Hz
  · have hle : lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v₂)) p
        (volume.restrict (H_z : Set _)) ≤
        L * lpNorm (fun z ↦ Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ (e z))) p
          (volume.restrict (H_z : Set _)) := by
      refine lpNorm_le_mul_lpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) hgu_mem_Hz ?_
      filter_upwards [ae_restrict_mem H_z.isOpen.measurableSet, hv₂_grad,
        hmp_e.quasiMeasurePreserving.ae hv_grad] with z hz hg1 hg2
      have hez_V₀ : e z ∈ (V₀ : Set _) := hHV_V₀ (by rwa [hH_z] at hz)
      rw [hg1, hg2, e.symm.norm_map]
      calc ‖(fderiv ℝ Ψ (e z)).adjoint (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ (e z)))‖
          ≤ ‖(fderiv ℝ Ψ (e z)).adjoint‖ *
              ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ (e z))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ Ψ (e z)‖ *
              ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ (e z))‖ := by
            rw [LinearIsometryEquiv.norm_map]
        _ ≤ L * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ (e z))‖ :=
            mul_le_mul_of_nonneg_right (hΨL _ hez_V₀) (norm_nonneg _)
    rw [Lp.norm_def, toReal_eLpNorm]
    calc _ ≤ L * (J * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖) :=
          hle.trans (mul_le_mul_of_nonneg_left hgu_lp_Hz hL.le)
      _ = J * L * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ := by ring

end PulledBackOp

/-! ### Local boundary Calderón–Zygmund Hessian estimate -/

section LocalHessian

private lemma local_hessian_const_nonneg {L J C_cz lam₀ N Lam K₃ K₄ M₁ M₂ β γ : ℝ}
    (hL : 0 ≤ L) (hJ : 0 ≤ J) (hC : 0 ≤ C_cz) (hlam : 0 < lam₀) (hN : 0 ≤ N)
    (hLam : 0 ≤ Lam) (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    0 ≤ L ^ 2 * J * ((C_cz / lam₀) * J * (1 + (β + K₄ * (L ^ 2 * Lam)) + γ) +
      (C_cz / lam₀ * N * (L ^ 2 * Lam) + 1) * (2 * M₁ * (J * L) + M₂ * J)) + L ^ 2 * K₃ := by
  positivity

/-- Pure real algebraic combination of the local half-space Calderón–Zygmund estimate, pulled-back
RHS bound, pullback norm bounds, and chart inversion bound. -/
private lemma local_hessian_combine_real
    {D2u_W ζD2 g_n ζg v2_n gv2_n f_n gu_n u_n L J C_cz lam₀ N Lam K₃ K₄ M₁ M₂ β γ : ℝ}
    (hL : 0 ≤ L) (hJ : 0 ≤ J) (hC : 0 ≤ C_cz) (hlam : 0 < lam₀) (hN : 0 ≤ N)
    (hLam : 0 ≤ Lam) (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hf : 0 ≤ f_n) (hgu : 0 ≤ gu_n) (hu : 0 ≤ u_n)
    (hζg : ζg ≤ g_n)
    (hg : g_n ≤ J * (f_n + (β + K₄ * (L ^ 2 * Lam)) * gu_n + γ * u_n))
    (hv2 : v2_n ≤ J * u_n) (hgv2 : gv2_n ≤ J * L * gu_n)
    (hcz : ζD2 ≤ C_cz / lam₀ * ζg +
      (C_cz / lam₀ * N * (L ^ 2 * Lam) + 1) * (2 * M₁ * gv2_n + M₂ * v2_n))
    (hpull : D2u_W ≤ L ^ 2 * (J * ζD2) + L ^ 2 * K₃ * gu_n) :
    D2u_W ≤ (L ^ 2 * J * ((C_cz / lam₀) * J * (1 + (β + K₄ * (L ^ 2 * Lam)) + γ) +
        (C_cz / lam₀ * N * (L ^ 2 * Lam) + 1) * (2 * M₁ * (J * L) + M₂ * J)) + L ^ 2 * K₃) *
      (f_n + gu_n + u_n) := by
  let S := f_n + gu_n + u_n
  have hfS : f_n ≤ S := by linarith
  have hguS : gu_n ≤ S := by linarith
  have huS : u_n ≤ S := by linarith
  have hCg0 : 0 ≤ β + K₄ * (L ^ 2 * Lam) := by positivity
  have hζgS : ζg ≤ J * (1 + (β + K₄ * (L ^ 2 * Lam)) + γ) * S := by
    calc ζg ≤ g_n := hζg
      _ ≤ J * (f_n + (β + K₄ * (L ^ 2 * Lam)) * gu_n + γ * u_n) := hg
      _ ≤ J * (S + (β + K₄ * (L ^ 2 * Lam)) * S + γ * S) := by gcongr
      _ = J * (1 + (β + K₄ * (L ^ 2 * Lam)) + γ) * S := by ring
  have hζD2S : ζD2 ≤ ((C_cz / lam₀) * J * (1 + (β + K₄ * (L ^ 2 * Lam)) + γ) +
      (C_cz / lam₀ * N * (L ^ 2 * Lam) + 1) * (2 * M₁ * (J * L) + M₂ * J)) * S := by
    calc ζD2 ≤ C_cz / lam₀ * ζg +
          (C_cz / lam₀ * N * (L ^ 2 * Lam) + 1) * (2 * M₁ * gv2_n + M₂ * v2_n) := hcz
      _ ≤ C_cz / lam₀ * (J * (1 + (β + K₄ * (L ^ 2 * Lam)) + γ) * S) +
          (C_cz / lam₀ * N * (L ^ 2 * Lam) + 1) *
            (2 * M₁ * (J * L * S) + M₂ * (J * S)) := by
          gcongr
          · exact hgv2.trans (mul_le_mul_of_nonneg_left hguS (by positivity))
          · exact hv2.trans (mul_le_mul_of_nonneg_left huS hJ)
      _ = _ := by ring
  calc D2u_W ≤ L ^ 2 * (J * ζD2) + L ^ 2 * K₃ * gu_n := hpull
    _ ≤ L ^ 2 * (J * (((C_cz / lam₀) * J * (1 + (β + K₄ * (L ^ 2 * Lam)) + γ) +
          (C_cz / lam₀ * N * (L ^ 2 * Lam) + 1) * (2 * M₁ * (J * L) + M₂ * J)) * S)) +
        L ^ 2 * K₃ * S := by gcongr
    _ = _ := by ring

/-- **Local boundary Calderón–Zygmund Hessian estimate.** Near every boundary point
`x₀ ∈ frontier Ω` of a `C^{1,1}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), there exist an open neighborhood
`W ∋ x₀` and a constant `C ≥ 0` (independent of `b, c, u, f`) such that every `u ∈ W^{2,p}(Ω)`
with `Wkp.firstOrder 1 u ∈ W^{1,p}_0(Ω)` solving `strongNonDivergenceOp a b c u = f` a.e.
satisfies `‖D²u‖_{Lᵖ(Ω ∩ W)} ≤ C (‖f‖ + ‖∇u‖ + ‖u‖)`. -/
theorem exists_local_boundary_hessian_estimate
    {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (C : ℝ), IsOpen W ∧ x₀ ∈ W ∧ 0 ≤ C ∧
      ∀ {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c : EuclideanSpace ℝ (Fin n) → ℝ}
        (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)),
        (∀ᵐ x ∂(volume.restrict (Omega : Set _)), ‖b x‖ ≤ β) →
        (∀ᵐ x ∂(volume.restrict (Omega : Set _)), |c x| ≤ γ) →
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        strongNonDivergenceOp a b c u =ᵐ[volume.restrict Omega] f →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set _) ∩ W)) ≤
          C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hlam : 0 < lam := (uniformlyEllipticOn_iff.1 ha_ell).1
  have hLam : 0 ≤ Lam := hlam.le.trans (uniformlyEllipticOn_iff.1 ha_ell).2.1
  obtain ⟨U₀, V₀, Φ, Ψ, K, L, c, hx₀U, hΦx₀V, hL, hc, hΦmaps, hΨmaps, hleft, hright,
    hΦcd, hΨcd, hΦlip, hΨlip, hΦL, hΨL, hΦdet, hΨdet, hflat⟩ :=
    exists_c11_chart_bounds hn hΩ hx₀
  let e := splitFirstIsometry m
  let z₀ := e.symm (Φ x₀)
  let H_V : Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨{y | 0 < y 0} ∩ (V₀ : Set _),
      (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter V₀.isOpen⟩
  have hH_V : (H_V : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y 0} ∩ (V₀ : Set _) := rfl
  let V_z : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
    ⟨e ⁻¹' (V₀ : Set _), V₀.isOpen.preimage e.continuous⟩
  have hV_z : (V_z : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) = e ⁻¹' (V₀ : Set _) := rfl
  let H_z : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
    ⟨e ⁻¹' (H_V : Set _), H_V.isOpen.preimage e.continuous⟩
  have hH_z : (H_z : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) = e ⁻¹' (H_V : Set _) := rfl
  have hHz_eq : (H_z : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ∩ (V_z : Set _) =
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin m)) 0 :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ∩ (V_z : Set _) := by
    ext z
    simp only [mem_inter_iff, hH_z, hV_z, mem_preimage, hH_V, mem_ofPred_eq,
      coe_normalHalfSpace]
    rw [splitFirstIsometry_apply_zero]
    tauto
  let A_z := pulledBackCoeff Φ Ψ a
  obtain ⟨hA_meas, hA₀_ell, hA_bound, hA_cont⟩ :=
    pulledBackCoeff_props hH_V hH_z hV_z hx₀ hx₀U hΦx₀V hL hΨmaps hleft hright hΦcd hΨcd
      hΦL hΨL hflat ha_cont ha_ell
  obtain ⟨C_cz, δ, hδ, hloc⟩ :=
    exists_lpNorm_smul_iteratedGradient_le_of_traceCLM_comp_eq_of_norm_sub_le_of_normalHalfSpace
      (E := EuclideanSpace ℝ (Fin m)) (p := p) hp hp_top
  let lam₀ := lam / L ^ 2
  have hlam₀ : 0 < lam₀ := div_pos hlam (sq_pos_of_pos hL)
  have hz₀_Vz : z₀ ∈ (V_z : Set _) := by
    rw [hV_z, mem_preimage, e.apply_symm_apply]; exact hΦx₀V
  obtain ⟨r_V, hr_V, hball_V⟩ := Metric.isOpen_iff.1 V_z.isOpen z₀ hz₀_Vz
  obtain ⟨ρ, hρ, hosc⟩ := Metric.continuousWithinAt_iff.1 hA_cont (δ * lam₀) (mul_pos hδ hlam₀)
  let r := min (r_V / 2) (ρ / 2)
  have hr : 0 < r := lt_min (half_pos hr_V) (half_pos hρ)
  have hcb_Vz : closedBall z₀ r ⊆ (V_z : Set _) :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr_V))).trans hball_V
  have hcb_osc : ∀ z ∈ (H_z : Set _), z ∈ closedBall z₀ r → ‖A_z z - A_z z₀‖ ≤ δ * lam₀ := by
    intro z hz hzr
    have hdist : dist z z₀ < ρ :=
      (mem_closedBall.1 hzr).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ))
    exact (dist_eq_norm (A_z z) (A_z z₀) ▸ hosc (mem_insert_of_mem z₀ hz) hdist).le
  obtain ⟨c_cut, hc_cut, hcut⟩ :=
    exists_forall_contDiff_cutoff_closedBall (E := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
  obtain ⟨ζ, hζ_cd, hζ_range, hζ_one, hζ_ts, hζ_g, hζ_h⟩ :=
    hcut z₀ (half_pos hr).le (half_lt_self hr)
  have hζ_cpt : HasCompactSupport ζ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ r)
      ((subset_tsupport ζ).trans hζ_ts)
  have hζ_Vz : tsupport ζ ⊆ (V_z : Set _) := hζ_ts.trans hcb_Vz
  let M₁ := c_cut / (r - r / 2)
  let M₂ := c_cut / (r - r / 2) ^ 2
  have hM₁0 : 0 ≤ M₁ := div_nonneg hc_cut (by linarith)
  have hM₂0 : 0 ≤ M₂ := div_nonneg hc_cut (sq_nonneg _)
  let W : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    (U₀ : Set _) ∩ Φ ⁻¹' (e.symm ⁻¹' ball z₀ (r / 2))
  have hWo : IsOpen W :=
    hΦcd.continuousOn.isOpen_inter_preimage U₀.isOpen (isOpen_ball.preimage e.symm.continuous)
  have hx₀W : x₀ ∈ W := ⟨hx₀U, by
    rw [mem_preimage, mem_preimage]
    exact mem_ball_self (half_pos hr)⟩
  let J := ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal).toReal
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  let K₃ : ℝ := ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ)
  let K₄ : ℝ := ((m + 1 : ℕ) : ℝ) ^ 4 * (K : ℝ)
  let N : ℝ := (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) : ℝ)
  have hK₃0 : 0 ≤ K₃ := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) K.coe_nonneg
  have hK₄0 : 0 ≤ K₄ := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) K.coe_nonneg
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  let C_tot := L ^ 2 * J * (((C_cz : ℝ) / lam₀) * J * (1 + (β + K₄ * (L ^ 2 * Lam)) + γ) +
    ((C_cz : ℝ) / lam₀ * N * (L ^ 2 * Lam) + 1) * (2 * M₁ * (J * L) + M₂ * J)) + L ^ 2 * K₃
  have hC_tot0 : 0 ≤ C_tot := local_hessian_const_nonneg hL.le hJ0 C_cz.coe_nonneg hlam₀ hN0
    hLam hK₃0 hK₄0 hM₁0 hM₂0 hβ hγ
  refine ⟨W, C_tot, hWo, hx₀W, hC_tot0, fun {b c₀} u f hbβ hcγ hu0 heq ↦ ?_⟩
  rcases exists_wkp_two_c11_pullback (Nat.succ_pos m) hp_top hH_V hc hΨmaps hright hΨcd hΨlip hΨL
      hΨdet hflat u with
    ⟨v, hv_val, hv_grad, hv_hess⟩
  rcases exists_wkp_two_comp_linearIsometryEquiv (splitFirstIsometry m) hH_z v with
    ⟨v₂, _, hv₂_val, hv₂_grad, hv₂_hess⟩
  have hv₂_w1p0 := flat_pullback_cutoff_w1p0 hp_top hH_V hH_z hV_z hc hΦmaps hΨmaps hright hΦcd
    hΨcd hΨL hΨdet hflat hζ_cd hζ_cpt hζ_Vz hu0 hv_val hv₂_val
  rcases flat_pullback_norm_bounds hH_V hH_z hL hc hΨmaps hright hΨcd hΨL hΨdet hflat hv_val
      hv_grad hv₂_val hv₂_grad with
    ⟨hv₂_norm, hgrad_v₂_norm⟩
  rcases local_boundary_hessian_rhs_bound hH_V hH_z hL hc hΦmaps hΨmaps
      hleft hright hΦcd hΨcd hΦL hΨdet hflat ha_ell hβ hγ hbβ hcγ u f heq v hv_hess v₂ hv₂_hess
      hA_meas with
    ⟨g, hg_eq, hg_norm⟩
  have hcz := hloc 0 hlam₀ hA₀_ell hHz_eq hζ_cd hζ_cpt hζ_Vz hζ_g hζ_h hA_meas le_rfl
    (by
      filter_upwards [ae_restrict_mem H_z.isOpen.measurableSet] with z hz hzt
      exact hcb_osc z hz (hζ_ts hzt))
    (mul_nonneg (sq_nonneg L) hLam)
    (by
      filter_upwards [ae_restrict_mem H_z.isOpen.measurableSet] with z hz _
      exact hA_bound z hz)
    v₂ g hv₂_w1p0 hg_eq
  have hζ_abs : ∀ z, |ζ z| ≤ 1 := fun z ↦ by
    have hr := hζ_range (mem_range_self z)
    rw [abs_of_nonneg hr.1]; exact hr.2
  have hζg_le : lpNorm (fun z ↦ ζ z * g z) p (volume.restrict (H_z : Set _)) ≤ ‖g‖ := by
    have hm : AEStronglyMeasurable (fun z ↦ ζ z * g z) (volume.restrict (H_z : Set _)) :=
      hζ_cd.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
    have h1 : lpNorm (fun z ↦ ζ z * g z) p (volume.restrict (H_z : Set _)) ≤
        1 * lpNorm g p (volume.restrict (H_z : Set _)) := by
      refine lpNorm_le_mul_lpNorm_of_ae_le_mul hm (Lp.memLp g) ?_
      filter_upwards with z
      rw [norm_mul, Real.norm_eq_abs, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hζ_abs z)
    have hg_norm_eq : lpNorm g p (volume.restrict (H_z : Set _)) = ‖g‖ := by
      rw [Lp.norm_def, toReal_eLpNorm]
    rwa [one_mul, hg_norm_eq] at h1
  have hpull := local_boundary_hessian_pullback_bound hH_V hH_z hL hc hΦmaps hleft hΦcd hΨcd hΦL
    hΦdet hflat hζ_cd hζ_cpt hζ_one u v hv_hess v₂ hv₂_hess
  rw [mul_assoc (L ^ 2) (((m + 1 : ℕ) : ℝ) ^ 3) (K : ℝ)] at hpull
  exact local_hessian_combine_real hL.le hJ0 C_cz.coe_nonneg hlam₀ hN0 hLam hK₃0 hK₄0 hM₁0 hM₂0
    hβ hγ (norm_nonneg f) (norm_nonneg _) (norm_nonneg _) hζg_le hg_norm hv₂_norm hgrad_v₂_norm
    hcz hpull

end LocalHessian

end TauCeti.PDE
