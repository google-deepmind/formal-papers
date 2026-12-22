module

public import PaperLib.Analysis.EllipticPDE.DirichletLocal

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Trace.OddReflection
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.Analysis.Sobolev.Wkp.Leibniz

/-!
# Local Boundary Calderón–Zygmund `W^{2,p}` Regularity Bootstrap on `C^{1,1}` Charts

This module proves the local boundary one-step regularity bootstrap
`TauCeti.PDE.DirichletW2p.exists_boundary_bootstrap_step` around a boundary point
`x₀ ∈ frontier Ω` by flattening the boundary with a `C^{1,1}` chart, localizing with a smooth
cutoff into a half-space `W^{2,p}(H⁺) ∩ W^{1,p}_0(H⁺)` problem, upgrading via a Neumann series
for the constant-coefficient half-space resolvent, and pulling back along the `C^{1,1}` chart.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace Filter InnerProductSpace
open scoped ENNReal NNReal Real RealInnerProductSpace Gradient ContDiff

namespace TauCeti.PDE.DirichletW2p

/-! ### Local `C^{1,1}`-flattened half-space one-step bootstrap -/

section BoundaryBootstrap

/-- Forward zero-trace localization across a `C^{1,1}` chart without composing smooth cutoffs with
`C^{1,1}` maps: if `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` and `v = u ∘ Ψ` on `H⁺ ∩ V`, then for any
smooth cutoff `φ` supported in `V`, the zero-extension of `φ v` lies in
`W^{2,p}(H⁺) ∩ W^{1,p}_0(H⁺)`. -/
private lemma exists_flat_cutoff_zeroTrace {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ch : C11Chart hn Omega x₀) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice p 2)
    (hv : (Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.flatSlice]
      fun y ↦ Wkp.value 2 u (ch.Ψ y))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cpt : HasCompactSupport φ)
    (hφ_supp : tsupport φ ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) (upperHalfSpace hn) p 2,
      Wkp.firstOrder 1 w ∈ w1p0Submodule volume (upperHalfSpace hn) p ∧
      (Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (upperHalfSpace hn)]
        (ch.flatSlice : Set _).indicator (fun y ↦ φ y * Wkp.value 2 v y) := by
  obtain ⟨v_loc, hv_loc⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hφ_cd hφ_cpt v
  have hKV : (upperHalfSpace hn : Set _) ∩ tsupport φ ⊆ (ch.flatSlice : Set _) :=
    fun y hy ↦ ⟨hy.1, hφ_supp hy.2⟩
  obtain ⟨w, hw_ind⟩ := Wkp.exists_value_ae_eq_indicator_of_isClosed (V := upperHalfSpace hn)
    (isClosed_tsupport φ) hKV 2 v_loc (by
      filter_upwards [hv_loc] with y hy hyK
      rw [hy, image_eq_zero_of_notMem_tsupport hyK, zero_mul])
  have hw_val : (Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (upperHalfSpace hn)]
        (ch.flatSlice : Set _).indicator (fun y ↦ φ y * Wkp.value 2 v y) := by
    filter_upwards [hw_ind,
      ae_restrict_of_ae ((ae_restrict_iff' ch.flatSlice.isOpen.measurableSet).1 hv_loc)]
      with y h1 h2
    rw [h1]
    by_cases hy : y ∈ (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [indicator_of_mem hy, h2 hy]
    · simp only [indicator_of_notMem hy]
  have hK : IsCompact (ch.Ψ '' tsupport φ) :=
    hφ_cpt.isCompact.image_of_continuousOn (ch.contDiffOn_Ψ.continuousOn.mono hφ_supp)
  have hKU : ch.Ψ '' tsupport φ ⊆ (ch.U : Set (EuclideanSpace ℝ (Fin n))) :=
    (ch.mapsTo_Ψ.mono_left hφ_supp).image_subset
  have hdom : ch.domainSlice ≤ Omega := inf_le_left
  have hflat : ch.flatSlice ≤ upperHalfSpace hn := inf_le_left
  obtain ⟨θ, Mθ, hθ_cd, -, hθ_one, hθ_cpt, hθ_supp, hMθ, hθM, hgθM⟩ :=
    hK.exists_contDiff_cutoff_with_bounds ch.U.isOpen hKU
  let uθ : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p :=
    W1p.contDiffSMul θ hθ_cd hMθ (fun x _ ↦ hθM x) (fun x _ ↦ hgθM x) (Wkp.firstOrder 1 u)
  have huθ0 : uθ ∈ w1p0Submodule volume Omega p :=
    W1p.contDiffSMul_mem_w1p0Submodule hθ_cd hMθ (fun x _ ↦ hθM x) (fun x _ ↦ hgθM x) hu0
  have huθ_dom0 : W1p.restrictL hdom uθ ∈ w1p0Submodule volume ch.domainSlice p :=
    W1p.restrictL_mem_w1p0Submodule_of_isCompact hθ_cpt.isCompact hθ_supp huθ0 (by
      filter_upwards [W1p.value_contDiffSMul_ae hθ_cd hMθ (fun x _ ↦ hθM x) (fun x _ ↦ hgθM x)
        (Wkp.firstOrder 1 u)] with x hx hxK
      rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_smul])
  have hΨ_diff : DifferentiableOn ℝ ch.Ψ ch.flatSlice :=
    (ch.contDiffOn_Ψ.mono inf_le_right).differentiableOn one_ne_zero
  have hΨ_inj : InjOn ch.Ψ ch.flatSlice := ch.injOn_Ψ.mono inf_le_right
  have hΨ_L : ∀ y ∈ (ch.flatSlice : Set _), ‖fderiv ℝ ch.Ψ y‖ ≤ ch.L :=
    fun y hy ↦ ch.norm_fderiv_Ψ_le y hy.2
  have hΨ_det : ∀ y ∈ (ch.flatSlice : Set _), ch.c ≤ |(fderiv ℝ ch.Ψ y).det| :=
    fun y hy ↦ ch.le_abs_det_Ψ y hy.2
  let vθ : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice p :=
    W1p.compL ch.Ψ hp_top hΨ_diff hΨ_inj ch.mapsTo_Ψ_slice hΨ_L ch.c_pos hΨ_det
      (W1p.restrictL hdom uθ)
  have hvθ0 : vθ ∈ w1p0Submodule volume ch.flatSlice p :=
    W1p.compL_mem_w1p0Submodule_of_leftInvOn ch.Ψ hp_top hΨ_diff hΨ_inj ch.mapsTo_Ψ_slice
      hΨ_L ch.c_pos hΨ_det (ch.contDiffOn_Φ.continuousOn.mono inf_le_right)
      ch.mapsTo_Φ_slice (ch.rightInvOn.mono inf_le_right) huθ_dom0
  obtain ⟨Mφ, hMφ, hφM, hgφM⟩ := (hφ_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hφ_cpt
  let vφ : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice p :=
    W1p.contDiffSMul φ hφ_cd hMφ (fun y _ ↦ hφM y) (fun y _ ↦ hgφM y) vθ
  have hvφ0 : vφ ∈ w1p0Submodule volume ch.flatSlice p :=
    W1p.contDiffSMul_mem_w1p0Submodule hφ_cd hMφ (fun y _ ↦ hφM y) (fun y _ ↦ hgφM y) hvθ0
  let w_ext := W1p0.extendByZeroL hflat ⟨vφ, hvφ0⟩
  have hmapΨ : (volume.restrict (ch.flatSlice : Set _)).map ch.Ψ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.domainSlice : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume ch.flatSlice.isOpen
      hΨ_diff hΨ_inj ch.mapsTo_Ψ_slice ch.c_pos hΨ_det
  have haeΨ : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ x ∂volume.restrict ch.domainSlice, P x) →
        ∀ᵐ y ∂volume.restrict ch.flatSlice, P (ch.Ψ y) :=
    fun hP ↦ ae_comp_of_map_absolutelyContinuous
      (hΨ_diff.continuousOn.aemeasurable ch.flatSlice.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul hmapΨ) hP
  have hvφ_ae : (W1p.value vφ : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict ch.flatSlice] fun y ↦ φ y * Wkp.value 2 v y := by
    have huθ_dom_ae : (W1p.value (W1p.restrictL hdom uθ) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict ch.domainSlice] fun x ↦ θ x * Wkp.value 2 u x := by
      filter_upwards [W1p.value_restrictL_ae hdom uθ,
        ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hdom)
          (W1p.value_contDiffSMul_ae hθ_cd hMθ (fun x _ ↦ hθM x) (fun x _ ↦ hgθM x)
            (Wkp.firstOrder 1 u))] with x h1 h2
      rw [h1, h2, smul_eq_mul, Wkp.value_firstOrder]
    filter_upwards [W1p.value_contDiffSMul_ae hφ_cd hMφ (fun y _ ↦ hφM y) (fun y _ ↦ hgφM y) vθ,
      W1p.value_compL_ae ch.Ψ hp_top hΨ_diff hΨ_inj ch.mapsTo_Ψ_slice hΨ_L ch.c_pos hΨ_det
        (W1p.restrictL hdom uθ),
      haeΨ huθ_dom_ae, hv] with y h1 h2 h3 h4
    rw [h1, smul_eq_mul]
    dsimp only [vθ]
    rw [h2, h3, h4]
    by_cases hyφ : y ∈ tsupport φ
    · have hθ1 : θ (ch.Ψ y) = 1 := interior_subset (hθ_one ⟨y, hyφ, rfl⟩)
      rw [hθ1, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hyφ]
  have hw_eq : Wkp.firstOrder 1 w = (w_ext : W1p volume (upperHalfSpace hn) p) := by
    refine W1p.ext_value (Lp.ext ?_)
    rw [Wkp.value_firstOrder, W1p0.value_extendByZeroL]
    filter_upwards [hw_val,
      coeFn_extendByZeroLpₗᵢ ℝ ch.flatSlice.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hflat) (W1p.value vφ),
      ae_restrict_of_ae ((ae_restrict_iff' ch.flatSlice.isOpen.measurableSet).1 hvφ_ae)]
      with y h1 h2 h3
    rw [h1, h2]
    by_cases hy : y ∈ (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [indicator_of_mem hy, h3 hy]
    · simp only [indicator_of_notMem hy]
  exact ⟨w, hw_eq ▸ w_ext.property, hw_val⟩

/-- Subcritical `Lˢ` gain for a zero-trace `W^{2,p}(H⁺)` function on `H⁺ ∩ ball y₀ r`, obtained by
odd reflection across the boundary hyperplane `{y₀ = 0}`. -/
private lemma memLp_value_and_gradient_upperHalfSpace_subcritical {n : ℕ} {hn : 0 < n} {p s : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))]
    (hps : p ≤ s) (hgap : (p : ℝ)⁻¹ - (s : ℝ)⁻¹ < (n : ℝ)⁻¹)
    {y₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) (upperHalfSpace hn) (p : ℝ≥0∞) 2)
    (hv0 : Wkp.firstOrder 1 v ∈ w1p0Submodule volume (upperHalfSpace hn) (p : ℝ≥0∞)) :
    MemLp (Wkp.value 2 v) (s : ℝ≥0∞) (volume.restrict ((upperHalfSpace hn : Set _) ∩ ball y₀ r)) ∧
      MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)) (s : ℝ≥0∞)
        (volume.restrict ((upperHalfSpace hn : Set _) ∩ ball y₀ r)) := by
  let e := splitFirstEquiv hn
  let H : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) := normalHalfSpace 0
  have hHV : (H : Set _) = e.symm ⁻¹' (upperHalfSpace hn : Set _) := by
    ext z
    rw [mem_preimage, preimage_normalHalfSpace_splitFirstEquiv hn, mem_preimage, e.apply_symm_apply]
  let vH := wkp2CompLinearIsometry e.symm hHV v
  have hvH0 : Wkp.firstOrder 1 vH ∈ w1p0Submodule volume H (p : ℝ≥0∞) :=
    (wkp2CompLinearIsometry_firstOrder_mem_w1p0_iff e.symm hHV v).2 hv0
  obtain ⟨v_odd, hv_odd_val, -⟩ := Wkp.exists_value_ae_eq_sub_comp_normalReflection vH hvH0
  have hfinrank_H : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) = n := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hB_img_cpt : IsCompact (closure (e '' ball y₀ r)) :=
    ((isCompact_closedBall y₀ r).image e.continuous).of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall y₀ r).image e.continuous).isClosed)
  have hsub_odd := memLp_value_and_gradient_of_wkp2_top_subcritical hps (by rwa [hfinrank_H])
    hB_img_cpt v_odd
  have hv_odd_eq_H : (Wkp.value 2 (Wkp.restrictL (le_top : H ≤ ⊤) 2 v_odd) : _ → ℝ)
      =ᵐ[volume.restrict (H : Set _)] Wkp.value 2 vH := by
    filter_upwards [Wkp.value_restrictL_ae (le_top : H ≤ ⊤) 2 v_odd,
      ae_restrict_of_ae hv_odd_val, ae_restrict_mem H.isOpen.measurableSet] with z h1 h2 hz
    have hnot : normalReflection (EuclideanSpace ℝ (Fin (n - 1))) 0 z ∉ (H : Set _) := by
      rw [SetLike.mem_coe, normalReflection_mem_normalHalfSpace_iff]
      exact ((mem_normalHalfSpace 0 z).1 hz).not_gt
    rw [h1, h2, indicator_of_mem hz, indicator_of_notMem hnot, sub_zero]
  have hgrad_odd_H : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v_odd) : _ → _)
      =ᵐ[volume.restrict (H : Set _)] Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 vH) := by
    have hres := (wkp2_ae_eq_of_value_ae_eq hv_odd_eq_H).1
    filter_upwards [hres, Wkp.iteratedGradient_restrictL_ae (le_top : H ≤ ⊤) 0
        (Wkp.lowerOrder 1 v_odd)] with z h1 h2
    rw [← h2]
    have hlo : Wkp.lowerOrder 1 (Wkp.restrictL (le_top : H ≤ ⊤) 2 v_odd) =
        Wkp.restrictL (le_top : H ≤ ⊤) 1 (Wkp.lowerOrder 1 v_odd) :=
      Wkp.lowerOrder_restrictL (le_top : H ≤ ⊤) 1 v_odd
    simpa only [hlo] using h1
  let HB : Set (EuclideanSpace ℝ (Fin n)) := (upperHalfSpace hn : Set _) ∩ ball y₀ r
  have hmp_HB : MeasurePreserving e (volume.restrict HB)
      (volume.restrict ((H : Set _) ∩ (e '' ball y₀ r))) := by
    have hpre : HB = e ⁻¹' ((H : Set _) ∩ (e '' ball y₀ r)) := by
      rw [preimage_inter, ← preimage_normalHalfSpace_splitFirstEquiv hn,
        e.injective.preimage_image]
    exact hpre ▸ e.measurePreserving.restrict_preimage
      (H.isOpen.measurableSet.inter (e.toHomeomorph.isOpenMap _ isOpen_ball).measurableSet)
  refine ⟨?_, ?_⟩
  · have h1 : MemLp (Wkp.value 2 vH) (s : ℝ≥0∞)
        (volume.restrict ((H : Set _) ∩ (e '' ball y₀ r))) :=
      (hsub_odd.1.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).ae_eq
        (ae_restrict_of_ae_restrict_of_subset inter_subset_left <| by
          filter_upwards [hv_odd_eq_H, Wkp.value_restrictL_ae (le_top : H ≤ ⊤) 2 v_odd]
            with z h1 h2
          rwa [h2] at h1)
    refine (h1.comp_measurePreserving hmp_HB).ae_eq ?_
    filter_upwards [hmp_HB.quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left
        (wkp2CompLinearIsometry_value_ae e.symm hHV v))] with y hy
    change Wkp.value 2 vH (e y) = Wkp.value 2 v y
    rw [hy, e.symm_apply_apply]
  · have h1 : MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 vH)) (s : ℝ≥0∞)
        (volume.restrict ((H : Set _) ∩ (e '' ball y₀ r))) :=
      (hsub_odd.2.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).ae_eq
        (ae_restrict_of_ae_restrict_of_subset inter_subset_left hgrad_odd_H)
    refine (e.symm.toContinuousLinearMap.comp_memLp' (h1.comp_measurePreserving hmp_HB)).ae_eq ?_
    filter_upwards [hmp_HB.quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left
        (wkp2CompLinearIsometry_gradient_ae e.symm hHV v))] with y hy
    change e.symm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 vH) (e y)) =
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) y
    rw [hy, e.symm_apply_apply, LinearIsometryEquiv.symm_symm, e.symm_apply_apply]

private lemma memLp_leibniz_rhs_halfSpace {n : ℕ} {hn : 0 < n} {p s : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))]
    (hps : p ≤ s) (hgap : (p : ℝ)⁻¹ - (s : ℝ)⁻¹ < (n : ℝ)⁻¹)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ch : C11Chart hn Omega x₀)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_s : MemLp f (s : ℝ≥0∞) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega (p : ℝ≥0∞) 2)
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega (p : ℝ≥0∞))
    (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice (p : ℝ≥0∞) 2)
    (hv : (Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.flatSlice]
      fun y ↦ Wkp.value 2 u (ch.Ψ y))
    (hvPDE : strongNonDivergenceOp (pushedMatrix ch a) (pushedDrift ch a b) (c ∘ ch.Ψ) v
      =ᵐ[volume.restrict ch.flatSlice] fun y ↦ f (ch.Ψ y))
    {y₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hball : closedBall y₀ r ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n))))
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ ball y₀ r)
    (w₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) (upperHalfSpace hn) (p : ℝ≥0∞) 2)
    (hw₁ : (Wkp.value 2 w₁ : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (upperHalfSpace hn)]
        (ch.flatSlice : Set _).indicator (fun y ↦ ζ y * Wkp.value 2 v y)) :
    MemLp (fun y ↦ Wkp.value 2 w₁ y -
        ((2 * π) ^ 2)⁻¹ * (ball y₀ r).indicator
          (fun z ↦ traceCLM ℝ (EuclideanSpace ℝ (Fin n))
            (matrixToCLM (pushedMatrix ch a z) ∘L Wkp.iteratedGradient 1 w₁ z)) y)
      (s : ℝ≥0∞) (volume.restrict (upperHalfSpace hn : Set _)) := by
  obtain ⟨η, hη_cd, -, hη_one, hη_cpt, hη_supp⟩ :=
    hζ_cpt.isCompact.exists_contDiff_cutoff isOpen_ball hζ_supp
  have hη_V : tsupport η ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n))) :=
    hη_supp.trans (ball_subset_closedBall.trans hball)
  obtain ⟨vη_E, hvη_E0, hvη_Eval⟩ := exists_flat_cutoff_zeroTrace ch ENNReal.coe_ne_top u hu0
    v hv hη_cd hη_cpt hη_V
  have hsub_vη := memLp_value_and_gradient_upperHalfSpace_subcritical (y₀ := y₀) (r := r)
    hps hgap vη_E hvη_E0
  let HB : Set (EuclideanSpace ℝ (Fin n)) := (upperHalfSpace hn : Set _) ∩ ball y₀ r
  let Wη : Opens (EuclideanSpace ℝ (Fin n)) :=
    upperHalfSpace hn ⊓ ⟨interior (η ⁻¹' {1}) ∩ ball y₀ r, isOpen_interior.inter isOpen_ball⟩
  have hWη_flat : Wη ≤ ch.flatSlice := fun y hy ↦ ⟨hy.1, hball (ball_subset_closedBall hy.2.2)⟩
  have hvη_eq_v : (Wkp.value 2 (Wkp.restrictL (inf_le_left : Wη ≤ upperHalfSpace hn) 2 vη_E) :
        EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Wη : Set _)] Wkp.value 2 (Wkp.restrictL hWη_flat 2 v) := by
    filter_upwards [Wkp.value_restrictL_ae (inf_le_left : Wη ≤ upperHalfSpace hn) 2 vη_E,
      Wkp.value_restrictL_ae hWη_flat 2 v,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr inf_le_left) hvη_Eval,
      ae_restrict_mem Wη.isOpen.measurableSet] with y h1 h2 h3 hy
    rw [h1, h2, h3, indicator_of_mem (hWη_flat hy), (interior_subset hy.2.1 : η y = 1), one_mul]
  have hgrad_η_eq : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 vη_E) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict (Wη : Set _)] Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) := by
    have hres := (wkp2_ae_eq_of_value_ae_eq hvη_eq_v).1
    filter_upwards [hres,
      Wkp.iteratedGradient_restrictL_ae (inf_le_left : Wη ≤ upperHalfSpace hn) 0
        (Wkp.lowerOrder 1 vη_E),
      Wkp.iteratedGradient_restrictL_ae hWη_flat 0 (Wkp.lowerOrder 1 v)] with y h1 h2 h3
    rw [← h2, ← h3]
    have hlo1 : Wkp.lowerOrder 1 (Wkp.restrictL (inf_le_left : Wη ≤ upperHalfSpace hn) 2 vη_E) =
        Wkp.restrictL (inf_le_left : Wη ≤ upperHalfSpace hn) 1 (Wkp.lowerOrder 1 vη_E) :=
      Wkp.lowerOrder_restrictL (inf_le_left : Wη ≤ upperHalfSpace hn) 1 vη_E
    have hlo2 : Wkp.lowerOrder 1 (Wkp.restrictL hWη_flat 2 v) =
        Wkp.restrictL hWη_flat 1 (Wkp.lowerOrder 1 v) :=
      Wkp.lowerOrder_restrictL hWη_flat 1 v
    simpa only [hlo1, hlo2] using h1
  obtain ⟨w_loc, hw_loc⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hζ_cd hζ_cpt v
  have hζ_V : tsupport ζ ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n))) :=
    hζ_supp.trans (ball_subset_closedBall.trans hball)
  have hw₁_ind : (Wkp.value 2 w₁ : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (upperHalfSpace hn : Set _)]
        (ch.flatSlice : Set _).indicator (Wkp.value 2 w_loc) := by
    filter_upwards [hw₁,
      ae_restrict_of_ae ((ae_restrict_iff' ch.flatSlice.isOpen.measurableSet).1 hw_loc)]
      with y h1 h2
    rw [h1]
    by_cases hy : y ∈ (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [indicator_of_mem hy, h2 hy]
    · simp only [indicator_of_notMem hy]
  have hw₁_hess_ind := Wkp.iteratedGradient_ae_eq_indicator_of_isClosed (Omega := ch.flatSlice)
    (V := upperHalfSpace hn) (isClosed_tsupport ζ) (fun y hy ↦ ⟨hy.1, hζ_V hy.2⟩) 1
    (u := w_loc) (w := w₁)
    (by
      filter_upwards [hw_loc] with y hy hyK
      rw [hy, image_eq_zero_of_notMem_tsupport hyK, zero_mul]) hw₁_ind
  have hleib := Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul hζ_cd hw_loc
  have hHB_flat : HB ⊆ (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))) :=
    fun y hy ↦ ⟨hy.1, hball (ball_subset_closedBall hy.2)⟩
  have htarget_ae :
      (fun y ↦ Wkp.value 2 w₁ y -
        ((2 * π) ^ 2)⁻¹ * (ball y₀ r).indicator
          (fun z ↦ traceCLM ℝ (EuclideanSpace ℝ (Fin n))
            (matrixToCLM (pushedMatrix ch a z) ∘L Wkp.iteratedGradient 1 w₁ z)) y)
      =ᵐ[volume.restrict (upperHalfSpace hn : Set _)]
      (ball y₀ r).indicator (fun y ↦
        ζ y * Wkp.value 2 vη_E y - ((2 * π) ^ 2)⁻¹ *
          (ζ y * (f (ch.Ψ y) -
              ⟪pushedDrift ch a b y, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 vη_E) y⟫_ℝ -
              c (ch.Ψ y) * Wkp.value 2 vη_E y) +
            traceCLM ℝ (EuclideanSpace ℝ (Fin n))
              (matrixToCLM (pushedMatrix ch a y) ∘L
                ((innerSL ℝ (∇ ζ y)).smulRight (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 vη_E) y) +
                  (innerSL ℝ (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 vη_E) y)).smulRight (∇ ζ y) +
                  Wkp.value 2 vη_E y • fderiv ℝ (∇ ζ) y)))) := by
    filter_upwards [hw₁, hw₁_hess_ind, hvη_Eval,
      ae_restrict_of_ae ((ae_restrict_iff' ch.flatSlice.isOpen.measurableSet).1 hvPDE),
      ae_restrict_of_ae ((ae_restrict_iff' ch.flatSlice.isOpen.measurableSet).1 hleib),
      ae_restrict_of_ae ((ae_restrict_iff' Wη.isOpen.measurableSet).1 hgrad_η_eq),
      ae_restrict_mem (upperHalfSpace hn).isOpen.measurableSet] with y hval hhess hvη hpde hlb hgn
        hyH
    by_cases hyB : y ∈ ball y₀ r
    · have hyF : y ∈ (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))) := hHB_flat ⟨hyH, hyB⟩
      rw [indicator_of_mem hyB, indicator_of_mem hyB, hval, indicator_of_mem hyF,
        hhess, indicator_of_mem hyF, hlb hyF]
      by_cases hyζ : y ∈ tsupport ζ
      · have hyWη : y ∈ (Wη : Set (EuclideanSpace ℝ (Fin n))) := ⟨hyH, hη_one hyζ, hyB⟩
        have hvηy : Wkp.value 2 vη_E y = Wkp.value 2 v y := by
          rw [hvη, indicator_of_mem hyF, (interior_subset hyWη.2.1 : η y = 1), one_mul]
        rw [hvηy, hgn hyWη, leibnizRemainder_def]
        congr 1; congr 1
        rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
          map_add, map_smul, smul_eq_mul, traceCLM_matrixToCLM_comp]
        have hprin : ∑ i : Fin n, ∑ j : Fin n, pushedMatrix ch a y i j *
            ⟪Wkp.iteratedGradient 1 v y (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ =
            f (ch.Ψ y) -
              ⟪pushedDrift ch a b y, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) y⟫_ℝ -
              c (ch.Ψ y) * Wkp.value 2 v y := by
          have hp := hpde hyF
          rw [strongNonDivergenceOp_apply, Function.comp_apply] at hp
          linarith
        rw [hprin]
      · obtain ⟨hζ0, hgζ0, hD2ζ0⟩ := grad_and_hess_eq_zero_of_notMem_tsupport hyζ
        simp [hζ0, hgζ0, hD2ζ0, leibnizRemainder_eq_zero_of_notMem_tsupport hyζ]
    · have hyζ : y ∉ tsupport ζ := fun hy ↦ hyB (hζ_supp hy)
      rw [indicator_of_notMem hyB, indicator_of_notMem hyB, hval]
      by_cases hyF : y ∈ (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n)))
      · simp [indicator_of_mem hyF, image_eq_zero_of_notMem_tsupport hyζ]
      · simp [indicator_of_notMem hyF]
  suffices h : MemLp ((ball y₀ r).indicator fun y ↦
      ζ y * Wkp.value 2 vη_E y - ((2 * π) ^ 2)⁻¹ *
        (ζ y * (f (ch.Ψ y) -
            ⟪pushedDrift ch a b y, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 vη_E) y⟫_ℝ -
            c (ch.Ψ y) * Wkp.value 2 vη_E y) +
          traceCLM ℝ (EuclideanSpace ℝ (Fin n))
            (matrixToCLM (pushedMatrix ch a y) ∘L
              ((innerSL ℝ (∇ ζ y)).smulRight (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 vη_E) y) +
                (innerSL ℝ (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 vη_E) y)).smulRight (∇ ζ y) +
                Wkp.value 2 vη_E y • fderiv ℝ (∇ ζ) y))))
      (s : ℝ≥0∞) (volume.restrict (upperHalfSpace hn : Set _)) from
    h.ae_eq (Filter.EventuallyEq.symm htarget_ae)
  rw [memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet,
    Measure.restrict_restrict isOpen_ball.measurableSet, Set.inter_comm]
  have hΨ_diff : DifferentiableOn ℝ ch.Ψ ch.flatSlice :=
    (ch.contDiffOn_Ψ.mono inf_le_right).differentiableOn one_ne_zero
  have hmapΨ : (volume.restrict (ch.flatSlice : Set _)).map ch.Ψ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.domainSlice : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume ch.flatSlice.isOpen
      hΨ_diff (ch.injOn_Ψ.mono inf_le_right) ch.mapsTo_Ψ_slice ch.c_pos
      (fun y hy ↦ ch.le_abs_det_Ψ y hy.2)
  have hΨ_aem_flat : AEMeasurable ch.Ψ (volume.restrict (ch.flatSlice : Set _)) :=
    hΨ_diff.continuousOn.aemeasurable ch.flatSlice.isOpen.measurableSet
  have hΨ_aem : AEMeasurable ch.Ψ (volume.restrict HB) :=
    hΨ_aem_flat.mono_measure (Measure.restrict_mono hHB_flat le_rfl)
  have hmapΨ_Ω : (volume.restrict HB).map ch.Ψ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (Omega : Set _) :=
    Measure.le_iff.2 fun t ht ↦ by
      rw [Measure.map_apply_of_aemeasurable hΨ_aem ht]
      calc volume.restrict HB (ch.Ψ ⁻¹' t)
          ≤ volume.restrict (ch.flatSlice : Set _) (ch.Ψ ⁻¹' t) :=
            Measure.restrict_mono hHB_flat le_rfl _
        _ = (volume.restrict (ch.flatSlice : Set _)).map ch.Ψ t :=
            (Measure.map_apply_of_aemeasurable hΨ_aem_flat ht).symm
        _ ≤ ((ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.domainSlice : Set _)) t := hmapΨ t
        _ ≤ ((ENNReal.ofReal ch.c)⁻¹ • volume.restrict (Omega : Set _)) t := by
            rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left
              (Measure.restrict_mono
                (SetLike.coe_subset_coe.mpr (inf_le_left : ch.domainSlice ≤ Omega)) le_rfl t)
              zero_le
  have hc_ne : (ENNReal.ofReal ch.c)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ch.c_pos).ne'
  have haeΨ : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ x ∂volume.restrict (Omega : Set _), P x) → ∀ᵐ y ∂volume.restrict HB, P (ch.Ψ y) :=
    fun hP ↦ ae_comp_of_map_absolutelyContinuous hΨ_aem
      (Measure.absolutelyContinuous_of_le_smul hmapΨ_Ω) hP
  have hã_cont : ContinuousOn (fun y ↦ matrixToCLM (pushedMatrix ch a y))
      (closure (ch.flatSlice : Set _) ∩ ch.V) :=
    continuous_matrixToCLM.comp_continuousOn (pushedMatrix_continuousOn ch ha_cont)
  have hKcl : IsCompact (closure (ch.flatSlice : Set _) ∩ closedBall y₀ r) :=
    (isCompact_closedBall y₀ r).inter_left isClosed_closure
  obtain ⟨Ma, hMa_raw⟩ := hKcl.exists_bound_of_continuousOn
    ((hã_cont.mono (t := closure (ch.flatSlice : Set _) ∩ closedBall y₀ r)
      fun y hy ↦ ⟨hy.1, hball hy.2⟩).norm)
  have ha_entry : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), ∀ i j, |a x i j| ≤ Lam :=
    fun x hx i j ↦ ha_ell.abs_apply_le hx i j
  let β' : ℝ := ch.L * max β 0 + (n : ℝ) ^ 2 * max Lam 0 * (ch.K : ℝ)
  have hβ'0 : 0 ≤ β' := by dsimp only [β']; have := ch.L_pos.le; positivity
  have hb_push_le : ∀ᵐ y ∂volume.restrict HB, ‖pushedDrift ch a b y‖ ≤ β' := by
    filter_upwards [haeΨ hbβ,
      ae_restrict_mem ((upperHalfSpace hn).isOpen.inter isOpen_ball).measurableSet] with y hby hyHB
    have hyF : y ∈ (ch.flatSlice : Set _) := hHB_flat hyHB
    have hΨyU : ch.Ψ y ∈ (ch.U : Set _) := ch.mapsTo_Ψ hyF.2
    have hΨyΩ : ch.Ψ y ∈ (Omega : Set _) := (ch.mapsTo_Ψ_slice hyF).1
    rw [pushedDrift_apply]
    have h1 : ‖fderiv ℝ ch.Φ (ch.Ψ y) (b (ch.Ψ y))‖ ≤ ch.L * max β 0 :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (ch.norm_fderiv_Φ_le _ hΨyU) (hby.trans (le_max_left _ _))
          (norm_nonneg _) ch.L_pos.le)
    have hD2 : ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)‖ ≤ (ch.K : ℝ) :=
      norm_fderiv_le_of_lipschitzOn ℝ (ch.U.isOpen.mem_nhds hΨyU) ch.lipschitz_fderiv_Φ
    have h2 : ‖∑ i : Fin n, ∑ j : Fin n, a (ch.Ψ y) i j •
        fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤
        (n : ℝ) ^ 2 * max Lam 0 * (ch.K : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i : Fin n, ‖∑ j : Fin n, a (ch.Ψ y) i j •
          fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤
          (n : ℝ) * (max Lam 0 * (ch.K : ℝ)) := fun i ↦ by
        refine (norm_sum_le _ _).trans ?_
        have hj : ∀ j : Fin n, ‖a (ch.Ψ y) i j •
            fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤
            max Lam 0 * (ch.K : ℝ) := fun j ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          have hne : ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ (ch.K : ℝ) := by
            calc _ ≤ ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y) (EuclideanSpace.single i 1)‖ *
                    ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ (‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)‖ *
                    ‖EuclideanSpace.single i (1 : ℝ)‖) * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ = ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)‖ := by simp [PiLp.norm_single]
              _ ≤ (ch.K : ℝ) := hD2
          exact mul_le_mul ((ha_entry _ hΨyΩ i j).trans (le_max_left _ _)) hne
            (norm_nonneg _) (le_max_right _ _)
        calc ∑ j : Fin n, _ ≤ ∑ _j : Fin n, (max Lam 0 * (ch.K : ℝ)) :=
              Finset.sum_le_sum fun j _ ↦ hj j
          _ = (n : ℝ) * (max Lam 0 * (ch.K : ℝ)) := by simp
      calc ∑ i : Fin n, _ ≤ ∑ _i : Fin n, ((n : ℝ) * (max Lam 0 * (ch.K : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (n : ℝ) ^ 2 * max Lam 0 * (ch.K : ℝ) := by simp; ring
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hb_push_m : AEStronglyMeasurable (pushedDrift ch a b) (volume.restrict HB) := by
    have hDΦ_m : AEStronglyMeasurable (fun y ↦ fderiv ℝ ch.Φ (ch.Ψ y)) (volume.restrict HB) :=
      ((ch.contDiffOn_Φ.continuousOn_fderiv_of_isOpen ch.U.isOpen le_rfl).comp
        (ch.contDiffOn_Ψ.continuousOn.mono (hHB_flat.trans inf_le_right))
        (ch.mapsTo_Ψ.mono_left (hHB_flat.trans inf_le_right))).aestronglyMeasurable
        ((upperHalfSpace hn).isOpen.inter isOpen_ball).measurableSet
    have hbΨ_m : AEStronglyMeasurable (fun y ↦ b (ch.Ψ y)) (volume.restrict HB) :=
      (hb.mono_ac (Measure.absolutelyContinuous_of_le_smul hmapΨ_Ω)).comp_aemeasurable hΨ_aem
    have haΨ_m : ∀ i j : Fin n, AEStronglyMeasurable (fun y ↦ a (ch.Ψ y) i j)
        (volume.restrict HB) := fun i j ↦ by
      have hent : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact ((hent.comp_continuousOn (ha_cont.mono subset_closure)).aestronglyMeasurable
        Omega.isOpen.measurableSet |>.mono_ac
        (Measure.absolutelyContinuous_of_le_smul hmapΨ_Ω)).comp_aemeasurable hΨ_aem
    have hD2Φ_m : AEStronglyMeasurable (fun y ↦ fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y))
        (volume.restrict HB) :=
      (measurable_fderiv ℝ (fderiv ℝ ch.Φ)).aestronglyMeasurable.comp_aemeasurable hΨ_aem
    have hsum_m : AEStronglyMeasurable (fun y ↦ ∑ i : Fin n, ∑ j : Fin n, a (ch.Ψ y) i j •
        fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (volume.restrict HB) :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ by
        let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
        let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
        let evi : (EuclideanSpace ℝ (Fin n) →L[ℝ]
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
            (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
          ContinuousLinearMap.apply ℝ
            (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ei
        let evj : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
            EuclideanSpace ℝ (Fin n) :=
          ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ej
        have hvec : AEStronglyMeasurable (fun y ↦ fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))
            (volume.restrict HB) :=
          evj.continuous.comp_aestronglyMeasurable
            (evi.continuous.comp_aestronglyMeasurable hD2Φ_m)
        exact (haΨ_m i j).smul hvec
    have hdrift1 : AEStronglyMeasurable (fun y ↦ fderiv ℝ ch.Φ (ch.Ψ y) (b (ch.Ψ y)))
        (volume.restrict HB) := by
      have hcont := (isBoundedBilinearMap_apply (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n))).continuous
      exact hcont.comp_aestronglyMeasurable (hDΦ_m.prodMk hbΨ_m)
    exact (hdrift1.add hsum_m).congr
      (Filter.Eventually.of_forall fun y ↦ (pushedDrift_apply ch a b y).symm)
  have hãm : AEStronglyMeasurable (fun y ↦ matrixToCLM (pushedMatrix ch a y))
      (volume.restrict HB) :=
    (hã_cont.mono fun y hy ↦ ⟨subset_closure (hHB_flat hy), (hHB_flat hy).2⟩).aestronglyMeasurable
      ((upperHalfSpace hn).isOpen.inter isOpen_ball).measurableSet
  have hcΨm : AEStronglyMeasurable (fun y ↦ c (ch.Ψ y)) (volume.restrict HB) :=
    (hc.mono_ac (Measure.absolutelyContinuous_of_le_smul hmapΨ_Ω)).comp_aemeasurable hΨ_aem
  refine memLp_leibniz_trace_rhs (le_max_right Ma 0) hβ'0 (le_max_right γ 0) hãm ?_ hb_push_m
    hb_push_le hcΨm ?_ (((hf_s.smul_measure hc_ne).mono_measure hmapΨ_Ω).comp_of_map hΨ_aem)
    hsub_vη.1 hsub_vη.2 hζ_cd hζ_cpt
  · filter_upwards [ae_restrict_mem ((upperHalfSpace hn).isOpen.inter isOpen_ball).measurableSet]
      with y hyHB
    have h1 := hMa_raw y ⟨subset_closure (hHB_flat hyHB), ball_subset_closedBall hyHB.2⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  · filter_upwards [haeΨ hcγ] with y hcy
    exact hcy.trans (le_max_left _ _)

private lemma zeroTraceW2p_rel_zero {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)] :
    (Wkp.value 2 ((0 : ZeroTraceW2p mu Omega p).val) : E → ℝ) =ᵐ[mu.restrict Omega]
      Wkp.value 2 ((0 : ZeroTraceW2p mu Omega s).val) := by
  have h0p : Wkp.value 2 ((0 : ZeroTraceW2p mu Omega p).val) = 0 := by
    rw [Submodule.coe_zero, ← Wkp.valueL_apply]; exact (Wkp.valueL 2).map_zero
  have h0s : Wkp.value 2 ((0 : ZeroTraceW2p mu Omega s).val) = 0 := by
    rw [Submodule.coe_zero, ← Wkp.valueL_apply]; exact (Wkp.valueL 2).map_zero
  rw [h0p, h0s]
  exact Filter.EventuallyEq.trans (Lp.coeFn_zero ℝ p _)
    (Filter.EventuallyEq.symm (Lp.coeFn_zero ℝ s _))

private lemma zeroTraceW2p_rel_add {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)]
    {x₁ y₁ : ZeroTraceW2p mu Omega p} {x₂ y₂ : ZeroTraceW2p mu Omega s}
    (hx : (Wkp.value 2 x₁.val : E → ℝ) =ᵐ[mu.restrict Omega] Wkp.value 2 x₂.val)
    (hy : (Wkp.value 2 y₁.val : E → ℝ) =ᵐ[mu.restrict Omega] Wkp.value 2 y₂.val) :
    (Wkp.value 2 (x₁ + y₁).val : E → ℝ) =ᵐ[mu.restrict Omega] Wkp.value 2 (x₂ + y₂).val := by
  have hp_add : Wkp.value 2 (x₁ + y₁).val = Wkp.value 2 x₁.val + Wkp.value 2 y₁.val := by
    rw [Submodule.coe_add, ← Wkp.valueL_apply, ← Wkp.valueL_apply, ← Wkp.valueL_apply]
    exact (Wkp.valueL 2).map_add x₁.val y₁.val
  have hs_add : Wkp.value 2 (x₂ + y₂).val = Wkp.value 2 x₂.val + Wkp.value 2 y₂.val := by
    rw [Submodule.coe_add, ← Wkp.valueL_apply, ← Wkp.valueL_apply, ← Wkp.valueL_apply]
    exact (Wkp.valueL 2).map_add x₂.val y₂.val
  rw [hp_add, hs_add]
  filter_upwards [Lp.coeFn_add (Wkp.value 2 x₁.val) (Wkp.value 2 y₁.val),
    Lp.coeFn_add (Wkp.value 2 x₂.val) (Wkp.value 2 y₂.val), hx, hy] with z h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]

private lemma zeroTraceW2p_rel_closed {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)]
    {u₁ : ℕ → ZeroTraceW2p mu Omega p} {u₂ : ℕ → ZeroTraceW2p mu Omega s}
    {x₁ : ZeroTraceW2p mu Omega p} {x₂ : ZeroTraceW2p mu Omega s}
    (h1 : Tendsto u₁ atTop (nhds x₁)) (h2 : Tendsto u₂ atTop (nhds x₂))
    (hrel : ∀ k, (Wkp.value 2 (u₁ k).val : E → ℝ) =ᵐ[mu.restrict Omega] Wkp.value 2 (u₂ k).val) :
    (Wkp.value 2 x₁.val : E → ℝ) =ᵐ[mu.restrict Omega] Wkp.value 2 x₂.val := by
  have h1' : Tendsto (fun k ↦ Wkp.value 2 (u₁ k).val) atTop (nhds (Wkp.value 2 x₁.val)) := by
    have hsub1 : Tendsto (fun k ↦ (u₁ k).val) atTop (nhds x₁.val) :=
      (continuous_subtypeVal.tendsto x₁).comp h1
    have hv1 : Tendsto (fun k ↦ Wkp.valueL 2 (u₁ k).val) atTop (nhds (Wkp.valueL 2 x₁.val)) :=
      ((Wkp.valueL 2).continuous.tendsto x₁.val).comp hsub1
    have hfun1 : (fun k ↦ Wkp.valueL 2 (u₁ k).val) = fun k ↦ Wkp.value 2 (u₁ k).val :=
      funext fun k ↦ Wkp.valueL_apply 2 (u₁ k).val
    rw [hfun1, Wkp.valueL_apply] at hv1
    exact hv1
  have h2' : Tendsto (fun k ↦ Wkp.value 2 (u₂ k).val) atTop (nhds (Wkp.value 2 x₂.val)) := by
    have hsub2 : Tendsto (fun k ↦ (u₂ k).val) atTop (nhds x₂.val) :=
      (continuous_subtypeVal.tendsto x₂).comp h2
    have hv2 : Tendsto (fun k ↦ Wkp.valueL 2 (u₂ k).val) atTop (nhds (Wkp.valueL 2 x₂.val)) :=
      ((Wkp.valueL 2).continuous.tendsto x₂.val).comp hsub2
    have hfun2 : (fun k ↦ Wkp.valueL 2 (u₂ k).val) = fun k ↦ Wkp.value 2 (u₂ k).val :=
      funext fun k ↦ Wkp.valueL_apply 2 (u₂ k).val
    rw [hfun2, Wkp.valueL_apply] at hv2
    exact hv2
  exact ae_eq_of_tendsto_lp h1' h2' hrel

private lemma opNorm_comp_tracePerturbL_lt_one {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (Omega : Opens E) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {B : E → (E →L[ℝ] E)} (hBm : AEStronglyMeasurable B (volume.restrict (Omega : Set E)))
    {ε : ℝ} (hε : 0 ≤ ε) (hBε : ∀ z, ‖B z‖ ≤ ε)
    (R : Lp ℝ q (volume.restrict (Omega : Set E)) →L[ℝ] ZeroTraceW2p (volume : Measure E) Omega q)
    (hsmall : ‖R‖ * (((2 * π) ^ 2)⁻¹ * ‖traceCLM ℝ E‖ * ε) < 1) :
    ‖R.comp ((tracePerturbL Omega q B hBm hε hBε).comp zeroTraceW2pSubtypeL)‖ < 1 := by
  have hsub : ‖(zeroTraceW2pSubtypeL (mu := volume) (Omega := Omega) (p := q))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      rw [zeroTraceW2pSubtypeL_apply, one_mul]; rfl
  have htr0 : 0 ≤ ((2 * π) ^ 2)⁻¹ * ‖traceCLM ℝ E‖ * ε :=
    mul_nonneg (mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (ContinuousLinearMap.opNorm_nonneg _)) hε
  have hP_le : ‖(tracePerturbL Omega q B hBm hε hBε).comp zeroTraceW2pSubtypeL‖ ≤
      ((2 * π) ^ 2)⁻¹ * ‖traceCLM ℝ E‖ * ε :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (opNorm_tracePerturbL_le Omega q B hBm hε hBε) hsub
        (ContinuousLinearMap.opNorm_nonneg _) htr0).trans_eq (mul_one _)
  exact ((ContinuousLinearMap.opNorm_comp_le R _).trans
    (mul_le_mul_of_nonneg_left hP_le (ContinuousLinearMap.opNorm_nonneg R))).trans_lt hsmall

private lemma tracePerturbL_comp_ae_eq {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (Omega : Opens E) {p s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)]
    {B : E → (E →L[ℝ] E)} (hBm : AEStronglyMeasurable B (volume.restrict (Omega : Set E)))
    {ε : ℝ} (hε : 0 ≤ ε) (hBε : ∀ z, ‖B z‖ ≤ ε)
    {x₁ : ZeroTraceW2p (volume : Measure E) Omega p}
    {x₂ : ZeroTraceW2p (volume : Measure E) Omega s}
    (hx : (Wkp.value 2 x₁.val : E → ℝ) =ᵐ[volume.restrict (Omega : Set E)] Wkp.value 2 x₂.val) :
    (((tracePerturbL Omega p B hBm hε hBε).comp zeroTraceW2pSubtypeL x₁ : Lp ℝ p _) : E → ℝ)
      =ᵐ[volume.restrict (Omega : Set E)]
      ((tracePerturbL Omega s B hBm hε hBε).comp zeroTraceW2pSubtypeL x₂ : Lp ℝ s _) := by
  have hH := (wkp2_ae_eq_of_value_ae_eq hx).2
  rw [ContinuousLinearMap.comp_apply, zeroTraceW2pSubtypeL_apply,
    ContinuousLinearMap.comp_apply, zeroTraceW2pSubtypeL_apply]
  filter_upwards [tracePerturbL_apply_ae Omega p B hBm hε hBε x₁.val,
    tracePerturbL_apply_ae Omega s B hBm hε hBε x₂.val, hH] with z h1 h2 h3
  rw [h1, h2, h3]

private lemma cle_sub_comp_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : Y ≃L[ℝ] X) (P : X →L[ℝ] Y) (L : X → Y) (w : X) (h : Y)
    (hRL : R (L w) = w) (hh : h = L w - P w) :
    w - R.toContinuousLinearMap.comp P w = R h := by
  have hsum : L w = h + P w := by rw [hh, sub_add_cancel]
  have hadd : w = R h + R.toContinuousLinearMap.comp P w := by
    calc w = R (L w) := hRL.symm
      _ = R (h + P w) := congrArg R hsum
      _ = R h + R (P w) := map_add R h (P w)
      _ = R h + R.toContinuousLinearMap.comp P w := rfl
  exact sub_eq_of_eq_add hadd

/-- Half-space Neumann-series upgrade helper: transfers `w₁ ∈ ZeroTraceW2p H p` to
`w₂ ∈ ZeroTraceW2p H s` when `halfSpaceConstOp A₀ w₁ - P_p w₁` lies in `Lˢ(H)` and the
perturbation field `B_H` is small relative to `Rp, Rs`. -/
private lemma halfSpace_neumann_upgrade {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {p s : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (s : ℝ≥0∞))]
    (hp : 1 < (p : ℝ≥0∞)) (hs : 1 < (s : ℝ≥0∞))
    {A₀ : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    {lam' : ℝ} (hlam' : 0 < lam')
    (hA₀ : ∀ ξ, lam' * ‖ξ‖ ^ 2 ≤ ⟪A₀ ξ, ξ⟫_ℝ)
    {B_H : WithLp 2 (ℝ × E) → (WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))}
    (hB_Hm : AEStronglyMeasurable B_H
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    {ε : ℝ} (hε : 0 ≤ ε) (hB_Hε : ∀ z, ‖B_H z‖ ≤ ε)
    (hsmall_p : ‖(halfSpaceConstResolvent (E := E) (p := (p : ℝ≥0∞)) hp ENNReal.coe_ne_top hlam'
        hA₀).symm.toContinuousLinearMap‖ *
      (((2 * π) ^ 2)⁻¹ * ‖traceCLM ℝ (WithLp 2 (ℝ × E))‖ * ε) < 1)
    (hsmall_s : ‖(halfSpaceConstResolvent (E := E) (p := (s : ℝ≥0∞)) hs ENNReal.coe_ne_top hlam'
        hA₀).symm.toContinuousLinearMap‖ *
      (((2 * π) ^ 2)⁻¹ * ‖traceCLM ℝ (WithLp 2 (ℝ × E))‖ * ε) < 1)
    (w₁ : ZeroTraceW2p (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) (p : ℝ≥0∞))
    (hh_mem : MemLp
      ((halfSpaceConstOp (E := E) (p := (p : ℝ≥0∞)) A₀ w₁ -
        tracePerturbL (normalHalfSpace (E := E) 0) (p : ℝ≥0∞)
          B_H hB_Hm hε hB_Hε w₁.val :
          Lp ℝ (p : ℝ≥0∞) _) : WithLp 2 (ℝ × E) → ℝ)
      (s : ℝ≥0∞)
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    ∃ w₂ : ZeroTraceW2p (volume : Measure (WithLp 2 (ℝ × E)))
        (normalHalfSpace (E := E) 0) (s : ℝ≥0∞),
      (Wkp.value 2 w₁.val : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
          Wkp.value 2 w₂.val := by
  let H_sp := WithLp 2 (ℝ × E)
  let H : Opens H_sp := normalHalfSpace (E := E) 0
  let Rp := (halfSpaceConstResolvent (E := E) (p := (p : ℝ≥0∞)) hp ENNReal.coe_ne_top hlam'
    hA₀).symm
  let Rs := (halfSpaceConstResolvent (E := E) (p := (s : ℝ≥0∞)) hs ENNReal.coe_ne_top hlam'
    hA₀).symm
  let Pp := (tracePerturbL H (p : ℝ≥0∞) B_H hB_Hm hε hB_Hε).comp zeroTraceW2pSubtypeL
  let Ps := (tracePerturbL H (s : ℝ≥0∞) B_H hB_Hm hε hB_Hε).comp zeroTraceW2pSubtypeL
  let Kp := Rp.toContinuousLinearMap.comp Pp
  let Ks := Rs.toContinuousLinearMap.comp Ps
  have hKp : ‖Kp‖ < 1 :=
    opNorm_comp_tracePerturbL_lt_one H (p : ℝ≥0∞) hB_Hm hε hB_Hε Rp.toContinuousLinearMap hsmall_p
  have hKs : ‖Ks‖ < 1 :=
    opNorm_comp_tracePerturbL_lt_one H (s : ℝ≥0∞) hB_Hm hε hB_Hε Rs.toContinuousLinearMap hsmall_s
  let h₁ : Lp ℝ (p : ℝ≥0∞) (volume.restrict (H : Set H_sp)) :=
    halfSpaceConstOp (E := E) (p := (p : ℝ≥0∞)) A₀ w₁ - Pp w₁
  let h₂ : Lp ℝ (s : ℝ≥0∞) (volume.restrict (H : Set H_sp)) := hh_mem.toLp _
  have hh₁_eq : h₁ = halfSpaceConstOp (E := E) (p := (p : ℝ≥0∞)) A₀ w₁ -
      tracePerturbL H (p : ℝ≥0∞) B_H hB_Hm hε hB_Hε w₁.val := by
    dsimp only [h₁, Pp]
    rw [ContinuousLinearMap.comp_apply, zeroTraceW2pSubtypeL_apply]
  have hh₁₂ : (h₁ : H_sp → ℝ) =ᵐ[volume.restrict (H : Set H_sp)] h₂ := by
    rw [hh₁_eq]
    exact Filter.EventuallyEq.symm hh_mem.coeFn_toLp
  let Rel : ZeroTraceW2p (volume : Measure H_sp) H (p : ℝ≥0∞) →
      ZeroTraceW2p (volume : Measure H_sp) H (s : ℝ≥0∞) → Prop :=
    fun x₁ x₂ ↦ (Wkp.value 2 x₁.val : H_sp →
        ℝ) =ᵐ[volume.restrict (H : Set H_sp)] Wkp.value 2 x₂.val
  have hRel_K : ∀ {x₁ x₂}, Rel x₁ x₂ → Rel (Kp x₁) (Ks x₂) := fun {x₁ x₂} hx ↦
    halfSpaceConstResolvent_symm_ae_eq hp ENNReal.coe_ne_top hs ENNReal.coe_ne_top hlam' hA₀
      (tracePerturbL_comp_ae_eq H hB_Hm hε hB_Hε hx)
  have hRL : Rp (halfSpaceConstOp (E := E) (p := (p : ℝ≥0∞)) A₀ w₁) = w₁ := by
    rw [← halfSpaceConstResolvent_apply (E := E) (p := (p : ℝ≥0∞)) hp ENNReal.coe_ne_top hlam'
      hA₀ w₁]
    exact (halfSpaceConstResolvent (E := E) (p := (p : ℝ≥0∞)) hp ENNReal.coe_ne_top hlam'
      hA₀).symm_apply_apply w₁
  have hw₁_eq : w₁ - Kp w₁ = Rp h₁ :=
    cle_sub_comp_eq Rp Pp (halfSpaceConstOp (E := E) (p := (p : ℝ≥0∞)) A₀) w₁ h₁ hRL rfl
  have hR12 : Rel (Rp h₁) (Rs h₂) :=
    halfSpaceConstResolvent_symm_ae_eq hp ENNReal.coe_ne_top hs ENNReal.coe_ne_top hlam' hA₀ hh₁₂
  obtain ⟨w₂, -, hw₁₂⟩ := neumann_series_transfer Kp Ks hKp hKs Rel
    zeroTraceW2p_rel_zero zeroTraceW2p_rel_add zeroTraceW2p_rel_closed hRel_K hw₁_eq hR12
  exact ⟨w₂, hw₁₂⟩

private lemma halfSpace_diff_op_ae_eq {n : ℕ} {hn : 0 < n} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    {ch : C11Chart hn Omega x₀}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {r ε : ℝ} {ζ : EuclideanSpace ℝ (Fin n) → ℝ}
    {w₁_E : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) (upperHalfSpace hn) (p : ℝ≥0∞) 2}
    {A₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) →L[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))}
    {w₁ : ZeroTraceW2p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (n - 1))) 0) (p : ℝ≥0∞)}
    {B_H : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) →
      (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) →L[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))}
    (hHV : (normalHalfSpace (E := EuclideanSpace ℝ (Fin (n - 1))) 0 : Set _) =
      (splitFirstEquiv hn).symm ⁻¹' (upperHalfSpace hn : Set _))
    (hA₀_def : A₀ = ((splitFirstEquiv hn).symm.symm :
        EuclideanSpace ℝ (Fin n) →L[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) ∘L
      matrixToCLM (pushedMatrix ch a (ch.Φ x₀)) ∘L
      ((splitFirstEquiv hn).symm :
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hw₁_def : w₁.val = wkp2CompLinearIsometry (splitFirstEquiv hn).symm hHV w₁_E)
    (hB_H_def : B_H = (normalHalfSpace (E := EuclideanSpace ℝ (Fin (n - 1))) 0 : Set _).indicator
      (((splitFirstEquiv hn) '' ball (ch.Φ x₀) r).indicator fun z ↦
        ((splitFirstEquiv hn).symm.symm :
          EuclideanSpace ℝ (Fin n) →L[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) ∘L
          (matrixToCLM (pushedMatrix ch a ((splitFirstEquiv hn).symm z)) -
            matrixToCLM (pushedMatrix ch a (ch.Φ x₀))) ∘L
          ((splitFirstEquiv hn).symm :
            WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) →L[ℝ] EuclideanSpace ℝ (Fin n))))
    (hB_Hm : AEStronglyMeasurable B_H
      (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (n - 1))) 0 : Set _)))
    (hε0 : 0 ≤ ε) (hB_Hε : ∀ z, ‖B_H z‖ ≤ ε)
    (hζ_supp : tsupport ζ ⊆ ball (ch.Φ x₀) r)
    (hw₁_E_hess_zero : ∀ᵐ y ∂volume.restrict (upperHalfSpace hn : Set _),
      y ∉ tsupport ζ → Wkp.iteratedGradient 1 w₁_E y = 0)
    (hmp_symm : MeasurePreserving (splitFirstEquiv hn).symm
      (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (n - 1))) 0 : Set _))
      (volume.restrict (upperHalfSpace hn : Set _))) :
    ((halfSpaceConstOp (p := (p : ℝ≥0∞)) A₀ w₁ -
        tracePerturbL (normalHalfSpace (E := EuclideanSpace ℝ (Fin (n - 1))) 0) (p : ℝ≥0∞)
          B_H hB_Hm hε0 hB_Hε w₁.val : Lp ℝ (p : ℝ≥0∞) _) :
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (n - 1))) 0 : Set _)]
      fun z ↦ Wkp.value 2 w₁_E ((splitFirstEquiv hn).symm z) -
        ((2 * π) ^ 2)⁻¹ * (ball (ch.Φ x₀) r).indicator
          (fun y ↦ traceCLM ℝ (EuclideanSpace ℝ (Fin n))
            (matrixToCLM (pushedMatrix ch a y) ∘L Wkp.iteratedGradient 1 w₁_E y))
          ((splitFirstEquiv hn).symm z) := by
  let e := splitFirstEquiv hn
  let f := e.symm
  let H_sp := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))
  let H : Opens H_sp := normalHalfSpace 0
  let y₀ : EuclideanSpace ℝ (Fin n) := ch.Φ x₀
  filter_upwards [Lp.coeFn_sub (halfSpaceConstOp (p := (p : ℝ≥0∞)) A₀ w₁)
      (tracePerturbL H (p : ℝ≥0∞) B_H hB_Hm hε0 hB_Hε w₁.val),
    halfSpaceConstOp_apply_ae A₀ w₁,
    tracePerturbL_apply_ae H (p : ℝ≥0∞) B_H hB_Hm hε0 hB_Hε w₁.val,
    wkp2CompLinearIsometry_value_ae f hHV w₁_E,
    wkp2CompLinearIsometry_hessian_ae f hHV w₁_E,
    hmp_symm.quasiMeasurePreserving.ae hw₁_E_hess_zero,
    ae_restrict_mem H.isOpen.measurableSet] with z hsub hA hP hval hhess h0 hzH
  rw [hsub, Pi.sub_apply, hA, hP, hw₁_def, hval, hhess]
  have hBH_z : B_H z = (e '' ball y₀ r).indicator (fun z ↦
      (f.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] H_sp) ∘L
        (matrixToCLM (pushedMatrix ch a (f z)) - matrixToCLM (pushedMatrix ch a y₀)) ∘L
          (f : H_sp →L[ℝ] EuclideanSpace ℝ (Fin n))) z := by
    rw [hB_H_def]; exact indicator_of_mem hzH _
  rw [hBH_z]
  by_cases hzB : f z ∈ ball y₀ r
  · have hzimg : z ∈ e '' ball y₀ r := ⟨f z, hzB, e.apply_symm_apply z⟩
    rw [indicator_of_mem hzB, indicator_of_mem hzimg, hA₀_def,
        traceCLM_conjEnd_ae f (matrixToCLM (pushedMatrix ch a y₀))
          (Wkp.iteratedGradient 1 w₁_E (f z)),
        traceCLM_conjEnd_ae f
          (matrixToCLM (pushedMatrix ch a (f z)) - matrixToCLM (pushedMatrix ch a y₀))
          (Wkp.iteratedGradient 1 w₁_E (f z)),
        ContinuousLinearMap.sub_comp, map_sub]
    ring
  · have hzimg : z ∉ e '' ball y₀ r := fun ⟨y, hyB, hyz⟩ ↦
      hzB (by rw [← hyz]; have : f (e y) = y := e.symm_apply_apply y; rwa [this])
    have hK : f z ∉ tsupport ζ := fun hx ↦ hzB (hζ_supp hx)
    rw [indicator_of_notMem hzB, indicator_of_notMem hzimg, h0 hK]
    simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, map_zero,
      mul_zero, sub_zero]
    rfl

/-- Half-space localized Neumann-series regularity upgrade for a cutoff `ζ` supported in a small
ball around `y₀ = ch.Φ x₀`, returning a `W^{2,s}(H⁺) ∩ W^{1,s}_0(H⁺)` representative. -/
private lemma exists_flat_halfSpace_upgrade {n : ℕ} {hn : 0 < n} {p s : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (s : ℝ≥0∞))]
    (hp : 1 < (p : ℝ≥0∞)) (hs : 1 < (s : ℝ≥0∞))
    (hps : p ≤ s) (hgap : (p : ℝ)⁻¹ - (s : ℝ)⁻¹ < (n : ℝ)⁻¹)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ch : C11Chart hn Omega x₀)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_s : MemLp f (s : ℝ≥0∞) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega (p : ℝ≥0∞) 2)
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega (p : ℝ≥0∞))
    (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice (p : ℝ≥0∞) 2)
    (hv_u : (Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.flatSlice]
      fun y ↦ Wkp.value 2 u (ch.Ψ y))
    (hvPDE : strongNonDivergenceOp (pushedMatrix ch a) (pushedDrift ch a b) (c ∘ ch.Ψ) v
      =ᵐ[volume.restrict ch.flatSlice] fun y ↦ f (ch.Ψ y))
    (hy₀_cl : ch.Φ x₀ ∈ closure (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (r : ℝ), 0 < r ∧ closedBall (ch.Φ x₀) r ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ (ζ : EuclideanSpace ℝ (Fin n) → ℝ),
        ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
        closedBall (ch.Φ x₀) (r / 2) ⊆ interior (ζ ⁻¹' {1}) ∧
        tsupport ζ ⊆ ball (ch.Φ x₀) r ∧
        ∃ w₂_E : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n)))
            (upperHalfSpace hn) (s : ℝ≥0∞) 2,
          Wkp.firstOrder 1 w₂_E ∈ w1p0Submodule volume (upperHalfSpace hn) (s : ℝ≥0∞) ∧
          (Wkp.value 2 w₂_E : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict (upperHalfSpace hn : Set _)]
              (ch.flatSlice : Set _).indicator (fun y ↦ ζ y * Wkp.value 2 v y) := by
  let y₀ : EuclideanSpace ℝ (Fin n) := ch.Φ x₀
  have hy₀V : y₀ ∈ (ch.V : Set (EuclideanSpace ℝ (Fin n))) := ch.mapsTo_Φ ch.mem_U
  have hã_ell := pushedMatrix_uniformlyEllipticOn ch ha_ell
  have hã_cont := pushedMatrix_continuousOn ch ha_cont
  let lam' : ℝ := lam / ch.L ^ 2
  have hlam' : 0 < lam' := hã_ell.pos
  have hA₀_E : ∀ ξ, lam' * ‖ξ‖ ^ 2 ≤ ⟪matrixToCLM (pushedMatrix ch a y₀) ξ, ξ⟫_ℝ := fun ξ ↦ by
    have hcont_q : ContinuousWithinAt
        (fun y ↦ ⟪matrixToCLM (pushedMatrix ch a y) ξ, ξ⟫_ℝ)
        (closure (ch.flatSlice : Set _) ∩ ch.V) y₀ :=
      (((continuous_matrixToCLM.comp_continuousOn hã_cont).continuousWithinAt
        ⟨hy₀_cl, hy₀V⟩).clm_apply continuousWithinAt_const).inner continuousWithinAt_const
    have hne : Filter.NeBot (nhdsWithin y₀ (ch.flatSlice : Set _)) :=
      mem_closure_iff_nhdsWithin_neBot.1 hy₀_cl
    have hle_ev : ∀ᶠ y in nhdsWithin y₀ (ch.flatSlice : Set _),
        lam' * ‖ξ‖ ^ 2 ≤ ⟪matrixToCLM (pushedMatrix ch a y) ξ, ξ⟫_ℝ := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [inner_matrixToCLM_self]
      exact hã_ell.lower_bound hy ξ
    have hsub : (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))) ⊆
        closure (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))) ∩ ch.V :=
      fun y hy ↦ ⟨subset_closure hy, hy.2⟩
    exact ge_of_tendsto (hcont_q.tendsto.mono_left (nhdsWithin_mono y₀ hsub)) hle_ev
  let e := splitFirstEquiv hn
  let f := e.symm
  let H_sp := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))
  let H : Opens H_sp := normalHalfSpace 0
  have hHV : (H : Set H_sp) = f ⁻¹' (upperHalfSpace hn : Set _) := by
    ext z
    rw [mem_preimage, preimage_normalHalfSpace_splitFirstEquiv hn, mem_preimage]
    have hfz : e (f z) = z := e.apply_symm_apply z
    rw [hfz]
  have hUH : (upperHalfSpace hn : Set _) = e ⁻¹' (H : Set H_sp) :=
    preimage_normalHalfSpace_splitFirstEquiv hn
  obtain ⟨A₀, hA₀_def, hA₀⟩ : ∃ A₀ : H_sp →L[ℝ] H_sp,
      A₀ = (f.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] H_sp) ∘L
        matrixToCLM (pushedMatrix ch a y₀) ∘L (f : H_sp →L[ℝ] EuclideanSpace ℝ (Fin n)) ∧
      ∀ ξ : H_sp, lam' * ‖ξ‖ ^ 2 ≤ ⟪A₀ ξ, ξ⟫_ℝ := by
    refine ⟨_, rfl, fun ξ ↦ ?_⟩
    have h1 : ⟪((f.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] H_sp) ∘L
        matrixToCLM (pushedMatrix ch a y₀) ∘L (f : H_sp →L[ℝ] EuclideanSpace ℝ (Fin n))) ξ, ξ⟫_ℝ =
        ⟪matrixToCLM (pushedMatrix ch a y₀) (f ξ), f ξ⟫_ℝ := by
      change ⟪f.symm (matrixToCLM (pushedMatrix ch a y₀) (f ξ)), ξ⟫_ℝ = _
      simpa only [f.symm_apply_apply] using
        f.symm.inner_map_map (matrixToCLM (pushedMatrix ch a y₀) (f ξ)) (f ξ)
    rw [h1, ← f.norm_map ξ]
    exact hA₀_E (f ξ)
  obtain ⟨ε, hε, hsmall_p, hsmall_s⟩ : ∃ ε : ℝ, 0 < ε ∧
      ‖(halfSpaceConstResolvent (p := (p : ℝ≥0∞)) hp ENNReal.coe_ne_top hlam'
          hA₀).symm.toContinuousLinearMap‖ *
        (((2 * π) ^ 2)⁻¹ * ‖traceCLM ℝ H_sp‖ * ε) < 1 ∧
      ‖(halfSpaceConstResolvent (p := (s : ℝ≥0∞)) hs ENNReal.coe_ne_top hlam'
          hA₀).symm.toContinuousLinearMap‖ *
        (((2 * π) ^ 2)⁻¹ * ‖traceCLM ℝ H_sp‖ * ε) < 1 := by
    let Rp := (halfSpaceConstResolvent (p := (p : ℝ≥0∞)) hp ENNReal.coe_ne_top hlam' hA₀).symm
    let Rs := (halfSpaceConstResolvent (p := (s : ℝ≥0∞)) hs ENNReal.coe_ne_top hlam' hA₀).symm
    let M_R : ℝ := max ‖Rp.toContinuousLinearMap‖ ‖Rs.toContinuousLinearMap‖ + 1
    let C_tr : ℝ := ‖traceCLM ℝ H_sp‖ + 1
    let ε : ℝ := (2 * π) ^ 2 / (2 * M_R * C_tr)
    have hM_R : 0 < M_R := by positivity
    have hC_tr : 0 < C_tr := by positivity
    have hε : 0 < ε := by positivity
    have hbound : ∀ x y : ℝ, 0 ≤ x → x ≤ M_R → 0 ≤ y → y ≤ C_tr →
        x * (((2 * π) ^ 2)⁻¹ * y * ε) < 1 := fun x y _ hxM hy0 hyC ↦ by
      have hinv : (0 : ℝ) ≤ ((2 * π) ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
      have h1 : x * (((2 * π) ^ 2)⁻¹ * y * ε) ≤ M_R * (((2 * π) ^ 2)⁻¹ * C_tr * ε) :=
        mul_le_mul hxM (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyC hinv) hε.le)
          (mul_nonneg (mul_nonneg hinv hy0) hε.le) hM_R.le
      have hpi : (2 * π) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      have h2 : M_R * (((2 * π) ^ 2)⁻¹ * C_tr * ε) = 1 / 2 := by
        dsimp only [ε]; field_simp [hpi, hM_R.ne', hC_tr.ne']
      linarith
    exact ⟨ε, hε,
      hbound _ _ (ContinuousLinearMap.opNorm_nonneg _)
        ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
        (ContinuousLinearMap.opNorm_nonneg _) (le_add_of_nonneg_right zero_le_one),
      hbound _ _ (ContinuousLinearMap.opNorm_nonneg _)
        ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
        (ContinuousLinearMap.opNorm_nonneg _) (le_add_of_nonneg_right zero_le_one)⟩
  obtain ⟨r, hr, hball_cl, hosc⟩ : ∃ r : ℝ, 0 < r ∧
      closedBall y₀ r ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∀ y ∈ (upperHalfSpace hn : Set _) ∩ ball y₀ r,
        ‖matrixToCLM (pushedMatrix ch a y) - matrixToCLM (pushedMatrix ch a y₀)‖ ≤ ε := by
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 ch.V.isOpen y₀ hy₀V
    have hcont_at : ContinuousWithinAt (fun y ↦ matrixToCLM (pushedMatrix ch a y))
        (closure (ch.flatSlice : Set _) ∩ ch.V) y₀ :=
      (continuous_matrixToCLM.comp_continuousOn hã_cont).continuousWithinAt ⟨hy₀_cl, hy₀V⟩
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousWithinAt_iff.1 hcont_at ε hε
    refine ⟨min (r₁ / 2) r₂, lt_min (half_pos hr₁) hr₂, ?_, ?_⟩
    · intro y hy
      exact hball₁ <| lt_of_le_of_lt (mem_closedBall.1 hy)
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))
    · intro y hy
      have hyF : y ∈ (ch.flatSlice : Set _) :=
        ⟨hy.1, hball₁ <| lt_of_le_of_lt (mem_ball.1 hy.2).le
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))⟩
      have hlt := hball₂ ⟨subset_closure hyF, hyF.2⟩
        (lt_of_lt_of_le (mem_ball.1 hy.2) (min_le_right _ _))
      rw [dist_eq_norm] at hlt
      exact hlt.le
  obtain ⟨ζ, hζ_cd, -, hζ_one, hζ_cpt, hζ_supp⟩ :=
    (isCompact_closedBall y₀ (r / 2)).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (half_lt_self hr))
  have hζ_V : tsupport ζ ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n))) :=
    hζ_supp.trans (ball_subset_closedBall.trans hball_cl)
  obtain ⟨w₁_E, hw₁_E0, hw₁_Eval⟩ := exists_flat_cutoff_zeroTrace ch ENNReal.coe_ne_top u hu0
    v hv_u hζ_cd hζ_cpt hζ_V
  obtain ⟨w₁, hw₁_def⟩ : ∃ w : ZeroTraceW2p (volume : Measure H_sp) H (p : ℝ≥0∞),
      w.val = wkp2CompLinearIsometry f hHV w₁_E :=
    ⟨⟨wkp2CompLinearIsometry f hHV w₁_E,
      mem_zeroTraceW2pSubmodule.2
        ((wkp2CompLinearIsometry_firstOrder_mem_w1p0_iff f hHV w₁_E).2 hw₁_E0)⟩, rfl⟩
  obtain ⟨B_H, hB_H_def, hB_Hm, hB_Hε⟩ : ∃ B_H : H_sp → (H_sp →L[ℝ] H_sp),
      B_H = (H : Set H_sp).indicator ((e '' ball y₀ r).indicator fun z ↦
        (f.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] H_sp) ∘L
          (matrixToCLM (pushedMatrix ch a (f z)) - matrixToCLM (pushedMatrix ch a y₀)) ∘L
            (f : H_sp →L[ℝ] EuclideanSpace ℝ (Fin n))) ∧
      AEStronglyMeasurable B_H (volume.restrict (H : Set H_sp)) ∧ ∀ z, ‖B_H z‖ ≤ ε := by
    refine ⟨_, rfl, ?_, ?_⟩
    · have hUopen : IsOpen (e '' ball y₀ r) := e.toHomeomorph.isOpenMap _ isOpen_ball
      have hmaps : MapsTo f ((H : Set H_sp) ∩ (e '' ball y₀ r))
          (closure (ch.flatSlice : Set _) ∩ ch.V) := by
        rintro z ⟨hzH, y, hyB, rfl⟩
        have hfy : f (e y) = y := e.symm_apply_apply y
        rw [hfy]
        have hyH : y ∈ (upperHalfSpace hn : Set _) := by
          rwa [preimage_normalHalfSpace_splitFirstEquiv hn]
        exact ⟨subset_closure ⟨hyH, hball_cl (ball_subset_closedBall hyB)⟩,
          hball_cl (ball_subset_closedBall hyB)⟩
      have hmid : ContinuousOn (fun z : H_sp ↦
          matrixToCLM (pushedMatrix ch a (f z)) - matrixToCLM (pushedMatrix ch a y₀))
          ((H : Set H_sp) ∩ (e '' ball y₀ r)) :=
        ((continuous_matrixToCLM.comp_continuousOn hã_cont).comp
          f.continuous.continuousOn hmaps).sub continuousOn_const
      let conjCLM : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
          (H_sp →L[ℝ] H_sp) :=
        (ContinuousLinearMap.compL ℝ H_sp (EuclideanSpace ℝ (Fin n)) H_sp
            (f.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] H_sp)).comp
          ((ContinuousLinearMap.compL ℝ H_sp (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin n))).flip (f : H_sp →L[ℝ] EuclideanSpace ℝ (Fin n)))
      have h1 := (conjCLM.continuous.comp_continuousOn hmid).aestronglyMeasurable
        (μ := (volume : Measure H_sp)) (H.isOpen.inter hUopen).measurableSet
      rw [Set.inter_comm, ← Measure.restrict_restrict hUopen.measurableSet] at h1
      exact ((aestronglyMeasurable_indicator_iff hUopen.measurableSet).2 h1).indicator
        H.isOpen.measurableSet
    · intro z
      by_cases hzH : z ∈ (H : Set H_sp)
      · rw [indicator_of_mem hzH]
        by_cases hzB : z ∈ e '' ball y₀ r
        · rw [indicator_of_mem hzB]
          rcases hzB with ⟨y, hyB, rfl⟩
          have hfy : f (e y) = y := e.symm_apply_apply y
          rw [hfy]
          have hyH : y ∈ (upperHalfSpace hn : Set _) := by
            rwa [preimage_normalHalfSpace_splitFirstEquiv hn]
          have hnorm_eq : ‖(f.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] H_sp) ∘L
              (matrixToCLM (pushedMatrix ch a y) - matrixToCLM (pushedMatrix ch a y₀)) ∘L
                (f : H_sp →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
              ‖matrixToCLM (pushedMatrix ch a y) - matrixToCLM (pushedMatrix ch a y₀)‖ := by
            refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _)
              fun ξ ↦ ?_
            change ‖f.symm ((matrixToCLM (pushedMatrix ch a y) -
              matrixToCLM (pushedMatrix ch a y₀)) (f ξ))‖ ≤ _
            rw [f.symm.norm_map]
            exact ((matrixToCLM (pushedMatrix ch a y) -
              matrixToCLM (pushedMatrix ch a y₀)).le_opNorm _).trans_eq (by rw [f.norm_map])
          exact hnorm_eq.trans (hosc y ⟨hyH, hyB⟩)
        · rw [indicator_of_notMem hzB, norm_zero]; exact hε.le
      · rw [indicator_of_notMem hzH, norm_zero]; exact hε.le
  have hw₁_E_hess_zero : ∀ᵐ y ∂volume.restrict (upperHalfSpace hn : Set _),
      y ∉ tsupport ζ → Wkp.iteratedGradient 1 w₁_E y = 0 := by
    obtain ⟨w_loc, hw_loc⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hζ_cd hζ_cpt v
    have hw₁_ind : (Wkp.value 2 w₁_E : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict (upperHalfSpace hn : Set _)]
          (ch.flatSlice : Set _).indicator (Wkp.value 2 w_loc) := by
      filter_upwards [hw₁_Eval,
        ae_restrict_of_ae ((ae_restrict_iff' ch.flatSlice.isOpen.measurableSet).1 hw_loc)]
        with y h1 h2
      rw [h1]
      by_cases hy : y ∈ (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n)))
      · simp only [indicator_of_mem hy, h2 hy]
      · simp only [indicator_of_notMem hy]
    have h1 := Wkp.iteratedGradient_ae_eq_indicator_of_isClosed (Omega := ch.flatSlice)
      (V := upperHalfSpace hn) (isClosed_tsupport ζ) (fun y hy ↦ ⟨hy.1, hζ_V hy.2⟩) 1
      (u := w_loc) (w := w₁_E)
      (by
        filter_upwards [hw_loc] with y hy hyK
        rw [hy, image_eq_zero_of_notMem_tsupport hyK, zero_mul]) hw₁_ind
    filter_upwards [h1,
      ae_restrict_of_ae ((ae_restrict_iff' ch.flatSlice.isOpen.measurableSet).1
        (Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul hζ_cd hw_loc))] with y h1y h2y hyK
    rw [h1y]
    by_cases hyF : y ∈ (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n)))
    · rw [indicator_of_mem hyF, h2y hyF]
      simp [image_eq_zero_of_notMem_tsupport hyK, leibnizRemainder_eq_zero_of_notMem_tsupport hyK]
    · exact indicator_of_notMem hyF _
  have hmp_symm : MeasurePreserving f (volume.restrict (H : Set H_sp))
      (volume.restrict (upperHalfSpace hn : Set _)) :=
    hHV ▸ f.measurePreserving.restrict_preimage (upperHalfSpace hn).isOpen.measurableSet
  have hh₁_ae : ((halfSpaceConstOp (p := (p : ℝ≥0∞)) A₀ w₁ -
        tracePerturbL H (p : ℝ≥0∞) B_H hB_Hm hε.le hB_Hε w₁.val :
          Lp ℝ (p : ℝ≥0∞) _) : H_sp → ℝ)
      =ᵐ[volume.restrict (H : Set H_sp)] fun z ↦
      Wkp.value 2 w₁_E (f z) -
        ((2 * π) ^ 2)⁻¹ * (ball y₀ r).indicator
          (fun y ↦ traceCLM ℝ (EuclideanSpace ℝ (Fin n))
            (matrixToCLM (pushedMatrix ch a y) ∘L Wkp.iteratedGradient 1 w₁_E y)) (f z) :=
    halfSpace_diff_op_ae_eq hHV hA₀_def hw₁_def hB_H_def hB_Hm hε.le hB_Hε hζ_supp
      hw₁_E_hess_zero hmp_symm
  have hh_mem : MemLp ((halfSpaceConstOp (p := (p : ℝ≥0∞)) A₀ w₁ -
        tracePerturbL H (p : ℝ≥0∞) B_H hB_Hm hε.le hB_Hε w₁.val :
          Lp ℝ (p : ℝ≥0∞) _) : H_sp → ℝ)
      (s : ℝ≥0∞) (volume.restrict (H : Set H_sp)) :=
    ((memLp_leibniz_rhs_halfSpace hps hgap ch ha_cont ha_ell hb hbβ hc hcγ hf_s u hu0 v hv_u
      hvPDE hball_cl hζ_cd hζ_cpt hζ_supp w₁_E hw₁_Eval).comp_measurePreserving hmp_symm).ae_eq
      (Filter.EventuallyEq.symm hh₁_ae)
  obtain ⟨w₂, hw₁₂⟩ := halfSpace_neumann_upgrade hp hs hlam' hA₀ hB_Hm hε.le hB_Hε
    hsmall_p hsmall_s w₁ hh_mem
  have hw₂_E0 : Wkp.firstOrder 1 (wkp2CompLinearIsometry e hUH w₂.val) ∈
      w1p0Submodule volume (upperHalfSpace hn) (s : ℝ≥0∞) :=
    (wkp2CompLinearIsometry_firstOrder_mem_w1p0_iff e hUH w₂.val).2
        (mem_zeroTraceW2pSubmodule.1 w₂.property)
  have hmp_e : MeasurePreserving e (volume.restrict (upperHalfSpace hn : Set _))
      (volume.restrict (H : Set H_sp)) :=
    hUH ▸ e.measurePreserving.restrict_preimage H.isOpen.measurableSet
  have hw₂_Eval : (Wkp.value 2 (wkp2CompLinearIsometry e hUH w₂.val) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (upperHalfSpace hn : Set _)]
        (ch.flatSlice : Set _).indicator (fun y ↦ ζ y * Wkp.value 2 v y) := by
    filter_upwards [wkp2CompLinearIsometry_value_ae e hUH w₂.val,
      hmp_e.quasiMeasurePreserving.ae hw₁₂,
      hmp_e.quasiMeasurePreserving.ae (wkp2CompLinearIsometry_value_ae f hHV w₁_E),
      hw₁_Eval] with y h1 h2 h3 h4
    rw [h1, ← h2, hw₁_def, h3]
    have hfy : f (e y) = y := e.symm_apply_apply y
    rw [hfy, h4]
  exact ⟨r, hr, hball_cl, ζ, hζ_cd, hζ_cpt, hζ_one, hζ_supp,
    wkp2CompLinearIsometry e hUH w₂.val, hw₂_E0, hw₂_Eval⟩

private lemma exists_chart_preimage_ball {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ch : C11Chart hn Omega x₀) {r : ℝ} (hr : 0 < r) :
    ∃ W : Opens (EuclideanSpace ℝ (Fin n)),
      x₀ ∈ (W : Set _) ∧ W ≤ ch.U ∧ ∀ x ∈ (W : Set _), ch.Φ x ∈ ball (ch.Φ x₀) (r / 2) := by
  have hW_open : IsOpen (ch.Φ ⁻¹' ball (ch.Φ x₀) (r / 2) ∩ (ch.U : Set _)) := by
    simpa only [Set.inter_comm] using
      ch.contDiffOn_Φ.continuousOn.isOpen_inter_preimage ch.U.isOpen isOpen_ball
  refine ⟨⟨ch.Φ ⁻¹' ball (ch.Φ x₀) (r / 2) ∩ ch.U, hW_open⟩, ?_, fun _ hx ↦ hx.2, fun _ hx ↦ hx.1⟩
  exact ⟨Metric.mem_ball_self (x := ch.Φ x₀) (half_pos hr), ch.mem_U⟩

private lemma exists_dom_pullback_from_flat {n : ℕ} {hn : 0 < n} {p s : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (s : ℝ≥0∞))] (hs : 1 < (s : ℝ≥0∞))
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ch : C11Chart hn Omega x₀)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega (p : ℝ≥0∞) 2)
    (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice (p : ℝ≥0∞) 2)
    (hv_u : (Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.flatSlice]
      fun y ↦ Wkp.value 2 u (ch.Ψ y))
    {r : ℝ} (hball_cl : closedBall (ch.Φ x₀) r ⊆ (ch.V : Set _))
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ ball (ch.Φ x₀) r)
    (w₂_E : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) (upperHalfSpace hn) (s : ℝ≥0∞) 2)
    (hw₂_E0 : Wkp.firstOrder 1 w₂_E ∈ w1p0Submodule volume (upperHalfSpace hn) (s : ℝ≥0∞))
    (hw₂_Eval : (Wkp.value 2 w₂_E : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (upperHalfSpace hn : Set _)]
        (ch.flatSlice : Set _).indicator (fun y ↦ ζ y * Wkp.value 2 v y)) :
    ∃ w_dom : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.domainSlice (s : ℝ≥0∞) 2,
      Wkp.firstOrder 1 w_dom ∈ w1p0Submodule volume ch.domainSlice (s : ℝ≥0∞) ∧
      (Wkp.value 2 w_dom : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict ch.domainSlice] fun x ↦ ζ (ch.Φ x) * Wkp.value 2 u x := by
  have hζ_V : tsupport ζ ⊆ (ch.V : Set (EuclideanSpace ℝ (Fin n))) :=
    hζ_supp.trans (ball_subset_closedBall.trans hball_cl)
  have hflat_le : ch.flatSlice ≤ upperHalfSpace hn := inf_le_left
  obtain ⟨w₂_flat, hw₂_flat_eq⟩ :
      ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice (s : ℝ≥0∞) 2,
        w = Wkp.restrictL hflat_le 2 w₂_E := ⟨_, rfl⟩
  have hw₂_flat0 : Wkp.firstOrder 1 w₂_flat ∈ w1p0Submodule volume ch.flatSlice (s : ℝ≥0∞) := by
    have hfo : Wkp.firstOrder 1 w₂_flat = W1p.restrictL hflat_le (Wkp.firstOrder 1 w₂_E) := by
      refine W1p.ext_value (Lp.ext ?_)
      rw [Wkp.value_firstOrder, hw₂_flat_eq]
      filter_upwards [Wkp.value_restrictL_ae hflat_le 2 w₂_E,
        W1p.value_restrictL_ae hflat_le (Wkp.firstOrder 1 w₂_E)] with y h1 h2
      rw [h1, h2, Wkp.value_firstOrder]
    rw [hfo]
    refine W1p.restrictL_mem_w1p0Submodule_of_isCompact hζ_cpt.isCompact hζ_V hw₂_E0 ?_
    filter_upwards [hw₂_Eval] with y hy hyK
    rw [Wkp.value_firstOrder, hy]
    by_cases hyF : y ∈ (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n)))
    · rw [indicator_of_mem hyF, image_eq_zero_of_notMem_tsupport hyK, zero_mul]
    · exact indicator_of_notMem hyF _
  have hΦ_diff : DifferentiableOn ℝ ch.Φ ch.domainSlice :=
    (ch.contDiffOn_Φ.mono inf_le_right).differentiableOn one_ne_zero
  have hΦ_inj : InjOn ch.Φ ch.domainSlice := ch.injOn_Φ.mono inf_le_right
  have hΦ_L : ∀ x ∈ (ch.domainSlice : Set _), ‖fderiv ℝ ch.Φ x‖ ≤ ch.L :=
    fun x hx ↦ ch.norm_fderiv_Φ_le x hx.2
  have hΦ_det : ∀ x ∈ (ch.domainSlice : Set _), ch.c ≤ |(fderiv ℝ ch.Φ x).det| :=
    fun x hx ↦ ch.le_abs_det_Φ x hx.2
  obtain ⟨w_dom, hw_dom_fo, hw_dom_val, -, -, -⟩ := exists_wkp2_comp_c11 hs ENNReal.coe_ne_top
    (ch.contDiffOn_Φ.mono inf_le_right) hΦ_inj ch.mapsTo_Φ_slice ch.L_pos.le hΦ_L ch.c_pos
    hΦ_det (ch.lipschitz_fderiv_Φ.mono inf_le_right) w₂_flat
  have hw_dom0 : Wkp.firstOrder 1 w_dom ∈ w1p0Submodule volume ch.domainSlice (s : ℝ≥0∞) := by
    rw [hw_dom_fo]
    exact W1p.compL_mem_w1p0Submodule_of_leftInvOn ch.Φ ENNReal.coe_ne_top hΦ_diff hΦ_inj
      ch.mapsTo_Φ_slice hΦ_L ch.c_pos hΦ_det (ch.contDiffOn_Ψ.continuousOn.mono inf_le_right)
      ch.mapsTo_Ψ_slice (ch.leftInvOn.mono inf_le_right) hw₂_flat0
  have hmapΦ : (volume.restrict (ch.domainSlice : Set _)).map ch.Φ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.flatSlice : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume ch.domainSlice.isOpen
      hΦ_diff hΦ_inj ch.mapsTo_Φ_slice ch.c_pos hΦ_det
  have haeΦ : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ y ∂volume.restrict ch.flatSlice, P y) →
        ∀ᵐ x ∂volume.restrict ch.domainSlice, P (ch.Φ x) :=
    fun hP ↦ ae_comp_of_map_absolutelyContinuous
      (hΦ_diff.continuousOn.aemeasurable ch.domainSlice.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul hmapΦ) hP
  have hw_dom_ae : (Wkp.value 2 w_dom : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict ch.domainSlice] fun x ↦ ζ (ch.Φ x) * Wkp.value 2 u x := by
    have hflat_ae : (Wkp.value 2 w₂_flat : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict ch.flatSlice] fun y ↦ ζ y * Wkp.value 2 u (ch.Ψ y) := by
      rw [hw₂_flat_eq]
      filter_upwards [Wkp.value_restrictL_ae hflat_le 2 w₂_E,
        ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hflat_le) hw₂_Eval,
        hv_u, ae_restrict_mem ch.flatSlice.isOpen.measurableSet] with y h1 h2 h3 hyF
      rw [h1, h2, indicator_of_mem hyF, h3]
    filter_upwards [hw_dom_val, haeΦ hflat_ae,
      ae_restrict_mem ch.domainSlice.isOpen.measurableSet] with x h1 h2 hx
    rw [h1, h2, ch.psi_phi hx.2]
  exact ⟨w_dom, hw_dom0, hw_dom_ae⟩

/-- Pull back a `W^{2,s}(H⁺) ∩ W^{1,s}_0(H⁺)` localized cutoff solution along a `C^{1,1}` chart to
a local `W^{2,s}(Ω ∩ W)` representative and a global `W^{1,s}_0(Ω)` representative on `Ω ∩ W`. -/
private lemma exists_pullback_from_flat {n : ℕ} {hn : 0 < n} {p s : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (s : ℝ≥0∞))] (hs : 1 < (s : ℝ≥0∞))
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ch : C11Chart hn Omega x₀)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega (p : ℝ≥0∞) 2)
    (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.flatSlice (p : ℝ≥0∞) 2)
    (hv_u : (Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.flatSlice]
      fun y ↦ Wkp.value 2 u (ch.Ψ y))
    {r : ℝ} (hr : 0 < r) (hball_cl : closedBall (ch.Φ x₀) r ⊆ (ch.V : Set _))
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ_cpt : HasCompactSupport ζ)
    (hζ_one : closedBall (ch.Φ x₀) (r / 2) ⊆ interior (ζ ⁻¹' {1}))
    (hζ_supp : tsupport ζ ⊆ ball (ch.Φ x₀) r)
    (w₂_E : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) (upperHalfSpace hn) (s : ℝ≥0∞) 2)
    (hw₂_E0 : Wkp.firstOrder 1 w₂_E ∈ w1p0Submodule volume (upperHalfSpace hn) (s : ℝ≥0∞))
    (hw₂_Eval : (Wkp.value 2 w₂_E : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (upperHalfSpace hn : Set _)]
        (ch.flatSlice : Set _).indicator (fun y ↦ ζ y * Wkp.value 2 v y)) :
    ∃ (W : Opens (EuclideanSpace ℝ (Fin n))), x₀ ∈ (W : Set _) ∧ W ≤ ch.U ∧
      (∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) (Omega ⊓ W) (s : ℝ≥0∞) 2,
        (Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[volume.restrict ((Omega ⊓ W : Opens _) : Set _)] Wkp.value 2 u) ∧
      (∃ g : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega (s : ℝ≥0∞),
        g ∈ w1p0Submodule volume Omega (s : ℝ≥0∞) ∧
        (W1p.value g : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[volume.restrict ((Omega ⊓ W : Opens _) : Set _)] Wkp.value 2 u) := by
  have hdom : ch.domainSlice ≤ Omega := inf_le_left
  obtain ⟨w_dom, hw_dom0, hw_dom_ae⟩ :=
    exists_dom_pullback_from_flat hs ch u v hv_u hball_cl hζ_cpt hζ_supp w₂_E hw₂_E0 hw₂_Eval
  obtain ⟨g_ext, hg_ext_eq⟩ :
      ∃ g : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega (s : ℝ≥0∞),
        g = W1p0.extendByZeroL hdom ⟨Wkp.firstOrder 1 w_dom, hw_dom0⟩ := ⟨_, rfl⟩
  obtain ⟨W, hx₀W, hWU, hW_ball⟩ := exists_chart_preimage_ball ch hr
  have hOW_dom : Omega ⊓ W ≤ ch.domainSlice := fun _ hx ↦ ⟨hx.1, hWU hx.2⟩
  have hw_part : ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) (Omega ⊓ W)
      (s : ℝ≥0∞) 2,
      (Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict ((Omega ⊓ W : Opens _) : Set _)] Wkp.value 2 u := by
    refine ⟨Wkp.restrictL hOW_dom 2 w_dom, ?_⟩
    filter_upwards [Wkp.value_restrictL_ae hOW_dom 2 w_dom,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hOW_dom) hw_dom_ae,
      ae_restrict_mem (Omega ⊓ W).isOpen.measurableSet] with x h1 h2 hx
    have hζx : ζ (ch.Φ x) = 1 := interior_subset (hζ_one (ball_subset_closedBall (hW_ball x hx.2)))
    rw [h1, h2, hζx, one_mul]
  have hg_part : ∃ g : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega (s : ℝ≥0∞),
      g ∈ w1p0Submodule volume Omega (s : ℝ≥0∞) ∧
      (W1p.value g : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict ((Omega ⊓ W : Opens _) : Set _)] Wkp.value 2 u := by
    refine ⟨g_ext.val, g_ext.property, ?_⟩
    rw [hg_ext_eq, W1p0.value_extendByZeroL]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (inf_le_left : Omega ⊓ W ≤ Omega))
        (coeFn_extendByZeroLpₗᵢ ℝ ch.domainSlice.isOpen.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr hdom) (W1p.value (Wkp.firstOrder 1 w_dom))),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hOW_dom) hw_dom_ae,
      ae_restrict_mem (Omega ⊓ W).isOpen.measurableSet] with x h1 h2 hx
    have hζx : ζ (ch.Φ x) = 1 := interior_subset (hζ_one (ball_subset_closedBall (hW_ball x hx.2)))
    rw [h1, indicator_of_mem (hOW_dom hx), Wkp.value_firstOrder, h2, hζx, one_mul]
  exact ⟨W, hx₀W, hWU, hw_part, hg_part⟩

/-- Local boundary one-step regularity bootstrap around `x₀ ∈ frontier Ω`, returning an open
neighborhood `W ⊆ ch.U` of `x₀`, a local `W^{2,s}(Ω ∩ W)` representative, and a global
`W^{1,s}_0(Ω)` function agreeing with `u` on `Ω ∩ W`. -/
theorem exists_boundary_bootstrap_step {n : ℕ} {hn : 0 < n} {p s : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (s : ℝ≥0∞))]
    (hp : 1 < (p : ℝ≥0∞)) (hs : 1 < (s : ℝ≥0∞))
    (hps : p ≤ s) (hgap : (p : ℝ)⁻¹ - (s : ℝ)⁻¹ < (n : ℝ)⁻¹)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (ch : C11Chart hn Omega x₀)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_s : MemLp f (s : ℝ≥0∞) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega (p : ℝ≥0∞) 2)
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega (p : ℝ≥0∞))
    (hPDE : strongNonDivergenceOp a b c u =ᵐ[volume.restrict (Omega : Set _)] f) :
    ∃ (W : Opens (EuclideanSpace ℝ (Fin n))), x₀ ∈ (W : Set _) ∧ W ≤ ch.U ∧
      (∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) (Omega ⊓ W) (s : ℝ≥0∞) 2,
        (Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[volume.restrict ((Omega ⊓ W : Opens _) : Set _)] Wkp.value 2 u) ∧
      (∃ g : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega (s : ℝ≥0∞),
        g ∈ w1p0Submodule volume Omega (s : ℝ≥0∞) ∧
        (W1p.value g : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[volume.restrict ((Omega ⊓ W : Opens _) : Set _)] Wkp.value 2 u) := by
  have hdom : ch.domainSlice ≤ Omega := inf_le_left
  let u_dom : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ch.domainSlice (p : ℝ≥0∞) 2 :=
    Wkp.restrictL hdom 2 u
  obtain ⟨v, -, hv_val, -, -, -⟩ := exists_wkp2_comp_c11 hp ENNReal.coe_ne_top
    (ch.contDiffOn_Ψ.mono inf_le_right) (ch.injOn_Ψ.mono inf_le_right) ch.mapsTo_Ψ_slice
    ch.L_pos.le (fun y hy ↦ ch.norm_fderiv_Ψ_le y hy.2) ch.c_pos
    (fun y hy ↦ ch.le_abs_det_Ψ y hy.2) (ch.lipschitz_fderiv_Ψ.mono inf_le_right) u_dom
  have hmapΨ : (volume.restrict (ch.flatSlice : Set _)).map ch.Ψ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.domainSlice : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume ch.flatSlice.isOpen
      ((ch.contDiffOn_Ψ.mono inf_le_right).differentiableOn one_ne_zero)
      (ch.injOn_Ψ.mono inf_le_right) ch.mapsTo_Ψ_slice ch.c_pos
      (fun y hy ↦ ch.le_abs_det_Ψ y hy.2)
  have haeΨ : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ x ∂volume.restrict ch.domainSlice, P x) →
        ∀ᵐ y ∂volume.restrict ch.flatSlice, P (ch.Ψ y) :=
    fun hP ↦ ae_comp_of_map_absolutelyContinuous
      ((ch.contDiffOn_Ψ.mono inf_le_right).continuousOn.aemeasurable
        ch.flatSlice.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul hmapΨ) hP
  have hv_u : (Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ch.flatSlice]
      fun y ↦ Wkp.value 2 u (ch.Ψ y) := by
    filter_upwards [hv_val, haeΨ (Wkp.value_restrictL_ae hdom 2 u)] with y h1 h2
    exact h1.trans h2
  have hvPDE : strongNonDivergenceOp (pushedMatrix ch a) (pushedDrift ch a b) (c ∘ ch.Ψ) v
      =ᵐ[volume.restrict ch.flatSlice] fun y ↦ f (ch.Ψ y) := by
    have hcomp := strongNonDivergenceOp_c11_comp_ae hp ENNReal.coe_ne_top ch a b c u_dom v hv_val
    have hdom_PDE : strongNonDivergenceOp a b c u_dom =ᵐ[volume.restrict ch.domainSlice] f := by
      have hlo : Wkp.lowerOrder 1 u_dom = Wkp.restrictL hdom 1 (Wkp.lowerOrder 1 u) :=
        Wkp.lowerOrder_restrictL hdom 1 u
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hdom) hPDE,
        Wkp.value_restrictL_ae hdom 2 u,
        Wkp.iteratedGradient_restrictL_ae hdom 0 (Wkp.lowerOrder 1 u),
        Wkp.iteratedGradient_restrictL_ae hdom 1 u] with x hpx h1 h2 h3
      rw [strongNonDivergenceOp_apply, ← hpx, strongNonDivergenceOp_apply, h1, hlo, h2, h3]
    exact hcomp.trans (haeΨ hdom_PDE)
  have hy₀_cl : ch.Φ x₀ ∈ closure (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))) := by
    have hΦ_at : ContinuousAt ch.Φ x₀ :=
      ch.contDiffOn_Φ.continuousOn.continuousAt (ch.U.isOpen.mem_nhds ch.mem_U)
    have hmem : x₀ ∈ closure (ch.domainSlice : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [mem_closure_iff_nhds]
      intro s hs
      obtain ⟨x, hx, hxΩ⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hx₀)
        (s ∩ ch.U) (Filter.inter_mem hs (ch.U.isOpen.mem_nhds ch.mem_U))
      exact ⟨x, hx.1, hxΩ, hx.2⟩
    exact closure_mono (ch.mapsTo_Φ_slice.image_subset) (mem_closure_image hΦ_at hmem)
  obtain ⟨r, hr, hball_cl, ζ, -, hζ_cpt, hζ_one, hζ_supp, w₂_E, hw₂_E0, hw₂_Eval⟩ :=
    exists_flat_halfSpace_upgrade hp hs hps hgap ch ha_cont ha_ell hb hbβ hc hcγ hf_s u hu0 v
      hv_u hvPDE hy₀_cl
  exact exists_pullback_from_flat hs ch u v hv_u hr hball_cl hζ_cpt hζ_one hζ_supp w₂_E hw₂_E0
    hw₂_Eval

end BoundaryBootstrap

end TauCeti.PDE.DirichletW2p

end
