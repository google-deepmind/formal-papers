module

public import PaperLib.Analysis.EllipticPDE.DirichletFlattening
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.PDE.NeumannSemigroup.Basic
public import TauCeti.Analysis.PDE.Regularity.Basic
public import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient

import PaperLib.Analysis.PolyhedralSteklovRegularity.DgjkHalfTrace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Local Chart Pullback and Half-Space Difference-Quotient Helpers for Neumann Regularity

This internal support module provides three reusable ingredients for local boundary `H²` regularity
of the homogeneous Neumann resolvent on bounded `C^{1,1}` domains:

1. Uniform `L²` bounds on tangential difference quotients in `upperHalfSpace hn` without zero
   boundary conditions (by even reflection across `{y₀ = 0}`).
2. Extension by zero in `W^{1,2}` across a closed support set.
3. The pulled-back divergence-form matrix `|det DΨ(y)| · DΦ(Ψ y) DΦ(Ψ y)ᵀ` in a `C^{1,1}`
   boundary-flattening chart, its uniform ellipticity and local Lipschitz regularity, and the
   transformed weak Neumann equation on `ch.flatSlice`.
-/

public section

noncomputable section

namespace TauCeti.PDE.NeumannChart

open Filter InnerProductSpace _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

/-! ### Tangential difference-quotient bound on `upperHalfSpace` -/

section UpperHalfSpaceDQ

lemma mapsTo_add_tangential_upperHalfSpace {d : ℕ} (hn : 0 < d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ⟨0, hn⟩ = 0) (t : ℝ) :
    MapsTo (· + t • w) (DirichletW2p.upperHalfSpace hn) (DirichletW2p.upperHalfSpace hn) := by
  intro y hy
  rw [DirichletW2p.mem_upperHalfSpace] at hy ⊢
  simp [hw, hy]

private lemma preimage_upperHalfSpace_splitFirstEquiv_symm {d : ℕ} (hn : 0 < d) :
    (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _) =
      (DirichletW2p.splitFirstEquiv hn).symm.toAffineIsometryEquiv ⁻¹'
        (DirichletW2p.upperHalfSpace hn : Set (EuclideanSpace ℝ (Fin d))) := by
  ext x
  have hpre := DirichletW2p.preimage_normalHalfSpace_splitFirstEquiv hn
  change x ∈ (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _) ↔
    (DirichletW2p.splitFirstEquiv hn).symm x ∈
      (DirichletW2p.upperHalfSpace hn : Set (EuclideanSpace ℝ (Fin d)))
  rw [hpre, Set.mem_preimage, (DirichletW2p.splitFirstEquiv hn).apply_symm_apply]

/-- Transport from `upperHalfSpace hn` to `normalHalfSpace 0` in `ℝ × ℝ^{d-1}`. -/
private def pullUpperHalfSpace {d : ℕ} (hn : 0 < d)
    (u : W1p volume (DirichletW2p.upperHalfSpace hn) 2) :
    W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 :=
  W1p.compAffineIsometryEquivL (DirichletW2p.splitFirstEquiv hn).symm.toAffineIsometryEquiv
    (preimage_upperHalfSpace_splitFirstEquiv_symm hn) u

private lemma measurePreserving_splitFirstEquiv_symm {d : ℕ} (hn : 0 < d) :
    MeasurePreserving (DirichletW2p.splitFirstEquiv hn).symm
      (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _))
      (volume.restrict (DirichletW2p.upperHalfSpace hn : Set (EuclideanSpace ℝ (Fin d)))) :=
  preimage_upperHalfSpace_splitFirstEquiv_symm hn ▸
    (DirichletW2p.splitFirstEquiv hn).symm.measurePreserving.restrict_preimage
      (DirichletW2p.upperHalfSpace hn).isOpen.measurableSet

private lemma value_pullUpperHalfSpace_ae {d : ℕ} (hn : 0 < d)
    (u : W1p volume (DirichletW2p.upperHalfSpace hn) 2) :
    (W1p.value (pullUpperHalfSpace hn u) : _ → ℝ) =ᵐ[volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)]
      fun x ↦ W1p.value u ((DirichletW2p.splitFirstEquiv hn).symm x) := by
  simpa only [pullUpperHalfSpace, LinearIsometryEquiv.coe_toAffineIsometryEquiv] using
    W1p.value_compAffineIsometryEquivL_ae
      (DirichletW2p.splitFirstEquiv hn).symm.toAffineIsometryEquiv
      (preimage_upperHalfSpace_splitFirstEquiv_symm hn) u

private lemma norm_value_restrictL_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω₁ Ω₂ : Opens E} (h : Ω₁ ≤ Ω₂) (u : W1p volume Ω₂ 2) :
    ‖W1p.value (W1p.restrictL h u)‖ ≤ ‖W1p.value u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  rw [eLpNorm_congr_ae (W1p.value_restrictL_ae h u)]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl)

/-- Uniform `L²` bound for tangential difference quotients on `upperHalfSpace hn` without zero
boundary values, obtained by even reflection across `{y₀ = 0}`. -/
lemma norm_value_differenceQuotient_upperHalfSpace_le {d : ℕ} (hn : 0 < d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ⟨0, hn⟩ = 0) (t : ℝ)
    (hmaps : MapsTo (· + t • w)
      (DirichletW2p.upperHalfSpace hn) (DirichletW2p.upperHalfSpace hn))
    (u : W1p volume (DirichletW2p.upperHalfSpace hn) 2) :
    ‖W1p.value (W1p.differenceQuotient le_rfl w t hmaps u)‖ ≤
      2 * ‖w‖ * ‖W1p.gradient u‖ := by
  let e := DirichletW2p.splitFirstEquiv hn
  let v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) := e w
  have hv_fst : v.fst = 0 := by
    change (DirichletW2p.splitFirstEquiv hn w).fst = 0
    rw [DirichletW2p.splitFirstEquiv_fst]; exact hw
  have hv_norm : ‖v‖ = ‖w‖ := e.norm_map w
  let u₀ := pullUpperHalfSpace hn u
  let U : W1p volume (⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) 2 :=
    W1p.extendByReflectionL 0 u₀
  have htop : MapsTo (· + t • v)
      (⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) ⊤ := mapsTo_univ _ _
  have hpull_dq : pullUpperHalfSpace hn (W1p.differenceQuotient le_rfl w t hmaps u) =
      W1p.restrictL (le_top (a := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0))
        (W1p.differenceQuotient le_rfl v t htop U) := by
    refine W1p.ext_value (Lp.ext ?_)
    have hmpE := measurePreserving_splitFirstEquiv_symm hn
    have hmpT : MeasurePreserving (· + t • v)
        (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _))
        (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)) := by
      have heq : (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _) =
          (· + t • v) ⁻¹' (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _) := by
        ext x; simp [mem_normalHalfSpace, hv_fst]
      simpa only [← heq] using (measurePreserving_add_right volume (t • v)).restrict_preimage
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0).isOpen.measurableSet
    have hUval : W1p.value U =ᵐ[volume.restrict
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)] W1p.value u₀ := by
      have h := W1p.value_restrictL_ae
        (le_top (a := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0)) U
      rw [W1p.restrictL_extendByReflectionL] at h
      exact h.symm
    have hdq_top := W1p.value_differenceQuotient_ae le_rfl v t htop U
    simp only [Opens.coe_top, Measure.restrict_univ] at hdq_top
    filter_upwards [value_pullUpperHalfSpace_ae hn (W1p.differenceQuotient le_rfl w t hmaps u),
      hmpE.quasiMeasurePreserving.ae_eq_comp (W1p.value_differenceQuotient_ae le_rfl w t hmaps u),
      W1p.value_restrictL_ae (le_top (a := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0))
        (W1p.differenceQuotient le_rfl v t htop U),
      ae_restrict_of_ae hdq_top, hUval, hmpT.quasiMeasurePreserving.ae_eq_comp hUval,
      value_pullUpperHalfSpace_ae hn u,
      hmpT.quasiMeasurePreserving.ae_eq_comp (value_pullUpperHalfSpace_ae hn u)]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    simp only [Function.comp_apply] at h2 h6 h8
    have hx : e.symm (x + t • v) = e.symm x + t • w := by
      rw [map_add, map_smul, e.symm_apply_apply]
    rw [h1, h3, h4, h5, h6, h2, h7, h8, hx]
  calc ‖W1p.value (W1p.differenceQuotient le_rfl w t hmaps u)‖
      = ‖W1p.value (pullUpperHalfSpace hn (W1p.differenceQuotient le_rfl w t hmaps u))‖ :=
        (W1p.norm_value_compAffineIsometryEquivL _ _ _).symm
    _ = ‖W1p.value (W1p.restrictL
          (le_top (a := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0))
          (W1p.differenceQuotient le_rfl v t htop U))‖ := by rw [hpull_dq]
    _ ≤ ‖W1p.value (W1p.differenceQuotient le_rfl v t htop U)‖ :=
        norm_value_restrictL_le _ _
    _ ≤ ‖v‖ * ‖W1p.gradient U‖ :=
        W1p.norm_value_differenceQuotient_le ENNReal.ofNat_ne_top v t U
    _ ≤ ‖w‖ * (2 * ‖W1p.gradient u₀‖) := by
        rw [hv_norm]
        exact mul_le_mul_of_nonneg_left (norm_gradient_extendByReflectionL_le u₀) (norm_nonneg w)
    _ = 2 * ‖w‖ * ‖W1p.gradient u‖ := by
        rw [show ‖W1p.gradient u₀‖ = ‖W1p.gradient u‖ from
          W1p.norm_gradient_compAffineIsometryEquivL _ _ u]; ring

/-- Extend a `W^{1,2}(Ω₁)` function vanishing a.e. outside a closed set `K` (`Ω₂ ∩ K ⊆ Ω₁`) by zero
to `W^{1,2}(Ω₂)`. -/
lemma exists_w1p_extendByZero_of_isClosed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω₁ Ω₂ : Opens E} {K : Set E} (hK : IsClosed K)
    (hKsub : (Ω₂ : Set E) ∩ K ⊆ (Ω₁ : Set E)) (u : W1p volume Ω₁ 2)
    (hu : ∀ᵐ x ∂volume.restrict (Ω₁ : Set E), x ∉ K → W1p.value u x = 0) :
    ∃ w : W1p volume Ω₂ 2,
      (W1p.value w : E → ℝ) =ᵐ[volume.restrict (Ω₂ : Set E)] (Ω₁ : Set E).indicator (W1p.value u) ∧
      (W1p.gradient w : E → E) =ᵐ[volume.restrict (Ω₂ : Set E)]
        (Ω₁ : Set E).indicator (W1p.gradient u) := by
  let u_wkp : Wkp volume Ω₁ 2 1 := u
  have hu' : ∀ᵐ x ∂volume.restrict (Ω₁ : Set E), x ∉ K → Wkp.value 1 u_wkp x = 0 := by
    simpa only [Wkp.value_one] using hu
  obtain ⟨w_wkp, hw_val⟩ := Wkp.exists_value_ae_eq_indicator_of_isClosed hK hKsub 1 u_wkp hu'
  have hw_grad := Wkp.iteratedGradient_ae_eq_indicator_of_isClosed hK hKsub 0 hu' hw_val
  refine ⟨w_wkp, by simpa only [Wkp.value_one] using hw_val,
    by simpa only [Wkp.iteratedGradient_zero] using hw_grad⟩

end UpperHalfSpaceDQ

/-! ### Pulled-back divergence-form matrix in a `C^{1,1}` chart -/

section ChartMatrix

/-- Divergence-form principal matrix `|det DΨ(y)| · DΦ(Ψ y) DΦ(Ψ y)ᵀ` in flattened chart
coordinates. -/
def neumannChartMatrix {d : ℕ} {hn : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (ch : DirichletW2p.C11Chart hn Ω x₀) (y : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  |(fderiv ℝ ch.Ψ y).det| • DirichletW2p.pushedMatrix ch (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) y

lemma neumannChartMatrix_bilinear {d : ℕ} {hn : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (ch : DirichletW2p.C11Chart hn Ω x₀) (y η ξ : EuclideanSpace ℝ (Fin d)) :
    matrixBilinearForm (neumannChartMatrix ch y) η ξ =
      |(fderiv ℝ ch.Ψ y).det| *
        ⟪(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint η, (fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ⟫_ℝ := by
  rw [neumannChartMatrix, matrixBilinearForm_smul_apply,
    DirichletW2p.pushedMatrix_bilinear ch (fun _ ↦ 1) y η ξ, matrixBilinearForm_apply]
  simp [Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private lemma exists_det_bound_and_lipschitz_on_ball {d : ℕ} (R : ℝ) :
    ∃ (M_det : ℝ) (K_det : ℝ≥0), 0 < M_det ∧
      (∀ T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d), ‖T‖ ≤ R → |T.det| ≤ M_det) ∧
      LipschitzOnWith K_det
        (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ |T.det|)
        (closedBall 0 R) := by
  have hcd : ContDiff ℝ 1 (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
      T.det) := ContinuousLinearMap.contDiff_det
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
      (continuous_abs.comp hcd.continuous).continuousOn
  obtain ⟨K0, hK0⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
      (hcd.continuous_fderiv one_ne_zero).continuousOn
  have hlip : LipschitzOnWith K0.toNNReal
      (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ T.det)
      (closedBall 0 R) := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun T _ ↦ hcd.differentiable one_ne_zero T) (fun T hT ↦ ?_) (convex_closedBall 0 R)
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hK0 T hT).trans (Real.le_coe_toNNReal K0)
  have habs_lip : LipschitzWith 1 (abs : ℝ → ℝ) := LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub a b
  refine ⟨max M0 1, 1 * K0.toNNReal, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun T hT ↦ ?_, habs_lip.comp_lipschitzOnWith hlip⟩
  have hle := hM0 T (by simpa [mem_closedBall, dist_zero_right] using hT)
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_abs] at hle
  exact hle.trans (le_max_left _ _)

lemma neumannChartMatrix_uniformlyEllipticOn {d : ℕ} {hn : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (ch : DirichletW2p.C11Chart hn Ω x₀) :
    ∃ M_det : ℝ, 0 < M_det ∧
      (∀ y ∈ (ch.V : Set _), |(fderiv ℝ ch.Ψ y).det| ≤ M_det) ∧
      UniformlyEllipticOn (ch.V : Set _) (neumannChartMatrix ch)
        (ch.c / ch.L ^ 2) (M_det * ch.L ^ 2) := by
  obtain ⟨M_det, _, hMpos, hMdet, _⟩ := exists_det_bound_and_lipschitz_on_ball (d := d) ch.L
  have hLsq : 0 < ch.L ^ 2 := sq_pos_of_pos ch.L_pos
  have hL1 : 1 ≤ ch.L := by
    have hy₀ := ch.mapsTo_Φ ch.mem_U
    have : Nonempty (Fin d) := ⟨⟨0, hn⟩⟩
    have hid : (1 : ℝ) ≤ ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ := by simp
    have hmul : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ ch.L * ch.L := by
      rw [← ch.fderiv_Φ_comp_fderiv_Ψ hy₀]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (ch.norm_fderiv_Φ_le _ (ch.mapsTo_Ψ hy₀)) (ch.norm_fderiv_Ψ_le _ hy₀)
          (norm_nonneg _) ch.L_pos.le)
    nlinarith [ch.L_pos]
  have hc_le_M : ch.c ≤ M_det :=
    (ch.le_abs_det_Ψ _ (ch.mapsTo_Φ ch.mem_U)).trans
      (hMdet _ (ch.norm_fderiv_Ψ_le _ (ch.mapsTo_Φ ch.mem_U)))
  refine ⟨M_det, hMpos, fun y hy ↦ hMdet _ (ch.norm_fderiv_Ψ_le y hy), ?_⟩
  rw [uniformlyEllipticOn_iff]
  refine ⟨div_pos ch.c_pos hLsq, ?_, fun y hy ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · rw [div_le_iff₀ hLsq]
    have h1 : 1 ≤ ch.L ^ 2 := by nlinarith
    calc ch.c ≤ M_det := hc_le_M
      _ = M_det * 1 * 1 := by ring
      _ ≤ M_det * ch.L ^ 2 * ch.L ^ 2 := by gcongr
  · rw [Matrix.toQuadraticForm'_apply, ← matrixBilinearForm_apply,
      neumannChartMatrix_bilinear, real_inner_self_eq_norm_sq]
    have hge := ch.norm_adjoint_fderiv_Φ_ge hy ξ
    have hnorm_sq : ‖ξ‖ ^ 2 / ch.L ^ 2 ≤ ‖(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ‖ ^ 2 := by
      rw [div_le_iff₀ hLsq]
      nlinarith [norm_nonneg ξ, norm_nonneg ((fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ)]
    calc ch.c / ch.L ^ 2 * ‖ξ‖ ^ 2 = ch.c * (‖ξ‖ ^ 2 / ch.L ^ 2) := by ring
      _ ≤ |(fderiv ℝ ch.Ψ y).det| * ‖(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ‖ ^ 2 :=
          mul_le_mul (ch.le_abs_det_Ψ y hy) hnorm_sq (by positivity) (abs_nonneg _)
  · rw [← matrixBilinearForm_apply, neumannChartMatrix_bilinear, abs_mul, abs_abs]
    have hA : ‖(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint‖ ≤ ch.L := by
      rw [LinearIsometryEquiv.norm_map]; exact ch.norm_fderiv_Φ_le _ (ch.mapsTo_Ψ hy)
    have hη := (ContinuousLinearMap.le_opNorm _ η).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have hξ := (ContinuousLinearMap.le_opNorm _ ξ).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    calc |(fderiv ℝ ch.Ψ y).det| *
            |⟪(fderiv ℝ ch.Φ (ch.Ψ y)).adjoint η, (fderiv ℝ ch.Φ (ch.Ψ y)).adjoint ξ⟫_ℝ|
        ≤ M_det * ((ch.L * ‖η‖) * (ch.L * ‖ξ‖)) :=
          mul_le_mul (hMdet _ (ch.norm_fderiv_Ψ_le y hy))
            ((abs_real_inner_le_norm _ _).trans (mul_le_mul hη hξ (norm_nonneg _) (by positivity)))
            (abs_nonneg _) hMpos.le
      _ = M_det * ch.L ^ 2 * ‖η‖ * ‖ξ‖ := by ring

lemma neumannChartMatrix_locallyLipschitzOn {d : ℕ} {hn : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (ch : DirichletW2p.C11Chart hn Ω x₀) :
    LocallyLipschitzOn (ch.V : Set _) (fun y ↦ matrixBilinearForm (neumannChartMatrix ch y)) := by
  obtain ⟨M_det, K_det, hMpos, hMdet, hKdet⟩ :=
    exists_det_bound_and_lipschitz_on_ball (d := d) ch.L
  intro y₀ hy₀
  obtain ⟨ρ, hρ, hB⟩ := Metric.isOpen_iff.mp ch.V.isOpen y₀ hy₀
  have hΨ_lip : LipschitzOnWith ch.L.toNNReal ch.Ψ (ball y₀ ρ) := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦ (ch.contDiffOn_Ψ.differentiableOn one_ne_zero y (hB hy)).differentiableAt
        (ch.V.isOpen.mem_nhds (hB hy)))
      (fun y hy ↦ ?_) (convex_ball y₀ ρ)
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (ch.norm_fderiv_Ψ_le y (hB hy)).trans (Real.le_coe_toNNReal _)
  have hdet_lip : LipschitzOnWith (K_det * ch.K) (fun y ↦ |(fderiv ℝ ch.Ψ y).det|) (ball y₀ ρ) :=
    hKdet.comp (ch.lipschitz_fderiv_Ψ.mono hB) fun y hy ↦ by
      simpa [mem_closedBall, dist_zero_right] using ch.norm_fderiv_Ψ_le y (hB hy)
  have hDΦ_lip : LipschitzOnWith (ch.K * ch.L.toNNReal)
      (fun y ↦ (fderiv ℝ ch.Φ (ch.Ψ y)).adjoint) (ball y₀ ρ) := by
    have hcomp := ch.lipschitz_fderiv_Φ.comp hΨ_lip (fun y hy ↦ ch.mapsTo_Ψ (hB hy))
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rw [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
    exact hcomp.dist_le_mul y₁ hy₁ y₂ hy₂
  let L_mat : ℝ := (K_det * ch.K : ℝ) * ch.L ^ 2 + 2 * M_det * ch.L * (ch.K * ch.L.toNNReal : ℝ)
  refine ⟨L_mat.toNNReal, ball y₀ ρ, nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hρ)),
    LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  set A₁ := (fderiv ℝ ch.Φ (ch.Ψ y₁)).adjoint
  set A₂ := (fderiv ℝ ch.Φ (ch.Ψ y₂)).adjoint
  set d₁ := |(fderiv ℝ ch.Ψ y₁).det|
  set d₂ := |(fderiv ℝ ch.Ψ y₂).det|
  have hA1 : ‖A₁‖ ≤ ch.L := by
    rw [LinearIsometryEquiv.norm_map]; exact ch.norm_fderiv_Φ_le _ (ch.mapsTo_Ψ (hB hy₁))
  have hA2 : ‖A₂‖ ≤ ch.L := by
    rw [LinearIsometryEquiv.norm_map]; exact ch.norm_fderiv_Φ_le _ (ch.mapsTo_Ψ (hB hy₂))
  have hd2 : d₂ ≤ M_det := hMdet _ (ch.norm_fderiv_Ψ_le y₂ (hB hy₂))
  have hdd : |d₁ - d₂| ≤ (K_det * ch.K : ℝ) * dist y₁ y₂ := by
    simpa [Real.dist_eq] using hdet_lip.dist_le_mul y₁ hy₁ y₂ hy₂
  have hAd : ‖A₁ - A₂‖ ≤ (ch.K * ch.L.toNNReal : ℝ) * dist y₁ y₂ := by
    simpa [dist_eq_norm] using hDΦ_lip.dist_le_mul y₁ hy₁ y₂ hy₂
  have hbil : ∀ (B C : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (b c : ℝ),
      0 ≤ b → 0 ≤ c → ‖B‖ ≤ b → ‖C‖ ≤ c → |⟪B η, C ξ⟫_ℝ| ≤ b * c * ‖η‖ * ‖ξ‖ :=
    fun B C b c _ _ hb hc ↦ by
      calc |⟪B η, C ξ⟫_ℝ| ≤ ‖B η‖ * ‖C ξ‖ := abs_real_inner_le_norm _ _
        _ ≤ (b * ‖η‖) * (c * ‖ξ‖) :=
            mul_le_mul ((B.le_opNorm η).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
              ((C.le_opNorm ξ).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
              (norm_nonneg _) (by positivity)
        _ = b * c * ‖η‖ * ‖ξ‖ := by ring
  have hdiff : (matrixBilinearForm (neumannChartMatrix ch y₁) -
        matrixBilinearForm (neumannChartMatrix ch y₂)) η ξ =
      (d₁ - d₂) * ⟪A₁ η, A₁ ξ⟫_ℝ + d₂ * ⟪(A₁ - A₂) η, A₁ ξ⟫_ℝ + d₂ * ⟪A₂ η, (A₁ - A₂) ξ⟫_ℝ := by
    simp only [sub_apply, neumannChartMatrix_bilinear, inner_sub_left, inner_sub_right]; ring
  change |(matrixBilinearForm (neumannChartMatrix ch y₁) -
      matrixBilinearForm (neumannChartMatrix ch y₂)) η ξ| ≤ _
  rw [hdiff]
  have hL0 : 0 ≤ ch.L := ch.L_pos.le
  have hdd_nn : 0 ≤ (K_det * ch.K : ℝ) * dist y₁ y₂ := by positivity
  have hAd_nn : 0 ≤ (ch.K * ch.L.toNNReal : ℝ) * dist y₁ y₂ := by positivity
  have hT1 : |(d₁ - d₂) * ⟪A₁ η, A₁ ξ⟫_ℝ| ≤
      (K_det * ch.K : ℝ) * ch.L ^ 2 * dist y₁ y₂ * ‖η‖ * ‖ξ‖ := by
    rw [abs_mul]
    exact (mul_le_mul hdd (hbil A₁ A₁ _ _ hL0 hL0 hA1 hA1) (abs_nonneg _) hdd_nn).trans_eq (by ring)
  have hT2 : |d₂ * ⟪(A₁ - A₂) η, A₁ ξ⟫_ℝ| ≤
      M_det * ch.L * (ch.K * ch.L.toNNReal : ℝ) * dist y₁ y₂ * ‖η‖ * ‖ξ‖ := by
    rw [abs_mul, abs_abs]
    exact (mul_le_mul hd2 (hbil (A₁ - A₂) A₁ _ _ hAd_nn hL0 hAd hA1)
      (abs_nonneg _) hMpos.le).trans_eq (by ring)
  have hT3 : |d₂ * ⟪A₂ η, (A₁ - A₂) ξ⟫_ℝ| ≤
      M_det * ch.L * (ch.K * ch.L.toNNReal : ℝ) * dist y₁ y₂ * ‖η‖ * ‖ξ‖ := by
    rw [abs_mul, abs_abs]
    exact (mul_le_mul hd2 (hbil A₂ (A₁ - A₂) _ _ hL0 hAd_nn hA2 hAd)
      (abs_nonneg _) hMpos.le).trans_eq (by ring)
  have hsum : |(d₁ - d₂) * ⟪A₁ η, A₁ ξ⟫_ℝ + d₂ * ⟪(A₁ - A₂) η, A₁ ξ⟫_ℝ +
        d₂ * ⟪A₂ η, (A₁ - A₂) ξ⟫_ℝ| ≤ L_mat * dist y₁ y₂ * ‖η‖ * ‖ξ‖ := by
    have htri := (abs_add_le ((d₁ - d₂) * ⟪A₁ η, A₁ ξ⟫_ℝ + d₂ * ⟪(A₁ - A₂) η, A₁ ξ⟫_ℝ)
      (d₂ * ⟪A₂ η, (A₁ - A₂) ξ⟫_ℝ)).trans
      (add_le_add (abs_add_le ((d₁ - d₂) * ⟪A₁ η, A₁ ξ⟫_ℝ) (d₂ * ⟪(A₁ - A₂) η, A₁ ξ⟫_ℝ)) le_rfl)
    have hEq : L_mat * dist y₁ y₂ * ‖η‖ * ‖ξ‖ =
        (K_det * ch.K : ℝ) * ch.L ^ 2 * dist y₁ y₂ * ‖η‖ * ‖ξ‖ +
        M_det * ch.L * (ch.K * ch.L.toNNReal : ℝ) * dist y₁ y₂ * ‖η‖ * ‖ξ‖ +
        M_det * ch.L * (ch.K * ch.L.toNNReal : ℝ) * dist y₁ y₂ * ‖η‖ * ‖ξ‖ := by
      dsimp only [L_mat]; ring
    linarith
  exact hsum.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L_mat) dist_nonneg) (norm_nonneg _))
    (norm_nonneg _))

end ChartMatrix

/-! ### Pullback of the weak Neumann equation to a flattened boundary chart -/

section ChartPullback

lemma chart_weak_neumann_eq {d : ℕ} {hn : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (ch : DirichletW2p.C11Chart hn Ω x₀) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    let u₁ := neumannResolventW1p Ω hlam f
    let v₁ : W1p volume ch.flatSlice 2 :=
      W1p.compL ch.Ψ ENNReal.ofNat_ne_top
        ((ch.contDiffOn_Ψ.mono inf_le_right).differentiableOn one_ne_zero)
        (ch.injOn_Ψ.mono inf_le_right) ch.mapsTo_Ψ_slice
        (fun y hy ↦ ch.norm_fderiv_Ψ_le y hy.2) ch.c_pos (fun y hy ↦ ch.le_abs_det_Ψ y hy.2)
        (W1p.restrictL (inf_le_left : ch.domainSlice ≤ Ω) u₁)
    ∃ f_flat : Lp ℝ 2 (volume.restrict (ch.flatSlice : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ (K : Set (EuclideanSpace ℝ (Fin d))), IsCompact K → K ⊆ (ch.V : Set _) →
        ∀ φ : W1p volume ch.flatSlice 2,
          (∀ᵐ y ∂volume.restrict (ch.flatSlice : Set _), y ∉ K → W1p.value φ y = 0) →
          energyFormH1 (neumannChartMatrix ch) 0 0 v₁ φ =
            ∫ y in (ch.flatSlice : Set _), f_flat y * W1p.value φ y := by
  intro u₁ v₁
  obtain ⟨M_det, hMpos, hMdet, -⟩ := neumannChartMatrix_uniformlyEllipticOn ch
  have hΨ_diff : DifferentiableOn ℝ ch.Ψ ch.flatSlice :=
    (ch.contDiffOn_Ψ.mono inf_le_right).differentiableOn one_ne_zero
  have hΨ_inj : InjOn ch.Ψ ch.flatSlice := ch.injOn_Ψ.mono inf_le_right
  have hΦ_diff : DifferentiableOn ℝ ch.Φ ch.domainSlice :=
    (ch.contDiffOn_Φ.mono inf_le_right).differentiableOn one_ne_zero
  have hΦ_inj : InjOn ch.Φ ch.domainSlice := ch.injOn_Φ.mono inf_le_right
  have hmapΨ : (volume.restrict (ch.flatSlice : Set _)).map ch.Ψ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.domainSlice : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume ch.flatSlice.isOpen hΨ_diff hΨ_inj
      ch.mapsTo_Ψ_slice ch.c_pos (fun y hy ↦ ch.le_abs_det_Ψ y hy.2)
  have hmapΦ : (volume.restrict (ch.domainSlice : Set _)).map ch.Φ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (ch.flatSlice : Set _) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume ch.domainSlice.isOpen hΦ_diff hΦ_inj
      ch.mapsTo_Φ_slice ch.c_pos (fun x hx ↦ ch.le_abs_det_Φ x hx.2)
  have hΨ_aem : AEMeasurable ch.Ψ (volume.restrict (ch.flatSlice : Set _)) :=
    hΨ_diff.continuousOn.aemeasurable ch.flatSlice.isOpen.measurableSet
  have hΦ_aem : AEMeasurable ch.Φ (volume.restrict (ch.domainSlice : Set _)) :=
    hΦ_diff.continuousOn.aemeasurable ch.domainSlice.isOpen.measurableSet
  have hacΨ := Measure.absolutelyContinuous_of_le_smul hmapΨ
  have hacΦ := Measure.absolutelyContinuous_of_le_smul hmapΦ
  have hdom_le_Ω : (ch.domainSlice : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set _) := inf_le_left
  have hmapΨ_Ω : (volume.restrict (ch.flatSlice : Set _)).map ch.Ψ ≤
      (ENNReal.ofReal ch.c)⁻¹ • volume.restrict (Ω : Set _) :=
    hmapΨ.trans (Measure.le_iff.2 fun s _ ↦ by
      change (ENNReal.ofReal ch.c)⁻¹ * volume.restrict (ch.domainSlice : Set _) s ≤
        (ENNReal.ofReal ch.c)⁻¹ * volume.restrict (Ω : Set _) s
      exact mul_le_mul_of_nonneg_left (Measure.restrict_mono hdom_le_Ω le_rfl s) (by positivity))
  have hf_mem : MemLp (fun y ↦ |(fderiv ℝ ch.Ψ y).det| * (f (ch.Ψ y) - lam * W1p.value u₁ (ch.Ψ y)))
      2 (volume.restrict (ch.flatSlice : Set _)) := by
    have hdet_m : MemLp (fun y ↦ |(fderiv ℝ ch.Ψ y).det|) ⊤
        (volume.restrict (ch.flatSlice : Set _)) :=
      memLp_top_of_bound
        (((continuous_abs.comp ContinuousLinearMap.continuous_det).comp_continuousOn
          ((ch.contDiffOn_Ψ.continuousOn_fderiv_of_isOpen ch.V.isOpen le_rfl).mono
            inf_le_right)).aestronglyMeasurable ch.flatSlice.isOpen.measurableSet)
        M_det ((ae_restrict_mem ch.flatSlice.isOpen.measurableSet).mono fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_abs]; exact hMdet y hy.2)
    have hsub_m : MemLp (fun x ↦ f x - lam * W1p.value u₁ x) 2 (volume.restrict (Ω : Set _)) :=
      (Lp.memLp f).sub ((Lp.memLp (W1p.value u₁)).const_mul lam)
    have hcomp_m : MemLp (fun y ↦ f (ch.Ψ y) - lam * W1p.value u₁ (ch.Ψ y)) 2
        (volume.restrict (ch.flatSlice : Set _)) :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
        lt_of_le_of_lt (eLpNorm_comp_le_of_map_le_smul (g := fun x ↦ f x - lam * W1p.value u₁ x)
          hΨ_aem hmapΨ_Ω 2)
          (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
            (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ch.c_pos).ne')) hsub_m.eLpNorm_lt_top)
    exact hdet_m.mul hcomp_m
  refine ⟨hf_mem.toLp _, fun K hK hKV φ hφ_supp ↦ ?_⟩
  let φ_dom : W1p volume ch.domainSlice 2 :=
    W1p.compL ch.Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj ch.mapsTo_Φ_slice
      (fun x hx ↦ ch.norm_fderiv_Φ_le x hx.2) ch.c_pos (fun x hx ↦ ch.le_abs_det_Φ x hx.2) φ
  let K' : Set (EuclideanSpace ℝ (Fin d)) := ch.Ψ '' K
  have hK' : IsCompact K' := hK.image_of_continuousOn (ch.contDiffOn_Ψ.continuousOn.mono hKV)
  have hK'Ω : (Ω : Set _) ∩ K' ⊆ (ch.domainSlice : Set _) := fun x hx ↦
    ⟨hx.1, by rcases hx.2 with ⟨y, hy, rfl⟩; exact ch.mapsTo_Ψ (hKV hy)⟩
  have hφ_dom_supp : ∀ᵐ x ∂volume.restrict (ch.domainSlice : Set _),
      x ∉ K' → W1p.value φ_dom x = 0 := by
    filter_upwards [W1p.value_compL_ae ch.Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj ch.mapsTo_Φ_slice
        (fun x hx ↦ ch.norm_fderiv_Φ_le x hx.2) ch.c_pos (fun x hx ↦ ch.le_abs_det_Φ x hx.2) φ,
      ae_comp_of_map_absolutelyContinuous hΦ_aem hacΦ hφ_supp,
      ae_restrict_mem ch.domainSlice.isOpen.measurableSet] with x h1 h2 hx hxK'
    rw [h1]; exact h2 fun hΦK ↦ hxK' ⟨ch.Φ x, hΦK, ch.psi_phi hx.2⟩
  obtain ⟨φ_Ω, hφ_Ω_val, hφ_Ω_grad⟩ :=
    exists_w1p_extendByZero_of_isClosed hK'.isClosed hK'Ω φ_dom hφ_dom_supp
  -- Test the weak Neumann equation for `u₁` with `φ_Ω`.
  have hneum := neumannForm_neumannResolventW1p Ω hlam f φ_Ω
  rw [neumannForm_eq_setIntegral, L2.inner_def] at hneum
  have hgrad_dom : ∫ x in (Ω : Set _), ⟪W1p.gradient u₁ x, W1p.gradient φ_Ω x⟫_ℝ =
      ∫ x in (ch.domainSlice : Set _), ⟪W1p.gradient u₁ x, W1p.gradient φ_dom x⟫_ℝ := by
    have h1 : ∫ x in (Ω : Set _), (ch.domainSlice : Set _).indicator
          (fun x ↦ ⟪W1p.gradient u₁ x, W1p.gradient φ_dom x⟫_ℝ) x =
        ∫ x in (ch.domainSlice : Set _), ⟪W1p.gradient u₁ x, W1p.gradient φ_dom x⟫_ℝ := by
      rw [setIntegral_indicator ch.domainSlice.isOpen.measurableSet, inter_eq_right.mpr hdom_le_Ω]
    rw [← h1]
    refine integral_congr_ae (hφ_Ω_grad.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; by_cases h : x ∈ (ch.domainSlice : Set _) <;> simp [h]
  have hval_dom : ∫ x in (Ω : Set _),
        (f x * W1p.value φ_Ω x - lam * (W1p.value u₁ x * W1p.value φ_Ω x)) =
      ∫ x in (ch.domainSlice : Set _), (f x - lam * W1p.value u₁ x) * W1p.value φ_dom x := by
    have h1 : ∫ x in (Ω : Set _), (ch.domainSlice : Set _).indicator
          (fun x ↦ (f x - lam * W1p.value u₁ x) * W1p.value φ_dom x) x =
        ∫ x in (ch.domainSlice : Set _), (f x - lam * W1p.value u₁ x) * W1p.value φ_dom x := by
      rw [setIntegral_indicator ch.domainSlice.isOpen.measurableSet, inter_eq_right.mpr hdom_le_Ω]
    rw [← h1]
    refine integral_congr_ae (hφ_Ω_val.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]
    by_cases h : x ∈ (ch.domainSlice : Set _)
    · simp only [indicator_of_mem h]; ring
    · simp only [indicator_of_notMem h, mul_zero, sub_self]
  have hdom_eq : ∫ x in (ch.domainSlice : Set _), ⟪W1p.gradient u₁ x, W1p.gradient φ_dom x⟫_ℝ =
      ∫ x in (ch.domainSlice : Set _), (f x - lam * W1p.value u₁ x) * W1p.value φ_dom x := by
    have hI1 : Integrable (fun x ↦ ⟪W1p.gradient u₁ x, W1p.gradient φ_Ω x⟫_ℝ)
        (volume.restrict (Ω : Set _)) := L2.integrable_inner (𝕜 := ℝ) _ _
    have hI2 : Integrable (fun x ↦ lam * (W1p.value u₁ x * W1p.value φ_Ω x))
        (volume.restrict (Ω : Set _)) :=
      ((Lp.memLp (W1p.value u₁)).integrable_mul (Lp.memLp (W1p.value φ_Ω))).const_mul lam
    have hIf : Integrable (fun x ↦ f x * W1p.value φ_Ω x) (volume.restrict (Ω : Set _)) :=
      (Lp.memLp f).integrable_mul (Lp.memLp (W1p.value φ_Ω))
    rw [integral_add hI1 hI2] at hneum
    have hf_in : ∫ x in (Ω : Set _), ⟪f x, W1p.value φ_Ω x⟫_ℝ =
        ∫ x in (Ω : Set _), f x * W1p.value φ_Ω x :=
      integral_congr_ae (.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])
    rw [hf_in] at hneum
    rw [← hgrad_dom, ← hval_dom, integral_sub hIf hI2]; linarith
  -- Change of variables `x = ch.Ψ y` from `ch.flatSlice` onto `ch.domainSlice`.
  have himg : ch.Ψ '' (ch.flatSlice : Set _) = (ch.domainSlice : Set _) :=
    Subset.antisymm (fun _ ⟨_, hy, hxy⟩ ↦ hxy ▸ ch.mapsTo_Ψ_slice hy)
      fun x hx ↦ ⟨ch.Φ x, ch.mapsTo_Φ_slice hx, ch.psi_phi hx.2⟩
  have hΨ_hasDeriv : ∀ y ∈ (ch.flatSlice : Set _),
      HasFDerivWithinAt ch.Ψ (fderiv ℝ ch.Ψ y) (ch.flatSlice : Set _) y := fun y hy ↦
    ((hΨ_diff y hy).differentiableAt
      (ch.flatSlice.isOpen.mem_nhds hy)).hasFDerivAt.hasFDerivWithinAt
  have hcov_L : ∫ x in (ch.domainSlice : Set _), ⟪W1p.gradient u₁ x, W1p.gradient φ_dom x⟫_ℝ =
      ∫ y in (ch.flatSlice : Set _),
        |(fderiv ℝ ch.Ψ y).det| * ⟪W1p.gradient u₁ (ch.Ψ y), W1p.gradient φ_dom (ch.Ψ y)⟫_ℝ := by
    have h := integral_image_eq_integral_abs_det_fderiv_smul volume
      ch.flatSlice.isOpen.measurableSet hΨ_hasDeriv hΨ_inj
      (fun x ↦ ⟪W1p.gradient u₁ x, W1p.gradient φ_dom x⟫_ℝ)
    rw [himg] at h; simpa only [smul_eq_mul] using h
  have hcov_R : ∫ x in (ch.domainSlice : Set _), (f x - lam * W1p.value u₁ x) * W1p.value φ_dom x =
      ∫ y in (ch.flatSlice : Set _),
        |(fderiv ℝ ch.Ψ y).det| * ((f (ch.Ψ y) - lam * W1p.value u₁ (ch.Ψ y)) *
          W1p.value φ_dom (ch.Ψ y)) := by
    have h := integral_image_eq_integral_abs_det_fderiv_smul volume
      ch.flatSlice.isOpen.measurableSet hΨ_hasDeriv hΨ_inj
      (fun x ↦ (f x - lam * W1p.value u₁ x) * W1p.value φ_dom x)
    rw [himg] at h; simpa only [smul_eq_mul] using h
  -- Identify the transformed LHS with `energyFormH1 (neumannChartMatrix ch) 0 0 v₁ φ`.
  have hL_eq : energyFormH1 (neumannChartMatrix ch) 0 0 v₁ φ =
      ∫ y in (ch.flatSlice : Set _),
        |(fderiv ℝ ch.Ψ y).det| * ⟪W1p.gradient u₁ (ch.Ψ y), W1p.gradient φ_dom (ch.Ψ y)⟫_ℝ := by
    rw [energyFormH1_zero_zero_eq_setIntegral]
    refine integral_congr_ae ?_
    have hv1_grad : (W1p.gradient v₁ : _ → _) =ᵐ[volume.restrict (ch.flatSlice : Set _)]
        fun y ↦ (fderiv ℝ ch.Ψ y).adjoint (W1p.gradient u₁ (ch.Ψ y)) := by
      have hga := W1p.gradient_compL_ae ch.Ψ ENNReal.ofNat_ne_top hΨ_diff hΨ_inj
        ch.mapsTo_Ψ_slice (fun y hy ↦ ch.norm_fderiv_Ψ_le y hy.2) ch.c_pos
        (fun y hy ↦ ch.le_abs_det_Ψ y hy.2) (W1p.restrictL (inf_le_left : ch.domainSlice ≤ Ω) u₁)
      have hgb := ae_comp_of_map_absolutelyContinuous hΨ_aem hacΨ
        (W1p.gradient_restrictL_ae (inf_le_left : ch.domainSlice ≤ Ω) u₁)
      filter_upwards [hga, hgb] with y h1 h2
      change W1p.gradient ((W1p.restrictL (inf_le_left : ch.domainSlice ≤ Ω)) u₁) (ch.Ψ y) =
        W1p.gradient u₁ (ch.Ψ y) at h2
      exact h1.trans (congrArg _ h2)
    filter_upwards [hv1_grad,
      ae_comp_of_map_absolutelyContinuous hΨ_aem hacΨ
        (W1p.gradient_compL_ae ch.Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj ch.mapsTo_Φ_slice
          (fun x hx ↦ ch.norm_fderiv_Φ_le x hx.2) ch.c_pos (fun x hx ↦ ch.le_abs_det_Φ x hx.2) φ),
      ae_restrict_mem ch.flatSlice.isOpen.measurableSet] with y hv1 hφd hy
    rw [neumannChartMatrix_bilinear, hφd, ch.phi_psi hy.2, hv1]
    have hPsiPhi : (fderiv ℝ ch.Ψ y).comp (fderiv ℝ ch.Φ (ch.Ψ y)) =
        ContinuousLinearMap.id ℝ _ := by
      have hΨ' : HasFDerivAt ch.Ψ (fderiv ℝ ch.Ψ y) y :=
        ((ch.contDiffOn_Ψ.differentiableOn one_ne_zero y hy.2).differentiableAt
          (ch.V.isOpen.mem_nhds hy.2)).hasFDerivAt
      have hΦ' : HasFDerivAt ch.Φ (fderiv ℝ ch.Φ (ch.Ψ y)) (ch.Ψ y) :=
        ((ch.contDiffOn_Φ.differentiableOn one_ne_zero _ (ch.mapsTo_Ψ hy.2)).differentiableAt
          (ch.U.isOpen.mem_nhds (ch.mapsTo_Ψ hy.2))).hasFDerivAt
      have hΨ'' : HasFDerivAt ch.Ψ (fderiv ℝ ch.Ψ y) (ch.Φ (ch.Ψ y)) := by
        simpa only [ch.phi_psi hy.2] using hΨ'
      have hcomp := hΨ''.comp (ch.Ψ y) hΦ'
      have hev : id =ᶠ[nhds (ch.Ψ y)] (ch.Ψ ∘ ch.Φ) :=
        Filter.eventually_of_mem (ch.U.isOpen.mem_nhds (ch.mapsTo_Ψ hy.2)) fun z hz ↦
          (ch.psi_phi hz).symm
      exact (hcomp.congr_of_eventuallyEq hev).unique (hasFDerivAt_id (ch.Ψ y))
    have hadj := congrArg ContinuousLinearMap.adjoint hPsiPhi
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] at hadj
    have hcomp_id : (fderiv ℝ ch.Φ (ch.Ψ y)).adjoint
        ((fderiv ℝ ch.Ψ y).adjoint (W1p.gradient u₁ (ch.Ψ y))) = W1p.gradient u₁ (ch.Ψ y) := by
      simpa [ContinuousLinearMap.comp_apply] using
        congrArg (fun T ↦ T (W1p.gradient u₁ (ch.Ψ y))) hadj
    rw [hcomp_id, real_inner_comm]
  -- Identify the transformed RHS with `∫ f_flat * φ`.
  have hR_eq : ∫ y in (ch.flatSlice : Set _),
        |(fderiv ℝ ch.Ψ y).det| * ((f (ch.Ψ y) - lam * W1p.value u₁ (ch.Ψ y)) *
          W1p.value φ_dom (ch.Ψ y)) =
      ∫ y in (ch.flatSlice : Set _), hf_mem.toLp _ y * W1p.value φ y := by
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp,
      ae_comp_of_map_absolutelyContinuous hΨ_aem hacΨ
        (W1p.value_compL_ae ch.Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj ch.mapsTo_Φ_slice
          (fun x hx ↦ ch.norm_fderiv_Φ_le x hx.2) ch.c_pos (fun x hx ↦ ch.le_abs_det_Φ x hx.2) φ),
      ae_restrict_mem ch.flatSlice.isOpen.measurableSet] with y hf_y hφv hy
    rw [hf_y, hφv, ch.phi_psi hy.2]; ring
  rw [hL_eq, ← hcov_L, hdom_eq, hcov_R, hR_eq]

end ChartPullback

end TauCeti.PDE.NeumannChart
