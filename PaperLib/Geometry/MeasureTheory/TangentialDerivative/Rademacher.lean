module

public import PaperLib.Geometry.MeasureTheory.TangentialDerivative.Basic

import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Uniqueness
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Calculus.FDeriv.ImageCone
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Compression
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.Geometry.Euclidean.Volume.Density
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz

/-!
# The Rectifiable Rademacher Theorem and Bi-Lipschitz Patch Chain Rule

Using the intrinsic approximate tangential derivatives and disjoint `(1 ± ε)`-bi-Lipschitz Borel
patch covers from `PaperLib.Geometry.MeasureTheory.TangentialDerivative.Basic`, we prove the
bi-Lipschitz patch chain rule in parameter-extension, intrinsic within-patch, and ambient Lipschitz
extension forms, together with the rectifiable Rademacher theorem, Borel measurable operator
selection, and almost-everywhere measurability of the tangential area and coarea Jacobians.

## Main declarations

- `MeasureTheory.ae_fderiv_eq_approxTangentialFDeriv_comp_of_lipschitzWith_eqOn`,
  `MeasureTheory.ae_hasFDerivWithinAt_comp_on_bilipschitz_patch`,
  `MeasureTheory.ae_fderiv_comp_eq_approxTangentialFDeriv_comp_of_lipschitzWith`:
  bi-Lipschitz patch chain rule in parameter-extension, intrinsic within-patch, and ambient
  Lipschitz extension forms.
- `MeasureTheory.ae_isApproxTangentialFDerivAt_approxTangentialFDeriv`:
  the rectifiable Rademacher theorem with `μHE[k]`-almost-everywhere uniqueness, operator-norm
  bound `‖approxTangentialFDeriv k f M x‖ ≤ K`, and Jacobian bound
  `approxTangentialJacobian k f M x ≤ K ^ k`.
- `MeasureTheory.exists_measurable_ae_eq_approxTangentialFDeriv`,
  `MeasureTheory.aestronglyMeasurable_approxTangentialFDeriv`,
  `MeasureTheory.aemeasurable_approxTangentialCojacobian`,
  `MeasureTheory.aemeasurable_approxTangentialJacobian`:
  Borel measurable selection and measurability of the tangential derivative, coarea Jacobian, and
  area Jacobian.
-/

@[expose] public section
open Set Filter Metric Module Topology MeasureTheory Measure
open scoped InnerProductSpace ENNReal NNReal Pointwise symmDiff

namespace MeasureTheory

section RademacherHelpers

private lemma ae_pullback_of_antilipschitz {E : Type*} [EMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {k : ℕ} {B : Set (EuclideanSpace ℝ (Fin k))}
    {φ : EuclideanSpace ℝ (Fin k) → E} {M : Set E} {L : ℝ≥0}
    (hanti : AntilipschitzWith L (B.domRestrict φ)) (hBM : φ '' B ⊆ M) {P : E → Prop}
    (hP : ∀ᵐ x ∂μHE[k], x ∈ M → P x) : ∀ᵐ u ∂volume, u ∈ B → P (φ u) := by
  rw [ae_iff]
  refine measure_mono_null (t := B ∩ φ ⁻¹' {x : E | ¬ (x ∈ M → P x)}) (fun u hu ↦ ?_)
    (volume_inter_preimage_eq_zero_of_antilipschitz hanti (ae_iff.mp hP))
  obtain ⟨huB, hnot⟩ := not_imp.mp hu
  exact ⟨huB, fun himp ↦ hnot (himp (hBM ⟨u, huB, rfl⟩))⟩

private lemma ae_image_of_ae_param {E : Type*} [EMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {B : Set (EuclideanSpace ℝ (Fin k))} {φ : EuclideanSpace ℝ (Fin k) → E} {K : ℝ≥0}
    (hLip : LipschitzWith K φ) {P : E → Prop} (hP : ∀ᵐ u ∂volume, u ∈ B → P (φ u)) :
    ∀ᵐ x ∂μHE[k], x ∈ φ '' B → P x := by
  let U_bad := {u : EuclideanSpace ℝ (Fin k) | u ∈ B ∧ ¬ P (φ u)}
  have hvol : volume U_bad = 0 :=
    measure_mono_null (fun u ⟨huB, hn⟩ ↦ fun h ↦ hn (h huB)) (ae_iff.mp hP)
  have himg : μHE[k] (φ '' U_bad) = 0 := by
    have hle := (hLip.lipschitzOnWith (s := U_bad)).euclideanHausdorffMeasure_image_le k
    rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hvol, mul_zero, nonpos_iff_eq_zero]
      at hle
  rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) himg
  obtain ⟨⟨u, huB, rfl⟩, hn⟩ := not_imp.mp hx; exact ⟨u, ⟨huB, hn⟩, rfl⟩

private lemma eq_zero_of_tendsto_linear_error_on_patch {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {M : Set E} {B : Set (EuclideanSpace ℝ (Fin k))}
    {φ : EuclideanSpace ℝ (Fin k) → E} {Kφ Lφ : ℝ≥0} (hLip : LipschitzWith Kφ φ)
    (hAnti : AntilipschitzWith Lφ (B.domRestrict φ)) (hBM : φ '' B ⊆ M)
    {u₀ : EuclideanSpace ℝ (Fin k)} (hu₀ : u₀ ∈ B)
    (hdens : ∀ (m : ℕ) (w : ℝ → EuclideanSpace ℝ (Fin k)) (δ : ℝ → ℝ),
      Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝[>] 0) →
      (∀ᶠ ρ in 𝓝[>] (0 : ℝ), u₀ ∈ closedBall (w ρ) ((m : ℝ) * δ ρ)) →
      Tendsto (fun ρ ↦ volume (B ∩ closedBall (w ρ) (δ ρ)) / volume (closedBall (w ρ) (δ ρ)))
        (𝓝[>] 0) (𝓝 1))
    {T : EuclideanSpace ℝ (Fin k) →L[ℝ] E} (hdiff : HasFDerivAt φ T u₀)
    {L₀ : E →L[ℝ] F} (hL₀_proj : L₀.comp (LinearMap.range T.toLinearMap).starProjection = L₀)
    (herr : ∀ ε > (0 : ℝ), Tendsto (fun r ↦
      μHE[k] {z ∈ M ∩ closedBall (φ u₀) r | ε * dist z (φ u₀) < ‖L₀ (z - φ u₀)‖} /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0)) : L₀ = 0 := by
  let P : Submodule ℝ E := LinearMap.range T.toLinearMap
  suffices hLT : L₀.comp T = 0 by
    ext z; rw [← hL₀_proj, ContinuousLinearMap.comp_apply, zero_apply]
    obtain ⟨v, hv⟩ : ∃ v, T v = P.starProjection z := Submodule.starProjection_apply_mem P z
    rw [← hv]; exact ContinuousLinearMap.ext_iff.mp hLT v
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, L₀ (T v) ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (ContinuousLinearMap.ext hall)
  have hv_ne : v ≠ 0 := by rintro rfl; simp at hv
  let vhat : EuclideanSpace ℝ (Fin k) := ‖v‖⁻¹ • v
  have hvhat : ‖vhat‖ = 1 := norm_smul_inv_norm hv_ne
  let d₀ : ℝ := ‖L₀ (T vhat)‖
  have hd₀_pos : 0 < d₀ := norm_pos_iff.mpr fun h0 ↦ hv <| by
    have : ‖v‖ • L₀ (T vhat) = 0 := by rw [h0, smul_zero]
    rwa [← map_smul, ← map_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr hv_ne)] at this
  let K' : ℝ≥0 := max Kφ (max ‖T‖₊ 1); let L' : ℝ≥0 := max Lφ 1; let KΛ : ℝ := max ‖L₀‖ 1
  have hK' : 0 < K' := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  have hKΛ : 0 < KΛ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hLip' : LipschitzOnWith K' φ B := hLip.lipschitzOnWith.weaken (le_max_left _ _)
  have hAnti' : AntilipschitzWith L' (B.domRestrict φ) :=
    fun x y ↦ (hAnti x y).trans (by gcongr; exact le_max_left _ _)
  have hT_le : ‖T‖ ≤ K' :=
    (coe_nnNorm T).symm ▸ NNReal.coe_le_coe.mpr ((le_max_left ‖T‖₊ 1).trans (le_max_right Kφ _))
  have hL₀_le : ‖L₀‖ ≤ KΛ := le_max_left _ _
  let η : ℝ := d₀ / 6; have hη : 0 < η := by dsimp [η]; linarith
  let δ : ℝ := min (1 / 4 : ℝ) (η / (KΛ * (K' : ℝ)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hη (mul_pos hKΛ (NNReal.coe_pos.mpr hK')))
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hK'δ : KΛ * (K' : ℝ) * δ ≤ η :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (mul_div_cancel₀ η (mul_pos hKΛ (NNReal.coe_pos.mpr hK')).ne')
  obtain ⟨ρ₀, hρ₀, hρ₀_ball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hdiff.isLittleO.bound (div_pos hη hKΛ))
  let ε₁ : ℝ := η / (2 * (K' : ℝ)); let wρ (ρ : ℝ) := u₀ + (ρ / 2) • vhat
  have hinjB : InjOn φ B := injOn_iff_injective.mpr hAnti'.injective
  have hinv : LipschitzOnWith L' (Function.invFunOn φ B) (φ '' B) :=
    lipschitzOnWith_iff_restrict.mpr (hAnti'.to_rightInvOn' (fun _ hy ↦ Function.invFunOn_mem hy)
      fun _ hy ↦ Function.invFunOn_eq hy)
  have hlim1 : Tendsto (fun ρ ↦ volume (B ∩ closedBall (wρ ρ) (δ * ρ)) /
      volume (closedBall (wρ ρ) (δ * ρ))) (𝓝[>] 0) (𝓝 1) := by
    refine hdens ⌈(2 * δ)⁻¹⌉₊ wρ (fun ρ ↦ δ * ρ)
      (tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero hδ).ge) ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    rw [mem_closedBall, dist_eq_norm, show u₀ - wρ ρ = -((ρ / 2) • vhat) by dsimp [wρ]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hvhat, mul_one]
    have hceil := (inv_le_iff_one_le_mul₀' (by positivity : 0 < 2 * δ)).mp (Nat.le_ceil _)
    nlinarith
  have herr_comp := (herr ε₁ (div_pos hη (by positivity))).comp
    (tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero (NNReal.coe_pos.mpr hK')).ge)
  let C : ℝ≥0∞ := ENNReal.ofReal (((L' : ℝ) * (K' : ℝ) / δ) ^ k)
  have hlim0 : Tendsto (fun ρ ↦ volume (B ∩ closedBall (wρ ρ) (δ * ρ)) /
      volume (closedBall (wρ ρ) (δ * ρ))) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (mul_zero C ▸ ENNReal.Tendsto.const_mul herr_comp (a := C) (Or.inr ENNReal.ofReal_ne_top))
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ ⟨hρ_pos, hρ_lt⟩
    have hB_sub : closedBall (wρ ρ) (δ * ρ) ⊆ closedBall u₀ ρ := fun u hu ↦ by
      rw [mem_closedBall, dist_eq_norm] at hu ⊢
      have h1 := norm_add_le (u - wρ ρ) ((ρ / 2) • vhat)
      rw [show u - wρ ρ + (ρ / 2) • vhat = u - u₀ by dsimp [wρ]; abel,
        norm_smul, Real.norm_of_nonneg (by positivity), hvhat, mul_one] at h1; nlinarith
    have himg_err : φ '' (B ∩ closedBall (wρ ρ) (δ * ρ)) ⊆
        {z ∈ M ∩ closedBall (φ u₀) ((K' : ℝ) * ρ) | ε₁ * dist z (φ u₀) < ‖L₀ (z - φ u₀)‖} := by
      rintro _ ⟨u, ⟨huB, huW⟩, rfl⟩; have hu_ball := hB_sub huW
      have hdist_fu : dist (φ u) (φ u₀) ≤ (K' : ℝ) * ρ :=
        (hLip'.dist_le_mul u huB u₀ hu₀).trans (by gcongr; exact mem_closedBall.mp hu_ball)
      refine ⟨⟨hBM ⟨u, huB, rfl⟩, mem_closedBall.mpr hdist_fu⟩, ?_⟩
      have hdec : (ρ / 2) • L₀ (T vhat) =
          L₀ (φ u - φ u₀) - (L₀ (T (u - wρ ρ)) + L₀ (φ u - φ u₀ - T (u - u₀))) := by
        rw [show T (u - u₀) = (ρ / 2) • T vhat + T (u - wρ ρ) by
          rw [show u - u₀ = (ρ / 2) • vhat + (u - wρ ρ) by dsimp [wρ]; abel, map_add, map_smul]]
        simp only [map_sub, map_add, map_smul]; abel
      have h1 : ‖(ρ / 2) • L₀ (T vhat)‖ = 3 * η * ρ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        change (ρ / 2) * d₀ = 3 * (d₀ / 6) * ρ; ring
      have h2 : ‖L₀ (T (u - wρ ρ))‖ ≤ η * ρ := by
        have ht : ‖u - wρ ρ‖ ≤ δ * ρ := by simpa [dist_eq_norm] using mem_closedBall.mp huW
        calc ‖L₀ (T (u - wρ ρ))‖ ≤ KΛ * ((K' : ℝ) * (δ * ρ)) :=
              (L₀.le_opNorm _).trans (mul_le_mul hL₀_le ((T.le_opNorm _).trans
                (mul_le_mul hT_le ht (norm_nonneg _) (by positivity)))
                (norm_nonneg _) (by positivity))
          _ = (KΛ * (K' : ℝ) * δ) * ρ := by ring
          _ ≤ η * ρ := by gcongr
      have h3 : ‖L₀ (φ u - φ u₀ - T (u - u₀))‖ ≤ η * ρ := by
        have ht1 := hρ₀_ball u (mem_ball.mpr ((mem_closedBall.mp hu_ball).trans_lt hρ_lt))
        have ht2 : ‖u - u₀‖ ≤ ρ := by simpa [dist_eq_norm] using mem_closedBall.mp hu_ball
        calc ‖L₀ (φ u - φ u₀ - T (u - u₀))‖ ≤ KΛ * ((η / KΛ) * ρ) :=
              (L₀.le_opNorm _).trans (mul_le_mul hL₀_le
                (ht1.trans (mul_le_mul_of_nonneg_left ht2 (by positivity)))
                (norm_nonneg _) (by positivity))
          _ = η * ρ := by field_simp [hKΛ.ne']
      have htri : ‖(ρ / 2) • L₀ (T vhat)‖ ≤ ‖L₀ (φ u - φ u₀)‖ +
          (‖L₀ (T (u - wρ ρ))‖ + ‖L₀ (φ u - φ u₀ - T (u - u₀))‖) :=
        hdec ▸ (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      have hε₁_le : ε₁ * dist (φ u) (φ u₀) ≤ (η / 2) * ρ :=
        (mul_le_mul_of_nonneg_left hdist_fu (by positivity)).trans_eq
          (by have : (K' : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hK').ne'; dsimp [ε₁]; field_simp)
      nlinarith
    have hmeas_BU : volume (B ∩ closedBall (wρ ρ) (δ * ρ)) ≤
        ENNReal.ofReal ((L' : ℝ) ^ k) * μHE[k] (φ '' (B ∩ closedBall (wρ ρ) (δ * ρ))) := by
      rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
        ENNReal.ofReal_pow (NNReal.coe_nonneg L'), ENNReal.ofReal_coe_nnreal]
      calc μHE[k] (B ∩ closedBall (wρ ρ) (δ * ρ))
          = μHE[k] (Function.invFunOn φ B '' (φ '' (B ∩ closedBall (wρ ρ) (δ * ρ)))) := by
              rw [hinjB.leftInvOn_invFunOn.image_image' inter_subset_left]
        _ ≤ (L' : ℝ≥0∞) ^ k * μHE[k] (φ '' (B ∩ closedBall (wρ ρ) (δ * ρ))) :=
            (hinv.mono (image_mono inter_subset_left)).euclideanHausdorffMeasure_image_le k
    have hvol_ratio : volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) ((K' : ℝ) * ρ)) =
        ENNReal.ofReal (((K' : ℝ) / δ) ^ k) * volume (closedBall (wρ ρ) (δ * ρ)) := by
      rw [Measure.addHaar_closedBall_center volume (wρ ρ),
        show (K' : ℝ) * ρ = ((K' : ℝ) / δ) * (δ * ρ) by field_simp [hδ.ne'],
        Measure.addHaar_closedBall_mul volume 0 (by positivity) (by positivity),
        finrank_euclideanSpace_fin]
    dsimp only [Function.comp_apply, C]
    have hKd_pos : 0 < ((K' : ℝ) / δ) ^ k := pow_pos (div_pos (NNReal.coe_pos.mpr hK') hδ) k
    rw [hvol_ratio, div_eq_mul_inv (volume _), div_eq_mul_inv (μHE[k] _),
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hKd_pos).ne') (Or.inl ENNReal.ofReal_ne_top),
      ← mul_assoc, ← mul_assoc, mul_right_comm _ _ (ENNReal.ofReal (((K' : ℝ) / δ) ^ k))⁻¹,
      show ENNReal.ofReal (((L' : ℝ) * (K' : ℝ) / δ) ^ k) *
          (ENNReal.ofReal (((K' : ℝ) / δ) ^ k))⁻¹ = ENNReal.ofReal ((L' : ℝ) ^ k) by
        rw [← ENNReal.ofReal_inv_of_pos hKd_pos, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [mul_div_assoc, mul_pow, mul_assoc, mul_inv_cancel₀ hKd_pos.ne', mul_one]]
    exact mul_le_mul_of_nonneg_right
      (hmeas_BU.trans (mul_le_mul_of_nonneg_left (measure_mono himg_err) zero_le)) zero_le
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

private noncomputable def pinvCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ}
    (T : EuclideanSpace ℝ (Fin k) →L[ℝ] E) : E →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (Ring.inverse (T.adjoint.comp T)).comp T.adjoint

private lemma measurable_clm_comp {α U V W : Type*} [MeasurableSpace α]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : α → V →L[ℝ] W} {f : α → U →L[ℝ] V} (hg : Measurable g) (hf : Measurable f) :
    Measurable fun a ↦ (g a).comp (f a) :=
  (Continuous.clm_comp continuous_fst continuous_snd).measurable.comp (hg.prodMk hf)

private lemma measurable_pinvCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) : Measurable (@pinvCLM E _ _ _ k) := by
  classical
  let R := EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)
  have hcont_inv : ContinuousOn (Ring.inverse : R → R) {A : R | IsUnit A} := fun A ⟨u, hA⟩ ↦ by
    subst hA; exact (NormedRing.inverse_continuousAt u).continuousWithinAt
  have heq : (Ring.inverse : R → R) = {A : R | IsUnit A}.piecewise Ring.inverse 0 := by
    ext A; by_cases hA : IsUnit A
    · rw [piecewise_eq_of_mem _ _ _ hA]
    · rw [piecewise_eq_of_notMem _ _ _ hA, Pi.zero_apply, Ring.inverse_non_unit A hA]
  have hmeas_inv : Measurable (Ring.inverse : R → R) :=
    heq ▸ ContinuousOn.measurable_piecewise hcont_inv continuousOn_const Units.isOpen.measurableSet
  exact measurable_clm_comp (hmeas_inv.comp
    (ContinuousLinearMap.adjoint.continuous.clm_comp continuous_id).measurable)
    ContinuousLinearMap.adjoint.continuous.measurable

private lemma pinvCLM_comp_self_and_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {T : EuclideanSpace ℝ (Fin k) →L[ℝ] E}
    (hT : Function.Injective T) :
    (pinvCLM T).comp T = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) ∧
      (pinvCLM T).comp (LinearMap.range T.toLinearMap).starProjection = pinvCLM T := by
  have hTA_inj : Function.Injective (T.adjoint.comp T) := fun u v huv ↦ hT <| by
    have h0 : ⟪(T.adjoint.comp T) (u - v), u - v⟫_ℝ = 0 := by
      rw [map_sub, huv, sub_self, inner_zero_left]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq] at h0
    exact sub_eq_zero.mp (map_sub T u v ▸ norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  let e := (LinearEquiv.ofInjectiveEndo (T.adjoint.comp T).toLinearMap hTA_inj)
    |>.toContinuousLinearEquiv
  let u : (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))ˣ :=
    ⟨T.adjoint.comp T, e.symm.toContinuousLinearMap,
      ContinuousLinearMap.ext e.apply_symm_apply, ContinuousLinearMap.ext e.symm_apply_apply⟩
  have hleft : (Ring.inverse (T.adjoint.comp T)).comp (T.adjoint.comp T) =
      ContinuousLinearMap.id ℝ _ := by
    change Ring.inverse u.val * u.val = 1; rw [Ring.inverse_unit u, Units.inv_mul]
  refine ⟨by rw [pinvCLM, ContinuousLinearMap.comp_assoc, hleft], ?_⟩
  have hadj_proj : T.adjoint.comp (LinearMap.range T.toLinearMap).starProjection = T.adjoint := by
    apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℝ; intro v
    have hTv : T v ∈ LinearMap.range T.toLinearMap := ⟨v, rfl⟩
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hTv]
  rw [pinvCLM, ContinuousLinearMap.comp_assoc, hadj_proj]

private lemma patch_isApproxTangentialFDerivAt_and_unique {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {M : Set E} {f : E → F} {B : Set (EuclideanSpace ℝ (Fin k))}
    {φ : EuclideanSpace ℝ (Fin k) → E} {ψ : EuclideanSpace ℝ (Fin k) → F} {Kφ Lφ : ℝ≥0}
    (hLip : LipschitzWith Kφ φ) (hAnti : AntilipschitzWith Lφ (B.domRestrict φ))
    (hBM : φ '' B ⊆ M) (hψ_eq : EqOn ψ (f ∘ φ) B) {u₀ : EuclideanSpace ℝ (Fin k)} (hu₀ : u₀ ∈ B)
    (hdens : ∀ (m : ℕ) (w : ℝ → EuclideanSpace ℝ (Fin k)) (δ : ℝ → ℝ),
      Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝[>] 0) →
      (∀ᶠ ρ in 𝓝[>] (0 : ℝ), u₀ ∈ closedBall (w ρ) ((m : ℝ) * δ ρ)) →
      Tendsto (fun ρ ↦ volume (B ∩ closedBall (w ρ) (δ ρ)) / volume (closedBall (w ρ) (δ ρ)))
        (𝓝[>] 0) (𝓝 1))
    (hdφ : DifferentiableAt ℝ φ u₀) (hinj : Function.Injective (fderiv ℝ φ u₀))
    (hdψ : DifferentiableAt ℝ ψ u₀)
    (hTanM : IsApproximateTangentPlaneAt k M (φ u₀) (approxTangentPlane k M (φ u₀)) ∧
      ∀ P, IsApproximateTangentPlaneAt k M (φ u₀) P → P = approxTangentPlane k M (φ u₀))
    (hcompl : Tendsto (fun r ↦ μHE[k] ((M \ φ '' B) ∩ closedBall (φ u₀) r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0)) :
    let T := fderiv ℝ φ u₀
    let L := (fderiv ℝ ψ u₀).comp (pinvCLM T)
    LinearMap.range T.toLinearMap = approxTangentPlane k M (φ u₀) ∧
      IsApproxTangentialFDerivAt k f M L (φ u₀) ∧
      (∀ L', IsApproxTangentialFDerivAt k f M L' (φ u₀) → L' = L) := by
  let T := fderiv ℝ φ u₀; let P : Submodule ℝ E := LinearMap.range T.toLinearMap
  let L : E →L[ℝ] F := (fderiv ℝ ψ u₀).comp (pinvCLM T)
  obtain ⟨hpinv_left, hpinv_proj⟩ := pinvCLM_comp_self_and_proj hinj
  have hP_tan : IsApproximateTangentPlaneAt k M (φ u₀) P := by
    refine isApproximateTangentPlaneAt_iff.mpr
      ⟨(LinearMap.finrank_range_of_inj hinj).trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)),
        (isApproximateTangentPlaneAt_iff.mp hTanM.1).2.1, fun ε hε ↦ ?_⟩
    obtain ⟨r₀, hr₀, hcone⟩ :=
      (hdφ.hasFDerivAt.hasFDerivWithinAt (s := B)).exists_pos_forall_infDist_range_le hu₀ hAnti hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcompl
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨_, hr⟩
    refine ENNReal.div_le_div_right (measure_mono ?_) _; rintro z ⟨⟨hzM, hzB⟩, hlt⟩
    exact ⟨⟨hzM, fun hzS ↦ not_lt_of_ge (hcone z hzS ((mem_closedBall.mp hzB).trans_lt hr)) hlt⟩,
      hzB⟩
  have hP_eq : P = approxTangentPlane k M (φ u₀) := hTanM.2 P hP_tan
  have hL_proj : L.comp P.starProjection = L := by rw [ContinuousLinearMap.comp_assoc, hpinv_proj]
  have hLT : L.comp T = fderiv ℝ ψ u₀ := by
    rw [ContinuousLinearMap.comp_assoc, hpinv_left, ContinuousLinearMap.comp_id]
  have hL_approx : IsApproxTangentialFDerivAt k f M L (φ u₀) := by
    refine ⟨P, hP_tan, hL_proj, fun ε hε ↦ ?_⟩
    let c : ℝ := (1 + ‖L‖) * ((Lφ : ℝ) + 1); have hc_pos : 0 < c := by positivity
    let η : ℝ := ε / c; have hη_pos : 0 < η := div_pos hε hc_pos
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff_ball.mp
      (hdφ.hasFDerivAt.isLittleO.bound hη_pos)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.eventually_nhds_iff_ball.mp
      (hdψ.hasFDerivAt.isLittleO.bound hη_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcompl
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min hδ₁ hδ₂) (by positivity : 0 < (Lφ : ℝ) + 1))]
      with r ⟨_, hr⟩
    refine ENNReal.div_le_div_right (measure_mono ?_) _; rintro z ⟨⟨hzM, hzB⟩, hlt⟩
    refine ⟨⟨hzM, fun ⟨u, huB, hφu⟩ ↦ not_lt_of_ge ?_ hlt⟩, hzB⟩; subst hφu
    have hdist_u : ‖u - u₀‖ ≤ (Lφ : ℝ) * dist (φ u) (φ u₀) := by
      simpa only [Subtype.dist_eq, domRestrict_apply, dist_eq_norm] using
        hAnti.le_mul_dist ⟨u, huB⟩ ⟨u₀, hu₀⟩
    have hu_lt : ‖u - u₀‖ < min δ₁ δ₂ := by
      have h1 := (lt_div_iff₀' (by positivity : 0 < (Lφ : ℝ) + 1)).mp
        ((mem_closedBall.mp hzB).trans_lt hr)
      linarith [dist_nonneg (x := φ u) (y := φ u₀)]
    have he₁ := hb₁ u (mem_ball_iff_norm.mpr (hu_lt.trans_le (min_le_left _ _)))
    have he₂ := hb₂ u (mem_ball_iff_norm.mpr (hu_lt.trans_le (min_le_right _ _)))
    have hid : f (φ u) - f (φ u₀) - L (φ u - φ u₀) =
        (ψ u - ψ u₀ - fderiv ℝ ψ u₀ (u - u₀)) - L (φ u - φ u₀ - T (u - u₀)) := by
      have h1 : fderiv ℝ ψ u₀ (u - u₀) = L (T (u - u₀)) := by
        rw [← hLT, ContinuousLinearMap.comp_apply]
      have hfu : f (φ u) = ψ u := (hψ_eq huB).symm
      have hfu₀ : f (φ u₀) = ψ u₀ := (hψ_eq hu₀).symm
      rw [hfu, hfu₀, h1, L.map_sub (φ u - φ u₀) _]; abel
    calc ‖f (φ u) - f (φ u₀) - L (φ u - φ u₀)‖
        ≤ ‖ψ u - ψ u₀ - fderiv ℝ ψ u₀ (u - u₀)‖ + ‖L‖ * ‖φ u - φ u₀ - T (u - u₀)‖ :=
          hid ▸ (norm_sub_le _ _).trans (add_le_add_right (L.le_opNorm _) _)
      _ ≤ η * ‖u - u₀‖ + ‖L‖ * (η * ‖u - u₀‖) := by gcongr
      _ = (1 + ‖L‖) * η * ‖u - u₀‖ := by ring
      _ ≤ (1 + ‖L‖) * η * (((Lφ : ℝ) + 1) * dist (φ u) (φ u₀)) := by
          gcongr; linarith [dist_nonneg (x := φ u) (y := φ u₀)]
      _ = ε * dist (φ u) (φ u₀) := by dsimp [η, c]; field_simp [hc_pos.ne']
  refine ⟨hP_eq, hL_approx, fun L' ⟨Q, hQ, hL'Q, herr'⟩ ↦ ?_⟩
  rw [(hTanM.2 Q hQ).trans hP_eq.symm] at hL'Q
  have hsub_proj : (L' - L).comp P.starProjection = L' - L := by
    rw [ContinuousLinearMap.sub_comp, hL'Q, hL_proj]
  refine sub_eq_zero.mp (eq_zero_of_tendsto_linear_error_on_patch hLip hAnti hBM hu₀ hdens
    hdφ.hasFDerivAt hsub_proj fun ε hε ↦ ?_)
  have h1 := (isApproxTangentialFDerivAt_iff.mp hL_approx).choose_spec.2.2 (ε / 2) (half_pos hε)
  have h2 := herr' (ε / 2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by rw [← add_zero (0 : ℝ≥0∞)]; exact h1.add h2) (Eventually.of_forall fun _ ↦ zero_le)
    (Eventually.of_forall fun r ↦ ?_)
  rw [← ENNReal.add_div]
  refine ENNReal.div_le_div_right ((measure_mono ?_).trans (measure_union_le _ _)) _
  intro z ⟨hzMB, hlt⟩
  have htri : ‖(L' - L) (z - φ u₀)‖ ≤
      ‖f z - f (φ u₀) - L (z - φ u₀)‖ + ‖f z - f (φ u₀) - L' (z - φ u₀)‖ :=
    (show (L' - L) (z - φ u₀) =
      (f z - f (φ u₀) - L (z - φ u₀)) - (f z - f (φ u₀) - L' (z - φ u₀)) by
        rw [_root_.sub_apply]; abel) ▸ norm_sub_le _ _
  by_cases hc : (ε / 2) * dist z (φ u₀) < ‖f z - f (φ u₀) - L (z - φ u₀)‖
  · exact Or.inl ⟨hzMB, hc⟩
  · exact Or.inr ⟨hzMB, by linarith⟩

private lemma patch_pointwise_tangential_calculus {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} {M : Set E} {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M)
    {B : Set (EuclideanSpace ℝ (Fin k))} {φ : EuclideanSpace ℝ (Fin k) → E}
    {ψ : EuclideanSpace ℝ (Fin k) → F} {Kφ Lφ : ℝ≥0}
    (hLip : LipschitzWith Kφ φ) (hAnti : AntilipschitzWith Lφ (B.domRestrict φ))
    (hBM : φ '' B ⊆ M) (hψ_eq : EqOn ψ (f ∘ φ) B) {u₀ : EuclideanSpace ℝ (Fin k)} (hu₀ : u₀ ∈ B)
    (hdens : ∀ (m : ℕ) (w : ℝ → EuclideanSpace ℝ (Fin k)) (δ : ℝ → ℝ),
      Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝[>] 0) →
      (∀ᶠ ρ in 𝓝[>] (0 : ℝ), u₀ ∈ closedBall (w ρ) ((m : ℝ) * δ ρ)) →
      Tendsto (fun ρ ↦ volume (B ∩ closedBall (w ρ) (δ ρ)) / volume (closedBall (w ρ) (δ ρ)))
        (𝓝[>] 0) (𝓝 1))
    (hdφ : DifferentiableAt ℝ φ u₀) (hinj : Function.Injective (fderiv ℝ φ u₀))
    (hdψ : DifferentiableAt ℝ ψ u₀)
    (hTanM : IsApproximateTangentPlaneAt k M (φ u₀) (approxTangentPlane k M (φ u₀)) ∧
      ∀ P, IsApproximateTangentPlaneAt k M (φ u₀) P → P = approxTangentPlane k M (φ u₀))
    (hcompl : Tendsto (fun r ↦ μHE[k] ((M \ φ '' B) ∩ closedBall (φ u₀) r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0)) :
    let T := fderiv ℝ φ u₀
    let L := (fderiv ℝ ψ u₀).comp (pinvCLM T)
    LinearMap.range T.toLinearMap = approxTangentPlane k M (φ u₀) ∧
      IsApproxTangentialFDerivAt k f M L (φ u₀) ∧
      (∀ L', IsApproxTangentialFDerivAt k f M L' (φ u₀) → L' = L) ∧
      approxTangentialFDeriv k f M (φ u₀) = L ∧
      fderiv ℝ ψ u₀ = (approxTangentialFDeriv k f M (φ u₀)).comp T ∧
      HasFDerivWithinAt (f ∘ φ) ((approxTangentialFDeriv k f M (φ u₀)).comp T) B u₀ ∧
      ‖approxTangentialFDeriv k f M (φ u₀)‖ ≤ K ∧
      approxTangentialJacobian k f M (φ u₀) ≤ (K : ℝ) ^ k := by
  let T := fderiv ℝ φ u₀; let P : Submodule ℝ E := LinearMap.range T.toLinearMap
  let L : E →L[ℝ] F := (fderiv ℝ ψ u₀).comp (pinvCLM T)
  obtain ⟨hpinv_left, hpinv_proj⟩ := pinvCLM_comp_self_and_proj hinj
  obtain ⟨hP_eq, hL_approx, hL_uniq⟩ := patch_isApproxTangentialFDerivAt_and_unique
    hLip hAnti hBM hψ_eq hu₀ hdens hdφ hinj hdψ hTanM hcompl
  have hD_eq : approxTangentialFDeriv k f M (φ u₀) = L :=
    approxTangentialFDeriv_eq_of_unique hTanM.1 hTanM.2 hL_approx hL_uniq
  have hLT : L.comp T = fderiv ℝ ψ u₀ := by
    rw [ContinuousLinearMap.comp_assoc, hpinv_left, ContinuousLinearMap.comp_id]
  have hchain_ψ : fderiv ℝ ψ u₀ = (approxTangentialFDeriv k f M (φ u₀)).comp T := by
    rw [hD_eq, hLT]
  have hchain_within :
      HasFDerivWithinAt (f ∘ φ) ((approxTangentialFDeriv k f M (φ u₀)).comp T) B u₀ :=
    hchain_ψ ▸ hdψ.hasFDerivAt.hasFDerivWithinAt.congr hψ_eq.symm (hψ_eq hu₀).symm
  have hd₀_dens := hdens 0 (fun _ ↦ u₀) id tendsto_id (Eventually.of_forall fun _ ↦ by simp)
  have hdir_bound (v : EuclideanSpace ℝ (Fin k)) : ‖fderiv ℝ ψ u₀ v‖ ≤ (K : ℝ) * ‖T v‖ :=
    norm_fderivWithin_le_mul_of_density_one hd₀_dens (NNReal.coe_nonneg K)
      hdφ.hasFDerivAt.hasFDerivWithinAt hdψ.hasFDerivAt.hasFDerivWithinAt
      (fun u huB ↦ by
        rw [hψ_eq huB, hψ_eq hu₀, Function.comp_apply, Function.comp_apply]
        simpa only [dist_eq_norm] using hf.dist_le_mul (φ u) (hBM ⟨u, huB, rfl⟩)
          (φ u₀) (hBM ⟨u₀, hu₀, rfl⟩)) v
  have hnorm_le : ‖approxTangentialFDeriv k f M (φ u₀)‖ ≤ K := by
    rw [hD_eq]; refine ContinuousLinearMap.opNorm_le_bound L (NNReal.coe_nonneg K) fun z ↦ ?_
    obtain ⟨v, hv⟩ : ∃ v, T v = P.starProjection z := Submodule.starProjection_apply_mem P z
    have hLz : L z = fderiv ℝ ψ u₀ v := by
      rw [← show L.comp P.starProjection = L by rw [ContinuousLinearMap.comp_assoc, hpinv_proj],
        ContinuousLinearMap.comp_apply, ← hv, ← ContinuousLinearMap.comp_apply, hLT]
    calc ‖L z‖ = ‖fderiv ℝ ψ u₀ v‖ := congrArg norm hLz
      _ ≤ (K : ℝ) * ‖P.starProjection z‖ := hv ▸ hdir_bound v
      _ ≤ (K : ℝ) * ‖z‖ := mul_le_mul_of_nonneg_left
          ((P.starProjection.le_opNorm z).trans
            (mul_le_of_le_one_left (norm_nonneg z) P.starProjection_norm_le)) (NNReal.coe_nonneg K)
  have hjac_le : approxTangentialJacobian k f M (φ u₀) ≤ (K : ℝ) ^ k := by
    let S := (approxTangentialFDeriv k f M (φ u₀)).comp (approxTangentPlane k M (φ u₀)).subtypeL
    rw [approxTangentialJacobian_def, LinearMap.normDet_eq_prod_singularValues,
      (isApproximateTangentPlaneAt_iff.mp hTanM.1).1]
    refine (Finset.prod_le_prod₀ (g := fun _ ↦ (K : ℝ))
      (fun i _ ↦ S.toLinearMap.singularValues_nonneg i) fun i _ ↦ ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_range])
    refine LinearMap.singularValues_le_of_norm_apply_le (NNReal.coe_nonneg K) (fun y ↦ ?_) i
    have hS_norm : ‖S‖ ≤ K := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp)).trans hnorm_le)
    exact (S.le_opNorm y).trans (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg y))
  exact ⟨hP_eq, hL_approx, hL_uniq, hD_eq, hchain_ψ, hchain_within, hnorm_le, hjac_le⟩

end RademacherHelpers

section PatchSelectorHelper

private lemma exists_measurable_ae_eq_of_patch_cover {E α : Type*} [EMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace α] [Inhabited α]
    {k : ℕ} {M : Set E} (hMm : NullMeasurableSet M μHE[k]) {S : ℕ → Set E}
    (hSm : ∀ n, MeasurableSet (S n)) (hcov : μHE[k] (M \ ⋃ n, S n) = 0) {g : E → α}
    (hpiece : ∀ n, ∃ g_n : E → α, Measurable g_n ∧ ∀ᵐ x ∂μHE[k], x ∈ S n → g_n x = g x) :
    ∃ G : E → α, Measurable G ∧ G =ᵐ[μHE[k].restrict M] g := by
  classical
  choose g_n hgn_m hgn_ae using hpiece
  let S_all : Set E := ⋃ n, S n
  have hindex (x : S_all) : ∃ n, (x : E) ∈ S n := mem_iUnion.mp x.property
  let F_sel : S_all → α := fun x ↦ g_n (Nat.find (hindex x)) x.val
  have hF_meas : Measurable F_sel := Measurable.find
    (fun n ↦ (hgn_m n).comp measurable_subtypeVal)
    (fun n ↦ (hSm n).preimage measurable_subtypeVal) hindex
  obtain ⟨G, hGm, hG_ext⟩ := (MeasurableEmbedding.subtypeVal (MeasurableSet.iUnion hSm))
    |>.exists_measurable_extend hF_meas fun _ ↦ ⟨default⟩
  refine ⟨G, hGm, ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff'₀ hMm]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hcov, ae_all_iff.mpr hgn_ae] with x hcovx hpx hxM
  have hxS : x ∈ S_all := not_not.mp fun h ↦ hcovx ⟨hxM, h⟩
  exact (congrFun hG_ext ⟨x, hxS⟩).trans (hpx _ (Nat.find_spec (hindex ⟨x, hxS⟩)))

end PatchSelectorHelper

section RectifiableRademacher
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Bi-Lipschitz patch chain rule (parameter-extension form).** Let `M ⊆ E` be `μHE[k]`-null-
measurable and countably `k`-rectifiable with locally finite `μHE[k].restrict M` measure,
`f : E → F` be `K`-Lipschitz on `M`, `B ⊆ EuclideanSpace ℝ (Fin k)` be Borel measurable,
`φ : EuclideanSpace ℝ (Fin k) → E` be `Kφ`-Lipschitz and `Lφ`-antilipschitz on `B` with
`φ '' B ⊆ M`, and `ψ : EuclideanSpace ℝ (Fin k) → F` be `Kψ`-Lipschitz with `EqOn ψ (f ∘ φ) B`. -/
theorem ae_fderiv_eq_approxTangentialFDeriv_comp_of_lipschitzWith_eqOn {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hM : TauCeti.CountablyRectifiable k M)
    (hMm : NullMeasurableSet M μHE[k]) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M)
    {B : Set (EuclideanSpace ℝ (Fin k))} (hBm : MeasurableSet B)
    {φ : EuclideanSpace ℝ (Fin k) → E} {Kφ Lφ : ℝ≥0} (hLip : LipschitzWith Kφ φ)
    (hAnti : AntilipschitzWith Lφ (B.domRestrict φ)) (hBM : φ '' B ⊆ M)
    {ψ : EuclideanSpace ℝ (Fin k) → F} {Kψ : ℝ≥0} (hLipψ : LipschitzWith Kψ ψ)
    (hψ_eq : EqOn ψ (f ∘ φ) B) :
    ∀ᵐ u ∂volume, u ∈ B →
      DifferentiableAt ℝ φ u ∧ DifferentiableAt ℝ ψ u ∧
      Function.Injective (fderiv ℝ φ u) ∧
      LinearMap.range (fderiv ℝ φ u).toLinearMap = approxTangentPlane k M (φ u) ∧
      IsApproxTangentialFDerivAt k f M (approxTangentialFDeriv k f M (φ u)) (φ u) ∧
      (∀ L', IsApproxTangentialFDerivAt k f M L' (φ u) →
        L' = approxTangentialFDeriv k f M (φ u)) ∧
      fderiv ℝ ψ u = (approxTangentialFDeriv k f M (φ u)).comp (fderiv ℝ φ u) ∧
      HasFDerivWithinAt (f ∘ φ) ((approxTangentialFDeriv k f M (φ u)).comp (fderiv ℝ φ u)) B u ∧
      ‖approxTangentialFDeriv k f M (φ u)‖ ≤ K ∧
      approxTangentialJacobian k f M (φ u) ≤ (K : ℝ) ^ k := by
  let S : Set E := φ '' B
  have hSm : MeasurableSet S := hBm.image_of_continuousOn_injOn hLip.continuous.continuousOn
    (injOn_iff_injective.mpr hAnti.injective)
  have _ : IsLocallyFiniteMeasure (μHE[k].restrict (M \ S)) := by
    rw [Set.sdiff_eq, inter_comm, ← Measure.restrict_restrict hSm.compl]; infer_instance
  have hcompl_ae :=
    TauCeti.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div_of_isLocallyFiniteMeasure
      k (hMm.diff hSm.nullMeasurableSet)
  have hcompl_M : ∀ᵐ x ∂μHE[k], x ∈ M → (x ∈ S → Tendsto (fun r ↦
      μHE[k] ((M \ S) ∩ closedBall x r) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0)) := by
    filter_upwards [hcompl_ae] with x hx _ hxS using hx fun h ↦ h.2 hxS
  have hreg_null : volume (B ∩ φ ⁻¹' (φ '' {u | DifferentiableAt ℝ φ u ∧
      (fderiv ℝ φ u).normDet ≠ 0}ᶜ)) = 0 := by
    refine volume_inter_preimage_eq_zero_of_antilipschitz hAnti ?_
    simpa only [finrank_euclideanSpace_fin] using
      hLip.euclideanHausdorffMeasure_image_compl_setOf_regular
  filter_upwards [ae_offCenter_density_one B, hLip.ae_differentiableAt,
    hLipψ.ae_differentiableAt, measure_eq_zero_iff_ae_notMem.mp hreg_null,
    ae_pullback_of_antilipschitz hAnti hBM
      (hM.ae_isApproximateTangentPlaneAt_approxTangentPlane hMm),
    ae_pullback_of_antilipschitz hAnti hBM hcompl_M] with u hdens hdφ hdψ hnreg hTan hcompl huB
  have hreg : DifferentiableAt ℝ φ u ∧ (fderiv ℝ φ u).normDet ≠ 0 := by
    by_contra hc; exact hnreg ⟨huB, u, hc, rfl⟩
  have hinj : Function.Injective (fderiv ℝ φ u) :=
    ((fderiv ℝ φ u).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hreg.2
  obtain ⟨hP_eq, hL_approx, hL_uniq, hD_eq, hchain_ψ, hchain_w, hnorm, hjac⟩ :=
    patch_pointwise_tangential_calculus hf hLip hAnti hBM hψ_eq huB (hdens huB) hdφ hinj hdψ
      (hTan huB) (hcompl huB ⟨u, huB, rfl⟩)
  exact ⟨hdφ, hdψ, hinj, hP_eq, hD_eq ▸ hL_approx,
    fun L' hL' ↦ (hL_uniq L' hL').trans hD_eq.symm, hchain_ψ, hchain_w, hnorm, hjac⟩

/-- **Bi-Lipschitz patch chain rule (intrinsic within-patch form).** Under `LipschitzOnWith K f M`
alone, at Lebesgue-almost every `u ∈ B`, `φ` is differentiable at `u` with injective derivative
onto `approxTangentPlane k M (φ u)` and `f ∘ φ` has within-set Fréchet derivative
`(approxTangentialFDeriv k f M (φ u)).comp (fderiv ℝ φ u)` on `B` at `u`. -/
theorem ae_hasFDerivWithinAt_comp_on_bilipschitz_patch {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hM : TauCeti.CountablyRectifiable k M)
    (hMm : NullMeasurableSet M μHE[k]) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M)
    {B : Set (EuclideanSpace ℝ (Fin k))} (hBm : MeasurableSet B)
    {φ : EuclideanSpace ℝ (Fin k) → E} {Kφ Lφ : ℝ≥0} (hLip : LipschitzWith Kφ φ)
    (hAnti : AntilipschitzWith Lφ (B.domRestrict φ)) (hBM : φ '' B ⊆ M) :
    ∀ᵐ u ∂volume, u ∈ B →
      DifferentiableAt ℝ φ u ∧ Function.Injective (fderiv ℝ φ u) ∧
      LinearMap.range (fderiv ℝ φ u).toLinearMap = approxTangentPlane k M (φ u) ∧
      HasFDerivWithinAt (f ∘ φ) ((approxTangentialFDeriv k f M (φ u)).comp (fderiv ℝ φ u)) B u := by
  obtain ⟨ψ, hLipψ, hψ_eq⟩ :=
    (hf.comp hLip.lipschitzOnWith (mapsTo_iff_image_subset.mpr hBM)).extend_finite_dimension
  filter_upwards [ae_fderiv_eq_approxTangentialFDeriv_comp_of_lipschitzWith_eqOn hM hMm hf hBm
    hLip hAnti hBM hLipψ hψ_eq.symm] with u hu huB
  obtain ⟨hdφ, _, hinj, hrange, _, _, _, hwithin, _, _⟩ := hu huB
  exact ⟨hdφ, hinj, hrange, hwithin⟩

/-- **Bi-Lipschitz patch chain rule (ambient Lipschitz extension form).** For any globally
`Kg`-Lipschitz map `g : E → F` agreeing with `f` on `M`, at Lebesgue-almost every `u ∈ B`, both `φ`
and `g ∘ φ` are Fréchet differentiable at `u` with
`fderiv ℝ (g ∘ φ) u = (approxTangentialFDeriv k f M (φ u)).comp (fderiv ℝ φ u)`. -/
theorem ae_fderiv_comp_eq_approxTangentialFDeriv_comp_of_lipschitzWith {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hM : TauCeti.CountablyRectifiable k M)
    (hMm : NullMeasurableSet M μHE[k]) {f g : E → F} {K Kg : ℝ≥0} (hf : LipschitzOnWith K f M)
    (hg : LipschitzWith Kg g) (hfg : EqOn g f M)
    {B : Set (EuclideanSpace ℝ (Fin k))} (hBm : MeasurableSet B)
    {φ : EuclideanSpace ℝ (Fin k) → E} {Kφ Lφ : ℝ≥0} (hLip : LipschitzWith Kφ φ)
    (hAnti : AntilipschitzWith Lφ (B.domRestrict φ)) (hBM : φ '' B ⊆ M) :
    ∀ᵐ u ∂volume, u ∈ B →
      DifferentiableAt ℝ φ u ∧ DifferentiableAt ℝ (g ∘ φ) u ∧
      Function.Injective (fderiv ℝ φ u) ∧
      LinearMap.range (fderiv ℝ φ u).toLinearMap = approxTangentPlane k M (φ u) ∧
      fderiv ℝ (g ∘ φ) u = (approxTangentialFDeriv k f M (φ u)).comp (fderiv ℝ φ u) := by
  filter_upwards [ae_fderiv_eq_approxTangentialFDeriv_comp_of_lipschitzWith_eqOn hM hMm hf hBm
    hLip hAnti hBM (hg.comp hLip) (fun u huB ↦ hfg (hBM ⟨u, huB, rfl⟩))] with u hu huB
  obtain ⟨hdφ, hdψ, hinj, hrange, _, _, hchain, _, _, _⟩ := hu huB
  exact ⟨hdφ, hdψ, hinj, hrange, hchain⟩

/-- **Rectifiable Rademacher theorem.** If `M ⊆ E` is `μHE[k]`-null-measurable and countably
`k`-rectifiable with locally finite `μHE[k].restrict M` measure and `f : E → F` is `K`-Lipschitz on
`M`, then at `μHE[k]`-almost every `x ∈ M`, `approxTangentPlane k M x` is the unique approximate
tangent `k`-plane of `M` at `x`, `approxTangentialFDeriv k f M x` is the unique approximate
tangential derivative of `f` along `M` at `x`, `‖approxTangentialFDeriv k f M x‖ ≤ K`, and
`approxTangentialJacobian k f M x ≤ K ^ k`. -/
theorem ae_isApproxTangentialFDerivAt_approxTangentialFDeriv {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hM : TauCeti.CountablyRectifiable k M)
    (hMm : NullMeasurableSet M μHE[k]) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M) :
    ∀ᵐ x ∂μHE[k], x ∈ M →
      (IsApproximateTangentPlaneAt k M x (approxTangentPlane k M x) ∧
        ∀ P, IsApproximateTangentPlaneAt k M x P → P = approxTangentPlane k M x) ∧
      (IsApproxTangentialFDerivAt k f M (approxTangentialFDeriv k f M x) x ∧
        ∀ L, IsApproxTangentialFDerivAt k f M L x → L = approxTangentialFDeriv k f M x) ∧
      ‖approxTangentialFDeriv k f M x‖ ≤ K ∧
      approxTangentialJacobian k f M x ≤ (K : ℝ) ^ k := by
  obtain ⟨B, φ, hBm, hLip_ex, _, hAnti, hBM, _, _, hcov⟩ :=
    hM.exists_disjoint_nearIsometric_cover hMm (ε := 1 / 2) (by norm_num) (by norm_num)
  choose Kφ hLip using hLip_ex
  have hpatch (n : ℕ) : ∀ᵐ x ∂μHE[k], x ∈ φ n '' B n →
      (IsApproxTangentialFDerivAt k f M (approxTangentialFDeriv k f M x) x ∧
        ∀ L, IsApproxTangentialFDerivAt k f M L x → L = approxTangentialFDeriv k f M x) ∧
      ‖approxTangentialFDeriv k f M x‖ ≤ K ∧
      approxTangentialJacobian k f M x ≤ (K : ℝ) ^ k := by
    have hfφ := hf.comp (hLip n).lipschitzOnWith (mapsTo_iff_image_subset.mpr (hBM n))
    obtain ⟨ψ, hLipψ, hψ_eq⟩ := hfφ.extend_finite_dimension
    have hae := ae_fderiv_eq_approxTangentialFDeriv_comp_of_lipschitzWith_eqOn
      hM hMm hf (hBm n) (hLip n) (hAnti n) (hBM n) hLipψ hψ_eq.symm
    refine ae_image_of_ae_param (hLip n) (hae.mono fun u hu huB ↦ ?_)
    obtain ⟨_, _, _, _, h1, h2, _, _, h3, h4⟩ := hu huB; exact ⟨⟨h1, h2⟩, h3, h4⟩
  filter_upwards [hM.ae_isApproximateTangentPlaneAt_approxTangentPlane hMm,
    measure_eq_zero_iff_ae_notMem.mp hcov, ae_all_iff.mpr hpatch] with x hTan hcovx hpx hxM
  obtain ⟨n, hxn⟩ := mem_iUnion.mp (not_not.mp fun h ↦ hcovx ⟨hxM, h⟩)
  exact ⟨hTan hxM, hpx n hxn⟩

/-- **Borel measurable tangential derivative selector.** Under the hypotheses of the rectifiable
Rademacher theorem, there exists a Borel measurable operator field `D : E → E →L[ℝ] F` agreeing
`(μHE[k].restrict M)`-almost everywhere with `approxTangentialFDeriv k f M`. -/
theorem exists_measurable_ae_eq_approxTangentialFDeriv {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hM : TauCeti.CountablyRectifiable k M)
    (hMm : NullMeasurableSet M μHE[k]) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M) :
    ∃ D : E → E →L[ℝ] F, Measurable D ∧
      D =ᵐ[μHE[k].restrict M] approxTangentialFDeriv k f M := by
  obtain ⟨B, φ, hBm, hLip_ex, _, hAnti, hBM, _, hSm, hcov⟩ :=
    hM.exists_disjoint_nearIsometric_cover hMm (ε := 1 / 2) (by norm_num) (by norm_num)
  choose Kφ hLip using hLip_ex
  refine exists_measurable_ae_eq_of_patch_cover hMm hSm hcov fun n ↦ ?_
  have hfφ := hf.comp (hLip n).lipschitzOnWith (mapsTo_iff_image_subset.mpr (hBM n))
  obtain ⟨ψ, hLipψ, hψ_eq⟩ := hfφ.extend_finite_dimension
  have he := (hLip n).continuous.continuousOn.measurableEmbedding (hBm n)
    (injOn_iff_injective.mpr (hAnti n).injective)
  let α : B n → E →L[ℝ] F := fun u ↦ (fderiv ℝ ψ u.val).comp (pinvCLM (fderiv ℝ (φ n) u.val))
  have hα_meas : Measurable α := (measurable_clm_comp (measurable_fderiv ℝ ψ)
    ((measurable_pinvCLM k).comp (measurable_fderiv ℝ (φ n)))).comp measurable_subtypeVal
  obtain ⟨D_n, hDn_m, hDn_eq⟩ := he.exists_measurable_extend (g := α) hα_meas (fun _ ↦ ⟨0⟩)
  refine ⟨D_n, hDn_m, ae_image_of_ae_param (hLip n) ?_⟩
  refine (ae_fderiv_eq_approxTangentialFDeriv_comp_of_lipschitzWith_eqOn hM hMm hf (hBm n)
    (hLip n) (hAnti n) (hBM n) hLipψ hψ_eq.symm).mono fun u hu huB ↦ ?_
  obtain ⟨_, _, hinj, hrange, _, _, hchain, _, _, _⟩ := hu huB
  obtain ⟨hpinv_left, hpinv_proj⟩ := pinvCLM_comp_self_and_proj hinj
  have hpinv_right : (fderiv ℝ (φ n) u).comp (pinvCLM (fderiv ℝ (φ n) u)) =
      (approxTangentPlane k M (φ n u)).starProjection := by
    ext z; obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (φ n) u v =
        (LinearMap.range (fderiv ℝ (φ n) u).toLinearMap).starProjection z :=
      LinearMap.mem_range.mp (Submodule.starProjection_apply_mem _ z)
    have hleft_v : pinvCLM (fderiv ℝ (φ n) u) (fderiv ℝ (φ n) u v) = v :=
      ContinuousLinearMap.ext_iff.mp hpinv_left v
    rw [ContinuousLinearMap.comp_apply, ← hpinv_proj, ContinuousLinearMap.comp_apply, ← hv,
      hleft_v, hv]
    exact congrArg (fun W : Submodule ℝ E ↦ W.starProjection z) hrange
  refine (congrFun hDn_eq ⟨u, huB⟩).trans ?_
  dsimp only [α]; rw [hchain, ContinuousLinearMap.comp_assoc, hpinv_right,
    ← approxTangentProjection_def, approxTangentialFDeriv_comp_approxTangentProjection]

/-- Strong `(μHE[k].restrict M)`-measurability of `approxTangentialFDeriv k f M`. -/
theorem aestronglyMeasurable_approxTangentialFDeriv {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hM : TauCeti.CountablyRectifiable k M)
    (hMm : NullMeasurableSet M μHE[k]) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M) :
    AEStronglyMeasurable (approxTangentialFDeriv k f M) (μHE[k].restrict M) :=
  let ⟨_, hDm, hDeq⟩ := exists_measurable_ae_eq_approxTangentialFDeriv hM hMm hf
  hDm.aestronglyMeasurable.congr hDeq

/-- Almost-everywhere `(μHE[k].restrict M)`-measurability of `approxTangentialCojacobian k f M`. -/
theorem aemeasurable_approxTangentialCojacobian {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hM : TauCeti.CountablyRectifiable k M)
    (hMm : NullMeasurableSet M μHE[k]) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M) :
    AEMeasurable (approxTangentialCojacobian k f M) (μHE[k].restrict M) := by
  obtain ⟨D, hDm, hDeq⟩ := exists_measurable_ae_eq_approxTangentialFDeriv hM hMm hf
  refine ((ContinuousLinearMap.continuous_normDet.comp
    ContinuousLinearMap.adjoint.continuous).measurable.comp hDm).aemeasurable.congr
    (hDeq.mono fun x hx ↦ ?_)
  change (D x).adjoint.normDet = approxTangentialCojacobian k f M x
  rw [hx, approxTangentialCojacobian_eq_normDet_adjoint]

/-- Almost-everywhere `(μHE[k].restrict M)`-measurability of `approxTangentialJacobian k f M`. -/
theorem aemeasurable_approxTangentialJacobian {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hM : TauCeti.CountablyRectifiable k M)
    (hMm : NullMeasurableSet M μHE[k]) {f : E → F} {K : ℝ≥0} (hf : LipschitzOnWith K f M) :
    AEMeasurable (approxTangentialJacobian k f M) (μHE[k].restrict M) := by
  obtain ⟨B, φ, hBm, hLip_ex, _, hAnti, hBM, _, hSm, hcov⟩ :=
    hM.exists_disjoint_nearIsometric_cover hMm (ε := 1 / 2) (by norm_num) (by norm_num)
  choose Kφ hLip using hLip_ex
  suffices hex : ∃ J : E → ℝ, Measurable J ∧
      J =ᵐ[μHE[k].restrict M] approxTangentialJacobian k f M from
    let ⟨J, hJm, hJeq⟩ := hex; hJm.aemeasurable.congr hJeq
  refine exists_measurable_ae_eq_of_patch_cover hMm hSm hcov fun n ↦ ?_
  have hfφ := hf.comp (hLip n).lipschitzOnWith (mapsTo_iff_image_subset.mpr (hBM n))
  obtain ⟨ψ, hLipψ, hψ_eq⟩ := hfφ.extend_finite_dimension
  have he := (hLip n).continuous.continuousOn.measurableEmbedding (hBm n)
    (injOn_iff_injective.mpr (hAnti n).injective)
  let β : B n → ℝ := fun u ↦ (fderiv ℝ ψ u.val).normDet / (fderiv ℝ (φ n) u.val).normDet
  have hβ_m : Measurable β :=
    ((ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ ψ)).div
      (ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ (φ n)))).comp
      measurable_subtypeVal
  obtain ⟨J_n, hJn_m, hJn_eq⟩ := he.exists_measurable_extend (g := β) hβ_m (fun _ ↦ ⟨0⟩)
  refine ⟨J_n, hJn_m, ae_image_of_ae_param (hLip n) ?_⟩
  refine (ae_fderiv_eq_approxTangentialFDeriv_comp_of_lipschitzWith_eqOn hM hMm hf (hBm n)
    (hLip n) (hAnti n) (hBM n) hLipψ hψ_eq.symm).mono fun u hu huB ↦ ?_
  obtain ⟨_, _, hinj, hrange, _, _, hchain, _, _, _⟩ := hu huB
  have hdet_ne : (fderiv ℝ (φ n) u).normDet ≠ 0 :=
    ((fderiv ℝ (φ n) u).toLinearMap.normDet_ne_zero_tfae.out 5 1).mp hinj
  have hmult : (fderiv ℝ ψ u).normDet =
      approxTangentialJacobian k f M (φ n u) * (fderiv ℝ (φ n) u).normDet := by
    rw [hchain]
    change ((approxTangentialFDeriv k f M (φ n u)).toLinearMap ∘ₗ
      (fderiv ℝ (φ n) u).toLinearMap).normDet = _
    rw [LinearMap.normDet_comp]
    refine congrArg (· * _) ?_
    exact congrArg (fun W : Submodule ℝ E ↦
      ((approxTangentialFDeriv k f M (φ n u)).comp W.subtypeL).normDet) hrange
  refine (congrFun hJn_eq ⟨u, huB⟩).trans ?_
  dsimp only [β]; rw [hmult, mul_div_cancel_right₀ _ hdet_ne]

end RectifiableRademacher

end MeasureTheory
