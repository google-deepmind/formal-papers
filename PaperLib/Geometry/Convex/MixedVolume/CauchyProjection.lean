module

public import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure
public import PaperLib.Geometry.Convex.SmoothBody

import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Origin-Symmetric Segments, Cauchy's Projection Formula, and Spherical Cosine Integrals

This module develops Cauchy's hyperplane projection formula and spherical cosine integrals in
`EuclideanSpace ℝ (Fin n)`:

1. **Origin-symmetric segments `ConvexBody.symmSegment`**:
   `[-v, v] = {s • v | s ∈ [-1, 1]}`, with coercion, membership, negation/zero identities, and
   exact support function `h_{[-v, v]}(u) = |⟪v, u⟫|`.
2. **Parallel-segment Steiner slice formula and Cauchy's projection formula**:
   `ConvexBody.volume_real_add_smul_symmSegment`,
   `ConvexBody.hasDerivWithinAt_volume_real_add_smul`, `ConvexBody.cauchy_projection_formula`, and
   `ConvexBody.orthHyperplaneProj`.
3. **Spherical cosine integral and planar witness**:
   `ConvexBody.integral_abs_inner_toSphere` (`∫_{S^{n-1}} |⟪v, w⟫| dσ(v) = 2 κ_{n-1} ‖w‖`) and
   `ConvexBody.cauchy_projection_formula_unitBall_two` in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `ConvexBody.symmSegment`, `ConvexBody.symmSegment_def`, `ConvexBody.coe_symmSegment`,
  `ConvexBody.mem_symmSegment`, `ConvexBody.symmSegment_neg`, `ConvexBody.symmSegment_zero`,
  `ConvexBody.innerSupportFun_symmSegment`.
- `ConvexBody.volume_real_add_smul_symmSegment`,
  `ConvexBody.hasDerivWithinAt_volume_real_add_smul`, `ConvexBody.cauchy_projection_formula`,
  `ConvexBody.orthHyperplaneProj`, `ConvexBody.orthHyperplaneProj_apply_self`.
- `ConvexBody.integral_abs_inner_toSphere`, `ConvexBody.cauchy_projection_formula_unitBall_two`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ENNReal Matrix Pointwise RealInnerProductSpace

namespace ConvexBody
/-! ### Section 1: Origin-symmetric segments, Cauchy's projection formula, and cosine integrals -/

section CauchyProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The origin-symmetric line segment `[-v, v] = {s • v | s ∈ [-1, 1]}` in a real inner product
space `E`. -/
def symmSegment (v : E) : ConvexBody E where
  carrier := (fun s : ℝ ↦ s • v) '' Set.Icc (-1 : ℝ) 1
  convex' := (convex_Icc (-1 : ℝ) 1).linear_image (LinearMap.toSpanSingleton ℝ E v)
  isCompact' := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image (continuous_id.smul continuous_const)
  nonempty' := ⟨0, 0, ⟨by norm_num, by norm_num⟩, zero_smul ℝ v⟩

/-- Definitional unfolding of the underlying set of `ConvexBody.symmSegment`. -/
theorem symmSegment_def (v : E) :
    ((symmSegment v : ConvexBody E) : Set E) = (fun s : ℝ ↦ s • v) '' Set.Icc (-1 : ℝ) 1 := (rfl)

/-- Coercion of `symmSegment v` to `Set E`. -/
@[simp, grind =]
theorem coe_symmSegment (v : E) :
    ((symmSegment v : ConvexBody E) : Set E) = (fun s : ℝ ↦ s • v) '' Set.Icc (-1 : ℝ) 1 := (rfl)

/-- Membership in `symmSegment v`. -/
@[simp, grind =]
theorem mem_symmSegment {v x : E} :
    x ∈ symmSegment v ↔ ∃ s ∈ Set.Icc (-1 : ℝ) 1, s • v = x := Iff.rfl

/-- Negation invariance of `symmSegment`: `symmSegment (-v) = symmSegment v`. -/
@[simp, grind =]
theorem symmSegment_neg (v : E) : symmSegment (-v) = symmSegment v := by
  ext x; simp only [coe_symmSegment, Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨s, ⟨h1, h2⟩, hs⟩ ↦ ⟨-s, ⟨by linarith, by linarith⟩, by simpa [neg_smul] using hs⟩,
    fun ⟨s, ⟨h1, h2⟩, hs⟩ ↦ ⟨-s, ⟨by linarith, by linarith⟩, by simpa [neg_smul] using hs⟩⟩

/-- `symmSegment 0` is the zero convex body `{0}`. -/
@[simp, grind =]
theorem symmSegment_zero : symmSegment (0 : E) = 0 := by
  ext x; simp only [coe_symmSegment, coe_zero, Set.mem_image, Set.mem_Icc, smul_zero]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨by norm_num, by norm_num⟩, h.symm⟩⟩

/-- Support function of `symmSegment v`: `h_{[-v, v]}(u) = |⟪v, u⟫|`. -/
@[simp, grind =]
theorem innerSupportFun_symmSegment (v u : E) :
    (symmSegment v).innerSupportFun u = |⟪v, u⟫| := by
  refine le_antisymm ?_ ?_
  · refine (symmSegment v).innerSupportFun_le_iff.mpr ?_
    rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
    rw [real_inner_smul_left]
    calc s * ⟪v, u⟫ ≤ |s * ⟪v, u⟫| := le_abs_self _
      _ = |s| * |⟪v, u⟫| := abs_mul s _
      _ ≤ 1 * |⟪v, u⟫| := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hs1, hs2⟩) (abs_nonneg _)
      _ = |⟪v, u⟫| := one_mul _
  · rcases le_total 0 ⟪v, u⟫ with h | h
    · rw [abs_of_nonneg h]
      exact (by simp : ⟪v, u⟫ = ⟪(1 : ℝ) • v, u⟫).trans_le
        ((symmSegment v).inner_le_innerSupportFun u ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩)
    · rw [abs_of_nonpos h]
      exact (by simp : -⟪v, u⟫ = ⟪(-1 : ℝ) • v, u⟫).trans_le
        ((symmSegment v).inner_le_innerSupportFun u ⟨-1, ⟨le_rfl, by norm_num⟩, rfl⟩)

private lemma starProjection_congr_subspace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W₁ W₂ : Submodule ℝ V} (h : W₁ = W₂) :
    W₁.starProjection = W₂.starProjection := by
  subst h; rfl

/-- Parallel-segment Steiner slice formula: for any convex body `K`, unit vector `v`, hyperplane
projection `P ∈ Gr_{n-1, n}` with `P v = 0`, and `t ≥ 0`,
`volume.real (K + t • symmSegment v) = volume.real K + 2 * t * K.projVol P`. -/
theorem volume_real_add_smul_symmSegment {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (n - 1)} (hPv : P.val v = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        ((K + t • symmSegment v : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set _) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set _) +
        2 * t * K.projVol P := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hsub : Subsingleton E := by
      have : n = 0 := by omega
      subst this; infer_instance
    have h0v : v = 0 := Subsingleton.elim v 0
    simp [h0v] at hv
  let W : Submodule ℝ E := (ℝ ∙ v)ᗮ
  have hrange : LinearMap.range P.val.toLinearMap = W := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp P.property.1) x v).trans
        (by change ⟪x, P.val v⟫ = 0; rw [hPv, inner_zero_right])
    · have hW : Module.finrank ℝ W = n - 1 := by
        have hsum : Module.finrank ℝ (ℝ ∙ v) + Module.finrank ℝ W =
            Module.finrank ℝ E := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
        have hv0 : v ≠ 0 := by intro h; simp [h] at hv
        rw [finrank_euclideanSpace_fin, finrank_span_singleton hv0] at hsum; omega
      rw [finrank_range_of_mem_projectionGrassmannian P.property, hW]
  have hPstar : P.val = W.starProjection :=
    (starProjection_range_eq_self_of_mem_projectionGrassmannian P.property).symm.trans
      (starProjection_congr_subspace hrange)
  let shadow : Set W := {y : W | ∃ s : ℝ, (y : E) + s • v ∈ (K : Set E)}
  have hspan_proj (x : E) : (ℝ ∙ v).starProjection x = ⟪v, x⟫ • v := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.mem_span_singleton.mpr ⟨⟪v, x⟫, rfl⟩) ?_
    intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv, one_pow, mul_one, real_inner_comm x v]
    ring
  have hdecomp (x : E) : P.val x + ⟪v, x⟫ • v = x := by
    have horth : (ℝ ∙ v).starProjection x + W.starProjection x = x :=
      Submodule.starProjection_add_starProjection_orthogonal x
    rwa [← hPstar, hspan_proj, add_comm] at horth
  have hshadow_eq_proj :
      (Subtype.val '' shadow : Set E) = P.val '' (K : Set E) := by
    ext z; simp only [Set.mem_image, shadow, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨s, hs⟩, rfl⟩
      refine ⟨(y : E) + s • v, hs, ?_⟩
      have hyP : P.val y.val = y.val := by
        rw [hPstar]; exact Submodule.starProjection_eq_self_iff.mpr y.property
      rw [map_add, map_smul, hyP, hPv, smul_zero, add_zero]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨P.val x, hrange ▸ ⟨x, rfl⟩⟩, ⟨⟪v, x⟫, by rwa [hdecomp x]⟩, rfl⟩
  have hvol_shadow : (volume : Measure W).real shadow = K.projVol P := by
    rw [projVol_def]
    let eW : LinearMap.range P.val.toLinearMap ≃ₗᵢ[ℝ] W := LinearIsometryEquiv.ofEq _ _ hrange
    have hpre : eW.toMeasurableEquiv ⁻¹' shadow =
        (Subtype.val ⁻¹' (P.val '' (K : Set E)) : Set (LinearMap.range P.val.toLinearMap)) := by
      ext y; simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv]
      constructor
      · intro hy
        have hmem : ((eW y : W) : E) ∈ P.val '' (K : Set E) := by
          rw [← hshadow_eq_proj]; exact ⟨eW y, hy, rfl⟩
        simpa [eW] using hmem
      · intro hy
        have hmem : (y : E) ∈ Subtype.val '' shadow := by rw [hshadow_eq_proj]; exact hy
        rcases hmem with ⟨w, hw, hweq⟩
        rwa [show eW y = w from Subtype.ext hweq.symm]
    rw [← hpre, Measure.real, Measure.real,
      eW.measurePreserving.measure_preimage_equiv (f := eW.toMeasurableEquiv)]
  have hshadow_comp : IsCompact shadow := by
    let projW : E → W := fun x ↦ ⟨W.starProjection x, Submodule.starProjection_apply_mem W x⟩
    have hcont : Continuous projW :=
      (ContinuousLinearMap.continuous _).subtype_mk _
    have himg : shadow = projW '' (K : Set E) := by
      ext y; constructor
      · intro hy
        have hy' : (y : E) ∈ P.val '' (K : Set E) := by
          rw [← hshadow_eq_proj]; exact ⟨y, hy, rfl⟩
        rcases hy' with ⟨x, hx, hxy⟩
        exact ⟨x, hx, Subtype.ext (by simpa [projW, hPstar] using hxy)⟩
      · rintro ⟨x, hx, rfl⟩
        have hmem : (P.val x : E) ∈ Subtype.val '' shadow := by
          rw [hshadow_eq_proj]; exact ⟨x, hx, rfl⟩
        rcases hmem with ⟨w, hw, hweq⟩
        rwa [show projW x = w from Subtype.ext (by simpa [projW, hPstar] using hweq.symm)]
    rw [himg]; exact K.isCompact.image hcont
  let secK (y : W) : Set ℝ := {s : ℝ | (y : E) + s • v ∈ (K : Set E)}
  let secKt (y : W) : Set ℝ :=
    {s : ℝ | (y : E) + s • v ∈ ((K + t • symmSegment v : ConvexBody E) : Set E)}
  have hsecKt_eq (y : W) :
      secKt y = secK y + Set.Icc (-t) t := by
    ext s
    simp only [secKt, secK, coe_add, coe_smul, coe_symmSegment, Set.mem_add, Set.mem_smul_set,
      Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, _, ⟨_, ⟨r, ⟨hr1, hr2⟩, rfl⟩, rfl⟩, hsum⟩
      rw [smul_smul] at hsum
      have hx_orth : P.val x = y.val := by
        have h := congrArg P.val hsum
        have hyP : P.val y.val = y.val := by
          rw [hPstar]; exact Submodule.starProjection_eq_self_iff.mpr y.property
        rw [map_add, map_add, map_smul, map_smul, hyP, hPv, smul_zero, smul_zero,
          add_zero, add_zero] at h
        exact h
      have hx_eq : x = (y : E) + ⟪v, x⟫ • v := by
        have h := (hdecomp x).symm; rwa [hx_orth] at h
      have hs_eq : s = ⟪v, x⟫ + t * r := by
        have h := congrArg (inner ℝ v) hsum
        have hy0 : ⟪v, (y : E)⟫ = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
        rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hv, one_pow, mul_one, mul_one, hy0, zero_add] at h
        exact h.symm
      refine ⟨⟪v, x⟫, ?_, t * r, ⟨by nlinarith, by nlinarith⟩, hs_eq.symm⟩
      rwa [← hx_eq]
    · rintro ⟨a, ha, b, ⟨hb1, hb2⟩, rfl⟩
      refine ⟨(y : E) + a • v, ha, b • v, ?_, by rw [add_smul, add_assoc]⟩
      by_cases ht0 : t = 0
      · subst ht0
        have hb0 : b = 0 := le_antisymm hb2 (by simpa using hb1)
        exact ⟨0, ⟨0, ⟨by norm_num, by norm_num⟩, zero_smul ℝ v⟩, by simp [hb0]⟩
      · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        refine ⟨(b / t) • v, ⟨b / t, ⟨(le_div_iff₀ htpos).mpr (by linarith),
          (div_le_iff₀ htpos).mpr (by linarith)⟩, rfl⟩, ?_⟩
        rw [smul_smul, mul_div_cancel₀ _ ht0]
  have hfiber_len (y : W) :
      (volume : Measure ℝ).real (secKt y) =
        (volume : Measure ℝ).real (secK y) + shadow.indicator (fun _ ↦ 2 * t) y := by
    by_cases hy : y ∈ shadow
    · rcases hy with ⟨s₀, hs₀⟩
      have hy_mem : y ∈ shadow := ⟨s₀, hs₀⟩
      have hne : (secK y).Nonempty := ⟨s₀, hs₀⟩
      have hconvK : Convex ℝ (secK y) := by
        intro a ha b hb u w hu hw huw
        change (y : E) + (u * a + w * b) • v ∈ (K : Set E)
        have hlin : (y : E) + (u * a + w * b) • v =
            u • ((y : E) + a • v) + w • ((y : E) + b • v) := by
          calc (y : E) + (u * a + w * b) • v
              = (u + w) • (y : E) + (u * a + w * b) • v := by rw [huw, one_smul]
            _ = u • ((y : E) + a • v) + w • ((y : E) + b • v) := by
                rw [add_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul]; abel
        rw [hlin]
        exact K.convex ha hb hu hw huw
      have hcompK : IsCompact (secK y) := by
        have hclosed : IsClosed (secK y) :=
          K.isCompact.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
        obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : E)
        refine Metric.isCompact_of_isClosed_isBounded hclosed
          ((Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R + ‖(y : E)‖)).subset fun s hs ↦ ?_)
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        have h1 : ‖(y : E) + s • v‖ ≤ R := mem_closedBall_zero_iff.mp (hR hs)
        have h2 : |s| = ‖s • v‖ := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
        have h3 : ‖s • v‖ ≤ ‖(y : E) + s • v‖ + ‖(y : E)‖ := by
          simpa using norm_sub_le ((y : E) + s • v) (y : E)
        linarith
      have hleK : sInf (secK y) ≤ sSup (secK y) :=
        (csInf_le hcompK.bddBelow hs₀).trans (le_csSup hcompK.bddAbove hs₀)
      have hIccK : secK y = Set.Icc (sInf (secK y)) (sSup (secK y)) :=
        Set.Subset.antisymm (fun x hx ↦ ⟨csInf_le hcompK.bddBelow hx, le_csSup hcompK.bddAbove hx⟩)
          (hconvK.ordConnected.out (hcompK.sInf_mem hne) (hcompK.sSup_mem hne))
      have hsumIcc : Set.Icc (sInf (secK y)) (sSup (secK y)) + Set.Icc (-t) t =
          Set.Icc (sInf (secK y) - t) (sSup (secK y) + t) := by
        ext x; constructor
        · rintro ⟨a, ⟨ha1, ha2⟩, b, ⟨hb1, hb2⟩, rfl⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨hx1, hx2⟩
          let a := min (sSup (secK y)) (max (sInf (secK y)) x)
          refine ⟨a, ⟨le_min hleK (le_max_left _ _), min_le_left _ _⟩, x - a, ?_, by ring⟩
          dsimp [a]
          rcases le_total (sInf (secK y)) x with h1 | h1
          · rw [max_eq_right h1]
            rcases le_total (sSup (secK y)) x with h2 | h2
            · rw [min_eq_left h2]; exact ⟨by linarith, by linarith⟩
            · rw [min_eq_right h2]; exact ⟨by linarith, by linarith⟩
          · rw [max_eq_left h1, min_eq_right hleK]
            exact ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_mem hy_mem, hsecKt_eq, hIccK, hsumIcc,
        Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le hleK]
      ring
    · have hempty : secK y = ∅ := Set.not_nonempty_iff_eq_empty.mp hy
      rw [Set.indicator_of_notMem hy, hsecKt_eq, hempty, Set.empty_add, measureReal_empty, add_zero]
  have hslice_int_and_eq (L : ConvexBody E) :
      Integrable (fun y : W ↦ (volume : Measure ℝ).real {s : ℝ | (y : E) + s • v ∈ (L : Set E)})
        volume ∧
      (volume : Measure E).real (L : Set E) =
        ∫ y : W, (volume : Measure ℝ).real {s : ℝ | (y : E) + s • v ∈ (L : Set E)} := by
    have hnull : NullMeasurableSet (L : Set E) volume :=
      L.isCompact.isClosed.measurableSet.nullMeasurableSet
    obtain ⟨R, hR⟩ := L.isCompact.isBounded.subset_closedBall (0 : E)
    have hfin : ∀ y : W, volume {s : ℝ | (y : E) + s • v ∈ (L : Set E)} < ∞ := fun y ↦ by
      refine lt_of_le_of_lt
        (measure_mono (t := Metric.closedBall (0 : ℝ) (R + ‖(y : E)‖)) fun s hs ↦ ?_)
        measure_closedBall_lt_top
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have h1 : ‖(y : E) + s • v‖ ≤ R := mem_closedBall_zero_iff.mp (hR hs)
      have h2 : |s| = ‖s • v‖ := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
      have h3 : ‖s • v‖ ≤ ‖(y : E) + s • v‖ + ‖(y : E)‖ := by
        simpa using norm_sub_le ((y : E) + s • v) (y : E)
      linarith
    have haemeas := TauCeti.aemeasurable_volume_lineSection v hv hnull
    have hint : Integrable (fun y : W ↦ (volume : Measure ℝ).real
        {s : ℝ | (y : E) + s • v ∈ (L : Set E)}) volume := by
      refine ⟨(ENNReal.measurable_toReal.comp_aemeasurable haemeas).aestronglyMeasurable, ?_⟩
      have heq_lint : (∫⁻ y : W, ‖(volume : Measure ℝ).real
            {s : ℝ | (y : E) + s • v ∈ (L : Set E)}‖ₑ) =
          ∫⁻ y : W, volume {s : ℝ | (y : E) + s • v ∈ (L : Set E)} :=
        lintegral_congr fun y ↦ by
          rw [Real.eNorm_eq_ofReal measureReal_nonneg, Measure.real,
            ENNReal.ofReal_toReal (hfin y).ne]
      rw [hasFiniteIntegral_def, heq_lint,
        ← TauCeti.volume_eq_lintegral_volume_lineSection v hv hnull]
      exact L.isCompact.measure_lt_top
    refine ⟨hint, ?_⟩
    rw [Measure.real, TauCeti.volume_eq_lintegral_volume_lineSection v hv hnull,
      ← integral_toReal haemeas (Eventually.of_forall hfin)]
    rfl
  have hintInd : Integrable (shadow.indicator fun _ : W ↦ 2 * t) volume :=
    (integrableOn_const (hs := hshadow_comp.measure_lt_top.ne)).integrable_indicator
      hshadow_comp.isClosed.measurableSet
  rw [(hslice_int_and_eq (K + t • symmSegment v)).2, (hslice_int_and_eq K).2]
  change ∫ y : W, (volume : Measure ℝ).real (secKt y) = _
  simp_rw [hfiber_len]
  rw [integral_add (hslice_int_and_eq K).1 hintInd,
    integral_indicator_const _ hshadow_comp.isClosed.measurableSet,
    smul_eq_mul, hvol_shadow, mul_comm (K.projVol P)]

/-- Right-sided derivative at `0` of `volume.real (K + t • L)` (`1 ≤ n`):
`volume.real (K + t • L)` has right derivative `n * V(K[n - 1], L)` at `0`. -/
theorem hasDerivWithinAt_volume_real_add_smul {n : ℕ} (hn : 1 ≤ n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    HasDerivWithinAt
      (fun t : ℝ ↦ (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        ((K + max t 0 • L : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set _))
      ((n : ℝ) * mixedVolume (fun r : Fin n ↦ if r.val < n - 1 then K else L))
      (Set.Ici 0) 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let coeff (k : ℕ) : ℝ :=
    (n.choose k : ℝ) * Convex.mixedVolumePair k (L : Set E) (K : Set E)
  let Ppoly : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (n + 1), coeff k * t ^ k
  have hpoly_eq : ∀ t ∈ Set.Ici (0 : ℝ),
      (volume : Measure E).real ((K + max t 0 • L : ConvexBody E) : Set E) = Ppoly t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    rw [max_eq_left ht0, show K + t • L = t • L + (1 : ℝ) • K by rw [one_smul, add_comm],
      Convex.volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair L K ht0 zero_le_one]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [coeff]; rw [one_pow, mul_one]; ring
  have hderiv : HasDerivAt Ppoly (coeff 1) 0 := by
    have hterm : ∀ k ∈ Finset.range (n + 1),
        HasDerivAt (fun t : ℝ ↦ coeff k * t ^ k) (if k = 1 then coeff 1 else 0) 0 := by
      intro k _
      rcases k with _ | _ | m
      · simpa using hasDerivAt_const (0 : ℝ) (coeff 0)
      · simpa using (hasDerivAt_id (0 : ℝ)).const_mul (coeff 1)
      · have hpow := (hasDerivAt_pow (m + 2) (0 : ℝ)).const_mul (coeff (m + 2))
        simpa [zero_pow (Nat.succ_ne_zero m)] using hpow
    have hsum := HasDerivAt.fun_sum hterm
    have hval : (∑ k ∈ Finset.range (n + 1), if k = 1 then coeff 1 else 0) = coeff 1 := by
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]
    rwa [hval] at hsum
  have hcoeff1 : coeff 1 =
      (n : ℝ) * mixedVolume (fun r : Fin n ↦ if r.val < n - 1 then K else L) := by
    dsimp [coeff]
    have hfn : (fun i : Fin n ↦ if (i : ℕ) < 1 then (L : Set E) else (K : Set E)) =
        fun i : Fin n ↦ ((if (i : ℕ) < 1 then L else K : ConvexBody E) : Set E) :=
      funext fun i ↦ by split_ifs <;> rfl
    rw [Nat.choose_one_right, Convex.mixedVolumePair_def, hfn, ← mixedVolume_eq_convex_mixedVolume]
    congr 1
    let last : Fin n := ⟨n - 1, by omega⟩
    rw [← mixedVolume_comp_perm _ (Equiv.swap ⟨0, hn⟩ last)]
    congr 1; funext r; simp only [Function.comp_apply]
    by_cases hr : r = last
    · subst hr; simp [last]
    · have hlt : r.val < n - 1 := by
        have : r.val ≠ n - 1 := fun h ↦ hr (Fin.ext h); omega
      by_cases hr0 : r = ⟨0, hn⟩
      · subst hr0
        have hlast : ¬ (last.val < 1) := by dsimp [last]; omega
        simp [hlt, Equiv.swap_apply_left, hlast]
      · rw [Equiv.swap_apply_of_ne_of_ne hr0 hr]
        have hr1 : ¬ (r.val < 1) := by
          have : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h); omega
        simp [hlt, hr1]
  rw [← hcoeff1]
  exact hderiv.hasDerivWithinAt.congr hpoly_eq (hpoly_eq 0 (le_rfl : (0 : ℝ) ≤ 0))

/-- **Cauchy's projection formula** (`1 ≤ n`): for any convex body `K` in `ℝ^n`, unit vector `v`,
and hyperplane projection `P ∈ Gr_{n-1, n}` orthogonal to `v` (`P.1 v = 0`),
`n * V(K[n - 1], [-v, v]) = 2 * K.projVol P`. -/
theorem cauchy_projection_formula {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (n - 1)} (hPv : P.val v = 0) :
    (n : ℝ) * mixedVolume (fun r : Fin n ↦ if r.val < n - 1 then K else symmSegment v) =
      2 * K.projVol P := by
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin n)) := by
      have : n = 0 := by omega
      subst this; infer_instance
    simp [Subsingleton.elim v 0] at hv
  have hd1 := hasDerivWithinAt_volume_real_add_smul hn1 K (symmSegment v)
  have hlin : ∀ t ∈ Set.Ici (0 : ℝ),
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        ((K + max t 0 • symmSegment v : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set _) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set _) +
        (2 * K.projVol P) * t := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht
    rw [max_eq_left ht0, volume_real_add_smul_symmSegment K hv hPv ht0]; ring
  have hd2 : HasDerivWithinAt
      (fun t : ℝ ↦ (volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set _) +
        (2 * K.projVol P) * t)
      (2 * K.projVol P) (Set.Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * K.projVol P)).const_add
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set _)) |>.hasDerivWithinAt
  exact hd1.derivWithin (uniqueDiffWithinAt_Ici 0) ▸
    (hd2.congr hlin (hlin 0 (le_rfl : (0 : ℝ) ≤ 0))).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Orthogonal projection onto `(ℝ ∙ v)ᗮ` as an element of `projectionGrassmannian` (`‖v‖ = 1`). -/
@[expose]
def orthHyperplaneProj {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (n - 1) :=
  ⟨(ℝ ∙ v)ᗮ.starProjection, starProjection_mem_projectionGrassmannian_iff.mpr <| by
    have hv0 : v ≠ 0 := by intro h; simp [h] at hv
    have hsum : Module.finrank ℝ (ℝ ∙ v) + Module.finrank ℝ (ℝ ∙ v)ᗮ =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hv0] at hsum; omega⟩

/-- Underlying continuous linear map of `orthHyperplaneProj hv`. -/
@[simp, grind =]
theorem coe_orthHyperplaneProj {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    (orthHyperplaneProj hv).val = (ℝ ∙ v)ᗮ.starProjection := (rfl)

/-- `orthHyperplaneProj hv` annihilates `v`. -/
@[grind =]
theorem orthHyperplaneProj_apply_self {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    (orthHyperplaneProj hv).val v = 0 := by
  rw [coe_orthHyperplaneProj, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self v), sub_self]

/-- **Spherical cosine integral** on $S^{n-1}$: for any vector `w ∈ ℝ^n`,
`∫ v : S^{n-1}, |⟪v, w⟫| dσ(v) = 2 * κ_{n-1} * ‖w‖`. -/
theorem integral_abs_inner_toSphere {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |⟪(v : EuclideanSpace ℝ (Fin n)), w⟫|
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      2 * unitBallVol (n - 1) * ‖w‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      ⟨fun v ↦ by have h :=
          mem_sphere_zero_iff_norm.mp v.property; simp [Subsingleton.elim v.val 0] at h⟩
    simp [Subsingleton.elim w 0]
  by_cases hw0 : w = 0
  · subst hw0; simp
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let w₀ : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  have hw₀ : ‖w₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hscale : (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        |⟪(v : EuclideanSpace ℝ (Fin n)), w⟫|) =
      fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ‖w‖ * |⟪w₀, (v : EuclideanSpace ℝ (Fin n))⟫| := funext fun v ↦ by
    have hw_eq : w = ‖w‖ • w₀ := by simp [w₀, smul_smul, mul_inv_cancel₀ hw_pos.ne']
    calc |⟪(v : EuclideanSpace ℝ (Fin n)), w⟫|
        = |⟪(v : EuclideanSpace ℝ (Fin n)), ‖w‖ • w₀⟫| := by rw [← hw_eq]
      _ = ‖w‖ * |⟪w₀, (v : EuclideanSpace ℝ (Fin n))⟫| := by
          rw [real_inner_smul_right, abs_mul, abs_of_pos hw_pos, real_inner_comm]
  rw [hscale, integral_const_mul]
  suffices ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |⟪w₀, (v : EuclideanSpace ℝ (Fin n))⟫|
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 2 * unitBallVol (n - 1) by
    rw [this]; ring
  let B : ConvexBody (EuclideanSpace ℝ (Fin n)) := closedUnitBall (EuclideanSpace ℝ (Fin n))
  have hcauchy := cauchy_projection_formula B hw₀ (orthHyperplaneProj_apply_self hw₀)
  have hproj : B.projVol (orthHyperplaneProj hw₀) = unitBallVol (n - 1) := by
    rw [show B = closedBall 0 1 zero_le_one from
      SetLike.ext' (coe_closedUnitBall.trans (coe_closedBall 0 1 zero_le_one).symm),
      projVol_closedBall, one_pow, mul_one]
  rw [hproj] at hcauchy
  have hperm : mixedVolume (fun r : Fin n ↦ if r.val < n - 1 then B else symmSegment w₀) =
      mixedVolume (consBody (symmSegment w₀) (fun _ : Fin (n - 1) ↦ B)) := by
    let last : Fin n := ⟨n - 1, by omega⟩
    rw [← mixedVolume_comp_perm (consBody (symmSegment w₀) (fun _ : Fin (n - 1) ↦ B))
      (Equiv.swap ⟨0, hn1⟩ last)]
    congr 1; funext r; simp only [Function.comp_apply]
    by_cases hr : r = last
    · subst hr; rw [Equiv.swap_apply_right, consBody_zero hn1]; simp [last]
    · have hlt : r.val < n - 1 := by
        have : r.val ≠ n - 1 := fun h ↦ hr (Fin.ext h); omega
      by_cases hr0 : r = ⟨0, hn1⟩
      · subst hr0
        have hlast0 : last.val ≠ 0 := by dsimp [last]; omega
        rw [Equiv.swap_apply_left]; simp [hlt, consBody_def, hlast0]
      · rw [Equiv.swap_apply_of_ne_of_ne hr0 hr]
        have hr0' : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
        simp [hlt, consBody_def, hr0']
  rw [hperm, mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn1, mixedAreaMeasure_unitBall hn1,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))] at hcauchy
  simpa only [innerSupportFun_symmSegment] using hcauchy

end CauchyProjection

section Witnesses

/-- Concrete planar witness (`n = 2`): for every unit vector `v ∈ S¹`,
`2 * V(closedUnitBall (EuclideanSpace ℝ (Fin 2)), symmSegment v) = 4`. -/
theorem cauchy_projection_formula_unitBall_two
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    (2 : ℝ) * mixedVolume
        (fun r : Fin 2 ↦
          if r.val < 1 then closedUnitBall (EuclideanSpace ℝ (Fin 2)) else symmSegment v) =
        4 := by
  have hc := cauchy_projection_formula (closedUnitBall (EuclideanSpace ℝ (Fin 2))) hv
    (orthHyperplaneProj_apply_self hv)
  have hproj : (closedUnitBall (EuclideanSpace ℝ (Fin 2))).projVol
      (orthHyperplaneProj hv) = 2 := by
    rw [SetLike.ext' (coe_closedUnitBall.trans (coe_closedBall 0 1 zero_le_one).symm),
      projVol_unitBall_two_one]
  rw [hproj] at hc
  norm_num at hc ⊢
  linarith

end Witnesses

end ConvexBody
