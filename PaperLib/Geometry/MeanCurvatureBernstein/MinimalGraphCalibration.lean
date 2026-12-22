module

public import PaperLib.Geometry.MeanCurvatureBernstein.CylinderCalibration
public import TauCeti.Analysis.Distribution.AELeOfIntegral
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.WeakDeriv.Slicing

/-!
# Calibration, Perimeter Minimization, and Blow-Down Rigidity for Minimal Graphs

This module establishes the geometric-measure-theoretic link between classical `C²` minimal graphs
`u : ℝⁿ → ℝ` (`graphMeanCurvature u ≡ 0`) and global perimeter minimizers in `ℝ^{n+1}`:

1. **Coordinate splitting**: `eLast n`, `projInit n`, `initEquivOrth n`, `graphSplitCLE n`, and
   measure preservation `measurePreserving_graphSplitCLE`.
2. **Gauss–Green and perimeter of a subgraph**: for `graphSubgraph u = {z | z_n < u(z')}`,
   `setIntegral_graphSubgraph_trace_fderiv` computes `∫_{graphSubgraph u} div φ` via a shear change
   of variables, yielding the exact area formula `perimeter_graphSubgraph` for `C²` graphs.
3. **Calibration of minimal graphs**: `isPerimeterMinimizerOn_graphSubgraph` proves that the
   subgraph of any `C²` entire minimal graph is a global perimeter minimizer in `ℝ^{n+1}` using
   the divergence-free vertical extension of `graphUpwardNormal u`.
4. **Blow-down normal sign and density**:
   - `ae_inner_outerNormal_eLast_nonneg_of_tendsto_graphSubgraph`: every `L¹_loc` limit of
     rescalings of `graphSubgraph u` has `0 ≤ ⟪outerNormal C x, eLast n⟫` `μHE[n]`-a.e.
   - `tendsto_varifoldVolumeRatio_graphSubgraph_zero`: at `u 0 = 0`, the volume ratio
     `Θ_{graphSubgraph u}(0, r)` tends to `1` as `r → 0⁺`.
   - `isAffineGraphFun_of_blowdown_halfSpace`: if a blow-down cone of a `C²` minimal graph
     (shifted so `u 0 = 0`) agrees a.e. with a half-space, then `u` is affine.
-/

public section

open Filter MeasureTheory Metric Module Set Topology TopologicalSpace TestFunction
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Distributions symmDiff

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

section GraphCoordinates

/-- The last standard basis vector `e_n = (0, …, 0, 1) ∈ ℝ^{n+1}`. -/
noncomputable def eLast (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single (Fin.last n) (1 : ℝ)

@[simp] theorem norm_eLast (n : ℕ) : ‖eLast n‖ = 1 := by simp [eLast]

@[simp] theorem inner_eLast_right {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪z, eLast n⟫ = z (Fin.last n) := by simp [eLast, EuclideanSpace.inner_single_right]

@[simp] theorem inner_eLast_left {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪eLast n, z⟫ = z (Fin.last n) := by rw [real_inner_comm, inner_eLast_right]

/-- Orthogonal projection `ℝ^{n+1} →L[ℝ] ℝⁿ` dropping the last coordinate. -/
noncomputable def projInit (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin n ↦ z i.castSucc)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

@[simp] theorem projInit_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    projInit n z i = z i.castSucc := by simp [projInit]

@[simp] theorem projInit_eLast (n : ℕ) : projInit n (eLast n) = 0 := by
  ext i; simp [eLast, Fin.castSucc_ne_last]

@[simp] theorem projInit_single_castSucc {n : ℕ} (i : Fin n) (c : ℝ) :
    projInit n (EuclideanSpace.single i.castSucc c) = EuclideanSpace.single i c := by
  ext j; by_cases h : j = i
  · subst h; simp
  · simp [h, show j.castSucc ≠ i.castSucc from fun hc ↦ h (Fin.castSucc_injective _ hc)]

@[simp] theorem projInit_graphImmersion {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : projInit n (graphImmersion u x) = x := by ext i; simp

theorem norm_projInit_le {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖projInit n z‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [projInit_apply]; linarith [sq_nonneg (z (Fin.last n))]

theorem norm_sq_eq_projInit_add_last {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖z‖ ^ 2 = ‖projInit n z‖ ^ 2 + (z (Fin.last n)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp [projInit_apply]

/-- Linear isometry equivalence `ℝⁿ ≃ₗᵢ[ℝ] (ℝ ∙ eLast n)ᗮ`. -/
noncomputable def initEquivOrth (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ eLast n)ᗮ where
  toFun x := ⟨WithLp.toLp 2 (Fin.snoc x.ofLp (0 : ℝ)),
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by simp)⟩
  invFun y := projInit n y.val
  map_add' x y := by
    apply Subtype.ext; ext k
    change Fin.snoc (α := fun _ ↦ ℝ) (x + y).ofLp (0 : ℝ) k =
      Fin.snoc (α := fun _ ↦ ℝ) x.ofLp (0 : ℝ) k + Fin.snoc (α := fun _ ↦ ℝ) y.ofLp (0 : ℝ) k
    revert k; refine Fin.lastCases (by simp) (fun i ↦ by simp)
  map_smul' c x := by
    apply Subtype.ext; ext k
    change Fin.snoc (α := fun _ ↦ ℝ) (c • x).ofLp (0 : ℝ) k =
      c * Fin.snoc (α := fun _ ↦ ℝ) x.ofLp (0 : ℝ) k
    revert k; refine Fin.lastCases (by simp) (fun i ↦ by simp)
  left_inv x := by ext i; simp
  right_inv y := by
    apply Subtype.ext; ext k
    have h0 : y.val (Fin.last n) = 0 := by
      rw [← inner_eLast_left]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
    change Fin.snoc (α := fun _ ↦ ℝ) (projInit n y.val).ofLp (0 : ℝ) k = y.val k
    revert k; refine Fin.lastCases (by simp [h0]) (fun i ↦ by simp)
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp (0 : ℝ))‖ ^ 2 = ‖x‖ ^ 2
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp

/-- Measure-preserving continuous linear equivalence `(ℝⁿ × ℝ) ≃L[ℝ] ℝ^{n+1}` sending
`(x, t)` to `(x, t) = WithLp.toLp 2 (Fin.snoc x.ofLp t)`. -/
noncomputable def graphSplitCLE (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ((initEquivOrth n).toContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).trans (orthogonalLineEquiv (eLast n) (norm_eLast n))

theorem graphSplitCLE_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    graphSplitCLE n (x, t) = WithLp.toLp 2 (Fin.snoc x.ofLp t) := by
  ext k
  change (orthogonalLineEquiv (eLast n) (norm_eLast n) (initEquivOrth n x, t)) k = _
  rw [orthogonalLineEquiv_apply]
  change Fin.snoc (α := fun _ ↦ ℝ) x.ofLp (0 : ℝ) k + t * eLast n k =
    Fin.snoc (α := fun _ ↦ ℝ) x.ofLp t k
  revert k
  refine Fin.lastCases (by simp [eLast]) (fun i ↦ by simp [eLast, Fin.castSucc_ne_last])

@[simp] theorem graphSplitCLE_castSucc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    graphSplitCLE n (x, t) i.castSucc = x i := by
  rw [graphSplitCLE_apply]; simp

@[simp] theorem graphSplitCLE_last {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    graphSplitCLE n (x, t) (Fin.last n) = t := by
  rw [graphSplitCLE_apply]; simp

@[simp] theorem projInit_graphSplitCLE {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    projInit n (graphSplitCLE n (x, t)) = x := by
  ext i; simp

@[simp] theorem graphSplitCLE_graphImmersion {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : graphSplitCLE n (x, u x) = graphImmersion u x := by
  rw [graphSplitCLE_apply, graphImmersion_def]

@[simp] theorem graphSplitCLE_symm_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) :
    (graphSplitCLE n).symm z = (projInit n z, z (Fin.last n)) := by
  apply (graphSplitCLE n).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext k; revert k
  refine Fin.lastCases (by simp) (fun i ↦ by simp)

theorem measurePreserving_graphSplitCLE (n : ℕ) :
    MeasurePreserving (graphSplitCLE n) (volume.prod volume) volume := by
  have h1 : MeasurePreserving
      (Prod.map (initEquivOrth n) (id : ℝ → ℝ)) (volume.prod volume) (volume.prod volume) :=
    (initEquivOrth n).measurePreserving.prod (MeasurePreserving.id volume)
  exact (measurePreserving_orthogonalLineEquiv (eLast n) (norm_eLast n)).comp h1

/-- The open subgraph `{z ∈ ℝ^{n+1} | z_n < u(z')}` of a height function `u : ℝⁿ → ℝ`. -/
def graphSubgraph {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {z | z (Fin.last n) < u (projInit n z)}

@[simp] theorem mem_graphSubgraph_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin (n + 1))} :
    z ∈ graphSubgraph u ↔ z (Fin.last n) < u (projInit n z) := Iff.rfl

private lemma continuous_coord {m : ℕ} (k : Fin m) :
    Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ z k) :=
  PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) k

private lemma continuous_graphImmersion {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Continuous u) : Continuous (graphImmersion u) := by
  have hfun : graphImmersion u = fun x ↦ graphSplitCLE n (x, u x) :=
    funext fun x ↦ (graphSplitCLE_graphImmersion u x).symm
  rw [hfun]; exact (graphSplitCLE n).continuous.comp (continuous_id.prodMk hu)

theorem isOpen_graphSubgraph {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Continuous u) :
    IsOpen (graphSubgraph u) :=
  isOpen_lt (continuous_coord (Fin.last n)) (hu.comp (projInit n).continuous)

theorem measurableSet_graphSubgraph {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Continuous u) : MeasurableSet (graphSubgraph u) :=
  (isOpen_graphSubgraph hu).measurableSet

theorem preimage_smul_graphSubgraph {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) {r : ℝ}
    (hr : 0 < r) :
    ((r • ·) ⁻¹' graphSubgraph u : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      graphSubgraph (fun x ↦ r⁻¹ * u (r • x)) := by
  ext z
  simp only [mem_preimage, mem_graphSubgraph_iff, PiLp.smul_apply, smul_eq_mul, map_smul]
  exact ⟨fun h ↦ by rwa [lt_inv_mul_iff₀ hr], fun h ↦ by rwa [← lt_inv_mul_iff₀ hr]⟩

end GraphCoordinates

section GraphGaussGreen

private lemma integral_deriv_Iio_eq_of_hasCompactSupport {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (b : ℝ) : ∫ t in Iio b, deriv g t = g b := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max (max R 0) (-b) + 1
  have hMb : -M < b := by simp only [M]; linarith [le_max_right (max R 0) (-b)]
  have hzero (t : ℝ) (ht : t ≤ -M) : g t = 0 := by
    by_contra hne
    have hmem := hR (subset_tsupport g hne)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
    have hMR : R < M := by simp only [M]; linarith [le_max_left R 0, le_max_left (max R 0) (-b)]
    linarith [neg_abs_le t]
  have hderiv_zero (t : ℝ) (ht : t < -M) : deriv g t = 0 := by
    have hev : g =ᶠ[𝓝 t] 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs; exact hzero s hs.le
    rw [hev.deriv_eq]; exact deriv_const t 0
  have hIio_eq : ∫ t in Iio b, deriv g t = ∫ t in Ioo (-M) b, deriv g t := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ -M := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht
    by_cases h1 : t < b
    · have h1m : t ∈ Iio b := h1
      by_cases h2 : -M < t
      · have h2m : t ∈ Ioo (-M) b := ⟨h2, h1⟩
        rw [indicator_of_mem h1m, indicator_of_mem h2m]
      · have hlt : t < -M := lt_of_le_of_ne (not_lt.mp h2) ht
        rw [indicator_of_mem h1m, indicator_of_notMem (show t ∉ Ioo (-M) b from fun h ↦ h2 h.1),
          hderiv_zero t hlt]
    · rw [indicator_of_notMem (show t ∉ Iio b from h1),
        indicator_of_notMem (show t ∉ Ioo (-M) b from fun h ↦ h1 h.2)]
  rw [hIio_eq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hMb.le]
  have hftc := intervalIntegral.integral_deriv_eq_sub
    (fun t _ ↦ hg.differentiable one_ne_zero t)
    ((hg.continuous_deriv le_rfl).intervalIntegrable (-M) b)
  rw [hftc, hzero (-M) le_rfl, sub_zero]

private lemma graphImmersion_hasCompactSupport_comp {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ f (graphImmersion u x)) := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0)) fun x hx ↦ ?_
  by_contra hnot
  have hnot2 : graphImmersion u x ∉ tsupport f := fun hm ↦ by
    have hb := hR hm; rw [mem_closedBall_zero_iff] at hb
    have hle := norm_projInit_le (graphImmersion u x)
    rw [projInit_graphImmersion] at hle
    exact hnot (by rw [mem_closedBall_zero_iff]; exact hle.trans (hb.trans (le_max_left R 0)))
  exact hx (image_eq_zero_of_notMem_tsupport hnot2)

private lemma graphSplitCLE_add_smul_eLast {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a s : ℝ) :
    graphSplitCLE n (x, a + s) = graphSplitCLE n (x, a) + s • eLast n := by
  ext k; revert k
  refine Fin.lastCases (by simp [eLast]) (fun i ↦ by simp [eLast, Fin.castSucc_ne_last])

private lemma deriv_inner_graphSplitCLE_eLast {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (hφ : ContDiff ℝ 1 φ)
    (v : EuclideanSpace ℝ (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin n)) (a s : ℝ) :
    deriv (fun σ : ℝ ↦ ⟪φ (graphSplitCLE n (x, a + σ)), v⟫) s =
      ⟪fderiv ℝ φ (graphSplitCLE n (x, a + s)) (eLast n), v⟫ := by
  have hline : HasDerivAt (fun σ : ℝ ↦ graphSplitCLE n (x, a + σ)) (eLast n) s := by
    simp_rw [graphSplitCLE_add_smul_eLast]
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id s).smul_const (eLast n)).const_add (graphSplitCLE n (x, a))
  have hd := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt s
    ((hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hline)
  have hfun : (innerSL ℝ v ∘ (φ ∘ fun σ ↦ graphSplitCLE n (x, a + σ))) =
      fun σ ↦ ⟪φ (graphSplitCLE n (x, a + σ)), v⟫ :=
    funext fun _ ↦ by simp [real_inner_comm]
  rw [hfun] at hd; rw [hd.deriv, innerSL_apply_apply, real_inner_comm]

/-- **Gauss–Green formula on the subgraph of a `C¹` function**: for `u : ℝⁿ → ℝ` of class `C¹`
and `φ : ℝ^{n+1} → ℝ^{n+1}` of class `C¹` with compact support,
`∫_{graphSubgraph u} div φ = ∫_{ℝⁿ} ⟪φ(x, u(x)), ν_u(x)⟫ √(1 + ‖∇ u(x)‖²) dx`. -/
theorem setIntegral_graphSubgraph_trace_fderiv {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u)
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ z in graphSubgraph u,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (fderiv ℝ φ z : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
      ∫ x : EuclideanSpace ℝ (Fin n),
        ⟪φ (graphImmersion u x), graphUpwardNormal u x⟫ * graphAreaElement u x := by
  let Φ := graphSplitCLE n
  have hmp : MeasurePreserving Φ (volume.prod volume) volume := measurePreserving_graphSplitCLE n
  have hpre : Φ ⁻¹' graphSubgraph u = {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 < u p.1} := by
    ext ⟨x, t⟩; simp [Φ]
  have hpre_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 < u p.1} :=
    measurableSet_lt measurable_snd (hu.continuous.measurable.comp measurable_fst)
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
  obtain ⟨Mu, hMu0, hMu⟩ : ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0), |u x| ≤ M := by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0)).image
      (continuous_abs.comp hu.continuous)).isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max M 0, le_max_right _ _, fun x hx ↦ ?_⟩
    have hm := hM (mem_image_of_mem _ hx)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hm
    have hab : |u x| ≤ M := by simpa only [Function.comp_apply, abs_abs] using hm
    exact hab.trans (le_max_left _ _)
  have hsupp_coord (k : Fin (n + 1)) :
      HasCompactSupport (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ⟪fderiv ℝ φ z (EuclideanSpace.single k 1), EuclideanSpace.single k 1⟫) := by
    refine HasCompactSupport.of_support_subset_isCompact hc.isCompact fun z hz ↦ ?_
    by_contra hnot
    exact hz (by simp [(notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq])
  have hint_coord_glob (k : Fin (n + 1)) :
      Integrable (fun z ↦
        ⟪fderiv ℝ φ z (EuclideanSpace.single k 1), EuclideanSpace.single k 1⟫) volume :=
    (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner
      continuous_const).integrable_of_hasCompactSupport (hsupp_coord k)
  have htr_eq (z : EuclideanSpace ℝ (Fin (n + 1))) :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (fderiv ℝ φ z : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
      (∑ i : Fin n,
        ⟪fderiv ℝ φ z (EuclideanSpace.single i.castSucc 1), EuclideanSpace.single i.castSucc 1⟫) +
        ⟪fderiv ℝ φ z (eLast n), eLast n⟫ := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ),
      Fin.sum_univ_castSucc]
    simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, eLast]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _)
      (real_inner_comm _ _)
  have hsplit : ∫ z in graphSubgraph u,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (fderiv ℝ φ z : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
      (∑ i : Fin n, ∫ z in graphSubgraph u,
        ⟪fderiv ℝ φ z (EuclideanSpace.single i.castSucc 1), EuclideanSpace.single i.castSucc 1⟫) +
      ∫ z in graphSubgraph u, ⟪fderiv ℝ φ z (eLast n), eLast n⟫ := by
    simp_rw [htr_eq]
    have hlast_int' : IntegrableOn (fun z ↦ ⟪fderiv ℝ φ z (eLast n), eLast n⟫)
        (graphSubgraph u) volume := (hint_coord_glob (Fin.last n)).integrableOn
    rw [integral_add
        (integrable_finsetSum _ fun (i : Fin n) _ ↦ (hint_coord_glob i.castSucc).integrableOn)
        hlast_int',
      integral_finsetSum _ fun (i : Fin n) _ ↦ (hint_coord_glob i.castSucc).integrableOn]
  have hlast : ∫ z in graphSubgraph u, ⟪fderiv ℝ φ z (eLast n), eLast n⟫ =
      ∫ x : EuclideanSpace ℝ (Fin n), φ (graphImmersion u x) (Fin.last n) := by
    rw [← hmp.setIntegral_preimage_emb Φ.toHomeomorph.measurableEmbedding _ (graphSubgraph u), hpre]
    have hint_prod : Integrable
        ({p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 < u p.1}.indicator
          (fun p ↦ ⟪fderiv ℝ φ (Φ p) (eLast n), eLast n⟫)) (volume.prod volume) :=
      ((hmp.integrable_comp_emb Φ.toHomeomorph.measurableEmbedding).2
        (hint_coord_glob (Fin.last n))).indicator hpre_meas
    rw [← integral_indicator hpre_meas, integral_prod _ hint_prod]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hind : (fun t : ℝ ↦ {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 < u p.1}.indicator
        (fun p ↦ ⟪fderiv ℝ φ (Φ p) (eLast n), eLast n⟫) (x, t)) =
        (Iio (u x)).indicator (fun t ↦ ⟪fderiv ℝ φ (Φ (x, t)) (eLast n), eLast n⟫) := by
      ext t; by_cases ht : t < u x <;> simp [ht]
    rw [hind, integral_indicator measurableSet_Iio]
    let g : ℝ → ℝ := fun t ↦ ⟪φ (Φ (x, 0 + t)), eLast n⟫
    have hg_cd : ContDiff ℝ 1 g :=
      (hφ.comp (Φ.contDiff.comp (contDiff_const.prodMk
        (contDiff_const.add contDiff_id)))).inner ℝ contDiff_const
    have hg_cpt : HasCompactSupport g := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : ℝ) (max R 0)) fun t ht ↦ ?_
      have hne0 : φ (Φ (x, t)) ≠ 0 := fun h0 ↦ ht (by simp [g, h0])
      have hb := hR (subset_tsupport φ hne0)
      rw [mem_closedBall_zero_iff] at hb ⊢
      have hsq := norm_sq_eq_projInit_add_last (Φ (x, t))
      simp only [Φ, graphSplitCLE_last] at hsq
      have hle : |t| ≤ ‖Φ (x, t)‖ := (sq_le_sq₀ (abs_nonneg t) (norm_nonneg _)).mp
        (by rw [sq_abs]; linarith [sq_nonneg ‖projInit n (Φ (x, t))‖])
      exact hle.trans (hb.trans (le_max_left R 0))
    have hderiv (t : ℝ) : deriv g t = ⟪fderiv ℝ φ (Φ (x, t)) (eLast n), eLast n⟫ := by
      simpa [g, Φ] using deriv_inner_graphSplitCLE_eLast hφ (eLast n) x 0 t
    simp_rw [← hderiv]
    rw [integral_deriv_Iio_eq_of_hasCompactSupport hg_cd hg_cpt (u x)]; simp [g, Φ]
  have hhor (i : Fin n) :
      ∫ z in graphSubgraph u,
        ⟪fderiv ℝ φ z (EuclideanSpace.single i.castSucc 1), EuclideanSpace.single i.castSucc 1⟫ =
      -∫ x : EuclideanSpace ℝ (Fin n), φ (graphImmersion u x) i.castSucc * (∇ u x) i := by
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    let ei' : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single i.castSucc 1
    let Ψ : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun p ↦ Φ (p.1, p.2 + u p.1)
    have hΨ_cd : ContDiff ℝ 1 Ψ :=
      Φ.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.add (hu.comp contDiff_fst)))
    let gi : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ ⟪φ (Ψ p), ei'⟫
    let F1 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ ⟪fderiv ℝ φ (Ψ p) ei', ei'⟫
    let F2 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
      fun p ↦ ⟪fderiv ℝ φ (Ψ p) (eLast n), ei'⟫ * (∇ u p.1) i
    let F0 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ fderiv ℝ (fun y ↦ gi (y, p.2)) p.1 ei
    have hKprod : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0) ×ˢ
        closedBall (0 : ℝ) (max R 0 + Mu)) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hΨ_notMem (p : EuclideanSpace ℝ (Fin n) × ℝ)
        (hp : p ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0) ×ˢ
          closedBall (0 : ℝ) (max R 0 + Mu)) : Ψ p ∉ tsupport φ := by
      intro hmem
      have hb := hR hmem; rw [mem_closedBall_zero_iff] at hb
      have hx : ‖p.1‖ ≤ max R 0 := by
        have hle := norm_projInit_le (Ψ p)
        simp only [Ψ, Φ, projInit_graphSplitCLE] at hle
        exact hle.trans (hb.trans (le_max_left R 0))
      have hsu : |p.2 + u p.1| ≤ max R 0 := by
        have hsq := norm_sq_eq_projInit_add_last (Ψ p)
        simp only [Ψ, Φ, graphSplitCLE_last] at hsq
        exact ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
          (by rw [sq_abs]; linarith [sq_nonneg ‖projInit n (Ψ p)‖])).trans
            (hb.trans (le_max_left R 0))
      have hu_le : |u p.1| ≤ Mu := hMu p.1 (by rwa [mem_closedBall_zero_iff])
      have hs : |p.2| ≤ max R 0 + Mu := by
        have htr := abs_add_le (p.2 + u p.1) (-u p.1)
        simp only [add_neg_cancel_right, abs_neg] at htr; linarith
      exact hp ⟨by rwa [mem_closedBall_zero_iff],
        by rwa [mem_closedBall_zero_iff, Real.norm_eq_abs]⟩
    have hchain (p : EuclideanSpace ℝ (Fin n) × ℝ) : F0 p = F1 p + F2 p := by
      have hΦ_eq : (fun y ↦ Ψ (y, p.2)) = fun y ↦ Φ (y, p.2) + u y • eLast n :=
        funext fun y ↦ graphSplitCLE_add_smul_eLast y p.2 (u y)
      have hd_Ψ : HasFDerivAt (fun y ↦ Ψ (y, p.2))
          ((Φ.toContinuousLinearMap.comp
              ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] ℝ))) +
            (fderiv ℝ u p.1).smulRight (eLast n)) p.1 := by
        rw [hΦ_eq]
        exact (Φ.hasFDerivAt.comp p.1
            ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))).add
          ((hu.differentiable one_ne_zero p.1).hasFDerivAt.smul_const (eLast n))
      have hd_g : HasFDerivAt (fun y ↦ gi (y, p.2))
          (((innerSL ℝ ei').comp (fderiv ℝ φ (Ψ p))).comp
            ((Φ.toContinuousLinearMap.comp
                ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] ℝ))) +
              (fderiv ℝ u p.1).smulRight (eLast n))) p.1 := by
        have hcomp : (fun y ↦ gi (y, p.2)) = ((innerSL ℝ ei') ∘ φ) ∘ (fun y ↦ Ψ (y, p.2)) :=
          funext fun _ ↦ by simp [gi, real_inner_comm]
        rw [hcomp]
        exact ((innerSL ℝ ei').hasFDerivAt.comp (Ψ p)
          (hφ.differentiable one_ne_zero (Ψ p)).hasFDerivAt).comp p.1 hd_Ψ
      rw [show F0 p = fderiv ℝ (fun y ↦ gi (y, p.2)) p.1 ei from rfl, hd_g.fderiv]
      have hΦei : Φ (ei, 0) = ei' := by
        ext k; revert k
        refine Fin.lastCases (by simp [Φ, ei', Fin.castSucc_ne_last]) (fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp [Φ, ei, ei']
          · have h' : j.castSucc ≠ i.castSucc := fun hc ↦ hji (Fin.castSucc_injective _ hc)
            simp [Φ, ei, ei', hji, h'])
      have harg : ((Φ.toContinuousLinearMap.comp
            ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] ℝ))) +
          (fderiv ℝ u p.1).smulRight (eLast n)) ei = ei' + (∇ u p.1) i • eLast n := by
        simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, zero_apply, ContinuousLinearMap.smulRight_apply]
        have hgi' : fderiv ℝ u p.1 ei = (∇ u p.1) i := by
          simpa [ei] using (gradient_euclidean_apply u p.1 i).symm
        rw [hgi']; exact congrArg (· + (∇ u p.1) i • eLast n) hΦei
      rw [ContinuousLinearMap.comp_apply, harg, ContinuousLinearMap.comp_apply, map_add, map_smul,
        innerSL_apply_apply, inner_add_right, real_inner_smul_right,
        real_inner_comm (fderiv ℝ φ (Ψ p) ei') ei',
        real_inner_comm (fderiv ℝ φ (Ψ p) (eLast n)) ei']
      simp only [F1, F2]; ring
    have hF1_int : Integrable F1 (volume.prod volume) := by
      refine ((((hφ.continuous_fderiv one_ne_zero).comp hΨ_cd.continuous).clm_apply
        continuous_const).inner continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hKprod fun p hp ↦ ?_)
      by_contra hnot
      exact hp (by simp [F1, (notMem_tsupport_iff_eventuallyEq.mp (hΨ_notMem p hnot)).fderiv_eq])
    have hF2_int : Integrable F2 (volume.prod volume) := by
      have hgrad_cont : Continuous (fun x ↦ (∇ u x) i) := by
        simp_rw [gradient_euclidean_apply]
        exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
      refine (((((hφ.continuous_fderiv one_ne_zero).comp hΨ_cd.continuous).clm_apply
        continuous_const).inner continuous_const).mul
        (hgrad_cont.comp continuous_fst)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hKprod fun p hp ↦ ?_)
      by_contra hnot
      have h0 : fderiv ℝ φ (Ψ p) = 0 := by
        simpa using (notMem_tsupport_iff_eventuallyEq.mp (hΨ_notMem p hnot)).fderiv_eq
      exact hp (by simp [h0])
    have hF0_int : Integrable F0 (volume.prod volume) := by
      rw [show F0 = fun p ↦ F1 p + F2 p from funext hchain]; exact hF1_int.add hF2_int
    let S0 : Set (EuclideanSpace ℝ (Fin n) × ℝ) := univ ×ˢ Iio (0 : ℝ)
    have hsum_S0 : ∫ p in S0, F0 p ∂(volume.prod volume) =
        (∫ p in S0, F1 p ∂(volume.prod volume)) + ∫ p in S0, F2 p ∂(volume.prod volume) := by
      rw [setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Iio) (fun p _ ↦ hchain p),
        integral_add hF1_int.integrableOn hF2_int.integrableOn]
    have hF0_zero : ∫ p in S0, F0 p ∂(volume.prod volume) = 0 := by
      have hp_int :
          Integrable F0 ((volume.restrict univ).prod (volume.restrict (Iio (0 : ℝ)))) := by
        rw [Measure.prod_restrict]; exact hF0_int.integrableOn
      rw [show S0 = univ ×ˢ Iio (0 : ℝ) from rfl, ← Measure.prod_restrict,
        integral_prod_symm _ hp_int, Measure.restrict_univ]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
      let W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ gi (x, s) • ei
      have hW_cd : ContDiff ℝ 1 W :=
        ((hφ.comp (hΨ_cd.comp (contDiff_id.prodMk contDiff_const))).inner ℝ
          contDiff_const).smul contDiff_const
      have hW_cpt : HasCompactSupport W := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0)) fun x hx ↦ ?_
        by_contra hnot
        have h0 : φ (Ψ (x, s)) = 0 := image_eq_zero_of_notMem_tsupport
          (hΨ_notMem (x, s) fun h ↦ hnot h.1)
        exact hx (by simp [W, gi, h0])
      have hW_tr (x : EuclideanSpace ℝ (Fin n)) :
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (fderiv ℝ W x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
            F0 (x, s) := by
        have hd : HasFDerivAt W ((fderiv ℝ (fun y ↦ gi (y, s)) x).smulRight ei) x :=
          (((hφ.comp (hΨ_cd.comp (contDiff_id.prodMk contDiff_const))).inner ℝ
            contDiff_const).differentiable one_ne_zero x).hasFDerivAt.smul_const ei
        rw [hd.fderiv]
        change LinearMap.trace ℝ _ ((fderiv ℝ (fun y ↦ gi (y, s)) x).toLinearMap.smulRight ei) = _
        rw [LinearMap.trace_smulRight]; rfl
      simp_rw [← hW_tr]; exact integral_trace_fderiv_eq_zero hW_cd hW_cpt
    have hF1_eq : ∫ p in S0, F1 p ∂(volume.prod volume) =
        ∫ z in graphSubgraph u, ⟪fderiv ℝ φ z ei', ei'⟫ := by
      have hp1 : Integrable F1 ((volume.restrict univ).prod (volume.restrict (Iio (0 : ℝ)))) := by
        rw [Measure.prod_restrict]; exact hF1_int.integrableOn
      rw [show S0 = univ ×ˢ Iio (0 : ℝ) from rfl, ← Measure.prod_restrict,
        integral_prod _ hp1, Measure.restrict_univ,
        ← hmp.setIntegral_preimage_emb Φ.toHomeomorph.measurableEmbedding _ (graphSubgraph u), hpre]
      have hint_sub : Integrable
          ({p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 < u p.1}.indicator
            (fun p ↦ ⟪fderiv ℝ φ (Φ p) ei', ei'⟫)) (volume.prod volume) :=
        ((hmp.integrable_comp_emb Φ.toHomeomorph.measurableEmbedding).2
          (hint_coord_glob i.castSucc)).indicator hpre_meas
      rw [← integral_indicator hpre_meas, integral_prod _ hint_sub]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hind : (fun t : ℝ ↦ {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 < u p.1}.indicator
          (fun p ↦ ⟪fderiv ℝ φ (Φ p) ei', ei'⟫) (x, t)) =
          (Iio (u x)).indicator (fun t ↦ ⟪fderiv ℝ φ (Φ (x, t)) ei', ei'⟫) := by
        ext t; by_cases ht : t < u x <;> simp [ht]
      rw [hind, integral_indicator measurableSet_Iio]
      have htrans := integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun t : ℝ ↦ (Iio (u x)).indicator (fun r ↦ ⟪fderiv ℝ φ (Φ (x, r)) ei', ei'⟫) t) (u x)
      rw [integral_indicator measurableSet_Iio] at htrans; rw [← htrans]
      have hind2 : (fun s : ℝ ↦ (Iio (u x)).indicator
          (fun r ↦ ⟪fderiv ℝ φ (Φ (x, r)) ei', ei'⟫) (s + u x)) =
          (Iio (0 : ℝ)).indicator (fun s ↦ F1 (x, s)) := by
        ext s; by_cases hs : s < 0
        · rw [indicator_of_mem (by linarith : s + u x < u x), indicator_of_mem hs]
        · rw [indicator_of_notMem (by linarith : ¬ s + u x < u x), indicator_of_notMem hs]
      rw [hind2, integral_indicator measurableSet_Iio]
    have hF2_eq : ∫ p in S0, F2 p ∂(volume.prod volume) =
        ∫ x : EuclideanSpace ℝ (Fin n), φ (graphImmersion u x) i.castSucc * (∇ u x) i := by
      have hp2 : Integrable F2 ((volume.restrict univ).prod (volume.restrict (Iio (0 : ℝ)))) := by
        rw [Measure.prod_restrict]; exact hF2_int.integrableOn
      rw [show S0 = univ ×ˢ Iio (0 : ℝ) from rfl, ← Measure.prod_restrict,
        integral_prod _ hp2, Measure.restrict_univ]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [F2]; rw [integral_mul_const]
      let g : ℝ → ℝ := fun s ↦ ⟪φ (Φ (x, u x + s)), ei'⟫
      have hg_cd : ContDiff ℝ 1 g :=
        (hφ.comp (Φ.contDiff.comp (contDiff_const.prodMk
          (contDiff_const.add contDiff_id)))).inner ℝ contDiff_const
      have hg_cpt : HasCompactSupport g := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : ℝ) (max R 0 + Mu)) fun s hs ↦ ?_
        by_contra hnot
        have h0 : φ (Ψ (x, s)) = 0 := image_eq_zero_of_notMem_tsupport
          (hΨ_notMem (x, s) fun h ↦ hnot h.2)
        exact hs (by simp [g, add_comm (u x), show Φ (x, s + u x) = Ψ (x, s) from rfl, h0])
      have hderiv (s : ℝ) : deriv g s = ⟪fderiv ℝ φ (Ψ (x, s)) (eLast n), ei'⟫ := by
        simpa [g, Ψ, Φ, add_comm (u x)] using deriv_inner_graphSplitCLE_eLast hφ ei' x (u x) s
      simp_rw [← hderiv]
      rw [integral_deriv_Iio_eq_of_hasCompactSupport hg_cd hg_cpt 0]
      simp [g, Φ, ei', EuclideanSpace.inner_single_right]
    linarith [hsum_S0, hF0_zero, hF1_eq, hF2_eq]
  have hgi_cont : Continuous (graphImmersion u) := continuous_graphImmersion hu.continuous
  have hterm_int (i : Fin n) :
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        φ (graphImmersion u x) i.castSucc * (∇ u x) i) volume := by
    have hgrad_cont : Continuous (fun x ↦ (∇ u x) i) := by
      simp_rw [gradient_euclidean_apply]
      exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine (((continuous_coord i.castSucc).comp (hφ.continuous.comp hgi_cont)).mul
      hgrad_cont).integrable_of_hasCompactSupport ?_
    have hcs : HasCompactSupport (fun x ↦ φ (graphImmersion u x) i.castSucc) :=
      graphImmersion_hasCompactSupport_comp
        (hc.comp_left (g := fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z i.castSucc) rfl)
    exact hcs.mul_right
  have hlast_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      φ (graphImmersion u x) (Fin.last n)) volume :=
    ((continuous_coord (Fin.last n)).comp
      (hφ.continuous.comp hgi_cont)).integrable_of_hasCompactSupport
      (graphImmersion_hasCompactSupport_comp
        (hc.comp_left (g := fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z (Fin.last n)) rfl))
  rw [hsplit, hlast]
  simp_rw [hhor]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hterm_int i,
    neg_add_eq_sub, ← integral_sub hlast_int (integrable_finsetSum _ fun i _ ↦ hterm_int i)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [RCLike.inner_apply, conj_trivial, graphUpwardNormal_castSucc, graphUpwardNormal_last]
  have hv : graphAreaElement u x ≠ 0 := graphAreaElement_ne_zero u x
  rw [add_mul, Finset.sum_mul, mul_comm (graphAreaElement u x)⁻¹, mul_assoc,
    inv_mul_cancel₀ hv, mul_one]
  have hsum : ∑ i : Fin n, (-(graphAreaElement u x)⁻¹ * (∇ u x) i) *
        φ (graphImmersion u x) i.castSucc * graphAreaElement u x =
      -(∑ i : Fin n, φ (graphImmersion u x) i.castSucc * (∇ u x) i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hv]
  rw [hsum]; ring

end GraphGaussGreen

section GraphCalibration

/-- Regularity of `graphAreaElement u` and `graphUpwardNormal u` for `C²` height functions. -/
theorem contDiff_graphAreaElement {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (graphAreaElement u) := by
  have hgrad : ContDiff ℝ 1 (∇ u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hsq : ContDiff ℝ 1 (fun x ↦ 1 + ‖∇ u x‖ ^ 2) :=
    contDiff_const.add (by
      rw [show (fun x ↦ ‖∇ u x‖ ^ 2) = fun x ↦ ⟪∇ u x, ∇ u x⟫ from
        funext fun x ↦ (real_inner_self_eq_norm_sq _).symm]
      exact hgrad.inner ℝ hgrad)
  rw [graphAreaElement_def]
  exact hsq.sqrt fun x ↦ by positivity

theorem contDiff_graphUpwardNormal {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (graphUpwardNormal u) := by
  have hgrad : ContDiff ℝ 1 (∇ u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hinv : ContDiff ℝ 1 (fun x ↦ (graphAreaElement u x)⁻¹) :=
    (contDiff_graphAreaElement hu).inv fun x ↦ graphAreaElement_ne_zero u x
  have heq : graphUpwardNormal u = fun x ↦
      graphSplitCLE n ((-(graphAreaElement u x)⁻¹) • (∇ u x), (graphAreaElement u x)⁻¹) := by
    ext x k; revert k
    refine Fin.lastCases (by simp) (fun i ↦ by simp)
  rw [heq]
  exact (graphSplitCLE n).contDiff.comp ((hinv.neg.smul hgrad).prodMk hinv)

/-- The divergence of the vertical extension `z ↦ graphUpwardNormal u (projInit n z)` equals
`-graphMeanCurvature u (projInit n z)`. -/
theorem trace_fderiv_graphUpwardNormal_projInit {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (fderiv ℝ (fun w ↦ graphUpwardNormal u (projInit n w)) z :
          EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
      -graphMeanCurvature u (projInit n z) := by
  let N : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun w ↦ graphUpwardNormal u (projInit n w)
  have hN_cd : ContDiff ℝ 1 N := (contDiff_graphUpwardNormal hu).comp (projInit n).contDiff
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ),
    Fin.sum_univ_castSucc, graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hu.contDiffAt,
    ← Finset.sum_neg_distrib]
  have hlast : ⟪EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n),
      (fderiv ℝ N z : _ →ₗ[ℝ] _) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))⟫ = 0 := by
    have hcomp : fderiv ℝ N z =
        (fderiv ℝ (graphUpwardNormal u) (projInit n z)).comp (projInit n) :=
      (((contDiff_graphUpwardNormal hu).differentiable one_ne_zero (projInit n z)).hasFDerivAt.comp
        z (projInit n).hasFDerivAt).fderiv
    rw [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, hcomp,
      ContinuousLinearMap.comp_apply]
    change ⟪eLast n, fderiv ℝ (graphUpwardNormal u) (projInit n z) (projInit n (eLast n))⟫ = 0
    rw [projInit_eLast, map_zero, inner_zero_right]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe]
  have hcoord : HasFDerivAt (fun w ↦ N w i.castSucc)
      ((innerSL ℝ (EuclideanSpace.single i.castSucc (1 : ℝ))).comp (fderiv ℝ N z)) z := by
    have hfun : (fun w ↦ N w i.castSucc) =
        (innerSL ℝ (EuclideanSpace.single i.castSucc (1 : ℝ))) ∘ N := by
      ext w; simp [EuclideanSpace.inner_single_left]
    rw [hfun]
    exact (innerSL ℝ _).hasFDerivAt.comp z (hN_cd.differentiable one_ne_zero z).hasFDerivAt
  have hcoord2 : (fun w ↦ N w i.castSucc) =
      fun w ↦ -((∇ u (projInit n w)) i / graphAreaElement u (projInit n w)) := by
    ext w; simp [N, div_eq_mul_inv]; ring
  have hdiff_div :
      DifferentiableAt ℝ (fun y ↦ (∇ u y) i / graphAreaElement u y) (projInit n z) := by
    have hgrad_cd : ContDiff ℝ 1 (fun y ↦ (∇ u y) i) := by
      simp_rw [gradient_euclidean_apply]
      exact (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
    exact (hgrad_cd.div (contDiff_graphAreaElement hu)
      (graphAreaElement_ne_zero u)).differentiable one_ne_zero (projInit n z)
  have hfd_neg : HasFDerivAt (fun w ↦ N w i.castSucc)
      (-(fderiv ℝ (fun y ↦ (∇ u y) i / graphAreaElement u y) (projInit n z)).comp
        (projInit n)) z := by
    rw [hcoord2]
    exact (hdiff_div.hasFDerivAt.comp z (projInit n).hasFDerivAt).neg
  have happ := congrArg (fun L ↦ L (EuclideanSpace.single i.castSucc (1 : ℝ)))
    (hcoord.unique hfd_neg)
  simpa [innerSL_apply_apply] using happ

/-- Exhaustion of an open subset `U` of `ℝⁿ` by compact subsets for `∫⁻`. -/
private lemma lintegral_open_eq_iSup_isCompact {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hf : Measurable f) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    ∫⁻ x in U, f x = ⨆ (K : Set (EuclideanSpace ℝ (Fin n))) (_ : K ⊆ U) (_ : IsCompact K),
      ∫⁻ x in K, f x := by
  refine le_antisymm ?_ (iSup₂_le fun K hKU ↦ iSup_le fun _ ↦ lintegral_mono_set hKU)
  have hmono_iSup (K : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hKm : ∀ k, MeasurableSet (K k))
      (hKmono : Monotone K) (hUeq : U = ⋃ k, K k) :
      ∫⁻ x in U, f x = ⨆ k, ∫⁻ x in K k, f x := by
    rw [← lintegral_indicator hU.measurableSet]
    have hind : U.indicator f = fun x ↦ ⨆ k, (K k).indicator f x := by
      ext x
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        rcases mem_iUnion.mp (hUeq ▸ hx) with ⟨k, hk⟩
        exact le_antisymm (le_iSup_of_le k (by rw [indicator_of_mem hk]))
          (iSup_le fun j ↦ indicator_le_self _ _ x)
      · rw [indicator_of_notMem hx]
        have hnone : ∀ k, x ∉ K k := fun k hk ↦ hx (hUeq ▸ mem_iUnion.mpr ⟨k, hk⟩)
        simp [hnone]
    rw [hind, lintegral_iSup (fun k ↦ hf.indicator (hKm k))
      (fun i j hij x ↦ indicator_le_indicator_of_subset (hKmono hij) (fun _ ↦ bot_le) x)]
    simp_rw [lintegral_indicator (hKm _)]
  by_cases hUc : Uᶜ = ∅
  · have hU_univ : U = univ := compl_empty_iff.mp hUc
    rw [hmono_iSup (fun k ↦ closedBall 0 (k : ℝ)) (fun _ ↦ measurableSet_closedBall)
      (fun i j hij ↦ closedBall_subset_closedBall (Nat.cast_le.mpr hij))
      (by rw [hU_univ]; ext x; simp only [mem_univ, mem_iUnion, mem_closedBall_zero_iff, true_iff]
          exact exists_nat_ge ‖x‖)]
    exact iSup_le fun k ↦ le_iSup₂_of_le (closedBall 0 (k : ℝ))
      (by rw [hU_univ]; exact subset_univ _) (le_iSup_of_le (isCompact_closedBall _ _) le_rfl)
  · have hne : Uᶜ.Nonempty := ne_empty_iff_nonempty.mp hUc
    let K : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
      fun k ↦ closedBall 0 (k : ℝ) ∩ {x | ((k : ℝ) + 1)⁻¹ ≤ infDist x Uᶜ}
    have hK_cpt (k : ℕ) : IsCompact (K k) :=
      (isCompact_closedBall 0 (k : ℝ)).inter_right
        (isClosed_le continuous_const (continuous_infDist_pt Uᶜ))
    have hK_sub (k : ℕ) : K k ⊆ U := fun x hx ↦ by
      by_contra hxU
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have h2 : ((k : ℝ) + 1)⁻¹ ≤ infDist x Uᶜ := hx.2
      rw [infDist_zero_of_mem (show x ∈ Uᶜ from hxU)] at h2; linarith
    have hK_mono : Monotone K := fun i j hij x ⟨h1, h2⟩ ↦
      ⟨closedBall_subset_closedBall (Nat.cast_le.mpr hij) h1,
        le_trans (inv_anti₀ (by positivity : (0 : ℝ) < (i : ℝ) + 1) (by
          have hle : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij; linarith)) h2⟩
    have hunion : U = ⋃ k : ℕ, K k := by
      refine subset_antisymm (fun x hx ↦ ?_) (iUnion_subset hK_sub)
      have hpos : 0 < infDist x Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hne).mp (not_not.mpr hx)
      obtain ⟨k₁, hk₁⟩ := exists_nat_ge ‖x‖
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt (infDist x Uᶜ)⁻¹
      refine mem_iUnion.mpr ⟨max k₁ k₂,
        by rw [mem_closedBall_zero_iff]; exact hk₁.trans (Nat.cast_le.mpr (le_max_left _ _)), ?_⟩
      have hlt : (infDist x Uᶜ)⁻¹ < ((max k₁ k₂ : ℕ) : ℝ) + 1 := by
        have hk2' : (k₂ : ℝ) ≤ ((max k₁ k₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
        linarith
      exact (inv_le_comm₀ (by positivity : (0 : ℝ) < ((max k₁ k₂ : ℕ) : ℝ) + 1) hpos).mpr hlt.le
    rw [hmono_iSup K (fun k ↦ (hK_cpt k).measurableSet) hK_mono hunion]
    exact iSup_le fun k ↦ le_iSup₂_of_le (K k) (hK_sub k) (le_iSup_of_le (hK_cpt k) le_rfl)

private lemma lintegral_graphAreaElement_le_trace {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) {χ : 𝓓(V, ℝ)}
    (hχ01 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) (hχC : ∀ x ∈ C, χ (graphImmersion u x) = 1) :
    let φ := fun z ↦ χ z • graphUpwardNormal u (projInit n z)
    ∫⁻ x in C, ENNReal.ofReal (graphAreaElement u x) ≤
      ENNReal.ofReal (∫ z in graphSubgraph u,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (fderiv ℝ φ z : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin (n + 1)))) ∧
    ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (V : Set _) ∧ ∀ z, ‖φ z‖ ≤ 1 := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hgi_cont : Continuous (graphImmersion u) := continuous_graphImmersion hu1.continuous
  have harea_cont : Continuous (graphAreaElement u) := (contDiff_graphAreaElement hu).continuous
  let φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun z ↦ χ z • graphUpwardNormal u (projInit n z)
  have hφ_cd : ContDiff ℝ 1 φ :=
    (χ.contDiff.of_le (by simp)).smul ((contDiff_graphUpwardNormal hu).comp (projInit n).contDiff)
  have hφ_cpt : HasCompactSupport φ := χ.hasCompactSupport.smul_right
  have hφ_sub : tsupport φ ⊆ (V : Set _) := (tsupport_smul_subset_left _ _).trans χ.tsupport_subset
  have hφ_norm (z : EuclideanSpace ℝ (Fin (n + 1))) : ‖φ z‖ ≤ 1 := by
    simp only [φ, norm_smul, norm_graphUpwardNormal_eq_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (hχ01 z).1]; exact (hχ01 z).2
  refine ⟨?_, hφ_cd, hφ_cpt, hφ_sub, hφ_norm⟩
  have hint_C : Integrable (C.indicator (graphAreaElement u)) volume :=
    (integrable_indicator_iff hC.measurableSet).2 (harea_cont.continuousOn.integrableOn_compact hC)
  have hint_χ : Integrable (fun x ↦ χ (graphImmersion u x) * graphAreaElement u x) volume :=
    ((χ.continuous.comp hgi_cont).mul harea_cont).integrable_of_hasCompactSupport
      (graphImmersion_hasCompactSupport_comp χ.hasCompactSupport).mul_right
  calc ∫⁻ x in C, ENNReal.ofReal (graphAreaElement u x)
      = ENNReal.ofReal (∫ x in C, graphAreaElement u x) :=
          (ofReal_integral_eq_lintegral_ofReal (harea_cont.continuousOn.integrableOn_compact hC)
            (Eventually.of_forall fun x ↦ (graphAreaElement_pos u x).le)).symm
    _ = ENNReal.ofReal (∫ x, C.indicator (graphAreaElement u) x) := by
          rw [integral_indicator hC.measurableSet]
    _ ≤ ENNReal.ofReal (∫ x, χ (graphImmersion u x) * graphAreaElement u x) := by
          refine ENNReal.ofReal_le_ofReal (integral_mono hint_C hint_χ fun x ↦ ?_)
          by_cases hx : x ∈ C
          · rw [indicator_of_mem hx, hχC x hx, one_mul]
          · rw [indicator_of_notMem hx]; exact mul_nonneg (hχ01 _).1 (graphAreaElement_pos u x).le
    _ = ENNReal.ofReal (∫ z in graphSubgraph u,
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (fderiv ℝ φ z : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (n + 1)))) := by
          rw [setIntegral_graphSubgraph_trace_fderiv hu1 hφ_cd hφ_cpt]
          congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          simp only [φ, projInit_graphImmersion, real_inner_smul_left,
            real_inner_self_eq_norm_sq, norm_graphUpwardNormal_eq_one, one_pow, mul_one]

/-- **Exact area formula for the perimeter of a `C²` graph subgraph**: for `u : ℝⁿ → ℝ` of class
`C²` and any open `V ⊆ ℝ^{n+1}`,
`perimeter volume V (graphSubgraph u) = ∫⁻ x in graphImmersion u ⁻¹' V, √(1 + ‖∇ u x‖²)`. -/
theorem perimeter_graphSubgraph {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (V : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    perimeter volume V (graphSubgraph u) =
      ∫⁻ x in graphImmersion u ⁻¹' (V : Set _), ENNReal.ofReal (graphAreaElement u x) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hsub_meas : MeasurableSet (graphSubgraph u) := measurableSet_graphSubgraph hu1.continuous
  have hgi_cont : Continuous (graphImmersion u) := continuous_graphImmersion hu1.continuous
  have harea_cont : Continuous (graphAreaElement u) := (contDiff_graphAreaElement hu).continuous
  refine le_antisymm ?_ ?_
  · rw [perimeter_eq_iSup hsub_meas.nullMeasurableSet]
    refine iSup₂_le fun φ hφ1 ↦ ?_
    have hgg := setIntegral_graphSubgraph_trace_fderiv hu1 (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport
    rw [show ∫ z in graphSubgraph u, divergenceCLM φ z =
        ∫ x, ⟪φ (graphImmersion u x), graphUpwardNormal u x⟫ * graphAreaElement u x by
      simpa only [divergenceCLM_apply] using hgg]
    let K : Set (EuclideanSpace ℝ (Fin n)) :=
      tsupport (fun x ↦ ⟪φ (graphImmersion u x), graphUpwardNormal u x⟫)
    have hcs_ip : HasCompactSupport (fun x ↦ ⟪φ (graphImmersion u x), graphUpwardNormal u x⟫) := by
      obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (max R 0))
        fun x hx ↦ ?_
      by_contra hnot
      have h0 : φ (graphImmersion u x) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        hnot (by
          rw [mem_closedBall_zero_iff]
          have hle := norm_projInit_le (graphImmersion u x)
          rw [projInit_graphImmersion] at hle
          exact hle.trans ((mem_closedBall_zero_iff.mp (hR hm)).trans (le_max_left R 0)))
      exact hx (by simp [h0])
    have hK_cpt : IsCompact K := hcs_ip.isCompact
    have hK_sub : K ⊆ graphImmersion u ⁻¹' (V : Set _) :=
      (closure_minimal
        (s := Function.support (fun x ↦ ⟪φ (graphImmersion u x), graphUpwardNormal u x⟫))
        (fun x hx ↦ subset_tsupport φ fun h0 ↦ hx (by simp [h0]))
        ((isClosed_tsupport φ).preimage hgi_cont)).trans (preimage_mono φ.tsupport_subset)
    have hint_lhs : Integrable
        (fun x ↦ ⟪φ (graphImmersion u x), graphUpwardNormal u x⟫ * graphAreaElement u x) volume :=
      (((φ.continuous.comp hgi_cont).inner (contDiff_graphUpwardNormal hu).continuous).mul
        harea_cont).integrable_of_hasCompactSupport hcs_ip.mul_right
    have hint_rhs : Integrable (K.indicator (graphAreaElement u)) volume :=
      (integrable_indicator_iff hK_cpt.measurableSet).2
        (harea_cont.continuousOn.integrableOn_compact hK_cpt)
    have hle_pt (x : EuclideanSpace ℝ (Fin n)) :
        ⟪φ (graphImmersion u x), graphUpwardNormal u x⟫ * graphAreaElement u x ≤
          K.indicator (graphAreaElement u) x := by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        have h1 : ⟪φ (graphImmersion u x), graphUpwardNormal u x⟫ ≤ 1 :=
          (real_inner_le_norm _ _).trans (by
            rw [norm_graphUpwardNormal_eq_one, mul_one]; exact hφ1 _)
        nlinarith [graphAreaElement_pos u x]
      · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_mul]
    calc ENNReal.ofReal
            (∫ x, ⟪φ (graphImmersion u x), graphUpwardNormal u x⟫ * graphAreaElement u x)
        ≤ ENNReal.ofReal (∫ x, K.indicator (graphAreaElement u) x) :=
          ENNReal.ofReal_le_ofReal (integral_mono hint_lhs hint_rhs hle_pt)
      _ = ENNReal.ofReal (∫ x in K, graphAreaElement u x) := by
          rw [integral_indicator hK_cpt.measurableSet]
      _ = ∫⁻ x in K, ENNReal.ofReal (graphAreaElement u x) :=
          ofReal_integral_eq_lintegral_ofReal (harea_cont.continuousOn.integrableOn_compact hK_cpt)
            (Eventually.of_forall fun x ↦ (graphAreaElement_pos u x).le)
      _ ≤ ∫⁻ x in graphImmersion u ⁻¹' (V : Set _), ENNReal.ofReal (graphAreaElement u x) :=
          lintegral_mono_set hK_sub
  · rw [lintegral_open_eq_iSup_isCompact (f := fun x ↦ ENNReal.ofReal (graphAreaElement u x))
      (ENNReal.continuous_ofReal.comp harea_cont).measurable (V.isOpen.preimage hgi_cont)]
    refine iSup₂_le fun K hKV ↦ iSup_le fun hK ↦ ?_
    obtain ⟨χ, hχ1, hχ01⟩ := exists_eventually_eq_one (n := ⊤) (hK.image hgi_cont)
      (image_subset_iff.2 hKV)
    obtain ⟨hle, hφ_cd, hφ_cpt, hφ_sub, hφ_norm⟩ := lintegral_graphAreaElement_le_trace hu hK hχ01
      fun x hx ↦ hχ1.self_of_nhdsSet _ (mem_image_of_mem _ hx)
    exact hle.trans (ofReal_integral_trace_fderiv_le_perimeter hsub_meas.nullMeasurableSet
      hφ_cd hφ_cpt hφ_sub hφ_norm)

/-- Every `C²` graph subgraph has locally finite perimeter on `⊤`. -/
theorem hasLocallyFinitePerimeterOn_graphSubgraph {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) :
    HasLocallyFinitePerimeterOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))
      (graphSubgraph u) := by
  have hsub_meas : MeasurableSet (graphSubgraph u) :=
    measurableSet_graphSubgraph (hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuous
  refine ⟨(LocallyIntegrable.indicator (locallyIntegrable_const (1 : ℝ))
      hsub_meas).locallyIntegrableOn _, fun K hK _ ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
  let R' : ℝ := max R 0 + 1
  let U : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball 0 R', isOpen_ball⟩
  refine ⟨U, hR.trans (closedBall_subset_ball (by simp only [R']; linarith [le_max_left R 0])), ?_⟩
  rw [← perimeter_def, perimeter_graphSubgraph hu U]
  have hsub : graphImmersion u ⁻¹' (U : Set _) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R' := by
    intro x hx
    rw [mem_preimage, Opens.coe_mk, mem_ball_zero_iff] at hx; rw [mem_closedBall_zero_iff]
    have hle := norm_projInit_le (graphImmersion u x)
    rw [projInit_graphImmersion] at hle; exact hle.trans hx.le
  have hint : IntegrableOn (graphAreaElement u)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) R') volume :=
    (contDiff_graphAreaElement hu).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R')
  refine ne_top_of_le_ne_top (by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x ↦ (graphAreaElement_pos u x).le)]
    exact ENNReal.ofReal_ne_top) (lintegral_mono_set hsub)

/-- **Calibration theorem for entire minimal graphs**: if `u : ℝⁿ → ℝ` is `C²` with
`graphMeanCurvature u ≡ 0`, then `graphSubgraph u` is a global perimeter minimizer in `ℝ^{n+1}`. -/
theorem isPerimeterMinimizerOn_graphSubgraph {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hH : ∀ x : EuclideanSpace ℝ (Fin n), graphMeanCurvature u x = 0) :
    IsPerimeterMinimizerOn (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (graphSubgraph u) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hsub_meas : MeasurableSet (graphSubgraph u) := measurableSet_graphSubgraph hu1.continuous
  have hgi_cont : Continuous (graphImmersion u) := continuous_graphImmersion hu1.continuous
  have harea_cont : Continuous (graphAreaElement u) := (contDiff_graphAreaElement hu).continuous
  refine ⟨hasLocallyFinitePerimeterOn_graphSubgraph hu, fun t K ht hK _ hdiff V hKV _ ↦ ?_⟩
  rw [perimeter_graphSubgraph hu V,
    lintegral_open_eq_iSup_isCompact (f := fun x ↦ ENNReal.ofReal (graphAreaElement u x))
      (ENNReal.continuous_ofReal.comp harea_cont).measurable (V.isOpen.preimage hgi_cont)]
  refine iSup₂_le fun C hCV ↦ iSup_le fun hC ↦ ?_
  obtain ⟨χ, hχ1, hχ01⟩ := exists_eventually_eq_one (n := ⊤) (hK.union (hC.image hgi_cont))
    (union_subset hKV (image_subset_iff.2 hCV))
  let φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun z ↦ χ z • graphUpwardNormal u (projInit n z)
  obtain ⟨hle, hφ_cd, hφ_cpt, hφ_sub, hφ_norm⟩ := lintegral_graphAreaElement_le_trace hu hC hχ01
    fun x hx ↦ hχ1.self_of_nhdsSet _ (Or.inr (mem_image_of_mem _ hx))
  have hdiv_zero_K : ∀ z ∈ K,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (fderiv ℝ φ z : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (n + 1))) = 0 := fun z hz ↦ by
    have hev : φ =ᶠ[𝓝 z] fun w ↦ graphUpwardNormal u (projInit n w) := by
      filter_upwards [(eventually_nhdsSet_iff_forall.mp hχ1) z (subset_union_left hz)] with w hw
      simp [φ, hw]
    rw [hev.fderiv_eq, trace_fderiv_graphUpwardNormal_projInit hu z, hH, neg_zero]
  have hint_eq : ∫ z in graphSubgraph u,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (fderiv ℝ φ z : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin (n + 1))) =
      ∫ z in t,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (fderiv ℝ φ z : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← integral_indicator₀ hsub_meas.nullMeasurableSet, ← integral_indicator₀ ht]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (by simpa [compl_compl] using hdiff)] with z hz
    by_cases hzK : z ∈ K
    · by_cases h1 : z ∈ graphSubgraph u <;> by_cases h2 : z ∈ t <;>
        simp [h1, h2, hdiv_zero_K z hzK]
    · have hzt : z ∈ graphSubgraph u ↔ z ∈ t := by
        by_contra hne; refine hz ⟨?_, trivial, hzK⟩
        by_cases h1 : z ∈ graphSubgraph u
        · exact Or.inl ⟨h1, fun h2 ↦ hne (iff_of_true h1 h2)⟩
        · exact Or.inr ⟨by tauto, h1⟩
      by_cases h1 : z ∈ graphSubgraph u
      · rw [indicator_of_mem h1, indicator_of_mem (hzt.mp h1)]
      · rw [indicator_of_notMem h1, indicator_of_notMem (mt hzt.mpr h1)]
  exact (hle.trans_eq (congrArg ENNReal.ofReal hint_eq)).trans
    (ofReal_integral_trace_fderiv_le_perimeter ht hφ_cd hφ_cpt hφ_sub hφ_norm)

/-- If `u` is continuous with `u 0 = 0`, then `0 ∈ perimeterSupport ⊤ (graphSubgraph u)`. -/
theorem zero_mem_perimeterSupport_graphSubgraph {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Continuous u) (hu0 : u 0 = 0) :
    (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      perimeterSupport (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (graphSubgraph u) := by
  have heLast_last : eLast n (Fin.last n) = 1 := by simp [eLast]
  have hball (c r : ℝ) (hc : |c| < r) :
      c • eLast n ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r := by
    rw [mem_ball_zero_iff, norm_smul, norm_eLast, mul_one, Real.norm_eq_abs]; exact hc
  refine ⟨trivial, fun r hr ↦ ⟨?_, ?_⟩⟩
  · refine ((isOpen_graphSubgraph hu).inter isOpen_ball).measure_pos volume
      ⟨(-(r / 2)) • eLast n, ?_, ?_⟩
    · rw [mem_graphSubgraph_iff, map_smul, projInit_eLast, smul_zero, hu0, PiLp.smul_apply,
        smul_eq_mul, heLast_last, mul_one]; linarith
    · exact hball _ _ (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith)
  · have hsub : {z : EuclideanSpace ℝ (Fin (n + 1)) | u (projInit n z) < z (Fin.last n)} ∩
        ball 0 r ⊆ ball 0 r \ graphSubgraph u :=
      fun z ⟨h1, h2⟩ ↦ ⟨h2, show ¬ z (Fin.last n) < u (projInit n z) from not_lt.mpr h1.le⟩
    refine lt_of_lt_of_le (((isOpen_lt (hu.comp (projInit n).continuous)
      (continuous_coord (Fin.last n))).inter isOpen_ball).measure_pos volume
      ⟨(r / 2) • eLast n, ?_, ?_⟩) (measure_mono hsub)
    · rw [mem_ofPred_eq]; dsimp only [Function.comp_apply]
      rw [map_smul, projInit_eLast, smul_zero, hu0, PiLp.smul_apply,
        smul_eq_mul, heLast_last, mul_one]; linarith
    · exact hball _ _ (by rw [abs_of_pos (half_pos hr)]; linarith)

end GraphCalibration

section BlowdownProperties

private lemma tendsto_setIntegral_of_tendsto_symmDiff {n : ℕ}
    {Eseq : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hEk_meas : ∀ k, MeasurableSet (Eseq k))
    {C : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hC_nm : NullMeasurableSet C volume)
    (hlim : ∀ K : Set (EuclideanSpace ℝ (Fin (n + 1))), IsCompact K →
      Tendsto (fun k ↦ volume ((Eseq k ∆ C) ∩ K)) atTop (𝓝 0))
    {D : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hD_cont : Continuous D)
    (hD_cpt : HasCompactSupport D) :
    Tendsto (fun k ↦ ∫ z in Eseq k, D z) atTop (𝓝 (∫ z in C, D z)) := by
  let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := tsupport D
  have hK_cpt : IsCompact K := hD_cpt.isCompact
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |D z| ≤ M := by
    obtain ⟨M, hM⟩ := (hK_cpt.image (continuous_abs.comp hD_cont)).isBounded.subset_closedBall 0
    refine ⟨max M 0, le_max_right _ _, fun z ↦ ?_⟩
    by_cases hz : z ∈ K
    · have hm := hM (mem_image_of_mem _ hz)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hm
      exact (by simpa only [Function.comp_apply, abs_abs] using hm : |D z| ≤ M).trans
        (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]; exact le_max_right _ _
  have hint_D : Integrable D volume := hD_cont.integrable_of_hasCompactSupport hD_cpt
  have hdist (k : ℕ) : dist (∫ z in Eseq k, D z) (∫ z in C, D z) ≤
      M * (volume ((Eseq k ∆ C) ∩ K)).toReal := by
    have hdiff_nm : NullMeasurableSet ((Eseq k ∆ C) ∩ K) volume :=
      ((hEk_meas k).nullMeasurableSet.symmDiff hC_nm).inter hK_cpt.measurableSet.nullMeasurableSet
    rw [Real.dist_eq, ← integral_indicator (hEk_meas k), ← integral_indicator₀ hC_nm,
      ← integral_sub (hint_D.indicator (hEk_meas k)) (hint_D.indicator₀ hC_nm)]
    have hbound_int : Integrable (((Eseq k ∆ C) ∩ K).indicator (fun _ ↦ M)) volume :=
      (integrable_indicator_iff₀ hdiff_nm).2 (integrableOn_const
        (ne_top_of_le_ne_top hK_cpt.measure_lt_top.ne (measure_mono inter_subset_right)))
    have hpt (z : EuclideanSpace ℝ (Fin (n + 1))) :
        ‖(Eseq k).indicator D z - C.indicator D z‖ ≤
          ((Eseq k ∆ C) ∩ K).indicator (fun _ ↦ M) z := by
      rw [Real.norm_eq_abs]
      by_cases hzK : z ∈ K
      · by_cases h1 : z ∈ Eseq k <;> by_cases h2 : z ∈ C
        · rw [indicator_of_mem h1, indicator_of_mem h2, sub_self, abs_zero]
          exact indicator_nonneg (fun _ _ ↦ hM0) _
        · rw [indicator_of_mem h1, indicator_of_notMem h2, sub_zero,
            indicator_of_mem (show z ∈ (Eseq k ∆ C) ∩ K from ⟨Or.inl ⟨h1, h2⟩, hzK⟩)]; exact hM z
        · rw [indicator_of_notMem h1, indicator_of_mem h2, zero_sub, abs_neg,
            indicator_of_mem (show z ∈ (Eseq k ∆ C) ∩ K from ⟨Or.inr ⟨h2, h1⟩, hzK⟩)]; exact hM z
        · rw [indicator_of_notMem h1, indicator_of_notMem h2, sub_self, abs_zero]
          exact indicator_nonneg (fun _ _ ↦ hM0) _
      · have h0 : D z = 0 := image_eq_zero_of_notMem_tsupport hzK
        simp only [indicator_of_notMem (fun hm : z ∈ (Eseq k ∆ C) ∩ K ↦ hzK hm.2)]
        by_cases h1 : z ∈ Eseq k <;> by_cases h2 : z ∈ C <;> simp [h1, h2, h0]
    calc |∫ z, ((Eseq k).indicator D z - C.indicator D z)|
        = ‖∫ z, ((Eseq k).indicator D z - C.indicator D z)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z, ‖(Eseq k).indicator D z - C.indicator D z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, ((Eseq k ∆ C) ∩ K).indicator (fun _ ↦ M) z :=
          integral_mono ((hint_D.indicator (hEk_meas k)).sub (hint_D.indicator₀ hC_nm)).norm
            hbound_int hpt
      _ = M * (volume ((Eseq k ∆ C) ∩ K)).toReal := by
          rw [integral_indicator₀ hdiff_nm, setIntegral_const, smul_eq_mul, mul_comm]; rfl
  have hto0 : Tendsto (fun k ↦ M * (volume ((Eseq k ∆ C) ∩ K)).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (volume ((Eseq k ∆ C) ∩ K)).toReal) atTop (𝓝 0) := by
      simpa only [ENNReal.toReal_zero, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hlim K hK_cpt)
    simpa using h1.const_mul M
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hdist hto0)

/-- **Upward normal sign of graph blow-downs/limits**: if `C ⊂ ℝ^{n+1}` has locally finite
perimeter on `⊤` and is the `L¹_loc` limit of rescalings `(r_k • ·)⁻¹' (graphSubgraph u)` of a `C¹`
graph, then `0 ≤ ⟪outerNormal volume ⊤ C x, eLast n⟫` for `μHE[n]`-a.e. `x ∈ ∂*C`. -/
theorem ae_inner_outerNormal_eLast_nonneg_of_tendsto_graphSubgraph {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    {rseq : ℕ → ℝ} (hr : ∀ k, 0 < rseq k)
    {C : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hC : HasLocallyFinitePerimeterOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) C)
    (hlim : ∀ K : Set (EuclideanSpace ℝ (Fin (n + 1))), IsCompact K →
      Tendsto (fun k ↦ volume (((((rseq k • ·) ⁻¹' graphSubgraph u) ∆ C) ∩ K))) atTop (𝓝 0)) :
    ∀ᵐ x ∂(μHE[n].restrict (reducedBoundary volume (⊤ : Opens _) C)),
      0 ≤ ⟪outerNormal volume (⊤ : Opens _) C x, eLast n⟫ := by
  let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⊤
  let νm := variationMeasure volume Ω (C.indicator 1)
  let h : Ω → ℝ := fun y ↦ ⟪outerNormal volume Ω C y, eLast n⟫
  have hfin_C : ∀ K, IsCompact K → K ⊆ (Ω : Set _) →
      ∃ U : Opens _, K ⊆ (U : Set _) ∧ totalVariationOn volume U (C.indicator 1) ≠ (⊤ : ℝ≥0∞) :=
    fun _ hK hKΩ ↦ hC.exists_opens_totalVariationOn_ne_top hK hKΩ
  have hh_loc : LocallyIntegrable h νm := by
    intro y
    obtain ⟨U, hKU, hUfin⟩ := hfin_C (closedBall y.val 1) (isCompact_closedBall _ _) (subset_univ _)
    have hpre_fin : νm ((Subtype.val : Ω → _) ⁻¹' (U : Set _)) ≠ (⊤ : ℝ≥0∞) := by
      rw [variationMeasure_preimage_coe hC.locallyIntegrableOn hfin_C (le_top : U ≤ Ω)]; exact hUfin
    refine ⟨(Subtype.val : Ω → _) ⁻¹' (U : Set _),
      (U.isOpen.preimage continuous_subtypeVal).mem_nhds (hKU (mem_closedBall_self zero_le_one)),
      ((innerSL ℝ (eLast n)).integrable_comp (integrableOn_outerNormal hpre_fin)).congr
        (Eventually.of_forall fun w ↦ by simp [h, innerSL_apply_apply, real_inner_comm])⟩
  have hnonneg_var : ∀ᵐ y : Ω ∂νm, 0 ≤ h y := by
    refine ae_nonneg_of_forall_integral_mul_nonneg hh_loc fun ψ hψ0 ↦ ?_
    let φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun z ↦ ψ z • eLast n
    have hφ_cd : ContDiff ℝ 1 φ := (ψ.contDiff.of_le (by simp)).smul contDiff_const
    have hφ_cpt : HasCompactSupport φ := ψ.hasCompactSupport.smul_right
    let D : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (fderiv ℝ φ z : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    have hD_cont : Continuous D := by
      have heq : D = fun z ↦ ∑ k : Fin (n + 1),
          ⟪EuclideanSpace.basisFun (Fin (n + 1)) ℝ k,
            fderiv ℝ φ z (EuclideanSpace.basisFun (Fin (n + 1)) ℝ k)⟫ :=
        funext fun z ↦ LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)
      rw [heq]
      exact continuous_finsetSum _ fun k _ ↦ continuous_const.inner
        ((hφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hD_cpt : HasCompactSupport D :=
      HasCompactSupport.of_support_subset_isCompact hφ_cpt.isCompact fun z hz ↦ by
        by_contra hnot
        have h0 : fderiv ℝ φ z = 0 := by
          simpa using (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq
        exact hz (by simp [D, h0])
    have hC_nm : NullMeasurableSet C volume := by simpa using hC.nullMeasurableSet_inter
    have hdiv_C : ∫ y : Ω, ψ y * h y ∂νm = ∫ z in C, D z := by
      have hgg := integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
        hC.locallyIntegrableOn hfin_C hφ_cd hφ_cpt (subset_univ _)
      have hlhs : ∫ z in C, D z = ∫ z, D z * C.indicator 1 z := by
        rw [← integral_indicator₀ hC_nm]
        exact integral_congr_ae (Eventually.of_forall fun z ↦ by by_cases hz : z ∈ C <;> simp [hz])
      rw [hlhs, hgg]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        simp only [φ, h, Ω, real_inner_smul_left, real_inner_comm (eLast n)])
    rw [hdiv_C]
    have hnonneg_k (k : ℕ) : 0 ≤ ∫ z in (rseq k • ·) ⁻¹' graphSubgraph u, D z := by
      let uk : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (rseq k)⁻¹ * u (rseq k • x)
      have huk : ContDiff ℝ 1 uk := contDiff_const.mul (hu.comp
        ((contDiff_const (c := rseq k)).smul contDiff_id : ContDiff ℝ 1 (fun x ↦ rseq k • x)))
      rw [preimage_smul_graphSubgraph u (hr k),
        setIntegral_graphSubgraph_trace_fderiv huk hφ_cd hφ_cpt]
      refine integral_nonneg fun x ↦ ?_
      simp only [φ, real_inner_smul_left, inner_eLast_left, graphUpwardNormal_last, mul_assoc,
        inv_mul_cancel₀ (graphAreaElement_ne_zero uk x), mul_one]; exact hψ0 _
    exact ge_of_tendsto (tendsto_setIntegral_of_tendsto_symmDiff
      (fun k ↦ (measurableSet_graphSubgraph hu.continuous).preimage
        (continuous_const_smul _).measurable) hC_nm hlim hD_cont hD_cpt)
      (Eventually.of_forall hnonneg_k)
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp [finrank_euclideanSpace]
  have hmap : Measure.map (Subtype.val : Ω → EuclideanSpace ℝ (Fin (n + 1))) νm =
      μHE[n].restrict (reducedBoundary volume Ω C) := by
    have hm := map_variationMeasure_eq_restrict_reducedBoundary
      (E := EuclideanSpace ℝ (Fin (n + 1))) Ω C
    rwa [hfin] at hm
  have hemb : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin (n + 1))) :=
    MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet
  exact ae_iff.mpr <| by rw [← hmap, hemb.map_apply]; exact ae_iff.mp hnonneg_var

private lemma volume_sphere_zero_one (n : ℕ) :
    volume (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = 0 := by
  cases n with
  | zero =>
    rw [show sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ by ext x; simp [Subsingleton.elim x 0],
      measure_empty]
  | succ _ => exact Measure.addHaar_sphere volume 0 1

/-- Volume of the ellipsoid `{y ∈ ℝⁿ | ‖y‖² + ⟪g, y⟫² < 1}` is `v₀⁻¹ * volume (ball 0 1)`, and
its boundary sphere `{y | ‖y‖² + ⟪g, y⟫² = 1}` has measure `0`, where `v₀ = √(1 + ‖g‖²)`. -/
private lemma volume_ellipsoid_and_boundary {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) :
    volume {y : EuclideanSpace ℝ (Fin n) | ‖y‖ ^ 2 + ⟪g, y⟫ ^ 2 < 1} =
      ENNReal.ofReal (√(1 + ‖g‖ ^ 2))⁻¹ * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
    volume {y : EuclideanSpace ℝ (Fin n) | ‖y‖ ^ 2 + ⟪g, y⟫ ^ 2 = 1} = 0 := by
  by_cases hg : g = 0
  · subst hg
    simp only [norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_one, inv_one,
      ENNReal.ofReal_one, one_mul, inner_zero_left]
    rw [show {y : EuclideanSpace ℝ (Fin n) | ‖y‖ ^ 2 < 1} = ball 0 1 from by
        ext y; simp only [mem_ofPred_eq, mem_ball_zero_iff]
        exact ⟨fun h ↦ by nlinarith [norm_nonneg y], fun h ↦ by nlinarith [norm_nonneg y]⟩,
      show {y : EuclideanSpace ℝ (Fin n) | ‖y‖ ^ 2 = 1} = sphere 0 1 from by
        ext y; simp only [mem_ofPred_eq, mem_sphere_zero_iff_norm]
        exact ⟨fun h ↦ by nlinarith [norm_nonneg y], fun h ↦ by rw [h, one_pow]⟩]
    exact ⟨rfl, volume_sphere_zero_one n⟩
  · let v₀ : ℝ := √(1 + ‖g‖ ^ 2)
    have hv₀ : 0 < v₀ := Real.sqrt_pos.mpr (by positivity)
    have hv₀_sq : v₀ ^ 2 = 1 + ‖g‖ ^ 2 := Real.sq_sqrt (by positivity)
    let e₀ : EuclideanSpace ℝ (Fin n) := ‖g‖⁻¹ • g
    have he₀ : ‖e₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hg)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
    let Φ := orthogonalLineEquiv e₀ he₀
    have hmp : MeasurePreserving Φ (volume.prod volume) volume :=
      measurePreserving_orthogonalLineEquiv e₀ he₀
    have hquad (y : (ℝ ∙ e₀)ᗮ) (t : ℝ) :
        ‖Φ (y, t)‖ ^ 2 + ⟪g, Φ (y, t)⟫ ^ 2 = ‖Φ (y, v₀ * t)‖ ^ 2 := by
      have horth : ⟪(y : EuclideanSpace ℝ (Fin n)), e₀⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
      have hge : g = ‖g‖ • e₀ := by
        simp [e₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg)]
      have horth_g : ⟪g, (y : EuclideanSpace ℝ (Fin n))⟫ = 0 := by
        rw [hge, real_inner_smul_left, real_inner_comm, horth, mul_zero]
      have hnorm_Φ (s : ℝ) : ‖Φ (y, s)‖ ^ 2 = ‖y‖ ^ 2 + s ^ 2 := by
        rw [orthogonalLineEquiv_apply, norm_add_sq_real, real_inner_smul_right, horth, mul_zero,
          mul_zero, add_zero, norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs]; rfl
      have hinn_g : ⟪g, Φ (y, t)⟫ = ‖g‖ * t := by
        have hge' : ⟪g, e₀⟫ = ‖g‖ := by
          calc ⟪g, e₀⟫ = ⟪‖g‖ • e₀, e₀⟫ := congrArg (⟪·, e₀⟫) hge
            _ = ‖g‖ := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he₀]; ring
        rw [orthogonalLineEquiv_apply, inner_add_right, horth_g, zero_add,
          real_inner_smul_right, hge']; ring
      rw [hnorm_Φ t, hnorm_Φ (v₀ * t), hinn_g]; nlinarith [hv₀_sq]
    let S : (ℝ ∙ e₀)ᗮ × ℝ → (ℝ ∙ e₀)ᗮ × ℝ := Prod.map id (v₀ * ·)
    have hS_meas (A : Set ((ℝ ∙ e₀)ᗮ × ℝ)) (hA : MeasurableSet A) :
        (volume.prod volume) (S ⁻¹' A) = ENNReal.ofReal v₀⁻¹ * (volume.prod volume) A := by
      have hmap : Measure.map (v₀ * · : ℝ → ℝ) volume = ENNReal.ofReal v₀⁻¹ • volume := by
        ext s hs
        rw [Measure.map_apply (measurable_const_mul v₀) hs, smul_apply, smul_eq_mul]
        have hsm := Measure.addHaar_preimage_smul (μ := (volume : Measure ℝ)) hv₀.ne' s
        simp only [Module.finrank_self, pow_one] at hsm
        rwa [abs_of_pos (inv_pos.mpr hv₀)] at hsm
      have hmap_prod : Measure.map S (volume.prod volume) =
          ENNReal.ofReal v₀⁻¹ • (volume.prod volume) := by
        rw [show S = Prod.map id (v₀ * ·) from rfl,
          ← Measure.map_prod_map _ _ measurable_id (measurable_const_mul v₀),
          Measure.map_id, hmap, Measure.prod_smul_right]
      have hpre := Measure.map_apply (μ := (volume : Measure (ℝ ∙ e₀)ᗮ).prod (volume : Measure ℝ))
        (measurable_id.prodMap (measurable_const_mul v₀)) hA
      rw [hmap_prod] at hpre; simpa using hpre.symm
    have hpre_ball : Φ ⁻¹' {y | ‖y‖ ^ 2 + ⟪g, y⟫ ^ 2 < 1} = S ⁻¹' (Φ ⁻¹' ball 0 1) := by
      ext ⟨y, t⟩
      simp only [mem_preimage, mem_ofPred_eq, mem_ball_zero_iff, S, Prod.map_apply, id_eq]
      rw [hquad y t]
      exact ⟨fun h ↦ by nlinarith [norm_nonneg (Φ (y, v₀ * t))],
        fun h ↦ by nlinarith [norm_nonneg (Φ (y, v₀ * t))]⟩
    have hpre_sph : Φ ⁻¹' {y | ‖y‖ ^ 2 + ⟪g, y⟫ ^ 2 = 1} = S ⁻¹' (Φ ⁻¹' sphere 0 1) := by
      ext ⟨y, t⟩
      simp only [mem_preimage, mem_ofPred_eq, mem_sphere_zero_iff_norm, S, Prod.map_apply, id_eq]
      rw [hquad y t]
      exact ⟨fun h ↦ by nlinarith [norm_nonneg (Φ (y, v₀ * t))], fun h ↦ by rw [h, one_pow]⟩
    have hlt_nm : NullMeasurableSet {y : EuclideanSpace ℝ (Fin n) | ‖y‖ ^ 2 + ⟪g, y⟫ ^ 2 < 1}
        volume := (isOpen_lt (by fun_prop) continuous_const).measurableSet.nullMeasurableSet
    have heq_nm : NullMeasurableSet {y : EuclideanSpace ℝ (Fin n) | ‖y‖ ^ 2 + ⟪g, y⟫ ^ 2 = 1}
        volume := (isClosed_eq (by fun_prop) continuous_const).measurableSet.nullMeasurableSet
    constructor
    · rw [← hmp.measure_preimage hlt_nm, hpre_ball,
        hS_meas _ (isOpen_ball.preimage Φ.continuous).measurableSet,
        hmp.measure_preimage isOpen_ball.measurableSet.nullMeasurableSet]
    · rw [← hmp.measure_preimage heq_nm, hpre_sph,
        hS_meas _ (isClosed_sphere.preimage Φ.continuous).measurableSet,
        hmp.measure_preimage isClosed_sphere.measurableSet.nullMeasurableSet,
        volume_sphere_zero_one n, mul_zero]

private lemma tendsto_inv_mul_comp_smul_zero {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu0 : u 0 = 0) (y : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun r : ℝ ↦ r⁻¹ * u (r • y)) (𝓝[>] (0 : ℝ)) (𝓝 ⟪∇ u 0, y⟫) := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r • y) y (0 : ℝ) := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const y
  have h0 : (0 : ℝ) • y = (0 : EuclideanSpace ℝ (Fin n)) := zero_smul ℝ y
  have hd : HasFDerivAt u (fderiv ℝ u (0 : EuclideanSpace ℝ (Fin n))) ((0 : ℝ) • y) := by
    rw [h0]; exact (hu.differentiable one_ne_zero (0 : EuclideanSpace ℝ (Fin n))).hasFDerivAt
  have h2 : HasDerivAt (fun r : ℝ ↦ u (r • y)) ⟪∇ u 0, y⟫ (0 : ℝ) := by
    simpa only [Function.comp_def, inner_gradient_left] using hd.comp_hasDerivAt (0 : ℝ) h1
  refine h2.tendsto_slope_zero_right.congr' (Eventually.of_forall fun r ↦ ?_)
  simp [hu0, smul_eq_mul]

/-- **Small-radius density equals `1` for `C²` graph subgraphs**: if `u : ℝⁿ → ℝ` is `C²` with
`u 0 = 0`, then the varifold volume ratio `Θ_{graphSubgraph u}(0, r) → 1` as `r → 0⁺`. -/
theorem tendsto_varifoldVolumeRatio_graphSubgraph_zero {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) (hu0 : u 0 = 0) :
    Tendsto (fun r : ℝ ↦
        varifoldVolumeRatio n (perimeterVarifold ⊤ (graphSubgraph u)) 0 r)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hdim1 : 1 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    simp [finrank_euclideanSpace]
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by
    simp [finrank_euclideanSpace]
  have hloc := hasLocallyFinitePerimeterOn_graphSubgraph hu
  let g : EuclideanSpace ℝ (Fin n) := ∇ u 0
  let v₀ : ℝ := graphAreaElement u 0
  have hv₀_pos : 0 < v₀ := graphAreaElement_pos u 0
  have harea_cont : Continuous (graphAreaElement u) := (contDiff_graphAreaElement hu).continuous
  let E_lim : Set (EuclideanSpace ℝ (Fin n)) := {y | ‖y‖ ^ 2 + ⟪g, y⟫ ^ 2 < 1}
  have hE_lim_open : IsOpen E_lim := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨hE_vol, hE_bdy⟩ := volume_ellipsoid_and_boundary g
  have hω_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      graphAreaElement u z ≤ M := by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).image
      harea_cont).isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max M 0, le_max_right _ _, fun z hz ↦ ?_⟩
    have hm := hM (mem_image_of_mem _ hz)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs,
      abs_of_nonneg (graphAreaElement_pos u z).le] at hm
    exact hm.trans (le_max_left _ _)
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun r y ↦
    {y' : EuclideanSpace ℝ (Fin n) | ‖y'‖ ^ 2 + (r⁻¹ * u (r • y')) ^ 2 < 1}.indicator
      (fun y' ↦ graphAreaElement u (r • y')) y
  let Flim : EuclideanSpace ℝ (Fin n) → ℝ := E_lim.indicator (fun _ ↦ v₀)
  have hF_meas (r : ℝ) : AEStronglyMeasurable (F r) volume := by
    have hopen : IsOpen {y' : EuclideanSpace ℝ (Fin n) | ‖y'‖ ^ 2 + (r⁻¹ * u (r • y')) ^ 2 < 1} :=
      isOpen_lt ((continuous_norm.pow 2).add
        ((continuous_const.mul (hu1.continuous.comp (continuous_const_smul r))).pow 2))
        continuous_const
    exact (harea_cont.comp (continuous_const_smul r)).aestronglyMeasurable.indicator
      hopen.measurableSet
  have hF_bound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ y ∂volume,
      ‖F r y‖ ≤ (ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun _ ↦ M) y := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
    refine Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hy : ‖y‖ ^ 2 + (r⁻¹ * u (r • y)) ^ 2 < 1
    · have hyB : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_ball_zero_iff]; nlinarith [sq_nonneg (r⁻¹ * u (r • y)), norm_nonneg y]
      have hry : r • y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
        rw [mem_ball_zero_iff] at hyB; nlinarith [norm_nonneg y]
      rw [show F r y = graphAreaElement u (r • y) by simp [F, hy],
        abs_of_nonneg (graphAreaElement_pos u _).le, indicator_of_mem hyB]
      exact hM _ hry
    · rw [show F r y = 0 by simp [F, hy], abs_zero]
      exact indicator_nonneg (fun _ _ ↦ hM0) _
  have hF_lim_ae : ∀ᵐ y ∂volume, Tendsto (fun r ↦ F r y) (𝓝[>] (0 : ℝ)) (𝓝 (Flim y)) := by
    have hcompl : ∀ᵐ y ∂volume, ‖y‖ ^ 2 + ⟪g, y⟫ ^ 2 ≠ 1 :=
      compl_mem_ae_iff.mpr (by simpa [compl_compl] using hE_bdy)
    filter_upwards [hcompl] with y hy_ne
    have hnorm_lim : Tendsto (fun r : ℝ ↦ ‖y‖ ^ 2 + (r⁻¹ * u (r • y)) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (‖y‖ ^ 2 + ⟪g, y⟫ ^ 2)) :=
      tendsto_const_nhds.add ((tendsto_inv_mul_comp_smul_zero hu1 hu0 y).pow 2)
    have hv_lim : Tendsto (fun r : ℝ ↦ graphAreaElement u (r • y)) (𝓝[>] (0 : ℝ)) (𝓝 v₀) := by
      have h0 : Tendsto (fun r : ℝ ↦ r • y) (𝓝[>] (0 : ℝ)) (𝓝 (0 : EuclideanSpace ℝ (Fin n))) := by
        have hc : Continuous (fun r : ℝ ↦ r • y) := continuous_id.smul continuous_const
        simpa only [zero_smul] using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto (0 : ℝ))
      exact (harea_cont.tendsto 0).comp h0
    rcases lt_or_gt_of_ne hy_ne with hlt | hgt
    · have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖y‖ ^ 2 + (r⁻¹ * u (r • y)) ^ 2 < 1 :=
        hnorm_lim.eventually (Iio_mem_nhds hlt)
      rw [show Flim y = v₀ from indicator_of_mem hlt _]
      exact hv_lim.congr' (hev.mono fun r hr ↦ by simp [F, hr])
    · have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 < ‖y‖ ^ 2 + (r⁻¹ * u (r • y)) ^ 2 :=
        hnorm_lim.eventually (Ioi_mem_nhds hgt)
      rw [show Flim y = 0 from indicator_of_notMem (not_lt.mpr hgt.le) _]
      exact tendsto_const_nhds.congr' (hev.mono fun r hr ↦ by simp [F, not_lt.mpr hr.le])
  have hdom_int : Integrable ((ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun _ ↦ M))
      volume :=
    (integrable_indicator_iff isOpen_ball.measurableSet).2
      (integrableOn_const measure_ball_lt_top.ne)
  have hF_tendsto := tendsto_integral_filter_of_dominated_convergence
    ((ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun _ ↦ M))
    (Eventually.of_forall hF_meas) hF_bound hdom_int hF_lim_ae
  have hFlim_eq : ∫ y, Flim y = (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
    rw [integral_indicator hE_lim_open.measurableSet, setIntegral_const, smul_eq_mul, Measure.real,
      hE_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hv₀_eq : √(1 + ‖g‖ ^ 2) = v₀ := (graphAreaElement_apply u 0).symm
    rw [hv₀_eq]; field_simp [hv₀_pos.ne']
  rw [hFlim_eq] at hF_tendsto
  have hratio_eq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      varifoldVolumeRatio n (perimeterVarifold ⊤ (graphSubgraph u)) 0 r =
        ENNReal.ofReal
          ((∫ y, F r y) / (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hvr := varifoldVolumeRatio_perimeterVarifold hdim1 hloc (x₀ := 0) (r := r) (subset_univ _)
    rw [hfin] at hvr
    rw [hvr, perimeter_graphSubgraph hu ⟨ball 0 r, isOpen_ball⟩]
    have hpre_eq : (r • ·) ⁻¹' (graphImmersion u ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r) =
        {y' : EuclideanSpace ℝ (Fin n) | ‖y'‖ ^ 2 + (r⁻¹ * u (r • y')) ^ 2 < 1} := by
      ext y
      simp only [mem_preimage, mem_ball_zero_iff, mem_ofPred_eq]
      have hsq := norm_sq_eq_projInit_add_last (graphImmersion u (r • y))
      simp only [projInit_graphImmersion, graphImmersion_last, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr] at hsq
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
      rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, hsq]
      have hmul : (‖y‖ ^ 2 + (r⁻¹ * u (r • y)) ^ 2) * r ^ 2 = (r * ‖y‖) ^ 2 + (u (r • y)) ^ 2 := by
        field_simp [hr.ne']
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have hgi_cont : Continuous (graphImmersion u) := continuous_graphImmersion hu1.continuous
    have hlint : ∫⁻ x in graphImmersion u ⁻¹' ball 0 r, ENNReal.ofReal (graphAreaElement u x) =
        ENNReal.ofReal (r ^ n) * ENNReal.ofReal (∫ y, F r y) := by
      let A : Set (EuclideanSpace ℝ (Fin n)) := {y' | ‖y'‖ ^ 2 + (r⁻¹ * u (r • y')) ^ 2 < 1}
      have hA_open : IsOpen A := isOpen_lt ((continuous_norm.pow 2).add
        ((continuous_const.mul (hu1.continuous.comp (continuous_const_smul r))).pow 2))
        continuous_const
      have hA_sub : A ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := fun y hy ↦ by
        rw [mem_closedBall_zero_iff]
        have hy' : ‖y‖ ^ 2 + (r⁻¹ * u (r • y)) ^ 2 < 1 := hy
        nlinarith [sq_nonneg (r⁻¹ * u (r • y)), norm_nonneg y]
      have hF_int : Integrable (F r) volume := (integrable_indicator_iff hA_open.measurableSet).2
        (((harea_cont.comp (continuous_const_smul r)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set hA_sub)
      rw [ofReal_integral_eq_lintegral_ofReal hF_int
        (Eventually.of_forall fun y ↦ indicator_nonneg (fun _ _ ↦ (graphAreaElement_pos u _).le) y)]
      have hmap : Measure.map (r • · : EuclideanSpace ℝ (Fin n) → _) volume =
          ENNReal.ofReal (r ^ n)⁻¹ • volume := by
        ext s hs
        rw [Measure.map_apply (measurable_const_smul r) hs, smul_apply, smul_eq_mul]
        have hsm := Measure.addHaar_preimage_smul
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hr.ne' s
        simp only [finrank_euclideanSpace, Fintype.card_fin] at hsm
        rwa [abs_of_pos (inv_pos.mpr (pow_pos hr n))] at hsm
      have hl1 := lintegral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (f := (graphImmersion u ⁻¹' ball 0 r).indicator
          (fun x ↦ ENNReal.ofReal (graphAreaElement u x)))
        ((ENNReal.continuous_ofReal.comp harea_cont).measurable.indicator
          (isOpen_ball.preimage hgi_cont).measurableSet) (measurable_const_smul r)
      rw [hmap, lintegral_smul_measure, smul_eq_mul] at hl1
      have hcomp_eq : (fun y ↦ (graphImmersion u ⁻¹' ball 0 r).indicator
          (fun x ↦ ENNReal.ofReal (graphAreaElement u x)) (r • y)) =
          fun y ↦ ENNReal.ofReal (F r y) := by
        ext y
        have hmem : r • y ∈ graphImmersion u ⁻¹' ball 0 r ↔ y ∈ A := by
          rw [show A = (r • ·) ⁻¹' (graphImmersion u ⁻¹' ball 0 r) from hpre_eq.symm]; rfl
        by_cases hy : y ∈ A
        · rw [indicator_of_mem (hmem.mpr hy), show F r y = graphAreaElement u (r • y) from
            indicator_of_mem hy _]
        · rw [indicator_of_notMem (mt hmem.mp hy), show F r y = 0 from indicator_of_notMem hy _,
            ENNReal.ofReal_zero]
      rw [hcomp_eq] at hl1
      rw [← lintegral_indicator (isOpen_ball.preimage hgi_cont).measurableSet]
      have hmul := congrArg (ENNReal.ofReal (r ^ n) * ·) hl1
      rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hr n).le,
        mul_inv_cancel₀ (pow_pos hr n).ne', ENNReal.ofReal_one, one_mul] at hmul
      exact hmul
    dsimp only [Opens.coe_mk]
    rw [hlint, ENNReal.ofReal_div_of_pos hω_pos, ENNReal.ofReal_toReal measure_ball_lt_top.ne,
      mul_comm (volume (ball 0 1)),
      ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr (pow_pos hr n)).ne'
        ENNReal.ofReal_ne_top]
  have hofReal_lim : Tendsto (fun r ↦ ENNReal.ofReal ((∫ y, F r y) /
      (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp <| by
      simpa [div_self hω_pos.ne'] using hF_tendsto.div_const
        (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  exact hofReal_lim.congr' (hratio_eq.mono fun _ h ↦ h.symm)

/-- **Half-space blow-down implies affine minimal graph**: if `u : ℝⁿ → ℝ` is `C²` with
`graphMeanCurvature u ≡ 0`, and the shifted subgraph `E := graphSubgraph (fun x ↦ u x - u 0)` has
a blow-down cone `C` agreeing a.e. with a half-space `{z | ⟪z, ν₀⟫ < 0}` (`‖ν₀‖ = 1`), then
`IsAffineGraphFun u`. -/
theorem isAffineGraphFun_of_blowdown_halfSpace {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (hH : ∀ x : EuclideanSpace ℝ (Fin n), graphMeanCurvature u x = 0)
    {C : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hratio : ∀ ρ > 0, varifoldVolumeRatio n (perimeterVarifold ⊤ C) 0 ρ =
      ⨆ r > 0, varifoldVolumeRatio n
        (perimeterVarifold ⊤ (graphSubgraph (fun x ↦ u x - u 0))) 0 r)
    {ν₀ : EuclideanSpace ℝ (Fin (n + 1))} (hν₀ : ‖ν₀‖ = 1)
    (hC_ae : C =ᵐ[volume] {z : EuclideanSpace ℝ (Fin (n + 1)) | ⟪z, ν₀⟫ < 0}) :
    IsAffineGraphFun u := by
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - u 0
  have hu₀_cd : ContDiff ℝ 2 u₀ := hu.sub contDiff_const
  have hu₀_1 : ContDiff ℝ 1 u₀ := hu₀_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hu₀_grad (x : EuclideanSpace ℝ (Fin n)) : ∇ u₀ x = ∇ u x := by
    ext i; rw [gradient_euclidean_apply, gradient_euclidean_apply,
      (((hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
        one_ne_zero x).hasFDerivAt.sub_const (u 0)).fderiv]
  have hu₀_H (x : EuclideanSpace ℝ (Fin n)) : graphMeanCurvature u₀ x = 0 := by
    rw [graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hu₀_cd.contDiffAt, ← hH x,
      graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hu.contDiffAt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun y ↦ (∇ u₀ y) i / graphAreaElement u₀ y) =
      fun y ↦ (∇ u y) i / graphAreaElement u y from funext fun y ↦ by
        simp [graphAreaElement_apply, hu₀_grad]]
  let E : Set (EuclideanSpace ℝ (Fin (n + 1))) := graphSubgraph u₀
  have hE_min := isPerimeterMinimizerOn_graphSubgraph hu₀_cd hu₀_H
  have hdim1 : 1 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp [finrank_euclideanSpace]
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp [finrank_euclideanSpace]
  have hΘC : varifoldVolumeRatio n (perimeterVarifold ⊤ C) 0 1 = 1 := by
    have hlocH := hasLocallyFinitePerimeterOn_setOf_inner_lt hν₀ 0
    have hvrC := varifoldVolumeRatio_perimeterVarifold hdim1
      (hlocH.congr_ae (ae_restrict_of_ae hC_ae.symm)) (x₀ := 0) (r := 1) (subset_univ _)
    have hvrH := varifoldVolumeRatio_perimeterVarifold hdim1 hlocH (x₀ := 0) (r := 1)
      (subset_univ _)
    have hhs := varifoldVolumeRatio_setOf_inner_lt hdim1 hν₀ (0 : EuclideanSpace ℝ (Fin (n + 1)))
      one_pos
    simp only [inner_zero_left] at hhs; rw [hfin] at hvrC hvrH hhs
    rw [hvrC, perimeter_congr_ae (ae_restrict_of_ae hC_ae), ← hvrH, hhs]
  have hΘE_const : ∀ r > 0, varifoldVolumeRatio n (perimeterVarifold ⊤ E) 0 r = 1 := fun r hr ↦ by
    refine le_antisymm (by rw [← hΘC, hratio 1 one_pos]; exact le_iSup₂_of_le r hr le_rfl) ?_
    refine le_of_tendsto (tendsto_varifoldVolumeRatio_graphSubgraph_zero hu₀_cd (sub_self _)) ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with s ⟨hs0, hsr⟩
    have hm := hE_min.monotoneOn_varifoldVolumeRatio_perimeterVarifold hdim1 (x₀ := 0)
      (R := r + 1) (subset_univ _) ⟨hs0, by linarith⟩ ⟨hr, by linarith⟩ hsr.le
    rwa [hfin] at hm
  have hcone (t : ℝ) (ht : 0 < t) : ((t • ·) ⁻¹' E : Set _) =ᵐ[volume] E :=
    hE_min.ae_eq_preimage_smul_of_const_varifoldVolumeRatio hdim1
      (fun r hr ↦ by rw [hfin]; exact hΘE_const r hr) ht
  have hhom (t : ℝ) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) : t⁻¹ * u₀ (t • x) = u₀ x := by
    have hae : graphSubgraph (fun y ↦ t⁻¹ * u₀ (t • y)) =ᵐ[volume] graphSubgraph u₀ := by
      simpa [preimage_smul_graphSubgraph u₀ ht, E] using hcone t ht
    have hcontra (f g : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f) (hg : Continuous g)
        (hsub : volume (graphSubgraph g \ graphSubgraph f) = 0) (hlt : f x < g x) : False := by
      let S : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
        {z | f (projInit n z) < z (Fin.last n) ∧ z (Fin.last n) < g (projInit n z)}
      have hS_open : IsOpen S :=
        (isOpen_lt (hf.comp (projInit n).continuous) (continuous_coord (Fin.last n))).inter
          (isOpen_lt (continuous_coord (Fin.last n)) (hg.comp (projInit n).continuous))
      have hS_pos : 0 < volume S := hS_open.measure_pos volume
        ⟨graphSplitCLE n (x, (f x + g x) / 2), by
          simp only [S, mem_ofPred_eq, projInit_graphSplitCLE, graphSplitCLE_last]
          constructor <;> linarith⟩
      exact hS_pos.ne' (measure_mono_null
        (show S ⊆ graphSubgraph g \ graphSubgraph f from fun z hz ↦ ⟨hz.2, not_lt.mpr hz.1.le⟩)
        hsub)
    by_contra hne
    have hcont_t : Continuous (fun y ↦ t⁻¹ * u₀ (t • y)) :=
      continuous_const.mul (hu₀_1.continuous.comp (continuous_const_smul t))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra _ _ hcont_t hu₀_1.continuous
        (measure_mono_null subset_union_right (measure_symmDiff_eq_zero_iff.mpr hae)) hlt
    · exact hcontra _ _ hu₀_1.continuous hcont_t
        (measure_mono_null subset_union_left (measure_symmDiff_eq_zero_iff.mpr hae)) hgt
  rw [isAffineGraphFun_iff]
  refine ⟨u 0, ∇ u 0, fun x ↦ ?_⟩
  have hu₀_eq : u₀ x = ⟪∇ u 0, x⟫ := by
    rw [← hu₀_grad 0]
    exact tendsto_nhds_unique
      (tendsto_const_nhds.congr'
        (Eventually.mono (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) fun t ht ↦ (hhom t ht x).symm))
      (tendsto_inv_mul_comp_smul_zero hu₀_1 (sub_self _) x)
  linarith [show u₀ x = u x - u 0 from rfl]

end BlowdownProperties

end TauCeti
