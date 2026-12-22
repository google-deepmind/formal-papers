module

public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.Asymptotics
public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.Basic
public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.DivisibleCone

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Parameter Rescaling of Blaschke-Normalized Hyperbolic Affine Spheres

Conformal metric rescaling via `TauCeti.WithMetric` transporting a Blaschke-normalized hyperbolic
affine sphere `(f, ν, lam)` to any target positive curvature parameter `μ > 0`, while preserving
completeness, cone asymptoticity, and unique positive-ray intersection.

## Main declarations

- `TauCeti.exists_rescaleParam_hyperbolicAffineSphere`: curvature parameter rescaling for
  Blaschke-normalized hyperbolic affine spheres.

## References

* Pablo López-Rivera, *A uniform rate of convergence for the entropic potentials in the
  quadratic Euclidean setting*, arXiv:2502.00084 (2025) (source licensed under CC BY 4.0).
-/

open Bundle Filter Function Manifold Metric Set Topology
open scoped Bundle ContDiff Manifold Submodule

namespace TauCeti

universe u v

/-! ### Parameter rescaling of Blaschke-normalized hyperbolic affine spheres -/

section ParameterRescaling

private lemma isAsymptoticToCone_comp_homeomorph {X Y V : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : Set V} {f : Y → V} (hf : IsAsymptoticToCone C f) (e : X ≃ₜ Y) :
    IsAsymptoticToCone C (f ∘ e) := by
  have hcomp_cocomp : Tendsto e (cocompact X) (cocompact Y) := by
    refine Filter.tendsto_def.mpr fun s hs ↦ ?_
    obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hs
    exact Filter.mem_cocompact.mpr ⟨e ⁻¹' K, e.isProperMap.isCompact_preimage hK, fun _ hx ↦ hKs hx⟩
  refine ⟨by rw [range_comp, e.surjective.range_eq, image_univ]; exact hf.range_subset,
    hf.isClosedEmbedding.comp e.isClosedEmbedding, hf.isProperMap.comp e.isProperMap,
    hf.tendsto_infDist.comp hcomp_cocomp, ?_⟩
  rw [← hf.rayAccumulationSet_eq]
  ext v
  refine ⟨fun ⟨hv0, hacc⟩ ↦ ⟨hv0, fun U hU K hK ↦ ?_⟩,
    fun ⟨hv0, hacc⟩ ↦ ⟨hv0, fun U hU K hK ↦ ?_⟩⟩
  · obtain ⟨x, hx, c, hc, hcU⟩ := hacc hU (hK.image e.symm.continuous)
    exact ⟨e x, fun hmem ↦ hx ⟨e x, hmem, e.symm_apply_apply x⟩, c, hc, hcU⟩
  · obtain ⟨y, hy, c, hc, hcU⟩ := hacc hU (hK.image e.continuous)
    exact ⟨e.symm y, fun hmem ↦ hy ⟨e.symm y, hmem, e.apply_symm_apply y⟩, c, hc, by
      simpa [Function.comp_apply] using hcU⟩

private lemma riemannianEDist_withMetric_const_rescale {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)]
    {a : ℝ} (ha : 0 < a) :
    let g0 : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M ↦ TangentSpace (𝓡 n) x) :=
      Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    let ga : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M ↦ TangentSpace (𝓡 n) x) :=
      g0.rescale (fun _ ↦ a) contMDiff_const (fun _ ↦ ha)
    ∀ x y : WithMetric ga,
      Manifold.riemannianEDist (𝓡 n) x y =
        ENNReal.ofReal (Real.sqrt a) *
          Manifold.riemannianEDist (𝓡 n) x.ofWithMetric y.ofWithMetric := by
  intro g0 ga x y
  have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hnorm_eq : ∀ (p : WithMetric ga) (v : TangentSpace (𝓡 n) p),
      ‖v‖ = Real.sqrt a * ‖mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p v‖ := fun p v ↦ by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, WithMetric.inner_rescale]
    dsimp only [g0]
    rw [Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner, Real.sqrt_mul ha.le]
    rfl
  have hpath_eq : ∀ (γ : ℝ → WithMetric ga), ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 γ (Icc 0 1) →
      Manifold.pathELength (𝓡 n) γ 0 1 =
        ENNReal.ofReal (Real.sqrt a) *
          Manifold.pathELength (𝓡 n) (WithMetric.ofWithMetric ∘ γ) 0 1 := fun γ hγ ↦ by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
      Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hγt : MDifferentiableAt 𝓘(ℝ) (𝓡 n) γ t :=
      ((hγ t (Ioo_subset_Icc_self ht)).contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
        one_ne_zero
    have hof : MDifferentiableAt (𝓡 n) (𝓡 n)
        (WithMetric.ofWithMetric : WithMetric ga → M) (γ t) :=
      (WithMetric.hasMFDerivAt_ofWithMetric (γ t)).mdifferentiableAt
    rw [← ofReal_norm, ← ofReal_norm, hnorm_eq (γ t),
      ENNReal.ofReal_mul hsqrt_pos.le, mfderiv_comp t hof hγt, ContinuousLinearMap.comp_apply]
  apply le_antisymm
  · rw [mul_comm, ← ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hsqrt_pos).ne' ENNReal.ofReal_ne_top]
    refine Manifold.le_riemannianEDist_of_forall_le_pathELength fun η hη0 hη1 hη ↦ ?_
    let γ : ℝ → WithMetric ga := WithMetric.toWithMetric ga ∘ η
    have hγ : ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 γ (Icc 0 1) :=
      (WithMetric.contMDiff_toWithMetric (g := ga) (k := 1)).comp_contMDiffOn hη
    have hle := Manifold.riemannianEDist_le_pathELength (x := x) (y := y) hγ
      (by simp [γ, hη0]) (by simp [γ, hη1]) zero_le_one
    rw [hpath_eq γ hγ, show WithMetric.ofWithMetric ∘ γ = η from funext fun _ ↦ rfl,
      mul_comm] at hle
    exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hsqrt_pos).ne' ENNReal.ofReal_ne_top).mpr hle
  · refine Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
    have hη : ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 (WithMetric.ofWithMetric ∘ γ) (Icc 0 1) :=
      (WithMetric.contMDiff_ofWithMetric (g := ga) (k := 1)).comp_contMDiffOn hγ
    rw [hpath_eq γ hγ]
    exact mul_le_mul_right (Manifold.riemannianEDist_le_pathELength hη
      (congrArg WithMetric.ofWithMetric hγ0) (congrArg WithMetric.ofWithMetric hγ1) zero_le_one) _

private lemma isHyperbolicAffineSphere_withMetric_rescale
    {n : ℕ} {M : Type u} {V : Type v}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M → V} {ν : M → StrongDual ℝ V} {lam μ c : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hμ : 0 < μ) (hc_pos : 0 < c) :
    let g0 : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M ↦ TangentSpace (𝓡 n) x) :=
      Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    let gμ := g0.rescale (fun _ ↦ lam / μ) contMDiff_const (fun _ ↦ div_pos hS.lam_pos hμ)
    IsHyperbolicAffineSphere n (fun x : WithMetric gμ ↦ c • f x.ofWithMetric)
      (fun x : WithMetric gμ ↦ (lam / (μ * c)) • ν x.ofWithMetric) μ := by
  intro g0 gμ
  let M' := WithMetric gμ
  let d : ℝ := lam / (μ * c)
  have hd_pos : 0 < d := div_pos hS.lam_pos (mul_pos hμ hc_pos)
  let f' : M' → V := fun x ↦ c • f x.ofWithMetric
  let ν' : M' → StrongDual ℝ V := fun x ↦ d • ν x.ofWithMetric
  have hof_smooth : ContMDiff (𝓡 n) (𝓡 n) ∞ (WithMetric.ofWithMetric : M' → M) :=
    WithMetric.contMDiff_ofWithMetric
  have hdf' : ∀ (p : M') (X : TangentSpace (𝓡 n) p), mvfderiv (𝓡 n) f' p X =
      c • mvfderiv (𝓡 n) f p.ofWithMetric (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p X) :=
    fun p X ↦ by
      change mvfderiv (𝓡 n) (c • (f ∘ WithMetric.ofWithMetric)) p X = _
      rw [mvfderiv_const_smul_field, smul_apply, WithMetric.mvfderiv_comp_ofWithMetric_apply]
  have hdν' : ∀ (p : M') (X : TangentSpace (𝓡 n) p), mvfderiv (𝓡 n) ν' p X =
      d • mvfderiv (𝓡 n) ν p.ofWithMetric (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p X) :=
    fun p X ↦ by
      change mvfderiv (𝓡 n) (d • (ν ∘ WithMetric.ofWithMetric)) p X = _
      rw [mvfderiv_const_smul_field, smul_apply, WithMetric.mvfderiv_comp_ofWithMetric_apply]
  have hinner_eq : ∀ (p : M') (X Y : TangentSpace (𝓡 n) p),
      inner ℝ X Y =
        (lam / μ) * inner ℝ (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p X)
          (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p Y) := fun p X Y ↦ by
    rw [WithMetric.inner_rescale p X Y,
      Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl
  obtain ⟨cov, covBar, hsm, hsmBar, htf, htfBar, hG, hGBar, hap⟩ := hS.exists_connections
  let Ψ : M' ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M := WithMetric.diffeomorph gμ ∞
  have hΨ_coe : ⇑Ψ = (WithMetric.ofWithMetric : M' → M) := WithMetric.coe_diffeomorph (g := gμ) ∞
  have hgauss : ∀ {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
      (g : M → W) (s : ℝ) (cM : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _)) (r : M → W),
      (∀ (Y : Π x : M, TangentSpace (𝓡 n) x), ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% Y) →
        ∀ (p : M) (X : TangentSpace (𝓡 n) p),
          mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) g q (Y q)) p X =
            mvfderiv (𝓡 n) g p (cM Y p X) + inner ℝ X (Y p) • r p) →
      ∀ (Y : Π x : M', TangentSpace (𝓡 n) x), ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% Y) →
        ∀ (p : M') (X : TangentSpace (𝓡 n) p),
          mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) (fun x : M' ↦ s • g x.ofWithMetric) q (Y q)) p X =
            mvfderiv (𝓡 n) (fun x : M' ↦ s • g x.ofWithMetric) p
              (pullbackCovariantDerivative Ψ cM Y p X) +
              (μ / lam * inner ℝ X (Y p)) • (s • r (Ψ p)) := by
    intro W _ _ g s cM r hGg Y hY p X
    let Y' := VectorField.mpullback (𝓡 n) (𝓡 n) Ψ.symm Y
    have hY' : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% Y') := hY.mpullback_vectorField Ψ.symm.contMDiff
      (fun _ ↦ Ψ.symm.isInvertible_mfderiv (by simp)) (by simp)
    have hY'_apply : ∀ q : M', Y' (Ψ q) = mfderiv (𝓡 n) (𝓡 n) Ψ q (Y q) :=
      mpullback_diffeo_symm_apply Ψ Y
    have hdg : ∀ (q : M') (Z : TangentSpace (𝓡 n) q),
        mvfderiv (𝓡 n) (fun x : M' ↦ s • g x.ofWithMetric) q Z =
          s • mvfderiv (𝓡 n) g (Ψ q) (mfderiv (𝓡 n) (𝓡 n) Ψ q Z) := fun q Z ↦ by
      rw [hΨ_coe]; change mvfderiv (𝓡 n) (s • (g ∘ WithMetric.ofWithMetric)) q Z = _
      rw [mvfderiv_const_smul_field, smul_apply, WithMetric.mvfderiv_comp_ofWithMetric_apply]
    have hfun : (fun q ↦ mvfderiv (𝓡 n) (fun x : M' ↦ s • g x.ofWithMetric) q (Y q)) =
        s • ((fun u ↦ mvfderiv (𝓡 n) g u (Y' u)) ∘ Ψ) :=
      funext fun q ↦ by rw [Pi.smul_apply, comp_apply, hdg, hY'_apply q]
    have hcomp : mvfderiv (𝓡 n) ((fun u ↦ mvfderiv (𝓡 n) g u (Y' u)) ∘ Ψ) p X =
        mvfderiv (𝓡 n) (fun u ↦ mvfderiv (𝓡 n) g u (Y' u)) (Ψ p) (mfderiv (𝓡 n) (𝓡 n) Ψ p X) := by
      rw [hΨ_coe]; exact WithMetric.mvfderiv_comp_ofWithMetric_apply _ p X
    rw [hfun, mvfderiv_const_smul_field, smul_apply, hcomp, hGg Y' hY' (Ψ p), smul_add, hdg,
      hinner_eq, ← hΨ_coe, hY'_apply p, pullbackCovariantDerivative_apply,
      Diffeomorph.mfderiv_apply_mfderiv_symm_apply Ψ (by simp)]
    congr 1
    rw [smul_smul, smul_smul]; congr 1; field_simp [hS.lam_pos.ne', hμ.ne']
  refine ⟨hμ,
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 c hc_pos.ne')).contDiff.contMDiff (n := ∞)).comp
      (hS.contMDiff_imm.comp hof_smooth),
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 d hd_pos.ne')).contDiff.contMDiff (n := ∞)).comp
      (hS.contMDiff_conormal.comp hof_smooth),
    fun p X₁ X₂ h ↦ by
      rw [hdf', hdf'] at h
      have h2 := hS.injective_mvfderiv p.ofWithMetric (smul_right_injective V hc_pos.ne' h)
      simpa only [WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric] using
        congrArg (mfderiv (𝓡 n) (𝓡 n) (WithMetric.toWithMetric gμ) p.ofWithMetric) h2,
    fun p ↦ ?_,
    fun p X ↦ by
      rw [hdf']; change (d • ν p.ofWithMetric) (c • mvfderiv (𝓡 n) f p.ofWithMetric _) = 0
      rw [smul_apply, map_smul, hS.conormal_mvfderiv, smul_zero, smul_zero],
    fun p ↦ by
      have hdc : d * μ * c = lam := by dsimp only [d]; field_simp [hμ.ne', hc_pos.ne']
      change (d • ν p.ofWithMetric) (μ • (c • f p.ofWithMetric)) = 1
      rw [smul_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hS.conormal_imm p.ofWithMetric, ← mul_assoc, ← mul_assoc, hdc,
        mul_inv_cancel₀ hS.lam_pos.ne'],
    fun p X Y ↦ by
      rw [hdν', hdf', hinner_eq, smul_apply, map_smul, smul_eq_mul, smul_eq_mul, hS.dconormal_df]
      have hdc : d * c = lam / μ := by dsimp only [d]; field_simp [hμ.ne', hc_pos.ne']
      rw [← hdc]; ring,
    fun p X ↦ by
      rw [hdν']
      have h0 : (mvfderiv (𝓡 n) ν p.ofWithMetric
          (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p X)) (f p.ofWithMetric) = 0 := by
        have h := hS.dconormal_affineNormal p.ofWithMetric
          (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p X)
        rw [map_smul, smul_eq_mul] at h
        exact (mul_eq_zero.mp h).resolve_left hS.lam_pos.ne'
      change (d • mvfderiv (𝓡 n) ν p.ofWithMetric _) (μ • (c • f p.ofWithMetric)) = 0
      rw [smul_apply, map_smul, map_smul, h0, smul_zero, smul_zero, smul_zero],
    pullbackCovariantDerivative Ψ cov, pullbackCovariantDerivative Ψ covBar,
    contMDiff_pullbackCovariantDerivative Ψ cov, contMDiff_pullbackCovariantDerivative Ψ covBar,
    isTorsionFree_pullbackCovariantDerivative Ψ cov htf,
    isTorsionFree_pullbackCovariantDerivative Ψ covBar htfBar,
    fun Y hY p X ↦ by
      rw [hgauss f c cov (fun q ↦ lam • f q) hG Y hY p X]
      congr 1; simp only [hΨ_coe, smul_smul]; congr 1; field_simp [hS.lam_pos.ne'],
    fun Y hY p X ↦ by
      rw [hgauss ν d covBar (fun q ↦ lam • ν q)
        (fun Y' hY' q Z ↦ by simpa [smul_smul, mul_comm] using hGBar Y' hY' q Z) Y hY p X]
      congr 1; simp only [hΨ_coe, smul_smul]; congr 1; dsimp only [d]
      field_simp [hS.lam_pos.ne', hμ.ne', hc_pos.ne'],
    fun p X ↦ (trace_pullbackCovariantDerivative_difference Ψ cov covBar p X).trans (hap _ _)⟩
  have hrng : LinearMap.range (mvfderiv (𝓡 n) f' p).toLinearMap =
      LinearMap.range (mvfderiv (𝓡 n) f p.ofWithMetric).toLinearMap := by
    ext w; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, hdf']
    exact ⟨fun ⟨X, hX⟩ ↦ ⟨c • mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p X, by
        rw [map_smul, hX]⟩, fun ⟨Y, hY⟩ ↦
      ⟨c⁻¹ • mfderiv (𝓡 n) (𝓡 n) (WithMetric.toWithMetric gμ) p.ofWithMetric Y, by
        rw [map_smul, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric, map_smul,
          smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul, hY]⟩⟩
  have hspan : (ℝ ∙ (μ • f' p)) = (ℝ ∙ (lam • f p.ofWithMetric)) := by
    dsimp only [f']
    rw [smul_smul,
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (mul_pos hμ hc_pos).ne'),
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hS.lam_pos.ne')]
  rw [hrng, hspan]; exact hS.isCompl_range_span p.ofWithMetric

private lemma isBlaschkeNormalized_withMetric_rescale
    {n : ℕ} {M : Type u} {V : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} {f : M → V} {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hB : IsBlaschkeNormalized vol f lam) :
    let g0 : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M ↦ TangentSpace (𝓡 n) x) :=
      Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    let gμ := g0.rescale (fun _ ↦ lam / μ) contMDiff_const (fun _ ↦ div_pos hlam hμ)
    IsBlaschkeNormalized vol
      (fun x : WithMetric gμ ↦ (lam / μ) ^ (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))) • f x.ofWithMetric)
      μ := by
  intro g0 gμ
  let M' := WithMetric gμ
  have ha_pos : 0 < lam / μ := div_pos hlam hμ
  let c : ℝ := (lam / μ) ^ (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos ha_pos _
  let f' : M' → V := fun x ↦ c • f x.ofWithMetric
  have hdf' : ∀ (p : M') (X : TangentSpace (𝓡 n) p), mvfderiv (𝓡 n) f' p X =
      c • mvfderiv (𝓡 n) f p.ofWithMetric (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p X) :=
    fun p X ↦ by
      change mvfderiv (𝓡 n) (c • (f ∘ WithMetric.ofWithMetric)) p X = _
      rw [mvfderiv_const_smul_field, smul_apply, WithMetric.mvfderiv_comp_ofWithMetric_apply]
  refine isBlaschkeNormalized_of_exists_orthonormalBasis fun p ↦ ?_
  have hfinT : Module.finrank ℝ (TangentSpace (𝓡 n) p.ofWithMetric) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n; exact finrank_euclideanSpace_fin
  let e0 : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p.ofWithMetric) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p.ofWithMetric)).reindex (finCongr hfinT)
  let s : ℝ := Real.sqrt (μ / lam)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hμ hlam)
  let eT : TangentSpace (𝓡 n) p.ofWithMetric ≃ₗ[ℝ] TangentSpace (𝓡 n) p :=
    LinearEquiv.ofLinearMap
      (mfderiv (𝓡 n) (𝓡 n) (WithMetric.toWithMetric gμ) p.ofWithMetric).toLinearMap
      (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p).toLinearMap
      (LinearMap.ext fun v ↦ WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric p v)
      (LinearMap.ext fun v ↦ WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric p.ofWithMetric v)
  let b' : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) p) :=
    (e0.toBasis.unitsSMul fun _ ↦ Units.mk0 s hs_pos.ne').map eT
  have hb'_apply :
      ∀ i, mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p (b' i) = s • e0 i := fun i ↦ by
    simp only [b', Module.Basis.map_apply, Module.Basis.unitsSMul_apply, Units.smul_def,
      Units.val_mk0, OrthonormalBasis.coe_toBasis]
    exact WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric p.ofWithMetric (s • e0 i)
  have hb'_orth : Orthonormal ℝ b' := by
    rw [orthonormal_iff_ite]; intro i j
    rw [WithMetric.inner_rescale p (b' i) (b' j),
      Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
    change (lam / μ) * inner ℝ (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p (b' i))
      (mfderiv (𝓡 n) (𝓡 n) WithMetric.ofWithMetric p (b' j)) = _
    rw [hb'_apply, hb'_apply, inner_smul_left, inner_smul_right, conj_trivial,
      orthonormal_iff_ite.mp e0.orthonormal i j]
    have hs_sq : s * s = μ / lam := Real.mul_self_sqrt (div_pos hμ hlam).le
    split_ifs
    · calc (lam / μ) * (s * (s * 1)) = (lam / μ) * (s * s) := by ring
        _ = (lam / μ) * (μ / lam) := by rw [hs_sq]
        _ = 1 := by field_simp [hlam.ne', hμ.ne']
    · simp
  refine ⟨b'.toOrthonormalBasis hb'_orth, ?_⟩
  let w : Fin (n + 1) → V :=
    Fin.snoc (fun i ↦ mvfderiv (𝓡 n) f p.ofWithMetric (e0 i)) (lam • f p.ofWithMetric)
  let sc : Fin (n + 1) → ℝ := Fin.snoc (fun _ : Fin n ↦ c * s) (μ * c / lam)
  have hsnoc : Fin.snoc (α := fun _ ↦ V) (fun i ↦ mvfderiv (𝓡 n) f' p (b'.toOrthonormalBasis
        hb'_orth i)) (μ • f' p) = fun j ↦ sc j • w j := by
    funext j; cases j using Fin.lastCases with
    | last => simp only [Fin.snoc_last, sc, w, f', smul_smul]; congr 1; field_simp [hlam.ne']
    | cast i =>
      simp only [Fin.snoc_castSucc, sc, w, Module.Basis.coe_toOrthonormalBasis]
      rw [hdf', hb'_apply, map_smul, smul_smul]
  rw [hsnoc, vol.map_smul_univ, smul_eq_mul, abs_mul, hB p.ofWithMetric e0, mul_one,
    Fin.prod_univ_castSucc]
  simp only [sc, Fin.snoc_castSucc, Fin.snoc_last, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [abs_of_pos (mul_pos (pow_pos (mul_pos hc_pos hs_pos) n) (div_pos (mul_pos hμ hc_pos) hlam))]
  have hcn : c ^ (n + 1) = (lam / μ) ^ (((n : ℝ) + 2) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le, Nat.cast_add, Nat.cast_one]
    congr 1; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hne]
  have hs_pow : s ^ n = (μ / lam) ^ ((n : ℝ) / 2) := by
    rw [show s = (μ / lam) ^ ((1 : ℝ) / 2) by dsimp only [s]; rw [Real.sqrt_eq_rpow, one_div],
      ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hμ hlam).le]; congr 1; ring
  have hinv : (μ / lam) ^ (((n : ℝ) + 2) / 2) = ((lam / μ) ^ (((n : ℝ) + 2) / 2))⁻¹ := by
    rw [← Real.inv_rpow ha_pos.le, inv_div]
  calc (c * s) ^ n * (μ * c / lam)
      = c ^ (n + 1) * (s ^ n * (μ / lam)) := by rw [mul_pow, pow_succ]; ring
    _ = (lam / μ) ^ (((n : ℝ) + 2) / 2) *
          ((μ / lam) ^ ((n : ℝ) / 2) * (μ / lam) ^ (1 : ℝ)) := by
        rw [hcn, hs_pow, Real.rpow_one]
    _ = (lam / μ) ^ (((n : ℝ) + 2) / 2) * (μ / lam) ^ (((n : ℝ) + 2) / 2) := by
        rw [← Real.rpow_add (div_pos hμ hlam)]; congr 2; ring
    _ = 1 := by rw [hinv, mul_inv_cancel₀ (Real.rpow_pos_of_pos ha_pos _).ne']

/-- **Parameter Rescaling of Blaschke-Normalized Hyperbolic Affine Spheres**:
Given a connected smooth Riemannian `n`-manifold `(M, g)` carrying a Blaschke-normalized
hyperbolic affine sphere `(f, ν, lam)` in `(V, vol)` and any target curvature parameter `μ > 0`,
rescaling `g` to `g_μ = (lam / μ) g` via `TauCeti.WithMetric` yields a connected smooth Riemannian
`n`-manifold `(M', g')` and a Blaschke-normalized hyperbolic affine sphere `(f', ν', μ)` in
`(V, vol)` whose image is scaled by `c = (lam / μ) ^ ((n + 2) / (2 * (n + 1)))`, preserving
completeness (`CompleteSpace M ↔ CompleteSpace M'`) as well as asymptoticity and unique positive-ray
intersection for every sharp open convex cone `C`. -/
public theorem exists_rescaleParam_hyperbolicAffineSphere
    {n : ℕ} {M : Type u} {V : Type*}
    [MetricSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))}
    {f : M → V} {ν : M → StrongDual ℝ V} {lam μ : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam) (hμ : 0 < μ) :
    ∃ (M' : Type u) (_ : MetricSpace M') (_ : ConnectedSpace M')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M') (_ : IsManifold (𝓡 n) ∞ M')
      (_ : RiemannianBundle (fun x : M' ↦ TangentSpace (𝓡 n) x))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M' ↦ TangentSpace (𝓡 n) x))
      (_ : IsRiemannianManifold (𝓡 n) M') (f' : M' → V) (ν' : M' → StrongDual ℝ V),
      IsHyperbolicAffineSphere n f' ν' μ ∧ IsBlaschkeNormalized vol f' μ ∧
      (CompleteSpace M ↔ CompleteSpace M') ∧
      Set.range f' =
        (fun v ↦ (lam / μ) ^ (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))) • v) '' Set.range f ∧
      ∀ {C : Set V}, IsSharpConvexCone C → IsAsymptoticToCone C f →
        IsAsymptoticToCone C f' ∧
        ((∀ v ∈ C, ∃! p : M, ∃ t : ℝ, 0 < t ∧ f p = t • v) →
          ∀ v ∈ C, ∃! p : M', ∃ t : ℝ, 0 < t ∧ f' p = t • v) := by
  let _ : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let g0 := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓡 n) (n := ∞) (F := EuclideanSpace ℝ (Fin n)) (V := fun x : M ↦ TangentSpace (𝓡 n) x)
  have ha_pos : 0 < lam / μ := div_pos hS.lam_pos hμ
  let gμ := g0.rescale (fun _ ↦ lam / μ) contMDiff_const (fun _ ↦ ha_pos)
  let M' := WithMetric gμ
  have _ : PreconnectedSpace M' := ⟨by
    rw [← Set.image_univ_of_surjective (WithMetric.homeomorph gμ).symm.surjective]
    exact isPreconnected_univ.image _ (WithMetric.homeomorph gμ).symm.continuous.continuousOn⟩
  let _ : ConnectedSpace M' := ⟨⟨WithMetric.toWithMetric gμ (Classical.arbitrary M)⟩⟩
  have _ : RegularSpace M' := (WithMetric.homeomorph gμ).isInducing.regularSpace
  have _ : T0Space M' := (WithMetric.homeomorph gμ).isEmbedding.t0Space
  let _ : T3Space M' := ⟨⟩
  let instMet : MetricSpace M' := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n) M'
  let instRiem : IsRiemannianManifold (𝓡 n) M' := inferInstance
  have hedist_eq : ∀ x y : M',
      edist x y = ENNReal.ofReal (Real.sqrt (lam / μ)) * edist x.ofWithMetric y.ofWithMetric :=
    fun x y ↦ by
      rw [IsRiemannianManifold.out (I := 𝓡 n) x y,
        IsRiemannianManifold.out (I := 𝓡 n) x.ofWithMetric y.ofWithMetric]
      exact riemannianEDist_withMetric_const_rescale ha_pos x y
  have hsqrt_pos : 0 < Real.sqrt (lam / μ) := Real.sqrt_pos.mpr ha_pos
  have huc_fwd : UniformContinuous (WithMetric.ofWithMetric : M' → M) := by
    let K : NNReal := ⟨(Real.sqrt (lam / μ))⁻¹, (inv_pos.mpr hsqrt_pos).le⟩
    refine LipschitzWith.uniformContinuous (K := K) fun x y ↦ ?_
    rw [hedist_eq x y, ← mul_assoc, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul K.coe_nonneg, show (K : ℝ) * Real.sqrt (lam / μ) = 1 from
        inv_mul_cancel₀ hsqrt_pos.ne', ENNReal.ofReal_one, one_mul]
  have huc_bwd : UniformContinuous (WithMetric.toWithMetric gμ : M → M') := by
    let K : NNReal := ⟨Real.sqrt (lam / μ), hsqrt_pos.le⟩
    refine LipschitzWith.uniformContinuous (K := K) fun x y ↦ ?_
    rw [hedist_eq (WithMetric.toWithMetric gμ x) (WithMetric.toWithMetric gμ y),
      WithMetric.ofWithMetric_toWithMetric, WithMetric.ofWithMetric_toWithMetric,
      ← ENNReal.ofReal_coe_nnreal]; rfl
  let ue : M' ≃ᵤ M := ⟨⟨WithMetric.ofWithMetric, WithMetric.toWithMetric gμ,
    WithMetric.toWithMetric_ofWithMetric gμ, WithMetric.ofWithMetric_toWithMetric gμ⟩,
    huc_fwd, huc_bwd⟩
  let c : ℝ := (lam / μ) ^ (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos ha_pos _
  let f' : M' → V := fun x ↦ c • f x.ofWithMetric
  let ν' : M' → StrongDual ℝ V := fun x ↦ (lam / (μ * c)) • ν x.ofWithMetric
  refine ⟨M', instMet, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    instRiem, f', ν', isHyperbolicAffineSphere_withMetric_rescale hS hμ hc_pos,
    isBlaschkeNormalized_withMetric_rescale hS.lam_pos hμ hB, ue.completeSpace_iff.symm, ?_,
    fun hC hasymp ↦ ⟨?_, fun hray v hv ↦ ?_⟩⟩
  · ext w; simp only [Set.mem_range, Set.mem_image, f']
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨f x.ofWithMetric, ⟨x.ofWithMetric, rfl⟩, hx⟩,
      fun ⟨_, ⟨p, rfl⟩, hw⟩ ↦ ⟨WithMetric.toWithMetric gμ p, hw⟩⟩
  · have hf'_eq : (fun x ↦ c • f x) ∘ WithMetric.homeomorph gμ = f' :=
      funext fun x ↦ by simp only [comp_apply, WithMetric.coe_homeomorph, f']
    exact hf'_eq ▸
      isAsymptoticToCone_comp_homeomorph (hasymp.smul_pos hC hc_pos) (WithMetric.homeomorph gμ)
  · obtain ⟨p, ⟨t, ht, hfp⟩, huniq⟩ := hray v hv
    refine ⟨WithMetric.toWithMetric gμ p, ⟨c * t, mul_pos hc_pos ht, by simp [f', hfp, mul_smul]⟩,
      fun q ⟨t', ht', hfq⟩ ↦ WithMetric.ofWithMetric_injective ?_⟩
    exact huniq q.ofWithMetric ⟨c⁻¹ * t', mul_pos (inv_pos.mpr hc_pos) ht', by
      have h1 : c • f q.ofWithMetric = t' • v := hfq
      calc f q.ofWithMetric = c⁻¹ • (c • f q.ofWithMetric) := (inv_smul_smul₀ hc_pos.ne' _).symm
        _ = c⁻¹ • (t' • v) := by rw [h1]
        _ = (c⁻¹ * t') • v := by rw [mul_smul]⟩

end ParameterRescaling

end TauCeti
