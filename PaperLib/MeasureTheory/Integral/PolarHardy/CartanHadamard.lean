module

public import PaperLib.Geometry.Riemannian.CartanHadamardPolar
public import PaperLib.MeasureTheory.Integral.PolarHardy.Basic

import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables

/-!
# Polar Decompositions of Riemannian Volume on Cartan--Hadamard Manifolds

Instantiates `MeasureTheory.PolarDecomposition` for the Riemannian volume measure
`TauCeti.riemannianVolume I M` on any Cartan--Hadamard manifold `M` of dimension `n ≥ 1`, centered
at an arbitrary base point `p : M`, using the global exponential diffeomorphism
`TauCeti.Manifold.cartanHadamardExpDiffeomorph` and spherical surface measure `volume.toSphere`.

## Main declarations

- `MeasureTheory.continuous_expJacobianDensity_symm`: continuity of the pull-back exponential
  Jacobian density
  `x ↦ expJacobianDensity I M p 1 ((cartanHadamardExpDiffeomorph I M p).symm x)`.
- `MeasureTheory.isCompact_closedBall_of_isCartanHadamard`: compactness of closed metric balls in
  a Cartan--Hadamard manifold.
- `MeasureTheory.cartanHadamardPolarDecomposition`: canonical `PolarDecomposition` of
  `TauCeti.riemannianVolume I M` at `p`.
- `MeasureTheory.cartanHadamardPolarDecomposition_radialWeight`: evaluation of the radial weight
  as the `volume.toSphere`-integral of
  `expJacobianDensity I M p r (tangentEquivEuclidean p θ) * r ^ (n - 1)`.
- `MeasureTheory.cartanHadamardPolarDecomposition_radialWeight_pos`: strict positivity of the
  radial weight for `r > 0`.
- `MeasureTheory.cartanHadamardPolarDecomposition_radialWeight_of_hasConstantSectionalCurvature`:
  exact evaluation of the radial weight under constant nonpositive sectional curvature `-b`
  (`b ≥ 0`).

## References

* Michael Ruzhansky, Anjali Shriwastawa, Bankteshwar Tiwari, *Hardy inequalities on metric
  measure spaces, IV: The case $p=1$*, arXiv:2212.07236 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section
namespace MeasureTheory

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Real Topology

section Continuity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [TauCeti.Manifold.IsCartanHadamard I M] [IsRiemannianManifold I M]

private lemma expJacobianDensity_one_comp_isometry (p : M)
    (ι : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I p)
    (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    LinearMap.normDet (U := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I
        (fun z ↦ TauCeti.Manifold.riemannianExp I M p (ι z)) x).toLinearMap =
      TauCeti.Manifold.expJacobianDensity I M p 1 (ι x) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hmd1 : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I
      (TauCeti.Manifold.riemannianExp I M p) (ι x) :=
    (TauCeti.Manifold.contMDiff_riemannianExp_of_isCartanHadamard p).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, TangentSpace I p) ι x :=
    (ι.toContinuousLinearEquiv.contDiff : ContDiff ℝ ∞
      (ι.toContinuousLinearEquiv : F → TangentSpace I p)).contMDiff.mdifferentiableAt (by simp)
  let Jι : F →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, TangentSpace I p) (ι x) :=
    { toFun := fun w ↦ (NormedSpace.fromTangentSpace (ι x)).symm (ι w)
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp
      norm_map' := fun w ↦ by
        change ‖(NormedSpace.fromTangentSpace (ι x)).symm (ι w)‖ = ‖w‖
        rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply, ι.norm_map] }
  let D₁ : TangentSpace 𝓘(ℝ, TangentSpace I p) (ι x) →ₗ[ℝ]
      TangentSpace I (TauCeti.Manifold.riemannianExp I M p (ι x)) :=
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) (ι x)).toLinearMap
  have hcomp :
      ((mfderiv 𝓘(ℝ, F) I (fun z ↦ TauCeti.Manifold.riemannianExp I M p (ι z)) x).toLinearMap :
        F →ₗ[ℝ] TangentSpace I (TauCeti.Manifold.riemannianExp I M p (ι x))) =
        D₁.comp Jι.toLinearMap := by
    ext w
    have hmf := mfderiv_comp_apply (f := ι) (g := TauCeti.Manifold.riemannianExp I M p)
      x hmd1 hmd2 w
    have hι : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, TangentSpace I p) ι x w = ι w := by
      change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, TangentSpace I p) ι.toContinuousLinearEquiv x w = ι w
      rw [ContinuousLinearEquiv.mfderiv_eq]
      rfl
    change mfderiv 𝓘(ℝ, F) I (TauCeti.Manifold.riemannianExp I M p ∘ ι) x w =
      D₁ ((NormedSpace.fromTangentSpace (ι x)).symm (ι w))
    rw [hmf, hι]
    rfl
  have hdim : Module.finrank ℝ F =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, TangentSpace I p) (ι x)) := by
    rw [finrank_euclideanSpace_fin]
    exact (TauCeti.finrank_tangentSpace (I := I) p).symm
  rw [hcomp, LinearMap.normDet_comp_of_finrank_eq _ _ hdim, Jι.normDet_eq_one, mul_one,
    TauCeti.Manifold.expJacobianDensity_def, one_smul]

private lemma continuous_expJacobianDensity_comp (p : M)
    (ι : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I p) :
    Continuous (fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
      TauCeti.Manifold.expJacobianDensity I M p 1 (ι x)) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let b := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hcont_jac : Continuous (TauCeti.riemannianJacobian (I := I) b.toBasis
      (fun x : F ↦ TauCeti.Manifold.riemannianExp I M p (ι x))) := by
    rw [← continuousOn_univ]
    refine TauCeti.continuousOn_riemannianJacobian b.toBasis ?_ isOpen_univ
    exact ((TauCeti.Manifold.contMDiff_riemannianExp_of_isCartanHadamard p).comp
      ι.toContinuousLinearEquiv.contDiff.contMDiff).of_le (by simp) |>.contMDiffOn
  have heq : (fun x : F ↦ TauCeti.Manifold.expJacobianDensity I M p 1 (ι x)) =
      TauCeti.riemannianJacobian (I := I) b.toBasis
        (fun x : F ↦ TauCeti.Manifold.riemannianExp I M p (ι x)) := by
    ext x
    rw [TauCeti.riemannianJacobian_eq_normDet (V := F),
      expJacobianDensity_one_comp_isometry p ι x]
  rw [heq]
  exact hcont_jac

/-- Continuity of the exponential Jacobian density pulled back to a Cartan--Hadamard manifold
via the inverse of the global exponential diffeomorphism at `p`. -/
theorem continuous_expJacobianDensity_symm (p : M) :
    Continuous (fun x : M ↦
      TauCeti.Manifold.expJacobianDensity I M p 1
        ((TauCeti.Manifold.cartanHadamardExpDiffeomorph I M p).symm x)) := by
  let ι := TauCeti.Manifold.tangentEquivEuclidean (I := I) p
  have hcomp :
      (fun x : M ↦
        TauCeti.Manifold.expJacobianDensity I M p 1
          ((TauCeti.Manifold.cartanHadamardExpDiffeomorph I M p).symm x)) =
      fun x : M ↦
        TauCeti.Manifold.expJacobianDensity I M p 1
          (ι (ι.symm ((TauCeti.Manifold.cartanHadamardExpDiffeomorph I M p).symm x))) := by
    ext x
    rw [ι.apply_symm_apply]
  rw [hcomp]
  exact (continuous_expJacobianDensity_comp p ι).comp
    (ι.symm.continuous.comp (TauCeti.Manifold.cartanHadamardExpDiffeomorph I M p).symm.continuous)

private lemma expJacobianDensity_symm_exp_smul (p : M) (r : ℝ) (v : TangentSpace I p) :
    TauCeti.Manifold.expJacobianDensity I M p 1
        ((TauCeti.Manifold.cartanHadamardExpDiffeomorph I M p).symm
          (TauCeti.Manifold.riemannianExp I M p (r • v))) =
      TauCeti.Manifold.expJacobianDensity I M p r v := by
  have heq : (TauCeti.Manifold.cartanHadamardExpDiffeomorph I M p).symm
      (TauCeti.Manifold.riemannianExp I M p (r • v)) = r • v := by
    rw [← TauCeti.Manifold.coe_cartanHadamardExpDiffeomorph (I := I) (M := M) p]
    exact (TauCeti.Manifold.cartanHadamardExpDiffeomorph I M p).symm_apply_apply (r • v)
  rw [heq, ← TauCeti.Manifold.expJacobianDensity_mul, one_mul]

end Continuity

section Compactness

/-- Every closed metric ball `Metric.closedBall p R` in a Cartan--Hadamard manifold is compact. -/
theorem isCompact_closedBall_of_isCartanHadamard
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [TauCeti.Manifold.IsCartanHadamard I M] [IsRiemannianManifold I M]
    (p : M) (R : ℝ) :
    IsCompact (Metric.closedBall p R) := by
  let φ := TauCeti.Manifold.cartanHadamardExpDiffeomorph I M p
  have him : φ '' Metric.closedBall (0 : TangentSpace I p) R = Metric.closedBall p R := by
    ext x
    simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hfv : φ v = TauCeti.Manifold.riemannianExp I M p v := by
        simpa only [φ] using
          congrFun (TauCeti.Manifold.coe_cartanHadamardExpDiffeomorph (I := I) (M := M) p) v
      rw [hfv, dist_comm, TauCeti.Manifold.dist_riemannianExp_eq_norm_of_isCartanHadamard]
      exact hv
    · intro hx
      refine ⟨φ.symm x, ?_, φ.apply_symm_apply x⟩
      have hfx : TauCeti.Manifold.riemannianExp I M p (φ.symm x) = x := by
        simpa only [φ, ← TauCeti.Manifold.coe_cartanHadamardExpDiffeomorph (I := I) (M := M) p]
          using φ.apply_symm_apply x
      rw [← TauCeti.Manifold.dist_riemannianExp_eq_norm_of_isCartanHadamard (I := I) p (φ.symm x),
        hfx, dist_comm]
      exact hx
  rw [← him]
  exact (isCompact_closedBall (0 : TangentSpace I p) R).image φ.continuous

end Compactness

section PolarDecomposition

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [TauCeti.Manifold.IsCartanHadamard I M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- Canonical polar decomposition of the Riemannian volume `TauCeti.riemannianVolume I M` centered
at `p : M` on a Cartan--Hadamard manifold of dimension `1 ≤ Module.finrank ℝ E`. -/
noncomputable def cartanHadamardPolarDecomposition (hdim : 1 ≤ Module.finrank ℝ E) (p : M) :
    PolarDecomposition (TauCeti.riemannianVolume I M) p :=
  RadialPolarDecomposition.ofParam (TauCeti.riemannianVolume I M) (fun x ↦ dist x p)
    (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere
    (fun r (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) ↦
      TauCeti.Manifold.riemannianExp I M p
        (r • TauCeti.Manifold.tangentEquivEuclidean (I := I) p θ))
    (fun r (x : M) ↦ ENNReal.ofReal
      (TauCeti.Manifold.expJacobianDensity I M p 1
          ((TauCeti.Manifold.cartanHadamardExpDiffeomorph I M p).symm x) *
        r ^ (Module.finrank ℝ E - 1)))
    (continuous_id.dist continuous_const).measurable
    (fun _ ↦ dist_nonneg)
    (fun _ ↦ ((TauCeti.Manifold.contMDiff_riemannianExp_of_isCartanHadamard p).continuous.comp
      (continuous_const.smul
        ((TauCeti.Manifold.tangentEquivEuclidean (I := I) p).continuous.comp
          continuous_subtypeVal))).measurable)
    (fun {r} hr θ ↦ by
      rw [dist_comm, TauCeti.Manifold.dist_riemannianExp_eq_norm_of_isCartanHadamard, norm_smul,
        Real.norm_of_nonneg hr.le, (TauCeti.Manifold.tangentEquivEuclidean (I := I) p).norm_map,
        mem_sphere_zero_iff_norm.mp θ.property, mul_one])
    (fun _ ↦ ENNReal.continuous_ofReal.measurable.comp
      ((continuous_expJacobianDensity_symm p).measurable.mul_const _))
    (by
      rw [show {x : M | dist x p = 0} = {p} by ext x; simp,
        TauCeti.Manifold.riemannianVolume_singleton_eq_zero_of_isCartanHadamard hdim p])
    (fun {φ} hφ ↦ by
      let _ : Nontrivial (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
        Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
      have hF_cont : Continuous (fun z : ℝ ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 ↦
          TauCeti.Manifold.riemannianExp I M p
            (z.1 • TauCeti.Manifold.tangentEquivEuclidean (I := I) p z.2)) :=
        (TauCeti.Manifold.contMDiff_riemannianExp_of_isCartanHadamard p).continuous.comp
          (continuous_fst.smul
            ((TauCeti.Manifold.tangentEquivEuclidean (I := I) p).continuous.comp
              (continuous_subtypeVal.comp continuous_snd)))
      have hm : Measurable (fun z : ℝ ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 ↦
          φ (TauCeti.Manifold.riemannianExp I M p
              (z.1 • TauCeti.Manifold.tangentEquivEuclidean (I := I) p z.2)) *
            ENNReal.ofReal
              (TauCeti.Manifold.expJacobianDensity I M p 1
                  ((TauCeti.Manifold.cartanHadamardExpDiffeomorph I M p).symm
                    (TauCeti.Manifold.riemannianExp I M p
                      (z.1 • TauCeti.Manifold.tangentEquivEuclidean (I := I) p z.2))) *
                z.1 ^ (Module.finrank ℝ E - 1))) :=
        (hφ.comp hF_cont.measurable).mul
          (ENNReal.continuous_ofReal.measurable.comp
            (((continuous_expJacobianDensity_symm p).comp hF_cont).measurable.mul
              (continuous_fst.pow _).measurable))
      exact hm.lintegral_prod_right'.aemeasurable)
    (fun {φ} hφ ↦ by
      rw [TauCeti.Manifold.lintegral_riemannianVolume_eq_polar_Ioi_of_isCartanHadamard
        hdim p (TauCeti.Manifold.tangentEquivEuclidean (I := I) p) hφ]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ lintegral_congr fun θ ↦ ?_
      rw [expJacobianDensity_symm_exp_smul, mul_comm])
    (fun {R} _ ↦ by
      let φ : M → ℝ≥0∞ := (Metric.closedBall p R).indicator 1
      have hφ : Measurable φ := measurable_one.indicator Metric.isClosed_closedBall.measurableSet
      have hpol := TauCeti.Manifold.lintegral_riemannianVolume_eq_polar_Ioi_of_isCartanHadamard
        hdim p (TauCeti.Manifold.tangentEquivEuclidean (I := I) p) hφ
      rw [lintegral_indicator_one Metric.isClosed_closedBall.measurableSet] at hpol
      have hle :
          ∫⁻ r in Ioo (0 : ℝ) R,
            ∫⁻ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1,
              ENNReal.ofReal
                (TauCeti.Manifold.expJacobianDensity I M p 1
                    ((TauCeti.Manifold.cartanHadamardExpDiffeomorph I M p).symm
                      (TauCeti.Manifold.riemannianExp I M p
                        (r • TauCeti.Manifold.tangentEquivEuclidean (I := I) p θ))) *
                  r ^ (Module.finrank ℝ E - 1))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere ≤
          TauCeti.riemannianVolume I M (Metric.closedBall p R) := by
        rw [hpol]
        refine (setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun r hr ↦ ?_)).trans
          (lintegral_mono_set Ioo_subset_Ioi_self)
        refine lintegral_mono fun θ ↦ ?_
        have hdist : dist (TauCeti.Manifold.riemannianExp I M p
            (r • TauCeti.Manifold.tangentEquivEuclidean (I := I) p θ)) p = r := by
          rw [dist_comm, TauCeti.Manifold.dist_riemannianExp_eq_norm_of_isCartanHadamard,
            norm_smul, Real.norm_of_nonneg hr.1.le,
            (TauCeti.Manifold.tangentEquivEuclidean (I := I) p).norm_map,
            mem_sphere_zero_iff_norm.mp θ.property, mul_one]
        have hmem : TauCeti.Manifold.riemannianExp I M p
            (r • TauCeti.Manifold.tangentEquivEuclidean (I := I) p θ) ∈
            Metric.closedBall p R := by
          simpa [Metric.mem_closedBall, hdist] using hr.2.le
        dsimp only [φ]
        rw [indicator_of_mem hmem, Pi.one_apply, mul_one, expJacobianDensity_symm_exp_smul]
      exact hle.trans_lt (isCompact_closedBall_of_isCartanHadamard (I := I) p R).measure_lt_top)

/-- Radial weight of `cartanHadamardPolarDecomposition hdim p` at any positive radius `r > 0`. -/
theorem cartanHadamardPolarDecomposition_radialWeight (hdim : 1 ≤ Module.finrank ℝ E)
    (p : M) {r : ℝ} (hr : 0 < r) :
    (cartanHadamardPolarDecomposition (I := I) hdim p).radialWeight r =
      ∫⁻ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1,
        ENNReal.ofReal
          (TauCeti.Manifold.expJacobianDensity I M p r
              (TauCeti.Manifold.tangentEquivEuclidean (I := I) p θ) *
            r ^ (Module.finrank ℝ E - 1))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere := by
  dsimp only [cartanHadamardPolarDecomposition]
  erw [RadialPolarDecomposition.radialWeight_ofParam (hr := hr)]
  · exact lintegral_congr fun θ ↦ by rw [expJacobianDensity_symm_exp_smul]
  · exact fun _ ↦
      ((TauCeti.Manifold.contMDiff_riemannianExp_of_isCartanHadamard p).continuous.comp
        (continuous_const.smul
          ((TauCeti.Manifold.tangentEquivEuclidean (I := I) p).continuous.comp
            continuous_subtypeVal))).measurable
  · exact fun _ ↦ ENNReal.continuous_ofReal.measurable.comp
      ((continuous_expJacobianDensity_symm p).measurable.mul_const _)

/-- Strict positivity of the radial weight of `cartanHadamardPolarDecomposition hdim p` for
every positive radius `r > 0`. -/
theorem cartanHadamardPolarDecomposition_radialWeight_pos (hdim : 1 ≤ Module.finrank ℝ E)
    (p : M) {r : ℝ} (hr : 0 < r) :
    0 < (cartanHadamardPolarDecomposition (I := I) hdim p).radialWeight r := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let _ : Nontrivial F :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hsph_pos : 0 < (volume : Measure F).toSphere Set.univ := by
    rw [Measure.toSphere_apply_univ]
    exact ENNReal.mul_pos (Nat.cast_ne_zero.mpr (by rw [finrank_euclideanSpace_fin]; omega))
      (Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    |>.bot_lt
  have hr_pow : 0 < r ^ (Module.finrank ℝ E - 1) := pow_pos hr _
  have hle : (volume : Measure F).toSphere Set.univ *
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) ≤
      (cartanHadamardPolarDecomposition (I := I) hdim p).radialWeight r := by
    rw [cartanHadamardPolarDecomposition_radialWeight hdim p hr, mul_comm, ← lintegral_const]
    refine lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal ?_
    exact le_mul_of_one_le_left hr_pow.le
      (TauCeti.Manifold.one_le_expJacobianDensity_of_isCartanHadamard p r _)
  exact lt_of_lt_of_le
    (ENNReal.mul_pos hsph_pos.ne' (ENNReal.ofReal_pos.mpr hr_pow).ne') hle

/-- Exact evaluation of the radial weight of `cartanHadamardPolarDecomposition hdim p` on a
Cartan--Hadamard manifold of constant nonpositive sectional curvature `-b` (`b ≥ 0`). -/
theorem cartanHadamardPolarDecomposition_radialWeight_of_hasConstantSectionalCurvature
    (hdim : 1 ≤ Module.finrank ℝ E) {b : ℝ} (hb : 0 ≤ b)
    (hK : (CovariantDerivative.leviCivitaConnection I M).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) (-b))
    (p : M) {r : ℝ} (hr : 0 < r) :
    (cartanHadamardPolarDecomposition (I := I) hdim p).radialWeight r =
      (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere Set.univ *
        ENNReal.ofReal (TauCeti.Manifold.modelSine (-b) r ^ (Module.finrank ℝ E - 1)) := by
  rw [cartanHadamardPolarDecomposition_radialWeight hdim p hr]
  have hconst : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1,
      ENNReal.ofReal
          (TauCeti.Manifold.expJacobianDensity I M p r
              (TauCeti.Manifold.tangentEquivEuclidean (I := I) p θ) *
            r ^ (Module.finrank ℝ E - 1)) =
        ENNReal.ofReal (TauCeti.Manifold.modelSine (-b) r ^ (Module.finrank ℝ E - 1)) := by
    intro θ
    have hu : ‖TauCeti.Manifold.tangentEquivEuclidean (I := I) p θ‖ = 1 := by
      rw [(TauCeti.Manifold.tangentEquivEuclidean (I := I) p).norm_map,
        mem_sphere_zero_iff_norm.mp θ.property]
    have hrad := TauCeti.Manifold.radialAreaDensity_eq_modelSine_pow_of_hasSectionalCurvatureAt
      hdim hu hr
      (TauCeti.Manifold.expDomain_eq_univ_of_isCartanHadamard (I := I) p ▸ Set.mem_univ _)
      (fun hk ↦ absurd hk (by linarith)) (fun _ _ ↦ hK.hasSectionalCurvatureAt _)
    rw [TauCeti.Manifold.radialAreaDensity_eq_pow_mul_expJacobianDensity, mul_comm (r ^ _)] at hrad
    rw [hrad]
  simp_rw [hconst, lintegral_const, mul_comm]

end PolarDecomposition

end MeasureTheory
