module

public import PaperLib.Geometry.RobertsonWalker.Curvature
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import PaperLib.Geometry.Riemannian.CurvatureDecomposition
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Einstein
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Bounds
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.OperatorTrace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-!
# Four-Dimensional GRW Perfect-Fluid Characterization and Exponential FLRW Models

Characterization of four-dimensional generalized Robertson–Walker (GRW) spacetimes $U \times_f F$
whose Ricci tensor has the perfect-fluid form
$\mathrm{Ric}_{\bar{g}} = A\,\bar{g} + B\,\eta \otimes \eta$
along the unit timelike field $\partial_t$ ($\eta = \bar{g}(\cdot, \partial_t)$): on a connected
three-dimensional Riemannian fiber $(F, g_F)$, the perfect-fluid Ricci condition holds if and only
if $(F, g_F)$ is Einstein, which in dimension $3$ holds if and only if $(F, g_F)$ has constant
sectional curvature (making $U \times_f F$ a classical Robertson–Walker spacetime).

This module also constructs two canonical four-dimensional exponential Robertson–Walker models on
$\mathbb{R} \times_{e^t} F$: the flat-fiber de Sitter model ($F = \mathbb{R}^3$, Einstein with
$\mathrm{Ric} = 3\bar{g}$ and $R = 12$) and the spherical-fiber FLRW model ($F = S^3$, genuine
non-Einstein perfect fluid with $R = 12 + 6 e^{-2t}$).

## Main declarations

- `RobertsonWalker.grwWarpedMetric_ricciTensor_perfectFluid_of_ricciTensor_fiber`,
  `RobertsonWalker.grwWarpedMetric_perfectFluidRicci_iff_fiber_einstein`,
  `RobertsonWalker.fiber_einstein_iff_hasConstantSectionalCurvature_dim_three`,
  `RobertsonWalker.grwWarpedMetric_perfectFluidRicci_iff_hasConstantSectionalCurvature`.
- `RobertsonWalker.expScale`, `RobertsonWalker.contMDiff_expScale`,
  `RobertsonWalker.expScale_pos`, `RobertsonWalker.timeDeriv_expScale`.
- `RobertsonWalker.expFlatRWMetric`, `RobertsonWalker.expFlatRWUnitField`,
  `RobertsonWalker.isLorentzianMetric_expFlatRWMetric`,
  `RobertsonWalker.expFlatRWMetric_unitField_self`,
  `RobertsonWalker.expFlatRWUnitField_torseForming`,
  `RobertsonWalker.divVec_expFlatRWUnitField`,
  `RobertsonWalker.ricciTensor_expFlatRWMetric`,
  `RobertsonWalker.scalarCurvature_expFlatRWMetric`.
- `RobertsonWalker.expSphereRWMetric`, `RobertsonWalker.expSphereRWUnitField`,
  `RobertsonWalker.isLorentzianMetric_expSphereRWMetric`,
  `RobertsonWalker.expSphereRWMetric_unitField_self`,
  `RobertsonWalker.expSphereRWUnitField_torseForming`,
  `RobertsonWalker.divVec_expSphereRWUnitField`,
  `RobertsonWalker.ricciTensor_expSphereRWMetric`,
  `RobertsonWalker.scalarCurvature_expSphereRWMetric`,
  `RobertsonWalker.not_einstein_expSphereRWMetric`,
  `RobertsonWalker.nonempty_expSphereRW`.

## References

- B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 7 (Corollary 43) and
  Chapter 12 (Robertson–Walker spacetimes).
- J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, 2018, Chapter 7.
* Soumendu Roy, Santu Dey, Arindam Bhattacharyya, *Geometrical structure in a perfect fluid
  spacetime with conformal Ricci-Yamabe soliton*, arXiv:2105.11142 (2021) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Metric Module Set
  TauCeti.Manifold TopologicalSpace VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RobertsonWalker Topology

namespace RobertsonWalker

/-! ### 1. Bridge Between Packaged Smooth Riemannian Metrics and Riemannian-Bundle Connections -/

section RiemannianBridge

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F] [T2Space F]
  [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)]

omit [T2Space F] in
private lemma fiber_leviCivita_eq
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ (y : F) (v w : TangentSpace JF y), gF.inner y v w = inner ℝ v w)
    {Y : Π y : F, TangentSpace JF y} (hY : CMDiff ∞ (T% Y)) (y : F) :
    gF.toNondegenerateMetric.leviCivitaConnection Y y =
      CovariantDerivative.leviCivitaConnection JF F Y y := by
  have : IsContMDiffRiemannianBundle JF 1 EF (fun y : F ↦ TangentSpace JF y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by norm_num)
  ext v
  exact gF.toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
    (fun x a b ↦ by rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hgF])
    ((hY y).mdifferentiableAt (by simp)) v

private lemma fiber_curvatureTensor_eq
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ (y : F) (v w : TangentSpace JF y), gF.inner y v w = inner ℝ v w) (y : F) :
    gF.toNondegenerateMetric.leviCivitaConnection.curvatureTensor y =
      (CovariantDerivative.leviCivitaConnection JF F).curvatureTensor y :=
  CovariantDerivative.curvatureTensor_congr
    (cov := gF.toNondegenerateMetric.leviCivitaConnection)
    (cov' := CovariantDerivative.leviCivitaConnection JF F)
    (fun _ hσ z ↦ fiber_leviCivita_eq gF hgF hσ z) y

private lemma fiber_ricciTensor_eq
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ (y : F) (v w : TangentSpace JF y), gF.inner y v w = inner ℝ v w) (y : F) :
    gF.toNondegenerateMetric.leviCivitaConnection.ricciTensor y =
      (CovariantDerivative.leviCivitaConnection JF F).ricciTensor y := by
  ext u v
  rw [CovariantDerivative.ricciTensor_apply, CovariantDerivative.ricciTensor_apply,
    fiber_curvatureTensor_eq gF hgF y]

private lemma fiber_scalarCurvature_eq
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ (y : F) (v w : TangentSpace JF y), gF.inner y v w = inner ℝ v w) (y : F) :
    gF.toNondegenerateMetric.scalarCurvature
        gF.toNondegenerateMetric.leviCivitaConnection y =
      (CovariantDerivative.leviCivitaConnection JF F).scalarCurvature y := by
  classical
  let b := stdOrthonormalBasis ℝ (TangentSpace JF y)
  have hb : ∀ i j, (gF.toNondegenerateMetric y).toBilinForm (b.toBasis i) (b.toBasis j) =
      if i = j then (1 : ℝ) else 0 := fun i j ↦ by
    change gF.toNondegenerateMetric y (b.toBasis i) (b.toBasis j) = if i = j then (1 : ℝ) else 0
    rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hgF,
      OrthonormalBasis.coe_toBasis, orthonormal_iff_ite.mp b.orthonormal]
  rw [ContMDiffNondegenerateMetric.scalarCurvature_eq_sum_pseudoOrthonormal
      (g := gF.toNondegenerateMetric)
      (cov := gF.toNondegenerateMetric.leviCivitaConnection)
      y b.toBasis (fun _ ↦ (1 : ℝ)) (fun _ ↦ by norm_num) hb,
    CovariantDerivative.scalarCurvature_eq_sum _ y b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_mul, OrthonormalBasis.coe_toBasis, fiber_ricciTensor_eq gF hgF y]

omit [FiniteDimensional ℝ EF] [T2Space F] in
private lemma ofIsContMDiffRiemannianBundle_inner_eq (y : F) (v w : TangentSpace JF y) :
    (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := JF) (n := ∞) (F := EF) (V := fun z : F ↦ TangentSpace JF z)).inner y v w =
      inner ℝ v w := by
  rw [ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

end RiemannianBridge

/-! ### 2. Four-Dimensional GRW Perfect-Fluid Characterization -/

section PerfectFluidCharacterization

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]

private lemma grwWarpedMetric_apply_unitTimeField
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (p : U × F) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    grwWarpedMetric U f hf hf_pos gF p u (grwUnitTimeField (JF := JF) U F p) =
      -NormedSpace.fromTangentSpace p.1.val
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) := by
  rw [grwWarpedMetric_apply, tangentSpaceProdEquiv_grwUnitTimeField,
    fromTangentSpace_openRealUnitField]
  simp

variable [FiniteDimensional ℝ EF] [T2Space F]
  [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)]

private lemma grwWarpedMetric_ricciTensor_perfectFluid_of_inner
    (hdim : Module.finrank ℝ EF = 3)
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ (y : F) (u₂ v₂ : TangentSpace JF y), gF.inner y u₂ v₂ = inner ℝ u₂ v₂)
    (k : ℝ)
    (hF : ∀ (y : F) (u₂ v₂ : TangentSpace JF y),
      (CovariantDerivative.leviCivitaConnection JF F).ricciTensor y u₂ v₂ =
        (2 * k) * inner ℝ u₂ v₂)
    (p : U × F) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection.ricciTensor p u v =
      ((2 * k + f p.1 * timeDeriv U (timeDeriv U f) p.1 + 2 * (timeDeriv U f p.1) ^ 2) /
          (f p.1 ^ 2)) *
        grwWarpedMetric U f hf hf_pos gF p u v +
      ((2 * k + 2 * (timeDeriv U f p.1) ^ 2 - 2 * f p.1 * timeDeriv U (timeDeriv U f) p.1) /
          (f p.1 ^ 2)) *
        (grwWarpedMetric U f hf hf_pos gF p u (grwUnitTimeField (JF := JF) U F p) *
         grwWarpedMetric U f hf hf_pos gF p v (grwUnitTimeField (JF := JF) U F p)) := by
  have hf0 : f p.1 ≠ 0 := (hf_pos p.1).ne'
  rw [ricciTensor_grwWarpedMetric U f hf hf_pos gF p u v,
    fiber_ricciTensor_eq gF hgF p.2, hF p.2, hdim,
    grwWarpedMetric_apply, grwWarpedMetric_apply_unitTimeField,
    grwWarpedMetric_apply_unitTimeField, hgF]
  simp only [Nat.cast_ofNat]
  field_simp [hf0]
  ring

/-- **Explicit perfect-fluid Ricci formula on a 4D GRW spacetime**: if the 3-dimensional Riemannian
fiber `(F, gF)` satisfies $\mathrm{Ric}_F = (2k)\,g_F$, then the Ricci tensor of
$(U \times_f F, \bar{g})$ takes the perfect-fluid form
$$\mathrm{Ric}_{\bar{g}}(u, v) = A(t)\,\bar{g}(u, v) + B(t)\,\eta(u)\eta(v)$$
with $\eta(u) = \bar{g}(u, \partial_t)$,
$A(t) = (2k + f f'' + 2 (f')^2) / f^2$, and
$B(t) = (2k + 2 (f')^2 - 2 f f'') / f^2$. -/
theorem grwWarpedMetric_ricciTensor_perfectFluid_of_ricciTensor_fiber
    (hdim : Module.finrank ℝ EF = 3)
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (k : ℝ)
    (hF : ∀ (y : F) (u₂ v₂ : TangentSpace JF y),
      (CovariantDerivative.leviCivitaConnection JF F).ricciTensor y u₂ v₂ =
        (2 * k) * inner ℝ u₂ v₂)
    (p : U × F) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (grwWarpedMetric U f hf hf_pos
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle).leviCivitaConnection.ricciTensor
        p u v =
      ((2 * k + f p.1 * timeDeriv U (timeDeriv U f) p.1 + 2 * (timeDeriv U f p.1) ^ 2) /
          (f p.1 ^ 2)) *
        grwWarpedMetric U f hf hf_pos
          ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle p u v +
      ((2 * k + 2 * (timeDeriv U f p.1) ^ 2 - 2 * f p.1 * timeDeriv U (timeDeriv U f) p.1) /
          (f p.1 ^ 2)) *
        (grwWarpedMetric U f hf hf_pos
          ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle p u
            (grwUnitTimeField (JF := JF) U F p) *
         grwWarpedMetric U f hf hf_pos
          ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle p v
            (grwUnitTimeField (JF := JF) U F p)) :=
  grwWarpedMetric_ricciTensor_perfectFluid_of_inner hdim U f hf hf_pos
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (ofIsContMDiffRiemannianBundle_inner_eq (JF := JF)) k hF p u v

/-- **4D GRW perfect-fluid $\iff$ Einstein fiber**: on a 4-dimensional GRW spacetime $U \times_f F$
with nonempty open base $U \subseteq \mathbb{R}$ and connected 3-dimensional Hausdorff Riemannian
fiber $F$, the Ricci tensor has the perfect-fluid form
$\mathrm{Ric}_{\bar{g}} = A\bar{g} + B\,\eta \otimes \eta$ for some scalar functions
$A, B \colon U \times F \to \mathbb{R}$ if and only if $(F, g_F)$ is Einstein with a global
constant $c \in \mathbb{R}$. -/
theorem grwWarpedMetric_perfectFluidRicci_iff_fiber_einstein
    (U : Opens ℝ) [Nonempty U] [PreconnectedSpace F] (hdim : Module.finrank ℝ EF = 3)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t) :
    (∃ A B : U × F → ℝ, ∀ (p : U × F) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p),
      (grwWarpedMetric U f hf hf_pos
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle).leviCivitaConnection.ricciTensor
          p u v =
        A p * grwWarpedMetric U f hf hf_pos
          ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle p u v +
        B p * (grwWarpedMetric U f hf hf_pos
          ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle p u
            (grwUnitTimeField (JF := JF) U F p) *
          grwWarpedMetric U f hf hf_pos
            ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle p v
              (grwUnitTimeField (JF := JF) U F p))) ↔
    ∃ c : ℝ, ∀ (y : F) (u₂ v₂ : TangentSpace JF y),
      (CovariantDerivative.leviCivitaConnection JF F).ricciTensor y u₂ v₂ =
        c * inner ℝ u₂ v₂ := by
  let gF := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := JF) (n := ∞) (F := EF) (V := fun y : F ↦ TangentSpace JF y)
  have hinner : ∀ (y : F) (u₂ v₂ : TangentSpace JF y), gF.inner y u₂ v₂ = inner ℝ u₂ v₂ :=
    ofIsContMDiffRiemannianBundle_inner_eq (JF := JF)
  refine ⟨fun ⟨A, B, hAB⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rcases isEmpty_or_nonempty F with hF_empty | ⟨⟨y₀⟩⟩
    · exact ⟨0, fun y ↦ IsEmpty.elim hF_empty y⟩
    · obtain ⟨t₀⟩ := ‹Nonempty U›
      let a : F → ℝ := fun y ↦
        A (t₀, y) * f t₀ ^ 2 -
          (f t₀ * timeDeriv U (timeDeriv U f) t₀ + 2 * (timeDeriv U f t₀) ^ 2)
      have ha_apply : ∀ (y : F) (u₂ v₂ : TangentSpace JF y),
          (CovariantDerivative.leviCivitaConnection JF F).ricciTensor y u₂ v₂ =
            a y * inner ℝ u₂ v₂ := by
        intro y u₂ v₂
        have h := hAB (t₀, y) ((tangentSpaceProdEquiv (t₀, y)).symm (0, u₂))
          ((tangentSpaceProdEquiv (t₀, y)).symm (0, v₂))
        rw [ricciTensor_grwWarpedMetric U f hf hf_pos gF (t₀, y),
          fiber_ricciTensor_eq gF hinner y, hdim, grwWarpedMetric_apply,
          grwWarpedMetric_apply_unitTimeField, grwWarpedMetric_apply_unitTimeField, hinner] at h
        simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, mul_zero, neg_zero, zero_add,
          Nat.cast_ofNat] at h
        dsimp only [a]
        linarith
      have ha : ∀ y : F, (CovariantDerivative.leviCivitaConnection JF F).ricciTensor y =
          a y • innerₗ (TangentSpace JF y) := fun y ↦ by
        ext u₂ v₂
        exact ha_apply y u₂ v₂
      refine ⟨a y₀, fun y u₂ v₂ ↦ ?_⟩
      have hconst : a y = a y₀ :=
        CovariantDerivative.eq_of_ricciTensor_eq_smul_inner
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection JF)
          (CovariantDerivative.torsion_leviCivitaConnection_eq_zero JF) (by omega) ha y y₀
      rw [← hconst]
      exact ha_apply y u₂ v₂
  · refine ⟨fun p ↦ (c + f p.1 * timeDeriv U (timeDeriv U f) p.1 +
        2 * (timeDeriv U f p.1) ^ 2) / (f p.1 ^ 2),
      fun p ↦ (c + 2 * (timeDeriv U f p.1) ^ 2 -
        2 * f p.1 * timeDeriv U (timeDeriv U f) p.1) / (f p.1 ^ 2),
      fun p u v ↦ ?_⟩
    have hF : ∀ (y : F) (u₂ v₂ : TangentSpace JF y),
        (CovariantDerivative.leviCivitaConnection JF F).ricciTensor y u₂ v₂ =
          (2 * (c / 2)) * inner ℝ u₂ v₂ := fun y u₂ v₂ ↦ by
      rw [mul_div_cancel₀ _ two_ne_zero]; exact hc y u₂ v₂
    have hres := grwWarpedMetric_ricciTensor_perfectFluid_of_ricciTensor_fiber hdim U f hf hf_pos
      (c / 2) hF p u v
    rwa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] at hres

/-- **Dimension-3 Einstein $\iff$ constant sectional curvature**: a smooth 3-dimensional Hausdorff
Riemannian manifold $(F, g_F)$ satisfies $\mathrm{Ric}_F = c\,g_F$ for a global constant
$c \in \mathbb{R}$ if and only if it has constant sectional curvature $k \in \mathbb{R}$
(with $c = 2k$). -/
theorem fiber_einstein_iff_hasConstantSectionalCurvature_dim_three
    (hdim : Module.finrank ℝ EF = 3) :
    (∃ c : ℝ, ∀ (y : F) (u₂ v₂ : TangentSpace JF y),
      (CovariantDerivative.leviCivitaConnection JF F).ricciTensor y u₂ v₂ =
        c * inner ℝ u₂ v₂) ↔
    ∃ k : ℝ, (CovariantDerivative.leviCivitaConnection JF F).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection JF) k := by
  have : IsContMDiffRiemannianBundle JF 2 EF (fun y : F ↦ TangentSpace JF y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by norm_num)
  let cov := CovariantDerivative.leviCivitaConnection JF F
  have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection JF (M := F)
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero JF (M := F)
  have hdim_y (y : F) : Module.finrank ℝ (TangentSpace JF y) = 3 := hdim
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c / 2, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨2 * k, fun y u₂ v₂ ↦ ?_⟩⟩
  · rw [CovariantDerivative.hasConstantSectionalCurvature_iff]
    intro y
    have hric : cov.ricciTensor y = c • innerₗ (TangentSpace JF y) := by
      ext u₂ v₂; exact hc y u₂ v₂
    have hscal : cov.scalarCurvature y = 3 * c := by
      rw [cov.scalarCurvature_eq_of_ricciTensor_eq_smul_inner y c hric, hdim_y y]
      norm_num
    have hk_eq : c / 2 = cov.scalarCurvature y /
        ((Module.finrank ℝ (TangentSpace JF y) : ℝ) *
          ((Module.finrank ℝ (TangentSpace JF y) : ℝ) - 1)) := by
      rw [hscal, hdim_y y]; ring
    rw [hk_eq, cov.hasSectionalCurvatureAt_iff_weylTensor_eq_zero_and_isEinsteinAt hmc ht y
      (by rw [hdim_y y])]
    exact ⟨CovariantDerivative.IsMetricCompatible.weylTensor_eq_zero_of_finrank_eq_three cov hmc y
        (hdim_y y),
      (cov.isEinsteinAt_iff_exists_ricciTensor_eq_smul y (by rw [hdim_y y]; omega)).mpr ⟨c, hric⟩⟩
  · have hric := (hk.hasSectionalCurvatureAt y).ricciTensor_eq ht
    have h := congr($hric u₂ v₂)
    simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul, hdim_y y] at h
    rw [h]
    ring

/-- **4D GRW perfect-fluid $\iff$ Robertson–Walker spacetime**: on a 4-dimensional GRW spacetime
$U \times_f F$ with nonempty open base $U \subseteq \mathbb{R}$ and connected 3-dimensional
Hausdorff Riemannian fiber $(F, g_F)$, the Ricci tensor has the perfect-fluid form along
$\partial_t$ if and only if $(F, g_F)$ has constant sectional curvature. -/
theorem grwWarpedMetric_perfectFluidRicci_iff_hasConstantSectionalCurvature
    (U : Opens ℝ) [Nonempty U] [PreconnectedSpace F] (hdim : Module.finrank ℝ EF = 3)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t) :
    (∃ A B : U × F → ℝ, ∀ (p : U × F) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p),
      (grwWarpedMetric U f hf hf_pos
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle).leviCivitaConnection.ricciTensor
          p u v =
        A p * grwWarpedMetric U f hf hf_pos
          ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle p u v +
        B p * (grwWarpedMetric U f hf hf_pos
          ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle p u
            (grwUnitTimeField (JF := JF) U F p) *
          grwWarpedMetric U f hf hf_pos
            ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle p v
              (grwUnitTimeField (JF := JF) U F p))) ↔
    ∃ k : ℝ, (CovariantDerivative.leviCivitaConnection JF F).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection JF) k :=
  (grwWarpedMetric_perfectFluidRicci_iff_fiber_einstein U hdim f hf hf_pos).trans
    (fiber_einstein_iff_hasConstantSectionalCurvature_dim_three (JF := JF) (F := F) hdim)

end PerfectFluidCharacterization

/-! ### 3. Exponential Warping Function `expScale` -/

section ExpScale

/-- Exponential scale factor $f(t) = e^t$ on the full open line `(⊤ : Opens ℝ)`. -/
def expScale (t : (⊤ : Opens ℝ)) : ℝ := Real.exp t.val

/-- Propositional unfolding of `expScale`. -/
theorem expScale_def : expScale = fun t : (⊤ : Opens ℝ) ↦ Real.exp t.val := by
  funext t; rw [expScale]

/-- Pointwise evaluation of `expScale`. -/
@[simp, grind =]
theorem expScale_apply (t : (⊤ : Opens ℝ)) : expScale t = Real.exp t.val := by
  rw [expScale]

/-- Smoothness (`C^∞`) of the exponential scale factor `expScale`. -/
theorem contMDiff_expScale : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ expScale :=
  Real.contDiff_exp.contMDiff.comp contMDiff_subtypeVal

/-- Strict positivity of the exponential scale factor `expScale`. -/
theorem expScale_pos (t : (⊤ : Opens ℝ)) : 0 < expScale t := Real.exp_pos t.val

/-- The intrinsic time derivative of `expScale` equals `expScale`. -/
@[simp, grind =]
theorem timeDeriv_expScale (t : (⊤ : Opens ℝ)) :
    timeDeriv (⊤ : Opens ℝ) expScale t = expScale t := by
  rw [expScale_def]
  change timeDeriv (⊤ : Opens ℝ) (Real.exp ∘ Subtype.val) t = Real.exp t.val
  rw [timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) Real.differentiableAt_exp, Real.deriv_exp]

end ExpScale

/-! ### 4. Flat-Fiber Exponential 4D Robertson–Walker (de Sitter) Model -/

section ExpFlatModel

/-- Four-dimensional flat-fiber exponential Robertson–Walker (de Sitter) spacetime metric
$\bar{g} = -dt^2 + e^{2t}\,g_{\mathbb{R}^3}$ on `(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)`. -/
def expFlatRWMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :=
  grwWarpedMetric (⊤ : Opens ℝ) expScale contMDiff_expScale expScale_pos
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top)

/-- Propositional unfolding of `expFlatRWMetric`. -/
theorem expFlatRWMetric_def :
    expFlatRWMetric =
      grwWarpedMetric (⊤ : Opens ℝ) expScale contMDiff_expScale expScale_pos
        ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top) := by
  rw [expFlatRWMetric]

/-- Unit timelike vector field $\partial_t$ on the flat-fiber exponential RW model. -/
def expFlatRWUnitField :
    Π p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3),
      TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p :=
  grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3))

/-- Propositional unfolding of `expFlatRWUnitField`. -/
theorem expFlatRWUnitField_def :
    expFlatRWUnitField =
      grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 3)) := by
  rw [expFlatRWUnitField]

/-- Smoothness (`C^∞`) of `expFlatRWUnitField`. -/
theorem contMDiff_expFlatRWUnitField :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).tangent ∞
      (fun p ↦ (⟨p, expFlatRWUnitField p⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)))) :=
  contMDiff_grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (F := EuclideanSpace ℝ (Fin 3)) (⊤ : Opens ℝ)

/-- `expFlatRWMetric` is a smooth 4-dimensional Lorentzian metric (spatial dimension `3`). -/
theorem isLorentzianMetric_expFlatRWMetric : IsLorentzianMetric 3 expFlatRWMetric := by
  have h := isLorentzianMetric_grwWarpedMetric (⊤ : Opens ℝ) expScale contMDiff_expScale
    expScale_pos ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top)
  rwa [finrank_euclideanSpace_fin] at h

/-- `expFlatRWUnitField` is a unit timelike field: $\bar{g}(\partial_t, \partial_t) = -1$. -/
theorem expFlatRWMetric_unitField_self (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    expFlatRWMetric p (expFlatRWUnitField p) (expFlatRWUnitField p) = -1 :=
  grwWarpedMetric_grwUnitTimeField_self (⊤ : Opens ℝ) expScale contMDiff_expScale expScale_pos _ p

/-- Torse-forming equation $\nabla_u \partial_t = u + \bar{g}(u, \partial_t)\,\partial_t$ on the
flat-fiber exponential RW model. -/
theorem expFlatRWUnitField_torseForming (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3))
    (u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p) :
    expFlatRWMetric.leviCivitaConnection expFlatRWUnitField p u =
      u + expFlatRWMetric p u (expFlatRWUnitField p) • expFlatRWUnitField p :=
  grwUnitTimeField_torseForming_of_timeDeriv_eq (⊤ : Opens ℝ) expScale contMDiff_expScale
    expScale_pos _ timeDeriv_expScale p u

/-- Divergence $\mathrm{div}_{\bar{g}}(\partial_t) = 3$ on the flat-fiber exponential RW model. -/
theorem divVec_expFlatRWUnitField (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    divVec expFlatRWMetric.leviCivitaConnection expFlatRWUnitField p = 3 := by
  rw [expFlatRWMetric_def, expFlatRWUnitField_def, divVec_grwUnitTimeField,
    finrank_euclideanSpace_fin, timeDeriv_expScale, div_self (expScale_pos p.1).ne']
  norm_num

/-- **Einstein Ricci tensor of the flat-fiber exponential RW (de Sitter) model**:
$\mathrm{Ric}_{\bar{g}}(u, v) = 3\,\bar{g}(u, v)$. -/
theorem ricciTensor_expFlatRWMetric (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p) :
    expFlatRWMetric.leviCivitaConnection.ricciTensor p u v = 3 * expFlatRWMetric p u v := by
  have hinner : ∀ (y : EuclideanSpace ℝ (Fin 3))
      (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y),
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE (m := ∞)
        le_top).inner y v w = inner ℝ v w := fun y v w ↦ by
    rw [ContMDiffRiemannianMetric.ofLE_inner]; rfl
  have hF : ∀ (y : EuclideanSpace ℝ (Fin 3))
      (u₂ v₂ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y),
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).ricciTensor y u₂ v₂ = (2 * (0 : ℝ)) * inner ℝ u₂ v₂ := by
    intro y u₂ v₂
    rw [TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space]
    simp
  have h := grwWarpedMetric_ricciTensor_perfectFluid_of_inner
    (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (F := EuclideanSpace ℝ (Fin 3))
    finrank_euclideanSpace_fin (⊤ : Opens ℝ) expScale contMDiff_expScale expScale_pos
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE le_top) hinner 0 hF p u v
  rw [expFlatRWMetric_def, h,
    show timeDeriv (⊤ : Opens ℝ) expScale = expScale from funext timeDeriv_expScale,
    timeDeriv_expScale]
  have hf0 : expScale p.1 ≠ 0 := (expScale_pos p.1).ne'
  have hA : (2 * 0 + expScale p.1 * expScale p.1 + 2 * expScale p.1 ^ 2) / expScale p.1 ^ 2 =
      3 := by
    field_simp [hf0]
    ring
  have hB : (2 * 0 + 2 * expScale p.1 ^ 2 - 2 * expScale p.1 * expScale p.1) /
      expScale p.1 ^ 2 = 0 := by
    field_simp [hf0]
    ring
  rw [hA, hB, zero_mul, add_zero]

/-- Constant scalar curvature $R_{\bar{g}} = 12$ on the flat-fiber exponential RW model. -/
theorem scalarCurvature_expFlatRWMetric (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    expFlatRWMetric.scalarCurvature expFlatRWMetric.leviCivitaConnection p = 12 := by
  have hinner : ∀ (y : EuclideanSpace ℝ (Fin 3))
      (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y),
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE (m := ∞)
        le_top).inner y v w = inner ℝ v w := fun y v w ↦ by
    rw [ContMDiffRiemannianMetric.ofLE_inner]; rfl
  rw [expFlatRWMetric_def, scalarCurvature_grwWarpedMetric,
    fiber_scalarCurvature_eq _ hinner p.2,
    TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space,
    finrank_euclideanSpace_fin,
    show timeDeriv (⊤ : Opens ℝ) expScale = expScale from funext timeDeriv_expScale,
    timeDeriv_expScale]
  have hf0 : expScale p.1 ≠ 0 := (expScale_pos p.1).ne'
  field_simp [hf0]
  ring

end ExpFlatModel

/-! ### 5. Spherical-Fiber Exponential 4D FLRW Model (Non-Einstein Perfect Fluid) -/

section ExpSphereModel

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Four-dimensional spherical-fiber exponential FLRW spacetime metric
$\bar{g} = -dt^2 + e^{2t}\,g_{S^3}$ on
`(⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1`. -/
def expSphereRWMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
      (M := (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  grwWarpedMetric (⊤ : Opens ℝ) expScale contMDiff_expScale expScale_pos
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle

/-- Propositional unfolding of `expSphereRWMetric`. -/
theorem expSphereRWMetric_def :
    expSphereRWMetric =
      grwWarpedMetric (⊤ : Opens ℝ) expScale contMDiff_expScale expScale_pos
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle := by
  rw [expSphereRWMetric]

/-- Unit timelike vector field $\partial_t$ on the spherical-fiber exponential FLRW model. -/
def expSphereRWUnitField :
    Π p : (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p :=
  grwUnitTimeField (JF := 𝓡 3) (⊤ : Opens ℝ) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- Propositional unfolding of `expSphereRWUnitField`. -/
theorem expSphereRWUnitField_def :
    expSphereRWUnitField =
      grwUnitTimeField (JF := 𝓡 3) (⊤ : Opens ℝ)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rw [expSphereRWUnitField]

/-- Smoothness (`C^∞`) of `expSphereRWUnitField`. -/
theorem contMDiff_expSphereRWUnitField :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent ∞
      (fun p ↦ (⟨p, expSphereRWUnitField p⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 3))
          ((⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
  contMDiff_grwUnitTimeField (JF := 𝓡 3)
    (F := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (⊤ : Opens ℝ)

/-- Nonemptiness of the spherical-fiber exponential FLRW spacetime manifold. -/
theorem nonempty_expSphereRW :
    Nonempty ((⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  let x₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.equiv (Fin 4) ℝ |>.symm ![1, 0, 0, 0]
  have hx₀ : x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
    simp [x₀, Fin.sum_univ_four]
  exact ⟨(⟨0, trivial⟩, ⟨x₀, hx₀⟩)⟩

/-- `expSphereRWMetric` is a smooth 4-dimensional Lorentzian metric (spatial dimension `3`). -/
theorem isLorentzianMetric_expSphereRWMetric : IsLorentzianMetric 3 expSphereRWMetric := by
  have h := isLorentzianMetric_grwWarpedMetric (⊤ : Opens ℝ) expScale contMDiff_expScale
    expScale_pos
    (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := 𝓡 3) (n := ∞) (F := EuclideanSpace ℝ (Fin 3))
      (V := fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) y))
  rwa [finrank_euclideanSpace_fin] at h

/-- `expSphereRWUnitField` is a unit timelike field: $\bar{g}(\partial_t, \partial_t) = -1$. -/
theorem expSphereRWMetric_unitField_self
    (p : (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    expSphereRWMetric p (expSphereRWUnitField p) (expSphereRWUnitField p) = -1 :=
  grwWarpedMetric_grwUnitTimeField_self (⊤ : Opens ℝ) expScale contMDiff_expScale expScale_pos _ p

/-- Torse-forming equation $\nabla_u \partial_t = u + \bar{g}(u, \partial_t)\,\partial_t$ on the
spherical-fiber exponential FLRW model. -/
theorem expSphereRWUnitField_torseForming
    (p : (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    expSphereRWMetric.leviCivitaConnection expSphereRWUnitField p u =
      u + expSphereRWMetric p u (expSphereRWUnitField p) • expSphereRWUnitField p :=
  grwUnitTimeField_torseForming_of_timeDeriv_eq (⊤ : Opens ℝ) expScale contMDiff_expScale
    expScale_pos _ timeDeriv_expScale p u

/-- Divergence $\mathrm{div}_{\bar{g}}(\partial_t) = 3$ on the spherical-fiber exponential FLRW
model. -/
theorem divVec_expSphereRWUnitField
    (p : (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    divVec expSphereRWMetric.leviCivitaConnection expSphereRWUnitField p = 3 := by
  rw [expSphereRWMetric_def, expSphereRWUnitField_def, divVec_grwUnitTimeField,
    finrank_euclideanSpace_fin, timeDeriv_expScale, div_self (expScale_pos p.1).ne']
  norm_num

private lemma inv_exp_sq_eq (t : ℝ) : (Real.exp t ^ 2)⁻¹ = Real.exp (-2 * t) := by
  rw [← Real.exp_natCast_mul, ← Real.exp_neg]
  congr 1
  ring

/-- **Perfect-fluid Ricci tensor of the spherical-fiber exponential FLRW model**:
$$\mathrm{Ric}_{\bar{g}}(u, v) = (3 + 2 e^{-2t})\,\bar{g}(u, v)
  + (2 e^{-2t})\,\bar{g}(u, \partial_t)\,\bar{g}(v, \partial_t).$$ -/
theorem ricciTensor_expSphereRWMetric
    (p : (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    expSphereRWMetric.leviCivitaConnection.ricciTensor p u v =
      (3 + 2 * Real.exp (-2 * p.1.val)) * expSphereRWMetric p u v +
        (2 * Real.exp (-2 * p.1.val)) *
          (expSphereRWMetric p u (expSphereRWUnitField p) *
            expSphereRWMetric p v (expSphereRWUnitField p)) := by
  have hF : ∀ (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (u₂ v₂ : TangentSpace (𝓡 3) y),
      (CovariantDerivative.leviCivitaConnection (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).ricciTensor y u₂ v₂ =
        (2 * (1 : ℝ)) * inner ℝ u₂ v₂ := fun y u₂ v₂ ↦ by
    rw [TauCeti.ricciTensor_sphere]
    congr 1
    norm_num
  have h := grwWarpedMetric_ricciTensor_perfectFluid_of_ricciTensor_fiber
    (JF := 𝓡 3) (F := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    finrank_euclideanSpace_fin (⊤ : Opens ℝ) expScale contMDiff_expScale expScale_pos 1 hF p u v
  have htd : timeDeriv (⊤ : Opens ℝ) expScale = expScale := funext timeDeriv_expScale
  have hs0 : Real.exp p.1.val ≠ 0 := (Real.exp_pos p.1.val).ne'
  have hA : (2 * 1 + expScale p.1 * timeDeriv ⊤ (timeDeriv ⊤ expScale) p.1 +
        2 * timeDeriv ⊤ expScale p.1 ^ 2) / expScale p.1 ^ 2 =
      3 + 2 * Real.exp (-2 * p.1.val) := by
    rw [htd, timeDeriv_expScale, expScale_apply, ← inv_exp_sq_eq]
    field_simp [hs0]
    ring
  have hB : (2 * 1 + 2 * timeDeriv ⊤ expScale p.1 ^ 2 -
        2 * expScale p.1 * timeDeriv ⊤ (timeDeriv ⊤ expScale) p.1) / expScale p.1 ^ 2 =
      2 * Real.exp (-2 * p.1.val) := by
    rw [htd, timeDeriv_expScale, expScale_apply, ← inv_exp_sq_eq]
    field_simp [hs0]
    ring
  rw [expSphereRWMetric_def, expSphereRWUnitField_def, h, hA, hB]

/-- **Time-dependent scalar curvature of the spherical-fiber exponential FLRW model**:
$R_{\bar{g}}(t, y) = 12 + 6 e^{-2t}$. -/
theorem scalarCurvature_expSphereRWMetric
    (p : (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    expSphereRWMetric.scalarCurvature expSphereRWMetric.leviCivitaConnection p =
      12 + 6 * Real.exp (-2 * p.1.val) := by
  rw [expSphereRWMetric_def, scalarCurvature_grwWarpedMetric,
    fiber_scalarCurvature_eq _ (ofIsContMDiffRiemannianBundle_inner_eq (JF := 𝓡 3)) p.2,
    TauCeti.scalarCurvature_sphere, finrank_euclideanSpace_fin,
    show timeDeriv (⊤ : Opens ℝ) expScale = expScale from funext timeDeriv_expScale,
    timeDeriv_expScale, expScale_apply, ← inv_exp_sq_eq]
  have hexp0 : Real.exp p.1.val ≠ 0 := (Real.exp_pos p.1.val).ne'
  field_simp [hexp0]
  ring

/-- The spherical-fiber exponential FLRW spacetime is not Einstein: there is no scalar function
$\theta$ satisfying $\mathrm{Ric}_{\bar{g}} = \theta\,\bar{g}$. -/
theorem not_einstein_expSphereRWMetric :
    ¬ ∃ θ : (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ,
      ∀ (p : (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p),
        expSphereRWMetric.leviCivitaConnection.ricciTensor p u v =
          θ p * expSphereRWMetric p u v := by
  rintro ⟨θ, hθ⟩
  obtain ⟨p⟩ := nonempty_expSphereRW
  have hξ := hθ p (expSphereRWUnitField p) (expSphereRWUnitField p)
  rw [ricciTensor_expSphereRWMetric, expSphereRWMetric_unitField_self] at hξ
  have hθp : θ p = 3 := by linarith
  have hnt : Nontrivial (TangentSpace (𝓡 3) p.2) :=
    Module.finrank_pos_iff.mp
      (show 0 < Module.finrank ℝ (TangentSpace (𝓡 3) p.2) by
        rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]; norm_num)
  obtain ⟨w₂, hw₂⟩ := exists_ne (0 : TangentSpace (𝓡 3) p.2)
  let w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p := (tangentSpaceProdEquiv p).symm (0, w₂)
  have hw_orth : expSphereRWMetric p w (expSphereRWUnitField p) = 0 := by
    rw [expSphereRWMetric_def, expSphereRWUnitField_def, grwWarpedMetric_apply_unitTimeField,
      ContinuousLinearEquiv.apply_symm_apply, map_zero, map_zero, neg_zero]
  have hw_pos : 0 < expSphereRWMetric p w w := by
    rw [expSphereRWMetric_def, grwWarpedMetric_apply]
    simp only [w, ContinuousLinearEquiv.apply_symm_apply, map_zero, mul_zero, neg_zero, zero_add]
    exact mul_pos (sq_pos_of_pos (expScale_pos p.1))
      ((ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := 𝓡 3) (n := ∞) (F := EuclideanSpace ℝ (Fin 3))
        (V := fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
          TangentSpace (𝓡 3) y)).pos p.2 w₂ hw₂)
  have hw := hθ p w w
  rw [ricciTensor_expSphereRWMetric, hw_orth, hθp] at hw
  have hzero : 2 * Real.exp (-2 * p.1.val) * expSphereRWMetric p w w = 0 := by linarith
  exact (mul_pos (mul_pos two_pos (Real.exp_pos _)) hw_pos).ne' hzero

end ExpSphereModel

end RobertsonWalker
