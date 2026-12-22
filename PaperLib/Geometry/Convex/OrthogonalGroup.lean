module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.NumberTheory.Real.Irrational

/-!
# Orthogonal Subgroups, Group Invariance, Irreducible Decompositions, and Haar Averaging

This module provides reusable Layer 3 infrastructure for subgroups
$G \le O(E) = (E \simeq_{\ell i} E)$ acting on real normed and inner product spaces $E$:

- **Operator-norm topology, compactness, and Borel structure on $O(E)$**: scoped instances
  (`Convex.instTopologicalSpaceLinearIsometryEquiv`, `Convex.instT2SpaceLinearIsometryEquiv`,
  `Convex.instIsTopologicalGroupLinearIsometryEquiv`,
  `Convex.instSecondCountableTopologyLinearIsometryEquiv`,
  `Convex.instSecondCountableTopologySubgroupOrthogonal`,
  `Convex.instCompactSpaceLinearIsometryEquiv`,
  `Convex.instMeasurableSpaceLinearIsometryEquiv`, `Convex.instBorelSpaceLinearIsometryEquiv`),
  joint continuity of the linear and unit-sphere actions (`Convex.toHomeomorphSphere`), closed
  orthogonal subgroups (`Convex.IsClosedOrthogonalSubgroup`), and the orbit-closure identity
  $\overline{G x} = \overline{G} x$ (`Convex.closure_orbit_eq_topologicalClosure_orbit`).
- **Group invariance, irreducibility, and centroids**: $G$-invariance of sets
  (`Convex.IsGroupInvariantSet`), ambient functions (`Convex.IsGroupInvariantFun`), unit-sphere
  functions (`Convex.IsGroupInvariantSphereFun`), and spherical Borel measures
  (`Convex.IsGroupInvariantMeasure`, including `volume.toSphere` and invariance under
  `G.topologicalClosure`), fixed-point-freeness (`Convex.HasNoNonzeroFixedPoint`), irreducibility
  (`Convex.IsIrreducibleSubgroup`), orthogonal complement invariance
  (`Submodule.orthogonal_invariant_of_invariant`), finite orthogonal irreducible decompositions
  (`Convex.exists_orthogonal_decomposition_isIrreducible`), and equivariance and interiority of the
  centroid (`Convex.centroid`, `Convex.centroid_mem_interior`,
  `Convex.IsGroupInvariantSet.zero_mem_interior_of_hasNoNonzeroFixedPoint`).
- **Haar probability measure and measure characterization**: normalized bi-invariant Borel Haar
  probability measures on closed subgroups $G \le O(E)$
  (`Convex.IsClosedOrthogonalSubgroup.haarMeasure`), Haar averaging of continuous sphere functions
  (`Convex.IsClosedOrthogonalSubgroup.averageSphereFun`), and the characterization of equality of
  $G$-invariant finite Borel measures on the unit sphere via $G$-invariant continuous test functions
  (`Convex.IsClosedOrthogonalSubgroup.measure_eq_iff_forall_isGroupInvariantSphereFun`).

## Main declarations

- `Convex.instTopologicalSpaceLinearIsometryEquiv`, `Convex.instT2SpaceLinearIsometryEquiv`,
  `Convex.instIsTopologicalGroupLinearIsometryEquiv`,
  `Convex.instSecondCountableTopologyLinearIsometryEquiv`,
  `Convex.instSecondCountableTopologySubgroupOrthogonal`,
  `Convex.instCompactSpaceLinearIsometryEquiv`, `Convex.instMeasurableSpaceLinearIsometryEquiv`,
  `Convex.instBorelSpaceLinearIsometryEquiv`
- `Convex.toHomeomorphSphere`, `Convex.continuous_linearIsometryEquiv_apply_prod`,
  `Convex.continuous_toHomeomorphSphere_prod`
- `Convex.IsClosedOrthogonalSubgroup`, `Convex.isClosedOrthogonalSubgroup_top`,
  `Convex.isClosedOrthogonalSubgroup_bot`, `Convex.isClosedOrthogonalSubgroup_of_finite`,
  `Convex.IsClosedOrthogonalSubgroup.compactSpace`,
  `Convex.isClosedOrthogonalSubgroup_topologicalClosure`,
  `Convex.closure_orbit_eq_topologicalClosure_orbit`
- `Convex.IsGroupInvariantSet`, `Convex.IsGroupInvariantFun`,
  `Convex.IsGroupInvariantSphereFun`, `Convex.IsGroupInvariantMeasure`,
  `Convex.toSphere_volume_isGroupInvariantMeasure`,
  `Convex.IsGroupInvariantSet.topologicalClosure_of_isClosed`,
  `Convex.IsGroupInvariantMeasure.topologicalClosure`
- `Convex.HasNoNonzeroFixedPoint`, `Convex.IsIrreducibleSubgroup`,
  `Submodule.orthogonal_invariant_of_invariant`, `Convex.IsGroupInvariantSubmodule`,
  `Convex.IsIrreducibleInvariantSubmodule`,
  `Convex.exists_orthogonal_decomposition_isIrreducible`,
  `Convex.isIrreducibleSubgroup_iff_forall_decomposition_eq_one`
- `Convex.centroid`, `Convex.centroid_image_linearIsometryEquiv`,
  `Convex.IsGroupInvariantSet.centroid_eq_zero_of_hasNoNonzeroFixedPoint`,
  `Convex.centroid_mem_interior`,
  `Convex.IsGroupInvariantSet.zero_mem_interior_of_hasNoNonzeroFixedPoint`
- `Convex.IsClosedOrthogonalSubgroup.haarMeasure`,
  `Convex.IsClosedOrthogonalSubgroup.averageSphereFun`,
  `Convex.IsClosedOrthogonalSubgroup.integral_averageSphereFun_eq`,
  `Convex.IsClosedOrthogonalSubgroup.measure_eq_iff_forall_isGroupInvariantSphereFun`

## References

* Gabriele Bianchi, Richard J. Gardner, Paolo Gronchi, *Full rotational symmetry from
  reflections or rotational symmetries in finitely many subspaces*, arXiv:2202.04004 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Metric Set Topology
open scoped Pointwise

namespace Convex

/-! ### Operator-norm topology, unit-sphere action, and Borel structure on $O(E)$ -/

section OrthogonalGroupTopology

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The operator-norm topology on `E ≃ₗᵢ[ℝ] E`, induced by the coercion to continuous linear maps
`E →L[ℝ] E`. -/
noncomputable scoped instance instTopologicalSpaceLinearIsometryEquiv :
    TopologicalSpace (E ≃ₗᵢ[ℝ] E) :=
  TopologicalSpace.induced (fun g : E ≃ₗᵢ[ℝ] E ↦ (g : E →L[ℝ] E)) inferInstance

private lemma isInducing_toContinuousLinearMap :
    IsInducing (fun g : E ≃ₗᵢ[ℝ] E ↦ (g : E →L[ℝ] E)) := ⟨rfl⟩

private lemma toContinuousLinearMap_injective :
    Function.Injective (fun g : E ≃ₗᵢ[ℝ] E ↦ (g : E →L[ℝ] E)) := fun _ _ hgh ↦
  LinearIsometryEquiv.ext fun x ↦ congr_fun (congr_arg DFunLike.coe hgh) x

private lemma isEmbedding_toContinuousLinearMap :
    IsEmbedding (fun g : E ≃ₗᵢ[ℝ] E ↦ (g : E →L[ℝ] E)) :=
  ⟨isInducing_toContinuousLinearMap, toContinuousLinearMap_injective⟩

private lemma continuous_toContinuousLinearMap :
    Continuous (fun g : E ≃ₗᵢ[ℝ] E ↦ (g : E →L[ℝ] E)) :=
  isInducing_toContinuousLinearMap.continuous

/-- The orthogonal group `E ≃ₗᵢ[ℝ] E` with the operator-norm topology is a $T_2$ space. -/
scoped instance instT2SpaceLinearIsometryEquiv : T2Space (E ≃ₗᵢ[ℝ] E) :=
  isEmbedding_toContinuousLinearMap.t2Space

private lemma opNorm_symm_sub_symm_le (g h : E ≃ₗᵢ[ℝ] E) :
    ‖((g⁻¹ : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) - ((h⁻¹ : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E)‖ ≤
      ‖(g : E →L[ℝ] E) - (h : E →L[ℝ] E)‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have h1 : ‖((g⁻¹ : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) x - ((h⁻¹ : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) x‖ =
      ‖((h : E →L[ℝ] E) - (g : E →L[ℝ] E)) (g.symm x)‖ := by
    calc ‖g.symm x - h.symm x‖
      _ = ‖h (g.symm x - h.symm x)‖ := (h.norm_map _).symm
      _ = ‖h (g.symm x) - g (g.symm x)‖ := by rw [map_sub, h.apply_symm_apply, g.apply_symm_apply]
      _ = ‖((h : E →L[ℝ] E) - (g : E →L[ℝ] E)) (g.symm x)‖ := rfl
  calc ‖(((g⁻¹ : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) - ((h⁻¹ : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E)) x‖
    _ = ‖((h : E →L[ℝ] E) - (g : E →L[ℝ] E)) (g.symm x)‖ := h1
    _ ≤ ‖(h : E →L[ℝ] E) - (g : E →L[ℝ] E)‖ * ‖g.symm x‖ := le_opNorm _ _
    _ = ‖(g : E →L[ℝ] E) - (h : E →L[ℝ] E)‖ * ‖x‖ := by rw [norm_sub_rev, g.symm.norm_map]

/-- On any real normed space `E`, `E ≃ₗᵢ[ℝ] E` is a topological group under the operator-norm
topology. -/
scoped instance instIsTopologicalGroupLinearIsometryEquiv : IsTopologicalGroup (E ≃ₗᵢ[ℝ] E) where
  continuous_mul := by
    rw [isInducing_toContinuousLinearMap.continuous_iff]
    exact (continuous_toContinuousLinearMap.comp continuous_fst).mul
      (continuous_toContinuousLinearMap.comp continuous_snd)
  continuous_inv := by
    rw [isInducing_toContinuousLinearMap.continuous_iff, continuous_iff_continuousAt]
    intro g
    rw [ContinuousAt, Function.comp_apply, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [continuous_toContinuousLinearMap.continuousAt.tendsto
      (Metric.ball_mem_nhds (g : E →L[ℝ] E) hε)] with h hh
    change dist ((h⁻¹ : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) ((g⁻¹ : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) < ε
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hh
    rw [dist_eq_norm]
    exact (opNorm_symm_sub_symm_le h g).trans_lt hh

/-- On a finite-dimensional real normed space, `E ≃ₗᵢ[ℝ] E` has a second-countable topology. -/
scoped instance instSecondCountableTopologyLinearIsometryEquiv [FiniteDimensional ℝ E] :
    SecondCountableTopology (E ≃ₗᵢ[ℝ] E) :=
  isInducing_toContinuousLinearMap.secondCountableTopology

/-- On a finite-dimensional real normed space, every subgroup $G \le O(E)$ has a second-countable
topology. -/
scoped instance instSecondCountableTopologySubgroupOrthogonal [FiniteDimensional ℝ E]
    (G : Subgroup (E ≃ₗᵢ[ℝ] E)) : SecondCountableTopology G :=
  IsInducing.subtypeVal.secondCountableTopology

/-- The Borel measurable space on `E ≃ₗᵢ[ℝ] E` associated to the operator-norm topology. -/
noncomputable scoped instance instMeasurableSpaceLinearIsometryEquiv :
    MeasurableSpace (E ≃ₗᵢ[ℝ] E) :=
  borel (E ≃ₗᵢ[ℝ] E)

/-- `E ≃ₗᵢ[ℝ] E` equipped with its operator-norm Borel $\sigma$-algebra is a `BorelSpace`. -/
scoped instance instBorelSpaceLinearIsometryEquiv : BorelSpace (E ≃ₗᵢ[ℝ] E) := ⟨rfl⟩

/-- Joint continuity of the evaluation action `(g, x) ↦ g x` on `(E ≃ₗᵢ[ℝ] E) × E → E`. -/
theorem continuous_linearIsometryEquiv_apply_prod :
    Continuous (fun p : (E ≃ₗᵢ[ℝ] E) × E ↦ p.1 p.2) :=
  isBoundedBilinearMap_apply.continuous.comp
    (continuous_toContinuousLinearMap.prodMap continuous_id)

/-- The homeomorphism of the unit sphere `Metric.sphere (0 : E) 1` induced by a linear isometric
equivalence `g : E ≃ₗᵢ[ℝ] E`. -/
def toHomeomorphSphere (g : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 where
  toFun u := ⟨g u.val, by simp⟩
  invFun u := ⟨g.symm u.val, by simp⟩
  left_inv u := Subtype.ext (g.symm_apply_apply u.val)
  right_inv u := Subtype.ext (g.apply_symm_apply u.val)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact g.continuous.comp continuous_subtypeVal
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact g.symm.continuous.comp continuous_subtypeVal

/-- Definitional unfolding of `Convex.toHomeomorphSphere`. -/
theorem toHomeomorphSphere_def (g : E ≃ₗᵢ[ℝ] E) (u : sphere (0 : E) 1) :
    toHomeomorphSphere g u = ⟨g u.val, by simp⟩ := rfl

@[simp] theorem toHomeomorphSphere_apply (g : E ≃ₗᵢ[ℝ] E) (u : sphere (0 : E) 1) :
    (toHomeomorphSphere g u : E) = g u.val := rfl

@[simp] theorem toHomeomorphSphere_symm (g : E ≃ₗᵢ[ℝ] E) :
    toHomeomorphSphere g.symm = (toHomeomorphSphere g).symm := rfl

@[simp] theorem toHomeomorphSphere_one :
    toHomeomorphSphere (1 : E ≃ₗᵢ[ℝ] E) = Homeomorph.refl (sphere (0 : E) 1) := by ext; rfl

@[simp] theorem toHomeomorphSphere_mul (g h : E ≃ₗᵢ[ℝ] E) :
    toHomeomorphSphere (g * h) = (toHomeomorphSphere h).trans (toHomeomorphSphere g) := by ext; rfl

@[simp] theorem toHomeomorphSphere_inv (g : E ≃ₗᵢ[ℝ] E) :
    toHomeomorphSphere g⁻¹ = (toHomeomorphSphere g).symm := rfl

@[simp] theorem toHomeomorphSphere_neg_apply (u : sphere (0 : E) 1) :
    toHomeomorphSphere (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) u = -u := by ext; rfl

/-- The unit-sphere homeomorphism induced by an orthogonal transformation is Borel measurable. -/
theorem measurable_toHomeomorphSphere [MeasurableSpace E] [BorelSpace E] (g : E ≃ₗᵢ[ℝ] E) :
    Measurable (toHomeomorphSphere g) := (toHomeomorphSphere g).continuous.measurable

/-- Joint continuity of `(g, u) ↦ toHomeomorphSphere g u` on `(E ≃ₗᵢ[ℝ] E) × sphere 0 1`. -/
theorem continuous_toHomeomorphSphere_prod :
    Continuous (fun p : (E ≃ₗᵢ[ℝ] E) × sphere (0 : E) 1 ↦ toHomeomorphSphere p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_linearIsometryEquiv_apply_prod.comp
    (continuous_id.prodMap continuous_subtypeVal)

/-- If $\psi : S(E) \to \alpha$ is continuous, then $(g, u) \mapsto \psi(g u)$ is jointly
continuous on $G \times S(E)$ for any subgroup $G \le O(E)$. -/
theorem continuous_comp_toHomeomorphSphere_prod {α : Type*} [TopologicalSpace α]
    (G : Subgroup (E ≃ₗᵢ[ℝ] E)) {ψ : sphere (0 : E) 1 → α}
    (hψ : Continuous ψ) :
    Continuous (fun p : G × sphere (0 : E) 1 ↦ ψ (toHomeomorphSphere p.1.val p.2)) :=
  hψ.comp (continuous_toHomeomorphSphere_prod.comp (continuous_subtypeVal.prodMap continuous_id))

end OrthogonalGroupTopology

/-! ### Closed orthogonal subgroups, compactness, and orbit closures -/

section ClosedOrthogonalSubgroups

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subgroup $G \le O(E)$ is a closed orthogonal subgroup if it is closed in `E ≃ₗᵢ[ℝ] E`
under the operator-norm topology. -/
def IsClosedOrthogonalSubgroup (G : Subgroup (E ≃ₗᵢ[ℝ] E)) : Prop :=
  IsClosed (G : Set (E ≃ₗᵢ[ℝ] E))

@[simp] theorem isClosedOrthogonalSubgroup_iff {G : Subgroup (E ≃ₗᵢ[ℝ] E)} :
    IsClosedOrthogonalSubgroup G ↔ IsClosed (G : Set (E ≃ₗᵢ[ℝ] E)) := Iff.rfl

/-- The full orthogonal group `⊤ ≤ O(E)` is always closed. -/
theorem isClosedOrthogonalSubgroup_top :
    IsClosedOrthogonalSubgroup (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E)) := by
  rw [isClosedOrthogonalSubgroup_iff, Subgroup.coe_top]
  exact isClosed_univ

/-- Every finite subgroup of $O(E)$ is a closed orthogonal subgroup. -/
theorem isClosedOrthogonalSubgroup_of_finite {G : Subgroup (E ≃ₗᵢ[ℝ] E)} [Finite G] :
    IsClosedOrthogonalSubgroup G :=
  (Set.toFinite (G : Set (E ≃ₗᵢ[ℝ] E))).isClosed

/-- The trivial subgroup `⊥ ≤ O(E)` is a closed orthogonal subgroup. -/
theorem isClosedOrthogonalSubgroup_bot :
    IsClosedOrthogonalSubgroup (⊥ : Subgroup (E ≃ₗᵢ[ℝ] E)) :=
  isClosedOrthogonalSubgroup_of_finite

/-- The topological closure `G.topologicalClosure` of any subgroup $G \le O(E)$ is a closed
orthogonal subgroup. -/
theorem isClosedOrthogonalSubgroup_topologicalClosure (G : Subgroup (E ≃ₗᵢ[ℝ] E)) :
    IsClosedOrthogonalSubgroup G.topologicalClosure :=
  G.isClosed_topologicalClosure

private theorem isClosed_range_toContinuousLinearMap [FiniteDimensional ℝ E] :
    IsClosed (range (fun g : E ≃ₗᵢ[ℝ] E ↦ (g : E →L[ℝ] E))) := by
  have himg : range (fun g : E ≃ₗᵢ[ℝ] E ↦ (g : E →L[ℝ] E)) =
      ⋂ x : E, {T : E →L[ℝ] E | ‖T x‖ = ‖x‖} := by
    ext T
    simp only [mem_range, mem_iInter, mem_ofPred_eq]
    refine ⟨?_, fun hT ↦ ?_⟩
    · rintro ⟨g, rfl⟩ x; exact g.norm_map x
    · have hinj : Function.Injective T.toLinearMap := fun x y hxy ↦ by
        have h0 : ‖T (x - y)‖ = 0 := by rw [map_sub, show T x = T y from hxy, sub_self, norm_zero]
        rwa [hT (x - y), norm_eq_zero, sub_eq_zero] at h0
      have hbij : Function.Bijective T.toLinearMap :=
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      exact ⟨{ LinearEquiv.ofBijective T.toLinearMap hbij with norm_map' := hT }, by ext x; rfl⟩
  rw [himg]
  exact isClosed_iInter fun x ↦
    isClosed_eq (ContinuousLinearMap.apply ℝ E x).continuous.norm continuous_const

/-- On a finite-dimensional real normed space, `E ≃ₗᵢ[ℝ] E` is a compact space under the
operator-norm topology. -/
scoped instance instCompactSpaceLinearIsometryEquiv [FiniteDimensional ℝ E] :
    CompactSpace (E ≃ₗᵢ[ℝ] E) := by
  rw [← isCompact_univ_iff, isEmbedding_toContinuousLinearMap.isCompact_iff, image_univ]
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E →L[ℝ] E) 1)
    isClosed_range_toContinuousLinearMap ?_
  rintro _ ⟨g, rfl⟩
  rw [mem_closedBall_zero_iff]
  exact opNorm_le_bound (g : E →L[ℝ] E) zero_le_one (fun x ↦ by simp)

/-- In a finite-dimensional real normed space, a subgroup $G \le O(E)$ is closed in $O(E)$ if and
only if its image in $E \to_L[\mathbb{R}] E$ is closed in the operator-norm topology. -/
theorem isClosedOrthogonalSubgroup_iff_isClosed_image [FiniteDimensional ℝ E]
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} :
    IsClosedOrthogonalSubgroup G ↔
      IsClosed ((fun g : E ≃ₗᵢ[ℝ] E ↦ (g : E →L[ℝ] E)) '' (G : Set (E ≃ₗᵢ[ℝ] E))) := by
  refine ⟨fun hG ↦ (hG.isCompact.image continuous_toContinuousLinearMap).isClosed, fun hcl ↦ ?_⟩
  rw [isClosedOrthogonalSubgroup_iff,
    ← toContinuousLinearMap_injective.preimage_image (G : Set (E ≃ₗᵢ[ℝ] E))]
  exact hcl.preimage continuous_toContinuousLinearMap

/-- In a finite-dimensional real normed space, any closed subgroup $G \le O(E)$ is compact under
the induced operator-norm topology. -/
theorem IsClosedOrthogonalSubgroup.compactSpace [FiniteDimensional ℝ E]
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsClosedOrthogonalSubgroup G) : CompactSpace G :=
  isCompact_iff_compactSpace.mp hG.isCompact

/-- For any subgroup $G \le O(E)$ of a finite-dimensional real normed space and any $x \in E$,
the closure of the $G$-orbit of $x$ equals the $\overline{G}$-orbit of $x$. -/
theorem closure_orbit_eq_topologicalClosure_orbit [FiniteDimensional ℝ E]
    (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (x : E) :
    closure ((fun g : E ≃ₗᵢ[ℝ] E ↦ g x) '' (G : Set (E ≃ₗᵢ[ℝ] E))) =
      (fun g : E ≃ₗᵢ[ℝ] E ↦ g x) '' (G.topologicalClosure : Set (E ≃ₗᵢ[ℝ] E)) := by
  have hcont : Continuous (fun g : E ≃ₗᵢ[ℝ] E ↦ g x) :=
    continuous_linearIsometryEquiv_apply_prod.comp (continuous_id.prodMk continuous_const)
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (image_mono (Subgroup.le_topologicalClosure G)) ?_
    exact (G.isClosed_topologicalClosure.isCompact.image hcont).isClosed
  · rw [G.topologicalClosure_coe]
    exact image_closure_subset_closure_image hcont

end ClosedOrthogonalSubgroups

/-! ### Group invariance of sets, functions, and unit-sphere Borel measures -/

section GroupInvariance

variable {E α β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G H : Subgroup (E ≃ₗᵢ[ℝ] E)} {S T : Set E}

/-- A subset $S \subseteq E$ is $G$-invariant for a subgroup $G \le O(E)$ if $g(S) = S$ for all
$g \in G$. -/
def IsGroupInvariantSet (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (S : Set E) : Prop :=
  ∀ g ∈ G, g '' S = S

@[simp] theorem isGroupInvariantSet_iff :
    IsGroupInvariantSet G S ↔ ∀ g ∈ G, g '' S = S := Iff.rfl

theorem IsGroupInvariantSet.image_eq (hS : IsGroupInvariantSet G S) {g : E ≃ₗᵢ[ℝ] E}
    (hg : g ∈ G) : g '' S = S := hS g hg

theorem IsGroupInvariantSet.apply_mem (hS : IsGroupInvariantSet G S) {g : E ≃ₗᵢ[ℝ] E}
    (hg : g ∈ G) {x : E} (hx : x ∈ S) : g x ∈ S := by
  rw [← hS.image_eq hg]; exact mem_image_of_mem g hx

theorem IsGroupInvariantSet.symm_apply_mem (hS : IsGroupInvariantSet G S) {g : E ≃ₗᵢ[ℝ] E}
    (hg : g ∈ G) {x : E} (hx : x ∈ S) : g.symm x ∈ S := hS.apply_mem (G.inv_mem hg) hx

theorem IsGroupInvariantSet.mem_iff (hS : IsGroupInvariantSet G S) {g : E ≃ₗᵢ[ℝ] E}
    (hg : g ∈ G) (x : E) : g x ∈ S ↔ x ∈ S :=
  ⟨fun h ↦ by simpa using hS.symm_apply_mem hg h, hS.apply_mem hg⟩

theorem IsGroupInvariantSet.preimage_eq (hS : IsGroupInvariantSet G S) {g : E ≃ₗᵢ[ℝ] E}
    (hg : g ∈ G) : g ⁻¹' S = S := Set.ext fun x ↦ hS.mem_iff hg x

theorem IsGroupInvariantSet.mono (hle : H ≤ G) (hS : IsGroupInvariantSet G S) :
    IsGroupInvariantSet H S := fun g hg ↦ hS g (hle hg)

/-- A subset $S \subseteq E$ is $G$-invariant iff $g x \in S \iff x \in S$ for all $g \in G$. -/
theorem isGroupInvariantSet_iff_mem_iff :
    IsGroupInvariantSet G S ↔ ∀ g ∈ G, ∀ x, g x ∈ S ↔ x ∈ S := by
  refine ⟨fun hS g hg x ↦ hS.mem_iff hg x, fun h g hg ↦ ?_⟩
  ext y
  refine ⟨?_, fun hy ↦ ⟨g.symm y, (h g⁻¹ (G.inv_mem hg) y).mpr hy, g.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩; exact (h g hg x).mpr hx

/-- A subset $S \subseteq E$ is $G$-invariant iff $g x \in S$ for all $g \in G$ and $x \in S$. -/
theorem isGroupInvariantSet_iff_mapsTo :
    IsGroupInvariantSet G S ↔ ∀ g ∈ G, ∀ x ∈ S, g x ∈ S := by
  rw [isGroupInvariantSet_iff_mem_iff]
  refine ⟨fun h g hg x hx ↦ (h g hg x).mpr hx, fun h g hg x ↦ ⟨?_, h g hg x⟩⟩
  intro hgx; simpa using h g⁻¹ (G.inv_mem hg) (g x) hgx

theorem isGroupInvariantSet_empty (G : Subgroup (E ≃ₗᵢ[ℝ] E)) :
    IsGroupInvariantSet G (∅ : Set E) := by simp

theorem isGroupInvariantSet_univ (G : Subgroup (E ≃ₗᵢ[ℝ] E)) :
    IsGroupInvariantSet G (univ : Set E) := by rw [isGroupInvariantSet_iff_mem_iff]; simp

theorem isGroupInvariantSet_closedBall_zero (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (r : ℝ) :
    IsGroupInvariantSet G (closedBall (0 : E) r) := fun g _ ↦ by simp [g.image_closedBall]

theorem IsGroupInvariantSet.closure (hS : IsGroupInvariantSet G S) :
    IsGroupInvariantSet G (_root_.closure S) := fun g hg ↦ by
  rw [← g.coe_toHomeomorph, g.toHomeomorph.image_closure, g.coe_toHomeomorph, hS.image_eq hg]

theorem IsGroupInvariantSet.interior (hS : IsGroupInvariantSet G S) :
    IsGroupInvariantSet G (_root_.interior S) := fun g hg ↦ by
  rw [← g.coe_toHomeomorph, g.toHomeomorph.image_interior, g.coe_toHomeomorph, hS.image_eq hg]

theorem IsGroupInvariantSet.convexHull (hS : IsGroupInvariantSet G S) :
    IsGroupInvariantSet G (_root_.convexHull ℝ S) := fun g hg ↦ by
  change g.toLinearMap '' _root_.convexHull ℝ S = _root_.convexHull ℝ S
  rw [g.toLinearMap.image_convexHull]
  exact congr_arg (_root_.convexHull ℝ) (hS.image_eq hg)

theorem IsGroupInvariantSet.inter (hS : IsGroupInvariantSet G S) (hT : IsGroupInvariantSet G T) :
    IsGroupInvariantSet G (S ∩ T) :=
  isGroupInvariantSet_iff_mem_iff.mpr fun _ hg x ↦ and_congr (hS.mem_iff hg x) (hT.mem_iff hg x)

theorem IsGroupInvariantSet.union (hS : IsGroupInvariantSet G S) (hT : IsGroupInvariantSet G T) :
    IsGroupInvariantSet G (S ∪ T) :=
  isGroupInvariantSet_iff_mem_iff.mpr fun _ hg x ↦ or_congr (hS.mem_iff hg x) (hT.mem_iff hg x)

theorem IsGroupInvariantSet.compl (hS : IsGroupInvariantSet G S) :
    IsGroupInvariantSet G Sᶜ :=
  isGroupInvariantSet_iff_mem_iff.mpr fun _ hg x ↦ not_congr (hS.mem_iff hg x)

theorem IsGroupInvariantSet.smul (hS : IsGroupInvariantSet G S) (c : ℝ) :
    IsGroupInvariantSet G (c • S) := fun g hg ↦ by
  ext y; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨g x, hS.apply_mem hg hx, (g.map_smul c x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c • g.symm x, ⟨g.symm x, hS.symm_apply_mem hg hx, rfl⟩, by simp⟩

/-- A subset $S \subseteq E$ is invariant under `Subgroup.closure gen` if and only if it is
invariant under every generator in `gen`. -/
theorem isGroupInvariantSet_closure_iff {gen : Set (E ≃ₗᵢ[ℝ] E)} :
    IsGroupInvariantSet (Subgroup.closure gen) S ↔ ∀ g ∈ gen, g '' S = S := by
  refine ⟨fun h g hg ↦ h g (Subgroup.subset_closure hg), fun h g hg ↦ ?_⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => simp
  | mul x y _ _ ihx ihy => change (x ∘ y) '' S = S; rw [image_comp, ihy, ihx]
  | inv x _ ihx => simpa [image_image] using (congr_arg (image x.symm) ihx).symm

/-- Every closed $G$-invariant subset $S \subseteq E$ is invariant under the topological closure
`G.topologicalClosure`. -/
theorem IsGroupInvariantSet.topologicalClosure_of_isClosed (hS : IsGroupInvariantSet G S)
    (hSc : IsClosed S) : IsGroupInvariantSet G.topologicalClosure S := by
  rw [isGroupInvariantSet_iff_mapsTo]
  intro g hg x hx
  have hcont : Continuous (fun h : E ≃ₗᵢ[ℝ] E ↦ h x) :=
    continuous_linearIsometryEquiv_apply_prod.comp (continuous_id.prodMk continuous_const)
  rw [← SetLike.mem_coe, G.topologicalClosure_coe] at hg
  exact closure_minimal (fun _ hh ↦ hS.apply_mem hh hx) (hSc.preimage hcont) hg

/-- A closed subset $S \subseteq E$ is invariant under `G.topologicalClosure` if and only if it is
$G$-invariant. -/
theorem isGroupInvariantSet_topologicalClosure_iff_of_isClosed (hSc : IsClosed S) :
    IsGroupInvariantSet G.topologicalClosure S ↔ IsGroupInvariantSet G S :=
  ⟨fun h ↦ h.mono (Subgroup.le_topologicalClosure G), fun h ↦ h.topologicalClosure_of_isClosed hSc⟩

/-- A function $f : E \to \alpha$ is $G$-invariant if $f(g x) = f(x)$ for all $g \in G$ and
$x \in E$. -/
def IsGroupInvariantFun (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (f : E → α) : Prop :=
  ∀ g ∈ G, ∀ x : E, f (g x) = f x

@[simp] theorem isGroupInvariantFun_iff {f : E → α} :
    IsGroupInvariantFun G f ↔ ∀ g ∈ G, ∀ x : E, f (g x) = f x := Iff.rfl

theorem IsGroupInvariantFun.apply_eq {f : E → α} (hf : IsGroupInvariantFun G f)
    {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ G) (x : E) : f (g x) = f x := hf g hg x

theorem IsGroupInvariantFun.comp {f : E → α} (hf : IsGroupInvariantFun G f) (h : α → β) :
    IsGroupInvariantFun G (h ∘ f) := fun g hg x ↦ congr_arg h (hf g hg x)

theorem IsGroupInvariantFun.mono {f : E → α} (hle : H ≤ G) (hf : IsGroupInvariantFun G f) :
    IsGroupInvariantFun H f := fun g hg x ↦ hf g (hle hg) x

theorem isGroupInvariantFun_norm (G : Subgroup (E ≃ₗᵢ[ℝ] E)) :
    IsGroupInvariantFun G (fun x : E ↦ ‖x‖) := fun g _ x ↦ g.norm_map x

/-- A continuous $G$-invariant function $f : E \to \alpha$ into a $T_2$ space is invariant under
`G.topologicalClosure`. -/
theorem IsGroupInvariantFun.topologicalClosure [TopologicalSpace α] [T2Space α] {f : E → α}
    (hf : IsGroupInvariantFun G f) (hfc : Continuous f) :
    IsGroupInvariantFun G.topologicalClosure f := by
  intro g hg x
  have hcont : Continuous (fun h : E ≃ₗᵢ[ℝ] E ↦ f (h x)) :=
    hfc.comp (continuous_linearIsometryEquiv_apply_prod.comp
      (continuous_id.prodMk continuous_const))
  rw [← SetLike.mem_coe, G.topologicalClosure_coe] at hg
  exact closure_minimal (fun h hh ↦ hf h hh x) (isClosed_eq hcont continuous_const) hg

/-- A function $f : S(E) \to \alpha$ on the unit sphere is $G$-invariant if $f(g u) = f(u)$ for
all $g \in G$ and $u \in S(E)$. -/
def IsGroupInvariantSphereFun (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (f : sphere (0 : E) 1 → α) : Prop :=
  ∀ g ∈ G, ∀ u : sphere (0 : E) 1, f (toHomeomorphSphere g u) = f u

@[simp] theorem isGroupInvariantSphereFun_iff {f : sphere (0 : E) 1 → α} :
    IsGroupInvariantSphereFun G f ↔
      ∀ g ∈ G, ∀ u : sphere (0 : E) 1, f (toHomeomorphSphere g u) = f u := Iff.rfl

theorem IsGroupInvariantSphereFun.apply_eq {f : sphere (0 : E) 1 → α}
    (hf : IsGroupInvariantSphereFun G f) {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ G)
    (u : sphere (0 : E) 1) : f (toHomeomorphSphere g u) = f u := hf g hg u

theorem IsGroupInvariantSphereFun.comp {f : sphere (0 : E) 1 → α}
    (hf : IsGroupInvariantSphereFun G f) (h : α → β) : IsGroupInvariantSphereFun G (h ∘ f) :=
  fun g hg u ↦ congr_arg h (hf g hg u)

theorem IsGroupInvariantSphereFun.mono {f : sphere (0 : E) 1 → α}
    (hle : H ≤ G) (hf : IsGroupInvariantSphereFun G f) : IsGroupInvariantSphereFun H f :=
  fun g hg u ↦ hf g (hle hg) u

theorem isGroupInvariantSphereFun_const (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (c : α) :
    IsGroupInvariantSphereFun G (fun _ ↦ c) := fun _ _ _ ↦ rfl

/-- A continuous $G$-invariant sphere function into a $T_2$ space is invariant under
`G.topologicalClosure`. -/
theorem IsGroupInvariantSphereFun.topologicalClosure [TopologicalSpace α] [T2Space α]
    {f : sphere (0 : E) 1 → α} (hf : IsGroupInvariantSphereFun G f) (hfc : Continuous f) :
    IsGroupInvariantSphereFun G.topologicalClosure f := by
  intro g hg u
  have hcont : Continuous (fun h : E ≃ₗᵢ[ℝ] E ↦ f (toHomeomorphSphere h u)) :=
    hfc.comp (continuous_toHomeomorphSphere_prod.comp (continuous_id.prodMk continuous_const))
  rw [← SetLike.mem_coe, G.topologicalClosure_coe] at hg
  exact closure_minimal (fun h hh ↦ hf h hh u) (isClosed_eq hcont continuous_const) hg

/-- A Borel measure $\mu$ on the unit sphere is $G$-invariant if
`μ.map (toHomeomorphSphere g) = μ` for all $g \in G$. -/
def IsGroupInvariantMeasure [MeasurableSpace E] (G : Subgroup (E ≃ₗᵢ[ℝ] E))
    (μ : Measure (sphere (0 : E) 1)) : Prop :=
  ∀ g ∈ G, μ.map (toHomeomorphSphere g) = μ

@[simp] theorem isGroupInvariantMeasure_iff [MeasurableSpace E]
    {μ : Measure (sphere (0 : E) 1)} :
    IsGroupInvariantMeasure G μ ↔ ∀ g ∈ G, μ.map (toHomeomorphSphere g) = μ := Iff.rfl

theorem IsGroupInvariantMeasure.map_eq [MeasurableSpace E]
    {μ : Measure (sphere (0 : E) 1)} (hμ : IsGroupInvariantMeasure G μ)
    {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ G) : μ.map (toHomeomorphSphere g) = μ := hμ g hg

theorem IsGroupInvariantMeasure.mono [MeasurableSpace E] {μ : Measure (sphere (0 : E) 1)}
    (hle : H ≤ G) (hμ : IsGroupInvariantMeasure G μ) : IsGroupInvariantMeasure H μ :=
  fun g hg ↦ hμ g (hle hg)

theorem isGroupInvariantMeasure_zero [MeasurableSpace E] (G : Subgroup (E ≃ₗᵢ[ℝ] E)) :
    IsGroupInvariantMeasure G (0 : Measure (sphere (0 : E) 1)) := fun _ _ ↦ by simp

/-- A Borel measure $\mu$ on the unit sphere is $G$-invariant if and only if
$\mu(g S) = \mu(S)$ for all $g \in G$ and all measurable sets $S \subseteq S(E)$. -/
theorem isGroupInvariantMeasure_iff_image_eq [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (sphere (0 : E) 1)} :
    IsGroupInvariantMeasure G μ ↔
      ∀ g ∈ G, ∀ s : Set (sphere (0 : E) 1),
        MeasurableSet s → μ (toHomeomorphSphere g '' s) = μ s := by
  refine ⟨fun h g hg s hs ↦ ?_, fun h g hg ↦ ?_⟩
  · have himg : toHomeomorphSphere g '' s = toHomeomorphSphere g⁻¹ ⁻¹' s :=
      (toHomeomorphSphere g).toEquiv.image_eq_preimage_symm s
    rw [himg, ← Measure.map_apply (measurable_toHomeomorphSphere g⁻¹) hs, h g⁻¹ (G.inv_mem hg)]
  · ext s hs
    rw [Measure.map_apply (measurable_toHomeomorphSphere g) hs]
    have hpre : toHomeomorphSphere g ⁻¹' s = toHomeomorphSphere g⁻¹ '' s :=
      ((toHomeomorphSphere g⁻¹).toEquiv.image_eq_preimage_symm s).symm
    rw [hpre]
    exact h g⁻¹ (G.inv_mem hg) s hs

theorem IsGroupInvariantMeasure.apply_image_eq [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (sphere (0 : E) 1)} (hμ : IsGroupInvariantMeasure G μ)
    {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ G) {s : Set (sphere (0 : E) 1)} (hs : MeasurableSet s) :
    μ (toHomeomorphSphere g '' s) = μ s :=
  isGroupInvariantMeasure_iff_image_eq.mp hμ g hg s hs

/-- If $\mu$ is a $G$-invariant Borel measure on the unit sphere $S(E)$ and $g \in G$, then
$\int_{S(E)} \psi(g u) \, d\mu(u) = \int_{S(E)} \psi(v) \, d\mu(v)$. -/
theorem IsGroupInvariantMeasure.integral_comp_toHomeomorphSphere [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (sphere (0 : E) 1)} (hμ : IsGroupInvariantMeasure G μ)
    {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ G) (ψ : sphere (0 : E) 1 → ℝ) :
    ∫ u, ψ (toHomeomorphSphere g u) ∂μ = ∫ v, ψ v ∂μ := by
  rw [← (toHomeomorphSphere g).measurableEmbedding.integral_map, hμ.map_eq hg]

/-- Any finite Borel $G$-invariant measure on the unit sphere of a finite-dimensional real normed
space is invariant under `G.topologicalClosure`. -/
theorem IsGroupInvariantMeasure.topologicalClosure [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]
    (hμ : IsGroupInvariantMeasure G μ) :
    IsGroupInvariantMeasure G.topologicalClosure μ := by
  intro g hg
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hmap_fin : IsFiniteMeasure (μ.map (toHomeomorphSphere g)) :=
    ⟨by rw [Measure.map_apply (measurable_toHomeomorphSphere g) MeasurableSet.univ, preimage_univ]
        exact measure_lt_top μ univ⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ ↦ ?_
  rw [(toHomeomorphSphere g).measurableEmbedding.integral_map]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn ψ.continuous.continuousOn
  have hF_cont : Continuous (fun h : E ≃ₗᵢ[ℝ] E ↦ ∫ u, ψ (toHomeomorphSphere h u) ∂μ) := by
    refine continuous_of_dominated (bound := fun _ : sphere (0 : E) 1 ↦ C)
      (fun h ↦ (ψ.continuous.comp (continuous_toHomeomorphSphere_prod.comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (fun h ↦ Filter.Eventually.of_forall fun u ↦ hC (toHomeomorphSphere h u) (mem_univ _))
      (integrable_const C)
      (Filter.Eventually.of_forall fun u ↦ ψ.continuous.comp
        (continuous_toHomeomorphSphere_prod.comp (continuous_id.prodMk continuous_const)))
  rw [← SetLike.mem_coe, G.topologicalClosure_coe] at hg
  exact closure_minimal (fun h hh ↦ hμ.integral_comp_toHomeomorphSphere hh ψ)
    (isClosed_eq hF_cont continuous_const) hg

/-- A finite Borel measure on the unit sphere of a finite-dimensional real normed space is
invariant under `G.topologicalClosure` if and only if it is $G$-invariant. -/
theorem isGroupInvariantMeasure_topologicalClosure_iff [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ] :
    IsGroupInvariantMeasure G.topologicalClosure μ ↔ IsGroupInvariantMeasure G μ :=
  ⟨fun h ↦ h.mono (Subgroup.le_topologicalClosure G), fun h ↦ h.topologicalClosure⟩

/-- Every linear isometric equivalence of a finite-dimensional real normed space preserves any
additive Haar measure $\mu$. -/
theorem addHaar_image_linearIsometryEquiv [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (g : E ≃ₗᵢ[ℝ] E) (s : Set E) :
    μ (g '' s) = μ s := by
  by_cases hnt : Nontrivial E
  · have hmul : μ (g '' closedBall (0 : E) 1) =
        ENNReal.ofReal |LinearMap.det g.toLinearMap| * μ (closedBall (0 : E) 1) :=
      Measure.addHaar_image_linearMap μ g.toLinearMap (closedBall 0 1)
    rw [g.image_closedBall, g.map_zero] at hmul
    have hpos : 0 < μ (closedBall (0 : E) 1) :=
      (isOpen_ball.measure_pos μ (nonempty_ball.mpr zero_lt_one)).trans_le
        (measure_mono ball_subset_closedBall)
    have hfin : μ (closedBall (0 : E) 1) ≠ ⊤ := (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
    have hreal_pos : 0 < (μ (closedBall (0 : E) 1)).toReal := ENNReal.toReal_pos hpos.ne' hfin
    have hdet_real : |LinearMap.det g.toLinearMap| = 1 := by
      have h1 := congr_arg ENNReal.toReal hmul
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at h1
      exact mul_right_cancel₀ hreal_pos.ne' (by simpa using h1.symm)
    have heq : μ (g '' s) = ENNReal.ofReal |LinearMap.det g.toLinearMap| * μ s :=
      Measure.addHaar_image_linearMap μ g.toLinearMap s
    rw [heq, hdet_real, ENNReal.ofReal_one, one_mul]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hgid : (g : E → E) = id := funext fun x ↦ Subsingleton.elim _ _
    simp [hgid]

/-- For any finite-dimensional real normed space `E` and additive Haar measure `μ` on `E`, the
spherical measure `μ.toSphere` is $G$-invariant for every subgroup $G \le O(E)$. -/
theorem toSphere_addHaar_isGroupInvariantMeasure [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (G : Subgroup (E ≃ₗᵢ[ℝ] E)) :
    IsGroupInvariantMeasure G μ.toSphere := by
  rw [isGroupInvariantMeasure_iff_image_eq]
  intro g _ s hs
  have hgs : MeasurableSet (toHomeomorphSphere g '' s) :=
    (toHomeomorphSphere g).measurableEmbedding.measurableSet_image.mpr hs
  rw [μ.toSphere_apply' hgs, μ.toSphere_apply' hs]
  have himg : Ioo (0 : ℝ) 1 • ((↑) '' (toHomeomorphSphere g '' s)) =
      g '' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x; refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, _, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      exact ⟨t • u.val, ⟨t, ht, u.val, ⟨u, hu, rfl⟩, rfl⟩, g.map_smul t u.val⟩
    · rintro ⟨_, ⟨t, ht, _, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      exact ⟨t, ht, (toHomeomorphSphere g u : E),
        ⟨toHomeomorphSphere g u, ⟨u, hu, rfl⟩, rfl⟩, (g.map_smul t u.val).symm⟩
  rw [himg, addHaar_image_linearIsometryEquiv]

end GroupInvariance

/-- On any finite-dimensional real inner product space $E$, the spherical measure `volume.toSphere`
is $G$-invariant for every subgroup $G \le O(E)$. -/
theorem toSphere_volume_isGroupInvariantMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (G : Subgroup (E ≃ₗᵢ[ℝ] E)) :
    IsGroupInvariantMeasure G (volume : Measure E).toSphere :=
  toSphere_addHaar_isGroupInvariantMeasure volume G

/-! ### Fixed-point-freeness, irreducibility, and orthogonal decompositions -/

section Irreducibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G H : Subgroup (E ≃ₗᵢ[ℝ] E)}

/-- A subgroup $G \le O(E)$ has no nonzero fixed point if every vector fixed by all $g \in G$
is zero. -/
def HasNoNonzeroFixedPoint (G : Subgroup (E ≃ₗᵢ[ℝ] E)) : Prop :=
  ∀ x : E, (∀ g ∈ G, g x = x) → x = 0

@[simp] theorem hasNoNonzeroFixedPoint_iff :
    HasNoNonzeroFixedPoint G ↔ ∀ x : E, (∀ g ∈ G, g x = x) → x = 0 := Iff.rfl

theorem hasNoNonzeroFixedPoint_iff_ne_zero :
    HasNoNonzeroFixedPoint G ↔ ∀ x : E, x ≠ 0 → ∃ g ∈ G, g x ≠ x := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · by_contra! hfix; exact hx (h x hfix)
  · by_contra hne; obtain ⟨g, hg, hgx⟩ := h x hne; exact hgx (hx g hg)

theorem HasNoNonzeroFixedPoint.eq_zero_of_fixed (hG : HasNoNonzeroFixedPoint G) {x : E}
    (hx : ∀ g ∈ G, g x = x) : x = 0 := hG x hx

theorem HasNoNonzeroFixedPoint.mono (hle : H ≤ G) (hH : HasNoNonzeroFixedPoint H) :
    HasNoNonzeroFixedPoint G := fun x hx ↦ hH x fun g hg ↦ hx g (hle hg)

theorem HasNoNonzeroFixedPoint.topologicalClosure (hG : HasNoNonzeroFixedPoint G) :
    HasNoNonzeroFixedPoint G.topologicalClosure :=
  hG.mono (Subgroup.le_topologicalClosure G)

/-- A subgroup $G \le O(E)$ has no nonzero fixed point if and only if its topological closure
`G.topologicalClosure` has no nonzero fixed point. -/
theorem hasNoNonzeroFixedPoint_topologicalClosure_iff :
    HasNoNonzeroFixedPoint G.topologicalClosure ↔ HasNoNonzeroFixedPoint G := by
  refine ⟨fun h x hx ↦ h x fun g hg ↦ ?_, fun h ↦ h.topologicalClosure⟩
  have hcont : Continuous (fun k : E ≃ₗᵢ[ℝ] E ↦ k x) :=
    continuous_linearIsometryEquiv_apply_prod.comp (continuous_id.prodMk continuous_const)
  rw [← SetLike.mem_coe, G.topologicalClosure_coe] at hg
  exact closure_minimal (fun k hk ↦ hx k hk) (isClosed_eq hcont continuous_const) hg

/-- In any nontrivial space `E`, the trivial subgroup `⊥ ≤ O(E)` does not satisfy
`HasNoNonzeroFixedPoint`. -/
theorem not_hasNoNonzeroFixedPoint_bot [Nontrivial E] :
    ¬ HasNoNonzeroFixedPoint (⊥ : Subgroup (E ≃ₗᵢ[ℝ] E)) := by
  rw [hasNoNonzeroFixedPoint_iff]; push Not
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨x, fun g hg ↦ by rw [Subgroup.mem_bot.mp hg, LinearIsometryEquiv.coe_one, id_eq], hx⟩

/-- A subgroup $G \le O(E)$ acts irreducibly on $E$ if every $G$-invariant linear subspace
$W \le E$ is either $\bot$ or $\top$. -/
def IsIrreducibleSubgroup (G : Subgroup (E ≃ₗᵢ[ℝ] E)) : Prop :=
  ∀ W : Submodule ℝ E, (∀ g ∈ G, ∀ x ∈ W, g x ∈ W) → W = ⊥ ∨ W = ⊤

@[simp] theorem isIrreducibleSubgroup_iff :
    IsIrreducibleSubgroup G ↔
      ∀ W : Submodule ℝ E, (∀ g ∈ G, ∀ x ∈ W, g x ∈ W) → W = ⊥ ∨ W = ⊤ := Iff.rfl

theorem IsIrreducibleSubgroup.mono (hle : H ≤ G) (hH : IsIrreducibleSubgroup H) :
    IsIrreducibleSubgroup G := fun W hW ↦ hH W fun g hg x hx ↦ hW g (hle hg) x hx

/-- On a finite-dimensional real normed space `E`, `G` acts irreducibly if and only if
`G.topologicalClosure` acts irreducibly. -/
theorem isIrreducibleSubgroup_topologicalClosure_iff [FiniteDimensional ℝ E] :
    IsIrreducibleSubgroup G.topologicalClosure ↔ IsIrreducibleSubgroup G := by
  refine ⟨fun h W hW ↦ h W fun g hg x hx ↦ ?_, fun h ↦ h.mono (Subgroup.le_topologicalClosure G)⟩
  have hcont : Continuous (fun k : E ≃ₗᵢ[ℝ] E ↦ k x) :=
    continuous_linearIsometryEquiv_apply_prod.comp (continuous_id.prodMk continuous_const)
  rw [← SetLike.mem_coe, G.topologicalClosure_coe] at hg
  exact closure_minimal (fun k hk ↦ hW k hk x hx)
    (W.isClosed_of_finiteDimensional.preimage hcont) hg

theorem IsIrreducibleSubgroup.topologicalClosure [FiniteDimensional ℝ E]
    (hG : IsIrreducibleSubgroup G) : IsIrreducibleSubgroup G.topologicalClosure :=
  isIrreducibleSubgroup_topologicalClosure_iff.mpr hG

/-- If $G \le O(E)$ acts irreducibly on a space $E$ with $\dim E \ge 2$, then $G$ has no nonzero
fixed point. -/
theorem IsIrreducibleSubgroup.hasNoNonzeroFixedPoint (hG : IsIrreducibleSubgroup G)
    (hdim : 2 ≤ Module.finrank ℝ E) : HasNoNonzeroFixedPoint G := by
  intro x hx
  by_contra hx0
  have hinv : ∀ g ∈ G, ∀ y ∈ Submodule.span ℝ {x}, g y ∈ Submodule.span ℝ {x} := by
    intro g hg y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [g.map_smul, hx g hg]
    exact Submodule.smul_mem _ c (Submodule.subset_span (mem_singleton x))
  rcases hG (Submodule.span ℝ {x}) hinv with hbot | htop
  · exact hx0 (Submodule.span_singleton_eq_bot.mp hbot)
  · have h1 : Module.finrank ℝ (Submodule.span ℝ {x}) = 1 := finrank_span_singleton hx0
    rw [htop, finrank_top] at h1
    omega

/-- In a space of dimension at least $2$, the trivial subgroup `⊥ ≤ O(E)` does not act
irreducibly. -/
theorem not_isIrreducibleSubgroup_bot (hdim : 2 ≤ Module.finrank ℝ E) :
    ¬ IsIrreducibleSubgroup (⊥ : Subgroup (E ≃ₗᵢ[ℝ] E)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  intro h
  exact not_hasNoNonzeroFixedPoint_bot (h.hasNoNonzeroFixedPoint hdim)

/-- A subspace $V \le E$ is $G$-invariant for a subgroup $G \le O(E)$ if $g x \in V$ for all
$g \in G$ and $x \in V$. -/
def IsGroupInvariantSubmodule (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (V : Submodule ℝ E) : Prop :=
  ∀ g ∈ G, ∀ x ∈ V, g x ∈ V

@[simp] theorem isGroupInvariantSubmodule_iff {V : Submodule ℝ E} :
    IsGroupInvariantSubmodule G V ↔ ∀ g ∈ G, ∀ x ∈ V, g x ∈ V := Iff.rfl

/-- A subspace $V \le E$ is an irreducible $G$-invariant subspace if $V$ is $G$-invariant,
$V \ne \bot$, and every $G$-invariant subspace $W \le V$ satisfies $W = \bot$ or $W = V$. -/
def IsIrreducibleInvariantSubmodule (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (V : Submodule ℝ E) : Prop :=
  IsGroupInvariantSubmodule G V ∧ V ≠ ⊥ ∧
    ∀ W : Submodule ℝ E, W ≤ V → IsGroupInvariantSubmodule G W → W = ⊥ ∨ W = V

@[simp] theorem isIrreducibleInvariantSubmodule_iff {V : Submodule ℝ E} :
    IsIrreducibleInvariantSubmodule G V ↔
      IsGroupInvariantSubmodule G V ∧ V ≠ ⊥ ∧
        ∀ W : Submodule ℝ E, W ≤ V → IsGroupInvariantSubmodule G W → W = ⊥ ∨ W = V := Iff.rfl

end Irreducibility

end Convex

namespace Submodule

/-- The orthogonal complement $W^\perp$ of a $G$-invariant subspace $W \le E$ is $G$-invariant. -/
theorem orthogonal_invariant_of_invariant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : Subgroup (E ≃ₗᵢ[ℝ] E)} {W : Submodule ℝ E}
    (hW : ∀ g ∈ G, ∀ x ∈ W, g x ∈ W) :
    ∀ g ∈ G, ∀ x ∈ Wᗮ, g x ∈ Wᗮ := by
  intro g hg x hx y hy
  have h1 : inner ℝ y (g x) = inner ℝ (g.symm y) x := by
    rw [← g.symm.inner_map_map y (g x), g.symm_apply_apply]
  rw [h1]
  exact hx (g.symm y) (hW g⁻¹ (G.inv_mem hg) y hy)

end Submodule

namespace Convex

section OrthogonalIrreducibleDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The full orthogonal group $O(E)$ acts irreducibly on any finite-dimensional real inner product
space $E$. -/
theorem isIrreducibleSubgroup_top [FiniteDimensional ℝ E] :
    IsIrreducibleSubgroup (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E)) := by
  intro W hW
  by_contra h; push Not at h; obtain ⟨hW_bot, hW_top⟩ := h
  rw [ne_eq, Submodule.eq_bot_iff] at hW_bot; push Not at hW_bot
  obtain ⟨x, hxW, hx0⟩ := hW_bot
  have hW_orth_ne : Wᗮ ≠ ⊥ := fun hbot ↦ hW_top <| by
    have hsup := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := W)
    rwa [hbot, sup_bot_eq] at hsup
  rw [ne_eq, Submodule.eq_bot_iff] at hW_orth_ne; push Not at hW_orth_ne
  obtain ⟨y, hyW, hy0⟩ := hW_orth_ne
  let u : E := ‖x‖⁻¹ • x
  let v : E := ‖y‖⁻¹ • y
  have huW : u ∈ W := W.smul_mem _ hxW
  have hvW : v ∈ Wᗮ := Wᗮ.smul_mem _ hyW
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
  have huv_inner : inner ℝ u v = 0 := Submodule.inner_right_of_mem_orthogonal huW hvW
  have hvu_inner : inner ℝ v u = 0 := Submodule.inner_left_of_mem_orthogonal huW hvW
  have hsum_norm_sq : ‖u + v‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, hu_norm, hv_norm, huv_inner]; norm_num
  have hsum_inner : inner ℝ (u + v) u = 1 := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, hu_norm, hvu_inner]; norm_num
  let r : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (u + v))
  have hru : r u = v := by
    change Submodule.reflection (ℝ ∙ (u + v)) u = v
    rw [Submodule.reflection_singleton_apply, RCLike.ofReal_real_eq_id, id_eq,
      hsum_inner, hsum_norm_sq]
    module
  have hv_in_W : v ∈ W := hru ▸ hW r (Subgroup.mem_top r) u huW
  have hv_zero : v = 0 :=
    (Submodule.eq_bot_iff _).mp (Submodule.inf_orthogonal_eq_bot W) v ⟨hv_in_W, hvW⟩
  rw [hv_zero, norm_zero] at hv_norm
  exact zero_ne_one hv_norm

private lemma exists_isIrreducibleInvariantSubmodule_le [FiniteDimensional ℝ E]
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} {U : Submodule ℝ E}
    (hU : IsGroupInvariantSubmodule G U) (hne : U ≠ ⊥) :
    ∃ W ≤ U, IsIrreducibleInvariantSubmodule G W := by
  suffices ∀ n (U : Submodule ℝ E), Module.finrank ℝ U = n →
      IsGroupInvariantSubmodule G U → U ≠ ⊥ → ∃ W ≤ U, IsIrreducibleInvariantSubmodule G W from
    this (Module.finrank ℝ U) U rfl hU hne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hdim hU hne
    by_cases hirr : IsIrreducibleInvariantSubmodule G U
    · exact ⟨U, le_rfl, hirr⟩
    · simp only [isIrreducibleInvariantSubmodule_iff, not_and, not_forall, not_or] at hirr
      obtain ⟨W₀, hW₀_le, hW₀_inv, hW₀_bot, hW₀_ne⟩ := hirr hU hne
      have hlt : Module.finrank ℝ W₀ < n :=
        hdim ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hW₀_le hW₀_ne)
      obtain ⟨W, hW_le, hW_irr⟩ := ih _ hlt W₀ rfl hW₀_inv hW₀_bot
      exact ⟨W, hW_le.trans hW₀_le, hW_irr⟩

private lemma orthogonalFamily_cons {k : ℕ} {W : Submodule ℝ E} {V' : Fin k → Submodule ℝ E}
    (h_orth : OrthogonalFamily ℝ (fun i ↦ V' i) fun i ↦ (V' i).subtypeₗᵢ)
    (h_le : ∀ i, V' i ≤ Wᗮ) :
    OrthogonalFamily ℝ (fun i ↦ Fin.cons (α := fun _ ↦ Submodule ℝ E) W V' i)
      fun i ↦ (Fin.cons (α := fun _ ↦ Submodule ℝ E) W V' i).subtypeₗᵢ := by
  intro i j hij
  refine i.cases ?_ (fun i' ↦ ?_) j hij
  · intro j; refine j.cases ?_ (fun j' _ v w ↦ ?_)
    · intro hij; exact absurd rfl hij
    · exact Submodule.inner_right_of_mem_orthogonal v.property (h_le j' w.property)
  · intro j; refine j.cases (fun _ v w ↦ ?_) (fun j' hij v w ↦ ?_)
    · exact Submodule.inner_left_of_mem_orthogonal w.property (h_le i' v.property)
    · exact h_orth (fun h ↦ hij (congr_arg Fin.succ h)) v w

private lemma iSup_fin_cons {k : ℕ} (W : Submodule ℝ E) (V' : Fin k → Submodule ℝ E) :
    (⨆ i, Fin.cons W V' i) = W ⊔ ⨆ i, V' i :=
  le_antisymm
    (iSup_le (Fin.cases le_sup_left fun i ↦ le_sup_of_le_right (le_iSup V' i)))
    (sup_le (le_iSup (Fin.cons W V') 0) (iSup_le fun i ↦ le_iSup (Fin.cons W V') i.succ))

/-- Every finite-dimensional real inner product space $E$ decomposes as an internal orthogonal
direct sum $E = \bigoplus_{i=1}^k V_i$ of positive-dimensional irreducible $G$-invariant
subspaces. -/
theorem exists_orthogonal_decomposition_isIrreducible [FiniteDimensional ℝ E]
    (G : Subgroup (E ≃ₗᵢ[ℝ] E)) :
    ∃ (k : ℕ) (V : Fin k → Submodule ℝ E),
      DirectSum.IsInternal V ∧
      OrthogonalFamily ℝ (fun i ↦ V i) (fun i ↦ (V i).subtypeₗᵢ) ∧
      (∀ i, 0 < Module.finrank ℝ (V i)) ∧
      ∀ i, IsIrreducibleInvariantSubmodule G (V i) := by
  have haux : ∀ n (U : Submodule ℝ E), Module.finrank ℝ U = n →
      IsGroupInvariantSubmodule G U →
      ∃ (k : ℕ) (V : Fin k → Submodule ℝ E),
        (⨆ i, V i) = U ∧
        OrthogonalFamily ℝ (fun i ↦ V i) (fun i ↦ (V i).subtypeₗᵢ) ∧
        ∀ i, IsIrreducibleInvariantSubmodule G (V i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hdim hU
      by_cases hU_bot : U = ⊥
      · subst hU_bot
        exact ⟨0, Fin.elim0, by simp, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
      · obtain ⟨W, hWU, hW_irr⟩ := exists_isIrreducibleInvariantSubmodule_le hU hU_bot
        let U' : Submodule ℝ E := Wᗮ ⊓ U
        have hU'_lt : U' < U := by
          refine lt_of_le_of_ne inf_le_right fun h_eq ↦ hW_irr.2.1 ?_
          have hW_orth : W ≤ Wᗮ := hWU.trans (h_eq ▸ inf_le_left)
          exact le_bot_iff.mp (le_trans (le_inf le_rfl hW_orth)
            (Submodule.inf_orthogonal_eq_bot W).le)
        have hfin_lt : Module.finrank ℝ U' < n :=
          hdim ▸ Submodule.finrank_lt_finrank_of_lt hU'_lt
        have hU'_inv : IsGroupInvariantSubmodule G U' :=
          fun g hg x hx ↦ ⟨Submodule.orthogonal_invariant_of_invariant hW_irr.1 g hg x hx.1,
            hU g hg x hx.2⟩
        obtain ⟨k, V', hV'_sup, hV'_orth, hV'_irr⟩ := ih _ hfin_lt U' rfl hU'_inv
        have hV'_le : ∀ i, V' i ≤ Wᗮ := fun i ↦
          (le_iSup V' i).trans (hV'_sup.le.trans inf_le_left)
        refine ⟨k + 1, Fin.cons W V', ?_, orthogonalFamily_cons hV'_orth hV'_le,
          Fin.cases hW_irr hV'_irr⟩
        rw [iSup_fin_cons, hV'_sup, Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hWU]
  obtain ⟨k, V, h_sup, h_orth, h_irr⟩ :=
    haux (Module.finrank ℝ (⊤ : Submodule ℝ E)) ⊤ rfl (fun _ _ _ _ ↦ trivial)
  have h_int : DirectSum.IsInternal V :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top V).mpr ⟨h_orth.independent, h_sup⟩
  refine ⟨k, V, h_int, h_orth, fun i ↦ ?_, h_irr⟩
  exact Nat.pos_of_ne_zero fun h0 ↦ (h_irr i).2.1 (Submodule.finrank_eq_zero.mp h0)

/-- In a nontrivial finite-dimensional real inner product space $E$, a subgroup $G \le O(E)$ acts
irreducibly if and only if every orthogonal decomposition of $E$ into positive-dimensional
$G$-invariant subspaces has a single component ($k = 1$). -/
theorem isIrreducibleSubgroup_iff_forall_decomposition_eq_one [FiniteDimensional ℝ E]
    [Nontrivial E] (G : Subgroup (E ≃ₗᵢ[ℝ] E)) :
    IsIrreducibleSubgroup G ↔
      ∀ (k : ℕ) (V : Fin k → Submodule ℝ E),
        DirectSum.IsInternal V →
        OrthogonalFamily ℝ (fun i ↦ V i) (fun i ↦ (V i).subtypeₗᵢ) →
        (∀ i, 0 < Module.finrank ℝ (V i)) →
        (∀ i, IsGroupInvariantSubmodule G (V i)) → k = 1 := by
  refine ⟨fun hG k V h_int h_orth h_pos h_inv ↦ ?_, fun h W hW ↦ ?_⟩
  · have htop_ne_bot : (⊤ : Submodule ℝ E) ≠ ⊥ := top_ne_bot
    rcases eq_or_ne k 0 with rfl | hk0
    · exfalso; apply htop_ne_bot
      have hsup := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top V).mp h_int |>.2
      simpa using hsup.symm
    · by_contra hk1
      have hk2 : 2 ≤ k := by omega
      have hV0_top : V ⟨0, by omega⟩ = ⊤ := by
        rcases hG (V ⟨0, by omega⟩) (h_inv ⟨0, by omega⟩) with hbot | htop
        · have h0 := h_pos ⟨0, by omega⟩
          rw [hbot, finrank_bot] at h0
          exact absurd h0 (lt_irrefl 0)
        · exact htop
      have hV1_top : V ⟨1, by omega⟩ = ⊤ := by
        rcases hG (V ⟨1, by omega⟩) (h_inv ⟨1, by omega⟩) with hbot | htop
        · have h1 := h_pos ⟨1, by omega⟩
          rw [hbot, finrank_bot] at h1
          exact absurd h1 (lt_irrefl 0)
        · exact htop
      have hdisj : Disjoint (V ⟨0, by omega⟩) (V ⟨1, by omega⟩) :=
        h_orth.independent.pairwiseDisjoint (by simp [Fin.ext_iff])
      rw [hV0_top, hV1_top, disjoint_self] at hdisj
      exact htop_ne_bot hdisj
  · by_cases hW_bot : W = ⊥
    · exact Or.inl hW_bot
    · by_cases hW_top : W = ⊤
      · exact Or.inr hW_top
      · exfalso
        have hW_orth_ne : Wᗮ ≠ ⊥ := fun hbot ↦ hW_top <| by
          have hsup := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := W)
          rwa [hbot, sup_bot_eq] at hsup
        let V : Fin 2 → Submodule ℝ E := ![W, Wᗮ]
        have h_orth : OrthogonalFamily ℝ (fun i ↦ V i) (fun i ↦ (V i).subtypeₗᵢ) := by
          intro i j hij v w
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact Submodule.inner_right_of_mem_orthogonal v.property w.property
          · exact Submodule.inner_left_of_mem_orthogonal w.property v.property
          · exact absurd rfl hij
        have h_sup : (⨆ i, V i) = ⊤ := by
          refine le_antisymm (iSup_le fun i ↦ by fin_cases i <;> exact le_top) ?_
          rw [← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := W)]
          exact sup_le (le_iSup V 0) (le_iSup V 1)
        have h_int : DirectSum.IsInternal V :=
          (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top V).mpr
            ⟨h_orth.independent, h_sup⟩
        have h_pos : ∀ i, 0 < Module.finrank ℝ (V i) := fun i ↦ by
          fin_cases i
          · exact Nat.pos_of_ne_zero fun h0 ↦ hW_bot (Submodule.finrank_eq_zero.mp h0)
          · exact Nat.pos_of_ne_zero fun h0 ↦ hW_orth_ne (Submodule.finrank_eq_zero.mp h0)
        have h_inv : ∀ i, IsGroupInvariantSubmodule G (V i) := fun i ↦ by
          fin_cases i
          · exact hW
          · exact Submodule.orthogonal_invariant_of_invariant hW
        exact absurd (h 2 V h_int h_orth h_pos h_inv) (by omega)

end OrthogonalIrreducibleDecomposition

/-! ### Centroids, orthogonal equivariance, and interiority -/

section Centroid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- The centroid of a subset $K \subseteq E$, defined as
$\mathrm{vol}(K)^{-1} \int_K x \, dx$. -/
noncomputable def centroid (K : Set E) : E := (volume.real K)⁻¹ • ∫ x in K, x

/-- Definitional unfolding of `Convex.centroid`. -/
theorem centroid_def (K : Set E) : centroid K = (volume.real K)⁻¹ • ∫ x in K, x := rfl

@[simp] theorem centroid_empty : centroid (∅ : Set E) = 0 := by simp [centroid]

/-- Orthogonal transformations preserve the set integral $\int_K x \, dx$ for any finite-dimensional
additive Haar volume measure. -/
theorem setIntegral_image_linearIsometryEquiv [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (g : E ≃ₗᵢ[ℝ] E) (K : Set E) :
    ∫ y in g '' K, y = g (∫ x in K, x) := by
  have hmp : MeasurePreserving g volume volume :=
    ⟨g.continuous.measurable, by
      ext s hs
      rw [Measure.map_apply g.continuous.measurable hs]
      have hpre : g ⁻¹' s = g.symm '' s := (g.symm.toEquiv.image_eq_preimage_symm s).symm
      rw [hpre, addHaar_image_linearIsometryEquiv]⟩
  rw [hmp.setIntegral_image_emb g.toHomeomorph.measurableEmbedding (fun z ↦ z) K]
  exact g.toLinearIsometry.integral_comp_comm (fun x ↦ x)

/-- Equivariance of the centroid under orthogonal transformations:
$\mathrm{centroid}(g(K)) = g(\mathrm{centroid}(K))$. -/
@[simp] theorem centroid_image_linearIsometryEquiv [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (g : E ≃ₗᵢ[ℝ] E) (K : Set E) :
    centroid (g '' K) = g (centroid K) := by
  rw [centroid_def, centroid_def, Measure.real, addHaar_image_linearIsometryEquiv,
    ← Measure.real, setIntegral_image_linearIsometryEquiv, g.map_smul]

/-- If $K \subseteq E$ is $G$-invariant, then its centroid is fixed by every element of $G$. -/
theorem IsGroupInvariantSet.centroid_fixed [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {G : Subgroup (E ≃ₗᵢ[ℝ] E)} {K : Set E}
    (hK : IsGroupInvariantSet G K) {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ G) :
    g (centroid K) = centroid K := by
  rw [← centroid_image_linearIsometryEquiv, hK.image_eq hg]

/-- If $K \subseteq E$ is $G$-invariant and $G \le O(E)$ has no nonzero fixed point, then
`centroid K = 0`. -/
theorem IsGroupInvariantSet.centroid_eq_zero_of_hasNoNonzeroFixedPoint [FiniteDimensional ℝ E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} {K : Set E} (hK : IsGroupInvariantSet G K)
    (hG : HasNoNonzeroFixedPoint G) : centroid K = 0 :=
  hG.eq_zero_of_fixed fun _ hg ↦ hK.centroid_fixed hg

/-- The centroid of a compact convex set $K \subseteq E$ with nonempty interior lies in
`interior K`. -/
theorem centroid_mem_interior [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {K : Set E} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) (hK_int : (_root_.interior K).Nonempty) :
    centroid K ∈ _root_.interior K := by
  by_contra hnot
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK_conv.interior isOpen_interior hnot
  have hcl : _root_.closure (_root_.interior K) = K := by
    rw [hK_conv.closure_interior_eq_closure_of_nonempty_interior hK_int,
      hK_comp.isClosed.closure_eq]
  have hle : ∀ x ∈ K, f x ≤ f (centroid K) := fun x hx ↦ by
    rw [← hcl] at hx
    exact closure_minimal (fun y hy ↦ (hf y hy).le)
      (isClosed_le f.continuous continuous_const) hx
  have hvol_int_pos : 0 < volume (_root_.interior K) := isOpen_interior.measure_pos volume hK_int
  have hvol_pos : 0 < volume.real K :=
    ENNReal.toReal_pos (hvol_int_pos.trans_le (measure_mono interior_subset)).ne'
      hK_comp.measure_lt_top.ne
  have hint_id : IntegrableOn (fun x : E ↦ x) K volume :=
    continuous_id.continuousOn.integrableOn_compact hK_comp
  have hint_const : IntegrableOn (fun _ : E ↦ f (centroid K)) K volume :=
    integrableOn_const hK_comp.measure_lt_top.ne
  have hint_f : IntegrableOn (fun x : E ↦ f x) K volume :=
    f.continuous.continuousOn.integrableOn_compact hK_comp
  have hg_int : IntegrableOn (fun x : E ↦ f (centroid K) - f x) K volume := hint_const.sub hint_f
  have hg_pos_interior : 0 < ∫ x in _root_.interior K, (f (centroid K) - f x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_interior fun x hx ↦ sub_nonneg.mpr (hf x hx).le)
      (hg_int.mono_set interior_subset)]
    have hsub : _root_.interior K ⊆
        Function.support (fun x : E ↦ f (centroid K) - f x) ∩ _root_.interior K :=
      fun x hx ↦ ⟨sub_ne_zero.mpr (hf x hx).ne', hx⟩
    exact hvol_int_pos.trans_le (measure_mono hsub)
  have hg_pos : 0 < ∫ x in K, (f (centroid K) - f x) :=
    hg_pos_interior.trans_le (setIntegral_mono_set hg_int
      (ae_restrict_of_forall_mem hK_comp.isClosed.measurableSet fun x hx ↦
        sub_nonneg.mpr (hle x hx)) interior_subset.eventuallySubset)
  have hzero : ∫ x in K, (f (centroid K) - f x) = 0 := by
    rw [integral_sub hint_const hint_f, setIntegral_const, smul_eq_mul,
      f.integral_comp_comm hint_id]
    have hfc : f (∫ x in K, x) = volume.real K * f (centroid K) := by
      calc f (∫ x in K, x)
        _ = f (volume.real K • centroid K) := by
            rw [centroid_def, smul_smul, mul_inv_cancel₀ hvol_pos.ne', one_smul]
        _ = volume.real K * f (centroid K) := by rw [f.map_smul, smul_eq_mul]
    linarith
  linarith

/-- If $K \subseteq E$ is a $G$-invariant compact convex set with nonempty interior and $G \le O(E)$
has no nonzero fixed point, then $0 \in \mathrm{int}(K)$. -/
theorem IsGroupInvariantSet.zero_mem_interior_of_hasNoNonzeroFixedPoint [FiniteDimensional ℝ E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} {K : Set E} (hK_inv : IsGroupInvariantSet G K)
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_int : (_root_.interior K).Nonempty)
    (hG : HasNoNonzeroFixedPoint G) : (0 : E) ∈ _root_.interior K := by
  rw [← hK_inv.centroid_eq_zero_of_hasNoNonzeroFixedPoint hG]
  exact centroid_mem_interior hK_conv hK_comp hK_int

end Centroid

/-! ### Haar probability measure and measure characterization on closed orthogonal subgroups -/

section OrthogonalHaarMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isMulRightInvariant_haarMeasure_of_eq_univ {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (K₀ : TopologicalSpace.PositiveCompacts H) (hK₀ : (K₀ : Set H) = univ) :
    Measure.IsMulRightInvariant (Measure.haarMeasure K₀) := by
  let μ := Measure.haarMeasure K₀
  have hprob : IsProbabilityMeasure μ := ⟨by rw [← hK₀]; exact Measure.haarMeasure_self⟩
  refine ⟨fun g ↦ ?_⟩
  have hprob_map : IsProbabilityMeasure (Measure.map (· * g) μ) :=
    ⟨by rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  refine ((Measure.haarMeasure_eq_iff K₀ (Measure.map (· * g) μ)).mpr ?_).symm
  rw [hK₀, measure_univ]

/-- The normalized Borel Haar probability measure on a closed subgroup $G \le O(E)$ of a
finite-dimensional real normed space $E$. -/
noncomputable def IsClosedOrthogonalSubgroup.haarMeasure
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsClosedOrthogonalSubgroup G) : Measure G :=
  Measure.haarMeasure
    { carrier := univ
      isCompact' := @CompactSpace.isCompact_univ G _ hG.compactSpace
      interior_nonempty' := by rw [interior_univ]; exact ⟨1, trivial⟩ }

/-- The normalized Haar measure on a closed subgroup $G \le O(E)$ is left-invariant. -/
scoped instance IsClosedOrthogonalSubgroup.isMulLeftInvariant_haarMeasure
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsClosedOrthogonalSubgroup G) :
    Measure.IsMulLeftInvariant hG.haarMeasure :=
  Measure.isMulLeftInvariant_haarMeasure _

/-- The normalized Haar measure on a closed subgroup $G \le O(E)$ is a probability measure. -/
scoped instance IsClosedOrthogonalSubgroup.isProbabilityMeasure_haarMeasure
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsClosedOrthogonalSubgroup G) :
    IsProbabilityMeasure hG.haarMeasure :=
  ⟨Measure.haarMeasure_self⟩

/-- The normalized Haar measure on a closed subgroup $G \le O(E)$ is right-invariant. -/
scoped instance IsClosedOrthogonalSubgroup.isMulRightInvariant_haarMeasure
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsClosedOrthogonalSubgroup G) :
    Measure.IsMulRightInvariant hG.haarMeasure := by
  have : CompactSpace G := hG.compactSpace
  exact isMulRightInvariant_haarMeasure_of_eq_univ _ rfl

/-- The normalized Haar measure on a closed subgroup $G \le O(E)$ gives positive measure to every
nonempty open subset of $G$. -/
scoped instance IsClosedOrthogonalSubgroup.isOpenPosMeasure_haarMeasure
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsClosedOrthogonalSubgroup G) :
    Measure.IsOpenPosMeasure hG.haarMeasure := by
  have : CompactSpace G := hG.compactSpace
  have : Measure.IsHaarMeasure hG.haarMeasure := Measure.isHaarMeasure_haarMeasure _
  infer_instance

variable (E) in
/-- The normalized Borel Haar probability measure on the full orthogonal group $O(E)$ of a
finite-dimensional real normed space $E$. -/
noncomputable def orthogonalHaarMeasure : Measure (E ≃ₗᵢ[ℝ] E) :=
  Measure.haarMeasure
    { carrier := univ
      isCompact' := isCompact_univ
      interior_nonempty' := by rw [interior_univ]; exact ⟨1, trivial⟩ }

/-- The normalized Haar measure on $O(E)$ is left-invariant. -/
scoped instance isMulLeftInvariant_orthogonalHaarMeasure :
    Measure.IsMulLeftInvariant (orthogonalHaarMeasure E) :=
  Measure.isMulLeftInvariant_haarMeasure _

/-- The normalized Haar measure on $O(E)$ is a probability measure. -/
scoped instance isProbabilityMeasure_orthogonalHaarMeasure :
    IsProbabilityMeasure (orthogonalHaarMeasure E) :=
  ⟨Measure.haarMeasure_self⟩

/-- The normalized Haar measure on $O(E)$ is right-invariant. -/
scoped instance isMulRightInvariant_orthogonalHaarMeasure :
    Measure.IsMulRightInvariant (orthogonalHaarMeasure E) :=
  isMulRightInvariant_haarMeasure_of_eq_univ _ rfl

/-- The normalized Haar measure on $O(E)$ gives positive measure to every nonempty open subset. -/
scoped instance isOpenPosMeasure_orthogonalHaarMeasure :
    Measure.IsOpenPosMeasure (orthogonalHaarMeasure E) := by
  have : Measure.IsHaarMeasure (orthogonalHaarMeasure E) := Measure.isHaarMeasure_haarMeasure _
  infer_instance

/-- The $G$-averaged function $\bar{f}(u) = \int_G f(h u) \, d\nu(h)$ on the unit sphere, where
$\nu$ is the normalized Haar measure on the closed subgroup $G \le O(E)$. -/
noncomputable def IsClosedOrthogonalSubgroup.averageSphereFun
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsClosedOrthogonalSubgroup G)
    (f : sphere (0 : E) 1 → ℝ) (u : sphere (0 : E) 1) : ℝ :=
  ∫ h : G, f (toHomeomorphSphere h.val u) ∂hG.haarMeasure

/-- Explicit integral formula for `hG.averageSphereFun f u`. -/
theorem IsClosedOrthogonalSubgroup.averageSphereFun_apply
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsClosedOrthogonalSubgroup G)
    (f : sphere (0 : E) 1 → ℝ) (u : sphere (0 : E) 1) :
    hG.averageSphereFun f u = ∫ h : G, f (toHomeomorphSphere h.val u) ∂hG.haarMeasure := rfl

/-- If $f : S(E) \to \mathbb{R}$ is continuous, then its $G$-average `hG.averageSphereFun f` is
continuous on the unit sphere. -/
theorem IsClosedOrthogonalSubgroup.continuous_averageSphereFun
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsClosedOrthogonalSubgroup G)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    Continuous (hG.averageSphereFun f) := by
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine continuous_of_dominated (bound := fun _ : G ↦ C)
    (fun u ↦ (hf.comp (continuous_toHomeomorphSphere_prod.comp
      (continuous_subtypeVal.prodMk (continuous_const (y := u))))).aestronglyMeasurable)
    (fun u ↦ Filter.Eventually.of_forall fun h ↦ hC (toHomeomorphSphere h.val u) (mem_univ _))
    (integrable_const C)
    (Filter.Eventually.of_forall fun h ↦ hf.comp (toHomeomorphSphere h.val).continuous)

/-- For any function $f : S(E) \to \mathbb{R}$, the $G$-averaged function
`hG.averageSphereFun f` is $G$-invariant. -/
theorem IsClosedOrthogonalSubgroup.isGroupInvariantSphereFun_averageSphereFun
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsClosedOrthogonalSubgroup G)
    (f : sphere (0 : E) 1 → ℝ) :
    IsGroupInvariantSphereFun G (hG.averageSphereFun f) := by
  rw [isGroupInvariantSphereFun_iff]
  intro k hk u
  rw [averageSphereFun_apply, averageSphereFun_apply]
  have heq : (fun h : G ↦ f (toHomeomorphSphere h.val (toHomeomorphSphere k u))) =
      fun h : G ↦ f (toHomeomorphSphere (h * ⟨k, hk⟩).val u) := by
    ext h; simp [Subgroup.coe_mul]
  rw [heq]
  exact integral_mul_right_eq_self (fun h : G ↦ f (toHomeomorphSphere h.val u)) ⟨k, hk⟩

/-- If $f : S(E) \to \mathbb{R}$ is already $G$-invariant, then `hG.averageSphereFun f = f`. -/
theorem IsClosedOrthogonalSubgroup.averageSphereFun_eq_self_of_isGroupInvariantSphereFun
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsClosedOrthogonalSubgroup G)
    {f : sphere (0 : E) 1 → ℝ} (hf : IsGroupInvariantSphereFun G f) :
    hG.averageSphereFun f = f := by
  ext u
  have heq : (fun h : G ↦ f (toHomeomorphSphere h.val u)) = fun _ : G ↦ f u :=
    funext fun h ↦ hf.apply_eq h.property u
  simp [averageSphereFun_apply, heq]

@[simp] theorem IsClosedOrthogonalSubgroup.averageSphereFun_const
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsClosedOrthogonalSubgroup G) (c : ℝ) :
    hG.averageSphereFun (fun _ ↦ c) = fun _ ↦ c :=
  hG.averageSphereFun_eq_self_of_isGroupInvariantSphereFun (isGroupInvariantSphereFun_const G c)

/-- If $G \le O(E)$ is a closed subgroup and $\mu$ is a $G$-invariant finite Borel measure on
$S(E)$, then $\int_{S(E)} (\mathrm{avg}_G f) \, d\mu = \int_{S(E)} f \, d\mu$ for every
continuous $f : S(E) \to \mathbb{R}$. -/
theorem IsClosedOrthogonalSubgroup.integral_averageSphereFun_eq
    [MeasurableSpace E] [BorelSpace E] {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    (hG : IsClosedOrthogonalSubgroup G) {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]
    (hμ : IsGroupInvariantMeasure G μ) {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    ∫ u, hG.averageSphereFun f u ∂μ = ∫ v, f v ∂μ := by
  have : CompactSpace G := hG.compactSpace
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hcont : Continuous (Function.uncurry
      (fun (u : sphere (0 : E) 1) (h : G) ↦ f (toHomeomorphSphere h.val u))) :=
    (continuous_comp_toHomeomorphSphere_prod G hf).comp continuous_swap
  calc ∫ u, hG.averageSphereFun f u ∂μ
    _ = ∫ u, (∫ h : G, f (toHomeomorphSphere h.val u) ∂hG.haarMeasure) ∂μ := rfl
    _ = ∫ h : G, (∫ u, f (toHomeomorphSphere h.val u) ∂μ) ∂hG.haarMeasure :=
      integral_integral_swap_of_hasCompactSupport hcont (HasCompactSupport.of_compactSpace _)
    _ = ∫ _ : G, (∫ v, f v ∂μ) ∂hG.haarMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall fun h ↦
        hμ.integral_comp_toHomeomorphSphere h.property f)
    _ = ∫ v, f v ∂μ := by simp

/-- Characterization of equality of $G$-invariant finite Borel measures on $S(E)$:
for a closed subgroup $G \le O(E)$ and $G$-invariant finite Borel measures $\mu_1, \mu_2$ on
$S(E)$, $\mu_1 = \mu_2$ if and only if $\int_{S(E)} f \, d\mu_1 = \int_{S(E)} f \, d\mu_2$ for
every $G$-invariant continuous function $f \in C(S(E), \mathbb{R})$. -/
theorem IsClosedOrthogonalSubgroup.measure_eq_iff_forall_isGroupInvariantSphereFun
    [MeasurableSpace E] [BorelSpace E] {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    (hG : IsClosedOrthogonalSubgroup G) {μ₁ μ₂ : Measure (sphere (0 : E) 1)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : IsGroupInvariantMeasure G μ₁) (hμ₂ : IsGroupInvariantMeasure G μ₂) :
    μ₁ = μ₂ ↔ ∀ f : C(sphere (0 : E) 1, ℝ),
      IsGroupInvariantSphereFun G f → ∫ u, f u ∂μ₁ = ∫ u, f u ∂μ₂ := by
  refine ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ ↦ ?_⟩
  rw [← hG.integral_averageSphereFun_eq hμ₁ ψ.continuous,
    ← hG.integral_averageSphereFun_eq hμ₂ ψ.continuous]
  exact h ⟨hG.averageSphereFun ψ, hG.continuous_averageSphereFun ψ.continuous⟩
    (hG.isGroupInvariantSphereFun_averageSphereFun ψ)

end OrthogonalHaarMeasure

/-! ### Non-vacuity and negative witnesses -/

section Witnesses

private noncomputable def so2OfUnit (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![c * x 0 - s * x 1, s * x 0 + c * x 1]
  invFun x := WithLp.toLp 2 ![c * x 0 + s * x 1, -s * x 0 + c * x 1]
  left_inv x := by
    ext i; fin_cases i <;> dsimp <;>
      first | linear_combination x 0 * h | linear_combination x 1 * h
  right_inv x := by
    ext i; fin_cases i <;> dsimp <;>
      first | linear_combination x 0 * h | linear_combination x 1 * h
  map_add' x y := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> dsimp <;> ring
  norm_map' x := by
    change ‖(WithLp.toLp 2 ![c * x 0 - s * x 1, s * x 0 + c * x 1] :
      EuclideanSpace ℝ (Fin 2))‖ = ‖x‖
    simp only [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    exact congr_arg Real.sqrt (by linear_combination ((x 0) ^ 2 + (x 1) ^ 2) * h)

private def rationalOrthogonalSubgroup :
    Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) where
  carrier := {g |
    ∀ x, (∀ i : Fin 2, x i ∈ range ((↑) : ℚ → ℝ)) ↔ (∀ i : Fin 2, g x i ∈ range ((↑) : ℚ → ℝ))}
  one_mem' _ := Iff.rfl
  mul_mem' {g h} hg hh x := (hh x).trans (hg (h x))
  inv_mem' {g} hg x := by simpa using (hg (g.symm x)).symm

/-- Negative witness: there exists a subgroup of $O(\mathbb{R}^2)$ (the rational orthogonal
subgroup) that is not closed in the operator-norm topology. -/
theorem exists_not_isClosedOrthogonalSubgroup :
    ∃ G : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)),
      ¬ IsClosedOrthogonalSubgroup G := by
  refine ⟨rationalOrthogonalSubgroup, fun hG ↦ ?_⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 ![(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)]
  have hγ_cont : Continuous γ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    have hd : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t ↦ by positivity
    fin_cases i <;> dsimp <;> fun_prop (disch := exact hd _)
  let orb : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun g : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      g (EuclideanSpace.single 0 1)) '' (rationalOrthogonalSubgroup : Set _)
  have hrat_sub : range ((↑) : ℚ → ℝ) ⊆ γ ⁻¹' orb := by
    rintro _ ⟨q, rfl⟩
    let c : ℝ := (1 - (q : ℝ) ^ 2) / (1 + (q : ℝ) ^ 2)
    let s : ℝ := 2 * (q : ℝ) / (1 + (q : ℝ) ^ 2)
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      have hd : 1 + (q : ℝ) ^ 2 ≠ 0 := by positivity
      dsimp [c, s]; rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hd)]; ring
    have hpres : ∀ {c' s' : ℝ} (h' : c' ^ 2 + s' ^ 2 = 1),
        c' ∈ range ((↑) : ℚ → ℝ) → s' ∈ range ((↑) : ℚ → ℝ) →
        ∀ x, (∀ i : Fin 2, x i ∈ range ((↑) : ℚ → ℝ)) →
          ∀ i : Fin 2, so2OfUnit c' s' h' x i ∈ range ((↑) : ℚ → ℝ) := by
      rintro c' s' h' ⟨qc, rfl⟩ ⟨qs, rfl⟩ x hx i
      obtain ⟨qx0, hqx0⟩ := hx 0; obtain ⟨qx1, hqx1⟩ := hx 1
      fin_cases i
      · exact ⟨qc * qx0 - qs * qx1, by simp [so2OfUnit, ← hqx0, ← hqx1]⟩
      · exact ⟨qs * qx0 + qc * qx1, by simp [so2OfUnit, ← hqx0, ← hqx1]⟩
    have hc_rat : c ∈ range ((↑) : ℚ → ℝ) := ⟨(1 - q ^ 2) / (1 + q ^ 2), by push_cast; rfl⟩
    have hs_rat : s ∈ range ((↑) : ℚ → ℝ) := ⟨2 * q / (1 + q ^ 2), by push_cast; rfl⟩
    have hmemG : so2OfUnit c s hcs ∈ rationalOrthogonalSubgroup := fun x ↦ by
      refine ⟨hpres hcs hc_rat hs_rat x, fun hx ↦ ?_⟩
      have hs_neg : -s ∈ range ((↑) : ℚ → ℝ) := ⟨-(2 * q / (1 + q ^ 2)), by push_cast; rfl⟩
      have hsymm := hpres (by linear_combination hcs) hc_rat hs_neg (so2OfUnit c s hcs x) hx
      have hsymm_eq : (so2OfUnit c s hcs).symm = so2OfUnit c (-s) (by linear_combination hcs) := by
        ext y j; fin_cases j
        · change c * y 0 + s * y 1 = c * y 0 - (-s) * y 1; ring
        · rfl
      rw [← hsymm_eq, LinearIsometryEquiv.symm_apply_apply] at hsymm; exact hsymm
    refine ⟨so2OfUnit c s hcs, hmemG, ?_⟩
    ext i; fin_cases i <;> simp [so2OfUnit, γ, c, s]
  have hpre_closed : IsClosed (γ ⁻¹' orb) := by
    have horb : IsClosed orb :=
      (hG.isCompact.image (continuous_linearIsometryEquiv_apply_prod.comp
        (continuous_id.prodMk continuous_const))).isClosed
    exact horb.preimage hγ_cont
  have huniv : γ ⁻¹' orb = univ := by
    have := closure_minimal hrat_sub hpre_closed
    rw [Rat.denseRange_cast.closure_eq] at this; exact univ_subset_iff.mp this
  rcases (huniv ▸ mem_univ (Real.sqrt 2) : Real.sqrt 2 ∈ γ ⁻¹' orb) with ⟨g, hg, hge⟩
  have hge' : g (EuclideanSpace.single 0 1) = γ (Real.sqrt 2) := hge
  have he0_rat : ∀ i : Fin 2, (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) i ∈
      range ((↑) : ℚ → ℝ) := fun i ↦ by fin_cases i <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
  rcases hge' ▸ (hg _).mp he0_rat 1 with ⟨q, hq⟩
  have hval : γ (Real.sqrt 2) 1 = 2 * Real.sqrt 2 / 3 := by
    change 2 * Real.sqrt 2 / (1 + (Real.sqrt 2) ^ 2) = 2 * Real.sqrt 2 / 3
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [hval] at hq
  exact irrational_sqrt_two ⟨3 * q / 2, by push_cast; linarith⟩

/-- Positive witness: `⊤ ≤ O(E)` has no nonzero fixed point on any real normed space `E`. -/
theorem hasNoNonzeroFixedPoint_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasNoNonzeroFixedPoint (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E)) := fun x hx ↦ by
  have hneg : (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) x = x :=
    hx (LinearIsometryEquiv.neg ℝ) (Subgroup.mem_top _)
  have h2 : (2 : ℝ) • x = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Positive witness: the closed unit ball `closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` has
centroid `0 ∈ interior (closedBall 0 1)`. -/
theorem centroid_closedBall_zero_euclideanTwo :
    centroid (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        _root_.interior (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨(isGroupInvariantSet_closedBall_zero ⊤ 1).centroid_eq_zero_of_hasNoNonzeroFixedPoint
    hasNoNonzeroFixedPoint_top,
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 one_pos)⟩

end Witnesses

end Convex
