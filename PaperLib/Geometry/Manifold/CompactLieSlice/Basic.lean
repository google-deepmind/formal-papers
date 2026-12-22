module

public import TauCeti.Geometry.Manifold.GroupAction.Orbit
public import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation
public import TauCeti.RepresentationTheory.Continuous.Subrepresentation

import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp

/-!
# Orbit Normal Spaces and Linear Isotropy Representations

For a smooth left action of a real Lie group `G` on a smooth manifold `X` and a point `x : X`,
the evaluation of fundamental vector fields spans the **orbit tangent subspace**
`Manifold.orbitTangentSubspace IG IX G x ≤ TangentSpace IX x`. Its quotient
`Manifold.OrbitNormalSpace IG IX G x` is the intrinsic normal space to the orbit at `x`.

This module develops the intrinsic linear isotropy representation on `OrbitNormalSpace` and basic
equivariant orbit-quotient homeomorphisms:

1. **Orbit tangent space and isotropy tangent representation**: every element
   `h ∈ MulAction.stabilizer G x` preserves `orbitTangentSubspace IG IX G x` under
   `Manifold.isotropyTangentRepresentation IG IX G x`.
2. **Intrinsic orbit normal space and normal representation**: the quotient
   `Manifold.OrbitNormalSpace IG IX G x` carries a Hausdorff finite-dimensional real vector space
   topology (when `EX` is finite-dimensional), the descended continuous linear representation
   `Manifold.normalRepresentation IG IX G x`, and a jointly continuous `ℝ`-linear `MulAction` of
   `MulAction.stabilizer G x`.
3. **Equivariant and free-stabilizer orbit quotients**: any `H`-equivariant homeomorphism induces
   a homeomorphism on `MulAction.orbitRel.Quotient`
   (`Manifold.orbitRelQuotientHomeomorphOfEquivariant`), and at a free point
   `MulAction.stabilizer G x = ⊥` the isotropy quotient of `OrbitNormalSpace` reduces canonically
   to `OrbitNormalSpace` (`Manifold.orbitRelQuotientHomeomorphOfStabilizerEqBot`).

## Main declarations

- `Manifold.orbitTangentSubspace`, `Manifold.orbitTangentSubspace_def`,
  `Manifold.mem_orbitTangentSubspace_iff`,
  `Manifold.finrank_orbitTangentSubspace_add_finrank_isotropy`.
- `Manifold.isotropyTangentRepresentation`, `Manifold.isotropyTangentRepresentation_def`,
  `Manifold.continuous_isotropyTangentRepresentation`,
  `Manifold.isotropyTangentRepresentation_apply_eq_mfderiv`,
  `Manifold.mfderiv_smul_mem_orbitTangentSubspace`,
  `Manifold.isotropyTangentRepresentation_mem_orbitTangentSubspace`.
- `Manifold.OrbitNormalSpace`, `Manifold.t2Space_quotient_orbitTangentSubspace`,
  `Manifold.mkOrbitNormal`, `Manifold.orbitNormalSpaceEquivQuotient`,
  `Manifold.mkOrbitNormal_surjective`, `Manifold.isOpenQuotientMap_mkOrbitNormal`,
  `Manifold.ker_mkOrbitNormal`, `Manifold.mkOrbitNormal_eq_zero_iff`,
  `Manifold.mkOrbitNormal_eq_iff`,
  `Manifold.finrank_orbitTangentSubspace_add_finrank_orbitNormalSpace`.
- `Manifold.normalRepresentation`, `Manifold.normalRepresentation_def`,
  `Manifold.normalRepresentation_apply`, `Manifold.smul_mkOrbitNormal`,
  `Manifold.continuous_normalRepresentation`.
- `Manifold.orbitRelQuotientHomeomorphOfEquivariant`,
  `Manifold.orbitRelQuotientHomeomorphOfSubsingleton`,
  `Manifold.orbitRelQuotientHomeomorphOfStabilizerEqBot`.

## References

* Anton Ayzenberg, Dmitry Gugnin, *On actions of tori and quaternionic tori on products of
  spheres*, arXiv:2309.05611 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function Manifold Module Set Topology
open scoped ContDiff Manifold

namespace Manifold

open TauCeti TauCeti.Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Orbit tangent space and intrinsic orbit normal space -/

section OrbitNormal

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [CompleteSpace EX]
  {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX)
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  [MulAction G X] [ContMDiffSMul IG IX ∞ G X]

/-- The **orbit tangent subspace** `T_x (G • x) ≤ TangentSpace IX x` at `x : X`, defined as the
image of the fundamental infinitesimal action of `GroupLieAlgebra IG G` at `x`. -/
@[expose] def orbitTangentSubspace (x : X) : Submodule ℝ (TangentSpace IX x) :=
  (InfinitesimalAction.fundamental IG G IX X).orbitTangent x

theorem orbitTangentSubspace_def (x : X) :
    orbitTangentSubspace IG IX G x =
      (InfinitesimalAction.fundamental IG G IX X).orbitTangent x :=
  rfl

@[simp]
theorem mem_orbitTangentSubspace_iff {x : X} {v : TangentSpace IX x} :
    v ∈ orbitTangentSubspace IG IX G x ↔
      ∃ ξ : GroupLieAlgebra IG G, fundamentalVectorField IX ξ x = v := by
  rw [orbitTangentSubspace_def, InfinitesimalAction.mem_orbitTangent_iff]
  simp only [InfinitesimalAction.fundamental_apply]

/-- Rank–nullity for the fundamental evaluation map at `x`:
`finrank (orbitTangentSubspace IG IX G x) + finrank (isotropy x) = finrank EG`. -/
theorem finrank_orbitTangentSubspace_add_finrank_isotropy [FiniteDimensional ℝ EG] (x : X) :
    Module.finrank ℝ (orbitTangentSubspace IG IX G x) +
      Module.finrank ℝ ((InfinitesimalAction.fundamental IG G IX X).isotropy x) =
      Module.finrank ℝ EG := by
  have h := (InfinitesimalAction.fundamental IG G IX X).finrank_orbitTangent_add_finrank_isotropy x
  have heq : Module.finrank ℝ (GroupLieAlgebra IG G) = Module.finrank ℝ EG :=
    LinearEquiv.finrank_eq
      ((groupLieAlgebraEquivModelVectorSpace (I := IG) (G := G)) : GroupLieAlgebra IG G ≃ₗ[ℝ] EG)
  rwa [← orbitTangentSubspace_def, heq] at h

/-- The canonical continuous representation of `MulAction.stabilizer G x` on `TangentSpace IX x`
acting by `mfderiv IX IX (h • ·) x`. -/
@[expose] def isotropyTangentRepresentation (x : X) :
    ContRepresentation ℝ (MulAction.stabilizer G x) (TangentSpace IX x) :=
  tangentRepresentation (I := IX) (𝕜 := ℝ) fun g _ ↦
    ((ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IX) (n := ∞) g).contMDiffAt
      ).mdifferentiableAt (by simp)

omit [CompleteSpace EG] [CompleteSpace EX] [LieGroup IG ∞ G] [IsManifold IX ∞ X] in
theorem isotropyTangentRepresentation_def (x : X) :
    isotropyTangentRepresentation IG IX G x =
      tangentRepresentation (I := IX) (𝕜 := ℝ) fun g _ ↦
        ((ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IX) (n := ∞) g).contMDiffAt
          ).mdifferentiableAt (by simp) :=
  rfl

omit [CompleteSpace EG] [CompleteSpace EX] in
/-- Continuity of `isotropyTangentRepresentation IG IX G x` in the group element. -/
theorem continuous_isotropyTangentRepresentation (x : X) :
    Continuous (isotropyTangentRepresentation IG IX G x) := by
  rw [isotropyTangentRepresentation_def]
  exact continuous_tangentRepresentation IG fun g _ ↦
    ((ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IX) (n := ∞) g).contMDiffAt
      ).mdifferentiableAt (by simp)

omit [CompleteSpace EG] [CompleteSpace EX] [LieGroup IG ∞ G] [IsManifold IX ∞ X] in
/-- In model-space coordinates, `isotropyTangentRepresentation IG IX G x h` acts as
`mfderiv IX IX (h • ·) x`. -/
theorem isotropyTangentRepresentation_apply_eq_mfderiv (x : X)
    (h : MulAction.stabilizer G x) (v : EX) :
    (isotropyTangentRepresentation IG IX G x h v : EX) =
      (mfderiv IX IX (fun y : X ↦ (h : G) • y) x v : EX) := by
  rw [isotropyTangentRepresentation_def, tangentRepresentation_apply]
  rfl

/-- For every `h : G`, the differential `mfderiv IX IX (h • ·) x` maps the orbit tangent subspace
at `x` into the orbit tangent subspace at `h • x`. -/
theorem mfderiv_smul_mem_orbitTangentSubspace (h : G) {x : X} {v : TangentSpace IX x}
    (hv : v ∈ orbitTangentSubspace IG IX G x) :
    mfderiv IX IX (fun y : X ↦ h • y) x v ∈ orbitTangentSubspace IG IX G (h • x) := by
  rw [mem_orbitTangentSubspace_iff] at hv ⊢
  obtain ⟨ξ, rfl⟩ := hv
  have hconj : ContMDiff IG IG ∞ (fun g : G ↦ h * g * h⁻¹) :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hcomm :
      ((fun y : X ↦ h • y) ∘ fun g : G ↦ g • x) =
        (fun g : G ↦ g • (h • x)) ∘ fun g : G ↦ h * g * h⁻¹ := by
    ext g
    simp [mul_smul]
  have h1 : mfderiv IX IX (fun y : X ↦ h • y) x (fundamentalVectorField IX ξ x) =
      mfderiv IG IX ((fun y : X ↦ h • y) ∘ fun g : G ↦ g • x) 1 ξ := by
    rw [fundamentalVectorField_apply]
    exact (mfderiv_comp_apply_of_eq (1 : G)
      (((ContMDiffSMul.contMDiff_const_smul (I := IG) (I' := IX) (n := ∞) h).contMDiffAt
        ).mdifferentiableAt (by simp))
      (ContMDiffSMul.mdifferentiableAt_smul_const (I := IG) (I' := IX) (n := ∞) (by simp) x 1)
        (one_smul G x) ξ).symm
  let ξ' : GroupLieAlgebra IG G := mfderiv IG IG (fun g : G ↦ h * g * h⁻¹) 1 ξ
  have h2 : mfderiv IG IX ((fun g : G ↦ g • (h • x)) ∘ fun g : G ↦ h * g * h⁻¹) 1 ξ =
      fundamentalVectorField IX ξ' (h • x) := by
    rw [fundamentalVectorField_apply]
    exact mfderiv_comp_apply_of_eq (1 : G)
      (ContMDiffSMul.mdifferentiableAt_smul_const (I := IG) (I' := IX) (n := ∞) (by simp)
        (h • x) (1 : G))
      (hconj.contMDiffAt.mdifferentiableAt (by simp)) (by simp) ξ
  exact ⟨ξ', (h1.trans (by rw [hcomm, h2])).symm⟩

/-- Every element `h : MulAction.stabilizer G x` preserves `orbitTangentSubspace IG IX G x` under
`isotropyTangentRepresentation IG IX G x`. -/
theorem isotropyTangentRepresentation_mem_orbitTangentSubspace {x : X}
    (h : MulAction.stabilizer G x) {v : TangentSpace IX x}
    (hv : v ∈ orbitTangentSubspace IG IX G x) :
    isotropyTangentRepresentation IG IX G x h v ∈ orbitTangentSubspace IG IX G x := by
  rw [mem_orbitTangentSubspace_iff]
  have hmem := mfderiv_smul_mem_orbitTangentSubspace IG IX G (h : G) hv
  rw [mem_orbitTangentSubspace_iff] at hmem
  obtain ⟨ξ, hξ⟩ := hmem
  refine ⟨ξ, ?_⟩
  have hfund : (fundamentalVectorField IX ξ ((h : G) • x) : EX) =
      (fundamentalVectorField IX ξ x : EX) :=
    congrArg (fun y : X ↦ (fundamentalVectorField IX ξ y : EX)) h.property
  exact hfund.symm.trans
    (hξ.trans (isotropyTangentRepresentation_apply_eq_mfderiv IG IX G x h v).symm)

/-- The intrinsic **orbit normal space** `T_x X / T_x (G • x)` at `x : X`. Defined as a dedicated
type carrier wrapping the quotient module `TangentSpace IX x ⧸ orbitTangentSubspace IG IX G x` so
that its canonical `MulAction.stabilizer G x` linear isotropy action never conflicts with ambient
scalar actions when `X` itself is a module. -/
@[expose] def OrbitNormalSpace (x : X) : Type _ :=
  TangentSpace IX x ⧸ orbitTangentSubspace IG IX G x

/-- Additive commutative group structure on `OrbitNormalSpace IG IX G x`. -/
instance instAddCommGroupOrbitNormalSpace (x : X) :
    AddCommGroup (OrbitNormalSpace IG IX G x) :=
  Submodule.Quotient.addCommGroup (orbitTangentSubspace IG IX G x)

/-- Real vector space structure on `OrbitNormalSpace IG IX G x`. -/
instance instModuleOrbitNormalSpace (x : X) :
    Module ℝ (OrbitNormalSpace IG IX G x) :=
  Submodule.Quotient.module (orbitTangentSubspace IG IX G x)

/-- Quotient topology on `OrbitNormalSpace IG IX G x`. -/
instance instTopologicalSpaceOrbitNormalSpace (x : X) :
    TopologicalSpace (OrbitNormalSpace IG IX G x) :=
  inferInstanceAs (TopologicalSpace (TangentSpace IX x ⧸ orbitTangentSubspace IG IX G x))

/-- Topological additive group structure on `OrbitNormalSpace IG IX G x`. -/
instance instIsTopologicalAddGroupOrbitNormalSpace (x : X) :
    IsTopologicalAddGroup (OrbitNormalSpace IG IX G x) :=
  inferInstanceAs (IsTopologicalAddGroup (TangentSpace IX x ⧸ orbitTangentSubspace IG IX G x))

/-- Jointly continuous real scalar multiplication on `OrbitNormalSpace IG IX G x`. -/
instance instContinuousSMulRealOrbitNormalSpace (x : X) :
    ContinuousSMul ℝ (OrbitNormalSpace IG IX G x) where
  continuous_smul := by
    let S := orbitTangentSubspace IG IX G x
    have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) S.mkQL) :=
      IsOpenQuotientMap.id.prodMap S.isOpenQuotientMap_mkQL
    change Continuous fun p : ℝ × (TangentSpace IX x ⧸ S) ↦ p.1 • p.2
    rw [hq.isQuotientMap.continuous_iff]
    have hsmul : Continuous fun p : ℝ × EX ↦ p.1 • p.2 := continuous_smul
    exact S.mkQL.continuous.comp hsmul

/-- Finite-dimensionality of `OrbitNormalSpace IG IX G x` when `EX` is finite-dimensional. -/
instance instFiniteDimensionalOrbitNormalSpace [FiniteDimensional ℝ EX] (x : X) :
    FiniteDimensional ℝ (OrbitNormalSpace IG IX G x) :=
  inferInstanceAs (FiniteDimensional ℝ (TangentSpace IX x ⧸ orbitTangentSubspace IG IX G x))

/-- Hausdorff separation on the underlying quotient
`TangentSpace IX x ⧸ orbitTangentSubspace IG IX G x` when `EX` is finite-dimensional. -/
theorem t2Space_quotient_orbitTangentSubspace [FiniteDimensional ℝ EX] (x : X) :
    T2Space (TangentSpace IX x ⧸ orbitTangentSubspace IG IX G x) := by
  let S := orbitTangentSubspace IG IX G x
  rw [IsTopologicalAddGroup.t2Space_iff_zero_closed,
    ← S.isOpenQuotientMap_mkQL.isQuotientMap.isClosed_preimage]
  have hpre : (S.mkQL ⁻¹' {(0 : TangentSpace IX x ⧸ S)}) = (S : Set (TangentSpace IX x)) := by
    ext v
    exact Submodule.Quotient.mk_eq_zero S
  rw [hpre]
  have : ContinuousSMul ℝ (TangentSpace IX x) := inferInstanceAs (ContinuousSMul ℝ EX)
  have : T2Space (TangentSpace IX x) := inferInstanceAs (T2Space EX)
  exact Submodule.isClosed_of_finiteDimensional S

/-- Hausdorff separation on `OrbitNormalSpace IG IX G x` when `EX` is finite-dimensional. -/
instance instT2SpaceOrbitNormalSpace [FiniteDimensional ℝ EX] (x : X) :
    T2Space (OrbitNormalSpace IG IX G x) :=
  t2Space_quotient_orbitTangentSubspace IG IX G x

/-- The canonical continuous linear quotient map
`TangentSpace IX x →L[ℝ] OrbitNormalSpace IG IX G x`. -/
@[expose] def mkOrbitNormal (x : X) : TangentSpace IX x →L[ℝ] OrbitNormalSpace IG IX G x :=
  (orbitTangentSubspace IG IX G x).mkQL

theorem mkOrbitNormal_def (x : X) :
    mkOrbitNormal IG IX G x = (orbitTangentSubspace IG IX G x).mkQL :=
  rfl

/-- The tautological continuous linear equivalence between `OrbitNormalSpace IG IX G x` and the
underlying module quotient `TangentSpace IX x ⧸ orbitTangentSubspace IG IX G x`. -/
@[expose] def orbitNormalSpaceEquivQuotient (x : X) :
    OrbitNormalSpace IG IX G x ≃L[ℝ] (TangentSpace IX x ⧸ orbitTangentSubspace IG IX G x) :=
  ContinuousLinearEquiv.refl ℝ (TangentSpace IX x ⧸ orbitTangentSubspace IG IX G x)

theorem orbitNormalSpaceEquivQuotient_def (x : X) :
    orbitNormalSpaceEquivQuotient IG IX G x =
      ContinuousLinearEquiv.refl ℝ (TangentSpace IX x ⧸ orbitTangentSubspace IG IX G x) :=
  rfl

@[simp]
theorem orbitNormalSpaceEquivQuotient_mkOrbitNormal (x : X) (v : TangentSpace IX x) :
    orbitNormalSpaceEquivQuotient IG IX G x (mkOrbitNormal IG IX G x v) =
      Submodule.Quotient.mk v :=
  rfl

@[simp]
theorem orbitNormalSpaceEquivQuotient_symm_mk (x : X) (v : TangentSpace IX x) :
    (orbitNormalSpaceEquivQuotient IG IX G x).symm (Submodule.Quotient.mk v) =
      mkOrbitNormal IG IX G x v :=
  rfl

/-- Surjectivity of `mkOrbitNormal IG IX G x`. -/
theorem mkOrbitNormal_surjective (x : X) :
    Surjective (mkOrbitNormal IG IX G x) := by
  rw [mkOrbitNormal_def]
  exact (orbitTangentSubspace IG IX G x).mkQ_surjective

/-- `mkOrbitNormal IG IX G x` is an open quotient map. -/
theorem isOpenQuotientMap_mkOrbitNormal (x : X) :
    IsOpenQuotientMap (mkOrbitNormal IG IX G x) := by
  rw [mkOrbitNormal_def]
  exact (orbitTangentSubspace IG IX G x).isOpenQuotientMap_mkQL

/-- The kernel of `mkOrbitNormal IG IX G x` is `orbitTangentSubspace IG IX G x`. -/
@[simp]
theorem ker_mkOrbitNormal (x : X) :
    LinearMap.ker (mkOrbitNormal IG IX G x).toLinearMap = orbitTangentSubspace IG IX G x := by
  rw [mkOrbitNormal_def]
  exact Submodule.ker_mkQ (orbitTangentSubspace IG IX G x)

@[simp]
theorem mkOrbitNormal_eq_zero_iff {x : X} {v : TangentSpace IX x} :
    mkOrbitNormal IG IX G x v = 0 ↔ v ∈ orbitTangentSubspace IG IX G x := by
  rw [mkOrbitNormal_def]
  exact Submodule.Quotient.mk_eq_zero (orbitTangentSubspace IG IX G x)

theorem mkOrbitNormal_eq_iff {x : X} {v w : TangentSpace IX x} :
    mkOrbitNormal IG IX G x v = mkOrbitNormal IG IX G x w ↔
      v - w ∈ orbitTangentSubspace IG IX G x := by
  rw [mkOrbitNormal_def]
  exact Submodule.Quotient.eq (orbitTangentSubspace IG IX G x)

/-- Dimension decomposition
`finrank (orbitTangentSubspace IG IX G x) + finrank (OrbitNormalSpace IG IX G x) = finrank EX`. -/
theorem finrank_orbitTangentSubspace_add_finrank_orbitNormalSpace [FiniteDimensional ℝ EX]
    (x : X) :
    Module.finrank ℝ (orbitTangentSubspace IG IX G x) +
      Module.finrank ℝ (OrbitNormalSpace IG IX G x) = Module.finrank ℝ EX := by
  have h := Submodule.finrank_quotient_add_finrank (orbitTangentSubspace IG IX G x)
  have heq : Module.finrank ℝ (OrbitNormalSpace IG IX G x) =
      Module.finrank ℝ (TangentSpace IX x ⧸ orbitTangentSubspace IG IX G x) :=
    LinearEquiv.finrank_eq (orbitNormalSpaceEquivQuotient IG IX G x).toLinearEquiv
  rw [heq, add_comm]
  exact h

/-- The canonical linear isotropy representation (**normal representation**) of
`MulAction.stabilizer G x` on `OrbitNormalSpace IG IX G x`, obtained by descending
`isotropyTangentRepresentation IG IX G x` modulo `orbitTangentSubspace IG IX G x`. -/
@[expose] def normalRepresentation (x : X) :
    ContRepresentation ℝ (MulAction.stabilizer G x) (OrbitNormalSpace IG IX G x) :=
  (isotropyTangentRepresentation IG IX G x).quotient
    (orbitTangentSubspace IG IX G x) fun h _ hv ↦
      isotropyTangentRepresentation_mem_orbitTangentSubspace IG IX G h hv

theorem normalRepresentation_def (x : X) :
    normalRepresentation IG IX G x =
      (isotropyTangentRepresentation IG IX G x).quotient
        (orbitTangentSubspace IG IX G x) (fun h _ hv ↦
          isotropyTangentRepresentation_mem_orbitTangentSubspace IG IX G h hv) :=
  rfl

/-- Canonical distributive linear action of `MulAction.stabilizer G x` on
`OrbitNormalSpace IG IX G x` induced by `normalRepresentation IG IX G x`. -/
instance instDistribMulActionStabilizerOrbitNormalSpace (x : X) :
    DistribMulAction (MulAction.stabilizer G x) (OrbitNormalSpace IG IX G x) where
  smul h u := normalRepresentation IG IX G x h u
  one_smul u := by
    change (normalRepresentation IG IX G x 1) u = u
    rw [map_one, one_apply_eq_self]
  mul_smul h₁ h₂ u := by
    change (normalRepresentation IG IX G x (h₁ * h₂)) u =
      (normalRepresentation IG IX G x h₁) ((normalRepresentation IG IX G x h₂) u)
    rw [map_mul, mul_apply_eq_comp]
  smul_zero h := map_zero (normalRepresentation IG IX G x h)
  smul_add h u₁ u₂ := map_add (normalRepresentation IG IX G x h) u₁ u₂

/-- Real-linearity (`SMulCommClass ℝ (MulAction.stabilizer G x)`) of the isotropy action on
`OrbitNormalSpace IG IX G x`. -/
instance instSMulCommClassRealStabilizerOrbitNormalSpace (x : X) :
    SMulCommClass ℝ (MulAction.stabilizer G x) (OrbitNormalSpace IG IX G x) where
  smul_comm c h u := (map_smul (normalRepresentation IG IX G x h) c u).symm

/-- Symmetric `SMulCommClass` instance for the isotropy action on `OrbitNormalSpace IG IX G x`. -/
instance instSMulCommClassStabilizerRealOrbitNormalSpace (x : X) :
    SMulCommClass (MulAction.stabilizer G x) ℝ (OrbitNormalSpace IG IX G x) :=
  SMulCommClass.symm ℝ (MulAction.stabilizer G x) (OrbitNormalSpace IG IX G x)

@[simp]
theorem normalRepresentation_apply (x : X) (h : MulAction.stabilizer G x)
    (u : OrbitNormalSpace IG IX G x) :
    normalRepresentation IG IX G x h u = h • u :=
  rfl

@[simp]
theorem smul_mkOrbitNormal (x : X) (h : MulAction.stabilizer G x) (v : TangentSpace IX x) :
    h • mkOrbitNormal IG IX G x v =
      mkOrbitNormal IG IX G x (isotropyTangentRepresentation IG IX G x h v) := by
  change ContRepresentation.quotient (isotropyTangentRepresentation IG IX G x)
      (orbitTangentSubspace IG IX G x) _ h (Submodule.Quotient.mk v) =
    Submodule.Quotient.mk (isotropyTangentRepresentation IG IX G x h v)
  exact ContRepresentation.quotient_apply_mk h v

/-- Joint continuity of the scalar action of `MulAction.stabilizer G x` on
`OrbitNormalSpace IG IX G x`. -/
instance instContinuousSMulStabilizerOrbitNormalSpace (x : X) :
    ContinuousSMul (MulAction.stabilizer G x) (OrbitNormalSpace IG IX G x) where
  continuous_smul := by
    let H := MulAction.stabilizer G x
    have hq : IsOpenQuotientMap
        (Prod.map (id : H → H) (mkOrbitNormal IG IX G x)) :=
      IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_mkOrbitNormal IG IX G x)
    rw [hq.isQuotientMap.continuous_iff]
    have htan_cont : Continuous (fun g : H ↦
        @id (EX →L[ℝ] EX) (isotropyTangentRepresentation IG IX G x g)) :=
      continuous_isotropyTangentRepresentation IG IX G x
    have heval : Continuous (fun p : H × EX ↦
        (@id (EX →L[ℝ] EX) (isotropyTangentRepresentation IG IX G x p.1)) p.2) :=
      isBoundedBilinearMap_apply.continuous.comp (htan_cont.prodMap continuous_id)
    refine ((mkOrbitNormal IG IX G x).continuous.comp heval).congr fun p ↦ ?_
    exact (smul_mkOrbitNormal IG IX G x p.1 p.2).symm

/-- Continuity of `normalRepresentation IG IX G x` into the continuous linear endomorphisms of
`OrbitNormalSpace IG IX G x` when `EX` is finite-dimensional. -/
theorem continuous_normalRepresentation [FiniteDimensional ℝ EX] (x : X) :
    Continuous (normalRepresentation IG IX G x) := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective
    (mkOrbitNormal IG IX G x).toLinearMap
    (LinearMap.range_eq_top.mpr (mkOrbitNormal_surjective IG IX G x))
  let sL : OrbitNormalSpace IG IX G x →L[ℝ] TangentSpace IX x := s.toContinuousLinearMap
  have htan : Continuous (isotropyTangentRepresentation IG IX G x) :=
    continuous_isotropyTangentRepresentation IG IX G x
  have hpost : Continuous fun f : TangentSpace IX x →L[ℝ] TangentSpace IX x ↦
      (mkOrbitNormal IG IX G x).comp (f.comp sL) :=
    ((mkOrbitNormal IG IX G x).postcomp (OrbitNormalSpace IG IX G x)).continuous.comp
      (ContinuousLinearMap.continuous_precomp sL)
  refine (hpost.comp htan).congr fun h ↦ ?_
  ext u
  have hsu : mkOrbitNormal IG IX G x (sL u) = u := LinearMap.congr_fun hs u
  change (mkOrbitNormal IG IX G x) (isotropyTangentRepresentation IG IX G x h (sL u)) = h • u
  rw [← smul_mkOrbitNormal, hsu]

end OrbitNormal

/-! ### Equivariant homeomorphisms on orbit quotients and free-stabilizer quotients -/

section EquivariantQuotient

variable {H α β : Type*} [Group H] [TopologicalSpace α] [TopologicalSpace β]
  [MulAction H α] [MulAction H β]

/-- An `H`-equivariant homeomorphism `e : α ≃ₜ β` descends to a homeomorphism of orbit quotients
`MulAction.orbitRel.Quotient H α ≃ₜ MulAction.orbitRel.Quotient H β`. -/
@[expose] def orbitRelQuotientHomeomorphOfEquivariant (e : α ≃ₜ β)
    (he : ∀ (h : H) (a : α), e (h • a) = h • e a) :
    MulAction.orbitRel.Quotient H α ≃ₜ MulAction.orbitRel.Quotient H β where
  toFun := Quotient.map' e fun a₁ a₂ ⟨h, hh⟩ ↦ ⟨h, by
    dsimp only at hh ⊢
    rw [← hh, he]⟩
  invFun := Quotient.map' e.symm fun b₁ b₂ ⟨h, hh⟩ ↦ ⟨h, by
    dsimp only at hh ⊢
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply, hh]⟩
  left_inv := Quotient.ind fun a ↦ congrArg (Quotient.mk _) (e.symm_apply_apply a)
  right_inv := Quotient.ind fun b ↦ congrArg (Quotient.mk _) (e.apply_symm_apply b)
  continuous_toFun := continuous_quot_lift _ (continuous_quotient_mk'.comp e.continuous)
  continuous_invFun := continuous_quot_lift _ (continuous_quotient_mk'.comp e.symm.continuous)

@[simp]
theorem orbitRelQuotientHomeomorphOfEquivariant_mk (e : α ≃ₜ β)
    (he : ∀ (h : H) (a : α), e (h • a) = h • e a) (a : α) :
    orbitRelQuotientHomeomorphOfEquivariant e he (Quotient.mk (MulAction.orbitRel H α) a) =
      Quotient.mk (MulAction.orbitRel H β) (e a) :=
  rfl

@[simp]
theorem orbitRelQuotientHomeomorphOfEquivariant_symm_mk (e : α ≃ₜ β)
    (he : ∀ (h : H) (a : α), e (h • a) = h • e a) (b : β) :
    (orbitRelQuotientHomeomorphOfEquivariant e he).symm
        (Quotient.mk (MulAction.orbitRel H β) b) =
      Quotient.mk (MulAction.orbitRel H α) (e.symm b) :=
  rfl

end EquivariantQuotient

section SubsingletonQuotient

/-- The orbit quotient of a subsingleton group action is canonically homeomorphic to the space. -/
@[expose] def orbitRelQuotientHomeomorphOfSubsingleton (H : Type*) [Group H] [Subsingleton H]
    (α : Type*) [TopologicalSpace α] [MulAction H α] :
    MulAction.orbitRel.Quotient H α ≃ₜ α where
  toFun := Quotient.lift id fun a₁ a₂ ⟨h, hh⟩ ↦ by
    dsimp only [id_eq] at hh ⊢
    rw [← hh, Subsingleton.elim h 1, one_smul]
  invFun := Quotient.mk (MulAction.orbitRel H α)
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ continuous_id
  continuous_invFun := continuous_quotient_mk'

@[simp]
theorem orbitRelQuotientHomeomorphOfSubsingleton_mk (H : Type*) [Group H] [Subsingleton H]
    (α : Type*) [TopologicalSpace α] [MulAction H α] (a : α) :
    orbitRelQuotientHomeomorphOfSubsingleton H α (Quotient.mk (MulAction.orbitRel H α) a) = a :=
  rfl

@[simp]
theorem orbitRelQuotientHomeomorphOfSubsingleton_symm_apply (H : Type*) [Group H]
    [Subsingleton H] (α : Type*) [TopologicalSpace α] [MulAction H α] (a : α) :
    (orbitRelQuotientHomeomorphOfSubsingleton H α).symm a =
      Quotient.mk (MulAction.orbitRel H α) a :=
  rfl

/-- At a free point `MulAction.stabilizer G x = ⊥`, the stabilizer quotient of
`OrbitNormalSpace IG IX G x` is canonically homeomorphic to `OrbitNormalSpace IG IX G x`. -/
@[expose] def orbitRelQuotientHomeomorphOfStabilizerEqBot
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [CompleteSpace EX]
    {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX)
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
    [MulAction G X] [ContMDiffSMul IG IX ∞ G X] {x : X}
    (hx : MulAction.stabilizer G x = ⊥) :
    MulAction.orbitRel.Quotient (MulAction.stabilizer G x) (OrbitNormalSpace IG IX G x) ≃ₜ
      OrbitNormalSpace IG IX G x :=
  let _ : Subsingleton (MulAction.stabilizer G x) := hx ▸ inferInstance
  orbitRelQuotientHomeomorphOfSubsingleton
    (MulAction.stabilizer G x) (OrbitNormalSpace IG IX G x)

@[simp]
theorem orbitRelQuotientHomeomorphOfStabilizerEqBot_mk
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [CompleteSpace EX]
    {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX)
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
    [MulAction G X] [ContMDiffSMul IG IX ∞ G X] {x : X}
    (hx : MulAction.stabilizer G x = ⊥) (u : OrbitNormalSpace IG IX G x) :
    orbitRelQuotientHomeomorphOfStabilizerEqBot IG IX hx
        (Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G x)
          (OrbitNormalSpace IG IX G x)) u) = u :=
  rfl

end SubsingletonQuotient

end Manifold
