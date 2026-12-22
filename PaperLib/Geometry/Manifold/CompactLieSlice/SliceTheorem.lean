module

public import PaperLib.Geometry.Manifold.CompactLieSlice.OrthogonalSlice
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic

import TauCeti.Geometry.Lie.Subgroup.CartanChart
import TauCeti.LinearAlgebra.LinearMap.Coprod

/-!
# The Koszul–Palais–Bochner Compact Lie Group Slice Theorem

Let `G` be a compact finite-dimensional real Lie group acting smoothly on a finite-dimensional
boundaryless Hausdorff second-countable smooth manifold `X`. At each point `x : X`, the stabilizer
`H = MulAction.stabilizer G x` is a closed (hence compact embedded Lie) subgroup of `G` acting
linearly and continuously on the intrinsic orbit normal space
`Manifold.OrbitNormalSpace IG IX G x = T_x X / T_x (G • x)`.

This module proves the **Compact Lie Group Slice Theorem** (Koszul 1953, Palais 1960, Bredon
Ch. VI §2, Duistermaat–Kolk Theorem 2.4.1) in Lean with standard Lean axioms, together with its
intrinsic orbit-space open-embedding formulation:

1. **Transverse exponential slice local diffeomorphism**: choosing a Cartan complement `𝔪` to
   `lieSubalgebraOfSubgroup H` in `LeftInvariantDerivation IG G` and equipping `X` with a smooth
   `G`-invariant Riemannian metric, the transverse exponential map
   `Ψ : 𝔪 × (orbitTangentSubspace IG IX G x)ᗮ → X`, `(q, w) ↦ lieExp q • riemannianExp x w`,
   has bijective differential at `(0, 0)` and is therefore a smooth local diffeomorphism at `(0, 0)`
   (`Manifold.isLocalDiffeomorphAt_transverseExpSliceMap_zero`).
2. **Riemannian slice ball and tube openness/injectivity**: shrinking the normal-slice radius
   `ε > 0` via the Cartan product chart of `H` and the generalized tube lemma on compact
   `(H · U_1)ᶜ ⊆ G`, the swept tube map `G × B_ε → X`, `(g, v) ↦ g • riemannianExp x v`, is smooth
   and open, and satisfies `g • riemannianExp x v = riemannianExp x w` if and only if
   `g ∈ MulAction.stabilizer G x` and `w = g • v`
   (`Manifold.exists_riemannian_slice_ball`).
3. **Intrinsic orbit-space slice open embedding**: descending along the `H`-equivariant
   radial-ball and orthogonal-projection homeomorphisms produces a canonical metric-independent open
   topological embedding
   `MulAction.orbitRel.Quotient (MulAction.stabilizer G x) (OrbitNormalSpace IG IX G x) →`
   `MulAction.orbitRel.Quotient G X` sending `[0]` to `[x]`
   (`Manifold.exists_isOpenEmbedding_orbitRelQuotient_orbitNormalSpace`).

## Main declarations

- `Manifold.transverseExpSliceMap`, `Manifold.transverseExpSliceMap_apply`,
  `Manifold.transverseExpSliceMap_zero`, `Manifold.contMDiffOn_transverseExpSliceMap`,
  `Manifold.mfderiv_transverseExpSliceMap_zero_apply`,
  `Manifold.isLocalDiffeomorphAt_transverseExpSliceMap_zero`.
- `Manifold.sweptExpSliceMap`, `Manifold.sweptExpSliceMap_apply`,
  `Manifold.isOpenMap_sweptExpSliceMap_of_forall_isLocalDiffeomorphAt`,
  `Manifold.exists_riemannian_slice_ball`.
- `Manifold.exists_isOpenEmbedding_orbitRelQuotient_orbitNormalSpace`.

## References

* Anton Ayzenberg, Dmitry Gugnin, *On actions of tori and quaternionic tori on products of
  spheres*, arXiv:2309.05611 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function Manifold Module Set Topology
open scoped ContDiff InnerProductSpace Manifold

namespace Manifold

open TauCeti TauCeti.Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Transverse exponential slice map and local diffeomorphism at `(0, 0)` -/

section TransverseExpSlice

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX)
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  [RiemannianBundle (fun y : X ↦ TangentSpace IX y)]
  [IsContMDiffRiemannianBundle IX ∞ EX (fun y : X ↦ TangentSpace IX y)]
  [MulAction G X] [ContMDiffSMul IG IX ∞ G X]

local instance instContMDiffMulOneTransverse : ContMDiffMul IG 1 G :=
  ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)

/-- For a subspace `𝔪 ≤ LeftInvariantDerivation IG G` and a point `x : X`, the **transverse
exponential slice map** `Ψ : 𝔪 × (orbitTangentSubspace IG IX G x)ᗮ → X` sends `(q, w)` to
`lieExp q • riemannianExp IX X x w`. -/
@[expose] def transverseExpSliceMap (x : X) (𝔪 : Submodule ℝ (LeftInvariantDerivation IG G))
    (p : 𝔪 × (orbitTangentSubspace IG IX G x)ᗮ) : X :=
  lieExp (I := IG) (G := G) (p.1 : LeftInvariantDerivation IG G) •
    riemannianExp IX X x (p.2 : TangentSpace IX x)

@[simp]
theorem transverseExpSliceMap_apply (x : X) (𝔪 : Submodule ℝ (LeftInvariantDerivation IG G))
    (p : 𝔪 × (orbitTangentSubspace IG IX G x)ᗮ) :
    transverseExpSliceMap IG IX G x 𝔪 p =
      lieExp (I := IG) (G := G) (p.1 : LeftInvariantDerivation IG G) •
        riemannianExp IX X x (p.2 : TangentSpace IX x) :=
  rfl

theorem transverseExpSliceMap_zero [IX.Boundaryless] [T2Space X] (x : X)
    (𝔪 : Submodule ℝ (LeftInvariantDerivation IG G)) :
    transverseExpSliceMap IG IX G x 𝔪 0 = x := by
  rw [transverseExpSliceMap_apply]
  simp

/-- Smoothness of `transverseExpSliceMap` on `Set.univ ×ˢ ((↑) ⁻¹' expDomain IX X x)`. -/
theorem contMDiffOn_transverseExpSliceMap [IX.Boundaryless] [T2Space X] (x : X)
    (𝔪 : Submodule ℝ (LeftInvariantDerivation IG G)) :
    ContMDiffOn (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, (orbitTangentSubspace IG IX G x)ᗮ)) IX ∞
      (transverseExpSliceMap IG IX G x 𝔪)
      (Set.univ ×ˢ (((↑) : (orbitTangentSubspace IG IX G x)ᗮ → TangentSpace IX x) ⁻¹'
        expDomain IX X x)) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation IG G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let W := (orbitTangentSubspace IG IX G x)ᗮ
  let Ω : Set W := ((↑) : W → TangentSpace IX x) ⁻¹' expDomain IX X x
  have hq : ContMDiff (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, W)) IG ∞
      (fun p : 𝔪 × W ↦ lieExp (I := IG) (G := G) (p.1 : LeftInvariantDerivation IG G)) :=
    (contMDiff_lieExp (I := IG) (G := G)).comp (𝔪.subtypeL.contDiff.contMDiff.comp contMDiff_fst)
  have hw : ContMDiffOn (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, W)) IX ∞
      (fun p : 𝔪 × W ↦ riemannianExp IX X x (p.2 : TangentSpace IX x)) (Set.univ ×ˢ Ω) :=
    (contMDiffOn_riemannianExp (I := IX) (M := X) x).comp
      ((W.subtypeL.contDiff.contMDiff.comp contMDiff_snd).contMDiffOn) fun _ hp ↦ hp.2
  exact ((ContMDiffSMul.contMDiff_smul (I := IG) (I' := IX) (n := ∞)).comp_contMDiffOn
    (hq.contMDiffOn.prodMk hw)).congr fun _ _ ↦ (transverseExpSliceMap_apply IG IX G x 𝔪 _).symm

/-- Differential of `transverseExpSliceMap` at `(0, 0)`: sends `(q, w)` to
`fundamentalVectorField IX (eval_1 q) x + w`. -/
theorem mfderiv_transverseExpSliceMap_zero_apply [IX.Boundaryless] [T2Space X] (x : X)
    (𝔪 : Submodule ℝ (LeftInvariantDerivation IG G))
    (q : 𝔪) (w : (orbitTangentSubspace IG IX G x)ᗮ) :
    (mfderiv (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, (orbitTangentSubspace IG IX G x)ᗮ)) IX
        (transverseExpSliceMap IG IX G x 𝔪) (0, 0) (q, w) : EX) =
      (fundamentalVectorField IX
          (leftInvariantDerivationEquivGroupLieAlgebra (I := IG) (G := G)
            BoundarylessManifold.isInteriorPoint (q : LeftInvariantDerivation IG G)) x : EX) +
        ((w : TangentSpace IX x) : EX) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation IG G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let W := (orbitTangentSubspace IG IX G x)ᗮ
  let Ω : Set W := ((↑) : W → TangentSpace IX x) ⁻¹' expDomain IX X x
  have hΩ_open : IsOpen (Set.univ ×ˢ Ω : Set (𝔪 × W)) :=
    isOpen_univ.prod ((isOpen_expDomain (I := IX) x).preimage W.subtypeL.continuous)
  have h0_mem : ((0 : 𝔪), (0 : W)) ∈ (Set.univ ×ˢ Ω : Set (𝔪 × W)) :=
    ⟨mem_univ _, zero_mem_expDomain (I := IX) x⟩
  have hΨ_diff : MDifferentiableAt (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, W)) IX
      (transverseExpSliceMap IG IX G x 𝔪) (0, 0) :=
    ((contMDiffOn_transverseExpSliceMap IG IX G x 𝔪).contMDiffAt
      (hΩ_open.mem_nhds h0_mem)).mdifferentiableAt (by simp)
  have hadd := mfderiv_prod_eq_add_apply (v := (q, w)) hΨ_diff
  let F₁ : 𝔪 → X := fun q' ↦ lieExp (I := IG) (G := G) (q' : LeftInvariantDerivation IG G) • x
  have hF₁_eq : (fun q' : 𝔪 ↦ transverseExpSliceMap IG IX G x 𝔪 (q', 0)) = F₁ := by
    ext q'
    rw [transverseExpSliceMap_apply, ZeroMemClass.coe_zero, riemannianExp_zero]
  have hF₁_diff : MDifferentiableAt 𝓘(ℝ, 𝔪) IX F₁ 0 :=
    (((ContMDiffSMul.contMDiff_smul_const (I := IG) (I' := IX) (n := ∞) x).comp
      ((contMDiff_lieExp (I := IG) (G := G)).comp 𝔪.subtypeL.contDiff.contMDiff)).contMDiffAt
      ).mdifferentiableAt (by simp)
  let ξ : GroupLieAlgebra IG G :=
    leftInvariantDerivationEquivGroupLieAlgebra (I := IG) (G := G)
      BoundarylessManifold.isInteriorPoint (q : LeftInvariantDerivation IG G)
  have hray : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔪) (fun t : ℝ ↦ t • q) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight q) := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const q).hasFDerivAt
    rw [one_smul] at h
    exact hasMFDerivAt_iff_hasFDerivAt.2 h
  have hF₁_at : HasMFDerivAt 𝓘(ℝ, 𝔪) IX F₁ ((0 : ℝ) • q) (mfderiv 𝓘(ℝ, 𝔪) IX F₁ 0) := by
    rw [zero_smul]
    exact hF₁_diff.hasMFDerivAt
  have hcurve_eq : (F₁ ∘ fun t : ℝ ↦ t • q) =
      fun t : ℝ ↦ mulInvariantExp (I := IG) (G := G) (t • ξ) • x := by
    ext t
    simp only [Function.comp_apply, F₁, SetLike.val_smul, lieExp_eq_mulInvariantExp, map_smul, ξ]
  have hcurve : HasMFDerivAt 𝓘(ℝ, ℝ) IX (F₁ ∘ fun t : ℝ ↦ t • q) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (fundamentalVectorField IX ξ x)) := by
    rw [hcurve_eq]
    have : ContMDiffSMul IG IX 1 G X :=
      ContMDiffSMul.of_le (M := X) (show (1 : ℕ∞ω) ≤ ∞ by simp)
    have hc := isMIntegralCurve_mulInvariantExp_smul_smul
      (I := IG) (I' := IX) (G := G) (M := X) ξ x 0
    dsimp only at hc
    have h0 : mulInvariantExp (I := IG) (G := G) ((0 : ℝ) • ξ) • x = x := by simp
    rwa [h0] at hc
  have hterm1 : (mfderiv 𝓘(ℝ, 𝔪) IX F₁ 0 q : EX) = (fundamentalVectorField IX ξ x : EX) := by
    have huniq := DFunLike.congr_fun (hasMFDerivAt_unique (hF₁_at.comp 0 hray) hcurve) (1 : ℝ)
    have hq1 : ((1 : ℝ →L[ℝ] ℝ).smulRight q) 1 = q := by
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    have hlhs : (mfderiv 𝓘(ℝ, 𝔪) IX F₁ 0 ∘L (1 : ℝ →L[ℝ] ℝ).smulRight q) 1 =
        mfderiv 𝓘(ℝ, 𝔪) IX F₁ 0 q := by
      rw [ContinuousLinearMap.comp_apply]
      exact congrArg _ hq1
    have hrhs : ((1 : ℝ →L[ℝ] ℝ).smulRight (fundamentalVectorField IX ξ x)) 1 =
        fundamentalVectorField IX ξ x := by
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    exact hlhs.symm.trans (huniq.trans hrhs)
  let F₂ : W → X := fun w' ↦ riemannianExp IX X x (w' : TangentSpace IX x)
  have hF₂_eq : (fun w' : W ↦ transverseExpSliceMap IG IX G x 𝔪 (0, w')) = F₂ := by
    ext w'
    rw [transverseExpSliceMap_apply, ZeroMemClass.coe_zero, lieExp_zero, one_smul]
  have hsub : HasMFDerivAt 𝓘(ℝ, W) 𝓘(ℝ, TangentSpace IX x)
      (fun w' : W ↦ (w' : TangentSpace IX x)) 0 W.subtypeL :=
    hasMFDerivAt_iff_hasFDerivAt.2 W.subtypeL.hasFDerivAt
  have hexp : MDifferentiableAt 𝓘(ℝ, TangentSpace IX x) IX (riemannianExp IX X x) 0 :=
    (contMDiffAt_riemannianExp (I := IX) (zero_mem_expDomain x)).mdifferentiableAt (by simp)
  have hterm2 : (mfderiv 𝓘(ℝ, W) IX F₂ 0 w : EX) = ((w : TangentSpace IX x) : EX) := by
    have hcomp := (hexp.hasMFDerivAt.comp (0 : W) hsub).mfderiv
    have happly := DFunLike.congr_fun hcomp w
    exact happly.trans (mfderiv_riemannianExp_apply_zero (I := IX) x (w : TangentSpace IX x))
  have h1' : (mfderiv 𝓘(ℝ, 𝔪) IX (fun z ↦ transverseExpSliceMap IG IX G x 𝔪 (z, (0, 0).2))
      (0, 0).1 (q, w).1 : EX) = (mfderiv 𝓘(ℝ, 𝔪) IX F₁ 0 q : EX) := by
    have hcongr : (fun z ↦ transverseExpSliceMap IG IX G x 𝔪 (z, (0, 0).2)) = F₁ := hF₁_eq
    exact congrArg (fun φ : 𝔪 → X ↦ (mfderiv 𝓘(ℝ, 𝔪) IX φ 0 q : EX)) hcongr
  have h2' : (mfderiv 𝓘(ℝ, W) IX (fun z ↦ transverseExpSliceMap IG IX G x 𝔪 ((0, 0).1, z))
      (0, 0).2 (q, w).2 : EX) = (mfderiv 𝓘(ℝ, W) IX F₂ 0 w : EX) := by
    have hcongr : (fun z ↦ transverseExpSliceMap IG IX G x 𝔪 ((0, 0).1, z)) = F₂ := hF₂_eq
    exact congrArg (fun φ : W → X ↦ (mfderiv 𝓘(ℝ, W) IX φ 0 w : EX)) hcongr
  have hadd' :
      (mfderiv (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, W)) IX (transverseExpSliceMap IG IX G x 𝔪) (0, 0) (q, w) : EX) =
        (mfderiv 𝓘(ℝ, 𝔪) IX (fun z ↦ transverseExpSliceMap IG IX G x 𝔪 (z, (0, 0).2))
          (0, 0).1 (q, w).1 : EX) +
          (mfderiv 𝓘(ℝ, W) IX (fun z ↦ transverseExpSliceMap IG IX G x 𝔪 ((0, 0).1, z))
            (0, 0).2 (q, w).2 : EX) :=
    congrArg (fun u ↦ (u : EX)) hadd
  exact hadd'.trans (by rw [h1', h2', hterm1, hterm2]; rfl)

/-- **Local Diffeomorphism Theorem for Transverse Exponential Slices.** If `𝔪` is complementary to
`(lieSubalgebraOfSubgroup (MulAction.stabilizer G x)).toSubmodule` in
`LeftInvariantDerivation IG G`, then `transverseExpSliceMap IG IX G x 𝔪` is a smooth local
diffeomorphism at `(0, 0)`. -/
theorem isLocalDiffeomorphAt_transverseExpSliceMap_zero [IX.Boundaryless] [T2Space X] (x : X)
    {𝔪 : Submodule ℝ (LeftInvariantDerivation IG G)}
    (h𝔪 : IsCompl
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := IG) (MulAction.stabilizer G x)).toSubmodule 𝔪) :
    IsLocalDiffeomorphAt (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, (orbitTangentSubspace IG IX G x)ᗮ)) IX ∞
      (transverseExpSliceMap IG IX G x 𝔪) (0, 0) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation IG G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let W := (orbitTangentSubspace IG IX G x)ᗮ
  let Ω : Set W := ((↑) : W → TangentSpace IX x) ⁻¹' expDomain IX X x
  have hΩ_open : IsOpen (Set.univ ×ˢ Ω : Set (𝔪 × W)) :=
    isOpen_univ.prod ((isOpen_expDomain (I := IX) x).preimage W.subtypeL.continuous)
  have h0_mem : ((0 : 𝔪), (0 : W)) ∈ (Set.univ ×ˢ Ω : Set (𝔪 × W)) :=
    ⟨mem_univ _, zero_mem_expDomain (I := IX) x⟩
  let e_lie := leftInvariantDerivationLieEquivGroupLieAlgebra (I := IG) (G := G)
    BoundarylessManifold.isInteriorPoint
  let e_lin : LeftInvariantDerivation IG G ≃ₗ[ℝ] GroupLieAlgebra IG G :=
    leftInvariantDerivationEquivGroupLieAlgebra (I := IG) (G := G)
      BoundarylessManifold.isInteriorPoint
  have he_eq : ∀ D : LeftInvariantDerivation IG G, e_lie D = e_lin D :=
    leftInvariantDerivationLieEquivGroupLieAlgebra_apply BoundarylessManifold.isInteriorPoint
  let a_act := InfinitesimalAction.fundamental IG G IX X
  let α : 𝔪 →ₗ[ℝ] TangentSpace IX x :=
    (a_act.eval x).comp (e_lin.toLinearMap.comp 𝔪.subtype)
  have hα_apply : ∀ q : 𝔪, α q = a_act (e_lin q) x := fun _ ↦
    InfinitesimalAction.eval_apply a_act x (e_lin _)
  have hstab_lie := TauCeti.Lie.lieSubalgebraOfSubgroup_stabilizer
    (I := IG) (I' := IX) (G := G) (M := X) BoundarylessManifold.isInteriorPoint x
  have hα_inj : Injective α := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    rw [LinearMap.mem_ker, hα_apply, ← he_eq] at hq
    have hiso : e_lie (q : LeftInvariantDerivation IG G) ∈ a_act.isotropy x :=
      (a_act.mem_isotropy_iff x).mpr hq
    have hmem_h : (q : LeftInvariantDerivation IG G) ∈
        (TauCeti.Lie.lieSubalgebraOfSubgroup (I := IG) (MulAction.stabilizer G x)).toSubmodule := by
      rw [LieSubalgebra.mem_toSubmodule, hstab_lie, LieSubalgebra.mem_comap]
      exact hiso
    exact Subtype.ext (Submodule.disjoint_def.mp h𝔪.disjoint _ hmem_h q.property)
  have hα_range : LinearMap.range α = orbitTangentSubspace IG IX G x := by
    apply le_antisymm
    · rintro _ ⟨q, rfl⟩
      rw [orbitTangentSubspace_def, hα_apply]
      exact a_act.mem_orbitTangent x (e_lin q)
    · intro v hv
      rw [orbitTangentSubspace_def, InfinitesimalAction.mem_orbitTangent_iff] at hv
      obtain ⟨ξ, rfl⟩ := hv
      have htop : (e_lie.symm ξ : LeftInvariantDerivation IG G) ∈
          (TauCeti.Lie.lieSubalgebraOfSubgroup (I := IG)
            (MulAction.stabilizer G x)).toSubmodule ⊔ 𝔪 := by
        rw [h𝔪.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨z₁, hz₁, z₂, hz₂, hzsum⟩ := Submodule.mem_sup.mp htop
      have hz₁_iso : e_lie z₁ ∈ a_act.isotropy x := by
        rw [LieSubalgebra.mem_toSubmodule, hstab_lie, LieSubalgebra.mem_comap] at hz₁
        exact hz₁
      have hz₁_zero : a_act (e_lin z₁) x = 0 := by
        rw [← he_eq]
        exact (a_act.mem_isotropy_iff x).mp hz₁_iso
      refine ⟨⟨z₂, hz₂⟩, ?_⟩
      have hsum_eval : a_act (e_lin z₁ + e_lin z₂) x = a_act ξ x := by
        rw [← map_add e_lin, hzsum, ← he_eq, e_lie.apply_symm_apply]
      rw [map_add, Pi.add_apply, hz₁_zero, zero_add] at hsum_eval
      exact (hα_apply ⟨z₂, hz₂⟩).trans hsum_eval
  have hcoprod_bij : Bijective (α.coprod W.subtype) := by
    rw [LinearMap.bijective_coprod_iff]
    refine ⟨hα_inj, W.injective_subtype, ?_⟩
    rw [hα_range, W.range_subtype]
    exact (orbitTangentSubspace IG IX G x).isCompl_orthogonal
  let L : (𝔪 × W) →L[ℝ] EX :=
    mfderiv (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, W)) IX (transverseExpSliceMap IG IX G x 𝔪) (0, 0)
  have hL_eq : ∀ p : 𝔪 × W, (L p : EX) = (α.coprod W.subtype p : EX) := by
    rintro ⟨q, w⟩
    refine (mfderiv_transverseExpSliceMap_zero_apply IG IX G x 𝔪 q w).trans ?_
    have h1 : (fundamentalVectorField IX (e_lin q) x : EX) = (α q : EX) := by
      rw [hα_apply]
      exact (congrFun (InfinitesimalAction.fundamental_apply (e_lin q)) x).symm
    exact congrArg (· + ((w : TangentSpace IX x) : EX)) h1
  have hL_bij : Bijective (L : 𝔪 × W → EX) := by
    have hfn : (L : 𝔪 × W → EX) = (α.coprod W.subtype : 𝔪 × W → EX) := funext hL_eq
    exact hfn ▸ hcoprod_bij
  let eL : (𝔪 × W) ≃L[ℝ] EX :=
    ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot_of_injective hL_bij.1)
      (LinearMap.range_eq_top_of_surjective _ hL_bij.2)
  exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq
    (contMDiffOn_transverseExpSliceMap IG IX G x 𝔪) hΩ_open h0_mem
    BoundarylessManifold.isInteriorPoint (by simp)
    (e := eL) (ContinuousLinearMap.ext fun _ ↦ rfl)

end TransverseExpSlice

/-! ### 2. Swept tube openness and the Riemannian Slice Theorem -/

section RiemannianSlice

open Bundle

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) [IX.Boundaryless]
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X] [T2Space X]
  [RiemannianBundle (fun y : X ↦ TangentSpace IX y)]
  [IsContMDiffRiemannianBundle IX ∞ EX (fun y : X ↦ TangentSpace IX y)]
  [MulAction G X] [ContMDiffSMul IG IX ∞ G X]

local instance instContMDiffMulOneSwept : ContMDiffMul IG 1 G :=
  ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)

/-- The **swept exponential slice map** `Φ : G × Metric.ball (0 : W) ε → X` sending `(g, v)` to
`g • riemannianExp IX X x v`. -/
@[expose] def sweptExpSliceMap (x : X) (ε : ℝ)
    (p : G × Metric.ball (0 : (orbitTangentSubspace IG IX G x)ᗮ) ε) : X :=
  p.1 • riemannianExp IX X x ((p.2 : (orbitTangentSubspace IG IX G x)ᗮ) : TangentSpace IX x)

omit [IX.Boundaryless] [T2Space G] [T2Space X] in
@[simp]
theorem sweptExpSliceMap_apply (x : X) (ε : ℝ)
    (p : G × Metric.ball (0 : (orbitTangentSubspace IG IX G x)ᗮ) ε) :
    sweptExpSliceMap IG IX G x ε p =
      p.1 • riemannianExp IX X x
        ((p.2 : (orbitTangentSubspace IG IX G x)ᗮ) : TangentSpace IX x) :=
  rfl

omit [IX.Boundaryless] [T2Space X] in
/-- If `transverseExpSliceMap IG IX G x 𝔪` is a local diffeomorphism at `(0, w)` for every
`w ∈ Metric.ball 0 ε`, then the swept tube map `sweptExpSliceMap IG IX G x ε` is an open map. -/
theorem isOpenMap_sweptExpSliceMap_of_forall_isLocalDiffeomorphAt (x : X)
    {𝔪 : Submodule ℝ (LeftInvariantDerivation IG G)} {ε : ℝ}
    (hloc : ∀ w : (orbitTangentSubspace IG IX G x)ᗮ,
      w ∈ Metric.ball (0 : (orbitTangentSubspace IG IX G x)ᗮ) ε →
        IsLocalDiffeomorphAt (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, (orbitTangentSubspace IG IX G x)ᗮ)) IX ∞
          (transverseExpSliceMap IG IX G x 𝔪) (0, w)) :
    IsOpenMap (sweptExpSliceMap IG IX G x ε) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation IG G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let W := (orbitTangentSubspace IG IX G x)ᗮ
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨g, v⟩, hgvO, rfl⟩
  obtain ⟨U_G, U_B, hUG_open, hUB_open, hgUG, hvUB, hprod_sub⟩ := isOpen_prod_iff.mp hO g v hgvO
  let U_W : Set W := Subtype.val '' U_B
  have hUW_open : IsOpen U_W := Metric.isOpen_ball.isOpenMap_subtypeVal U_B hUB_open
  have hvUW : (v : W) ∈ U_W := ⟨v, hvUB, rfl⟩
  have hloc_gv : IsLocalDiffeomorphAt (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, W)) IX ∞
      ((Diffeomorph.smul IG IX ∞ g) ∘ transverseExpSliceMap IG IX G x 𝔪) (0, (v : W)) :=
    (hloc (v : W) v.property).comp (hg := (Diffeomorph.smul IG IX ∞ g).isLocalDiffeomorph _)
  let θ := hloc_gv.localInverse.symm
  have hθ_mem : ((0 : 𝔪), (v : W)) ∈ θ.source := by
    simpa [θ] using hloc_gv.localInverse_mem_target
  have hθ_eq : EqOn ((Diffeomorph.smul IG IX ∞ g) ∘ transverseExpSliceMap IG IX G x 𝔪)
      θ θ.source := by
    intro z hz
    have hz_tgt : z ∈ hloc_gv.localInverse.target := by simpa [θ] using hz
    have hright := hloc_gv.localInverse_right_inv
      (by simpa [θ] using θ.map_source hz)
    have hinv_z : hloc_gv.localInverse (θ z) = z := by
      change hloc_gv.localInverse (hloc_gv.localInverse.symm z) = z
      exact hloc_gv.localInverse.right_inv hz_tgt
    have hfg : ((Diffeomorph.smul IG IX ∞ g) ∘ transverseExpSliceMap IG IX G x 𝔪)
        (hloc_gv.localInverse (θ z)) = θ z := hright
    rwa [hinv_z] at hfg
  have hmul_cont : Continuous (fun q : 𝔪 ↦
      g * lieExp (I := IG) (G := G) (q : LeftInvariantDerivation IG G)) :=
    continuous_const.mul ((contMDiff_lieExp (I := IG) (G := G)).continuous.comp
      𝔪.subtypeL.continuous)
  let U_𝔪 : Set 𝔪 := (fun q : 𝔪 ↦
    g * lieExp (I := IG) (G := G) (q : LeftInvariantDerivation IG G)) ⁻¹' U_G
  have hU𝔪_open : IsOpen U_𝔪 := hUG_open.preimage hmul_cont
  have h0U𝔪 : (0 : 𝔪) ∈ U_𝔪 := by
    change g * lieExp (I := IG) (G := G) (0 : LeftInvariantDerivation IG G) ∈ U_G
    simpa using hgUG
  let S : Set (𝔪 × W) := θ.source ∩ (U_𝔪 ×ˢ U_W)
  have hS_open : IsOpen S := θ.open_source.inter (hU𝔪_open.prod hUW_open)
  have h0v_S : ((0 : 𝔪), (v : W)) ∈ S := ⟨hθ_mem, h0U𝔪, hvUW⟩
  have himg_open : IsOpen (θ '' S) :=
    θ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hS_open inter_subset_left
  have hy_img : sweptExpSliceMap IG IX G x ε (g, v) ∈ θ '' S := by
    refine ⟨(0, (v : W)), h0v_S, ?_⟩
    have heq := (hθ_eq hθ_mem).symm
    simpa [Function.comp_apply, Diffeomorph.smul_apply, transverseExpSliceMap_apply,
      sweptExpSliceMap_apply] using heq
  refine mem_of_superset (himg_open.mem_nhds hy_img) ?_
  rintro _ ⟨⟨q, u⟩, ⟨hqu_src, hqU𝔪, huUW⟩, rfl⟩
  obtain ⟨uB, huB_mem, rfl⟩ := huUW
  refine ⟨(g * lieExp (I := IG) (G := G) (q : LeftInvariantDerivation IG G), uB),
    hprod_sub ⟨hqU𝔪, huB_mem⟩, ?_⟩
  have heq := hθ_eq hqu_src
  simpa [Function.comp_apply, Diffeomorph.smul_apply, transverseExpSliceMap_apply,
    sweptExpSliceMap_apply, mul_smul] using heq

/-- **The Riemannian Slice Theorem (Koszul–Palais).** Let `G` be a compact finite-dimensional real
Lie group acting smoothly by Riemannian isometries on a boundaryless Hausdorff finite-dimensional
Riemannian manifold `X`. At each point `x : X`, there exists `ε > 0` such that:
1. `Metric.ball (0 : TangentSpace IX x) ε` is a normal geodesic ball at `x`;
2. the swept tube map `sweptExpSliceMap IG IX G x ε : G × Metric.ball (0 : W) ε → X` is an open
   map and the slice map `v ↦ riemannianExp IX X x v` is continuous on `Metric.ball (0 : W) ε`;
3. for all `g : G` and `v, w ∈ Metric.ball (0 : W) ε`,
   `g • riemannianExp IX X x v = riemannianExp IX X x w` holds if and only if
   `g ∈ MulAction.stabilizer G x` and `orthogonalSubrepresentation IG IX G x hinv ⟨g, hg⟩ v = w`. -/
theorem exists_riemannian_slice_ball [CompactSpace G]
    (hinv : ∀ (a : G) (y : X) (v w : TangentSpace IX y),
      inner ℝ (mfderiv IX IX (a • ·) y v) (mfderiv IX IX (a • ·) y w) = inner ℝ v w)
    (x : X) :
    ∃ ε : ℝ, 0 < ε ∧
      IsNormalDomain IX X x (Metric.ball 0 ε) ∧
      IsOpenMap (sweptExpSliceMap IG IX G x ε) ∧
      Continuous (fun v : Metric.ball (0 : (orbitTangentSubspace IG IX G x)ᗮ) ε ↦
        riemannianExp IX X x ((v : (orbitTangentSubspace IG IX G x)ᗮ) : TangentSpace IX x)) ∧
      ∀ (g : G) (v w : Metric.ball (0 : (orbitTangentSubspace IG IX G x)ᗮ) ε),
        g • riemannianExp IX X x ((v : (orbitTangentSubspace IG IX G x)ᗮ) : TangentSpace IX x) =
          riemannianExp IX X x ((w : (orbitTangentSubspace IG IX G x)ᗮ) : TangentSpace IX x) ↔
          ∃ hg : g ∈ MulAction.stabilizer G x,
            orthogonalSubrepresentation IG IX G x hinv ⟨g, hg⟩ (v : _) = (w : _) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  let _ : ContinuousSMul G X := ContMDiffSMul.continuousSMul (I := IG) (I' := IX) ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation IG G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let H := MulAction.stabilizer G x
  let W := (orbitTangentSubspace IG IX G x)ᗮ
  have hH_closed : IsClosed (H : Set G) := by
    have hset : (H : Set G) = (fun g : G ↦ g • x) ⁻¹' {x} := by
      ext g
      exact MulAction.mem_stabilizer_iff
    rw [hset]
    exact isClosed_singleton.preimage (continuous_id.smul continuous_const)
  obtain ⟨r_norm, hr_norm, hnorm_dom⟩ := exists_isNormalDomain_ball (I := IX) (M := X) x
  obtain ⟨𝔪, ε₀, h𝔪_compl, hε₀, _, hf_prod⟩ :=
    TauCeti.Lie.exists_complement_data_of_isClosed_subgroup (I := IG) hH_closed
  have hΨ_diffeo : IsLocalDiffeomorphAt (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, W)) IX ∞
      (transverseExpSliceMap IG IX G x 𝔪) (0, 0) :=
    isLocalDiffeomorphAt_transverseExpSliceMap_zero IG IX G x h𝔪_compl
  have hcont_zero : Tendsto (fun w : W ↦ ((0 : 𝔪), w)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  obtain ⟨δ₁, hδ₁, hball_δ₁⟩ :=
    Metric.mem_nhds_iff.mp (hcont_zero.eventually hΨ_diffeo.eventually)
  obtain ⟨t_inj, ht_inj_nhds, hΨ_inj_t⟩ := hΨ_diffeo.exists_mem_nhds_injOn
  obtain ⟨δ_Ψ, hδ_Ψ, hball_δΨ⟩ := Metric.mem_nhds_iff.mp ht_inj_nhds
  have hΨ_inj : InjOn (transverseExpSliceMap IG IX G x 𝔪)
      (Metric.ball (0 : 𝔪) δ_Ψ ×ˢ Metric.ball (0 : W) δ_Ψ) := by
    refine hΨ_inj_t.mono fun p hp ↦ hball_δΨ ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hp.1, hp.2⟩
  let 𝔥 := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := IG) H).toSubmodule
  let δ_q := min ε₀ δ_Ψ
  have hδ_q : 0 < δ_q := lt_min hε₀ hδ_Ψ
  let A : Set (𝔥 × 𝔪) := (Prod.snd : 𝔥 × 𝔪 → 𝔪) ⁻¹' Metric.ball (0 : 𝔪) δ_q
  have hA_nhds : A ∈ 𝓝 (0 : 𝔥 × 𝔪) :=
    continuousAt_snd.preimage_mem_nhds (Metric.ball_mem_nhds (0 : 𝔪) hδ_q)
  have hinv_one : (hf_prod.localInverse (1 : G) : 𝔥 × 𝔪) = 0 := by
    have h := hf_prod.localInverse_left_inv (x' := (0 : 𝔥 × 𝔪)) hf_prod.localInverse_mem_target
    simpa only [Submodule.lieExpMulLieExp_zero] using h
  have hsource_one : (1 : G) ∈ hf_prod.localInverse.source := by
    simpa only [Submodule.lieExpMulLieExp_zero] using hf_prod.localInverse_mem_source
  let V_one : Set G := hf_prod.localInverse.source ∩ hf_prod.localInverse ⁻¹' A
  have hV_one_nhds : V_one ∈ 𝓝 (1 : G) := by
    refine Filter.inter_mem (hf_prod.localInverse_open_source.mem_nhds hsource_one) ?_
    have hA' : A ∈ 𝓝 (hf_prod.localInverse (Submodule.lieExpMulLieExp 𝔥 𝔪 0)) := by
      rw [Submodule.lieExpMulLieExp_zero, hinv_one]
      exact hA_nhds
    simpa only [Submodule.lieExpMulLieExp_zero] using
      hf_prod.contMDiffAt_localInverse.continuousAt.preimage_mem_nhds hA'
  let U_1 : Set G := interior V_one
  have h1_U1 : (1 : G) ∈ U_1 := mem_interior_iff_mem_nhds.mpr hV_one_nhds
  let N_H : Set G := ⋃ h ∈ (H : Set G), (fun k : G ↦ h * k) '' U_1
  have hNH_open : IsOpen N_H :=
    isOpen_biUnion fun h _ ↦ (Homeomorph.mulLeft h).isOpenMap U_1 isOpen_interior
  have hH_sub_NH : (H : Set G) ⊆ N_H := fun h hh ↦
    mem_biUnion hh ⟨1, h1_U1, mul_one h⟩
  let K : Set G := N_Hᶜ
  have hK_compact : IsCompact K := hNH_open.isClosed_compl.isCompact
  let Ω : Set W := ((↑) : W → TangentSpace IX x) ⁻¹' expDomain IX X x
  have hΩ_open : IsOpen Ω := (isOpen_expDomain (I := IX) x).preimage W.subtypeL.continuous
  have h0_Ω : (0 : W) ∈ Ω := zero_mem_expDomain (I := IX) x
  let U_dom : Set (G × (W × W)) := Set.univ ×ˢ (Ω ×ˢ Ω)
  have hUdom_open : IsOpen U_dom := isOpen_univ.prod (hΩ_open.prod hΩ_open)
  let F_sep : G × (W × W) → X × X := fun p ↦
    (p.1 • riemannianExp IX X x (p.2.1 : TangentSpace IX x),
      riemannianExp IX X x (p.2.2 : TangentSpace IX x))
  have hF_contOn : ContinuousOn F_sep U_dom := by
    have hexp1 : ContinuousOn (fun p : G × (W × W) ↦
        riemannianExp IX X x (p.2.1 : TangentSpace IX x)) U_dom :=
      (continuousOn_riemannianExp (I := IX) x).comp
        (W.subtypeL.continuous.comp (continuous_fst.comp continuous_snd)).continuousOn
        fun _ hp ↦ hp.2.1
    have hexp2 : ContinuousOn (fun p : G × (W × W) ↦
        riemannianExp IX X x (p.2.2 : TangentSpace IX x)) U_dom :=
      (continuousOn_riemannianExp (I := IX) x).comp
        (W.subtypeL.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn
        fun _ hp ↦ hp.2.2
    exact (continuous_smul.comp_continuousOn (continuousOn_fst.prodMk hexp1)).prodMk hexp2
  let O_sep : Set (G × (W × W)) := U_dom ∩ F_sep ⁻¹' (diagonal X)ᶜ
  have hOsep_open : IsOpen O_sep :=
    hF_contOn.isOpen_inter_preimage hUdom_open isClosed_diagonal.isOpen_compl
  have hK_sub_Osep : K ×ˢ {((0 : W), (0 : W))} ⊆ O_sep := by
    rintro ⟨g, vw⟩ ⟨hgK, hvw⟩
    rw [mem_singleton_iff] at hvw
    subst hvw
    refine ⟨⟨mem_univ g, h0_Ω, h0_Ω⟩, ?_⟩
    simp only [F_sep, mem_preimage, mem_compl_iff, mem_diagonal_iff, ZeroMemClass.coe_zero,
      riemannianExp_zero]
    intro hgx
    exact hgK (hH_sub_NH hgx)
  obtain ⟨U_K, V_0, _, hV0_open, hK_sub_UK, h0_V0, hUK_V0_sub⟩ :=
    generalized_tube_lemma hK_compact isCompact_singleton hOsep_open hK_sub_Osep
  obtain ⟨δ_K, hδ_K, hball_δK⟩ :=
    Metric.mem_nhds_iff.mp (hV0_open.mem_nhds (h0_V0 (mem_singleton _)))
  let ε := min (min r_norm δ₁) (min δ_Ψ δ_K)
  have hε : 0 < ε := lt_min (lt_min hr_norm hδ₁) (lt_min hδ_Ψ hδ_K)
  have hε_rnorm : ε ≤ r_norm := (min_le_left _ _).trans (min_le_left _ _)
  have hε_δ₁ : ε ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hε_δΨ : ε ≤ δ_Ψ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_δK : ε ≤ δ_K := (min_le_right _ _).trans (min_le_right _ _)
  have hnorm_ε : IsNormalDomain IX X x (Metric.ball 0 ε) :=
    hnorm_dom.ball (Metric.ball_subset_ball hε_rnorm) hε
  have hopen_swept : IsOpenMap (sweptExpSliceMap IG IX G x ε) :=
    isOpenMap_sweptExpSliceMap_of_forall_isLocalDiffeomorphAt IG IX G x fun w hw ↦
      hball_δ₁ (Metric.ball_subset_ball hε_δ₁ hw)
  have hslice_cont : Continuous (fun v : Metric.ball (0 : W) ε ↦
      riemannianExp IX X x ((v : W) : TangentSpace IX x)) := by
    refine (continuousOn_riemannianExp (I := IX) x).comp_continuous
      (W.subtypeL.continuous.comp continuous_subtypeVal) fun v ↦ ?_
    apply hnorm_ε.subset_expDomain
    rw [Metric.mem_ball, dist_zero_right, Submodule.norm_coe]
    exact mem_ball_zero_iff.mp v.property
  refine ⟨ε, hε, hnorm_ε, hopen_swept, hslice_cont, fun g v w ↦ ⟨fun h_eq ↦ ?_, ?_⟩⟩
  · have hg_NH : g ∈ N_H := by
      by_contra hgK
      have hvw_V0 : ((v : W), (w : W)) ∈ V_0 := by
        apply hball_δK
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.ball_subset_ball hε_δK v.property, Metric.ball_subset_ball hε_δK w.property⟩
      have hmem_O := hUK_V0_sub (Set.mk_mem_prod (hK_sub_UK hgK) hvw_V0)
      exact hmem_O.2 h_eq
    rw [mem_iUnion₂] at hg_NH
    rcases hg_NH with ⟨h₀, hh₀, k, hk_U1, h_eq_k⟩
    change h₀ * k = g at h_eq_k
    rw [← h_eq_k] at h_eq ⊢
    have hk_V : k ∈ V_one := interior_subset hk_U1
    let z : 𝔥 × 𝔪 := hf_prod.localInverse k
    have hk_prod : lieExp (I := IG) (z.1 : LeftInvariantDerivation IG G) *
        lieExp (I := IG) (z.2 : LeftInvariantDerivation IG G) = k := by
      simpa only [z, Function.comp_apply, Submodule.lieExpMulLieExp_apply] using
        hf_prod.localInverse_right_inv hk_V.1
    have hz₁_H : lieExp (I := IG) (z.1 : LeftInvariantDerivation IG G) ∈ H :=
      TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hH_closed
        ((LieSubalgebra.mem_toSubmodule _).mp z.1.property)
    let h₁ : G := h₀ * lieExp (I := IG) (z.1 : LeftInvariantDerivation IG G)
    have hh₁ : h₁ ∈ H := H.mul_mem hh₀ hz₁_H
    have hg_decomp : h₀ * k = h₁ * lieExp (I := IG) (z.2 : LeftInvariantDerivation IG G) := by
      rw [← hk_prod, mul_assoc]
    let h₁_sub : H := ⟨h₁, hh₁⟩
    let w' : W := orthogonalSubrepresentation IG IX G x hinv h₁_sub⁻¹ (w : W)
    have hΨ_eq : transverseExpSliceMap IG IX G x 𝔪 (z.2, (v : W)) =
        transverseExpSliceMap IG IX G x 𝔪 (0, w') := by
      rw [transverseExpSliceMap_apply, transverseExpSliceMap_apply, ZeroMemClass.coe_zero,
        lieExp_zero, one_smul]
      have hinv_smul : (h₁⁻¹ : G) • riemannianExp IX X x ((w : W) : TangentSpace IX x) =
          riemannianExp IX X x (w' : TangentSpace IX x) := by
        rw [coe_orthogonalSubrepresentation_apply]
        exact riemannianExp_smul_eq_of_mem_stabilizer IG IX G hinv h₁_sub⁻¹ w
      rw [← hinv_smul, ← h_eq, hg_decomp, mul_smul, inv_smul_smul]
    have hz₂_ball : z.2 ∈ Metric.ball (0 : 𝔪) δ_Ψ :=
      Metric.ball_subset_ball (min_le_right ε₀ δ_Ψ) hk_V.2
    have hv_ball : (v : W) ∈ Metric.ball (0 : W) δ_Ψ := Metric.ball_subset_ball hε_δΨ v.property
    have hw'_ball : w' ∈ Metric.ball (0 : W) δ_Ψ := by
      rw [mem_ball_zero_iff, norm_orthogonalSubrepresentation_apply]
      exact mem_ball_zero_iff.mp (Metric.ball_subset_ball hε_δΨ w.property)
    have hpair_eq := hΨ_inj ⟨hz₂_ball, hv_ball⟩ ⟨Metric.mem_ball_self hδ_Ψ, hw'_ball⟩ hΨ_eq
    have hz₂_zero : z.2 = 0 := congrArg Prod.fst hpair_eq
    have hg_eq_h₁ : h₀ * k = h₁ := by
      rw [hg_decomp, hz₂_zero, ZeroMemClass.coe_zero, lieExp_zero, mul_one]
    have hg_H : h₀ * k ∈ H := hg_eq_h₁ ▸ hh₁
    refine ⟨hg_H, ?_⟩
    have hv_eq_w' : (v : W) = w' := congrArg Prod.snd hpair_eq
    have hsub_eq : (⟨h₀ * k, hg_H⟩ : H) = h₁_sub := Subtype.ext hg_eq_h₁
    rw [hsub_eq, hv_eq_w']
    change (orthogonalSubrepresentation IG IX G x hinv h₁_sub)
      ((orthogonalSubrepresentation IG IX G x hinv h₁_sub⁻¹) (w : W)) = (w : W)
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  · rintro ⟨hg, hvw⟩
    rw [← hvw, coe_orthogonalSubrepresentation_apply]
    exact riemannianExp_smul_eq_of_mem_stabilizer IG IX G hinv ⟨g, hg⟩ (v : W)

end RiemannianSlice

/-! ### 3. Intrinsic Orbit-Space Slice Open Embedding -/

section OrbitSpaceEmbedding

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) [IX.Boundaryless]
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [CompactSpace G]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  [T2Space X] [SecondCountableTopology X] [MulAction G X] [ContMDiffSMul IG IX ∞ G X]

/-- **Orbit-Space Slice Theorem.** At every point `x : X` of a smooth compact Lie group action on a
boundaryless Hausdorff second-countable finite-dimensional manifold, there exists an open
topological embedding from the linear isotropy quotient
`MulAction.orbitRel.Quotient (MulAction.stabilizer G x) (OrbitNormalSpace IG IX G x)` into the
ambient orbit space `MulAction.orbitRel.Quotient G X` sending `[0]` to `[x]`. -/
theorem exists_isOpenEmbedding_orbitRelQuotient_orbitNormalSpace (x : X) :
    ∃ ψ : MulAction.orbitRel.Quotient (MulAction.stabilizer G x)
        (OrbitNormalSpace IG IX G x) → MulAction.orbitRel.Quotient G X,
      IsOpenEmbedding ψ ∧
        ψ (Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G x)
          (OrbitNormalSpace IG IX G x)) 0) =
          Quotient.mk (MulAction.orbitRel G X) x := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  obtain ⟨g_met, hinv⟩ := exists_invariant_contMDiffRiemannianMetric IG IX G X
  let _ : Bundle.RiemannianBundle (fun y : X ↦ TangentSpace IX y) := ⟨g_met.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle IX ∞ EX (fun y : X ↦ TangentSpace IX y) :=
    Bundle.instIsContMDiffRiemannianBundle g_met
  open Bundle in
  obtain ⟨ε, hε, _, hopen_swept, hslice_cont, htube_iff⟩ :=
    exists_riemannian_slice_ball IG IX G hinv x
  let H := MulAction.stabilizer G x
  let W := (orbitTangentSubspace IG IX G x)ᗮ
  let B := Metric.ball (0 : W) ε
  let ρ_W := orthogonalSubrepresentation IG IX G x hinv
  let actB : MulAction H B :=
    { smul h u := ⟨ρ_W h u, by
        rw [mem_ball_zero_iff]
        exact (norm_orthogonalSubrepresentation_apply IG IX G x hinv h u.val).trans_lt
          (mem_ball_zero_iff.mp u.property)⟩
      one_smul u := Subtype.ext <| by change ρ_W 1 u.val = u.val; rw [map_one, one_apply_eq_self]
      mul_smul h₁ h₂ u := Subtype.ext <| by
        change ρ_W (h₁ * h₂) u.val = ρ_W h₁ (ρ_W h₂ u.val)
        rw [map_mul, mul_apply_eq_comp] }
  let e_orth : OrbitNormalSpace IG IX G x ≃ₜ W :=
    (orthogonalEquivOrbitNormalSpace IG IX G x).symm.toHomeomorph
  let e_rad : W ≃ₜ B := radialBallHomeomorph W ε hε
  let e_NB : OrbitNormalSpace IG IX G x ≃ₜ B := e_orth.trans e_rad
  have he_NB_equiv : ∀ (h : H) (u : OrbitNormalSpace IG IX G x),
      e_NB (h • u) = @SMul.smul H B actB.toSMul h (e_NB u) := by
    intro h u
    apply Subtype.ext
    change (e_rad (e_orth (h • u)) : W) = ρ_W h (e_rad (e_orth u))
    have horth : e_orth (h • u) = ρ_W h (e_orth u) :=
      orthogonalEquivOrbitNormalSpace_symm_smul IG IX G x hinv h u
    rw [horth]
    exact coe_radialBallHomeomorph_map hε
      (L := (ρ_W h).toLinearMap) (norm_orthogonalSubrepresentation_apply IG IX G x hinv h)
      (e_orth u)
  let e_quot : MulAction.orbitRel.Quotient H (OrbitNormalSpace IG IX G x) ≃ₜ
      @MulAction.orbitRel.Quotient H B _ actB :=
    @orbitRelQuotientHomeomorphOfEquivariant H (OrbitNormalSpace IG IX G x) B _ _ _ _ actB
      e_NB he_NB_equiv
  let σ : B → X := fun v ↦ riemannianExp IX X x ((v : W) : TangentSpace IX x)
  let relB := @MulAction.orbitRel H B _ actB
  let π_B : B → Quotient relB := Quotient.mk relB
  let π_X : X → MulAction.orbitRel.Quotient G X := Quotient.mk (MulAction.orbitRel G X)
  let ι : Quotient relB → MulAction.orbitRel.Quotient G X :=
    Quotient.lift (π_X ∘ σ) fun v₁ v₂ ⟨h, hh⟩ ↦ by
      dsimp only [Function.comp_apply]
      apply Quotient.sound
      refine ⟨(h : G), ?_⟩
      have hh' : ρ_W h v₂.val = v₁.val := congrArg Subtype.val hh
      exact (htube_iff (h : G) v₂ v₁).mpr ⟨h.property, hh'⟩
  have hι_cont : Continuous ι :=
    continuous_quot_lift _ (continuous_quotient_mk'.comp hslice_cont)
  have hι_inj : Injective ι := by
    refine Quotient.ind₂ fun v₁ v₂ h_eq ↦ ?_
    obtain ⟨g, hg⟩ := Quotient.exact h_eq
    dsimp only at hg
    obtain ⟨hgH, hact⟩ := (htube_iff g v₂ v₁).mp hg
    exact Quotient.sound ⟨⟨g, hgH⟩, Subtype.ext hact⟩
  have hι_open : IsOpenMap ι := by
    let _ : ContinuousSMul G X := ContMDiffSMul.continuousSMul (I := IG) (I' := IX) ∞
    intro U hU
    let U' : Set B := π_B ⁻¹' U
    have hU'_open : IsOpen U' := hU.preimage continuous_quotient_mk'
    have himg_eq : ι '' U = π_X '' (sweptExpSliceMap IG IX G x ε '' (Set.univ ×ˢ U')) := by
      ext z
      constructor
      · rintro ⟨q, hqU, rfl⟩
        obtain ⟨v, rfl⟩ := Quotient.mk_surjective q
        refine ⟨σ v, ⟨((1 : G), v), ⟨mem_univ _, hqU⟩, ?_⟩, rfl⟩
        rw [sweptExpSliceMap_apply, one_smul]
      · rintro ⟨_, ⟨⟨g, v⟩, ⟨-, hvU'⟩, rfl⟩, rfl⟩
        refine ⟨π_B v, hvU', ?_⟩
        dsimp only [ι, π_B, Quotient.lift_mk, Function.comp_apply, sweptExpSliceMap_apply, σ]
        exact (@Quotient.sound X (MulAction.orbitRel G X) _ _ ⟨g, rfl⟩).symm
    rw [himg_eq]
    exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap _
      (hopen_swept _ (isOpen_univ.prod hU'_open))
  have hι_emb : IsOpenEmbedding ι :=
    .of_continuous_injective_isOpenMap hι_cont hι_inj hι_open
  refine ⟨ι ∘ e_quot, hι_emb.comp e_quot.isOpenEmbedding, ?_⟩
  have he0 : e_NB 0 = ⟨0, Metric.mem_ball_self hε⟩ := by
    apply Subtype.ext
    change (radialBallHomeomorph W ε hε (e_orth 0) : W) = 0
    have ho0 : e_orth 0 = 0 := map_zero (orthogonalEquivOrbitNormalSpace IG IX G x).symm
    rw [ho0, coe_radialBallHomeomorph_apply, smul_zero]
  have heq0 : e_quot (Quotient.mk _ 0) = Quotient.mk relB ⟨0, Metric.mem_ball_self hε⟩ := by
    change @orbitRelQuotientHomeomorphOfEquivariant H (OrbitNormalSpace IG IX G x) B _ _ _ _ actB
        e_NB he_NB_equiv (Quotient.mk _ 0) = _
    rw [@orbitRelQuotientHomeomorphOfEquivariant_mk H (OrbitNormalSpace IG IX G x) B _ _ _ _ actB
      e_NB he_NB_equiv 0, he0]
  rw [Function.comp_apply, heq0]
  change π_X (riemannianExp IX X x (0 : TangentSpace IX x)) = π_X x
  rw [riemannianExp_zero]

end OrbitSpaceEmbedding

end Manifold
