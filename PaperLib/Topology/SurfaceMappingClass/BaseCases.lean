module

public import PaperLib.Topology.SurfaceMappingClass.DehnTwist
public import PaperLib.Topology.SurfaceMappingClass.TorelliCongruence
public import PaperLib.Topology.SurfaceMappingClass.Torus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Sphere.Connected

import PaperLib.AlgebraicTopology.Singular.SimplicialVolume
import PaperLib.AlgebraicTopology.Sphere.Degree
import PaperLib.Topology.SurfaceMappingClass.AlexanderSeam
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# Base Cases and Sharpness Counterexamples for Surface Mapping Class Groups

Under standard Lean axioms, foundation, low-genus base cases, and hypothesis-sharpness
counterexamples for surface
mapping class groups:

1. **Dehn twist generator set & orientation preservation**:
   `Homeomorph.MappingClassGroup.dehnTwistGeneratorSet`, homeomorphism transport
   (`congr_dehnTwistGeneratorSet`), boundary-exclusion complement nonemptiness
   (`compl_range_nonempty_of_isAnnularCollar`), (under standard Lean axioms) degree-$+1$ theorem
   (`degree_twistHomeomorph`), and `Subgroup.closure (dehnTwistGeneratorSet M) ≤
   o.orientedMappingClassSubgroup hE` on closed oriented $2$-manifolds.
2. **Base Case 1 ($S^1$)**: bijectivity of `toOutFundamentalGroup (1 : Circle)` and
   torsion-freeness of `homologicalTorelliSubgroup z`.
3. **Base Case 2 ($T^2 = S^1 \times S^1$)**: `outAutFundamentalGroupTorusMulEquiv :
   Out(π₁(T²)) ≃* GL₂(ℤ)` intertwining `toOutFundamentalGroup (1, 1)` with `torusGLHom`,
   surjectivity, kernel/Torelli identifications, explicit
   implanted annular collars `torusMeridianCollar` and `torusLongitudeCollar`, and
   `range_torusSL_le_closure_dehnTwistGeneratorSet`.
4. **Sharpness counterexamples**: $g = 0$ ($S^2$, via `sphereTwoAntipodalHomeomorph`), non-compact
   cylinder ($S^1 \times \mathbb{R}$, via end-preservation and `circleProdRealFlip` /
   `circleProdRealHalfTurn`), and nonempty boundary (`CompactAnnulus` rel `annulusBoundary`, via
   free homotopy of `annulusTwistHomeo 1` to `id`).

## Main declarations

- `Homeomorph.MappingClassGroup.dehnTwistGeneratorSet`, `congr_dehnTwistGeneratorSet`,
  `TauCeti.HomologicalOrientation.compl_range_nonempty_of_isAnnularCollar`,
  `degree_twistHomeomorph`, `dehnTwistGeneratorSet_subset_orientedMappingClassSubgroup`,
  `closure_dehnTwistGeneratorSet_le_orientedMappingClassSubgroup`
- `Homeomorph.MappingClassGroup.bijective_toOutFundamentalGroup_circle`,
  `isMulTorsionFree_homologicalTorelliSubgroup_circle`
- `Homeomorph.MappingClassGroup.outAutFundamentalGroupTorusMulEquiv`,
  `outAutFundamentalGroupTorusMulEquiv_comp_toOutFundamentalGroup`,
  `surjective_toOutFundamentalGroup_torus`, `ker_toOutFundamentalGroup_torus_eq_ker_torusGLHom`,
  `homologicalTorelliSubgroup_torus_eq_ker_torusGLHom`,
  `Homeomorph.torusMeridianCollar`,
  `isAnnularCollar_torusMeridianCollar`, `torusLongitudeCollar`,
  `isAnnularCollar_torusLongitudeCollar`,
  `Homeomorph.MappingClassGroup.range_torusSL_le_closure_dehnTwistGeneratorSet`
- `Homeomorph.sphereTwoAntipodalHomeomorph`, `circleProdRealFlip`, `circleProdRealHalfTurn`,
  `Homeomorph.MappingClassGroup.not_injective_toOutFundamentalGroup_sphere_two`,
  `not_isMulTorsionFree_homologicalTorelliSubgroup_sphere_two`,
  `closure_dehnTwistGeneratorSet_ne_top_sphere_two`,
  `not_injective_toOutFundamentalGroup_circle_prod_real`,
  `not_isMulTorsionFree_homologicalTorelliSubgroup_circle_prod_real`,
  `mk_circleProdRealHalfTurn_notMem_closure_dehnTwistGeneratorSet`,
  `not_injective_relToOutFundamentalGroup_compactAnnulus`
-/

public section

open Set Topology Metric Real Matrix
open scoped unitInterval MatrixGroups

/-! ### 1. Dehn Twist Generator Set and Orientation Preservation on Closed Oriented Surfaces -/

namespace Homeomorph.MappingClassGroup

/-- The *Dehn twist generator set* of a topological space `X`: all extended mapping classes
`[T_{ι, 1}] ∈ MappingClassGroup X` obtained from admissible annular collars
`ι : C(CompactAnnulus, X)` in `(X, ∅)`. -/
def dehnTwistGeneratorSet (X : Type*) [TopologicalSpace X] : Set (MappingClassGroup X) :=
  {x | ∃ (ι : C(TopologicalSpace.CompactAnnulus, X))
    (hι : TopologicalSpace.IsAnnularCollar (∅ : Set X) ι),
    x = MappingClassGroup.mk (hι.twistHomeomorph 1)}

/-- Unfolding lemma for `dehnTwistGeneratorSet`. -/
theorem dehnTwistGeneratorSet_def (X : Type*) [TopologicalSpace X] :
    dehnTwistGeneratorSet X =
      {x | ∃ (ι : C(TopologicalSpace.CompactAnnulus, X))
        (hι : TopologicalSpace.IsAnnularCollar (∅ : Set X) ι),
        x = MappingClassGroup.mk (hι.twistHomeomorph 1)} := by rfl

/-- Membership characterization for `dehnTwistGeneratorSet`. -/
@[grind =]
theorem mem_dehnTwistGeneratorSet_iff {X : Type*} [TopologicalSpace X]
    {x : MappingClassGroup X} :
    x ∈ dehnTwistGeneratorSet X ↔
      ∃ (ι : C(TopologicalSpace.CompactAnnulus, X))
        (hι : TopologicalSpace.IsAnnularCollar (∅ : Set X) ι),
        x = MappingClassGroup.mk (hι.twistHomeomorph 1) := by rfl

private lemma image_congr_dehnTwistGeneratorSet_subset {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    congr e '' dehnTwistGeneratorSet X ⊆ dehnTwistGeneratorSet Y := by
  rintro _ ⟨_, ⟨ι, hι, rfl⟩, rfl⟩
  have hι' : TopologicalSpace.IsAnnularCollar (∅ : Set Y) (e.toContinuousMap.comp ι) :=
    (hι.comp_homeomorph e).to_empty
  refine ⟨e.toContinuousMap.comp ι, hι', ?_⟩
  rw [congr_mk, hι.homeoCongr_twistHomeomorph e 1]
  exact congrArg mk (TopologicalSpace.IsAnnularCollar.twistHomeomorph_congr_set _ hι' 1)

/-- Transporting `dehnTwistGeneratorSet X` along a homeomorphism `e : X ≃ₜ Y` recovers
`dehnTwistGeneratorSet Y`. -/
@[simp]
theorem congr_dehnTwistGeneratorSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    congr e '' dehnTwistGeneratorSet X = dehnTwistGeneratorSet Y := by
  refine Subset.antisymm (image_congr_dehnTwistGeneratorSet_subset e) fun y hy ↦ ?_
  have hx : (congr e).symm y ∈ dehnTwistGeneratorSet X := by
    rw [congr_symm]; exact image_congr_dehnTwistGeneratorSet_subset e.symm ⟨y, hy, rfl⟩
  exact ⟨(congr e).symm y, hx, (congr e).apply_symm_apply y⟩

end Homeomorph.MappingClassGroup

namespace TauCeti.HomologicalOrientation

section ClosedOrientedSurfaceTwists

variable {M E : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- Every admissible annular collar `ι : C(CompactAnnulus, M)` into a $2$-manifold `M` without
boundary misses at least one point of `M`, since `CompactAnnulus` has nonempty intrinsic boundary
`manifoldBoundary2` while `M` does not. -/
theorem compl_range_nonempty_of_isAnnularCollar (hE : Module.finrank ℝ E = 2) {A : Set M}
    {ι : C(TopologicalSpace.CompactAnnulus, M)} (hι : TopologicalSpace.IsAnnularCollar A ι) :
    (Set.range ι)ᶜ.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
  let e : TopologicalSpace.CompactAnnulus ≃ₜ M :=
    (hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h)).trans (Homeomorph.Set.univ M)
  let p₀ : TopologicalSpace.CompactAnnulus := (0, 0)
  have hp₀ : p₀ ∈ TopologicalSpace.manifoldBoundary2 TopologicalSpace.CompactAnnulus := by
    rw [TopologicalSpace.manifoldBoundary2_compactAnnulus, TopologicalSpace.mem_annulusBoundary_iff]
    exact Or.inl rfl
  let L : E ≃ₜ ℝ × ℝ :=
    (Module.finBasisOfFinrankEq ℝ E hE).equivFun.toContinuousLinearEquiv.toHomeomorph.trans
      Homeomorph.finTwoArrow
  exact TopologicalSpace.notMem_manifoldBoundary2_of_exists_planeChart
    ((chartAt E (e p₀)).trans L.toOpenPartialHomeomorph)
    ⟨mem_chart_source E (e p₀), trivial⟩ ((e.mem_manifoldBoundary2_iff p₀).mpr hp₀)

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **Under standard Lean axioms, degree-$+1$ theorem for implanted Dehn twists**: on a compact,
connected, Hausdorff
oriented $2$-manifold `M` modeled on `E` (`finrank ℝ E = 2`), every implanted Dehn twist
`hι.twistHomeomorph k` along an admissible annular collar has homological degree `1`. -/
theorem degree_twistHomeomorph (o : HomologicalOrientation M E 2) (hE : Module.finrank ℝ E = 2)
    {A : Set M} {ι : C(TopologicalSpace.CompactAnnulus, M)}
    (hι : TopologicalSpace.IsAnnularCollar A ι) (k : ℤ) :
    o.degree o hE (hι.twistHomeomorph k).toContinuousMap = 1 := by
  obtain ⟨y, hy⟩ := compl_range_nonempty_of_isAnnularCollar (E := E) hE hι
  let f : M ≃ₜ M := hι.twistHomeomorph k
  have hfy : f y = y := hι.twistHomeomorph_apply_of_notMem_range k hy
  have hfib : f.toContinuousMap ⁻¹' {y} = {y} := Set.ext fun x ↦
    ⟨fun h ↦ f.injective (h.trans hfy.symm), fun h ↦ h ▸ hfy⟩
  have hfg : f.toContinuousMap =ᶠ[𝓝 y] ContinuousMap.id M := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨(Set.range ι)ᶜ, hι.isClosed_range.isOpen_compl.mem_nhds hy,
      fun _ hz ↦ hι.twistHomeomorph_apply_of_notMem_range k hz⟩
  rw [← o.localDegree_eq_degree o hE hE f.continuous.isProperMap y,
    o.localDegree_eq_localIndex o hE hE f.toContinuousMap hfib,
    o.localIndex_congr o hE hfg, o.localIndex_id hE]

/-- Every element of `Homeomorph.MappingClassGroup.dehnTwistGeneratorSet M` belongs to
`o.orientedMappingClassSubgroup hE` on a compact, connected, Hausdorff oriented $2$-manifold. -/
theorem dehnTwistGeneratorSet_subset_orientedMappingClassSubgroup
    (o : HomologicalOrientation M E 2) (hE : Module.finrank ℝ E = 2) :
    Homeomorph.MappingClassGroup.dehnTwistGeneratorSet M ⊆
      (o.orientedMappingClassSubgroup hE : Set (Homeomorph.MappingClassGroup M)) := by
  rintro _ ⟨ι, hι, rfl⟩
  exact (o.mk_mem_orientedMappingClassSubgroup_iff hE).mpr (o.degree_twistHomeomorph hE hι 1)

/-- The subgroup generated by all implanted Dehn twists lies inside
`o.orientedMappingClassSubgroup hE` on any compact, connected, Hausdorff oriented $2$-manifold. -/
theorem closure_dehnTwistGeneratorSet_le_orientedMappingClassSubgroup
    (o : HomologicalOrientation M E 2) (hE : Module.finrank ℝ E = 2) :
    Subgroup.closure (Homeomorph.MappingClassGroup.dehnTwistGeneratorSet M) ≤
      o.orientedMappingClassSubgroup hE := by
  rw [Subgroup.closure_le]
  exact o.dehnTwistGeneratorSet_subset_orientedMappingClassSubgroup hE

end ClosedOrientedSurfaceTwists

end TauCeti.HomologicalOrientation

/-! ### 2. Base Case (under standard Lean axioms) 1: Circle $S^1$ -/

namespace Homeomorph.MappingClassGroup

section CircleBaseCase

private lemma mulAut_multiplicativeInt_apply (φ : MulAut (Multiplicative ℤ))
    (g : Multiplicative ℤ) :
    (φ g).toAdd = (φ (Multiplicative.ofAdd 1)).toAdd * g.toAdd := by
  have hpow : g = Multiplicative.ofAdd 1 ^ g.toAdd := by
    rw [← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd]
  conv_lhs => rw [hpow]
  rw [map_zpow φ, toAdd_zpow, zsmul_eq_mul, Int.cast_id, mul_comm]

private def mulAutMultiplicativeIntEquivUnits : MulAut (Multiplicative ℤ) ≃* ℤˣ where
  toFun φ :=
    { val := (φ (Multiplicative.ofAdd 1)).toAdd
      inv := (φ.symm (Multiplicative.ofAdd 1)).toAdd
      val_inv := by
        have h := mulAut_multiplicativeInt_apply φ (φ.symm (Multiplicative.ofAdd 1))
        rw [φ.apply_symm_apply, toAdd_ofAdd] at h; exact h.symm
      inv_val := by
        have h := mulAut_multiplicativeInt_apply φ.symm (φ (Multiplicative.ofAdd 1))
        rw [φ.symm_apply_apply, toAdd_ofAdd] at h; exact h.symm }
  invFun u :=
    { toFun := fun g ↦ Multiplicative.ofAdd ((u : ℤ) * g.toAdd)
      invFun := fun g ↦ Multiplicative.ofAdd (((u⁻¹ : ℤˣ) : ℤ) * g.toAdd)
      left_inv := fun g ↦ by
        simp only [toAdd_ofAdd, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          one_mul, ofAdd_toAdd]
      right_inv := fun g ↦ by
        simp only [toAdd_ofAdd, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          one_mul, ofAdd_toAdd]
      map_mul' := fun _ _ ↦ by simp [mul_add, ofAdd_add] }
  left_inv φ := by
    ext g; exact Multiplicative.toAdd.injective (mulAut_multiplicativeInt_apply φ g).symm
  right_inv _ := Units.ext (by simp)
  map_mul' φ ψ := Units.ext (mulAut_multiplicativeInt_apply φ (ψ (Multiplicative.ofAdd 1)))

/-- **Under standard Lean axioms, circle Dehn--Nielsen--Baer theorem**: the outer
fundamental-group representation
`toOutFundamentalGroup (1 : Circle) : MappingClassGroup Circle →* Out(π₁(S¹, 1))` is bijective. -/
theorem bijective_toOutFundamentalGroup_circle :
    Function.Bijective (toOutFundamentalGroup (1 : Circle)) := by
  let e : MulAut.OutAut (FundamentalGroup Circle (1 : Circle)) ≃* ℤˣ :=
    ((MulAut.OutAut.congr (Circle.fundamentalGroupMulEquiv (1 : Circle))).trans
      (MulAut.outAutMulEquivOfCommGroup (Multiplicative ℤ))).trans
      mulAutMultiplicativeIntEquivUnits
  have hne : toOutFundamentalGroup (1 : Circle) (mk Circle.conjHomeomorph) ≠ 1 := fun h1 ↦
    mk_conjHomeomorph_notMem_homologicalTorelliSubgroup (1 : Circle) <| by
      rw [mem_homologicalTorelliSubgroup_iff, toAbelianizationAut_def, MonoidHom.comp_apply, h1,
        map_one]
  have hconj : e (toOutFundamentalGroup (1 : Circle) (mk Circle.conjHomeomorph)) = -1 :=
    (Int.units_eq_one_or _).resolve_left fun h1 ↦ hne (e.injective (h1.trans (map_one e).symm))
  have hcomp : e.toMonoidHom.comp (toOutFundamentalGroup (1 : Circle)) =
      mappingClassGroupCircleMulEquiv.toMonoidHom := MonoidHom.ext fun x ↦ by
    rcases Int.units_eq_one_or (mappingClassGroupCircleMulEquiv x) with h1 | hneg
    · rw [mappingClassGroupCircleMulEquiv.injective (h1.trans (map_one _).symm), map_one, map_one]
    · rw [mappingClassGroupCircleMulEquiv.injective
        (hneg.trans mappingClassGroupCircleMulEquiv_mk_conjHomeomorph.symm),
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hconj, MulEquiv.coe_toMonoidHom,
        mappingClassGroupCircleMulEquiv_mk_conjHomeomorph]
  exact (Function.Bijective.of_comp_iff' e.bijective _).mp <| by
    change Function.Bijective (e.toMonoidHom.comp (toOutFundamentalGroup (1 : Circle)))
    rw [hcomp]; exact mappingClassGroupCircleMulEquiv.bijective

/-- On `Circle`, the homological Torelli subgroup $\mathcal{I}(S^1)$ is torsion-free at every
basepoint `z : Circle`. -/
theorem isMulTorsionFree_homologicalTorelliSubgroup_circle (z : Circle) :
    IsMulTorsionFree (homologicalTorelliSubgroup z) := by
  rw [homologicalTorelliSubgroup_circle_eq_bot z]; infer_instance

end CircleBaseCase

/-! ### 3. Base Case (under standard Lean axioms) 2: Genus-$1$ Torus $T^2 = S^1 \times S^1$ -/

section TorusBaseCase

private def prodMulIntEquivPi :
    (Multiplicative ℤ × Multiplicative ℤ) ≃* Multiplicative (Fin 2 → ℤ) where
  toFun p := Multiplicative.ofAdd ![p.1.toAdd, p.2.toAdd]
  invFun v := (Multiplicative.ofAdd (v.toAdd 0), Multiplicative.ofAdd (v.toAdd 1))
  left_inv p := by ext <;> simp
  right_inv v := by apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp
  map_mul' p q := by apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp

private noncomputable def torusFundamentalGroupMulEquiv :
    FundamentalGroup (Circle × Circle) ((1 : Circle), (1 : Circle)) ≃*
      Multiplicative (Fin 2 → ℤ) :=
  ((FundamentalGroup.prodMulEquiv (1 : Circle) (1 : Circle)).trans
    ((Circle.fundamentalGroupMulEquiv (1 : Circle)).prodCongr
      (Circle.fundamentalGroupMulEquiv (1 : Circle)))).trans prodMulIntEquivPi

private def mulAutMultiplicativePiToLinEquiv (φ : MulAut (Multiplicative (Fin 2 → ℤ))) :
    (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  AddEquiv.toIntLinearEquiv
    { toFun := fun v ↦ (φ (Multiplicative.ofAdd v)).toAdd
      invFun := fun v ↦ (φ.symm (Multiplicative.ofAdd v)).toAdd
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      map_add' := fun _ _ ↦ by simp [ofAdd_add] }

private def mulAutMultiplicativePiEquivGL :
    MulAut (Multiplicative (Fin 2 → ℤ)) ≃* GL (Fin 2) ℤ :=
  ({ toFun := fun φ ↦
      (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (Fin 2 → ℤ)).symm
        (mulAutMultiplicativePiToLinEquiv φ)
     invFun := fun L ↦
      let e := LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (Fin 2 → ℤ) L
      { toFun := fun g ↦ Multiplicative.ofAdd (e g.toAdd)
        invFun := fun g ↦ Multiplicative.ofAdd (e.symm g.toAdd)
        left_inv := fun _ ↦ by simp
        right_inv := fun _ ↦ by simp
        map_mul' := fun _ _ ↦ by simp [ofAdd_add] }
     left_inv := fun _ ↦ by ext g; simp [mulAutMultiplicativePiToLinEquiv]
     right_inv := fun _ ↦
      (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (Fin 2 → ℤ)).injective <| by
        ext v; simp [mulAutMultiplicativePiToLinEquiv]
     map_mul' := fun _ _ ↦
      (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (Fin 2 → ℤ)).injective <| by
        ext v; simp [mulAutMultiplicativePiToLinEquiv] } :
      MulAut (Multiplicative (Fin 2 → ℤ)) ≃* LinearMap.GeneralLinearGroup ℤ (Fin 2 → ℤ)).trans
    (Matrix.GeneralLinearGroup.toLin (n := Fin 2) (R := ℤ)).symm

/-- Canonical group isomorphism $\mathrm{Out}(\pi_1(S^1 \times S^1, (1, 1))) \simeq^*
\mathrm{GL}_2(\mathbb{Z})$ induced by the product fundamental-group identification
$\pi_1(S^1 \times S^1, (1, 1)) \simeq^* \mathbb{Z}^2$. -/
noncomputable def outAutFundamentalGroupTorusMulEquiv :
    MulAut.OutAut (FundamentalGroup (Circle × Circle) ((1 : Circle), (1 : Circle))) ≃*
      GL (Fin 2) ℤ :=
  ((MulAut.OutAut.congr torusFundamentalGroupMulEquiv).trans
    (MulAut.outAutMulEquivOfCommGroup (Multiplicative (Fin 2 → ℤ)))).trans
    mulAutMultiplicativePiEquivGL

private lemma toLin_outAutFundamentalGroupTorusMulEquiv_outAutMk
    (φ : MulAut (FundamentalGroup (Circle × Circle) ((1 : Circle), (1 : Circle))))
    (v : Fin 2 → ℤ) :
    (outAutFundamentalGroupTorusMulEquiv (MulAut.outAutMk _ φ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v =
      (torusFundamentalGroupMulEquiv
        (φ (torusFundamentalGroupMulEquiv.symm (Multiplicative.ofAdd v)))).toAdd := by
  have hstep : outAutFundamentalGroupTorusMulEquiv (MulAut.outAutMk _ φ) =
      mulAutMultiplicativePiEquivGL (MulAut.congr torusFundamentalGroupMulEquiv φ) := by
    rw [outAutFundamentalGroupTorusMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
      MulAut.outAutMk_apply, MulAut.OutAut.congr_mk, MulAut.outAutMulEquivOfCommGroup_mk]
  have hlin : Matrix.GeneralLinearGroup.toLin
      (outAutFundamentalGroupTorusMulEquiv (MulAut.outAutMk _ φ)) =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (Fin 2 → ℤ)).symm
        (mulAutMultiplicativePiToLinEquiv (MulAut.congr torusFundamentalGroupMulEquiv φ)) := by
    rw [hstep, mulAutMultiplicativePiEquivGL, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]; rfl
  simpa [Matrix.GeneralLinearGroup.toLin_apply, mulAutMultiplicativePiToLinEquiv,
    MulAut.congr_apply] using
    congrArg (fun L : LinearMap.GeneralLinearGroup ℤ (Fin 2 → ℤ) ↦
      (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (Fin 2 → ℤ) L) v) hlin

private lemma torusFundamentalGroupMulEquiv_torusCurve (p q : ℤ) :
    torusFundamentalGroupMulEquiv
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (TauCeti.torusCurve p q))) =
      Multiplicative.ofAdd ![p, q] := by
  have h1 : Circle.fundamentalGroupMulEquiv (1 : Circle)
      (FundamentalGroup.map (ContinuousMap.fst : C(Circle × Circle, Circle)) (1, 1)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (TauCeti.torusCurve p q)))) =
      Multiplicative.ofAdd p := by
    rw [TauCeti.FundamentalGroup.map_fromPath]
    change Circle.fundamentalGroupMulEquiv (1 : Circle)
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((TauCeti.torusCurve p q).map continuous_fst))) = _
    rw [Circle.fundamentalGroupMulEquiv_fromPath]
    exact congrArg Multiplicative.ofAdd <|
      Circle.degree_eq_of_sub_eq _ (θ := fun t : I ↦ 2 * π * (p * (t : ℝ))) (by fun_prop)
        (fun t ↦ by rw [Path.map_coe, Function.comp_apply, TauCeti.torusCurve_apply])
        (by simp; ring)
  have h2 : Circle.fundamentalGroupMulEquiv (1 : Circle)
      (FundamentalGroup.map (ContinuousMap.snd : C(Circle × Circle, Circle)) (1, 1)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (TauCeti.torusCurve p q)))) =
      Multiplicative.ofAdd q := by
    rw [TauCeti.FundamentalGroup.map_fromPath]
    change Circle.fundamentalGroupMulEquiv (1 : Circle)
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((TauCeti.torusCurve p q).map continuous_snd))) = _
    rw [Circle.fundamentalGroupMulEquiv_fromPath]
    exact congrArg Multiplicative.ofAdd <|
      Circle.degree_eq_of_sub_eq _ (θ := fun t : I ↦ 2 * π * (q * (t : ℝ))) (by fun_prop)
        (fun t ↦ by rw [Path.map_coe, Function.comp_apply, TauCeti.torusCurve_apply])
        (by simp; ring)
  change Multiplicative.ofAdd
    ![(Circle.fundamentalGroupMulEquiv (1 : Circle)
        (FundamentalGroup.prodMulEquiv (1 : Circle) (1 : Circle) _).1).toAdd,
      (Circle.fundamentalGroupMulEquiv (1 : Circle)
        (FundamentalGroup.prodMulEquiv (1 : Circle) (1 : Circle) _).2).toAdd] = _
  rw [FundamentalGroup.prodMulEquiv_apply]; dsimp only
  rw [h1, h2, toAdd_ofAdd, toAdd_ofAdd]

private lemma fundamentalGroupMulEquivOfPath_refl_cast {X : Type*} [TopologicalSpace X]
    {x y : X} (h : y = x) (c : Path x x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl x).cast rfl h)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c.cast h h)) := by
  subst h
  have hr : (Path.refl y).cast rfl rfl = Path.refl y := Path.ext rfl
  have hc : c.cast rfl rfl = c := Path.ext rfl
  rw [hr, hc, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  change FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((Path.refl y).symm.trans (c.trans (Path.refl y)))) = _
  rw [Path.refl_symm]
  exact congrArg FundamentalGroup.fromPath
    (Quotient.sound ((Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl _)))

/-- Exact intertwining identity: composing `toOutFundamentalGroup ((1 : Circle), (1 : Circle))` with
`outAutFundamentalGroupTorusMulEquiv` equals `Homeomorph.MappingClassGroup.torusGLHom`. -/
theorem outAutFundamentalGroupTorusMulEquiv_comp_toOutFundamentalGroup :
    outAutFundamentalGroupTorusMulEquiv.toMonoidHom.comp
        (toOutFundamentalGroup ((1 : Circle), (1 : Circle))) =
      torusGLHom := by
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨h, rfl⟩ := mk_surjective (Circle × Circle) x
  let A : GL (Fin 2) ℤ := torusMatrixHom h
  have hhom : h.toContinuousMap.Homotopic A.torusHomeomorph.toContinuousMap := by
    rw [Matrix.GeneralLinearGroup.toContinuousMap_torusHomeomorph, coe_torusMatrixHom]
    exact ContinuousMap.homotopic_torusContinuousMap_torusMatrix h.toContinuousMap
  have hmul_hom : (h * A.torusHomeomorph⁻¹).toContinuousMap.Homotopic
      (ContinuousMap.id (Circle × Circle)) := by
    have h1 := hhom.comp (ContinuousMap.Homotopic.refl A.torusHomeomorph.symm.toContinuousMap)
    rwa [A.torusHomeomorph.toContinuousMap_comp_symm] at h1
  have htoOut_eq : toOutFundamentalGroupHom ((1 : Circle), (1 : Circle)) h =
      toOutFundamentalGroupHom ((1 : Circle), (1 : Circle)) A.torusHomeomorph := by
    have h1 := toOutFundamentalGroupHom_eq_one_of_homotopic_id'
      (x₀ := ((1 : Circle), (1 : Circle))) hmul_hom
    rw [map_mul, map_inv, mul_inv_eq_one] at h1; exact h1
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, torusGLHom_mk, toOutFundamentalGroup_mk,
    htoOut_eq]
  have hfix : A.torusHomeomorph ((1 : Circle), (1 : Circle)) = ((1 : Circle), (1 : Circle)) := by
    simp
  let γ : Path ((1 : Circle), (1 : Circle)) (A.torusHomeomorph ((1 : Circle), (1 : Circle))) :=
    (Path.refl ((1 : Circle), (1 : Circle))).cast rfl hfix
  rw [toOutFundamentalGroupHom_eq_outAutMk A.torusHomeomorph γ]
  apply Matrix.GeneralLinearGroup.ext; intro i j
  have hvec : ∀ v : Fin 2 → ℤ,
      (outAutFundamentalGroupTorusMulEquiv (MulAut.outAutMk _
        (fundamentalGroupAutOfPath A.torusHomeomorph γ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v =
      (A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v := fun v ↦ by
    have hv : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
    rw [hv, toLin_outAutFundamentalGroupTorusMulEquiv_outAutMk]
    have hsymm : torusFundamentalGroupMulEquiv.symm (Multiplicative.ofAdd ![v 0, v 1]) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (TauCeti.torusCurve (v 0) (v 1))) :=
      torusFundamentalGroupMulEquiv.injective <| by
        rw [MulEquiv.apply_symm_apply, torusFundamentalGroupMulEquiv_torusCurve]
    rw [hsymm, fundamentalGroupAutOfPath_apply]
    have hmap : (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm
        (FundamentalGroup.homeomorphMulEquiv A.torusHomeomorph ((1 : Circle), (1 : Circle))
          (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (TauCeti.torusCurve (v 0) (v 1))))) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (TauCeti.torusCurve (A 0 0 * v 0 + A 0 1 * v 1) (A 1 0 * v 0 + A 1 1 * v 1))) := by
      rw [MulEquiv.symm_apply_eq, FundamentalGroup.homeomorphMulEquiv_apply,
        FundamentalGroup.mapOfEq_rfl, TauCeti.FundamentalGroup.map_fromPath,
        fundamentalGroupMulEquivOfPath_refl_cast hfix]
      exact congrArg (FundamentalGroup.fromPath ∘ Path.Homotopic.Quotient.mk) <|
        Path.ext <| funext fun t ↦
          Matrix.GeneralLinearGroup.torusHomeomorph_torusCurve A (v 0) (v 1) t
    rw [hmap, torusFundamentalGroupMulEquiv_torusCurve, toAdd_ofAdd]
    ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct]
  simpa [Matrix.mulVec_single, A, coe_torusMatrixHom] using congrFun (hvec (Pi.single j 1)) i

/-- **Under standard Lean axioms, torus surjectivity**: `toOutFundamentalGroup ((1 : Circle), (1 :
Circle))` is
surjective onto `Out(π₁(S¹ × S¹, (1, 1)))`. -/
theorem surjective_toOutFundamentalGroup_torus :
    Function.Surjective (toOutFundamentalGroup ((1 : Circle), (1 : Circle))) :=
  (Function.Surjective.of_comp_iff' outAutFundamentalGroupTorusMulEquiv.bijective _).mp <| by
    change Function.Surjective
      (outAutFundamentalGroupTorusMulEquiv.toMonoidHom.comp
        (toOutFundamentalGroup ((1 : Circle), (1 : Circle))))
    rw [outAutFundamentalGroupTorusMulEquiv_comp_toOutFundamentalGroup]
    exact torusGLHom_surjective

/-- On `Circle × Circle`, `ker (toOutFundamentalGroup (1, 1)) = torusGLHom.ker`. -/
theorem ker_toOutFundamentalGroup_torus_eq_ker_torusGLHom :
    (toOutFundamentalGroup ((1 : Circle), (1 : Circle))).ker = torusGLHom.ker := by
  rw [← outAutFundamentalGroupTorusMulEquiv_comp_toOutFundamentalGroup]
  ext x; simp [MonoidHom.mem_ker]

/-- On `Circle × Circle`, `homologicalTorelliSubgroup (1, 1) = torusGLHom.ker`, because
`π₁(S¹ × S¹, (1, 1)) ≃* ℤ²` is abelian so abelianization is injective on `Out(π₁(T²))`. -/
theorem homologicalTorelliSubgroup_torus_eq_ker_torusGLHom :
    homologicalTorelliSubgroup ((1 : Circle), (1 : Circle)) = torusGLHom.ker := by
  rw [← ker_toOutFundamentalGroup_torus_eq_ker_torusGLHom]
  ext x; rw [mem_homologicalTorelliSubgroup_iff, MonoidHom.mem_ker]
  refine ⟨fun hab ↦ ?_,
    fun h1 ↦ by rw [toAbelianizationAut_def, MonoidHom.comp_apply, h1, map_one]⟩
  obtain ⟨φ, hφ⟩ :=
    MulAut.outAutMk_surjective _ (toOutFundamentalGroup ((1 : Circle), (1 : Circle)) x)
  rw [toAbelianizationAut_def, MonoidHom.comp_apply, ← hφ, MulAut.outAutMk_apply,
    MulAut.OutAut.toAbelianizationAut_mk] at hab
  have hcomm : ∀ a b : FundamentalGroup (Circle × Circle) ((1 : Circle), (1 : Circle)),
      a * b = b * a := fun a b ↦ torusFundamentalGroupMulEquiv.injective (by simp [mul_comm])
  have hof_inj : Function.Injective
      (Group.Abelianization.of :
        FundamentalGroup (Circle × Circle) ((1 : Circle), (1 : Circle)) → _) := by
    let G := FundamentalGroup (Circle × Circle) ((1 : Circle), (1 : Circle))
    intro a b h
    have hker : a * b⁻¹ ∈ (Group.Abelianization.of : G →* Group.Abelianization G).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    have hbot : commutator G = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]; intro g hg
      exact Subgroup.closure_induction (p := fun y _ ↦ y = 1)
        (by rintro _ ⟨u, -, v, -, rfl⟩; simp [commutatorElement_def, hcomm u v])
        rfl (by rintro _ _ _ _ rfl rfl; simp) (by rintro _ _ rfl; simp) hg
    rw [Group.Abelianization.ker_of, hbot, Subgroup.mem_bot] at hker
    exact mul_inv_eq_one.mp hker
  have hφ1 : φ = 1 := MulEquiv.ext fun g ↦ hof_inj <| by
    simpa [Group.abelianizationCongr_of] using
      DFunLike.congr_fun hab (Group.Abelianization.of g)
  rw [← hφ, hφ1, map_one]

end TorusBaseCase

end Homeomorph.MappingClassGroup

namespace Homeomorph

section TorusCollarRealization

/-- Explicit annular collar `([u], s) ↦ (exp(2πu), exp(2π(1/4 + s/2)))` around the meridian
circle of `Circle × Circle`, covering the left half-circle `Re(b) ≤ 0` in the second factor. -/
noncomputable def torusMeridianCollar : C(TopologicalSpace.CompactAnnulus, Circle × Circle) :=
  ⟨fun p ↦ (AddCircle.toCircle p.1, Circle.exp (2 * π * (1 / 4 + p.2.val / 2))), by
    have h1 : Continuous (fun p : TopologicalSpace.CompactAnnulus ↦ AddCircle.toCircle p.1) := by
      have heq : (fun p : TopologicalSpace.CompactAnnulus ↦ AddCircle.toCircle p.1) =
          (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)) ∘ Prod.fst :=
        funext fun p ↦ (AddCircle.homeomorphCircle_apply one_ne_zero p.1).symm
      rw [heq]; exact (AddCircle.homeomorphCircle one_ne_zero).continuous.comp continuous_fst
    exact h1.prodMk (by fun_prop)⟩

/-- Unfolding lemma for `torusMeridianCollar`. -/
theorem torusMeridianCollar_def :
    (torusMeridianCollar : TopologicalSpace.CompactAnnulus → Circle × Circle) =
      fun p ↦ (AddCircle.toCircle p.1, Circle.exp (2 * π * (1 / 4 + p.2.val / 2))) := by rfl

/-- Evaluation of `torusMeridianCollar`. -/
@[simp, grind =]
theorem torusMeridianCollar_apply (p : TopologicalSpace.CompactAnnulus) :
    torusMeridianCollar p =
      (AddCircle.toCircle p.1, Circle.exp (2 * π * (1 / 4 + p.2.val / 2))) := by rfl

/-- Evaluating `torusMeridianCollar` on a lifted angle `([u], s)`. -/
theorem torusMeridianCollar_apply_coe (u : ℝ) (s : _root_.Set.Icc (0 : ℝ) 1) :
    torusMeridianCollar ((u : AddCircle (1 : ℝ)), s) =
      (Circle.exp (2 * π * u), Circle.exp (2 * π * (1 / 4 + s.val / 2))) := by
  simp [AddCircle.toCircle_apply_mk]

private lemma re_exp_two_pi_neg_iff {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    (Circle.exp (2 * π * y) : ℂ).re < 0 ↔ 1 / 4 < y ∧ y < 3 / 4 := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  refine ⟨fun hneg ↦ ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hle ↦ ?_⟩, fun ⟨hl, hr⟩ ↦
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [pi_pos]) (by nlinarith [pi_pos])⟩
  · linarith [Real.cos_nonneg_of_mem_Icc
      ⟨show -(π / 2) ≤ 2 * π * y by nlinarith [pi_pos],
        show 2 * π * y ≤ π / 2 by nlinarith [pi_pos]⟩]
  · linarith [Real.cos_two_pi_sub (2 * π * y) ▸ Real.cos_nonneg_of_mem_Icc
      ⟨show -(π / 2) ≤ 2 * π - 2 * π * y by nlinarith [pi_pos],
        show 2 * π - 2 * π * y ≤ π / 2 by nlinarith [pi_pos]⟩]

private lemma exists_unitIco_exp_eq (b : Circle) :
    ∃ u : ℝ, (0 ≤ u ∧ u < 1) ∧
      (u : AddCircle (1 : ℝ)) =
        (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm b ∧
      Circle.exp (2 * π * u) = b := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let u := AddCircle.equivIco (1 : ℝ) 0
    ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm b)
  have hu_coe : (u.val : AddCircle (1 : ℝ)) =
      (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm b :=
    (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply _
  have hb : Circle.exp (2 * π * u.val) = b := by
    simpa [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk] using
      congrArg (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)) hu_coe
  exact ⟨u.val, ⟨u.property.1, by simpa using u.property.2⟩, hu_coe, hb⟩

private lemma image_torusMeridianCollar_annulusInterior :
    torusMeridianCollar '' TopologicalSpace.annulusInterior =
      {q : Circle × Circle | (q.2 : ℂ).re < 0} := by
  ext ⟨a, b⟩
  simp only [Set.mem_image, TopologicalSpace.mem_annulusInterior_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨θ, s⟩, ⟨hs0, hs1⟩, heq⟩
    have hb : b = Circle.exp (2 * π * (1 / 4 + s.val / 2)) := by
      simpa [torusMeridianCollar_apply] using (congrArg Prod.snd heq).symm
    rw [hb, re_exp_two_pi_neg_iff (by linarith) (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · intro hre
    obtain ⟨u, ⟨hu0, hu1⟩, -, hb⟩ := exists_unitIco_exp_eq b
    rw [← hb, re_exp_two_pi_neg_iff hu0 hu1] at hre
    let θ := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm a
    let s : _root_.Set.Icc (0 : ℝ) 1 := ⟨2 * (u - 1 / 4), by linarith, by linarith⟩
    refine ⟨(θ, s), ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩, ?_⟩
    rw [torusMeridianCollar_apply]
    refine Prod.ext ?_ (by dsimp only [s]; rw [show 1 / 4 + 2 * (u - 1 / 4) / 2 = u by ring, hb])
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]

/-- `torusMeridianCollar` is an admissible annular collar in `(Circle × Circle, ∅)`. -/
theorem isAnnularCollar_torusMeridianCollar :
    TopologicalSpace.IsAnnularCollar (∅ : Set (Circle × Circle)) torusMeridianCollar := by
  refine TopologicalSpace.IsAnnularCollar.of_injective ?_ ?_ (Set.disjoint_empty _)
  · rintro ⟨θ₁, s₁⟩ ⟨θ₂, s₂⟩ heq
    rw [torusMeridianCollar_apply, torusMeridianCollar_apply] at heq
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp (congrArg Prod.snd heq)
    have hk' : (s₁.val - s₂.val) / 2 = (k : ℝ) := mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0)
      (by linarith)
    have hk0 : k = 0 := by
      have : k < 1 := by
          exact_mod_cast (show (k : ℝ) < 1 by linarith [s₁.property.2, s₂.property.1])
      have : -1 < k := by
          exact_mod_cast (show (-1 : ℝ) < k by linarith [s₁.property.1, s₂.property.2])
      omega
    rw [hk0, Int.cast_zero] at hk'
    exact Prod.ext (AddCircle.injective_toCircle one_ne_zero (congrArg Prod.fst heq))
      (Subtype.ext (by linarith))
  · rw [image_torusMeridianCollar_annulusInterior]
    exact isOpen_Iio.preimage
      (Complex.continuous_re.comp (continuous_subtypeVal.comp continuous_snd))

private noncomputable def torusMeridianShiftFun (y : ℝ) : ℝ :=
  max (-y) (min (y - 1 / 2) (1 - y))

/-- **Under standard Lean axioms, implanted collar realization of `torusMeridianTwist`**:
`[torusMeridianTwist]`
equals `[isAnnularCollar_torusMeridianCollar.twistHomeomorph 1]` in
`MappingClassGroup (Circle × Circle)`, witnessed by an explicit ambient isotopy. -/
theorem mk_torusMeridianTwist_eq_mk_twistHomeomorph :
    MappingClassGroup.mk torusMeridianTwist =
      MappingClassGroup.mk (isAnnularCollar_torusMeridianCollar.twistHomeomorph 1) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hφ_cont : Continuous torusMeridianShiftFun := by
    change Continuous (fun y : ℝ ↦ max (-y) (min (y - 1 / 2) (1 - y))); fun_prop
  have hφ_eq : torusMeridianShiftFun 0 = torusMeridianShiftFun 1 := by
    norm_num [torusMeridianShiftFun]
  let ψ : Circle → ℝ := fun b ↦
    AddCircle.liftIco (1 : ℝ) 0 torusMeridianShiftFun
      ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm b)
  have hψ_cont : Continuous ψ :=
    (AddCircle.liftIco_zero_continuous hφ_eq hφ_cont.continuousOn).comp
      (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.continuous
  have hrot_cont : Continuous
      (fun q : I × (Circle × Circle) ↦ Circle.exp (2 * π * (q.1 : ℝ) * ψ q.2.2)) := by fun_prop
  let Φ : TauCeti.AmbientIsotopy (Circle × Circle) :=
    { toFun := fun q ↦ (q.2.1 * Circle.exp (2 * π * (q.1 : ℝ) * ψ q.2.2), q.2.2)
      continuous_toFun := by fun_prop
      isHomeomorph_total' :=
        ({ toFun := fun q ↦ (q.1, (q.2.1 * Circle.exp (2 * π * (q.1 : ℝ) * ψ q.2.2), q.2.2))
           invFun := fun q ↦
             (q.1, (q.2.1 * (Circle.exp (2 * π * (q.1 : ℝ) * ψ q.2.2))⁻¹, q.2.2))
           left_inv := fun ⟨_, _, _⟩ ↦ by simp
           right_inv := fun ⟨_, _, _⟩ ↦ by simp
           continuous_toFun := by fun_prop
           continuous_invFun := by fun_prop } :
          (I × (Circle × Circle)) ≃ₜ (I × (Circle × Circle))).isHomeomorph
      map_zero_left' := fun ⟨_, _⟩ ↦ by simp }
  symm
  refine MappingClassGroup.mk_eq_mk_iff.mpr ⟨Φ, Homeomorph.ext fun ⟨a, b⟩ ↦ ?_⟩
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
    Homeomorph.mul_apply, Homeomorph.inv_def, torusMeridianTwist_symm_apply]
  change (a * Circle.exp (2 * π * (1 : ℝ) * ψ b), b) =
    (isAnnularCollar_torusMeridianCollar.twistHomeomorph 1) (a * b⁻¹, b)
  obtain ⟨u, ⟨hu0, hu1⟩, hu_coe, hb⟩ := exists_unitIco_exp_eq b
  have hψb : ψ b = torusMeridianShiftFun u := by
    dsimp only [ψ]; rw [← hu_coe, AddCircle.liftIco_zero_coe_apply ⟨hu0, hu1⟩]
  rw [mul_one, hψb]
  by_cases hmid : 1 / 4 < u ∧ u < 3 / 4
  · have hshift : torusMeridianShiftFun u = u - 1 / 2 := by
      dsimp only [torusMeridianShiftFun]
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    let s : _root_.Set.Icc (0 : ℝ) 1 := ⟨2 * (u - 1 / 4), by linarith, by linarith⟩
    let θ := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm (a * b⁻¹)
    have hθ : AddCircle.toCircle θ = a * b⁻¹ := by
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]
    have hcollar : torusMeridianCollar (θ, s) = (a * b⁻¹, b) := by
      rw [torusMeridianCollar_apply]
      exact Prod.ext hθ (by dsimp only [s]; rw [show 1 / 4 + 2 * (u - 1 / 4) / 2 = u by ring, hb])
    rw [← hcollar, isAnnularCollar_torusMeridianCollar.twistHomeomorph_apply_collar 1 (θ, s),
      TopologicalSpace.annulusTwistHomeo_apply, torusMeridianCollar_apply]
    refine Prod.ext ?_ (by dsimp only [s]; rw [show 1 / 4 + 2 * (u - 1 / 4) / 2 = u by ring, hb])
    dsimp only
    rw [hshift, AddCircle.toCircle_add, hθ, AddCircle.toCircle_apply_mk, Int.cast_one, one_mul,
      div_one, ← hb, ← Circle.exp_neg, mul_assoc a, ← Circle.exp_add]
    congr 2; dsimp [s]; ring
  · have hnotMem : (a * b⁻¹, b) ∉ torusMeridianCollar '' TopologicalSpace.annulusInterior := by
      rw [image_torusMeridianCollar_annulusInterior, Set.mem_ofPred_eq, ← hb,
        re_exp_two_pi_neg_iff hu0 hu1]
      exact hmid
    rw [isAnnularCollar_torusMeridianCollar.twistHomeomorph_apply_of_notMem_interior 1 hnotMem]
    refine Prod.ext ?_ rfl
    dsimp only
    rcases le_or_gt u (1 / 4) with hle | hgt
    · have hshift : torusMeridianShiftFun u = -u := by
        dsimp only [torusMeridianShiftFun]
        rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      rw [hshift, ← hb, ← Circle.exp_neg]; congr 2; ring
    · have hge : 3 / 4 ≤ u := not_lt.mp fun hlt ↦ hmid ⟨hgt, hlt⟩
      have hshift : torusMeridianShiftFun u = 1 - u := by
        dsimp only [torusMeridianShiftFun]
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [hshift, ← hb, ← Circle.exp_neg,
        show 2 * π * (1 - u) = -(2 * π * u) + (1 : ℤ) * (2 * π) by push_cast; ring,
        Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

/-- `[torusMeridianTwist]` belongs to `MappingClassGroup.dehnTwistGeneratorSet (Circle × Circle)`.
-/
theorem mk_torusMeridianTwist_mem_dehnTwistGeneratorSet :
    MappingClassGroup.mk torusMeridianTwist ∈
      MappingClassGroup.dehnTwistGeneratorSet (Circle × Circle) :=
  ⟨torusMeridianCollar, isAnnularCollar_torusMeridianCollar,
    mk_torusMeridianTwist_eq_mk_twistHomeomorph⟩

/-- Explicit annular collar around the longitude circle of `Circle × Circle`, obtained by
conjugating `torusMeridianCollar` with `Homeomorph.prodComm Circle Circle`. -/
noncomputable def torusLongitudeCollar : C(TopologicalSpace.CompactAnnulus, Circle × Circle) :=
  (Homeomorph.prodComm Circle Circle).toContinuousMap.comp torusMeridianCollar

/-- Unfolding lemma for `torusLongitudeCollar`. -/
theorem torusLongitudeCollar_def :
    torusLongitudeCollar =
      (Homeomorph.prodComm Circle Circle).toContinuousMap.comp torusMeridianCollar := by rfl

/-- Evaluation of `torusLongitudeCollar`. -/
@[simp, grind =]
theorem torusLongitudeCollar_apply (p : TopologicalSpace.CompactAnnulus) :
    torusLongitudeCollar p =
      (Circle.exp (2 * π * (1 / 4 + p.2.val / 2)), AddCircle.toCircle p.1) := by rfl

/-- `torusLongitudeCollar` is an admissible annular collar in `(Circle × Circle, ∅)`. -/
theorem isAnnularCollar_torusLongitudeCollar :
    TopologicalSpace.IsAnnularCollar (∅ : Set (Circle × Circle)) torusLongitudeCollar :=
  (isAnnularCollar_torusMeridianCollar.comp_homeomorph (Homeomorph.prodComm Circle Circle)).to_empty

/-- `[torusLongitudeTwist]` belongs to
`MappingClassGroup.dehnTwistGeneratorSet (Circle × Circle)`. -/
theorem mk_torusLongitudeTwist_mem_dehnTwistGeneratorSet :
    MappingClassGroup.mk torusLongitudeTwist ∈
      MappingClassGroup.dehnTwistGeneratorSet (Circle × Circle) := by
  have hconj : Homeomorph.homeoCongr (Homeomorph.prodComm Circle Circle) torusMeridianTwist =
      torusLongitudeTwist := by ext ⟨a, b⟩ <;> simp [mul_comm]
  have hmk : MappingClassGroup.congr (Homeomorph.prodComm Circle Circle)
      (MappingClassGroup.mk torusMeridianTwist) = MappingClassGroup.mk torusLongitudeTwist := by
    rw [MappingClassGroup.congr_mk, hconj]
  rw [← hmk, ← MappingClassGroup.congr_dehnTwistGeneratorSet (Homeomorph.prodComm Circle Circle)]
  exact ⟨MappingClassGroup.mk torusMeridianTwist, mk_torusMeridianTwist_mem_dehnTwistGeneratorSet,
    rfl⟩

end TorusCollarRealization

namespace MappingClassGroup

/-- **Under standard Lean axioms, genus-$1$ Lickorish base case**: the image of `SL(2, ℤ)` in
`MappingClassGroup (Circle × Circle)` lies inside
`Subgroup.closure (dehnTwistGeneratorSet (Circle × Circle))`. -/
theorem range_torusSL_le_closure_dehnTwistGeneratorSet :
    (Matrix.GeneralLinearGroup.torusMappingClassHom.comp Matrix.SpecialLinearGroup.toGL).range ≤
      Subgroup.closure (dehnTwistGeneratorSet (Circle × Circle)) := by
  rw [← closure_mk_torusMeridian_torusLongitude_eq_range, Subgroup.closure_le]
  exact Set.pair_subset
    (Subgroup.subset_closure mk_torusMeridianTwist_mem_dehnTwistGeneratorSet)
    (Subgroup.subset_closure mk_torusLongitudeTwist_mem_dehnTwistGeneratorSet)

end MappingClassGroup

/-! ### 4. Sharpness Counterexamples (under standard Lean axioms) -/

section SharpnessSphereTwo

/-- The antipodal self-homeomorphism `x ↦ -x` of the two-sphere
$S^2 = \mathrm{Metric.sphere}(0 : \mathbb{R}^3, 1)$. -/
noncomputable def sphereTwoAntipodalHomeomorph :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

/-- Unfolding lemma for `sphereTwoAntipodalHomeomorph`. -/
theorem sphereTwoAntipodalHomeomorph_def :
    (sphereTwoAntipodalHomeomorph :
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      Neg.neg := by rfl

/-- Evaluation of `sphereTwoAntipodalHomeomorph`. -/
@[simp, grind =]
theorem sphereTwoAntipodalHomeomorph_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereTwoAntipodalHomeomorph x = -x := by rfl

/-- `sphereTwoAntipodalHomeomorph` is self-inverse. -/
@[simp]
theorem sphereTwoAntipodalHomeomorph_symm :
    sphereTwoAntipodalHomeomorph.symm = sphereTwoAntipodalHomeomorph := by rfl

/-- `sphereTwoAntipodalHomeomorph ^ 2 = 1`. -/
@[simp]
theorem sphereTwoAntipodalHomeomorph_sq : sphereTwoAntipodalHomeomorph ^ 2 = 1 := by
  rw [sq]; exact Homeomorph.ext neg_neg

/-- On $S^2$, the antipodal involution does not belong to `isotopyIdentitySubgroup`, since it is
not homotopic to the identity (having mapping degree `(-1)^3 = -1 ≠ 1`). -/
theorem sphereTwoAntipodalHomeomorph_notMem_isotopyIdentitySubgroup :
    sphereTwoAntipodalHomeomorph ∉
      isotopyIdentitySubgroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro hmem
  have hcoe : sphereTwoAntipodalHomeomorph.toContinuousMap =
      ContinuousMap.sphereAntipodal (EuclideanSpace ℝ (Fin 3)) :=
    ContinuousMap.ext fun _ ↦ (ContinuousMap.sphereAntipodal_apply _).symm
  have heven : Even (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
    ContinuousMap.homotopic_sphereAntipodal_id_iff.mp
      (hcoe ▸ (homotopic_id_of_mem_isotopyIdentitySubgroup hmem).symm)
  rw [finrank_euclideanSpace_fin] at heven; exact absurd heven (by decide)

namespace MappingClassGroup

/-- `[sphereTwoAntipodalHomeomorph] ≠ 1` in `MappingClassGroup S²`. -/
theorem mk_sphereTwoAntipodalHomeomorph_ne_one : mk sphereTwoAntipodalHomeomorph ≠ 1 := fun h ↦
  sphereTwoAntipodalHomeomorph_notMem_isotopyIdentitySubgroup
    (mem_isotopyIdentitySubgroup_iff.mpr (mk_eq_one_iff.mp h))

/-- `[sphereTwoAntipodalHomeomorph] ^ 2 = 1` in `MappingClassGroup S²`. -/
@[simp]
theorem mk_sphereTwoAntipodalHomeomorph_sq : mk sphereTwoAntipodalHomeomorph ^ 2 = 1 := by
  rw [← map_pow, sphereTwoAntipodalHomeomorph_sq, map_one]

/-- **Sharpness 1a ($g = 0$, Dehn--Nielsen--Baer)**: on $S^2$, `toOutFundamentalGroup` is not
injective, since $\pi_1(S^2) = 1$ while `[sphereTwoAntipodalHomeomorph] ≠ 1`. -/
theorem not_injective_toOutFundamentalGroup_sphere_two
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ Function.Injective (toOutFundamentalGroup x₀) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  have : Subsingleton
      (MulAut.OutAut (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀)) :=
    ⟨fun a b ↦ by
      obtain ⟨φ, rfl⟩ := MulAut.outAutMk_surjective _ a
      obtain ⟨ψ, rfl⟩ := MulAut.outAutMk_surjective _ b
      exact congrArg (MulAut.outAutMk _) (MulEquiv.ext fun _ ↦ Subsingleton.elim _ _)⟩
  intro hinj; exact mk_sphereTwoAntipodalHomeomorph_ne_one (hinj (Subsingleton.elim _ _))

/-- **Sharpness 1b ($g = 0$, Torelli torsion-freeness)**: on $S^2$, the homological Torelli
subgroup is not torsion-free, containing the order-$2$ element `[sphereTwoAntipodalHomeomorph]`. -/
theorem not_isMulTorsionFree_homologicalTorelliSubgroup_sphere_two
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ IsMulTorsionFree (homologicalTorelliSubgroup x₀) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  have hmem : mk sphereTwoAntipodalHomeomorph ∈ homologicalTorelliSubgroup x₀ := by
    rw [mem_homologicalTorelliSubgroup_iff, toAbelianizationAut_def, MonoidHom.comp_apply]
    have : Subsingleton
        (Group.Abelianization (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀)) :=
      ⟨fun a b ↦ by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ a
        obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective _ b
        exact congrArg Group.Abelianization.of (Subsingleton.elim u v)⟩
    exact MulEquiv.ext fun _ ↦ Subsingleton.elim _ _
  intro htf
  let g : homologicalTorelliSubgroup x₀ := ⟨mk sphereTwoAntipodalHomeomorph, hmem⟩
  exact not_isOfFinOrder_of_isMulTorsionFree (a := g)
    (fun h ↦ mk_sphereTwoAntipodalHomeomorph_ne_one (congrArg Subtype.val h))
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, Subtype.ext (by simp [g])⟩)

/-- **Sharpness 1c ($g = 0$, Dehn twist generation)**: on $S^2$, implanted Dehn twists do not
generate `MappingClassGroup S²`, since every implanted Dehn twist has degree `+1` whereas the
antipodal map has degree `-1`. -/
theorem closure_dehnTwistGeneratorSet_ne_top_sphere_two :
    Subgroup.closure (dehnTwistGeneratorSet (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≠ ⊤ := by
  let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace S2 := TauCeti.connectedSpace_euclideanSphere (by decide)
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let o := TauCeti.HomologicalOrientation.euclideanSphereHomologicalOrientation 1
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hle := o.closure_dehnTwistGeneratorSet_le_orientedMappingClassSubgroup hE
  let f : C(S2, S2) := sphereTwoAntipodalHomeomorph.toContinuousMap
  have hdeg : o.degree o hE f = -1 := by
    let R₀ := ModuleCat.of ℤ (ULift.{0} ℤ)
    let F := AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2
    let X := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    let sIso := (TauCeti.reducedSingularHomologySuccIso R₀ 1).app X
    have hred := f.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul (n := 2)
      finrank_euclideanSpace_fin
    have hsf : f.sphereDegree = -1 := by
      have hcoe : f = ContinuousMap.sphereAntipodal (EuclideanSpace ℝ (Fin 3)) :=
        ContinuousMap.ext fun _ ↦ (ContinuousMap.sphereAntipodal_apply _).symm
      rw [hcoe, ContinuousMap.sphereDegree_sphereAntipodal, finrank_euclideanSpace_fin]; norm_num
    have hs := (TauCeti.reducedSingularHomologySuccIso R₀ 1).hom.naturality (TopCat.ofHom f)
    rw [hred, hsf, CategoryTheory.Preadditive.zsmul_comp, CategoryTheory.Category.id_comp] at hs
    have hdF : (F.obj R₀).map (TopCat.ofHom f) = (-1 : ℤ) • CategoryTheory.CategoryStruct.id _ := by
      rw [← CategoryTheory.cancel_epi sIso.hom]
      exact hs.symm.trans (by
        rw [CategoryTheory.Iso.app_hom, CategoryTheory.Preadditive.comp_zsmul,
          CategoryTheory.Category.comp_id])
    rw [neg_one_zsmul] at hdF
    have hhom : ((F.obj R₀).map (TopCat.ofHom f)).hom = -LinearMap.id := by
      rw [hdF, ModuleCat.hom_neg, ModuleCat.hom_id]
    let c : (F.obj R₀).obj X := o.fundamentalClass hE
    have hfc : o.degree o hE f • o.fundamentalClass hE = (-1 : ℤ) • o.fundamentalClass hE :=
      (o.singularHomologyMap_eq_degree_smul hE f (o.fundamentalClass hE)).symm.trans
        ((LinearMap.congr_fun hhom c).trans (neg_one_zsmul _).symm)
    exact (o.fundamentalClassEquiv hE).injective <| by
      rw [o.fundamentalClassEquiv_apply, o.fundamentalClassEquiv_apply]; exact hfc
  intro htop
  have hmem : mk sphereTwoAntipodalHomeomorph ∈ o.orientedMappingClassSubgroup hE :=
    hle (htop.symm ▸ Subgroup.mem_top _)
  rw [o.mk_mem_orientedMappingClassSubgroup_iff hE] at hmem
  exact absurd (hdeg.symm.trans hmem) (by decide)

end MappingClassGroup

end SharpnessSphereTwo

section SharpnessCircleProdReal

/-- The end-swapping reflection `(z, t) ↦ (z, -t)` on the open cylinder `Circle × ℝ`. -/
def circleProdRealFlip : (Circle × ℝ) ≃ₜ (Circle × ℝ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := Prod.ext rfl (neg_neg p.2)
  right_inv p := Prod.ext rfl (neg_neg p.2)
  continuous_toFun := continuous_fst.prodMk continuous_snd.neg
  continuous_invFun := continuous_fst.prodMk continuous_snd.neg

/-- Unfolding lemma for `circleProdRealFlip`. -/
theorem circleProdRealFlip_def :
    (circleProdRealFlip : Circle × ℝ → Circle × ℝ) = fun p ↦ (p.1, -p.2) := by rfl

/-- Evaluation of `circleProdRealFlip`. -/
@[simp, grind =] theorem circleProdRealFlip_apply (p : Circle × ℝ) :
    circleProdRealFlip p = (p.1, -p.2) := by rfl

/-- `circleProdRealFlip` is self-inverse. -/
@[simp] theorem circleProdRealFlip_symm : circleProdRealFlip.symm = circleProdRealFlip := by rfl

/-- `circleProdRealFlip ^ 2 = 1`. -/
@[simp] theorem circleProdRealFlip_sq : circleProdRealFlip ^ 2 = 1 := by
  rw [sq]; ext ⟨z, t⟩ <;> simp

/-- The orientation-preserving half-turn `(z, t) ↦ (z⁻¹, -t)` swapping the two ends of
`Circle × ℝ`. -/
noncomputable def circleProdRealHalfTurn : (Circle × ℝ) ≃ₜ (Circle × ℝ) where
  toFun p := (p.1⁻¹, -p.2)
  invFun p := (p.1⁻¹, -p.2)
  left_inv p := Prod.ext (inv_inv p.1) (neg_neg p.2)
  right_inv p := Prod.ext (inv_inv p.1) (neg_neg p.2)
  continuous_toFun := continuous_fst.inv.prodMk continuous_snd.neg
  continuous_invFun := continuous_fst.inv.prodMk continuous_snd.neg

/-- Unfolding lemma for `circleProdRealHalfTurn`. -/
theorem circleProdRealHalfTurn_def :
    (circleProdRealHalfTurn : Circle × ℝ → Circle × ℝ) = fun p ↦ (p.1⁻¹, -p.2) := by rfl

/-- Evaluation of `circleProdRealHalfTurn`. -/
@[simp, grind =] theorem circleProdRealHalfTurn_apply (p : Circle × ℝ) :
    circleProdRealHalfTurn p = (p.1⁻¹, -p.2) := by rfl

/-- `circleProdRealHalfTurn` is self-inverse. -/
@[simp] theorem circleProdRealHalfTurn_symm :
    circleProdRealHalfTurn.symm = circleProdRealHalfTurn := by rfl

/-- `circleProdRealHalfTurn ^ 2 = 1`. -/
@[simp] theorem circleProdRealHalfTurn_sq : circleProdRealHalfTurn ^ 2 = 1 := by
  rw [sq]; ext ⟨z, t⟩ <;> simp

/-- **End-preservation for ambient isotopies of `Circle × ℝ`**: for any ambient isotopy `Φ` of
`Circle × ℝ` and any height threshold `B : ℝ`, all points with sufficiently large second coordinate
remain strictly above `B` at time `1`. -/
theorem exists_pos_end_bound_ambientIsotopy_circleProdReal
    (Φ : TauCeti.AmbientIsotopy (Circle × ℝ)) (B : ℝ) :
    ∃ M : ℝ, ∀ z : Circle, ∀ r : ℝ, M ≤ r → B < (Φ.finalHomeomorph (z, r)).2 := by
  let S : _root_.Set (I × (Circle × ℝ)) :=
    (_root_.Set.univ : _root_.Set I) ×ˢ
      ((_root_.Set.univ : _root_.Set Circle) ×ˢ ({B} : _root_.Set ℝ))
  have hK : IsCompact (Prod.snd '' (Φ.symm.toContinuousMap '' S)) :=
    ((isCompact_univ.prod (isCompact_univ.prod isCompact_singleton)).image
      Φ.symm.continuous).image continuous_snd
  obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max B C + 1, fun z r hr ↦ ?_⟩
  have hneB : ∀ t : I, (Φ.toContinuousMap (t, (z, r))).2 ≠ B := fun t ht ↦ by
    have hmem : r ∈ Prod.snd '' (Φ.symm.toContinuousMap '' S) :=
      ⟨(z, r), ⟨(t, Φ.toContinuousMap (t, (z, r))), ⟨trivial, trivial, ht⟩,
        Φ.symm_apply_apply_slice t (z, r)⟩, rfl⟩
    have habs : |r| ≤ C := by simpa [Metric.mem_closedBall, Real.dist_eq] using hC hmem
    linarith [le_abs_self r, le_max_right B C]
  let g : ℝ → ℝ := fun s ↦
    (Φ.toContinuousMap (_root_.Set.projIcc (0 : ℝ) 1 zero_le_one s, (z, r))).2
  have hg_cont : Continuous g :=
    continuous_snd.comp (Φ.continuous.comp
      ((continuous_projIcc.comp continuous_id).prodMk continuous_const))
  have hg0 : g 0 = r := by
    dsimp only [g]
    rw [show _root_.Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) from
      Subtype.ext (by simp [_root_.Set.projIcc_left]), Φ.map_zero_left]
  have hg1 : g 1 = (Φ.finalHomeomorph (z, r)).2 := by
    dsimp only [g]
    rw [show _root_.Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) from
      Subtype.ext (by simp [_root_.Set.projIcc_right]),
      TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
  by_contra hle; push Not at hle
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn
    ⟨hg1 ▸ hle, hg0 ▸ (by linarith [le_max_left B C])⟩
  exact hneB (_root_.Set.projIcc (0 : ℝ) 1 zero_le_one s) hs

private def circleProdRealEndPreservingSubgroup : Subgroup ((Circle × ℝ) ≃ₜ (Circle × ℝ)) where
  carrier :=
    {f | (∀ B : ℝ, ∃ M : ℝ, ∀ z : Circle, ∀ r : ℝ, M ≤ r → B < (f (z, r)).2) ∧
      (∀ B : ℝ, ∃ M : ℝ, ∀ z : Circle, ∀ r : ℝ, M ≤ r → B < (f.symm (z, r)).2)}
  one_mem' :=
    ⟨fun B ↦ ⟨B + 1, fun _ _ hr ↦ by rw [Homeomorph.one_apply]; linarith⟩,
     fun B ↦ ⟨B + 1, fun _ _ hr ↦ by
       rw [Homeomorph.one_def, Homeomorph.refl_symm, Homeomorph.refl_apply, id_eq]; linarith⟩⟩
  mul_mem' := by
    rintro f g ⟨hf, hfi⟩ ⟨hg, hgi⟩
    refine ⟨fun B ↦ ?_, fun B ↦ ?_⟩
    · obtain ⟨M₁, hM₁⟩ := hf B; obtain ⟨M₂, hM₂⟩ := hg M₁
      exact ⟨M₂, fun z r hr ↦ hM₁ (g (z, r)).1 (g (z, r)).2 (hM₂ z r hr).le⟩
    · obtain ⟨M₁, hM₁⟩ := hgi B; obtain ⟨M₂, hM₂⟩ := hfi M₁
      exact ⟨M₂, fun z r hr ↦ hM₁ (f.symm (z, r)).1 (f.symm (z, r)).2 (hM₂ z r hr).le⟩
  inv_mem' := fun ⟨hf, hfi⟩ ↦ ⟨hfi, hf⟩

private lemma isotopyIdentitySubgroup_le_circleProdRealEndPreservingSubgroup :
    isotopyIdentitySubgroup (Circle × ℝ) ≤ circleProdRealEndPreservingSubgroup := fun _ hf ↦ by
  obtain ⟨Φ, rfl⟩ := mem_isotopyIdentitySubgroup_iff.mp hf
  refine ⟨exists_pos_end_bound_ambientIsotopy_circleProdReal Φ, fun B ↦ ?_⟩
  have hsymm := exists_pos_end_bound_ambientIsotopy_circleProdReal Φ.symm B
  rwa [TauCeti.AmbientIsotopy.finalHomeomorph_symm] at hsymm

/-- `circleProdRealFlip` does not belong to `isotopyIdentitySubgroup (Circle × ℝ)`. -/
theorem circleProdRealFlip_notMem_isotopyIdentitySubgroup :
    circleProdRealFlip ∉ isotopyIdentitySubgroup (Circle × ℝ) := fun hmem ↦ by
  obtain ⟨M, hM⟩ := (isotopyIdentitySubgroup_le_circleProdRealEndPreservingSubgroup hmem).1 0
  have h := hM 1 (max M 1) (le_max_left M 1)
  simp only [circleProdRealFlip_apply] at h; linarith [le_max_right M 1]

/-- `circleProdRealHalfTurn` does not belong to `isotopyIdentitySubgroup (Circle × ℝ)`. -/
theorem circleProdRealHalfTurn_notMem_isotopyIdentitySubgroup :
    circleProdRealHalfTurn ∉ isotopyIdentitySubgroup (Circle × ℝ) := fun hmem ↦ by
  obtain ⟨M, hM⟩ := (isotopyIdentitySubgroup_le_circleProdRealEndPreservingSubgroup hmem).1 0
  have h := hM 1 (max M 1) (le_max_left M 1)
  simp only [circleProdRealHalfTurn_apply] at h; linarith [le_max_right M 1]

namespace MappingClassGroup

private lemma homotopic_id_circleProdRealFlip :
    (ContinuousMap.id (Circle × ℝ)).Homotopic circleProdRealFlip.toContinuousMap :=
  ⟨{ toFun := fun q ↦ (q.2.1, (1 - 2 * (q.1 : ℝ)) * q.2.2)
     continuous_toFun := by fun_prop
     map_zero_left := fun ⟨_, _⟩ ↦ by simp
     map_one_left := fun ⟨_, _⟩ ↦ by simp; ring }⟩

/-- **Sharpness 2a (Non-compact $S^1 \times \mathbb{R}$, Dehn--Nielsen--Baer)**:
`toOutFundamentalGroup x₀` is not injective on `MappingClassGroup (Circle × ℝ)`, since
`[circleProdRealFlip] ≠ 1` is freely homotopic to `id`. -/
theorem not_injective_toOutFundamentalGroup_circle_prod_real (x₀ : Circle × ℝ) :
    ¬ Function.Injective (toOutFundamentalGroup x₀) := fun hinj ↦
  circleProdRealFlip_notMem_isotopyIdentitySubgroup <|
    mem_isotopyIdentitySubgroup_iff.mpr <| mk_eq_one_iff.mp <| hinj <| by
      rw [toOutFundamentalGroup_mk, map_one]
      exact toOutFundamentalGroupHom_eq_one_of_homotopic_id homotopic_id_circleProdRealFlip

/-- **Sharpness 2b (Non-compact $S^1 \times \mathbb{R}$, Torelli torsion-freeness)**:
`homologicalTorelliSubgroup x₀` is not torsion-free on `Circle × ℝ`, containing the order-$2$
element `[circleProdRealFlip]`. -/
theorem not_isMulTorsionFree_homologicalTorelliSubgroup_circle_prod_real (x₀ : Circle × ℝ) :
    ¬ IsMulTorsionFree (homologicalTorelliSubgroup x₀) := by
  have hmem : mk circleProdRealFlip ∈ homologicalTorelliSubgroup x₀ := by
    rw [mem_homologicalTorelliSubgroup_iff, toAbelianizationAut_def, MonoidHom.comp_apply,
      toOutFundamentalGroup_mk,
      toOutFundamentalGroupHom_eq_one_of_homotopic_id homotopic_id_circleProdRealFlip, map_one]
  intro htf
  let g : homologicalTorelliSubgroup x₀ := ⟨mk circleProdRealFlip, hmem⟩
  exact not_isOfFinOrder_of_isMulTorsionFree (a := g)
    (fun h ↦ circleProdRealFlip_notMem_isotopyIdentitySubgroup
      (mem_isotopyIdentitySubgroup_iff.mpr (mk_eq_one_iff.mp (congrArg Subtype.val h))))
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, Subtype.ext <| by
      change mk circleProdRealFlip ^ 2 = 1; rw [← map_pow, circleProdRealFlip_sq, map_one]⟩)

/-- **Sharpness 2c (Non-compact $S^1 \times \mathbb{R}$, Dehn twist generation)**: the
orientation-preserving end-swapping half-turn `[circleProdRealHalfTurn]` does not belong to
`Subgroup.closure (dehnTwistGeneratorSet (Circle × ℝ))`, because every implanted Dehn twist is
compactly supported and hence preserves the $+\infty$ end. -/
theorem mk_circleProdRealHalfTurn_notMem_closure_dehnTwistGeneratorSet :
    mk circleProdRealHalfTurn ∉ Subgroup.closure (dehnTwistGeneratorSet (Circle × ℝ)) := by
  let E := circleProdRealEndPreservingSubgroup.map (mk (X := Circle × ℝ))
  have hle : Subgroup.closure (dehnTwistGeneratorSet (Circle × ℝ)) ≤ E := by
    rw [Subgroup.closure_le]
    rintro _ ⟨ι, hι, rfl⟩
    refine ⟨hι.twistHomeomorph 1, ?_, rfl⟩
    have : CompactSpace TopologicalSpace.CompactAnnulus :=
      TopologicalSpace.compactSpace_compactAnnulus
    obtain ⟨C, hC⟩ :=
      ((isCompact_range ι.continuous).image continuous_snd).isBounded.subset_closedBall (0 : ℝ)
    have hfix (k : ℤ) (B : ℝ) :
        ∃ M : ℝ, ∀ z : Circle, ∀ r : ℝ, M ≤ r → B < (hι.twistHomeomorph k (z, r)).2 := by
      refine ⟨max B C + 1, fun z r hr ↦ ?_⟩
      have hnot : (z, r) ∉ _root_.Set.range ι := fun hmem ↦ by
        have habs : |r| ≤ C := by
          simpa [Metric.mem_closedBall, Real.dist_eq] using hC ⟨(z, r), hmem, rfl⟩
        linarith [le_abs_self r, le_max_right B C]
      rw [hι.twistHomeomorph_apply_of_notMem_range k hnot]; linarith [le_max_left B C]
    exact ⟨hfix 1, fun B ↦ by rw [hι.twistHomeomorph_symm 1]; exact hfix (-1) B⟩
  intro hmem
  obtain ⟨f, hfE, hfmk⟩ := hle hmem
  have hdiff : circleProdRealHalfTurn * f⁻¹ ∈ isotopyIdentitySubgroup (Circle × ℝ) :=
    mem_isotopyIdentitySubgroup_iff.mpr (mk_eq_mk_iff.mp hfmk.symm)
  have hhtE : circleProdRealHalfTurn ∈ circleProdRealEndPreservingSubgroup := by
    simpa [mul_assoc] using
      mul_mem (isotopyIdentitySubgroup_le_circleProdRealEndPreservingSubgroup hdiff) hfE
  obtain ⟨M, hM⟩ := hhtE.1 0
  have h := hM 1 (max M 1) (le_max_left M 1)
  simp only [circleProdRealHalfTurn_apply] at h; linarith [le_max_right M 1]

end MappingClassGroup

end SharpnessCircleProdReal

section SharpnessCompactAnnulus

/-- Path-connectedness of `TopologicalSpace.CompactAnnulus`. -/
instance instPathConnectedSpaceCompactAnnulus :
    PathConnectedSpace TopologicalSpace.CompactAnnulus :=
  let _ : PathConnectedSpace (_root_.Set.Icc (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected (Set.nonempty_Icc.mpr zero_le_one))
  inferInstance

namespace MappingClassGroup

/-- On `CompactAnnulus`, the boundary-fixing Dehn twist `annulusTwistHomeo 1` is freely homotopic
to `ContinuousMap.id CompactAnnulus` (via an isotopy that rotates one boundary component). -/
theorem homotopic_id_annulusTwistHomeo_one :
    (ContinuousMap.id TopologicalSpace.CompactAnnulus).Homotopic
      (TopologicalSpace.annulusTwistHomeo 1).toContinuousMap :=
  ⟨{ toFun := fun q ↦ (q.2.1 + (((q.1 : ℝ) * q.2.2.val : ℝ) : AddCircle (1 : ℝ)), q.2.2)
     continuous_toFun :=
       ((continuous_fst.comp continuous_snd).add
         ((AddCircle.continuous_mk' (1 : ℝ)).comp (by fun_prop))).prodMk
         (continuous_snd.comp continuous_snd)
     map_zero_left := fun ⟨_, _⟩ ↦ by simp
     map_one_left := fun ⟨_, _⟩ ↦ by simp }⟩

/-- **Sharpness 3 (Nonempty boundary: `CompactAnnulus` rel `annulusBoundary`)**: the composite
`(toOutFundamentalGroup p₀).comp (toMappingClassGroup annulusBoundary)` is not injective on
`RelMappingClassGroup CompactAnnulus annulusBoundary`, since `annulusTwistHom (ofAdd 1) ≠ 1` lies
in its kernel. -/
theorem not_injective_relToOutFundamentalGroup_compactAnnulus
    (p₀ : TopologicalSpace.CompactAnnulus) :
    ¬ Function.Injective
      ((toOutFundamentalGroup p₀).comp
        (RelMappingClassGroup.toMappingClassGroup TopologicalSpace.annulusBoundary)) := by
  intro hinj
  have h1 : ((toOutFundamentalGroup p₀).comp
      (RelMappingClassGroup.toMappingClassGroup TopologicalSpace.annulusBoundary))
        (TopologicalSpace.annulusTwistHom (Multiplicative.ofAdd (1 : ℤ))) =
      ((toOutFundamentalGroup p₀).comp
        (RelMappingClassGroup.toMappingClassGroup TopologicalSpace.annulusBoundary)) 1 := by
    rw [MonoidHom.comp_apply, TopologicalSpace.annulusTwistHom_ofAdd,
      RelMappingClassGroup.toMappingClassGroup_mk, TopologicalSpace.annulusTwist_coe,
      toOutFundamentalGroup_mk, map_one]
    exact toOutFundamentalGroupHom_eq_one_of_homotopic_id homotopic_id_annulusTwistHomeo_one
  have heq := TopologicalSpace.annulusTwistHom_injective
    ((hinj h1).trans TopologicalSpace.annulusTwistHom.map_one.symm)
  exact absurd (Multiplicative.ofAdd.injective heq) (by decide)

end MappingClassGroup

end SharpnessCompactAnnulus

end Homeomorph
