module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.SimplicialVolume
public import TauCeti.Geometry.Manifold.Orientation.Sphere

import PaperLib.AlgebraicTopology.Singular.CoveringVolume.LocalTransfer
import PaperLib.AlgebraicTopology.Singular.CoveringVolume.Multiplicity
import PaperLib.AlgebraicTopology.Singular.CoveringVolume.Pullback
import PaperLib.AlgebraicTopology.Singular.HomologySeminorm
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Prod
import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace

/-!
# Exact Simplicial Volume Evaluations: $0$-Manifolds, Spheres, and Tori

This file establishes exact evaluations of Gromov's simplicial volume together with explicit
`TauCeti.HomologicalOrientation` witnesses across compact $0$-manifolds, positive-dimensional
spheres, and positive-dimensional tori:

1. **Compact $0$-manifolds and $S^0$**: every Hausdorff $0$-manifold $D$ (modeled on a
   $0$-dimensional real normed space $E$) carries the discrete topology, is finite when compact,
   admits homological orientations via `TauCeti.HomologicalOrientation.ofTotallyDisconnectedSpace`
   and `TauCeti.localOrientationOfZeroDimChart`, and satisfies $\|D\| = |D|$ for every homological
   orientation $o$. Specializing to $S^0 \subseteq \mathbb{R}$ gives the explicit non-vanishing
   witness $\|S^0\| = 2 > 0$.
2. **Positive-dimensional spheres ($n \ge 1$)**: for every $m \in \mathbb{N}$ and any real normed
   space $F$ of dimension $(m + 1) + 1$, the unit sphere
   $S^{m + 1} = \mathrm{sphere}(0, 1) \subseteq F$ admits homological orientations
   (`euclideanSphereHomologicalOrientation` on Euclidean spheres, transported to general normed
   spheres) and satisfies $\|S^{m + 1}\| = 0$ via a continuous self-map of homological degree $2$.
3. **Positive-dimensional tori ($n \ge 1$)**: for every $m \in \mathbb{N}$ and nonzero periods
   $p_0, \dots, p_m \in \mathbb{R} \setminus \{0\}$, descending the orientation of
   $\mathbb{R}^{m + 1}$ along the universal covering
   $\mathbb{R}^{m + 1} \to \prod_{i = 0}^m (\mathbb{R} / p_i \mathbb{Z})$ equips the $(m + 1)$-torus
   with a homological orientation, and the $2$-sheeted self-covering doubling the first coordinate
   forces $\|\prod_{i = 0}^m (\mathbb{R} / p_i \mathbb{Z})\| = 0$.

## Main declarations

* `TauCeti.HomologicalOrientation.discreteTopology_of_finrank_eq_zero`,
  `TauCeti.HomologicalOrientation.finite_of_finrank_eq_zero`, and
  `TauCeti.HomologicalOrientation.simplicialVolume_of_finrank_eq_zero`: discrete topology,
  finiteness, and exact evaluation $\|D\| = |D|$ in dimension $0$.
* `TauCeti.HomologicalOrientation.sphereZeroHomologicalOrientation`,
  `TauCeti.HomologicalOrientation.simplicialVolume_sphere_zero`, and
  `TauCeti.HomologicalOrientation.simplicialVolume_sphere_zero_pos`: $\|S^0\| = 2 > 0$.
* `TauCeti.HomologicalOrientation.euclideanSphereHomologicalOrientation`,
  `TauCeti.HomologicalOrientation.nonempty_homologicalOrientation_sphere_succ`, and
  `TauCeti.HomologicalOrientation.simplicialVolume_sphere_succ`: orientation witnesses and
  vanishing $\|S^{m + 1}\| = 0$ for positive-dimensional spheres.
* `AddCircle.compactSpaceOfNeZero`,
  `TauCeti.HomologicalOrientation.nonempty_homologicalOrientation_pi_addCircle`,
  `TauCeti.HomologicalOrientation.exists_chartedSpace_homologicalOrientation_pi_addCircle_of_pos`,
  and `TauCeti.HomologicalOrientation.simplicialVolume_pi_addCircle_succ`: compactness, orientation
  witnesses, and vanishing $\|T^{m + 1}\| = 0$ for positive-dimensional tori.
-/

public section

noncomputable section

open CategoryTheory Limits Module Metric Set Topology AlgebraicTopology
open scoped Simplicial Manifold Topology.Homotopy

namespace TauCeti.HomologicalOrientation

/-! ### Compact `0`-manifolds and `S⁰` -/

section DimensionZeroHelpers

private theorem ιHomology₀_coeff_naturality (X : SSet.{0}) {R₁ R₂ : ModuleCat.{0} ℤ}
    (c : R₁ ⟶ R₂) (σ : X _⦋0⦌) :
    SSet.ιHomology₀ R₁ σ ≫
        HomologicalComplex.homologyMap
          (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map c).app X) 0 =
      c ≫ SSet.ιHomology₀ R₂ σ := by
  let φ := ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map c).app X
  have hcyc :
      (X.chainComplex R₁).liftCycles (X.ιChainComplex σ) 0 (by simp) (by simp) ≫
        HomologicalComplex.cyclesMap φ 0 =
      c ≫ (X.chainComplex R₂).liftCycles (X.ιChainComplex σ) 0 (by simp) (by simp) := by
    apply (cancel_mono ((X.chainComplex R₂).iCycles 0)).1
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc,
      HomologicalComplex.liftCycles_i, Category.assoc, HomologicalComplex.liftCycles_i]
    exact SSet.ιChainComplex_chainComplexFunctor_map_app_f c σ
  rw [SSet.ιHomology₀_def, SSet.ιHomology₀_def, Category.assoc,
    HomologicalComplex.homologyπ_naturality φ 0, ← Category.assoc, hcyc, Category.assoc]

private theorem finsupp_sum_section_eq {X : TopCat.{0}} [Fintype X] [DiscreteTopology X]
    {k : Type} [Ring k] {V : Type} [AddCommGroup V] [Module k V]
    (α : ((singularHomologyFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k V)).obj X) :
    let f := TopCat.singularHomology₀LinearEquivFinsupp k V X α
    α = ∑ y : X, (singularHomology₀Section (ModuleCat.of k V) y).hom (f (ZerothHomotopy.mk y)) := by
  classical
  intro f
  have hmk_inj : Function.Injective (ZerothHomotopy.mk : X → ZerothHomotopy X) :=
    ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace
  apply (TopCat.singularHomology₀LinearEquivFinsupp k V X).injective
  rw [map_sum]
  refine Finsupp.ext fun C ↦ ?_
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective C
  change f (ZerothHomotopy.mk y) =
    (∑ z : X, TopCat.singularHomology₀LinearEquivFinsupp k V X
      ((singularHomology₀Section (ModuleCat.of k V) z).hom (f (ZerothHomotopy.mk z))))
      (ZerothHomotopy.mk y)
  rw [sum_apply, Finset.sum_eq_single y]
  · rw [TopCat.singularHomology₀LinearEquivFinsupp_section, Finsupp.single_eq_same]
  · intro z _ hzy
    rw [TopCat.singularHomology₀LinearEquivFinsupp_section]
    simp [hmk_inj.ne hzy]
  · exact fun hnot ↦ (hnot (Finset.mem_univ y)).elim

private theorem abs_fundamentalClass_coord_eq_one
    {D E : Type} [TopologicalSpace D] [T2Space D] [Finite D] [DiscreteTopology D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E D]
    [CompactSpace D] (o : HomologicalOrientation D E 0) (hE : finrank ℝ E = 0) (x : D) :
    let R := ModuleCat.of ℤ (ULift.{0} ℤ)
    let H₀R : ModuleCat.{0} ℤ :=
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj R).obj (TopCat.of D)
    let μZ : H₀R := o.fundamentalClass hE
    let fZ := TopCat.singularHomology₀LinearEquivFinsupp ℤ (ULift.{0} ℤ) (TopCat.of D) μZ
    |(fZ (ZerothHomotopy.mk x)).down| = 1 := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  intro R H₀R μZ fZ
  let eIso :=
    singularHomologyComplSingletonIsoOfFinrankEqZero R (chartAt E x) (mem_chart_source E x) hE
  have hox := (isLocalOrientation_iff_eq_or_eq_neg_inv_one eIso (o x).val).1 (o x).property
  let πxHom : H₀R ⟶ localHomology (A := ModuleCat.{0} ℤ) R ({x} : Set D) 0 :=
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of D))).singularHomologyπ (C := ModuleCat.{0} ℤ) R 0
  have hloc : πxHom.hom μZ = (o x).val := by
    change ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of D))).singularHomologyπ
      (C := ModuleCat.{0} ℤ) R 0).hom (o.fundamentalClass hE) = (o x).val
    rw [o.singularHomologyπ_fundamentalClass hE isCompact_singleton,
      o.fundamentalClassOn_singleton hE x isCompact_singleton]
  have hsec_x : πxHom.hom ((singularHomology₀Section R x).hom 1) = eIso.inv.hom 1 := by
    rw [singularHomologyComplSingletonIsoOfFinrankEqZero_inv_eq_localHomologyPointClass_apply]
    exact (localHomologyPointClass_def_apply R ({x} : Set D) x 1).symm
  have hsec_ne : ∀ y : D, y ≠ x → ∀ v : ULift.{0} ℤ,
      πxHom.hom ((singularHomology₀Section R y).hom v) = 0 := fun y hyx v ↦
    (localHomologyPointClass_def_apply R ({x} : Set D) y v).symm.trans <| by
      rw [localHomologyPointClass_eq_zero_of_notMem R hyx]
      rfl
  have hf_sum : μZ = ∑ y : D, (singularHomology₀Section R y).hom (fZ (ZerothHomotopy.mk y)) :=
    finsupp_sum_section_eq (X := TopCat.of D) μZ
  have hcalc : πxHom.hom μZ = (fZ (ZerothHomotopy.mk x)).down • eIso.inv.hom 1 := by
    rw [hf_sum, map_sum, Finset.sum_eq_single x (fun y _ hyx ↦ hsec_ne y hyx _)
      (fun hnot ↦ (hnot (Finset.mem_univ x)).elim)]
    have hv_smul :
        fZ (ZerothHomotopy.mk x) = (fZ (ZerothHomotopy.mk x)).down • (1 : ULift.{0} ℤ) :=
      ULift.ext (by simp)
    conv_lhs => rw [hv_smul]
    rw [map_zsmul, map_zsmul]
    exact congrArg ((fZ (ZerothHomotopy.mk x)).down • ·) hsec_x
  rw [hcalc] at hloc
  have hid1 : eIso.hom.hom (eIso.inv.hom 1) = 1 :=
    congrArg (fun g : R ⟶ R ↦ g.hom 1) eIso.inv_hom_id
  rcases hox with hpos | hneg
  · rw [hpos] at hloc
    have heq := congrArg (fun a ↦ (eIso.hom.hom a).down) hloc
    simp only [map_zsmul, hid1] at heq
    change (fZ (ZerothHomotopy.mk x)).down * 1 = 1 at heq
    have h1 : (fZ (ZerothHomotopy.mk x)).down = 1 := by omega
    simp [h1]
  · rw [hneg] at hloc
    have heq := congrArg (fun a ↦ (eIso.hom.hom a).down) hloc
    simp only [map_zsmul, map_neg, hid1] at heq
    change (fZ (ZerothHomotopy.mk x)).down * 1 = -1 at heq
    have h1 : (fZ (ZerothHomotopy.mk x)).down = -1 := by omega
    simp [h1]

end DimensionZeroHelpers

section DimensionZero

variable {D E : Type} [TopologicalSpace D] [T2Space D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E D]

omit [T2Space D] in
/-- Every `0`-manifold (modeled on a `0`-dimensional real normed space `E`) carries the discrete
topology. -/
theorem discreteTopology_of_finrank_eq_zero (hE : finrank ℝ E = 0) : DiscreteTopology D := by
  have : Subsingleton E := Module.finrank_zero_iff.1 hE
  exact ChartedSpace.discreteTopology (H := E) D

omit [T2Space D] in
/-- Every compact `0`-manifold is finite. -/
theorem finite_of_finrank_eq_zero [CompactSpace D] (hE : finrank ℝ E = 0) : Finite D := by
  have : DiscreteTopology D := discreteTopology_of_finrank_eq_zero (D := D) hE
  exact Finite.of_finite_univ isCompact_univ.finite_of_discrete

/-- **Exact simplicial volume of compact `0`-manifolds**: every compact Hausdorff `0`-manifold `D`
equipped with any homological orientation `o` has `o.simplicialVolume hE = Nat.card D`. -/
theorem simplicialVolume_of_finrank_eq_zero [CompactSpace D] (o : HomologicalOrientation D E 0)
    (hE : finrank ℝ E = 0) :
    o.simplicialVolume hE = Nat.card D := by
  classical
  have hdisc : DiscreteTopology D := discreteTopology_of_finrank_eq_zero (D := D) hE
  have hfin : Finite D := finite_of_finrank_eq_zero (D := D) hE
  let _ : Fintype D := Fintype.ofFinite D
  have hmk_inj : Function.Injective (ZerothHomotopy.mk : D → ZerothHomotopy (TopCat.of D)) :=
    ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let RReal := ModuleCat.of ℤ ℝ
  let cMap : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj R).obj (TopCat.of D) ⟶
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj RReal).obj (TopCat.of D) :=
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).map intToRealCoeff).app (TopCat.of D)
  let μZ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj R).obj (TopCat.of D) :=
    o.fundamentalClass hE
  let fZ := TopCat.singularHomology₀LinearEquivFinsupp ℤ (ULift.{0} ℤ) (TopCat.of D) μZ
  let g : D → ℤ := fun y ↦ (fZ (ZerothHomotopy.mk y)).down
  have hg : ∀ y : D, |g y| = 1 := abs_fundamentalClass_coord_eq_one o hE
  have hf_sum : μZ = ∑ y : D, (singularHomology₀Section R (X := TopCat.of D) y).hom
      (fZ (ZerothHomotopy.mk y)) :=
    finsupp_sum_section_eq (X := TopCat.of D) μZ
  have hreal_sum :
      cMap.hom μZ =
        ∑ y : D, (singularHomology₀Section RReal (X := TopCat.of D) y).hom (g y : ℝ) := by
    rw [hf_sum, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hsec_coeff :
        singularHomology₀Section R (X := TopCat.of D) y ≫ cMap =
          intToRealCoeff ≫ singularHomology₀Section RReal (X := TopCat.of D) y := by
      rw [singularHomology₀Section_def, singularHomology₀Section_def]
      exact ιHomology₀_coeff_naturality (TopCat.toSSet.obj (TopCat.of D)) intToRealCoeff
        (TopCat.toSSetObj₀Equiv.symm y)
    have happ_c := congrArg (fun φ ↦ φ.hom (fZ (ZerothHomotopy.mk y))) hsec_coeff
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ_c
    rw [happ_c, intToRealCoeff_apply]
  have hl1 :
      o.simplicialVolume hE =
        (TopCat.singularHomology₀LinearEquivFinsupp ℤ ℝ (TopCat.of D)
          (∑ y : D, (singularHomology₀Section RReal (X := TopCat.of D) y).hom
            (g y : ℝ))).sum fun _ v ↦ ‖v‖ := by
    have h0 : o.simplicialVolume hE = TopCat.singularHomologyL1Seminorm (cMap.hom μZ) :=
      (o.simplicialVolume_def hE).trans
        ((congrArg (TopCat.toSSet.obj (TopCat.of D)).homologyL1Seminorm
          (o.realFundamentalClass_def hE)).trans
          (TopCat.singularHomologyL1Seminorm_def (cMap.hom μZ)).symm)
    rw [h0, hreal_sum, TopCat.singularHomologyL1Seminorm_zero_eq_sum]
  let eF := TopCat.singularHomology₀LinearEquivFinsupp ℤ ℝ (TopCat.of D)
  have heF_sum :
      eF (∑ y : D, (singularHomology₀Section RReal (X := TopCat.of D) y).hom (g y : ℝ)) =
        ∑ y : D, Finsupp.single (ZerothHomotopy.mk (X := TopCat.of D) y) (g y : ℝ) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun y _ ↦
      TopCat.singularHomology₀LinearEquivFinsupp_section (k := ℤ) (V := ℝ) (X := TopCat.of D)
        y (g y : ℝ)
  rw [hl1, heF_sum]
  have hsupp :
      (∑ y : D, Finsupp.single (ZerothHomotopy.mk (X := TopCat.of D) y) (g y : ℝ)).support ⊆
        Finset.univ.image (ZerothHomotopy.mk (X := TopCat.of D)) := by
    intro C hC
    obtain ⟨y, hy, hmem⟩ := Finsupp.mem_support_finsetSum C hC
    rcases Finset.mem_singleton.1 (Finsupp.support_single_subset hmem) with rfl
    exact Finset.mem_image_of_mem _ hy
  rw [Finsupp.sum_norm_eq_sum_of_support_subset _ hsupp,
    Finset.sum_image (fun y _ z _ h ↦ hmk_inj h)]
  calc
    (∑ y : D, ‖(∑ z : D, Finsupp.single (ZerothHomotopy.mk (X := TopCat.of D) z) (g z : ℝ))
        (ZerothHomotopy.mk (X := TopCat.of D) y)‖)
      = ∑ y : D, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [sum_apply, Finset.sum_eq_single y]
          · simp only [Finsupp.single_eq_same, Real.norm_eq_abs]
            exact_mod_cast hg y
          · exact fun z _ hzy ↦ by simp [hmk_inj.ne hzy]
          · exact fun hnot ↦ (hnot (Finset.mem_univ y)).elim
    _ = Nat.card D := by simp [Nat.card_eq_fintype_card]

section SphereZero

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- Explicit homological orientation witness on the `0`-sphere
`S⁰ = sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`. -/
def sphereZeroHomologicalOrientation :
    HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (EuclideanSpace ℝ (Fin 0)) 0 :=
  letI : DiscreteTopology (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    discreteTopology_of_finrank_eq_zero (E := EuclideanSpace ℝ (Fin 0)) finrank_euclideanSpace_fin
  ofTotallyDisconnectedSpace fun x ↦
    localOrientationOfZeroDimChart (chartAt (EuclideanSpace ℝ (Fin 0)) x)
      (mem_chart_source (EuclideanSpace ℝ (Fin 0)) x) finrank_euclideanSpace_fin

/-- Evaluating `sphereZeroHomologicalOrientation` at a point `x : S⁰` yields the canonical
zero-dimensional local orientation in `chartAt (EuclideanSpace ℝ (Fin 0)) x`. -/
@[simp, grind =]
theorem sphereZeroHomologicalOrientation_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    sphereZeroHomologicalOrientation x =
      localOrientationOfZeroDimChart (chartAt (EuclideanSpace ℝ (Fin 0)) x)
        (mem_chart_source (EuclideanSpace ℝ (Fin 0)) x) finrank_euclideanSpace_fin := by
  let _ : DiscreteTopology (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    discreteTopology_of_finrank_eq_zero (E := EuclideanSpace ℝ (Fin 0)) finrank_euclideanSpace_fin
  exact ofTotallyDisconnectedSpace_apply _ x

/-- The `0`-sphere `S⁰ ⊆ ℝ¹` has simplicial volume `2`. -/
@[simp, grind =]
theorem simplicialVolume_sphere_zero :
    sphereZeroHomologicalOrientation.simplicialVolume finrank_euclideanSpace_fin = 2 := by
  rw [simplicialVolume_of_finrank_eq_zero]
  let pPos : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let pNeg : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨-EuclideanSpace.single 0 1, by simp⟩
  have hcard : Nat.card (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
    refine Nat.card_eq_two_iff.mpr ⟨pPos, pNeg, fun h ↦ ?_, eq_univ_of_forall fun ⟨v, hv⟩ ↦ ?_⟩
    · have h0 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ x.val 0) h
      simp [pPos, pNeg] at h0; linarith
    · have hnorm : |v 0| = 1 := by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq] at hv
        simpa [Real.sqrt_sq_eq_abs] using hv
      rcases (abs_eq (zero_le_one' ℝ)).1 hnorm with hv1 | hv1
      · exact mem_insert_iff.mpr (Or.inl (Subtype.ext <| by
          ext i; fin_cases i; simpa [pPos] using hv1))
      · exact mem_insert_of_mem _ (mem_singleton_iff.mpr (Subtype.ext <| by
          ext i; fin_cases i; simpa [pNeg] using hv1))
  rw [hcard]; norm_num

/-- Non-vacuity witness: the `0`-sphere `S⁰ ⊆ ℝ¹` has strictly positive simplicial volume
(`2 > 0`). -/
theorem simplicialVolume_sphere_zero_pos :
    0 < sphereZeroHomologicalOrientation.simplicialVolume finrank_euclideanSpace_fin := by
  rw [simplicialVolume_sphere_zero]; positivity

end SphereZero

end DimensionZero

/-! ### Positive-dimensional spheres -/

section PositiveSpheres

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- Standard outward-normal homological orientation on the `(m + 1)`-dimensional Euclidean unit
sphere `sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1`. -/
def euclideanSphereHomologicalOrientation (m : ℕ) :
    HomologicalOrientation
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
      (EuclideanSpace ℝ (Fin (m + 1))) (m + 1) :=
  ((EuclideanSpace.basisFun (Fin (m + 2)) ℝ).toBasis.orientation.sphereOrientation
    (n := m + 1)).toHomologicalOrientation finrank_euclideanSpace_fin

/-- Definitional unfolding of `euclideanSphereHomologicalOrientation`. -/
theorem euclideanSphereHomologicalOrientation_def (m : ℕ) :
    euclideanSphereHomologicalOrientation m =
      ((EuclideanSpace.basisFun (Fin (m + 2)) ℝ).toBasis.orientation.sphereOrientation
        (n := m + 1)).toHomologicalOrientation finrank_euclideanSpace_fin :=
  (rfl)

/-- Every positive-dimensional unit sphere `sphere (0 : F) 1` of a real normed space `F` of
dimension `(m + 1) + 1`, charted on a real normed space `E` of dimension `m + 1`, admits a
homological orientation. -/
theorem nonempty_homologicalOrientation_sphere_succ (m : ℕ) {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E (sphere (0 : F) 1)]
    (hE : finrank ℝ E = m + 1) (hF : finrank ℝ F = (m + 1) + 1) :
    Nonempty (HomologicalOrientation (sphere (0 : F) 1) E (m + 1)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = (m + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let eS : sphere (0 : F) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 :=
    sphereHomeomorphOfFinrankEq (hF.trans finrank_euclideanSpace_fin.symm)
  exact ⟨(euclideanSphereHomologicalOrientation m).comapOfIsOpenEmbedding
    eS.isOpenEmbedding (hE.trans finrank_euclideanSpace_fin.symm)⟩

/-- On the `(m + 1)`-dimensional Euclidean unit sphere, doubling the tautological class in
`π_{m + 1}(S^{m + 1})` yields a continuous self-map acting as multiplication by `2` on
`H_{m + 1}(S^{m + 1}; ULift ℤ)`. -/
private theorem exists_selfMap_sphere_homologyMap_two (m : ℕ) :
    ∃ f : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1),
      ∀ γ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)),
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom γ = (2 : ℤ) • γ := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1
  let N := sphereNorthPole (m + 1)
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let ι := sphereGenLoop (m + 1)
  let g₁ : HomotopyGroup.Pi (m + 1) S N := Quotient.mk _ ι
  let g₂ : HomotopyGroup.Pi (m + 1) S N := g₁ * g₁
  let p : Ω^ (Fin (m + 1)) S N := Quotient.out g₂
  have hp : (Quotient.mk _ p : HomotopyGroup.Pi (m + 1) S N) = g₂ := Quotient.out_eq g₂
  refine ⟨GenLoop.toSphere p, fun γ ↦ ?_⟩
  have : IsIso (GenLoop.hurewicz R ι) := isIso_hurewicz_sphereGenLoop m R
  obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso (GenLoop.hurewicz R ι)).2 γ
  have hfac := congrArg (fun φ ↦ φ.hom c) (GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp R p)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hfac
  rw [← hfac]
  have hp_mk := congrArg (fun φ ↦ φ.hom c) (HomotopyGroup.hurewicz_mk R m p)
  have hι_mk := congrArg (fun φ ↦ φ.hom c) (HomotopyGroup.hurewicz_mk R m ι)
  rw [← hp_mk, hp]
  have hmul : (HomotopyGroup.hurewicz R m (g₁ * g₁)).hom c =
      (HomotopyGroup.hurewicz R m g₁).hom c + (HomotopyGroup.hurewicz R m g₁).hom c :=
    congrArg (fun φ ↦ φ.hom c) (HomotopyGroup.hurewicz_mul R m g₁ g₁)
  rw [hmul, hι_mk, two_zsmul]

/-- **Vanishing of simplicial volume for positive-dimensional spheres**: for every `m : ℕ`, the
unit sphere `S^{m + 1} = sphere (0 : F) 1` of any real normed space `F` of dimension `(m + 1) + 1`,
equipped with any homological orientation `o` on an `(m + 1)`-dimensional chart model `E`, has
`o.simplicialVolume hE = 0`. -/
@[simp]
theorem simplicialVolume_sphere_succ (m : ℕ) {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E (sphere (0 : F) 1)]
    (o : HomologicalOrientation (sphere (0 : F) 1) E (m + 1))
    (hE : finrank ℝ E = m + 1) (hF : finrank ℝ F = (m + 1) + 1) :
    o.simplicialVolume hE = 0 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = (m + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (finrank ℝ F = (m + 1) + 1) := ⟨hF⟩
  have : ConnectedSpace (sphere (0 : F) 1) := connectedSpace_sphere (E := F) (m + 1)
  have : CompactSpace (sphere (0 : F) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  let eS : sphere (0 : F) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 :=
    sphereHomeomorphOfFinrankEq (hF.trans finrank_euclideanSpace_fin.symm)
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    connectedSpace_euclideanSphere (by simp)
  let oE := euclideanSphereHomologicalOrientation m
  rw [o.simplicialVolume_eq_of_homeomorph hE oE finrank_euclideanSpace_fin eS]
  obtain ⟨f, hf⟩ := exists_selfMap_sphere_homologyMap_two m
  have hf_map : oE.mapFundamentalClass finrank_euclideanSpace_fin f =
      (2 : ℤ) • oE.fundamentalClass finrank_euclideanSpace_fin := by
    rw [mapFundamentalClass_def]
    exact hf (oE.fundamentalClass finrank_euclideanSpace_fin)
  exact oE.simplicialVolume_eq_zero_of_one_lt_abs finrank_euclideanSpace_fin f hf_map (by decide)

end PositiveSpheres

end TauCeti.HomologicalOrientation

namespace AddCircle

/-- For any nonzero real period `q ≠ 0`, the additive circle `AddCircle q` is compact. -/
instance compactSpaceOfNeZero {q : ℝ} [hq : Fact (q ≠ 0)] :
    CompactSpace (AddCircle q) :=
  (AddCircle.homeomorphCircle hq.out).symm.compactSpace

end AddCircle

namespace TauCeti.HomologicalOrientation

/-! ### Positive-dimensional tori -/

section PositiveTori

/-- Coordinate-splitting homeomorphism
`(∀ i : Fin (k + 1), A i) ≃ₜ A 0 × (∀ j : Fin k, A j.succ)`. -/
private def splitPiSuccHomeo {k : ℕ} (A : Fin (k + 1) → Type*) [∀ i, TopologicalSpace (A i)] :
    (∀ i : Fin (k + 1), A i) ≃ₜ A 0 × (∀ j : Fin k, A j.succ) where
  toFun x := (x 0, fun j ↦ x j.succ)
  invFun y := Fin.cons y.1 y.2
  left_inv x := Fin.cons_self_tail x
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  continuous_toFun :=
    (continuous_apply 0).prodMk (continuous_pi fun j ↦ continuous_apply j.succ)
  continuous_invFun :=
    continuous_pi <| Fin.cases continuous_fst fun j ↦ (continuous_apply j).comp continuous_snd

/-- For finite families of covering maps `q i : X i → Y i`, the coordinatewise map `Pi.map q` is a
covering map. -/
private theorem isCoveringMap_piMap {k : ℕ} :
    ∀ {X Y : Fin k → Type} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
      {q : ∀ i, X i → Y i}, (∀ i, IsCoveringMap (q i)) →
      IsCoveringMap (Pi.map q : (∀ i, X i) → ∀ i, Y i) := by
  induction k with
  | zero =>
      intro X Y _ _ q _
      have : DiscreteTopology (∀ i : Fin 0, X i) := Subsingleton.discreteTopology
      have : DiscreteTopology (∀ i : Fin 0, Y i) := Subsingleton.discreteTopology
      exact IsCoveringMap.of_discreteTopology (Pi.map q)
  | succ k ih =>
      intro X Y _ _ q hq
      have hprod : IsCoveringMap (Prod.map (q 0) (Pi.map fun j : Fin k ↦ q j.succ)) :=
        (hq 0).prodMap (ih (q := fun j : Fin k ↦ q j.succ) fun j ↦ hq j.succ)
      have hcomp : (Pi.map q : (∀ i, X i) → ∀ i, Y i) =
          (splitPiSuccHomeo Y).symm ∘
            (Prod.map (q 0) (Pi.map fun j : Fin k ↦ q j.succ) ∘ splitPiSuccHomeo X) := by
        ext x i; refine Fin.cases rfl (fun _ ↦ rfl) i
      rw [hcomp]
      exact (hprod.comp_homeomorph (splitPiSuccHomeo X)).homeomorph_comp (splitPiSuccHomeo Y).symm

/-- Every translation of a finite-dimensional real normed space `E` preserves its homological
orientations under pullback. -/
private theorem comap_addRight_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (o : HomologicalOrientation E E n) (hE : finrank ℝ E = n)
    (v : E) :
    o.comap (Homeomorph.addRight v).isOpenEmbedding = o := by
  have : ConnectedSpace E := inferInstance
  rcases o.eq_or_eq_neg hE (o.comap (Homeomorph.addRight v).isOpenEmbedding) with h | h
  · exact h
  · exfalso
    have h1 := o.localIndex_addRight hE v 0
    let addV : C(E, E) := ⟨Homeomorph.addRight v, (Homeomorph.addRight v).continuous⟩
    have haddV_eq : ContinuousMap.addRight v = addV := ContinuousMap.ext fun _ ↦ rfl
    have hidx :
        (o.comap (Homeomorph.addRight v).isOpenEmbedding).localIndex o addV 0 = 1 := by
      have hiso : ∀ z ∈ (univ : Set E), addV z = addV 0 → z = 0 :=
        fun z _ hz ↦ (Homeomorph.addRight v).injective hz
      rw [(o.comap (Homeomorph.addRight v).isOpenEmbedding).localIndex_eq_iff o hE
        addV rfl isOpen_univ (mem_univ 0) hiso, one_smul]
      have hj :
          IsOpenEmbedding ((Homeomorph.addRight v) ∘ (Subtype.val : ↥(univ : Set E) → E)) :=
        (Homeomorph.addRight v).isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
      have heq :
          (isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨0, mem_univ 0⟩ n).symm
            (o.comap (Homeomorph.addRight v).isOpenEmbedding 0) =
          (hj.localOrientationEquiv ⟨0, mem_univ 0⟩ n).symm (o ((Homeomorph.addRight v) 0)) := by
        apply (hj.localOrientationEquiv ⟨0, mem_univ 0⟩ n).injective
        rw [Equiv.apply_symm_apply,
          ← IsOpenEmbedding.localOrientationEquiv_trans isOpen_univ.isOpenEmbedding_subtypeVal
            (Homeomorph.addRight v).isOpenEmbedding,
          Equiv.trans_apply, Equiv.apply_symm_apply]
        exact localOrientationEquiv_comap_apply o (Homeomorph.addRight v).isOpenEmbedding 0
      rw [heq]
      exact hj.localHomologyMap_localOrientationEquiv_symm ⟨0, mem_univ 0⟩ _ _
    rw [← haddV_eq, h, o.localIndex_neg_left o hE, h1] at hidx
    omega

/-- Descent of a homological orientation from `Fin (m + 1) → ℝ` along the universal covering
`Pi.map (↑)` to any torus `∀ i : Fin (m + 1), AddCircle (p i)` with nonzero periods `p i ≠ 0`. -/
private def descendHomologicalOrientation (m : ℕ) {p : Fin (m + 1) → ℝ} (hp : ∀ i, p i ≠ 0)
    [ChartedSpace (Fin (m + 1) → ℝ) (∀ i : Fin (m + 1), AddCircle (p i))]
    (oR : HomologicalOrientation (Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ) (m + 1)) :
    HomologicalOrientation (∀ i : Fin (m + 1), AddCircle (p i)) (Fin (m + 1) → ℝ) (m + 1) := by
  let T := ∀ i : Fin (m + 1), AddCircle (p i)
  let E := Fin (m + 1) → ℝ
  let q : E → T := Pi.map fun i (t : ℝ) ↦ (t : AddCircle (p i))
  have hfact : ∀ i, Fact (p i ≠ 0) := fun i ↦ ⟨hp i⟩
  have hq_cov : IsCoveringMap q :=
    isCoveringMap_piMap fun i ↦ AddCircle.isCoveringMap_coe (p i)
  have hq_surj : Function.Surjective q := fun x ↦ by
    choose y hy using fun i ↦ QuotientAddGroup.mk_surjective (x i)
    exact ⟨y, funext hy⟩
  let y₀ : T → E := fun x ↦ (hq_surj x).choose
  have hy₀ : ∀ x : T, q (y₀ x) = x := fun x ↦ (hq_surj x).choose_spec
  let φ : T → OpenPartialHomeomorph E T := fun x ↦ (hq_cov.isLocalHomeomorph (y₀ x)).choose
  have hφy : ∀ x : T, y₀ x ∈ (φ x).source :=
    fun x ↦ (hq_cov.isLocalHomeomorph (y₀ x)).choose_spec.1
  have hφq : ∀ x : T, q = φ x := fun x ↦ (hq_cov.isLocalHomeomorph (y₀ x)).choose_spec.2
  let Vo : T → TopologicalSpace.Opens T := fun x ↦ ⟨(φ x).target, (φ x).open_target⟩
  have hxV (x : T) : x ∈ Vo x := by
    have hmem : (φ x) (y₀ x) ∈ (φ x).target := (φ x).map_source (hφy x)
    rwa [(congrFun (hφq x) (y₀ x)).symm.trans (hy₀ x)] at hmem
  let secFun (x : T) : Vo x → E := fun v ↦ (φ x).symm v.val
  have hq_sec (x : T) (v : Vo x) : q (secFun x v) = v.val :=
    (congrFun (hφq x) (secFun x v)).trans ((φ x).right_inv v.property)
  have hsec_open (x : T) : IsOpenEmbedding (secFun x) := by
    have hr : secFun x = (φ x).target.domRestrict (φ x).symm := rfl
    rw [hr]; exact (φ x).symm.isOpenEmbedding_restrict
  let oV (x : T) : HomologicalOrientation (Vo x) E (m + 1) := oR.comap (hsec_open x)
  let loc (x : T) : LocalOrientation T x (m + 1) :=
    (Vo x).is_open'.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hxV x⟩ (m + 1)
      (oV x ⟨x, hxV x⟩)
  have hoverlap (a b : T) (z : T) (hza : z ∈ Vo a) (hzb : z ∈ Vo b) :
      (Vo a).is_open'.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hza⟩ (m + 1)
        (oV a ⟨z, hza⟩) =
      (Vo b).is_open'.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzb⟩ (m + 1)
        (oV b ⟨z, hzb⟩) := by
    have : LocallyConnectedSpace T := ChartedSpace.locallyConnectedSpace E T
    let Cset : Set T := connectedComponentIn ((Vo a : Set T) ∩ (Vo b : Set T)) z
    have hCopen : IsOpen Cset := IsOpen.connectedComponentIn ((Vo a).is_open'.inter (Vo b).is_open')
    have hzC : z ∈ Cset := mem_connectedComponentIn ⟨hza, hzb⟩
    have hCsub : Cset ⊆ (Vo a : Set T) ∩ (Vo b : Set T) := connectedComponentIn_subset _ _
    let CO : TopologicalSpace.Opens T := ⟨Cset, hCopen⟩
    have hCO_pre : IsPreconnected (univ : Set CO) := by
      have h1 : IsPreconnected Cset := isPreconnected_connectedComponentIn
      have heq : (Subtype.val : CO → T) '' univ = Cset := by ext w; simp [CO]
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s := (univ : Set CO))).1
        (heq.symm ▸ h1)
    let ia : CO ≤ Vo a := fun w hw ↦ (hCsub hw).1
    let ib : CO ≤ Vo b := fun w hw ↦ (hCsub hw).2
    have hia_open : IsOpenEmbedding (TopologicalSpace.Opens.inclusion ia) :=
      IsOpenEmbedding.inclusion ia (isOpen_induced_iff.2 ⟨Cset, hCopen, by ext w; simp [CO]⟩)
    have hib_open : IsOpenEmbedding (TopologicalSpace.Opens.inclusion ib) :=
      IsOpenEmbedding.inclusion ib (isOpen_induced_iff.2 ⟨Cset, hCopen, by ext w; simp [CO]⟩)
    let diffFun : CO → E := fun w ↦
      secFun b (TopologicalSpace.Opens.inclusion ib w) -
        secFun a (TopologicalSpace.Opens.inclusion ia w)
    have hdiff_cont : Continuous diffFun :=
      ((hsec_open b).continuous.comp hib_open.continuous).sub
        ((hsec_open a).continuous.comp hia_open.continuous)
    let v : E := diffFun ⟨z, hzC⟩
    have hdiff_const : ∀ w : CO, diffFun w = v := by
      intro w; funext i
      have hi_mem : ∀ u : CO, diffFun u i ∈ AddSubgroup.zmultiples (p i) := fun u ↦ by
        rw [← QuotientAddGroup.eq_zero_iff]
        have hqb := congrFun (hq_sec b (TopologicalSpace.Opens.inclusion ib u)) i
        have hqa := congrFun (hq_sec a (TopologicalSpace.Opens.inclusion ia u)) i
        change ((secFun b (TopologicalSpace.Opens.inclusion ib u) i -
          secFun a (TopologicalSpace.Opens.inclusion ia u) i : ℝ) : AddCircle (p i)) = 0
        rw [QuotientAddGroup.mk_sub]; exact sub_eq_zero.2 (hqb.trans hqa.symm)
      let lift_i : CO → AddSubgroup.zmultiples (p i) := fun u ↦ ⟨diffFun u i, hi_mem u⟩
      have hlift_cont : Continuous lift_i := ((continuous_apply i).comp hdiff_cont).subtype_mk _
      exact congrArg Subtype.val
        ((hCO_pre.image lift_i hlift_cont.continuousOn).subsingleton
          ⟨w, mem_univ w, rfl⟩ ⟨⟨z, hzC⟩, mem_univ _, rfl⟩)
    have hsec_eq :
        (secFun b) ∘ TopologicalSpace.Opens.inclusion ib =
          (Homeomorph.addRight v) ∘ (secFun a) ∘ TopologicalSpace.Opens.inclusion ia := by
      ext w i
      change secFun b (TopologicalSpace.Opens.inclusion ib w) i =
        secFun a (TopologicalSpace.Opens.inclusion ia w) i + v i
      have hw := congrFun (hdiff_const w) i
      change secFun b _ i - secFun a _ i = v i at hw
      linarith
    have hoCO_eq : (oV b).comap hib_open = (oV a).comap hia_open := by
      rw [HomologicalOrientation.comap_comap, HomologicalOrientation.comap_comap]
      have htr : oR.comap ((Homeomorph.addRight v).isOpenEmbedding.comp
          ((hsec_open a).comp hia_open)) =
          oR.comap ((hsec_open a).comp hia_open) := by
        rw [← HomologicalOrientation.comap_comap (hj' := (Homeomorph.addRight v).isOpenEmbedding),
          comap_addRight_eq oR (Module.finrank_fin_fun ℝ) v]
      exact (HomologicalOrientation.comap_congr oR _ _ hsec_eq).trans htr
    have hpush (x₀ : T) (hz₀ : z ∈ Vo x₀) (ix : CO ≤ Vo x₀)
        (hix : IsOpenEmbedding (TopologicalSpace.Opens.inclusion ix)) :
        (Vo x₀).is_open'.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz₀⟩ (m + 1)
            (oV x₀ ⟨z, hz₀⟩) =
          hCopen.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzC⟩ (m + 1)
            ((oV x₀).comap hix ⟨z, hzC⟩) := by
      have hemb : (Vo x₀).is_open'.isOpenEmbedding_subtypeVal.comp hix =
          hCopen.isOpenEmbedding_subtypeVal := Subsingleton.elim _ _
      rw [← hemb, ← IsOpenEmbedding.localOrientationEquiv_trans hix
        (Vo x₀).is_open'.isOpenEmbedding_subtypeVal, Equiv.trans_apply,
        localOrientationEquiv_comap_apply]
    rw [hpush a hza ia hia_open, hpush b hzb ib hib_open, DFunLike.congr_fun hoCO_eq ⟨z, hzC⟩]
  exact ofOpenCover Vo (fun x ↦ ⟨x, hxV x⟩) loc oV fun x y ↦ hoverlap y.val x y.val
      (hxV y.val) y.property

/-- Every positive-dimensional torus `T = ∀ i : Fin (m + 1), AddCircle (p i)` with nonzero periods
`p i ≠ 0` (charted on `Fin (m + 1) → ℝ`) admits a homological orientation. -/
theorem nonempty_homologicalOrientation_pi_addCircle (m : ℕ) {p : Fin (m + 1) → ℝ}
    (hp : ∀ i, p i ≠ 0)
    [ChartedSpace (Fin (m + 1) → ℝ) (∀ i : Fin (m + 1), AddCircle (p i))] :
    Nonempty (HomologicalOrientation (∀ i : Fin (m + 1), AddCircle (p i))
      (Fin (m + 1) → ℝ) (m + 1)) := by
  obtain ⟨oR⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := Fin (m + 1) → ℝ) (E := Fin (m + 1) → ℝ) (Module.finrank_fin_fun ℝ)
  exact ⟨descendHomologicalOrientation m hp oR⟩

/-- Explicit manifold and homological orientation witness for positive periods `0 < p i`: the torus
`∀ i : Fin (m + 1), AddCircle (p i)` carries a canonical `ChartedSpace (Fin (m + 1) → ℝ)` structure
together with a homological orientation in degree `m + 1`. -/
theorem exists_chartedSpace_homologicalOrientation_pi_addCircle_of_pos (m : ℕ)
    (p : Fin (m + 1) → ℝ) (hp : ∀ i, 0 < p i) :
    ∃ cs : ChartedSpace (Fin (m + 1) → ℝ) (∀ i : Fin (m + 1), AddCircle (p i)),
      Nonempty (@HomologicalOrientation (∀ i : Fin (m + 1), AddCircle (p i)) (Fin (m + 1) → ℝ)
        _ _ _ _ _ cs (m + 1)) := by
  have : ∀ i, Fact (0 < p i) := fun i ↦ ⟨hp i⟩
  let cs : ChartedSpace (Fin (m + 1) → ℝ) (∀ i : Fin (m + 1), AddCircle (p i)) :=
    piChartedSpace (fun _ : Fin (m + 1) ↦ ℝ) (fun i : Fin (m + 1) ↦ AddCircle (p i))
  exact ⟨cs, @nonempty_homologicalOrientation_pi_addCircle m p (fun i ↦ (hp i).ne') cs⟩

/-- Doubling on `AddCircle q` (`q ≠ 0`) is a `2`-sheeted map: every fiber `(2 • ·) ⁻¹' {y}` has
cardinality `2`. -/
private theorem natCard_preimage_two_nsmul_addCircle {q : ℝ} (hq : q ≠ 0) (y : AddCircle q) :
    Nat.card ↥((fun z : AddCircle q ↦ (2 : ℕ) • z) ⁻¹' {y}) = 2 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  let z₀ : AddCircle q := ((t / 2 : ℝ) : AddCircle q)
  let z₁ : AddCircle q := ((t / 2 + q / 2 : ℝ) : AddCircle q)
  have hz₀ : (2 : ℕ) • z₀ = (t : AddCircle q) := by
    change (2 : ℕ) • ((t / 2 : ℝ) : AddCircle q) = (t : AddCircle q)
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
    congr 1; ring
  have hz₁ : (2 : ℕ) • z₁ = (t : AddCircle q) := by
    have hq2 : (2 : ℕ) • ((q / 2 : ℝ) : AddCircle q) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
        show (2 : ℝ) * (q / 2) = q by ring]
      exact AddCircle.coe_period q
    change (2 : ℕ) • ((t / 2 + q / 2 : ℝ) : AddCircle q) = (t : AddCircle q)
    rw [QuotientAddGroup.mk_add, smul_add, hz₀, hq2, add_zero]
  refine Nat.card_eq_two_iff.mpr ⟨⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩, ?_, eq_univ_of_forall ?_⟩
  · intro h
    have hz_eq : z₀ = z₁ := congrArg Subtype.val h
    have hhalf : ((q / 2 : ℝ) : AddCircle q) = 0 := by
      have hadd : z₀ + ((q / 2 : ℝ) : AddCircle q) = z₁ := by
        dsimp only [z₀, z₁]; rw [← QuotientAddGroup.mk_add]
      rw [← hz_eq] at hadd
      exact add_left_cancel (hadd.trans (add_zero z₀).symm)
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff q).1 hhalf
    rw [zsmul_eq_mul] at hn
    have hn2 : (2 * n : ℤ) = 1 := by
      exact_mod_cast mul_right_cancel₀ hq
        (show ((2 * n : ℤ) : ℝ) * q = 1 * q by push_cast; linarith)
    omega
  · rintro ⟨z, hz⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff q).1
      (show (((2 : ℕ) • u - t : ℝ) : AddCircle q) = 0 by
        rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul]; exact sub_eq_zero.2 hz)
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine mem_insert_iff.mpr (Or.inl (Subtype.ext ?_))
      dsimp only [z₀]
      rw [eq_comm, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨-m, by
        simp only [nsmul_eq_mul, zsmul_eq_mul, Nat.cast_ofNat, Int.cast_neg, Int.cast_add] at hk ⊢
        linarith⟩
    · refine mem_insert_of_mem _ (mem_singleton_iff.mpr (Subtype.ext ?_))
      dsimp only [z₁]
      rw [eq_comm, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨-m, by
        simp only [nsmul_eq_mul, zsmul_eq_mul, Nat.cast_ofNat, Int.cast_neg, Int.cast_add,
          Int.cast_mul, Int.cast_ofNat, Int.cast_one] at hk ⊢
        linarith⟩

/-- **Vanishing of simplicial volume for positive-dimensional tori**: for every `m : ℕ` and nonzero
periods `p : Fin (m + 1) → ℝ` (`∀ i, Fact (p i ≠ 0)`), the `(m + 1)`-dimensional torus
`T = ∀ i : Fin (m + 1), AddCircle (p i)` equipped with any homological orientation `o` has
`o.simplicialVolume (Module.finrank_fin_fun ℝ) = 0`. -/
@[simp]
theorem simplicialVolume_pi_addCircle_succ (m : ℕ) {p : Fin (m + 1) → ℝ} [hp : ∀ i, Fact (p i ≠ 0)]
    [ChartedSpace (Fin (m + 1) → ℝ) (∀ i : Fin (m + 1), AddCircle (p i))]
    (o : HomologicalOrientation (∀ i : Fin (m + 1), AddCircle (p i))
      (Fin (m + 1) → ℝ) (m + 1)) :
    o.simplicialVolume (Module.finrank_fin_fun ℝ) = 0 := by
  let T := ∀ i : Fin (m + 1), AddCircle (p i)
  let dbl₀ : AddCircle (p 0) → AddCircle (p 0) := fun z ↦ (2 : ℕ) • z
  have hdbl₀_cov : IsCoveringMap dbl₀ :=
    (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (p 0) 2).isCoveringMap
  let fMap : C(T, T) :=
    { toFun := fun x ↦ Fin.cases (dbl₀ (x 0)) (fun j ↦ x j.succ)
      continuous_toFun := continuous_pi <| Fin.cases
        (hdbl₀_cov.continuous.comp (continuous_apply 0))
        (fun j ↦ continuous_apply j.succ) }
  have hf_cov : IsCoveringMap (TopCat.ofHom fMap) := by
    change IsCoveringMap fMap
    let splitT := splitPiSuccHomeo fun i ↦ AddCircle (p i)
    have hfac : (fMap : T → T) = splitT.symm ∘ (Prod.map dbl₀ id ∘ splitT) := by
      ext x i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hfac]
    have hprod : IsCoveringMap (Prod.map dbl₀ (id : (∀ j : Fin m, AddCircle (p j.succ)) → _)) :=
      hdbl₀_cov.prodMap IsCoveringMap.id
    exact (hprod.comp_homeomorph splitT).homeomorph_comp splitT.symm
  have hf_card : ∀ y : T, Nat.card ↥((TopCat.ofHom fMap) ⁻¹' {y}) = 2 := by
    intro y
    let bij : ↥((TopCat.ofHom fMap) ⁻¹' {y}) ≃ ↥(dbl₀ ⁻¹' {y 0}) :=
      { toFun := fun x ↦ ⟨x.val 0, congrFun x.property 0⟩
        invFun := fun z ↦ ⟨Fin.cons z.val (fun j ↦ y j.succ), by
          ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact z.property⟩
        left_inv := fun x ↦ Subtype.ext <| by
          ext i; refine Fin.cases rfl (fun j ↦ ?_) i; exact (congrFun x.property j.succ).symm
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [Nat.card_congr bij]
    exact natCard_preimage_two_nsmul_addCircle (hp 0).out (y 0)
  have hmul := o.simplicialVolume_eq_mul_of_isCoveringMap o
    (Module.finrank_fin_fun ℝ) (Module.finrank_fin_fun ℝ) hf_cov hf_card
  norm_num at hmul
  linarith

end PositiveTori

end TauCeti.HomologicalOrientation

end
