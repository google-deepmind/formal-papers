/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.Cohomology.Semidirect
public import PaperLib.Geometry.Lie.Cohomology.SmoothCohomology
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

/-!
# Smooth Cohomology of Crossed Homomorphisms and Lie Module Cohomology Equivalence

This module connects smooth crossed homomorphisms on Lie groups to smooth group cohomology and
Chevalley–Eilenberg Lie algebra cohomology, constructing the twisted smooth representation
$\Theta_D$, the cochain complex $C^*(D) = C^*_{\mathrm{sm}}(G; (\mathfrak{h}, \Theta_D))$, the
identification $d(\Theta_D)_1 = \theta_{\mathfrak{d}}$, and the induced Chevalley–Eilenberg
cohomology isomorphisms.

## Main declarations

- `LieCohomology.lieModuleCochainComplexIso`, `LieCohomology.lieModuleCohomologyIso`: functorial
  isomorphisms of Chevalley–Eilenberg complexes and cohomology groups induced by a Lie module
  equivalence.
- `LieCohomology.SmoothCrossedHom.twistedSmoothRep`,
  `LieCohomology.SmoothCrossedHom.cochainComplex`,
  `LieCohomology.SmoothCrossedHom.cohomology`,
  `LieCohomology.SmoothCrossedHom.cocycles`,
  `LieCohomology.SmoothCrossedHom.coboundaries`,
  `LieCohomology.SmoothCrossedHom.cohomologyMk`: smooth group cochain complex and cohomology of a
  smooth crossed homomorphism `D`.
- `LieCohomology.SmoothCrossedHom.lieRep_twistedSmoothRep`,
  `LieCohomology.SmoothCrossedHom.twistedLieModuleEquiv`,
  `LieCohomology.SmoothCrossedHom.twistedCEComplexIso`,
  `LieCohomology.SmoothCrossedHom.twistedCECohomologyIso`: identification of the infinitesimal Lie
  module of `D.twistedSmoothRep` with `D.lieCrossedHom.TwistedModule` and of their
  Chevalley–Eilenberg complexes and cohomology groups.

## References

* Jun Jiang, *Deformations of crossed homomorphisms on Lie groups*, arXiv:2512.12973 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Function Manifold TauCeti.Lie
open scoped ContDiff Manifold Topology

namespace LieCohomology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Chevalley–Eilenberg cohomology invariance under Lie module equivalences -/

section LieModuleCohomologyEquiv

universe uR uL uM

variable {R : Type uR} {L : Type uL} {M N : Type uM}
  [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

private lemma compAlternatingMap_d (e : M ≃ₗ⁅R,L⁆ N) (k : ℕ) (η : L [⋀^Fin k]→ₗ[R] M) :
    e.toLinearEquiv.toLinearMap.compAlternatingMap
        (TauCeti.LieModule.Cohomology.d R L M k η) =
      TauCeti.LieModule.Cohomology.d R L N k
        (e.toLinearEquiv.toLinearMap.compAlternatingMap η) := by
  induction k with
  | zero =>
    ext v
    simp only [LinearMap.compAlternatingMap_apply, TauCeti.LieModule.Cohomology.d_zero_apply,
      LinearEquiv.coe_toLinearMap, LieModuleEquiv.coe_toLinearEquiv]
    exact e.toLieModuleHom.map_lie (v 0) (η ![])
  | succ k ih =>
    refine AlternatingMap.curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    ext w
    have hlie : e.toLinearEquiv.toLinearMap.compAlternatingMap ⁅x, η⁆ =
        ⁅x, e.toLinearEquiv.toLinearMap.compAlternatingMap η⁆ := by
      ext u
      simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.lie_apply,
        LinearEquiv.coe_toLinearMap, LieModuleEquiv.coe_toLinearEquiv, map_sub, map_sum]
      congr 1
      exact e.toLieModuleHom.map_lie x (η u)
    rw [AlternatingMap.curryLeft_compAlternatingMap,
      TauCeti.LieModule.Cohomology.curryLeft_d_succ,
      TauCeti.LieModule.Cohomology.curryLeft_d_succ,
      LinearMap.compAlternatingMap_apply, sub_apply, map_sub,
      ← LinearMap.compAlternatingMap_apply, ← LinearMap.compAlternatingMap_apply,
      hlie, ih, AlternatingMap.curryLeft_compAlternatingMap, sub_apply]

/-- Isomorphism of Chevalley–Eilenberg cochain complexes induced by an equivalence of Lie
modules in the same universe. -/
@[expose] def lieModuleCochainComplexIso (e : M ≃ₗ⁅R,L⁆ N) :
    TauCeti.LieModule.Cohomology.cochainComplex R L M ≅
      TauCeti.LieModule.Cohomology.cochainComplex R L N :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ LinearEquiv.toModuleIso (e.toLinearEquiv.alternatingMapCongrRight (ι := Fin k)))
    (fun k j hkj ↦ by
      simp only [ComplexShape.up_Rel] at hkj
      subst hkj
      apply ModuleCat.hom_ext
      ext η : 1
      rw [TauCeti.LieModule.Cohomology.cochainComplex_d_succ,
        TauCeti.LieModule.Cohomology.cochainComplex_d_succ]
      exact (compAlternatingMap_d e k η).symm)

@[simp]
theorem lieModuleCochainComplexIso_hom_f (e : M ≃ₗ⁅R,L⁆ N) (k : ℕ) :
    ((lieModuleCochainComplexIso e).hom.f k).hom =
      (e.toLinearEquiv.alternatingMapCongrRight (ι := Fin k)).toLinearMap := by rfl

/-- Isomorphism of Lie algebra cohomology groups induced by an equivalence of Lie modules in the
same universe. -/
@[expose] def lieModuleCohomologyIso (e : M ≃ₗ⁅R,L⁆ N) (k : ℕ) :
    TauCeti.LieModule.Cohomology.cohomology R L M k ≅
      TauCeti.LieModule.Cohomology.cohomology R L N k :=
  HomologicalComplex.homologyMapIso (lieModuleCochainComplexIso e) k

end LieModuleCohomologyEquiv

/-! ### 2. Twisted smooth representation and cohomology of a smooth crossed homomorphism -/

namespace SmoothCrossedHom

section TwistedSmoothRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H] [LieGroup J ∞ H] [T2Space H]
  {Θ : SmoothAutHom I G J H}

/-- The smooth linear representation $\Theta_D \colon G \to \mathrm{GL}(\mathfrak{h})$ of a smooth
crossed homomorphism `D : SmoothCrossedHom Θ` on `LeftInvariantDerivation J H`. -/
@[expose] def twistedSmoothRep [IsManifold I ∞ G] (D : SmoothCrossedHom Θ) :
    SmoothRep I G (LeftInvariantDerivation J H) :=
  ⟨D.twistedRep, D.contMDiff_twistedRep⟩

@[simp, grind =]
theorem twistedSmoothRep_apply [IsManifold I ∞ G] (D : SmoothCrossedHom Θ) (a : G)
    (u : LeftInvariantDerivation J H) :
    D.twistedSmoothRep a u = Ad (I := J) (D a) (Θ.tilde a u) :=
  D.twistedRep_apply a u

/-- The smooth group cochain complex $C^*(D) = C^*_{\mathrm{sm}}(G; (\mathfrak{h}, \Theta_D))$ of
a smooth crossed homomorphism `D`. -/
@[expose] def cochainComplex [ContMDiffMul I ∞ G] (D : SmoothCrossedHom Θ) :
    CochainComplex (ModuleCat ℝ) ℕ :=
  D.twistedSmoothRep.cochainComplex

/-- The `k`-th smooth cohomology $\mathcal{H}^k(D) = H^k_{\mathrm{sm}}(G; (\mathfrak{h}, \Theta_D))$
of a smooth crossed homomorphism `D`. -/
abbrev cohomology [ContMDiffMul I ∞ G] (D : SmoothCrossedHom Θ) (k : ℕ) : ModuleCat ℝ :=
  D.twistedSmoothRep.cohomology k

/-- The submodule of smooth `k`-cocycles of `D`. -/
@[expose] def cocycles [ContMDiffMul I ∞ G] (D : SmoothCrossedHom Θ) (k : ℕ) :
    Submodule ℝ (SmoothCochain I G (LeftInvariantDerivation J H) k) :=
  D.twistedSmoothRep.cocycles k

/-- The submodule of smooth `k`-coboundaries of `D`. -/
@[expose] def coboundaries [ContMDiffMul I ∞ G] (D : SmoothCrossedHom Θ) (k : ℕ) :
    Submodule ℝ (SmoothCochain I G (LeftInvariantDerivation J H) k) :=
  D.twistedSmoothRep.coboundaries k

/-- The quotient-class map sending a smooth `k`-cocycle of `D` to its cohomology class in
`D.cohomology k`. -/
def cohomologyMk [ContMDiffMul I ∞ G] (D : SmoothCrossedHom Θ) (k : ℕ) :
    D.cocycles k →ₗ[ℝ] D.cohomology k :=
  D.twistedSmoothRep.cohomologyMk k

/-- Differentiating `D.twistedSmoothRep` at `1` yields the twisted Lie algebra representation
`D.lieCrossedHom.ad`. -/
@[simp]
theorem lieRep_twistedSmoothRep [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (D : SmoothCrossedHom Θ) :
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    D.twistedSmoothRep.lieRep = D.lieCrossedHom.ad := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  apply LieHom.ext
  intro X
  apply LinearMap.ext
  intro u
  rw [SmoothRep.lieRep_apply_eval]
  exact D.twistedRep_differential X u

/-- Canonical Lie module equivalence identifying `D.twistedSmoothRep.LieModuleCarrier` with
`D.lieCrossedHom.TwistedModule`. -/
@[expose] def twistedLieModuleEquiv [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (D : SmoothCrossedHom Θ) :
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    D.twistedSmoothRep.LieModuleCarrier ≃ₗ⁅ℝ,LeftInvariantDerivation I G⁆
      D.lieCrossedHom.TwistedModule :=
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let e : D.twistedSmoothRep.LieModuleCarrier ≃ₗ[ℝ] D.lieCrossedHom.TwistedModule :=
    D.twistedSmoothRep.equiv.trans D.lieCrossedHom.twistedModuleEquiv.symm
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := e.map_smul
    map_lie' := fun {X m} ↦ by
      apply D.lieCrossedHom.twistedModuleEquiv.injective
      rw [LinearEquiv.trans_apply, D.lieCrossedHom.twistedModuleEquiv.apply_symm_apply,
        SmoothRep.equiv_lie, D.lieRep_twistedSmoothRep, LieCrossedHom.ad_apply,
        LieCrossedHom.twistedModule_lie_apply, LinearEquiv.trans_apply,
        D.lieCrossedHom.twistedModuleEquiv.apply_symm_apply] }

@[simp]
theorem twistedLieModuleEquiv_apply [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (D : SmoothCrossedHom Θ) (u : D.twistedSmoothRep.LieModuleCarrier) :
    D.lieCrossedHom.twistedModuleEquiv (D.twistedLieModuleEquiv u) =
      D.twistedSmoothRep.equiv u := by rfl

/-- Canonical isomorphism between the Chevalley–Eilenberg cochain complexes of
`D.twistedSmoothRep.LieModuleCarrier` and `D.lieCrossedHom.TwistedModule`. -/
@[expose] def twistedCEComplexIso [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (D : SmoothCrossedHom Θ) :
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    TauCeti.LieModule.Cohomology.cochainComplex ℝ (LeftInvariantDerivation I G)
        D.twistedSmoothRep.LieModuleCarrier ≅
      TauCeti.LieModule.Cohomology.cochainComplex ℝ (LeftInvariantDerivation I G)
        D.lieCrossedHom.TwistedModule :=
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  lieModuleCochainComplexIso (R := ℝ) (L := LeftInvariantDerivation I G) D.twistedLieModuleEquiv

@[simp]
theorem twistedCEComplexIso_hom_f [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (D : SmoothCrossedHom Θ) (k : ℕ) :
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    ((D.twistedCEComplexIso.hom).f k).hom =
      (D.twistedLieModuleEquiv.toLinearEquiv.alternatingMapCongrRight (ι := Fin k)).toLinearMap :=
  by rfl

/-- Canonical isomorphism between the Lie algebra cohomology groups of
`D.twistedSmoothRep.LieModuleCarrier` and `D.lieCrossedHom.TwistedModule`. -/
@[expose] def twistedCECohomologyIso [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (D : SmoothCrossedHom Θ) (k : ℕ) :
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    TauCeti.LieModule.Cohomology.cohomology ℝ (LeftInvariantDerivation I G)
        D.twistedSmoothRep.LieModuleCarrier k ≅
      TauCeti.LieModule.Cohomology.cohomology ℝ (LeftInvariantDerivation I G)
        D.lieCrossedHom.TwistedModule k :=
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  lieModuleCohomologyIso (R := ℝ) (L := LeftInvariantDerivation I G) D.twistedLieModuleEquiv k

end TwistedSmoothRep

end SmoothCrossedHom

end LieCohomology
