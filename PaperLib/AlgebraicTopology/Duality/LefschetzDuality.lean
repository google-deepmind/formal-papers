module

public import PaperLib.AlgebraicTopology.Duality.RelativeCap
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Disk

import PaperLib.AlgebraicTopology.Cohomology.RelativeCoefficient
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# Poincaré–Lefschetz Duality and Unimodularity Modulo Torsion

Building on the torsion-free quotient equivalences and dual relative singular cap products from
`PaperLib.AlgebraicTopology.Duality.RelativeCap`, this module defines `R`-oriented
Poincaré–Lefschetz duality pairs (`TopPair.IsLefschetzDualityPair`), establishes unimodularity
(`LinearMap.IsPerfPair`) of the induced Poincaré–Lefschetz bilinear pairing modulo torsion over
principal ideal domains, and constructs unconditional positive and negative topological witnesses on
compact disk pairs `(D^{n+1}, S^n)` and the unit interval pair `(I^1, ∂I^1)`.

## Main declarations

* `TopPair.IsLefschetzDualityPair`: predicate characterizing `R`-oriented Poincaré–Lefschetz duality
  pairs of formal dimension `d`, with chosen `TopPair.IsLefschetzDualityPair.fundamentalClass`,
  cap-product `R`-linear equivalences `capRelToAbsEquiv` and `capAbsToRelEquiv`, and torsion-free
  quotient equivalences `capRelToAbsModTorsionEquiv` and `capAbsToRelModTorsionEquiv`.
* `AlgebraicTopology.lefschetzPairingModTorsion`,
  `AlgebraicTopology.lefschetzPairingModTorsionRightEquiv`,
  `AlgebraicTopology.lefschetzPairingModTorsionLeftEquiv`,
  `AlgebraicTopology.lefschetzPairingModTorsionLeftEquivOfPID`,
  `AlgebraicTopology.isPerfPair_lefschetzPairingModTorsion`: module-level Poincaré–Lefschetz
  pairing modulo torsion, explicit right and left adjoint equivalences, and unconditional
  unimodularity (`LinearMap.IsPerfPair`) over principal ideal domains.
* `TopPair.IsLefschetzDualityPair.lefschetzPairingModTorsion`,
  `TopPair.IsLefschetzDualityPair.isPerfPair_lefschetzPairingModTorsion`: topological specialization
  on Poincaré–Lefschetz duality pairs with projective relative homology over a principal ideal
  domain.
* `TauCeti.isLefschetzDualityPair_diskBoundaryPair`,
  `TauCeti.isLefschetzDualityPair_cubeBoundaryPair_one`,
  `TauCeti.isPerfPair_cubeBoundaryPair_one_int`,
  `TauCeti.not_isLefschetzDualityPair_cubeEmptyBoundary`: positive witnesses on `(D^{n+1}, S^n)` and
  `(I^1, ∂I^1)` over every commutative ring, integral unimodularity on `(I^1, ∂I^1)`, and boundary
  omission failure on `(I^1, ∅)` over every nontrivial commutative ring.

## References

* Patrick Orson, Mark Powell, *Mapping class groups of simply connected 4-manifolds with
  boundary*, arXiv:2207.05986 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe w v u

attribute [local instance high] ModuleCat.hasColimitsOfShape

namespace TopPair

section LefschetzPair

variable (R : Type w) [CommRing R]

/-- **Poincaré–Lefschetz duality pairs**: a topological pair `P = (X, A)` is an `R`-oriented
Poincaré–Lefschetz duality pair of formal dimension `d` if there exists a relative fundamental
class `μ ∈ H_d(X, A; R)` such that for all `p + q = d`, both `TopPair.leftSingularCapWith R h P μ`
and `TopPair.rightSingularCapWith R h P μ` are bijective, and for all `k > d`, the four homology and
cohomology modules `H_k(X; R)`, `H_k(X, A; R)`, `H^k(X; R)`, and `H^k(X, A; R)` vanish. -/
def IsLefschetzDualityPair (d : ℕ) (P : TopPair.{w}) : Prop :=
  ∃ μ : P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) d,
    (∀ ⦃p q : ℕ⦄ (h : p + q = d),
      Function.Bijective (leftSingularCapWith R h P μ) ∧
      Function.Bijective (rightSingularCapWith R h P μ)) ∧
    (∀ ⦃k : ℕ⦄, d < k →
      IsZero (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) k).obj
        (𝟙_ (ModuleCat.{w} R))).obj P.fst) ∧
      IsZero (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) k) ∧
      IsZero (P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) k) ∧
      IsZero (P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) k))

/-- Unfolding characterization of `TopPair.IsLefschetzDualityPair`. -/
@[grind =]
lemma isLefschetzDualityPair_iff (d : ℕ) (P : TopPair.{w}) :
    IsLefschetzDualityPair R d P ↔
      ∃ μ : P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) d,
        (∀ ⦃p q : ℕ⦄ (h : p + q = d),
          Function.Bijective (leftSingularCapWith R h P μ) ∧
          Function.Bijective (rightSingularCapWith R h P μ)) ∧
        (∀ ⦃k : ℕ⦄, d < k →
          IsZero (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) k).obj
            (𝟙_ (ModuleCat.{w} R))).obj P.fst) ∧
          IsZero (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) k) ∧
          IsZero (P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) k) ∧
          IsZero (P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) k)) :=
  Iff.rfl

namespace IsLefschetzDualityPair

variable {R} {d : ℕ} {P : TopPair.{w}}

/-- Chosen relative fundamental class `μ ∈ H_d(X, A; R)` of an `R`-oriented Poincaré–Lefschetz
duality pair. -/
def fundamentalClass (hP : IsLefschetzDualityPair R d P) :
    P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) d :=
  hP.choose

/-- Left relative cap product with the chosen fundamental class is bijective in complementary
degrees `p + q = d`. -/
lemma bijective_leftSingularCapWith (hP : IsLefschetzDualityPair R d P) {p q : ℕ}
    (h : p + q = d) :
    Function.Bijective (leftSingularCapWith R h P hP.fundamentalClass) :=
  (hP.choose_spec.1 h).1

/-- Right relative cap product with the chosen fundamental class is bijective in complementary
degrees `p + q = d`. -/
lemma bijective_rightSingularCapWith (hP : IsLefschetzDualityPair R d P) {p q : ℕ}
    (h : p + q = d) :
    Function.Bijective (rightSingularCapWith R h P hP.fundamentalClass) :=
  (hP.choose_spec.1 h).2

/-- Absolute singular homology `H_k(X; R)` vanishes above the formal dimension `d`. -/
lemma isZero_absHomology_of_gt (hP : IsLefschetzDualityPair R d P) {k : ℕ} (hk : d < k) :
    IsZero (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) k).obj
      (𝟙_ (ModuleCat.{w} R))).obj P.fst) :=
  (hP.choose_spec.2 hk).1

/-- Relative singular homology `H_k(X, A; R)` vanishes above the formal dimension `d`. -/
lemma isZero_relHomology_of_gt (hP : IsLefschetzDualityPair R d P) {k : ℕ} (hk : d < k) :
    IsZero (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) k) :=
  (hP.choose_spec.2 hk).2.1

/-- Absolute singular cohomology `H^k(X; R)` vanishes above the formal dimension `d`. -/
lemma isZero_absCohomology_of_gt (hP : IsLefschetzDualityPair R d P) {k : ℕ} (hk : d < k) :
    IsZero (P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) k) :=
  (hP.choose_spec.2 hk).2.2.1

/-- Relative singular cohomology `H^k(X, A; R)` vanishes above the formal dimension `d`. -/
lemma isZero_relCohomology_of_gt (hP : IsLefschetzDualityPair R d P) {k : ℕ} (hk : d < k) :
    IsZero (P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) k) :=
  (hP.choose_spec.2 hk).2.2.2

/-- Bundled left relative cap-product `R`-linear isomorphism `H^p(X, A; R) ≃ₗ[R] H_q(X; R)` for
`p + q = d`. -/
def capRelToAbsEquiv (hP : IsLefschetzDualityPair R d P) {p q : ℕ} (h : p + q = d) :
    P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p ≃ₗ[R]
      (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) q).obj
        (𝟙_ (ModuleCat.{w} R))).obj P.fst) :=
  LinearEquiv.ofBijective (leftSingularCapWith R h P hP.fundamentalClass)
    (hP.bijective_leftSingularCapWith h)

/-- Evaluating `capRelToAbsEquiv` applies the left relative cap product with the chosen
fundamental class. -/
@[simp, grind =]
lemma capRelToAbsEquiv_apply (hP : IsLefschetzDualityPair R d P) {p q : ℕ} (h : p + q = d)
    (α : P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p) :
    hP.capRelToAbsEquiv h α = leftSingularCapWith R h P hP.fundamentalClass α :=
  rfl

/-- Bundled right relative cap-product `R`-linear isomorphism `H^p(X; R) ≃ₗ[R] H_q(X, A; R)` for
`p + q = d`. -/
def capAbsToRelEquiv (hP : IsLefschetzDualityPair R d P) {p q : ℕ} (h : p + q = d) :
    P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p ≃ₗ[R]
      P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) q :=
  LinearEquiv.ofBijective (rightSingularCapWith R h P hP.fundamentalClass)
    (hP.bijective_rightSingularCapWith h)

/-- Evaluating `capAbsToRelEquiv` applies the right relative cap product with the chosen
fundamental class. -/
@[simp, grind =]
lemma capAbsToRelEquiv_apply (hP : IsLefschetzDualityPair R d P) {p q : ℕ} (h : p + q = d)
    (α : P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p) :
    hP.capAbsToRelEquiv h α = rightSingularCapWith R h P hP.fundamentalClass α :=
  rfl

/-- Induced `R`-linear isomorphism on torsion-free quotients
`H^p(X, A; R) ⧸ tors_R ≃ₗ[R] H_q(X; R) ⧸ tors_R` for `p + q = d`. -/
def capRelToAbsModTorsionEquiv (hP : IsLefschetzDualityPair R d P) {p q : ℕ} (h : p + q = d) :
    (P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p ⧸
      Submodule.torsion R
        (P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p)) ≃ₗ[R]
    ((((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) q).obj
        (𝟙_ (ModuleCat.{w} R))).obj P.fst) ⧸
      Submodule.torsion R
        (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) q).obj
          (𝟙_ (ModuleCat.{w} R))).obj P.fst)) :=
  (hP.capRelToAbsEquiv h).quotientTorsion

/-- On a quotient class `[α]`, `capRelToAbsModTorsionEquiv` returns the class of the left relative
cap product with the chosen fundamental class. -/
@[simp, grind =]
lemma capRelToAbsModTorsionEquiv_mk (hP : IsLefschetzDualityPair R d P) {p q : ℕ}
    (h : p + q = d)
    (α : P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p) :
    hP.capRelToAbsModTorsionEquiv h (Submodule.Quotient.mk α) =
      Submodule.Quotient.mk (leftSingularCapWith R h P hP.fundamentalClass α) :=
  rfl

/-- Induced `R`-linear isomorphism on torsion-free quotients
`H^p(X; R) ⧸ tors_R ≃ₗ[R] H_q(X, A; R) ⧸ tors_R` for `p + q = d`. -/
def capAbsToRelModTorsionEquiv (hP : IsLefschetzDualityPair R d P) {p q : ℕ} (h : p + q = d) :
    (P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p ⧸
      Submodule.torsion R
        (P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p)) ≃ₗ[R]
    (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) q ⧸
      Submodule.torsion R
        (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) q)) :=
  (hP.capAbsToRelEquiv h).quotientTorsion

/-- On a quotient class `[α]`, `capAbsToRelModTorsionEquiv` returns the class of the right
relative cap product with the chosen fundamental class. -/
@[simp, grind =]
lemma capAbsToRelModTorsionEquiv_mk (hP : IsLefschetzDualityPair R d P) {p q : ℕ}
    (h : p + q = d)
    (α : P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p) :
    hP.capAbsToRelModTorsionEquiv h (Submodule.Quotient.mk α) =
      Submodule.Quotient.mk (rightSingularCapWith R h P hP.fundamentalClass α) :=
  rfl

/-- Transport of `TopPair.IsLefschetzDualityPair` along an isomorphism `e : P ≅ P'` in `TopPair`. -/
theorem of_iso {P' : TopPair.{w}} (e : P ≅ P') (hP : IsLefschetzDualityPair R d P) :
    IsLefschetzDualityPair R d P' := by
  let isoFst : P.fst ≅ P'.fst :=
    { hom := TopPair.Hom.fst e.hom
      inv := TopPair.Hom.fst e.inv
      hom_inv_id := by rw [← TopPair.Hom.fst_comp, e.hom_inv_id, TopPair.Hom.fst_id]
      inv_hom_id := by rw [← TopPair.Hom.fst_comp, e.inv_hom_id, TopPair.Hom.fst_id] }
  refine ⟨TopPair.singularHomologyMap e.hom (𝟙_ (ModuleCat.{w} R)) d hP.fundamentalClass,
    ⟨fun p q h ↦ ⟨?_, ?_⟩, fun k hk ↦ ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · let isoAbsHom :
        ((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) q).obj
            (𝟙_ (ModuleCat.{w} R))).obj P.fst ≅
          ((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) q).obj
            (𝟙_ (ModuleCat.{w} R))).obj P'.fst :=
      ((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) q).obj
        (𝟙_ (ModuleCat.{w} R))).mapIso isoFst
    let isoRelCoh :
        P'.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p ≅
          P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p :=
      { hom := TopPair.singularCohomologyMap e.hom p
        inv := TopPair.singularCohomologyMap e.inv p
        hom_inv_id := by
          rw [← TopPair.singularCohomologyMap_comp, e.inv_hom_id,
            TopPair.singularCohomologyMap_id]
        inv_hom_id := by
          rw [← TopPair.singularCohomologyMap_comp, e.hom_inv_id,
            TopPair.singularCohomologyMap_id] }
    have hcomp : leftSingularCapWith R h P'
        (TopPair.singularHomologyMap e.hom (𝟙_ (ModuleCat.{w} R)) d hP.fundamentalClass) =
      isoAbsHom.toLinearEquiv.toLinearMap.comp
        ((leftSingularCapWith R h P hP.fundamentalClass).comp
          isoRelCoh.toLinearEquiv.toLinearMap) := by
      ext α
      exact (ConcreteCategory.congr_hom
        (TopPair.singularCap_naturality e.hom R (λ_ (𝟙_ (ModuleCat.{w} R))).inv
          (λ_ (𝟙_ (ModuleCat.{w} R))).hom p q d h α) hP.fundamentalClass).symm
    rw [hcomp]
    exact isoAbsHom.toLinearEquiv.bijective.comp
      ((hP.bijective_leftSingularCapWith h).comp isoRelCoh.toLinearEquiv.bijective)
  · let isoRelHom :
        P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) q ≅
          P'.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) q :=
      { hom := TopPair.singularHomologyMap e.hom (𝟙_ (ModuleCat.{w} R)) q
        inv := TopPair.singularHomologyMap e.inv (𝟙_ (ModuleCat.{w} R)) q
        hom_inv_id := by
          rw [← TopPair.singularHomologyMap_comp, e.hom_inv_id, TopPair.singularHomologyMap_id]
        inv_hom_id := by
          rw [← TopPair.singularHomologyMap_comp, e.inv_hom_id, TopPair.singularHomologyMap_id] }
    let isoAbsCoh :
        P'.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p ≅
          P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p :=
      { hom := TopCat.singularCohomologyMap (TopPair.Hom.fst e.hom) p
        inv := TopCat.singularCohomologyMap (TopPair.Hom.fst e.inv) p
        hom_inv_id := by
          rw [← TopCat.singularCohomologyMap_comp, ← TopPair.Hom.fst_comp, e.inv_hom_id,
            TopPair.Hom.fst_id, TopCat.singularCohomologyMap_id]
        inv_hom_id := by
          rw [← TopCat.singularCohomologyMap_comp, ← TopPair.Hom.fst_comp, e.hom_inv_id,
            TopPair.Hom.fst_id, TopCat.singularCohomologyMap_id] }
    have hcomp : rightSingularCapWith R h P'
        (TopPair.singularHomologyMap e.hom (𝟙_ (ModuleCat.{w} R)) d hP.fundamentalClass) =
      isoRelHom.toLinearEquiv.toLinearMap.comp
        ((rightSingularCapWith R h P hP.fundamentalClass).comp
          isoAbsCoh.toLinearEquiv.toLinearMap) := by
      ext α
      exact (ConcreteCategory.congr_hom
        (TopPair.rightSingularCap_naturality e.hom R (λ_ (𝟙_ (ModuleCat.{w} R))).inv p q d h α)
        hP.fundamentalClass).symm
    rw [hcomp]
    exact isoRelHom.toLinearEquiv.bijective.comp
      ((hP.bijective_rightSingularCapWith h).comp isoAbsCoh.toLinearEquiv.bijective)
  · exact (hP.isZero_absHomology_of_gt hk).of_iso
      (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) k).obj
        (𝟙_ (ModuleCat.{w} R))).mapIso isoFst).symm
  · have hIso :
        P'.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) k ≅
          P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) k :=
      { hom := TopPair.singularHomologyMap e.inv (𝟙_ (ModuleCat.{w} R)) k
        inv := TopPair.singularHomologyMap e.hom (𝟙_ (ModuleCat.{w} R)) k
        hom_inv_id := by
          rw [← TopPair.singularHomologyMap_comp, e.inv_hom_id, TopPair.singularHomologyMap_id]
        inv_hom_id := by
          rw [← TopPair.singularHomologyMap_comp, e.hom_inv_id, TopPair.singularHomologyMap_id] }
    exact (hP.isZero_relHomology_of_gt hk).of_iso hIso
  · have hIso : P'.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) k ≅
        P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) k :=
      { hom := TopCat.singularCohomologyMap (TopPair.Hom.fst e.hom) k
        inv := TopCat.singularCohomologyMap (TopPair.Hom.fst e.inv) k
        hom_inv_id := by
          rw [← TopCat.singularCohomologyMap_comp, ← TopPair.Hom.fst_comp, e.inv_hom_id,
            TopPair.Hom.fst_id, TopCat.singularCohomologyMap_id]
        inv_hom_id := by
          rw [← TopCat.singularCohomologyMap_comp, ← TopPair.Hom.fst_comp, e.hom_inv_id,
            TopPair.Hom.fst_id, TopCat.singularCohomologyMap_id] }
    exact (hP.isZero_absCohomology_of_gt hk).of_iso hIso
  · have hIso : P'.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) k ≅
        P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) k :=
      { hom := TopPair.singularCohomologyMap e.hom k
        inv := TopPair.singularCohomologyMap e.inv k
        hom_inv_id := by
          rw [← TopPair.singularCohomologyMap_comp, e.inv_hom_id,
            TopPair.singularCohomologyMap_id]
        inv_hom_id := by
          rw [← TopPair.singularCohomologyMap_comp, e.hom_inv_id,
            TopPair.singularCohomologyMap_id] }
    exact (hP.isZero_relCohomology_of_gt hk).of_iso hIso

end IsLefschetzDualityPair

end LefschetzPair

end TopPair

/-! ### Unimodularity of the Poincaré–Lefschetz pairing modulo torsion -/

namespace AlgebraicTopology

section ModuleLevel

variable {R CAbs CRel HRelHom : Type*} [CommRing R]
  [AddCommGroup CAbs] [Module R CAbs]
  [AddCommGroup CRel] [Module R CRel]
  [AddCommGroup HRelHom] [Module R HRelHom]

/-- **Module-level Poincaré–Lefschetz bilinear pairing modulo torsion**: given a cap-type `R`-linear
isomorphism `L : CAbs ≃ₗ[R] HRelHom` and a universal-coefficient evaluation isomorphism modulo
torsion `evRel : (CRel ⧸ tors_R) ≃ₗ[R] Module.Dual R (HRelHom ⧸ tors_R)`, pairs `x ∈ CAbs ⧸ tors_R`
and `y ∈ CRel ⧸ tors_R` via `(evRel y) (L.quotientTorsion x)`. -/
def lefschetzPairingModTorsion (L : CAbs ≃ₗ[R] HRelHom)
    (evRel : (CRel ⧸ Submodule.torsion R CRel) ≃ₗ[R]
      Module.Dual R (HRelHom ⧸ Submodule.torsion R HRelHom)) :
    (CAbs ⧸ Submodule.torsion R CAbs) →ₗ[R]
      (CRel ⧸ Submodule.torsion R CRel) →ₗ[R] R :=
  (evRel.toLinearMap.compl₂ L.quotientTorsion.toLinearMap).flip

/-- Definitional unfolding of `AlgebraicTopology.lefschetzPairingModTorsion`. -/
lemma lefschetzPairingModTorsion_def (L : CAbs ≃ₗ[R] HRelHom)
    (evRel : (CRel ⧸ Submodule.torsion R CRel) ≃ₗ[R]
      Module.Dual R (HRelHom ⧸ Submodule.torsion R HRelHom)) :
    lefschetzPairingModTorsion L evRel =
      (evRel.toLinearMap.compl₂ L.quotientTorsion.toLinearMap).flip :=
  rfl

/-- Evaluating `lefschetzPairingModTorsion L evRel` at `x` and `y` yields
`evRel y (L.quotientTorsion x)`. -/
@[simp, grind =]
lemma lefschetzPairingModTorsion_apply (L : CAbs ≃ₗ[R] HRelHom)
    (evRel : (CRel ⧸ Submodule.torsion R CRel) ≃ₗ[R]
      Module.Dual R (HRelHom ⧸ Submodule.torsion R HRelHom))
    (x : CAbs ⧸ Submodule.torsion R CAbs) (y : CRel ⧸ Submodule.torsion R CRel) :
    lefschetzPairingModTorsion L evRel x y = evRel y (L.quotientTorsion x) :=
  rfl

/-- Unconditional `R`-linear equivalence induced by the right adjoint `y ↦ P(-, y)` of
`AlgebraicTopology.lefschetzPairingModTorsion`, with explicit inverse
`φ ↦ evRel⁻¹ (φ ∘ L_tf⁻¹)`. -/
def lefschetzPairingModTorsionRightEquiv (L : CAbs ≃ₗ[R] HRelHom)
    (evRel : (CRel ⧸ Submodule.torsion R CRel) ≃ₗ[R]
      Module.Dual R (HRelHom ⧸ Submodule.torsion R HRelHom)) :
    (CRel ⧸ Submodule.torsion R CRel) ≃ₗ[R]
      Module.Dual R (CAbs ⧸ Submodule.torsion R CAbs) where
  toFun y := (lefschetzPairingModTorsion L evRel).flip y
  invFun φ := evRel.symm (φ.comp L.quotientTorsion.symm.toLinearMap)
  left_inv y := by
    apply evRel.injective
    rw [evRel.apply_symm_apply]
    ext z
    simp [lefschetzPairingModTorsion_apply]
  right_inv φ := by
    ext x
    simp [lefschetzPairingModTorsion_apply]
  map_add' y₁ y₂ := by simp
  map_smul' r y := by simp

/-- Forward evaluation of `lefschetzPairingModTorsionRightEquiv` as the right adjoint linear
functional `(lefschetzPairingModTorsion L evRel).flip y`. -/
@[simp, grind =]
lemma lefschetzPairingModTorsionRightEquiv_apply (L : CAbs ≃ₗ[R] HRelHom)
    (evRel : (CRel ⧸ Submodule.torsion R CRel) ≃ₗ[R]
      Module.Dual R (HRelHom ⧸ Submodule.torsion R HRelHom))
    (y : CRel ⧸ Submodule.torsion R CRel) :
    lefschetzPairingModTorsionRightEquiv L evRel y =
      (lefschetzPairingModTorsion L evRel).flip y :=
  rfl

/-- Inverse evaluation of `lefschetzPairingModTorsionRightEquiv` via `evRel.symm` and
precomposition with `L.quotientTorsion.symm`. -/
@[simp, grind =]
lemma lefschetzPairingModTorsionRightEquiv_symm_apply (L : CAbs ≃ₗ[R] HRelHom)
    (evRel : (CRel ⧸ Submodule.torsion R CRel) ≃ₗ[R]
      Module.Dual R (HRelHom ⧸ Submodule.torsion R HRelHom))
    (φ : Module.Dual R (CAbs ⧸ Submodule.torsion R CAbs)) :
    (lefschetzPairingModTorsionRightEquiv L evRel).symm φ =
      evRel.symm (φ.comp L.quotientTorsion.symm.toLinearMap) :=
  rfl

/-- `R`-linear equivalence induced by the left adjoint `x ↦ P(x, -)` of
`AlgebraicTopology.lefschetzPairingModTorsion` whenever the torsion-free quotient
`HRelHom ⧸ Submodule.torsion R HRelHom` is reflexive (`Module.IsReflexive`). -/
def lefschetzPairingModTorsionLeftEquiv (L : CAbs ≃ₗ[R] HRelHom)
    (evRel : (CRel ⧸ Submodule.torsion R CRel) ≃ₗ[R]
      Module.Dual R (HRelHom ⧸ Submodule.torsion R HRelHom))
    [Module.IsReflexive R (HRelHom ⧸ Submodule.torsion R HRelHom)] :
    (CAbs ⧸ Submodule.torsion R CAbs) ≃ₗ[R]
      Module.Dual R (CRel ⧸ Submodule.torsion R CRel) where
  toFun x := lefschetzPairingModTorsion L evRel x
  invFun ψ := L.quotientTorsion.symm
    ((Module.evalEquiv R (HRelHom ⧸ Submodule.torsion R HRelHom)).symm
      (ψ.comp evRel.symm.toLinearMap))
  left_inv x := by
    apply L.quotientTorsion.injective
    apply (Module.evalEquiv R (HRelHom ⧸ Submodule.torsion R HRelHom)).injective
    rw [L.quotientTorsion.apply_symm_apply, LinearEquiv.apply_symm_apply]
    ext f
    simp [lefschetzPairingModTorsion_apply]
  right_inv ψ := by
    apply LinearMap.ext
    intro y
    have key := LinearMap.congr_fun
      ((Module.evalEquiv R (HRelHom ⧸ Submodule.torsion R HRelHom)).apply_symm_apply
        (ψ.comp evRel.symm.toLinearMap))
      (evRel y)
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at key
    simp [lefschetzPairingModTorsion_apply, key]
  map_add' x₁ x₂ := by simp
  map_smul' r x := by simp

/-- Forward evaluation of `lefschetzPairingModTorsionLeftEquiv` as the left adjoint linear
functional `lefschetzPairingModTorsion L evRel x`. -/
@[simp, grind =]
lemma lefschetzPairingModTorsionLeftEquiv_apply (L : CAbs ≃ₗ[R] HRelHom)
    (evRel : (CRel ⧸ Submodule.torsion R CRel) ≃ₗ[R]
      Module.Dual R (HRelHom ⧸ Submodule.torsion R HRelHom))
    [Module.IsReflexive R (HRelHom ⧸ Submodule.torsion R HRelHom)]
    (x : CAbs ⧸ Submodule.torsion R CAbs) :
    lefschetzPairingModTorsionLeftEquiv L evRel x =
      lefschetzPairingModTorsion L evRel x :=
  rfl

/-- Inverse evaluation of `lefschetzPairingModTorsionLeftEquiv` via reflexivity of the
torsion-free quotient of `HRelHom`. -/
@[simp, grind =]
lemma lefschetzPairingModTorsionLeftEquiv_symm_apply (L : CAbs ≃ₗ[R] HRelHom)
    (evRel : (CRel ⧸ Submodule.torsion R CRel) ≃ₗ[R]
      Module.Dual R (HRelHom ⧸ Submodule.torsion R HRelHom))
    [Module.IsReflexive R (HRelHom ⧸ Submodule.torsion R HRelHom)]
    (ψ : Module.Dual R (CRel ⧸ Submodule.torsion R CRel)) :
    (lefschetzPairingModTorsionLeftEquiv L evRel).symm ψ =
      L.quotientTorsion.symm
        ((Module.evalEquiv R (HRelHom ⧸ Submodule.torsion R HRelHom)).symm
          (ψ.comp evRel.symm.toLinearMap)) :=
  rfl

/-- Over a principal ideal domain `R`, the torsion-free quotient of a finitely generated `R`-module
is free of finite rank and hence reflexive. -/
lemma isReflexive_quotientTorsion_of_pid [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Finite R HRelHom] :
    Module.IsReflexive R (HRelHom ⧸ Submodule.torsion R HRelHom) := by
  have : Module.Finite R (HRelHom ⧸ Submodule.torsion R HRelHom) :=
    Module.Finite.of_surjective (Submodule.torsion R HRelHom).mkQ
      (Submodule.Quotient.mk_surjective _)
  infer_instance

/-- Over a principal ideal domain `R`, if `HRelHom` is finitely generated, then
`HRelHom ⧸ Submodule.torsion R HRelHom` is free of finite rank and hence reflexive, making the left
adjoint `x ↦ P(x, -)` an `R`-linear equivalence. -/
def lefschetzPairingModTorsionLeftEquivOfPID [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Finite R HRelHom] (L : CAbs ≃ₗ[R] HRelHom)
    (evRel : (CRel ⧸ Submodule.torsion R CRel) ≃ₗ[R]
      Module.Dual R (HRelHom ⧸ Submodule.torsion R HRelHom)) :
    (CAbs ⧸ Submodule.torsion R CAbs) ≃ₗ[R]
      Module.Dual R (CRel ⧸ Submodule.torsion R CRel) :=
  have := isReflexive_quotientTorsion_of_pid (R := R) (HRelHom := HRelHom)
  lefschetzPairingModTorsionLeftEquiv L evRel

/-- Forward evaluation of `lefschetzPairingModTorsionLeftEquivOfPID` as the left adjoint linear
functional `lefschetzPairingModTorsion L evRel x`. -/
@[simp, grind =]
lemma lefschetzPairingModTorsionLeftEquivOfPID_apply [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Finite R HRelHom] (L : CAbs ≃ₗ[R] HRelHom)
    (evRel : (CRel ⧸ Submodule.torsion R CRel) ≃ₗ[R]
      Module.Dual R (HRelHom ⧸ Submodule.torsion R HRelHom))
    (x : CAbs ⧸ Submodule.torsion R CAbs) :
    lefschetzPairingModTorsionLeftEquivOfPID L evRel x =
      lefschetzPairingModTorsion L evRel x :=
  rfl

/-- **Unconditional unimodularity of the Poincaré–Lefschetz pairing modulo torsion over a PID**:
over any principal ideal domain `R`, if `HRelHom` is finitely generated over `R`, then
`AlgebraicTopology.lefschetzPairingModTorsion L evRel` is a perfect bilinear pairing
(`LinearMap.IsPerfPair`). -/
theorem isPerfPair_lefschetzPairingModTorsion [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Finite R HRelHom] (L : CAbs ≃ₗ[R] HRelHom)
    (evRel : (CRel ⧸ Submodule.torsion R CRel) ≃ₗ[R]
      Module.Dual R (HRelHom ⧸ Submodule.torsion R HRelHom)) :
    (lefschetzPairingModTorsion L evRel).IsPerfPair where
  bijective_left := (lefschetzPairingModTorsionLeftEquivOfPID L evRel).bijective
  bijective_right := (lefschetzPairingModTorsionRightEquiv L evRel).bijective

end ModuleLevel

end AlgebraicTopology

namespace TopPair.IsLefschetzDualityPair

section TopologicalUnimodularity

variable {R : Type w} [CommRing R] [IsDomain R] {d : ℕ} {P : TopPair.{w}}

/-- Canonical universal-coefficient evaluation equivalence modulo torsion
`H^q(X, A; R) ⧸ tors_R ≃ₗ[R] Module.Dual R (H_q(X, A; R) ⧸ tors_R)` when the relative homology
modules `H_m(X, A; R)` of `P` are projective over an integral domain `R`. -/
def relCohomologyModTorsionDualEquiv
    [∀ m, Projective (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) m)]
    (q : ℕ) :
    (P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) q ⧸
      Submodule.torsion R
        (P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) q)) ≃ₗ[R]
    Module.Dual R
      (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) q ⧸
        Submodule.torsion R
          (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) q)) :=
  have : Module.Projective R (𝟙_ (ModuleCat.{w} R)) :=
    inferInstanceAs (Module.Projective R R)
  let krEquiv :
      P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) q ≃ₗ[R]
        Module.Dual R (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) q) :=
    (P.singularKroneckerEquivOfProjectiveHomology
      (𝟙_ (ModuleCat.{w} R)) (𝟙_ (ModuleCat.{w} R)) q).trans ModuleCat.homLinearEquiv
  let dualTorsEq : Submodule.torsion R
      (Module.Dual R (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) q)) = ⊥ :=
    (Submodule.isTorsionFree_iff_torsion_eq_bot (R := R)).mp inferInstance
  (krEquiv.quotientTorsion.trans (Submodule.quotEquivOfEqBot _ dualTorsEq)).trans
    (Submodule.quotientTorsionLinearMapEquiv R
      (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) q) R).symm

/-- On quotient classes `[β]` and `[z]`, `relCohomologyModTorsionDualEquiv` evaluates to the
relative singular Kronecker pairing `P.singularKronecker R q β z`. -/
@[simp, grind =]
lemma relCohomologyModTorsionDualEquiv_mk
    [∀ m, Projective (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) m)]
    (q : ℕ)
    (β : P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) q)
    (z : P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) q) :
    relCohomologyModTorsionDualEquiv (P := P) q (Submodule.Quotient.mk β)
        (Submodule.Quotient.mk z) =
      P.singularKronecker R q β z := by
  simp only [relCohomologyModTorsionDualEquiv, LinearEquiv.trans_apply,
    LinearEquiv.quotientTorsion_mk, Submodule.quotEquivOfEqBot_apply_mk,
    Submodule.quotientTorsionLinearMapEquiv_symm_apply_mk,
    TopPair.singularKroneckerEquivOfProjectiveHomology_apply]
  rw [ModuleCat.homLinearEquiv_apply]
  rfl

/-- **Topological Poincaré–Lefschetz pairing modulo torsion** between `H^p(X; R) ⧸ tors_R` and
`H^q(X, A; R) ⧸ tors_R` (`p + q = d`) on an `R`-oriented Poincaré–Lefschetz duality pair whose
relative homology is projective in every degree. -/
def lefschetzPairingModTorsion (hP : IsLefschetzDualityPair R d P)
    [∀ m, Projective (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) m)]
    {p q : ℕ} (h : p + q = d) :
    (P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p ⧸
      Submodule.torsion R
        (P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p)) →ₗ[R]
    (P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) q ⧸
      Submodule.torsion R
        (P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) q)) →ₗ[R] R :=
  AlgebraicTopology.lefschetzPairingModTorsion (hP.capAbsToRelEquiv h)
    (relCohomologyModTorsionDualEquiv (P := P) q)

/-- On quotient classes `[α]` and `[β]`, `TopPair.IsLefschetzDualityPair.lefschetzPairingModTorsion`
equals the relative Kronecker pairing `⟨α ⌣_rel β, μ⟩_rel = ⟨β, α ⌢_R μ⟩_rel`. -/
@[simp, grind =]
lemma lefschetzPairingModTorsion_mk (hP : IsLefschetzDualityPair R d P)
    [∀ m, Projective (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) m)]
    {p q : ℕ} (h : p + q = d)
    (α : P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p)
    (β : P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) q) :
    hP.lefschetzPairingModTorsion h (Submodule.Quotient.mk α) (Submodule.Quotient.mk β) =
      P.singularKronecker R d
        (P.singularCup R (λ_ (𝟙_ (ModuleCat.{w} R))).inv
          (λ_ (𝟙_ (ModuleCat.{w} R))).hom p q d h α β) hP.fundamentalClass := by
  rw [lefschetzPairingModTorsion, AlgebraicTopology.lefschetzPairingModTorsion_apply,
    LinearEquiv.quotientTorsion_mk, capAbsToRelEquiv_apply, relCohomologyModTorsionDualEquiv_mk]
  exact TopPair.singularKronecker_rightSingularCapWith R h P hP.fundamentalClass α β

/-- **Perfection of the topological Poincaré–Lefschetz pairing modulo torsion**: over a principal
ideal domain `R`, if `P = (X, A)` is an `R`-oriented Poincaré–Lefschetz duality pair of formal
dimension `d` whose relative homology modules are projective in every degree and finitely generated
in degree `q` (`p + q = d`), then `hP.lefschetzPairingModTorsion h` is a perfect pairing. -/
theorem isPerfPair_lefschetzPairingModTorsion [IsPrincipalIdealRing R]
    (hP : IsLefschetzDualityPair R d P)
    [∀ m, Projective (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) m)]
    {p q : ℕ} (h : p + q = d)
    [Module.Finite R (P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) q)] :
    LinearMap.IsPerfPair (hP.lefschetzPairingModTorsion h) :=
  AlgebraicTopology.isPerfPair_lefschetzPairingModTorsion (hP.capAbsToRelEquiv h)
    (relCohomologyModTorsionDualEquiv (P := P) q)

end TopologicalUnimodularity

end TopPair.IsLefschetzDualityPair

/-! ### Topological witnesses: compact disks `(D^{n+1}, S^n)`, `(I^1, ∂I^1)`, and `(I^1, ∅)` -/

namespace TauCeti

section Helpers

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]

/-- Evaluating the degree-zero constant cocycle with value `e : R ⟶ M` via the singular Kronecker
map recovers the singular augmentation `X.singularHomology₀ε R` followed by `e`. -/
private lemma singularKronecker_zero_constSingularCocycle (X : TopCat.{w}) (k : Type*) [Ring k]
    [Linear k C] {R M : C} (e : R ⟶ M) :
    X.singularKronecker k 0
        ((X.singularCochainComplex R k M).homologyπ 0 (X.constSingularCocycle k e)) =
      X.singularHomology₀ε R ≫ e := by
  apply SSet.homology₀_hom_ext
  intro x
  have hL : SSet.ιHomology₀ R x ≫
      X.singularKronecker k 0
        ((X.singularCochainComplex R k M).homologyπ 0 (X.constSingularCocycle k e)) = e := by
    refine (congrArg (· ≫ _) (SSet.ιHomology₀_def R x)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (TopCat.singularKronecker_homologyπ X k 0
      (X.constSingularCocycle k e))).trans ?_
    let c₀ : ((TopCat.toSSet.obj X).chainComplex R).X 0 ⟶ M :=
      (X.singularCochainComplex R k M).iCycles 0 (X.constSingularCocycle k e)
    have hc₀ : c₀ = (TopCat.toSSet.obj X).constCochain e :=
      TopCat.iCycles_constSingularCocycle X k e
    exact ((Category.assoc _ _ c₀).symm.trans
      (congrArg (· ≫ c₀) (HomologicalComplex.liftCycles_i _ _ 0 _ _))).trans
      ((congrArg (_ ≫ ·) hc₀).trans (SSet.ιChainComplex_constCochain _ e x))
  have hR : SSet.ιHomology₀ R x ≫ X.singularHomology₀ε R ≫ e = e :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ e) (SSet.ιHomology₀_homology₀ε R x)).trans (Category.id_comp e))
  exact hL.trans hR.symm

end Helpers

section DiskAndCubeWitnesses

variable (R : Type w) [CommRing R]

/-- On a path-connected space `X`, evaluating degree-zero cohomology on a point identifies
`H^0(X; R)` `R`-linearly with `R`. -/
private def pathConnectedCohomologyZeroEquiv (X : TopCat.{w}) [PathConnectedSpace X] :
    X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) 0 ≃ₗ[R] R :=
  have : IsIso (X.singularHomology₀ε (𝟙_ (ModuleCat.{w} R))) := inferInstance
  (LinearEquiv.ofBijective
    (X.singularKronecker (R := 𝟙_ (ModuleCat.{w} R)) (M := 𝟙_ (ModuleCat.{w} R)) R 0)
    (X.singularKronecker_bijective_zero R)).trans
    ((CategoryTheory.Linear.homCongr R
      (asIso (X.singularHomology₀ε (𝟙_ (ModuleCat.{w} R))))
      (Iso.refl (𝟙_ (ModuleCat.{w} R)))).trans
      (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R R R)))

private lemma pathConnectedCohomologyZeroEquiv_constSingularCocycle
    (X : TopCat.{w}) [PathConnectedSpace X] :
    pathConnectedCohomologyZeroEquiv R X
      ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R))).homologyπ 0
        (X.constSingularCocycle R (𝟙 (𝟙_ (ModuleCat.{w} R))))) = (1 : R) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have : IsIso (X.singularHomology₀ε (𝟙_ (ModuleCat.{w} R))) := inferInstance
  simp only [pathConnectedCohomologyZeroEquiv, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply, CategoryTheory.Linear.homCongr_apply, Iso.refl_hom,
    Category.comp_id]
  have hinv : inv (X.singularHomology₀ε (𝟙_ (ModuleCat.{w} R))) =
      TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{w} R)) x₀ :=
    IsIso.inv_eq_of_inv_hom_id (TauCeti.singularHomology₀Section_singularHomology₀ε _ x₀)
  rw [asIso_inv, hinv, singularKronecker_zero_constSingularCocycle, Category.comp_id,
    TauCeti.singularHomology₀Section_singularHomology₀ε]
  rfl

/-- Relative singular homology of `(D^n, S^{n-1})` with coefficients in `R` is finitely generated
in every degree `m`. -/
instance finite_singularHomology_diskBoundaryPair (n m : ℕ) :
    Module.Finite R ((TauCeti.diskBoundaryPair.{w} n).singularHomology
      (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) m) := by
  by_cases hmn : m = n
  · subst hmn
    have : Module.Finite R (𝟙_ (ModuleCat.{w} R)) := inferInstanceAs (Module.Finite R R)
    exact Module.Finite.equiv
      (TauCeti.singularHomologyDiskBoundaryPairIso (C := ModuleCat.{w} R)
        (𝟙_ (ModuleCat.{w} R)) m).symm.toLinearEquiv
  · have : Subsingleton ((TauCeti.diskBoundaryPair.{w} n).singularHomology
        (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) m) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (TauCeti.isZero_singularHomology_diskBoundaryPair_of_ne (C := ModuleCat.{w} R)
          (𝟙_ (ModuleCat.{w} R)) hmn)
    infer_instance

private def diskCubeRelHomologyIso (n m : ℕ) :
    (TauCeti.diskBoundaryPair.{w} n).singularHomology
        (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) m ≅
      (TauCeti.cubeBoundaryPair.{w} n).singularHomology
        (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) m where
  hom := TopPair.singularHomologyMap (TauCeti.diskBoundaryPairIsoCube.{w} n).hom
    (𝟙_ (ModuleCat.{w} R)) m
  inv := TopPair.singularHomologyMap (TauCeti.diskBoundaryPairIsoCube.{w} n).inv
    (𝟙_ (ModuleCat.{w} R)) m
  hom_inv_id := by
    rw [← TopPair.singularHomologyMap_comp, Iso.hom_inv_id, TopPair.singularHomologyMap_id]
  inv_hom_id := by
    rw [← TopPair.singularHomologyMap_comp, Iso.inv_hom_id, TopPair.singularHomologyMap_id]

/-- Relative singular homology of `(I^n, ∂I^n)` with coefficients in `R` is projective in every
degree `m`. -/
instance projective_singularHomology_cubeBoundaryPair (n m : ℕ) :
    Projective ((TauCeti.cubeBoundaryPair.{w} n).singularHomology
      (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) m) :=
  Projective.of_iso (diskCubeRelHomologyIso R n m) inferInstance

/-- Relative singular homology of `(I^n, ∂I^n)` with coefficients in `R` is finitely generated in
every degree `m`. -/
instance finite_singularHomology_cubeBoundaryPair (n m : ℕ) :
    Module.Finite R ((TauCeti.cubeBoundaryPair.{w} n).singularHomology
      (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) m) :=
  Module.Finite.equiv (diskCubeRelHomologyIso R n m).toLinearEquiv

/-- **Every positive-dimensional compact disk modulo its boundary sphere `(D^{n+1}, S^n)` is an
`R`-oriented Poincaré–Lefschetz duality pair of formal dimension `n + 1`** over any commutative
ring `R`. -/
theorem isLefschetzDualityPair_diskBoundaryPair (n : ℕ) :
    TopPair.IsLefschetzDualityPair R (n + 1) (TauCeti.diskBoundaryPair.{w} (n + 1)) := by
  let P := TauCeti.diskBoundaryPair.{w} (n + 1)
  have hContr : ContractibleSpace P.fst := TauCeti.TopCat.contractibleSpace_disk (n + 1)
  have hPath : PathConnectedSpace P.fst := inferInstance
  let isoRel := TauCeti.singularHomologyDiskBoundaryPairIso (C := ModuleCat.{w} R)
    (𝟙_ (ModuleCat.{w} R)) (n + 1)
  let μ : P.singularHomology (C := ModuleCat.{w} R) (𝟙_ (ModuleCat.{w} R)) (n + 1) :=
    isoRel.inv (1 : R)
  refine ⟨μ, ⟨fun p q hpq ↦ ?_, fun k hk ↦ ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · by_cases hp0 : p = 0
    · subst hp0
      obtain rfl : q = n + 1 := by omega
      refine ⟨?_, ?_⟩
      · have hSrc : Subsingleton (P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R
            (𝟙_ (ModuleCat.{w} R)) 0) :=
          ModuleCat.isZero_iff_subsingleton.mp
            (TopPair.isZero_singularCohomology_diskBoundaryPair_of_ne
              (𝟙_ (ModuleCat.{w} R)) (𝟙_ (ModuleCat.{w} R)) (by omega))
        have hTgt : Subsingleton
            (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) (n + 1)).obj
              (𝟙_ (ModuleCat.{w} R))).obj P.fst) :=
          ModuleCat.isZero_iff_subsingleton.mp
            (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
              (𝟙_ (ModuleCat.{w} R)) P.fst (by omega))
        exact Function.bijective_of_subsingleton' _
      · let oneX := (P.fst.singularCochainComplex (𝟙_ (ModuleCat.{w} R)) R
          (𝟙_ (ModuleCat.{w} R))).homologyπ 0
            (P.fst.constSingularCocycle R (𝟙 (𝟙_ (ModuleCat.{w} R))))
        have hone : (pathConnectedCohomologyZeroEquiv R P.fst).symm (1 : R) = oneX :=
          (pathConnectedCohomologyZeroEquiv R P.fst).injective (by
            rw [LinearEquiv.apply_symm_apply,
              pathConnectedCohomologyZeroEquiv_constSingularCocycle])
        have hcap_one : TopPair.rightSingularCapWith R hpq P μ oneX = μ := by
          rw [TopPair.rightSingularCapWith_apply]
          exact ConcreteCategory.congr_hom
            (P.rightSingularCap_unit R (𝟙_ (ModuleCat.{w} R)) (n + 1)) μ
        have hcomp : isoRel.toLinearEquiv.toLinearMap.comp
            ((TopPair.rightSingularCapWith R hpq P μ).comp
              (pathConnectedCohomologyZeroEquiv R P.fst).symm.toLinearMap) =
            LinearMap.id := by
          apply LinearMap.ext
          intro r
          have hr : r = r • (1 : R) := by rw [smul_eq_mul, mul_one]
          rw [hr, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, hone, hcap_one]
          have h1 : isoRel.toLinearEquiv μ = (1 : R) :=
            ConcreteCategory.congr_hom isoRel.inv_hom_id (1 : R)
          rw [h1, LinearMap.id_apply]
        have hbij_comp : Function.Bijective
            (isoRel.toLinearEquiv.toLinearMap.comp
              ((TopPair.rightSingularCapWith R hpq P μ).comp
                (pathConnectedCohomologyZeroEquiv R P.fst).symm.toLinearMap)) := by
          rw [hcomp]
          exact Function.bijective_id
        have hbij2 : Function.Bijective
            ((TopPair.rightSingularCapWith R hpq P μ).comp
              (pathConnectedCohomologyZeroEquiv R P.fst).symm.toLinearMap) :=
          (Function.Bijective.of_comp_iff' isoRel.toLinearEquiv.bijective _).mp hbij_comp
        exact (Function.Bijective.of_comp_iff _
          (pathConnectedCohomologyZeroEquiv R P.fst).symm.bijective).mp hbij2
    · by_cases hq0 : q = 0
      · subst hq0
        obtain rfl : p = n + 1 := by omega
        refine ⟨?_, ?_⟩
        · let krRel : P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R
              (𝟙_ (ModuleCat.{w} R)) (n + 1) ≃ₗ[R] R :=
            (P.singularKroneckerEquivOfProjectiveHomology
              (𝟙_ (ModuleCat.{w} R)) (𝟙_ (ModuleCat.{w} R)) (n + 1)).trans
              ((CategoryTheory.Linear.homCongr R isoRel (Iso.refl (𝟙_ (ModuleCat.{w} R)))).trans
                (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R R R)))
          have hIsoε : IsIso (P.fst.singularHomology₀ε (𝟙_ (ModuleCat.{w} R))) := inferInstance
          let εEquiv : (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) 0).obj
              (𝟙_ (ModuleCat.{w} R))).obj P.fst) ≃ₗ[R] R :=
            (asIso (P.fst.singularHomology₀ε (𝟙_ (ModuleCat.{w} R)))).toLinearEquiv
          have hEq : εEquiv.toLinearMap.comp (TopPair.leftSingularCapWith R hpq P μ) =
              krRel.toLinearMap := by
            ext β
            have h1 := ConcreteCategory.congr_hom
              (P.singularCap_comp_constSingularCocycle_kronecker R (n + 1) hpq β) μ
            rw [singularKronecker_zero_constSingularCocycle, Category.comp_id] at h1
            simp only [krRel, εEquiv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              TopPair.leftSingularCapWith_apply, LinearEquiv.trans_apply,
              TopPair.singularKroneckerEquivOfProjectiveHomology_apply,
              CategoryTheory.Linear.homCongr_apply, Iso.refl_hom, Category.comp_id]
            rw [ModuleCat.homLinearEquiv_apply, LinearMap.ringLmapEquivSelf_apply]
            exact h1
          have hbij : Function.Bijective
              (εEquiv.toLinearMap.comp (TopPair.leftSingularCapWith R hpq P μ)) := by
            rw [hEq]
            exact krRel.bijective
          exact (Function.Bijective.of_comp_iff' εEquiv.bijective _).mp hbij
        · have hSrc : Subsingleton (P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R
              (𝟙_ (ModuleCat.{w} R)) (n + 1)) :=
            ModuleCat.isZero_iff_subsingleton.mp
              (TauCeti.isZero_singularCohomology_of_contractibleSpace
                (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) P.fst (by omega))
          have hTgt : Subsingleton (P.singularHomology (C := ModuleCat.{w} R)
              (𝟙_ (ModuleCat.{w} R)) 0) :=
            ModuleCat.isZero_iff_subsingleton.mp
              (TauCeti.isZero_singularHomology_diskBoundaryPair_of_ne (C := ModuleCat.{w} R)
                (𝟙_ (ModuleCat.{w} R)) (by omega))
          exact Function.bijective_of_subsingleton' _
      · have hp_ne : p ≠ n + 1 := by omega
        have hq_ne : q ≠ n + 1 := by omega
        refine ⟨?_, ?_⟩
        · have hSrc : Subsingleton (P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R
              (𝟙_ (ModuleCat.{w} R)) p) :=
            ModuleCat.isZero_iff_subsingleton.mp
              (TopPair.isZero_singularCohomology_diskBoundaryPair_of_ne
                (𝟙_ (ModuleCat.{w} R)) (𝟙_ (ModuleCat.{w} R)) hp_ne)
          have hTgt : Subsingleton
              (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) q).obj
                (𝟙_ (ModuleCat.{w} R))).obj P.fst) :=
            ModuleCat.isZero_iff_subsingleton.mp
              (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
                (𝟙_ (ModuleCat.{w} R)) P.fst hq0)
          exact Function.bijective_of_subsingleton' _
        · have hSrc : Subsingleton (P.fst.singularCohomology (𝟙_ (ModuleCat.{w} R)) R
              (𝟙_ (ModuleCat.{w} R)) p) :=
            ModuleCat.isZero_iff_subsingleton.mp
              (TauCeti.isZero_singularCohomology_of_contractibleSpace
                (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) P.fst hp0)
          have hTgt : Subsingleton (P.singularHomology (C := ModuleCat.{w} R)
              (𝟙_ (ModuleCat.{w} R)) q) :=
            ModuleCat.isZero_iff_subsingleton.mp
              (TauCeti.isZero_singularHomology_diskBoundaryPair_of_ne (C := ModuleCat.{w} R)
                (𝟙_ (ModuleCat.{w} R)) hq_ne)
          exact Function.bijective_of_subsingleton' _
  · exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
      (𝟙_ (ModuleCat.{w} R)) P.fst (by omega)
  · exact TauCeti.isZero_singularHomology_diskBoundaryPair_of_ne (C := ModuleCat.{w} R)
      (𝟙_ (ModuleCat.{w} R)) (by omega)
  · exact TauCeti.isZero_singularCohomology_of_contractibleSpace
      (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) P.fst (by omega)
  · exact TopPair.isZero_singularCohomology_diskBoundaryPair_of_ne
      (𝟙_ (ModuleCat.{w} R)) (𝟙_ (ModuleCat.{w} R)) (by omega)

/-- **The unit interval modulo its endpoints `(I^1, ∂I^1)` is an `R`-oriented Poincaré–Lefschetz
duality pair of formal dimension `1`** over every commutative ring `R`. -/
theorem isLefschetzDualityPair_cubeBoundaryPair_one :
    TopPair.IsLefschetzDualityPair R 1 (TauCeti.cubeBoundaryPair.{w} 1) :=
  (isLefschetzDualityPair_diskBoundaryPair R 0).of_iso (TauCeti.diskBoundaryPairIsoCube.{w} 1)

attribute [local instance 2000] Submodule.Quotient.module in
/-- **Unimodularity of the integral Poincaré–Lefschetz pairing on `(I^1, ∂I^1)`**: for every
complementary degree pair `p + q = 1` (`p = 0, q = 1` and `p = 1, q = 0`), the integral
Poincaré–Lefschetz pairing modulo torsion on `(I^1, ∂I^1)` is a perfect bilinear pairing over
`ℤ`. -/
theorem isPerfPair_cubeBoundaryPair_one_int {p q : ℕ} (h : p + q = 1) :
    ((isLefschetzDualityPair_cubeBoundaryPair_one.{0} ℤ).lefschetzPairingModTorsion h).IsPerfPair :=
  (isLefschetzDualityPair_cubeBoundaryPair_one.{0} ℤ).isPerfPair_lefschetzPairingModTorsion h

/-- **Boundary-omission non-tautology witness**: over every nontrivial commutative ring `R`,
omitting the boundary of the unit interval—forming `(I^1, ∅)`—fails `1`-dimensional
Poincaré–Lefschetz duality because `H^0(I^1, ∅; R) ≅ R` is nontrivial whereas `H_1(I^1; R) = 0`. -/
theorem not_isLefschetzDualityPair_cubeEmptyBoundary [Nontrivial R] :
    ¬ TopPair.IsLefschetzDualityPair R 1
      (TopPair.ofSubset (∅ : Set (TauCeti.cubeBoundaryPair.{w} 1).fst)) := by
  intro hP
  let P := TopPair.ofSubset (∅ : Set (TauCeti.cubeBoundaryPair.{w} 1).fst)
  have hEmpty : IsEmpty P.snd := Set.isEmpty_coe_sort.mpr rfl
  have hIsoπ : IsIso (P.singularCohomologyπ (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) 0) :=
    TopPair.isIso_singularCohomologyπ_of_isEmpty P _ R _ 0
  have hContr : ContractibleSpace P.fst := by
    change ContractibleSpace (TauCeti.cubeBoundaryPair.{w} 1).fst
    infer_instance
  have hPath : PathConnectedSpace P.fst := inferInstance
  have hZero : IsZero (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) 1).obj
      (𝟙_ (ModuleCat.{w} R))).obj P.fst) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace _ P.fst one_ne_zero
  have hSub : Subsingleton
      (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) 1).obj
        (𝟙_ (ModuleCat.{w} R))).obj P.fst) :=
    ModuleCat.isZero_iff_subsingleton.mp hZero
  let eCap : P.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) 0 ≃ₗ[R]
      (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) 1).obj
        (𝟙_ (ModuleCat.{w} R))).obj P.fst) :=
    hP.capRelToAbsEquiv (Nat.zero_add 1)
  let eR : R ≃ₗ[R]
      (((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} R) 1).obj
        (𝟙_ (ModuleCat.{w} R))).obj P.fst) :=
    (pathConnectedCohomologyZeroEquiv R P.fst).symm.trans
      ((asIso (P.singularCohomologyπ (𝟙_ (ModuleCat.{w} R)) R
        (𝟙_ (ModuleCat.{w} R)) 0)).toLinearEquiv.symm.trans eCap)
  exact not_subsingleton R eR.toEquiv.subsingleton

end DiskAndCubeWitnesses

end TauCeti

end

end
