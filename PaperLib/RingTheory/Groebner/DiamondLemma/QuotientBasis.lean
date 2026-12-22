module

public import PaperLib.RingTheory.Groebner.WordReduction
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot

import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# Quotient Normal-Word Basis and `FreeAlgebra` / `RingQuot` Bridge

This module constructs the induced free `R`-module basis of the associative quotient by a
reduction system from a direct-sum decomposition `IsCompl (irreducibleSubmodule R w)
(ruleSubmodule R w rhs)`, and bridges `MonoidAlgebra R (FreeMonoid X) ⧸ ruleSubmodule R w rhs`
to `RingQuot` on both `MonoidAlgebra R (FreeMonoid X)` and `FreeAlgebra R X`:

1. **Quotient normal-word basis on `MonoidAlgebra`**: direct-sum equivalence
   `MonoidAlgebra.quotientRuleSubmoduleEquivIrreducible` and induced free `R`-module basis
   `MonoidAlgebra.basisQuotientRuleSubmodule`, together with the generating relation
   `MonoidAlgebra.RuleRel` and canonical `R`-linear equivalence
   `MonoidAlgebra.ringQuotEquivQuotientRuleSubmodule`.
2. **`FreeAlgebra` / `RingQuot` bridge**: generating relation `FreeAlgebra.RuleRel`, `R`-algebra
   isomorphism `FreeAlgebra.ringQuotAlgEquivMonoidAlgebra`, `R`-linear equivalence
   `FreeAlgebra.ringQuotEquivQuotientRuleSubmodule`, and induced free `R`-module basis
   `FreeAlgebra.basisRingQuot` via `FreeAlgebra.equivMonoidAlgebraFreeMonoid`.

## Main declarations

- `MonoidAlgebra.quotientRuleSubmoduleEquivIrreducible`,
  `MonoidAlgebra.basisQuotientRuleSubmodule`, `MonoidAlgebra.RuleRel`,
  `MonoidAlgebra.ringQuotEquivQuotientRuleSubmodule`: quotient `R`-module normal basis and
  `RingQuot` equivalence on `MonoidAlgebra R (FreeMonoid X)`.
- `FreeAlgebra.RuleRel`, `FreeAlgebra.ringQuotAlgEquivMonoidAlgebra`,
  `FreeAlgebra.ringQuotEquivQuotientRuleSubmodule`, `FreeAlgebra.basisRingQuot`: `R`-algebra and
  `R`-linear bridge and free basis for `RingQuot` on `FreeAlgebra R X`.
-/

public section

noncomputable section

namespace MonoidAlgebra

section QuotientBasis

variable {R ι X : Type*} [CommRing R]

/-- Direct-sum decomposition `IsCompl (irreducibleSubmodule R w) (ruleSubmodule R w rhs)` induces
an `R`-linear equivalence `(MonoidAlgebra R (FreeMonoid X) ⧸ ruleSubmodule R w rhs) ≃ₗ[R]
irreducibleSubmodule R w`. -/
def quotientRuleSubmoduleEquivIrreducible {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)}
    (h : IsCompl (irreducibleSubmodule R w) (ruleSubmodule R w rhs)) :
    (MonoidAlgebra R (FreeMonoid X) ⧸ ruleSubmodule R w rhs) ≃ₗ[R] irreducibleSubmodule R w :=
  (ruleSubmodule R w rhs).quotientEquivOfIsCompl (irreducibleSubmodule R w) h.symm

/-- Free `R`-module basis of the quotient `MonoidAlgebra R (FreeMonoid X) ⧸ ruleSubmodule R w rhs`
indexed by irreducible words `{U : FreeMonoid X // IsIrreducibleWord w U}`. -/
def basisQuotientRuleSubmodule {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)}
    (h : IsCompl (irreducibleSubmodule R w) (ruleSubmodule R w rhs)) :
    Module.Basis {U : FreeMonoid X // FreeMonoid.IsIrreducibleWord w U} R
      (MonoidAlgebra R (FreeMonoid X) ⧸ ruleSubmodule R w rhs) :=
  (basisIrreducibleSubmodule R w).map (quotientRuleSubmoduleEquivIrreducible h).symm

/-- Evaluating `basisQuotientRuleSubmodule h` at an irreducible word `u` yields the quotient class
of `single u.1 1`. -/
@[simp, grind =]
lemma basisQuotientRuleSubmodule_apply {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)}
    (h : IsCompl (irreducibleSubmodule R w) (ruleSubmodule R w rhs))
    (u : {U : FreeMonoid X // FreeMonoid.IsIrreducibleWord w U}) :
    basisQuotientRuleSubmodule h u = Submodule.Quotient.mk (single u.val 1) := by
  simp only [basisQuotientRuleSubmodule, Module.Basis.map_apply,
    quotientRuleSubmoduleEquivIrreducible]
  change ((ruleSubmodule R w rhs).quotientEquivOfIsCompl (irreducibleSubmodule R w)
    h.symm).symm.toLinearMap (basisIrreducibleSubmodule R w u) = _
  rw [Submodule.toLinearMap_symm_quotientEquivOfIsCompl]
  simp

/-- Generating binary relation on `MonoidAlgebra R (FreeMonoid X)` identifying `single (w i) 1`
with `rhs i` for each `i : ι`. -/
def RuleRel (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (x y : MonoidAlgebra R (FreeMonoid X)) : Prop :=
  ∃ i : ι, x = single (w i) 1 ∧ y = rhs i

/-- Definitional unfolding of `MonoidAlgebra.RuleRel`. -/
lemma ruleRel_def (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (x y : MonoidAlgebra R (FreeMonoid X)) :
    RuleRel w rhs x y = ∃ i : ι, x = single (w i) 1 ∧ y = rhs i := by
  rfl

/-- Characterization of `MonoidAlgebra.RuleRel`: `x` and `y` are related if and only if
`x = single (w i) 1` and `y = rhs i` for some rule index `i`. -/
@[grind =]
lemma ruleRel_iff {w : ι → FreeMonoid X} {rhs : ι → MonoidAlgebra R (FreeMonoid X)}
    {x y : MonoidAlgebra R (FreeMonoid X)} :
    RuleRel w rhs x y ↔ ∃ i : ι, x = single (w i) 1 ∧ y = rhs i := by
  rfl

private def ruleRingCon (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X)) :
    RingCon (MonoidAlgebra R (FreeMonoid X)) where
  toSetoid := (ruleSubmodule R w rhs).quotientRel
  add' {a b c d} hab hcd := by
    rw [Submodule.quotientRel_def] at hab hcd ⊢
    have hsplit : (a + c) - (b + d) = (a - b) + (c - d) := by abel
    rw [hsplit]
    exact add_mem hab hcd
  mul' {a b c d} hab hcd := by
    rw [Submodule.quotientRel_def] at hab hcd ⊢
    have hsplit : a * c - b * d = (a - b) * c + b * (c - d) := by
      rw [sub_mul, mul_sub]
      abel
    rw [hsplit]
    exact add_mem (mul_mem_ruleSubmodule_right hab c) (mul_mem_ruleSubmodule_left b hcd)

private def ruleRingConToQuotient (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) :
    (ruleRingCon w rhs).Quotient →ₗ[R]
      (MonoidAlgebra R (FreeMonoid X) ⧸ ruleSubmodule R w rhs) where
  toFun := Quotient.lift Submodule.Quotient.mk fun _ _ h ↦ Quotient.sound h
  map_add' := Quotient.ind₂ fun _ _ ↦ rfl
  map_smul' _ := Quotient.ind fun _ ↦ rfl

private def ringQuotToRuleRingCon (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) :
    RingQuot (RuleRel w rhs) →ₐ[R] (ruleRingCon w rhs).Quotient :=
  RingQuot.liftAlgHom R
    ⟨(ruleRingCon w rhs).mkₐ R, by
      rintro x y ⟨i, rfl, rfl⟩
      exact Quotient.sound ((Submodule.quotientRel_def _).mpr
        (rule_sub_rhs_mem_ruleSubmodule i))⟩

private lemma mkAlgHom_ruleSubmodule_eq_zero {w : ι → FreeMonoid X}
    {rhs : ι → MonoidAlgebra R (FreeMonoid X)} {p : MonoidAlgebra R (FreeMonoid X)}
    (hp : p ∈ ruleSubmodule R w rhs) : RingQuot.mkAlgHom R (RuleRel w rhs) p = 0 := by
  refine ruleSubmodule_induction
    (motive := fun q ↦ RingQuot.mkAlgHom R (RuleRel w rhs) q = 0)
    (fun A C i ↦ ?_) (by simp)
    (fun x y hx hy ↦ by simp [hx, hy])
    (fun r x hx ↦ by simp [hx]) hp
  have hrel : RingQuot.mkAlgHom R (RuleRel w rhs) (single (w i) 1) =
      RingQuot.mkAlgHom R (RuleRel w rhs) (rhs i) :=
    RingQuot.mkAlgHom_rel R ⟨i, rfl, rfl⟩
  simp [map_mul, map_sub, hrel]

/-- Canonical `R`-linear equivalence between the associative algebra quotient
`RingQuot (MonoidAlgebra.RuleRel w rhs)` and the `R`-module quotient
`MonoidAlgebra R (FreeMonoid X) ⧸ ruleSubmodule R w rhs`. -/
def ringQuotEquivQuotientRuleSubmodule (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) :
    RingQuot (RuleRel w rhs) ≃ₗ[R]
      (MonoidAlgebra R (FreeMonoid X) ⧸ ruleSubmodule R w rhs) :=
  LinearEquiv.ofLinearMap
    ((ruleRingConToQuotient w rhs).comp (ringQuotToRuleRingCon w rhs).toLinearMap)
    ((ruleSubmodule R w rhs).liftQ (RingQuot.mkAlgHom R (RuleRel w rhs)).toLinearMap
      fun _ hp ↦ mkAlgHom_ruleSubmodule_eq_zero hp)
    (by
      ext a
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        lsingle_apply, LinearMap.id_apply]
      change ruleRingConToQuotient w rhs
        ((RingQuot.liftAlgHom R _) (RingQuot.mkAlgHom R (RuleRel w rhs) (single a 1))) = _
      rw [RingQuot.liftAlgHom_mkAlgHom_apply]
      rfl)
    (by
      apply LinearMap.ext
      intro q
      rcases RingQuot.mkAlgHom_surjective R (RuleRel w rhs) q with ⟨a, rfl⟩
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply]
      change (ruleSubmodule R w rhs).liftQ _ _
        (ruleRingConToQuotient w rhs
          ((RingQuot.liftAlgHom R _) (RingQuot.mkAlgHom R (RuleRel w rhs) a))) = _
      rw [RingQuot.liftAlgHom_mkAlgHom_apply]
      rfl)

/-- Forward evaluation of `MonoidAlgebra.ringQuotEquivQuotientRuleSubmodule` on a quotient class
`RingQuot.mkAlgHom R (RuleRel w rhs) a`. -/
@[simp, grind =]
lemma ringQuotEquivQuotientRuleSubmodule_mkAlgHom (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) (a : MonoidAlgebra R (FreeMonoid X)) :
    ringQuotEquivQuotientRuleSubmodule w rhs (RingQuot.mkAlgHom R (RuleRel w rhs) a) =
      Submodule.Quotient.mk a := by
  change ruleRingConToQuotient w rhs
    ((RingQuot.liftAlgHom R _) (RingQuot.mkAlgHom R (RuleRel w rhs) a)) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  rfl

/-- Inverse evaluation of `MonoidAlgebra.ringQuotEquivQuotientRuleSubmodule` on a submodule
quotient class `Submodule.Quotient.mk a`. -/
@[simp, grind =]
lemma ringQuotEquivQuotientRuleSubmodule_symm_mk (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) (a : MonoidAlgebra R (FreeMonoid X)) :
    (ringQuotEquivQuotientRuleSubmodule w rhs).symm (Submodule.Quotient.mk a) =
      RingQuot.mkAlgHom R (RuleRel w rhs) a :=
  (ringQuotEquivQuotientRuleSubmodule w rhs).symm_apply_eq.mpr
    (ringQuotEquivQuotientRuleSubmodule_mkAlgHom w rhs a).symm

end QuotientBasis

end MonoidAlgebra

namespace FreeAlgebra

section RingQuotBridge

variable {R ι X : Type*} [CommRing R]

/-- Generating binary relation on `FreeAlgebra R X` corresponding to the reduction rules
$(w_i, \mathrm{rhs}_i)$ via `FreeAlgebra.equivMonoidAlgebraFreeMonoid`. -/
def RuleRel (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (x y : FreeAlgebra R X) : Prop :=
  MonoidAlgebra.RuleRel w rhs (equivMonoidAlgebraFreeMonoid x) (equivMonoidAlgebraFreeMonoid y)

/-- Definitional unfolding of `FreeAlgebra.RuleRel`. -/
lemma ruleRel_def (w : ι → FreeMonoid X) (rhs : ι → MonoidAlgebra R (FreeMonoid X))
    (x y : FreeAlgebra R X) :
    RuleRel w rhs x y =
      MonoidAlgebra.RuleRel w rhs
        (equivMonoidAlgebraFreeMonoid x) (equivMonoidAlgebraFreeMonoid y) := by
  rfl

/-- Characterization of `FreeAlgebra.RuleRel` in terms of `FreeAlgebra.equivMonoidAlgebraFreeMonoid`
and the reduction rules `(w i, rhs i)`. -/
@[grind =]
lemma ruleRel_iff {w : ι → FreeMonoid X} {rhs : ι → MonoidAlgebra R (FreeMonoid X)}
    {x y : FreeAlgebra R X} :
    RuleRel w rhs x y ↔
      ∃ i : ι, equivMonoidAlgebraFreeMonoid x = MonoidAlgebra.single (w i) 1 ∧
        equivMonoidAlgebraFreeMonoid y = rhs i :=
  MonoidAlgebra.ruleRel_iff

private def toMonoidAlgRingQuotHom (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) :
    RingQuot (RuleRel w rhs) →ₐ[R] RingQuot (MonoidAlgebra.RuleRel w rhs) :=
  RingQuot.liftAlgHom R
    ⟨(RingQuot.mkAlgHom R (MonoidAlgebra.RuleRel w rhs)).comp
        equivMonoidAlgebraFreeMonoid.toAlgHom, by
      intro x y h
      simp only [AlgHom.comp_apply]
      exact RingQuot.mkAlgHom_rel R h⟩

private lemma toMonoidAlgRingQuotHom_mkAlgHom (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) (a : FreeAlgebra R X) :
    toMonoidAlgRingQuotHom w rhs (RingQuot.mkAlgHom R (RuleRel w rhs) a) =
      RingQuot.mkAlgHom R (MonoidAlgebra.RuleRel w rhs) (equivMonoidAlgebraFreeMonoid a) := by
  simp [toMonoidAlgRingQuotHom]

private def fromMonoidAlgRingQuotHom (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) :
    RingQuot (MonoidAlgebra.RuleRel w rhs) →ₐ[R] RingQuot (RuleRel w rhs) :=
  RingQuot.liftAlgHom R
    ⟨(RingQuot.mkAlgHom R (RuleRel w rhs)).comp
        equivMonoidAlgebraFreeMonoid.symm.toAlgHom, by
      intro x y h
      simp only [AlgHom.comp_apply]
      apply RingQuot.mkAlgHom_rel R
      simpa only [RuleRel, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using h⟩

private lemma fromMonoidAlgRingQuotHom_mkAlgHom (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) (b : MonoidAlgebra R (FreeMonoid X)) :
    fromMonoidAlgRingQuotHom w rhs (RingQuot.mkAlgHom R (MonoidAlgebra.RuleRel w rhs) b) =
      RingQuot.mkAlgHom R (RuleRel w rhs) (equivMonoidAlgebraFreeMonoid.symm b) := by
  simp [fromMonoidAlgRingQuotHom]

/-- `R`-algebra isomorphism between `RingQuot (FreeAlgebra.RuleRel w rhs)` and
`RingQuot (MonoidAlgebra.RuleRel w rhs)`. -/
def ringQuotAlgEquivMonoidAlgebra (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) :
    RingQuot (RuleRel w rhs) ≃ₐ[R] RingQuot (MonoidAlgebra.RuleRel w rhs) :=
  AlgEquiv.ofAlgHom (toMonoidAlgRingQuotHom w rhs) (fromMonoidAlgRingQuotHom w rhs)
    (by
      apply AlgHom.ext
      intro q
      rcases RingQuot.mkAlgHom_surjective R (MonoidAlgebra.RuleRel w rhs) q with ⟨b, rfl⟩
      simp only [AlgHom.comp_apply, AlgHom.id_apply, fromMonoidAlgRingQuotHom_mkAlgHom,
        toMonoidAlgRingQuotHom_mkAlgHom, AlgEquiv.apply_symm_apply])
    (by
      apply AlgHom.ext
      intro q
      rcases RingQuot.mkAlgHom_surjective R (RuleRel w rhs) q with ⟨a, rfl⟩
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toMonoidAlgRingQuotHom_mkAlgHom,
        fromMonoidAlgRingQuotHom_mkAlgHom, AlgEquiv.symm_apply_apply])

/-- Canonical `R`-linear equivalence between `RingQuot (FreeAlgebra.RuleRel w rhs)` on
`FreeAlgebra R X` and `MonoidAlgebra R (FreeMonoid X) ⧸ MonoidAlgebra.ruleSubmodule R w rhs`. -/
def ringQuotEquivQuotientRuleSubmodule (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) :
    RingQuot (RuleRel w rhs) ≃ₗ[R]
      (MonoidAlgebra R (FreeMonoid X) ⧸ MonoidAlgebra.ruleSubmodule R w rhs) :=
  (ringQuotAlgEquivMonoidAlgebra w rhs).toLinearEquiv.trans
    (MonoidAlgebra.ringQuotEquivQuotientRuleSubmodule w rhs)

/-- Forward evaluation of `FreeAlgebra.ringQuotEquivQuotientRuleSubmodule` on a quotient class
`RingQuot.mkAlgHom R (RuleRel w rhs) a`. -/
@[simp, grind =]
lemma ringQuotEquivQuotientRuleSubmodule_mkAlgHom (w : ι → FreeMonoid X)
    (rhs : ι → MonoidAlgebra R (FreeMonoid X)) (a : FreeAlgebra R X) :
    ringQuotEquivQuotientRuleSubmodule w rhs (RingQuot.mkAlgHom R (RuleRel w rhs) a) =
      Submodule.Quotient.mk (equivMonoidAlgebraFreeMonoid a) := by
  change MonoidAlgebra.ringQuotEquivQuotientRuleSubmodule w rhs
    (toMonoidAlgRingQuotHom w rhs (RingQuot.mkAlgHom R (RuleRel w rhs) a)) = _
  rw [toMonoidAlgRingQuotHom_mkAlgHom, MonoidAlgebra.ringQuotEquivQuotientRuleSubmodule_mkAlgHom]

private lemma equivMonoidAlgebraFreeMonoid_lift (U : FreeMonoid X) :
    equivMonoidAlgebraFreeMonoid (FreeMonoid.lift (FreeAlgebra.ι R) U) =
      MonoidAlgebra.single U (1 : R) := by
  induction U using FreeMonoid.inductionOn' with
  | one => simp [MonoidAlgebra.one_def]
  | of_mul x xs ih =>
    rw [map_mul, map_mul, FreeMonoid.lift_eval_of, ih]
    simp [equivMonoidAlgebraFreeMonoid]

/-- Free `R`-module basis of `RingQuot (FreeAlgebra.RuleRel w rhs)` indexed by irreducible words
`{U : FreeMonoid X // FreeMonoid.IsIrreducibleWord w U}`. -/
def basisRingQuot {w : ι → FreeMonoid X} {rhs : ι → MonoidAlgebra R (FreeMonoid X)}
    (h : IsCompl (MonoidAlgebra.irreducibleSubmodule R w)
      (MonoidAlgebra.ruleSubmodule R w rhs)) :
    Module.Basis {U : FreeMonoid X // FreeMonoid.IsIrreducibleWord w U} R
      (RingQuot (RuleRel w rhs)) :=
  (MonoidAlgebra.basisQuotientRuleSubmodule h).map
    (ringQuotEquivQuotientRuleSubmodule w rhs).symm

/-- Evaluating `FreeAlgebra.basisRingQuot h` at an irreducible word `u` yields the quotient class
of `FreeMonoid.lift (FreeAlgebra.ι R) u.1`. -/
@[simp, grind =]
lemma basisRingQuot_apply {w : ι → FreeMonoid X} {rhs : ι → MonoidAlgebra R (FreeMonoid X)}
    (h : IsCompl (MonoidAlgebra.irreducibleSubmodule R w)
      (MonoidAlgebra.ruleSubmodule R w rhs))
    (u : {U : FreeMonoid X // FreeMonoid.IsIrreducibleWord w U}) :
    basisRingQuot h u =
      RingQuot.mkAlgHom R (RuleRel w rhs) (FreeMonoid.lift (FreeAlgebra.ι R) u.val) := by
  apply (ringQuotEquivQuotientRuleSubmodule w rhs).injective
  rw [basisRingQuot, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    MonoidAlgebra.basisQuotientRuleSubmodule_apply, ringQuotEquivQuotientRuleSubmodule_mkAlgHom,
    equivMonoidAlgebraFreeMonoid_lift]

end RingQuotBridge

end FreeAlgebra

end
