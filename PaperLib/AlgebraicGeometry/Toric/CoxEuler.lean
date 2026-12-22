/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Toric.CoxRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Derivation.Lie

import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Euler Weight Homomorphisms, Radial Derivations, and Complete-Fan Nonvanishing on Cox Rings

For a finite fan `Φ` in an integral lattice `i : N →+ V` and a commutative ring `R`, the torus
quotient group acting on David Cox's homogeneous coordinate ring `Φ.CoxRing R` has Lie algebra
parameterized by ray relations `a : Φ.Ray → R` annihilating every principal character divisor
`m ↦ (m (Φ.rayGenerator ρ))_ρ`. Each ray relation `a` descends to an Euler weight homomorphism
`Φ.eulerWeight a ha : Φ.ToricClassGroup →+ R` and induces an `R`-derivation `Φ.radialDerivation a`
acting on `X ρ` by `a ρ • X ρ`.

We establish the integral lattice-sum criterion `∑ ρ, a ρ • Φ.rayGenerator ρ = 0` for `ℤ`-valued
ray relations, scalar extension, torsion annihilation of `Φ.eulerWeight`, the partial-derivative
and monomial formulas for `Φ.radialDerivation`, injectivity and pairwise Lie-commutativity, the
Generalized Euler Formula `Φ.radialDerivation a f = Φ.eulerWeight a ha α • f` on every homogeneous
component `Φ.coxHomogeneousSubmodule R α`, the abelian Lie span `Φ.lieAlgebraSpan R` and Euler
kernel module `Φ.radialModule R` (together with `Module.finrank` and `K`- / `Φ.CoxRing K`-bases
over characteristic-zero fields), nonvanishing of Euler weights on non-constant homogeneous
polynomials when `Φ.IsComplete`, and concrete `[Nontrivial]` witnesses on `projectiveLineFan`
(`ℙ¹`) and `divisorSingularFan` (`Cl ≃+ ZMod 2`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `TauCeti.Toric.Fan.IsRayRelation`, `TauCeti.Toric.Fan.rayRelationSubmodule`,
  `TauCeti.Toric.Fan.intRayRelationSubgroup`: `R`-valued and integral ray relations on a fan `Φ`.
* `TauCeti.Toric.Fan.eulerWeight`: Euler weight homomorphism `Φ.ToricClassGroup →+ R` induced by a
  ray relation.
* `TauCeti.Toric.Fan.radialDerivation`, `TauCeti.Toric.Fan.radialDerivationLinearMap`: radial
  derivation `∑ ρ, a ρ • X ρ ∂/∂X ρ` on `Φ.CoxRing R` and its `R`-linear bundling.
* `TauCeti.Toric.Fan.lieAlgebraSpan`, `TauCeti.Toric.Fan.radialModule`,
  `TauCeti.Toric.Fan.lieAlgebraSpanBasis`, `TauCeti.Toric.Fan.radialModuleBasis`: abelian Lie span
  `Lie(G)`, Euler kernel module `S · Lie(G)`, and characteristic-zero `K`- and `Φ.CoxRing K`-bases.
* `TauCeti.Toric.projectiveLineRayRelation`, `TauCeti.Toric.projectiveLineRayRelationBasis`:
  standard unit ray relation `(1, 1)` on `ℙ¹` and its singleton `ℤ`-basis.

## Main results

* `TauCeti.Toric.Fan.isRayRelation_int_iff`, `TauCeti.Toric.Fan.IsRayRelation.intCast`,
  `TauCeti.Toric.Fan.eulerWeight_eq_zero_of_isOfFinAddOrder`: integral lattice-sum criterion, scalar
  extension, and torsion annihilation of Euler weights.
* `TauCeti.Toric.Fan.radialDerivation_eq_sum_pderiv`,
  `TauCeti.Toric.Fan.radialDerivation_injective`, `TauCeti.Toric.Fan.lie_radialDerivation`,
  `TauCeti.Toric.Fan.lie_eq_zero_of_mem_lieAlgebraSpan`: partial-derivative expansion,
  injectivity, and pairwise Lie-commutativity.
* `TauCeti.Toric.Fan.radialDerivation_eq_eulerWeight_smul`: Generalized Euler's Formula on every
  `Φ.coxHomogeneousSubmodule R α`.
* `TauCeti.Toric.Fan.finrank_lieAlgebraSpan_eq_finrank_rat_toricClassGroup`,
  `TauCeti.Toric.Fan.span_rat_intRayRelationBasis`: rational class-group rank equality and
  `ℚ`-spanning of ray relations.
* `TauCeti.Toric.Fan.IsComplete.not_isOfFinAddOrder_coxDegreeHom`,
  `TauCeti.Toric.Fan.IsComplete.not_isOfFinAddOrder_of_mem_coxHomogeneousSubmodule`,
  `TauCeti.Toric.Fan.IsComplete.exists_int_rayRelation_eulerWeight_ne_zero`,
  `TauCeti.Toric.Fan.IsComplete.exists_eulerWeight_ne_zero_of_span_rat`,
  `TauCeti.Toric.Fan.IsComplete.exists_basis_eulerWeight_ne_zero`: complete-fan nonvanishing of
  Euler weights and radial derivations on non-constant homogeneous polynomials.
* `TauCeti.Toric.eulerWeight_projectiveLineRayRelation`,
  `TauCeti.Toric.divisorSingularFan_nonconstant_homogeneous_torsion_witness`: concrete
  `[Nontrivial]` `ℙ¹` evaluation and singular `A₁`-cone sharpness witnesses.

## References

* D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties* (2011), Graduate Studies in
  Mathematics **124**, American Mathematical Society, Providence, RI, §§5.1–5.2 and Ch. 8,
  ISBN 978-0-8218-4819-7.
* W. Fulton, *Introduction to Toric Varieties* (1993), Annals of Mathematics Studies **131**,
  Princeton University Press, Princeton, NJ, §§3.3–3.4, ISBN 0-691-00049-2.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics **211**,
  Springer New York, NY, Ch. XVI, ISBN 978-0-387-95385-4, doi:10.1007/978-1-4613-0041-0.
* Miguel Rodríguez Peña, *The Poincar\'e Problem for foliations on Compact Toric Orbifolds*,
  arXiv:1904.12229 (2019) (source licensed under CC BY 4.0).

## Tags

toric variety, Cox ring, Euler derivation, radial derivation, toric class group
-/

public section

open scoped TensorProduct

namespace TauCeti.Toric.Fan

/-! ### 1. Ray Relations and Euler Weights on the Toric Class Group -/

section RayRelationsAndEulerWeights

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- A family `a : Φ.Ray → R` is a *ray relation* over `R` if it pairs to `0` against every
principal character divisor `ρ ↦ m (Φ.rayGenerator ρ)` (`m : N →+ ℤ`). -/
@[expose] def IsRayRelation (Φ : Fan i) (R : Type*) [AddCommMonoid R] [Module ℤ R]
    (a : Φ.Ray → R) : Prop :=
  let _ := Fintype.ofFinite Φ.Ray
  ∀ m : N →+ ℤ, ∑ ρ : Φ.Ray, m (Φ.rayGenerator ρ) • a ρ = 0

/-- Definitional expansion of `Φ.IsRayRelation R a`. -/
theorem isRayRelation_def (Φ : Fan i) (R : Type*) [AddCommMonoid R] [Module ℤ R] (a : Φ.Ray → R) :
    Φ.IsRayRelation R a ↔ (let _ := Fintype.ofFinite Φ.Ray
      ∀ m : N →+ ℤ, ∑ ρ : Φ.Ray, m (Φ.rayGenerator ρ) • a ρ = 0) := Iff.rfl

/-- Characterization of `Φ.IsRayRelation R a` by vanishing pairings against all characters. -/
@[simp, grind =] theorem isRayRelation_iff (Φ : Fan i) {R : Type*} [AddCommMonoid R] [Module ℤ R]
    {a : Φ.Ray → R} : Φ.IsRayRelation R a ↔ (let _ := Fintype.ofFinite Φ.Ray
      ∀ m : N →+ ℤ, ∑ ρ : Φ.Ray, m (Φ.rayGenerator ρ) • a ρ = 0) := Iff.rfl

private theorem isRayRelation_fintype_iff (Φ : Fan i) {R : Type*} [AddCommMonoid R] [Module ℤ R]
    [Fintype Φ.Ray] {a : Φ.Ray → R} :
    Φ.IsRayRelation R a ↔ ∀ m : N →+ ℤ, ∑ ρ : Φ.Ray, m (Φ.rayGenerator ρ) • a ρ = 0 := by
  have hF : Fintype.ofFinite Φ.Ray = ‹Fintype Φ.Ray› := Subsingleton.elim _ _
  rw [isRayRelation_def]; dsimp only; rw [hF]

private theorem IsRayRelation.map {Φ : Fan i} {R S : Type*} [AddCommMonoid R] [Module ℤ R]
    [AddCommMonoid S] [Module ℤ S] {a : Φ.Ray → R} (ha : Φ.IsRayRelation R a) (f : R →ₗ[ℤ] S) :
    Φ.IsRayRelation S (fun ρ ↦ f (a ρ)) := by
  let _ := Fintype.ofFinite Φ.Ray; rw [Φ.isRayRelation_fintype_iff] at ha ⊢
  exact fun m ↦ by simpa only [map_sum, map_smul, map_zero] using congrArg f (ha m)

/-- Scalar extension of an integral ray relation `a : Φ.Ray → ℤ` to any ring `R`. -/
theorem IsRayRelation.intCast {Φ : Fan i} {a : Φ.Ray → ℤ} (ha : Φ.IsRayRelation ℤ a)
    (R : Type*) [Ring R] : Φ.IsRayRelation R (fun ρ ↦ (a ρ : R)) :=
  ha.map (Int.castAddHom R).toIntLinearMap

private theorem IsRayRelation.ringHom {Φ : Fan i} {R S : Type*} [Ring R] [Ring S] {a : Φ.Ray → R}
    (ha : Φ.IsRayRelation R a) (φ : R →+* S) : Φ.IsRayRelation S (fun ρ ↦ φ (a ρ)) :=
  ha.map φ.toAddMonoidHom.toIntLinearMap

/-- Over `ℤ`, `a : Φ.Ray → ℤ` is a ray relation iff `∑ ρ, a ρ • Φ.rayGenerator ρ = 0` in `N`. -/
@[grind =] theorem isRayRelation_int_iff (Φ : Fan i) (a : Φ.Ray → ℤ) :
    Φ.IsRayRelation ℤ a ↔
      (let _ := Fintype.ofFinite Φ.Ray; ∑ ρ : Φ.Ray, a ρ • Φ.rayGenerator ρ = 0) := by
  let _ := Fintype.ofFinite Φ.Ray; let _ := Φ.lattice.free
  rw [Φ.isRayRelation_fintype_iff]; dsimp only
  have hpair (m : N →+ ℤ) :
      (∑ ρ : Φ.Ray, m (Φ.rayGenerator ρ) • a ρ) = m (∑ ρ : Φ.Ray, a ρ • Φ.rayGenerator ρ) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun ρ _ ↦ by simp [mul_comm]
  refine ⟨fun ha ↦ ?_, fun h0 m ↦ by rw [hpair, h0, map_zero]⟩
  let bN := Module.Free.chooseBasis ℤ N
  apply bN.repr.injective; rw [map_zero]; ext j
  exact (hpair (bN.coord j).toAddMonoidHom).symm.trans (ha (bN.coord j).toAddMonoidHom)

/-- The `R`-submodule `{a : Φ.Ray → R | Φ.IsRayRelation R a}` of `R`-valued ray relations. -/
@[expose] noncomputable def rayRelationSubmodule (Φ : Fan i) (R : Type*) [CommRing R] :
    Submodule R (Φ.Ray → R) where
  carrier := {a | Φ.IsRayRelation R a}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    let _ := Fintype.ofFinite Φ.Ray
    rw [Set.mem_ofPred_eq, Φ.isRayRelation_fintype_iff] at ha hb ⊢
    exact fun m ↦ by
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, ha m, hb m, add_zero]
  smul_mem' r a ha := by
    let _ := Fintype.ofFinite Φ.Ray
    rw [Set.mem_ofPred_eq, Φ.isRayRelation_fintype_iff] at ha ⊢
    intro m
    have hcomm (ρ : Φ.Ray) : m (Φ.rayGenerator ρ) • (r • a ρ) =
        r • (m (Φ.rayGenerator ρ) • a ρ) := smul_comm _ _ _
    simp only [Pi.smul_apply, hcomm, ← Finset.smul_sum, ha m, smul_zero]

/-- Underlying carrier set of `Φ.rayRelationSubmodule R`. -/
theorem rayRelationSubmodule_def (Φ : Fan i) (R : Type*) [CommRing R] :
    (Φ.rayRelationSubmodule R : Set (Φ.Ray → R)) = {a | Φ.IsRayRelation R a} := (rfl)

/-- Membership criterion for `Φ.rayRelationSubmodule R`. -/
@[simp, grind =] theorem mem_rayRelationSubmodule_iff (Φ : Fan i) {R : Type*} [CommRing R]
    {a : Φ.Ray → R} : a ∈ Φ.rayRelationSubmodule R ↔ Φ.IsRayRelation R a := Iff.rfl

/-- The additive subgroup of integral ray relations `a : Φ.Ray → ℤ`. -/
@[expose] noncomputable def intRayRelationSubgroup (Φ : Fan i) : AddSubgroup (Φ.Ray → ℤ) :=
  (Φ.rayRelationSubmodule ℤ).toAddSubgroup

/-- Definitional expansion of `Φ.intRayRelationSubgroup`. -/
theorem intRayRelationSubgroup_def (Φ : Fan i) :
    Φ.intRayRelationSubgroup = (Φ.rayRelationSubmodule ℤ).toAddSubgroup := (rfl)

/-- Membership criterion for `Φ.intRayRelationSubgroup`. -/
@[simp, grind =] theorem mem_intRayRelationSubgroup_iff (Φ : Fan i) {a : Φ.Ray → ℤ} :
    a ∈ Φ.intRayRelationSubgroup ↔ Φ.IsRayRelation ℤ a := Iff.rfl

/-- The `ℤ`-submodule underlying `Φ.intRayRelationSubgroup` equals `Φ.rayRelationSubmodule ℤ`. -/
@[simp] theorem toIntSubmodule_intRayRelationSubgroup (Φ : Fan i) :
    Φ.intRayRelationSubgroup.toIntSubmodule = Φ.rayRelationSubmodule ℤ := (rfl)

private noncomputable def divisorWeightHom (Φ : Fan i) {R : Type*} [CommRing R]
    (a : Φ.Ray → R) : (Φ.Ray →₀ ℤ) →+ R :=
  (Finsupp.lsum ℤ fun ρ : Φ.Ray ↦ LinearMap.toSpanSingleton ℤ R (a ρ)).toAddMonoidHom

private theorem divisorWeightHom_principalDivisorHom (Φ : Fan i) {R : Type*} [CommRing R]
    (a : Φ.Ray → R) (ha : Φ.IsRayRelation R a) (m : N →+ ℤ) :
    Φ.divisorWeightHom a (Φ.principalDivisorHom m) = 0 := by
  let _ := Fintype.ofFinite Φ.Ray
  change (Φ.principalDivisorHom m).sum (fun ρ c ↦ c • a ρ) = 0
  rw [(Φ.principalDivisorHom m).sum_fintype _ (fun ρ ↦ zero_smul ℤ (a ρ))]
  simpa only [principalDivisorHom_apply] using (Φ.isRayRelation_fintype_iff.1 ha) m

/-- The *Euler weight homomorphism* `Cl(Φ) →+ R` induced via `QuotientAddGroup.lift` by a ray
relation `a : Φ.Ray → R`, sending `[D]` to `D.sum (fun ρ c ↦ c • a ρ)`. -/
noncomputable def eulerWeight (Φ : Fan i) {R : Type*} [CommRing R] (a : Φ.Ray → R)
    (ha : Φ.IsRayRelation R a) : Φ.ToricClassGroup →+ R :=
  QuotientAddGroup.lift Φ.principalDivisorHom.range (Φ.divisorWeightHom a) (by
    rintro _ ⟨m, rfl⟩; exact Φ.divisorWeightHom_principalDivisorHom a ha m)

/-- Definitional expansion of `Φ.eulerWeight a ha`. -/
theorem eulerWeight_def (Φ : Fan i) {R : Type*} [CommRing R] (a : Φ.Ray → R)
    (ha : Φ.IsRayRelation R a) : Φ.eulerWeight a ha =
      QuotientAddGroup.lift Φ.principalDivisorHom.range
        (Finsupp.lsum ℤ fun ρ : Φ.Ray ↦ LinearMap.toSpanSingleton ℤ R (a ρ)).toAddMonoidHom
        (by rintro _ ⟨m, rfl⟩; exact Φ.divisorWeightHom_principalDivisorHom a ha m) := (rfl)

/-- Evaluation of `Φ.eulerWeight a ha` on a Weil divisor class `Φ.toToricClassGroup D`. -/
@[simp, grind =] theorem eulerWeight_toToricClassGroup (Φ : Fan i) {R : Type*} [CommRing R]
    (a : Φ.Ray → R) (ha : Φ.IsRayRelation R a) (D : Φ.Ray →₀ ℤ) :
    Φ.eulerWeight a ha (Φ.toToricClassGroup D) = D.sum (fun ρ c ↦ c • a ρ) := by
  rw [eulerWeight_def, toToricClassGroup_def]; rfl

/-- Weighted pairing of an effective Cox divisor `Φ.coxDivisorHom b` with `a : Φ.Ray → R`. -/
@[simp] theorem coxDivisorHom_sum_intCast_mul (Φ : Fan i) {R : Type*} [Ring R]
    (b : Φ.Ray →₀ ℕ) (a : Φ.Ray → R) :
    (Φ.coxDivisorHom b).sum (fun ρ c ↦ (c : R) * a ρ) = b.sum (fun ρ k ↦ (k : R) * a ρ) := by
  rw [coxDivisorHom_def, Finsupp.mapRange.addMonoidHom_apply,
    Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
  exact Finsupp.sum_congr fun _ _ ↦ by simp

/-- Weighted pairing of a prime divisor `Φ.primeDivisor ρ` with `a : Φ.Ray → R`. -/
@[simp] theorem primeDivisor_sum_intCast_mul (Φ : Fan i) {R : Type*} [Ring R]
    (ρ : Φ.Ray) (a : Φ.Ray → R) :
    (Φ.primeDivisor ρ).sum (fun ν c ↦ (c : R) * a ν) = a ρ := by
  rw [primeDivisor_def, Finsupp.sum_single_index (by simp)]; simp

/-- Evaluation of `Φ.eulerWeight a ha` on a Cox monomial degree `Φ.coxDegreeHom b`. -/
@[grind =] theorem eulerWeight_coxDegreeHom (Φ : Fan i) {R : Type*} [CommRing R]
    (a : Φ.Ray → R) (ha : Φ.IsRayRelation R a) (b : Φ.Ray →₀ ℕ) :
    Φ.eulerWeight a ha (Φ.coxDegreeHom b) = b.sum (fun ρ k ↦ k • a ρ) := by simp

/-- Evaluation of `Φ.eulerWeight a ha` on a ray weight `Φ.coxRayWeight ρ`. -/
@[grind =] theorem eulerWeight_coxRayWeight (Φ : Fan i) {R : Type*} [CommRing R]
    (a : Φ.Ray → R) (ha : Φ.IsRayRelation R a) (ρ : Φ.Ray) :
    Φ.eulerWeight a ha (Φ.coxRayWeight ρ) = a ρ := by simp

/-- Over any `ℤ`-torsion-free ring `R`, `Φ.eulerWeight a ha` annihilates every torsion class
`α : Φ.ToricClassGroup`. -/
theorem eulerWeight_eq_zero_of_isOfFinAddOrder (Φ : Fan i) {R : Type*} [CommRing R]
    [NoZeroSMulDivisors ℤ R] (a : Φ.Ray → R) (ha : Φ.IsRayRelation R a) {α : Φ.ToricClassGroup}
    (hα : IsOfFinAddOrder α) : Φ.eulerWeight a ha α = 0 := by
  obtain ⟨n, hn, hnα⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hα
  have hsmul : (n : ℤ) • Φ.eulerWeight a ha α = 0 := by
    rw [natCast_zsmul, ← map_nsmul, hnα, map_zero]
  exact (smul_eq_zero.1 hsmul).resolve_left (Nat.cast_ne_zero.2 hn.ne')

/-- Compatibility of `Φ.eulerWeight` with scalar extension `ℤ → R` of an integral ray relation. -/
theorem eulerWeight_intCast (Φ : Fan i) {a : Φ.Ray → ℤ}
    (ha : Φ.IsRayRelation ℤ a) (R : Type*) [CommRing R] (α : Φ.ToricClassGroup) :
    Φ.eulerWeight (fun ρ ↦ (a ρ : R)) (ha.intCast R) α = (Φ.eulerWeight a ha α : R) := by
  obtain ⟨D, rfl⟩ := Φ.toToricClassGroup_surjective α; simp [Finsupp.sum]

private noncomputable def eulerWeightEvalLinearMap (Φ : Fan i) (R : Type*) [CommRing R]
    (α : Φ.ToricClassGroup) : Φ.rayRelationSubmodule R →ₗ[R] R where
  toFun a := Φ.eulerWeight a.val (Φ.mem_rayRelationSubmodule_iff.1 a.property) α
  map_add' _ _ := by
    obtain ⟨D, hD⟩ := Φ.toToricClassGroup_surjective α; rw [← hD]
    simp [Finsupp.sum, Finset.sum_add_distrib]
  map_smul' _ _ := by
    obtain ⟨D, hD⟩ := Φ.toToricClassGroup_surjective α; rw [← hD]
    simp only [eulerWeight_toToricClassGroup, RingHom.id_apply, Finsupp.sum, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] private theorem eulerWeightEvalLinearMap_apply (Φ : Fan i) (R : Type*) [CommRing R]
    (α : Φ.ToricClassGroup) (a : Φ.rayRelationSubmodule R) :
    Φ.eulerWeightEvalLinearMap R α a =
      Φ.eulerWeight a.val (Φ.mem_rayRelationSubmodule_iff.1 a.property) α := (rfl)

end RayRelationsAndEulerWeights

/-! ### 2. Radial Derivations, Generalized Euler's Formula, `Lie(G)`, and `S · Lie(G)` -/

section RadialDerivationsAndEulerKernel

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The *radial derivation* `∑_ρ a(ρ) x_ρ ∂/∂x_ρ` on `Φ.CoxRing R` associated with `a : Φ.Ray → R`,
sending each coordinate `X ρ` to `a ρ • X ρ`. -/
noncomputable def radialDerivation (Φ : Fan i) {R : Type*} [CommSemiring R] (a : Φ.Ray → R) :
    Derivation R (Φ.CoxRing R) (Φ.CoxRing R) :=
  MvPolynomial.mkDerivation R (fun ρ ↦ a ρ • MvPolynomial.X ρ)

/-- Definitional expansion of `Φ.radialDerivation a`. -/
theorem radialDerivation_def (Φ : Fan i) {R : Type*} [CommSemiring R] (a : Φ.Ray → R) :
    Φ.radialDerivation a = MvPolynomial.mkDerivation R (fun ρ ↦ a ρ • MvPolynomial.X ρ) := (rfl)

/-- Action of `Φ.radialDerivation a` on a ray variable `MvPolynomial.X ρ`. -/
@[simp, grind =] theorem radialDerivation_X (Φ : Fan i) {R : Type*} [CommSemiring R]
    (a : Φ.Ray → R) (ρ : Φ.Ray) :
    Φ.radialDerivation a (MvPolynomial.X ρ) = a ρ • MvPolynomial.X ρ := by
  rw [radialDerivation_def, MvPolynomial.mkDerivation_X]

private theorem radialDerivation_eq_sum_smul_pderiv (Φ : Fan i) {R : Type*} [CommSemiring R]
    (a : Φ.Ray → R) : Φ.radialDerivation a = (let _ := Fintype.ofFinite Φ.Ray
      ∑ ρ : Φ.Ray, (a ρ • MvPolynomial.X ρ : Φ.CoxRing R) • MvPolynomial.pderiv ρ) := by
  classical
  let _ := Fintype.ofFinite Φ.Ray; apply MvPolynomial.derivation_ext; intro ν; dsimp only
  rw [radialDerivation_X, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap,
    LinearMap.sum_apply, Finset.sum_eq_single ν]
  · simp
  · exact fun _ _ hρν ↦ by simp [MvPolynomial.pderiv_X_of_ne hρν.symm]
  · exact fun hν ↦ absurd (Finset.mem_univ ν) hν

/-- Pointwise partial-derivative expansion
`Φ.radialDerivation a f = ∑_ρ (a ρ • X ρ) * pderiv ρ f`. -/
theorem radialDerivation_eq_sum_pderiv (Φ : Fan i) {R : Type*} [CommSemiring R]
    (a : Φ.Ray → R) (f : Φ.CoxRing R) : Φ.radialDerivation a f = (let _ := Fintype.ofFinite Φ.Ray
      ∑ ρ : Φ.Ray, (a ρ • MvPolynomial.X ρ) * MvPolynomial.pderiv ρ f) := by
  let _ := Fintype.ofFinite Φ.Ray
  rw [Φ.radialDerivation_eq_sum_smul_pderiv a, ← Derivation.coeFn_coe,
    Derivation.coe_sum_linearMap, LinearMap.sum_apply]; rfl

/-- Action of `Φ.radialDerivation a` on a monomial `MvPolynomial.monomial b r`. -/
@[simp, grind =] theorem radialDerivation_monomial (Φ : Fan i) {R : Type*} [CommSemiring R]
    (a : Φ.Ray → R) (b : Φ.Ray →₀ ℕ) (r : R) :
    Φ.radialDerivation a (MvPolynomial.monomial b r) =
      (b.sum fun ρ k ↦ k • a ρ) • MvPolynomial.monomial b r := by
  let _ := Fintype.ofFinite Φ.Ray
  rw [Φ.radialDerivation_eq_sum_pderiv a, b.sum_fintype _ (fun ρ ↦ zero_smul ℕ (a ρ)),
    Finset.sum_smul]; dsimp only
  exact Finset.sum_congr rfl fun ρ _ ↦ by
    rw [Algebra.smul_mul_assoc, MvPolynomial.X_mul_pderiv_monomial, smul_comm (a ρ), ← smul_assoc]

/-- `Φ.radialDerivation` bundled as an `R`-linear map into derivations of `Φ.CoxRing R`. -/
noncomputable def radialDerivationLinearMap (Φ : Fan i) (R : Type*) [CommSemiring R] :
    (Φ.Ray → R) →ₗ[R] Derivation R (Φ.CoxRing R) (Φ.CoxRing R) where
  toFun := Φ.radialDerivation
  map_add' _ _ := by apply MvPolynomial.derivation_ext; intro ρ; simp [add_smul]
  map_smul' _ _ := by apply MvPolynomial.derivation_ext; intro ρ; simp [mul_smul]

/-- Pointwise evaluation of `Φ.radialDerivationLinearMap R`. -/
theorem radialDerivationLinearMap_def (Φ : Fan i) (R : Type*) [CommSemiring R]
    (a : Φ.Ray → R) : Φ.radialDerivationLinearMap R a = Φ.radialDerivation a := (rfl)

/-- `Φ.radialDerivationLinearMap R` applies `Φ.radialDerivation`. -/
@[simp, grind =] theorem radialDerivationLinearMap_apply (Φ : Fan i) (R : Type*) [CommSemiring R]
    (a : Φ.Ray → R) : Φ.radialDerivationLinearMap R a = Φ.radialDerivation a := (rfl)

/-- `Φ.radialDerivation` is injective over any commutative semiring `R`. -/
theorem radialDerivation_injective (Φ : Fan i) {R : Type*} [CommSemiring R] :
    Function.Injective (Φ.radialDerivation (R := R)) := by
  classical
  intro a₁ a₂ h; ext ρ; have hX := Derivation.congr_fun h (MvPolynomial.X ρ)
  rw [radialDerivation_X, radialDerivation_X] at hX
  simpa [MvPolynomial.X] using congrArg (fun p : Φ.CoxRing R ↦ p.coeff (Finsupp.single ρ 1)) hX

/-- All radial derivations on `Φ.CoxRing R` pairwise Lie-commute. -/
@[simp, grind =] theorem lie_radialDerivation (Φ : Fan i) {R : Type*} [CommRing R]
    (a b : Φ.Ray → R) : ⁅Φ.radialDerivation a, Φ.radialDerivation b⁆ = 0 := by
  apply MvPolynomial.derivation_ext; intro ρ
  simp only [Derivation.commutator_apply, radialDerivation_X, Derivation.map_smul, smul_smul,
    mul_comm (b ρ) (a ρ), sub_self, zero_apply]

/-- **Generalized Euler's Formula**: for any ray relation `a : Φ.Ray → R` and any `α`-homogeneous
polynomial `f ∈ Φ.coxHomogeneousSubmodule R α`,
`Φ.radialDerivation a f = Φ.eulerWeight a ha α • f`. -/
theorem radialDerivation_eq_eulerWeight_smul (Φ : Fan i) {R : Type*} [CommRing R]
    (a : Φ.Ray → R) (ha : Φ.IsRayRelation R a) {α : Φ.ToricClassGroup} {f : Φ.CoxRing R}
    (hf : f ∈ Φ.coxHomogeneousSubmodule R α) :
    Φ.radialDerivation a f = Φ.eulerWeight a ha α • f := by
  have hhom := Φ.mem_coxHomogeneousSubmodule_iff.1 hf
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b hb ↦ by
    rw [radialDerivation_monomial, ← Φ.eulerWeight_coxDegreeHom a ha b, hhom b hb]

/-- The `R`-submodule `Lie(G)_R` of derivations on `Φ.CoxRing R` spanned by radial derivations of
`R`-valued ray relations. -/
noncomputable def lieAlgebraSpan (Φ : Fan i) (R : Type*) [CommRing R] :
    Submodule R (Derivation R (Φ.CoxRing R) (Φ.CoxRing R)) :=
  (Φ.rayRelationSubmodule R).map (Φ.radialDerivationLinearMap R)

/-- Definitional expansion of `Φ.lieAlgebraSpan R`. -/
theorem lieAlgebraSpan_def (Φ : Fan i) (R : Type*) [CommRing R] :
    Φ.lieAlgebraSpan R = (Φ.rayRelationSubmodule R).map (Φ.radialDerivationLinearMap R) := (rfl)

/-- Membership criterion for `Φ.lieAlgebraSpan R`. -/
@[grind =] theorem mem_lieAlgebraSpan_iff (Φ : Fan i) {R : Type*} [CommRing R]
    {D : Derivation R (Φ.CoxRing R) (Φ.CoxRing R)} :
    D ∈ Φ.lieAlgebraSpan R ↔ ∃ a : Φ.Ray → R, Φ.IsRayRelation R a ∧ Φ.radialDerivation a = D := by
  simp [lieAlgebraSpan_def]

/-- A radial derivation `Φ.radialDerivation a` lies in `Φ.lieAlgebraSpan R` iff `a` is a ray
relation. -/
@[simp, grind =] theorem radialDerivation_mem_lieAlgebraSpan_iff (Φ : Fan i) {R : Type*}
    [CommRing R] {a : Φ.Ray → R} :
    Φ.radialDerivation a ∈ Φ.lieAlgebraSpan R ↔ Φ.IsRayRelation R a := by
  rw [mem_lieAlgebraSpan_iff]
  exact ⟨fun ⟨_, hb, hEq⟩ ↦ Φ.radialDerivation_injective hEq ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩

private noncomputable def rayRelationEquivLieAlgebraSpan (Φ : Fan i) (R : Type*) [CommRing R] :
    Φ.rayRelationSubmodule R ≃ₗ[R] Φ.lieAlgebraSpan R :=
  Submodule.equivMapOfInjective (Φ.radialDerivationLinearMap R) Φ.radialDerivation_injective
    (Φ.rayRelationSubmodule R)

@[simp] private theorem coe_rayRelationEquivLieAlgebraSpan_apply (Φ : Fan i) (R : Type*)
    [CommRing R] (a : Φ.rayRelationSubmodule R) :
    (Φ.rayRelationEquivLieAlgebraSpan R a : Derivation R (Φ.CoxRing R) (Φ.CoxRing R)) =
      Φ.radialDerivation a.val := Φ.radialDerivationLinearMap_apply R a.val

/-- Every two derivations in `Φ.lieAlgebraSpan R` commute under the Lie bracket. -/
theorem lie_eq_zero_of_mem_lieAlgebraSpan (Φ : Fan i) {R : Type*} [CommRing R]
    {X Y : Derivation R (Φ.CoxRing R) (Φ.CoxRing R)}
    (hX : X ∈ Φ.lieAlgebraSpan R) (hY : Y ∈ Φ.lieAlgebraSpan R) : ⁅X, Y⁆ = 0 := by
  obtain ⟨a, _, rfl⟩ := Φ.mem_lieAlgebraSpan_iff.1 hX
  obtain ⟨b, _, rfl⟩ := Φ.mem_lieAlgebraSpan_iff.1 hY
  exact Φ.lie_radialDerivation a b

/-- The `Φ.CoxRing R`-submodule `S · Lie(G)` of derivations generated by `Φ.lieAlgebraSpan R`
(the kernel of the toric Euler sequence). -/
noncomputable def radialModule (Φ : Fan i) (R : Type*) [CommRing R] :
    Submodule (Φ.CoxRing R) (Derivation R (Φ.CoxRing R) (Φ.CoxRing R)) :=
  Submodule.span (Φ.CoxRing R) (Φ.lieAlgebraSpan R : Set (Derivation R (Φ.CoxRing R) (Φ.CoxRing R)))

/-- Definitional expansion of `Φ.radialModule R`. -/
theorem radialModule_def (Φ : Fan i) (R : Type*) [CommRing R] : Φ.radialModule R =
    Submodule.span (Φ.CoxRing R)
      (Φ.lieAlgebraSpan R : Set (Derivation R (Φ.CoxRing R) (Φ.CoxRing R))) := (rfl)

/-- For any ray relation `a`, `Φ.radialDerivation a` belongs to `Φ.radialModule R`. -/
theorem radialDerivation_mem_radialModule (Φ : Fan i) {R : Type*} [CommRing R]
    {a : Φ.Ray → R} (ha : Φ.IsRayRelation R a) : Φ.radialDerivation a ∈ Φ.radialModule R :=
  Submodule.subset_span (Φ.radialDerivation_mem_lieAlgebraSpan_iff.2 ha)

private theorem radialModule_eq_span_radialDerivation (Φ : Fan i) (R : Type*) [CommRing R] :
    Φ.radialModule R = Submodule.span (Φ.CoxRing R)
      (Φ.radialDerivation '' {a : Φ.Ray → R | Φ.IsRayRelation R a}) := by
  rw [radialModule_def, lieAlgebraSpan_def]; rfl

/-- Explicit `Φ.CoxRing R`-linear combination membership criterion for `Φ.radialModule R`. -/
theorem mem_radialModule_iff (Φ : Fan i) {R : Type*} [CommRing R]
    {D : Derivation R (Φ.CoxRing R) (Φ.CoxRing R)} :
    D ∈ Φ.radialModule R ↔ ∃ c : Φ.rayRelationSubmodule R →₀ Φ.CoxRing R,
      c.sum (fun a f ↦ f • Φ.radialDerivation a.val) = D := by
  have himg : (Φ.radialDerivation '' {a : Φ.Ray → R | Φ.IsRayRelation R a}) =
      Set.range (fun a : Φ.rayRelationSubmodule R ↦ Φ.radialDerivation a.val) := by
    ext E; exact ⟨fun ⟨a, ha, hE⟩ ↦ ⟨⟨a, ha⟩, hE⟩, fun ⟨a, hE⟩ ↦ ⟨a.val, a.property, hE⟩⟩
  rw [Φ.radialModule_eq_span_radialDerivation R, himg, Finsupp.mem_span_range_iff_exists_finsupp]

end RadialDerivationsAndEulerKernel

/-! ### 3. Characteristic-Zero Dimension Formula and Free Bases of `Lie(G)` and `S · Lie(G)` -/

section CharacteristicZeroBases

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private lemma rat_mul_eq_intCast_of_den_dvd {q : ℚ} {d : ℕ} (hdvd : q.den ∣ d) :
    (d : ℚ) * q = ((q.num * ((d / q.den : ℕ) : ℤ) : ℤ) : ℚ) := by
  have hnat : ((d / q.den : ℕ) : ℚ) * (q.den : ℚ) = (d : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  apply mul_right_cancel₀ (Nat.cast_ne_zero.2 q.den_nz : (q.den : ℚ) ≠ 0)
  rw [mul_assoc, Rat.mul_den_eq_num, ← hnat, Int.cast_mul, Int.cast_natCast]; ring

private noncomputable def rayCoordMap (Φ : Fan i) (R : Type*) [CommRing R]
    {ιN : Type*} (bN : Module.Basis ιN ℤ N) : (Φ.Ray → R) →ₗ[R] (ιN → R) :=
  let _ := Fintype.ofFinite Φ.Ray
  { toFun := fun a j ↦ ∑ ρ : Φ.Ray, bN.coord j (Φ.rayGenerator ρ) • a ρ
    map_add' := fun _ _ ↦ by ext j; simp [smul_add, Finset.sum_add_distrib]
    map_smul' := fun r a ↦ by
      ext j; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, zsmul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring }

private theorem ker_rayCoordMap (Φ : Fan i) (R : Type*) [CommRing R]
    {ιN : Type*} [Finite ιN] (bN : Module.Basis ιN ℤ N) :
    LinearMap.ker (Φ.rayCoordMap R bN) = Φ.rayRelationSubmodule R := by
  let _ := Fintype.ofFinite Φ.Ray; let _ := Fintype.ofFinite ιN; ext a
  rw [LinearMap.mem_ker, mem_rayRelationSubmodule_iff, Φ.isRayRelation_fintype_iff, funext_iff]
  refine ⟨fun hj m ↦ ?_, fun hm j ↦ hm (bN.coord j).toAddMonoidHom⟩
  have hm_exp (ρ : Φ.Ray) :
      m (Φ.rayGenerator ρ) = ∑ j : ιN, m (bN j) * bN.coord j (Φ.rayGenerator ρ) := by
    conv_lhs => rw [← bN.sum_repr (Φ.rayGenerator ρ)]
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [bN.coord_apply, mul_comm]
  calc ∑ ρ : Φ.Ray, m (Φ.rayGenerator ρ) • a ρ
    _ = ∑ ρ : Φ.Ray, ∑ j : ιN, m (bN j) • (bN.coord j (Φ.rayGenerator ρ) • a ρ) :=
        Finset.sum_congr rfl fun ρ _ ↦ by
          rw [hm_exp ρ, Finset.sum_smul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _
    _ = ∑ j : ιN, m (bN j) • (Φ.rayCoordMap R bN a j) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum.symm
    _ = 0 := by simp [hj]

private theorem rayCoordMap_rat_surjective {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    {ιN : Type*} [Finite ιN] (bN : Module.Basis ιN ℤ N) :
    Function.Surjective (Φ.rayCoordMap ℚ bN) := by
  classical
  let _ := Fintype.ofFinite Φ.Ray; let _ := Fintype.ofFinite ιN
  rw [← LinearMap.range_eq_top]; by_contra hlt
  obtain ⟨f, hf_ne, hf_bot⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hlt) inferInstance
  let bV : Module.Basis ιN ℝ V := Φ.lattice.isBaseChange.basis bN
  let φ : V →ₗ[ℝ] ℝ := ∑ j : ιN, (f (Pi.single j 1) : ℝ) • bV.coord j
  -- Step 1: Annihilation on the `ℚ`-ray coordinate columns forces `φ` to vanish on all rays.
  have hφ_ray (ρ : Φ.Ray) : φ (i (Φ.rayGenerator ρ)) = 0 := by
    have hf0 : f (Φ.rayCoordMap ℚ bN (Pi.single ρ 1)) = 0 :=
      (Submodule.mem_bot ℚ).1 (hf_bot ▸ Submodule.mem_map_of_mem ⟨Pi.single ρ 1, rfl⟩)
    rw [show Φ.rayCoordMap ℚ bN (Pi.single ρ 1) =
      ∑ j : ιN, (bN.coord j (Φ.rayGenerator ρ) : ℚ) • Pi.single j 1 by
        ext j; simp [rayCoordMap, Pi.single_apply], map_sum] at hf0
    have hf0' : (∑ j : ιN, (bN.coord j (Φ.rayGenerator ρ) : ℚ) * f (Pi.single j 1)) = 0 := by
      simpa only [map_smul, smul_eq_mul] using hf0
    have hexp : i (Φ.rayGenerator ρ) = ∑ j : ιN, (bN.coord j (Φ.rayGenerator ρ) : ℝ) • bV j := by
      conv_lhs => rw [← bN.sum_repr (Φ.rayGenerator ρ)]
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hbV : bV j = i (bN j) := by simpa using Φ.lattice.isBaseChange.basis_apply bN j
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, hbV, ← bN.coord_apply]
    have hcast : (∑ j : ιN, (bN.coord j (Φ.rayGenerator ρ) : ℝ) * (f (Pi.single j 1) : ℝ)) = 0 := by
      exact_mod_cast hf0'
    rw [hexp, map_sum]; refine (Finset.sum_congr rfl fun _ _ ↦ ?_).trans hcast
    simp [φ, bV.coord_apply, Finsupp.single_apply]
  -- Step 2: By `Φ.HasSpanningRays`, `φ = 0`, contradicting `f ≠ 0`.
  have hker : Submodule.span ℝ (Set.range (i ∘ Φ.rayGenerator)) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le, Set.range_subset_iff]; exact hφ_ray
  rw [Φ.hasSpanningRays_def.1 hspan, top_le_iff] at hker
  refine hf_ne ((Pi.basisFun ℚ ιN).ext fun j ↦ ?_)
  rw [Pi.basisFun_apply, LinearMap.zero_apply]
  have h0 : φ (bV j) = 0 := LinearMap.mem_ker.1 (hker ▸ Submodule.mem_top)
  simpa [φ, bV.coord_apply, Finsupp.single_apply] using h0

private theorem rayCoordMap_surjective_of_charZero {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (K : Type*) [Field K] [CharZero K] {ιN : Type*} [Finite ιN] (bN : Module.Basis ιN ℤ N) :
    Function.Surjective (Φ.rayCoordMap K bN) := by
  classical
  let _ := Fintype.ofFinite Φ.Ray; let _ := Fintype.ofFinite ιN
  intro w; rw [← LinearMap.mem_range, show w = ∑ j : ιN, w j • (Pi.single j 1 : ιN → K) by
    ext j; simp [Pi.single_apply]]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (w j) ?_
  obtain ⟨aQ, haQ⟩ := rayCoordMap_rat_surjective hspan bN (Pi.single j 1)
  refine ⟨fun ρ ↦ (aQ ρ : K), funext fun k ↦ ?_⟩
  have hk := congrFun haQ k
  simp only [rayCoordMap, LinearMap.coe_mk, AddHom.coe_mk, zsmul_eq_mul] at hk ⊢
  calc ∑ ρ : Φ.Ray, (bN.coord k (Φ.rayGenerator ρ) : K) * (aQ ρ : K)
    _ = ((∑ ρ : Φ.Ray, (bN.coord k (Φ.rayGenerator ρ) : ℚ) * aQ ρ : ℚ) : K) := by push_cast; rfl
    _ = (((Pi.single j (1 : ℚ) : ιN → ℚ) k : ℚ) : K) := by rw [hk]
    _ = (Pi.single j (1 : K) : ιN → K) k := by simp [Pi.single_apply, apply_ite]

private theorem finrank_rayRelationSubmodule_eq_finrank_rat_toricClassGroup {Φ : Fan i}
    (hspan : Φ.HasSpanningRays) (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (Φ.rayRelationSubmodule K) =
      Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricClassGroup) := by
  let _ := Fintype.ofFinite Φ.Ray; let _ := Φ.lattice.free; let _ := Φ.lattice.finite
  let bN := Module.Free.chooseBasis ℤ N
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ N)
  have hrn := LinearMap.finrank_range_add_finrank_ker (Φ.rayCoordMap K bN)
  rw [LinearMap.range_eq_top.2 (rayCoordMap_surjective_of_charZero hspan K bN), finrank_top,
    Φ.ker_rayCoordMap K bN, Module.finrank_pi, Module.finrank_pi] at hrn
  have hN := Module.finrank_eq_card_chooseBasisIndex ℤ N
  have hRay : Nat.card Φ.Ray = Fintype.card Φ.Ray := Nat.card_eq_fintype_card
  have hcl := Φ.finrank_rat_toricClassGroup_add_finrank_eq hspan; omega

/-- Over a characteristic-zero field `K`, when `Φ.HasSpanningRays`, the dimension of
`Φ.lieAlgebraSpan K` equals `Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricClassGroup)`. -/
theorem finrank_lieAlgebraSpan_eq_finrank_rat_toricClassGroup {Φ : Fan i}
    (hspan : Φ.HasSpanningRays) (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (Φ.lieAlgebraSpan K) = Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricClassGroup) :=
  (Φ.rayRelationEquivLieAlgebraSpan K).finrank_eq.symm.trans
    (Φ.finrank_rayRelationSubmodule_eq_finrank_rat_toricClassGroup hspan K)

private theorem exists_pos_nat_mul_eq_int_rayRelation (Φ : Fan i) {a : Φ.Ray → ℚ}
    (ha : Φ.IsRayRelation ℚ a) : ∃ d : ℕ, 0 < d ∧ ∃ z : Φ.Ray → ℤ, Φ.IsRayRelation ℤ z ∧
      ∀ ρ : Φ.Ray, (d : ℚ) * a ρ = (z ρ : ℚ) := by
  let _ := Fintype.ofFinite Φ.Ray; let d : ℕ := ∏ ρ : Φ.Ray, (a ρ).den
  let z : Φ.Ray → ℤ := fun ρ ↦ (a ρ).num * ((d / (a ρ).den : ℕ) : ℤ)
  have hz_eq (ρ : Φ.Ray) : (d : ℚ) * a ρ = (z ρ : ℚ) :=
    rat_mul_eq_intCast_of_den_dvd (Finset.dvd_prod_of_mem (fun ν ↦ (a ν).den) (Finset.mem_univ ρ))
  refine ⟨d, Finset.prod_pos fun ρ _ ↦ (a ρ).den_pos, z, Φ.isRayRelation_fintype_iff.2 fun m ↦ ?_,
    hz_eq⟩
  apply Int.cast_injective (α := ℚ); rw [Int.cast_sum, Int.cast_zero]
  have hsum : (∑ ρ : Φ.Ray, ((m (Φ.rayGenerator ρ) • z ρ : ℤ) : ℚ)) =
      (d : ℚ) * ∑ ρ : Φ.Ray, m (Φ.rayGenerator ρ) • a ρ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [zsmul_eq_mul, Int.cast_id, Int.cast_mul, ← hz_eq ρ, zsmul_eq_mul]; ring
  rw [hsum, (Φ.isRayRelation_fintype_iff.1 ha) m, mul_zero]

/-- Any `ℤ`-basis of `Φ.intRayRelationSubgroup` spans `Φ.rayRelationSubmodule ℚ` over `ℚ`. -/
theorem span_rat_intRayRelationBasis (Φ : Fan i) {ι : Type*}
    (b : Module.Basis ι ℤ Φ.intRayRelationSubgroup) :
    Submodule.span ℚ (Set.range fun j : ι ↦ fun ρ : Φ.Ray ↦ ((b j).val ρ : ℚ)) =
      Φ.rayRelationSubmodule ℚ := by
  refine le_antisymm (Submodule.span_le.2 fun _ ⟨j, hj⟩ ↦ hj ▸
      ((b j).property).intCast ℚ) fun a ha ↦ ?_
  obtain ⟨d, hd_pos, z, hz, hdz⟩ := Φ.exists_pos_nat_mul_eq_int_rayRelation ha
  let zSub : Φ.intRayRelationSubgroup := ⟨z, hz⟩
  have hz_repr : z = (b.repr zSub).sum fun j c ↦ c • (b j).val := by
    have hsub := congrArg Φ.intRayRelationSubgroup.subtype (b.linearCombination_repr zSub).symm
    rwa [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hsub
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd_pos.ne'
  have ha_eq : a = (b.repr zSub).sum fun j c ↦
      ((d : ℚ)⁻¹ * (c : ℚ)) • (fun ρ : Φ.Ray ↦ ((b j).val ρ : ℚ)) := by
    ext ρ; rw [show a ρ = (d : ℚ)⁻¹ * (z ρ : ℚ) by rw [← hdz ρ, inv_mul_cancel_left₀ hd_ne],
      hz_repr, Finsupp.sum, Finsupp.sum, Finset.sum_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum, mul_assoc]
  rw [ha_eq, Finsupp.sum]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private theorem linearIndependent_charZero_of_intBasis (Φ : Fan i) (K : Type*) [Field K]
    [CharZero K] {ι : Type*} (b : Module.Basis ι ℤ Φ.intRayRelationSubgroup) :
    LinearIndependent K (fun j : ι ↦ (fun ρ : Φ.Ray ↦ ((b j).val ρ : K))) := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  have hbZ : LinearIndependent ℤ (fun j : ι ↦ (b j).val) :=
    b.linearIndependent.map' Φ.intRayRelationSubgroup.toIntSubmodule.subtype
      (Submodule.ker_subtype _)
  have htmul := Module.Flat.linearIndependent_one_tmul (S := K) hbZ
  let φ : K ⊗[ℤ] (Φ.Ray → ℤ) →ₗ[K] (Φ.Ray → K) := TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c ↦ { toFun := fun a ρ ↦ c * (a ρ : K)
                         map_add' := fun _ _ ↦ by ext ρ; simp [mul_add]
                         map_smul' := fun _ _ ↦ by ext ρ; simp [mul_left_comm] }
      map_add' := fun _ _ ↦ by ext a ρ; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext a ρ; simp [mul_assoc] }
  let eZ := Pi.basisFun ℤ Φ.Ray; let eK := Pi.basisFun K Φ.Ray
  have heq : φ = ((eZ.baseChange K).equiv eK (Equiv.refl Φ.Ray)).toLinearMap :=
    (eZ.baseChange K).ext fun ρ ↦ by
      have hφb : φ (1 ⊗ₜ[ℤ] eZ ρ) = eK ρ := by
        ext ν; simp [φ, eZ, eK, Pi.basisFun_apply, Pi.single_apply]
      rw [Module.Basis.baseChange_apply, hφb, LinearEquiv.coe_toLinearMap,
        ← Module.Basis.baseChange_apply K eZ ρ, Module.Basis.equiv_apply, Equiv.refl_apply]
  have hmap := htmul.map' φ (LinearMap.ker_eq_bot.2 (heq ▸ LinearEquiv.injective _))
  have hcomp : (φ ∘ fun j : ι ↦ (1 : K) ⊗ₜ[ℤ] (b j).val) = fun j ρ ↦ ((b j).val ρ : K) := by
    ext j ρ; simp [φ]
  rwa [hcomp] at hmap

private theorem span_charZero_intRayRelationBasis (Φ : Fan i) (K : Type*) [Field K] [CharZero K]
    {ι : Type*} (b : Module.Basis ι ℤ Φ.intRayRelationSubgroup) :
    Submodule.span K (Set.range fun j : ι ↦
      (⟨fun ρ ↦ ((b j).val ρ : K), ((b j).property).intCast K⟩ : Φ.rayRelationSubmodule K)) =
          ⊤ := by
  classical
  let _ := Fintype.ofFinite Φ.Ray; let e := Module.Basis.ofVectorSpace ℚ K
  rw [eq_top_iff]; rintro ⟨a, ha⟩ _
  -- Step 1: Decompose each `K`-valued ray relation along a `ℚ`-basis `e` of `K`.
  let S := Finset.univ.biUnion fun ρ : Φ.Ray ↦ (e.repr (a ρ)).support
  have ha_rat (κ : Module.Basis.ofVectorSpaceIndex ℚ K) :
      Φ.IsRayRelation ℚ (fun ρ ↦ e.repr (a ρ) κ) := Φ.isRayRelation_fintype_iff.2 fun m ↦ by
    simpa only [map_sum, map_zsmul, map_zero, Module.Basis.coord_apply] using
      congrArg (e.coord κ) ((Φ.isRayRelation_fintype_iff.1 ha) m)
  have ha_sum : (⟨a, ha⟩ : Φ.rayRelationSubmodule K) = ∑ κ ∈ S, e κ •
      (⟨fun ρ ↦ (e.repr (a ρ) κ : K), (ha_rat κ).ringHom (algebraMap ℚ K)⟩ :
        Φ.rayRelationSubmodule K) := by
    apply (Φ.rayRelationSubmodule K).subtype_injective; rw [map_sum]; ext ρ
    simp only [Submodule.subtype_apply, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [← e.linearCombination_repr (a ρ)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_subset
      (Finset.subset_biUnion_of_mem (fun ν : Φ.Ray ↦ (e.repr (a ν)).support) (Finset.mem_univ ρ))]
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [Rat.smul_def, mul_comm]
    · exact fun _ _ hκ ↦ by rw [Finsupp.notMem_support_iff.1 hκ, zero_smul]
  -- Step 2: Expand each `ℚ`-component in the `ℤ`-basis `b` and lift to `K`.
  rw [ha_sum]; refine Submodule.sum_mem _ fun κ _ ↦ Submodule.smul_mem _ (e κ) ?_
  have hmemQ : (fun ρ ↦ e.repr (a ρ) κ) ∈
      Submodule.span ℚ (Set.range fun j : ι ↦ fun ρ : Φ.Ray ↦ ((b j).val ρ : ℚ)) :=
    (Φ.span_rat_intRayRelationBasis b).symm ▸ ha_rat κ
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmemQ
  have hcast : (⟨fun ρ ↦ (e.repr (a ρ) κ : K), (ha_rat κ).ringHom (algebraMap ℚ K)⟩ :
      Φ.rayRelationSubmodule K) =
      c.sum fun j q ↦ (q : K) • ⟨fun ρ ↦ ((b j).val ρ : K), ((b j).property).intCast K⟩ := by
    apply (Φ.rayRelationSubmodule K).subtype_injective; rw [Finsupp.sum, map_sum]; ext ρ
    have hcρ := congrFun hc ρ
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcρ
    simp only [Submodule.subtype_apply, ← hcρ, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  rw [hcast, Finsupp.sum]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private noncomputable def rayRelationSubmoduleBasis (Φ : Fan i) (K : Type*) [Field K] [CharZero K]
    {ι : Type*} (b : Module.Basis ι ℤ Φ.intRayRelationSubgroup) :
    Module.Basis ι K (Φ.rayRelationSubmodule K) :=
  let u : ι → Φ.rayRelationSubmodule K :=
      fun j ↦ ⟨fun ρ ↦ ((b j).val ρ : K), ((b j).property).intCast K⟩
  have hli : LinearIndependent K ((Φ.rayRelationSubmodule K).subtype ∘ u) :=
    Φ.linearIndependent_charZero_of_intBasis K b
  Module.Basis.mk (LinearIndependent.of_comp (Φ.rayRelationSubmodule K).subtype hli)
    (Φ.span_charZero_intRayRelationBasis K b).ge

@[simp] private theorem coe_rayRelationSubmoduleBasis_apply (Φ : Fan i) (K : Type*) [Field K]
    [CharZero K] {ι : Type*} (b : Module.Basis ι ℤ Φ.intRayRelationSubgroup) (j : ι) :
    (Φ.rayRelationSubmoduleBasis K b j : Φ.Ray → K) = fun ρ ↦ ((b j).val ρ : K) := by
  simp [rayRelationSubmoduleBasis]

/-- Over a characteristic-zero field `K`, any `ℤ`-basis `b` of `Φ.intRayRelationSubgroup` maps via
`Φ.radialDerivation` to a `K`-basis of `Φ.lieAlgebraSpan K`. -/
noncomputable def lieAlgebraSpanBasis (Φ : Fan i) (K : Type*) [Field K] [CharZero K]
    {ι : Type*} (b : Module.Basis ι ℤ Φ.intRayRelationSubgroup) :
    Module.Basis ι K (Φ.lieAlgebraSpan K) :=
  (Φ.rayRelationSubmoduleBasis K b).map (Φ.rayRelationEquivLieAlgebraSpan K)

/-- Underlying derivation of `Φ.lieAlgebraSpanBasis K b j`. -/
@[simp, grind =] theorem coe_lieAlgebraSpanBasis_apply (Φ : Fan i) (K : Type*) [Field K]
    [CharZero K] {ι : Type*} (b : Module.Basis ι ℤ Φ.intRayRelationSubgroup) (j : ι) :
    (Φ.lieAlgebraSpanBasis K b j : Derivation K (Φ.CoxRing K) (Φ.CoxRing K)) =
      Φ.radialDerivation (fun ρ ↦ ((b j).val ρ : K)) := by simp [lieAlgebraSpanBasis]

private theorem linearIndependent_radialModuleBasis_family (Φ : Fan i) (K : Type*) [Field K]
    [CharZero K] {ι : Type*} (b : Module.Basis ι ℤ Φ.intRayRelationSubgroup) :
    LinearIndependent (Φ.CoxRing K) fun j : ι ↦
      (⟨Φ.radialDerivation (fun ρ ↦ ((b j).val ρ : K)),
        Φ.radialDerivation_mem_radialModule (((b j).property).intCast K)⟩ : Φ.radialModule K) := by
  refine linearIndependent_iff'.2 fun s f hf j hj ↦ ?_
  have hK_li := linearIndependent_iff'.1 (Φ.linearIndependent_charZero_of_intBasis K b)
  ext d; change (f j).coeff d = 0
  refine hK_li s (fun k ↦ (f k).coeff d) (funext fun ρ ↦ ?_) j hj
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hval : (∑ x ∈ s, f x • Φ.radialDerivation (fun ν ↦ ((b x).val ν : K))) = 0 := by
    simpa only [map_sum, map_smul, map_zero, Submodule.subtype_apply] using
      congrArg (Φ.radialModule K).subtype hf
  have heval := congrArg (fun D : Derivation K (Φ.CoxRing K) (Φ.CoxRing K) ↦
    (D : Φ.CoxRing K →ₗ[K] Φ.CoxRing K) (MvPolynomial.X ρ)) hval
  simp only [Derivation.coe_sum_linearMap, LinearMap.sum_apply, Derivation.coe_smul_linearMap,
    LinearMap.smul_apply, Derivation.coeFn_coe, radialDerivation_X, smul_eq_mul,
    Derivation.coe_zero_linearMap, LinearMap.zero_apply] at heval
  have hmul : (∑ x ∈ s, ((b x).val ρ : K) • f x) * MvPolynomial.X ρ = 0 := by
    rw [Finset.sum_mul, ← heval]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]
  simpa only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero,
    Pi.zero_apply] using
    congrArg (fun p : Φ.CoxRing K ↦ p.coeff d)
      ((mul_eq_zero.1 hmul).resolve_right (MvPolynomial.X_ne_zero ρ))

private theorem mem_span_radialModuleBasis_family (Φ : Fan i) (K : Type*) [Field K]
    [CharZero K] {ι : Type*} (b : Module.Basis ι ℤ Φ.intRayRelationSubgroup)
    (x : Φ.radialModule K) :
    x ∈ Submodule.span (Φ.CoxRing K) (Set.range fun j : ι ↦
      (⟨Φ.radialDerivation (fun ρ ↦ ((b j).val ρ : K)),
        Φ.radialDerivation_mem_radialModule (((b j).property).intCast K)⟩ : Φ.radialModule K)) := by
  let v : ι → Φ.radialModule K := fun j ↦ ⟨Φ.radialDerivation (fun ρ ↦ ((b j).val ρ : K)),
    Φ.radialDerivation_mem_radialModule (((b j).property).intCast K)⟩
  have hx : x.val ∈ Submodule.span (Φ.CoxRing K) (Set.range fun j ↦ (v j).val) := by
    refine (Submodule.span_le.2 fun D hD ↦ ?_) x.property
    have hD' : (⟨D, hD⟩ : Φ.lieAlgebraSpan K) ∈
        Submodule.span K (Set.range (Φ.lieAlgebraSpanBasis K b)) := by
      rw [(Φ.lieAlgebraSpanBasis K b).span_eq]; trivial
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hD'
    have hc' := congrArg (Φ.lieAlgebraSpan K).subtype hc.symm
    simp only [Finsupp.sum, map_sum, map_smul, Submodule.subtype_apply,
      coe_lieAlgebraSpanBasis_apply] at hc'
    have hD_eq : D = c.sum fun j r ↦ (MvPolynomial.C r : Φ.CoxRing K) • (v j).val :=
      hc'.trans (Finset.sum_congr rfl fun _ _ ↦ by ext f; simp [v, mul_left_comm])
    rw [hD_eq, Finsupp.sum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hmap : (Submodule.span (Φ.CoxRing K) (Set.range v)).map (Φ.radialModule K).subtype =
      Submodule.span (Φ.CoxRing K) (Set.range fun j ↦ (v j).val) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 (hmap.symm ▸ hx)
  exact Subtype.ext hyx ▸ hy

/-- Over a characteristic-zero field `K`, any `ℤ`-basis `b` of `Φ.intRayRelationSubgroup` maps via
`Φ.radialDerivation` to a free `Φ.CoxRing K`-module basis of `Φ.radialModule K`. -/
noncomputable def radialModuleBasis (Φ : Fan i) (K : Type*) [Field K] [CharZero K]
    {ι : Type*} (b : Module.Basis ι ℤ Φ.intRayRelationSubgroup) :
    Module.Basis ι (Φ.CoxRing K) (Φ.radialModule K) :=
  Module.Basis.mk (Φ.linearIndependent_radialModuleBasis_family K b)
    fun x _ ↦ Φ.mem_span_radialModuleBasis_family K b x

/-- Underlying derivation of `Φ.radialModuleBasis K b j`. -/
@[simp, grind =] theorem coe_radialModuleBasis_apply (Φ : Fan i) (K : Type*) [Field K]
    [CharZero K] {ι : Type*} (b : Module.Basis ι ℤ Φ.intRayRelationSubgroup) (j : ι) :
    (Φ.radialModuleBasis K b j : Derivation K (Φ.CoxRing K) (Φ.CoxRing K)) =
      Φ.radialDerivation (fun ρ ↦ ((b j).val ρ : K)) := by simp [radialModuleBasis]

end CharacteristicZeroBases

/-! ### 4. Nonvanishing of Euler Weights on Complete Toric Fans -/

section CompleteFanNonvanishing

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- On a complete fan `Φ`, every nonzero effective exponent `b : Φ.Ray →₀ ℕ` (`b ≠ 0`) has
infinite additive order in `Φ.ToricClassGroup`. -/
theorem IsComplete.not_isOfFinAddOrder_coxDegreeHom {Φ : Fan i} (hcomp : Φ.IsComplete)
    {b : Φ.Ray →₀ ℕ} (hb : b ≠ 0) : ¬ IsOfFinAddOrder (Φ.coxDegreeHom b) := fun hfin ↦ by
  obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hfin
  rw [← map_nsmul, coxDegreeHom_apply, toToricClassGroup_eq_zero_iff] at hk0
  obtain ⟨m, hm⟩ := hk0
  have hm_nonneg (ρ : Φ.Ray) : 0 ≤ m (Φ.rayGenerator ρ) := by
    have hρ := DFunLike.congr_fun hm ρ
    simp only [principalDivisorHom_apply, coxDivisorHom_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hρ; rw [hρ]; positivity
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : Φ.Ray, b ρ₀ ≠ 0 := by by_contra! hall; exact hb (Finsupp.ext hall)
  have hm_pos : 0 < m (Φ.rayGenerator ρ₀) := by
    have hρ₀' := DFunLike.congr_fun hm ρ₀
    simp only [principalDivisorHom_apply, coxDivisorHom_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hρ₀'; rw [hρ₀']; exact_mod_cast Nat.mul_pos hk_pos (Nat.pos_of_ne_zero hρ₀)
  obtain ⟨σ, hσ, hxσ⟩ := Φ.isComplete_iff.1 hcomp (-i (Φ.rayGenerator ρ₀))
  have hm_dual := (Φ.mem_dualSemigroup_iff_rayGenerator ⟨σ, hσ⟩ m).2 fun ρ _ ↦ hm_nonneg ρ
  have hle := (mem_dualSemigroup Φ.lattice m).1 hm_dual hxσ
  rw [map_neg, Φ.lattice.realCharacter_apply] at hle; linarith [Int.cast_pos (R := ℝ).2 hm_pos]

/-- On a complete fan `Φ`, the class-group degree `α` of any non-constant homogeneous polynomial
`f ∈ Φ.coxHomogeneousSubmodule R α` has infinite additive order. -/
theorem IsComplete.not_isOfFinAddOrder_of_mem_coxHomogeneousSubmodule {Φ : Fan i}
    (hcomp : Φ.IsComplete) {R : Type*} [CommSemiring R] {α : Φ.ToricClassGroup}
    {f : Φ.CoxRing R} (hf : f ∈ Φ.coxHomogeneousSubmodule R α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : R → Φ.CoxRing R)) : ¬ IsOfFinAddOrder α := by
  classical
  obtain ⟨b, hb_supp, hb_ne⟩ : ∃ b ∈ f.support, b ≠ 0 := by
    by_contra! hall; refine hf_nc ⟨f.coeff 0, MvPolynomial.ext _ _ fun d ↦ ?_⟩
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · rw [MvPolynomial.coeff_C, ite_eq_right hd]
      exact (not_not.1 fun hcoeff ↦ hd (hall d (MvPolynomial.mem_support_iff.2 hcoeff))).symm
  exact (Φ.mem_coxHomogeneousSubmodule_iff.1 hf b hb_supp) ▸
    hcomp.not_isOfFinAddOrder_coxDegreeHom hb_ne

private theorem not_mem_span_rat_principalDivisors_of_not_isOfFinAddOrder (Φ : Fan i)
    {D : Φ.Ray →₀ ℤ} (hα : ¬ IsOfFinAddOrder (Φ.toToricClassGroup D)) :
    (fun ρ : Φ.Ray ↦ (D ρ : ℚ)) ∉
      Submodule.span ℚ (Set.range fun m : N →+ ℤ ↦ fun ρ : Φ.Ray ↦ (m (Φ.rayGenerator ρ) : ℚ)) :=
  fun hmem ↦ by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
    let k : ℕ := ∏ m ∈ c.support, (c m).den
    let m₀ : N →+ ℤ := ∑ m ∈ c.support, ((c m).num * ((k / (c m).den : ℕ) : ℤ)) • m
    have hprin : k • D = Φ.principalDivisorHom m₀ := Finsupp.ext fun ρ ↦ Int.cast_injective
      (α := ℚ) <| by
        have hcρ := congrFun hc ρ
        simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcρ
        let evalρ : (N →+ ℤ) →+ ℤ := ⟨⟨fun m ↦ m (Φ.rayGenerator ρ), rfl⟩, fun _ _ ↦ rfl⟩
        have hm₀_eval : m₀ (Φ.rayGenerator ρ) =
            ∑ m ∈ c.support, ((c m).num * ((k / (c m).den : ℕ) : ℤ)) * m (Φ.rayGenerator ρ) := by
          have hmap :=
            map_sum evalρ (fun m ↦ ((c m).num * ((k / (c m).den : ℕ) : ℤ)) • m) c.support
          dsimp only [evalρ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hmap
          simpa only [AddMonoidHom.smul_apply, zsmul_eq_mul, Int.cast_id] using hmap
        change ((k • D) ρ : ℚ) = (Φ.principalDivisorHom m₀ ρ : ℚ)
        rw [FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ← hcρ,
          Finset.mul_sum, principalDivisorHom_apply, hm₀_eval, Int.cast_sum]
        exact Finset.sum_congr rfl fun m hm ↦ by
          rw [← mul_assoc,
            rat_mul_eq_intCast_of_den_dvd (Finset.dvd_prod_of_mem (fun m' ↦ (c m').den) hm),
            ← Int.cast_mul]
    exact hα (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨k, Finset.prod_pos fun m _ ↦ (c m).den_pos, by
      rw [← map_nsmul, hprin, toToricClassGroup_principalDivisorHom]⟩)

private theorem exists_rat_rayRelation_eulerWeight_ne_zero_of_not_isOfFinAddOrder (Φ : Fan i)
    {α : Φ.ToricClassGroup} (hα : ¬ IsOfFinAddOrder α) :
    ∃ a : Φ.Ray → ℚ, ∃ ha : Φ.IsRayRelation ℚ a, Φ.eulerWeight a ha α ≠ 0 := by
  classical
  let _ := Fintype.ofFinite Φ.Ray; obtain ⟨D, rfl⟩ := Φ.toToricClassGroup_surjective α
  have hnotMem := Φ.not_mem_span_rat_principalDivisors_of_not_isOfFinAddOrder hα
  obtain ⟨φ, hφ_ne, hφ_bot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnotMem inferInstance
  let a : Φ.Ray → ℚ := fun ρ ↦ φ (Pi.single ρ 1)
  have hφ_eval (v : Φ.Ray → ℚ) : φ v = ∑ ρ : Φ.Ray, v ρ * a ρ := by
    conv_lhs => rw [show v = ∑ ρ : Φ.Ray, v ρ • (Pi.single ρ 1 : Φ.Ray → ℚ) by
      ext ρ; simp [Pi.single_apply]]
    simp [map_sum, a]
  have ha : Φ.IsRayRelation ℚ a := Φ.isRayRelation_fintype_iff.2 fun m ↦ by
    have hm0 : φ (fun ρ : Φ.Ray ↦ (m (Φ.rayGenerator ρ) : ℚ)) = 0 :=
      (Submodule.mem_bot ℚ).1 (hφ_bot ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨m, rfl⟩))
    rw [hφ_eval] at hm0; simpa [zsmul_eq_mul] using hm0
  refine ⟨a, ha, ?_⟩; rw [eulerWeight_toToricClassGroup, D.sum_fintype _ fun ρ ↦ zero_smul ℤ (a ρ)]
  simpa [hφ_eval, zsmul_eq_mul] using hφ_ne

/-- On a complete fan `Φ` over a characteristic-zero field `K`, for any non-constant homogeneous
polynomial `f ∈ Φ.coxHomogeneousSubmodule K α`, there exists an integral ray relation
`a : Φ.Ray → ℤ` (`ha : Φ.IsRayRelation ℤ a`) such that
`Φ.eulerWeight (fun ρ ↦ (a ρ : K)) (ha.intCast K) α ≠ 0`. -/
theorem IsComplete.exists_int_rayRelation_eulerWeight_ne_zero {Φ : Fan i} (hcomp : Φ.IsComplete)
    {K : Type*} [Field K] [CharZero K] {α : Φ.ToricClassGroup} {f : Φ.CoxRing K}
    (hf : f ∈ Φ.coxHomogeneousSubmodule K α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : K → Φ.CoxRing K)) : ∃ a : Φ.Ray → ℤ,
      ∃ ha : Φ.IsRayRelation ℤ a, Φ.eulerWeight (fun ρ ↦ (a ρ : K)) (ha.intCast K) α ≠ 0 := by
  obtain ⟨aQ, haQ, hneQ⟩ := Φ.exists_rat_rayRelation_eulerWeight_ne_zero_of_not_isOfFinAddOrder
    (hcomp.not_isOfFinAddOrder_of_mem_coxHomogeneousSubmodule hf hf_nc)
  obtain ⟨d, hd_pos, z, hz, hdz⟩ := Φ.exists_pos_nat_mul_eq_int_rayRelation haQ
  refine ⟨z, hz, ?_⟩; rw [Φ.eulerWeight_intCast hz K α, Int.cast_ne_zero]; intro hz0; apply hneQ
  apply mul_left_cancel₀ (Nat.cast_ne_zero.2 hd_pos.ne' : (d : ℚ) ≠ 0); rw [mul_zero]
  have heq : (d : ℚ) • (⟨aQ, haQ⟩ : Φ.rayRelationSubmodule ℚ) = ⟨_, hz.intCast ℚ⟩ :=
    Subtype.ext (funext hdz)
  simpa [eulerWeightEvalLinearMap_apply, Φ.eulerWeight_intCast hz ℚ α, hz0] using
    congrArg (Φ.eulerWeightEvalLinearMap ℚ α) heq

/-- On a complete fan `Φ` over a characteristic-zero field `K`, for any family
`b : ι → (Φ.Ray → ℤ)` of integral ray relations whose rational images span
`Φ.rayRelationSubmodule ℚ` over `ℚ` and any non-constant `f ∈ Φ.coxHomogeneousSubmodule K α`,
there exists `j : ι` with `Φ.eulerWeight (fun ρ ↦ (b j ρ : K)) ((hb j).intCast K) α ≠ 0`. -/
theorem IsComplete.exists_eulerWeight_ne_zero_of_span_rat {Φ : Fan i} (hcomp : Φ.IsComplete)
    {K : Type*} [Field K] [CharZero K] {ι : Type*} (b : ι → Φ.Ray → ℤ)
    (hb : ∀ j, Φ.IsRayRelation ℤ (b j)) (hspan : Φ.rayRelationSubmodule ℚ ≤
      Submodule.span ℚ (Set.range fun j : ι ↦ fun ρ : Φ.Ray ↦ (b j ρ : ℚ)))
    {α : Φ.ToricClassGroup} {f : Φ.CoxRing K} (hf : f ∈ Φ.coxHomogeneousSubmodule K α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : K → Φ.CoxRing K)) :
    ∃ j : ι, Φ.eulerWeight (fun ρ ↦ (b j ρ : K)) ((hb j).intCast K) α ≠ 0 := by
  obtain ⟨aQ, haQ, hneQ⟩ := Φ.exists_rat_rayRelation_eulerWeight_ne_zero_of_not_isOfFinAddOrder
    (hcomp.not_isOfFinAddOrder_of_mem_coxHomogeneousSubmodule hf hf_nc)
  by_contra! hall; apply hneQ
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hspan haQ)
  have haQ_sub : (⟨aQ, haQ⟩ : Φ.rayRelationSubmodule ℚ) =
      c.sum fun j q ↦ q • ⟨fun ρ ↦ (b j ρ : ℚ), (hb j).intCast ℚ⟩ := by
    apply (Φ.rayRelationSubmodule ℚ).subtype_injective; rw [Finsupp.sum, map_sum]; ext ρ
    simpa only [Finsupp.sum, Submodule.subtype_apply, map_smul, Finset.sum_apply,
      Pi.smul_apply] using (congrFun hc ρ).symm
  have heval := congrArg (Φ.eulerWeightEvalLinearMap ℚ α) haQ_sub
  rw [eulerWeightEvalLinearMap_apply, Finsupp.sum, map_sum] at heval; rw [heval]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hjK := hall j; rw [Φ.eulerWeight_intCast (hb j) K α, Int.cast_eq_zero] at hjK
  rw [map_smul, eulerWeightEvalLinearMap_apply, Φ.eulerWeight_intCast (hb j) ℚ α, hjK,
    Int.cast_zero, smul_zero]

/-- Specialization of `IsComplete.exists_eulerWeight_ne_zero_of_span_rat` to any `ℤ`-basis `b` of
`Φ.intRayRelationSubgroup`: some basis element has nonzero Euler weight and nonzero radial
derivation on every non-constant `α`-homogeneous polynomial `f`. -/
theorem IsComplete.exists_basis_eulerWeight_ne_zero {Φ : Fan i} (hcomp : Φ.IsComplete)
    {K : Type*} [Field K] [CharZero K] {ι : Type*}
    (b : Module.Basis ι ℤ Φ.intRayRelationSubgroup) {α : Φ.ToricClassGroup} {f : Φ.CoxRing K}
    (hf : f ∈ Φ.coxHomogeneousSubmodule K α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : K → Φ.CoxRing K)) :
    ∃ j : ι, Φ.eulerWeight (fun ρ ↦ ((b j).val ρ : K)) (((b j).property).intCast K) α ≠ 0 ∧
      Φ.radialDerivation (fun ρ ↦ ((b j).val ρ : K)) f ≠ 0 := by
  obtain ⟨j, hj⟩ := hcomp.exists_eulerWeight_ne_zero_of_span_rat (fun j ↦ (b j).val)
    (fun j ↦ (b j).property) (Φ.span_rat_intRayRelationBasis b).ge hf hf_nc
  refine ⟨j, hj, ?_⟩; rw [Φ.radialDerivation_eq_eulerWeight_smul _ (((b j).property).intCast K) hf]
  exact smul_ne_zero hj fun h0 ↦ hf_nc ⟨0, by simp [h0]⟩

end CompleteFanNonvanishing
end TauCeti.Toric.Fan

/-! ### 5. Concrete `[Nontrivial]` Benchmark and Sharpness Witnesses on `ℙ¹` and `σ₂` -/

namespace TauCeti.Toric

section ConcreteBenchmarkWitnesses

/-- Characterization of ray relations on `projectiveLineFan` (`ℙ¹`) by equality at the two rays. -/
@[grind =] theorem isRayRelation_projectiveLineFan_iff {R : Type*} [AddCommGroup R]
    (a : projectiveLineFan.Ray → R) : projectiveLineFan.IsRayRelation R a ↔
      a projectiveLinePosRay = a projectiveLineNegRay := by
  let _ := Fintype.ofFinite projectiveLineFan.Ray
  have huniv : (Finset.univ : Finset projectiveLineFan.Ray) =
      {projectiveLinePosRay, projectiveLineNegRay} := by
    ext ρ; simpa using eq_projectiveLinePosRay_or_negRay ρ
  rw [projectiveLineFan.isRayRelation_fintype_iff]; refine ⟨fun h ↦ ?_, fun h m ↦ ?_⟩
  · let m₁ : (Fin 1 → ℤ) →+ ℤ := ((Pi.basisFun ℤ (Fin 1)).coord 0).toAddMonoidHom
    have hm₁ := h m₁
    rw [huniv, Finset.sum_pair projectiveLinePosRay_ne_negRay,
      rayGenerator_projectiveLinePosRay, rayGenerator_projectiveLineNegRay] at hm₁
    have h1 : m₁ 1 = 1 := by simp [m₁, Module.Basis.coord_apply]
    rwa [h1, map_neg, h1, one_smul, neg_one_smul, add_neg_eq_zero] at hm₁
  · rw [huniv, Finset.sum_pair projectiveLinePosRay_ne_negRay, rayGenerator_projectiveLinePosRay,
      rayGenerator_projectiveLineNegRay, map_neg, neg_smul, h, add_neg_cancel]

/-- The standard unit ray relation `ρ ↦ 1` on `projectiveLineFan` (`ℙ¹`). -/
def projectiveLineRayRelation : projectiveLineFan.Ray → ℤ := fun _ ↦ 1

/-- `projectiveLineRayRelation` satisfies `projectiveLineFan.IsRayRelation ℤ`. -/
theorem isRayRelation_projectiveLineRayRelation :
    projectiveLineFan.IsRayRelation ℤ projectiveLineRayRelation :=
  (isRayRelation_projectiveLineFan_iff _).2 rfl

/-- Singleton `ℤ`-basis of `projectiveLineFan.intRayRelationSubgroup` spanned by `(1, 1)`. -/
noncomputable def projectiveLineRayRelationBasis :
    Module.Basis (Fin 1) ℤ projectiveLineFan.intRayRelationSubgroup :=
  let v : Fin 1 → projectiveLineFan.intRayRelationSubgroup :=
    fun _ ↦ ⟨projectiveLineRayRelation, isRayRelation_projectiveLineRayRelation⟩
  have hli : LinearIndependent ℤ v := Fintype.linearIndependent_iff.2 fun c hc i ↦ by
    rw [Fin.eq_zero i]
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, v,
      AddSubgroup.coe_zsmul, Pi.smul_apply, projectiveLineRayRelation, zsmul_one, Int.cast_id,
      AddSubgroup.coe_zero, Pi.zero_apply] using
      congrFun (congrArg Subtype.val hc) projectiveLinePosRay
  Module.Basis.mk hli fun ⟨a, ha⟩ _ ↦ by
    have heq := (isRayRelation_projectiveLineFan_iff a).1 ha
    have ha_eq : (⟨a, ha⟩ : projectiveLineFan.intRayRelationSubgroup) =
        a projectiveLinePosRay • v 0 := Subtype.ext <| funext fun ρ ↦ by
      rcases eq_projectiveLinePosRay_or_negRay ρ with rfl | rfl <;>
        simp [v, projectiveLineRayRelation, heq]
    rw [ha_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- On `ℙ¹` (`[Nontrivial projectiveLineFan.ToricClassGroup]`), the Euler weight of
`projectiveLineRayRelation` coincides with `projectiveLineToricClassGroupEquivInt`, and takes value
`1 ≠ 0` on the non-constant coordinate `X projectiveLinePosRay : projectiveLineFan.CoxRing ℚ`. -/
theorem eulerWeight_projectiveLineRayRelation :
    Nontrivial projectiveLineFan.ToricClassGroup ∧
      (∀ α : projectiveLineFan.ToricClassGroup,
        projectiveLineFan.eulerWeight projectiveLineRayRelation
          isRayRelation_projectiveLineRayRelation α = projectiveLineToricClassGroupEquivInt α) ∧
      projectiveLineFan.eulerWeight (fun ρ ↦ (projectiveLineRayRelation ρ : ℚ))
        (isRayRelation_projectiveLineRayRelation.intCast ℚ)
        (projectiveLineFan.coxRayWeight projectiveLinePosRay) = 1 ∧
      projectiveLineFan.radialDerivation (fun ρ ↦ (projectiveLineRayRelation ρ : ℚ))
        (MvPolynomial.X projectiveLinePosRay : projectiveLineFan.CoxRing ℚ) =
        MvPolynomial.X projectiveLinePosRay := by
  refine ⟨nontrivial_projectiveLineToricClassGroup, fun α ↦ ?_,
    by rw [projectiveLineFan.eulerWeight_intCast isRayRelation_projectiveLineRayRelation ℚ,
      Fan.eulerWeight_coxRayWeight]; rfl, by simp [projectiveLineRayRelation]⟩
  obtain ⟨D, rfl⟩ := projectiveLineFan.toToricClassGroup_surjective α
  let _ := Fintype.ofFinite projectiveLineFan.Ray
  have huniv : (Finset.univ : Finset projectiveLineFan.Ray) =
      {projectiveLinePosRay, projectiveLineNegRay} := by
    ext ρ; simpa using eq_projectiveLinePosRay_or_negRay ρ
  rw [Fan.eulerWeight_toToricClassGroup,
    D.sum_fintype _ (fun ρ ↦ zero_smul ℤ (projectiveLineRayRelation ρ)), huniv,
    Finset.sum_pair projectiveLinePosRay_ne_negRay,
    projectiveLineToricClassGroupEquivInt_toToricClassGroup]; simp [projectiveLineRayRelation]

private theorem not_isComplete_divisorSingularFan : ¬ divisorSingularFan.IsComplete := fun hall ↦ by
  let m₀ : (Fin 2 → ℤ) →+ ℤ := (LinearMap.proj (R := ℤ) (0 : Fin 2)).toAddMonoidHom
  let v : Fin 2 → ℝ := fun j ↦ if j = 0 then -1 else 0
  obtain ⟨σ, hσ, hvσ⟩ := divisorSingularFan.isComplete_iff.1 hall v
  have hmem : v ∈ divisorSingularCone := ((Fan.mem_ofCone_cones _ _).1 hσ).le hvσ
  have hm₀_dual : m₀ ∈ dualSemigroup divisorSingularFan.lattice divisorSingularCone :=
    (divisorSingularFan.mem_dualSemigroup_iff_rayGenerator divisorSingularTopCone m₀).2
      fun ρ _ ↦ by rcases eq_divisorSingularFstRay_or_sndRay ρ with rfl | rfl <;> simp [m₀]
  have hnn := (mem_dualSemigroup divisorSingularFan.lattice m₀).1 hm₀_dual hmem
  rw [(divisorSingularFan.lattice.eq_realCharacter (φ := LinearMap.proj (R := ℝ) (0 : Fin 2))
    fun _ ↦ by simp [m₀]).symm] at hnn
  change (0 : ℝ) ≤ -1 at hnn; linarith

private theorem coxRayWeight_divisorSingularFstRay_ne_zero :
    divisorSingularFan.coxRayWeight divisorSingularFstRay ≠ 0 := fun h0 ↦ by
  rw [Fan.coxRayWeight_apply, Fan.toToricClassGroup_eq_zero_iff] at h0
  obtain ⟨m, hm⟩ := h0
  have hm_fst := DFunLike.congr_fun hm divisorSingularFstRay
  have hm_snd := DFunLike.congr_fun hm divisorSingularSndRay
  rw [Fan.principalDivisorHom_apply, rayGenerator_divisorSingularFstRay,
    Fan.primeDivisor_apply_self] at hm_fst
  rw [Fan.principalDivisorHom_apply, rayGenerator_divisorSingularSndRay,
    divisorSingularFan.primeDivisor_apply_of_ne divisorSingularFstRay_ne_sndRay.symm] at hm_snd
  let e₀ : Fin 2 → ℤ := fun j ↦ if j = 0 then 1 else 0
  have hsum : divisorSingularVec 0 + divisorSingularVec 1 = 2 • e₀ := by
    ext j; fin_cases j <;> simp [e₀]
  have hadd : m (divisorSingularVec 0 + divisorSingularVec 1) = 1 := by
    rw [map_add, hm_fst, hm_snd, add_zero]
  rw [hsum, map_nsmul, nsmul_eq_mul] at hadd; omega

private theorem isOfFinAddOrder_coxRayWeight_divisorSingularFstRay :
    IsOfFinAddOrder (divisorSingularFan.coxRayWeight divisorSingularFstRay) := by
  let m₀ : (Fin 2 → ℤ) →+ ℤ := (LinearMap.proj (R := ℤ) (0 : Fin 2)).toAddMonoidHom
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, by positivity, ?_⟩
  rw [Fan.coxRayWeight_apply, ← map_nsmul, Fan.toToricClassGroup_eq_zero_iff]
  refine ⟨m₀, Finsupp.ext fun ρ ↦ ?_⟩
  rcases eq_divisorSingularFstRay_or_sndRay ρ with rfl | rfl
  · simp [m₀]
  · simp [m₀, divisorSingularFan.primeDivisor_apply_of_ne divisorSingularFstRay_ne_sndRay.symm]

private theorem X_divisorSingularFstRay_notMem_range_C :
    (MvPolynomial.X divisorSingularFstRay : divisorSingularFan.CoxRing ℚ) ∉
      Set.range (MvPolynomial.C : ℚ → divisorSingularFan.CoxRing ℚ) := by
  classical
  rintro ⟨c, hc⟩
  have hcoeff := congrArg (fun p : divisorSingularFan.CoxRing ℚ ↦
    p.coeff (Finsupp.single divisorSingularFstRay 1)) hc
  simp [MvPolynomial.X, Finsupp.single_eq_zero, eq_comm] at hcoeff

/-- Hypothesis-sharpness witness on the non-complete singular fan `divisorSingularFan`
(`Cl ≃+ ZMod 2`, `[Nontrivial]`): `X divisorSingularFstRay` is a non-constant homogeneous
polynomial of nonzero class-group degree `α ≠ 0`, yet `¬ divisorSingularFan.IsComplete`,
`IsOfFinAddOrder α`, and every rational Euler weight and radial derivation of a ray relation
vanishes on it. -/
theorem divisorSingularFan_nonconstant_homogeneous_torsion_witness :
    Nontrivial divisorSingularFan.ToricClassGroup ∧ ¬ divisorSingularFan.IsComplete ∧
      divisorSingularFan.coxRayWeight divisorSingularFstRay ≠ 0 ∧
      IsOfFinAddOrder (divisorSingularFan.coxRayWeight divisorSingularFstRay) ∧
      (MvPolynomial.X divisorSingularFstRay : divisorSingularFan.CoxRing ℚ) ∈
        divisorSingularFan.coxHomogeneousSubmodule ℚ
          (divisorSingularFan.coxRayWeight divisorSingularFstRay) ∧
      (MvPolynomial.X divisorSingularFstRay : divisorSingularFan.CoxRing ℚ) ∉
        Set.range (MvPolynomial.C : ℚ → divisorSingularFan.CoxRing ℚ) ∧
      (∀ (a : divisorSingularFan.Ray → ℚ) (ha : divisorSingularFan.IsRayRelation ℚ a),
        divisorSingularFan.eulerWeight a ha
          (divisorSingularFan.coxRayWeight divisorSingularFstRay) = 0 ∧
          divisorSingularFan.radialDerivation a
            (MvPolynomial.X divisorSingularFstRay : divisorSingularFan.CoxRing ℚ) = 0) := by
  have hX_hom : (MvPolynomial.X divisorSingularFstRay : divisorSingularFan.CoxRing ℚ) ∈
      divisorSingularFan.coxHomogeneousSubmodule ℚ
        (divisorSingularFan.coxRayWeight divisorSingularFstRay) := by
    rw [Fan.coxRayWeight_apply]
    exact divisorSingularFan.X_mem_coxHomogeneousSubmodule ℚ divisorSingularFstRay
  refine ⟨nontrivial_divisorSingularToricClassGroup, not_isComplete_divisorSingularFan,
    coxRayWeight_divisorSingularFstRay_ne_zero, isOfFinAddOrder_coxRayWeight_divisorSingularFstRay,
    hX_hom, X_divisorSingularFstRay_notMem_range_C, fun a ha ↦ ?_⟩
  have hew := divisorSingularFan.eulerWeight_eq_zero_of_isOfFinAddOrder a ha
    isOfFinAddOrder_coxRayWeight_divisorSingularFstRay
  exact ⟨hew, by
    rw [divisorSingularFan.radialDerivation_eq_eulerWeight_smul a ha hX_hom, hew, zero_smul]⟩

end ConcreteBenchmarkWitnesses
end TauCeti.Toric
