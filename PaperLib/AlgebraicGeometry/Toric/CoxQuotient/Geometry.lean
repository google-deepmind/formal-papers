/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import PaperLib.AlgebraicGeometry.Toric.CoxQuotient.Basic
public import TauCeti.Geometry.Toric.Analytic.Fan.Comparison.Basic

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import PaperLib.AlgebraicGeometry.Toric.OrbitClosure
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.GroupTheory.Divisible.Basic

/-!
# Cox Geometric Quotients, Orbifold Stabilizers, and Quasi-Smoothness Slices

This module develops Cox's geometric quotient correspondence for complex toric varieties and the
Batyrev–Cox quasi-smoothness slice criterion on top of
`PaperLib.AlgebraicGeometry.Toric.CoxQuotient.Basic`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `TauCeti.Toric.Fan.CoxQuotient`: the set-theoretic Cox torus quotient
  `(k^{Φ(1)} \ Z_k(Φ)) / G_k(Φ)`.
* `TauCeti.Toric.Fan.coxChartToAffinePoint`: canonical evaluation on the affine chart open
  `Φ.coxChartOpen ℂ σ` into `AffineSemigroupComplexPoint (dualSemigroup Φ.lattice σ.1)`.
* `TauCeti.Toric.Fan.coxEvalComplexPoint`: the `Φ.CoxGroup ℂ`-invariant global evaluation map
  from `Φ.coxRegularOpen ℂ` to `Φ.AlgebraicComplexPoint`.
* `TauCeti.Toric.Fan.coxQuotientToComplexPoint`: the descended Cox quotient map
  `Φ.CoxQuotient ℂ → Φ.AlgebraicComplexPoint`.
* `TauCeti.Toric.Fan.coneStabilizer`: the orbifold stabilizer subgroup
  `G_σ(k) = {g ∈ G_k(Φ) | ∀ ρ ∉ σ(1), g([D_ρ]) = 1}`.
* `TauCeti.Toric.Fan.extendByOne`: the slice embedding `(Φ.coneRayFinset σ → k) → (Φ.Ray → k)`
  extending coordinates outside `σ(1)` by `1`.
* `TauCeti.Toric.Fan.coneSliceQuotientEquiv`: the slice quotient bijection
  `(Φ.coneRayFinset σ → k) / Φ.coneStabilizer k σ ≃ W_σ(k) / Φ.CoxGroup k`.
* `TauCeti.Toric.squarePyramidFan`: the non-simplicial three-dimensional fan of faces of the
  square pyramid cone in `ℤ³ ⊆ ℝ³`.

## Main results

* `TauCeti.Toric.Fan.coxChartToAffinePoint_apply_single`: monomial evaluation formula
  `∏_ρ z(ρ)^{m(u_ρ)}` on affine charts.
* `TauCeti.Toric.Fan.coxEvalComplexPoint_eq_ofAffinePoint` and
  `TauCeti.Toric.Fan.coxEvalComplexPoint_smul`: chart compatibility and `Φ.CoxGroup ℂ`-invariance.
* `TauCeti.Toric.Fan.surjective_coxQuotientToComplexPoint`: surjectivity of
  `Φ.coxQuotientToComplexPoint` onto `Φ.AlgebraicComplexPoint` under `Φ.HasSpanningRays`.
* `TauCeti.Toric.Fan.bijective_coxQuotientToComplexPoint_iff_isSimplicial`: Cox's geometric
  quotient criterion (`Function.Bijective ↔ Φ.IsSimplicial`).
* `TauCeti.Toric.Fan.finite_coneStabilizer`: finiteness of the orbifold cone stabilizer for any
  full-dimensional simplicial cone over an integral domain.
* `TauCeti.Toric.Fan.coxChartSingularLocus_eq_empty_iff_slice`: Batyrev–Cox quasi-smoothness
  slice criterion via class-group Euler identities.
* Concrete examples on `ℙ¹`, the `A₁` surface cone `σ₂`, and `squarePyramidFan`:
  `TauCeti.Toric.coxIrrelevantLocus_projectiveLineFan`,
  `TauCeti.Toric.nontrivial_coxQuotient_projectiveLineFan`,
  `TauCeti.Toric.bijective_coxQuotientToComplexPoint_projectiveLineFan`,
  `TauCeti.Toric.nontrivial_coneStabilizer_divisorSingularTopCone`,
  `PaperLib.AlgebraicGeometry.Toric.card_coneStabilizer_divisorSingularTopCone`,
  `TauCeti.Toric.hasSpanningRays_squarePyramidFan`, and
  `TauCeti.Toric.surjective_and_not_injective_coxQuotientToComplexPoint_squarePyramidFan`.

## References

* David A. Cox, *The homogeneous coordinate ring of a toric variety*, J. Algebraic Geom. **4**
  (1995), no. 1, 17–50, arXiv:alg-geom/9210008.
* Victor V. Batyrev and David A. Cox, *On the Hodge structure of projective hypersurfaces in toric
  varieties*, Duke Math. J. **75** (1994), no. 2, 293–338, doi:10.1215/S0012-7094-94-07509-1.
* David A. Cox, John B. Little, and Henry K. Schenck, *Toric Varieties*, Graduate Studies in
  Mathematics **124**, American Mathematical Society, Providence, RI, 2011, doi:10.1090/gsm/124.
* Miguel Rodríguez Peña, *The Poincar\'e Problem for foliations on Compact Toric Orbifolds*,
  arXiv:1904.12229 (2019) (source licensed under CC BY 4.0).
-/

public section

open Multiplicative
open scoped TensorProduct

namespace TauCeti.Toric.Fan

private theorem mem_ker_realCharacter_of_mem_cone {N V : Type*}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    {Φ : Fan i} (σ : Φ.cones) {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m (Φ.rayGenerator ρ) = 0)
    {x : V} (hx : x ∈ σ.val) : Φ.lattice.realCharacter m x = 0 := by
  rw [← Φ.hull_rayGenerator_eq_cone σ] at hx
  exact LinearMap.mem_ker.1 <| Submodule.span_le.2
    (by rintro _ ⟨ρ, hρ, rfl⟩; simp [LinearMap.mem_ker, hm ρ hρ])
    (PointedCone.hull_le_span ℝ _ hx)

/-! ### 1. Cox Chart Evaluation and Quotient Morphism -/

section CoxChartEvaluation

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Set-theoretic Cox torus quotient `(k^{Φ(1)} \ Z_k(Φ)) / G_k(Φ)`. -/
@[expose] def CoxQuotient (Φ : Fan i) (k : Type*) [CommSemiring k] : Type _ :=
  MulAction.orbitRel.Quotient (Φ.CoxGroup k) (Φ.coxRegularOpen k)

private noncomputable def coxChartLocalizationEvalAlgHom (Φ : Fan i) (σ : Φ.cones)
    {z : Φ.Ray → ℂ} (hz : z ∈ Φ.coxChartOpen ℂ σ) :
    Localization.Away (Φ.coxConeMonomial ℂ σ) →ₐ[ℂ] ℂ where
  toRingHom := IsLocalization.Away.lift (Φ.coxConeMonomial ℂ σ) (g := MvPolynomial.eval z)
    ((Φ.mem_coxChartOpen_iff σ).1 hz).isUnit
  commutes' c := by
    change IsLocalization.Away.lift (Φ.coxConeMonomial ℂ σ)
      ((Φ.mem_coxChartOpen_iff σ).1 hz).isUnit
      (algebraMap ℂ (Localization.Away (Φ.coxConeMonomial ℂ σ)) c) = c
    rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial Φ.Ray ℂ),
      IsLocalization.Away.lift_eq, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]

/-- Canonical complex affine chart evaluation from `z ∈ Φ.coxChartOpen ℂ σ` into
`AffineSemigroupComplexPoint (dualSemigroup Φ.lattice σ.1)` induced by
`Φ.dualSemigroupLocalizationCoxChartAlgEquiv hspan ℂ σ`. -/
noncomputable def coxChartToAffinePoint {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (σ : Φ.cones) (z : Φ.Ray → ℂ) (hz : z ∈ Φ.coxChartOpen ℂ σ) :
    AffineSemigroupComplexPoint (dualSemigroup Φ.lattice σ.val) :=
  (((Φ.coxChartLocalizationEvalAlgHom σ hz).comp
    (Φ.localizationCoxChartDegreeZeroSubalgebra ℂ σ).val).comp
    (Φ.dualSemigroupLocalizationCoxChartAlgEquiv hspan ℂ σ).toAlgHom).comp
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup Φ.lattice σ.val)).symm.toAlgHom

/-- Character-monomial evaluation formula `∏_ρ z(ρ)^{m(u_ρ)}` for `Φ.coxChartToAffinePoint`. -/
theorem coxChartToAffinePoint_apply_single {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (σ : Φ.cones) (z : Φ.Ray → ℂ) (hz : z ∈ Φ.coxChartOpen ℂ σ)
    (m : dualSemigroup Φ.lattice σ.val) :
    let _ := Fintype.ofFinite Φ.Ray
    Φ.coxChartToAffinePoint hspan σ z hz (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) =
      ∏ ρ : Φ.Ray, z ρ ^ m.val (Φ.rayGenerator ρ) := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  -- Step 1: Clear negative ray exponents off `σ` using a power `n` of `x^{σ̂}`.
  let u := Φ.dualSemigroupToCoxChartHom σ m
  let x₀ := Φ.dualSemigroupLocalizationCoxChartAlgEquiv hspan ℂ σ (AddMonoidAlgebra.single m 1)
  have hmult : (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup Φ.lattice σ.val)).symm
      (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) = AddMonoidAlgebra.single m 1 :=
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup Φ.lattice σ.val)).symm_apply_eq.2
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv_single _ _).symm
  let n : ℕ := Finset.univ.sup fun ρ : Φ.Ray ↦ (-u.val ρ).toNat
  let a : Φ.Ray →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun ρ ↦ (u.val ρ + n * (Φ.complRayExponent σ ρ : ℤ)).toNat
  have ha_cast : ∀ ρ : Φ.Ray, (a ρ : ℤ) = u.val ρ + n * (Φ.complRayExponent σ ρ : ℤ) := fun ρ ↦ by
    have happ : a ρ = (u.val ρ + n * (Φ.complRayExponent σ ρ : ℤ)).toNat := by simp [a]
    rw [happ]; apply Int.toNat_of_nonneg
    by_cases hρ : ρ.toCone ≤ σ
    · have h0 : 0 ≤ u.val ρ := (Φ.mem_coxChartSubmonoid_iff σ).1 u.property ρ hρ; positivity
    · have hle : (-u.val ρ).toNat ≤ n :=
        Finset.le_sup (f := fun ν : Φ.Ray ↦ (-u.val ν).toNat) (Finset.mem_univ ρ)
      rw [Φ.complRayExponent_apply_of_not_le hρ]; push_cast; omega
  -- Step 2: Equate `x₀ * (x^{σ̂})^n` with `X^a` in the localization `S_ℂ(Φ)[(x^{σ̂})⁻¹]`.
  have hloc_eq : x₀.val * algebraMap (MvPolynomial Φ.Ray ℂ)
      (Localization.Away (Φ.coxConeMonomial ℂ σ)) (Φ.coxConeMonomial ℂ σ ^ n) =
      algebraMap (MvPolynomial Φ.Ray ℂ)
        (Localization.Away (Φ.coxConeMonomial ℂ σ)) (MvPolynomial.monomial a 1) := by
    apply (Φ.localizationAwayCoxConeMonomialAlgEquiv ℂ σ).injective
    rw [map_mul,
      Φ.localizationAwayCoxConeMonomialAlgEquiv_dualSemigroupLocalizationCoxChartAlgEquiv,
      coe_dualSemigroupCoxChartAlgEquiv_single,
      Φ.localizationAwayCoxConeMonomialAlgEquiv_algebraMap,
      Φ.localizationAwayCoxConeMonomialAlgEquiv_algebraMap,
      Φ.coxConeMonomial_pow ℂ σ n, Φ.toCoxChartAlgHom_monomial, Φ.toCoxChartAlgHom_monomial,
      AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1; apply Subtype.ext; ext ρ
    simp only [AddSubmonoid.coe_add, coe_toCoxChartSubmonoid, coxDivisorHom_apply,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    exact (ha_cast ρ).symm
  -- Step 3: Evaluate both sides at `z` and cancel the nonzero factor `(eval z x^{σ̂})^n`.
  have heval := congrArg (Φ.coxChartLocalizationEvalAlgHom σ hz) hloc_eq
  have hbase : Φ.coxChartLocalizationEvalAlgHom σ hz
      (algebraMap (MvPolynomial Φ.Ray ℂ) (Localization.Away (Φ.coxConeMonomial ℂ σ))
        (Φ.coxConeMonomial ℂ σ)) = MvPolynomial.eval z (Φ.coxConeMonomial ℂ σ) :=
    IsLocalization.Away.lift_eq (Φ.coxConeMonomial ℂ σ)
      ((Φ.mem_coxChartOpen_iff σ).1 hz).isUnit (Φ.coxConeMonomial ℂ σ)
  have hlhs : Φ.coxChartLocalizationEvalAlgHom σ hz
      (x₀.val * algebraMap (MvPolynomial Φ.Ray ℂ) _ (Φ.coxConeMonomial ℂ σ ^ n)) =
      Φ.coxChartToAffinePoint hspan σ z hz (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) *
        (MvPolynomial.eval z (Φ.coxConeMonomial ℂ σ)) ^ n := by
    rw [map_mul, map_pow, map_pow, hbase]; congr 1; simp [coxChartToAffinePoint, hmult, x₀]
  have hrhs : Φ.coxChartLocalizationEvalAlgHom σ hz
      (algebraMap (MvPolynomial Φ.Ray ℂ) (Localization.Away (Φ.coxConeMonomial ℂ σ))
        (MvPolynomial.monomial a 1)) =
      (∏ ρ : Φ.Ray, z ρ ^ m.val (Φ.rayGenerator ρ)) *
        (MvPolynomial.eval z (Φ.coxConeMonomial ℂ σ)) ^ n := by
    change IsLocalization.Away.lift (Φ.coxConeMonomial ℂ σ)
      ((Φ.mem_coxChartOpen_iff σ).1 hz).isUnit
      (algebraMap (MvPolynomial Φ.Ray ℂ) (Localization.Away (Φ.coxConeMonomial ℂ σ))
        (MvPolynomial.monomial a 1)) = _
    rw [IsLocalization.Away.lift_eq (Φ.coxConeMonomial ℂ σ)
        ((Φ.mem_coxChartOpen_iff σ).1 hz).isUnit,
      MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have hcone_prod : (MvPolynomial.eval z (Φ.coxConeMonomial ℂ σ)) ^ n =
        ∏ ρ : Φ.Ray, (if ρ.toCone ≤ σ then (1 : ℂ) else z ρ ^ n) := by
      rw [coxConeMonomial_def, map_prod, ← Finset.prod_pow]
      simp_rw [MvPolynomial.eval_X, complRayFinset_def, Finset.prod_filter]
      exact Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> rfl
    rw [hcone_prod, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun ρ _ ↦ ?_
    have hu_eq : u.val ρ = m.val (Φ.rayGenerator ρ) := by simp [u]
    by_cases hρ : ρ.toCone ≤ σ
    · rw [ite_eq_left hρ, mul_one, ← zpow_natCast, ha_cast ρ,
        Φ.complRayExponent_apply_of_le hρ, Nat.cast_zero, mul_zero, add_zero, hu_eq]
    · have hzρ : z ρ ≠ 0 := (Φ.mem_coxChartOpen_iff_forall_ne_zero σ).1 hz ρ hρ
      rw [ite_eq_right hρ, ← zpow_natCast, ha_cast ρ,
        Φ.complRayExponent_apply_of_not_le hρ, Nat.cast_one, mul_one, hu_eq,
        zpow_add₀ hzρ, zpow_natCast]
  rw [hlhs, hrhs] at heval
  exact mul_right_cancel₀ (pow_ne_zero n ((Φ.mem_coxChartOpen_iff σ).1 hz)) heval

/-- Extend partial unit values outside `τ` to `g : Φ.CoxGroup k` over `[Field k] [IsAlgClosed k]`
whenever they satisfy all character relations vanishing on `τ`. -/
private theorem exists_coxGroup_evalClass_eq_of_compl (Φ : Fan i) {k : Type*}
    [Field k] [IsAlgClosed k] (τ : Φ.cones) (r : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ τ → kˣ)
    (hrel : ∀ m : N →+ ℤ, (∀ ρ : Φ.Ray, ρ.toCone ≤ τ → m (Φ.rayGenerator ρ) = 0) →
        ∑ᶠ ρ : {ρ : Φ.Ray // ¬ ρ.toCone ≤ τ},
          m (Φ.rayGenerator ρ.val) • Additive.ofMul (r ρ.val ρ.property) = 0) :
    ∃ g : Φ.CoxGroup k, ∀ (ρ : Φ.Ray) (hρ : ¬ ρ.toCone ≤ τ),
      g.evalClass (Φ.coxRayWeight ρ) = r ρ hρ := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  -- Step 1: Factor the outer relation map `ψ` through the `τ`-restriction `qτ`.
  let qτ : (N →+ ℤ) →+ ({ρ : Φ.Ray // ρ.toCone ≤ τ} →₀ ℤ) :=
    { toFun := fun m ↦ Finsupp.equivFunOnFinite.symm fun ρ ↦ -m (Φ.rayGenerator ρ.val)
      map_zero' := by ext ρ; simp
      map_add' := fun _ _ ↦ by ext ρ; simp; ring }
  let ψ : (N →+ ℤ) →+ Additive kˣ :=
    { toFun := fun m ↦ ∑ ρ : {ρ : Φ.Ray // ¬ ρ.toCone ≤ τ},
        m (Φ.rayGenerator ρ.val) • Additive.ofMul (r ρ.val ρ.property)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by
        simp only [AddMonoidHom.add_apply, add_zsmul, Finset.sum_add_distrib] }
  have hker : qτ.rangeRestrict.ker ≤ ψ.ker := fun m hm ↦ by
    have hm0 : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ → m (Φ.rayGenerator ρ) = 0 := fun ρ hρ ↦ by
      have hval : (qτ m) ⟨ρ, hρ⟩ = 0 := DFunLike.congr_fun (congrArg Subtype.val hm) ⟨ρ, hρ⟩
      simpa [qτ] using hval
    change ∑ ρ : {ρ : Φ.Ray // ¬ ρ.toCone ≤ τ},
      m (Φ.rayGenerator ρ.val) • Additive.ofMul (r ρ.val ρ.property) = 0
    rw [← finsum_eq_sum_of_fintype]; exact hrel m hm0
  -- Step 2: Extend from `qτ.range` into the divisible group `Additive kˣ` via Baer's criterion.
  let eRange := QuotientAddGroup.quotientKerEquivOfSurjective qτ.rangeRestrict
    qτ.rangeRestrict_surjective
  let ψ₀ : qτ.range →+ Additive kˣ :=
    (QuotientAddGroup.lift qτ.rangeRestrict.ker ψ hker).comp eRange.symm.toAddMonoidHom
  obtain ⟨θ, hθ⟩ := Module.Baer.extension_property_addMonoidHom
    (Module.Baer.of_isDivisibleBy (Additive kˣ)) qτ.range.subtype Subtype.val_injective ψ₀
  -- Step 3: Assemble the ray-torus element `t` in `ker (rayTorusToCharHom)` and lift to `CoxGroup`.
  let t : Φ.Ray → kˣ := fun ρ ↦
    if hρ : ρ.toCone ≤ τ then Additive.toMul (θ (Finsupp.single ⟨ρ, hρ⟩ 1)) else r ρ hρ
  have ht_ker : t ∈ MonoidHom.ker (Φ.rayTorusToCharHom (k := k)) := by
    rw [MonoidHom.mem_ker]; apply MonoidHom.ext; intro x
    let m := Multiplicative.toAdd x
    change Φ.rayTorusToCharHom t (Multiplicative.ofAdd m) = 1
    apply Additive.ofMul.injective; rw [ofMul_rayTorusToCharHom_ofAdd, ofMul_one]
    have hθq : θ (qτ m) = ψ m := by
      have hθm := DFunLike.congr_fun hθ (qτ.rangeRestrict m)
      have hsymm : eRange.symm (qτ.rangeRestrict m) =
          QuotientAddGroup.mk' qτ.rangeRestrict.ker m := eRange.symm_apply_eq.2 rfl
      rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype] at hθm
      rw [show (qτ.rangeRestrict m : {ρ : Φ.Ray // ρ.toCone ≤ τ} →₀ ℤ) = qτ m from rfl] at hθm
      rw [hθm, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hsymm]; rfl
    have hq_decomp : qτ m =
        ∑ ρ : {ρ : Φ.Ray // ρ.toCone ≤ τ}, (-m (Φ.rayGenerator ρ.val)) • Finsupp.single ρ 1 := by
      ext ν; simp [qτ, Finsupp.single_apply]
    have hsplit : (∑ ρ : Φ.Ray, m (Φ.rayGenerator ρ) • Additive.ofMul (t ρ)) =
        (∑ ρ : {ρ : Φ.Ray // ρ.toCone ≤ τ}, m (Φ.rayGenerator ρ.val) • Additive.ofMul (t ρ.val)) +
        (∑ ρ : {ρ : Φ.Ray // ¬ ρ.toCone ≤ τ},
          m (Φ.rayGenerator ρ.val) • Additive.ofMul (t ρ.val)) :=
      (Fintype.sum_subtype_add_sum_subtype (fun ρ : Φ.Ray ↦ ρ.toCone ≤ τ)
        fun ρ ↦ m (Φ.rayGenerator ρ) • Additive.ofMul (t ρ)).symm
    have h1 : (∑ ρ : {ρ : Φ.Ray // ρ.toCone ≤ τ},
        m (Φ.rayGenerator ρ.val) • Additive.ofMul (t ρ.val)) = -θ (qτ m) := by
      conv_rhs => rw [hq_decomp, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      have ht_eq : Additive.ofMul (t ρ.val) = θ (Finsupp.single ρ 1) := by simp [t, ρ.property]
      rw [ht_eq, map_zsmul θ (-m (Φ.rayGenerator ρ.val)) (Finsupp.single ρ 1), neg_zsmul, neg_neg]
    have h2 : (∑ ρ : {ρ : Φ.Ray // ¬ ρ.toCone ≤ τ},
        m (Φ.rayGenerator ρ.val) • Additive.ofMul (t ρ.val)) = ψ m :=
      Finset.sum_congr rfl fun ρ _ ↦ by simp [t, ρ.property]
    rw [hsplit, h1, h2, hθq, neg_add_cancel]
  rw [Φ.ker_rayTorusToCharHom] at ht_ker; obtain ⟨g, hg⟩ := ht_ker
  exact ⟨g, fun ρ hρ ↦ by simpa [t, hρ] using congrFun hg ρ⟩

end CoxChartEvaluation

section ComplexSchemeQuotient

variable {N : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Canonical Cox evaluation map from `Φ.coxRegularOpen ℂ` into complex scheme points
`Φ.AlgebraicComplexPoint = {f : Spec (.of ℂ) ⟶ Φ.algebraicRealization // f.IsOver (Spec (.of ℂ))}`.
-/
noncomputable def coxEvalComplexPoint {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (z : Φ.coxRegularOpen ℂ) : Φ.AlgebraicComplexPoint :=
  let hex : ∃ σ : Φ.cones, z.val ∈ Φ.coxChartOpen ℂ σ :=
    Set.mem_iUnion.1 ((Φ.iUnion_coxChartOpen_eq_coxRegularOpen ℂ).symm ▸ z.property)
  AlgebraicComplexPoint.ofAffinePoint hex.choose
    (Φ.coxChartToAffinePoint hspan hex.choose z.val hex.choose_spec)

/-- On every chart open `Φ.coxChartOpen ℂ σ` containing `z.1`, `Φ.coxEvalComplexPoint hspan z`
agrees with `AlgebraicComplexPoint.ofAffinePoint σ (Φ.coxChartToAffinePoint hspan σ z.1 hz)`. -/
theorem coxEvalComplexPoint_eq_ofAffinePoint {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (z : Φ.coxRegularOpen ℂ) (σ : Φ.cones) (hz : z.val ∈ Φ.coxChartOpen ℂ σ) :
    Φ.coxEvalComplexPoint hspan z =
      AlgebraicComplexPoint.ofAffinePoint σ (Φ.coxChartToAffinePoint hspan σ z.val hz) := by
  let _ := Fintype.ofFinite Φ.Ray
  let hex : ∃ τ : Φ.cones, z.val ∈ Φ.coxChartOpen ℂ τ :=
    Set.mem_iUnion.1 ((Φ.iUnion_coxChartOpen_eq_coxRegularOpen ℂ).symm ▸ z.property)
  change AlgebraicComplexPoint.ofAffinePoint hex.choose
    (Φ.coxChartToAffinePoint hspan hex.choose z.val hex.choose_spec) = _
  rw [AlgebraicComplexPoint.ofAffinePoint_eq_ofAffinePoint_iff]
  let τ : Φ.cones := hex.choose; have hzτ : z.val ∈ Φ.coxChartOpen ℂ τ := hex.choose_spec
  have hz_inf : z.val ∈ Φ.coxChartOpen ℂ (τ ⊓ σ) :=
    (Φ.mem_coxChartOpen_iff_forall_ne_zero (τ ⊓ σ)).2 fun ρ hρ ↦ by
      rw [le_inf_iff, not_and_or] at hρ
      exact hρ.elim ((Φ.mem_coxChartOpen_iff_forall_ne_zero τ).1 hzτ ρ)
        ((Φ.mem_coxChartOpen_iff_forall_ne_zero σ).1 hz ρ)
  refine ⟨Φ.coxChartToAffinePoint hspan (τ ⊓ σ) z.val hz_inf, ?_, ?_⟩
  · refine AffineSemigroupComplexPoint.ext fun m ↦ ?_
    rw [faceAffinePointMap_apply_single, coxChartToAffinePoint_apply_single,
      coxChartToAffinePoint_apply_single]
  · refine AffineSemigroupComplexPoint.ext fun m ↦ ?_
    rw [faceAffinePointMap_apply_single, coxChartToAffinePoint_apply_single,
      coxChartToAffinePoint_apply_single]

/-- `Φ.coxEvalComplexPoint hspan` is invariant under the diagonal `Φ.CoxGroup ℂ` action. -/
@[simp] theorem coxEvalComplexPoint_smul {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (g : Φ.CoxGroup ℂ) (z : Φ.coxRegularOpen ℂ) :
    Φ.coxEvalComplexPoint hspan (g • z) = Φ.coxEvalComplexPoint hspan z := by
  let _ := Fintype.ofFinite Φ.Ray
  have hz_mem : z.val ∈ ⋃ σ : Φ.cones, Φ.coxChartOpen ℂ σ := by
    rw [Φ.iUnion_coxChartOpen_eq_coxRegularOpen ℂ]; exact z.property
  obtain ⟨σ, hz⟩ := Set.mem_iUnion.1 hz_mem
  have hgz : (g • z).val ∈ Φ.coxChartOpen ℂ σ := (Φ.smul_mem_coxChartOpen_iff σ g).2 hz
  rw [Φ.coxEvalComplexPoint_eq_ofAffinePoint hspan (g • z) σ hgz,
    Φ.coxEvalComplexPoint_eq_ofAffinePoint hspan z σ hz]
  congr 1; refine AffineSemigroupComplexPoint.ext fun m ↦ ?_
  rw [coxChartToAffinePoint_apply_single, coxChartToAffinePoint_apply_single]
  have h1 : ∏ ρ : Φ.Ray, ((g.evalClass (Φ.coxRayWeight ρ) : ℂˣ) : ℂ) ^ m.val (Φ.rayGenerator ρ) =
      1 := by
    have hker : Φ.coxGroupToRayTorus g ∈ MonoidHom.ker (Φ.rayTorusToCharHom (k := ℂ)) := by
      rw [Φ.ker_rayTorusToCharHom]; exact ⟨g, rfl⟩
    have hm := congrArg Units.val (DFunLike.congr_fun hker (Multiplicative.ofAdd m.val))
    rw [rayTorusToCharHom_ofAdd] at hm
    have hm' : ((∏ ρ : Φ.Ray, Φ.coxGroupToRayTorus g ρ ^ m.val (Φ.rayGenerator ρ) : ℂˣ) : ℂ) =
        1 := hm
    rw [← Units.coeHom_apply, map_prod] at hm'
    simpa [Units.coeHom_apply, Units.val_zpow_eq_zpow_val] using hm'
  have hmul : (∏ ρ : Φ.Ray, ((g • z).val ρ) ^ m.val (Φ.rayGenerator ρ)) =
      (∏ ρ : Φ.Ray, ((g.evalClass (Φ.coxRayWeight ρ) : ℂˣ) : ℂ) ^ m.val (Φ.rayGenerator ρ)) *
        ∏ ρ : Φ.Ray, z.val ρ ^ m.val (Φ.rayGenerator ρ) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ mul_zpow _ _ _
  rw [hmul, h1, one_mul]

/-- Descended Cox quotient map `Φ.CoxQuotient ℂ → Φ.AlgebraicComplexPoint`. -/
noncomputable def coxQuotientToComplexPoint {Φ : Fan i} (hspan : Φ.HasSpanningRays) :
    Φ.CoxQuotient ℂ → Φ.AlgebraicComplexPoint :=
  Quotient.lift (Φ.coxEvalComplexPoint hspan) fun z₁ z₂ ⟨g, hg⟩ ↦ by
    have hgz : g • z₂ = z₁ := hg
    rw [← hgz, Φ.coxEvalComplexPoint_smul hspan g z₂]

/-- Quotient class evaluation formula for `Φ.coxQuotientToComplexPoint`. -/
@[simp] theorem coxQuotientToComplexPoint_mk {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (z : Φ.coxRegularOpen ℂ) :
    Φ.coxQuotientToComplexPoint hspan (Quotient.mk'' z) = Φ.coxEvalComplexPoint hspan z := (rfl)

private noncomputable def coxPointSupportSubmonoid {Φ : Fan i} (σ : Φ.cones)
    (x : AffineSemigroupComplexPoint (dualSemigroup Φ.lattice σ.val)) :
    SaturatedAddSubmonoid (dualSemigroup Φ.lattice σ.val) where
  carrier := {m | x (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) ≠ 0}
  zero_mem' := by
    change x (MonoidAlgebra.single (Multiplicative.ofAdd 0) 1) ≠ 0
    rw [ofAdd_zero, ← MonoidAlgebra.one_def, map_one]; exact one_ne_zero
  add_mem' {m₁ m₂} (h₁ : x _ ≠ 0) (h₂ : x _ ≠ 0) := by
    change x (MonoidAlgebra.single (Multiplicative.ofAdd (m₁ + m₂)) 1) ≠ 0
    rw [AffineSemigroupComplexPoint.apply_single_add]; exact mul_ne_zero h₁ h₂
  addSaturated := AddSubmonoid.AddSaturated.of_left fun m₁ m₂ hsum ↦ by
    change x (MonoidAlgebra.single (Multiplicative.ofAdd (m₁ + m₂)) 1) ≠ 0 at hsum
    rw [AffineSemigroupComplexPoint.apply_single_add] at hsum; exact left_ne_zero_of_mul hsum

/-- Under `Φ.HasSpanningRays`, `Φ.coxQuotientToComplexPoint hspan` is surjective onto all complex
points of `Φ.algebraicRealization`. -/
theorem surjective_coxQuotientToComplexPoint {Φ : Fan i} (hspan : Φ.HasSpanningRays) :
    Function.Surjective (Φ.coxQuotientToComplexPoint hspan) := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  -- Step 1: Lift `p` to an affine chart `(σ₀, x₀)` and extract the support face `τ ≤ σ₀`.
  intro p; obtain ⟨σ₀, x₀, rfl⟩ := AlgebraicComplexPoint.exists_ofAffinePoint_eq p
  let F : SaturatedAddSubmonoid (dualSemigroup Φ.lattice σ₀.val) :=
    coxPointSupportSubmonoid σ₀ x₀
  let τFace : σ₀.val.Face := dualSemigroupFaceCone Φ.lattice F
  have hF_eq := (Φ.isToricCone σ₀.property).rational.dualSemigroupFace_cone Φ.lattice F
  let τ : Φ.cones := ⟨τFace.toPointedCone, Φ.mem_of_isFaceOf σ₀.property τFace.isFaceOf⟩
  have hτ_face : τ.val.IsFaceOf σ₀.val := τFace.isFaceOf
  have hx₀_iff : ∀ m : dualSemigroup Φ.lattice σ₀.val,
      x₀ (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) ≠ 0 ↔
        ∀ v ∈ τ.val, Φ.lattice.realCharacter m.val v = 0 := fun m ↦ by
    have hm : m ∈ dualSemigroupFace Φ.lattice hτ_face.le ↔ m ∈ F := by rw [hF_eq]
    rw [mem_dualSemigroupFace_iff] at hm
    exact hm.symm
  -- Step 2: Factor `x₀` through `xτ` on the face `τ` and prove `xτ` vanishes off `τ⊥`.
  obtain ⟨xτ, hxτ⟩ : x₀ ∈ Set.range (faceAffinePointMap Φ.lattice hτ_face) := by
    rw [(Φ.isToricCone σ₀.property).rational.range_faceAffinePointMap Φ.lattice hτ_face]
    exact fun m hm ↦ (hx₀_iff m).2 hm
  obtain ⟨mcut, hmcut_mem, hmcut_ker⟩ :=
    (Φ.isToricCone σ₀.property).rational.exists_mem_dualSemigroup_inf_ker_eq Φ.lattice hτ_face
  have hxτ_zero : ∀ m : dualSemigroup Φ.lattice τ.val,
      m ∉ dualSemigroupPerp Φ.lattice τ.val τ.val →
        xτ (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) = 0 := fun m hm_not ↦ by
    obtain ⟨n, hn⟩ := exists_add_nsmul_mem_dualSemigroup Φ.lattice
      (Φ.isToricCone σ₀.property).fg hmcut_mem (by rw [hmcut_ker]; exact m.property)
    let m' : dualSemigroup Φ.lattice σ₀.val := ⟨m.val + n • mcut, hn⟩
    have hm'_not : ¬ ∀ v ∈ τ.val, Φ.lattice.realCharacter m'.val v = 0 := fun hall ↦ hm_not <|
      mem_dualSemigroupPerp_iff.2 fun v hv ↦ by
        have hv_ker : Φ.lattice.realCharacter mcut v = 0 := (hmcut_ker ▸ hv).2
        simpa [m', hv_ker] using hall v hv
    have hprod0 : faceAffinePointMap Φ.lattice hτ_face xτ
        (MonoidAlgebra.single (Multiplicative.ofAdd m') 1) = 0 := by
      rw [hxτ]; exact not_ne_iff.1 ((hx₀_iff m').not.2 hm'_not)
    have hcut_ne : faceAffinePointMap Φ.lattice hτ_face xτ
        (MonoidAlgebra.single (Multiplicative.ofAdd ⟨mcut, hmcut_mem⟩) 1) ≠ 0 := by
      rw [hxτ]; exact (hx₀_iff ⟨mcut, hmcut_mem⟩).2 fun v hv ↦ (hmcut_ker ▸ hv).2
    rw [faceAffinePointMap_apply_single] at hprod0 hcut_ne
    have hsplit : (⟨m'.val, dualSemigroup_anti Φ.lattice hτ_face.le m'.property⟩ :
        dualSemigroup Φ.lattice τ.val) =
        m + n • ⟨mcut, dualSemigroup_anti Φ.lattice hτ_face.le hmcut_mem⟩ := Subtype.ext rfl
    rw [hsplit, AffineSemigroupComplexPoint.apply_single_add,
      AffineSemigroupComplexPoint.apply_single_nsmul] at hprod0
    exact (mul_eq_zero.1 hprod0).resolve_right (pow_ne_zero n hcut_ne)
  -- Step 3: Extend the `τ`-orbit torus character via Baer's criterion and lift to `(ℂˣ)^{Φ(1)}`.
  let Q := N ⧸ coneSublattice i τ.val
  let ePerp := quotientConeSublatticeCharEquiv Φ.lattice (Φ.isToricCone τ.property).rational
  have hxτ_ne : ∀ q : Q →+ ℤ,
      xτ (MonoidAlgebra.single (Multiplicative.ofAdd (ePerp q : dualSemigroup Φ.lattice τ.val)) 1) ≠
        0 := fun q ↦ left_ne_zero_of_mul_eq_one
    (b := xτ (MonoidAlgebra.single (Multiplicative.ofAdd (ePerp (-q) :
      dualSemigroup Φ.lattice τ.val)) 1)) <| by
      rw [← AffineSemigroupComplexPoint.apply_single_add]
      have h0 : (ePerp q : dualSemigroup Φ.lattice τ.val) + (ePerp (-q) : _) = 0 := by
        rw [← AddSubmonoid.coe_add, ← Subtype.coe_inj, ← map_add, add_neg_cancel, map_zero]; rfl
      rw [h0, ofAdd_zero, ← MonoidAlgebra.one_def, map_one]
  let χ₀ : (Q →+ ℤ) →+ Additive ℂˣ :=
    { toFun := fun q ↦ Additive.ofMul (Units.mk0 _ (hxτ_ne q))
      map_zero' := Additive.toMul.injective <| Units.ext <| by
        simp only [toMul_ofMul, Units.val_mk0, toMul_zero, Units.val_one]
        have h0 : (ePerp 0 : dualSemigroup Φ.lattice τ.val) = 0 := by rw [map_zero]; rfl
        rw [h0, ofAdd_zero, ← MonoidAlgebra.one_def, map_one]
      map_add' := fun q₁ q₂ ↦ Additive.toMul.injective <| Units.ext <| by
        simp only [toMul_ofMul, Units.val_mk0, toMul_add, Units.val_mul]
        have hadd : (ePerp (q₁ + q₂) : dualSemigroup Φ.lattice τ.val) =
            (ePerp q₁ : _) + (ePerp q₂ : _) := by rw [map_add]; rfl
        rw [hadd, AffineSemigroupComplexPoint.apply_single_add] }
  let compMk : (Q →+ ℤ) →+ (N →+ ℤ) := AddMonoidHom.compHom' (QuotientAddGroup.mk' _)
  have hcomp_inj : Function.Injective compMk := fun _ _ h ↦ AddMonoidHom.ext fun x ↦ by
    obtain ⟨n, rfl⟩ := QuotientAddGroup.mk'_surjective _ x; exact DFunLike.congr_fun h n
  obtain ⟨χN, hχN⟩ := Module.Baer.extension_property_addMonoidHom
    (Module.Baer.of_isDivisibleBy (Additive ℂˣ)) compMk hcomp_inj χ₀
  let χMult : Multiplicative (N →+ ℤ) →* ℂˣ :=
    { toFun := fun m ↦ Additive.toMul (χN (Multiplicative.toAdd m))
      map_one' := by change Additive.toMul (χN 0) = 1; rw [map_zero]; rfl
      map_mul' := fun m₁ m₂ ↦ by
        change Additive.toMul (χN (toAdd m₁ + toAdd m₂)) = _; rw [map_add]; rfl }
  obtain ⟨t, ht⟩ := Φ.surjective_rayTorusToCharHom hspan χMult
  -- Step 4: Set `z = 0` on `τ(1)` and `t` outside `τ(1)`, and verify `π(z) = p`.
  let z : Φ.Ray → ℂ := fun ρ ↦ if ρ.toCone ≤ τ then 0 else (t ρ : ℂ)
  have hz_chart : z ∈ Φ.coxChartOpen ℂ τ :=
    (Φ.mem_coxChartOpen_iff_forall_ne_zero τ).2 fun ρ hρ ↦ by simp [z, hρ]
  have hz_reg : z ∈ Φ.coxRegularOpen ℂ :=
    (Φ.iUnion_coxChartOpen_eq_coxRegularOpen ℂ) ▸ Set.mem_iUnion.2 ⟨τ, hz_chart⟩
  refine ⟨Quotient.mk'' ⟨z, hz_reg⟩, ?_⟩
  rw [coxQuotientToComplexPoint_mk, Φ.coxEvalComplexPoint_eq_ofAffinePoint hspan ⟨z, hz_reg⟩ τ
    hz_chart, ← hxτ, AlgebraicComplexPoint.ofAffinePoint_faceAffinePointMap hτ_face]
  congr 1; refine AffineSemigroupComplexPoint.ext fun m ↦ ?_
  rw [coxChartToAffinePoint_apply_single]
  by_cases hm : m ∈ dualSemigroupPerp Φ.lattice τ.val τ.val
  · let q := ePerp.symm ⟨m, hm⟩
    have hmq : (ePerp q : dualSemigroup Φ.lattice τ.val) = m :=
      congrArg Subtype.val (ePerp.apply_symm_apply ⟨m, hm⟩)
    have hprod_eq : (∏ ρ : Φ.Ray, z ρ ^ m.val (Φ.rayGenerator ρ)) =
        ∏ ρ : Φ.Ray, (t ρ : ℂ) ^ m.val (Φ.rayGenerator ρ) :=
      Finset.prod_congr rfl fun ρ _ ↦ by
        by_cases hρ : ρ.toCone ≤ τ
        · have hm0 : m.val (Φ.rayGenerator ρ) = 0 := by
            have hr := mem_dualSemigroupPerp_iff.1 hm (i (Φ.rayGenerator ρ))
              (Φ.rayGenerator_mem_of_le hρ)
            rwa [Φ.lattice.realCharacter_apply, Int.cast_eq_zero] at hr
          rw [hm0, zpow_zero, zpow_zero]
        · simp [z, hρ]
    have ht_eval := congrArg Units.val (DFunLike.congr_fun ht (Multiplicative.ofAdd m.val))
    rw [rayTorusToCharHom_ofAdd, ← Units.coeHom_apply, map_prod] at ht_eval
    simp only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val] at ht_eval
    rw [hprod_eq, ht_eval]
    have hcomp_q : compMk q = m.val := by
      ext n
      have hmqn := DFunLike.congr_fun (congrArg Subtype.val hmq) n
      rw [coe_quotientConeSublatticeCharEquiv_apply] at hmqn
      exact hmqn
    have hχq := DFunLike.congr_fun hχN q
    change χN (compMk q) = χ₀ q at hχq
    change ((Additive.toMul (χN m.val) : ℂˣ) : ℂ) = _
    rw [← hcomp_q, hχq, ← hmq]; rfl
  · rw [hxτ_zero m hm]
    have hex_ne : ∃ ρ : Φ.Ray, ρ.toCone ≤ τ ∧ m.val (Φ.rayGenerator ρ) ≠ 0 := by
      by_contra! hall0; apply hm; rw [mem_dualSemigroupPerp_iff]
      exact fun _ hy ↦ mem_ker_realCharacter_of_mem_cone τ hall0 hy
    obtain ⟨ρ₀, hρ₀, hne0⟩ := hex_ne
    exact Finset.prod_eq_zero (Finset.mem_univ ρ₀) (by simp [z, hρ₀, zero_zpow _ hne0])

private theorem isSimplicial_of_injective_coxQuotientToComplexPoint {Φ : Fan i}
    (hspan : Φ.HasSpanningRays) (hinj : Function.Injective (Φ.coxQuotientToComplexPoint hspan)) :
    Φ.IsSimplicial := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  rw [Φ.isSimplicial_iff]
  intro σ hσ; by_contra hnot_sim
  -- Step 1: Extract a nontrivial ray relation with a negative coefficient `c' ρ₁ < 0`.
  have hnot_li : ¬ LinearIndependent ℝ
      (fun r : ToricRay σ ↦ i (primitiveGenerator Φ.lattice (Φ.isToricCone hσ) r)) :=
    fun hli ↦ hnot_sim ((isSimplicialCone_iff_linearIndependent_primitiveGenerator Φ.lattice).2
      ⟨Φ.isToricCone hσ, hli⟩)
  let σc : Φ.cones := ⟨σ, hσ⟩
  have hnot_li_ray : ¬ LinearIndependent ℝ
      (fun ρ : {ρ : Φ.Ray // ρ.toCone ≤ σc} ↦ i (Φ.rayGenerator ρ.val)) := fun hli ↦ hnot_li <| by
    have hcomp := hli.comp (Φ.rayEquiv σc).symm (Φ.rayEquiv σc).symm.injective
    have hfun : ((fun ρ : {ρ : Φ.Ray // ρ.toCone ≤ σc} ↦ i (Φ.rayGenerator ρ.val)) ∘
        (Φ.rayEquiv σc).symm) =
        fun r : ToricRay σ ↦ i (primitiveGenerator Φ.lattice (Φ.isToricCone hσ) r) :=
      funext fun r ↦ by
        have h1 := Φ.primitiveGenerator_rayEquiv σc ((Φ.rayEquiv σc).symm r)
        rw [Equiv.apply_symm_apply] at h1; exact congrArg i h1.symm
    rwa [hfun] at hcomp
  rw [Fintype.linearIndependent_iff] at hnot_li_ray; push Not at hnot_li_ray
  obtain ⟨c, hc_sum, ρ_ne, hρ_ne⟩ := hnot_li_ray
  obtain ⟨c', hc'_sum, ρ₁, hρ₁_neg⟩ : ∃ c' : {ρ : Φ.Ray // ρ.toCone ≤ σc} → ℝ,
      (∑ ρ, c' ρ • i (Φ.rayGenerator ρ.val) = 0) ∧ ∃ ρ₁, c' ρ₁ < 0 := by
    rcases lt_or_gt_of_ne hρ_ne with hlt | hgt
    · exact ⟨c, hc_sum, ρ_ne, hlt⟩
    · exact ⟨-c, by simp [hc_sum, neg_smul, Finset.sum_neg_distrib], ρ_ne, by simp [hgt]⟩
  -- Step 2: Form the total and partial indicator tuples `zTot` and `zPart` in `W_σ(ℂ)`.
  let zTot : Φ.Ray → ℂ := fun ρ ↦ if ρ.toCone ≤ σc then 0 else 1
  let zPart : Φ.Ray → ℂ := fun ρ ↦
    if h : ρ.toCone ≤ σc then (if 0 ≤ c' ⟨ρ, h⟩ then 0 else 1) else 1
  have hzTot_ch : zTot ∈ Φ.coxChartOpen ℂ σc :=
    (Φ.mem_coxChartOpen_iff_forall_ne_zero σc).2 fun ρ hρ ↦ by simp [zTot, hρ]
  have hzPart_ch : zPart ∈ Φ.coxChartOpen ℂ σc :=
    (Φ.mem_coxChartOpen_iff_forall_ne_zero σc).2 fun ρ hρ ↦ by simp [zPart, hρ]
  have hzTot_reg : zTot ∈ Φ.coxRegularOpen ℂ :=
    (Φ.iUnion_coxChartOpen_eq_coxRegularOpen ℂ) ▸ Set.mem_iUnion.2 ⟨σc, hzTot_ch⟩
  have hzPart_reg : zPart ∈ Φ.coxRegularOpen ℂ :=
    (Φ.iUnion_coxChartOpen_eq_coxRegularOpen ℂ) ▸ Set.mem_iUnion.2 ⟨σc, hzPart_ch⟩
  -- Step 3: Show `zTot` and `zPart` have equal chart evaluations, contradicting injectivity.
  have heval_eq : Φ.coxEvalComplexPoint hspan ⟨zTot, hzTot_reg⟩ =
      Φ.coxEvalComplexPoint hspan ⟨zPart, hzPart_reg⟩ := by
    rw [Φ.coxEvalComplexPoint_eq_ofAffinePoint hspan ⟨zTot, hzTot_reg⟩ σc hzTot_ch,
      Φ.coxEvalComplexPoint_eq_ofAffinePoint hspan ⟨zPart, hzPart_reg⟩ σc hzPart_ch]
    congr 1; refine AffineSemigroupComplexPoint.ext fun m ↦ ?_
    rw [coxChartToAffinePoint_apply_single, coxChartToAffinePoint_apply_single]
    by_cases hall0 : ∀ ρ : {ρ : Φ.Ray // ρ.toCone ≤ σc}, 0 ≤ c' ρ →
        m.val (Φ.rayGenerator ρ.val) = 0
    · have hall_all : ∀ ρ : {ρ : Φ.Ray // ρ.toCone ≤ σc}, m.val (Φ.rayGenerator ρ.val) = 0 := by
        have hreal0 : ∑ ρ : {ρ : Φ.Ray // ρ.toCone ≤ σc},
            (-c' ρ) * (m.val (Φ.rayGenerator ρ.val) : ℝ) = 0 := by
          have h0 := congrArg (Φ.lattice.realCharacter m.val) hc'_sum
          rw [map_sum, map_zero] at h0
          simp only [map_smul, Φ.lattice.realCharacter_apply, smul_eq_mul] at h0
          simp_rw [neg_mul, Finset.sum_neg_distrib, h0, neg_zero]
        have hsplit : ∀ ρ : {ρ : Φ.Ray // ρ.toCone ≤ σc},
            0 ≤ (-c' ρ) * (m.val (Φ.rayGenerator ρ.val) : ℝ) := fun ρ ↦ by
          by_cases hc0 : 0 ≤ c' ρ
          · rw [hall0 ρ hc0]; simp
          · exact mul_nonneg (by linarith) (Int.cast_nonneg_iff.2
              ((Φ.mem_dualSemigroup_iff_rayGenerator σc m.val).1 m.property ρ.val ρ.property))
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun ρ _ ↦ hsplit ρ).1 hreal0
        intro ρ; by_cases hc0 : 0 ≤ c' ρ
        · exact hall0 ρ hc0
        · exact Int.cast_eq_zero.1 ((mul_eq_zero.1 (hterm0 ρ (Finset.mem_univ ρ))).resolve_left
            (by linarith))
      rw [Finset.prod_eq_one fun ρ _ ↦ by
            by_cases hρ : ρ.toCone ≤ σc
            · rw [hall_all ⟨ρ, hρ⟩, zpow_zero]
            · simp [zTot, hρ],
          Finset.prod_eq_one fun ρ _ ↦ by
            by_cases hρ : ρ.toCone ≤ σc
            · rw [hall_all ⟨ρ, hρ⟩, zpow_zero]
            · simp [zPart, hρ]]
    · push Not at hall0; obtain ⟨ρ₀, hc₀, hm_ne⟩ := hall0
      rw [Finset.prod_eq_zero (Finset.mem_univ ρ₀.val)
          (by simp [zTot, ρ₀.property, zero_zpow _ hm_ne]),
        Finset.prod_eq_zero (Finset.mem_univ ρ₀.val)
          (by simp [zPart, ρ₀.property, hc₀, zero_zpow _ hm_ne])]
  obtain ⟨g, hg⟩ := Quotient.exact' (hinj heval_eq)
  have hcoord := congrFun (congrArg Subtype.val hg) ρ₁.val
  change ((g.evalClass (Φ.coxRayWeight ρ₁.val) : ℂˣ) : ℂ) * zPart ρ₁.val = zTot ρ₁.val at hcoord
  have hzTot0 : zTot ρ₁.val = 0 := ite_eq_left ρ₁.property
  have hzPart1 : zPart ρ₁.val = 1 := by simp [zPart, ρ₁.property, not_le.2 hρ₁_neg]
  rw [hzPart1, mul_one, hzTot0] at hcoord; exact Units.ne_zero _ hcoord

private theorem cone_le_of_ofAffinePoint_eq {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    {υ₁ υ₂ : Φ.cones} {y₁ y₂ : Φ.Ray → ℂ}
    (hy₁ : y₁ ∈ Φ.coxChartOpen ℂ υ₁) (hy₂ : y₂ ∈ Φ.coxChartOpen ℂ υ₂)
    (hy₁_rays : ∀ ρ : Φ.Ray, ρ.toCone ≤ υ₁ ↔ y₁ ρ = 0)
    (heq : AlgebraicComplexPoint.ofAffinePoint υ₁ (Φ.coxChartToAffinePoint hspan υ₁ y₁ hy₁) =
      AlgebraicComplexPoint.ofAffinePoint υ₂ (Φ.coxChartToAffinePoint hspan υ₂ y₂ hy₂)) :
    υ₁ ≤ υ₂ := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  obtain ⟨w, hw₁, -⟩ := (AlgebraicComplexPoint.ofAffinePoint_eq_ofAffinePoint_iff _ _).1 heq
  obtain ⟨m, hm_mem, hm_cut⟩ :=
    (Φ.isToricCone υ₁.property).rational.exists_mem_dualSemigroup_inf_ker_eq
      Φ.lattice (Φ.inf_isFaceOf_left υ₁.property υ₂.property)
  have hne0 : Φ.coxChartToAffinePoint hspan υ₁ y₁ hy₁
      (MonoidAlgebra.single (Multiplicative.ofAdd ⟨m, hm_mem⟩) 1) ≠ 0 := by
    rw [← hw₁]; exact faceAffinePointMap_apply_single_ne_zero Φ.lattice _ w
      fun x hx ↦ (hm_cut ▸ hx).2
  rw [coxChartToAffinePoint_apply_single] at hne0
  have hm_zero : ∀ ρ : Φ.Ray, ρ.toCone ≤ υ₁ → m (Φ.rayGenerator ρ) = 0 := fun ρ hρ ↦
    by_contra fun hm_ne ↦ hne0 <| Finset.prod_eq_zero (Finset.mem_univ ρ) <| by
      rw [(hy₁_rays ρ).1 hρ, zero_zpow _ hm_ne]
  have hker : υ₁.val ≤ PointedCone.ofSubmodule (LinearMap.ker (Φ.lattice.realCharacter m)) :=
    fun _ hx ↦ LinearMap.mem_ker.2 (mem_ker_realCharacter_of_mem_cone υ₁ hm_zero hx)
  exact fun x hx ↦ (hm_cut ▸ ⟨hx, hker hx⟩ : x ∈ υ₁.val ⊓ υ₂.val).2

private theorem injective_coxQuotientToComplexPoint_of_isSimplicial {Φ : Fan i}
    (hspan : Φ.HasSpanningRays) (hsim : Φ.IsSimplicial) :
    Function.Injective (Φ.coxQuotientToComplexPoint hspan) := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  rw [Φ.isSimplicial_iff] at hsim
  intro q₁ q₂ hq
  induction q₁ using Quotient.inductionOn with | h z₁ =>
  induction q₂ using Quotient.inductionOn with | h z₂ =>
  -- Step 1: Identify minimal cones `τ₁, τ₂` corresponding to the zero-coordinates of `z₁, z₂`.
  rw [coxQuotientToComplexPoint_mk, coxQuotientToComplexPoint_mk] at hq
  have hz₁_mem : z₁.val ∈ ⋃ σ : Φ.cones, Φ.coxChartOpen ℂ σ := by
    rw [Φ.iUnion_coxChartOpen_eq_coxRegularOpen ℂ]; exact z₁.property
  have hz₂_mem : z₂.val ∈ ⋃ σ : Φ.cones, Φ.coxChartOpen ℂ σ := by
    rw [Φ.iUnion_coxChartOpen_eq_coxRegularOpen ℂ]; exact z₂.property
  obtain ⟨σ₁, hz₁_σ⟩ := Set.mem_iUnion.1 hz₁_mem
  obtain ⟨σ₂, hz₂_σ⟩ := Set.mem_iUnion.1 hz₂_mem
  obtain ⟨τ₁, _, hτ₁_rays⟩ := Φ.exists_cone_rays_eq (S := {ρ | z₁.val ρ = 0})
    (hsim σ₁.val σ₁.property).isSimplicial fun ρ hρ ↦ by
      by_contra hnot; exact (Φ.mem_coxChartOpen_iff_forall_ne_zero σ₁).1 hz₁_σ ρ hnot hρ
  obtain ⟨τ₂, _, hτ₂_rays⟩ := Φ.exists_cone_rays_eq (S := {ρ | z₂.val ρ = 0})
    (hsim σ₂.val σ₂.property).isSimplicial fun ρ hρ ↦ by
      by_contra hnot; exact (Φ.mem_coxChartOpen_iff_forall_ne_zero σ₂).1 hz₂_σ ρ hnot hρ
  have hz₁_τ : z₁.val ∈ Φ.coxChartOpen ℂ τ₁ :=
    (Φ.mem_coxChartOpen_iff_forall_ne_zero τ₁).2 fun ρ hρ h0 ↦ hρ ((hτ₁_rays ρ).2 h0)
  have hz₂_τ : z₂.val ∈ Φ.coxChartOpen ℂ τ₂ :=
    (Φ.mem_coxChartOpen_iff_forall_ne_zero τ₂).2 fun ρ hρ h0 ↦ hρ ((hτ₂_rays ρ).2 h0)
  -- Step 2: Deduce `τ₁ = τ₂` and equal chart points on `τ₁`.
  have hpt_eq : AlgebraicComplexPoint.ofAffinePoint τ₁
      (Φ.coxChartToAffinePoint hspan τ₁ z₁.val hz₁_τ) =
      AlgebraicComplexPoint.ofAffinePoint τ₂
        (Φ.coxChartToAffinePoint hspan τ₂ z₂.val hz₂_τ) := by
    rwa [← Φ.coxEvalComplexPoint_eq_ofAffinePoint hspan z₁ τ₁ hz₁_τ,
      ← Φ.coxEvalComplexPoint_eq_ofAffinePoint hspan z₂ τ₂ hz₂_τ]
  have hτ_eq : τ₁ = τ₂ := le_antisymm
    (cone_le_of_ofAffinePoint_eq hspan hz₁_τ hz₂_τ hτ₁_rays hpt_eq)
    (cone_le_of_ofAffinePoint_eq hspan hz₂_τ hz₁_τ hτ₂_rays hpt_eq.symm)
  subst hτ_eq
  have hchart_eq := AlgebraicComplexPoint.ofAffinePoint_injective τ₁ hpt_eq
  -- Step 3: Extend the coordinatewise ratio off `τ₁` to `g ∈ Φ.CoxGroup ℂ` with `g • z₂ = z₁`.
  let r : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ τ₁ → ℂˣ := fun ρ hρ ↦
    Units.mk0 (z₁.val ρ / z₂.val ρ) (div_ne_zero
      ((Φ.mem_coxChartOpen_iff_forall_ne_zero τ₁).1 hz₁_τ ρ hρ)
      ((Φ.mem_coxChartOpen_iff_forall_ne_zero τ₁).1 hz₂_τ ρ hρ))
  obtain ⟨g, hg⟩ := exists_coxGroup_evalClass_eq_of_compl Φ τ₁ r fun m hm0 ↦ by
    rw [finsum_eq_sum_of_fintype]
    have hm_dual : m ∈ dualSemigroup Φ.lattice τ₁.val :=
      (Φ.mem_dualSemigroup_iff_rayGenerator τ₁ m).2 fun ρ hρ ↦ by rw [hm0 ρ hρ]
    have heval_m := congrArg (· (MonoidAlgebra.single (Multiplicative.ofAdd ⟨m, hm_dual⟩) 1))
      hchart_eq
    rw [coxChartToAffinePoint_apply_single, coxChartToAffinePoint_apply_single] at heval_m
    have hsub : ∀ y : Φ.Ray → ℂ, (∏ ρ : Φ.Ray, y ρ ^ m (Φ.rayGenerator ρ)) =
        ∏ ρ : {ρ : Φ.Ray // ¬ ρ.toCone ≤ τ₁}, y ρ.val ^ m (Φ.rayGenerator ρ.val) := fun y ↦ by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun ρ : Φ.Ray ↦ ρ.toCone ≤ τ₁),
        Finset.prod_eq_one fun ρ _ ↦ by rw [hm0 ρ.val ρ.property, zpow_zero], one_mul]
    rw [hsub z₁.val, hsub z₂.val] at heval_m
    have hne2 : (∏ ρ : {ρ : Φ.Ray // ¬ ρ.toCone ≤ τ₁}, z₂.val ρ.val ^ m (Φ.rayGenerator ρ.val)) ≠
        0 := Finset.prod_ne_zero_iff.2 fun ρ _ ↦ zpow_ne_zero _
      ((Φ.mem_coxChartOpen_iff_forall_ne_zero τ₁).1 hz₂_τ ρ.val ρ.property)
    have hprod1 : (∏ ρ : {ρ : Φ.Ray // ¬ ρ.toCone ≤
        τ₁}, r ρ.val ρ.property ^ m (Φ.rayGenerator ρ.val)) =
        1 := by
      apply Units.ext; rw [Units.val_one, ← Units.coeHom_apply, map_prod]
      simp only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, r, Units.val_mk0, div_zpow,
        Finset.prod_div_distrib]
      exact (div_eq_one_iff_eq hne2).2 heval_m
    have hprod0 := congrArg Additive.ofMul hprod1
    rwa [ofMul_one, ofMul_prod] at hprod0
  refine Quotient.sound' ⟨g, Subtype.ext (funext fun ρ ↦ ?_)⟩
  change ((g.evalClass (Φ.coxRayWeight ρ) : ℂˣ) : ℂ) * z₂.val ρ = z₁.val ρ
  by_cases hρ : ρ.toCone ≤ τ₁
  · rw [(hτ₁_rays ρ).1 hρ, (hτ₂_rays ρ).1 hρ, mul_zero]
  · rw [hg ρ hρ]; simp only [r, Units.val_mk0]
    exact div_mul_cancel₀ _ ((Φ.mem_coxChartOpen_iff_forall_ne_zero τ₁).1 hz₂_τ ρ hρ)

/-- **Cox's Geometric Quotient Criterion**: under `Φ.HasSpanningRays`,
`Φ.coxQuotientToComplexPoint hspan` is bijective if and only if `Φ` is simplicial. -/
theorem bijective_coxQuotientToComplexPoint_iff_isSimplicial {Φ : Fan i}
    (hspan : Φ.HasSpanningRays) :
    Function.Bijective (Φ.coxQuotientToComplexPoint hspan) ↔ Φ.IsSimplicial :=
  ⟨fun hbij ↦ isSimplicial_of_injective_coxQuotientToComplexPoint hspan hbij.1,
    fun hsim ↦ ⟨injective_coxQuotientToComplexPoint_of_isSimplicial hspan hsim,
      Φ.surjective_coxQuotientToComplexPoint hspan⟩⟩

end ComplexSchemeQuotient

/-! ### 2. Orbifold Cone Stabilizers, Slice Quotients, and Batyrev–Cox Quasi-Smoothness -/

section OrbifoldAndQuasiSmoothSlice

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The orbifold stabilizer subgroup `G_σ(k) = {g ∈ G_k(Φ) | ∀ ρ ∉ σ(1), g([D_ρ]) = 1}`. -/
noncomputable def coneStabilizer (Φ : Fan i) (k : Type*) [CommMonoid k] (σ : Φ.cones) :
    Subgroup (Φ.CoxGroup k) where
  carrier := {g | ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → g.evalClass (Φ.coxRayWeight ρ) = 1}
  one_mem' _ _ := CoxGroup.one_evalClass _
  mul_mem' ha hb ρ hρ := by rw [CoxGroup.mul_evalClass, ha ρ hρ, hb ρ hρ, one_mul]
  inv_mem' ha ρ hρ := by rw [CoxGroup.inv_evalClass, ha ρ hρ, inv_one]

/-- Definitional unfolding of `Φ.coneStabilizer k σ`. -/
theorem coneStabilizer_def (Φ : Fan i) (k : Type*) [CommMonoid k] (σ : Φ.cones) :
    (Φ.coneStabilizer k σ : Set (Φ.CoxGroup k)) =
      {g | ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → g.evalClass (Φ.coxRayWeight ρ) = 1} := (rfl)

@[simp, grind =] theorem mem_coneStabilizer_iff (Φ : Fan i) {k : Type*} [CommMonoid k]
    (σ : Φ.cones) {g : Φ.CoxGroup k} :
    g ∈ Φ.coneStabilizer k σ ↔
      ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → g.evalClass (Φ.coxRayWeight ρ) = 1 := Iff.rfl

/-- Diagonal action of `Φ.coneStabilizer k σ` on the cone slice `Φ.coneRayFinset σ → k`. -/
noncomputable instance instMulActionConeStabilizerSlice (Φ : Fan i) (k : Type*) [CommMonoid k]
    (σ : Φ.cones) : MulAction (Φ.coneStabilizer k σ) (Φ.coneRayFinset σ → k) where
  smul g u ρ := ((g.val.evalClass (Φ.coxRayWeight ρ.val) : kˣ) : k) * u ρ
  one_smul u := funext fun ρ ↦ by
    change (((1 : Φ.CoxGroup k).evalClass (Φ.coxRayWeight ρ.val) : kˣ) : k) * u ρ = u ρ
    rw [CoxGroup.one_evalClass, Units.val_one, one_mul]
  mul_smul g₁ g₂ u := funext fun ρ ↦ by
    change (((g₁.val * g₂.val).evalClass (Φ.coxRayWeight ρ.val) : kˣ) : k) * u ρ =
      ((g₁.val.evalClass (Φ.coxRayWeight ρ.val) : kˣ) : k) *
        (((g₂.val.evalClass (Φ.coxRayWeight ρ.val) : kˣ) : k) * u ρ)
    rw [CoxGroup.mul_evalClass, Units.val_mul, mul_assoc]

/-- Canonical slice embedding `extendByOne σ : (Φ.coneRayFinset σ → k) → (Φ.Ray → k)` setting all
coordinates outside `σ(1)` equal to `1`. -/
noncomputable def extendByOne (Φ : Fan i) {k : Type*} [One k] (σ : Φ.cones)
    (u : Φ.coneRayFinset σ → k) : Φ.Ray → k := by
  classical exact fun ρ ↦ if h : ρ ∈ Φ.coneRayFinset σ then u ⟨ρ, h⟩ else 1

/-- Evaluating `Φ.extendByOne σ u` on a ray inside `σ` recovers `u ρ`. -/
@[simp, grind =] theorem extendByOne_apply_mem (Φ : Fan i) {k : Type*} [One k] (σ : Φ.cones)
    (u : Φ.coneRayFinset σ → k) (ρ : Φ.coneRayFinset σ) :
    Φ.extendByOne σ u ρ.val = u ρ := by classical simp [extendByOne, ρ.property]

/-- Evaluating `Φ.extendByOne σ u` on a ray outside `σ` yields `1`. -/
@[simp, grind =] theorem extendByOne_apply_of_not_le (Φ : Fan i) {k : Type*} [One k] (σ : Φ.cones)
    (u : Φ.coneRayFinset σ → k) {ρ : Φ.Ray} (hρ : ¬ ρ.toCone ≤ σ) :
    Φ.extendByOne σ u ρ = 1 := by
  classical simp [extendByOne, (Φ.mem_coneRayFinset σ ρ).not.2 hρ]

/-- Over `[CommSemiring k] [Nontrivial k]`, every `Φ.extendByOne σ u` lies in `Φ.coxChartOpen k σ`.
-/
theorem extendByOne_mem_coxChartOpen (Φ : Fan i) {k : Type*} [CommSemiring k] [Nontrivial k]
    (σ : Φ.cones) (u : Φ.coneRayFinset σ → k) :
    Φ.extendByOne σ u ∈ Φ.coxChartOpen k σ := by
  rw [mem_coxChartOpen_iff, coxConeMonomial_def, map_prod,
    Finset.prod_eq_one fun ρ hρ ↦ by
      simp [Φ.extendByOne_apply_of_not_le σ u ((Φ.mem_complRayFinset σ ρ).1 hρ)]]
  exact one_ne_zero

/-- `Φ.extendByOne σ` is equivariant with respect to `Φ.coneStabilizer k σ`. -/
theorem extendByOne_smul (Φ : Fan i) {k : Type*} [CommSemiring k] (σ : Φ.cones)
    (g : Φ.coneStabilizer k σ) (u : Φ.coneRayFinset σ → k) :
    Φ.extendByOne σ (g • u) = g.val • Φ.extendByOne σ u := by
  funext ρ; by_cases hρ : ρ.toCone ≤ σ
  · have hmem : ρ ∈ Φ.coneRayFinset σ := (Φ.mem_coneRayFinset σ ρ).2 hρ
    rw [Φ.extendByOne_apply_mem σ (g • u) ⟨ρ, hmem⟩, smul_coxGroup_apply,
      Φ.extendByOne_apply_mem σ u ⟨ρ, hmem⟩]; rfl
  · rw [Φ.extendByOne_apply_of_not_le σ (g • u) hρ, smul_coxGroup_apply,
      Φ.extendByOne_apply_of_not_le σ u hρ, g.property ρ hρ, Units.val_one, one_mul]

private theorem span_cone_and_coneSublattice_eq_top {Φ : Fan i} {σ : Φ.cones}
    (hσ : σ.val.IsSimplicial) (hdim : (Φ.coneRayFinset σ).card = Module.finrank ℝ V) :
    Submodule.span ℝ (σ.val : Set V) = ⊤ ∧ coneSublattice i σ.val = ⊤ := by
  have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
  have hsim : IsSimplicialCone i σ.val := ⟨Φ.isToricCone σ.property, hσ⟩
  let eRay : Φ.coneRayFinset σ ≃ ToricRay σ.val :=
    (Equiv.subtypeEquivRight fun ρ ↦ Φ.mem_coneRayFinset σ ρ).trans (Φ.rayEquiv σ)
  have hcard : Nat.card (ToricRay σ.val) = Module.finrank ℝ V := by
    rw [← Nat.card_congr eRay, Nat.card_eq_fintype_card, Fintype.card_coe, hdim]
  have hspan : Submodule.span ℝ (σ.val : Set V) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hsim.finrank_span.trans hcard)
  exact ⟨hspan, eq_top_iff.2 fun _ _ ↦ mem_coneSublattice.2 (hspan ▸ Submodule.mem_top)⟩

/-- Over any integral domain `k` (in particular `ℂ`), the orbifold cone stabilizer
`Φ.coneStabilizer k σ` of a full-dimensional simplicial cone `σ` is finite. -/
theorem finite_coneStabilizer {Φ : Fan i} (k : Type*) [CommRing k] [IsDomain k] {σ : Φ.cones}
    (hσ : σ.val.IsSimplicial) (hdim : (Φ.coneRayFinset σ).card = Module.finrank ℝ V) :
    Finite (Φ.coneStabilizer k σ) := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  -- Step 1: Set up the cone multiplicity `d > 0` and ray basis `bσ` for `d • N ⊆ raySublattice`.
  have hsim : IsSimplicialCone i σ.val := ⟨Φ.isToricCone σ.property, hσ⟩
  have htop := (span_cone_and_coneSublattice_eq_top hσ hdim).2
  let d := coneMultiplicity Φ.lattice (Φ.isToricCone σ.property)
  have hd_pos : 0 < d := hsim.coneMultiplicity_pos Φ.lattice
  have hd_mem : ∀ n : N, d • n ∈ TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone σ.property) :=
    fun n ↦ hsim.coneMultiplicity_nsmul_mem_raySublattice Φ.lattice n (htop ▸ trivial)
  let bσ := hsim.rayBasis Φ.lattice
  -- Step 2: Show every `g ∈ G_σ(k)` has `g([D_ρ]) ^ d = 1` for all rays `ρ`.
  have hpow : ∀ (g : Φ.coneStabilizer k σ) (ρ : Φ.Ray),
      g.val.evalClass (Φ.coxRayWeight ρ) ^ d = 1 := fun g ρ ↦ by
    by_cases hρ : ρ.toCone ≤ σ
    · let r₀ := ρ.toToricRay Φ σ hρ
      let m : N →+ ℤ :=
        { toFun := fun n ↦ bσ.coord r₀ ⟨d • n, hd_mem n⟩
          map_zero' := by
            have h0 : (⟨d • (0 : N), hd_mem 0⟩ :
                TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone σ.property)) = 0 :=
              Subtype.ext (smul_zero d)
            rw [h0, map_zero]
          map_add' := fun n₁ n₂ ↦ by
            have hadd : (⟨d • (n₁ + n₂), hd_mem (n₁ + n₂)⟩ :
                TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone σ.property)) =
                ⟨d • n₁, hd_mem n₁⟩ + ⟨d • n₂, hd_mem n₂⟩ := Subtype.ext (smul_add d n₁ n₂)
            rw [hadd, map_add] }
      have hker : Φ.coxGroupToRayTorus g.val ∈ MonoidHom.ker (Φ.rayTorusToCharHom (k := k)) := by
        rw [Φ.ker_rayTorusToCharHom]; exact ⟨g.val, rfl⟩
      have hm1 := DFunLike.congr_fun hker (Multiplicative.ofAdd m)
      rw [rayTorusToCharHom_ofAdd, MonoidHom.one_apply, Finset.prod_eq_single ρ] at hm1
      · have hmρ : m (Φ.rayGenerator ρ) = (d : ℤ) := by
          have hb_eq : (⟨d • Φ.rayGenerator ρ, hd_mem _⟩ :
              TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone σ.property)) = d • bσ r₀ :=
            Subtype.ext (by
              rw [AddSubgroup.coe_nsmul, IsSimplicialCone.coe_rayBasis_apply,
                Φ.primitiveGenerator_toToricRay])
          change bσ.coord r₀ ⟨d • Φ.rayGenerator ρ, hd_mem _⟩ = d
          rw [hb_eq, map_nsmul, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_same, nsmul_one]
        simpa [hmρ] using hm1
      · intro ν _ hνρ; by_cases hν : ν.toCone ≤ σ
        · let r := ν.toToricRay Φ σ hν
          have hne_r : r ≠ r₀ := fun hEq ↦ hνρ <| Subtype.ext <| Subtype.ext <| by
            simpa [r, r₀] using congrArg ToricRay.toPointedCone hEq
          have hmν : m (Φ.rayGenerator ν) = 0 := by
            have hb_eq : (⟨d • Φ.rayGenerator ν, hd_mem _⟩ :
                TauCeti.Toric.raySublattice Φ.lattice (Φ.isToricCone σ.property)) = d • bσ r :=
              Subtype.ext (by
                rw [AddSubgroup.coe_nsmul, IsSimplicialCone.coe_rayBasis_apply,
                  Φ.primitiveGenerator_toToricRay])
            change bσ.coord r₀ ⟨d • Φ.rayGenerator ν, hd_mem _⟩ = 0
            rw [hb_eq, map_nsmul, Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne hne_r.symm, smul_zero]
          rw [hmν, zpow_zero]
        · rw [coxGroupToRayTorus_apply, g.property ν hν, one_zpow]
      · exact fun hnot ↦ (hnot (Finset.mem_univ ρ)).elim
    · rw [g.property ρ hρ, one_pow]
  -- Step 3: Embed `G_σ(k)` into functions from `Φ.Ray` to the finite set of `d`-th roots.
  let P : Polynomial k := Polynomial.X ^ d - 1
  have hP0 : P ≠ 0 := fun h0 ↦ by
    have hcoeff0 : (Polynomial.X ^ d - 1 : Polynomial k).coeff 0 = -1 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
        ite_eq_right (Ne.symm hd_pos.ne'), ite_eq_left rfl, zero_sub]
    change P.coeff 0 = -1 at hcoeff0
    rw [h0, Polynomial.coeff_zero] at hcoeff0
    exact one_ne_zero (neg_eq_zero.1 hcoeff0.symm)
  have hroots_fin : {u : kˣ | u ^ d = 1}.Finite := by
    have hsub : ((↑) : kˣ → k) '' {u : kˣ | u ^ d = 1} ⊆ (P.roots.toFinset : Set k) := by
      rintro _ ⟨u, hu, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0]
      change Polynomial.eval (u : k) P = 0
      have hu' : (u : k) ^ d = 1 := by rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
      simp [P, hu']
    exact Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) Units.val_injective.injOn
  have : Finite {u : kˣ // u ^ d = 1} := hroots_fin.to_subtype
  exact Finite.of_injective (fun (g : Φ.coneStabilizer k σ) ρ ↦
    (⟨g.val.evalClass (Φ.coxRayWeight ρ), hpow g ρ⟩ : {u : kˣ // u ^ d = 1}))
    fun g₁ g₂ h ↦ Subtype.ext <| Φ.coxGroupToRayTorus_injective <| funext fun ρ ↦ by
      simpa [coxGroupToRayTorus_apply] using congrArg Subtype.val (congrFun h ρ)

/-- Slice quotient bijection `(Φ.coneRayFinset σ → k) / Φ.coneStabilizer k σ ≃
W_σ(k) / Φ.CoxGroup k` for any full-dimensional simplicial cone `σ` over an algebraically closed
field `k`. -/
noncomputable def coneSliceQuotientEquiv {Φ : Fan i} (k : Type*) [Field k] [IsAlgClosed k]
    {σ : Φ.cones} (hσ : σ.val.IsSimplicial)
    (hdim : (Φ.coneRayFinset σ).card = Module.finrank ℝ V) :
    MulAction.orbitRel.Quotient (Φ.coneStabilizer k σ) (Φ.coneRayFinset σ → k) ≃
      MulAction.orbitRel.Quotient (Φ.CoxGroup k) (Φ.coxChartOpen k σ) := by
  refine Equiv.ofBijective
    (Quotient.lift (fun u ↦ Quotient.mk'' ⟨Φ.extendByOne σ u, Φ.extendByOne_mem_coxChartOpen σ u⟩)
      fun u₁ u₂ ⟨g, hg⟩ ↦ Quotient.sound' ⟨g.val, Subtype.ext <| by
        change g.val • Φ.extendByOne σ u₂ = Φ.extendByOne σ u₁
        rw [← Φ.extendByOne_smul σ g u₂]; exact congrArg _ hg⟩)
    ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with | h u₁ =>
    induction q₂ using Quotient.inductionOn with | h u₂ =>
    obtain ⟨g, hg⟩ := Quotient.exact' hq
    have hg_fun : g • Φ.extendByOne σ u₂ = Φ.extendByOne σ u₁ := congrArg Subtype.val hg
    have hg_stab : g ∈ Φ.coneStabilizer k σ := (Φ.mem_coneStabilizer_iff σ).2 fun ρ hρ ↦ by
      have hρ_eq := congrFun hg_fun ρ
      rw [smul_coxGroup_apply, Φ.extendByOne_apply_of_not_le σ u₂ hρ,
        Φ.extendByOne_apply_of_not_le σ u₁ hρ, mul_one] at hρ_eq
      exact Units.ext hρ_eq
    refine Quotient.sound' ⟨⟨g, hg_stab⟩, funext fun ρ ↦ ?_⟩
    have hρ_eq := congrFun hg_fun ρ.val
    rwa [smul_coxGroup_apply, Φ.extendByOne_apply_mem σ u₂ ρ,
      Φ.extendByOne_apply_mem σ u₁ ρ] at hρ_eq
  · intro q; induction q using Quotient.inductionOn with | h z =>
    have hspan_top := (span_cone_and_coneSublattice_eq_top hσ hdim).1
    let r : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → kˣ := fun ρ hρ ↦
      (Units.mk0 (z.val ρ) ((Φ.mem_coxChartOpen_iff_forall_ne_zero σ).1 z.property ρ hρ))⁻¹
    obtain ⟨g, hg⟩ := exists_coxGroup_evalClass_eq_of_compl Φ σ r fun m hm0 ↦ by
      have hker : Submodule.span ℝ (σ.val : Set V) ≤ LinearMap.ker (Φ.lattice.realCharacter m) :=
        Submodule.span_le.2 fun _ hx ↦
          LinearMap.mem_ker.2 (mem_ker_realCharacter_of_mem_cone σ hm0 hx)
      rw [hspan_top, top_le_iff] at hker
      have hm_eq0 : m = 0 := Φ.lattice.realCharacter_injective <| by
        rw [map_zero]; ext v; exact LinearMap.mem_ker.1 (hker ▸ Submodule.mem_top)
      subst hm_eq0; simp
    let u : Φ.coneRayFinset σ → k := fun ρ ↦ (g • z.val) ρ.val
    have hext : Φ.extendByOne σ u = g • z.val := funext fun ν ↦ by
      by_cases hν : ν.toCone ≤ σ
      · exact Φ.extendByOne_apply_mem σ u ⟨ν, (Φ.mem_coneRayFinset σ ν).2 hν⟩
      · rw [Φ.extendByOne_apply_of_not_le σ u hν, smul_coxGroup_apply, hg ν hν]
        simp [r, inv_mul_cancel₀ ((Φ.mem_coxChartOpen_iff_forall_ne_zero σ).1 z.property ν hν)]
    exact ⟨Quotient.mk'' u, Quotient.sound' ⟨g, Subtype.ext hext.symm⟩⟩

/-- Orbit class formula for `Φ.coneSliceQuotientEquiv`. -/
@[simp] theorem coneSliceQuotientEquiv_mk {Φ : Fan i} (k : Type*) [Field k] [IsAlgClosed k]
    {σ : Φ.cones} (hσ : σ.val.IsSimplicial)
    (hdim : (Φ.coneRayFinset σ).card = Module.finrank ℝ V) (u : Φ.coneRayFinset σ → k) :
    Φ.coneSliceQuotientEquiv k hσ hdim (Quotient.mk'' u) =
      Quotient.mk'' ⟨Φ.extendByOne σ u, Φ.extendByOne_mem_coxChartOpen σ u⟩ := (rfl)

private theorem class_euler_identity (Φ : Fan i) {R : Type*} [CommRing R]
    {α : Φ.ToricClassGroup} {f : MvPolynomial Φ.Ray R}
    (hf : f ∈ Φ.coxHomogeneousSubmodule R α) (φ : Φ.ToricClassGroup →+ ℤ) :
    let _ := Fintype.ofFinite Φ.Ray
    ∑ ρ : Φ.Ray, φ (Φ.coxRayWeight ρ) • (MvPolynomial.X ρ * MvPolynomial.pderiv ρ f) =
      φ α • f := by
  let _ := Fintype.ofFinite Φ.Ray
  rw [coxHomogeneousSubmodule_def, MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single] at hf
  refine Submodule.span_induction ?_ (by simp)
    (fun p q _ _ hp hq ↦ by simp_rw [map_add, mul_add, smul_add, Finset.sum_add_distrib, hp, hq])
    (fun c p _ hp ↦ ?_) hf
  · rintro _ ⟨a, ha, rfl⟩
    have ha' : (a.sum fun ρ n ↦ n • Φ.coxRayWeight ρ) = α := by
      rw [Set.mem_ofPred_eq, Finsupp.weight_apply] at ha; exact ha
    dsimp only; rw [MvPolynomial.single_eq_monomial]
    simp_rw [MvPolynomial.X_mul_pderiv_monomial, ← natCast_zsmul, smul_smul, ← Finset.sum_smul]
    congr 1; rw [← ha', Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum]
    exact Finset.sum_congr rfl fun ρ _ ↦ by rw [map_nsmul, nsmul_eq_mul, mul_comm]
  · have hterm : (∑ ρ : Φ.Ray, φ (Φ.coxRayWeight ρ) •
        (MvPolynomial.X ρ * MvPolynomial.pderiv ρ (c • p))) =
        c • ∑ ρ : Φ.Ray, φ (Φ.coxRayWeight ρ) • (MvPolynomial.X ρ * MvPolynomial.pderiv ρ p) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [(MvPolynomial.pderiv ρ).map_smul, mul_smul_comm, smul_comm (φ (Φ.coxRayWeight ρ)) c]
    change ∑ ρ : Φ.Ray, φ (Φ.coxRayWeight ρ) • (MvPolynomial.X ρ * MvPolynomial.pderiv ρ (c • p)) =
      φ α • (c • p)
    rw [hterm, hp, smul_comm c (φ α) p]

/-- **Batyrev–Cox Quasi-Smoothness Slice Theorem**: on a full-dimensional simplicial cone `σ` over
an algebraically closed field `k` of characteristic zero (in particular `ℂ`), a homogeneous Cox
polynomial `f ∈ Φ.coxHomogeneousSubmodule k α` has empty Jacobian singular locus in `W_σ(k)` if
and only if its slice `u ↦ f(extendByOne σ u)` has no common zero with the cone-ray partial
derivatives `pderiv ρ f` (`ρ ∈ σ(1)`). -/
theorem coxChartSingularLocus_eq_empty_iff_slice {Φ : Fan i} {k : Type*}
    [Field k] [IsAlgClosed k] [CharZero k] {σ : Φ.cones} (hσ : σ.val.IsSimplicial)
    (hdim : (Φ.coneRayFinset σ).card = Module.finrank ℝ V)
    {α : Φ.ToricClassGroup} {f : MvPolynomial Φ.Ray k}
    (hf : f ∈ Φ.coxHomogeneousSubmodule k α) :
    {z ∈ Φ.coxChartOpen k σ | MvPolynomial.eval z f = 0 ∧
        ∀ ρ : Φ.Ray, MvPolynomial.eval z (MvPolynomial.pderiv ρ f) = 0} = ∅ ↔
      {u : Φ.coneRayFinset σ → k | MvPolynomial.eval (Φ.extendByOne σ u) f = 0 ∧
        ∀ ρ : Φ.coneRayFinset σ,
          MvPolynomial.eval (Φ.extendByOne σ u) (MvPolynomial.pderiv ρ.val f) = 0} = ∅ := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  simp only [Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq, not_and]
  refine ⟨fun hemp u hfu hpderiv ↦ hemp (Φ.extendByOne σ u) (Φ.extendByOne_mem_coxChartOpen σ u)
      hfu fun ρ₀ ↦ ?_, fun hemp z hz hfz hpderiv ↦ ?_⟩
  -- Step 1: Extend vanishing of `σ(1)`-partials on the slice to all rays via class Euler identity.
  · by_cases hρ₀ : ρ₀.toCone ≤ σ
    · exact hpderiv ⟨ρ₀, (Φ.mem_coneRayFinset σ ρ₀).2 hρ₀⟩
    · have hsim : IsSimplicialCone i σ.val := ⟨Φ.isToricCone σ.property, hσ⟩
      have _ : Finite (ToricRay σ.val) := ToricRay.finite_of_fg (Φ.isToricCone σ.property).fg
      let _ : Fintype (ToricRay σ.val) := Fintype.ofFinite _
      have htop := (span_cone_and_coneSublattice_eq_top hσ hdim).2
      let d := coneMultiplicity Φ.lattice (Φ.isToricCone σ.property)
      have hd_pos : 0 < d := hsim.coneMultiplicity_pos Φ.lattice
      have hd_mem := hsim.coneMultiplicity_nsmul_mem_raySublattice Φ.lattice
        (Φ.rayGenerator ρ₀) (htop ▸ trivial)
      let bσ := hsim.rayBasis Φ.lattice
      let coeff : ToricRay σ.val → ℤ := bσ.repr ⟨d • Φ.rayGenerator ρ₀, hd_mem⟩
      let w : Φ.Ray → ℤ := fun ρ ↦
        if h : ρ.toCone ≤ σ then -coeff (ρ.toToricRay Φ σ h)
        else if ρ = ρ₀ then (d : ℤ) else 0
      have hw_le : ∀ (ρ : Φ.Ray) (h : ρ.toCone ≤ σ), w ρ = -coeff (ρ.toToricRay Φ σ h) :=
        fun ρ h ↦ dite_eq_left h
      have hw_ρ₀ : w ρ₀ = (d : ℤ) := by dsimp only [w]; rw [dite_eq_right hρ₀, ite_eq_left rfl]
      have hw_other : ∀ (ρ : Φ.Ray), ¬ ρ.toCone ≤ σ → ρ ≠ ρ₀ → w ρ = 0 := fun ρ h1 h2 ↦ by
        dsimp only [w]; rw [dite_eq_right h1, ite_eq_right h2]
      have hw_rel : ∑ ρ : Φ.Ray, w ρ • Φ.rayGenerator ρ = 0 := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ)]
        have hb_sum := congrArg (TauCeti.Toric.raySublattice Φ.lattice
            (Φ.isToricCone σ.property)).subtype
          (bσ.sum_repr ⟨d • Φ.rayGenerator ρ₀, hd_mem⟩)
        rw [map_sum] at hb_sum
        change (∑ r : ToricRay σ.val, coeff r • (bσ r : N)) = d • Φ.rayGenerator ρ₀ at hb_sum
        rw [← Equiv.sum_comp (Φ.rayEquiv σ)] at hb_sum
        have h1 : (∑ ρ : {ρ : Φ.Ray // ρ.toCone ≤ σ}, w ρ.val • Φ.rayGenerator ρ.val) =
            -((d : ℤ) • Φ.rayGenerator ρ₀) := by
          have hlhs : (∑ ρ : {ρ : Φ.Ray // ρ.toCone ≤ σ}, w ρ.val • Φ.rayGenerator ρ.val) =
              -∑ ρ : {ρ : Φ.Ray // ρ.toCone ≤ σ},
                coeff (Φ.rayEquiv σ ρ) • (bσ (Φ.rayEquiv σ ρ) : N) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
            rw [hw_le ρ.val ρ.property, IsSimplicialCone.coe_rayBasis_apply,
              Φ.primitiveGenerator_rayEquiv σ ρ, rayEquiv_apply, neg_smul]
          rw [hlhs, hb_sum, natCast_zsmul]
        have h2 : (∑ ρ : {ρ : Φ.Ray // ¬ ρ.toCone ≤ σ}, w ρ.val • Φ.rayGenerator ρ.val) =
            (d : ℤ) • Φ.rayGenerator ρ₀ := by
          rw [Finset.sum_eq_single ⟨ρ₀, hρ₀⟩]
          · rw [hw_ρ₀]
          · intro ρ _ hne
            rw [hw_other ρ.val ρ.property (fun hEq ↦ hne (Subtype.ext hEq)), zero_smul]
          · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
        rw [h1, h2, neg_add_cancel]
      let φDiv : (Φ.Ray →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun ρ ↦ zmultiplesHom ℤ (w ρ)
      have hφDiv : ∀ m : N →+ ℤ, φDiv (Φ.principalDivisorHom m) = 0 := fun m ↦ by
        change (Φ.principalDivisorHom m).sum (fun ρ c ↦ c • w ρ) = 0
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        have hm0 := congrArg m hw_rel; rw [map_sum, map_zero] at hm0
        simpa [principalDivisorHom_apply, map_zsmul, smul_eq_mul, mul_comm] using hm0
      let φ := Φ.liftToricClassGroup φDiv hφDiv
      have heuler := congrArg (MvPolynomial.eval (Φ.extendByOne σ u))
        (Φ.class_euler_identity hf φ)
      rw [map_sum, map_zsmul, hfu, smul_zero,
        ← Fintype.sum_subtype_add_sum_subtype (fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ)] at heuler
      have hs1 : (∑ ρ : {ρ : Φ.Ray // ρ.toCone ≤ σ},
          MvPolynomial.eval (Φ.extendByOne σ u)
            (φ (Φ.coxRayWeight ρ.val) • (MvPolynomial.X ρ.val * MvPolynomial.pderiv ρ.val f))) =
                0 :=
        Finset.sum_eq_zero fun ρ _ ↦ by
          rw [map_zsmul, map_mul, hpderiv ⟨ρ.val, (Φ.mem_coneRayFinset σ ρ.val).2 ρ.property⟩,
            mul_zero, smul_zero]
      have hs2 : (∑ ρ : {ρ : Φ.Ray // ¬ ρ.toCone ≤ σ},
          MvPolynomial.eval (Φ.extendByOne σ u)
            (φ (Φ.coxRayWeight ρ.val) • (MvPolynomial.X ρ.val * MvPolynomial.pderiv ρ.val f))) =
          (d : k) * MvPolynomial.eval (Φ.extendByOne σ u) (MvPolynomial.pderiv ρ₀ f) := by
        rw [Finset.sum_eq_single ⟨ρ₀, hρ₀⟩]
        · have hφ0 : φ (Φ.coxRayWeight ρ₀) = (d : ℤ) := by
            rw [coxRayWeight_apply]
            change Φ.liftToricClassGroup φDiv hφDiv (Φ.toToricClassGroup (Φ.primeDivisor ρ₀)) =
              (d : ℤ)
            rw [liftToricClassGroup_toToricClassGroup, primeDivisor_def]; simp [φDiv, hw_ρ₀]
          rw [hφ0, map_zsmul, map_mul, MvPolynomial.eval_X,
            Φ.extendByOne_apply_of_not_le σ u hρ₀, one_mul, natCast_zsmul, nsmul_eq_mul]
        · intro ρ _ hne
          have hφ0 : φ (Φ.coxRayWeight ρ.val) = 0 := by
            rw [coxRayWeight_apply]
            change Φ.liftToricClassGroup φDiv hφDiv (Φ.toToricClassGroup (Φ.primeDivisor ρ.val)) = 0
            rw [liftToricClassGroup_toToricClassGroup, primeDivisor_def]
            simp [φDiv, hw_other ρ.val ρ.property (fun hEq ↦ hne (Subtype.ext hEq))]
          rw [hφ0, zero_smul, map_zero]
        · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
      rw [hs1, zero_add, hs2] at heuler
      exact (mul_eq_zero.1 heuler).resolve_left (Nat.cast_ne_zero.2 hd_pos.ne')
  -- Step 2: Move a chart singular point `z ∈ W_σ(k)` onto the slice via `coneSliceQuotientEquiv`.
  · obtain ⟨q_u, hq_u⟩ := (Φ.coneSliceQuotientEquiv k hσ hdim).surjective (Quotient.mk'' ⟨z, hz⟩)
    induction q_u using Quotient.inductionOn with | h u =>
    rw [coneSliceQuotientEquiv_mk] at hq_u
    obtain ⟨g, hg⟩ := Quotient.exact' hq_u
    have hg_z : g • z = Φ.extendByOne σ u := by
      have hg' : g • (⟨z, hz⟩ : Φ.coxChartOpen k σ) =
          ⟨Φ.extendByOne σ u, Φ.extendByOne_mem_coxChartOpen σ u⟩ := hg
      exact congrArg Subtype.val hg'
    have hfu : MvPolynomial.eval (Φ.extendByOne σ u) f = 0 := by
      rw [← hg_z, Φ.eval_smul_of_mem_coxHomogeneousSubmodule hf, hfz, mul_zero]
    refine hemp u hfu fun ρ ↦ ?_
    have hp_hom : MvPolynomial.pderiv ρ.val f ∈
        Φ.coxHomogeneousSubmodule k (α - Φ.coxRayWeight ρ.val) := by
      rw [coxHomogeneousSubmodule_def, MvPolynomial.mem_weightedHomogeneousSubmodule] at hf ⊢
      exact hf.pderiv (sub_add_cancel α (Φ.coxRayWeight ρ.val))
    rw [← hg_z, Φ.eval_smul_of_mem_coxHomogeneousSubmodule hp_hom, hpderiv ρ.val, mul_zero]

end OrbifoldAndQuasiSmoothSlice

end TauCeti.Toric.Fan

/-! ### 3. Concrete Positive and Negative Witnesses (`ℙ¹`, `σ₂`, and Square Pyramid Cone) -/

namespace TauCeti.Toric

section ConcreteWitnesses

/-- On `projectiveLineFan` (`ℙ¹`), `coxIrrelevantLocus k = {0}` over any field `k`. -/
@[simp] theorem coxIrrelevantLocus_projectiveLineFan (k : Type*) [Field k] :
    projectiveLineFan.coxIrrelevantLocus k = {0} := by
  have : Nonempty projectiveLineFan.Ray := ⟨projectiveLinePosRay⟩
  have hcard : Nat.card projectiveLineFan.Ray = 2 := by
    let e : Bool ≃ projectiveLineFan.Ray :=
      { toFun := fun b ↦ if b then projectiveLinePosRay else projectiveLineNegRay
        invFun := fun ρ ↦ @decide (ρ = projectiveLinePosRay) (Classical.propDecidable _)
        left_inv := fun b ↦ by cases b <;> simp [projectiveLinePosRay_ne_negRay.symm]
        right_inv := fun ρ ↦ by
          rcases eq_projectiveLinePosRay_or_negRay ρ with rfl | rfl <;>
            simp [projectiveLinePosRay_ne_negRay.symm] }
    simpa using (Nat.card_congr e).symm
  have hrk : Module.finrank ℚ (ℚ ⊗[ℤ] projectiveLineFan.ToricClassGroup) = 1 := by
    have hrn := projectiveLineFan.finrank_rat_toricClassGroup_add_finrank_eq
      isComplete_projectiveLineFan.hasSpanningRays
    rw [hcard, projectiveLineFan.lattice.finrank_eq, Module.finrank_fin_fun] at hrn; omega
  exact isComplete_projectiveLineFan.coxIrrelevantLocus_eq_singleton_zero_of_finrank_eq_one hrk k

/-- The Cox quotient `projectiveLineFan.CoxQuotient ℂ` of `ℙ¹` is nontrivial (`[1 : 0] ≠ [0 : 1]`).
-/
theorem nontrivial_coxQuotient_projectiveLineFan :
    Nontrivial (projectiveLineFan.CoxQuotient ℂ) := by
  classical
  let z₁ : projectiveLineFan.Ray → ℂ := fun ρ ↦ if ρ = projectiveLinePosRay then 0 else 1
  let z₂ : projectiveLineFan.Ray → ℂ := fun ρ ↦ if ρ = projectiveLinePosRay then 1 else 0
  have hz₁ : z₁ ∈ projectiveLineFan.coxRegularOpen ℂ := by
    rw [Fan.mem_coxRegularOpen_iff, coxIrrelevantLocus_projectiveLineFan, Set.mem_singleton_iff]
    intro h0; have := congrFun h0 projectiveLineNegRay
    simp [z₁, projectiveLinePosRay_ne_negRay.symm] at this
  have hz₂ : z₂ ∈ projectiveLineFan.coxRegularOpen ℂ := by
    rw [Fan.mem_coxRegularOpen_iff, coxIrrelevantLocus_projectiveLineFan, Set.mem_singleton_iff]
    intro h0; have := congrFun h0 projectiveLinePosRay; simp [z₂] at this
  refine ⟨Quotient.mk'' ⟨z₁, hz₁⟩, Quotient.mk'' ⟨z₂, hz₂⟩, fun hEq ↦ ?_⟩
  obtain ⟨g, hg⟩ := Quotient.exact' hEq
  have hc := congrFun (congrArg Subtype.val hg) projectiveLinePosRay
  change ((g.evalClass _ : ℂˣ) : ℂ) * z₂ projectiveLinePosRay = z₁ projectiveLinePosRay at hc
  simp [z₁, z₂] at hc

/-- Positive geometric quotient witness on `ℙ¹`: `coxQuotientToComplexPoint` is bijective. -/
theorem bijective_coxQuotientToComplexPoint_projectiveLineFan :
    Function.Bijective
      (projectiveLineFan.coxQuotientToComplexPoint isComplete_projectiveLineFan.hasSpanningRays) :=
  (projectiveLineFan.bijective_coxQuotientToComplexPoint_iff_isSimplicial
    isComplete_projectiveLineFan.hasSpanningRays).2 isRegular_projectiveLineFan.isSimplicial

private noncomputable def divisorSingularSignElem :
    divisorSingularFan.coneStabilizer ℂ divisorSingularTopCone :=
  have hneg2 : (2 : ℤ) • Additive.ofMul (-1 : ℂˣ) = 0 := by
    rw [← ofMul_zpow, show (-1 : ℂˣ) ^ (2 : ℤ) = 1 from Units.ext (by norm_num), ofMul_one]
  let signHom : ZMod 2 →+ Additive ℂˣ :=
    ZMod.lift 2 ⟨zmultiplesHom (Additive ℂˣ) (Additive.ofMul (-1 : ℂˣ)), hneg2⟩
  let g : divisorSingularFan.CoxGroup ℂ :=
    Fan.CoxGroup.ofAddMonoidHom (signHom.comp divisorSingularClassGroupEquivZMod2.toAddMonoidHom)
  ⟨g, by
    rw [Fan.mem_coneStabilizer_iff]; intro ρ hρ
    rcases eq_divisorSingularFstRay_or_sndRay ρ with rfl | rfl
    · exact (hρ divisorSingularFstRay_le_topCone).elim
    · exact (hρ divisorSingularSndRay_le_topCone).elim⟩

private theorem divisorSingularSignElem_evalClass :
    divisorSingularSignElem.val.evalClass (divisorSingularClassGroupEquivZMod2.symm 1) = -1 := by
  have hneg2 : (2 : ℤ) • Additive.ofMul (-1 : ℂˣ) = 0 := by
    rw [← ofMul_zpow, show (-1 : ℂˣ) ^ (2 : ℤ) = 1 from Units.ext (by norm_num), ofMul_one]
  let signHom : ZMod 2 →+ Additive ℂˣ :=
    ZMod.lift 2 ⟨zmultiplesHom (Additive ℂˣ) (Additive.ofMul (-1 : ℂˣ)), hneg2⟩
  change (Fan.CoxGroup.ofAddMonoidHom
      (signHom.comp divisorSingularClassGroupEquivZMod2.toAddMonoidHom)).evalClass
      (divisorSingularClassGroupEquivZMod2.symm 1) = -1
  simp only [Fan.CoxGroup.evalClass_ofAddMonoidHom, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  have hs := ZMod.lift_coe 2 ⟨zmultiplesHom (Additive ℂˣ) (Additive.ofMul (-1 : ℂˣ)), hneg2⟩ 1
  rw [Int.cast_one] at hs
  rw [hs]; simp

/-- Orbifold cone stabilizer witness on `divisorSingularFan` (`A₁` surface cone `σ₂`):
`divisorSingularFan.coneStabilizer ℂ divisorSingularTopCone` is nontrivial (order `2`). -/
theorem nontrivial_coneStabilizer_divisorSingularTopCone :
    Nontrivial (divisorSingularFan.coneStabilizer ℂ divisorSingularTopCone) := by
  refine ⟨divisorSingularSignElem, 1, fun hEq ↦ ?_⟩
  have heq : (-1 : ℂ) = 1 := by
    have hu : divisorSingularSignElem.val.evalClass (divisorSingularClassGroupEquivZMod2.symm 1) =
        (1 : divisorSingularFan.CoxGroup ℂ).evalClass _ :=
      congrArg (fun x : divisorSingularFan.CoxGroup ℂ ↦ x.evalClass _) (congrArg Subtype.val hEq)
    rw [divisorSingularSignElem_evalClass, Fan.CoxGroup.one_evalClass] at hu
    exact congrArg Units.val hu
  norm_num at heq

/-- The non-simplicial three-dimensional fan of faces of `squarePyramidCone` in `ℤ³ ⊆ ℝ³`. -/
@[expose] def squarePyramidFan : Fan ((Int.castAddHom ℝ).compLeft (Fin 3)) :=
  Fan.ofCone (isIntegralLattice_intCast 3) isToricCone_squarePyramidCone

/-- `squarePyramidFan` has spanning rays over `ℝ³`. -/
theorem hasSpanningRays_squarePyramidFan : squarePyramidFan.HasSpanningRays := by
  refine Fan.hasSpanningRays_of_exists_span_cone_eq_top (σ := squarePyramidCone)
    ((Fan.mem_ofCone_cones (isIntegralLattice_intCast 3) isToricCone_squarePyramidCone).2
      (PointedCone.IsFaceOf.refl _)) ?_
  rw [eq_top_iff]; intro v _
  have hm0 : (![0, 0, 1] : Fin 3 → ℝ) ∈ squarePyramidCone := by
    rw [squarePyramidCone_def]; exact PointedCone.subset_hull (by simp)
  have hm1 : (![1, 0, 1] : Fin 3 → ℝ) ∈ squarePyramidCone := by
    rw [squarePyramidCone_def]; exact PointedCone.subset_hull (by simp)
  have hm2 : (![0, 1, 1] : Fin 3 → ℝ) ∈ squarePyramidCone := by
    rw [squarePyramidCone_def]; exact PointedCone.subset_hull (by simp)
  have hv : v = (v 2 - v 0 - v 1) • (![0, 0, 1] : Fin 3 → ℝ) +
      v 0 • (![1, 0, 1] : Fin 3 → ℝ) + v 1 • (![0, 1, 1] : Fin 3 → ℝ) := by
    ext j; fin_cases j <;> (dsimp; ring)
  rw [hv]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span hm0))
    (Submodule.smul_mem _ _ (Submodule.subset_span hm1)))
    (Submodule.smul_mem _ _ (Submodule.subset_span hm2))

/-- Negative geometric quotient witness on `squarePyramidFan`: `coxQuotientToComplexPoint` is
surjective onto complex scheme points, yet fails to be injective because `squarePyramidFan` is
not simplicial. -/
theorem surjective_and_not_injective_coxQuotientToComplexPoint_squarePyramidFan :
    Function.Surjective
        (squarePyramidFan.coxQuotientToComplexPoint hasSpanningRays_squarePyramidFan) ∧
      ¬ Function.Injective
        (squarePyramidFan.coxQuotientToComplexPoint hasSpanningRays_squarePyramidFan) := by
  have hsurj := squarePyramidFan.surjective_coxQuotientToComplexPoint
    hasSpanningRays_squarePyramidFan
  refine ⟨hsurj, fun hinj ↦ not_isSimplicial_ofCone_squarePyramidCone ?_⟩
  exact (squarePyramidFan.bijective_coxQuotientToComplexPoint_iff_isSimplicial
    hasSpanningRays_squarePyramidFan).1 ⟨hinj, hsurj⟩

end ConcreteWitnesses

end TauCeti.Toric

namespace PaperLib.AlgebraicGeometry.Toric

section

open TauCeti.Toric

/-- The orbifold cone stabilizer `divisorSingularFan.coneStabilizer ℂ divisorSingularTopCone`
has order `2`. -/
theorem card_coneStabilizer_divisorSingularTopCone :
    Nat.card (divisorSingularFan.coneStabilizer ℂ divisorSingularTopCone) = 2 := by
  classical
  let α₀ := divisorSingularClassGroupEquivZMod2.symm 1
  have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hext : ∀ {x y : divisorSingularFan.coneStabilizer ℂ divisorSingularTopCone},
      x.val.evalClass α₀ = y.val.evalClass α₀ → x = y := fun {x y} hxy ↦
    Subtype.ext <| Fan.CoxGroup.ext fun α ↦ by
      rcases hZ2 (divisorSingularClassGroupEquivZMod2 α) with h0 | h1
      · have hα : α = 0 :=
          divisorSingularClassGroupEquivZMod2.injective (h0.trans (map_zero _).symm)
        rw [hα, Fan.CoxGroup.evalClass_zero, Fan.CoxGroup.evalClass_zero]
      · have hα : α = α₀ :=
          divisorSingularClassGroupEquivZMod2.injective
            (h1.trans (divisorSingularClassGroupEquivZMod2.apply_symm_apply 1).symm)
        rwa [hα]
  have h2α : (2 : ℕ) • α₀ = 0 := divisorSingularClassGroupEquivZMod2.injective <| by
    rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero]
    decide
  let e : Bool ≃ divisorSingularFan.coneStabilizer ℂ divisorSingularTopCone :=
    { toFun := fun b ↦ if b then 1 else divisorSingularSignElem
      invFun := fun g ↦ decide (g.val.evalClass α₀ = 1)
      left_inv := fun b ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
          intro h1
          dsimp only [α₀] at h1
          rw [divisorSingularSignElem_evalClass] at h1
          have hbad : (-1 : ℂ) = 1 := congrArg Units.val h1
          norm_num at hbad
        · simp [Fan.CoxGroup.one_evalClass]
      right_inv := fun g ↦ by
        have hsq : (g.val.evalClass α₀ : ℂ) ^ 2 = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← Fan.CoxGroup.evalClass_nsmul, h2α,
            Fan.CoxGroup.evalClass_zero, Units.val_one]
        rcases sq_eq_one_iff.1 hsq with hpos | hneg
        · have hg1 : g.val.evalClass α₀ = 1 := Units.ext hpos
          simp only [hg1, decide_true, ↓reduceIte]
          exact hext (by rw [Subgroup.coe_one, Fan.CoxGroup.one_evalClass, hg1])
        · have hgn : g.val.evalClass α₀ = -1 := Units.ext hneg
          have hne : g.val.evalClass α₀ ≠ 1 := by
            intro h1
            have hbad : (-1 : ℂ) = 1 := by simpa [hgn] using congrArg Units.val h1
            norm_num at hbad
          simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact hext (by dsimp only [α₀]; rw [divisorSingularSignElem_evalClass, ← hgn]) }
  simpa using (Nat.card_congr e).symm

end

end PaperLib.AlgebraicGeometry.Toric
