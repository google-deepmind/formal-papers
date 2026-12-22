/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Singularity.JacobianCotangent
public import PaperLib.Geometry.RetractRational.RegularMap

import PaperLib.AlgebraicGeometry.Singularity.JacobianRegularity
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.Smooth
import TauCeti.RingTheory.Smooth.Retract

/-!
# Coordinate Rings, Stalk Localizations, Nonsingular Points, and Kunz's Criterion

Affine coordinate rings, stalk localizations of regular functions, nonsingular points of real
(and general affine) algebraic sets, Kunz's Jacobian rank criterion, local complete-intersection
defining equations, regular stalk functoriality, biregular invariance, and retract permanence,
proved under standard Lean axioms.

## Main declarations

- `MvPolynomial.CoordinateRing`, `MvPolynomial.coordEval`, `MvPolynomial.coordMaximalIdeal`,
  `MvPolynomial.regularEval`, `MvPolynomial.regularMaximalIdeal`, `MvPolynomial.coordStalk`,
  `MvPolynomial.regularStalk`, `MvPolynomial.coordStalkEquivRegularStalkOpen`,
  `MvPolynomial.coordStalkEquivRegularStalk`, `MvPolynomial.IsNonsingularAt`,
  `MvPolynomial.IsNonsingular`, `MvPolynomial.IsNonsingularOpen`, `MvPolynomial.localKrullDim`,
  `MvPolynomial.ringKrullDim_coordStalk_eq_localKrullDim`,
  `MvPolynomial.IsNonsingularAt.isDomain_coordStalk`
- `MvPolynomial.rank_jacobiMatrixAt_add_localKrullDim_le`,
  `MvPolynomial.isNonsingularAt_iff_rank_jacobiMatrixAt_add_localKrullDim_eq`,
  `MvPolynomial.IsNonsingularAt.exists_local_defining_eqs`
- `MvPolynomial.regularPullback`, `MvPolynomial.regularStalkPullback`,
  `MvPolynomial.regularStalkEquivOfBiregular`, `MvPolynomial.isNonsingularAt_iff_of_biregular`,
  `MvPolynomial.isNonsingular_iff_of_biregular`, `MvPolynomial.localKrullDim_eq_of_biregular`,
  `MvPolynomial.IsNonsingularOpen.of_retract`, `MvPolynomial.IsNonsingular.of_retract`

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace MvPolynomial

/-! ### 0. Internal localization and equivalence helpers -/

private noncomputable def localizationMapAlgHom {K R S R' S' : Type*} [CommSemiring K]
    [CommSemiring R] [CommSemiring S] [CommSemiring R'] [CommSemiring S']
    [Algebra K R] [Algebra K S] [Algebra K R'] [Algebra K S'] [Algebra R R'] [Algebra S S']
    [IsScalarTower K R R'] [IsScalarTower K S S']
    {M : Submonoid R} {T : Submonoid S} [IsLocalization M R'] [IsLocalization T S']
    (f : R →ₐ[K] S) (hf : M ≤ T.comap f.toRingHom) : R' →ₐ[K] S' :=
  { IsLocalization.map S' f.toRingHom hf with
    commutes' := fun c ↦ by
      change IsLocalization.map S' f.toRingHom hf (algebraMap K R' c) = algebraMap K S' c
      rw [IsScalarTower.algebraMap_apply K R R', IsLocalization.map_eq,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, f.commutes, ← IsScalarTower.algebraMap_apply] }

private lemma localizationMapAlgHom_algebraMap {K R S R' S' : Type*} [CommSemiring K]
    [CommSemiring R] [CommSemiring S] [CommSemiring R'] [CommSemiring S']
    [Algebra K R] [Algebra K S] [Algebra K R'] [Algebra K S'] [Algebra R R'] [Algebra S S']
    [IsScalarTower K R R'] [IsScalarTower K S S']
    {M : Submonoid R} {T : Submonoid S} [IsLocalization M R'] [IsLocalization T S']
    (f : R →ₐ[K] S) (hf : M ≤ T.comap f.toRingHom) (r : R) :
    localizationMapAlgHom (K := K) (R' := R') (S' := S') f hf (algebraMap R R' r) =
      algebraMap S S' (f r) :=
  IsLocalization.map_eq (T := T) hf r

private lemma localization_algHom_ext {K R S R' : Type*} [CommSemiring K] [CommSemiring R]
    [CommSemiring S] [CommSemiring R'] [Algebra K S] [Algebra K R'] [Algebra R R']
    (M : Submonoid R) [IsLocalization M R'] {f g : R' →ₐ[K] S}
    (h : ∀ r : R, f (algebraMap R R' r) = g (algebraMap R R' r)) : f = g :=
  AlgHom.toRingHom_injective (IsLocalization.ringHom_ext M (RingHom.ext h))

private lemma isRegularLocalRing_iff_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : IsRegularLocalRing R ↔ IsRegularLocalRing S :=
  ⟨fun _ ↦ .of_ringEquiv e, fun _ ↦ .of_ringEquiv e.symm⟩

/-! ### 1. Coordinate rings, stalk localizations, and nonsingular points -/

section CoordinateAndStalk

variable (K : Type*) {σ : Type*} [Field K]

/-- The affine *coordinate ring* `K[X] = MvPolynomial σ K ⧸ vanishingIdeal K X`. -/
abbrev CoordinateRing (X : Set (σ → K)) : Type _ := MvPolynomial σ K ⧸ vanishingIdeal K X

/-- Pointwise evaluation `K[X] →ₐ[K] K` at `x : X`. -/
@[expose] noncomputable def coordEval (X : Set (σ → K)) (x : X) : CoordinateRing K X →ₐ[K] K :=
  Ideal.Quotient.liftₐ (vanishingIdeal K X) (aeval x.val) fun _ hp ↦
    mem_vanishingIdeal_iff.mp hp x.val x.property

/-- Definitional formula for `MvPolynomial.coordEval`. -/
theorem coordEval_def (X : Set (σ → K)) (x : X) :
    coordEval K X x = Ideal.Quotient.liftₐ (vanishingIdeal K X) (aeval x.val) fun _ hp ↦
      mem_vanishingIdeal_iff.mp hp x.val x.property := rfl

/-- Evaluation of a polynomial class in `CoordinateRing K X` at `x : X`. -/
@[simp, grind =]
theorem coordEval_mk (X : Set (σ → K)) (x : X) (p : MvPolynomial σ K) :
    coordEval K X x (Ideal.Quotient.mk (vanishingIdeal K X) p) = eval x.val p := by
  simp [coordEval_def]

/-- `MvPolynomial.coordEval K X x` is surjective onto `K`. -/
theorem coordEval_surjective (X : Set (σ → K)) (x : X) : Function.Surjective (coordEval K X x) :=
  fun c ↦ ⟨Ideal.Quotient.mk (vanishingIdeal K X) (C c), by simp⟩

/-- The maximal ideal `𝔪_x = ker (coordEval K X x)` of `CoordinateRing K X` at `x : X`. -/
@[expose] noncomputable def coordMaximalIdeal (X : Set (σ → K)) (x : X) :
    Ideal (CoordinateRing K X) := RingHom.ker (coordEval K X x).toRingHom

/-- Definitional formula for `MvPolynomial.coordMaximalIdeal`. -/
theorem coordMaximalIdeal_def (X : Set (σ → K)) (x : X) :
    coordMaximalIdeal K X x = RingHom.ker (coordEval K X x).toRingHom := rfl

/-- Membership characterization for `MvPolynomial.coordMaximalIdeal`. -/
@[simp, grind =]
theorem mem_coordMaximalIdeal_iff {X : Set (σ → K)} {x : X} {a : CoordinateRing K X} :
    a ∈ coordMaximalIdeal K X x ↔ coordEval K X x a = 0 := Iff.rfl

/-- Membership characterization for a polynomial class in `MvPolynomial.coordMaximalIdeal`. -/
theorem mk_mem_coordMaximalIdeal_iff {X : Set (σ → K)} {x : X} {p : MvPolynomial σ K} :
    Ideal.Quotient.mk (vanishingIdeal K X) p ∈ coordMaximalIdeal K X x ↔ eval x.val p = 0 := by
  rw [mem_coordMaximalIdeal_iff, coordEval_mk]

/-- `coordMaximalIdeal K X x` is a maximal ideal of `CoordinateRing K X`. -/
instance isMaximal_coordMaximalIdeal (X : Set (σ → K)) (x : X) :
    (coordMaximalIdeal K X x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (coordEval_surjective K X x)

/-- For `x : X`, `vanishingIdeal K X ≤ pointVanishingIdeal x.val`. -/
theorem vanishingIdeal_le_pointVanishingIdeal (X : Set (σ → K)) (x : X) :
    vanishingIdeal K X ≤ pointVanishingIdeal x.val := fun _ hp ↦ by
  rw [mem_pointVanishingIdeal_iff, ← aeval_eq_eval]
  exact mem_vanishingIdeal_iff.mp hp x.val x.property

/-- `coordMaximalIdeal K X x` equals `(pointVanishingIdeal x.val).map (Ideal.Quotient.mk _)`. -/
theorem coordMaximalIdeal_eq_map_pointVanishingIdeal (X : Set (σ → K)) (x : X) :
    coordMaximalIdeal K X x =
      (pointVanishingIdeal x.val).map (Ideal.Quotient.mk (vanishingIdeal K X)) := by
  ext a; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [mk_mem_coordMaximalIdeal_iff, ← Ideal.mem_comap,
    Ideal.comap_map_mk (vanishingIdeal_le_pointVanishingIdeal K X x), mem_pointVanishingIdeal_iff]

/-- Pointwise evaluation `R(U) →ₐ[K] K` on the regular function ring at `x : U`. -/
@[expose] def regularEval (U : Set (σ → K)) (x : U) : RegularFunctionRing K U →ₐ[K] K where
  toFun f := f.val x
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

/-- Definitional formula for the underlying map of `MvPolynomial.regularEval`. -/
theorem regularEval_def (U : Set (σ → K)) (x : U) :
    ⇑(regularEval K U x) = fun f : RegularFunctionRing K U ↦ f.val x := rfl

/-- Action of `MvPolynomial.regularEval` on a regular function. -/
@[simp, grind =]
theorem regularEval_apply (U : Set (σ → K)) (x : U) (f : RegularFunctionRing K U) :
    regularEval K U x f = f.val x := rfl

/-- `MvPolynomial.regularEval K U x` is surjective onto `K`. -/
theorem regularEval_surjective (U : Set (σ → K)) (x : U) :
    Function.Surjective (regularEval K U x) :=
  fun c ↦ ⟨algebraMap K (RegularFunctionRing K U) c, rfl⟩

/-- The maximal ideal `𝔫_x = ker (regularEval K U x)` of `RegularFunctionRing K U` at `x : U`. -/
@[expose] def regularMaximalIdeal (U : Set (σ → K)) (x : U) : Ideal (RegularFunctionRing K U) :=
  RingHom.ker (regularEval K U x).toRingHom

/-- Definitional formula for `MvPolynomial.regularMaximalIdeal`. -/
theorem regularMaximalIdeal_def (U : Set (σ → K)) (x : U) :
    regularMaximalIdeal K U x = RingHom.ker (regularEval K U x).toRingHom := rfl

/-- Membership characterization for `MvPolynomial.regularMaximalIdeal`. -/
@[simp, grind =]
theorem mem_regularMaximalIdeal_iff {U : Set (σ → K)} {x : U} {f : RegularFunctionRing K U} :
    f ∈ regularMaximalIdeal K U x ↔ f.val x = 0 := Iff.rfl

/-- `regularMaximalIdeal K U x` is a maximal ideal of `RegularFunctionRing K U`. -/
instance isMaximal_regularMaximalIdeal (U : Set (σ → K)) (x : U) :
    (regularMaximalIdeal K U x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (regularEval_surjective K U x)

/-- The coordinate-ring stalk localization `K[X]_{𝔪_x}` at `x : X`. -/
abbrev coordStalk (X : Set (σ → K)) (x : X) : Type _ :=
  Localization.AtPrime (coordMaximalIdeal K X x)

/-- The regular-function stalk localization `R(U)_{𝔫_x}` at `x : U`. -/
abbrev regularStalk (U : Set (σ → K)) (x : U) : Type _ :=
  Localization.AtPrime (regularMaximalIdeal K U x)

/-- The canonical `K`-algebra homomorphism `K[X] →ₐ[K] R(U)` restricting polynomials to `U ⊆ X`. -/
@[expose] noncomputable def coordToRegular {U X : Set (σ → K)} (hUX : U ⊆ X) :
    CoordinateRing K X →ₐ[K] RegularFunctionRing K U :=
  Ideal.Quotient.liftₐ (vanishingIdeal K X)
    { toFun := fun p ↦ ⟨fun y : U ↦ eval y.val p, IsRegularFunction.eval_mvPolynomial p⟩
      map_one' := Subtype.ext (funext fun _ ↦ map_one _)
      map_mul' := fun p q ↦ Subtype.ext (funext fun _ ↦ map_mul _ p q)
      map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
      map_add' := fun p q ↦ Subtype.ext (funext fun _ ↦ map_add _ p q)
      commutes' := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp) }
    fun _ hp ↦ Subtype.ext <| funext fun y ↦ by
      simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hp y.val (hUX y.property)

/-- Evaluation of `MvPolynomial.coordToRegular` on a polynomial class. -/
@[simp, grind =]
theorem coordToRegular_mk_apply {U X : Set (σ → K)} (hUX : U ⊆ X) (p : MvPolynomial σ K) (y : U) :
    (coordToRegular K hUX (Ideal.Quotient.mk (vanishingIdeal K X) p)).val y = eval y.val p := rfl

/-- `coordToRegular` intertwines `regularEval` and `coordEval`. -/
theorem regularEval_coordToRegular {U X : Set (σ → K)} (hUX : U ⊆ X) (x : U)
    (a : CoordinateRing K X) :
    regularEval K U x (coordToRegular K hUX a) = coordEval K X ⟨x.val, hUX x.property⟩ a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a; simp

/-- Canonical `K`-algebra homomorphism
`coordStalk K X ⟨x.val, hUX x.property⟩ →ₐ[K] regularStalk K U x`. -/
noncomputable def coordStalkToRegularStalk {U X : Set (σ → K)} (hUX : U ⊆ X) (x : U) :
    coordStalk K X ⟨x.val, hUX x.property⟩ →ₐ[K] regularStalk K U x :=
  localizationMapAlgHom (coordToRegular K hUX)
    (M := (coordMaximalIdeal K X ⟨x.val, hUX x.property⟩).primeCompl)
    (T := (regularMaximalIdeal K U x).primeCompl) fun a ha ↦ by
      change (coordToRegular K hUX a).val x ≠ 0
      rw [← regularEval_apply, regularEval_coordToRegular]; exact ha

/-- Action of `MvPolynomial.coordStalkToRegularStalk` on `algebraMap`. -/
@[simp, grind =]
theorem coordStalkToRegularStalk_algebraMap {U X : Set (σ → K)} (hUX : U ⊆ X) (x : U)
    (a : CoordinateRing K X) :
    coordStalkToRegularStalk K hUX x (algebraMap (CoordinateRing K X) _ a) =
      algebraMap (RegularFunctionRing K U) _ (coordToRegular K hUX a) :=
  localizationMapAlgHom_algebraMap _ _ a

end CoordinateAndStalk

section StalkEquivalences

variable {K σ : Type*} [Field K]

private lemma exists_poly_mul_eq_on_of_isZariskiOpenIn {U X : Set (σ → K)}
    (hU : IsZariskiOpenIn U X) (x : U) (f : RegularFunctionRing K U) :
    ∃ P Q : MvPolynomial σ K, eval x.val Q ≠ 0 ∧ (∀ y : U, eval y.val Q * f.val y = eval y.val P) ∧
      (∀ y : σ → K, y ∈ X → y ∉ U → eval y Q = 0 ∧ eval y P = 0) := by
  obtain ⟨V, P₀, Q₀, hV, hxV, hPQ⟩ := f.property x
  obtain ⟨W, hW, hVeq⟩ := hV.trans hU; obtain ⟨I, rfl⟩ := isAlgebraicSet_iff.mp hW
  obtain ⟨H, hHI, hxH⟩ : ∃ H ∈ I, eval x.val H ≠ 0 := by
    by_contra hall; push Not at hall
    exact (hVeq ▸ hxV).2
      (mem_zeroLocus_iff.mpr fun p hp ↦ by simpa [aeval_eq_eval] using hall p hp)
  refine ⟨H * P₀, H * Q₀, by simp [hxH, (hPQ x hxV).1], fun y ↦ ?_, fun y hyX hyU ↦ ?_⟩
  · by_cases hyW : y.val ∈ zeroLocus K I
    · simp [show eval y.val H = 0 by simpa [aeval_eq_eval] using mem_zeroLocus_iff.mp hyW H hHI]
    · obtain ⟨hq, hfy⟩ := hPQ y (hVeq ▸ ⟨hU.subset y.property, hyW⟩)
      simp only [map_mul, hfy]; field_simp [hq]
  · have hyW : y ∈ zeroLocus K I := by_contra fun hyW ↦ hyU (hV.subset (hVeq ▸ ⟨hyX, hyW⟩))
    simp [show eval y H = 0 by simpa [aeval_eq_eval] using mem_zeroLocus_iff.mp hyW H hHI]

/-- For any Zariski-open subset `U ⊆ X` and `x : U`, `K[X]_{𝔪_x} ≃ₐ[K] R(U)_x`. -/
noncomputable def coordStalkEquivRegularStalkOpen {U X : Set (σ → K)}
    (hU : IsZariskiOpenIn U X) (x : U) :
    coordStalk K X ⟨x.val, hU.subset x.property⟩ ≃ₐ[K] regularStalk K U x := by
  let x' : X := ⟨x.val, hU.subset x.property⟩; let φ := coordStalkToRegularStalk K hU.subset x
  let mkX := Ideal.Quotient.mk (vanishingIdeal K X); let c2r := coordToRegular K hU.subset
  refine AlgEquiv.ofBijective φ ⟨fun z₁ z₂ hz ↦ ?_, fun w ↦ ?_⟩
  · have hsub : φ (z₁ - z₂) = 0 := by rw [map_sub, hz, sub_self]
    obtain ⟨⟨a, s⟩, hzsub⟩ :=
      IsLocalization.mk'_surjective (coordMaximalIdeal K X x').primeCompl (z₁ - z₂)
    dsimp only at hzsub; obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    have ha0 : φ (algebraMap (CoordinateRing K X) (coordStalk K X x') (mkX P)) = 0 := by
      have h1 := congrArg (fun w ↦ φ (algebraMap _ _ s.val) * w) hsub
      rwa [mul_zero, ← map_mul, ← hzsub, IsLocalization.mk'_spec'] at h1
    rw [coordStalkToRegularStalk_algebraMap] at ha0
    obtain ⟨⟨g, hg⟩, hga⟩ := (IsLocalization.map_eq_zero_iff (regularMaximalIdeal K U x).primeCompl
      (regularStalk K U x) _).mp ha0
    obtain ⟨Pg, Qg, hQgx, hQg_eq, hQg_out⟩ := exists_poly_mul_eq_on_of_isZariskiOpenIn hU x g
    have hPgx : eval x.val Pg ≠ 0 := by rw [← hQg_eq x]; exact mul_ne_zero hQgx hg
    have hPgP : Pg * P ∈ vanishingIdeal K X := mem_vanishingIdeal_iff.mpr fun y hyX ↦ by
      rw [aeval_eq_eval, map_mul]
      by_cases hyU : y ∈ U
      · have hgpy : g.val ⟨y, hyU⟩ * eval y P = 0 := by
          simpa [c2r, mkX] using congrFun (congrArg Subtype.val hga) ⟨y, hyU⟩
        rw [← hQg_eq ⟨y, hyU⟩, mul_assoc, hgpy, mul_zero]
      · rw [(hQg_out y hyX hyU).2, zero_mul]
    exact sub_eq_zero.mp <| by
      rw [← hzsub, IsLocalization.mk'_eq_zero_iff]
      refine ⟨⟨mkX Pg, by simpa [Ideal.primeCompl, mkX] using hPgx⟩, ?_⟩
      change mkX Pg * mkX P = 0; rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hPgP
  · obtain ⟨⟨f, ⟨g, hg⟩⟩, hw⟩ :=
      IsLocalization.mk'_surjective (regularMaximalIdeal K U x).primeCompl w
    dsimp only at hw; subst hw
    obtain ⟨Pf, Qf, hQfx, hQf_eq, _⟩ := exists_poly_mul_eq_on_of_isZariskiOpenIn hU x f
    obtain ⟨Pg, Qg, hQgx, hQg_eq, _⟩ := exists_poly_mul_eq_on_of_isZariskiOpenIn hU x g
    have hPgx : eval x.val Pg ≠ 0 := by rw [← hQg_eq x]; exact mul_ne_zero hQgx hg
    have hden_mem : mkX (Qf * Pg) ∈ (coordMaximalIdeal K X x').primeCompl := by
      simpa [Ideal.primeCompl, mkX] using mul_ne_zero hQfx hPgx
    let z := IsLocalization.mk' (coordStalk K X x') (mkX (Pf * Qg)) ⟨_, hden_mem⟩
    refine ⟨z, ?_⟩
    have hprod : c2r (mkX (Qf * Pg)) * f = c2r (mkX (Pf * Qg)) * g :=
      Subtype.ext <| funext fun y ↦ by
        change eval y.val (Qf * Pg) * f.val y = eval y.val (Pf * Qg) * g.val y
        rw [map_mul, map_mul]
        calc eval y.val Qf * eval y.val Pg * f.val y
            = eval y.val Pg * (eval y.val Qf * f.val y) := by ring
          _ = eval y.val Pg * eval y.val Pf := by rw [hQf_eq y]
          _ = (eval y.val Qg * g.val y) * eval y.val Pf := by rw [hQg_eq y]
          _ = eval y.val Pf * eval y.val Qg * g.val y := by ring
    have hms := congrArg φ (IsLocalization.mk'_spec' (coordStalk K X x') (mkX (Pf * Qg))
      ⟨_, hden_mem⟩)
    rw [map_mul, coordStalkToRegularStalk_algebraMap, coordStalkToRegularStalk_algebraMap] at hms
    let aDen := algebraMap (RegularFunctionRing K U) (regularStalk K U x) (c2r (mkX (Qf * Pg)))
    let aG := algebraMap (RegularFunctionRing K U) (regularStalk K U x) g
    have hu : IsUnit (aDen * aG) :=
      (IsLocalization.map_units (M := (regularMaximalIdeal K U x).primeCompl) (regularStalk K U x)
        ⟨c2r (mkX (Qf * Pg)), by
          change eval x.val (Qf * Pg) ≠ 0; rw [map_mul]; exact mul_ne_zero hQfx hPgx⟩).mul
        (IsLocalization.map_units (M := (regularMaximalIdeal K U x).primeCompl)
          (regularStalk K U x) ⟨g, hg⟩)
    apply hu.mul_right_cancel
    have h1 : φ z * aDen = algebraMap (RegularFunctionRing K U) (regularStalk K U x)
        (c2r (mkX (Pf * Qg))) := by rw [mul_comm]; exact hms
    calc φ z * (aDen * aG) = (φ z * aDen) * aG := by ring
      _ = algebraMap (RegularFunctionRing K U) (regularStalk K U x)
            (c2r (mkX (Pf * Qg)) * g) := by rw [h1]; exact (map_mul _ _ _).symm
      _ = aDen * algebraMap (RegularFunctionRing K U) (regularStalk K U x) f := by
            rw [← hprod, map_mul]
      _ = aDen * (aG * IsLocalization.mk' (regularStalk K U x) f ⟨g, hg⟩) := by
            rw [← IsLocalization.mk'_spec' (regularStalk K U x) f ⟨g, hg⟩]
      _ = IsLocalization.mk' (regularStalk K U x) f ⟨g, hg⟩ * (aDen * aG) := by ring

/-- Action of `MvPolynomial.coordStalkEquivRegularStalkOpen` on `algebraMap`. -/
@[simp, grind =]
theorem coordStalkEquivRegularStalkOpen_algebraMap {U X : Set (σ → K)}
    (hU : IsZariskiOpenIn U X) (x : U) (a : CoordinateRing K X) :
    coordStalkEquivRegularStalkOpen hU x (algebraMap (CoordinateRing K X) _ a) =
      algebraMap (RegularFunctionRing K U) _ (coordToRegular K hU.subset a) :=
  coordStalkToRegularStalk_algebraMap K hU.subset x a

/-- Canonical local `K`-algebra isomorphism `K[X]_{𝔪_x} ≃ₐ[K] R(X)_x`. -/
@[expose] noncomputable def coordStalkEquivRegularStalk (X : Set (σ → K)) (x : X) :
    coordStalk K X x ≃ₐ[K] regularStalk K X x :=
  coordStalkEquivRegularStalkOpen (isZariskiOpenIn_self X) x

/-- Definitional formula for `MvPolynomial.coordStalkEquivRegularStalk`. -/
theorem coordStalkEquivRegularStalk_def (X : Set (σ → K)) (x : X) :
    coordStalkEquivRegularStalk X x =
      coordStalkEquivRegularStalkOpen (isZariskiOpenIn_self X) x := rfl

/-- Action of `MvPolynomial.coordStalkEquivRegularStalk` on `algebraMap`. -/
@[simp, grind =]
theorem coordStalkEquivRegularStalk_algebraMap (X : Set (σ → K)) (x : X)
    (a : CoordinateRing K X) :
    coordStalkEquivRegularStalk X x (algebraMap (CoordinateRing K X) _ a) =
      algebraMap (RegularFunctionRing K X) _ (coordToRegular K Subset.rfl a) :=
  coordStalkEquivRegularStalkOpen_algebraMap (isZariskiOpenIn_self X) x a

/-- For a Zariski-open subset `U ⊆ X` and `x : U`, `R(X)_x ≃ₐ[K] R(U)_x`. -/
noncomputable def regularStalkEquivRegularStalkOpen {U X : Set (σ → K)}
    (hU : IsZariskiOpenIn U X) (x : U) :
    regularStalk K X ⟨x.val, hU.subset x.property⟩ ≃ₐ[K] regularStalk K U x :=
  (coordStalkEquivRegularStalk X ⟨x.val, hU.subset x.property⟩).symm.trans
    (coordStalkEquivRegularStalkOpen hU x)

/-- Canonical `K`-algebra isomorphism `ResidueField (coordStalk K X x) ≃ₐ[K] K`. -/
noncomputable def coordStalkResidueFieldEquiv (X : Set (σ → K)) (x : X) :
    IsLocalRing.ResidueField (coordStalk K X x) ≃ₐ[K] K := by
  let ev : coordStalk K X x →ₐ[K] K :=
    { IsLocalization.lift (M := (coordMaximalIdeal K X x).primeCompl)
        (g := (coordEval K X x).toRingHom) (fun s ↦ isUnit_iff_ne_zero.mpr s.property) with
      commutes' := fun c ↦ by
        change IsLocalization.lift _ (algebraMap (CoordinateRing K X) (coordStalk K X x)
          (algebraMap K (CoordinateRing K X) c)) = c
        rw [IsLocalization.lift_eq]; exact (coordEval K X x).commutes c }
  have hev_surj : Function.Surjective ev := fun c ↦
    ⟨algebraMap K (coordStalk K X x) c, ev.commutes c⟩
  have hker : RingHom.ker ev.toRingHom = IsLocalRing.maximalIdeal (coordStalk K X x) :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hev_surj)
  haveI : IsLocalHom ev.toRingHom :=
    ⟨fun a ha ↦ by_contra fun hna ↦
      ha.ne_zero (RingHom.mem_ker.mp (hker.symm ▸ (IsLocalRing.mem_maximalIdeal a).mpr hna))⟩
  let f : IsLocalRing.ResidueField (coordStalk K X x) →ₐ[K] K :=
    { IsLocalRing.ResidueField.lift ev.toRingHom with
      commutes' := fun c ↦ by
        change IsLocalRing.ResidueField.lift ev.toRingHom
          (algebraMap K (IsLocalRing.ResidueField (coordStalk K X x)) c) = c
        rw [IsScalarTower.algebraMap_apply K (coordStalk K X x),
          IsLocalRing.ResidueField.algebraMap_eq,
          IsLocalRing.ResidueField.lift_residue_apply]
        exact ev.commutes c }
  exact AlgEquiv.ofBijective f ⟨f.toRingHom.injective, fun c ↦ ⟨algebraMap K _ c, f.commutes c⟩⟩

/-- The residue field of `coordStalk K X x` is formally smooth over `K`. -/
theorem formallySmooth_residueField_coordStalk (X : Set (σ → K)) (x : X) :
    Algebra.FormallySmooth K (IsLocalRing.ResidueField (coordStalk K X x)) :=
  Algebra.FormallySmooth.of_equiv (coordStalkResidueFieldEquiv X x).symm

/-- Canonical ring isomorphism identifying `coordStalk K X x` with the quotient of
`Localization.AtPrime (pointVanishingIdeal x.val)` by the extended vanishing ideal of `X`. -/
noncomputable def coordStalkRingEquivQuotientLocalization (X : Set (σ → K)) (x : X) :
    coordStalk K X x ≃+*
      (Localization.AtPrime (pointVanishingIdeal x.val) ⧸
        (vanishingIdeal K X).map
          (algebraMap (MvPolynomial σ K) (Localization.AtPrime (pointVanishingIdeal x.val)))) := by
  let q := (pointVanishingIdeal x.val).map (Ideal.Quotient.mk (vanishingIdeal K X))
  have hm : coordMaximalIdeal K X x = q := coordMaximalIdeal_eq_map_pointVanishingIdeal K X x
  have : q.IsPrime := hm ▸ (isMaximal_coordMaximalIdeal K X x).isPrime
  let e₁ : coordStalk K X x ≃+* Localization.AtPrime q :=
    IsLocalization.ringEquivOfRingEquiv (M := (coordMaximalIdeal K X x).primeCompl)
      (T := q.primeCompl) (coordStalk K X x) (Localization.AtPrime q)
      (RingEquiv.refl (CoordinateRing K X)) (by ext a; simp [Ideal.primeCompl, hm])
  exact e₁.trans (Ideal.localizationQuotientAlgEquiv (vanishingIdeal K X)
    (pointVanishingIdeal x.val) (vanishingIdeal_le_pointVanishingIdeal K X x)).toRingEquiv

end StalkEquivalences

section NonsingularDefs

variable {K σ : Type*} [Field K]

variable (K) in
/-- A point `x : X` is *nonsingular* in `X` if `R(X)_x` is a regular local ring. -/
@[expose] def IsNonsingularAt (X : Set (σ → K)) (x : X) : Prop :=
  IsRegularLocalRing (regularStalk K X x)

variable (K) in
/-- Definitional formula for `MvPolynomial.IsNonsingularAt`. -/
theorem isNonsingularAt_def (X : Set (σ → K)) (x : X) :
    IsNonsingularAt K X x = IsRegularLocalRing (regularStalk K X x) := rfl

/-- Characterization of `MvPolynomial.IsNonsingularAt` via `regularStalk`. -/
@[grind =]
theorem isNonsingularAt_iff {X : Set (σ → K)} {x : X} :
    IsNonsingularAt K X x ↔ IsRegularLocalRing (regularStalk K X x) := Iff.rfl

/-- `x : X` is nonsingular iff `K[X]_{𝔪_x}` is a regular local ring. -/
theorem isNonsingularAt_iff_isRegularLocalRing_coordStalk {X : Set (σ → K)} {x : X} :
    IsNonsingularAt K X x ↔ IsRegularLocalRing (coordStalk K X x) :=
  (isRegularLocalRing_iff_of_ringEquiv (coordStalkEquivRegularStalk X x).toRingEquiv).symm

/-- `x : X` is nonsingular iff the quotient of `Localization.AtPrime (pointVanishingIdeal x.val)` by
the extended vanishing ideal of `X` is a regular local ring. -/
theorem isNonsingularAt_iff_isRegularLocalRing_quotient_localization {X : Set (σ → K)} {x : X} :
    IsNonsingularAt K X x ↔
      IsRegularLocalRing
        (Localization.AtPrime (pointVanishingIdeal x.val) ⧸
          (vanishingIdeal K X).map
            (algebraMap (MvPolynomial σ K) (Localization.AtPrime (pointVanishingIdeal x.val)))) :=
  isNonsingularAt_iff_isRegularLocalRing_coordStalk.trans
    (isRegularLocalRing_iff_of_ringEquiv (coordStalkRingEquivQuotientLocalization X x))

variable (K) in
/-- A subset `X : Set (σ → K)` is *nonsingular* if every point `x : X` is nonsingular in `X`. -/
@[expose] def IsNonsingular (X : Set (σ → K)) : Prop := ∀ x : X, IsNonsingularAt K X x

variable (K) in
/-- Definitional formula for `MvPolynomial.IsNonsingular`. -/
theorem isNonsingular_def (X : Set (σ → K)) :
    IsNonsingular K X = ∀ x : X, IsNonsingularAt K X x := rfl

/-- Pointwise characterization of `MvPolynomial.IsNonsingular`. -/
@[grind =]
theorem isNonsingular_iff {X : Set (σ → K)} :
    IsNonsingular K X ↔ ∀ x : X, IsNonsingularAt K X x := Iff.rfl

variable (K) in
/-- A subset `U ⊆ X` is a *nonsingular Zariski-open subset of `X`* if `U` is Zariski-open in `X`
and every point of `U` is nonsingular in `X`. -/
@[expose] def IsNonsingularOpen (U X : Set (σ → K)) : Prop :=
  IsZariskiOpenIn U X ∧ ∀ x : X, x.val ∈ U → IsNonsingularAt K X x

variable (K) in
/-- Definitional formula for `MvPolynomial.IsNonsingularOpen`. -/
theorem isNonsingularOpen_def (U X : Set (σ → K)) :
    IsNonsingularOpen K U X =
      (IsZariskiOpenIn U X ∧ ∀ x : X, x.val ∈ U → IsNonsingularAt K X x) := rfl

/-- Characterization of `MvPolynomial.IsNonsingularOpen`. -/
@[grind =]
theorem isNonsingularOpen_iff {U X : Set (σ → K)} :
    IsNonsingularOpen K U X ↔
      IsZariskiOpenIn U X ∧ ∀ x : X, x.val ∈ U → IsNonsingularAt K X x := Iff.rfl

/-- A nonsingular open subset `U` of `X` is Zariski-open in `X`. -/
theorem IsNonsingularOpen.isZariskiOpenIn {U X : Set (σ → K)} (hU : IsNonsingularOpen K U X) :
    IsZariskiOpenIn U X := hU.1

/-- A nonsingular open subset `U` of `X` is contained in `X`. -/
theorem IsNonsingularOpen.subset {U X : Set (σ → K)} (hU : IsNonsingularOpen K U X) : U ⊆ X :=
  hU.1.subset

/-- Every point `x : U` of a nonsingular open subset `U` of `X` is nonsingular in `X`. -/
theorem IsNonsingularOpen.isNonsingularAt {U X : Set (σ → K)} (hU : IsNonsingularOpen K U X)
    (x : U) : IsNonsingularAt K X ⟨x.val, hU.subset x.property⟩ :=
  hU.2 ⟨x.val, hU.subset x.property⟩ x.property

/-- Every Zariski-open subset of a nonsingular set `X` is a nonsingular open subset of `X`. -/
theorem IsNonsingular.isNonsingularOpen {U X : Set (σ → K)} (hX : IsNonsingular K X)
    (hU : IsZariskiOpenIn U X) : IsNonsingularOpen K U X := ⟨hU, fun x _ ↦ hX x⟩

/-- `X` is a nonsingular open subset of itself iff `X` is nonsingular. -/
@[simp]
theorem isNonsingularOpen_self_iff {X : Set (σ → K)} :
    IsNonsingularOpen K X X ↔ IsNonsingular K X :=
  ⟨fun h x ↦ h.2 x x.property, fun h ↦ h.isNonsingularOpen (isZariskiOpenIn_self X)⟩

/-- For a Zariski-open `U ⊆ X` and `x : U`, `x` is nonsingular in `X` iff `R(U)_x` is regular. -/
theorem isNonsingularAt_iff_isRegularLocalRing_regularStalk_of_isZariskiOpenIn {U X : Set (σ → K)}
    (hU : IsZariskiOpenIn U X) (x : U) :
    IsNonsingularAt K X ⟨x.val, hU.subset x.property⟩ ↔ IsRegularLocalRing (regularStalk K U x) :=
  isRegularLocalRing_iff_of_ringEquiv (regularStalkEquivRegularStalkOpen hU x).toRingEquiv

/-- Every Zariski-open subset `U ⊆ X` of a nonsingular set `X` has regular stalks `R(U)_x`. -/
theorem isRegularLocalRing_regularStalk_of_isZariskiOpenIn {U X : Set (σ → K)}
    (hU : IsZariskiOpenIn U X) (hX : IsNonsingular K X) (x : U) :
    IsRegularLocalRing (regularStalk K U x) :=
  (isNonsingularAt_iff_isRegularLocalRing_regularStalk_of_isZariskiOpenIn hU x).mp
    (hX ⟨x.val, hU.subset x.property⟩)

variable (K) in
/-- The local Krull dimension `dim (K[X]_{𝔪_x}) : ℕ` of `X` at `x : X`. -/
@[expose] noncomputable def localKrullDim (X : Set (σ → K)) (x : X) : ℕ :=
  ((ringKrullDim (coordStalk K X x)).unbotD 0).toNat

variable (K) in
/-- Definitional formula for `MvPolynomial.localKrullDim`. -/
theorem localKrullDim_def (X : Set (σ → K)) (x : X) :
    localKrullDim K X x = ((ringKrullDim (coordStalk K X x)).unbotD 0).toNat := rfl

private lemma ringKrullDim_coordStalk_le_natCard [Finite σ] (X : Set (σ → K)) (x : X) :
    ringKrullDim (coordStalk K X x) ≤ (Nat.card σ : WithBot ℕ∞) := by
  rw [ringKrullDim_eq_of_ringEquiv (coordStalkRingEquivQuotientLocalization X x)]
  refine (ringKrullDim_le_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective).trans ?_
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (pointVanishingIdeal x.val)
    (Localization.AtPrime (pointVanishingIdeal x.val)),
    MvPolynomial.height_eq_natCard_of_isMaximal (k := K) (pointVanishingIdeal x.val)]; rfl

/-- When `σ` is finite, `ringKrullDim (coordStalk K X x)` equals `(localKrullDim K X x)`. -/
theorem ringKrullDim_coordStalk_eq_localKrullDim [Finite σ] (X : Set (σ → K)) (x : X) :
    ringKrullDim (coordStalk K X x) = localKrullDim K X x := by
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_le_ne_bot (by simp) (ringKrullDim_nonneg_of_nontrivial (R := coordStalk K X x)))
  have halt : a < ⊤ := lt_of_le_of_lt
    (WithBot.coe_le_coe.mp (ha ▸ ringKrullDim_coordStalk_le_natCard X x)) (ENat.natCast_lt_top _)
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp halt.ne
  rw [localKrullDim_def, ← ha]; simp

/-- When `σ` is finite, `ringKrullDim (regularStalk K X x)` equals `localKrullDim K X x`. -/
theorem ringKrullDim_regularStalk_eq_localKrullDim [Finite σ] (X : Set (σ → K)) (x : X) :
    ringKrullDim (regularStalk K X x) = localKrullDim K X x := by
  rw [← ringKrullDim_eq_of_ringEquiv (coordStalkEquivRegularStalk X x).toRingEquiv,
    ringKrullDim_coordStalk_eq_localKrullDim]

/-- When `σ` is finite, `localKrullDim K X x ≤ Fintype.card σ`. -/
theorem localKrullDim_le_card [Fintype σ] (X : Set (σ → K)) (x : X) :
    localKrullDim K X x ≤ Fintype.card σ := by
  have hle := ringKrullDim_coordStalk_le_natCard X x
  rw [ringKrullDim_coordStalk_eq_localKrullDim, Nat.card_eq_fintype_card] at hle; exact_mod_cast hle

/-- At a nonsingular point `x : X`, the coordinate stalk `coordStalk K X x` is an integral
domain. -/
theorem IsNonsingularAt.isDomain_coordStalk {X : Set (σ → K)} {x : X}
    (hx : IsNonsingularAt K X x) : IsDomain (coordStalk K X x) := by
  let Q := Localization.AtPrime (pointVanishingIdeal x.val) ⧸
    (vanishingIdeal K X).map
      (algebraMap (MvPolynomial σ K) (Localization.AtPrime (pointVanishingIdeal x.val)))
  let e : coordStalk K X x ≃+* Q := coordStalkRingEquivQuotientLocalization X x
  have : IsRegularLocalRing Q :=
    isNonsingularAt_iff_isRegularLocalRing_quotient_localization.mp hx
  have : IsDomain Q := TauCeti.IsRegularLocalRing.isDomain
  exact Function.Injective.isDomain e.toRingHom e.injective

end NonsingularDefs

/-! ### 2. Kunz's Jacobian rank criterion and local complete-intersection equations -/

section KunzCriterion

private lemma pointResidueField_eval_eq {K σ : Type*} [Field K] (x : σ → K) :
    ∃ e : (pointVanishingIdeal x).ResidueField ≃+* K,
      ∀ p : MvPolynomial σ K,
        e (algebraMap (MvPolynomial σ K) (pointVanishingIdeal x).ResidueField p) = eval x p := by
  let p := pointVanishingIdeal x
  let e₁ : (MvPolynomial σ K ⧸ p) ≃+* K :=
    RingHom.quotientKerEquivOfSurjective (f := (eval x : MvPolynomial σ K →+* K))
      fun c ↦ ⟨C c, eval_C c⟩
  have hbij : Function.Bijective (algebraMap (MvPolynomial σ K ⧸ p) p.ResidueField) := by
    refine ⟨Ideal.injective_algebraMap_quotient_residueField p, fun z ↦ ?_⟩
    obtain ⟨⟨a, s⟩, hz⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial σ K ⧸ p)) z
    dsimp only at hz; subst hz
    have hsne : e₁ s.val ≠ 0 := fun h0 ↦
      mem_nonZeroDivisors_iff_ne_zero.mp s.property
        (e₁.injective (h0.trans (map_zero e₁).symm))
    refine ⟨a * e₁.symm (e₁ s.val)⁻¹, ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, mul_assoc]
    have hinv : e₁.symm (e₁ s.val)⁻¹ * s.val = 1 :=
      e₁.injective (by rw [map_mul, e₁.apply_symm_apply, inv_mul_cancel₀ hsne, map_one])
    rw [hinv, mul_one]
  let e₀ := RingEquiv.ofBijective (algebraMap (MvPolynomial σ K ⧸ p) p.ResidueField) hbij
  refine ⟨e₀.symm.trans e₁, fun g ↦ ?_⟩
  have h1 : algebraMap (MvPolynomial σ K) p.ResidueField g =
      e₀ (Ideal.Quotient.mk p g) :=
    IsScalarTower.algebraMap_apply (MvPolynomial σ K) (MvPolynomial σ K ⧸ p) p.ResidueField g
  rw [h1, RingEquiv.trans_apply, e₀.symm_apply_apply]
  rfl

private lemma rank_jacobianMatrixOver_pointResidueField {K σ ι : Type*} [Field K] [Finite σ]
    [Finite ι] (x : σ → K) (f : ι → MvPolynomial σ K) :
    (jacobianMatrixOver (pointVanishingIdeal x).ResidueField f).rank =
      (TauCeti.jacobiMatrixAt f x).rank := by
  obtain ⟨e, he⟩ := pointResidueField_eval_eq x
  have hmap : (jacobianMatrixOver (pointVanishingIdeal x).ResidueField f).map e.toRingHom =
      TauCeti.jacobiMatrixAt f x := by
    ext i j
    simp [jacobianMatrixOver_apply, TauCeti.jacobiMatrixAt_apply, he]
  rw [← hmap, Matrix.rank_map]

private lemma height_vanishingIdeal_map_eq_sub_localKrullDim {K σ : Type*} [Field K] [Fintype σ]
    (X : Set (σ → K)) (x : X) :
    ((vanishingIdeal K X).map
        (algebraMap (MvPolynomial σ K) (Localization.AtPrime (pointVanishingIdeal x.val)))).height =
      ((Fintype.card σ - localKrullDim K X x : ℕ) : ℕ∞) := by
  let p := pointVanishingIdeal x.val; let A := Localization.AtPrime p
  let JA := (vanishingIdeal K X).map (algebraMap (MvPolynomial σ K) A)
  have hJA_le : JA ≤ IsLocalRing.maximalIdeal A :=
    (Ideal.map_mono (vanishingIdeal_le_pointVanishingIdeal K X x)).trans
      Localization.AtPrime.map_eq_maximalIdeal.le
  have hJA_ne_top : JA ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top hJA_le
  have : IsRegularLocalRing A := IsRegularRing.isRegularLocalRing_localization p
  have hsum : (JA.height : WithBot ℕ∞) + ringKrullDim (A ⧸ JA) = ringKrullDim A := by
    refine le_antisymm (Ideal.height_add_ringKrullDim_quotient_le JA) ?_
    have hcm : Module.IsCohenMacaulay A A := TauCeti.IsRegularLocalRing.isCohenMacaulay
    obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hJA_ne_top
    obtain ⟨Q, hQ, hQmin⟩ := Set.Finite.exists_minimalFor Ideal.height JA.minimalPrimes
      JA.finite_minimalPrimes_of_isNoetherianRing ⟨P, hP⟩
    have : Q.IsPrime := hQ.1.1
    have hhtQ : JA.height = Q.height := by
      rw [Ideal.height_eq_inf_minimalPrimes]
      exact le_antisymm (iInf₂_le Q hQ)
        (le_iInf₂ fun R hR ↦ not_lt.mp fun hlt ↦ hlt.not_ge (hQmin hR hlt.le))
    have hdimQ : ringKrullDim (A ⧸ Q) ≤ ringKrullDim (A ⧸ JA) :=
      ringKrullDim_le_of_surjective (Ideal.Quotient.factor hQ.1.2)
        (Ideal.Quotient.factor_surjective hQ.1.2)
    rw [← hcm.height_add_ringKrullDim_quotient Q, hhtQ]; gcongr
  have hdimA : ringKrullDim A = (Fintype.card σ : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p A,
      MvPolynomial.height_eq_natCard_of_isMaximal (k := K) p, Nat.card_eq_fintype_card]; rfl
  have hdimQ : ringKrullDim (A ⧸ JA) = (localKrullDim K X x : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_ringEquiv (coordStalkRingEquivQuotientLocalization X x),
      ringKrullDim_coordStalk_eq_localKrullDim]
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_lt_top hJA_ne_top).ne
  rw [← hh, hdimQ, hdimA] at hsum
  have hle := localKrullDim_le_card X x
  have hnat : h + localKrullDim K X x = Fintype.card σ := by exact_mod_cast hsum
  rw [← hh]; exact_mod_cast (show h = Fintype.card σ - localKrullDim K X x by omega)

private lemma rank_jacobiMatrixAt_add_localKrullDim_le_of_map_eq {K σ ι : Type*} [Field K]
    [PerfectField K] [Fintype σ] [Finite ι] {X : Set (σ → K)} {f : ι → MvPolynomial σ K} {x : X}
    (hfp : Ideal.span (Set.range f) ≤ pointVanishingIdeal x.val)
    (hgen : (vanishingIdeal K X).map
        (algebraMap (MvPolynomial σ K) (Localization.AtPrime (pointVanishingIdeal x.val))) =
      (Ideal.span (Set.range f)).map
        (algebraMap (MvPolynomial σ K) (Localization.AtPrime (pointVanishingIdeal x.val)))) :
    (TauCeti.jacobiMatrixAt f x.val).rank + localKrullDim K X x ≤ Fintype.card σ := by
  have hle := rank_jacobianMatrixOver_le_height (pointVanishingIdeal x.val) f hfp
    (vanishingIdeal_le_pointVanishingIdeal K X x) hgen
  rw [rank_jacobianMatrixOver_pointResidueField,
    height_vanishingIdeal_map_eq_sub_localKrullDim] at hle
  have hdim_le := localKrullDim_le_card X x
  have hnat : (TauCeti.jacobiMatrixAt f x.val).rank ≤ Fintype.card σ - localKrullDim K X x := by
    exact_mod_cast hle
  omega

/-- **Kunz's Jacobian rank inequality**: for `f : ι → MvPolynomial σ K` generating
`vanishingIdeal K X` over `[PerfectField K]` (`[Fintype σ]`, `[Finite ι]`),
`(TauCeti.jacobiMatrixAt f x.val).rank + localKrullDim K X x ≤ Fintype.card σ`. -/
theorem rank_jacobiMatrixAt_add_localKrullDim_le {K σ ι : Type*} [Field K] [PerfectField K]
    [Fintype σ] [Finite ι] {X : Set (σ → K)} {f : ι → MvPolynomial σ K}
    (hf : Ideal.span (Set.range f) = vanishingIdeal K X) (x : X) :
    (TauCeti.jacobiMatrixAt f x.val).rank + localKrullDim K X x ≤ Fintype.card σ :=
  rank_jacobiMatrixAt_add_localKrullDim_le_of_map_eq
    (hf.symm ▸ vanishingIdeal_le_pointVanishingIdeal K X x) (hf ▸ rfl)

private lemma isNonsingularAt_iff_rank_jacobiMatrixAt_add_localKrullDim_eq_of_map_eq {K σ ι : Type*}
    [Field K] [PerfectField K] [Fintype σ] [Finite ι] {X : Set (σ → K)} {f : ι → MvPolynomial σ K}
    {x : X} (hfp : Ideal.span (Set.range f) ≤ pointVanishingIdeal x.val)
    (hgen : (vanishingIdeal K X).map
        (algebraMap (MvPolynomial σ K) (Localization.AtPrime (pointVanishingIdeal x.val))) =
      (Ideal.span (Set.range f)).map
        (algebraMap (MvPolynomial σ K) (Localization.AtPrime (pointVanishingIdeal x.val)))) :
    IsNonsingularAt K X x ↔
      (TauCeti.jacobiMatrixAt f x.val).rank + localKrullDim K X x = Fintype.card σ := by
  rw [isNonsingularAt_iff_isRegularLocalRing_quotient_localization,
    isRegularLocalRing_quotient_localization_iff_rank_eq (pointVanishingIdeal x.val) f hfp
      (vanishingIdeal_le_pointVanishingIdeal K X x) hgen,
    rank_jacobianMatrixOver_pointResidueField, height_vanishingIdeal_map_eq_sub_localKrullDim]
  have hdim_le := localKrullDim_le_card X x
  exact ⟨fun h ↦ by
      have h' : (TauCeti.jacobiMatrixAt f x.val).rank = Fintype.card σ - localKrullDim K X x := by
        exact_mod_cast h
      omega,
    fun h ↦ by
      exact_mod_cast (show (TauCeti.jacobiMatrixAt f x.val).rank =
        Fintype.card σ - localKrullDim K X x by omega)⟩

/-- **Kunz's Jacobian rank criterion**: over `[PerfectField K]` (`[Fintype σ]`, `[Finite ι]`), for
`f : ι → MvPolynomial σ K` with `Ideal.span (Set.range f) = vanishingIdeal K X`, `x : X` is
nonsingular iff `(TauCeti.jacobiMatrixAt f x.val).rank + localKrullDim K X x = Fintype.card σ`. -/
theorem isNonsingularAt_iff_rank_jacobiMatrixAt_add_localKrullDim_eq {K σ ι : Type*} [Field K]
    [PerfectField K] [Fintype σ] [Finite ι] {X : Set (σ → K)} {f : ι → MvPolynomial σ K}
    (hf : Ideal.span (Set.range f) = vanishingIdeal K X) (x : X) :
    IsNonsingularAt K X x ↔
      (TauCeti.jacobiMatrixAt f x.val).rank + localKrullDim K X x = Fintype.card σ :=
  isNonsingularAt_iff_rank_jacobiMatrixAt_add_localKrullDim_eq_of_map_eq
    (hf.symm ▸ vanishingIdeal_le_pointVanishingIdeal K X x) (hf ▸ rfl)

/-- **Local complete-intersection defining equations at a nonsingular point**: if `X ⊆ σ → K` is an
algebraic set over `[PerfectField K]` (`[Fintype σ]`) and `x : X` is nonsingular with codimension
`k = Fintype.card σ - localKrullDim K X x`, then there exist `f : Fin k → MvPolynomial σ K` and
`g : MvPolynomial σ K` cutting out `X` set-theoretically on `{z | eval z g ≠ 0}` and
scheme-theoretically in `Localization.AtPrime (pointVanishingIdeal x.val)` with surjective Jacobian
at `x`. -/
theorem IsNonsingularAt.exists_local_defining_eqs {K σ : Type*} [Field K] [PerfectField K]
    [Fintype σ] {X : Set (σ → K)} (hX : IsAlgebraicSet K X) {x : X}
    (hx : IsNonsingularAt K X x) :
    ∃ (f : Fin (Fintype.card σ - localKrullDim K X x) → MvPolynomial σ K)
      (g : MvPolynomial σ K),
      (∀ i, f i ∈ vanishingIdeal K X) ∧ eval x.val g ≠ 0 ∧
      (TauCeti.jacobiMatrixAt f x.val).mulVec.Surjective ∧
      (∀ z : σ → K, eval z g ≠ 0 → (z ∈ X ↔ ∀ i, eval z (f i) = 0)) ∧
      (vanishingIdeal K X).map
          (algebraMap (MvPolynomial σ K) (Localization.AtPrime (pointVanishingIdeal x.val))) =
        (Ideal.span (Set.range f)).map
          (algebraMap (MvPolynomial σ K) (Localization.AtPrime (pointVanishingIdeal x.val))) := by
  classical
  let R := MvPolynomial σ K; let M := pointVanishingIdeal x.val; let A := Localization.AtPrime M
  let J := vanishingIdeal K X; let JA := J.map (algebraMap R A)
  have hJA_le : JA ≤ IsLocalRing.maximalIdeal A :=
    (Ideal.map_mono (vanishingIdeal_le_pointVanishingIdeal K X x)).trans
      Localization.AtPrime.map_eq_maximalIdeal.le
  have : IsRegularLocalRing A := IsRegularRing.isRegularLocalRing_localization M
  have : IsLocalRing (A ⧸ JA) := IsLocalRing.isLocalRing_quotient_of_le_maximalIdeal hJA_le
  have hregQ : IsRegularLocalRing (A ⧸ JA) :=
    isNonsingularAt_iff_isRegularLocalRing_quotient_localization.mp hx
  obtain ⟨size, count, gen, hcount_le, hspan_m, hrank_m, hJA_eq⟩ :=
    Ideal.exists_regularSystem_of_quotient JA
  have hsize : size = Fintype.card σ := by
    have h1 : ((IsLocalRing.maximalIdeal A).spanFinrank : WithBot ℕ∞) = ringKrullDim A :=
      IsRegularLocalRing.spanFinrank_maximalIdeal
    rw [hrank_m, IsLocalization.AtPrime.ringKrullDim_eq_height M A,
      MvPolynomial.height_eq_natCard_of_isMaximal (k := K) M, Nat.card_eq_fintype_card] at h1
    exact_mod_cast h1
  have hlift (i : Fin count) : ∃ p ∈ J, ∃ s : M.primeCompl,
      algebraMap R A p = algebraMap R A s.val * gen ⟨i.val, lt_of_lt_of_le i.isLt hcount_le⟩ := by
    have hmem : gen ⟨i.val, lt_of_lt_of_le i.isLt hcount_le⟩ ∈ JA := by
      rw [hJA_eq]; exact Ideal.subset_span ⟨⟨i.val, lt_of_lt_of_le i.isLt hcount_le⟩, i.isLt, rfl⟩
    obtain ⟨⟨⟨p, hpJ⟩, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff M.primeCompl A).mp hmem
    exact ⟨p, hpJ, s, by rw [mul_comm]; exact hs.symm⟩
  choose f₀ hf₀J sf₀ hsf₀ using hlift
  have hgen₀ : JA = (Ideal.span (Set.range f₀)).map (algebraMap R A) := by
    refine le_antisymm ?_ (Ideal.map_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr hf₀J)))
    rw [hJA_eq, Ideal.map_span, Ideal.span_le]; rintro _ ⟨idx, hidx, rfl⟩
    let i : Fin count := ⟨idx.val, hidx⟩
    obtain ⟨u, hu⟩ := (IsLocalization.map_units A (sf₀ i)).exists_left_inv
    rw [show gen idx = u * algebraMap R A (f₀ i) by rw [hsf₀ i, ← mul_assoc, hu, one_mul]]
    exact Ideal.mul_mem_left _ u (Ideal.subset_span ⟨f₀ i, ⟨i, rfl⟩, rfl⟩)
  have hf₀p : Ideal.span (Set.range f₀) ≤ M :=
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr hf₀J)).trans
      (vanishingIdeal_le_pointVanishingIdeal K X x)
  have hcount : count = Fintype.card σ - localKrullDim K X x := by
    have hkunz :=
      (isNonsingularAt_iff_rank_jacobiMatrixAt_add_localKrullDim_eq_of_map_eq hf₀p hgen₀).mp hx
    have hrk : (TauCeti.jacobiMatrixAt f₀ x.val).rank ≤ count := by
      simpa using (TauCeti.jacobiMatrixAt f₀ x.val).rank_le_card_height
    have hdim_le := localKrullDim_le_card X x
    let q := Ideal.Quotient.mk JA
    let rem : Fin (size - count) → A ⧸ JA := fun j ↦ q (gen ⟨count + j.val, by omega⟩)
    have hmax_eq : IsLocalRing.maximalIdeal (A ⧸ JA) = Ideal.span (Set.range rem) := by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective,
        ← hspan_m, Ideal.map_span]
      refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rintro _ ⟨_, ⟨idx, rfl⟩, rfl⟩
        by_cases hlt : (idx : ℕ) < count
        · have hmem : gen idx ∈ JA := by rw [hJA_eq]; exact Ideal.subset_span ⟨idx, hlt, rfl⟩
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
          exact Ideal.zero_mem _
        · exact Ideal.subset_span ⟨⟨idx.val - count, by omega⟩, by
            simp only [rem]; congr 2; exact Fin.ext (by dsimp; omega)⟩
      · rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨gen ⟨count + j.val, by omega⟩, ⟨_, rfl⟩, rfl⟩
    have hsp : (IsLocalRing.maximalIdeal (A ⧸ JA)).spanFinrank ≤ size - count := by
      rw [hmax_eq]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range rem)).trans
        (by simpa using Set.ncard_image_le (f := rem) (s := Set.univ))
    have hdimQ : ((IsLocalRing.maximalIdeal (A ⧸ JA)).spanFinrank : WithBot ℕ∞) =
        (localKrullDim K X x : WithBot ℕ∞) := by
      rw [IsRegularLocalRing.spanFinrank_maximalIdeal,
        ← ringKrullDim_eq_of_ringEquiv (coordStalkRingEquivQuotientLocalization X x),
        ringKrullDim_coordStalk_eq_localKrullDim]
    have hdimQ_nat : (IsLocalRing.maximalIdeal (A ⧸ JA)).spanFinrank = localKrullDim K X x := by
      exact_mod_cast hdimQ
    omega
  let f : Fin (Fintype.card σ - localKrullDim K X x) → R := fun i ↦ f₀ (Fin.cast hcount.symm i)
  have hrange_f : Set.range f = Set.range f₀ := by
    ext p; exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hcount.symm i, hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨Fin.cast hcount i, by simpa [f] using hi⟩⟩
  have hfJ : ∀ i, f i ∈ J := fun i ↦ hf₀J _
  have hgen_eq : JA = (Ideal.span (Set.range f)).map (algebraMap R A) := hrange_f.symm ▸ hgen₀
  have hfp : Ideal.span (Set.range f) ≤ M := hrange_f.symm ▸ hf₀p
  have hJ_surj : (TauCeti.jacobiMatrixAt f x.val).mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr <| by
      have hkunz :=
        (isNonsingularAt_iff_rank_jacobiMatrixAt_add_localKrullDim_eq_of_map_eq hfp hgen_eq).mp hx
      have hdim_le := localKrullDim_le_card X x; rw [Fintype.card_fin]; omega
  obtain ⟨B, hB⟩ := IsNoetherian.noetherian J
  have hclear (b : B) : ∃ s : M.primeCompl, s.val * b.val ∈ Ideal.span (Set.range f) := by
    have hbJA : algebraMap R A b.val ∈ (Ideal.span (Set.range f)).map (algebraMap R A) := by
      rw [← hgen_eq]
      exact Ideal.mem_map_of_mem _ (by rw [← hB]; exact Submodule.subset_span b.property)
    obtain ⟨⟨⟨q, hq⟩, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff M.primeCompl A).mp hbJA
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff M.primeCompl A (b.val * s.val - q)).mp
      (by rw [map_sub, map_mul, hs, sub_self])
    refine ⟨t * s, ?_⟩
    have heq : (t * s).val * b.val = t.val * q := by
      have h1 : t.val * (b.val * s.val - q) = 0 := ht
      calc (t * s).val * b.val = t.val * (b.val * s.val - q) + t.val * q := by
            simp [Submonoid.coe_mul]; ring
        _ = t.val * q := by rw [h1, zero_add]
    rw [heq]; exact Ideal.mul_mem_left _ t.val hq
  choose sB hsB using hclear
  let g : R := ∏ b : B, (sB b).val
  have hg_ne : eval x.val g ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]; exact fun b _ ↦ (sB b).property
  refine ⟨f, g, hfJ, hg_ne, hJ_surj, fun z hz ↦ ⟨fun hzX i ↦ ?_, fun hzf ↦ ?_⟩, hgen_eq⟩
  · simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp (hfJ i) z hzX
  · rw [← hX.zariskiClosure_eq, zariskiClosure_def, mem_zeroLocus_iff]; intro p hpJ
    have hspan_zero : ∀ q ∈ Ideal.span (Set.range f), eval z q = 0 :=
      (Ideal.span_le (I := pointVanishingIdeal z)).mpr (by rintro _ ⟨i, rfl⟩; exact hzf i)
    have hB_zero : ∀ b ∈ (B : Set R), eval z b = 0 := fun b hb ↦ by
      have hsb := hspan_zero _ (hsB ⟨b, hb⟩); rw [map_mul, mul_eq_zero] at hsb
      rw [map_prod, Finset.prod_ne_zero_iff] at hz
      exact hsb.resolve_left (hz ⟨b, hb⟩ (Finset.mem_univ _))
    rw [aeval_eq_eval]
    exact (Ideal.span_le (I := pointVanishingIdeal z)).mpr hB_zero
      (show p ∈ Submodule.span R (B : Set R) by rwa [hB])

end KunzCriterion

/-! ### 3. Regular stalk functoriality, biregular invariance, and retracts -/

section FunctorialityAndRetracts

variable {K σ τ : Type*} [Field K]

/-- Pullback `K`-algebra homomorphism `R(V) →ₐ[K] R(U)` along a regular map `F : U → V`. -/
@[expose] def regularPullback {U : Set (σ → K)} {V : Set (τ → K)} {F : U → V}
    (hF : IsRegularMap F) : RegularFunctionRing K V →ₐ[K] RegularFunctionRing K U where
  toFun g := ⟨g.val ∘ F, g.property.comp_isRegularMap hF⟩
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

/-- Action of `MvPolynomial.regularPullback` at a point `x : U`. -/
@[simp, grind =]
theorem regularPullback_apply {U : Set (σ → K)} {V : Set (τ → K)} {F : U → V}
    (hF : IsRegularMap F) (g : RegularFunctionRing K V) (x : U) :
    (regularPullback hF g).val x = g.val (F x) := rfl

/-- Induced local `K`-algebra homomorphism `R(V)_y →ₐ[K] R(U)_x` along `F : U → V` (`F x = y`). -/
noncomputable def regularStalkPullback {U : Set (σ → K)} {V : Set (τ → K)} {F : U → V}
    (hF : IsRegularMap F) (x : U) {y : V} (hy : F x = y) :
    regularStalk K V y →ₐ[K] regularStalk K U x :=
  localizationMapAlgHom (regularPullback hF)
    (M := (regularMaximalIdeal K V y).primeCompl)
    (T := (regularMaximalIdeal K U x).primeCompl)
    fun g hg ↦ by simpa [Ideal.primeCompl, hy] using hg

/-- Action of `MvPolynomial.regularStalkPullback` on `algebraMap`. -/
@[simp, grind =]
theorem regularStalkPullback_algebraMap {U : Set (σ → K)} {V : Set (τ → K)} {F : U → V}
    (hF : IsRegularMap F) (x : U) {y : V} (hy : F x = y) (g : RegularFunctionRing K V) :
    regularStalkPullback hF x hy (algebraMap (RegularFunctionRing K V) _ g) =
      algebraMap (RegularFunctionRing K U) _ (regularPullback hF g) :=
  localizationMapAlgHom_algebraMap _ _ g

/-- Contravariant functoriality of `MvPolynomial.regularStalkPullback` under composition. -/
theorem regularStalkPullback_comp {μ : Type*} {U : Set (σ → K)} {V : Set (τ → K)}
    {W : Set (μ → K)} {F : U → V} {G : V → W} (hF : IsRegularMap F) (hG : IsRegularMap G)
    (x : U) {y : V} (hy : F x = y) {z : W} (hz : G y = z) :
    (regularStalkPullback hF x hy).comp (regularStalkPullback hG y hz) =
      regularStalkPullback (hG.comp hF) x (by rw [Function.comp_apply, hy, hz]) :=
  localization_algHom_ext (regularMaximalIdeal K W z).primeCompl fun g ↦ by
    simp only [AlgHom.comp_apply, regularStalkPullback_algebraMap]; rfl

/-- If `r ∘ i = id` for regular maps `i : U → V` and `r : V → U`, the induced stalk homomorphisms
compose to `AlgHom.id`. -/
theorem regularStalkPullback_comp_of_leftInverse {U : Set (σ → K)} {V : Set (τ → K)}
    {i : U → V} {r : V → U} (hi : IsRegularMap i) (hr : IsRegularMap r) (hri : r ∘ i = id)
    (x : U) :
    (regularStalkPullback hi x rfl).comp
        (regularStalkPullback hr (i x) (show r (i x) = x from congrFun hri x)) =
      AlgHom.id K (regularStalk K U x) :=
  localization_algHom_ext (regularMaximalIdeal K U x).primeCompl fun g ↦ by
    simp only [AlgHom.comp_apply, regularStalkPullback_algebraMap, AlgHom.id_apply]
    exact congrArg (algebraMap _ _) (Subtype.ext (funext fun u ↦ congrArg g.val (congrFun hri u)))

/-- A biregular bijection between `U` and `V` induces `R(V)_{i x} ≃ₐ[K] R(U)_x`. -/
noncomputable def regularStalkEquivOfBiregular {U : Set (σ → K)} {V : Set (τ → K)}
    {i : U → V} {r : V → U} (hi : IsRegularMap i) (hr : IsRegularMap r)
    (hri : r ∘ i = id) (hir : i ∘ r = id) (x : U) :
    regularStalk K V (i x) ≃ₐ[K] regularStalk K U x :=
  AlgEquiv.ofAlgHom (regularStalkPullback hi x rfl)
    (regularStalkPullback hr (i x) (show r (i x) = x from congrFun hri x))
    (regularStalkPullback_comp_of_leftInverse hi hr hri x)
    (localization_algHom_ext (regularMaximalIdeal K V (i x)).primeCompl fun g ↦ by
      simp only [AlgHom.comp_apply, regularStalkPullback_algebraMap, AlgHom.id_apply]
      exact congrArg (algebraMap _ _)
        (Subtype.ext (funext fun v ↦ congrArg g.val (congrFun hir v))))

/-- Pointwise invariance of `IsNonsingularAt` under a biregular bijection between open subsets. -/
theorem isNonsingularAt_iff_of_biregular_open {U X : Set (σ → K)} {V Y : Set (τ → K)}
    (hU : IsZariskiOpenIn U X) (hV : IsZariskiOpenIn V Y) {i : U → V} {r : V → U}
    (hi : IsRegularMap i) (hr : IsRegularMap r) (hri : r ∘ i = id) (hir : i ∘ r = id) (x : U) :
    IsNonsingularAt K X ⟨x.val, hU.subset x.property⟩ ↔
      IsNonsingularAt K Y ⟨(i x).val, hV.subset (i x).property⟩ := by
  rw [isNonsingularAt_iff_isRegularLocalRing_regularStalk_of_isZariskiOpenIn hU x,
    isNonsingularAt_iff_isRegularLocalRing_regularStalk_of_isZariskiOpenIn hV (i x)]
  exact (isRegularLocalRing_iff_of_ringEquiv
    (regularStalkEquivOfBiregular hi hr hri hir x).toRingEquiv).symm

/-- Invariance of `localKrullDim` under a biregular bijection between Zariski-open subsets. -/
theorem localKrullDim_eq_of_biregular_open {U X : Set (σ → K)} {V Y : Set (τ → K)}
    (hU : IsZariskiOpenIn U X) (hV : IsZariskiOpenIn V Y) {i : U → V} {r : V → U}
    (hi : IsRegularMap i) (hr : IsRegularMap r) (hri : r ∘ i = id) (hir : i ∘ r = id) (x : U) :
    localKrullDim K X ⟨x.val, hU.subset x.property⟩ =
      localKrullDim K Y ⟨(i x).val, hV.subset (i x).property⟩ := by
  let e := (coordStalkEquivRegularStalkOpen hU x).trans
      ((regularStalkEquivOfBiregular hi hr hri hir x).symm.trans
        (coordStalkEquivRegularStalkOpen hV (i x)).symm)
  simp only [localKrullDim_def, ringKrullDim_eq_of_ringEquiv e.toRingEquiv]

/-- Pointwise invariance of `IsNonsingularAt` under a biregular bijection. -/
theorem isNonsingularAt_iff_of_biregular {X : Set (σ → K)} {Y : Set (τ → K)}
    {i : X → Y} {r : Y → X} (hi : IsRegularMap i) (hr : IsRegularMap r)
    (hri : r ∘ i = id) (hir : i ∘ r = id) (x : X) :
    IsNonsingularAt K X x ↔ IsNonsingularAt K Y (i x) :=
  isNonsingularAt_iff_of_biregular_open (isZariskiOpenIn_self X) (isZariskiOpenIn_self Y)
    hi hr hri hir x

/-- Global invariance of `IsNonsingular` under a biregular bijection. -/
theorem isNonsingular_iff_of_biregular {X : Set (σ → K)} {Y : Set (τ → K)}
    {i : X → Y} {r : Y → X} (hi : IsRegularMap i) (hr : IsRegularMap r)
    (hri : r ∘ i = id) (hir : i ∘ r = id) : IsNonsingular K X ↔ IsNonsingular K Y :=
  ⟨fun hX y ↦ by
      have hy : i (r y) = y := congrFun hir y
      rw [← hy]; exact (isNonsingularAt_iff_of_biregular hi hr hri hir (r y)).mp (hX (r y)),
    fun hY x ↦ (isNonsingularAt_iff_of_biregular hi hr hri hir x).mpr (hY (i x))⟩

/-- Invariance of `localKrullDim` under a biregular bijection. -/
theorem localKrullDim_eq_of_biregular {X : Set (σ → K)} {Y : Set (τ → K)}
    {i : X → Y} {r : Y → X} (hi : IsRegularMap i) (hr : IsRegularMap r)
    (hri : r ∘ i = id) (hir : i ∘ r = id) (x : X) :
    localKrullDim K X x = localKrullDim K Y (i x) :=
  localKrullDim_eq_of_biregular_open (isZariskiOpenIn_self X) (isZariskiOpenIn_self Y)
    hi hr hri hir x

private lemma preimage_comp_equiv_biregular (e : σ ≃ τ) (X : Set (σ → K)) :
    let i : ↥((· ∘ e) ⁻¹' X) → X := fun z ↦ ⟨z.val ∘ e, z.property⟩
    let r : X → ↥((· ∘ e) ⁻¹' X) :=
      fun y ↦ ⟨y.val ∘ e.symm, by simp [Function.comp_assoc, y.property]⟩
    IsRegularMap i ∧ IsRegularMap r ∧ r ∘ i = id ∧ i ∘ r = id :=
  ⟨fun j ↦ IsRegularFunction.coord (e j), fun j ↦ IsRegularFunction.coord (e.symm j),
   funext fun z ↦ Subtype.ext (funext fun j ↦ by simp),
   funext fun y ↦ Subtype.ext (funext fun j ↦ by simp)⟩

/-- Pointwise invariance of `IsNonsingularAt` under coordinate reindexing `e : σ ≃ τ`. -/
theorem isNonsingularAt_preimage_comp_equiv_iff (e : σ ≃ τ) (X : Set (σ → K))
    (x : (· ∘ e) ⁻¹' X) :
    IsNonsingularAt K ((· ∘ e) ⁻¹' X) x ↔ IsNonsingularAt K X ⟨x.val ∘ e, x.property⟩ :=
  let ⟨hi, hr, hri, hir⟩ := preimage_comp_equiv_biregular (K := K) e X
  isNonsingularAt_iff_of_biregular hi hr hri hir x

/-- Global invariance of `IsNonsingular` under coordinate reindexing `e : σ ≃ τ`. -/
theorem isNonsingular_preimage_comp_equiv_iff (e : σ ≃ τ) (X : Set (σ → K)) :
    IsNonsingular K ((· ∘ e) ⁻¹' X) ↔ IsNonsingular K X :=
  let ⟨hi, hr, hri, hir⟩ := preimage_comp_equiv_biregular (K := K) e X
  isNonsingular_iff_of_biregular hi hr hri hir

/-- Invariance of `localKrullDim` under coordinate reindexing `e : σ ≃ τ`. -/
theorem localKrullDim_preimage_comp_equiv (e : σ ≃ τ) (X : Set (σ → K)) (x : (· ∘ e) ⁻¹' X) :
    localKrullDim K ((· ∘ e) ⁻¹' X) x = localKrullDim K X ⟨x.val ∘ e, x.property⟩ :=
  let ⟨hi, hr, hri, hir⟩ := preimage_comp_equiv_biregular (K := K) e X
  localKrullDim_eq_of_biregular hi hr hri hir x

/-- **Retract permanence (Zariski-open target)**: if `U` is a nonsingular Zariski-open subset of
`Y ⊆ τ → K`, and `i : X → U`, `r : U → X` are regular maps with `r ∘ i = id`, then `X` is
nonsingular. -/
theorem IsNonsingularOpen.of_retract [Finite σ] [Finite τ] {X : Set (σ → K)} {U Y : Set (τ → K)}
    (hU : IsNonsingularOpen K U Y) {i : X → U} {r : U → X} (hi : IsRegularMap i)
    (hr : IsRegularMap r) (hri : r ∘ i = id) : IsNonsingular K X := fun x ↦ by
  let u : U := i x; let y : Y := ⟨u.val, hU.subset u.property⟩
  let A := coordStalk K X x; let C := coordStalk K Y y
  have : IsRegularLocalRing C :=
    isNonsingularAt_iff_isRegularLocalRing_coordStalk.mp (hU.isNonsingularAt u)
  have : Algebra.FormallySmooth K (IsLocalRing.ResidueField C) :=
    formallySmooth_residueField_coordStalk Y y
  have : Algebra.FormallySmooth K C := TauCeti.formallySmooth_of_isRegularLocalRing
  let eX := coordStalkEquivRegularStalk X x
  let eU := coordStalkEquivRegularStalkOpen hU.isZariskiOpenIn u
  let α : A →ₐ[K] C :=
    eU.symm.toAlgHom.comp ((regularStalkPullback hr u (show r u = x from congrFun hri x)).comp
      eX.toAlgHom)
  let β : C →ₐ[K] A :=
    eX.symm.toAlgHom.comp ((regularStalkPullback hi x rfl).comp eU.toAlgHom)
  have : Algebra.FormallySmooth K A :=
    Algebra.FormallySmooth.of_retract α β <| AlgHom.ext fun a ↦ by
      have hcomp := DFunLike.congr_fun
        (regularStalkPullback_comp_of_leftInverse hi hr hri x) (eX a)
      simpa [α, β] using congrArg eX.symm hcomp
  have : IsRegularLocalRing A := TauCeti.IsRegularLocalRing.of_formallySmooth (R := K)
  exact isNonsingularAt_iff_isRegularLocalRing_coordStalk.mpr inferInstance

/-- **Retract permanence**: any regular retract of a nonsingular subset `Y ⊆ τ → K` (with finite
coordinate types) is nonsingular. -/
theorem IsNonsingular.of_retract [Finite σ] [Finite τ] {X : Set (σ → K)} {Y : Set (τ → K)}
    (hY : IsNonsingular K Y) {i : X → Y} {r : Y → X} (hi : IsRegularMap i) (hr : IsRegularMap r)
    (hri : r ∘ i = id) : IsNonsingular K X :=
  (hY.isNonsingularOpen (isZariskiOpenIn_self Y)).of_retract hi hr hri

end FunctorialityAndRetracts

end MvPolynomial
