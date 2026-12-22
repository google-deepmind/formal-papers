/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Invariant.GoingDown
public import PaperLib.RingTheory.Invariant.Reynolds
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.Ideal.Cotangent.Localization

import PaperLib.RingTheory.Depth.Exact
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.Flat.Splinter
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.Localization.Module

/-!
# Hochster–Eagon Cohen–Macaulay Descent and the Singular Quadric Cone

Following Melvin Hochster and John A. Eagon (1971), this module proves that every linearly split
integral base of a Cohen–Macaulay Noetherian ring satisfying Going-Down—and hence every nonmodular
finite-group invariant ring of an arbitrary Cohen–Macaulay ring—is Cohen–Macaulay, and verifies
this descent on the singular `2`-dimensional quadric cone
`ℚ[X_0, X_1]^{±1} = ℚ[X_0^2, X_0 X_1, X_1^2]`:

1. **Grade inequality and localization persistence ( (a)–(b))**:
   along an integral, `A`-linearly split Going-Down extension `A → B` into a Cohen–Macaulay ring
   `B`, `A` is Noetherian and `I.height ≤ I.depth (ModuleCat.of A A)` for every `I: Ideal A`; base
   localization at `S: Submonoid A` preserves linear splitting and Going-Down, yielding
   Cohen–Macaulay descent.
2. **Nonmodular finite-group invariants ( (c))**: when `G` is finite
   and `IsUnit (Nat.card G: B)` on a Cohen–Macaulay ring `B`, any injective `G`-invariant base `A`,
   `FixedPoints.subring B G`, and `FixedPoints.subalgebra R B G` are Cohen–Macaulay.
3. **Singular quadric cone witness**:
   `Ring.quadricConeSubalgebra` equals `Algebra.adjoin ℚ {X 0 ^ 2, X 0 * X 1, X 1 ^ 2}` and is a
   `2`-dimensional normal Cohen–Macaulay domain whose vertex maximal ideal has height `2` and
   cotangent space `≃ₗ[ℚ] (Fin 3 → ℚ)`, precluding local/global regularity and isomorphism to
   `ℚ[X_0, X_1]`.

## Main declarations

* `Algebra.IsLinearlySplit.ideal_height_le_depth`,
  `Algebra.IsLinearlySplit.ideal_height_le_depth_of_ne_top`
* `Algebra.IsLinearlySplit.of_isLocalization`, `Algebra.HasGoingDown.of_isLocalization`,
  `Algebra.IsLinearlySplit.isCohenMacaulay`,
  `Algebra.IsLinearlySplit.isCohenMacaulay_of_isIntegrallyClosed_right`,
  `Algebra.IsLinearlySplit.isCohenMacaulay_of_isIntegrallyClosed_left`
* `Algebra.IsInvariant.isCohenMacaulay_of_isUnit_natCard`,
  `FixedPoints.isCohenMacaulay_subring`, `FixedPoints.isCohenMacaulay_subalgebra`,
  `MvPolynomial.isCohenMacaulay_fixedPoints_subalgebra`
* `MvPolynomial.negVarsAlgEquiv`, `MvPolynomial.zmodTwoNegVarsHom`,
  `MvPolynomial.negVarsMulSemiringAction`, `Ring.quadricConeSubalgebra`, `Ring.quadricConeGen`,
  `Ring.quadricConeExp`, `Ring.quadricConeSubalgebra_eq_adjoin`,
  `Ring.ringKrullDim_quadricConeSubalgebra`, `Ring.instIsCohenMacaulayQuadricConeSubalgebra`
* `Ring.quadricConeOriginIdeal`, `Ring.quadricConeOriginIdeal_eq_span`,
  `Ring.quadricConeOriginGen`, `Ring.instIsMaximalQuadricConeOriginIdeal`,
  `Ring.height_quadricConeOriginIdeal`, `Ring.ringKrullDim_localization_quadricConeOriginIdeal`,
  `Ring.isCohenMacaulay_localization_quadricConeOriginIdeal`,
  `Ring.quadricConeCotangentCoord`, `Ring.quadricConeCotangentInv`,
  `Ring.quadricConeCotangentEquiv`, `Ring.quadricConeLocalCotangentEquiv`,
  `Ring.not_isRegularLocalRing_localization_quadricConeOriginIdeal`,
  `Ring.not_isRegularRing_quadricConeSubalgebra`,
  `Ring.not_nonempty_algEquiv_quadricConeSubalgebra_mvPolynomial`

## References

* Hung Yean Loke, Gordan Savin, *A finiteness result for split exceptional dual pairs*,
  arXiv:2610.38222 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w t

open CategoryTheory IsLocalRing MvPolynomial

/-! ### Part 1: Hochster–Eagon grade inequality and base-localization persistence -/

section GradeAndLocalization

/-- **Hochster–Eagon grade inequality.** Along an integral, `A`-linearly split Going-Down extension
`A → B` into a Cohen–Macaulay ring `B`, every ideal `I : Ideal A` satisfies
`I.height ≤ I.depth (ModuleCat.of A A)`. -/
theorem Algebra.IsLinearlySplit.ideal_height_le_depth {A : Type u} (B : Type v)
    [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Algebra.IsLinearlySplit A B]
    [Algebra.HasGoingDown A B] [TauCeti.Ring.IsCohenMacaulay B] (I : Ideal A) :
    I.height ≤ I.depth (ModuleCat.of A A) := by
  have : Small.{max v u, u} A := small_max.{v} A
  have : Small.{max v u, v} B := ⟨⟨ULift.{u, v} B, ⟨Equiv.ulift.symm⟩⟩⟩
  let B' : Type (max v u) := ULift.{u, v} B
  have hret : Ideal.depth.{max v u, u} I (ModuleCat.of A B') ≤
      Ideal.depth.{u, u} I (ModuleCat.of A A) :=
    I.depth_le_of_retract (M₁ := A) (M₂ := B')
      ((ULift.moduleEquiv (R := A) (M := B)).symm.toLinearMap ∘ₗ Algebra.linearMap A B)
      (Algebra.IsLinearlySplit.retraction A B ∘ₗ (ULift.moduleEquiv (R := A) (M := B)).toLinearMap)
      (LinearMap.ext fun a ↦ Algebra.IsLinearlySplit.retraction_algebraMap A B a)
  have hchg : Ideal.depth.{max v u, u} I (ModuleCat.of A B') =
      Ideal.depth.{max v u, v} (I.map (algebraMap A B)) (ModuleCat.of B B') :=
    I.depth_restrictScalars_eq_map (S := B) (N := B')
  have heqB : Ideal.depth.{max v u, v} (I.map (algebraMap A B)) (ModuleCat.of B B') =
      Ideal.depth.{v, v} (I.map (algebraMap A B)) (ModuleCat.of B B) :=
    Ideal.depth_eq_of_linearEquiv (M := B') (M' := B) (I.map (algebraMap A B))
      (ULift.moduleEquiv (R := B) (M := B))
  rw [hchg, heqB, Ideal.depth_eq_iInf_prime] at hret
  refine le_trans (le_iInf₂ fun Q hIQ ↦ ?_) hret
  have : Q.asIdeal.IsPrime := Q.isPrime
  have hCM : Module.IsCohenMacaulay (Localization.AtPrime Q.asIdeal)
      (Localization.AtPrime Q.asIdeal) :=
    TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization Q.asIdeal
  rw [IsLocalRing.depth_eq_of_linearEquiv (LocalizedModule.equivLocalization Q.asIdeal.primeCompl)]
  have hCM_depth : (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime Q.asIdeal)
      (Localization.AtPrime Q.asIdeal)) : WithBot ℕ∞) = Q.asIdeal.height := by
    rw [hCM.depth_eq, Module.supportDim_self_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height Q.asIdeal (Localization.AtPrime Q.asIdeal)]
  rw [WithBot.coe_injective hCM_depth,
    Ideal.height_eq_height_under_of_isIntegral_of_hasGoingDown (R := A) Q.asIdeal]
  exact Ideal.height_mono (Ideal.map_le_iff_le_comap.mp hIQ)

/-- **Proper-ideal grade inequality.** Along an integral, `A`-linearly split Going-Down extension
`A → B` into a Cohen–Macaulay ring `B`, every proper ideal `I ≠ ⊤` of `A` satisfies
`I.map (algebraMap A B) ≠ ⊤` and `I.height ≤ I.depth (ModuleCat.of A A)`. -/
theorem Algebra.IsLinearlySplit.ideal_height_le_depth_of_ne_top {A : Type u} (B : Type v)
    [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Algebra.IsLinearlySplit A B]
    [Algebra.HasGoingDown A B] [TauCeti.Ring.IsCohenMacaulay B]
    {I : Ideal A} (hI : I ≠ ⊤) :
    I.map (algebraMap A B) ≠ ⊤ ∧ I.height ≤ I.depth (ModuleCat.of A A) :=
  ⟨(Algebra.IsLinearlySplit.isCyclicallyPure_algebraMap A B).map_ne_top_of_ne_top hI,
    Algebra.IsLinearlySplit.ideal_height_le_depth B I⟩

/-- **Base-localization persistence of linear splitting.** If `B` is an `A`-linearly split
commutative `A`-algebra and `S : Submonoid A`, then localizing `A` at `S` and `B` at
`Algebra.algebraMapSubmonoid B S` produces an `Aₛ`-linearly split `Aₛ`-algebra `Bₛ`. -/
theorem Algebra.IsLinearlySplit.of_isLocalization {A : Type u} (B : Type v)
    [CommSemiring A] [CommSemiring B] [Algebra A B] (S : Submonoid A)
    (Aₛ : Type w) (Bₛ : Type t) [CommSemiring Aₛ] [CommSemiring Bₛ]
    [Algebra A Aₛ] [Algebra B Bₛ] [Algebra A Bₛ] [Algebra Aₛ Bₛ]
    [IsScalarTower A B Bₛ] [IsScalarTower A Aₛ Bₛ]
    [IsLocalization S Aₛ] [IsLocalization (Algebra.algebraMapSubmonoid B S) Bₛ]
    [Algebra.IsLinearlySplit A B] :
    Algebra.IsLinearlySplit Aₛ Bₛ := by
  let Eₛ : Bₛ →ₗ[Aₛ] Aₛ :=
    IsLocalizedModule.mapExtendScalars S (IsScalarTower.toAlgHom A B Bₛ).toLinearMap
      (Algebra.linearMap A Aₛ) Aₛ (Algebra.IsLinearlySplit.retraction A B)
  refine .of_retraction_one Eₛ ?_
  have h1 : (1 : Bₛ) = (IsScalarTower.toAlgHom A B Bₛ).toLinearMap 1 :=
    (map_one (IsScalarTower.toAlgHom A B Bₛ)).symm
  rw [h1]
  simp only [Eₛ, IsLocalizedModule.mapExtendScalars_apply_apply, IsLocalizedModule.map_apply,
    Algebra.IsLinearlySplit.retraction_one, Algebra.linearMap_apply, map_one]

/-- **Base-localization persistence of Going-Down** along `S : Submonoid A`. -/
theorem Algebra.HasGoingDown.of_isLocalization {A : Type u} (B : Type v)
    [CommRing A] [CommRing B] [Algebra A B] (S : Submonoid A)
    (Aₛ : Type w) (Bₛ : Type t) [CommRing Aₛ] [CommRing Bₛ]
    [Algebra A Aₛ] [Algebra B Bₛ] [Algebra A Bₛ] [Algebra Aₛ Bₛ]
    [IsScalarTower A B Bₛ] [IsScalarTower A Aₛ Bₛ]
    [IsLocalization S Aₛ] [IsLocalization (Algebra.algebraMapSubmonoid B S) Bₛ]
    [Algebra.HasGoingDown A B] :
    Algebra.HasGoingDown Aₛ Bₛ where
  exists_ideal_le_liesOver_of_lt {p} hp Q hQ hpQ := by
    let p₀ : Ideal A := p.under A
    let Q₀ : Ideal B := Q.under B
    have hp_pair := (IsLocalization.isPrime_iff_isPrime_disjoint S Aₛ p).mp hp
    have hp₀ : p₀.IsPrime := hp_pair.1
    have hp_disj : Disjoint (S : Set A) (p₀ : Set A) := hp_pair.2
    have hQ₀ : Q₀.IsPrime :=
      ((IsLocalization.isPrime_iff_isPrime_disjoint
        (Algebra.algebraMapSubmonoid B S) Bₛ Q).mp hQ).1
    have hpQ₀ : p₀ < Q₀.under A := by
      have hunder : Q₀.under A = (Q.under Aₛ).under A := by
        rw [Ideal.under_under, Ideal.under_under]
      exact hunder ▸ (IsLocalization.orderEmbedding S Aₛ).lt_iff_lt.mpr hpQ
    obtain ⟨P₀, hP₀Q₀, hP₀, hP₀o⟩ :=
      Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt (p := p₀) Q₀ hpQ₀
    have hP₀_disj : Disjoint (Algebra.algebraMapSubmonoid B S : Set B) (P₀ : Set B) := by
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ hsP₀
      exact Set.disjoint_left.mp hp_disj hs (hP₀o.over ▸ hsP₀)
    let P : Ideal Bₛ := P₀.map (algebraMap B Bₛ)
    refine ⟨P, IsLocalization.map_under (Algebra.algebraMapSubmonoid B S) Bₛ Q ▸
        Ideal.map_mono hP₀Q₀,
      IsLocalization.isPrime_of_isPrime_disjoint
        (Algebra.algebraMapSubmonoid B S) Bₛ P₀ hP₀ hP₀_disj, ⟨?_⟩⟩
    apply (IsLocalization.orderEmbedding S Aₛ).injective
    change p₀ = (P.under Aₛ).under A
    rw [Ideal.under_under, ← Ideal.under_under (B := B),
      IsLocalization.under_map_of_isPrime_disjoint
        (Algebra.algebraMapSubmonoid B S) Bₛ hP₀ hP₀_disj,
      ← hP₀o.over]

end GradeAndLocalization

/-! ### Part 2: Global Hochster–Eagon descent and nonmodular finite-group invariants -/

section HochsterEagonDescent

/-- **Hochster–Eagon Cohen–Macaulay descent.** Let `A → B` be an integral, `A`-linearly split
homomorphism of commutative rings satisfying `Algebra.HasGoingDown A B`. If `B` is a
Cohen–Macaulay Noetherian ring, then `A` is a Cohen–Macaulay Noetherian ring. -/
theorem Algebra.IsLinearlySplit.isCohenMacaulay {A : Type u} (B : Type v)
    [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Algebra.IsLinearlySplit A B]
    [Algebra.HasGoingDown A B] [TauCeti.Ring.IsCohenMacaulay B] :
    TauCeti.Ring.IsCohenMacaulay A := by
  have : IsNoetherianRing A := Algebra.IsLinearlySplit.isNoetherianRing B
  refine TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr fun p hp ↦ ?_
  let Aₚ := Localization.AtPrime p
  let Bₚ := Localization (Algebra.algebraMapSubmonoid B p.primeCompl)
  let _ : Algebra Aₚ Bₚ := localizationAlgebra p.primeCompl B
  have : IsScalarTower A Aₚ Bₚ := IsScalarTower.of_algebraMap_eq fun x ↦
    (IsLocalization.map_eq (T := Algebra.algebraMapSubmonoid B p.primeCompl)
      (Submonoid.le_comap_map p.primeCompl) x).symm
  have : Algebra.IsIntegral Aₚ Bₚ := ⟨isIntegral_localization⟩
  have : Algebra.IsLinearlySplit Aₚ Bₚ :=
    Algebra.IsLinearlySplit.of_isLocalization B p.primeCompl Aₚ Bₚ
  have : Algebra.HasGoingDown Aₚ Bₚ :=
    Algebra.HasGoingDown.of_isLocalization B p.primeCompl Aₚ Bₚ
  rw [Module.isCohenMacaulay_iff_supportDim_le_depth, Module.supportDim_self_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, WithBot.coe_le_coe]
  exact Algebra.IsLinearlySplit.ideal_height_le_depth Bₚ (IsLocalRing.maximalIdeal Aₚ)

/-- **Hochster–Eagon descent from an integrally closed Cohen–Macaulay domain.** -/
theorem Algebra.IsLinearlySplit.isCohenMacaulay_of_isIntegrallyClosed_right
    {A : Type u} (B : Type v) [CommRing A] [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra A B] [Algebra.IsIntegral A B] [Algebra.IsLinearlySplit A B]
    [TauCeti.Ring.IsCohenMacaulay B] : TauCeti.Ring.IsCohenMacaulay A :=
  have := Algebra.IsLinearlySplit.isDomain (R := A) B
  have := Algebra.IsLinearlySplit.isIntegrallyClosed (R := A) B
  have := (faithfulSMul_iff_algebraMap_injective A B).mpr
    (Algebra.IsLinearlySplit.algebraMap_injective A B)
  Algebra.IsLinearlySplit.isCohenMacaulay B

/-- **Hochster–Eagon descent over a normal domain base.** -/
theorem Algebra.IsLinearlySplit.isCohenMacaulay_of_isIntegrallyClosed_left
    {A : Type u} (B : Type v) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [Algebra A B] [Module.IsTorsionFree A B] [Algebra.IsIntegral A B]
    [Algebra.IsLinearlySplit A B] [TauCeti.Ring.IsCohenMacaulay B] :
    TauCeti.Ring.IsCohenMacaulay A :=
  Algebra.IsLinearlySplit.isCohenMacaulay B

/-- **Hochster–Eagon theorem for nonmodular finite-group invariant extensions.** If a finite group
`G` acts on a Cohen–Macaulay ring `B` (allowing zero divisors and disconnected spectra) over an
injective `G`-invariant base `A` with `IsUnit (Nat.card G : B)`, then `A` is Cohen–Macaulay. -/
theorem Algebra.IsInvariant.isCohenMacaulay_of_isUnit_natCard (A : Type u) {B : Type v}
    (G : Type w) [CommRing A] [CommRing B] [Algebra A B] [Group G] [Finite G]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G] [FaithfulSMul A B]
    [TauCeti.Ring.IsCohenMacaulay B] (hG : IsUnit (Nat.card G : B)) :
    TauCeti.Ring.IsCohenMacaulay A := by
  have : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  have : Algebra.IsLinearlySplit A B := Algebra.IsInvariant.isLinearlySplit_of_isUnit_natCard A G hG
  have : Algebra.HasGoingDown A B := Algebra.IsInvariant.hasGoingDown G
  exact Algebra.IsLinearlySplit.isCohenMacaulay B

/-- **Cohen–Macaulayness of nonmodular fixed subrings.** If a finite group `G` acts on a
Cohen–Macaulay ring `B` with `IsUnit (Nat.card G : B)`, `FixedPoints.subring B G` is
Cohen–Macaulay. -/
theorem FixedPoints.isCohenMacaulay_subring {B : Type u} (G : Type v)
    [CommRing B] [Group G] [Finite G] [MulSemiringAction G B]
    [TauCeti.Ring.IsCohenMacaulay B] (hG : IsUnit (Nat.card G : B)) :
    TauCeti.Ring.IsCohenMacaulay (FixedPoints.subring B G) :=
  Algebra.IsInvariant.isCohenMacaulay_of_isUnit_natCard (FixedPoints.subring B G) G hG

/-- **Cohen–Macaulayness of nonmodular fixed subalgebras.** If a finite group `G` acts by
`R`-algebra automorphisms on a Cohen–Macaulay `R`-algebra `B` with `IsUnit (Nat.card G : B)`,
`FixedPoints.subalgebra R B G` is Cohen–Macaulay. -/
theorem FixedPoints.isCohenMacaulay_subalgebra (R : Type u) {B : Type v} (G : Type w)
    [CommRing R] [CommRing B] [Algebra R B] [Group G] [Finite G]
    [MulSemiringAction G B] [SMulCommClass G R B]
    [TauCeti.Ring.IsCohenMacaulay B] (hG : IsUnit (Nat.card G : B)) :
    TauCeti.Ring.IsCohenMacaulay (FixedPoints.subalgebra R B G) := by
  have : TauCeti.Ring.IsCohenMacaulay (FixedPoints.subring B G) :=
    FixedPoints.isCohenMacaulay_subring G hG
  let e : FixedPoints.subring B G ≃+* FixedPoints.subalgebra R B G :=
    { toFun := fun x ↦ ⟨x.val, FixedPoints.mem_subalgebra.mpr x.property⟩
      invFun := fun x ↦ ⟨x.val, FixedPoints.mem_subalgebra.mp x.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  exact e.isCohenMacaulay

/-- **Nonmodular polynomial invariant subalgebras over regular rings are Cohen–Macaulay.** -/
theorem MvPolynomial.isCohenMacaulay_fixedPoints_subalgebra (R : Type u) (ι : Type v) (G : Type w)
    [CommRing R] [IsRegularRing R] [Finite ι] [Group G] [Finite G]
    [MulSemiringAction G (MvPolynomial ι R)] [SMulCommClass G R (MvPolynomial ι R)]
    (hG : IsUnit (Nat.card G : R)) :
    TauCeti.Ring.IsCohenMacaulay (FixedPoints.subalgebra R (MvPolynomial ι R) G) :=
  FixedPoints.isCohenMacaulay_subalgebra R G
    (by simpa only [map_natCast] using hG.map (algebraMap R (MvPolynomial ι R)))

end HochsterEagonDescent

/-! ### Part 3: Variable-negation action on `MvPolynomial` and the singular quadric cone -/

namespace MvPolynomial

section NegVarsAction

variable (σ R : Type*) [CommRing R]

/-- Involutive `R`-algebra automorphism of `MvPolynomial σ R` negating every variable. -/
noncomputable def negVarsAlgEquiv : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ -X i) (aeval fun i ↦ -X i) (by ext; simp) (by ext; simp)

/-- Explicit unfolding of `MvPolynomial.negVarsAlgEquiv`. -/
theorem negVarsAlgEquiv_def : negVarsAlgEquiv σ R =
    AlgEquiv.ofAlgHom (aeval fun i ↦ -X i) (aeval fun i ↦ -X i) (by ext; simp) (by ext; simp) :=
  rfl

/-- Evaluation of `MvPolynomial.negVarsAlgEquiv σ R` via `MvPolynomial.aeval (fun i ↦ -X i)`. -/
@[simp, grind =]
theorem negVarsAlgEquiv_apply (f : MvPolynomial σ R) :
    negVarsAlgEquiv σ R f = aeval (fun i ↦ -X i) f := rfl

/-- Evaluation of `(MvPolynomial.negVarsAlgEquiv σ R).symm` via `MvPolynomial.aeval (fun i ↦ -X i)`.
-/
@[simp, grind =]
theorem negVarsAlgEquiv_symm_apply (f : MvPolynomial σ R) :
    (negVarsAlgEquiv σ R).symm f = aeval (fun i ↦ -X i) f := rfl

/-- `MvPolynomial.negVarsAlgEquiv σ R` negates each coordinate variable `X i`. -/
theorem negVarsAlgEquiv_X (i : σ) : negVarsAlgEquiv σ R (X i) = -X i := aeval_X (fun j ↦ -X j) i

/-- `MvPolynomial.negVarsAlgEquiv σ R` fixes constant polynomials `C r`. -/
theorem negVarsAlgEquiv_C (r : R) : negVarsAlgEquiv σ R (C r) = C r := aeval_C (fun j ↦ -X j) r

/-- Under `negVarsAlgEquiv`, each monomial `monomial d c` scales by `(-1) ^ d.degree`. -/
theorem negVarsAlgEquiv_monomial (d : σ →₀ ℕ) (c : R) :
    negVarsAlgEquiv σ R (monomial d c) = (-1 : R) ^ d.degree • monomial d c := by
  rw [negVarsAlgEquiv_apply, aeval_monomial, algebraMap_eq]
  have hprod : (d.prod fun i e ↦ (-X i : MvPolynomial σ R) ^ e) =
      C ((-1 : R) ^ d.degree) * (d.prod fun i e ↦ X i ^ e) := by
    have h1 : (d.prod fun i e ↦ (-X i : MvPolynomial σ R) ^ e) =
        (d.prod fun i e ↦ C ((-1 : R) ^ e) * X i ^ e) :=
      Finsupp.prod_congr fun i _ ↦ by rw [show (-X i : MvPolynomial σ R) = C (-1) * X i by simp,
        mul_pow, ← C_pow]
    rw [h1, Finsupp.prod_mul, ← map_finsuppProd, Finsupp.degree_apply, Finsupp.prod,
      Finset.prod_pow_eq_pow_sum]
  rw [hprod, smul_monomial, smul_eq_mul, monomial_eq, ← mul_assoc, ← C_mul, mul_comm c]

/-- Coefficient formula `(negVarsAlgEquiv σ R f).coeff d = (-1) ^ d.degree * f.coeff d`. -/
theorem coeff_negVarsAlgEquiv (f : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (negVarsAlgEquiv σ R f).coeff d = (-1 : R) ^ d.degree * f.coeff d := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum, coeff_sum]
  have hterm (e : σ →₀ ℕ) :
      (negVarsAlgEquiv σ R (monomial e (f.coeff e))).coeff d =
        if e = d then (-1 : R) ^ d.degree * f.coeff d else 0 := by
    rw [negVarsAlgEquiv_monomial, smul_monomial, coeff_monomial, smul_eq_mul]
    by_cases hed : e = d
    · subst hed; simp
    · rw [ite_eq_right (Ne.symm hed), ite_eq_right hed]
  simp_rw [hterm]
  by_cases hd : d ∈ f.support
  · rw [Finset.sum_ite_eq' f.support d]; simp [hd]
  · rw [Finset.sum_eq_zero]
    · rw [notMem_support_iff.mp hd, mul_zero]
    · intro e he; simp [show e ≠ d from fun h ↦ hd (h ▸ he)]

private lemma negVarsAlgEquiv_sq :
    ((negVarsAlgEquiv σ R).toRingEquiv : RingAut (MvPolynomial σ R)) ^ 2 = 1 :=
  sq ((negVarsAlgEquiv σ R).toRingEquiv : RingAut (MvPolynomial σ R)) ▸
    RingEquiv.ext fun f ↦ (negVarsAlgEquiv σ R).left_inv f

/-- Group homomorphism `Multiplicative (ZMod 2) →* RingAut (MvPolynomial σ R)` sending the
generator to simultaneous variable negation `X i ↦ -X i`. -/
noncomputable def zmodTwoNegVarsHom :
    Multiplicative (ZMod 2) →* RingAut (MvPolynomial σ R) where
  toFun g := ((negVarsAlgEquiv σ R).toRingEquiv : RingAut (MvPolynomial σ R)) ^ g.toAdd.val
  map_one' := by simp
  map_mul' g₁ g₂ := by
    change ((negVarsAlgEquiv σ R).toRingEquiv : RingAut (MvPolynomial σ R)) ^
        (g₁.toAdd + g₂.toAdd).val =
      ((negVarsAlgEquiv σ R).toRingEquiv : RingAut (MvPolynomial σ R)) ^ g₁.toAdd.val *
        ((negVarsAlgEquiv σ R).toRingEquiv : RingAut (MvPolynomial σ R)) ^ g₂.toAdd.val
    rw [← pow_add, ZMod.val_add]
    have hmod := Nat.div_add_mod (g₁.toAdd.val + g₂.toAdd.val) 2
    conv_rhs => rw [← hmod, pow_add, pow_mul, negVarsAlgEquiv_sq, one_pow, one_mul]

/-- Explicit unfolding of `MvPolynomial.zmodTwoNegVarsHom`. -/
theorem zmodTwoNegVarsHom_def (g : Multiplicative (ZMod 2)) : zmodTwoNegVarsHom σ R g =
    ((negVarsAlgEquiv σ R).toRingEquiv : RingAut (MvPolynomial σ R)) ^ g.toAdd.val := rfl

/-- `MvPolynomial.zmodTwoNegVarsHom σ R` sends `Multiplicative.ofAdd 0` to `1`. -/
theorem zmodTwoNegVarsHom_ofAdd_zero :
    zmodTwoNegVarsHom σ R (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := by simp [zmodTwoNegVarsHom_def]

/-- `MvPolynomial.zmodTwoNegVarsHom σ R` sends `Multiplicative.ofAdd 1` to
`(negVarsAlgEquiv σ R).toRingEquiv`. -/
@[simp, grind =]
theorem zmodTwoNegVarsHom_ofAdd_one :
    zmodTwoNegVarsHom σ R (Multiplicative.ofAdd (1 : ZMod 2)) =
      (negVarsAlgEquiv σ R).toRingEquiv := by
  change ((negVarsAlgEquiv σ R).toRingEquiv : RingAut (MvPolynomial σ R)) ^ (1 : ZMod 2).val = _
  exact pow_one _

/-- Multiplicative semiring action of `Multiplicative (ZMod 2)` on `MvPolynomial σ R` negating all
variables via `zmodTwoNegVarsHom`. -/
@[instance_reducible]
noncomputable def negVarsMulSemiringAction :
    MulSemiringAction (Multiplicative (ZMod 2)) (MvPolynomial σ R) :=
  MulSemiringAction.compHom _ (zmodTwoNegVarsHom σ R)

/-- Scalar commutation of `negVarsMulSemiringAction` with `R`-scalars on `MvPolynomial σ R`. -/
theorem negVars_smulCommClass :
    let _ := negVarsMulSemiringAction σ R
    SMulCommClass (Multiplicative (ZMod 2)) R (MvPolynomial σ R) := by
  let _ := negVarsMulSemiringAction σ R
  refine ⟨fun g r f ↦ ?_⟩
  change (((negVarsAlgEquiv σ R).toRingEquiv : RingAut (MvPolynomial σ R)) ^ g.toAdd.val) (r • f) =
    r • (((negVarsAlgEquiv σ R).toRingEquiv : RingAut (MvPolynomial σ R)) ^ g.toAdd.val) f
  have hlt : g.toAdd.val < 2 := g.toAdd.val_lt
  interval_cases g.toAdd.val
  · simp
  · rw [pow_one]; exact map_smul (negVarsAlgEquiv σ R) r f

end NegVarsAction

end MvPolynomial

namespace Ring

section QuadricCone

/-- Variable-negation `Multiplicative (ZMod 2)` action on `MvPolynomial (Fin 2) ℚ`. -/
noncomputable local instance instNegVarsBivariateRat :
    MulSemiringAction (Multiplicative (ZMod 2)) (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.negVarsMulSemiringAction (Fin 2) ℚ

/-- Scalar commutation of `Multiplicative (ZMod 2)` and `ℚ` on `MvPolynomial (Fin 2) ℚ`. -/
local instance instSMulCommNegVarsBivariateRat :
    SMulCommClass (Multiplicative (ZMod 2)) ℚ (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.negVars_smulCommClass (Fin 2) ℚ

private lemma isUnit_card_zmodTwo_mvPolynomial :
    IsUnit (Nat.card (Multiplicative (ZMod 2)) : MvPolynomial (Fin 2) ℚ) := by
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hcard, ← map_natCast (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) 2]
  exact (isUnit_iff_ne_zero.mpr (by norm_num : ((2 : ℕ) : ℚ) ≠ 0)).map _

/-- **The singular quadric cone invariant subalgebra `ℚ[X_0, X_1]^{±1}`.** Defined as the fixed
`ℚ`-subalgebra of `MvPolynomial (Fin 2) ℚ` under `(X 0, X 1) ↦ (-X 0, -X 1)`. -/
noncomputable def quadricConeSubalgebra : Subalgebra ℚ (MvPolynomial (Fin 2) ℚ) :=
  FixedPoints.subalgebra ℚ (MvPolynomial (Fin 2) ℚ) (Multiplicative (ZMod 2))

/-- Explicit unfolding of `Ring.quadricConeSubalgebra`. -/
theorem quadricConeSubalgebra_def : quadricConeSubalgebra =
    FixedPoints.subalgebra ℚ (MvPolynomial (Fin 2) ℚ) (Multiplicative (ZMod 2)) := rfl

/-- Scalar commutation of `Multiplicative (ZMod 2)` with `quadricConeSubalgebra`. -/
local instance instSMulCommQuadricConeSubalgebra :
    SMulCommClass (Multiplicative (ZMod 2)) quadricConeSubalgebra (MvPolynomial (Fin 2) ℚ) :=
  FixedPoints.instSMulCommClassSubalgebra

/-- Invariant-extension instance for `quadricConeSubalgebra ↪ MvPolynomial (Fin 2) ℚ`. -/
local instance instIsInvariantQuadricConeSubalgebra :
    Algebra.IsInvariant quadricConeSubalgebra (MvPolynomial (Fin 2) ℚ) (Multiplicative (ZMod 2)) :=
  inferInstanceAs <| Algebra.IsInvariant
    (FixedPoints.subalgebra ℚ (MvPolynomial (Fin 2) ℚ) (Multiplicative (ZMod 2)))
    (MvPolynomial (Fin 2) ℚ) (Multiplicative (ZMod 2))

/-- Membership in `quadricConeSubalgebra` is equivalent to invariance under `negVarsAlgEquiv`. -/
@[simp, grind =]
theorem mem_quadricConeSubalgebra_iff {f : MvPolynomial (Fin 2) ℚ} :
    f ∈ quadricConeSubalgebra ↔ MvPolynomial.negVarsAlgEquiv (Fin 2) ℚ f = f := by
  rw [quadricConeSubalgebra_def, FixedPoints.mem_subalgebra]
  refine ⟨fun h ↦ ?_, fun h g ↦ ?_⟩
  · have h1 := h (Multiplicative.ofAdd (1 : ZMod 2))
    change zmodTwoNegVarsHom (Fin 2) ℚ (Multiplicative.ofAdd (1 : ZMod 2)) f = f at h1
    rwa [zmodTwoNegVarsHom_ofAdd_one] at h1
  · change (((negVarsAlgEquiv (Fin 2) ℚ).toRingEquiv :
        RingAut (MvPolynomial (Fin 2) ℚ)) ^ g.toAdd.val) f = f
    have hlt : g.toAdd.val < 2 := g.toAdd.val_lt
    interval_cases g.toAdd.val <;> [simp; (rw [pow_one]; exact h)]

/-- A bivariate polynomial over `ℚ` belongs to `quadricConeSubalgebra` if and only if all of its
odd-degree coefficients vanish. -/
theorem mem_quadricConeSubalgebra_iff_coeff_odd {f : MvPolynomial (Fin 2) ℚ} :
    f ∈ quadricConeSubalgebra ↔ ∀ d : Fin 2 →₀ ℕ, Odd d.degree → f.coeff d = 0 := by
  rw [mem_quadricConeSubalgebra_iff]
  refine ⟨fun hf d hd ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff d) hf
    rw [coeff_negVarsAlgEquiv, hd.neg_one_pow] at hc; linarith
  · ext d; rw [coeff_negVarsAlgEquiv]
    rcases Nat.even_or_odd d.degree with hev | hodd
    · rw [hev.neg_one_pow, one_mul]
    · rw [h d hodd, mul_zero]

private lemma monomial_eq_fin_two (d : Fin 2 →₀ ℕ) (c : ℚ) :
    (monomial d c : MvPolynomial (Fin 2) ℚ) = C c * (X 0 ^ d 0 * X 1 ^ d 1) := by
  rw [monomial_eq, Finsupp.prod_fintype d (fun i e ↦ (X i : MvPolynomial (Fin 2) ℚ) ^ e)
      (fun i ↦ pow_zero (X i)), Fin.prod_univ_two]

/-- The three quadratic monomial generators `(u, v, w) = (X_0^2, X_0 X_1, X_1^2)` inside
`quadricConeSubalgebra`. -/
noncomputable def quadricConeGen : Fin 3 → quadricConeSubalgebra
  | 0 => ⟨X 0 ^ 2, by simp [mem_quadricConeSubalgebra_iff, negVarsAlgEquiv_apply]⟩
  | 1 => ⟨X 0 * X 1, by simp [mem_quadricConeSubalgebra_iff, negVarsAlgEquiv_apply]⟩
  | 2 => ⟨X 1 ^ 2, by simp [mem_quadricConeSubalgebra_iff, negVarsAlgEquiv_apply]⟩

/-- Underlying polynomial of the `0`-th generator `quadricConeGen 0 = X 0 ^ 2`. -/
@[simp, grind =]
theorem coe_quadricConeGen_zero : (quadricConeGen 0 : MvPolynomial (Fin 2) ℚ) = X 0 ^ 2 := rfl

/-- Underlying polynomial of the `1`-st generator `quadricConeGen 1 = X 0 * X 1`. -/
@[simp, grind =]
theorem coe_quadricConeGen_one : (quadricConeGen 1 : MvPolynomial (Fin 2) ℚ) = X 0 * X 1 := rfl

/-- Underlying polynomial of the `2`-nd generator `quadricConeGen 2 = X 1 ^ 2`. -/
@[simp, grind =]
theorem coe_quadricConeGen_two : (quadricConeGen 2 : MvPolynomial (Fin 2) ℚ) = X 1 ^ 2 := rfl

/-- `quadricConeSubalgebra` is an integral domain. -/
scoped instance instIsDomainQuadricConeSubalgebra : IsDomain quadricConeSubalgebra :=
  Algebra.IsInvariant.isDomain quadricConeSubalgebra (MvPolynomial (Fin 2) ℚ)

/-- `quadricConeSubalgebra` is a Noetherian ring. -/
scoped instance instIsNoetherianRingQuadricConeSubalgebra :
    IsNoetherianRing quadricConeSubalgebra :=
  FixedPoints.isNoetherianRing_subalgebra ℚ (Multiplicative (ZMod 2))
    isUnit_card_zmodTwo_mvPolynomial

/-- `quadricConeSubalgebra` is integrally closed. -/
scoped instance instIsIntegrallyClosedQuadricConeSubalgebra :
    IsIntegrallyClosed quadricConeSubalgebra :=
  FixedPoints.instIsIntegrallyClosedSubalgebra

/-- **The singular quadric cone is Cohen–Macaulay** (`FixedPoints.isCohenMacaulay_subalgebra`). -/
scoped instance instIsCohenMacaulayQuadricConeSubalgebra :
    TauCeti.Ring.IsCohenMacaulay quadricConeSubalgebra :=
  FixedPoints.isCohenMacaulay_subalgebra ℚ (Multiplicative (ZMod 2))
    isUnit_card_zmodTwo_mvPolynomial

/-- `quadricConeSubalgebra` has Krull dimension `2`. -/
@[simp]
theorem ringKrullDim_quadricConeSubalgebra : ringKrullDim quadricConeSubalgebra = 2 := by
  rw [quadricConeSubalgebra_def, FixedPoints.ringKrullDim_subalgebra,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

/-! ### Part 4: Homogeneous maximal ideal, 3D cotangent space, and non-regularity -/

/-- The homogeneous origin maximal ideal `𝔪_A := A ∩ (X_0, X_1) B` of `quadricConeSubalgebra`,
defined as the contraction of `ker(constantCoeff : ℚ[X_0, X_1] →+* ℚ)`. -/
noncomputable def quadricConeOriginIdeal : Ideal quadricConeSubalgebra :=
  (RingHom.ker (constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ)).under quadricConeSubalgebra

/-- Explicit unfolding of `Ring.quadricConeOriginIdeal`. -/
theorem quadricConeOriginIdeal_def : quadricConeOriginIdeal =
    (RingHom.ker (constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ)).under quadricConeSubalgebra := rfl

/-- Membership in `Ring.quadricConeOriginIdeal` is equivalent to vanishing constant term. -/
@[simp, grind =]
theorem mem_quadricConeOriginIdeal_iff {x : quadricConeSubalgebra} :
    x ∈ quadricConeOriginIdeal ↔ constantCoeff (x : MvPolynomial (Fin 2) ℚ) = 0 := Iff.rfl

/-- `quadricConeOriginIdeal` is a maximal ideal of `quadricConeSubalgebra`. -/
scoped instance instIsMaximalQuadricConeOriginIdeal : quadricConeOriginIdeal.IsMaximal :=
  have := Algebra.IsInvariant.isIntegral quadricConeSubalgebra (MvPolynomial (Fin 2) ℚ)
    (Multiplicative (ZMod 2))
  have := RingHom.ker_isMaximal_of_surjective (constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ)
    (fun q ↦ ⟨C q, constantCoeff_C _ q⟩)
  Ideal.isMaximal_under_of_isIntegral_of_isMaximal _

/-- `quadricConeOriginIdeal` has height `2`. -/
@[simp]
theorem height_quadricConeOriginIdeal : quadricConeOriginIdeal.height = 2 := by
  have hker : RingHom.ker (constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ) =
      (IsLocalRing.maximalIdeal ℚ).comap (constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ) := by
    rw [IsLocalRing.maximalIdeal_eq_bot]; rfl
  rw [quadricConeOriginIdeal_def,
    ← Algebra.IsInvariant.ideal_height_eq_height_under (Multiplicative (ZMod 2)),
    hker, Ideal.height_comap_mvPolynomial_constantCoeff]
  simp [IsLocalRing.maximalIdeal_eq_bot]

/-- The vertex local ring `Localization.AtPrime quadricConeOriginIdeal` has Krull dimension `2`. -/
@[simp]
theorem ringKrullDim_localization_quadricConeOriginIdeal :
    ringKrullDim (Localization.AtPrime quadricConeOriginIdeal) = 2 := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height quadricConeOriginIdeal
      (Localization.AtPrime quadricConeOriginIdeal), height_quadricConeOriginIdeal]; rfl

/-- `Localization.AtPrime quadricConeOriginIdeal` is Cohen–Macaulay over itself. -/
theorem isCohenMacaulay_localization_quadricConeOriginIdeal :
    Module.IsCohenMacaulay (Localization.AtPrime quadricConeOriginIdeal)
      (Localization.AtPrime quadricConeOriginIdeal) :=
  TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization quadricConeOriginIdeal

private lemma coeff_eq_zero_of_mem_originIdeal_of_lt_two {x : quadricConeSubalgebra}
    (hx : x ∈ quadricConeOriginIdeal) {d : Fin 2 →₀ ℕ} (hd : d.degree < 2) :
    (x : MvPolynomial (Fin 2) ℚ).coeff d = 0 := by
  rcases (by omega : d.degree = 0 ∨ d.degree = 1) with h0 | h1
  · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp h0
    exact mem_quadricConeOriginIdeal_iff.mp hx
  · exact mem_quadricConeSubalgebra_iff_coeff_odd.mp x.property d (h1 ▸ odd_one)

/-- Every element of `quadricConeOriginIdeal ^ 2` vanishes in all multi-degrees `< 4`. -/
theorem coeff_eq_zero_of_mem_quadricConeOriginIdeal_sq {x : quadricConeSubalgebra}
    (hx : x ∈ quadricConeOriginIdeal ^ 2) {d : Fin 2 →₀ ℕ} (hd : d.degree < 4) :
    (x : MvPolynomial (Fin 2) ℚ).coeff d = 0 := by
  rw [sq, ← Ideal.smul_eq_mul] at hx
  refine Submodule.smul_induction_on hx (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ ?_)
  · classical
    change ((a : MvPolynomial (Fin 2) ℚ) * (b : MvPolynomial (Fin 2) ℚ)).coeff d = 0
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum : p.1.degree + p.2.degree = d.degree := by
      rw [← map_add, Finset.mem_antidiagonal.mp hp]
    by_cases h1 : p.1.degree < 2
    · rw [coeff_eq_zero_of_mem_originIdeal_of_lt_two ha h1, zero_mul]
    · rw [coeff_eq_zero_of_mem_originIdeal_of_lt_two hb (by omega), mul_zero]
  · change (lcoeff ℚ d) ((u : MvPolynomial (Fin 2) ℚ) + (v : MvPolynomial (Fin 2) ℚ)) = 0
    rw [map_add, lcoeff_apply, lcoeff_apply, hu, hv, add_zero]

private lemma exists_quadricConeGen_monomial (d : Fin 2 →₀ ℕ) (hev : Even d.degree) (c : ℚ) :
    ∃ y : quadricConeSubalgebra,
      (y : MvPolynomial (Fin 2) ℚ) ∈
        Algebra.adjoin ℚ ({X (0 : Fin 2) ^ 2, X 0 * X 1, X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ)) ∧
      (2 ≤ d.degree → y ∈ Ideal.span (Set.range quadricConeGen)) ∧
      (4 ≤ d.degree → y ∈ quadricConeOriginIdeal ^ 2) ∧
      (y : MvPolynomial (Fin 2) ℚ) = monomial d c := by
  let S : Subalgebra ℚ (MvPolynomial (Fin 2) ℚ) := Algebra.adjoin ℚ {X 0 ^ 2, X 0 * X 1, X 1 ^ 2}
  let J := Ideal.span (Set.range quadricConeGen)
  have hsub : J ≤ quadricConeOriginIdeal := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [mem_quadricConeOriginIdeal_iff]
  have huS : X (0 : Fin 2) ^ 2 ∈ S := Algebra.subset_adjoin (by simp)
  have hvS : X (0 : Fin 2) * X 1 ∈ S := Algebra.subset_adjoin (by simp)
  have hwS : X (1 : Fin 2) ^ 2 ∈ S := Algebra.subset_adjoin (by simp)
  have huJ : quadricConeGen 0 ∈ J := Ideal.subset_span ⟨0, rfl⟩
  have hvJ : quadricConeGen 1 ∈ J := Ideal.subset_span ⟨1, rfl⟩
  have hwJ : quadricConeGen 2 ∈ J := Ideal.subset_span ⟨2, rfl⟩
  have huM : quadricConeGen 0 ∈ quadricConeOriginIdeal := hsub huJ
  have hvM : quadricConeGen 1 ∈ quadricConeOriginIdeal := hsub hvJ
  have hwM : quadricConeGen 2 ∈ quadricConeOriginIdeal := hsub hwJ
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hev ⊢
  rcases Nat.even_or_odd (d 0) with ⟨p, hp⟩ | ⟨p, hp⟩
  · obtain ⟨q, hq⟩ := (Nat.even_add.mp hev).mp ⟨p, hp⟩
    let y : quadricConeSubalgebra :=
      algebraMap ℚ quadricConeSubalgebra c * (quadricConeGen 0 ^ p * quadricConeGen 2 ^ q)
    refine ⟨y, S.mul_mem (S.algebraMap_mem c) (S.mul_mem (S.pow_mem huS p) (S.pow_mem hwS q)),
      fun hd2 ↦ J.mul_mem_left _ ?_, fun hd4 ↦ (quadricConeOriginIdeal ^ 2).mul_mem_left _ ?_, ?_⟩
    · rcases (by omega : 0 < p ∨ 0 < q) with hp0 | hq0
      · exact J.mul_mem_right _ (J.pow_mem_of_mem huJ p hp0)
      · exact J.mul_mem_left _ (J.pow_mem_of_mem hwJ q hq0)
    · rw [sq]
      by_cases hp2 : 2 ≤ p
      · obtain ⟨r, rfl⟩ : ∃ r, p = 2 + r := ⟨p - 2, by omega⟩
        rw [pow_add, pow_two, mul_assoc, mul_assoc]
        exact Ideal.mul_mem_mul huM (quadricConeOriginIdeal.mul_mem_right _ huM)
      · by_cases hp1 : p = 1
        · obtain ⟨r, rfl⟩ : ∃ r, q = 1 + r := ⟨q - 1, by omega⟩
          rw [hp1, pow_one, pow_add, pow_one, ← mul_assoc]
          exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul huM hwM)
        · obtain ⟨r, rfl⟩ : ∃ r, q = 2 + r := ⟨q - 2, by omega⟩
          rw [show p = 0 by omega, pow_zero, one_mul, pow_add, pow_two, mul_assoc]
          exact Ideal.mul_mem_mul hwM (quadricConeOriginIdeal.mul_mem_right _ hwM)
    · simp only [y, Subalgebra.coe_mul, Subalgebra.coe_pow]
      change C c * ((X 0 ^ 2) ^ p * (X 1 ^ 2) ^ q) = _
      rw [monomial_eq_fin_two, hp, hq]; ring
  · obtain ⟨q, hq⟩ : Odd (d 1) := (Nat.even_or_odd (d 1)).resolve_left fun hb ↦
      (Nat.not_even_iff_odd.mpr (Odd.add_even ⟨p, hp⟩ hb)) hev
    let y : quadricConeSubalgebra :=
      algebraMap ℚ quadricConeSubalgebra c *
        (quadricConeGen 0 ^ p * quadricConeGen 1 * quadricConeGen 2 ^ q)
    refine ⟨y,
      S.mul_mem (S.algebraMap_mem c)
        (S.mul_mem (S.mul_mem (S.pow_mem huS p) hvS) (S.pow_mem hwS q)),
      fun _ ↦ J.mul_mem_left _ (J.mul_mem_right _ (J.mul_mem_left _ hvJ)),
      fun hd4 ↦ (quadricConeOriginIdeal ^ 2).mul_mem_left _ ?_, ?_⟩
    · rw [sq]
      rcases (by omega : 1 ≤ p ∨ 1 ≤ q) with hp1 | hq1
      · obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
        have hmul : quadricConeGen 0 ^ (r + 1) * quadricConeGen 1 * quadricConeGen 2 ^ q =
            quadricConeGen 0 ^ r *
              (quadricConeGen 0 * (quadricConeGen 1 * quadricConeGen 2 ^ q)) := by ring
        exact hmul ▸ Ideal.mul_mem_left _ _
          (Ideal.mul_mem_mul huM (quadricConeOriginIdeal.mul_mem_right _ hvM))
      · obtain ⟨r, rfl⟩ : ∃ r, q = 1 + r := ⟨q - 1, by omega⟩
        have hmul : quadricConeGen 0 ^ p * quadricConeGen 1 * quadricConeGen 2 ^ (1 + r) =
            quadricConeGen 0 ^ p *
              ((quadricConeGen 1 * quadricConeGen 2) * quadricConeGen 2 ^ r) := by ring
        exact hmul ▸ Ideal.mul_mem_left _ _
          (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hvM hwM))
    · simp only [y, Subalgebra.coe_mul, Subalgebra.coe_pow]
      change C c * ((X 0 ^ 2) ^ p * (X 0 * X 1) * (X 1 ^ 2) ^ q) = _
      rw [monomial_eq_fin_two, hp, hq]; ring

/-- **Quadratic monomial presentation of `ℚ[X_0, X_1]^{±1}`.** The invariant subalgebra
`quadricConeSubalgebra` is generated over `ℚ` by `u = X 0 ^ 2`, `v = X 0 * X 1`, and
`w = X 1 ^ 2`. -/
theorem quadricConeSubalgebra_eq_adjoin :
    quadricConeSubalgebra =
      Algebra.adjoin ℚ ({X (0 : Fin 2) ^ 2, X 0 * X 1, X 1 ^ 2} :
        Set (MvPolynomial (Fin 2) ℚ)) := by
  refine le_antisymm (fun f hf ↦ ?_) (Algebra.adjoin_le fun p hp ↦ ?_)
  · rw [f.as_sum]
    refine Subalgebra.sum_mem _ fun d _ ↦ ?_
    rcases Nat.even_or_odd d.degree with hev | hod
    · obtain ⟨y, hyS, -, -, hy_eq⟩ := exists_quadricConeGen_monomial d hev (f.coeff d)
      exact hy_eq ▸ hyS
    · rw [mem_quadricConeSubalgebra_iff_coeff_odd.mp hf d hod, monomial_zero]
      exact zero_mem _
  · rcases hp with rfl | rfl | rfl <;> simp [mem_quadricConeSubalgebra_iff, negVarsAlgEquiv_apply]

private lemma mem_ideal_of_forall_monomial (I : Ideal quadricConeSubalgebra)
    (x : quadricConeSubalgebra)
    (h : ∀ d : Fin 2 →₀ ℕ, ∃ y ∈ I,
      (y : MvPolynomial (Fin 2) ℚ) = monomial d ((x : MvPolynomial (Fin 2) ℚ).coeff d)) :
    x ∈ I := by
  choose y hyI hy_eq using h
  have hx_eq : x = ∑ d ∈ (x : MvPolynomial (Fin 2) ℚ).support, y d := by
    apply Subtype.ext
    change (x : MvPolynomial (Fin 2) ℚ) =
      quadricConeSubalgebra.val (∑ d ∈ (x : MvPolynomial (Fin 2) ℚ).support, y d)
    rw [map_sum]; conv_lhs => rw [(x : MvPolynomial (Fin 2) ℚ).as_sum]
    exact Finset.sum_congr rfl fun d _ ↦ (hy_eq d).symm
  exact hx_eq ▸ I.sum_mem fun d _ ↦ hyI d

/-- `quadricConeOriginIdeal` is generated by `u, v, w`. -/
theorem quadricConeOriginIdeal_eq_span :
    quadricConeOriginIdeal = Ideal.span (Set.range quadricConeGen) := by
  refine le_antisymm (fun x hx ↦ mem_ideal_of_forall_monomial _ x fun d ↦ ?_)
    (by rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
        fin_cases i <;> simp [mem_quadricConeOriginIdeal_iff])
  by_cases hd2 : d.degree < 2
  · rw [coeff_eq_zero_of_mem_originIdeal_of_lt_two hx hd2, monomial_zero]
    exact ⟨0, zero_mem _, rfl⟩
  · rcases Nat.even_or_odd d.degree with hev | hod
    · obtain ⟨y, -, hyJ, -, hy_eq⟩ :=
        exists_quadricConeGen_monomial d hev ((x : MvPolynomial (Fin 2) ℚ).coeff d)
      exact ⟨y, hyJ (not_lt.mp hd2), hy_eq⟩
    · rw [mem_quadricConeSubalgebra_iff_coeff_odd.mp x.property d hod, monomial_zero]
      exact ⟨0, zero_mem _, rfl⟩

/-- Multi-index exponents `(2, 0)`, `(1, 1)`, `(0, 2)` of the quadratic cone generators. -/
noncomputable def quadricConeExp : Fin 3 → (Fin 2 →₀ ℕ)
  | 0 => Finsupp.single 0 2
  | 1 => Finsupp.single 0 1 + Finsupp.single 1 1
  | 2 => Finsupp.single 1 2

/-- Exponent `(2, 0)` of the `0`-th quadratic cone generator `X 0 ^ 2`. -/
theorem quadricConeExp_zero : quadricConeExp 0 = Finsupp.single 0 2 := rfl

/-- Exponent `(1, 1)` of the `1`-st quadratic cone generator `X 0 * X 1`. -/
theorem quadricConeExp_one : quadricConeExp 1 = Finsupp.single 0 1 + Finsupp.single 1 1 := rfl

/-- Exponent `(0, 2)` of the `2`-nd quadratic cone generator `X 1 ^ 2`. -/
theorem quadricConeExp_two : quadricConeExp 2 = Finsupp.single 1 2 := rfl

private lemma quadricConeExp_degree (i : Fin 3) : (quadricConeExp i).degree = 2 := by
  fin_cases i <;> simp [quadricConeExp, Finsupp.degree_single]

private lemma coeff_quadricConeGen (i j : Fin 3) :
    (quadricConeGen i : MvPolynomial (Fin 2) ℚ).coeff (quadricConeExp j) =
      if i = j then 1 else 0 := by
  have hu : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ) = monomial (quadricConeExp 0) 1 := by
    rw [X_pow_eq_monomial, quadricConeExp]
  have hv : (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℚ) = monomial (quadricConeExp 1) 1 := by
    rw [X, X, monomial_mul_monomial, one_mul, quadricConeExp]
  have hw : (X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ) = monomial (quadricConeExp 2) 1 := by
    rw [X_pow_eq_monomial, quadricConeExp]
  have h01 : quadricConeExp 0 ≠ quadricConeExp 1 := fun h ↦ by
    have h0 := congrArg (· 0) h; simp [quadricConeExp] at h0
  have h02 : quadricConeExp 0 ≠ quadricConeExp 2 := fun h ↦ by
    have h0 := congrArg (· 0) h; simp [quadricConeExp] at h0
  have h12 : quadricConeExp 1 ≠ quadricConeExp 2 := fun h ↦ by
    have h0 := congrArg (· 0) h; simp [quadricConeExp] at h0
  fin_cases i <;> fin_cases j <;>
    simp [hu, hv, hw, coeff_monomial, h01, h01.symm, h02, h02.symm, h12, h12.symm]

/-- Bundled elements `u, v, w` inside `quadricConeOriginIdeal`. -/
noncomputable def quadricConeOriginGen (i : Fin 3) : quadricConeOriginIdeal :=
  ⟨quadricConeGen i, quadricConeOriginIdeal_eq_span ▸ Ideal.subset_span ⟨i, rfl⟩⟩

/-- Underlying element of `quadricConeOriginGen i` in `quadricConeSubalgebra`. -/
@[simp, grind =] theorem coe_quadricConeOriginGen (i : Fin 3) :
    (quadricConeOriginGen i : quadricConeSubalgebra) = quadricConeGen i := rfl

/-- Quadratic coefficient functional `𝔪_A / 𝔪_A^2 →ₗ[ℚ] (Fin 3 → ℚ)` extracting
`(coeff_{X_0^2}, coeff_{X_0 X_1}, coeff_{X_1^2})`. -/
noncomputable def quadricConeCotangentCoord :
    quadricConeOriginIdeal.Cotangent →ₗ[ℚ] (Fin 3 → ℚ) :=
  Ideal.Cotangent.lift
    ((LinearMap.pi fun j : Fin 3 ↦ lcoeff ℚ (quadricConeExp j)).comp
      (quadricConeSubalgebra.val.toLinearMap.comp
        (quadricConeOriginIdeal.subtype.restrictScalars ℚ)))
    fun x y ↦ funext fun j ↦
      coeff_eq_zero_of_mem_quadricConeOriginIdeal_sq
        (sq quadricConeOriginIdeal ▸ Ideal.mul_mem_mul x.property y.property)
        (by rw [quadricConeExp_degree]; omega)

/-- Evaluation of `quadricConeCotangentCoord` on a cotangent class `toCotangent x`. -/
@[simp, grind =]
theorem quadricConeCotangentCoord_toCotangent (x : quadricConeOriginIdeal) (j : Fin 3) :
    quadricConeCotangentCoord (quadricConeOriginIdeal.toCotangent x) j =
      (x.val : MvPolynomial (Fin 2) ℚ).coeff (quadricConeExp j) := rfl

/-- Explicit `ℚ`-linear section `(Fin 3 → ℚ) →ₗ[ℚ] 𝔪_A / 𝔪_A^2` sending `c` to
`∑ i, c i • [quadricConeOriginGen i]`. -/
noncomputable def quadricConeCotangentInv :
    (Fin 3 → ℚ) →ₗ[ℚ] quadricConeOriginIdeal.Cotangent where
  toFun c := ∑ i : Fin 3, c i • quadricConeOriginIdeal.toCotangent (quadricConeOriginGen i)
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_smul]

/-- Evaluation of `quadricConeCotangentInv` at `c : Fin 3 → ℚ`. -/
theorem quadricConeCotangentInv_apply (c : Fin 3 → ℚ) : quadricConeCotangentInv c =
    ∑ i : Fin 3, c i • quadricConeOriginIdeal.toCotangent (quadricConeOriginGen i) := rfl

/-- `quadricConeCotangentInv` is a left inverse to `quadricConeCotangentCoord`. -/
theorem quadricConeCotangentInv_comp_coord (z : quadricConeOriginIdeal.Cotangent) :
    quadricConeCotangentInv (quadricConeCotangentCoord z) = z := by
  obtain ⟨x, rfl⟩ := quadricConeOriginIdeal.toCotangent_surjective z
  rw [quadricConeCotangentInv_apply]
  have hsmul : ∑ i : Fin 3, quadricConeCotangentCoord (quadricConeOriginIdeal.toCotangent x) i •
        quadricConeOriginIdeal.toCotangent (quadricConeOriginGen i) =
      quadricConeOriginIdeal.toCotangent
        (∑ i : Fin 3, algebraMap ℚ quadricConeSubalgebra
          ((x.val : MvPolynomial (Fin 2) ℚ).coeff
              (quadricConeExp i)) • quadricConeOriginGen i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [quadricConeCotangentCoord_toCotangent, map_smul,
      ← IsScalarTower.algebraMap_smul quadricConeSubalgebra]
  rw [hsmul, Ideal.toCotangent_eq]
  let diff : quadricConeSubalgebra :=
    (∑ i : Fin 3, algebraMap ℚ quadricConeSubalgebra
      ((x.val : MvPolynomial (Fin 2) ℚ).coeff (quadricConeExp i)) *
      (quadricConeOriginGen i : quadricConeSubalgebra)) - x.val
  change diff ∈ quadricConeOriginIdeal ^ 2
  have hdiff_deg2 (j : Fin 3) : (diff : MvPolynomial (Fin 2) ℚ).coeff (quadricConeExp j) = 0 := by
    change ((∑ i : Fin 3, C ((x.val : MvPolynomial (Fin 2) ℚ).coeff (quadricConeExp i)) *
        (quadricConeGen i : MvPolynomial (Fin 2) ℚ)) -
      (x.val : MvPolynomial (Fin 2) ℚ)).coeff (quadricConeExp j) = 0
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_sum]
    have hsum_j : (∑ i : Fin 3, (C ((x.val : MvPolynomial (Fin 2) ℚ).coeff (quadricConeExp i)) *
        (quadricConeGen i : MvPolynomial (Fin 2) ℚ)).coeff (quadricConeExp j)) =
        (x.val : MvPolynomial (Fin 2) ℚ).coeff (quadricConeExp j) := by
      simp_rw [coeff_C_mul, coeff_quadricConeGen, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ j]; simp
    rw [hsum_j, sub_self]
  have hdiff_lt4 {d : Fin 2 →₀ ℕ} (hd : d.degree < 4) :
      (diff : MvPolynomial (Fin 2) ℚ).coeff d = 0 := by
    have hmem_mA : diff ∈ quadricConeOriginIdeal :=
      quadricConeOriginIdeal.sub_mem (quadricConeOriginIdeal.sum_mem fun i _ ↦
        quadricConeOriginIdeal.mul_mem_left _ (quadricConeOriginGen i).property) x.property
    by_cases hd2 : d.degree < 2
    · exact coeff_eq_zero_of_mem_originIdeal_of_lt_two hmem_mA hd2
    · rcases Nat.even_or_odd d.degree with hev | hod
      · have hdeg2 : d.degree = 2 := by obtain ⟨k, hk⟩ := hev; omega
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg2
        have h0le : d 0 ≤ 2 := by omega
        have heq_exp (j : Fin 3) (h0 : d 0 = quadricConeExp j 0) (h1 : d 1 = quadricConeExp j 1) :
            d = quadricConeExp j := by ext k; fin_cases k <;> assumption
        interval_cases h0_eq : d 0
        · rw [heq_exp 2 (by simp [quadricConeExp]) (by simp [quadricConeExp]; omega), hdiff_deg2 2]
        · rw [heq_exp 1 (by simp [quadricConeExp]) (by simp [quadricConeExp]; omega), hdiff_deg2 1]
        · rw [heq_exp 0 (by simp [quadricConeExp]) (by simp [quadricConeExp]; omega), hdiff_deg2 0]
      · exact mem_quadricConeSubalgebra_iff_coeff_odd.mp diff.property d hod
  refine mem_ideal_of_forall_monomial (quadricConeOriginIdeal ^ 2) diff fun d ↦ ?_
  by_cases hd4 : d.degree < 4
  · rw [hdiff_lt4 hd4, monomial_zero]; exact ⟨0, zero_mem _, rfl⟩
  · rcases Nat.even_or_odd d.degree with hev | hod
    · obtain ⟨w, -, -, hw2, hw_eq⟩ :=
        exists_quadricConeGen_monomial d hev ((diff : MvPolynomial (Fin 2) ℚ).coeff d)
      exact ⟨w, hw2 (not_lt.mp hd4), hw_eq⟩
    · rw [mem_quadricConeSubalgebra_iff_coeff_odd.mp diff.property d hod, monomial_zero]
      exact ⟨0, zero_mem _, rfl⟩

/-- `quadricConeCotangentCoord` is a left inverse to `quadricConeCotangentInv`. -/
theorem quadricConeCotangentCoord_comp_inv (c : Fin 3 → ℚ) :
    quadricConeCotangentCoord (quadricConeCotangentInv c) = c := by
  funext j
  rw [quadricConeCotangentInv_apply, map_sum, Finset.sum_apply]
  have hterm (i : Fin 3) :
      quadricConeCotangentCoord
          (c i • quadricConeOriginIdeal.toCotangent (quadricConeOriginGen i)) j =
        c i * if i = j then 1 else 0 := by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, quadricConeCotangentCoord_toCotangent]
    exact congrArg (c i * ·) (coeff_quadricConeGen i j)
  simp_rw [hterm, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ j]; simp

/-- **Explicit `ℚ`-linear equivalence `𝔪_A / 𝔪_A^2 ≃ₗ[ℚ] (Fin 3 → ℚ)`.** Extracts the quadratic
coefficients `(coeff_{X_0^2}, coeff_{X_0 X_1}, coeff_{X_1^2})` with inverse
`quadricConeCotangentInv`. -/
noncomputable def quadricConeCotangentEquiv :
    quadricConeOriginIdeal.Cotangent ≃ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearEquiv.ofLinearMap quadricConeCotangentCoord quadricConeCotangentInv
    (LinearMap.ext quadricConeCotangentCoord_comp_inv)
    (LinearMap.ext quadricConeCotangentInv_comp_coord)

/-- Underlying linear map of `Ring.quadricConeCotangentEquiv` is `quadricConeCotangentCoord`. -/
theorem quadricConeCotangentEquiv_def :
    (quadricConeCotangentEquiv : _ →ₗ[ℚ] _) = quadricConeCotangentCoord := rfl

/-- Evaluation of `Ring.quadricConeCotangentEquiv` on a cotangent class `toCotangent x`. -/
@[simp, grind =]
theorem quadricConeCotangentEquiv_toCotangent (x : quadricConeOriginIdeal) (j : Fin 3) :
    quadricConeCotangentEquiv (quadricConeOriginIdeal.toCotangent x) j =
      (x.val : MvPolynomial (Fin 2) ℚ).coeff (quadricConeExp j) := rfl

/-- Evaluation of `Ring.quadricConeCotangentEquiv.symm` via `quadricConeCotangentInv`. -/
@[simp, grind =] theorem quadricConeCotangentEquiv_symm_apply (c : Fin 3 → ℚ) :
    quadricConeCotangentEquiv.symm c = quadricConeCotangentInv c := rfl

/-- `Ring.quadricConeCotangentEquiv.symm` sends the `i`-th basis vector to the cotangent class of
`quadricConeOriginGen i`. -/
theorem quadricConeCotangentEquiv_symm_single (i : Fin 3) :
    quadricConeCotangentEquiv.symm (Pi.single (M := fun _ : Fin 3 ↦ ℚ) i 1) =
      quadricConeOriginIdeal.toCotangent (quadricConeOriginGen i) := by
  rw [quadricConeCotangentEquiv_symm_apply, quadricConeCotangentInv_apply,
    Finset.sum_eq_single i (fun k _ hki ↦ by rw [Pi.single_eq_of_ne hki, zero_smul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

/-- **Explicit `ℚ`-linear equivalence on the vertex local cotangent space**, identifying
`IsLocalRing.CotangentSpace (Localization.AtPrime quadricConeOriginIdeal) ≃ₗ[ℚ] (Fin 3 → ℚ)`. -/
noncomputable def quadricConeLocalCotangentEquiv :
    IsLocalRing.CotangentSpace (Localization.AtPrime quadricConeOriginIdeal) ≃ₗ[ℚ] (Fin 3 → ℚ) :=
  ((Ideal.cotangentLocalizationEquiv quadricConeOriginIdeal
      (Localization.AtPrime quadricConeOriginIdeal)).symm.restrictScalars ℚ).trans
    quadricConeCotangentEquiv

/-- Explicit unfolding of `Ring.quadricConeLocalCotangentEquiv`. -/
theorem quadricConeLocalCotangentEquiv_def : quadricConeLocalCotangentEquiv =
    ((Ideal.cotangentLocalizationEquiv quadricConeOriginIdeal
        (Localization.AtPrime quadricConeOriginIdeal)).symm.restrictScalars ℚ).trans
      quadricConeCotangentEquiv := rfl

/-- **The vertex localization of the quadric cone is NOT a regular local ring.** -/
theorem not_isRegularLocalRing_localization_quadricConeOriginIdeal :
    ¬ IsRegularLocalRing (Localization.AtPrime quadricConeOriginIdeal) := by
  intro hreg
  have hfin_eq := (Ideal.isRegularLocalRing_iff_finrank_cotangent quadricConeOriginIdeal
    (Localization.AtPrime quadricConeOriginIdeal)).mp hreg
  rw [ringKrullDim_localization_quadricConeOriginIdeal] at hfin_eq
  have hsurj : Function.Surjective
      (algebraMap ℚ (quadricConeSubalgebra ⧸ quadricConeOriginIdeal)) := fun y ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨constantCoeff (x : MvPolynomial (Fin 2) ℚ), ?_⟩
    rw [IsScalarTower.algebraMap_apply ℚ quadricConeSubalgebra
        (quadricConeSubalgebra ⧸ quadricConeOriginIdeal),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq,
      mem_quadricConeOriginIdeal_iff, Subalgebra.coe_sub, map_sub,
      Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, Subalgebra.coe_one,
      ← Algebra.algebraMap_eq_smul_one, algebraMap_eq, constantCoeff_C, sub_self]
  let _ : Field (quadricConeSubalgebra ⧸ quadricConeOriginIdeal) :=
    Ideal.Quotient.field quadricConeOriginIdeal
  let eK : ℚ ≃+* (quadricConeSubalgebra ⧸ quadricConeOriginIdeal) :=
    RingEquiv.ofBijective (algebraMap ℚ _) ⟨RingHom.injective _, hsurj⟩
  have hrank := lift_rank_eq_of_equiv_equiv (R' := ℚ) (M' := Fin 3 → ℚ)
    eK.symm quadricConeCotangentEquiv.toAddEquiv eK.symm.bijective fun c v ↦ by
      obtain ⟨q, rfl⟩ := eK.surjective c
      change quadricConeCotangentEquiv (eK q • v) = eK.symm (eK q) • quadricConeCotangentEquiv v
      rw [eK.symm_apply_apply,
        show eK q • v = q • v from
          algebraMap_smul (quadricConeSubalgebra ⧸ quadricConeOriginIdeal) q v,
        quadricConeCotangentEquiv.map_smul]
  have hfin3 : Module.finrank (quadricConeSubalgebra ⧸ quadricConeOriginIdeal)
      quadricConeOriginIdeal.Cotangent = 3 := by
    rw [Module.finrank, ← Cardinal.toNat_lift, hrank, Cardinal.toNat_lift,
      ← Module.finrank, Module.finrank_fin_fun]
  rw [hfin3] at hfin_eq; norm_cast at hfin_eq

/-- **The quadric cone subalgebra is NOT a regular ring.** -/
theorem not_isRegularRing_quadricConeSubalgebra : ¬ IsRegularRing quadricConeSubalgebra :=
  fun hreg ↦ not_isRegularLocalRing_localization_quadricConeOriginIdeal
    (hreg.isRegularLocalRing_localization quadricConeOriginIdeal)

/-- **The quadric cone `ℚ[X_0, X_1]^{±1}` is not isomorphic as a ring to `ℚ[X_0, X_1]`.** -/
theorem not_nonempty_ringEquiv_quadricConeSubalgebra_mvPolynomial :
    ¬ Nonempty (quadricConeSubalgebra ≃+* MvPolynomial (Fin 2) ℚ) := fun ⟨e⟩ ↦
  not_isRegularRing_quadricConeSubalgebra (IsRegularRing.of_ringEquiv e.symm)

/-- **The quadric cone `ℚ[X_0, X_1]^{±1}` is not `ℚ`-algebra isomorphic to `ℚ[X_0, X_1]`.** -/
theorem not_nonempty_algEquiv_quadricConeSubalgebra_mvPolynomial :
    ¬ Nonempty (quadricConeSubalgebra ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ) := fun ⟨e⟩ ↦
  not_nonempty_ringEquiv_quadricConeSubalgebra_mvPolynomial ⟨e.toRingEquiv⟩

end QuadricCone

end Ring
