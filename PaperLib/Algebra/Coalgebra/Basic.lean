module

public import Mathlib.RingTheory.Coalgebra.Primitive
public import Mathlib.RingTheory.Coalgebra.Quotient
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Map

import PaperLib.Algebra.Bialgebra.Quotient
import TauCeti.Algebra.Coalgebra.Basic
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Set-Like Coalgebras, Group-Like Universal Lifting, and Coaugmented Coalgebras

This module develops set-like coalgebras `X →₀ R`, universal group-like lifting and evaluation,
group-like classification over commutative rings with connected prime spectrum, and direct-sum
splittings, augmentation coideals, and coassociative reduced coproducts of coaugmented coalgebras:

1. **Set-like coalgebra functoriality (`Finsupp`)**: `Finsupp.singleGroupLike`,
   `Finsupp.mapDomainCoalgHom`, and `Finsupp.domCongrCoalgEquiv`.
2. **Universal group-like lifting & evaluation (`Finsupp`, `Coalgebra`)**:
   `Finsupp.liftGroupLikeCoalgHom`, `Finsupp.liftGroupLikeCoalgHomEquiv`,
   `Coalgebra.evalGroupLikeCoalgHom`, range/image, injectivity over domains, and its identification
   with `TauCeti.Subcoalgebra.groupLikeBasisCoalgEquiv`.
3. **Connected spectrum classification (`Finsupp`)**:
   `Finsupp.isGroupLikeElem_iff_existsUnique_single_one`, `Finsupp.singleGroupLikeEquiv`,
   `Finsupp.mapDomainCoalgHomEquiv`, and a disconnected-spectrum witness over `ℤ × ℤ`.
4. **Coaugmented coalgebras & reduced coproducts (`GroupLike`, `Coalgebra`)**:
   `Coalgebra.coalgHomRingEquivGroupLike`, `Coalgebra.Coaugmented`, `Coalgebra.coaugProj`,
   `Coalgebra.coaugSplitEquiv`, `Coalgebra.reducedComul`, `Coalgebra.coassoc_reducedComul`, and
   `Coalgebra.isSkewPrimitiveElem_coaugUnit_iff`.

## Main declarations

- `Finsupp.singleGroupLike`, `Finsupp.mapDomainCoalgHom`, `Finsupp.domCongrCoalgEquiv`,
  `Finsupp.liftGroupLikeCoalgHom`, `Finsupp.liftGroupLikeCoalgHomEquiv`.
- `Coalgebra.evalGroupLikeCoalgHom`, `Coalgebra.range_evalGroupLikeCoalgHom`,
  `Coalgebra.map_top_evalGroupLikeCoalgHom`, `Coalgebra.evalGroupLikeCoalgHom_injective`,
  `Coalgebra.groupLikeBasisCoalgEquiv_symm_toCoalgHom`.
- `Finsupp.isGroupLikeElem_iff_existsUnique_single_one`, `Finsupp.singleGroupLikeEquiv`,
  `Finsupp.mapDomainCoalgHomEquiv`.
- `GroupLike.toCoalgHom`, `Coalgebra.coalgHomRingEquivGroupLike`, `Coalgebra.Coaugmented`,
  `Coalgebra.coaugUnit`, `Coalgebra.coaugProj`, `Coalgebra.coaugSplitEquiv`,
  `Coalgebra.instIsCoidealKerCounitOfCoaugmented`, `Coalgebra.reducedComul`,
  `Coalgebra.coassoc_reducedComul`, `Coalgebra.isSkewPrimitiveElem_coaugUnit_iff`.
-/

public section

open scoped TensorProduct

/-! ### 1. Set-like coalgebra functoriality on `X →₀ R` -/

namespace Finsupp

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- Every standard basis element `Finsupp.single x 1` in `X →₀ R` is group-like. -/
theorem isGroupLikeElem_single_one {X : Type*} (x : X) :
    IsGroupLikeElem R (Finsupp.single x (1 : R)) where
  counit_eq_one := by simp
  comul_eq_tmul_self := by simp

/-- The standard basis element `Finsupp.single x 1` bundled in `GroupLike R (X →₀ R)`. -/
noncomputable def singleGroupLike {X : Type*} (x : X) : GroupLike R (X →₀ R) :=
  ⟨Finsupp.single x 1, isGroupLikeElem_single_one R x⟩

/-- Definitional unfolding of `Finsupp.singleGroupLike`. -/
theorem singleGroupLike_def {X : Type*} (x : X) :
    singleGroupLike R x = ⟨Finsupp.single x 1, isGroupLikeElem_single_one R x⟩ := (rfl)

/-- Underlying element of `Finsupp.singleGroupLike R x` is `Finsupp.single x 1`. -/
@[simp, grind =] theorem val_singleGroupLike {X : Type*} (x : X) :
    (singleGroupLike R x : X →₀ R) = Finsupp.single x 1 := (rfl)

/-- Any map of types `φ : X → Y` induces an `R`-coalgebra homomorphism
`mapDomainCoalgHom R φ : (X →₀ R) →ₗc[R] (Y →₀ R)` sending `single x r` to `single (φ x) r`. -/
noncomputable def mapDomainCoalgHom {X Y : Type*} (φ : X → Y) :
    (X →₀ R) →ₗc[R] (Y →₀ R) where
  toLinearMap := Finsupp.lmapDomain R R φ
  counit_comp := by ext x; simp
  map_comp_comul := by ext x; simp

/-- Definitional underlying linear map of `Finsupp.mapDomainCoalgHom`. -/
theorem mapDomainCoalgHom_def {X Y : Type*} (φ : X → Y) :
    (mapDomainCoalgHom R φ : (X →₀ R) →ₗ[R] (Y →₀ R)) = Finsupp.lmapDomain R R φ := (rfl)

/-- Evaluation of `Finsupp.mapDomainCoalgHom R φ` on `f` equals `Finsupp.mapDomain φ f`. -/
@[simp, grind =] theorem mapDomainCoalgHom_apply {X Y : Type*} (φ : X → Y) (f : X →₀ R) :
    mapDomainCoalgHom R φ f = Finsupp.mapDomain φ f := (rfl)

/-- Evaluation of `Finsupp.mapDomainCoalgHom` on a basis generator `Finsupp.single x r`. -/
@[grind =] theorem mapDomainCoalgHom_single {X Y : Type*} (φ : X → Y) (x : X) (r : R) :
    mapDomainCoalgHom R φ (Finsupp.single x r) = Finsupp.single (φ x) r :=
  Finsupp.mapDomain_single

/-- `Finsupp.mapDomainCoalgHom` sends the identity map on `X` to `CoalgHom.id R (X →₀ R)`. -/
@[simp] theorem mapDomainCoalgHom_id {X : Type*} :
    mapDomainCoalgHom R (id : X → X) = CoalgHom.id R (X →₀ R) :=
  CoalgHom.ext fun _ ↦ Finsupp.mapDomain_id

/-- `Finsupp.mapDomainCoalgHom` preserves composition of maps of types. -/
@[simp] theorem mapDomainCoalgHom_comp {X Y Z : Type*} (ψ : Y → Z) (φ : X → Y) :
    mapDomainCoalgHom R (ψ ∘ φ) = (mapDomainCoalgHom R ψ).comp (mapDomainCoalgHom R φ) :=
  CoalgHom.ext fun _ ↦ Finsupp.mapDomain_comp

/-- Any equivalence of types `e : X ≃ Y` induces an `R`-coalgebra equivalence
`domCongrCoalgEquiv R e : (X →₀ R) ≃ₗc[R] (Y →₀ R)`. -/
noncomputable def domCongrCoalgEquiv {X Y : Type*} (e : X ≃ Y) :
    (X →₀ R) ≃ₗc[R] (Y →₀ R) :=
  CoalgEquiv.ofCoalgHom (mapDomainCoalgHom R e) (mapDomainCoalgHom R e.symm)
    (by rw [← mapDomainCoalgHom_comp, e.self_comp_symm, mapDomainCoalgHom_id])
    (by rw [← mapDomainCoalgHom_comp, e.symm_comp_self, mapDomainCoalgHom_id])

/-- Definitional underlying coalgebra homomorphism of `Finsupp.domCongrCoalgEquiv`. -/
theorem domCongrCoalgEquiv_def {X Y : Type*} (e : X ≃ Y) :
    (domCongrCoalgEquiv R e).toCoalgHom = mapDomainCoalgHom R e := (rfl)

/-- Forward evaluation of `Finsupp.domCongrCoalgEquiv R e` equals `Finsupp.mapDomain e`. -/
@[simp, grind =] theorem domCongrCoalgEquiv_apply {X Y : Type*} (e : X ≃ Y) (f : X →₀ R) :
    domCongrCoalgEquiv R e f = Finsupp.mapDomain e f := (rfl)

/-- Inverse evaluation of `Finsupp.domCongrCoalgEquiv R e` equals `Finsupp.mapDomain e.symm`. -/
@[simp, grind =] theorem domCongrCoalgEquiv_symm_apply {X Y : Type*} (e : X ≃ Y) (g : Y →₀ R) :
    (domCongrCoalgEquiv R e).symm g = Finsupp.mapDomain e.symm g := (rfl)

/-- `Finsupp.domCongrCoalgEquiv` sends `Equiv.refl X` to `CoalgEquiv.refl R (X →₀ R)`. -/
@[simp] theorem domCongrCoalgEquiv_refl {X : Type*} :
    domCongrCoalgEquiv R (Equiv.refl X) = CoalgEquiv.refl R (X →₀ R) :=
  CoalgEquiv.ext fun _ ↦ Finsupp.mapDomain_id

/-- `Finsupp.domCongrCoalgEquiv` preserves transitivity of type equivalences. -/
@[simp] theorem domCongrCoalgEquiv_trans {X Y Z : Type*} (e₁ : X ≃ Y) (e₂ : Y ≃ Z) :
    domCongrCoalgEquiv R (e₁.trans e₂) =
      (domCongrCoalgEquiv R e₁).trans (domCongrCoalgEquiv R e₂) :=
  CoalgEquiv.ext fun x ↦ Finsupp.mapDomain_comp (f := e₁) (g := e₂) (v := x)

end CommSemiring

/-! ### 2. Universal group-like lifting from `X →₀ R` -/

section LiftGroupLike

/-- Two `R`-coalgebra homomorphisms out of `X →₀ R` agree if and only if they agree on all basis
generators `Finsupp.single x 1`. -/
theorem coalgHom_ext_single {R C X : Type*} [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] {f g : (X →₀ R) →ₗc[R] C}
    (h : ∀ x : X, f (Finsupp.single x 1) = g (Finsupp.single x 1)) : f = g :=
  CoalgHom.linearMapOfClass_injective <| Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (h x)

/-- Universal lifting of a map `σ : X → GroupLike R C` to an `R`-coalgebra homomorphism
`liftGroupLikeCoalgHom σ : (X →₀ R) →ₗc[R] C` sending `single x r` to `r • σ x`. -/
noncomputable def liftGroupLikeCoalgHom {R C X : Type*} [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] (σ : X → GroupLike R C) :
    (X →₀ R) →ₗc[R] C where
  toLinearMap := Finsupp.linearCombination R (fun x ↦ (σ x : C))
  counit_comp := by
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    simp [(σ x).isGroupLikeElem_val.counit_eq_one]
  map_comp_comul := by
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    simp [(σ x).isGroupLikeElem_val.comul_eq_tmul_self]

/-- Definitional underlying linear map of `Finsupp.liftGroupLikeCoalgHom`. -/
theorem liftGroupLikeCoalgHom_def {R C X : Type*} [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] (σ : X → GroupLike R C) :
    (liftGroupLikeCoalgHom σ : (X →₀ R) →ₗ[R] C) =
      Finsupp.linearCombination R (fun x ↦ (σ x : C)) := (rfl)

/-- Evaluation of `Finsupp.liftGroupLikeCoalgHom σ` on a basis generator `Finsupp.single x r`. -/
@[simp, grind =] theorem liftGroupLikeCoalgHom_single {R C X : Type*} [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] (σ : X → GroupLike R C) (x : X) (r : R) :
    liftGroupLikeCoalgHom σ (Finsupp.single x r) = r • (σ x : C) :=
  Finsupp.linearCombination_single (R := R) (v := fun x ↦ (σ x : C)) r x

/-- Evaluation of `Finsupp.liftGroupLikeCoalgHom σ` on `f : X →₀ R` as a finite sum. -/
theorem liftGroupLikeCoalgHom_apply {R C X : Type*} [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] (σ : X → GroupLike R C) (f : X →₀ R) :
    liftGroupLikeCoalgHom σ f = f.sum fun x r ↦ r • (σ x : C) := (rfl)

/-- Universal property of the set-like coalgebra `X →₀ R`: `R`-coalgebra homomorphisms
`(X →₀ R) →ₗc[R] C` correspond bijectively to maps `X → GroupLike R C` via evaluation on
`Finsupp.single x 1`. -/
noncomputable def liftGroupLikeCoalgHomEquiv (R X C : Type*) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] :
    ((X →₀ R) →ₗc[R] C) ≃ (X → GroupLike R C) where
  toFun f x := ⟨f (Finsupp.single x 1), (isGroupLikeElem_single_one R x).map f⟩
  invFun := liftGroupLikeCoalgHom
  left_inv f := coalgHom_ext_single fun x ↦ by simp
  right_inv σ := funext fun x ↦ GroupLike.ext (by simp)

/-- Definitional evaluation of `Finsupp.liftGroupLikeCoalgHomEquiv`. -/
theorem liftGroupLikeCoalgHomEquiv_def (R X C : Type*) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] (f : (X →₀ R) →ₗc[R] C) (x : X) :
    liftGroupLikeCoalgHomEquiv R X C f x =
      ⟨f (Finsupp.single x 1), (isGroupLikeElem_single_one R x).map f⟩ := (rfl)

/-- Forward evaluation of `Finsupp.liftGroupLikeCoalgHomEquiv` coerces to `f (single x 1)`. -/
@[simp, grind =] theorem liftGroupLikeCoalgHomEquiv_apply (R X C : Type*) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] (f : (X →₀ R) →ₗc[R] C) (x : X) :
    (liftGroupLikeCoalgHomEquiv R X C f x : C) = f (Finsupp.single x 1) := (rfl)

/-- Inverse evaluation of `Finsupp.liftGroupLikeCoalgHomEquiv` equals `liftGroupLikeCoalgHom`. -/
@[simp, grind =] theorem liftGroupLikeCoalgHomEquiv_symm_apply (R X C : Type*) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] (σ : X → GroupLike R C) :
    (liftGroupLikeCoalgHomEquiv R X C).symm σ = liftGroupLikeCoalgHom σ := (rfl)

end LiftGroupLike

/-! ### 3. Connected spectrum classification of group-like elements in `X →₀ R` -/

section ConnectedSpectrum

/-- Over a commutative ring `R` with connected prime spectrum, an element `f : X →₀ R` of the
set-like coalgebra is group-like if and only if there exists a unique `x : X` with
`f = Finsupp.single x 1`. -/
theorem isGroupLikeElem_iff_existsUnique_single_one {R X : Type*} [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] {f : X →₀ R} :
    IsGroupLikeElem R f ↔ ∃! x : X, f = Finsupp.single x 1 := by
  refine ⟨fun hf ↦ ?_, fun ⟨x, hx, _⟩ ↦ hx ▸ isGroupLikeElem_single_one R x⟩
  have hnt : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  let pairApp (x y : X) : ((X →₀ R) ⊗[R] (X →₀ R)) →ₗ[R] R :=
    (TensorProduct.lid R R).toLinearMap ∘ₗ
      TensorProduct.map (FunLike.evalLinearMap R (X →₀ R) x) (FunLike.evalLinearMap R (X →₀ R) y)
  have hmul (x y : X) : pairApp x y (Coalgebra.comul (R := R) f) = f x * f y := by
    rw [hf.comul_eq_tmul_self]; simp [pairApp]
  have hdiag (x : X) : IsIdempotentElem (f x) := by
    have h1 := LinearMap.congr_fun (Finsupp.comul_comp_lapply R X R x) f
    have h2 : pairApp x x (Coalgebra.comul (R := R) f) = f x := by
      simpa [pairApp] using congrArg (TensorProduct.lid R R) h1.symm
    exact (hmul x x).symm.trans h2
  have hoff (x y : X) (hxy : x ≠ y) : f x * f y = 0 := by
    have hcomul : pairApp x y (Coalgebra.comul (R := R) f) = 0 := by
      conv_lhs => rw [← Finsupp.sum_single f]
      rw [Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [Finsupp.comul_single]
      simp only [pairApp, CommSemiring.comul_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
        Finsupp.lsingle_apply, FunLike.evalLinearMap_apply, LinearEquiv.coe_toLinearMap]
      by_cases hzx : z = x
      · subst hzx; rw [Finsupp.single_eq_of_ne (Ne.symm hxy), TensorProduct.tmul_zero, map_zero]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hzx), TensorProduct.zero_tmul, map_zero]
    exact (hmul x y).symm.trans hcomul
  have hidem (x : X) : f x = 0 ∨ f x = 1 := (hdiag x).eq_zero_or_eq_one_of_preconnectedSpace
  have hcounit : f.sum (fun _ r ↦ r) = 1 := by
    have hc := hf.counit_eq_one
    conv_lhs at hc => rw [← Finsupp.sum_single f]
    rw [Finsupp.sum, map_sum] at hc
    simpa [Finsupp.sum] using hc
  have hex : ∃ x : X, f x = 1 := by
    by_contra! hall
    have hzero : f = 0 := Finsupp.ext fun x ↦ (hidem x).resolve_right (hall x)
    rw [hzero, Finsupp.sum_zero_index] at hcounit
    exact zero_ne_one hcounit
  obtain ⟨x, hx1⟩ := hex
  refine ⟨x, Finsupp.ext fun y ↦ ?_, fun y hy ↦ ?_⟩
  · by_cases hyx : y = x
    · subst hyx; simp [hx1]
    · have h0 := hoff x y (Ne.symm hyx)
      rw [hx1, one_mul] at h0
      rw [h0, Finsupp.single_eq_of_ne hyx]
  · by_contra hyx
    exact one_ne_zero (hx1.symm.trans (hy ▸ Finsupp.single_eq_of_ne (Ne.symm hyx)))

/-- Over a commutative ring `R` with connected prime spectrum, `x ↦ singleGroupLike R x` is a
bijection `X ≃ GroupLike R (X →₀ R)`. -/
noncomputable def singleGroupLikeEquiv (R X : Type*) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] : X ≃ GroupLike R (X →₀ R) :=
  Equiv.ofBijective (singleGroupLike R)
    ⟨fun x y hxy ↦ by
      have hnt : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
      by_contra hne
      have hval : (singleGroupLike R x : X →₀ R) x = (singleGroupLike R y : X →₀ R) x :=
        congrArg (fun g : GroupLike R (X →₀ R) ↦ (g : X →₀ R) x) hxy
      rw [val_singleGroupLike, val_singleGroupLike, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne] at hval
      exact one_ne_zero hval,
     fun g ↦ by
      obtain ⟨x, hx, -⟩ := (isGroupLikeElem_iff_existsUnique_single_one (R := R)).mp
        g.isGroupLikeElem_val
      exact ⟨x, GroupLike.ext hx.symm⟩⟩

/-- Definitional forward evaluation of `Finsupp.singleGroupLikeEquiv`. -/
theorem singleGroupLikeEquiv_def (R X : Type*) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] (x : X) :
    singleGroupLikeEquiv R X x = singleGroupLike R x := (rfl)

/-- Forward evaluation of `Finsupp.singleGroupLikeEquiv` coerces to `Finsupp.single x 1`. -/
@[simp, grind =] theorem singleGroupLikeEquiv_apply (R X : Type*) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] (x : X) :
    (singleGroupLikeEquiv R X x : X →₀ R) = Finsupp.single x 1 := (rfl)

/-- Applying `(singleGroupLikeEquiv R X).symm` to `singleGroupLike R x` recovers `x`. -/
@[simp] theorem singleGroupLikeEquiv_symm_singleGroupLike (R X : Type*) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] (x : X) :
    (singleGroupLikeEquiv R X).symm (singleGroupLike R x) = x :=
  (singleGroupLikeEquiv R X).symm_apply_apply x

/-- Over a commutative ring `R` with connected prime spectrum, `φ ↦ mapDomainCoalgHom R φ` is a
bijection `(X → Y) ≃ ((X →₀ R) →ₗc[R] (Y →₀ R))`: every coalgebra homomorphism between set-like
coalgebras is induced by a unique map of sets. -/
noncomputable def mapDomainCoalgHomEquiv (R X Y : Type*) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] :
    (X → Y) ≃ ((X →₀ R) →ₗc[R] (Y →₀ R)) where
  toFun := mapDomainCoalgHom R
  invFun f x := (singleGroupLikeEquiv R Y).symm (liftGroupLikeCoalgHomEquiv R X (Y →₀ R) f x)
  left_inv φ := funext fun x ↦ by
    have hg : liftGroupLikeCoalgHomEquiv R X (Y →₀ R) (mapDomainCoalgHom R φ) x =
        singleGroupLike R (φ x) := GroupLike.ext (by simp)
    exact congrArg (singleGroupLikeEquiv R Y).symm hg |>.trans
      (singleGroupLikeEquiv_symm_singleGroupLike R Y (φ x))
  right_inv f := coalgHom_ext_single fun x ↦ by
    have happ := congrArg GroupLike.val ((singleGroupLikeEquiv R Y).apply_symm_apply
      (liftGroupLikeCoalgHomEquiv R X (Y →₀ R) f x))
    rw [singleGroupLikeEquiv_apply, liftGroupLikeCoalgHomEquiv_apply] at happ
    exact (mapDomainCoalgHom_single R _ x 1).trans happ

/-- Forward evaluation of `Finsupp.mapDomainCoalgHomEquiv` equals `mapDomainCoalgHom`. -/
@[simp, grind =] theorem mapDomainCoalgHomEquiv_apply (R X Y : Type*) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] (φ : X → Y) :
    mapDomainCoalgHomEquiv R X Y φ = mapDomainCoalgHom R φ := (rfl)

/-- Inverse evaluation of `Finsupp.mapDomainCoalgHomEquiv` recovers the underlying map `X → Y`. -/
@[simp, grind =] theorem mapDomainCoalgHomEquiv_symm_apply (R X Y : Type*) [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] (f : (X →₀ R) →ₗc[R] (Y →₀ R)) (x : X) :
    (mapDomainCoalgHomEquiv R X Y).symm f x =
      (singleGroupLikeEquiv R Y).symm (liftGroupLikeCoalgHomEquiv R X (Y →₀ R) f x) := (rfl)

end ConnectedSpectrum

end Finsupp

/-! ### 4. Group-like evaluation coalgebra homomorphism and coalgebra equivalences -/

namespace Coalgebra

section CommSemiring

variable (R C : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The group-like evaluation `R`-coalgebra homomorphism
`evalGroupLikeCoalgHom R C : (GroupLike R C →₀ R) →ₗc[R] C` sending `single g r` to `r • g.val`. -/
noncomputable def evalGroupLikeCoalgHom : (GroupLike R C →₀ R) →ₗc[R] C :=
  Finsupp.liftGroupLikeCoalgHom id

/-- Definitional unfolding of `Coalgebra.evalGroupLikeCoalgHom`. -/
theorem evalGroupLikeCoalgHom_def :
    evalGroupLikeCoalgHom R C = Finsupp.liftGroupLikeCoalgHom id := (rfl)

/-- Evaluation of `Coalgebra.evalGroupLikeCoalgHom R C` on a basis generator `single g r`. -/
@[simp, grind =] theorem evalGroupLikeCoalgHom_single (g : GroupLike R C) (r : R) :
    evalGroupLikeCoalgHom R C (Finsupp.single g r) = r • (g : C) :=
  Finsupp.liftGroupLikeCoalgHom_single id g r

/-- Evaluation of `Coalgebra.evalGroupLikeCoalgHom R C` on `f : GroupLike R C →₀ R` as a finite
sum. -/
theorem evalGroupLikeCoalgHom_apply (f : GroupLike R C →₀ R) :
    evalGroupLikeCoalgHom R C f = f.sum fun g r ↦ r • (g : C) := (rfl)

/-- The linear range of `Coalgebra.evalGroupLikeCoalgHom R C` is the `R`-submodule spanned by all
group-like elements of `C`. -/
theorem range_evalGroupLikeCoalgHom :
    LinearMap.range (evalGroupLikeCoalgHom R C : (GroupLike R C →₀ R) →ₗ[R] C) =
      Submodule.span R (Set.range (GroupLike.val (R := R) (A := C))) :=
  Finsupp.range_linearCombination (R := R) (v := GroupLike.val (R := R) (A := C))

/-- The subcoalgebra image of `⊤` under `Coalgebra.evalGroupLikeCoalgHom R C` is the subcoalgebra
`TauCeti.Subcoalgebra.groupLikeSetSpan Set.univ` generated by all group-like elements of `C`. -/
theorem map_top_evalGroupLikeCoalgHom :
    TauCeti.Subcoalgebra.map (evalGroupLikeCoalgHom R C) ⊤ =
      TauCeti.Subcoalgebra.groupLikeSetSpan (R := R) (C := C) Set.univ := by
  ext c
  rw [← TauCeti.Subcoalgebra.mem_toSubmodule, TauCeti.Subcoalgebra.map_top_toSubmodule,
    CoalgHom.toLinearMap_eq_ofClass, range_evalGroupLikeCoalgHom,
    TauCeti.Subcoalgebra.mem_groupLikeSetSpan, Set.image_univ]

/-- `Coalgebra.evalGroupLikeCoalgHom R C` is surjective if and only if the group-like elements span
`C` over `R`. -/
theorem surjective_evalGroupLikeCoalgHom_iff_span_eq_top :
    Function.Surjective (evalGroupLikeCoalgHom R C) ↔
      Submodule.span R (Set.range (GroupLike.val (R := R) (A := C))) = ⊤ := by
  change Function.Surjective (evalGroupLikeCoalgHom R C : (GroupLike R C →₀ R) →ₗ[R] C) ↔ _
  rw [← LinearMap.range_eq_top, range_evalGroupLikeCoalgHom]

end CommSemiring

section Domain

/-- Over an integral domain `R`, the group-like evaluation map `evalGroupLikeCoalgHom R C` into any
`R`-torsion-free coalgebra `C` is injective. -/
theorem evalGroupLikeCoalgHom_injective (R C : Type*) [CommRing R] [IsDomain R]
    [AddCommGroup C] [Module R C] [Module.IsTorsionFree R C] [Coalgebra R C] :
    Function.Injective (evalGroupLikeCoalgHom R C) :=
  (linearIndependent_iff_injective_finsuppLinearCombination (R := R)
    (v := GroupLike.val (R := R) (A := C))).mp linearIndep_groupLikeVal

/-- Over an integral domain `R`, the inverse of `TauCeti.Subcoalgebra.groupLikeBasisCoalgEquiv`
has underlying coalgebra homomorphism `evalGroupLikeCoalgHom R C`. -/
@[simp] theorem groupLikeBasisCoalgEquiv_symm_toCoalgHom (R C : Type*) [CommRing R] [IsDomain R]
    [AddCommGroup C] [Module R C] [Module.IsTorsionFree R C] [Coalgebra R C]
    (h : TauCeti.Subcoalgebra.groupLikeSetSpan (R := R) (C := C) Set.univ = ⊤) :
    (TauCeti.Subcoalgebra.groupLikeBasisCoalgEquiv h).symm.toCoalgHom =
      evalGroupLikeCoalgHom R C := by
  refine Finsupp.coalgHom_ext_single fun g ↦ ?_
  change (TauCeti.Subcoalgebra.groupLikeBasisCoalgEquiv h).symm (Finsupp.single g 1) =
    evalGroupLikeCoalgHom R C (Finsupp.single g 1)
  rw [TauCeti.Subcoalgebra.groupLikeBasisCoalgEquiv_symm_apply, Finsupp.linearCombination_single,
    TauCeti.Subcoalgebra.groupLikeBasis_apply, evalGroupLikeCoalgHom_single]

end Domain

section Field

variable (K C : Type*) [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- Over a field `K`, the group-like evaluation map `evalGroupLikeCoalgHom K C` is injective. -/
theorem evalGroupLikeCoalgHom_injective_of_field :
    Function.Injective (evalGroupLikeCoalgHom K C) :=
  evalGroupLikeCoalgHom_injective K C

/-- Over a field `K`, the group-like evaluation map `evalGroupLikeCoalgHom K C` is bijective if and
only if the group-like elements span `C` over `K`. -/
theorem bijective_evalGroupLikeCoalgHom_iff_span_eq_top :
    Function.Bijective (evalGroupLikeCoalgHom K C) ↔
      Submodule.span K (Set.range (GroupLike.val (R := K) (A := C))) = ⊤ :=
  ⟨fun h ↦ (surjective_evalGroupLikeCoalgHom_iff_span_eq_top K C).mp h.2,
   fun h ↦ ⟨evalGroupLikeCoalgHom_injective_of_field K C,
     (surjective_evalGroupLikeCoalgHom_iff_span_eq_top K C).mpr h⟩⟩

end Field

end Coalgebra

/-! ### 5. Coaugmented coalgebras, direct-sum splittings, and reduced coproducts -/

/-- Any group-like element `g : GroupLike R C` induces an `R`-coalgebra homomorphism
`g.toCoalgHom : R →ₗc[R] C` sending `r` to `r • g.val`. -/
def GroupLike.toCoalgHom {R C : Type*} [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] (g : GroupLike R C) : R →ₗc[R] C where
  toLinearMap := LinearMap.toSpanSingleton R C (g : C)
  counit_comp := by ext; simp [g.isGroupLikeElem_val.counit_eq_one]
  map_comp_comul := by ext; simp [g.isGroupLikeElem_val.comul_eq_tmul_self]

/-- Definitional underlying linear map of `GroupLike.toCoalgHom`. -/
theorem GroupLike.toCoalgHom_def {R C : Type*} [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] (g : GroupLike R C) :
    (g.toCoalgHom : R →ₗ[R] C) = LinearMap.toSpanSingleton R C (g : C) := (rfl)

/-- Evaluation of `GroupLike.toCoalgHom` sends `r` to `r • (g : C)`. -/
@[simp, grind =] theorem GroupLike.toCoalgHom_apply {R C : Type*} [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] (g : GroupLike R C) (r : R) :
    g.toCoalgHom r = r • (g : C) := (rfl)

namespace Coalgebra

section CoaugmentedSemiring

/-- `R`-coalgebra homomorphisms `R →ₗc[R] C` correspond bijectively to group-like elements of `C`
via `η ↦ η 1`. -/
def coalgHomRingEquivGroupLike (R C : Type*) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] :
    (R →ₗc[R] C) ≃ GroupLike R C where
  toFun η := ⟨η 1, (isGroupLikeElem_self.mpr rfl).map η⟩
  invFun := GroupLike.toCoalgHom
  left_inv η := CoalgHom.ext_of_ring (by simp)
  right_inv g := GroupLike.ext (by simp)

/-- Definitional evaluation of `Coalgebra.coalgHomRingEquivGroupLike`. -/
theorem coalgHomRingEquivGroupLike_def (R C : Type*) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] (η : R →ₗc[R] C) :
    coalgHomRingEquivGroupLike R C η = ⟨η 1, (isGroupLikeElem_self.mpr rfl).map η⟩ := (rfl)

/-- Forward evaluation of `Coalgebra.coalgHomRingEquivGroupLike` coerces to `η 1`. -/
@[simp, grind =] theorem coalgHomRingEquivGroupLike_apply (R C : Type*) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] (η : R →ₗc[R] C) :
    (coalgHomRingEquivGroupLike R C η : C) = η 1 := (rfl)

/-- Inverse evaluation of `Coalgebra.coalgHomRingEquivGroupLike` equals `GroupLike.toCoalgHom`. -/
@[simp, grind =] theorem coalgHomRingEquivGroupLike_symm_apply (R C : Type*) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] (g : GroupLike R C) :
    (coalgHomRingEquivGroupLike R C).symm g = g.toCoalgHom := (rfl)

/-- A coaugmented `R`-coalgebra is an `R`-coalgebra `C` equipped with a distinguished `R`-coalgebra
homomorphism `coaug : R →ₗc[R] C`. -/
class Coaugmented (R C : Type*) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] where
  /-- The distinguished coaugmentation coalgebra homomorphism `η : R →ₗc[R] C`. -/
  coaug : R →ₗc[R] C

/-- Every commutative semiring `R` is canonically coaugmented over itself via `CoalgHom.id R R`. -/
instance instCoaugmentedSelf (R : Type*) [CommSemiring R] : Coaugmented R R where
  coaug := CoalgHom.id R R

variable (R C : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Coaugmented R C]

/-- The distinguished group-like unit element `e := η(1)` of a coaugmented `R`-coalgebra `C`. -/
def coaugUnit : C := Coaugmented.coaug (R := R) (C := C) 1

/-- Definitional unfolding of `Coalgebra.coaugUnit`. -/
theorem coaugUnit_def : coaugUnit R C = Coaugmented.coaug (R := R) (C := C) 1 := (rfl)

/-- Evaluation of `Coaugmented.coaug` at `1` equals `coaugUnit R C`. -/
@[grind =] theorem coaug_one : Coaugmented.coaug (R := R) (C := C) 1 = coaugUnit R C := (rfl)

/-- Evaluation of `Coaugmented.coaug` at `r : R` equals `r • coaugUnit R C`. -/
@[simp, grind =] theorem coaug_apply (r : R) :
    Coaugmented.coaug (R := R) (C := C) r = r • coaugUnit R C := by
  conv_lhs => rw [← mul_one r, ← smul_eq_mul, map_smul, coaug_one]

/-- The distinguished element `coaugUnit R C = η(1)` of a coaugmented coalgebra is group-like. -/
theorem isGroupLikeElem_coaugUnit : IsGroupLikeElem R (coaugUnit R C) :=
  (isGroupLikeElem_self.mpr rfl).map (Coaugmented.coaug (R := R) (C := C))

/-- `coaugUnit R C` bundled as an element of `GroupLike R C`. -/
def coaugGroupLike : GroupLike R C := ⟨coaugUnit R C, isGroupLikeElem_coaugUnit R C⟩

/-- Definitional unfolding of `Coalgebra.coaugGroupLike`. -/
theorem coaugGroupLike_def :
    coaugGroupLike R C = ⟨coaugUnit R C, isGroupLikeElem_coaugUnit R C⟩ := (rfl)

/-- Underlying element of `Coalgebra.coaugGroupLike R C` is `coaugUnit R C`. -/
@[simp, grind =] theorem val_coaugGroupLike : (coaugGroupLike R C : C) = coaugUnit R C := (rfl)

/-- The counit evaluates to `1` on the coaugmentation unit `coaugUnit R C`. -/
@[simp] theorem counit_coaugUnit : counit (R := R) (coaugUnit R C) = 1 :=
  (isGroupLikeElem_coaugUnit R C).counit_eq_one

/-- Comultiplication on `coaugUnit R C` equals `coaugUnit R C ⊗ₜ[R] coaugUnit R C`. -/
@[simp] theorem comul_coaugUnit :
    comul (R := R) (coaugUnit R C) = coaugUnit R C ⊗ₜ[R] coaugUnit R C :=
  (isGroupLikeElem_coaugUnit R C).comul_eq_tmul_self

/-- The counit retracts the coaugmentation: `ε ∘ η = id_R` as `R`-linear maps. -/
theorem counit_comp_coaug :
    counit (R := R) (A := C) ∘ₗ (Coaugmented.coaug (R := R) (C := C)).toLinearMap =
      LinearMap.id := by ext; simp

/-- Evaluating `ε(η(r))` recovers `r`. -/
@[grind =] theorem counit_coaug_apply (r : R) :
    counit (R := R) (Coaugmented.coaug (R := R) (C := C) r) = r := by simp

/-- `counit` is a left inverse to `Coaugmented.coaug`. -/
theorem coaug_leftInverse_counit :
    Function.LeftInverse (counit (R := R) (A := C)) (Coaugmented.coaug (R := R) (C := C)) :=
  counit_coaug_apply R C

/-- The coaugmentation `η : R →ₗc[R] C` is injective (and split by `counit`). -/
theorem coaug_injective : Function.Injective (Coaugmented.coaug (R := R) (C := C)) :=
  (coaug_leftInverse_counit R C).injective

end CoaugmentedSemiring

section CoaugmentedRing

variable (R C : Type*) [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [Coaugmented R C]

/-- The canonical projection `π(c) := c - ε(c) • e` onto `ker ε` in a coaugmented `R`-coalgebra. -/
def coaugProj : C →ₗ[R] C :=
  LinearMap.id - LinearMap.toSpanSingleton R C (coaugUnit R C) ∘ₗ counit (R := R) (A := C)

/-- Definitional unfolding of `Coalgebra.coaugProj`. -/
theorem coaugProj_def :
    coaugProj R C =
      LinearMap.id - LinearMap.toSpanSingleton R C (coaugUnit R C) ∘ₗ counit (R := R) (A := C) :=
  (rfl)

/-- Evaluation of `Coalgebra.coaugProj R C` on `c` equals `c - ε(c) • coaugUnit R C`. -/
@[simp, grind =] theorem coaugProj_apply (c : C) :
    coaugProj R C c = c - counit (R := R) c • coaugUnit R C := (rfl)

/-- The counit vanishes on every image `coaugProj R C c`. -/
theorem counit_coaugProj_apply (c : C) :
    counit (R := R) (coaugProj R C c) = 0 := by simp

/-- `coaugProj R C` annihilates the distinguished group-like unit `coaugUnit R C`. -/
theorem coaugProj_coaugUnit : coaugProj R C (coaugUnit R C) = 0 := by simp

/-- `coaugProj R C` annihilates every element `Coaugmented.coaug r` in the image of the
coaugmentation. -/
theorem coaugProj_coaug_apply (r : R) :
    coaugProj R C (Coaugmented.coaug (R := R) (C := C) r) = 0 := by simp

/-- `coaugProj R C` fixes `c` if and only if `c ∈ ker ε`. -/
theorem coaugProj_eq_self_iff_mem_ker_counit {c : C} :
    coaugProj R C c = c ↔ c ∈ LinearMap.ker (counit (R := R) (A := C)) := by
  rw [coaugProj_apply, sub_eq_self, LinearMap.mem_ker]
  exact ⟨fun h ↦ by simpa using congrArg (counit (R := R) (A := C)) h, fun h ↦ by simp [h]⟩

/-- `coaugProj R C` is an idempotent linear endomorphism (`π ∘ π = π`). -/
@[simp] theorem coaugProj_comp_coaugProj :
    coaugProj R C ∘ₗ coaugProj R C = coaugProj R C := by ext c; simp

/-- The linear range of `coaugProj R C` is the augmentation kernel `ker ε`. -/
theorem range_coaugProj :
    LinearMap.range (coaugProj R C) = LinearMap.ker (counit (R := R) (A := C)) := by
  ext c
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ counit_coaugProj_apply R C x, fun hc ↦ ⟨c, by simp [hc]⟩⟩

/-- The kernel of `coaugProj R C` is the linear range of the coaugmentation `η : R →ₗc[R] C`. -/
theorem ker_coaugProj :
    LinearMap.ker (coaugProj R C) =
      LinearMap.range (Coaugmented.coaug (R := R) (C := C)).toLinearMap := by
  ext c
  simp only [LinearMap.mem_ker, coaugProj_apply, sub_eq_zero, LinearMap.mem_range,
    CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass, coaug_apply]
  exact ⟨fun hc ↦ ⟨counit (R := R) c, hc.symm⟩, fun ⟨r, hr⟩ ↦ by simp [← hr]⟩

/-- The kernel of `coaugProj R C` equals the scalar line `R ∙ coaugUnit R C`. -/
theorem ker_coaugProj_eq_span_coaugUnit :
    LinearMap.ker (coaugProj R C) = R ∙ coaugUnit R C := by
  ext c
  rw [ker_coaugProj, LinearMap.mem_range, Submodule.mem_span_singleton]
  simp [coaug_apply]

/-- Canonical direct-sum decomposition `C ≃ₗ[R] R × ker ε` of a coaugmented `R`-coalgebra, sending
`c` to `(ε(c), π(c))` with inverse `(r, x) ↦ η(r) + x`. -/
def coaugSplitEquiv : C ≃ₗ[R] R × LinearMap.ker (counit (R := R) (A := C)) where
  toFun c :=
    (counit (R := R) c,
      ⟨coaugProj R C c, LinearMap.mem_ker.mpr (counit_coaugProj_apply R C c)⟩)
  map_add' x y :=
    Prod.ext (map_add (counit (R := R)) x y) (Subtype.ext (map_add (coaugProj R C) x y))
  map_smul' r x :=
    Prod.ext (map_smul (counit (R := R)) r x) (Subtype.ext (map_smul (coaugProj R C) r x))
  invFun p := Coaugmented.coaug (R := R) (C := C) p.1 + (p.2 : C)
  left_inv c := by simp
  right_inv := fun ⟨r, ⟨x, hx⟩⟩ ↦ by
    have hx0 : counit (R := R) x = 0 := LinearMap.mem_ker.mp hx
    ext <;> simp [hx0]

/-- Forward evaluation of `Coalgebra.coaugSplitEquiv R C` sends `c` to `(ε(c), π(c))`. -/
@[simp, grind =] theorem coaugSplitEquiv_apply (c : C) :
    coaugSplitEquiv R C c =
      (counit (R := R) c,
        ⟨coaugProj R C c, LinearMap.mem_ker.mpr (counit_coaugProj_apply R C c)⟩) := (rfl)

/-- Inverse evaluation of `Coalgebra.coaugSplitEquiv R C` sends `p` to `η(p.1) + p.2`. -/
@[simp, grind =] theorem coaugSplitEquiv_symm_apply
    (p : R × LinearMap.ker (counit (R := R) (A := C))) :
    (coaugSplitEquiv R C).symm p = Coaugmented.coaug (R := R) (C := C) p.1 + (p.2 : C) := (rfl)

/-- In a coaugmented `R`-coalgebra, the augmentation kernel `ker ε` is a coideal of `C` (indeed,
`ε : C →ₗc[R] R` is split surjective). -/
instance instIsCoidealKerCounitOfCoaugmented :
    (LinearMap.ker (counit (R := R) (A := C))).IsCoideal :=
  PaperLib.CoalgHom.isCoideal_ker_of_surjective (f := counitCoalgHom R C)
    (coaug_leftInverse_counit R C).surjective

/-- The reduced coproduct `Δ̄ : C →ₗ[R] C ⊗[R] C` of a coaugmented `R`-coalgebra, given by
`Δ̄(c) = Δ(c) - e ⊗ₜ c - c ⊗ₜ e`. -/
def reducedComul : C →ₗ[R] C ⊗[R] C :=
  comul (R := R) (A := C) - _root_.TensorProduct.mk R C C (coaugUnit R C) -
    (_root_.TensorProduct.mk R C C).flip (coaugUnit R C)

/-- Definitional unfolding of `Coalgebra.reducedComul`. -/
theorem reducedComul_def :
    reducedComul R C =
      comul (R := R) (A := C) - _root_.TensorProduct.mk R C C (coaugUnit R C) -
        (_root_.TensorProduct.mk R C C).flip (coaugUnit R C) := (rfl)

/-- Evaluation of `Coalgebra.reducedComul R C` on `c` equals `Δ(c) - e ⊗ₜ c - c ⊗ₜ e`. -/
@[simp, grind =] theorem reducedComul_apply (c : C) :
    reducedComul R C c =
      comul (R := R) c - coaugUnit R C ⊗ₜ[R] c - c ⊗ₜ[R] coaugUnit R C := (rfl)

/-- Evaluating `reducedComul R C` on the coaugmentation unit `e = η(1)` gives `- (e ⊗ₜ e)`. -/
theorem reducedComul_coaugUnit :
    reducedComul R C (coaugUnit R C) = -(coaugUnit R C ⊗ₜ[R] coaugUnit R C) := by
  simp [reducedComul_apply, sub_self, zero_sub]

/-- On any `c ∈ ker ε`, the reduced coproduct agrees with `(π ⊗ π)(Δ(c))`. -/
theorem reducedComul_eq_map_coaugProj_of_mem_ker_counit {c : C}
    (hc : c ∈ LinearMap.ker (counit (R := R) (A := C))) :
    reducedComul R C c =
      _root_.TensorProduct.map (coaugProj R C) (coaugProj R C) (comul (R := R) c) := by
  have hc0 : counit (R := R) c = 0 := LinearMap.mem_ker.mp hc
  let rep := Coalgebra.Repr.arbitrary R c
  have hmap : _root_.TensorProduct.map (coaugProj R C) (coaugProj R C) (comul (R := R) c) =
      ∑ i ∈ rep.index, (rep.left i ⊗ₜ[R] rep.right i -
        (counit (R := R) (rep.left i) • coaugUnit R C) ⊗ₜ[R] rep.right i -
        rep.left i ⊗ₜ[R] (counit (R := R) (rep.right i) • coaugUnit R C) +
        (counit (R := R) (rep.left i) • coaugUnit R C) ⊗ₜ[R]
          (counit (R := R) (rep.right i) • coaugUnit R C)) := by
    rw [← rep.eq, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [_root_.TensorProduct.map_tmul, coaugProj_apply, _root_.TensorProduct.sub_tmul,
      _root_.TensorProduct.tmul_sub]
    abel
  have h1 : ∑ i ∈ rep.index, (counit (R := R) (rep.left i) • coaugUnit R C) ⊗ₜ[R] rep.right i =
      coaugUnit R C ⊗ₜ[R] c := by
    conv_rhs => rw [← Coalgebra.sum_counit_smul rep, _root_.TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ _root_.TensorProduct.smul_tmul ..
  have h2 : ∑ i ∈ rep.index, rep.left i ⊗ₜ[R] (counit (R := R) (rep.right i) • coaugUnit R C) =
      c ⊗ₜ[R] coaugUnit R C := by
    conv_rhs => rw [← Coalgebra.sum_smul_counit rep, _root_.TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun i _ ↦
      (_root_.TensorProduct.tmul_smul ..).trans (_root_.TensorProduct.smul_tmul' ..)
  have h3 : ∑ i ∈ rep.index, (counit (R := R) (rep.left i) • coaugUnit R C) ⊗ₜ[R]
        (counit (R := R) (rep.right i) • coaugUnit R C) = 0 := by
    have hsum : ∑ i ∈ rep.index, (counit (R := R) (rep.left i) * counit (R := R) (rep.right i)) •
          (coaugUnit R C ⊗ₜ[R] coaugUnit R C) =
        counit (R := R) c • (coaugUnit R C ⊗ₜ[R] coaugUnit R C) := by
      rw [← Finset.sum_smul]
      congr 1
      conv_rhs => rw [← Coalgebra.sum_counit_smul rep, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (hsum.trans (by rw [hc0, zero_smul]))
    rw [_root_.TensorProduct.tmul_smul, ← _root_.TensorProduct.smul_tmul',
      smul_smul, mul_comm, _root_.TensorProduct.smul_tmul']
  rw [hmap, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    rep.eq, h1, h2, h3, add_zero, ← reducedComul_apply]

/-- For every `c ∈ ker ε`, the reduced coproduct `reducedComul R C c` lies in the image of
`ker ε ⊗[R] ker ε → C ⊗[R] C`. -/
theorem reducedComul_mem_range_ker_counit {c : C}
    (hc : c ∈ LinearMap.ker (counit (R := R) (A := C))) :
    reducedComul R C c ∈
      LinearMap.range (_root_.TensorProduct.map
        (LinearMap.ker (counit (R := R) (A := C))).subtype
        (LinearMap.ker (counit (R := R) (A := C))).subtype) := by
  let I := LinearMap.ker (counit (R := R) (A := C))
  let πI : C →ₗ[R] I := (coaugProj R C).codRestrict I fun x ↦
    LinearMap.mem_ker.mpr (counit_coaugProj_apply R C x)
  have hcomp : I.subtype ∘ₗ πI = coaugProj R C := by ext; rfl
  refine ⟨_root_.TensorProduct.map πI πI (comul (R := R) c), ?_⟩
  rw [_root_.TensorProduct.map_map, hcomp,
    ← reducedComul_eq_map_coaugProj_of_mem_ker_counit R C hc]

/-- Coassociativity of the reduced coproduct `reducedComul R C` on all of `C`:
`assoc ∘ (Δ̄ ⊗ id) ∘ Δ̄ = (id ⊗ Δ̄) ∘ Δ̄`. -/
theorem coassoc_reducedComul :
    (_root_.TensorProduct.assoc R C C C).toLinearMap ∘ₗ
        (reducedComul R C).rTensor C ∘ₗ reducedComul R C =
      (reducedComul R C).lTensor C ∘ₗ reducedComul R C := by
  ext c
  let rep := Coalgebra.Repr.arbitrary R c
  let α := (_root_.TensorProduct.assoc R C C C).toLinearMap
  have hL : α ((reducedComul R C).rTensor C (comul (R := R) c)) =
      α ((comul (R := R)).rTensor C (comul (R := R) c)) - coaugUnit R C ⊗ₜ[R] comul (R := R) c -
      ∑ i ∈ rep.index, rep.left i ⊗ₜ[R] (coaugUnit R C ⊗ₜ[R] rep.right i) := by
    rw [← rep.eq, map_sum, map_sum, _root_.TensorProduct.tmul_sum, map_sum, map_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [α, LinearMap.rTensor_tmul, reducedComul_apply, _root_.TensorProduct.sub_tmul]
  have hR : (reducedComul R C).lTensor C (comul (R := R) c) =
      (comul (R := R)).lTensor C (comul (R := R) c) -
      ∑ i ∈ rep.index, rep.left i ⊗ₜ[R] (coaugUnit R C ⊗ₜ[R] rep.right i) -
      ∑ i ∈ rep.index, rep.left i ⊗ₜ[R] (rep.right i ⊗ₜ[R] coaugUnit R C) := by
    rw [← rep.eq, map_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [LinearMap.lTensor_tmul, reducedComul_apply, _root_.TensorProduct.tmul_sub]
  have hE : α (comul (R := R) c ⊗ₜ[R] coaugUnit R C) =
      ∑ i ∈ rep.index, rep.left i ⊗ₜ[R] (rep.right i ⊗ₜ[R] coaugUnit R C) := by
    rw [← rep.eq, _root_.TensorProduct.sum_tmul, map_sum]; rfl
  simp only [LinearMap.comp_apply, reducedComul_apply, map_sub, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, _root_.TensorProduct.sub_tmul, _root_.TensorProduct.tmul_sub]
  change α ((reducedComul R C).rTensor C (comul (R := R) c)) -
      (α (comul (coaugUnit R C) ⊗ₜ[R] c) - α ((coaugUnit R C ⊗ₜ[R] coaugUnit R C) ⊗ₜ[R] c) -
        α ((coaugUnit R C ⊗ₜ[R] coaugUnit R C) ⊗ₜ[R] c)) -
      (α (comul c ⊗ₜ[R] coaugUnit R C) - α ((coaugUnit R C ⊗ₜ[R] c) ⊗ₜ[R] coaugUnit R C) -
        α ((c ⊗ₜ[R] coaugUnit R C) ⊗ₜ[R] coaugUnit R C)) =
    (reducedComul R C).lTensor C (comul (R := R) c) -
      (coaugUnit R C ⊗ₜ[R] comul c - coaugUnit R C ⊗ₜ[R] (coaugUnit R C ⊗ₜ[R] c) -
        coaugUnit R C ⊗ₜ[R] (c ⊗ₜ[R] coaugUnit R C)) -
      (c ⊗ₜ[R] comul (coaugUnit R C) - c ⊗ₜ[R] (coaugUnit R C ⊗ₜ[R] coaugUnit R C) -
        c ⊗ₜ[R] (coaugUnit R C ⊗ₜ[R] coaugUnit R C))
  rw [hL, hR, hE, comul_coaugUnit]
  simp only [α, LinearEquiv.coe_toLinearMap, _root_.TensorProduct.assoc_tmul,
    Coalgebra.coassoc_apply]
  abel

/-- An element `x` of a coaugmented `R`-coalgebra `(C, η)` with `e = η(1)` is
`(e, e)`-skew-primitive if and only if `x ∈ ker ε` and `reducedComul R C x = 0`. -/
theorem isSkewPrimitiveElem_coaugUnit_iff {x : C} :
    IsSkewPrimitiveElem R (coaugUnit R C) (coaugUnit R C) x ↔
      x ∈ LinearMap.ker (counit (R := R) (A := C)) ∧ reducedComul R C x = 0 := by
  rw [isSkewPrimitiveElem_iff, LinearMap.mem_ker, reducedComul_apply, sub_sub, sub_eq_zero]

end CoaugmentedRing

end Coalgebra

/-! ### 6. Non-vacuity and sharpness witnesses on `[Nontrivial]` carriers -/

section NonVacuity

namespace Finsupp

/-- Coaugmentation of the nontrivial set-like coalgebra `Fin 2 →₀ ℤ` at `0 : Fin 2`, used by
`[Nontrivial]` coaugmentation witnesses in this module and downstream tensor-coalgebra modules. -/
noncomputable instance instCoaugmentedFinTwoInt :
    Coalgebra.Coaugmented ℤ (Fin 2 →₀ ℤ) where
  coaug := (Finsupp.singleGroupLike ℤ (0 : Fin 2)).toCoalgHom

/-- Active `[Nontrivial]` witness for coaugmented coalgebras and
`isSkewPrimitiveElem_coaugUnit_iff`: in `Fin 2 →₀ ℤ` coaugmented at `0`, the difference
`single 1 1 - single 0 1` lies in `ker ε` with non-vanishing reduced coproduct, so it is not
`(e, e)`-skew-primitive. -/
theorem exists_ker_counit_reducedComul_ne_zero_fin_two_int :
    ∃ c : Fin 2 →₀ ℤ,
      c ∈ LinearMap.ker (Coalgebra.counit (R := ℤ) (A := Fin 2 →₀ ℤ)) ∧
      Coalgebra.reducedComul ℤ (Fin 2 →₀ ℤ) c ≠ 0 ∧
      ¬ Coalgebra.IsSkewPrimitiveElem ℤ (Coalgebra.coaugUnit ℤ (Fin 2 →₀ ℤ))
          (Coalgebra.coaugUnit ℤ (Fin 2 →₀ ℤ)) c := by
  have hne :
      Coalgebra.reducedComul ℤ (Fin 2 →₀ ℤ) (Finsupp.single 1 1 - Finsupp.single 0 1) ≠ 0 := by
    intro hred
    have he : Coalgebra.coaugUnit ℤ (Fin 2 →₀ ℤ) = Finsupp.single 0 1 := by
      rw [Coalgebra.coaugUnit_def]; exact one_smul ℤ (Finsupp.single (0 : Fin 2) (1 : ℤ))
    let pair11 : ((Fin 2 →₀ ℤ) ⊗[ℤ] (Fin 2 →₀ ℤ)) →ₗ[ℤ] ℤ :=
      (_root_.TensorProduct.lid ℤ ℤ).toLinearMap ∘ₗ
        _root_.TensorProduct.map (FunLike.evalLinearMap ℤ (Fin 2 →₀ ℤ) (1 : Fin 2))
          (FunLike.evalLinearMap ℤ (Fin 2 →₀ ℤ) (1 : Fin 2))
    have hp (i j : Fin 2) :
        pair11 (Finsupp.single i (1 : ℤ) ⊗ₜ[ℤ] Finsupp.single j (1 : ℤ)) =
          (Finsupp.single i (1 : ℤ) 1) * (Finsupp.single j (1 : ℤ) 1) := by
      change (_root_.TensorProduct.lid ℤ ℤ) ((Finsupp.single i (1 : ℤ) 1) ⊗ₜ[ℤ]
        (Finsupp.single j (1 : ℤ) 1)) = _; simp
    have hs01 : (Finsupp.single (0 : Fin 2) (1 : ℤ)) (1 : Fin 2) = 0 :=
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)
    have h11 : pair11 (Finsupp.single 1 1 ⊗ₜ[ℤ] Finsupp.single 1 1) = 1 := by rw [hp]; simp
    have h01 : pair11 (Finsupp.single 0 1 ⊗ₜ[ℤ] Finsupp.single 1 1) = 0 := by simp [hp, hs01]
    have h10 : pair11 (Finsupp.single 1 1 ⊗ₜ[ℤ] Finsupp.single 0 1) = 0 := by simp [hp, hs01]
    have h00 : pair11 (Finsupp.single 0 1 ⊗ₜ[ℤ] Finsupp.single 0 1) = 0 := by simp [hp, hs01]
    have happ := congrArg pair11 hred
    rw [Coalgebra.reducedComul_apply, he, _root_.TensorProduct.tmul_sub,
      _root_.TensorProduct.sub_tmul] at happ
    simp only [map_sub, map_zero, Finsupp.comul_single, CommSemiring.comul_apply,
      _root_.TensorProduct.map_tmul, Finsupp.lsingle_apply, h11, h01, h10, h00] at happ
    norm_num at happ
  refine ⟨Finsupp.single 1 1 - Finsupp.single 0 1, ?_, hne, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, Finsupp.counit_single, Finsupp.counit_single, sub_self]
  · rw [Coalgebra.isSkewPrimitiveElem_coaugUnit_iff]; exact fun h ↦ hne h.2

/-- Sharpness witness for connected prime spectrum in `isGroupLikeElem_iff_existsUnique_single_one`:
over the disconnected ring `ℤ × ℤ`, the element `single 0 (1, 0) + single 1 (0, 1)` in
`Fin 2 →₀ (ℤ × ℤ)` is group-like even though it is not of the form `single x 1` for any `x`. -/
theorem exists_isGroupLikeElem_not_single_one_prod_int :
    ∃ f : Fin 2 →₀ (ℤ × ℤ),
      IsGroupLikeElem (ℤ × ℤ) f ∧ ∀ x : Fin 2, f ≠ Finsupp.single x 1 := by
  let e₀ : ℤ × ℤ := (1, 0)
  let e₁ : ℤ × ℤ := (0, 1)
  refine ⟨Finsupp.single 0 e₀ + Finsupp.single 1 e₁, ⟨by simp [e₀, e₁, Prod.ext_iff], ?_⟩, ?_⟩
  · have hidem {i : Fin 2} {u : ℤ × ℤ} (hu : u * u = u) :
        Finsupp.single i (1 : ℤ × ℤ) ⊗ₜ[ℤ × ℤ] Finsupp.single i u =
          Finsupp.single i u ⊗ₜ[ℤ × ℤ] Finsupp.single i u := by
      have hsu : Finsupp.single i u = u • Finsupp.single i (1 : ℤ × ℤ) := by
        simp [Finsupp.smul_single]
      conv_lhs => rw [hsu, _root_.TensorProduct.tmul_smul, ← hu, mul_smul,
        ← _root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul']
      rw [← hsu]
    have horth {i j : Fin 2} {u v : ℤ × ℤ} (huv : u * v = 0) :
        Finsupp.single i u ⊗ₜ[ℤ × ℤ] Finsupp.single j v = 0 := by
      have hu : Finsupp.single i u = u • Finsupp.single i (1 : ℤ × ℤ) := by
        simp [Finsupp.smul_single]
      have hv : Finsupp.single j v = v • Finsupp.single j (1 : ℤ × ℤ) := by
        simp [Finsupp.smul_single]
      rw [hu, hv, ← _root_.TensorProduct.smul_tmul', _root_.TensorProduct.tmul_smul,
        smul_smul, huv, zero_smul]
    rw [map_add, Finsupp.comul_single, Finsupp.comul_single]
    simp only [CommSemiring.comul_apply, _root_.TensorProduct.map_tmul, Finsupp.lsingle_apply,
      _root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul]
    rw [hidem (by ext <;> simp [e₀] : e₀ * e₀ = e₀), hidem (by ext <;> simp [e₁] : e₁ * e₁ = e₁),
      horth (i := 0) (j := 1) (by ext <;> simp [e₀, e₁] : e₀ * e₁ = 0),
      horth (i := 1) (j := 0) (by ext <;> simp [e₀, e₁] : e₁ * e₀ = 0), add_zero, zero_add]
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simpa [e₀, e₁] using congrArg (fun f : Fin 2 →₀ (ℤ × ℤ) ↦ (f 0).2) hx
    · have hx1 : x = 1 := by omega
      subst hx1; simpa [e₀, e₁] using congrArg (fun f : Fin 2 →₀ (ℤ × ℤ) ↦ (f 1).1) hx

end Finsupp

end NonVacuity

end
