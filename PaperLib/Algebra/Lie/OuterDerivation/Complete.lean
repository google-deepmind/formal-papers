module

public import PaperLib.Algebra.Lie.OuterDerivation.Characteristic
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Cohomology.LowDegree
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import TauCeti.Algebra.Lie.Derivation.Cocycle

/-!
# Derivation Functoriality, First Cohomology, Complete Lie Algebras, and Witnesses

This module develops functorial transport of derivations and outer derivations along Lie
isomorphisms, the canonical identification `OuterDerivation R L ≃ₗ[R] H¹(L, L)`, characterizations
and rigid direct-sum splittings of complete Lie algebras and complete ideals, holomorph splitting
for complete Lie algebras, and domain-authentic `[Nontrivial R]` witnesses on `AffineLine` and
`heisenberg` over any commutative ring `R`.

## Main declarations

* `LieEquiv.derivationCongr`, `LieEquiv.map_innerIdeal_derivationCongr`,
  `LieEquiv.outerDerivationCongr`, `LieDerivation.equivOneCocycle`,
  `LieDerivation.outerEquivFirstCohomology`: functoriality and `H¹(L, L)` isomorphism.
* `LieAlgebra.isComplete_iff_bijective_ad`, `LieAlgebra.isComplete_congr`,
  `LieAlgebra.adEquivOfIsComplete`, `LieAlgebra.instSubsingletonOuterDerivationOfIsComplete`,
  `LieAlgebra.instSubsingletonFirstCohomologyOfIsComplete`: characterizations of completeness.
* `LieIdeal.centralizer`, `LieIdeal.completeProj`, `LieIdeal.centralizerProj`,
  `LieIdeal.isCompl_centralizer`, `LieIdeal.isCompl_toSubmodule_centralizer`,
  `LieIdeal.completeProdCentralizerEquiv`, `LieAlgebra.holomorphEquivProdOfIsComplete`: centralizer
  of an ideal, rigid direct-product splitting of complete ideals, and holomorph splitting.
* `TauCeti.LieAlgebra.AffineLine.instIsComplete`, `TauCeti.LieAlgebra.AffineLine.instNontrivial`,
  `TauCeti.heisenbergXZIdeal`, `TauCeti.not_isCharacteristic_heisenbergXZIdeal`,
  `TauCeti.heisenbergGradingDerivation`, `TauCeti.outerMk_heisenbergGradingDerivation_ne_zero`,
  `TauCeti.instNontrivialOuterDerivationHeisenberg`, `TauCeti.not_isComplete_heisenberg`:
  domain-authentic positive and negative witnesses over any nontrivial commutative ring.
-/

public section

/-! ### 1. Transport along Lie equivalences and cohomological identification -/

namespace LieEquiv
section DerivationCongr
variable {R L L' L'' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L'] [LieRing L''] [LieAlgebra R L'']
private def conjDerivation (e : L ≃ₗ⁅R⁆ L') (D : LieDerivation R L L) : LieDerivation R L' L' where
  toLinearMap := e.toLinearEquiv.conj D.toLinearMap
  leibniz' x y := by
    change e (D (e.symm ⁅x, y⁆)) = ⁅x, e (D (e.symm y))⁆ - ⁅y, e (D (e.symm x))⁆
    rw [e.symm.map_lie, D.apply_lie_eq_sub, map_sub, e.map_lie, e.map_lie,
      e.apply_symm_apply, e.apply_symm_apply]

/-- An `R`-Lie algebra isomorphism `e : L ≃ₗ⁅R⁆ L'` conjugates derivations via
`D ↦ e ∘ D ∘ e.symm`, inducing an `R`-Lie algebra isomorphism
`LieDerivation R L L ≃ₗ⁅R⁆ LieDerivation R L' L'`. -/
def derivationCongr (e : L ≃ₗ⁅R⁆ L') :
    LieDerivation R L L ≃ₗ⁅R⁆ LieDerivation R L' L' where
  toFun := conjDerivation e
  invFun := conjDerivation e.symm
  map_add' D₁ D₂ := by ext x; exact map_add e (D₁ (e.symm x)) (D₂ (e.symm x))
  map_smul' r D := by ext x; exact map_smul e r (D (e.symm x))
  map_lie' {D₁ D₂} := by
    ext x
    change e (D₁ (D₂ (e.symm x)) - D₂ (D₁ (e.symm x))) =
      e (D₁ (e.symm (e (D₂ (e.symm x))))) - e (D₂ (e.symm (e (D₁ (e.symm x)))))
    rw [e.symm_apply_apply, e.symm_apply_apply, map_sub]
  left_inv D := by
    ext x; change e.symm (e (D (e.symm (e x)))) = D x; rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv D := by
    ext x; change e (e.symm (D (e (e.symm x)))) = D x; rw [e.apply_symm_apply, e.apply_symm_apply]

@[simp, grind =] theorem derivationCongr_apply (e : L ≃ₗ⁅R⁆ L') (D : LieDerivation R L L)
    (x : L') : e.derivationCongr D x = e (D (e.symm x)) := (rfl)

@[simp, grind =] theorem derivationCongr_symm (e : L ≃ₗ⁅R⁆ L') :
    e.derivationCongr.symm = e.symm.derivationCongr := (rfl)

/-- Explicit inverse evaluation of `LieEquiv.derivationCongr`. -/
theorem derivationCongr_symm_apply (e : L ≃ₗ⁅R⁆ L') (D : LieDerivation R L' L') (x : L) :
    e.derivationCongr.symm D x = e.symm (D (e x)) := (rfl)

@[simp, grind =] theorem derivationCongr_ad (e : L ≃ₗ⁅R⁆ L') (x : L) :
    e.derivationCongr (LieDerivation.ad R L x) = LieDerivation.ad R L' (e x) := by
  ext y
  rw [derivationCongr_apply, LieDerivation.ad_apply_apply, LieDerivation.ad_apply_apply,
    e.map_lie, e.apply_symm_apply]

@[simp] theorem derivationCongr_refl :
    (LieEquiv.refl : L ≃ₗ⁅R⁆ L).derivationCongr = LieEquiv.refl := by ext D x; rfl

@[simp] theorem derivationCongr_trans (e₁ : L ≃ₗ⁅R⁆ L') (e₂ : L' ≃ₗ⁅R⁆ L'') :
    (e₁.trans e₂).derivationCongr = e₁.derivationCongr.trans e₂.derivationCongr := by ext D x; rfl

/-- Conjugation of derivations by a Lie algebra isomorphism `e : L ≃ₗ⁅R⁆ L'` carries
`LieDerivation.innerIdeal R L` onto `LieDerivation.innerIdeal R L'`. -/
@[simp] theorem map_innerIdeal_derivationCongr (e : L ≃ₗ⁅R⁆ L') :
    (LieDerivation.innerIdeal R L).map e.derivationCongr.toLieHom =
      LieDerivation.innerIdeal R L' := by
  refine LieIdeal.map_of_image ?_; ext D'
  simp only [Set.mem_image, SetLike.mem_coe, LieEquiv.coe_toLieHom,
    LieDerivation.mem_innerIdeal_iff]
  exact ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨e x, (e.derivationCongr_ad x).symm⟩,
    by rintro ⟨y, rfl⟩; exact ⟨LieDerivation.ad R L (e.symm y), ⟨e.symm y, rfl⟩, by simp⟩⟩

private def outerDerivationHom (e : L ≃ₗ⁅R⁆ L') :
    LieDerivation.OuterDerivation R L →ₗ⁅R⁆ LieDerivation.OuterDerivation R L' :=
  (LieDerivation.innerIdeal R L).liftQ
    ((LieDerivation.outerMk R L').comp e.derivationCongr.toLieHom) <| by
      intro D hD; rw [LieHom.mem_ker, LieHom.comp_apply]
      obtain ⟨x, rfl⟩ := LieDerivation.mem_innerIdeal_iff.mp hD; simp

private lemma outerDerivationHom_outerMk (e : L ≃ₗ⁅R⁆ L') (D : LieDerivation R L L) :
    outerDerivationHom e (LieDerivation.outerMk R L D) =
      LieDerivation.outerMk R L' (e.derivationCongr D) := by
  rw [LieDerivation.outerMk_def]
  exact (LieDerivation.innerIdeal R L).liftQ_apply _ _ D

private lemma outerDerivationHom_comp_symm (e : L ≃ₗ⁅R⁆ L')
    (q : LieDerivation.OuterDerivation R L) :
    outerDerivationHom e.symm (outerDerivationHom e q) = q := by
  obtain ⟨D, rfl⟩ := LieDerivation.outerMk_surjective R L q
  rw [outerDerivationHom_outerMk, outerDerivationHom_outerMk]
  simp only [← derivationCongr_symm, LieEquiv.symm_apply_apply]

/-- Transport of outer derivation Lie algebras along an `R`-Lie algebra isomorphism
`e : L ≃ₗ⁅R⁆ L'`. -/
def outerDerivationCongr (e : L ≃ₗ⁅R⁆ L') :
    LieDerivation.OuterDerivation R L ≃ₗ⁅R⁆ LieDerivation.OuterDerivation R L' where
  __ := outerDerivationHom e
  invFun := outerDerivationHom e.symm
  left_inv := outerDerivationHom_comp_symm e
  right_inv q := by simpa using outerDerivationHom_comp_symm e.symm q

@[simp, grind =] theorem outerDerivationCongr_outerMk (e : L ≃ₗ⁅R⁆ L') (D : LieDerivation R L L) :
    e.outerDerivationCongr (LieDerivation.outerMk R L D) =
      LieDerivation.outerMk R L' (e.derivationCongr D) :=
  outerDerivationHom_outerMk e D

@[simp, grind =] theorem outerDerivationCongr_symm (e : L ≃ₗ⁅R⁆ L') :
    e.outerDerivationCongr.symm = e.symm.outerDerivationCongr := (rfl)

@[simp] theorem outerDerivationCongr_refl :
    (LieEquiv.refl : L ≃ₗ⁅R⁆ L).outerDerivationCongr = LieEquiv.refl := by
  refine LieEquiv.ext fun q ↦ ?_; obtain ⟨D, rfl⟩ := LieDerivation.outerMk_surjective R L q; simp

@[simp] theorem outerDerivationCongr_trans (e₁ : L ≃ₗ⁅R⁆ L') (e₂ : L' ≃ₗ⁅R⁆ L'') :
    (e₁.trans e₂).outerDerivationCongr =
      e₁.outerDerivationCongr.trans e₂.outerDerivationCongr := by
  refine LieEquiv.ext fun q ↦ ?_; obtain ⟨D, rfl⟩ := LieDerivation.outerMk_surjective R L q; simp
end DerivationCongr
end LieEquiv

namespace LieDerivation
section Cohomology
open _root_.LieModule.Cohomology TauCeti.LieModule.Cohomology
variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Canonical `R`-linear isomorphism between Lie derivations `LieDerivation R L M` and degree-one
Chevalley--Eilenberg cocycles `TauCeti.LieModule.Cohomology.oneCocycle R L M`. -/
def equivOneCocycle : LieDerivation R L M ≃ₗ[R] oneCocycle R L M where
  toFun D := ⟨D.toLinearMap, (mem_oneCocycle_iff R L M).mpr fun x y ↦ D.apply_lie_eq_sub x y⟩
  invFun f := ofD₁₂EqZero f.val <| by
    ext x y; change ⁅x, f.val y⁆ - ⁅y, f.val x⁆ - f.val ⁅x, y⁆ = 0
    rw [oneCocycle_apply_lie R L M f x y, sub_self]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv D := by
    ext x; exact congrFun (coe_ofD₁₂EqZero (R := R) (L := L) (M := M) D.toLinearMap _) x
  right_inv f := by
    apply Subtype.ext; ext x; exact congrFun (coe_ofD₁₂EqZero (R := R) (L := L) (M := M) f.val _) x

@[simp, grind =] theorem coe_equivOneCocycle_apply (D : LieDerivation R L M) (x : L) :
    (equivOneCocycle R L M D).val x = D x := (rfl)

@[simp, grind =] theorem equivOneCocycle_symm_apply (f : oneCocycle R L M) (x : L) :
    (equivOneCocycle R L M).symm f x = f.val x :=
  congrFun (coe_ofD₁₂EqZero (R := R) (L := L) (M := M) f.val _) x

@[simp] theorem equivOneCocycle_ad (x : L) :
    equivOneCocycle R L L (LieDerivation.ad R L x) = d₀₁Cocycle R L L (-x) := by
  apply Subtype.ext; ext y
  rw [coe_equivOneCocycle_apply, d₀₁Cocycle_coe, d₀₁_apply]; simp [lie_skew]

@[simp] theorem equivOneCocycle_symm_d₀₁Cocycle (x : L) :
    (equivOneCocycle R L L).symm (d₀₁Cocycle R L L x) = LieDerivation.ad R L (-x) := by
  ext y; rw [equivOneCocycle_symm_apply, d₀₁Cocycle_coe, d₀₁_apply]; simp [lie_skew]

/-- **Cohomological identification of outer derivations**: for any `R`-Lie algebra `L` viewed as a
module over itself via the adjoint action, `OuterDerivation R L` is canonically `R`-linearly
isomorphic to `TauCeti.LieModule.Cohomology.firstCohomology R L L`. -/
def outerEquivFirstCohomology : OuterDerivation R L ≃ₗ[R] firstCohomology R L L where
  toFun := (innerIdeal R L).toSubmodule.liftQ
    ((firstCohomologyMk R L L).comp (equivOneCocycle R L L).toLinearMap) <| by
      intro D hD; rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      obtain ⟨x, rfl⟩ := mem_innerIdeal_iff.mp hD
      rw [equivOneCocycle_ad, firstCohomologyMk_d₀₁Cocycle]
  invFun := firstCohomologyLift R L L
    ((outerMk R L).toLinearMap.comp (equivOneCocycle R L L).symm.toLinearMap) (fun x ↦ by simp)
  map_add' q₁ q₂ := map_add _ q₁ q₂
  map_smul' r q := map_smul _ r q
  left_inv q := by
    obtain ⟨D, rfl⟩ := outerMk_surjective R L q
    have hq : (innerIdeal R L).toSubmodule.liftQ
        ((firstCohomologyMk R L L).comp (equivOneCocycle R L L).toLinearMap)
        (by
          intro D hD; rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          obtain ⟨x, rfl⟩ := mem_innerIdeal_iff.mp hD
          rw [equivOneCocycle_ad, firstCohomologyMk_d₀₁Cocycle])
        (outerMk R L D) = firstCohomologyMk R L L (equivOneCocycle R L L D) := by
      rw [outerMk_def]; rfl
    rw [hq, firstCohomologyLift_mk]
    simp
  right_inv c := by
    obtain ⟨f, rfl⟩ := firstCohomologyMk_surjective R L L c; rw [firstCohomologyLift_mk]
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        outerMk_def]
    change (innerIdeal R L).toSubmodule.liftQ _ _
      (Submodule.Quotient.mk ((equivOneCocycle R L L).symm f)) = firstCohomologyMk R L L f; simp

@[simp, grind =] theorem outerEquivFirstCohomology_outerMk (D : LieDerivation R L L) :
    outerEquivFirstCohomology R L (outerMk R L D) =
      firstCohomologyMk R L L (equivOneCocycle R L L D) := by
  rw [outerMk_def]; rfl

@[simp, grind =] theorem outerEquivFirstCohomology_symm_mk (f : oneCocycle R L L) :
    (outerEquivFirstCohomology R L).symm (firstCohomologyMk R L L f) =
      outerMk R L ((equivOneCocycle R L L).symm f) :=
  firstCohomologyLift_mk R L L _ _ f
end Cohomology
end LieDerivation

/-! ### 2. Complete Lie algebras and rigid direct-sum decomposition of complete ideals -/

namespace LieAlgebra
section CompleteCharacterization
variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An `R`-Lie algebra `L` is complete if and only if the adjoint homomorphism
`LieDerivation.ad R L : L →ₗ⁅R⁆ LieDerivation R L L` is bijective. -/
theorem isComplete_iff_bijective_ad :
    LieAlgebra.IsComplete R L ↔ Function.Bijective (LieDerivation.ad R L) := by
  rw [isComplete_iff, Function.Bijective, ← LieHom.ker_eq_bot, LieDerivation.ad_ker_eq_center]

private lemma bijective_ad_of_lieEquiv {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (e : L ≃ₗ⁅R⁆ L') (hL : Function.Bijective (LieDerivation.ad R L)) :
    Function.Bijective (LieDerivation.ad R L') := by
  have hbij : Function.Bijective
      (fun x : L' ↦ e.derivationCongr (LieDerivation.ad R L (e.symm x))) :=
    e.derivationCongr.bijective.comp (hL.comp e.symm.bijective)
  have heq : (fun x : L' ↦ e.derivationCongr (LieDerivation.ad R L (e.symm x))) =
      LieDerivation.ad R L' := by ext x y; simp
  rwa [heq] at hbij

/-- Transport of completeness along an `R`-Lie algebra isomorphism `e : L ≃ₗ⁅R⁆ L'`. -/
theorem isComplete_congr {L' : Type*} [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') :
    LieAlgebra.IsComplete R L ↔ LieAlgebra.IsComplete R L' := by
  rw [isComplete_iff_bijective_ad, isComplete_iff_bijective_ad]
  exact ⟨bijective_ad_of_lieEquiv R L e, bijective_ad_of_lieEquiv R L' e.symm⟩

/-- For a complete `R`-Lie algebra `L`, `LieDerivation.ad R L` promotes to a canonical `R`-Lie
algebra isomorphism `L ≃ₗ⁅R⁆ LieDerivation R L L`. -/
noncomputable def adEquivOfIsComplete [LieAlgebra.IsComplete R L] :
    L ≃ₗ⁅R⁆ LieDerivation R L L :=
  LieEquiv.ofBijective (LieDerivation.ad R L)
    ((isComplete_iff_bijective_ad R L).mp inferInstance)

@[simp, grind =] theorem adEquivOfIsComplete_apply [LieAlgebra.IsComplete R L] (x : L) :
    adEquivOfIsComplete R L x = LieDerivation.ad R L x := (rfl)

/-- Applying `LieDerivation.ad R L` to `(adEquivOfIsComplete R L).symm D` recovers `D`. -/
theorem ad_adEquivOfIsComplete_symm [LieAlgebra.IsComplete R L] (D : LieDerivation R L L) :
    LieDerivation.ad R L ((adEquivOfIsComplete R L).symm D) = D :=
  (adEquivOfIsComplete R L).apply_symm_apply D

@[simp, grind =] theorem adEquivOfIsComplete_symm_ad [LieAlgebra.IsComplete R L] (x : L) :
    (adEquivOfIsComplete R L).symm (LieDerivation.ad R L x) = x :=
  (adEquivOfIsComplete R L).symm_apply_apply x

/-- Every complete Lie algebra has trivial outer derivation Lie algebra. -/
instance instSubsingletonOuterDerivationOfIsComplete [LieAlgebra.IsComplete R L] :
    Subsingleton (LieDerivation.OuterDerivation R L) := by
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  obtain ⟨D₁, rfl⟩ := LieDerivation.outerMk_surjective R L q₁
  obtain ⟨D₂, rfl⟩ := LieDerivation.outerMk_surjective R L q₂
  obtain ⟨x₁, rfl⟩ := LieAlgebra.IsComplete.ad_surjective (R := R) (L := L) D₁
  obtain ⟨x₂, rfl⟩ := LieAlgebra.IsComplete.ad_surjective (R := R) (L := L) D₂
  simp

/-- Every complete Lie algebra has trivial first Chevalley--Eilenberg cohomology with adjoint
coefficients. -/
instance instSubsingletonFirstCohomologyOfIsComplete [LieAlgebra.IsComplete R L] :
    Subsingleton (TauCeti.LieModule.Cohomology.firstCohomology R L L) :=
  (LieDerivation.outerEquivFirstCohomology R L).symm.injective.subsingleton
end CompleteCharacterization
end LieAlgebra

namespace LieIdeal
section CompleteSplitting
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The *centralizer* of a Lie ideal `I` in `L`, consisting of all `y : L` satisfying `⁅y, x⁆ = 0`
for every `x ∈ I`. By the Jacobi identity and ideal invariance of `I`, this is a Lie ideal of
`L`. -/
def centralizer (I : LieIdeal R L) : LieIdeal R L where
  carrier := {y : L | ∀ x ∈ I, ⁅y, x⁆ = 0}
  add_mem' {y₁ y₂} hy₁ hy₂ x hx := by rw [add_lie, hy₁ x hx, hy₂ x hx, add_zero]
  zero_mem' x _ := zero_lie x
  smul_mem' r {y} hy x hx := by rw [smul_lie, hy x hx, smul_zero]
  lie_mem {z y} hy x hx := by
    rw [lie_lie, hy x hx, lie_zero, zero_sub, hy ⁅z, x⁆ (I.lie_mem hx), neg_zero]

/-- `I.centralizer` is the kernel of the restricted adjoint homomorphism `LieIdeal.ad I`. -/
theorem centralizer_def (I : LieIdeal R L) : I.centralizer = (LieIdeal.ad I).ker := by
  ext y; change (∀ x ∈ I, ⁅y, x⁆ = 0) ↔ LieIdeal.ad I y = 0; rw [LieDerivation.ext_iff]
  refine ⟨fun hy ⟨x, hx⟩ ↦ Subtype.ext ?_, fun hy x hx ↦ ?_⟩
  · rw [LieIdeal.ad_apply_apply, LieDerivation.zero_apply, ZeroMemClass.coe_zero]; exact hy x hx
  · have h := congrArg Subtype.val (hy ⟨x, hx⟩)
    rwa [LieIdeal.ad_apply_apply, LieDerivation.zero_apply, ZeroMemClass.coe_zero] at h

@[simp, grind =] theorem mem_centralizer_iff (I : LieIdeal R L) {y : L} :
    y ∈ I.centralizer ↔ ∀ x ∈ I, ⁅y, x⁆ = 0 := Iff.rfl

/-- An element of `I.centralizer` has zero bracket on the left with any element of `I`. -/
theorem lie_eq_zero_of_mem_centralizer {I : LieIdeal R L} {y x : L}
    (hy : y ∈ I.centralizer) (hx : x ∈ I) : ⁅y, x⁆ = 0 := hy x hx

/-- An element of `I` has zero bracket on the left with any element of `I.centralizer`. -/
theorem lie_eq_zero_of_mem_of_mem_centralizer {I : LieIdeal R L} {x y : L}
    (hx : x ∈ I) (hy : y ∈ I.centralizer) : ⁅x, y⁆ = 0 := by
  rw [← lie_skew x y, hy x hx, neg_zero]

/-- If `I` has trivial center as a Lie algebra, then `I ⊓ I.centralizer = ⊥`. -/
@[simp] theorem inf_centralizer_eq_bot_of_center_eq_bot (I : LieIdeal R L)
    (hI : LieAlgebra.center R I = ⊥) : I ⊓ I.centralizer = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]; intro y hy; rw [LieSubmodule.mem_inf, mem_centralizer_iff] at hy
  have hyc : (⟨y, hy.1⟩ : I) ∈ LieAlgebra.center R I := by
    rw [LieModule.mem_maxTrivSubmodule]; intro x; apply Subtype.ext; change ⁅(x : L), y⁆ = 0
    rw [← lie_skew (x : L) y, hy.2 (x : L) x.property, neg_zero]
  rw [hI, LieSubmodule.mem_bot] at hyc; exact congrArg Subtype.val hyc

/-- Canonical `R`-Lie algebra retraction `L →ₗ⁅R⁆ I` onto a complete Lie ideal `I`. -/
noncomputable def completeProj (I : LieIdeal R L) [LieAlgebra.IsComplete R I] : L →ₗ⁅R⁆ I :=
  (LieAlgebra.adEquivOfIsComplete R I).symm.toLieHom.comp (LieIdeal.ad I)

/-- Unfolded definition of `LieIdeal.completeProj`. -/
theorem completeProj_def (I : LieIdeal R L) [LieAlgebra.IsComplete R I] :
    I.completeProj = (LieAlgebra.adEquivOfIsComplete R I).symm.toLieHom.comp (LieIdeal.ad I) :=
  (rfl)

@[simp, grind =] theorem completeProj_coe (I : LieIdeal R L) [LieAlgebra.IsComplete R I] (x : I) :
    I.completeProj (x : L) = x := by
  have had : LieIdeal.ad I (x : L) = LieDerivation.ad R I x := by ext y; simp
  rw [completeProj_def, LieHom.comp_apply, had]
  exact LieAlgebra.adEquivOfIsComplete_symm_ad R I x

@[simp] theorem lie_completeProj (I : LieIdeal R L) [LieAlgebra.IsComplete R I] (z : L) (x : I) :
    ⁅(I.completeProj z : L), (x : L)⁆ = ⁅z, (x : L)⁆ := by
  rw [completeProj_def, LieHom.comp_apply, LieEquiv.coe_toLieHom]
  have h := LieAlgebra.ad_adEquivOfIsComplete_symm R I (LieIdeal.ad I z)
  simpa using congrArg (fun D : LieDerivation R I I ↦ (D x : L)) h

/-- Subtracting `I.completeProj z` from `z : L` produces an element of `I.centralizer`. -/
theorem sub_completeProj_mem_centralizer (I : LieIdeal R L) [LieAlgebra.IsComplete R I] (z : L) :
    z - (I.completeProj z : L) ∈ I.centralizer := by
  rw [mem_centralizer_iff]; intro x hx
  rw [sub_lie, show x = (⟨x, hx⟩ : I) from rfl, lie_completeProj, sub_self]

@[simp] theorem ker_completeProj (I : LieIdeal R L) [LieAlgebra.IsComplete R I] :
    I.completeProj.ker = I.centralizer := by rw [centralizer_def]; ext z; simp [completeProj_def]

/-- **Complementarity of a complete ideal and its centralizer**: if `I` is a Lie ideal of `L` that
is complete as an `R`-Lie algebra, then `I` and `I.centralizer` are complementary Lie ideals of
`L`. -/
theorem isCompl_centralizer (I : LieIdeal R L) [LieAlgebra.IsComplete R I] :
    IsCompl I I.centralizer := by
  refine IsCompl.of_eq (inf_centralizer_eq_bot_of_center_eq_bot I
    (LieAlgebra.IsComplete.center_eq_bot (R := R) (L := I))) ?_
  rw [eq_top_iff]; intro z _; rw [LieSubmodule.mem_sup]
  exact ⟨(I.completeProj z : L), (I.completeProj z).property,
    z - (I.completeProj z : L), I.sub_completeProj_mem_centralizer z, add_sub_cancel _ _⟩

/-- Underlying `R`-submodule complementarity `IsCompl I.toSubmodule I.centralizer.toSubmodule` for
any complete Lie ideal `I` of `L`. -/
theorem isCompl_toSubmodule_centralizer (I : LieIdeal R L) [LieAlgebra.IsComplete R I] :
    IsCompl I.toSubmodule I.centralizer.toSubmodule := by
  have hc := I.isCompl_centralizer
  rw [isCompl_iff, disjoint_iff, codisjoint_iff,
    ← LieSubmodule.inf_toSubmodule, ← LieSubmodule.sup_toSubmodule, hc.inf_eq_bot, hc.sup_eq_top]
  exact ⟨LieSubmodule.bot_toSubmodule, LieSubmodule.top_toSubmodule⟩

/-- Canonical `R`-Lie algebra projection `L →ₗ⁅R⁆ I.centralizer` complementary to
`I.completeProj`, sending `z ↦ z - I.completeProj z`. -/
noncomputable def centralizerProj (I : LieIdeal R L) [LieAlgebra.IsComplete R I] :
    L →ₗ⁅R⁆ I.centralizer where
  toFun z := ⟨z - (I.completeProj z : L), I.sub_completeProj_mem_centralizer z⟩
  map_add' z₁ z₂ := by
    apply Subtype.ext
    change (z₁ + z₂) - ↑(I.completeProj (z₁ + z₂)) =
      (z₁ - ↑(I.completeProj z₁)) + (z₂ - ↑(I.completeProj z₂))
    rw [map_add, LieSubmodule.coe_add]; abel
  map_smul' r z := by
    apply Subtype.ext
    change r • z - ↑(I.completeProj (r • z)) = r • (z - ↑(I.completeProj z))
    rw [map_smul, SetLike.val_smul, smul_sub]
  map_lie' {z₁ z₂} := by
    apply Subtype.ext
    change ⁅z₁, z₂⁆ - ↑(I.completeProj ⁅z₁, z₂⁆) =
      ⁅z₁ - ↑(I.completeProj z₁), z₂ - ↑(I.completeProj z₂)⁆
    rw [LieHom.map_lie, LieIdeal.coe_bracket_of_module, sub_lie, lie_sub, lie_sub]
    have h1 := lie_eq_zero_of_mem_centralizer
      (I.sub_completeProj_mem_centralizer z₁) (I.completeProj z₂).property
    have h2 := lie_eq_zero_of_mem_of_mem_centralizer
      (I.completeProj z₁).property (I.sub_completeProj_mem_centralizer z₂)
    rw [sub_lie, sub_eq_zero] at h1; rw [lie_sub, sub_eq_zero] at h2; rw [h1, h2]; abel

@[simp, grind =] theorem coe_centralizerProj_apply (I : LieIdeal R L) [LieAlgebra.IsComplete R I]
    (z : L) : (I.centralizerProj z : L) = z - (I.completeProj z : L) := (rfl)

/-- **Rigid direct-sum decomposition for complete ideals**: if `I` is a Lie ideal of `L` that is
complete as an `R`-Lie algebra, addition `(x, y) ↦ (x : L) + (y : L)` is a canonical `R`-Lie
algebra isomorphism `(I × I.centralizer) ≃ₗ⁅R⁆ L` with inverse
`z ↦ (I.completeProj z, I.centralizerProj z)`. -/
noncomputable def completeProdCentralizerEquiv (I : LieIdeal R L) [LieAlgebra.IsComplete R I] :
    (I × I.centralizer) ≃ₗ⁅R⁆ L where
  toFun p := (p.1 : L) + (p.2 : L)
  invFun z := (I.completeProj z, I.centralizerProj z)
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, LieSubmodule.coe_add]; abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add]
  map_lie' {p q} := by
    change (⁅p.1, q.1⁆ : L) + (⁅p.2, q.2⁆ : L) = ⁅(p.1 : L) + (p.2 : L), (q.1 : L) + (q.2 : L)⁆
    rw [LieIdeal.coe_bracket_of_module, LieIdeal.coe_bracket_of_module, add_lie, lie_add, lie_add,
      lie_eq_zero_of_mem_of_mem_centralizer p.1.property q.2.property,
      lie_eq_zero_of_mem_centralizer p.2.property q.1.property, add_zero, zero_add]
  left_inv p := by
    have hp2 : I.completeProj (p.2 : L) = 0 :=
      LieHom.mem_ker.mp (I.ker_completeProj.symm ▸ p.2.property)
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change I.completeProj ((p.1 : L) + (p.2 : L)) = p.1
      rw [map_add, completeProj_coe, hp2, add_zero]
    · change ((p.1 : L) + (p.2 : L)) - ↑(I.completeProj ((p.1 : L) + (p.2 : L))) = (p.2 : L)
      rw [map_add, completeProj_coe, hp2, add_zero, add_sub_cancel_left]
  right_inv z := add_sub_cancel (I.completeProj z : L) z

@[simp, grind =] theorem completeProdCentralizerEquiv_apply (I : LieIdeal R L)
    [LieAlgebra.IsComplete R I] (p : I × I.centralizer) :
    I.completeProdCentralizerEquiv p = (p.1 : L) + (p.2 : L) := (rfl)

@[simp, grind =] theorem completeProdCentralizerEquiv_symm_apply (I : LieIdeal R L)
    [LieAlgebra.IsComplete R I] (z : L) :
    I.completeProdCentralizerEquiv.symm z = (I.completeProj z, I.centralizerProj z) := (rfl)
end CompleteSplitting
end LieIdeal

namespace LieAlgebra
section HolomorphSplitting
variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **Holomorph splitting for complete Lie algebras**: when `L` is complete over `R`, its holomorph
`Holomorph R L = L ⋊⁅id⁆ LieDerivation R L L` splits canonically as a direct product `L × L` via
`(x, D) ↦ (x + ad⁻¹ D, ad⁻¹ D)` with inverse `(u, v) ↦ (u - v, ad v)`. -/
noncomputable def holomorphEquivProdOfIsComplete [LieAlgebra.IsComplete R L] :
    Holomorph R L ≃ₗ⁅R⁆ L × L where
  toFun z := (z.left + (adEquivOfIsComplete R L).symm z.right,
    (adEquivOfIsComplete R L).symm z.right)
  invFun p := ⟨p.1 - p.2, LieDerivation.ad R L p.2⟩
  map_add' z w := by
    refine Prod.ext ?_ (map_add (adEquivOfIsComplete R L).symm z.right w.right)
    change (z.left + w.left) + (adEquivOfIsComplete R L).symm (z.right + w.right) = _
    rw [map_add]; exact add_add_add_comm _ _ _ _
  map_smul' r z := by ext <;> simp [smul_add]
  map_lie' {z w} := by
    let a := (adEquivOfIsComplete R L).symm z.right
    let b := (adEquivOfIsComplete R L).symm w.right
    have ha : z.right = LieDerivation.ad R L a := (ad_adEquivOfIsComplete_symm R L z.right).symm
    have hb : w.right = LieDerivation.ad R L b := (ad_adEquivOfIsComplete_symm R L w.right).symm
    refine Prod.ext ?_ (LieEquiv.map_lie (adEquivOfIsComplete R L).symm z.right w.right)
    change (⁅z.left, w.left⁆ + z.right w.left - w.right z.left) +
      (adEquivOfIsComplete R L).symm ⁅z.right, w.right⁆ = ⁅z.left + a, w.left + b⁆
    rw [LieEquiv.map_lie, show (adEquivOfIsComplete R L).symm z.right = a from rfl,
      show (adEquivOfIsComplete R L).symm w.right = b from rfl, ha, hb]
    have ha' : LieDerivation.ad R L a w.left = ⁅a, w.left⁆ := by simp
    have hb' : LieDerivation.ad R L b z.left = ⁅b, z.left⁆ := by simp
    rw [ha', hb', add_lie, lie_add, lie_add, ← lie_skew z.left b]; abel
  left_inv z :=
    SemiDirectSum.ext (add_sub_cancel_right z.left _) (ad_adEquivOfIsComplete_symm R L z.right)
  right_inv p := by
    refine Prod.ext ?_ (adEquivOfIsComplete_symm_ad R L p.2)
    change (p.1 - p.2) + (adEquivOfIsComplete R L).symm (LieDerivation.ad R L p.2) = p.1
    rw [adEquivOfIsComplete_symm_ad, sub_add_cancel]

@[simp, grind =] theorem holomorphEquivProdOfIsComplete_apply [LieAlgebra.IsComplete R L]
    (z : Holomorph R L) :
    holomorphEquivProdOfIsComplete R L z =
      (z.left + (adEquivOfIsComplete R L).symm z.right,
        (adEquivOfIsComplete R L).symm z.right) := (rfl)

@[simp, grind =] theorem holomorphEquivProdOfIsComplete_symm_apply [LieAlgebra.IsComplete R L]
    (p : L × L) :
    (holomorphEquivProdOfIsComplete R L).symm p = ⟨p.1 - p.2, LieDerivation.ad R L p.2⟩ := (rfl)
end HolomorphSplitting
end LieAlgebra

/-! ### 3. Explicit nontrivial positive and negative witnesses -/

namespace TauCeti.LieAlgebra.AffineLine
section CompleteWitness
variable (R : Type*) [CommRing R]

/-- Over any nontrivial commutative ring `R`, `AffineLine R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (AffineLine R) :=
  ⟨⟨translation R, 0, translation_ne_zero R⟩⟩

/-- The center of `AffineLine R` is trivial over every commutative ring `R`. -/
@[simp] theorem center_eq_bot : _root_.LieAlgebra.center R (AffineLine R) = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]; intro u hu; rw [LieModule.mem_maxTrivSubmodule] at hu
  have h1 := congrArg (fun x : AffineLine R ↦ x.2) (hu (translation R))
  have h2 := congrArg (fun x : AffineLine R ↦ x.2) (hu (dilation R))
  simp only [snd_lie, fst_translation, snd_translation, fst_dilation, snd_dilation,
    Prod.snd_zero] at h1 h2
  refine AffineLine.ext ?_ ?_
  · change u.1 = 0; linear_combination -h1
  · change u.2 = 0; linear_combination h2

/-- Every derivation `D` of `AffineLine R` over any commutative ring `R` is inner. -/
theorem ad_surjective : Function.Surjective (LieDerivation.ad R (AffineLine R)) := by
  intro D
  have hlie := D.apply_lie_eq_add (dilation R) (translation R)
  rw [lie_dilation_translation] at hlie
  have h1 := congrArg (fun x : AffineLine R ↦ x.1) hlie
  have h2 := congrArg (fun x : AffineLine R ↦ x.2) hlie
  simp only [Prod.fst_add, Prod.snd_add, fst_lie, snd_lie, fst_dilation, snd_dilation,
    fst_translation, snd_translation] at h1 h2
  have hd1 : (D (dilation R)).1 = 0 := by linear_combination -h2
  refine ⟨((D (translation R)).2, -(D (dilation R)).2), LieDerivation.ext fun v ↦ ?_⟩
  have hv : v = v.1 • dilation R + v.2 • translation R := by refine AffineLine.ext ?_ ?_ <;> simp
  rw [hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  refine AffineLine.ext (by simp [h1, hd1]) (by simp)

/-- **Positive completeness witness**: `TauCeti.LieAlgebra.AffineLine R` is complete. -/
instance instIsComplete : _root_.LieAlgebra.IsComplete R (AffineLine R) where
  center_eq_bot := center_eq_bot R
  ad_surjective := ad_surjective R
end CompleteWitness
end TauCeti.LieAlgebra.AffineLine

namespace TauCeti
section HeisenbergWitnesses
variable (R : Type*) [CommRing R]

private def heisenbergEntry (i j : Fin 3) : heisenberg R →ₗ[R] R where
  toFun A := (A : Matrix (Fin 3) (Fin 3) R) i j
  map_add' A B := Matrix.add_apply (A : Matrix (Fin 3) (Fin 3) R) (B : Matrix (Fin 3) (Fin 3) R) i j
  map_smul' r A := Matrix.smul_apply r (A : Matrix (Fin 3) (Fin 3) R) i j

private def heisenbergGradingLinearMap : heisenberg R →ₗ[R] heisenberg R :=
  (heisenbergEntry R 0 1).smulRight (heisenbergX R) +
    (heisenbergEntry R 1 2).smulRight (heisenbergY R) +
    ((2 : R) • (heisenbergEntry R 0 2).smulRight (heisenbergZ R))

/-- The canonical grading derivation of the Heisenberg Lie algebra `TauCeti.heisenberg R` sending
`a X + b Y + c Z ↦ a X + b Y + 2 c Z`. -/
def heisenbergGradingDerivation : LieDerivation R (heisenberg R) (heisenberg R) where
  toLinearMap := heisenbergGradingLinearMap R
  leibniz' A B := by
    have happ (C : heisenberg R) : heisenbergGradingLinearMap R C =
        (C : Matrix (Fin 3) (Fin 3) R) 0 1 • heisenbergX R +
          (C : Matrix (Fin 3) (Fin 3) R) 1 2 • heisenbergY R +
          (2 : R) • ((C : Matrix (Fin 3) (Fin 3) R) 0 2 • heisenbergZ R) := rfl
    change heisenbergGradingLinearMap R ⁅A, B⁆ =
      ⁅A, heisenbergGradingLinearMap R B⁆ - ⁅B, heisenbergGradingLinearMap R A⁆
    have hz : heisenbergGradingLinearMap R (heisenbergZ R) = (2 : R) • heisenbergZ R := by
      rw [happ]; simp
    rw [lie_eq_smul_heisenbergZ A B, map_smul, hz, smul_smul, happ B, happ A]
    simp only [lie_add, lie_smul, lie_heisenbergZ, smul_zero, add_zero]
    rw [lie_eq_smul_heisenbergZ A (heisenbergX R), lie_eq_smul_heisenbergZ A (heisenbergY R),
      lie_eq_smul_heisenbergZ B (heisenbergX R), lie_eq_smul_heisenbergZ B (heisenbergY R)]
    simp only [coe_heisenbergX, coe_heisenbergY, Matrix.single_apply, smul_smul,
      ← add_smul, ← sub_smul]; congr 1; norm_num; ring

/-- Coordinate expansion of `TauCeti.heisenbergGradingDerivation` on `A : TauCeti.heisenberg R`. -/
theorem heisenbergGradingDerivation_apply (A : heisenberg R) :
    heisenbergGradingDerivation R A =
      (A : Matrix (Fin 3) (Fin 3) R) 0 1 • heisenbergX R +
        (A : Matrix (Fin 3) (Fin 3) R) 1 2 • heisenbergY R +
        (2 * (A : Matrix (Fin 3) (Fin 3) R) 0 2) • heisenbergZ R := by
  change (A : Matrix (Fin 3) (Fin 3) R) 0 1 • heisenbergX R +
      (A : Matrix (Fin 3) (Fin 3) R) 1 2 • heisenbergY R +
      (2 : R) • ((A : Matrix (Fin 3) (Fin 3) R) 0 2 • heisenbergZ R) = _
  rw [smul_smul]

@[simp, grind =] theorem heisenbergGradingDerivation_heisenbergX :
    heisenbergGradingDerivation R (heisenbergX R) = heisenbergX R := by
  simp [heisenbergGradingDerivation_apply]

@[simp, grind =] theorem heisenbergGradingDerivation_heisenbergY :
    heisenbergGradingDerivation R (heisenbergY R) = heisenbergY R := by
  simp [heisenbergGradingDerivation_apply]

@[simp, grind =] theorem heisenbergGradingDerivation_heisenbergZ :
    heisenbergGradingDerivation R (heisenbergZ R) = (2 : R) • heisenbergZ R := by
  simp [heisenbergGradingDerivation_apply]

/-- Over `[Nontrivial R]`, `TauCeti.heisenbergGradingDerivation R` is not inner. -/
theorem heisenbergGradingDerivation_notMem_innerIdeal [Nontrivial R] :
    heisenbergGradingDerivation R ∉ LieDerivation.innerIdeal R (heisenberg R) := by
  rw [LieDerivation.mem_innerIdeal_iff]; rintro ⟨A, hA⟩
  have hX := congrArg (fun D : LieDerivation R (heisenberg R) (heisenberg R) ↦
    ((D (heisenbergX R) : heisenberg R) : Matrix (Fin 3) (Fin 3) R) 0 1) hA
  simp only [LieDerivation.ad_apply_apply, heisenbergGradingDerivation_heisenbergX] at hX
  rw [lie_eq_smul_heisenbergZ] at hX; simp at hX

/-- Over `[Nontrivial R]`, `heisenbergGradingDerivation R` has nonzero outer class. -/
theorem outerMk_heisenbergGradingDerivation_ne_zero [Nontrivial R] :
    LieDerivation.outerMk R (heisenberg R) (heisenbergGradingDerivation R) ≠ 0 := by
  rw [Ne, LieDerivation.outerMk_eq_zero_iff, ← LieDerivation.mem_innerIdeal_iff]
  exact heisenbergGradingDerivation_notMem_innerIdeal R

/-- Over `[Nontrivial R]`, `OuterDerivation R (TauCeti.heisenberg R)` is nontrivial. -/
instance instNontrivialOuterDerivationHeisenberg [Nontrivial R] :
    Nontrivial (LieDerivation.OuterDerivation R (heisenberg R)) :=
  ⟨⟨LieDerivation.outerMk R (heisenberg R) (heisenbergGradingDerivation R), 0,
    outerMk_heisenbergGradingDerivation_ne_zero R⟩⟩

/-- **Negative completeness witness**: `heisenberg R` is not complete over `[Nontrivial R]`. -/
theorem not_isComplete_heisenberg [Nontrivial R] :
    ¬ _root_.LieAlgebra.IsComplete R (heisenberg R) := by
  intro h
  have hZ : heisenbergZ R ∈ _root_.LieAlgebra.center R (heisenberg R) := by
    rw [← lie_heisenbergX_heisenbergY]; exact lie_mem_center_heisenberg _ _
  rw [h.center_eq_bot, LieSubmodule.mem_bot] at hZ; exact heisenbergZ_ne_zero hZ

private def heisenbergShearDerivation : LieDerivation R (heisenberg R) (heisenberg R) where
  toLinearMap := (heisenbergEntry R 0 1).smulRight (heisenbergY R)
  leibniz' A B := by
    have hAB := lie_eq_smul_heisenbergZ A B
    change ((⁅A, B⁆ : heisenberg R) : Matrix (Fin 3) (Fin 3) R) 0 1 • heisenbergY R =
      ⁅A, (B : Matrix (Fin 3) (Fin 3) R) 0 1 • heisenbergY R⁆ -
        ⁅B, (A : Matrix (Fin 3) (Fin 3) R) 0 1 • heisenbergY R⁆
    rw [hAB, SetLike.val_smul, coe_heisenbergZ, Matrix.smul_apply, Matrix.single_apply,
      lie_smul, lie_smul, lie_eq_smul_heisenbergZ A (heisenbergY R),
      lie_eq_smul_heisenbergZ B (heisenbergY R)]
    simp only [coe_heisenbergY, Matrix.single_apply, smul_smul, ← sub_smul]; norm_num
    have hring : (B : Matrix (Fin 3) (Fin 3) R) 0 1 * (A : Matrix (Fin 3) (Fin 3) R) 0 1 -
        (A : Matrix (Fin 3) (Fin 3) R) 0 1 * (B : Matrix (Fin 3) (Fin 3) R) 0 1 = 0 := by ring
    rw [hring, zero_smul]

/-- Abelian `2`-dimensional Lie ideal of `TauCeti.heisenberg R` cut out by `A 1 2 = 0`. -/
def heisenbergXZIdeal : LieIdeal R (heisenberg R) where
  __ := LinearMap.ker (heisenbergEntry R 1 2)
  lie_mem {A B} _ := by
    change ((⁅A, B⁆ : heisenberg R) : Matrix (Fin 3) (Fin 3) R) 1 2 = 0
    rw [lie_eq_smul_heisenbergZ A B, SetLike.val_smul, coe_heisenbergZ, Matrix.smul_apply,
      Matrix.single_apply]; norm_num

@[simp, grind =] theorem mem_heisenbergXZIdeal_iff {A : heisenberg R} :
    A ∈ heisenbergXZIdeal R ↔ (A : Matrix (Fin 3) (Fin 3) R) 1 2 = 0 := (Iff.rfl)

/-- **Non-characteristic ideal witness**: over `[Nontrivial R]`, `heisenbergXZIdeal R` is not
characteristic. -/
theorem not_isCharacteristic_heisenbergXZIdeal [Nontrivial R] :
    ¬ (heisenbergXZIdeal R).IsCharacteristic := by
  intro h
  have hX : heisenbergX R ∈ heisenbergXZIdeal R := by simp
  have hY := (heisenbergXZIdeal R).apply_mem_of_isCharacteristic (heisenbergShearDerivation R) hX
  rw [mem_heisenbergXZIdeal_iff] at hY
  have hXY : heisenbergShearDerivation R (heisenbergX R) = heisenbergY R := by
    change (heisenbergX R : Matrix (Fin 3) (Fin 3) R) 0 1 • heisenbergY R = heisenbergY R; simp
  rw [hXY] at hY; simp at hY
end HeisenbergWitnesses
end TauCeti

end
