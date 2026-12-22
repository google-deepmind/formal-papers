module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.Henselian.Ideal

import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Smooth.AdicCompletion
import TauCeti.RingTheory.Henselian.FiniteEtale
import TauCeti.RingTheory.Smooth.Retract

/-!
# Infinitesimal Lifting, Adic Completions, Retracts, and Nilpotent Invariance

Let $R$ be a commutative ring. This module extends unique infinitesimal lifting for formally
unramified and formally étale $R$-algebras (`Algebra.FormallyUnramified`, `Algebra.FormallyEtale`)
from square-zero ideals to arbitrary nilpotent ideals, surjective $R$-algebra homomorphisms with
nilpotent kernels, $I$-adic completions (`AdicCompletion`), and $I$-adically Hausdorff or complete
targets (`IsHausdorff`, `IsAdicComplete`). It further proves permanence of formal unramifiedness,
formal étaleness, finite type, finite presentation, unramifiedness, smoothness, and étaleness
under $R$-algebra retracts, establishes Henselianity of locally nilpotent ideals
(`I ≤ nilradical R`) without Noetherian or bounded-exponent assumptions, deduces Grothendieck's
topological invariance of `CommAlgCat.FiniteEtale` modulo locally nilpotent ideals, and exhibits
concrete `[Nontrivial]` higher-order lifting and class-separation witnesses.

## Main declarations

- **Nilpotent thickenings**: `Algebra.FormallyEtale.comp_bijective_of_isNilpotent`,
  `Algebra.FormallyEtale.lift`, `Algebra.FormallyEtale.lift_def`,
  `Algebra.FormallyEtale.lift_unique`, `Algebra.FormallyEtale.eq_lift_iff`,
  `Algebra.FormallyEtale.quotientLiftEquiv`, `Algebra.FormallyEtale.quotientLiftEquiv_def`,
  `Algebra.FormallyEtale.lift_comp_algHom`, `Algebra.FormallyEtale.algHom_comp_lift`,
  `Algebra.FormallyEtale.comp_bijective_of_surjective_of_isNilpotent`,
  `Algebra.FormallyEtale.surjectiveLift`, `Algebra.FormallyEtale.surjectiveLift_def`,
  `Algebra.FormallyEtale.surjectiveLift_unique`, `Algebra.FormallyEtale.eq_surjectiveLift_iff`,
  `Algebra.FormallyEtale.surjectiveLiftEquiv`, `Algebra.FormallyEtale.surjectiveLiftEquiv_def`,
  `Algebra.FormallyEtale.iff_comp_bijective_of_isNilpotent`.
- **Adic completions and Hausdorff targets**:
  `Algebra.FormallyUnramified.adicCompletionEvalOneₐ_comp_injective`,
  `Algebra.FormallyUnramified.ext_adicCompletion`,
  `Algebra.FormallyUnramified.mkₐ_comp_injective_of_isHausdorff`,
  `Algebra.FormallyUnramified.ext_of_isHausdorff`,
  `Algebra.FormallyEtale.adicCompletionEvalOneₐ_comp_bijective`,
  `Algebra.FormallyEtale.adicCompletionLift`, `Algebra.FormallyEtale.adicCompletionLift_def`,
  `Algebra.FormallyEtale.adicCompletionLift_unique`,
  `Algebra.FormallyEtale.eq_adicCompletionLift_iff`,
  `Algebra.FormallyEtale.adicCompletionLiftEquiv`,
  `Algebra.FormallyEtale.adicCompletionLiftEquiv_def`,
  `Algebra.FormallyEtale.mkₐ_comp_bijective_of_isAdicComplete`,
  `Algebra.FormallyEtale.isAdicCompleteLift`, `Algebra.FormallyEtale.isAdicCompleteLift_def`,
  `Algebra.FormallyEtale.isAdicCompleteLift_unique`,
  `Algebra.FormallyEtale.eq_isAdicCompleteLift_iff`,
  `Algebra.FormallyEtale.isAdicCompleteLiftEquiv`,
  `Algebra.FormallyEtale.isAdicCompleteLiftEquiv_def`,
  `Algebra.FormallyEtale.kerProjSection`, `Algebra.FormallyEtale.kerProjSection_def`,
  `Algebra.FormallyEtale.kerProjSection_unique`, `Algebra.FormallyEtale.eq_kerProjSection_iff`,
  `Algebra.FormallyEtale.existsUnique_kerProj_comp_eq_id`.
- **Retract permanence**: `Algebra.FormallyUnramified.of_retract`,
  `Algebra.FormallyEtale.of_retract`, `Algebra.FiniteType.ker_fg_of_retract`,
  `Algebra.FiniteType.of_retract`, `Algebra.FinitePresentation.of_retract`,
  `Algebra.Unramified.of_retract`, `Algebra.Smooth.of_retract`, `Algebra.Etale.of_retract`.
- **Locally nilpotent Henselianity and `CommAlgCat.FiniteEtale` invariance**:
  `Ideal.henselianRing_nilradical`, `Ideal.henselianRing_of_forall_isNilpotent`,
  `CommAlgCat.FiniteEtale.isEquivalence_baseChange_quotient_of_le_nilradical`,
  `CommAlgCat.FiniteEtale.isEquivalence_baseChange_quotient_of_forall_isNilpotent`,
  `CommAlgCat.FiniteEtale.isEquivalence_baseChange_quotient_nilradical`,
  `CommAlgCat.FiniteEtale.isEquivalence_baseChange_of_surjective_of_ker_le_nilradical`.
- **Non-vacuity and sharpness witnesses**:
  `Algebra.FormallyEtale.zmodEight_span_two_pow_two_ne_bot`,
  `Algebra.FormallyEtale.zmodEight_span_two_pow_three_eq_bot`,
  `Algebra.FormallyEtale.nontrivial_quotient_zmodEight_span_two`,
  `Algebra.FormallyEtale.existsUnique_lift_localizationAway_three_zmodEight`,
  `Algebra.FormallyEtale.formallySmooth_and_not_formallyEtale_polynomial_rat`,
  `Algebra.FormallyEtale.nontrivial_quotient_polynomial_span_X_rat`,
  `Algebra.FormallyEtale.formallyUnramified_and_not_formallyEtale_quotient_span_X_rat`,
  `Algebra.FormallyEtale.formallyUnramified_and_not_formallyEtale_rat_of_aeval_zero`.
-/

public section

open CategoryTheory
open scoped Polynomial

universe u v

namespace Algebra

/-! ### 1. Nilpotent thickenings and characterization of formally étale algebras -/

section NilpotentLifting

variable {R : Type u} {A : Type v} {B C : Type*}
  [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]

namespace FormallyEtale

variable (R A) in
/-- If `A` is formally étale over `R`, post-composition with the quotient `R`-algebra projection
`Ideal.Quotient.mkₐ R I : B →ₐ[R] B ⧸ I` is bijective for every nilpotent ideal `I` of `B`. -/
theorem comp_bijective_of_isNilpotent [FormallyEtale R A] (I : Ideal B) (hI : IsNilpotent I) :
    Function.Bijective ((Ideal.Quotient.mkₐ R I).comp : (A →ₐ[R] B) → A →ₐ[R] B ⧸ I) :=
  ⟨fun g₁ g₂ h ↦ FormallyUnramified.lift_unique I hI g₁ g₂ h, FormallySmooth.exists_lift I hI⟩

/-- The unique `R`-algebra lift `A →ₐ[R] B` of `g : A →ₐ[R] B ⧸ I` across a nilpotent ideal `I`
when `A` is formally étale over `R`. -/
noncomputable def lift [FormallyEtale R A] (I : Ideal B) (hI : IsNilpotent I)
    (g : A →ₐ[R] B ⧸ I) : A →ₐ[R] B :=
  FormallySmooth.lift I hI g

theorem lift_def [FormallyEtale R A] (I : Ideal B) (hI : IsNilpotent I) (g : A →ₐ[R] B ⧸ I) :
    lift I hI g = FormallySmooth.lift I hI g := by rfl

@[simp, grind =]
theorem mkₐ_comp_lift [FormallyEtale R A] (I : Ideal B) (hI : IsNilpotent I) (g : A →ₐ[R] B ⧸ I) :
    (Ideal.Quotient.mkₐ R I).comp (lift I hI g) = g :=
  FormallySmooth.comp_lift I hI g

@[simp, grind =]
theorem mk_lift [FormallyEtale R A] (I : Ideal B) (hI : IsNilpotent I)
    (g : A →ₐ[R] B ⧸ I) (x : A) : Ideal.Quotient.mk I (lift I hI g x) = g x :=
  FormallySmooth.mk_lift I hI g x

/-- Uniqueness of the nilpotent lift for a formally étale `R`-algebra: any `f : A →ₐ[R] B`
lifting `g : A →ₐ[R] B ⧸ I` across a nilpotent ideal `I` equals `FormallyEtale.lift I hI g`. -/
theorem lift_unique [FormallyEtale R A] (I : Ideal B) (hI : IsNilpotent I)
    {f : A →ₐ[R] B} {g : A →ₐ[R] B ⧸ I} (hf : (Ideal.Quotient.mkₐ R I).comp f = g) :
    f = lift I hI g :=
  FormallyUnramified.lift_unique I hI f (lift I hI g) (hf.trans (mkₐ_comp_lift I hI g).symm)

/-- An `R`-algebra homomorphism `f : A →ₐ[R] B` equals `FormallyEtale.lift I hI g` if and only if
post-composing `f` with `Ideal.Quotient.mkₐ R I` recovers `g`. -/
theorem eq_lift_iff [FormallyEtale R A] (I : Ideal B) (hI : IsNilpotent I)
    {f : A →ₐ[R] B} {g : A →ₐ[R] B ⧸ I} :
    f = lift I hI g ↔ (Ideal.Quotient.mkₐ R I).comp f = g :=
  ⟨fun h ↦ h ▸ mkₐ_comp_lift I hI g, lift_unique I hI⟩

@[simp, grind =]
theorem lift_mkₐ_comp [FormallyEtale R A] (I : Ideal B) (hI : IsNilpotent I) (f : A →ₐ[R] B) :
    lift I hI ((Ideal.Quotient.mkₐ R I).comp f) = f :=
  (lift_unique I hI rfl).symm

/-- For a formally étale `R`-algebra `A` and a nilpotent ideal `I` of `B`, reduction modulo `I`
and `FormallyEtale.lift` form a canonical equivalence `(A →ₐ[R] B) ≃ (A →ₐ[R] B ⧸ I)`. -/
noncomputable def quotientLiftEquiv [FormallyEtale R A] (I : Ideal B) (hI : IsNilpotent I) :
    (A →ₐ[R] B) ≃ (A →ₐ[R] B ⧸ I) :=
  ⟨(Ideal.Quotient.mkₐ R I).comp, lift I hI, lift_mkₐ_comp I hI, mkₐ_comp_lift I hI⟩

theorem quotientLiftEquiv_def [FormallyEtale R A] (I : Ideal B) (hI : IsNilpotent I) :
    quotientLiftEquiv (R := R) (A := A) I hI =
      ⟨(Ideal.Quotient.mkₐ R I).comp, lift I hI, lift_mkₐ_comp I hI, mkₐ_comp_lift I hI⟩ := by rfl

@[simp, grind =]
theorem quotientLiftEquiv_apply [FormallyEtale R A] (I : Ideal B) (hI : IsNilpotent I)
    (f : A →ₐ[R] B) : quotientLiftEquiv I hI f = (Ideal.Quotient.mkₐ R I).comp f := by rfl

@[simp, grind =]
theorem quotientLiftEquiv_symm_apply [FormallyEtale R A] (I : Ideal B) (hI : IsNilpotent I)
    (g : A →ₐ[R] B ⧸ I) : (quotientLiftEquiv I hI).symm g = lift I hI g := by rfl

/-- Naturality of `FormallyEtale.lift` in the source formally étale `R`-algebra: precomposing a
residual map `g : A →ₐ[R] B ⧸ I` with `h : A' →ₐ[R] A` commutes with unique lifting. -/
theorem lift_comp_algHom {A' : Type*} [CommRing A'] [Algebra R A']
    [FormallyEtale R A] [FormallyEtale R A'] (I : Ideal B) (hI : IsNilpotent I)
    (g : A →ₐ[R] B ⧸ I) (h : A' →ₐ[R] A) :
    lift I hI (g.comp h) = (lift I hI g).comp h :=
  (lift_unique I hI (by rw [← AlgHom.comp_assoc, mkₐ_comp_lift])).symm

/-- Naturality of `FormallyEtale.lift` in the target nilpotent thickening `(B, I)`: if
`ψ : B →ₐ[R] B'` maps `I` into a nilpotent ideal `I'` of `B'`, lifting the induced map on
`B ⧸ I →ₐ[R] B' ⧸ I'` equals post-composing `FormallyEtale.lift I hI g` with `ψ`. -/
theorem algHom_comp_lift {B' : Type*} [CommRing B'] [Algebra R B'] [FormallyEtale R A]
    (I : Ideal B) (hI : IsNilpotent I) (I' : Ideal B') (hI' : IsNilpotent I')
    (ψ : B →ₐ[R] B') (hψ : ∀ x ∈ I, ((Ideal.Quotient.mkₐ R I').comp ψ) x = 0)
    (g : A →ₐ[R] B ⧸ I) :
    lift I' hI' ((Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ R I').comp ψ) hψ).comp g) =
      ψ.comp (lift I hI g) := by
  refine (lift_unique I' hI' (AlgHom.ext fun x ↦ ?_)).symm
  have hmk := mk_lift I hI g x
  simp only [AlgHom.comp_apply, Ideal.Quotient.liftₐ_apply, ← hmk]
  rfl

/-- If `A` is formally étale over `R` and `f : B →ₐ[R] C` is a surjective `R`-algebra homomorphism
with nilpotent kernel, post-composition with `f` is bijective on `A →ₐ[R] B`. -/
theorem comp_bijective_of_surjective_of_isNilpotent [FormallyEtale R A]
    (f : B →ₐ[R] C) (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f.toRingHom)) :
    Function.Bijective (f.comp : (A →ₐ[R] B) → A →ₐ[R] C) :=
  ⟨fun g₁ g₂ h ↦ FormallyUnramified.lift_unique' f hker g₁ g₂ h,
    fun g ↦ ⟨FormallySmooth.liftOfSurjective g f hf hker,
      FormallySmooth.comp_liftOfSurjective g f hf hker⟩⟩

/-- The unique `R`-algebra lift `A →ₐ[R] B` of `g : A →ₐ[R] C` across a surjective `R`-algebra
homomorphism `f : B →ₐ[R] C` with nilpotent kernel when `A` is formally étale over `R`. -/
noncomputable def surjectiveLift [FormallyEtale R A] (f : B →ₐ[R] C)
    (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f.toRingHom))
    (g : A →ₐ[R] C) : A →ₐ[R] B :=
  FormallySmooth.liftOfSurjective g f hf hker

theorem surjectiveLift_def [FormallyEtale R A] (f : B →ₐ[R] C)
    (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f.toRingHom)) (g : A →ₐ[R] C) :
    surjectiveLift f hf hker g = FormallySmooth.liftOfSurjective g f hf hker := by rfl

@[simp, grind =]
theorem comp_surjectiveLift [FormallyEtale R A] (f : B →ₐ[R] C)
    (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f.toRingHom)) (g : A →ₐ[R] C) :
    f.comp (surjectiveLift f hf hker g) = g :=
  FormallySmooth.comp_liftOfSurjective g f hf hker

@[simp, grind =]
theorem surjectiveLift_apply [FormallyEtale R A] (f : B →ₐ[R] C)
    (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f.toRingHom))
    (g : A →ₐ[R] C) (x : A) : f (surjectiveLift f hf hker g x) = g x :=
  FormallySmooth.liftOfSurjective_apply g f hf hker x

/-- Uniqueness of `FormallyEtale.surjectiveLift` across a surjective `R`-algebra homomorphism with
nilpotent kernel. -/
theorem surjectiveLift_unique [FormallyEtale R A] (f : B →ₐ[R] C)
    (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f.toRingHom))
    {g₁ : A →ₐ[R] B} {g : A →ₐ[R] C} (hg₁ : f.comp g₁ = g) :
    g₁ = surjectiveLift f hf hker g :=
  FormallyUnramified.lift_unique' f hker g₁ (surjectiveLift f hf hker g)
    (hg₁.trans (comp_surjectiveLift f hf hker g).symm)

/-- An `R`-algebra homomorphism `g₁ : A →ₐ[R] B` equals `FormallyEtale.surjectiveLift f hf hker g`
if and only if `f.comp g₁ = g`. -/
theorem eq_surjectiveLift_iff [FormallyEtale R A] (f : B →ₐ[R] C)
    (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f.toRingHom))
    {g₁ : A →ₐ[R] B} {g : A →ₐ[R] C} :
    g₁ = surjectiveLift f hf hker g ↔ f.comp g₁ = g :=
  ⟨fun h ↦ h ▸ comp_surjectiveLift f hf hker g, surjectiveLift_unique f hf hker⟩

@[simp, grind =]
theorem surjectiveLift_comp [FormallyEtale R A] (f : B →ₐ[R] C)
    (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f.toRingHom)) (g₁ : A →ₐ[R] B) :
    surjectiveLift f hf hker (f.comp g₁) = g₁ :=
  (surjectiveLift_unique f hf hker rfl).symm

/-- Equivalence `(A →ₐ[R] B) ≃ (A →ₐ[R] C)` induced by post-composition with a surjective
`R`-algebra homomorphism `f : B →ₐ[R] C` of nilpotent kernel for formally étale `A`. -/
noncomputable def surjectiveLiftEquiv [FormallyEtale R A] (f : B →ₐ[R] C)
    (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f.toRingHom)) :
    (A →ₐ[R] B) ≃ (A →ₐ[R] C) :=
  ⟨f.comp, surjectiveLift f hf hker, surjectiveLift_comp f hf hker, comp_surjectiveLift f hf hker⟩

theorem surjectiveLiftEquiv_def [FormallyEtale R A] (f : B →ₐ[R] C)
    (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f.toRingHom)) :
    surjectiveLiftEquiv (R := R) (A := A) f hf hker =
      ⟨f.comp, surjectiveLift f hf hker, surjectiveLift_comp f hf hker,
        comp_surjectiveLift f hf hker⟩ := by rfl

@[simp, grind =]
theorem surjectiveLiftEquiv_apply [FormallyEtale R A] (f : B →ₐ[R] C)
    (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f.toRingHom)) (g₁ : A →ₐ[R] B) :
    surjectiveLiftEquiv f hf hker g₁ = f.comp g₁ := by rfl

@[simp, grind =]
theorem surjectiveLiftEquiv_symm_apply [FormallyEtale R A] (f : B →ₐ[R] C)
    (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f.toRingHom)) (g : A →ₐ[R] C) :
    (surjectiveLiftEquiv f hf hker).symm g = surjectiveLift f hf hker g := by rfl

/-- Characterization of formal étaleness by nilpotent thickenings: an `R`-algebra `A` is formally
étale over `R` if and only if reduction `(A →ₐ[R] B) → (A →ₐ[R] B ⧸ I)` is bijective for every
commutative `R`-algebra `B` in `Type max u v` and every nilpotent ideal `I` of `B`. -/
theorem iff_comp_bijective_of_isNilpotent :
    FormallyEtale R A ↔
      ∀ ⦃B : Type max u v⦄ [CommRing B] [Algebra R B] (I : Ideal B), IsNilpotent I →
        Function.Bijective ((Ideal.Quotient.mkₐ R I).comp : (A →ₐ[R] B) → A →ₐ[R] B ⧸ I) :=
  ⟨fun _ B _ _ I hI ↦ comp_bijective_of_isNilpotent R A (B := B) I hI,
    fun H ↦ iff_comp_bijective.mpr fun B _ _ I hI ↦ H (B := B) I ⟨2, hI⟩⟩

end FormallyEtale

end NilpotentLifting

/-! ### 2. Hausdorff uniqueness and adic-completion lifting -/

section AdicLifting

variable {R : Type u} {A : Type v} {B S : Type*}
  [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [CommRing S] [Algebra R S]

namespace FormallyUnramified

/-- If `A` is formally unramified over `R`, post-composition with the first-level evaluation map
`(AdicCompletion.evalOneₐ I).restrictScalars R : AdicCompletion I B →ₐ[R] B ⧸ I` is injective
without any completeness or separation assumption on `B`. -/
theorem adicCompletionEvalOneₐ_comp_injective [FormallyUnramified R A] (I : Ideal B) :
    Function.Injective
      (((AdicCompletion.evalOneₐ I).restrictScalars R).comp :
        (A →ₐ[R] AdicCompletion I B) → A →ₐ[R] B ⧸ I) := by
  intro g₁ g₂ h
  ext x : 1
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have : Subsingleton (B ⧸ I ^ 0) := by rw [pow_zero, Ideal.one_eq_top]; infer_instance
    exact Subsingleton.elim _ _
  · let q : B ⧸ I ^ n →ₐ[R] B ⧸ I := Ideal.Quotient.factorₐ R (Ideal.pow_le_self hn)
    have hker : IsNilpotent (RingHom.ker q.toRingHom) :=
      ⟨n, by
        change RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self hn)) ^ n = ⊥
        rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_quotient_self]⟩
    have hfac (g : A →ₐ[R] AdicCompletion I B) :
        q.comp (((AdicCompletion.evalₐ I n).restrictScalars R).comp g) =
          ((AdicCompletion.evalOneₐ I).restrictScalars R).comp g := by
      ext a
      simp only [q, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Ideal.Quotient.factorₐ_apply, AdicCompletion.evalOneₐ]
      have h1n : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have h2 :
          Ideal.Quotient.factor (Ideal.pow_le_pow_right h1n) (AdicCompletion.evalₐ I n (g a)) =
            AdicCompletion.evalₐ I 1 (g a) := by
        obtain ⟨c, hc⟩ := AdicCompletion.mk_surjective I B (g a)
        rw [← hc]
        exact AdicCompletion.Ideal.mk_eq_mk I h1n c
      rw [← h2]
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n (g a))
      rw [← hy]; rfl
    exact DFunLike.congr_fun
      (lift_unique' q hker _ _ ((hfac g₁).trans (h.trans (hfac g₂).symm))) x

/-- Pointwise extensionality for `R`-algebra homomorphisms from a formally unramified `R`-algebra
into an `I`-adic completion `AdicCompletion I B` via `AdicCompletion.evalOneₐ I`. -/
theorem ext_adicCompletion [FormallyUnramified R A] {I : Ideal B}
    {g₁ g₂ : A →ₐ[R] AdicCompletion I B}
    (H : ∀ x, AdicCompletion.evalOneₐ I (g₁ x) = AdicCompletion.evalOneₐ I (g₂ x)) : g₁ = g₂ :=
  adicCompletionEvalOneₐ_comp_injective I (AlgHom.ext H)

/-- If `A` is formally unramified over `R` and `B` is `I`-adically Hausdorff, post-composition with
`Ideal.Quotient.mkₐ R I : B →ₐ[R] B ⧸ I` is injective on `A →ₐ[R] B`. -/
theorem mkₐ_comp_injective_of_isHausdorff [FormallyUnramified R A] (I : Ideal B)
    [IsHausdorff I B] :
    Function.Injective ((Ideal.Quotient.mkₐ R I).comp : (A →ₐ[R] B) → A →ₐ[R] B ⧸ I) := by
  intro g₁ g₂ h
  have hiInf : ⨅ i : ℕ, I ^ i = ⊥ := by
    simpa [Ideal.smul_eq_mul, Ideal.mul_top] using (‹IsHausdorff I B›).iInf_pow_smul
  exact ext_of_iInf I hiInf fun x ↦ DFunLike.congr_fun h x

/-- Pointwise extensionality for `R`-algebra homomorphisms from a formally unramified `R`-algebra
into an `I`-adically Hausdorff `R`-algebra `B` modulo `I`. -/
theorem ext_of_isHausdorff [FormallyUnramified R A] (I : Ideal B) [IsHausdorff I B]
    {g₁ g₂ : A →ₐ[R] B}
    (H : ∀ x, Ideal.Quotient.mk I (g₁ x) = Ideal.Quotient.mk I (g₂ x)) : g₁ = g₂ :=
  mkₐ_comp_injective_of_isHausdorff I (AlgHom.ext H)

end FormallyUnramified

namespace FormallyEtale

/-- The unique `R`-algebra lift `A →ₐ[R] AdicCompletion I B` of `g : A →ₐ[R] B ⧸ I` when `A` is
formally étale over `R`. -/
noncomputable def adicCompletionLift [FormallyEtale R A] (I : Ideal B)
    (g : A →ₐ[R] B ⧸ I) : A →ₐ[R] AdicCompletion I B :=
  (FormallySmooth.exists_adicCompletionEvalOneₐ_comp_eq g).choose

@[simp, grind =]
theorem evalOneₐ_comp_adicCompletionLift [FormallyEtale R A] (I : Ideal B) (g : A →ₐ[R] B ⧸ I) :
    ((AdicCompletion.evalOneₐ I).restrictScalars R).comp (adicCompletionLift I g) = g :=
  (FormallySmooth.exists_adicCompletionEvalOneₐ_comp_eq g).choose_spec

/-- If `A` is formally étale over `R`, post-composition with
`(AdicCompletion.evalOneₐ I).restrictScalars R : AdicCompletion I B →ₐ[R] B ⧸ I` is bijective for
every commutative `R`-algebra `B` and ideal `I` of `B` (without assuming `B` complete or
Hausdorff). -/
theorem adicCompletionEvalOneₐ_comp_bijective [FormallyEtale R A] (I : Ideal B) :
    Function.Bijective
      (((AdicCompletion.evalOneₐ I).restrictScalars R).comp :
        (A →ₐ[R] AdicCompletion I B) → A →ₐ[R] B ⧸ I) :=
  ⟨FormallyUnramified.adicCompletionEvalOneₐ_comp_injective I,
    fun g ↦ ⟨adicCompletionLift I g, evalOneₐ_comp_adicCompletionLift I g⟩⟩

theorem adicCompletionLift_def [FormallyEtale R A] (I : Ideal B) (g : A →ₐ[R] B ⧸ I) :
    adicCompletionLift I g =
      (Equiv.ofBijective _ (adicCompletionEvalOneₐ_comp_bijective (R := R) (A := A) I)).symm g := by
  let e := Equiv.ofBijective _ (adicCompletionEvalOneₐ_comp_bijective (R := R) (A := A) I)
  exact e.injective ((evalOneₐ_comp_adicCompletionLift I g).trans (e.apply_symm_apply g).symm)

@[simp, grind =]
theorem evalOneₐ_adicCompletionLift [FormallyEtale R A] (I : Ideal B)
    (g : A →ₐ[R] B ⧸ I) (x : A) : AdicCompletion.evalOneₐ I (adicCompletionLift I g x) = g x :=
  DFunLike.congr_fun (evalOneₐ_comp_adicCompletionLift I g) x

/-- Uniqueness of `FormallyEtale.adicCompletionLift` into `AdicCompletion I B`. -/
theorem adicCompletionLift_unique [FormallyEtale R A] (I : Ideal B)
    {f : A →ₐ[R] AdicCompletion I B} {g : A →ₐ[R] B ⧸ I}
    (hf : ((AdicCompletion.evalOneₐ I).restrictScalars R).comp f = g) :
    f = adicCompletionLift I g :=
  FormallyUnramified.adicCompletionEvalOneₐ_comp_injective I
    (hf.trans (evalOneₐ_comp_adicCompletionLift I g).symm)

/-- An `R`-algebra homomorphism `f : A →ₐ[R] AdicCompletion I B` equals
`FormallyEtale.adicCompletionLift I g` if and only if its first-level reduction equals `g`. -/
theorem eq_adicCompletionLift_iff [FormallyEtale R A] (I : Ideal B)
    {f : A →ₐ[R] AdicCompletion I B} {g : A →ₐ[R] B ⧸ I} :
    f = adicCompletionLift I g ↔
      ((AdicCompletion.evalOneₐ I).restrictScalars R).comp f = g :=
  ⟨fun h ↦ h ▸ evalOneₐ_comp_adicCompletionLift I g, adicCompletionLift_unique I⟩

@[simp, grind =]
theorem adicCompletionLift_evalOneₐ_comp [FormallyEtale R A] (I : Ideal B)
    (f : A →ₐ[R] AdicCompletion I B) :
    adicCompletionLift I (((AdicCompletion.evalOneₐ I).restrictScalars R).comp f) = f :=
  (adicCompletionLift_unique I rfl).symm

/-- Canonical equivalence `(A →ₐ[R] AdicCompletion I B) ≃ (A →ₐ[R] B ⧸ I)` for any formally étale
`R`-algebra `A`, commutative `R`-algebra `B`, and ideal `I` of `B` (with no completeness
assumption on `B`). -/
noncomputable def adicCompletionLiftEquiv [FormallyEtale R A] (I : Ideal B) :
    (A →ₐ[R] AdicCompletion I B) ≃ (A →ₐ[R] B ⧸ I) :=
  ⟨((AdicCompletion.evalOneₐ I).restrictScalars R).comp, adicCompletionLift I,
    adicCompletionLift_evalOneₐ_comp I, evalOneₐ_comp_adicCompletionLift I⟩

theorem adicCompletionLiftEquiv_def [FormallyEtale R A] (I : Ideal B) :
    adicCompletionLiftEquiv (R := R) (A := A) I =
      ⟨((AdicCompletion.evalOneₐ I).restrictScalars R).comp, adicCompletionLift I,
        adicCompletionLift_evalOneₐ_comp I, evalOneₐ_comp_adicCompletionLift I⟩ := by rfl

@[simp, grind =]
theorem adicCompletionLiftEquiv_apply [FormallyEtale R A] (I : Ideal B)
    (f : A →ₐ[R] AdicCompletion I B) :
    adicCompletionLiftEquiv I f = ((AdicCompletion.evalOneₐ I).restrictScalars R).comp f := by rfl

@[simp, grind =]
theorem adicCompletionLiftEquiv_symm_apply [FormallyEtale R A] (I : Ideal B)
    (g : A →ₐ[R] B ⧸ I) : (adicCompletionLiftEquiv I).symm g = adicCompletionLift I g := by rfl

/-- The unique `R`-algebra lift `A →ₐ[R] B` of `g : A →ₐ[R] B ⧸ I` into an `I`-adically complete
`R`-algebra `B` when `A` is formally étale over `R`. -/
noncomputable def isAdicCompleteLift [FormallyEtale R A] (I : Ideal B) [IsAdicComplete I B]
    (g : A →ₐ[R] B ⧸ I) : A →ₐ[R] B :=
  ((AdicCompletion.ofAlgEquiv I).symm.toAlgHom.restrictScalars R).comp (adicCompletionLift I g)

theorem isAdicCompleteLift_def [FormallyEtale R A] (I : Ideal B) [IsAdicComplete I B]
    (g : A →ₐ[R] B ⧸ I) :
    isAdicCompleteLift I g =
      ((AdicCompletion.ofAlgEquiv I).symm.toAlgHom.restrictScalars R).comp
        (adicCompletionLift I g) := by rfl

@[simp, grind =]
theorem mkₐ_comp_isAdicCompleteLift [FormallyEtale R A] (I : Ideal B) [IsAdicComplete I B]
    (g : A →ₐ[R] B ⧸ I) : (Ideal.Quotient.mkₐ R I).comp (isAdicCompleteLift I g) = g := by
  ext x; simp [isAdicCompleteLift]

/-- If `A` is formally étale over `R` and `B` is `I`-adically complete, post-composition with
`Ideal.Quotient.mkₐ R I : B →ₐ[R] B ⧸ I` is bijective on `A →ₐ[R] B`. -/
theorem mkₐ_comp_bijective_of_isAdicComplete [FormallyEtale R A] (I : Ideal B)
    [IsAdicComplete I B] :
    Function.Bijective ((Ideal.Quotient.mkₐ R I).comp : (A →ₐ[R] B) → A →ₐ[R] B ⧸ I) :=
  ⟨FormallyUnramified.mkₐ_comp_injective_of_isHausdorff I,
    fun g ↦ ⟨isAdicCompleteLift I g, mkₐ_comp_isAdicCompleteLift I g⟩⟩

@[simp, grind =]
theorem mk_isAdicCompleteLift [FormallyEtale R A] (I : Ideal B) [IsAdicComplete I B]
    (g : A →ₐ[R] B ⧸ I) (x : A) : Ideal.Quotient.mk I (isAdicCompleteLift I g x) = g x :=
  DFunLike.congr_fun (mkₐ_comp_isAdicCompleteLift I g) x

/-- Uniqueness of `FormallyEtale.isAdicCompleteLift` into an `I`-adically complete target `B`. -/
theorem isAdicCompleteLift_unique [FormallyEtale R A] (I : Ideal B) [IsAdicComplete I B]
    {f : A →ₐ[R] B} {g : A →ₐ[R] B ⧸ I} (hf : (Ideal.Quotient.mkₐ R I).comp f = g) :
    f = isAdicCompleteLift I g :=
  FormallyUnramified.mkₐ_comp_injective_of_isHausdorff I
    (hf.trans (mkₐ_comp_isAdicCompleteLift I g).symm)

/-- An `R`-algebra homomorphism `f : A →ₐ[R] B` into an `I`-adically complete `R`-algebra `B`
equals `FormallyEtale.isAdicCompleteLift I g` if and only if reducing `f` modulo `I` gives `g`. -/
theorem eq_isAdicCompleteLift_iff [FormallyEtale R A] (I : Ideal B) [IsAdicComplete I B]
    {f : A →ₐ[R] B} {g : A →ₐ[R] B ⧸ I} :
    f = isAdicCompleteLift I g ↔ (Ideal.Quotient.mkₐ R I).comp f = g :=
  ⟨fun h ↦ h ▸ mkₐ_comp_isAdicCompleteLift I g, isAdicCompleteLift_unique I⟩

@[simp, grind =]
theorem isAdicCompleteLift_mkₐ_comp [FormallyEtale R A] (I : Ideal B) [IsAdicComplete I B]
    (f : A →ₐ[R] B) : isAdicCompleteLift I ((Ideal.Quotient.mkₐ R I).comp f) = f :=
  (isAdicCompleteLift_unique I rfl).symm

/-- Canonical equivalence `(A →ₐ[R] B) ≃ (A →ₐ[R] B ⧸ I)` for a formally étale `R`-algebra `A`
and an `I`-adically complete `R`-algebra `B`. -/
noncomputable def isAdicCompleteLiftEquiv [FormallyEtale R A] (I : Ideal B) [IsAdicComplete I B] :
    (A →ₐ[R] B) ≃ (A →ₐ[R] B ⧸ I) :=
  ⟨(Ideal.Quotient.mkₐ R I).comp, isAdicCompleteLift I,
    isAdicCompleteLift_mkₐ_comp I, mkₐ_comp_isAdicCompleteLift I⟩

theorem isAdicCompleteLiftEquiv_def [FormallyEtale R A] (I : Ideal B) [IsAdicComplete I B] :
    isAdicCompleteLiftEquiv (R := R) (A := A) I =
      ⟨(Ideal.Quotient.mkₐ R I).comp, isAdicCompleteLift I,
        isAdicCompleteLift_mkₐ_comp I, mkₐ_comp_isAdicCompleteLift I⟩ := by rfl

@[simp, grind =]
theorem isAdicCompleteLiftEquiv_apply [FormallyEtale R A] (I : Ideal B)
    [IsAdicComplete I B] (f : A →ₐ[R] B) :
    isAdicCompleteLiftEquiv I f = (Ideal.Quotient.mkₐ R I).comp f := by rfl

@[simp, grind =]
theorem isAdicCompleteLiftEquiv_symm_apply [FormallyEtale R A] (I : Ideal B)
    [IsAdicComplete I B] (g : A →ₐ[R] B ⧸ I) :
    (isAdicCompleteLiftEquiv I).symm g = isAdicCompleteLift I g := by rfl

/-- Canonical formal `R`-algebra section `A →ₐ[R] AdicCompletion (RingHom.ker (f : S →+* A)) S`
of any surjective `R`-algebra homomorphism `f : S →ₐ[R] A` onto a formally étale `R`-algebra `A`. -/
noncomputable def kerProjSection [FormallyEtale R A] (f : S →ₐ[R] A)
    (hf : Function.Surjective f) : A →ₐ[R] AdicCompletion (RingHom.ker (f : S →+* A)) S :=
  adicCompletionLift (RingHom.ker (f : S →+* A))
    (Ideal.quotientKerAlgEquivOfSurjective hf).symm.toAlgHom

theorem kerProjSection_def [FormallyEtale R A] (f : S →ₐ[R] A) (hf : Function.Surjective f) :
    kerProjSection f hf =
      adicCompletionLift (RingHom.ker (f : S →+* A))
        (Ideal.quotientKerAlgEquivOfSurjective hf).symm.toAlgHom := by rfl

@[simp, grind =]
theorem kerProj_comp_kerProjSection [FormallyEtale R A] (f : S →ₐ[R] A)
    (hf : Function.Surjective f) :
    (AdicCompletion.kerProj hf).comp (kerProjSection f hf) = AlgHom.id R A := by
  ext x; simp [AdicCompletion.kerProj, kerProjSection]

@[simp, grind =]
theorem kerProj_kerProjSection [FormallyEtale R A] (f : S →ₐ[R] A)
    (hf : Function.Surjective f) (x : A) :
    AdicCompletion.kerProj hf (kerProjSection f hf x) = x :=
  DFunLike.congr_fun (kerProj_comp_kerProjSection f hf) x

/-- Uniqueness of the formal section `FormallyEtale.kerProjSection f hf`. -/
theorem kerProjSection_unique [FormallyEtale R A] (f : S →ₐ[R] A)
    (hf : Function.Surjective f) {g : A →ₐ[R] AdicCompletion (RingHom.ker (f : S →+* A)) S}
    (hg : (AdicCompletion.kerProj hf).comp g = AlgHom.id R A) :
    g = kerProjSection f hf := by
  refine adicCompletionLift_unique _ (AlgHom.ext fun x ↦
    (Ideal.quotientKerAlgEquivOfSurjective hf).injective ?_)
  simpa [AdicCompletion.kerProj] using DFunLike.congr_fun hg x

/-- An `R`-algebra map `g : A →ₐ[R] AdicCompletion (RingHom.ker (f : S →+* A)) S` equals
`FormallyEtale.kerProjSection f hf` if and only if `(AdicCompletion.kerProj hf).comp g = id`. -/
theorem eq_kerProjSection_iff [FormallyEtale R A] (f : S →ₐ[R] A)
    (hf : Function.Surjective f) {g : A →ₐ[R] AdicCompletion (RingHom.ker (f : S →+* A)) S} :
    g = kerProjSection f hf ↔ (AdicCompletion.kerProj hf).comp g = AlgHom.id R A :=
  ⟨fun h ↦ h ▸ kerProj_comp_kerProjSection f hf, kerProjSection_unique f hf⟩

/-- Every surjective `R`-algebra homomorphism `f : S →ₐ[R] A` onto a formally étale `R`-algebra `A`
admits a unique `R`-algebra section `σ : A →ₐ[R] AdicCompletion (RingHom.ker (f : S →+* A)) S` of
`AdicCompletion.kerProj hf`. -/
theorem existsUnique_kerProj_comp_eq_id [FormallyEtale R A] (f : S →ₐ[R] A)
    (hf : Function.Surjective f) :
    ∃! g : A →ₐ[R] AdicCompletion (RingHom.ker (f : S →+* A)) S,
      (AdicCompletion.kerProj hf).comp g = AlgHom.id R A :=
  ⟨kerProjSection f hf, kerProj_comp_kerProjSection f hf, fun _ hg ↦ kerProjSection_unique f hf hg⟩

end FormallyEtale

end AdicLifting

/-! ### 3. Permanence under $R$-algebra retracts -/

section Retracts

variable {R A C : Type*} [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]

/-- Formal unramifiedness descends along an `R`-algebra retract `β ∘ α = id`. -/
theorem FormallyUnramified.of_retract [FormallyUnramified R C]
    (α : A →ₐ[R] C) (β : C →ₐ[R] A) (h : β.comp α = AlgHom.id R A) : FormallyUnramified R A :=
  FormallyUnramified.of_surjective β fun a ↦ ⟨α a, DFunLike.congr_fun h a⟩

/-- Formal étaleness descends along an `R`-algebra retract `β ∘ α = id`. -/
theorem FormallyEtale.of_retract [FormallyEtale R C]
    (α : A →ₐ[R] C) (β : C →ₐ[R] A) (h : β.comp α = AlgHom.id R A) : FormallyEtale R A :=
  have := FormallyUnramified.of_retract α β h
  have := FormallySmooth.of_retract α β h
  FormallyEtale.of_formallyUnramified_and_formallySmooth

/-- If `C` is a finitely generated `R`-algebra and `β : C →ₐ[R] A` admits an `R`-algebra section
`α : A →ₐ[R] C` (`β ∘ α = id`), then the ideal `RingHom.ker β.toRingHom` of `C` is finitely
generated. -/
theorem FiniteType.ker_fg_of_retract [FiniteType R C]
    (α : A →ₐ[R] C) (β : C →ₐ[R] A) (h : β.comp α = AlgHom.id R A) :
    (RingHom.ker β.toRingHom).FG := by
  classical
  obtain ⟨s, hs⟩ := FiniteType.out (R := R) (A := C)
  let t : Finset C := s.image fun c ↦ c - α (β c)
  refine ⟨t, le_antisymm (Ideal.span_le.mpr fun x hx ↦ ?_) fun c hc ↦ ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub]
    have hβc : β (α (β c)) = β c := DFunLike.congr_fun h (β c)
    rw [hβc, sub_self]
  · set J : Ideal C := Ideal.span (t : Set C)
    let q : C →ₐ[R] C ⧸ J := Ideal.Quotient.mkₐ R J
    have hq_eq : q = q.comp (α.comp β) := AlgHom.ext_of_adjoin_eq_top hs fun x hx ↦ by
      simp only [q, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hc
    simpa [q, hc, Ideal.Quotient.eq_zero_iff_mem] using DFunLike.congr_fun hq_eq c

/-- Being of finite type over `R` descends along an `R`-algebra retract `β ∘ α = id`. -/
theorem FiniteType.of_retract [FiniteType R C]
    (α : A →ₐ[R] C) (β : C →ₐ[R] A) (h : β.comp α = AlgHom.id R A) : FiniteType R A :=
  FiniteType.of_surjective β fun a ↦ ⟨α a, DFunLike.congr_fun h a⟩

/-- Finite presentation over `R` descends along an `R`-algebra retract `β ∘ α = id`. -/
theorem FinitePresentation.of_retract [FinitePresentation R C]
    (α : A →ₐ[R] C) (β : C →ₐ[R] A) (h : β.comp α = AlgHom.id R A) : FinitePresentation R A :=
  FinitePresentation.of_surjective (fun a ↦ ⟨α a, DFunLike.congr_fun h a⟩)
    (FiniteType.ker_fg_of_retract α β h)

/-- Unramifiedness over `R` descends along an `R`-algebra retract `β ∘ α = id`. -/
theorem Unramified.of_retract [Unramified R C]
    (α : A →ₐ[R] C) (β : C →ₐ[R] A) (h : β.comp α = AlgHom.id R A) : Unramified R A :=
  ⟨FormallyUnramified.of_retract α β h, FiniteType.of_retract α β h⟩

/-- Smoothness over `R` descends along an `R`-algebra retract `β ∘ α = id`. -/
theorem Smooth.of_retract [Smooth R C]
    (α : A →ₐ[R] C) (β : C →ₐ[R] A) (h : β.comp α = AlgHom.id R A) : Smooth R A :=
  ⟨FormallySmooth.of_retract α β h, FinitePresentation.of_retract α β h⟩

/-- Étaleness over `R` descends along an `R`-algebra retract `β ∘ α = id`. -/
theorem Etale.of_retract [Etale R C]
    (α : A →ₐ[R] C) (β : C →ₐ[R] A) (h : β.comp α = AlgHom.id R A) : Etale R A :=
  ⟨FormallyEtale.of_retract α β h, FinitePresentation.of_retract α β h⟩

end Retracts

end Algebra

/-! ### 4. Locally nilpotent Henselianity and nilpotent invariance of `CommAlgCat.FiniteEtale` -/

namespace Ideal

variable {R : Type*} [CommRing R]

/-- For every commutative ring `R`, the pair `(R, nilradical R)` is a Henselian pair (without
any Noetherian or bounded-nilpotency-index assumption on `nilradical R`), upgrading the
Mathlib instance `HenselianRing R (⊥ : Ideal R)` along `(0 : Ideal R).radical`. -/
instance henselianRing_nilradical : HenselianRing R (nilradical R) := by
  change HenselianRing R (0 : Ideal R).radical
  rw [Submodule.zero_eq_bot]; infer_instance

/-- Elementwise form of `Ideal.henselianRing_of_le_nilradical`: if every element of `I` is
nilpotent in `R`, then `(R, I)` is a Henselian pair. -/
theorem henselianRing_of_forall_isNilpotent {I : Ideal R} (hI : ∀ x ∈ I, IsNilpotent x) :
    HenselianRing R I :=
  henselianRing_of_le_nilradical hI

end Ideal

namespace CommAlgCat.FiniteEtale

variable {R : Type u} [CommRing R]

/-- **Topological invariance of finite étale algebras modulo a locally nilpotent ideal.** For any
commutative ring `R` and any ideal `I ≤ nilradical R`, base change `E ↦ (R ⧸ I) ⊗[R] E` is an
equivalence of categories between `CommAlgCat.FiniteEtale R` and
`CommAlgCat.FiniteEtale (R ⧸ I)`. -/
theorem isEquivalence_baseChange_quotient_of_le_nilradical {I : Ideal R} (hI : I ≤ nilradical R) :
    (baseChange.{u} R (R ⧸ I)).IsEquivalence :=
  have : HenselianRing R I := Ideal.henselianRing_of_le_nilradical hI
  inferInstance

/-- Elementwise form of `isEquivalence_baseChange_quotient_of_le_nilradical`: if every element of
`I : Ideal R` is nilpotent, base change to `R ⧸ I` is an equivalence of finite étale algebra
categories. -/
theorem isEquivalence_baseChange_quotient_of_forall_isNilpotent {I : Ideal R}
    (hI : ∀ x ∈ I, IsNilpotent x) : (baseChange.{u} R (R ⧸ I)).IsEquivalence :=
  isEquivalence_baseChange_quotient_of_le_nilradical hI

/-- Base change `E ↦ (R ⧸ nilradical R) ⊗[R] E` from finite étale `R`-algebras to finite étale
algebras over the reduced quotient `R ⧸ nilradical R` is an equivalence of categories. -/
instance isEquivalence_baseChange_quotient_nilradical :
    (baseChange.{u} R (R ⧸ nilradical R)).IsEquivalence :=
  inferInstance

/-- For any surjective algebra map `R → S` (with `R` and `S` in the same universe) whose kernel is
contained in `nilradical R`, base change `E ↦ S ⊗[R] E` is an equivalence from
`CommAlgCat.FiniteEtale R` to `CommAlgCat.FiniteEtale S`. -/
theorem isEquivalence_baseChange_of_surjective_of_ker_le_nilradical
    {S : Type u} [CommRing S] [Algebra R S] (hsurj : Function.Surjective (algebraMap R S))
    (hker : RingHom.ker (algebraMap R S) ≤ nilradical R) :
    (baseChange.{u} R S).IsEquivalence :=
  have : HenselianRing R (RingHom.ker (algebraMap R S)) :=
    Ideal.henselianRing_of_le_nilradical hker
  isEquivalence_baseChange_of_surjective hsurj

end CommAlgCat.FiniteEtale

/-! ### 5. Non-vacuity and sharpness witnesses on `[Nontrivial]` carriers -/

namespace Algebra.FormallyEtale

/-- In `ZMod 8`, the ideal `(2)` is not square-zero (`(2)^2 = (4) ≠ ⊥`). -/
theorem zmodEight_span_two_pow_two_ne_bot : (Ideal.span {(2 : ZMod 8)}) ^ 2 ≠ ⊥ := by
  rw [Ideal.span_singleton_pow, ne_eq, Ideal.span_singleton_eq_bot]; decide

/-- In `ZMod 8`, the ideal `(2)` has nilpotency index `3` (`(2)^3 = ⊥`). -/
theorem zmodEight_span_two_pow_three_eq_bot : (Ideal.span {(2 : ZMod 8)}) ^ 3 = ⊥ := by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]; decide

/-- The residual quotient `ZMod 8 ⧸ Ideal.span {(2 : ZMod 8)}` is nontrivial. -/
theorem nontrivial_quotient_zmodEight_span_two :
    Nontrivial (ZMod 8 ⧸ Ideal.span {(2 : ZMod 8)}) := by
  refine Ideal.Quotient.nontrivial_iff.mpr fun h ↦ ?_
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (h ▸ Submodule.mem_top : (1 : ZMod 8) ∈ _)
  revert c hc; decide

/-- Higher-order nilpotent lifting witness: over the non-square-zero nilpotent ideal
`I = Ideal.span {(2 : ZMod 8)}` (`I ^ 2 ≠ ⊥`, `I ^ 3 = ⊥`), `Localization.Away (3 : ℤ)` admits a
morphism into the nontrivial quotient `ZMod 8 ⧸ I` whose unique lift `FormallyEtale.lift` into
`ZMod 8` sends `(3 : ℤ)⁻¹` to `3 : ZMod 8`. -/
theorem existsUnique_lift_localizationAway_three_zmodEight :
    let I : Ideal (ZMod 8) := Ideal.span {(2 : ZMod 8)}
    let hI : IsNilpotent I := ⟨3, zmodEight_span_two_pow_three_eq_bot⟩
    ∃ g₀ : Localization.Away (3 : ℤ) →ₐ[ℤ] ZMod 8 ⧸ I,
      lift I hI g₀ (IsLocalization.Away.invSelf (S := Localization.Away (3 : ℤ)) (3 : ℤ)) = 3 ∧
        ∃! g : Localization.Away (3 : ℤ) →ₐ[ℤ] ZMod 8,
          (Ideal.Quotient.mkₐ ℤ I).comp g = g₀ := by
  intro I hI
  have hu8 : IsUnit ((Algebra.ofId ℤ (ZMod 8)) 3) := ⟨⟨3, 3, by decide, by decide⟩, by simp⟩
  let g₁ : Localization.Away (3 : ℤ) →ₐ[ℤ] ZMod 8 :=
    IsLocalization.Away.liftAlgHom (A := ℤ) (S := Localization.Away (3 : ℤ)) (3 : ℤ) hu8
  refine ⟨(Ideal.Quotient.mkₐ ℤ I).comp g₁, ?_, g₁, rfl, fun g hg ↦
    (lift_unique I hI hg).trans (lift_mkₐ_comp I hI g₁)⟩
  rw [lift_mkₐ_comp]
  apply hu8.mul_left_cancel
  have hmul := map_mul g₁ (algebraMap ℤ (Localization.Away (3 : ℤ)) 3)
    (IsLocalization.Away.invSelf (S := Localization.Away (3 : ℤ)) (3 : ℤ))
  rw [IsLocalization.Away.mul_invSelf, map_one, g₁.commutes] at hmul
  exact hmul.symm.trans (by decide : (Algebra.ofId ℤ (ZMod 8)) 3 * (3 : ZMod 8) = 1).symm

/-- Separation of formal smoothness from formal étaleness: `ℚ[X]` is formally smooth over `ℚ`
(infinitesimal lifts exist), whereas `¬ FormallyEtale ℚ ℚ[X]` because evaluating `X` at `0` and
`ε` in `DualNumber ℚ` yields distinct lifts that agree modulo `(ε)`. -/
theorem formallySmooth_and_not_formallyEtale_polynomial_rat :
    FormallySmooth ℚ ℚ[X] ∧ ¬ FormallyEtale ℚ ℚ[X] := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  let g₁ : ℚ[X] →ₐ[ℚ] DualNumber ℚ := Polynomial.aeval 0
  let g₂ : ℚ[X] →ₐ[ℚ] DualNumber ℚ := Polynomial.aeval (DualNumber.eps : DualNumber ℚ)
  let I : Ideal (DualNumber ℚ) := Ideal.span {(DualNumber.eps : DualNumber ℚ)}
  have hI : I ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, DualNumber.eps_pow_two, Ideal.span_singleton_eq_bot]
  have heq : (Ideal.Quotient.mkₐ ℚ I).comp g₁ = (Ideal.Quotient.mkₐ ℚ I).comp g₂ := by
    ext
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, g₁, g₂, Polynomial.aeval_X, map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)).symm
  have h0 : (0 : DualNumber ℚ) = DualNumber.eps := by
    simpa [g₁, g₂] using DFunLike.congr_fun ((comp_bijective ℚ ℚ[X] I hI).1 heq) Polynomial.X
  have hsnd := congrArg TrivSqZeroExt.snd h0
  simp at hsnd

/-- The quotient `ℚ[X] ⧸ Ideal.span {X}` is a nontrivial `ℚ[X]`-algebra. -/
theorem nontrivial_quotient_polynomial_span_X_rat :
    Nontrivial (ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X])}) := by
  refine Ideal.Quotient.nontrivial_iff.mpr fun h ↦ ?_
  have h1 : (1 : ℚ[X]) ∈ Ideal.span {(Polynomial.X : ℚ[X])} := h ▸ Submodule.mem_top
  have hdeg := Polynomial.natDegree_le_of_dvd (Ideal.mem_span_singleton.mp h1) one_ne_zero
  simp at hdeg

/-- Separation of formal unramifiedness from formal étaleness (quotient presentation):
`ℚ[X] ⧸ Ideal.span {X}` is formally unramified over `ℚ[X]` (infinitesimal lifts are unique), yet
`¬ FormallyEtale ℚ[X] (ℚ[X] ⧸ Ideal.span {X})` because `(X)` is not idempotent in `ℚ[X]`. -/
theorem formallyUnramified_and_not_formallyEtale_quotient_span_X_rat :
    FormallyUnramified ℚ[X] (ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X])}) ∧
      ¬ FormallyEtale ℚ[X] (ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X])}) := by
  refine ⟨inferInstance, ?_⟩
  rw [iff_of_surjective Ideal.Quotient.mk_surjective, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
  intro hidem
  have hX : (Polynomial.X : ℚ[X]) ∈ (Ideal.span {(Polynomial.X : ℚ[X])}) ^ 2 := by
    rw [pow_two, hidem.eq]; exact Ideal.mem_span_singleton_self _
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hX
  have hdeg := Polynomial.natDegree_le_of_dvd hX Polynomial.X_ne_zero
  simp at hdeg

/-- Separation of formal unramifiedness from formal étaleness (evaluation presentation):
equipping `ℚ` with the `ℚ[X]`-algebra structure `Polynomial.aeval 0` yields
`FormallyUnramified ℚ[X] ℚ` and `¬ FormallyEtale ℚ[X] ℚ`. -/
theorem formallyUnramified_and_not_formallyEtale_rat_of_aeval_zero :
    let : Algebra ℚ[X] ℚ := (Polynomial.aeval (0 : ℚ)).toRingHom.toAlgebra
    FormallyUnramified ℚ[X] ℚ ∧ ¬ FormallyEtale ℚ[X] ℚ := by
  let _ : Algebra ℚ[X] ℚ := (Polynomial.aeval (0 : ℚ)).toRingHom.toAlgebra
  have halg (p : ℚ[X]) : algebraMap ℚ[X] ℚ p = Polynomial.aeval (0 : ℚ) p := rfl
  have hsurj : Function.Surjective (algebraMap ℚ[X] ℚ) := fun q ↦
    ⟨Polynomial.C q, by rw [halg, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]⟩
  refine ⟨FormallyUnramified.of_surjective (Algebra.ofId ℚ[X] ℚ) hsurj, ?_⟩
  rw [iff_of_surjective hsurj]
  intro hidem
  have hX2 : (Polynomial.X : ℚ[X]) ∈ (RingHom.ker (algebraMap ℚ[X] ℚ)) ^ 2 := by
    rw [pow_two, hidem.eq, RingHom.mem_ker, halg, Polynomial.aeval_X]
  have hle : RingHom.ker (algebraMap ℚ[X] ℚ) ≤ Ideal.span {Polynomial.X} := fun p hp ↦ by
    rw [RingHom.mem_ker, halg, Polynomial.coe_aeval_eq_eval] at hp
    rwa [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  have hX_mem : (Polynomial.X : ℚ[X]) ∈ Ideal.span {(Polynomial.X : ℚ[X]) ^ 2} := by
    rw [← Ideal.span_singleton_pow]; exact Ideal.pow_right_mono hle 2 hX2
  have hdeg := Polynomial.natDegree_le_of_dvd (Ideal.mem_span_singleton.mp hX_mem)
    Polynomial.X_ne_zero
  simp at hdeg

end Algebra.FormallyEtale

end
