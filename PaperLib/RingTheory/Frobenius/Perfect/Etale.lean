module

public import PaperLib.RingTheory.Jacobson.PerfectClosure
public import Mathlib.RingTheory.RingHom.Etale

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Infinitesimal Rigidity, Formal Étaleness, and Étale Permanence of Perfect Rings

This module develops the differential, infinitesimal, relative Frobenius, and étale permanence
theory of commutative rings in prime characteristic:

1. **Vanishing of derivations, Kähler differentials, and formal unramifiedness**: over any
   commutative semiring `R`, any commutative `R`-algebra `A` with `(p : A) = 0` and surjective
   `x ↦ x ^ p` has zero `R`-derivations (`Derivation.eq_zero_of_surjective_pow`),
   trivial `Ω[A⁄R]` (`KaehlerDifferential.subsingleton_of_surjective_pow`), and is formally
   unramified over `R` (`Algebra.FormallyUnramified.of_surjective_pow`).
2. **Infinitesimal rigidity and formal étaleness between perfect rings**: when `p` is prime and both
   `A` and `B` are perfect with `(p : A) = 0`, restriction modulo any nilpotent ideal `I` of `C` is
   an explicit equivalence `(B →ₐ[A] C) ≃ (B →ₐ[A] C ⧸ I)` (`PerfectRing.algHomQuotientEquiv`), so
   `B` is formally étale, formally smooth, and has `Subsingleton (Algebra.H1Cotangent A B)`.
3. **Étale `p`-radical isomorphisms, relative Frobenius, and étale permanence**: every étale
   `p`-radical ring homomorphism with `(p : R) = 0` (`p` prime) is a ring isomorphism
   (`IsPRadical.bijective_of_etale`, `IsPRadical.ringEquivOfEtale`); on the Frobenius twist
   `A ⊗[PaperLib.FrobeniusBase A p hA] B`, the relative Frobenius `PaperLib.relativeFrobeniusAlgHom`
   (`a ⊗ₜ b ↦ algebraMap A B a * b ^ p`) becomes an `A`-algebra equivalence for étale `B`
   (`PaperLib.relativeFrobeniusAlgEquiv`), yielding `PaperLib.powRingHom_etale_iff_perfectRing` and
   `Algebra.Etale.perfectRing`.
4. **Nontrivial witnesses**: `PerfectClosure (Polynomial (ZMod 2)) 2` separates formal
   unramifiedness from formal smoothness, and `Localization.Away Polynomial.X` witnesses a
   nontrivial relative Frobenius equivalence over an imperfect base.

## Main declarations

* `Derivation.apply_eq_zero_of_surjective_pow`, `Derivation.eq_zero_of_surjective_pow`,
  `Derivation.subsingleton_of_surjective_pow`, `KaehlerDifferential.D_eq_zero_of_surjective_pow`,
  `KaehlerDifferential.subsingleton_of_surjective_pow`: vanishing of all `R`-derivations into
  arbitrary `A`-modules and triviality of `Ω[A⁄R]` when `(p : A) = 0` and `x ↦ x ^ p` is surjective
  on `A`.
* `Algebra.FormallyUnramified.of_surjective_pow`, `Algebra.FormallyUnramified.of_perfectRing`,
  `Algebra.FormallyUnramified.of_perfectRing_of_expChar`: formal unramifiedness of power-surjective
  and perfect `R`-algebras with no perfection hypothesis on `R`.
* `PerfectRing.algHomQuotientEquiv`, `PerfectRing.algHomQuotientEquiv_def`,
  `PerfectRing.algHomQuotientEquiv_apply`, `PerfectRing.comp_algHomQuotientEquiv_symm`,
  `PerfectRing.mk_algHomQuotientEquiv_symm_apply`: explicit equivalence
  `(B →ₐ[A] C) ≃ (B →ₐ[A] C ⧸ I)` across nilpotent ideals `I` for perfect `A` and `B`.
* `Algebra.FormallyEtale.of_perfectRing`, `Algebra.FormallyEtale.of_perfectRing_of_expChar`,
  `Algebra.FormallySmooth.of_perfectRing`, `Algebra.FormallySmooth.of_perfectRing_of_expChar`,
  `Algebra.H1Cotangent.subsingleton_of_perfectRing`,
  `Algebra.H1Cotangent.subsingleton_of_perfectRing_of_expChar`: formal étaleness, formal smoothness,
  and vanishing of `H¹(L_{B/A})` between perfect rings.
* `IsPRadical.bijective_of_etale`, `IsPRadical.ringEquivOfEtale`,
  `IsPRadical.ringEquivOfEtale_def`, `IsPRadical.ringEquivOfEtale_apply`,
  `IsPRadical.ringEquivOfEtale_symm_apply`: étale `p`-radical ring homomorphisms are ring
  isomorphisms.
* `PaperLib.FrobeniusBase`, `PaperLib.instCommRingFrobeniusBase`,
  `PaperLib.instNontrivialFrobeniusBase`, `PaperLib.toFrobeniusBase`,
  `PaperLib.nontrivial_frobeniusBase_iff`, `PaperLib.instAlgebraFrobeniusBaseSelf`,
  `PaperLib.algebraMap_frobeniusBase_self_eq`, `PaperLib.algebraMap_frobeniusBase_self`,
  `PaperLib.toFrobeniusBase_smul_self`, `PaperLib.FrobeniusTwistFactor`,
  `PaperLib.instCommRingFrobeniusTwistFactor`, `PaperLib.instNontrivialFrobeniusTwistFactor`,
  `PaperLib.toFrobeniusTwistFactor`, `PaperLib.instAlgebraFrobeniusTwistFactor`,
  `PaperLib.algebraMap_frobeniusTwistFactor_eq`, `PaperLib.algebraMap_frobeniusTwistFactor_apply`,
  `PaperLib.toFrobeniusBase_smul_frobeniusTwistFactor`, `PaperLib.relativeFrobeniusAlgHom`,
  `PaperLib.relativeFrobeniusAlgHom_def`, `PaperLib.relativeFrobeniusAlgHom_tmul`,
  `PaperLib.instIsPRadicalRelativeFrobeniusAlgHom`, `PaperLib.instEtaleFrobeniusTwistFactor`,
  `PaperLib.instEtaleTensorFrobeniusTwistFactor`, `PaperLib.etale_relativeFrobeniusAlgHom`,
  `PaperLib.bijective_relativeFrobeniusAlgHom`, `PaperLib.relativeFrobeniusAlgEquiv`,
  `PaperLib.relativeFrobeniusAlgEquiv_def`, `PaperLib.relativeFrobeniusAlgEquiv_tmul`,
  `PaperLib.relativeFrobeniusAlgEquiv_symm_pow`: diamond-free Frobenius twist carriers and relative
  Frobenius `A`-algebra isomorphism for étale algebras.
* `PaperLib.instIsPRadicalPowRingHom`, `PaperLib.powRingHom_etale_iff_perfectRing`,
  `frobenius_etale_iff_perfectRing`, `Algebra.Etale.perfectRing`,
  `Algebra.Etale.perfectRing_of_expChar`: étale Frobenius characterization of perfection and étale
  permanence of perfect rings.
* `formallyUnramified_and_not_formallySmooth_perfectClosure_polynomial`,
  `relativeFrobeniusAlgEquiv_self_polynomial_zmod_two`,
  `etale_and_not_isPRadical_localizationAway_laurent`: concrete separation and non-vacuity witnesses
  over `Polynomial (ZMod 2)`.

## References

* Bhargav Bhatt and Peter Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Inventiones mathematicae (2016), `doi:10.1007/s00222-016-0710-4`.
* Bhargav Bhatt and Peter Scholze, *The pro-étale topology for schemes*, Astérisque 369, Société
  Mathématique de France (2015), 99–201, `ISBN 978-2-85629-805-3`.
* Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge University Press (1987),
  `doi:10.1017/cbo9781139171762`.
-/

public section

namespace PaperLib

open scoped TensorProduct

/-! ### 1. Derivation and Kähler Differential Vanishing and Formal Unramifiedness -/

section DerivationVanishing

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] {p : ℕ}

/-- For any commutative `R`-algebra `A`, any `A`-module `M` carrying an `R`-module structure, and
any exponent `p : ℕ` with `(p : A) = 0` such that `x ↦ x ^ p` is surjective on `A` (including
`p = 0`), every `R`-derivation `D : Derivation R A M` vanishes at every `a : A`. -/
theorem Derivation.apply_eq_zero_of_surjective_pow (D : Derivation R A M) (hA : (p : A) = 0)
    (hsurj : Function.Surjective fun x : A ↦ x ^ p) (a : A) :
    D a = 0 := by
  obtain ⟨b, rfl⟩ := hsurj a
  rw [D.leibniz_pow b p, ← Nat.cast_smul_eq_nsmul A, hA, zero_smul]

/-- For any commutative `R`-algebra `A`, any `A`-module `M` carrying an `R`-module structure, and
any exponent `p : ℕ` with `(p : A) = 0` such that `x ↦ x ^ p` is surjective on `A`, every
`R`-derivation `D : Derivation R A M` is identically zero. -/
theorem Derivation.eq_zero_of_surjective_pow (D : Derivation R A M) (hA : (p : A) = 0)
    (hsurj : Function.Surjective fun x : A ↦ x ^ p) :
    D = 0 :=
  Derivation.ext fun a ↦ Derivation.apply_eq_zero_of_surjective_pow D hA hsurj a

/-- For any commutative `R`-algebra `A`, any `A`-module `M` carrying an `R`-module structure, and
any exponent `p : ℕ` with `(p : A) = 0` such that `x ↦ x ^ p` is surjective on `A`, the type
`Derivation R A M` of `R`-derivations from `A` to `M` is a subsingleton. -/
theorem Derivation.subsingleton_of_surjective_pow (hA : (p : A) = 0)
    (hsurj : Function.Surjective fun x : A ↦ x ^ p) :
    Subsingleton (Derivation R A M) :=
  subsingleton_of_forall_eq 0 fun D ↦ Derivation.eq_zero_of_surjective_pow D hA hsurj

end DerivationVanishing

section KaehlerAndUnramified

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- For any commutative `R`-algebra `A` and exponent `p : ℕ` with `(p : A) = 0` such that
`x ↦ x ^ p` is surjective on `A` (with no perfection or characteristic assumption on `R`), the
universal derivation `KaehlerDifferential.D R A` vanishes on every element of `A`. -/
theorem KaehlerDifferential.D_eq_zero_of_surjective_pow {p : ℕ} (hA : (p : A) = 0)
    (hsurj : Function.Surjective fun x : A ↦ x ^ p) (a : A) :
    KaehlerDifferential.D R A a = 0 :=
  Derivation.apply_eq_zero_of_surjective_pow (KaehlerDifferential.D R A) hA hsurj a

/-- For any commutative `R`-algebra `A` and exponent `p : ℕ` with `(p : A) = 0` such that
`x ↦ x ^ p` is surjective on `A`, the module of Kähler differentials `Ω[A⁄R]` is a subsingleton. -/
theorem KaehlerDifferential.subsingleton_of_surjective_pow {p : ℕ} (hA : (p : A) = 0)
    (hsurj : Function.Surjective fun x : A ↦ x ^ p) :
    Subsingleton Ω[A⁄R] := by
  suffices (⊤ : Submodule A Ω[A⁄R]) ≤ ⊥ from
    (subsingleton_iff_forall_eq 0).mpr fun y ↦ this trivial
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro ω ⟨a, rfl⟩
  exact KaehlerDifferential.D_eq_zero_of_surjective_pow hA hsurj a

/-- Every commutative `R`-algebra `A` satisfying `(p : A) = 0` and surjectivity of `x ↦ x ^ p` is
formally unramified over `R`, with no perfection assumption on `R`. -/
theorem Algebra.FormallyUnramified.of_surjective_pow {p : ℕ} (hA : (p : A) = 0)
    (hsurj : Function.Surjective fun x : A ↦ x ^ p) :
    Algebra.FormallyUnramified R A :=
  ⟨KaehlerDifferential.subsingleton_of_surjective_pow hA hsurj⟩

/-- Every perfect commutative `R`-algebra `A` in which `p` vanishes is formally unramified over `R`,
with no perfection assumption on `R`. -/
theorem Algebra.FormallyUnramified.of_perfectRing (p : ℕ) (hA : (p : A) = 0) [PerfectRing A p] :
    Algebra.FormallyUnramified R A :=
  Algebra.FormallyUnramified.of_surjective_pow hA
    (PerfectRing.bijective_frobenius (R := A) (p := p)).surjective

/-- Every perfect commutative `R`-algebra `A` of prime exponential characteristic `p` is formally
unramified over `R`, with no perfection assumption on `R`. -/
theorem Algebra.FormallyUnramified.of_perfectRing_of_expChar (p : ℕ) [hp : Fact p.Prime]
    [ExpChar A p] [PerfectRing A p] :
    Algebra.FormallyUnramified R A := by
  have := (expChar_prime_iff A hp.out).mp ‹_›
  exact Algebra.FormallyUnramified.of_perfectRing p (CharP.cast_eq_zero A p)

end KaehlerAndUnramified

/-! ### 2. Infinitesimal Rigidity and Formal Étaleness Between Perfect Rings -/

section InfinitesimalRigidity

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

namespace PerfectRing

private noncomputable def iteratePowRingEquiv (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
    (hR : (p : R) = 0) [PerfectRing R p] (m : ℕ) : R ≃+* R :=
  RingEquiv.ofBijective ((TauCeti.powRingHom R p hR) ^ m) <| by
    have hfun : ⇑((TauCeti.powRingHom R p hR) ^ m) = (fun x : R ↦ x ^ p)^[m] := by
      ext x
      rw [RingHom.coe_pow, TauCeti.iterate_powRingHom]
      exact (congrFun (pow_iterate p m) x).symm
    rw [hfun]
    exact (PerfectRing.bijective_frobenius (R := R) (p := p)).iterate m

private theorem iteratePowRingEquiv_apply {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (hR : (p : R) = 0) [PerfectRing R p] (m : ℕ) (x : R) :
    iteratePowRingEquiv R p hR m x = x ^ p ^ m := by
  change ((TauCeti.powRingHom R p hR) ^ m) x = x ^ p ^ m
  rw [RingHom.coe_pow, TauCeti.iterate_powRingHom]

private theorem iteratePowRingEquiv_symm_pow {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (hR : (p : R) = 0) [PerfectRing R p] (m : ℕ) (x : R) :
    (iteratePowRingEquiv R p hR m).symm x ^ p ^ m = x := by
  rw [← iteratePowRingEquiv_apply hR m, RingEquiv.apply_symm_apply]

private theorem iteratePowRingEquiv_symm_pow_self {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (hR : (p : R) = 0) [PerfectRing R p] (m : ℕ) (x : R) :
    (iteratePowRingEquiv R p hR m).symm (x ^ p ^ m) = x := by
  rw [← iteratePowRingEquiv_apply hR m, RingEquiv.symm_apply_apply]

private theorem transition_eq_zero_of_mem_nilpotent {C : Type*} [CommRing C] {p : ℕ}
    [hp : Fact p.Prime] (hC : (p : C) = 0) {I : Ideal C} {m : ℕ} (hm : I ^ m = ⊥) {c : C}
    (hc : c ∈ I) :
    ((TauCeti.powRingHom C p hC) ^ m) c = 0 := by
  rw [RingHom.coe_pow, TauCeti.iterate_powRingHom]
  have hcm : c ^ m = 0 := Ideal.mem_bot.mp (hm ▸ Ideal.pow_mem_pow hc m)
  exact pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le hcm

private noncomputable def algHomQuotientInv (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0)
    (hB : (p : B) = 0) [PerfectRing A p] [PerfectRing B p] {C : Type*} [CommRing C] [Algebra A C]
    (hC : (p : C) = 0) {I : Ideal C} (m : ℕ) (hm : I ^ m = ⊥) (g : B →ₐ[A] C ⧸ I) : B →ₐ[A] C where
  toRingHom :=
    ((Ideal.Quotient.lift I
        ((TauCeti.powRingHom C p hC) ^ m)
        fun c hc ↦ transition_eq_zero_of_mem_nilpotent hC hm (c := c) hc).comp
      g.toRingHom).comp
      (iteratePowRingEquiv B p hB m).symm.toRingHom
  commutes' a := by
    let a₀ := (iteratePowRingEquiv A p hA m).symm a
    have ha₀ : a₀ ^ p ^ m = a := iteratePowRingEquiv_symm_pow hA m a
    have heB : (iteratePowRingEquiv B p hB m).symm (algebraMap A B a) = algebraMap A B a₀ := by
      rw [← ha₀, map_pow]
      exact iteratePowRingEquiv_symm_pow_self hB m (algebraMap A B a₀)
    have hg : g.toRingHom (algebraMap A B a₀) = Ideal.Quotient.mk I (algebraMap A C a₀) := by
      change g (algebraMap A B a₀) = Ideal.Quotient.mk I (algebraMap A C a₀)
      rw [g.commutes a₀, IsScalarTower.algebraMap_apply A C (C ⧸ I),
        Ideal.Quotient.algebraMap_eq]
    simp only [RingHom.toFun_eq_coe, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [heB, hg, Ideal.Quotient.lift_mk, RingHom.coe_pow, TauCeti.iterate_powRingHom,
      ← map_pow, ha₀]

private theorem algHomQuotientInv_apply (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0)
    (hB : (p : B) = 0) [PerfectRing A p] [PerfectRing B p] {C : Type*} [CommRing C] [Algebra A C]
    (hC : (p : C) = 0) {I : Ideal C} (m : ℕ) (hm : I ^ m = ⊥) (g : B →ₐ[A] C ⧸ I) (b : B) :
    algHomQuotientInv p hA hB hC m hm g b =
      Ideal.Quotient.lift I
        ((TauCeti.powRingHom C p hC) ^ m)
        (fun c hc ↦ transition_eq_zero_of_mem_nilpotent hC hm (c := c) hc)
        (g ((iteratePowRingEquiv B p hB m).symm b)) :=
  rfl

/-- **Infinitesimal rigidity of perfect algebras**: when `p` is prime and both `A` and `B` are
perfect commutative rings with `(p : A) = 0`, postcomposition with the quotient map modulo any
nilpotent ideal `I` of an `A`-algebra `C` is an equivalence `(B →ₐ[A] C) ≃ (B →ₐ[A] C ⧸ I)`. -/
noncomputable def algHomQuotientEquiv (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0)
    [PerfectRing A p] [PerfectRing B p] {C : Type*} [CommRing C] [Algebra A C] {I : Ideal C}
    (hI : IsNilpotent I) :
    (B →ₐ[A] C) ≃ (B →ₐ[A] C ⧸ I) :=
  have hB : (p : B) = 0 := by rw [← map_natCast (algebraMap A B), hA, map_zero]
  have hC : (p : C) = 0 := by rw [← map_natCast (algebraMap A C), hA, map_zero]
  { toFun f := (Ideal.Quotient.mkₐ A I).comp f
    invFun := algHomQuotientInv p hA hB hC hI.choose hI.choose_spec
    left_inv f := by
      ext b
      let m := hI.choose
      have hm : I ^ m = ⊥ := hI.choose_spec
      let b₀ := (iteratePowRingEquiv B p hB m).symm b
      have hb₀ : b₀ ^ p ^ m = b := iteratePowRingEquiv_symm_pow hB m b
      change algHomQuotientInv p hA hB hC m hm ((Ideal.Quotient.mkₐ A I).comp f) b = f b
      rw [algHomQuotientInv_apply]
      change Ideal.Quotient.lift I
          ((TauCeti.powRingHom C p hC) ^ m) _
          (Ideal.Quotient.mk I (f b₀)) = f b
      rw [Ideal.Quotient.lift_mk, RingHom.coe_pow, TauCeti.iterate_powRingHom,
        ← map_pow, hb₀]
    right_inv g := by
      ext b
      let m := hI.choose
      have hm : I ^ m = ⊥ := hI.choose_spec
      let b₀ := (iteratePowRingEquiv B p hB m).symm b
      have hb₀ : b₀ ^ p ^ m = b := iteratePowRingEquiv_symm_pow hB m b
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (g b₀)
      change Ideal.Quotient.mk I (algHomQuotientInv p hA hB hC m hm g b) = g b
      rw [algHomQuotientInv_apply]
      change Ideal.Quotient.mk I
          (Ideal.Quotient.lift I
            ((TauCeti.powRingHom C p hC) ^ m) _ (g b₀)) = g b
      rw [← hc, Ideal.Quotient.lift_mk, RingHom.coe_pow, TauCeti.iterate_powRingHom,
        map_pow, hc, ← map_pow, hb₀] }

/-- Explicit underlying function of `PerfectRing.algHomQuotientEquiv` as postcomposition with
`Ideal.Quotient.mkₐ A I`. -/
theorem algHomQuotientEquiv_def (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0)
    [PerfectRing A p] [PerfectRing B p] {C : Type*} [CommRing C] [Algebra A C] {I : Ideal C}
    (hI : IsNilpotent I) :
    (algHomQuotientEquiv (B := B) p hA hI : (B →ₐ[A] C) → B →ₐ[A] C ⧸ I) =
      (Ideal.Quotient.mkₐ A I).comp := by rfl

/-- Applying `PerfectRing.algHomQuotientEquiv` postcomposes an `A`-algebra homomorphism `B →ₐ[A] C`
with `Ideal.Quotient.mkₐ A I`. -/
@[simp, grind =]
theorem algHomQuotientEquiv_apply (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0)
    [PerfectRing A p] [PerfectRing B p] {C : Type*} [CommRing C] [Algebra A C] {I : Ideal C}
    (hI : IsNilpotent I) (f : B →ₐ[A] C) :
    algHomQuotientEquiv p hA hI f = (Ideal.Quotient.mkₐ A I).comp f := by rfl

/-- Postcomposing the nilpotent lift `(PerfectRing.algHomQuotientEquiv p hA hI).symm g` with
`Ideal.Quotient.mkₐ A I` recovers `g`. -/
@[simp, grind =]
theorem comp_algHomQuotientEquiv_symm (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0)
    [PerfectRing A p] [PerfectRing B p] {C : Type*} [CommRing C] [Algebra A C] {I : Ideal C}
    (hI : IsNilpotent I) (g : B →ₐ[A] C ⧸ I) :
    (Ideal.Quotient.mkₐ A I).comp ((algHomQuotientEquiv p hA hI).symm g) = g := by
  rw [← algHomQuotientEquiv_apply p hA hI]
  exact (algHomQuotientEquiv p hA hI).apply_symm_apply g

/-- Reducing `(PerfectRing.algHomQuotientEquiv p hA hI).symm g b` modulo `I` recovers `g b`. -/
@[simp, grind =]
theorem mk_algHomQuotientEquiv_symm_apply (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0)
    [PerfectRing A p] [PerfectRing B p] {C : Type*} [CommRing C] [Algebra A C] {I : Ideal C}
    (hI : IsNilpotent I) (g : B →ₐ[A] C ⧸ I) (b : B) :
    Ideal.Quotient.mk I ((algHomQuotientEquiv p hA hI).symm g b) = g b :=
  AlgHom.congr_fun (comp_algHomQuotientEquiv_symm p hA hI g) b

end PerfectRing

/-- Every algebra between perfect commutative rings in which a prime `p` vanishes is formally
étale. -/
theorem Algebra.FormallyEtale.of_perfectRing (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0)
    [PerfectRing A p] [PerfectRing B p] :
    Algebra.FormallyEtale A B := by
  refine Algebra.FormallyEtale.iff_comp_bijective.mpr fun ⦃C⦄ [CommRing C] [Algebra A C] I hI ↦ ?_
  rw [← PerfectRing.algHomQuotientEquiv_def (B := B) p hA ⟨2, hI⟩]
  exact (PerfectRing.algHomQuotientEquiv (B := B) (C := C) (I := I) p hA ⟨2, hI⟩).bijective

/-- Every algebra between perfect commutative rings of prime exponential characteristic `p` is
formally étale. -/
theorem Algebra.FormallyEtale.of_perfectRing_of_expChar (p : ℕ) [hp : Fact p.Prime]
    [ExpChar A p] [PerfectRing A p] [PerfectRing B p] :
    Algebra.FormallyEtale A B := by
  have := (expChar_prime_iff A hp.out).mp ‹_›
  exact Algebra.FormallyEtale.of_perfectRing p (CharP.cast_eq_zero A p)

/-- Every algebra between perfect commutative rings in which a prime `p` vanishes is formally
smooth. -/
theorem Algebra.FormallySmooth.of_perfectRing (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0)
    [PerfectRing A p] [PerfectRing B p] :
    Algebra.FormallySmooth A B := by
  have : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_perfectRing p hA
  infer_instance

/-- Every algebra between perfect commutative rings of prime exponential characteristic `p` is
formally smooth. -/
theorem Algebra.FormallySmooth.of_perfectRing_of_expChar (p : ℕ) [hp : Fact p.Prime]
    [ExpChar A p] [PerfectRing A p] [PerfectRing B p] :
    Algebra.FormallySmooth A B := by
  have := (expChar_prime_iff A hp.out).mp ‹_›
  exact Algebra.FormallySmooth.of_perfectRing p (CharP.cast_eq_zero A p)

/-- For any algebra between perfect commutative rings in which a prime `p` vanishes, the first
cotangent cohomology module `Algebra.H1Cotangent A B` is a subsingleton. -/
theorem Algebra.H1Cotangent.subsingleton_of_perfectRing (p : ℕ) [Fact p.Prime]
    (hA : (p : A) = 0) [PerfectRing A p] [PerfectRing B p] :
    Subsingleton (Algebra.H1Cotangent A B) :=
  (Algebra.FormallyEtale.of_perfectRing (B := B) p hA).subsingleton_h1Cotangent

/-- For any algebra between perfect commutative rings of prime exponential characteristic `p`, the
first cotangent cohomology module `Algebra.H1Cotangent A B` is a subsingleton. -/
theorem Algebra.H1Cotangent.subsingleton_of_perfectRing_of_expChar (p : ℕ) [hp : Fact p.Prime]
    [ExpChar A p] [PerfectRing A p] [PerfectRing B p] :
    Subsingleton (Algebra.H1Cotangent A B) := by
  have := (expChar_prime_iff A hp.out).mp ‹_›
  exact Algebra.H1Cotangent.subsingleton_of_perfectRing p (CharP.cast_eq_zero A p)

end InfinitesimalRigidity

/-! ### 3. Étale `p`-Radical Isomorphisms, Relative Frobenius, and Étale Permanence -/

section EtaleFrobeniusPermanence

/-- **Isomorphism criterion for étale `p`-radical ring homomorphisms**: for any prime `p` and any
homomorphism `f : R →+* S` of commutative rings with `(p : R) = 0` (including non-reduced rings and
the zero ring), if `f` is both étale and `p`-radical, then `f` is bijective. -/
theorem IsPRadical.bijective_of_etale {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (p : ℕ) [hp : Fact p.Prime] (hR : (p : R) = 0) (hf : f.Etale) [IsPRadical f p] :
    Function.Bijective f := by
  have hflat : f.Flat := (RingHom.Etale.iff_flat_and_formallyUnramified.mp hf).1
  have hne : NeZero p := ⟨hp.out.ne_zero⟩
  have hcomap : Function.Surjective (PrimeSpectrum.comap f) :=
    (IsPRadical.isHomeomorph_comap f p).surjective
  have hff : f.FaithfullyFlat :=
    RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨hflat, hcomap⟩
  refine ⟨hff.injective, ?_⟩
  let instRS : Algebra R S := f.toAlgebra
  have halg : algebraMap R S = f := rfl
  have hEtRS : Algebra.Etale R S := hf
  have hT_zero : (p : S ⊗[R] S) = 0 := by rw [← map_natCast (algebraMap R (S ⊗[R] S)), hR, map_zero]
  let μ : S ⊗[R] S →ₐ[R] S := Algebra.TensorProduct.lmul' R
  have hnil (z : S ⊗[R] S) : IsNilpotent (z - μ z ⊗ₜ[R] (1 : S)) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      obtain ⟨n, r, hr⟩ := IsPRadical.pow_mem f p y
      have hsplit : x ⊗ₜ[R] y - μ (x ⊗ₜ[R] y) ⊗ₜ[R] (1 : S) =
          (((1 : S) ⊗ₜ[R] y) - (y ⊗ₜ[R] (1 : S))) * (x ⊗ₜ[R] (1 : S)) := by
        rw [Algebra.TensorProduct.lmul'_apply_tmul, sub_mul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_one, mul_comm y x]
      have hδ : (((1 : S) ⊗ₜ[R] y) - (y ⊗ₜ[R] (1 : S))) ^ p ^ n = 0 := by
        have htr (z : S ⊗[R] S) :
            ((TauCeti.powRingHom (S ⊗[R] S) p hT_zero) ^ n) z = z ^ p ^ n := by
          rw [RingHom.coe_pow, TauCeti.iterate_powRingHom]
        rw [← htr, map_sub, htr, htr, Algebra.TensorProduct.tmul_pow,
          Algebra.TensorProduct.tmul_pow, one_pow, ← hr, ← halg,
          Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, sub_self]
      rw [hsplit]
      exact (Commute.all _ _).isNilpotent_mul_right ⟨p ^ n, hδ⟩
    | add z₁ z₂ ih₁ ih₂ =>
      rw [map_add, TensorProduct.add_tmul, add_sub_add_comm]
      exact (Commute.all _ _).isNilpotent_add ih₁ ih₂
  obtain ⟨e, he, hsp⟩ :
      ∃ e : S ⊗[R] S, IsIdempotentElem e ∧ KaehlerDifferential.ideal R S = Ideal.span {e} :=
    (Ideal.isIdempotentElem_iff_of_fg _ (KaehlerDifferential.ideal_fg R S)).mp
      ((Ideal.cotangent_subsingleton_iff _).mp (inferInstanceAs (Subsingleton Ω[S⁄R])))
  have hμe : μ e = 0 := by
    change e ∈ KaehlerDifferential.ideal R S
    rw [hsp]
    exact Ideal.mem_span_singleton_self e
  have he0 : e = 0 :=
    he.eq_zero_of_isNilpotent (by simpa only [hμe, TensorProduct.zero_tmul, sub_zero] using hnil e)
  have hideal_bot : KaehlerDifferential.ideal R S = ⊥ := by
    rw [hsp, he0, Ideal.span_singleton_eq_bot]
  have htmul_eq (y : S) : y ⊗ₜ[R] (1 : S) = (1 : S) ⊗ₜ[R] y := by
    have hmem : (1 : S) ⊗ₜ[R] y - y ⊗ₜ[R] (1 : S) ∈ KaehlerDifferential.ideal R S :=
      KaehlerDifferential.one_smul_sub_smul_one_mem_ideal R y
    rw [hideal_bot, Ideal.mem_bot] at hmem
    exact (sub_eq_zero.mp hmem).symm
  have hffMod : Module.FaithfullyFlat R S :=
    RingHom.faithfullyFlat_algebraMap_iff.mp hff
  let L : R →ₗ[R] S := Algebra.linearMap R S
  let Q := S ⧸ LinearMap.range L
  have hsubQ : Subsingleton (S ⊗[R] Q) := by
    refine subsingleton_of_forall_eq 0 fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul x q =>
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hxy : x ⊗ₜ[R] y = (x * y) ⊗ₜ[R] L 1 := by
        calc
          x ⊗ₜ[R] y = (x ⊗ₜ[R] (1 : S)) * (1 ⊗ₜ[R] y) := by simp
          _ = (x ⊗ₜ[R] 1) * (y ⊗ₜ[R] 1) := by rw [htmul_eq y]
          _ = (x * y) ⊗ₜ[R] L 1 := by simp [L]
      have hmk : (Submodule.mkQ (LinearMap.range L)).lTensor S (x ⊗ₜ[R] y) =
          x ⊗ₜ[R] Submodule.Quotient.mk y := rfl
      rw [← hmk, hxy, LinearMap.lTensor_tmul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self L 1),
        TensorProduct.tmul_zero]
    | add t₁ t₂ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
  have hQ : Subsingleton Q :=
    Module.FaithfullyFlat.lTensor_reflects_triviality R S Q
  exact LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp hQ)

/-- Ring isomorphism `R ≃+* S` induced by an étale `p`-radical ring homomorphism `f : R →+* S`
when `p` is prime and `(p : R) = 0`. -/
noncomputable def IsPRadical.ringEquivOfEtale {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) (hf : f.Etale) [IsPRadical f p] :
    R ≃+* S :=
  RingEquiv.ofBijective f (IsPRadical.bijective_of_etale p hR hf)

/-- Explicit unfolding equation for `IsPRadical.ringEquivOfEtale`. -/
theorem IsPRadical.ringEquivOfEtale_def {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) (hf : f.Etale) [IsPRadical f p] :
    IsPRadical.ringEquivOfEtale f p hR hf =
      RingEquiv.ofBijective f (IsPRadical.bijective_of_etale p hR hf) := by rfl

/-- Applying `IsPRadical.ringEquivOfEtale` evaluates `f`. -/
@[simp, grind =]
theorem IsPRadical.ringEquivOfEtale_apply {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) (hf : f.Etale) [IsPRadical f p] (r : R) :
    IsPRadical.ringEquivOfEtale f p hR hf r = f r := by rfl

/-- Applying `(IsPRadical.ringEquivOfEtale f p hR hf).symm` to `f r` recovers `r`. -/
@[simp, grind =]
theorem IsPRadical.ringEquivOfEtale_symm_apply {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) (hf : f.Etale) [IsPRadical f p]
    (r : R) :
    (IsPRadical.ringEquivOfEtale f p hR hf).symm (f r) = r := by
  rw [← IsPRadical.ringEquivOfEtale_apply f p hR hf r, RingEquiv.symm_apply_apply]

/-- For any commutative semiring `B` in which a prime `p` vanishes, the `p`-th power ring
endomorphism `TauCeti.powRingHom B p hB` is `p`-radical. -/
scoped instance instIsPRadicalPowRingHom {B : Type*} [CommSemiring B] {p : ℕ} [Fact p.Prime]
    (hB : (p : B) = 0) :
    IsPRadical (TauCeti.powRingHom B p hB) p where
  pow_mem' y := ⟨1, y, by rw [pow_one, TauCeti.powRingHom_apply]⟩
  ker_le' x hx := mem_pNilradical.mpr ⟨1, by rwa [pow_one, ← TauCeti.powRingHom_apply hB]⟩

/-- Zero-overhead ring synonym for a commutative ring `A` with `(p : A) = 0` (`p` prime), indexing
the Frobenius base change `A ⊗[PaperLib.FrobeniusBase A p hA] B` in which `FrobeniusBase A p hA`
acts on the left factor `A` via `TauCeti.powRingHom A p hA` and on any `A`-algebra `B` via
`algebraMap A B`, avoiding any `Algebra A` instance diamond. -/
def FrobeniusBase (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime]
    (hA : (p : A) = 0) : Type _ :=
  Function.const (A →+* A) A (TauCeti.powRingHom A p hA)

/-- Commutative ring structure on `PaperLib.FrobeniusBase A p hA` inherited from `A`. -/
noncomputable instance instCommRingFrobeniusBase (A : Type*) [CommRing A] (p : ℕ)
    [Fact p.Prime] (hA : (p : A) = 0) :
    CommRing (FrobeniusBase A p hA) :=
  inferInstanceAs (CommRing A)

/-- Nontriviality of `PaperLib.FrobeniusBase A p hA` inherited from `A`. -/
instance instNontrivialFrobeniusBase (A : Type*) [CommRing A] [Nontrivial A] (p : ℕ)
    [Fact p.Prime] (hA : (p : A) = 0) :
    Nontrivial (FrobeniusBase A p hA) :=
  inferInstanceAs (Nontrivial A)

/-- Canonical ring equivalence between `A` and `PaperLib.FrobeniusBase A p hA`. -/
noncomputable def toFrobeniusBase (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime]
    (hA : (p : A) = 0) :
    A ≃+* FrobeniusBase A p hA :=
  RingEquiv.refl A

/-- `PaperLib.FrobeniusBase A p hA` is nontrivial if and only if `A` is nontrivial. -/
@[grind =]
theorem nontrivial_frobeniusBase_iff (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime]
    (hA : (p : A) = 0) :
    Nontrivial (FrobeniusBase A p hA) ↔ Nontrivial A :=
  (toFrobeniusBase A p hA).toEquiv.nontrivial_congr.symm

/-- Frobenius algebra structure on `A` over `PaperLib.FrobeniusBase A p hA`, acting via
`TauCeti.powRingHom A p hA` composed with `(PaperLib.toFrobeniusBase A p hA).symm`. -/
noncomputable instance instAlgebraFrobeniusBaseSelf (A : Type*)
    [CommRing A] (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) :
    Algebra (FrobeniusBase A p hA) A :=
  ((TauCeti.powRingHom A p hA).comp (toFrobeniusBase A p hA).symm.toRingHom).toAlgebra

/-- Explicit ring-homomorphism characterization of `algebraMap (PaperLib.FrobeniusBase A p hA) A`
via `TauCeti.powRingHom A p hA`. -/
theorem algebraMap_frobeniusBase_self_eq (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime]
    (hA : (p : A) = 0) :
    algebraMap (FrobeniusBase A p hA) A =
      (TauCeti.powRingHom A p hA).comp (toFrobeniusBase A p hA).symm.toRingHom := by rfl

/-- Evaluating `algebraMap (PaperLib.FrobeniusBase A p hA) A` raises the underlying element of `A`
to the `p`-th power. -/
@[simp, grind =]
theorem algebraMap_frobeniusBase_self {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]
    (hA : (p : A) = 0) (x : FrobeniusBase A p hA) :
    algebraMap (FrobeniusBase A p hA) A x =
      (toFrobeniusBase A p hA).symm x ^ p := by
  rw [algebraMap_frobeniusBase_self_eq, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, TauCeti.powRingHom_apply]

/-- Scalar multiplication by `PaperLib.toFrobeniusBase A p hA a` on `A` multiplies by `a ^ p`. -/
@[simp, grind =]
theorem toFrobeniusBase_smul_self {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]
    (hA : (p : A) = 0) (a y : A) :
    toFrobeniusBase A p hA a • y = a ^ p * y := by
  rw [Algebra.smul_def, algebraMap_frobeniusBase_self, RingEquiv.symm_apply_apply]

/-- Zero-overhead ring synonym for an `A`-algebra `B` serving as the right factor of the Frobenius
twist `A ⊗[PaperLib.FrobeniusBase A p hA] PaperLib.FrobeniusTwistFactor A B`, where
`FrobeniusBase A p hA` acts via `algebraMap A B`. Separating this right-factor carrier from `B`
eliminates any global `Algebra (FrobeniusBase A p hA) A` instance diamond when `B = A`. -/
def FrobeniusTwistFactor (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] : Type _ :=
  Function.const (A →+* B) B (algebraMap A B)

/-- Commutative ring structure on `PaperLib.FrobeniusTwistFactor A B` inherited from `B`. -/
noncomputable instance instCommRingFrobeniusTwistFactor (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] : CommRing (FrobeniusTwistFactor A B) :=
  inferInstanceAs (CommRing B)

/-- Nontriviality of `PaperLib.FrobeniusTwistFactor A B` inherited from `B`. -/
instance instNontrivialFrobeniusTwistFactor (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Nontrivial B] : Nontrivial (FrobeniusTwistFactor A B) :=
  inferInstanceAs (Nontrivial B)

/-- Canonical ring equivalence between `B` and `PaperLib.FrobeniusTwistFactor A B`. -/
noncomputable def toFrobeniusTwistFactor (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] :
    B ≃+* FrobeniusTwistFactor A B :=
  RingEquiv.refl B

/-- Canonical algebra structure on `PaperLib.FrobeniusTwistFactor A B` over
`PaperLib.FrobeniusBase A p hA`, acting via `algebraMap A B` composed with
`(PaperLib.toFrobeniusBase A p hA).symm`. -/
noncomputable instance instAlgebraFrobeniusTwistFactor (A B : Type*)
    [CommRing A] [CommRing B] [Algebra A B] (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) :
    Algebra (FrobeniusBase A p hA) (FrobeniusTwistFactor A B) :=
  (((toFrobeniusTwistFactor A B).toRingHom.comp (algebraMap A B)).comp
    (toFrobeniusBase A p hA).symm.toRingHom).toAlgebra

/-- Explicit ring-homomorphism characterization of
`algebraMap (PaperLib.FrobeniusBase A p hA) (PaperLib.FrobeniusTwistFactor A B)`. -/
theorem algebraMap_frobeniusTwistFactor_eq (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) :
    algebraMap (FrobeniusBase A p hA) (FrobeniusTwistFactor A B) =
      ((toFrobeniusTwistFactor A B).toRingHom.comp (algebraMap A B)).comp
        (toFrobeniusBase A p hA).symm.toRingHom := by rfl

/-- Evaluating `algebraMap (PaperLib.FrobeniusBase A p hA) (PaperLib.FrobeniusTwistFactor A B)`
applies `algebraMap A B` to the underlying element of `A`. -/
@[simp]
theorem algebraMap_frobeniusTwistFactor_apply {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] {p : ℕ} [Fact p.Prime] (hA : (p : A) = 0)
    (x : FrobeniusBase A p hA) :
    algebraMap (FrobeniusBase A p hA) (FrobeniusTwistFactor A B) x =
      toFrobeniusTwistFactor A B (algebraMap A B ((toFrobeniusBase A p hA).symm x)) := by rfl

/-- Scalar multiplication by `PaperLib.toFrobeniusBase A p hA a` on
`PaperLib.FrobeniusTwistFactor A B` coincides with `a • b`. -/
@[simp, grind =]
theorem toFrobeniusBase_smul_frobeniusTwistFactor {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] {p : ℕ} [Fact p.Prime] (hA : (p : A) = 0) (a : A) (b : B) :
    toFrobeniusBase A p hA a • toFrobeniusTwistFactor A B b =
      toFrobeniusTwistFactor A B (a • b) := by
  rw [Algebra.smul_def, algebraMap_frobeniusTwistFactor_apply, RingEquiv.symm_apply_apply,
    ← map_mul, ← Algebra.smul_def]

/-- **Relative Frobenius `A`-algebra homomorphism** on the Frobenius twist
`A ⊗[PaperLib.FrobeniusBase A p hA] PaperLib.FrobeniusTwistFactor A B` of an `A`-algebra `B`
with `(p : A) = 0` (`p` prime), sending `a ⊗ₜ toFrobeniusTwistFactor A B b ↦
algebraMap A B a * b ^ p`. -/
noncomputable def relativeFrobeniusAlgHom (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) :
    A ⊗[FrobeniusBase A p hA] FrobeniusTwistFactor A B →ₐ[A] B where
  toRingHom :=
    (Algebra.TensorProduct.lid A B).toRingHom.comp
      (Algebra.TensorProduct.mapRingHom (algebraMap (FrobeniusBase A p hA) A)
        (RingHom.id A)
        ((TauCeti.powRingHom B p (by rw [← map_natCast (algebraMap A B), hA, map_zero])).comp
          (toFrobeniusTwistFactor A B).symm.toRingHom)
        rfl
        (RingHom.ext fun x ↦ by
          simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            algebraMap_frobeniusTwistFactor_apply, RingEquiv.symm_apply_apply,
            TauCeti.powRingHom_apply, algebraMap_frobeniusBase_self, map_pow]))
  commutes' a := by simp [Algebra.smul_def]

/-- Explicit underlying ring homomorphism of `PaperLib.relativeFrobeniusAlgHom`. -/
theorem relativeFrobeniusAlgHom_def (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) :
    (relativeFrobeniusAlgHom A B p hA).toRingHom =
      (Algebra.TensorProduct.lid A B).toRingHom.comp
        (Algebra.TensorProduct.mapRingHom (algebraMap (FrobeniusBase A p hA) A)
          (RingHom.id A)
          ((TauCeti.powRingHom B p (by rw [← map_natCast (algebraMap A B), hA, map_zero])).comp
            (toFrobeniusTwistFactor A B).symm.toRingHom)
          rfl
          (RingHom.ext fun x ↦ by
            simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
              algebraMap_frobeniusTwistFactor_apply, RingEquiv.symm_apply_apply,
              TauCeti.powRingHom_apply, algebraMap_frobeniusBase_self, map_pow])) := by rfl

/-- Evaluating `PaperLib.relativeFrobeniusAlgHom` on a pure tensor
`a ⊗ₜ toFrobeniusTwistFactor A B b` yields `algebraMap A B a * b ^ p`. -/
@[simp, grind =]
theorem relativeFrobeniusAlgHom_tmul {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {p : ℕ} [Fact p.Prime] (hA : (p : A) = 0) (a : A) (b : B) :
    relativeFrobeniusAlgHom A B p hA
      (a ⊗ₜ[FrobeniusBase A p hA] toFrobeniusTwistFactor A B b) =
      algebraMap A B a * b ^ p := by
  change (relativeFrobeniusAlgHom A B p hA).toRingHom
    (a ⊗ₜ toFrobeniusTwistFactor A B b) = algebraMap A B a * b ^ p
  rw [relativeFrobeniusAlgHom_def, RingHom.comp_apply,
    Algebra.TensorProduct.mapRingHom_tmul, RingHom.id_apply, RingHom.comp_apply]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply,
    TauCeti.powRingHom_apply]
  exact Algebra.smul_def a (b ^ p)

/-- For every commutative `A`-algebra `B` over a commutative ring `A` in which a prime `p`
vanishes, the relative Frobenius homomorphism `PaperLib.relativeFrobeniusAlgHom A B p hA` is
`p`-radical. -/
instance instIsPRadicalRelativeFrobeniusAlgHom (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) :
    IsPRadical (relativeFrobeniusAlgHom A B p hA).toRingHom p where
  pow_mem' b := ⟨1, 1 ⊗ₜ[FrobeniusBase A p hA] toFrobeniusTwistFactor A B b, by simp⟩
  ker_le' z hz := by
    let R₀ := FrobeniusBase A p hA
    let B₀ := FrobeniusTwistFactor A B
    have hT : (p : A ⊗[R₀] B₀) = 0 := by
      rw [← map_natCast (algebraMap A (A ⊗[R₀] B₀)), hA, map_zero]
    have hpow (w : A ⊗[R₀] B₀) :
        w ^ p = (1 : A) ⊗ₜ[R₀]
          toFrobeniusTwistFactor A B (relativeFrobeniusAlgHom A B p hA w) := by
      induction w using TensorProduct.inductionOn with
      | tmul a b₀ =>
        obtain ⟨b, rfl⟩ := (toFrobeniusTwistFactor A B).surjective b₀
        calc
          (a ⊗ₜ[R₀] toFrobeniusTwistFactor A B b) ^ p
              = (a ^ p) ⊗ₜ[R₀] (toFrobeniusTwistFactor A B b ^ p) :=
                Algebra.TensorProduct.tmul_pow a _ p
          _ = (toFrobeniusBase A p hA a • (1 : A)) ⊗ₜ[R₀]
                toFrobeniusTwistFactor A B (b ^ p) := by
                rw [toFrobeniusBase_smul_self, mul_one, map_pow]
          _ = (1 : A) ⊗ₜ[R₀]
                (toFrobeniusBase A p hA a • toFrobeniusTwistFactor A B (b ^ p)) :=
                TensorProduct.smul_tmul (toFrobeniusBase A p hA a) (1 : A) _
          _ = (1 : A) ⊗ₜ[R₀] toFrobeniusTwistFactor A B
                (relativeFrobeniusAlgHom A B p hA
                  (a ⊗ₜ[R₀] toFrobeniusTwistFactor A B b)) := by
                rw [toFrobeniusBase_smul_frobeniusTwistFactor, Algebra.smul_def,
                  relativeFrobeniusAlgHom_tmul]
      | add w₁ w₂ ih₁ ih₂ =>
        rw [← TauCeti.powRingHom_apply hT, map_add, TauCeti.powRingHom_apply hT,
          TauCeti.powRingHom_apply hT, ih₁, ih₂, map_add, map_add, TensorProduct.tmul_add]
    refine mem_pNilradical.mpr ⟨1, ?_⟩
    have hz0 : relativeFrobeniusAlgHom A B p hA z = 0 := hz
    rw [pow_one, hpow z, hz0, map_zero, TensorProduct.tmul_zero]

/-- Any étale `A`-algebra `B` yields an étale `PaperLib.FrobeniusBase A p hA`-algebra
`PaperLib.FrobeniusTwistFactor A B`. -/
instance instEtaleFrobeniusTwistFactor (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) :
    Algebra.Etale (FrobeniusBase A p hA) (FrobeniusTwistFactor A B) := by
  let _ : Algebra (FrobeniusBase A p hA) A :=
    (toFrobeniusBase A p hA).symm.toRingHom.toAlgebra
  let _ : Algebra A (FrobeniusTwistFactor A B) :=
    ((toFrobeniusTwistFactor A B).toRingHom.comp (algebraMap A B)).toAlgebra
  have : IsScalarTower (FrobeniusBase A p hA) A (FrobeniusTwistFactor A B) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.Etale (FrobeniusBase A p hA) A :=
    RingHom.Etale.of_bijective (toFrobeniusBase A p hA).symm.bijective
  have : Algebra.Etale A (FrobeniusTwistFactor A B) := by
    let _ : Algebra B (FrobeniusTwistFactor A B) :=
      (toFrobeniusTwistFactor A B).toRingHom.toAlgebra
    have : IsScalarTower A B (FrobeniusTwistFactor A B) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have : Algebra.Etale B (FrobeniusTwistFactor A B) :=
      RingHom.Etale.of_bijective (toFrobeniusTwistFactor A B).bijective
    exact Algebra.Etale.comp A B (FrobeniusTwistFactor A B)
  exact Algebra.Etale.comp (FrobeniusBase A p hA) A (FrobeniusTwistFactor A B)

/-- For any étale `A`-algebra `B` with `(p : A) = 0` (`p` prime), the Frobenius twist
`A ⊗[PaperLib.FrobeniusBase A p hA] PaperLib.FrobeniusTwistFactor A B` is étale over `A`. -/
instance instEtaleTensorFrobeniusTwistFactor (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) :
    Algebra.Etale A (A ⊗[FrobeniusBase A p hA] FrobeniusTwistFactor A B) :=
  inferInstance

/-- For any étale `A`-algebra `B` over a commutative ring `A` in which a prime `p` vanishes, the
relative Frobenius homomorphism `PaperLib.relativeFrobeniusAlgHom A B p hA` is étale. -/
theorem etale_relativeFrobeniusAlgHom (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) :
    (relativeFrobeniusAlgHom A B p hA).toRingHom.Etale := by
  let T := A ⊗[FrobeniusBase A p hA] FrobeniusTwistFactor A B
  let F : T →ₐ[A] B := relativeFrobeniusAlgHom A B p hA
  let instTB : Algebra T B := F.toRingHom.toAlgebra
  have hTower : IsScalarTower A T B := IsScalarTower.of_algebraMap_eq fun a ↦ (F.commutes a).symm
  have hEtTB : Algebra.Etale T B := Algebra.Etale.of_restrictScalars A T B
  exact RingHom.etale_algebraMap.mpr hEtTB

/-- For any étale `A`-algebra `B` over a commutative ring `A` in which a prime `p` vanishes, the
relative Frobenius `A`-algebra homomorphism `PaperLib.relativeFrobeniusAlgHom A B p hA` is
bijective. -/
theorem bijective_relativeFrobeniusAlgHom (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.Etale A B] (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) :
    Function.Bijective (relativeFrobeniusAlgHom A B p hA) :=
  IsPRadical.bijective_of_etale p
    (by
      rw [← map_natCast (algebraMap A (A ⊗[FrobeniusBase A p hA] FrobeniusTwistFactor A B)),
        hA, map_zero])
    (etale_relativeFrobeniusAlgHom A B p hA)

/-- **Relative Frobenius `A`-algebra isomorphism**: for any étale `A`-algebra `B` over a
commutative ring `A` in which a prime `p` vanishes, the relative Frobenius map is an `A`-algebra
equivalence `A ⊗[PaperLib.FrobeniusBase A p hA] PaperLib.FrobeniusTwistFactor A B ≃ₐ[A] B`. -/
noncomputable def relativeFrobeniusAlgEquiv (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.Etale A B] (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) :
    A ⊗[FrobeniusBase A p hA] FrobeniusTwistFactor A B ≃ₐ[A] B :=
  AlgEquiv.ofBijective (relativeFrobeniusAlgHom A B p hA)
    (bijective_relativeFrobeniusAlgHom A B p hA)

/-- Explicit unfolding equation for `PaperLib.relativeFrobeniusAlgEquiv` via
`PaperLib.relativeFrobeniusAlgHom`. -/
theorem relativeFrobeniusAlgEquiv_def (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) :
    relativeFrobeniusAlgEquiv A B p hA =
      AlgEquiv.ofBijective (relativeFrobeniusAlgHom A B p hA)
        (bijective_relativeFrobeniusAlgHom A B p hA) := by rfl

/-- Evaluating `PaperLib.relativeFrobeniusAlgEquiv` on
`a ⊗ₜ toFrobeniusTwistFactor A B b` yields `algebraMap A B a * b ^ p`. -/
@[simp, grind =]
theorem relativeFrobeniusAlgEquiv_tmul {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.Etale A B] {p : ℕ} [Fact p.Prime] (hA : (p : A) = 0) (a : A) (b : B) :
    relativeFrobeniusAlgEquiv A B p hA
      (a ⊗ₜ[FrobeniusBase A p hA] toFrobeniusTwistFactor A B b) =
      algebraMap A B a * b ^ p :=
  relativeFrobeniusAlgHom_tmul hA a b

/-- The inverse of `PaperLib.relativeFrobeniusAlgEquiv` sends `b ^ p` to
`1 ⊗ₜ toFrobeniusTwistFactor A B b`. -/
@[simp, grind =]
theorem relativeFrobeniusAlgEquiv_symm_pow {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.Etale A B] {p : ℕ} [Fact p.Prime] (hA : (p : A) = 0) (b : B) :
    (relativeFrobeniusAlgEquiv A B p hA).symm (b ^ p) =
      (1 : A) ⊗ₜ[FrobeniusBase A p hA] toFrobeniusTwistFactor A B b := by
  apply (relativeFrobeniusAlgEquiv A B p hA).injective
  simp

private theorem powRingHom_perfectRing_of_etale {B : Type*} [CommRing B] {p : ℕ} [Fact p.Prime]
    (hB : (p : B) = 0) (hEt : (TauCeti.powRingHom B p hB).Etale) :
    PerfectRing B p := by
  have hbij : Function.Bijective (TauCeti.powRingHom B p hB) :=
    IsPRadical.bijective_of_etale p hB hEt
  rw [funext (TauCeti.powRingHom_apply hB)] at hbij
  exact ⟨hbij⟩

/-- **Étale Frobenius criterion**: for a commutative ring `B` in which a prime `p` vanishes, the
`p`-th power ring endomorphism `TauCeti.powRingHom B p hB` is étale if and only if `B` is
perfect. -/
theorem powRingHom_etale_iff_perfectRing {B : Type*} [CommRing B] {p : ℕ} [Fact p.Prime]
    (hB : (p : B) = 0) :
    (TauCeti.powRingHom B p hB).Etale ↔ PerfectRing B p :=
  ⟨powRingHom_perfectRing_of_etale hB, fun hP ↦ by
    refine RingHom.Etale.of_bijective ?_
    rw [funext (TauCeti.powRingHom_apply hB)]
    exact hP.bijective_frobenius⟩

/-- **Étale Frobenius criterion in exponential characteristic `p`**: for a commutative ring `B` of
prime exponential characteristic `p`, the Frobenius endomorphism `frobenius B p` is étale if and
only if `B` is perfect. -/
theorem frobenius_etale_iff_perfectRing {B : Type*} [CommRing B] {p : ℕ} [hp : Fact p.Prime]
    [ExpChar B p] :
    (frobenius B p).Etale ↔ PerfectRing B p := by
  have := (expChar_prime_iff B hp.out).mp ‹_›
  have hB : (p : B) = 0 := CharP.cast_eq_zero B p
  rw [← TauCeti.powRingHom_eq_frobenius hB]
  exact powRingHom_etale_iff_perfectRing hB

/-- **Étale permanence of perfect rings**: every étale algebra `B` over a perfect commutative ring
`A` in which a prime `p` vanishes is itself perfect. -/
theorem Algebra.Etale.perfectRing {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) [PerfectRing A p] :
    PerfectRing B p := by
  let R₀ := FrobeniusBase A p hA
  let B₀ := FrobeniusTwistFactor A B
  have hbijA : Function.Bijective (Algebra.ofId R₀ A) := by
    change Function.Bijective
      ((TauCeti.powRingHom A p hA).comp (toFrobeniusBase A p hA).symm.toRingHom)
    have hpow : Function.Bijective (TauCeti.powRingHom A p hA) := by
      rw [funext (TauCeti.powRingHom_apply hA)]
      exact PerfectRing.bijective_frobenius (R := A) (p := p)
    exact hpow.comp (toFrobeniusBase A p hA).symm.bijective
  let eA : R₀ ≃ₐ[R₀] A := AlgEquiv.ofBijective (Algebra.ofId R₀ A) hbijA
  let eT : B₀ ≃ₐ[R₀] A ⊗[R₀] B₀ :=
    (Algebra.TensorProduct.lid R₀ B₀).symm.trans
      (Algebra.TensorProduct.congr eA (AlgEquiv.refl : B₀ ≃ₐ[R₀] B₀))
  let Φ : B ≃+* B :=
    ((toFrobeniusTwistFactor A B).trans eT.toRingEquiv).trans
      (relativeFrobeniusAlgEquiv A B p hA).toRingEquiv
  have hΦ : (Φ : B → B) = fun b ↦ b ^ p := by
    ext b
    change relativeFrobeniusAlgEquiv A B p hA
      ((eA 1) ⊗ₜ[R₀] toFrobeniusTwistFactor A B b) = b ^ p
    rw [map_one, relativeFrobeniusAlgEquiv_tmul, map_one, one_mul]
  exact ⟨hΦ ▸ Φ.bijective⟩

/-- **Étale permanence of perfect rings in exponential characteristic `p`**: every étale algebra `B`
over a perfect commutative ring `A` of prime exponential characteristic `p` is perfect. -/
theorem Algebra.Etale.perfectRing_of_expChar {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] (p : ℕ) [hp : Fact p.Prime] [ExpChar A p] [PerfectRing A p] :
    PerfectRing B p := by
  have := (expChar_prime_iff A hp.out).mp ‹_›
  exact Algebra.Etale.perfectRing (A := A) p (CharP.cast_eq_zero A p)

end EtaleFrobeniusPermanence

/-! ### 4. Concrete Separation and Non-Vacuity Witnesses -/

section ConcreteWitness

/-- **Sharpness witness for base perfection in `Algebra.FormallyEtale.of_perfectRing`**: over the
imperfect polynomial ring `A := Polynomial (ZMod 2)`, its perfection
`B := PerfectClosure (Polynomial (ZMod 2)) 2` is formally unramified over `A`, but neither formally
smooth nor formally étale over `A`. -/
theorem formallyUnramified_and_not_formallySmooth_perfectClosure_polynomial :
    Algebra.FormallyUnramified (Polynomial (ZMod 2))
        (PerfectClosure (Polynomial (ZMod 2)) 2) ∧
      ¬ Algebra.FormallySmooth (Polynomial (ZMod 2))
        (PerfectClosure (Polynomial (ZMod 2)) 2) ∧
      ¬ Algebra.FormallyEtale (Polynomial (ZMod 2))
        (PerfectClosure (Polynomial (ZMod 2)) 2) := by
  let A := Polynomial (ZMod 2)
  let B := PerfectClosure A 2
  have hunram : Algebra.FormallyUnramified A B :=
    Algebra.FormallyUnramified.of_perfectRing 2 (CharP.cast_eq_zero B 2)
  have hnotSmooth : ¬ Algebra.FormallySmooth A B := by
    intro hSmooth
    let J : Ideal A := Ideal.span {Polynomial.X ^ 2}
    let C := A ⧸ J
    let ε : C := Ideal.Quotient.mk J Polynomial.X
    let N : Ideal C := Ideal.span {ε}
    have hε2 : ε ^ 2 = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have hN2 : N ^ 2 = ⊥ := by
      rw [Ideal.span_singleton_pow, hε2, Ideal.span_singleton_eq_bot]
    let ι : ZMod 2 →+* C ⧸ N :=
      (Ideal.Quotient.mk N).comp ((Ideal.Quotient.mk J).comp Polynomial.C)
    have hsurjZMod : Function.Surjective ι := by
      intro y
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective c
      refine ⟨f.coeff 0, ?_⟩
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := f)
      have hsub : Ideal.Quotient.mk N (Ideal.Quotient.mk J f) - ι (f.coeff 0) = 0 := by
        change Ideal.Quotient.mk N (Ideal.Quotient.mk J f) -
          Ideal.Quotient.mk N (Ideal.Quotient.mk J (Polynomial.C (f.coeff 0))) = 0
        rw [← map_sub, ← map_sub, hq, map_mul, map_mul]
        have hε0 : Ideal.Quotient.mk N ε = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self ε)
        have hmkX : Ideal.Quotient.mk N (Ideal.Quotient.mk J Polynomial.X) = 0 := hε0
        rw [hmkX]
        exact zero_mul (Ideal.Quotient.mk N (Ideal.Quotient.mk J q))
      exact (sub_eq_zero.mp hsub).symm
    have hsqZMod (z : ZMod 2) : z ^ 2 = z :=
      match z with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    have hsqQuot (y : C ⧸ N) : y ^ 2 = y := by
      obtain ⟨z, rfl⟩ := hsurjZMod y
      rw [← map_pow, hsqZMod]
    have hPerfQuot : PerfectRing (C ⧸ N) 2 := by
      refine ⟨?_⟩
      rw [show (fun y : C ⧸ N ↦ y ^ 2) = id from funext hsqQuot]
      exact Function.bijective_id
    have hPRadAB : IsPRadical (algebraMap A B) 2 := by
      rw [PerfectClosure.algebraMap_eq_of]
      infer_instance
    obtain ⟨g₀, hg₀⟩ :=
      (IsPRadical.bijective_comp (algebraMap A B) 2 (CharP.cast_eq_zero A 2) (M := C ⧸ N)).2
        (algebraMap A (C ⧸ N))
    let g : B →ₐ[A] C ⧸ N :=
      { toRingHom := g₀
        commutes' a := RingHom.congr_fun hg₀ a }
    obtain ⟨f, -⟩ := Algebra.FormallySmooth.exists_lift N ⟨2, hN2⟩ g
    let r : B := PerfectClosure.mk A 2 (1, Polynomial.X)
    have hr2 : r ^ 2 = algebraMap A B Polynomial.X := by
      rw [PerfectClosure.mk_pow, PerfectClosure.mk_succ_pow, PerfectClosure.algebraMap_apply]
    have hfr2 : f r ^ 2 = ε := by
      rw [← map_pow, hr2, f.commutes]
      rfl
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f r)
    have hmem : p ^ 2 - Polynomial.X ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_pow, hp, hfr2, sub_self]
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have hcoeff_p2 : (p ^ 2).coeff 1 = 0 := by
      rw [sq, Polynomial.coeff_mul]
      have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
      rw [hant, Finset.sum_pair (by decide), mul_comm (p.coeff 1) (p.coeff 0), ← two_mul]
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
    have hcoeff_X2q : (Polynomial.X ^ 2 * q).coeff 1 = 0 := by
      rw [mul_comm, Polynomial.coeff_mul_X_pow']
      simp
    have h1 := congrArg (fun u : A ↦ u.coeff 1) hq
    rw [Polynomial.coeff_sub, hcoeff_p2, Polynomial.coeff_X_one, zero_sub, hcoeff_X2q] at h1
    exact absurd h1 (by decide)
  exact ⟨hunram, hnotSmooth, fun hEt ↦ hnotSmooth inferInstance⟩

/-- **Non-vacuity witness for `PaperLib.FrobeniusBase`, `PaperLib.FrobeniusTwistFactor`, and
`PaperLib.relativeFrobeniusAlgEquiv`**: over `A := Polynomial (ZMod 2)` and
`B := Localization.Away (Polynomial.X : A)`, the Frobenius twist is nontrivial, `A` is imperfect,
and `PaperLib.relativeFrobeniusAlgEquiv` is inhabited. -/
private theorem nonvacuous_relativeFrobeniusAlgEquiv_laurent :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (Polynomial (ZMod 2)) B),
      Nontrivial B ∧ Algebra.Etale (Polynomial (ZMod 2)) B ∧
      ¬ PerfectRing (Polynomial (ZMod 2)) 2 ∧ ¬ PerfectRing B 2 ∧
      Nontrivial (Polynomial (ZMod 2) ⊗[
          FrobeniusBase (Polynomial (ZMod 2)) 2 (CharP.cast_eq_zero _ 2)]
          FrobeniusTwistFactor (Polynomial (ZMod 2)) B) ∧
      Nonempty (Polynomial (ZMod 2) ⊗[
          FrobeniusBase (Polynomial (ZMod 2)) 2 (CharP.cast_eq_zero _ 2)]
          FrobeniusTwistFactor (Polynomial (ZMod 2)) B ≃ₐ[
            Polynomial (ZMod 2)] B) := by
  let A := Polynomial (ZMod 2)
  let B := Localization.Away (Polynomial.X : A)
  have hpow_le : Submonoid.powers (Polynomial.X : A) ≤ nonZeroDivisors A := by
    rintro y ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k Polynomial.X_ne_zero)
  have hinj : Function.Injective (algebraMap A B) := IsLocalization.injective B hpow_le
  have hNontrivB : Nontrivial B := hinj.nontrivial
  have hEtale : Algebra.Etale A B := Algebra.Etale.of_isLocalizationAway Polynomial.X
  have hNotPerfA : ¬ PerfectRing A 2 := by
    intro hPA
    obtain ⟨f, hf⟩ := hPA.bijective_frobenius.surjective Polynomial.X
    have hdeg := congrArg Polynomial.natDegree hf
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X] at hdeg
    omega
  have hNotPerfB : ¬ PerfectRing B 2 := by
    intro hPB
    obtain ⟨y, hy⟩ := hPB.bijective_frobenius.surjective (algebraMap A B Polynomial.X)
    obtain ⟨k, g, hkg⟩ := IsLocalization.Away.surj (Polynomial.X : A) y
    have hsqB : algebraMap A B (Polynomial.X ^ (2 * k + 1)) = algebraMap A B (g ^ 2) := by
      calc
        algebraMap A B (Polynomial.X ^ (2 * k + 1))
            = algebraMap A B Polynomial.X * (algebraMap A B Polynomial.X ^ k) ^ 2 := by
              rw [pow_succ', map_mul, map_pow, pow_mul']
        _ = (y * algebraMap A B Polynomial.X ^ k) ^ 2 := by rw [← hy, mul_pow]
        _ = algebraMap A B (g ^ 2) := by rw [hkg, map_pow]
    have hdeg := congrArg Polynomial.natDegree (hinj hsqB)
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_pow] at hdeg
    omega
  refine ⟨B, inferInstance, inferInstance, hNontrivB, hEtale, hNotPerfA, hNotPerfB, ?_⟩
  let e := relativeFrobeniusAlgEquiv A B 2 (CharP.cast_eq_zero A 2)
  exact ⟨e.toEquiv.nontrivial, ⟨e⟩⟩

/-- **Diamond-free `B = A` specialization witness for `PaperLib.relativeFrobeniusAlgEquiv`**: on
the imperfect ring `A := Polynomial (ZMod 2)`, specializing `B = A` builds
`A ⊗[FrobeniusBase A 2 _] FrobeniusTwistFactor A A ≃ₐ[A] A` cleanly with no `Algebra` diamond
and evaluates `1 ⊗ₜ X` to `X ^ 2`. -/
theorem relativeFrobeniusAlgEquiv_self_polynomial_zmod_two :
    let A := Polynomial (ZMod 2)
    have hA : (2 : A) = 0 := CharP.cast_eq_zero A 2
    relativeFrobeniusAlgEquiv A A 2 hA
      ((1 : A) ⊗ₜ[FrobeniusBase A 2 hA]
        toFrobeniusTwistFactor A A Polynomial.X) = Polynomial.X ^ 2 := by
  intro A hA
  rw [relativeFrobeniusAlgEquiv_tmul, map_one, one_mul]

/-- **Sharpness and negative witness for `IsPRadical`**: the principal localization homomorphism
`algebraMap (Polynomial (ZMod 2)) (Localization.Away Polynomial.X)` is étale between nontrivial
characteristic-`2` rings, yet is neither `2`-radical nor bijective. -/
theorem etale_and_not_isPRadical_localizationAway_laurent :
    let A := Polynomial (ZMod 2)
    let B := Localization.Away (Polynomial.X : A)
    Nontrivial A ∧ Nontrivial B ∧ (algebraMap A B).Etale ∧
      ¬ IsPRadical (algebraMap A B) 2 ∧ ¬ Function.Bijective (algebraMap A B) := by
  let A := Polynomial (ZMod 2)
  let B := Localization.Away (Polynomial.X : A)
  have hpow_le : Submonoid.powers (Polynomial.X : A) ≤ nonZeroDivisors A := by
    rintro y ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k Polynomial.X_ne_zero)
  have hinj : Function.Injective (algebraMap A B) := IsLocalization.injective B hpow_le
  have hNontrivB : Nontrivial B := hinj.nontrivial
  have hEtale : (algebraMap A B).Etale :=
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway Polynomial.X)
  have hNotBij : ¬ Function.Bijective (algebraMap A B) := by
    intro hbij
    obtain ⟨u, hu⟩ :=
      (IsLocalization.Away.algebraMap_isUnit (S := B) (Polynomial.X : A)).exists_right_inv
    obtain ⟨g, hg⟩ := hbij.surjective u
    have hXg : (Polynomial.X : A) * g = 1 :=
      hinj (by rw [map_mul, hg, hu, map_one])
    have heval := congrArg (Polynomial.eval 0) hXg
    rw [Polynomial.eval_mul, Polynomial.eval_X, zero_mul, Polynomial.eval_one] at heval
    exact zero_ne_one heval
  have hNotPRad : ¬ IsPRadical (algebraMap A B) 2 := fun _ ↦
    hNotBij (IsPRadical.bijective_of_etale 2 (CharP.cast_eq_zero A 2) hEtale)
  exact ⟨inferInstance, hNontrivB, hEtale, hNotPRad, hNotBij⟩

end ConcreteWitness

end PaperLib

