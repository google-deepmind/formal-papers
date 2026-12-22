module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.ZMod.LocalRing

import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Section
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed

/-!
# Henselian Section Lifting and Normality Ascent Along Smooth Algebras

Combining `Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial` with étale
section lifting over Henselian pairs (`TauCeti.HenselianRing.comp_bijective_of_algebra`), this
module proves that homomorphisms out of standard smooth `R`-algebras lift along quotients of
Henselian pairs `(T, J)`, and that homomorphisms out of arbitrary smooth `R`-algebras into the
residue field of a Henselian local `R`-algebra `S` (including any `𝔪_S`-adically complete local
`R`-algebra) lift to `S`. Combining local standard-smooth structure
(`Algebra.IsSmoothAt.exists_notMem_isStandardSmooth` and `Algebra.IsSmoothAt.exists_notMem_smooth`),
polynomial normality (`TauCeti.MvPolynomial.isIntegrallyClosed`), and étale normality ascent
(`TauCeti.Algebra.Etale.isDomain_localization_atPrime_of_isIntegrallyClosed` and
`TauCeti.Algebra.Etale.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed`), we prove
Stacks Tag `033C` for smooth morphisms: localizations at smooth primes over integrally closed local
domains are integrally closed domains, and smooth integral domains over integrally closed domains
are integrally closed.

## Main declarations

- `TauCeti.HenselianRing.comp_surjective_of_isStandardSmoothOfRelativeDimension`,
  `TauCeti.HenselianRing.comp_surjective_of_isStandardSmooth`,
  `TauCeti.HenselianRing.comp_surjective_self_of_isStandardSmoothOfRelativeDimension`,
  `TauCeti.HenselianRing.comp_surjective_self_of_isStandardSmooth`: section lifting for standard
  smooth algebras over Henselian pairs.
- `TauCeti.HenselianLocalRing.comp_surjective_of_smooth`,
  `TauCeti.HenselianLocalRing.comp_surjective_self_of_smooth`,
  `TauCeti.IsAdicComplete.comp_surjective_of_smooth`,
  `TauCeti.IsAdicComplete.comp_surjective_self_of_smooth`: residue-field section lifting for smooth
  algebras over Henselian and adically complete local rings.
- `Algebra.IsSmoothAt.isDomain_localization_atPrime_of_isIntegrallyClosed`,
  `Algebra.IsSmoothAt.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed`,
  `Algebra.Smooth.isDomain_localization_atPrime_of_isIntegrallyClosed`,
  `Algebra.Smooth.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed`,
  `Algebra.Smooth.isIntegrallyClosed`,
  `Algebra.Smooth.isDomain_localization_atPrime_of_localization_under`,
  `Algebra.Smooth.isIntegrallyClosed_localization_atPrime_of_localization_under`,
  `Algebra.IsSmoothAt.isDomain_localization_atPrime_of_localization_under`,
  `Algebra.IsSmoothAt.isIntegrallyClosed_localization_atPrime_of_localization_under`: ascent of
  integrity and integral closedness at smooth primes (Stacks Tag `033C` for smooth morphisms).
- `TauCeti.HenselianLocalRing.comp_surjective_polynomial_zmod_two_sq`,
  `TauCeti.HenselianLocalRing.nontrivial_zmod_two_sq_and_comp_surjective_polynomial`,
  `TauCeti.HenselianLocalRing.not_comp_injective_polynomial_zmod_two_sq`,
  `TauCeti.HenselianLocalRing.zmodTwoOverFourAlg`,
  `TauCeti.HenselianLocalRing.not_comp_surjective_zmod_two_over_zmod_two_sq`: nontrivial witnesses
  for smooth vs non-smooth section lifting over `ZMod (2 ^ 2)`.

## References

* Gerhard Pfister, Dorin Popescu, *Construction of Neron Desingularization for Two Dimensional
  Rings*, arXiv:1612.01827 (2016) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped TensorProduct

/-! ### Henselian Section Lifting for Standard Smooth and Smooth Algebras -/

namespace TauCeti.HenselianRing

/-- Over a commutative base ring `R`, if `(T, J)` is a Henselian pair with `T` an `R`-algebra and
`A` is standard smooth of relative dimension `n` over `R`, then reduction modulo `J` is surjective
from `R`-algebra homomorphisms `A →ₐ[R] T` onto `R`-algebra homomorphisms `A →ₐ[R] T ⧸ J`. -/
theorem comp_surjective_of_isStandardSmoothOfRelativeDimension {R T A : Type*} [CommRing R]
    [CommRing T] [Algebra R T] (J : Ideal T) [HenselianRing T J] [CommRing A] [Algebra R A]
    (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n R A] :
    Function.Surjective ((Ideal.Quotient.mkₐ R J).comp : (A →ₐ[R] T) → A →ₐ[R] T ⧸ J) := by
  intro ψ
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial n R A
  let P := MvPolynomial (Fin n) R
  let algPA : Algebra P A := g.toRingHom.toAlgebra
  have : Algebra.Etale P A := hg
  choose t ht using fun i : Fin n ↦
    Ideal.Quotient.mk_surjective (I := J) (ψ (g (MvPolynomial.X i)))
  let φP : P →ₐ[R] T := MvPolynomial.aeval t
  let algPT : Algebra P T := φP.toRingHom.toAlgebra
  have : IsScalarTower R P T := IsScalarTower.of_algebraMap_eq' φP.comp_algebraMap.symm
  have hcomm : ψ.comp g = (Ideal.Quotient.mkₐ R J).comp φP :=
    MvPolynomial.algHom_ext fun i ↦ by simp [φP, ht i]
  let ψP : A →ₐ[P] T ⧸ J :=
    { ψ.toRingHom with commutes' := fun p ↦ AlgHom.congr_fun hcomm p }
  obtain ⟨φ, hφ⟩ := (comp_bijective_of_algebra (R := P) (S := T) J (A := A)).2 ψP
  refine ⟨φ.restrictScalars R, AlgHom.ext fun a ↦ ?_⟩
  exact AlgHom.congr_fun hφ a

/-- Over a commutative base ring `R`, if `(T, J)` is a Henselian pair with `T` an `R`-algebra and
`A` is standard smooth over `R`, then reduction modulo `J` is surjective from `A →ₐ[R] T` onto
`A →ₐ[R] T ⧸ J`. -/
theorem comp_surjective_of_isStandardSmooth {R T A : Type*} [CommRing R] [CommRing T]
    [Algebra R T] (J : Ideal T) [HenselianRing T J] [CommRing A] [Algebra R A]
    [Algebra.IsStandardSmooth R A] :
    Function.Surjective ((Ideal.Quotient.mkₐ R J).comp : (A →ₐ[R] T) → A →ₐ[R] T ⧸ J) := by
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := ‹Algebra.IsStandardSmooth R A›
  have : Algebra.IsStandardSmoothOfRelativeDimension P.dimension R A :=
    P.isStandardSmoothOfRelativeDimension rfl
  exact comp_surjective_of_isStandardSmoothOfRelativeDimension J P.dimension

/-- Over a Henselian pair `(R, I)`, every `R`-algebra section `A →ₐ[R] R ⧸ I` out of a standard
smooth `R`-algebra `A` of relative dimension `n` lifts to an `R`-algebra retraction `A →ₐ[R] R`. -/
theorem comp_surjective_self_of_isStandardSmoothOfRelativeDimension {R A : Type*} [CommRing R]
    (I : Ideal R) [HenselianRing R I] [CommRing A] [Algebra R A] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n R A] :
    Function.Surjective ((Ideal.Quotient.mkₐ R I).comp : (A →ₐ[R] R) → A →ₐ[R] R ⧸ I) :=
  comp_surjective_of_isStandardSmoothOfRelativeDimension I n

/-- Over a Henselian pair `(R, I)`, every `R`-algebra section `A →ₐ[R] R ⧸ I` out of a standard
smooth `R`-algebra `A` lifts to an `R`-algebra retraction `A →ₐ[R] R`. -/
theorem comp_surjective_self_of_isStandardSmooth {R A : Type*} [CommRing R] (I : Ideal R)
    [HenselianRing R I] [CommRing A] [Algebra R A] [Algebra.IsStandardSmooth R A] :
    Function.Surjective ((Ideal.Quotient.mkₐ R I).comp : (A →ₐ[R] R) → A →ₐ[R] R ⧸ I) :=
  comp_surjective_of_isStandardSmooth I

end TauCeti.HenselianRing

namespace TauCeti.HenselianLocalRing

/-- Over an arbitrary commutative ring `R`, if `S` is a Henselian local `R`-algebra and `A` is a
smooth `R`-algebra, then reduction to the residue field `IsLocalRing.ResidueField S` is surjective
from `A →ₐ[R] S` onto `A →ₐ[R] IsLocalRing.ResidueField S`. -/
theorem comp_surjective_of_smooth {R S A : Type*} [CommRing R] [CommRing S] [HenselianLocalRing S]
    [Algebra R S] [CommRing A] [Algebra R A] [Algebra.Smooth R A] :
    Function.Surjective
      ((IsScalarTower.toAlgHom R S (IsLocalRing.ResidueField S)).comp :
        (A →ₐ[R] S) → A →ₐ[R] IsLocalRing.ResidueField S) := by
  intro ψ
  have : (RingHom.ker ψ.toRingHom).IsPrime := RingHom.ker_isPrime ψ.toRingHom
  obtain ⟨f, hfk, _⟩ :=
    Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R (RingHom.ker ψ.toRingHom)
  have hf_unit : IsUnit (ψ f) :=
    isUnit_iff_ne_zero.mpr fun hf0 ↦ hfk (RingHom.mem_ker.mpr hf0)
  let ψf : Localization.Away f →ₐ[R] IsLocalRing.ResidueField S :=
    IsLocalization.Away.liftAlgHom f (f := ψ) hf_unit
  obtain ⟨φf, hφf⟩ :=
    TauCeti.HenselianRing.comp_surjective_of_isStandardSmooth
      (IsLocalRing.maximalIdeal S) (A := Localization.Away f) ψf
  refine ⟨φf.comp (IsScalarTower.toAlgHom R A (Localization.Away f)), AlgHom.ext fun a ↦ ?_⟩
  have ha : IsLocalRing.residue S (φf (algebraMap A (Localization.Away f) a)) =
      ψf (algebraMap A (Localization.Away f) a) :=
    AlgHom.congr_fun hφf (algebraMap A (Localization.Away f) a)
  exact ha.trans (IsLocalization.Away.lift_eq f hf_unit a)

/-- Over a Henselian local ring `R`, every residue-field point `A →ₐ[R] IsLocalRing.ResidueField R`
of a smooth `R`-algebra `A` lifts to an `R`-valued section `A →ₐ[R] R`. -/
theorem comp_surjective_self_of_smooth {R A : Type*} [CommRing R] [HenselianLocalRing R]
    [CommRing A] [Algebra R A] [Algebra.Smooth R A] :
    Function.Surjective
      ((Algebra.ofId R (IsLocalRing.ResidueField R)).comp :
        (A →ₐ[R] R) → A →ₐ[R] IsLocalRing.ResidueField R) :=
  comp_surjective_of_smooth

end TauCeti.HenselianLocalRing

namespace TauCeti.IsAdicComplete

/-- Over a commutative ring `R`, if `S` is a local `R`-algebra that is complete with respect to
its maximal ideal `IsLocalRing.maximalIdeal S` and `A` is a smooth `R`-algebra, then every
`R`-algebra homomorphism `A →ₐ[R] IsLocalRing.ResidueField S` lifts to `A →ₐ[R] S`. -/
theorem comp_surjective_of_smooth {R S A : Type*} [CommRing R] [CommRing S] [IsLocalRing S]
    [IsAdicComplete (IsLocalRing.maximalIdeal S) S] [Algebra R S] [CommRing A] [Algebra R A]
    [Algebra.Smooth R A] :
    Function.Surjective
      ((IsScalarTower.toAlgHom R S (IsLocalRing.ResidueField S)).comp :
        (A →ₐ[R] S) → A →ₐ[R] IsLocalRing.ResidueField S) :=
  TauCeti.HenselianLocalRing.comp_surjective_of_smooth

/-- Over a local ring `S` that is complete with respect to its maximal ideal
`IsLocalRing.maximalIdeal S` (such as a complete discrete valuation ring), every residue-field
point `A →ₐ[S] IsLocalRing.ResidueField S` of a smooth `S`-algebra `A` lifts to an `S`-valued
section `A →ₐ[S] S`. -/
theorem comp_surjective_self_of_smooth {S A : Type*} [CommRing S] [IsLocalRing S]
    [IsAdicComplete (IsLocalRing.maximalIdeal S) S] [CommRing A] [Algebra S A]
    [Algebra.Smooth S A] :
    Function.Surjective
      ((Algebra.ofId S (IsLocalRing.ResidueField S)).comp :
        (A →ₐ[S] S) → A →ₐ[S] IsLocalRing.ResidueField S) :=
  TauCeti.HenselianLocalRing.comp_surjective_self_of_smooth

end TauCeti.IsAdicComplete

/-! ### Normality Ascent at Smooth Primes (Stacks Tag 033C) -/

namespace Algebra

private theorem isStandardSmooth_isDomain_and_isIntegrallyClosed_atPrime (R : Type*) {T : Type*}
    [CommRing R] [CommRing T] [Algebra R T] [IsDomain R] [IsIntegrallyClosed R]
    [IsStandardSmooth R T] (P : Ideal T) [P.IsPrime] :
    IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P) := by
  obtain ⟨_, _, _, _, ⟨pres⟩⟩ := ‹IsStandardSmooth R T›
  have : IsStandardSmoothOfRelativeDimension pres.dimension R T :=
    pres.isStandardSmoothOfRelativeDimension rfl
  obtain ⟨g, hg⟩ :=
    IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial pres.dimension R T
  let Poly := MvPolynomial (Fin pres.dimension) R
  let algPolyT : Algebra Poly T := g.toRingHom.toAlgebra
  have : Etale Poly T := hg
  exact ⟨TauCeti.Algebra.Etale.isDomain_localization_atPrime_of_isIntegrallyClosed Poly P,
    TauCeti.Algebra.Etale.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed Poly P⟩

namespace IsSmoothAt

private theorem isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed (R : Type*) {S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [IsDomain R] [IsIntegrallyClosed R]
    [FinitePresentation R S] (q : Ideal S) [q.IsPrime] [IsSmoothAt R q] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  obtain ⟨f, hfq, _⟩ := IsSmoothAt.exists_notMem_isStandardSmooth R q
  obtain ⟨P, _, -, ⟨e⟩⟩ := IsLocalization.exists_ringEquiv_localization_atPrime
    (Submonoid.powers f) (Localization.Away f) q
    ((Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hfq)
  obtain ⟨hdom, hic⟩ := isStandardSmooth_isDomain_and_isIntegrallyClosed_atPrime R P
  exact ⟨e.toMulEquiv.isDomain _,
    IsIntegrallyClosed.of_equiv (R := Localization.AtPrime P) e.symm⟩

/-- Over an integrally closed integral domain `R`, if `S` is a finitely presented `R`-algebra that
is smooth at a prime ideal `q` of `S`, then `Localization.AtPrime q` is an integral domain
(Stacks Tag `033C`, smooth case over an integrally closed domain). -/
@[stacks 033C "smooth at a prime, over an integrally closed domain"]
theorem isDomain_localization_atPrime_of_isIntegrallyClosed (R : Type*) {S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [IsDomain R] [IsIntegrallyClosed R] [FinitePresentation R S]
    (q : Ideal S) [q.IsPrime] [IsSmoothAt R q] :
    IsDomain (Localization.AtPrime q) :=
  (isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed R q).1

/-- Over an integrally closed integral domain `R`, if `S` is a finitely presented `R`-algebra that
is smooth at a prime ideal `q` of `S`, then `Localization.AtPrime q` is integrally closed
(Stacks Tag `033C`, smooth case over an integrally closed domain). -/
@[stacks 033C "smooth at a prime, over an integrally closed domain"]
theorem isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed (R : Type*) {S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [IsDomain R] [IsIntegrallyClosed R]
    [FinitePresentation R S] (q : Ideal S) [q.IsPrime] [IsSmoothAt R q] :
    IsIntegrallyClosed (Localization.AtPrime q) :=
  (isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed R q).2

private theorem isDomain_and_isIntegrallyClosed_of_localization_under (A : Type*) {S : Type*}
    [CommRing A] [CommRing S] [Algebra A S] [FinitePresentation A S] (q : Ideal S) [q.IsPrime]
    [IsSmoothAt A q] [IsDomain (Localization.AtPrime (q.under A))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under A))] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  obtain ⟨f, hfq, _⟩ := IsSmoothAt.exists_notMem_isStandardSmooth A q
  obtain ⟨P, _, hP, ⟨e₁⟩⟩ := IsLocalization.exists_ringEquiv_localization_atPrime
    (Submonoid.powers f) (Localization.Away f) q
    ((Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hfq)
  let p := q.under A
  let Ap := Localization.AtPrime p
  let Sf := Localization.Away f
  let C := Ap ⊗[A] Sf
  let algSfC : Algebra Sf C := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid Sf p.primeCompl
  have : IsLocalization M C := IsLocalization.tensorRight (S := Sf) Ap p.primeCompl
  have hPunder : P.under A = p := by
    rw [← Ideal.under_under (B := S) P, hP]
  have hd : Disjoint (M : Set Sf) (P : Set Sf) :=
    (Ideal.disjoint_map_primeCompl_iff_comap_le (f := algebraMap A Sf) (p := p) (I := P)).mpr
      hPunder.le |>.symm
  obtain ⟨Q, _, -, ⟨e₂⟩⟩ := IsLocalization.exists_ringEquiv_localization_atPrime M C P hd
  obtain ⟨hdom, hic⟩ := isStandardSmooth_isDomain_and_isIntegrallyClosed_atPrime Ap Q
  let e := e₁.trans e₂
  exact ⟨e.toMulEquiv.isDomain _,
    IsIntegrallyClosed.of_equiv (R := Localization.AtPrime Q) e.symm⟩

/-- Let `S` be a finitely presented `A`-algebra that is smooth over `A` at a prime ideal `q` lying
over `p = q.under A`. If `Localization.AtPrime p` is an integrally closed integral domain, then
`Localization.AtPrime q` is an integral domain (Stacks Tag `033C`, pointwise smooth local form). -/
@[stacks 033C "pointwise smooth case, local form"]
theorem isDomain_localization_atPrime_of_localization_under (A : Type*) {S : Type*} [CommRing A]
    [CommRing S] [Algebra A S] [FinitePresentation A S] (q : Ideal S) [q.IsPrime] [IsSmoothAt A q]
    [IsDomain (Localization.AtPrime (q.under A))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under A))] :
    IsDomain (Localization.AtPrime q) :=
  (isDomain_and_isIntegrallyClosed_of_localization_under A q).1

/-- Let `S` be a finitely presented `A`-algebra that is smooth over `A` at a prime ideal `q` lying
over `p = q.under A`. If `Localization.AtPrime p` is an integrally closed integral domain, then
`Localization.AtPrime q` is integrally closed (Stacks Tag `033C`, pointwise smooth local form). -/
@[stacks 033C "pointwise smooth case, local form"]
theorem isIntegrallyClosed_localization_atPrime_of_localization_under (A : Type*) {S : Type*}
    [CommRing A] [CommRing S] [Algebra A S] [FinitePresentation A S] (q : Ideal S) [q.IsPrime]
    [IsSmoothAt A q] [IsDomain (Localization.AtPrime (q.under A))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under A))] :
    IsIntegrallyClosed (Localization.AtPrime q) :=
  (isDomain_and_isIntegrallyClosed_of_localization_under A q).2

end IsSmoothAt

namespace Smooth

/-- Over an integrally closed integral domain `R`, every local ring `Localization.AtPrime q` of a
smooth `R`-algebra `S` at a prime ideal `q` is an integral domain. -/
@[stacks 033C "smooth over an integrally closed domain"]
theorem isDomain_localization_atPrime_of_isIntegrallyClosed (R : Type*) {S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [IsDomain R] [IsIntegrallyClosed R] [Smooth R S]
    (q : Ideal S) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) :=
  IsSmoothAt.isDomain_localization_atPrime_of_isIntegrallyClosed R q

/-- Over an integrally closed integral domain `R`, every local ring `Localization.AtPrime q` of a
smooth `R`-algebra `S` at a prime ideal `q` is integrally closed. -/
@[stacks 033C "smooth over an integrally closed domain"]
theorem isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed (R : Type*) {S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [IsDomain R] [IsIntegrallyClosed R] [Smooth R S]
    (q : Ideal S) [q.IsPrime] :
    IsIntegrallyClosed (Localization.AtPrime q) :=
  IsSmoothAt.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed R q

/-- If `R` is an integrally closed integral domain and `S` is a smooth `R`-algebra that is an
integral domain, then `S` is integrally closed (Stacks Tag `033C`). -/
@[stacks 033C "smooth domain over an integrally closed domain"]
theorem isIntegrallyClosed (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [IsDomain R]
    [IsIntegrallyClosed R] [Smooth R S] [IsDomain S] :
    IsIntegrallyClosed S := by
  refine IsIntegrallyClosed.of_localization_maximal fun q _ hq ↦ ?_
  have := hq.isPrime
  exact isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed R q

/-- Let `S` be a smooth `A`-algebra and `q` a prime ideal of `S` lying over `p = q.under A`. If
`Localization.AtPrime p` is an integrally closed integral domain, then `Localization.AtPrime q` is
an integral domain. -/
@[stacks 033C "smooth case, local form"]
theorem isDomain_localization_atPrime_of_localization_under (A : Type*) {S : Type*} [CommRing A]
    [CommRing S] [Algebra A S] [Smooth A S] (q : Ideal S) [q.IsPrime]
    [IsDomain (Localization.AtPrime (q.under A))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under A))] :
    IsDomain (Localization.AtPrime q) :=
  IsSmoothAt.isDomain_localization_atPrime_of_localization_under A q

/-- Let `S` be a smooth `A`-algebra and `q` a prime ideal of `S` lying over `p = q.under A`. If
`Localization.AtPrime p` is an integrally closed integral domain, then `Localization.AtPrime q` is
integrally closed. -/
@[stacks 033C "smooth case, local form"]
theorem isIntegrallyClosed_localization_atPrime_of_localization_under (A : Type*) {S : Type*}
    [CommRing A] [CommRing S] [Algebra A S] [Smooth A S] (q : Ideal S) [q.IsPrime]
    [IsDomain (Localization.AtPrime (q.under A))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under A))] :
    IsIntegrallyClosed (Localization.AtPrime q) :=
  IsSmoothAt.isIntegrallyClosed_localization_atPrime_of_localization_under A q

end Smooth

end Algebra

namespace TauCeti.HenselianLocalRing

/-- Smooth Henselian section-lifting witness over the nontrivial Artinian Henselian local ring
`ZMod (2 ^ 2)`: every residue-field point of `Polynomial (ZMod (2 ^ 2))` lifts to a section over
`ZMod (2 ^ 2)`. -/
theorem comp_surjective_polynomial_zmod_two_sq :
    Function.Surjective
      ((Algebra.ofId (ZMod (2 ^ 2)) (IsLocalRing.ResidueField (ZMod (2 ^ 2)))).comp :
        (Polynomial (ZMod (2 ^ 2)) →ₐ[ZMod (2 ^ 2)] ZMod (2 ^ 2)) →
          Polynomial (ZMod (2 ^ 2)) →ₐ[ZMod (2 ^ 2)] IsLocalRing.ResidueField (ZMod (2 ^ 2))) := by
  have : Algebra.Smooth (ZMod (2 ^ 2)) (Polynomial (ZMod (2 ^ 2))) :=
    Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv (ZMod (2 ^ 2)) (Fin 1))
  exact comp_surjective_self_of_smooth

/-- Non-vacuity witness: `ZMod (2 ^ 2)` is a nontrivial Henselian local ring over which every
residue-field point of `Polynomial (ZMod (2 ^ 2))` lifts to a section over `ZMod (2 ^ 2)`. -/
theorem nontrivial_zmod_two_sq_and_comp_surjective_polynomial :
    Nontrivial (ZMod (2 ^ 2)) ∧ HenselianLocalRing (ZMod (2 ^ 2)) ∧
      Function.Surjective
        ((Algebra.ofId (ZMod (2 ^ 2)) (IsLocalRing.ResidueField (ZMod (2 ^ 2)))).comp :
          (Polynomial (ZMod (2 ^ 2)) →ₐ[ZMod (2 ^ 2)] ZMod (2 ^ 2)) →
            Polynomial (ZMod (2 ^ 2)) →ₐ[ZMod (2 ^ 2)]
              IsLocalRing.ResidueField (ZMod (2 ^ 2))) :=
  ⟨inferInstance, inferInstance, comp_surjective_polynomial_zmod_two_sq⟩

private theorem residue_two_zmod_two_sq :
    IsLocalRing.residue (ZMod (2 ^ 2)) 2 = 0 := by
  refine (IsLocalRing.residue_eq_zero_iff (2 : ZMod (2 ^ 2))).mpr ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact (ZMod.isUnit_iff_coprime 2 (2 ^ 2)).not.mpr (by decide)

/-- In positive relative dimension, Henselian smooth section lifts need not be unique: over
`ZMod (2 ^ 2)`, evaluating `Polynomial (ZMod (2 ^ 2))` at `0` and at `2` gives distinct sections
reducing to the same residue-field point. -/
theorem not_comp_injective_polynomial_zmod_two_sq :
    ¬ Function.Injective
      ((Algebra.ofId (ZMod (2 ^ 2)) (IsLocalRing.ResidueField (ZMod (2 ^ 2)))).comp :
        (Polynomial (ZMod (2 ^ 2)) →ₐ[ZMod (2 ^ 2)] ZMod (2 ^ 2)) →
          Polynomial (ZMod (2 ^ 2)) →ₐ[ZMod (2 ^ 2)] IsLocalRing.ResidueField (ZMod (2 ^ 2))) := by
  intro hinj
  let φ₀ : Polynomial (ZMod (2 ^ 2)) →ₐ[ZMod (2 ^ 2)] ZMod (2 ^ 2) := Polynomial.aeval 0
  let φ₂ : Polynomial (ZMod (2 ^ 2)) →ₐ[ZMod (2 ^ 2)] ZMod (2 ^ 2) := Polynomial.aeval 2
  have heq :
      (Algebra.ofId (ZMod (2 ^ 2)) (IsLocalRing.ResidueField (ZMod (2 ^ 2)))).comp φ₀ =
        (Algebra.ofId (ZMod (2 ^ 2)) (IsLocalRing.ResidueField (ZMod (2 ^ 2)))).comp φ₂ := by
    refine Polynomial.algHom_ext ?_
    simp only [AlgHom.comp_apply, φ₀, φ₂, Polynomial.aeval_X, Algebra.ofId_apply,
      IsLocalRing.ResidueField.algebraMap_eq, map_zero, residue_two_zmod_two_sq]
  have h02 : (0 : ZMod (2 ^ 2)) = 2 := by
    have := AlgHom.congr_fun (hinj heq) Polynomial.X
    simpa [φ₀, φ₂] using this
  exact (by decide : (0 : ZMod (2 ^ 2)) ≠ 2) h02

/-- Canonical `ZMod (2 ^ 2)`-algebra structure on `ZMod 2` via `ZMod.castHom`. -/
@[instance_reducible]
def zmodTwoOverFourAlg : Algebra (ZMod (2 ^ 2)) (ZMod 2) :=
  (ZMod.castHom (show 2 ∣ 2 ^ 2 by decide) (ZMod 2)).toAlgebra

/-- Defining equation for `TauCeti.HenselianLocalRing.zmodTwoOverFourAlg`. -/
theorem zmodTwoOverFourAlg_def :
    zmodTwoOverFourAlg = (ZMod.castHom (show 2 ∣ 2 ^ 2 by decide) (ZMod 2)).toAlgebra :=
  rfl

/-- Sharpness witness for Henselian section lifting: when `ZMod 2` is viewed as a finitely
presented (non-smooth) `ZMod (2 ^ 2)`-algebra via `zmodTwoOverFourAlg`, there exists a
`ZMod (2 ^ 2)`-algebra homomorphism
`ZMod 2 →ₐ[ZMod (2 ^ 2)] IsLocalRing.ResidueField (ZMod (2 ^ 2))`
yet no lift to `ZMod (2 ^ 2)`. -/
theorem not_comp_surjective_zmod_two_over_zmod_two_sq :
    let : Algebra (ZMod (2 ^ 2)) (ZMod 2) := zmodTwoOverFourAlg
    Algebra.FinitePresentation (ZMod (2 ^ 2)) (ZMod 2) ∧
      Nonempty (ZMod 2 →ₐ[ZMod (2 ^ 2)] IsLocalRing.ResidueField (ZMod (2 ^ 2))) ∧
      ¬ Function.Surjective
        ((Algebra.ofId (ZMod (2 ^ 2)) (IsLocalRing.ResidueField (ZMod (2 ^ 2)))).comp :
          (ZMod 2 →ₐ[ZMod (2 ^ 2)] ZMod (2 ^ 2)) →
            ZMod 2 →ₐ[ZMod (2 ^ 2)] IsLocalRing.ResidueField (ZMod (2 ^ 2))) := by
  let alg : Algebra (ZMod (2 ^ 2)) (ZMod 2) := zmodTwoOverFourAlg
  have hfp : Algebra.FinitePresentation (ZMod (2 ^ 2)) (ZMod 2) := by
    classical
    refine Algebra.FinitePresentation.of_surjective (f := Algebra.ofId (ZMod (2 ^ 2)) (ZMod 2))
      (ZMod.ringHom_surjective _)
      ⟨((RingHom.ker (Algebra.ofId (ZMod (2 ^ 2)) (ZMod 2)).toRingHom : Ideal (ZMod (2 ^ 2))) :
          Set (ZMod (2 ^ 2))).toFinset, ?_⟩
    rw [Set.coe_toFinset, Ideal.span_eq]
  have h2K : ((2 : ℕ) : IsLocalRing.ResidueField (ZMod (2 ^ 2))) = 0 :=
    (map_natCast (IsLocalRing.residue (ZMod (2 ^ 2))) 2).symm.trans residue_two_zmod_two_sq
  have : CharP (IsLocalRing.ResidueField (ZMod (2 ^ 2))) 2 :=
    ⟨fun n ↦ by
      rw [← Nat.div_add_mod n 2, Nat.cast_add, Nat.cast_mul, h2K, zero_mul, zero_add,
        Nat.dvd_iff_mod_eq_zero]
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm]⟩
  let ψ : ZMod 2 →ₐ[ZMod (2 ^ 2)] IsLocalRing.ResidueField (ZMod (2 ^ 2)) :=
    { ZMod.castHom (dvd_refl 2) (IsLocalRing.ResidueField (ZMod (2 ^ 2))) with
      commutes' := fun r ↦
        RingHom.congr_fun
          (RingHom.ext_zmod
            ((ZMod.castHom (dvd_refl 2) (IsLocalRing.ResidueField (ZMod (2 ^ 2)))).comp
              (algebraMap (ZMod (2 ^ 2)) (ZMod 2)))
            (algebraMap (ZMod (2 ^ 2)) (IsLocalRing.ResidueField (ZMod (2 ^ 2))))) r }
  refine ⟨hfp, ⟨ψ⟩, fun hsurj ↦ ?_⟩
  obtain ⟨φ, -⟩ := hsurj ψ
  have h0 : (2 : ZMod (2 ^ 2)) = 0 := by
    calc (2 : ZMod (2 ^ 2)) = φ 1 + φ 1 := by rw [map_one]; decide
      _ = φ (1 + 1) := (map_add φ 1 1).symm
      _ = φ 0 := rfl
      _ = 0 := map_zero φ
  exact (by decide : (2 : ZMod (2 ^ 2)) ≠ 0) h0

end TauCeti.HenselianLocalRing
