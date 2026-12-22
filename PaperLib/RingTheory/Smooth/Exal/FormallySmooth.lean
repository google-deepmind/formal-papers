module

public import PaperLib.RingTheory.Smooth.Exal.CotangentClassification
public import PaperLib.RingTheory.Smooth.SquareZero
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Examples.RingTheory.Extension.SquareZero

import PaperLib.RingTheory.Smooth.Exal.DerivationTorsor
import Mathlib.Data.ZMod.QuotientRing

/-!
# Quotient Presentations and Cohomological Smoothness and Étaleness Criteria

Building on `PaperLib.RingTheory.Smooth.Exal.CotangentClassification` and
`PaperLib.RingTheory.Smooth.Exal.DerivationTorsor`, this module specializes `TauCeti.Exal` and
`Algebra.H1Cotangent` to quotient presentations `A ⧸ J` and establishes the cohomological and
splitting characterizations of formal unramifiedness, formal smoothness, and formal étaleness:

1. **Quotient and regular principal presentations**: for any ideal `J : Ideal A`,
   `PaperLib.Algebra.h1CotangentQuotientEquiv` gives
   `Algebra.H1Cotangent A (A ⧸ J) ≃ₗ[A ⧸ J] J.Cotangent` and
   `PaperLib.Exal.quotientEquivHomCotangent` identifies
   `Exal A (A ⧸ J) M ≃ₗ[A ⧸ J] (J.Cotangent →ₗ[A ⧸ J] M)`, specializing for any regular element
   `a : A` (`IsRegular a`) to `Exal A (A ⧸ Ideal.span {a}) M ≃ₗ[A ⧸ Ideal.span {a}] M`
   (`PaperLib.Exal.quotientSpanSingletonEquivOfIsRegular`).
2. **Cohomological characterizations of formal smoothness and formal étaleness**:
   `PaperLib.Algebra.formallyUnramified_iff_forall_subsingleton_derivation`,
   `PaperLib.Algebra.formallySmooth_tfae`, and `PaperLib.Algebra.formallyEtale_tfae` equate formal
   unramifiedness, formal smoothness, and formal étaleness with global vanishing of
   `Derivation A B -` and `Exal A B -` and existence/uniqueness of square-zero extension splittings.
3. **Explicit contrasting witnesses over `ℤ`**: `Polynomial ℤ` is formally smooth over `ℤ`
   (`Exal ℤ (Polynomial ℤ) M = 0`) but neither formally unramified nor formally étale, whereas
   `ZMod 2` is formally unramified over `ℤ` (`Derivation ℤ (ZMod 2) M = 0`) but neither formally
   smooth nor formally étale
   (`PaperLib.Exal.zmodTwoLinearEquiv : Exal ℤ (ZMod 2) (ZMod 2) ≃ₗ[ZMod 2] ZMod 2`).

## Main definitions

- `PaperLib.Ideal.cotangentSquareZero`,
  `PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular`: canonical first-order
  square-zero extension `A / J² → A / J` and conormal trivialization for regular principal ideals.
- `PaperLib.Algebra.quotientExtension`, `PaperLib.Algebra.h1CotangentQuotientEquiv`: tautological
  quotient presentation `A → A / J` and identification `H₁(L_{(A/J)/A}) ≃ₗ J / J²`.
- `PaperLib.Exal.quotientEquivHomCotangent`,
  `PaperLib.Exal.quotientSpanSingletonEquivOfIsRegular`: conormal and regular principal
  classifications of `Exal A (A ⧸ J) M`.
- `PaperLib.SquareZeroExtension.instSubsingletonSplittingOfFormallyUnramified`,
  `PaperLib.SquareZeroExtension.instUniqueSplittingOfFormallyEtale`,
  `PaperLib.Exal.instSubsingletonOfFormallySmooth`,
  `PaperLib.Derivation.instSubsingletonOfFormallyUnramified`: splitting and vanishing instances
  for formally smooth, unramified, and étale algebras.
- `PaperLib.Algebra.instFormallyUnramifiedIntZMod`, `PaperLib.Exal.zmodTwoLinearEquiv`,
  `PaperLib.Exal.instNontrivialZModTwo`: explicit `ℤ`-algebra witness constructions.

## Main results

- `PaperLib.Algebra.formallyUnramified_iff_forall_subsingleton_derivation`,
  `PaperLib.Algebra.formallySmooth_tfae`,
  `PaperLib.Algebra.formallySmooth_iff_forall_subsingleton_exal`,
  `PaperLib.Algebra.formallySmooth_iff_forall_nonempty_splitting`,
  `PaperLib.Algebra.formallyEtale_tfae`,
  `PaperLib.Algebra.formallyEtale_iff_forall_subsingleton_derivation_and_exal`,
  `PaperLib.Algebra.formallyEtale_iff_forall_unique_splitting`
- `PaperLib.Algebra.formallySmooth_and_not_formallyUnramified_int_polynomial`,
  `PaperLib.Exal.zmodTwoLinearEquiv_zmodFour`,
  `PaperLib.Algebra.formallyUnramified_and_not_formallySmooth_int_zmodTwo`

## References

- A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : IV. Étude locale des
  schémas et des morphismes de schémas, Première partie*, Publ. Math. IHÉS 20 (1964),
  DOI: 10.1007/bf02684747, §19.3–19.4 & §20.6.
- L. Illusie, *Complexe Cotangent et Déformations I*, Lecture Notes in Math. 239,
  Springer-Verlag (1971), DOI: 10.1007/bfb0059052, Chapter III, §1.2.
- H. Matsumura, *Commutative Ring Theory*, Cambridge University Press (1987),
  ISBN 978-0-521-36764-6, DOI: 10.1017/cbo9781139171762, §25.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press (1994),
  ISBN 978-0-521-55987-4, DOI: 10.1017/cbo9781139644136, §9.3.
- S. Lichtenbaum and M. Schlessinger, *The Cotangent Complex of a Morphism*,
  Trans. Amer. Math. Soc. 128 (1967), 41–70, DOI: 10.1090/s0002-9947-1967-0209339-1.
-/

public section
universe w u v t
namespace PaperLib
open CategoryTheory TensorProduct KaehlerDifferential TrivSqZeroExt
open scoped PaperLib.Exal PaperLib.SquareZeroExtension

/-! ### 1. Quotient and regular principal presentations -/

section QuotientPresentations
open TauCeti TauCeti.SquareZeroExtension PaperLib.SquareZeroExtension

namespace Ideal
variable {A : Type u} [CommRing A]

/-- Canonical first-order square-zero extension `0 → J / J² → A / J² → A / J → 0` over `A`
attached to an ideal `J : _root_.Ideal A`. -/
@[expose] noncomputable def cotangentSquareZero (J : _root_.Ideal A) :
    SquareZeroExtension.{u} A (A ⧸ J) J.Cotangent where
  Ring := A ⧸ J ^ 2
  π := _root_.Ideal.Quotient.liftₐ (J ^ 2) (_root_.Ideal.Quotient.mkₐ A J) fun _ hx ↦
    _root_.Ideal.Quotient.eq_zero_iff_mem.2 (_root_.Ideal.pow_le_self two_ne_zero hx)
  π_surjective b :=
    let ⟨r, hr⟩ := _root_.Ideal.Quotient.mk_surjective b
    ⟨_root_.Ideal.Quotient.mk (J ^ 2) r, hr⟩
  ι := J.cotangentToQuotientSquare.toAddMonoidHom
  ι_injective := J.cotangentToQuotientSquare_injective
  exact z := by
    obtain ⟨r, rfl⟩ := _root_.Ideal.Quotient.mk_surjective z
    change _root_.Ideal.Quotient.mk J r = 0 ↔
      ∃ c : J.Cotangent, J.cotangentToQuotientSquare c = _root_.Ideal.Quotient.mk (J ^ 2) r
    rw [_root_.Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun hr ↦ ⟨J.toCotangent ⟨r, hr⟩, rfl⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := J.toCotangent_surjective c
    simpa using J.sub_mem x.property (_root_.Ideal.pow_le_self two_ne_zero
      (_root_.Ideal.Quotient.eq.1 (hc : _root_.Ideal.Quotient.mk _ x.val = _)))
  mul_ι z c := by
    obtain ⟨r, rfl⟩ := _root_.Ideal.Quotient.mk_surjective z
    obtain ⟨x, rfl⟩ := J.toCotangent_surjective c
    change _root_.Ideal.Quotient.mk (J ^ 2) r * _root_.Ideal.Quotient.mk (J ^ 2) x.val =
      J.cotangentToQuotientSquare (r • J.toCotangent x)
    rw [← map_smul]; exact (map_mul (_root_.Ideal.Quotient.mk (J ^ 2)) r x.val).symm

/-- The projection `(cotangentSquareZero J).π` reduces modulo `J²` to modulo `J`. -/
@[simp, grind =] theorem cotangentSquareZero_π_mk (J : _root_.Ideal A) (r : A) :
    (cotangentSquareZero J).π (_root_.Ideal.Quotient.mk (J ^ 2) r) =
      _root_.Ideal.Quotient.mk J r := (rfl)

/-- The inclusion `(cotangentSquareZero J).ι` maps `J.toCotangent x` to `x` modulo `J²`. -/
@[simp, grind =] theorem cotangentSquareZero_ι_toCotangent (J : _root_.Ideal A) (x : J) :
    (cotangentSquareZero J).ι (J.toCotangent x) =
      _root_.Ideal.Quotient.mk (J ^ 2) (x : A) := (rfl)

/-- For a regular element (non-zero-divisor) `a : A`, multiplication `r̅ ↦ a * r mod (a²)` defines
an `(A ⧸ _root_.Ideal.span {a})`-linear isomorphism
`(A ⧸ _root_.Ideal.span {a}) ≃ₗ[A ⧸ _root_.Ideal.span {a}] (_root_.Ideal.span {a}).Cotangent`. -/
noncomputable def quotientSpanSingletonEquivCotangentOfIsRegular {a : A} (ha : IsRegular a) :
    (A ⧸ _root_.Ideal.span {a}) ≃ₗ[A ⧸ _root_.Ideal.span {a}]
      (_root_.Ideal.span {a}).Cotangent := by
  let J : _root_.Ideal A := _root_.Ideal.span {a}
  let θ₀ : A →ₗ[A] J.Cotangent :=
    { toFun r := J.toCotangent ⟨a * r, _root_.Ideal.mem_span_singleton.2 ⟨r, rfl⟩⟩
      map_add' := fun r₁ r₂ ↦ by
        rw [← map_add]; exact congrArg J.toCotangent (Subtype.ext (mul_add a r₁ r₂))
      map_smul' := fun s r ↦ by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg J.toCotangent (Subtype.ext (mul_left_comm a s r)) }
  have hker : J ≤ LinearMap.ker θ₀ := fun r hr ↦ by
    obtain ⟨c, rfl⟩ := _root_.Ideal.mem_span_singleton.1 hr
    exact (J.toCotangent_eq_zero _).2 <| by
      rw [pow_two]
      exact _root_.Ideal.mul_mem_mul (_root_.Ideal.mem_span_singleton_self a)
        (_root_.Ideal.mem_span_singleton.2 ⟨c, rfl⟩)
  let θ : (A ⧸ J) →ₗ[A ⧸ J] J.Cotangent :=
    (Submodule.liftQ J θ₀ hker).extendScalarsOfSurjective _root_.Ideal.Quotient.mk_surjective
  refine LinearEquiv.ofBijective θ ⟨(injective_iff_map_eq_zero _).2 fun q hq ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := _root_.Ideal.Quotient.mk_surjective q
    have hr : a * r ∈ J ^ 2 := (J.toCotangent_eq_zero _).1 hq
    rw [_root_.Ideal.span_singleton_pow, _root_.Ideal.mem_span_singleton] at hr
    obtain ⟨c, hc⟩ := hr
    exact _root_.Ideal.Quotient.eq_zero_iff_mem.2
      (_root_.Ideal.mem_span_singleton.2
        ⟨c, ha.left (show a * r = a * (a * c) by rw [hc, sq, mul_assoc])⟩)
  · obtain ⟨⟨x, hx⟩, rfl⟩ := J.toCotangent_surjective c
    obtain ⟨r, rfl⟩ := _root_.Ideal.mem_span_singleton.1 hx
    exact ⟨_root_.Ideal.Quotient.mk J r, rfl⟩

/-- Function-level formula for `quotientSpanSingletonEquivCotangentOfIsRegular` on residue
classes. -/
theorem quotientSpanSingletonEquivCotangentOfIsRegular_def {a : A}
    (ha : IsRegular a) :
    ⇑(quotientSpanSingletonEquivCotangentOfIsRegular ha) ∘
        _root_.Ideal.Quotient.mk (_root_.Ideal.span {a}) =
      fun r : A ↦ (_root_.Ideal.span {a}).toCotangent
        ⟨a * r, _root_.Ideal.mem_span_singleton.2 ⟨r, rfl⟩⟩ :=
  (rfl)

/-- Action of `quotientSpanSingletonEquivCotangentOfIsRegular` on `_root_.Ideal.Quotient.mk`. -/
@[simp, grind =] theorem quotientSpanSingletonEquivCotangentOfIsRegular_mk {a : A}
    (ha : IsRegular a) (r : A) :
    quotientSpanSingletonEquivCotangentOfIsRegular ha
        (_root_.Ideal.Quotient.mk (_root_.Ideal.span {a}) r) =
      (_root_.Ideal.span {a}).toCotangent
        ⟨a * r, _root_.Ideal.mem_span_singleton.2 ⟨r, rfl⟩⟩ := (rfl)

/-- Inverse of `quotientSpanSingletonEquivCotangentOfIsRegular` on `toCotangent (a * r)`. -/
@[simp, grind =] theorem quotientSpanSingletonEquivCotangentOfIsRegular_symm_toCotangent {a : A}
    (ha : IsRegular a) (r : A) :
    (quotientSpanSingletonEquivCotangentOfIsRegular ha).symm
        ((_root_.Ideal.span {a}).toCotangent
          ⟨a * r, _root_.Ideal.mem_span_singleton.2 ⟨r, rfl⟩⟩) =
      _root_.Ideal.Quotient.mk (_root_.Ideal.span {a}) r := by
  rw [← quotientSpanSingletonEquivCotangentOfIsRegular_mk ha r, LinearEquiv.symm_apply_apply]

/-- `quotientSpanSingletonEquivCotangentOfIsRegular` maps `1` to the class of `a` in `(a)/(a²)`. -/
@[simp, grind =] theorem quotientSpanSingletonEquivCotangentOfIsRegular_one {a : A}
    (ha : IsRegular a) :
    quotientSpanSingletonEquivCotangentOfIsRegular ha 1 =
      (_root_.Ideal.span {a}).toCotangent ⟨a, _root_.Ideal.mem_span_singleton_self a⟩ := by
  rw [← map_one (_root_.Ideal.Quotient.mk (_root_.Ideal.span {a})),
    quotientSpanSingletonEquivCotangentOfIsRegular_mk]
  exact congrArg (_root_.Ideal.span {a}).toCotangent (Subtype.ext (mul_one a))
end Ideal

namespace Algebra
open _root_.Algebra
variable {A : Type u} [CommRing A]

/-- The tautological surjective `A`-algebra presentation `A → A ⧸ J` of a quotient algebra. -/
@[expose] noncomputable def quotientExtension (J : _root_.Ideal A) :
    _root_.Algebra.Extension.{u} A (A ⧸ J) where
  Ring := A
  σ := Function.surjInv _root_.Ideal.Quotient.mk_surjective
  algebraMap_σ := Function.surjInv_eq _root_.Ideal.Quotient.mk_surjective

private noncomputable def quotientExtensionCotangentEquiv (J : _root_.Ideal A) :
    (quotientExtension J).Cotangent ≃ₗ[A ⧸ J] J.Cotangent :=
  let K₀ : _root_.Ideal A := RingHom.ker (algebraMap A (A ⧸ J))
  let e₀ : K₀.Cotangent ≃ₗ[A] J.Cotangent :=
    _root_.Ideal.Cotangent.equivOfEq K₀ J _root_.Ideal.mk_ker
  { toFun c := e₀ c.val
    invFun := fun c ↦ _root_.Algebra.Extension.Cotangent.of (e₀.symm c)
    left_inv := fun c ↦ by ext; exact e₀.symm_apply_apply c.val
    right_inv := e₀.apply_symm_apply
    map_add' := fun c₁ c₂ ↦ map_add e₀ c₁.val c₂.val
    map_smul' := fun b c ↦ by
      obtain ⟨r, rfl⟩ := _root_.Ideal.Quotient.mk_surjective b
      have hsmul : ((_root_.Ideal.Quotient.mk J r • c).val : K₀.Cotangent) =
          r • (c.val : K₀.Cotangent) := by
        rw [← _root_.Ideal.Quotient.algebraMap_eq, algebraMap_smul]
        exact _root_.Algebra.Extension.Cotangent.val_smul' (P := quotientExtension J) r c
      exact (congrArg e₀ hsmul).trans (e₀.map_smul r c.val) }

private noncomputable def quotientExtensionH1EquivCotangent (J : _root_.Ideal A) :
    (quotientExtension J).H1Cotangent ≃ₗ[A ⧸ J] (quotientExtension J).Cotangent where
  toLinearMap := (quotientExtension J).h1Cotangentι
  invFun c := ⟨c, by
    have hsub : Subsingleton Ω[A⁄A] :=
      KaehlerDifferential.subsingleton_of_surjective A A Function.surjective_id
    rw [LinearMap.mem_ker]; generalize (quotientExtension J).cotangentComplex c = v
    refine TensorProduct.inductionOn v (fun b ω ↦ ?_) fun x y hx hy ↦ by rw [hx, hy, add_zero]
    rw [show ω = 0 from @Subsingleton.elim Ω[A⁄A] hsub ω 0, tmul_zero]⟩
  left_inv _ := by ext; rfl
  right_inv _ := rfl

/-- Canonical `(A ⧸ J)`-linear isomorphism `H₁(L_{(A/J)/A}) ≃ₗ[A ⧸ J] J / J²` for any ideal
`J : _root_.Ideal A`. -/
noncomputable def h1CotangentQuotientEquiv (J : _root_.Ideal A) :
    _root_.Algebra.H1Cotangent A (A ⧸ J) ≃ₗ[A ⧸ J] J.Cotangent :=
  have _ : _root_.Algebra.FormallySmooth A (quotientExtension J).Ring :=
    inferInstanceAs (_root_.Algebra.FormallySmooth A A)
  (quotientExtension J).equivH1CotangentOfFormallySmooth.symm.trans
    ((quotientExtensionH1EquivCotangent J).trans (quotientExtensionCotangentEquiv J))

/-- Explicit action of `(h1CotangentQuotientEquiv J).symm` on `J.toCotangent x`. -/
@[simp, grind =] theorem h1CotangentQuotientEquiv_symm_toCotangent (J : _root_.Ideal A) (x : J) :
    (h1CotangentQuotientEquiv J).symm (J.toCotangent x) =
      ⟨_root_.Algebra.Extension.Cotangent.mk
        ⟨MvPolynomial.C (x : A), by
          change algebraMap (_root_.Algebra.Generators.self A (A ⧸ J)).Ring (A ⧸ J)
            (MvPolynomial.C x.val) = 0
          rw [_root_.Algebra.Generators.algebraMap_apply, MvPolynomial.aeval_C]
          exact _root_.Ideal.Quotient.eq_zero_iff_mem.2 x.property⟩,
        _root_.Algebra.Extension.Cotangent.mk_C_mem_ker_cotangentComplex
          (_root_.Algebra.Generators.self A (A ⧸ J)) _⟩ := by
  have _ : _root_.Algebra.FormallySmooth A (quotientExtension J).Ring :=
    inferInstanceAs (_root_.Algebra.FormallySmooth A A)
  have _ : _root_.Algebra.FormallySmooth A
      (_root_.Algebra.Generators.self A (A ⧸ J)).toExtension.Ring :=
    inferInstanceAs (_root_.Algebra.FormallySmooth A (MvPolynomial (A ⧸ J) A))
  let vHom : (quotientExtension J).Hom (_root_.Algebra.Generators.self A (A ⧸ J)).toExtension :=
    _root_.Algebra.Extension.Hom.ofAlgHom (_root_.Algebra.ofId A (MvPolynomial (A ⧸ J) A)) <|
      AlgHom.ext fun a ↦ by
        let a' : A := a
        change algebraMap (_root_.Algebra.Generators.self A (A ⧸ J)).Ring (A ⧸ J)
          (MvPolynomial.C a') = _root_.Ideal.Quotient.mk J a'
        rw [_root_.Algebra.Generators.algebraMap_apply, MvPolynomial.aeval_C]; rfl
  have hsymm : (quotientExtensionCotangentEquiv J).symm (J.toCotangent x) =
      _root_.Algebra.Extension.Cotangent.mk
        ⟨x.val, _root_.Ideal.Quotient.eq_zero_iff_mem.2 x.property⟩ := rfl
  change (quotientExtension J).equivH1CotangentOfFormallySmooth
    ((quotientExtensionH1EquivCotangent J).symm
      ((quotientExtensionCotangentEquiv J).symm (J.toCotangent x))) = _
  rw [hsymm, _root_.Algebra.Extension.equivH1CotangentOfFormallySmooth,
    _root_.Algebra.Extension.H1Cotangent.equivOfFormallySmooth_apply vHom]
  ext; rfl

end Algebra

namespace Exal
open _root_.Algebra PaperLib.Algebra PaperLib.Algebra.Extension
variable {A : Type u} {M : Type t} [CommRing A]

section IdealQuotient
variable (J : _root_.Ideal A) [AddCommGroup M] [Module (A ⧸ J) M] [Module (A ⧸ J)ᵐᵒᵖ M]
  [IsCentralScalar (A ⧸ J) M] [Module A M] [IsScalarTower A (A ⧸ J) M]
  [IsScalarTower A (A ⧸ J)ᵐᵒᵖ M]

private theorem cotangentSquareZero_pushout_eq_exalClassifyingMap
    (α : J.Cotangent →ₗ[A ⧸ J] M) :
    generalExtensionClass ((PaperLib.Ideal.cotangentSquareZero J).pushout α) =
      exalClassifyingMap (quotientExtension J)
        (α ∘ₗ (PaperLib.Algebra.quotientExtensionCotangentEquiv J).toLinearMap) := by
  symm; rw [exalClassifyingMap_apply, generalExtensionClass_pushout_eq_iff]
  let K₀ : _root_.Ideal A := RingHom.ker (algebraMap A (A ⧸ J))
  let eAlg : (A ⧸ K₀ ^ 2) ≃ₐ[A] (A ⧸ J ^ 2) :=
    _root_.Ideal.quotientEquivAlgOfEq A (by rw [show K₀ = J from _root_.Ideal.mk_ker])
  refine ⟨((PaperLib.Ideal.cotangentSquareZero J).toPushout α).comp eAlg.toAlgHom,
    fun z ↦ ?_, fun c ↦ ?_⟩
  · let z' : A ⧸ K₀ ^ 2 := z; obtain ⟨r, hz⟩ := _root_.Ideal.Quotient.mk_surjective z'
    change ((PaperLib.Ideal.cotangentSquareZero J).pushout α).π
      ((PaperLib.Ideal.cotangentSquareZero J).toPushout α (eAlg z')) =
      (infinitesimalSquareZero (quotientExtension J)).π z'
    rw [← hz]
    exact (PaperLib.Ideal.cotangentSquareZero J).π_toPushout α (_root_.Ideal.Quotient.mk (J ^ 2) r)
  · obtain ⟨x, rfl⟩ := _root_.Algebra.Extension.Cotangent.mk_surjective c
    exact (PaperLib.Ideal.cotangentSquareZero J).toPushout_ι α
      (J.toCotangent ⟨x.val, _root_.Ideal.Quotient.eq_zero_iff_mem.1 x.property⟩)

/-- Canonical mutually inverse `(A ⧸ J)`-linear isomorphisms
`Exal A (A ⧸ J) M ≃ₗ[A ⧸ J] (J.Cotangent →ₗ[A ⧸ J] M)` given in the forward direction by
`toHomH1Cotangent` composed with `(h1CotangentQuotientEquiv J).symm` and in the inverse direction
by pushing out `A / J²`. -/
noncomputable def quotientEquivHomCotangent :
    Exal A (A ⧸ J) M ≃ₗ[A ⧸ J] (J.Cotangent →ₗ[A ⧸ J] M) :=
  let fwd : Exal A (A ⧸ J) M →ₗ[A ⧸ J] (J.Cotangent →ₗ[A ⧸ J] M) :=
    LinearMap.lcomp (A ⧸ J) M (h1CotangentQuotientEquiv J).symm.toLinearMap ∘ₗ toHomH1Cotangent
  have hright (α : J.Cotangent →ₗ[A ⧸ J] M) :
      fwd (generalExtensionClass ((PaperLib.Ideal.cotangentSquareZero J).pushout α)) = α := by
    have _ : _root_.Algebra.FormallySmooth A (quotientExtension J).Ring :=
      inferInstanceAs (_root_.Algebra.FormallySmooth A A)
    change toHomH1Cotangent
      (generalExtensionClass ((PaperLib.Ideal.cotangentSquareZero J).pushout α)) ∘ₗ
      (h1CotangentQuotientEquiv J).symm.toLinearMap = α
    rw [cotangentSquareZero_pushout_eq_exalClassifyingMap, toHomH1Cotangent_exalClassifyingMap]
    ext c; obtain ⟨x, rfl⟩ := J.toCotangent_surjective c
    have hkey : ((quotientExtension J).equivH1CotangentOfFormallySmooth.symm
        ((h1CotangentQuotientEquiv J).symm (J.toCotangent x))).val =
        (PaperLib.Algebra.quotientExtensionCotangentEquiv J).symm (J.toCotangent x) := by
      have heq := (h1CotangentQuotientEquiv J).apply_symm_apply (J.toCotangent x)
      exact (PaperLib.Algebra.quotientExtensionCotangentEquiv J).injective heq
    exact congrArg α
      ((PaperLib.Algebra.quotientExtensionCotangentEquiv J).congr_arg hkey |>.trans
        ((PaperLib.Algebra.quotientExtensionCotangentEquiv J).apply_symm_apply _))
  have hinj : Function.Injective fwd := fun x₁ x₂ h ↦
    bijective_toHomH1Cotangent_of_formallyUnramified.injective <| LinearMap.ext fun z ↦ by
      simpa [fwd] using LinearMap.congr_fun h (h1CotangentQuotientEquiv J z)
  { toLinearMap := fwd
    invFun := fun α ↦ generalExtensionClass ((PaperLib.Ideal.cotangentSquareZero J).pushout α)
    left_inv := fun x ↦ hinj (hright (fwd x))
    right_inv := hright }

/-- Evaluation of `PaperLib.Exal.quotientEquivHomCotangent` via `toHomH1Cotangent`. -/
@[simp, grind =] theorem quotientEquivHomCotangent_apply (x : Exal A (A ⧸ J) M) :
    quotientEquivHomCotangent J x =
      toHomH1Cotangent x ∘ₗ (h1CotangentQuotientEquiv J).symm.toLinearMap := (rfl)

/-- Inverse of `PaperLib.Exal.quotientEquivHomCotangent` as the pushout of
`PaperLib.Ideal.cotangentSquareZero J`. -/
@[simp, grind =] theorem quotientEquivHomCotangent_symm_apply (α : J.Cotangent →ₗ[A ⧸ J] M) :
    (quotientEquivHomCotangent J).symm α =
      generalExtensionClass ((PaperLib.Ideal.cotangentSquareZero J).pushout α) := (rfl)

/-- `quotientEquivHomCotangent J` sends the pushout of `PaperLib.Ideal.cotangentSquareZero J`
along `α` to `α`. -/
@[grind =] theorem quotientEquivHomCotangent_pushout_cotangentSquareZero
    (α : J.Cotangent →ₗ[A ⧸ J] M) :
    quotientEquivHomCotangent J
        (generalExtensionClass ((PaperLib.Ideal.cotangentSquareZero J).pushout α)) = α :=
  (quotientEquivHomCotangent J).apply_symm_apply α
end IdealQuotient

section RegularPrincipalQuotient
variable {a : A} [AddCommGroup M] [Module (A ⧸ _root_.Ideal.span {a}) M]
  [Module (A ⧸ _root_.Ideal.span {a})ᵐᵒᵖ M] [IsCentralScalar (A ⧸ _root_.Ideal.span {a}) M]
  [Module A M] [IsScalarTower A (A ⧸ _root_.Ideal.span {a}) M]
  [IsScalarTower A (A ⧸ _root_.Ideal.span {a})ᵐᵒᵖ M]

/-- For a regular element `a : A`,
`Exal A (A ⧸ _root_.Ideal.span {a}) M ≃ₗ[A ⧸ _root_.Ideal.span {a}] M`,
sending `[α_*(A / (a²))]` to `α(a + (a²))`. -/
noncomputable def quotientSpanSingletonEquivOfIsRegular (ha : IsRegular a) :
    Exal A (A ⧸ _root_.Ideal.span {a}) M ≃ₗ[A ⧸ _root_.Ideal.span {a}] M :=
  (quotientEquivHomCotangent (_root_.Ideal.span {a})).trans <|
    ((PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular ha).symm.arrowCongr
      (LinearEquiv.refl (A ⧸ _root_.Ideal.span {a}) M)).trans
      (LinearMap.ringLmapEquivSelf (A ⧸ _root_.Ideal.span {a}) (A ⧸ _root_.Ideal.span {a}) M)

/-- Evaluation formula for `PaperLib.Exal.quotientSpanSingletonEquivOfIsRegular` at the generator
`a + (a²)`. -/
theorem quotientSpanSingletonEquivOfIsRegular_def (ha : IsRegular a)
    (x : Exal A (A ⧸ _root_.Ideal.span {a}) M) :
    quotientSpanSingletonEquivOfIsRegular ha x =
      quotientEquivHomCotangent (_root_.Ideal.span {a}) x
        ((_root_.Ideal.span {a}).toCotangent ⟨a, _root_.Ideal.mem_span_singleton_self a⟩) := by
  change quotientEquivHomCotangent (_root_.Ideal.span {a}) x
    (PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular ha 1) = _
  rw [PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular_one]

/-- `quotientSpanSingletonEquivOfIsRegular` evaluates `α` at the generator `a + (a²)`. -/
@[grind =] theorem quotientSpanSingletonEquivOfIsRegular_pushout (ha : IsRegular a)
    (α : (_root_.Ideal.span {a}).Cotangent →ₗ[A ⧸ _root_.Ideal.span {a}] M) :
    quotientSpanSingletonEquivOfIsRegular ha
        (generalExtensionClass
          ((PaperLib.Ideal.cotangentSquareZero (_root_.Ideal.span {a})).pushout α)) =
      α ((_root_.Ideal.span {a}).toCotangent ⟨a, _root_.Ideal.mem_span_singleton_self a⟩) := by
  rw [quotientSpanSingletonEquivOfIsRegular_def,
    quotientEquivHomCotangent_pushout_cotangentSquareZero]

/-- Inverse of `PaperLib.Exal.quotientSpanSingletonEquivOfIsRegular` via pushout of
`PaperLib.Ideal.cotangentSquareZero (_root_.Ideal.span {a})`. -/
@[simp, grind =] theorem quotientSpanSingletonEquivOfIsRegular_symm_apply (ha : IsRegular a)
    (m : M) :
    (quotientSpanSingletonEquivOfIsRegular ha).symm m =
      generalExtensionClass
        ((PaperLib.Ideal.cotangentSquareZero (_root_.Ideal.span {a})).pushout
          (LinearMap.toSpanSingleton (A ⧸ _root_.Ideal.span {a}) M m ∘ₗ
            (PaperLib.Ideal.quotientSpanSingletonEquivCotangentOfIsRegular ha).symm.toLinearMap)) :=
  by rfl
end RegularPrincipalQuotient
end Exal
end QuotientPresentations

/-! ### 2. Cohomological characterizations of formal smoothness and formal étaleness -/

section SmoothUnramifiedEtale
open TauCeti TauCeti.SquareZeroExtension PaperLib.SquareZeroExtension

namespace SquareZeroExtension
variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M]

/-- When `B` is formally unramified over `A`, a square-zero extension of `B` by `M` admits at most
one `A`-algebra splitting. -/
scoped instance instSubsingletonSplittingOfFormallyUnramified
    [_root_.Algebra.FormallyUnramified A B] (E : SquareZeroExtension.{w} A B M) :
    Subsingleton E.Splitting :=
  ⟨fun s₁ s₂ ↦ Splitting.ext <|
    _root_.Algebra.FormallyUnramified.lift_unique' E.π ⟨2, E.sq_ker_π⟩ s₁.toAlgHom s₂.toAlgHom
      (AlgHom.ext fun b ↦ (s₁.π_toAlgHom b).trans (s₂.π_toAlgHom b).symm)⟩

/-- When `B` is formally étale over `A`, every square-zero extension of `B` by `M` admits a unique
`A`-algebra splitting. -/
noncomputable scoped instance instUniqueSplittingOfFormallyEtale [_root_.Algebra.FormallyEtale A B]
    (E : SquareZeroExtension.{w} A B M) : Unique E.Splitting :=
  uniqueOfSubsingleton (Classical.choice E.nonempty_splitting_of_formallySmooth)
end SquareZeroExtension

namespace Exal
variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M]

/-- When `B` is formally smooth over `A`, `Exal A B M` is trivial for every `B`-module `M`. -/
scoped instance instSubsingletonOfFormallySmooth [_root_.Algebra.FormallySmooth A B] :
    Subsingleton (Exal A B M) := by
  let _ : Module A M := Module.compHom M (algebraMap A B)
  have _ : IsScalarTower A B M := ⟨fun a b m ↦ by
    change (a • b) • m = algebraMap A B a • (b • m); rw [_root_.Algebra.smul_def, mul_smul]⟩
  let _ : Module Bᵐᵒᵖ M := symmModuleOp B M
  have _ : IsCentralScalar B M := isCentralScalar_symmModuleOp B M
  have _ : IsScalarTower A Bᵐᵒᵖ M := isScalarTower_symmModuleOp A B M
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨E, rfl⟩ := extensionClass_surjective x; obtain ⟨F, rfl⟩ := extensionClass_surjective y
  rw [E.extensionClass_eq_zero_iff.2 E.nonempty_splitting_of_formallySmooth,
    F.extensionClass_eq_zero_iff.2 F.nonempty_splitting_of_formallySmooth]
end Exal

namespace Derivation
variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]

/-- When `B` is formally unramified over `A`, `_root_.Derivation A B M` is trivial for every
`B`-module `M`. -/
scoped instance instSubsingletonOfFormallyUnramified [_root_.Algebra.FormallyUnramified A B] :
    Subsingleton (_root_.Derivation A B M) :=
  have _ : Subsingleton (Ω[B⁄A] →ₗ[B] M) :=
    ⟨fun _ _ ↦ LinearMap.ext fun ω ↦ by rw [Subsingleton.elim ω 0, map_zero, map_zero]⟩
  (KaehlerDifferential.linearMapEquivDerivation A B (M := M)).symm.injective.subsingleton
end Derivation

namespace Algebra
open scoped PaperLib.Derivation
open PaperLib.Algebra.Extension
section Criteria
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- `B` is formally unramified over `A` if and only if `_root_.Derivation A B M` is a subsingleton
for every `B`-module `M : Type (max u v)`. -/
theorem formallyUnramified_iff_forall_subsingleton_derivation :
    _root_.Algebra.FormallyUnramified A B ↔
      ∀ (M : Type (max u v)) [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M],
        Subsingleton (_root_.Derivation A B M) := by
  refine ⟨fun _ M _ _ _ _ ↦ inferInstance, fun H ↦ ⟨⟨fun ω₁ ω₂ ↦ ?_⟩⟩⟩
  have _ : Subsingleton (_root_.Derivation A B (ULift.{u} Ω[B⁄A])) := H (ULift.{u} Ω[B⁄A])
  have hD : KaehlerDifferential.D A B = 0 := by
    ext b; apply (ULift.moduleEquiv (R := B) (M := Ω[B⁄A])).symm.injective
    exact DFunLike.congr_fun (Subsingleton.elim
      ((ULift.moduleEquiv (R := B) (M := Ω[B⁄A])).symm.toLinearMap.compDer
        (KaehlerDifferential.D A B)) 0) b
  have hid : (LinearMap.id : Ω[B⁄A] →ₗ[B] Ω[B⁄A]) = 0 := by
    apply (KaehlerDifferential.linearMapEquivDerivation A B).injective; ext b; simp [hD]
  exact sub_eq_zero.1 (by simpa using LinearMap.congr_fun hid (ω₁ - ω₂))

/-- `List.TFAE` cohomological and splitting characterization of
`_root_.Algebra.FormallySmooth A B`. -/
theorem formallySmooth_tfae :
    List.TFAE
      [_root_.Algebra.FormallySmooth A B,
        ∀ (M : Type (max u v)) [AddCommGroup M] [Module B M], Subsingleton (Exal A B M),
        ∀ (M : Type (max u v)) [AddCommGroup M] [Module B M]
          (E : SquareZeroExtension.{max u v} A B M), Nonempty E.Splitting] := by
  tfae_have 1 → 3 := fun _ M _ _ E ↦ E.nonempty_splitting_of_formallySmooth
  tfae_have 3 → 2 := by
    intro H M _ _
    let _ : Module A M := Module.compHom M (algebraMap A B)
    have _ : IsScalarTower A B M := ⟨fun a b m ↦ by
      change (a • b) • m = algebraMap A B a • (b • m); rw [_root_.Algebra.smul_def, mul_smul]⟩
    let _ : Module Bᵐᵒᵖ M := symmModuleOp B M
    have _ : IsCentralScalar B M := isCentralScalar_symmModuleOp B M
    have _ : IsScalarTower A Bᵐᵒᵖ M := isScalarTower_symmModuleOp A B M
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨E, rfl⟩ := extensionClass_surjective x; obtain ⟨F, rfl⟩ := extensionClass_surjective y
    rw [E.extensionClass_eq_zero_iff.2 (H M E), F.extensionClass_eq_zero_iff.2 (H M F)]
  tfae_have 2 → 1 := by
    intro H
    let G := (_root_.Algebra.Generators.self A B).toExtension
    have _ : _root_.Algebra.FormallySmooth A G.Ring :=
      inferInstanceAs (_root_.Algebra.FormallySmooth A (MvPolynomial B A))
    have _ : Subsingleton (Exal A B G.Cotangent) := H G.Cotangent
    let _ : Module Bᵐᵒᵖ G.Cotangent := symmModuleOp B G.Cotangent
    have _ : IsCentralScalar B G.Cotangent := isCentralScalar_symmModuleOp B G.Cotangent
    have _ : IsScalarTower A Bᵐᵒᵖ G.Cotangent := isScalarTower_symmModuleOp A B G.Cotangent
    have hsplit : Nonempty (infinitesimalSquareZero G).Splitting :=
      (generalExtensionClass_eq_zero_iff (infinitesimalSquareZero G)).1 (Subsingleton.elim _ 0)
    exact G.formallySmooth_iff_split_injection.2
      ((nonempty_splitting_infinitesimalSquareZero_iff G).1 hsplit)
  tfae_finish

/-- `B` is formally smooth over `A` if and only if `Exal A B M` is a subsingleton for every
`B`-module `M : Type (max u v)`. -/
theorem formallySmooth_iff_forall_subsingleton_exal :
    _root_.Algebra.FormallySmooth A B ↔
      ∀ (M : Type (max u v)) [AddCommGroup M] [Module B M], Subsingleton (Exal A B M) :=
  formallySmooth_tfae.out 1 2

/-- `B` is formally smooth over `A` if and only if every `E : SquareZeroExtension.{max u v} A B M`
with `M : Type (max u v)` admits an `A`-algebra splitting. -/
theorem formallySmooth_iff_forall_nonempty_splitting :
    _root_.Algebra.FormallySmooth A B ↔
      ∀ (M : Type (max u v)) [AddCommGroup M] [Module B M]
        (E : SquareZeroExtension.{max u v} A B M), Nonempty E.Splitting :=
  formallySmooth_tfae.out 1 3

/-- `List.TFAE` cohomological and unique-splitting characterization of
`_root_.Algebra.FormallyEtale A B`. -/
theorem formallyEtale_tfae :
    List.TFAE
      [_root_.Algebra.FormallyEtale A B,
        (∀ (M : Type (max u v)) [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M],
            Subsingleton (_root_.Derivation A B M)) ∧
          (∀ (M : Type (max u v)) [AddCommGroup M] [Module B M], Subsingleton (Exal A B M)),
        ∀ (M : Type (max u v)) [AddCommGroup M] [Module B M]
          (E : SquareZeroExtension.{max u v} A B M), Nonempty (Unique E.Splitting)] := by
  tfae_have 1 ↔ 2 := by
    rw [_root_.Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth,
      formallyUnramified_iff_forall_subsingleton_derivation,
      formallySmooth_iff_forall_subsingleton_exal]
  tfae_have 1 → 3 := fun _ M _ _ E ↦ ⟨instUniqueSplittingOfFormallyEtale E⟩
  tfae_have 3 → 2 := by
    intro H; have hexal := (formallySmooth_tfae (A := A) (B := B)).out 3 2
    refine ⟨fun M _ _ _ _ ↦ ?_, hexal.1 fun M _ _ E ↦ ⟨(H M E).some.default⟩⟩
    let _ : Module Bᵐᵒᵖ M := symmModuleOp B M
    have _ : IsCentralScalar B M := isCentralScalar_symmModuleOp B M
    have _ : IsScalarTower A Bᵐᵒᵖ M := isScalarTower_symmModuleOp A B M
    obtain ⟨u⟩ := H M (squareZero A B M)
    have _ : Subsingleton (squareZero A B M).Splitting :=
      ⟨fun s₁ s₂ ↦ (u.uniq s₁).trans (u.uniq s₂).symm⟩
    exact (squareZeroSplittingEquiv A B M).injective.subsingleton
  tfae_finish

/-- `B` is formally étale over `A` if and only if both `_root_.Derivation A B M` and `Exal A B M`
are subsingletons for every `B`-module `M : Type (max u v)`. -/
theorem formallyEtale_iff_forall_subsingleton_derivation_and_exal :
    _root_.Algebra.FormallyEtale A B ↔
      (∀ (M : Type (max u v)) [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M],
          Subsingleton (_root_.Derivation A B M)) ∧
        (∀ (M : Type (max u v)) [AddCommGroup M] [Module B M], Subsingleton (Exal A B M)) :=
  formallyEtale_tfae.out 1 2

/-- `B` is formally étale over `A` if and only if every `E : SquareZeroExtension.{max u v} A B M`
with `M : Type (max u v)` admits a unique `A`-algebra splitting. -/
theorem formallyEtale_iff_forall_unique_splitting :
    _root_.Algebra.FormallyEtale A B ↔
      ∀ (M : Type (max u v)) [AddCommGroup M] [Module B M]
        (E : SquareZeroExtension.{max u v} A B M), Nonempty (Unique E.Splitting) :=
  formallyEtale_tfae.out 1 3
end Criteria

/-! ### 3. Explicit witnesses over `ℤ`: `Polynomial ℤ` and `ZMod 2` -/

section Witnesses
/-- `Polynomial ℤ` is not formally unramified over `ℤ` because `d/dX ≠ 0`. -/
theorem not_formallyUnramified_int_polynomial :
    ¬ _root_.Algebra.FormallyUnramified ℤ (Polynomial ℤ) := fun _ ↦
  (not_subsingleton_iff_nontrivial.2 (nontrivial_derivation_polynomial ℤ)) inferInstance

/-- `Polynomial ℤ` is not formally étale over `ℤ`. -/
theorem not_formallyEtale_int_polynomial :
    ¬ _root_.Algebra.FormallyEtale ℤ (Polynomial ℤ) := fun _ ↦
  not_formallyUnramified_int_polynomial inferInstance

/-- Witness over `ℤ`: `Polynomial ℤ` is formally smooth (with `Exal ℤ (Polynomial ℤ) M = 0` for all
`M`), but neither formally unramified nor formally étale over `ℤ`. -/
theorem formallySmooth_and_not_formallyUnramified_int_polynomial :
    _root_.Algebra.FormallySmooth ℤ (Polynomial ℤ) ∧
      (∀ (M : Type t) [AddCommGroup M] [Module (Polynomial ℤ) M],
        Subsingleton (Exal ℤ (Polynomial ℤ) M)) ∧
      ¬ _root_.Algebra.FormallyUnramified ℤ (Polynomial ℤ) ∧
      ¬ _root_.Algebra.FormallyEtale ℤ (Polynomial ℤ) :=
  ⟨inferInstance, fun _ _ _ ↦ inferInstance, not_formallyUnramified_int_polynomial,
    not_formallyEtale_int_polynomial⟩

/-- Every quotient ring `ZMod n` is formally unramified over `ℤ`. -/
scoped instance instFormallyUnramifiedIntZMod (n : ℕ) :
    _root_.Algebra.FormallyUnramified ℤ (ZMod n) :=
  _root_.Algebra.FormallyUnramified.of_surjective
    (_root_.Algebra.ofId ℤ (ZMod n)) ZMod.intCast_surjective
end Witnesses
end Algebra

namespace Exal

/-- Explicit `ZMod 2`-linear isomorphism `Exal ℤ (ZMod 2) (ZMod 2) ≃ₗ[ZMod 2] ZMod 2` induced by
the regular principal ideal `(2) ≤ ℤ`. -/
noncomputable def zmodTwoLinearEquiv : Exal ℤ (ZMod 2) (ZMod 2) ≃ₗ[ZMod 2] ZMod 2 := by
  let Q := ℤ ⧸ _root_.Ideal.span {(2 : ℤ)}
  let e : Q ≃ₐ[ℤ] ZMod 2 :=
    (_root_.Ideal.quotientEquivAlgOfEq ℤ
      (by norm_num : _root_.Ideal.span {(2 : ℤ)} = _root_.Ideal.span {((2 : ℕ) : ℤ)})).trans
      (Int.quotientSpanNatEquivZMod 2).toIntAlgEquiv
  let _ : _root_.Algebra Q (ZMod 2) := e.toRingHom.toAlgebra
  let _ : _root_.Algebra (ZMod 2) Q := e.symm.toRingHom.toAlgebra
  have _ : IsScalarTower ℤ Q (ZMod 2) := .of_algebraMap_eq' e.toAlgHom.comp_algebraMap.symm
  have _ : IsScalarTower ℤ (ZMod 2) Q := .of_algebraMap_eq' e.symm.toAlgHom.comp_algebraMap.symm
  have _ : IsScalarTower Q (ZMod 2) Q := .of_algebraMap_eq fun q ↦ (e.symm_apply_apply q).symm
  have _ : IsScalarTower (ZMod 2) Q (ZMod 2) :=
    .of_algebraMap_eq fun z ↦ (e.apply_symm_apply z).symm
  let _ : Module Qᵐᵒᵖ (ZMod 2) := symmModuleOp Q (ZMod 2)
  have _ : IsCentralScalar Q (ZMod 2) := isCentralScalar_symmModuleOp Q (ZMod 2)
  have _ : IsScalarTower ℤ Qᵐᵒᵖ (ZMod 2) := isScalarTower_symmModuleOp ℤ Q (ZMod 2)
  have _ : SMulCommClass (ZMod 2) Q (ZMod 2) := ⟨fun z q m ↦ by
    change z * (e q * m) = e q * (z * m); ring⟩
  let ePull : Exal ℤ (ZMod 2) (ZMod 2) ≃ₗ[ZMod 2] Exal ℤ Q (ZMod 2) :=
    { toLinearMap := pullbackLinearMap Q (ZMod 2)
      invFun := pullbackLinearMap (ZMod 2) (ZMod 2)
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp }
  let eReg := quotientSpanSingletonEquivOfIsRegular (M := ZMod 2)
    (isRegular_iff_ne_zero.2 (two_ne_zero : (2 : ℤ) ≠ 0))
  refine ePull.trans
    { toFun := eReg, invFun := eReg.symm, left_inv := eReg.left_inv, right_inv := eReg.right_inv,
      map_add' := eReg.map_add',
      map_smul' := fun z y ↦ by
        have hzm (m : ZMod 2) : z • m = e.symm z • m := by
          change z * m = e (e.symm z) * m; rw [e.apply_symm_apply]
        have hz : z • y = e.symm z • y := by
          rw [smul_def', smul_def']; exact congrArg (TauCeti.Exal.map · y) (LinearMap.ext hzm)
        rw [RingHom.id_apply, hz, eReg.map_smul, ← hzm] }

/-- `Exal ℤ (ZMod 2) (ZMod 2)` is nontrivial (`≃ ZMod 2`). -/
scoped instance instNontrivialZModTwo : Nontrivial (Exal ℤ (ZMod 2) (ZMod 2)) :=
  zmodTwoLinearEquiv.symm.injective.nontrivial

/-- Under `zmodTwoLinearEquiv`, the nonsplit extension `zmodFour` maps to `1 : ZMod 2`. -/
@[simp, grind =] theorem zmodTwoLinearEquiv_zmodFour :
    zmodTwoLinearEquiv TauCeti.SquareZeroExtension.zmodFour.extensionClass = 1 := by
  have hne : zmodTwoLinearEquiv TauCeti.SquareZeroExtension.zmodFour.extensionClass ≠ 0 :=
    (map_ne_zero_iff zmodTwoLinearEquiv zmodTwoLinearEquiv.injective).2
      TauCeti.SquareZeroExtension.zmodFour_extensionClass_ne_zero
  exact match zmodTwoLinearEquiv TauCeti.SquareZeroExtension.zmodFour.extensionClass, hne with
    | ⟨0, _⟩, h => absurd rfl h
    | ⟨1, _⟩, _ => rfl
end Exal

namespace Algebra
/-- `ZMod 2` is not formally étale over `ℤ`. -/
theorem not_formallyEtale_int_zmodTwo : ¬ _root_.Algebra.FormallyEtale ℤ (ZMod 2) := fun _ ↦
  _root_.Algebra.nontrivial_exal_and_not_formallySmooth_int_zmod_two.2 inferInstance

/-- Contrasting witness over `ℤ`: `ZMod 2` is formally unramified over `ℤ` (with
`_root_.Derivation ℤ (ZMod 2) M = 0` for all `M`), but neither formally smooth nor formally étale
over `ℤ`, with `Exal ℤ (ZMod 2) (ZMod 2) ≃ₗ[ZMod 2] ZMod 2` nontrivial. -/
theorem formallyUnramified_and_not_formallySmooth_int_zmodTwo :
    _root_.Algebra.FormallyUnramified ℤ (ZMod 2) ∧
      (∀ (M : Type t) [AddCommGroup M] [Module (ZMod 2) M],
        Subsingleton (_root_.Derivation ℤ (ZMod 2) M)) ∧
      ¬ _root_.Algebra.FormallySmooth ℤ (ZMod 2) ∧
      ¬ _root_.Algebra.FormallyEtale ℤ (ZMod 2) ∧
      Nontrivial (TauCeti.Exal ℤ (ZMod 2) (ZMod 2)) :=
  ⟨inferInstance, fun _ _ _ ↦ inferInstance,
    _root_.Algebra.nontrivial_exal_and_not_formallySmooth_int_zmod_two.2,
    not_formallyEtale_int_zmodTwo, PaperLib.Exal.instNontrivialZModTwo⟩
end Algebra
end SmoothUnramifiedEtale
end PaperLib
