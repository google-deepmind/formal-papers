module

public import PaperLib.Algebra.MonoidAlgebra.SubgroupAnnihilator
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.Pullback
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Pullback

import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.MonoidAlgebra.CyclicTwo

/-!
# Fiber Products of Rings, Normal-Subgroup Pullbacks, and Central-Involution Gluing

This module develops noncommutative ring fiber-product infrastructure, normal-subgroup pullback
squares for integral group rings, and central-involution subdirect-product pullbacks and
automorphism gluing over additively torsion-free rings:

1. **Universal API, automorphism gluing, and two-sided ideal fiber products**: establishes
   `RingHom.pullbackFst_pullbackLift`, `RingHom.pullbackSnd_pullbackLift`,
   `RingHom.pullbackCongrOfCompat`, `RingHom.equivPullbackOfSurjective`,
   `RingEquiv.glueViaPullback`, `RingEquiv.eq_glueViaPullback`, and over any (possibly
   noncommutative) ring `R` and two-sided ideals `U, V: Ideal R`, `Ideal.quotientInfEquivPullback`
   and `Ideal.equivPullbackOfInfEqBot` (complementing `RingHom.pullbackLift`,
   `RingHom.pullback_hom_ext`, and `RingHom.pullbackCongr` from `TauCeti.RingTheory.Pullback`).
2. **Normal-subgroup integral group-ring pullback**: for any group `X` and finite normal subgroup
   `Y ◁ X`, proves centrality of `MonoidAlgebra.subgroupNorm R Y`, computes its square and quotient
   image, proves `Δ_ℤ(X, Y) ⊓ (Ŷ) = ⊥` and `Δ_ℤ(X, Y) ⊔ (Ŷ) = ker(ℤ[X] → (ℤ/dℤ)[X/Y])` where
   `d = Nat.card Y`, and constructs `MonoidAlgebra.normalSubgroupPullbackEquiv`.
3. **Central-involution subdirect-product pullback and automorphism gluing**: for any additively
   torsion-free ring `R` and central involution `z: R` (`Ring.IsCentralInvolution z`), embeds `R`
   injectively into `ℚ ⊗[ℤ] R` via `Ring.ratInclude R`, constructs `Ring.plusIdempotent z`,
   `Ring.minusIdempotent z`, `Ring.PlusProjRing z`, and `Ring.MinusProjRing z`, proves
   `2R ∩ R_± = 2𝔞_± ⊆ 2R_±`, constructs `Ring.commonQuotientEquiv` and
   `Ring.centralInvolutionPullbackEquiv`, and proves unique automorphism gluing
   `Ring.glueCentralInvolutionAut` with `2 * λ r = (1 + z) * r + (1 - z) * Θ r`.
4. **Concrete `[Nontrivial]` witnesses**: specializes `MonoidAlgebra.normalSubgroupPullbackEquiv`
   to `⊤: Subgroup (Multiplicative (ZMod 2))`, exhibits non-injectivity on `ℤ` when `U ⊓ V ≠ ⊥`,
   and verifies nontriviality and strictness of `2R ∩ R_+ ⊂ 2R_+` on `ℤ[C₂]`.

## Main declarations

- `RingHom.pullbackFst_pullbackLift`, `RingHom.pullbackSnd_pullbackLift`,
  `RingHom.pullbackCongrOfCompat`, `RingHom.equivPullbackOfSurjective`,
  `RingEquiv.glueViaPullback`, `RingEquiv.eq_glueViaPullback`, `Ideal.quotientMapSupLeft`,
  `Ideal.quotientMapSupRight`, `Ideal.quotientInfEquivPullback`, `Ideal.equivPullbackOfInfEqBot`.
- `MonoidAlgebra.subgroupNorm_mem_center`, `MonoidAlgebra.instIsTwoSidedSpanSubgroupNorm`,
  `MonoidAlgebra.subgroupNorm_mul_self`, `MonoidAlgebra.mapDomainRingHom_quotient_subgroupNorm`,
  `MonoidAlgebra.quotientModCardRingHom`, `MonoidAlgebra.normQuotientToModCardRingHom`,
  `MonoidAlgebra.normalSubgroupPullbackEquiv`.
- `Ring.IsCentralInvolution`, `Ring.ratInclude`, `Ring.ratInclude_injective`,
  `Ring.plusIdempotent`, `Ring.minusIdempotent`, `Ring.PlusProjRing`, `Ring.MinusProjRing`,
  `Ring.toPlusProj`, `Ring.toMinusProj`, `Ring.aPlusIdeal`, `Ring.aMinusIdeal`,
  `Ring.commonQuotientEquiv`, `Ring.centralInvolutionPullbackEquiv`, `Ring.minusProjAut`,
  `Ring.glueCentralInvolutionAut`, `Ring.eq_glueCentralInvolutionAut`.
- `MonoidAlgebra.nontrivial_normalSubgroupPullback_zmod_two`,
  `Ideal.span_two_inf_span_two_ne_bot`, `Ideal.not_injective_quotientMk_prod_span_two`,
  `MonoidAlgebra.ratInclude_two_mul_inter_range_plusProjRing_ne_two_mul_zmod_two`.

## Source correspondence

- module overview.
- `RingHom.pullback_ext`, `RingHom.pullbackFst_pullbackLift`, `RingHom.pullbackSnd_pullbackLift`,
  `RingHom.pullbackCongrOfCompat`, `RingHom.equivPullbackOfSurjective`,
  `RingEquiv.glueViaPullback`, `RingEquiv.eq_glueViaPullback`,
  `Ideal.isTwoSided_inf`, `Ideal.quotientMapSupLeft`, `Ideal.quotientMapSupRight`,
  `Ideal.quotientInfEquivPullback`, `Ideal.equivPullbackOfInfEqBot`.
- `MonoidAlgebra.subgroupNorm_mem_center`,
  `MonoidAlgebra.instIsTwoSidedSpanSubgroupNorm`, `MonoidAlgebra.subgroupNorm_mul_self`,
  `MonoidAlgebra.mapDomainRingHom_quotient_subgroupNorm`, `MonoidAlgebra.quotientModCardRingHom`,
  `MonoidAlgebra.normQuotientToModCardRingHom`,
  `MonoidAlgebra.leftSubgroupAugIdeal_inf_span_subgroupNorm_eq_bot`,
  `MonoidAlgebra.leftSubgroupAugIdeal_sup_span_subgroupNorm_eq_ker`,
  `MonoidAlgebra.normalSubgroupPullbackEquiv`.
- `Ring.IsCentralInvolution`, `Ring.ratInclude`,
  `Ring.plusIdempotent`, `Ring.minusIdempotent`, `Ring.idempotentCornerRing`,
  `Ring.toIdempotentCorner`, `Ring.PlusProjRing`, `Ring.MinusProjRing`,
  `Ring.instRingPlusProjRing`, `Ring.instRingMinusProjRing`, `Ring.toPlusProj`, `Ring.toMinusProj`,
  `Ring.aPlusIdeal`, `Ring.aMinusIdeal`.
- `Ring.ratInclude_injective`,
  `Ring.plusIdempotent_add_minusIdempotent`, `Ring.plusIdempotent_mul_self`,
  `Ring.minusIdempotent_mul_self`, `Ring.plusIdempotent_mul_minusIdempotent`,
  `Ring.minusIdempotent_mul_plusIdempotent`, `Ring.plusIdempotent_mem_center`,
  `Ring.minusIdempotent_mem_center`, `Ring.two_nsmul_plusIdempotent`,
  `Ring.two_nsmul_minusIdempotent`, `Ring.toPlusProj_surjective`, `Ring.toMinusProj_surjective`,
  `Ring.eq_of_toPlusProj_eq_of_toMinusProj_eq`,
  `Ring.ratInclude_one_add_mul_eq_two_mul_plusProjRing`,
  `Ring.ratInclude_one_sub_mul_eq_two_mul_minusProjRing`,
  `Ring.ratInclude_two_mul_inter_range_plusProjRing_eq`,
  `Ring.ratInclude_two_mul_inter_range_minusProjRing_eq`,
  `Ring.ratInclude_two_mul_inter_range_plusProjRing_subset`,
  `Ring.ratInclude_two_mul_inter_range_minusProjRing_subset`,
  `Ring.two_mul_mem_aPlusIdeal`, `Ring.two_mul_mem_aMinusIdeal`, `Ring.commonQuotientEquiv`,
  `Ring.minusQuotientToPlusQuotient`, `Ring.centralInvolutionPullbackEquiv`, `Ring.minusProjAut`,
  `Ring.glueCentralInvolutionAut`, `Ring.two_mul_glueCentralInvolutionAut`,
  `Ring.eq_glueCentralInvolutionAut`.
- `MonoidAlgebra.card_top_multiplicative_zmod_two`,
  `MonoidAlgebra.nontrivial_modCard_top_zmod_two`,
  `MonoidAlgebra.nontrivial_normalSubgroupPullback_zmod_two`,
  `Ideal.span_two_inf_span_two_ne_bot`, `Ideal.not_injective_quotientMk_prod_span_two`,
  `MonoidAlgebra.isCentralInvolution_single`, `MonoidAlgebra.nontrivial_plusProjRing_zmod_two`,
  `MonoidAlgebra.nontrivial_minusProjRing_zmod_two`,
  `MonoidAlgebra.ratInclude_two_mul_inter_range_plusProjRing_ne_two_mul_zmod_two`.

## Formalization Notes

None.

## References

* Brecht F. Verbeken, *Cyclic-by-abelian counterexamples to the second and third Zassenhaus
  conjectures*, arXiv:2608.03254 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

/-! ### 1. Universal Pullback API, Automorphism Gluing, and Two-Sided Ideal Fiber Products -/

namespace RingHom
section PullbackUniversal
variable {A R₁ R₂ T : Type*} [NonAssocSemiring A] [Ring R₁] [Ring R₂] [Semiring T]

/-- Elements of `f.pullback g` are equal when their `pullbackFst` and `pullbackSnd` images agree. -/
theorem pullback_ext {f : R₁ →+* T} {g : R₂ →+* T} {x y : f.pullback g}
    (h₁ : f.pullbackFst g x = f.pullbackFst g y)
    (h₂ : f.pullbackSnd g x = f.pullbackSnd g y) : x = y := Subtype.ext (Prod.ext h₁ h₂)

@[simp, grind =] theorem pullbackFst_pullbackLift (f : R₁ →+* T) (g : R₂ →+* T)
    (h₁ : A →+* R₁) (h₂ : A →+* R₂) (hcomm : f.comp h₁ = g.comp h₂) (a : A) :
    f.pullbackFst g (f.pullbackLift g h₁ h₂ hcomm a) = h₁ a :=
  DFunLike.congr_fun (f.pullbackFst_comp_pullbackLift h₁ h₂ hcomm) a

@[simp, grind =] theorem pullbackSnd_pullbackLift (f : R₁ →+* T) (g : R₂ →+* T)
    (h₁ : A →+* R₁) (h₂ : A →+* R₂) (hcomm : f.comp h₁ = g.comp h₂) (a : A) :
    f.pullbackSnd g (f.pullbackLift g h₁ h₂ hcomm a) = h₂ a :=
  DFunLike.congr_fun (f.pullbackSnd_comp_pullbackLift h₁ h₂ hcomm) a

/-- Ring automorphism of `f.pullback g` induced by compatible `α₁ : R₁ ≃+* R₁` and `α₂ : R₂ ≃+* R₂`.
-/
def pullbackCongrOfCompat (f : R₁ →+* T) (g : R₂ →+* T) (α₁ : R₁ ≃+* R₁) (α₂ : R₂ ≃+* R₂)
    (hfwd : ∀ x y, f x = g y → f (α₁ x) = g (α₂ y))
    (hinv : ∀ x y, f x = g y → f (α₁.symm x) = g (α₂.symm y)) : f.pullback g ≃+* f.pullback g :=
  RingEquiv.ofRingHom
    (f.pullbackLift g (α₁.toRingHom.comp (f.pullbackFst g))
      (α₂.toRingHom.comp (f.pullbackSnd g)) (RingHom.ext fun p ↦ hfwd p.val.1 p.val.2 p.property))
    (f.pullbackLift g (α₁.symm.toRingHom.comp (f.pullbackFst g))
      (α₂.symm.toRingHom.comp (f.pullbackSnd g))
          (RingHom.ext fun p ↦ hinv p.val.1 p.val.2 p.property))
    (RingHom.ext fun _ ↦ pullback_ext (by simp) (by simp))
    (RingHom.ext fun _ ↦ pullback_ext (by simp) (by simp))

theorem pullbackCongrOfCompat_def (f : R₁ →+* T) (g : R₂ →+* T) (α₁ : R₁ ≃+* R₁) (α₂ : R₂ ≃+* R₂)
    (hfwd : ∀ x y, f x = g y → f (α₁ x) = g (α₂ y))
    (hinv : ∀ x y, f x = g y → f (α₁.symm x) = g (α₂.symm y)) (p : f.pullback g) :
    (f.pullbackCongrOfCompat g α₁ α₂ hfwd hinv p : R₁ × R₂) =
      (α₁ (f.pullbackFst g p), α₂ (f.pullbackSnd g p)) := by
  simp [pullbackCongrOfCompat]

@[simp, grind =] theorem pullbackFst_pullbackCongrOfCompat (f : R₁ →+* T) (g : R₂ →+* T)
    (α₁ : R₁ ≃+* R₁) (α₂ : R₂ ≃+* R₂) (hfwd : ∀ x y, f x = g y → f (α₁ x) = g (α₂ y))
    (hinv : ∀ x y, f x = g y → f (α₁.symm x) = g (α₂.symm y)) (p : f.pullback g) :
    f.pullbackFst g (f.pullbackCongrOfCompat g α₁ α₂ hfwd hinv p) = α₁ (f.pullbackFst g p) := by
  simp [pullbackCongrOfCompat]

@[simp, grind =] theorem pullbackSnd_pullbackCongrOfCompat (f : R₁ →+* T) (g : R₂ →+* T)
    (α₁ : R₁ ≃+* R₁) (α₂ : R₂ ≃+* R₂) (hfwd : ∀ x y, f x = g y → f (α₁ x) = g (α₂ y))
    (hinv : ∀ x y, f x = g y → f (α₁.symm x) = g (α₂.symm y)) (p : f.pullback g) :
    f.pullbackSnd g (f.pullbackCongrOfCompat g α₁ α₂ hfwd hinv p) = α₂ (f.pullbackSnd g p) := by
  simp [pullbackCongrOfCompat]
end PullbackUniversal

section PullbackSurjective
variable {R R₁ R₂ T : Type*} [Ring R] [Ring R₁] [Ring R₂] [Ring T]

/-- **Surjective-leg fiber-product criterion**: if `π₁ : R →+* R₁` and `π₂ : R →+* R₂` are
surjective with `f.comp π₁ = g.comp π₂`, `ker π₁ ⊓ ker π₂ = ⊥`, and
`ker (f.comp π₁) ≤ ker π₁ ⊔ ker π₂`, then `f.pullbackLift g π₁ π₂` is a ring isomorphism. -/
noncomputable def equivPullbackOfSurjective (f : R₁ →+* T) (g : R₂ →+* T)
    (π₁ : R →+* R₁) (π₂ : R →+* R₂) (hπ₁ : Function.Surjective π₁) (hπ₂ : Function.Surjective π₂)
    (hcomm : f.comp π₁ = g.comp π₂) (hinf : RingHom.ker π₁ ⊓ RingHom.ker π₂ = ⊥)
    (hsup : RingHom.ker (f.comp π₁) ≤ RingHom.ker π₁ ⊔ RingHom.ker π₂) : R ≃+* f.pullback g :=
  RingEquiv.ofBijective (f.pullbackLift g π₁ π₂ hcomm)
    ⟨fun r s hrs ↦ by
      have h1 : π₁ r = π₁ s := by simpa using congrArg (f.pullbackFst g) hrs
      have h2 : π₂ r = π₂ s := by simpa using congrArg (f.pullbackSnd g) hrs
      have hsub : r - s ∈ RingHom.ker π₁ ⊓ RingHom.ker π₂ :=
        ⟨RingHom.mem_ker.mpr (by rw [map_sub, h1, sub_self]),
          RingHom.mem_ker.mpr (by rw [map_sub, h2, sub_self])⟩
      rw [hinf, Submodule.mem_bot] at hsub; exact sub_eq_zero.mp hsub,
    fun p ↦ by
      obtain ⟨a, ha⟩ := hπ₁ p.val.1; obtain ⟨b, hb⟩ := hπ₂ p.val.2
      have hp : f p.val.1 = g p.val.2 := p.property
      have hab : a - b ∈ RingHom.ker (f.comp π₁) := by
        rw [RingHom.mem_ker, map_sub, RingHom.comp_apply, ha, hcomm, RingHom.comp_apply, hb, hp,
          sub_self]
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hsup hab)
      have hau : a - u = b + v := by
        calc a - u = b + (a - b) - u := by abel
          _ = b + (u + v) - u := by rw [← huv]
          _ = b + v := by abel
      exact ⟨a - u, pullback_ext
        (by rw [pullbackFst_pullbackLift, map_sub, RingHom.mem_ker.mp hu, sub_zero, ha]; rfl)
        (by rw [pullbackSnd_pullbackLift, hau, map_add, RingHom.mem_ker.mp hv, add_zero, hb]; rfl)⟩⟩

@[simp, grind =] theorem pullbackFst_equivPullbackOfSurjective (f : R₁ →+* T) (g : R₂ →+* T)
    (π₁ : R →+* R₁) (π₂ : R →+* R₂) (hπ₁ : Function.Surjective π₁) (hπ₂ : Function.Surjective π₂)
    (hcomm : f.comp π₁ = g.comp π₂) (hinf : RingHom.ker π₁ ⊓ RingHom.ker π₂ = ⊥)
    (hsup : RingHom.ker (f.comp π₁) ≤ RingHom.ker π₁ ⊔ RingHom.ker π₂) (r : R) :
    f.pullbackFst g (equivPullbackOfSurjective f g π₁ π₂ hπ₁ hπ₂ hcomm hinf hsup r) = π₁ r :=
  f.pullbackFst_pullbackLift g π₁ π₂ hcomm r

@[simp, grind =] theorem pullbackSnd_equivPullbackOfSurjective (f : R₁ →+* T) (g : R₂ →+* T)
    (π₁ : R →+* R₁) (π₂ : R →+* R₂) (hπ₁ : Function.Surjective π₁) (hπ₂ : Function.Surjective π₂)
    (hcomm : f.comp π₁ = g.comp π₂) (hinf : RingHom.ker π₁ ⊓ RingHom.ker π₂ = ⊥)
    (hsup : RingHom.ker (f.comp π₁) ≤ RingHom.ker π₁ ⊔ RingHom.ker π₂) (r : R) :
    f.pullbackSnd g (equivPullbackOfSurjective f g π₁ π₂ hπ₁ hπ₂ hcomm hinf hsup r) = π₂ r :=
  f.pullbackSnd_pullbackLift g π₁ π₂ hcomm r
end PullbackSurjective
end RingHom

namespace RingEquiv
variable {A R₁ R₂ T : Type*} [Semiring A] [Ring R₁] [Ring R₂] [Semiring T]

/-- Glues compatible automorphisms `(α₁, α₂)` of `(R₁, R₂)` across `e : A ≃+* f.pullback g`. -/
def glueViaPullback {f : R₁ →+* T} {g : R₂ →+* T} (e : A ≃+* f.pullback g)
    (α₁ : R₁ ≃+* R₁) (α₂ : R₂ ≃+* R₂)
    (hfwd : ∀ x y, f x = g y → f (α₁ x) = g (α₂ y))
    (hinv : ∀ x y, f x = g y → f (α₁.symm x) = g (α₂.symm y)) : A ≃+* A :=
  e.trans ((f.pullbackCongrOfCompat g α₁ α₂ hfwd hinv).trans e.symm)

theorem glueViaPullback_def {f : R₁ →+* T} {g : R₂ →+* T} (e : A ≃+* f.pullback g)
    (α₁ : R₁ ≃+* R₁) (α₂ : R₂ ≃+* R₂)
    (hfwd : ∀ x y, f x = g y → f (α₁ x) = g (α₂ y))
    (hinv : ∀ x y, f x = g y → f (α₁.symm x) = g (α₂.symm y)) :
    e.glueViaPullback α₁ α₂ hfwd hinv =
      e.trans ((f.pullbackCongrOfCompat g α₁ α₂ hfwd hinv).trans e.symm) := by rfl

@[simp, grind =] theorem pullbackFst_glueViaPullback {f : R₁ →+* T} {g : R₂ →+* T}
    (e : A ≃+* f.pullback g) (α₁ : R₁ ≃+* R₁) (α₂ : R₂ ≃+* R₂)
    (hfwd : ∀ x y, f x = g y → f (α₁ x) = g (α₂ y))
    (hinv : ∀ x y, f x = g y → f (α₁.symm x) = g (α₂.symm y)) (a : A) :
    f.pullbackFst g (e (e.glueViaPullback α₁ α₂ hfwd hinv a)) = α₁ (f.pullbackFst g (e a)) := by
  change f.pullbackFst g (e (e.symm (f.pullbackCongrOfCompat g α₁ α₂ hfwd hinv (e a)))) = _
  rw [e.apply_symm_apply, RingHom.pullbackFst_pullbackCongrOfCompat]

@[simp, grind =] theorem pullbackSnd_glueViaPullback {f : R₁ →+* T} {g : R₂ →+* T}
    (e : A ≃+* f.pullback g) (α₁ : R₁ ≃+* R₁) (α₂ : R₂ ≃+* R₂)
    (hfwd : ∀ x y, f x = g y → f (α₁ x) = g (α₂ y))
    (hinv : ∀ x y, f x = g y → f (α₁.symm x) = g (α₂.symm y)) (a : A) :
    f.pullbackSnd g (e (e.glueViaPullback α₁ α₂ hfwd hinv a)) = α₂ (f.pullbackSnd g (e a)) := by
  change f.pullbackSnd g (e (e.symm (f.pullbackCongrOfCompat g α₁ α₂ hfwd hinv (e a)))) = _
  rw [e.apply_symm_apply, RingHom.pullbackSnd_pullbackCongrOfCompat]

/-- **Uniqueness of pullback-glued automorphisms**: any `α' : A ≃+* A` intertwining with `α₁` and
`α₂` along both pullback projections equals `e.glueViaPullback α₁ α₂ hfwd hinv`. -/
theorem eq_glueViaPullback {f : R₁ →+* T} {g : R₂ →+* T} (e : A ≃+* f.pullback g)
    (α₁ : R₁ ≃+* R₁) (α₂ : R₂ ≃+* R₂)
    (hfwd : ∀ x y, f x = g y → f (α₁ x) = g (α₂ y))
    (hinv : ∀ x y, f x = g y → f (α₁.symm x) = g (α₂.symm y)) {α' : A ≃+* A}
    (h₁ : ∀ a : A, f.pullbackFst g (e (α' a)) = α₁ (f.pullbackFst g (e a)))
    (h₂ : ∀ a : A, f.pullbackSnd g (e (α' a)) = α₂ (f.pullbackSnd g (e a))) :
    α' = e.glueViaPullback α₁ α₂ hfwd hinv := by
  ext a; exact e.injective <| RingHom.pullback_ext
    ((h₁ a).trans (pullbackFst_glueViaPullback e α₁ α₂ hfwd hinv a).symm)
    ((h₂ a).trans (pullbackSnd_glueViaPullback e α₁ α₂ hfwd hinv a).symm)
end RingEquiv

namespace Ideal

/-- Binary intersection of two-sided ideals in any semiring is two-sided. -/
theorem isTwoSided_inf {R : Type*} [Semiring R] (U V : Ideal R)
    [U.IsTwoSided] [V.IsTwoSided] : (U ⊓ V).IsTwoSided where
  mul_mem_of_left b hx := ⟨U.mul_mem_right b hx.1, V.mul_mem_right b hx.2⟩

namespace TwoSidedPullbackScope
/-- Scoped two-sided ideal instance for binary intersections `U ⊓ V`. -/
scoped instance (priority := low) instIsTwoSidedInf
    {R : Type*} [Semiring R] (U V : Ideal R) [U.IsTwoSided] [V.IsTwoSided] :
    (U ⊓ V).IsTwoSided := isTwoSided_inf U V
end TwoSidedPullbackScope

section TwoSidedPullback
variable {R : Type*} [Ring R] (U V : Ideal R) [U.IsTwoSided] [V.IsTwoSided]

private lemma ker_quotient_mk (I : Ideal R) [I.IsTwoSided] :
    RingHom.ker (Ideal.Quotient.mk I) = I := Ideal.ext fun _ ↦ Ideal.Quotient.eq_zero_iff_mem

/-- Canonical quotient ring homomorphism `(R ⧸ U) →+* (R ⧸ (U ⊔ V))` for two-sided ideals `U, V`. -/
def quotientMapSupLeft : (R ⧸ U) →+* (R ⧸ (U ⊔ V)) :=
  Ideal.Quotient.factor (le_sup_left : U ≤ U ⊔ V)

theorem quotientMapSupLeft_def :
    quotientMapSupLeft U V = Ideal.Quotient.factor (le_sup_left : U ≤ U ⊔ V) := by rfl

@[simp, grind =] theorem quotientMapSupLeft_mk (r : R) :
    quotientMapSupLeft U V (Ideal.Quotient.mk U r) = Ideal.Quotient.mk (U ⊔ V) r := by rfl

/-- Canonical quotient ring homomorphism `(R ⧸ V) →+* (R ⧸ (U ⊔ V))` for two-sided ideals `U, V`. -/
def quotientMapSupRight : (R ⧸ V) →+* (R ⧸ (U ⊔ V)) :=
  Ideal.Quotient.factor (le_sup_right : V ≤ U ⊔ V)

theorem quotientMapSupRight_def :
    quotientMapSupRight U V = Ideal.Quotient.factor (le_sup_right : V ≤ U ⊔ V) := by rfl

@[simp, grind =] theorem quotientMapSupRight_mk (r : R) :
    quotientMapSupRight U V (Ideal.Quotient.mk V r) = Ideal.Quotient.mk (U ⊔ V) r := by rfl

variable {U V} in
/-- **Subdirect two-sided ideal pullback isomorphism**: when `U ⊓ V = ⊥` for two-sided ideals
`U, V : Ideal R` of any ring `R`, `R ≃+* (R ⧸ U) ×_{R ⧸ (U ⊔ V)} (R ⧸ V)`. -/
noncomputable def equivPullbackOfInfEqBot (hinf : U ⊓ V = ⊥) :
    R ≃+* (quotientMapSupLeft U V).pullback (quotientMapSupRight U V) :=
  RingHom.equivPullbackOfSurjective (quotientMapSupLeft U V) (quotientMapSupRight U V)
    (Ideal.Quotient.mk U) (Ideal.Quotient.mk V)
    Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective (RingHom.ext fun _ ↦ rfl)
    (by rw [ker_quotient_mk, ker_quotient_mk, hinf])
    (fun r hr ↦ by
      rw [RingHom.mem_ker, RingHom.comp_apply, quotientMapSupLeft_mk,
        Ideal.Quotient.eq_zero_iff_mem] at hr
      rwa [ker_quotient_mk, ker_quotient_mk])

variable {U V} in
@[simp, grind =] theorem pullbackFst_equivPullbackOfInfEqBot (hinf : U ⊓ V = ⊥) (r : R) :
    (quotientMapSupLeft U V).pullbackFst (quotientMapSupRight U V)
      (equivPullbackOfInfEqBot hinf r) = Ideal.Quotient.mk U r := by
  simp [equivPullbackOfInfEqBot]

variable {U V} in
@[simp, grind =] theorem pullbackSnd_equivPullbackOfInfEqBot (hinf : U ⊓ V = ⊥) (r : R) :
    (quotientMapSupLeft U V).pullbackSnd (quotientMapSupRight U V)
      (equivPullbackOfInfEqBot hinf r) = Ideal.Quotient.mk V r := by
  simp [equivPullbackOfInfEqBot]

/-- **Noncommutative two-sided ideal quotient fiber-product isomorphism**: for any unital
associative ring `R` and two-sided ideals `U, V : Ideal R`, `(R ⧸ (U ⊓ V))` is canonically
isomorphic to `(R ⧸ U) ×_{R ⧸ (U ⊔ V)} (R ⧸ V)`. -/
noncomputable def quotientInfEquivPullback [(U ⊓ V).IsTwoSided] :
    (R ⧸ (U ⊓ V)) ≃+* (quotientMapSupLeft U V).pullback (quotientMapSupRight U V) := by
  let π₁ : R ⧸ (U ⊓ V) →+* R ⧸ U := Ideal.Quotient.factor (inf_le_left : U ⊓ V ≤ U)
  let π₂ : R ⧸ (U ⊓ V) →+* R ⧸ V := Ideal.Quotient.factor (inf_le_right : U ⊓ V ≤ V)
  refine RingHom.equivPullbackOfSurjective (quotientMapSupLeft U V) (quotientMapSupRight U V)
    π₁ π₂ (Ideal.Quotient.factor_surjective _) (Ideal.Quotient.factor_surjective _)
    (Ideal.Quotient.ringHom_ext <| RingHom.ext fun _ ↦ rfl) ?_ ?_
  · rw [eq_bot_iff]; intro q hq; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hq
    exact (Submodule.mem_bot _).mpr <| Ideal.Quotient.eq_zero_iff_mem.mpr
      ⟨Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp h1),
        Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp h2)⟩
  · intro q hq; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hr : r ∈ U ⊔ V := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hq)
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hr
    rw [map_add]
    exact Submodule.add_mem_sup
      (RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hu))
      (RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hv))

@[simp, grind =] theorem pullbackFst_quotientInfEquivPullback_mk [(U ⊓ V).IsTwoSided] (r : R) :
    (quotientMapSupLeft U V).pullbackFst (quotientMapSupRight U V)
      (quotientInfEquivPullback U V (Ideal.Quotient.mk (U ⊓ V) r)) =
      Ideal.Quotient.mk U r := by
  simp [quotientInfEquivPullback]

@[simp, grind =] theorem pullbackSnd_quotientInfEquivPullback_mk [(U ⊓ V).IsTwoSided] (r : R) :
    (quotientMapSupLeft U V).pullbackSnd (quotientMapSupRight U V)
      (quotientInfEquivPullback U V (Ideal.Quotient.mk (U ⊓ V) r)) =
      Ideal.Quotient.mk V r := by
  simp [quotientInfEquivPullback]
end TwoSidedPullback
end Ideal

/-! ### 2. Normal-Subgroup Integral Group-Ring Pullback -/

namespace MonoidAlgebra
section NormalSubgroupNorm
variable (R : Type*) [Semiring R] {X : Type*} [Group X]

/-- For finite normal `Y ◁ X`, `subgroupNorm R Y ∈ Set.center (MonoidAlgebra R X)`. -/
theorem subgroupNorm_mem_center (Y : Subgroup X) [hN : Y.Normal] [Fintype Y] :
    subgroupNorm R Y ∈ Set.center (MonoidAlgebra R X) := by
  rw [_root_.Semigroup.mem_center_iff]; intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx₁ hx₂ => rw [add_mul, mul_add, hx₁, hx₂]
  | single g r =>
    rw [subgroupNorm_def, Finset.mul_sum, Finset.sum_mul]
    let e : Y ≃ Y :=
      { toFun := fun y ↦ ⟨g * y.val * g⁻¹, hN.conj_mem y.val y.property g⟩
        invFun := fun y ↦ ⟨g⁻¹ * y.val * g, hN.conj_mem' y.val y.property g⟩
        left_inv := fun _ ↦ Subtype.ext (by group)
        right_inv := fun _ ↦ Subtype.ext (by group) }
    refine (Fintype.sum_equiv e.symm _ _ fun y ↦ ?_).symm
    simp only [e, Equiv.coe_fn_symm_mk, single_mul_single, one_mul, mul_one]; congr 1; group

/-- For finite normal `Y ◁ X`, `Ideal.span {subgroupNorm R Y}` is two-sided over any semiring `R`.
-/
instance instIsTwoSidedSpanSubgroupNorm (Y : Subgroup X) [Y.Normal] [Fintype Y] :
    (Ideal.span {subgroupNorm R Y}).IsTwoSided :=
  Ideal.isTwoSided_span_of_subset_center
    (Set.singleton_subset_iff.mpr (subgroupNorm_mem_center R Y))

/-- For any finite subgroup `Y ≤ X`, `subgroupNorm R Y * subgroupNorm R Y = |Y| • subgroupNorm R Y`.
-/
theorem subgroupNorm_mul_self (Y : Subgroup X) [Fintype Y] :
    subgroupNorm R Y * subgroupNorm R Y = Nat.card Y • subgroupNorm R Y := by
  calc subgroupNorm R Y * subgroupNorm R Y
    _ = ∑ y : Y, (single (y : X) (1 : R) * subgroupNorm R Y) := by
        rw [subgroupNorm_def, Finset.sum_mul]
    _ = ∑ _ : Y, subgroupNorm R Y :=
        Finset.sum_congr rfl fun y _ ↦ single_mul_subgroupNorm y.property
    _ = Nat.card Y • subgroupNorm R Y := by
        rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- Under `QuotientGroup.mk : X → X ⧸ Y` for finite normal `Y ◁ X`, `subgroupNorm R Y` maps to
`(Nat.card Y : MonoidAlgebra R (X ⧸ Y))`. -/
@[simp] theorem mapDomain_quotientMk_subgroupNorm (Y : Subgroup X) [Y.Normal] [Fintype Y] :
    mapDomain (QuotientGroup.mk : X → X ⧸ Y) (subgroupNorm R Y) =
      (Nat.card Y : MonoidAlgebra R (X ⧸ Y)) := by
  change mapDomainRingHom R (QuotientGroup.mk' Y) (subgroupNorm R Y) =
    (Nat.card Y : MonoidAlgebra R (X ⧸ Y))
  rw [subgroupNorm_def, map_sum]
  have hterm : ∀ y : Y,
      mapDomainRingHom R (QuotientGroup.mk' Y) (single (y : X) (1 : R)) = 1 := fun y ↦ by
    rw [mapDomainRingHom_apply, mapDomain_single, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff (y : X)).mpr y.property, one_def]
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, nsmul_one]

/-- Under `mapDomainRingHom R (QuotientGroup.mk' Y)` for finite normal `Y ◁ X`, `subgroupNorm R Y`
maps to `(Nat.card Y : MonoidAlgebra R (X ⧸ Y))`. -/
@[grind =] theorem mapDomainRingHom_quotient_subgroupNorm (Y : Subgroup X) [Y.Normal]
    [Fintype Y] :
    mapDomainRingHom R (QuotientGroup.mk' Y) (subgroupNorm R Y) =
      (Nat.card Y : MonoidAlgebra R (X ⧸ Y)) :=
  mapDomain_quotientMk_subgroupNorm R Y
end NormalSubgroupNorm

section NormalSubgroupPullback
variable {X : Type*} [Group X]

/-- Coefficient reduction homomorphism `ℤ[X ⧸ Y] →+* (ℤ / |Y|ℤ)[X ⧸ Y]` modulo `Nat.card Y`. -/
noncomputable def quotientModCardRingHom (Y : Subgroup X) [Y.Normal] :
    MonoidAlgebra ℤ (X ⧸ Y) →+* MonoidAlgebra (ZMod (Nat.card Y)) (X ⧸ Y) :=
  mapRingHom (X ⧸ Y) (Int.castRingHom (ZMod (Nat.card Y)))

theorem quotientModCardRingHom_def (Y : Subgroup X) [Y.Normal] :
    quotientModCardRingHom Y = mapRingHom (X ⧸ Y) (Int.castRingHom (ZMod (Nat.card Y))) := by rfl

@[simp, grind =] theorem quotientModCardRingHom_single (Y : Subgroup X) [Y.Normal]
    (q : X ⧸ Y) (n : ℤ) :
    quotientModCardRingHom Y (single q n) = single q (n : ZMod (Nat.card Y)) := by
  simp [quotientModCardRingHom_def]

@[simp, grind =] theorem coeff_quotientModCardRingHom (Y : Subgroup X) [Y.Normal]
    (z : MonoidAlgebra ℤ (X ⧸ Y)) (q : X ⧸ Y) :
    (quotientModCardRingHom Y z).coeff q = (z.coeff q : ZMod (Nat.card Y)) := by
  rw [quotientModCardRingHom_def, coeff_mapRingHom, Int.coe_castRingHom]

private lemma quotientModCardRingHom_natCast_card (Y : Subgroup X) [Y.Normal] :
    quotientModCardRingHom Y (Nat.card Y : MonoidAlgebra ℤ (X ⧸ Y)) = 0 := by
  rw [← nsmul_one, map_nsmul, map_one, one_def, smul_single, nsmul_eq_mul, mul_one,
    ZMod.natCast_self, single_zero]

/-- Canonical homomorphism `(ℤ[X] ⧸ (subgroupNorm ℤ Y)) →+* (ℤ / |Y|ℤ)[X ⧸ Y]` induced by the
quotient group projection `X →* X ⧸ Y` followed by reduction modulo `Nat.card Y`. -/
noncomputable def normQuotientToModCardRingHom (Y : Subgroup X) [Y.Normal] [Fintype Y] :
    (MonoidAlgebra ℤ X ⧸ Ideal.span {subgroupNorm ℤ Y}) →+*
      MonoidAlgebra (ZMod (Nat.card Y)) (X ⧸ Y) :=
  Ideal.Quotient.lift (Ideal.span {subgroupNorm ℤ Y})
    ((quotientModCardRingHom Y).comp (mapDomainRingHom ℤ (QuotientGroup.mk' Y))) fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [RingHom.comp_apply, map_mul, mapDomainRingHom_quotient_subgroupNorm, map_mul,
        quotientModCardRingHom_natCast_card, mul_zero]

theorem normQuotientToModCardRingHom_def (Y : Subgroup X) [Y.Normal] [Fintype Y]
    (a : MonoidAlgebra ℤ X) :
    normQuotientToModCardRingHom Y (Ideal.Quotient.mk (Ideal.span {subgroupNorm ℤ Y}) a) =
      quotientModCardRingHom Y (mapDomainRingHom ℤ (QuotientGroup.mk' Y) a) := by rfl

@[simp, grind =] theorem normQuotientToModCardRingHom_mk (Y : Subgroup X) [Y.Normal] [Fintype Y]
    (a : MonoidAlgebra ℤ X) :
    normQuotientToModCardRingHom Y (Ideal.Quotient.mk (Ideal.span {subgroupNorm ℤ Y}) a) =
      quotientModCardRingHom Y (mapDomainRingHom ℤ (QuotientGroup.mk' Y) a) := by rfl

private lemma mapDomainRingHom_quotient_surjective (Y : Subgroup X) [Y.Normal] :
    Function.Surjective (mapDomainRingHom ℤ (QuotientGroup.mk' Y)) := by
  intro z; induction z using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ ha hb => obtain ⟨x₁, rfl⟩ := ha; obtain ⟨x₂, rfl⟩ := hb; exact ⟨x₁ + x₂, map_add ..⟩
  | single q n =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Y q
    exact ⟨single g n, by rw [mapDomainRingHom_apply, mapDomain_single]⟩

/-- For a finite normal subgroup `Y ◁ X`, `leftSubgroupAugIdeal ℤ Y` and
`Ideal.span {subgroupNorm ℤ Y}` have trivial intersection (`⊥`) in `MonoidAlgebra ℤ X`. -/
theorem leftSubgroupAugIdeal_inf_span_subgroupNorm_eq_bot (Y : Subgroup X) [Y.Normal] [Fintype Y] :
    leftSubgroupAugIdeal ℤ Y ⊓ Ideal.span {subgroupNorm ℤ Y} = ⊥ := by
  rw [eq_bot_iff]; intro a ha; obtain ⟨haU, haV⟩ := Submodule.mem_inf.mp ha
  rw [Submodule.mem_bot]; obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp haV
  rw [leftSubgroupAugIdeal_eq_ker_quotient, RingHom.mem_ker, map_mul,
    mapDomainRingHom_quotient_subgroupNorm, ← nsmul_one, mul_smul_comm, mul_one] at haU
  have hb_ker : b ∈ leftSubgroupAugIdeal ℤ Y := by
    rw [leftSubgroupAugIdeal_eq_ker_quotient, RingHom.mem_ker]
    exact ((AddCommute.all _ 0).nsmul_right_inj (Nat.card_pos (α := Y)).ne').mp
      (haU.trans (nsmul_zero _).symm)
  rw [← leftAnnihilatorIdeal_singleton_subgroupNorm] at hb_ker
  exact mem_leftAnnihilatorIdeal_iff.mp hb_ker (subgroupNorm ℤ Y) (Set.mem_singleton _)

/-- For a finite normal subgroup `Y ◁ X`, `leftSubgroupAugIdeal ℤ Y ⊔ Ideal.span {subgroupNorm ℤ Y}`
is the kernel of `(quotientModCardRingHom Y).comp (mapDomainRingHom ℤ (QuotientGroup.mk' Y))`. -/
theorem leftSubgroupAugIdeal_sup_span_subgroupNorm_eq_ker (Y : Subgroup X) [Y.Normal] [Fintype Y] :
    leftSubgroupAugIdeal ℤ Y ⊔ Ideal.span {subgroupNorm ℤ Y} =
      RingHom.ker ((quotientModCardRingHom Y).comp (mapDomainRingHom ℤ (QuotientGroup.mk' Y))) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [leftSubgroupAugIdeal_eq_ker_quotient]
      intro a ha; rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp ha, map_zero]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply,
        mapDomainRingHom_quotient_subgroupNorm, quotientModCardRingHom_natCast_card]
  · intro x hx; rw [RingHom.mem_ker, RingHom.comp_apply] at hx
    set z := mapDomainRingHom ℤ (QuotientGroup.mk' Y) x
    set d : ℤ := (Nat.card Y : ℤ)
    let w : MonoidAlgebra ℤ (X ⧸ Y) :=
      ofCoeff (z.coeff.mapRange (fun n : ℤ ↦ n / d) (Int.zero_ediv d))
    have hz_eq : z = d • w := by
      ext q
      have hmod : (z.coeff q : ZMod (Nat.card Y)) = 0 := by
        simpa [z] using congrArg (fun m ↦ m.coeff q) hx
      exact (Int.mul_ediv_cancel'
        ((ZMod.intCast_zmod_eq_zero_iff_dvd (z.coeff q) (Nat.card Y)).mp hmod)).symm
    obtain ⟨b, hb⟩ := mapDomainRingHom_quotient_surjective Y w
    have hdiff : x - b * subgroupNorm ℤ Y ∈ leftSubgroupAugIdeal ℤ Y := by
      rw [leftSubgroupAugIdeal_eq_ker_quotient, RingHom.mem_ker, map_sub, map_mul, hb,
        mapDomainRingHom_quotient_subgroupNorm, ← nsmul_one, mul_smul_comm, mul_one,
        ← natCast_zsmul, ← hz_eq, sub_self]
    have hnorm : b * subgroupNorm ℤ Y ∈ Ideal.span {subgroupNorm ℤ Y} :=
      Ideal.mem_span_singleton'.mpr ⟨b, rfl⟩
    have hsum := Submodule.add_mem_sup hdiff hnorm
    rwa [sub_add_cancel] at hsum

/-- **Normal-subgroup integral group-ring pullback isomorphism**: for any group `X` and finite
normal subgroup `Y ◁ X` of cardinality `d = Nat.card Y`, `MonoidAlgebra ℤ X` is canonically
isomorphic to `ℤ[X ⧸ Y] ×_{(ℤ / dℤ)[X ⧸ Y]} (ℤ[X] ⧸ (subgroupNorm ℤ Y))`. -/
noncomputable def normalSubgroupPullbackEquiv (Y : Subgroup X) [Y.Normal] [Fintype Y] :
    MonoidAlgebra ℤ X ≃+*
      (quotientModCardRingHom Y).pullback (normQuotientToModCardRingHom Y) := by
  have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {subgroupNorm ℤ Y})) =
      Ideal.span {subgroupNorm ℤ Y} := Ideal.ext fun _ ↦ Ideal.Quotient.eq_zero_iff_mem
  exact RingHom.equivPullbackOfSurjective (quotientModCardRingHom Y)
    (normQuotientToModCardRingHom Y) (mapDomainRingHom ℤ (QuotientGroup.mk' Y))
    (Ideal.Quotient.mk (Ideal.span {subgroupNorm ℤ Y}))
    (mapDomainRingHom_quotient_surjective Y) Ideal.Quotient.mk_surjective (RingHom.ext fun _ ↦ rfl)
    (by rw [← leftSubgroupAugIdeal_eq_ker_quotient, hker,
          leftSubgroupAugIdeal_inf_span_subgroupNorm_eq_bot])
    (by rw [← leftSubgroupAugIdeal_eq_ker_quotient, hker,
          leftSubgroupAugIdeal_sup_span_subgroupNorm_eq_ker])

@[simp, grind =] theorem pullbackFst_normalSubgroupPullbackEquiv (Y : Subgroup X) [Y.Normal]
    [Fintype Y] (a : MonoidAlgebra ℤ X) :
    (quotientModCardRingHom Y).pullbackFst (normQuotientToModCardRingHom Y)
      (normalSubgroupPullbackEquiv Y a) = mapDomainRingHom ℤ (QuotientGroup.mk' Y) a := by
  simp [normalSubgroupPullbackEquiv]

@[simp, grind =] theorem pullbackSnd_normalSubgroupPullbackEquiv (Y : Subgroup X) [Y.Normal]
    [Fintype Y] (a : MonoidAlgebra ℤ X) :
    (quotientModCardRingHom Y).pullbackSnd (normQuotientToModCardRingHom Y)
      (normalSubgroupPullbackEquiv Y a) =
      Ideal.Quotient.mk (Ideal.span {subgroupNorm ℤ Y}) a := by
  simp [normalSubgroupPullbackEquiv]
end NormalSubgroupPullback
end MonoidAlgebra

/-! ### 3. Central-Involution Subdirect-Product Pullback and Automorphism Gluing -/

namespace Ring
section CentralInvolutionClass

/-- A **central involution** in a monoid `R` is an element `z ∈ Set.center R` with `z ^ 2 = 1`. -/
class IsCentralInvolution {R : Type*} [Monoid R] (z : R) : Prop where
  /-- Centrality `z ∈ Set.center R`. -/
  mem_center : z ∈ Set.center R
  /-- Involutive square `z ^ 2 = 1`. -/
  sq_eq_one : z ^ 2 = 1

@[grind =] theorem isCentralInvolution_iff {R : Type*} [Monoid R] {z : R} :
    IsCentralInvolution z ↔ z ∈ Set.center R ∧ z ^ 2 = 1 :=
  ⟨fun h ↦ ⟨h.mem_center, h.sq_eq_one⟩, fun ⟨hc, hs⟩ ↦ ⟨hc, hs⟩⟩

/-- `1 : R` is a central involution in every monoid `R`. -/
instance instIsCentralInvolutionOne (R : Type*) [Monoid R] : IsCentralInvolution (1 : R) :=
  ⟨Set.one_mem_center, one_pow 2⟩

/-- `-1 : R` is a central involution in every ring `R`. -/
instance instIsCentralInvolutionNegOne (R : Type*) [Ring R] : IsCentralInvolution (-1 : R) :=
  ⟨_root_.Semigroup.mem_center_iff.mpr fun _ ↦ by simp, by simp⟩
end CentralInvolutionClass

section RationalIdempotents

/-- Canonical ring homomorphism `R →+* ℚ ⊗[ℤ] R` sending `r ↦ (1 : ℚ) ⊗ₜ[ℤ] r`. -/
noncomputable def ratInclude (R : Type*) [Ring R] : R →+* (ℚ ⊗[ℤ] R) :=
  (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := R)).toRingHom

theorem ratInclude_def (R : Type*) [Ring R] :
    ratInclude R = (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := R)).toRingHom := by
  rfl

@[simp, grind =] theorem ratInclude_apply {R : Type*} [Ring R] (r : R) :
    ratInclude R r = (1 : ℚ) ⊗ₜ[ℤ] r := by rfl

/-- Over an additively torsion-free ring `R`, `Ring.ratInclude R : R →+* ℚ ⊗[ℤ] R` is injective. -/
theorem ratInclude_injective (R : Type*) [Ring R] [IsAddTorsionFree R] :
    Function.Injective (ratInclude R) := fun r₁ r₂ h ↦ by
  obtain ⟨u, hu⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ R 1)).mp h
  exact ((AddCommute.all r₁ r₂).zsmul_right_inj
      (mem_nonZeroDivisors_iff_ne_zero.mp u.property)).mp hu

variable {R : Type*} [Ring R]

/-- The plus-eigenspace element `e₊ = (1 / 2 : ℚ) ⊗ₜ[ℤ] (1 + z) ∈ ℚ ⊗[ℤ] R`. -/
noncomputable def plusIdempotent (z : R) : ℚ ⊗[ℤ] R := (1 / 2 : ℚ) ⊗ₜ[ℤ] (1 + z)

theorem plusIdempotent_def (z : R) : plusIdempotent z = (1 / 2 : ℚ) ⊗ₜ[ℤ] (1 + z) := by rfl

/-- The minus-eigenspace element `e₋ = (1 / 2 : ℚ) ⊗ₜ[ℤ] (1 - z) ∈ ℚ ⊗[ℤ] R`. -/
noncomputable def minusIdempotent (z : R) : ℚ ⊗[ℤ] R := (1 / 2 : ℚ) ⊗ₜ[ℤ] (1 - z)

theorem minusIdempotent_def (z : R) : minusIdempotent z = (1 / 2 : ℚ) ⊗ₜ[ℤ] (1 - z) := by rfl

/-- `plusIdempotent z + minusIdempotent z = 1` in `ℚ ⊗[ℤ] R`. -/
@[simp, grind =] theorem plusIdempotent_add_minusIdempotent (z : R) :
    plusIdempotent z + minusIdempotent z = 1 := by
  rw [plusIdempotent_def, minusIdempotent_def, ← TensorProduct.tmul_add]
  have hsum : (1 + z) + (1 - z) = (2 : ℤ) • (1 : R) := by rw [two_zsmul]; abel
  rw [hsum, ← TensorProduct.smul_tmul, zsmul_eq_mul]; norm_num
  exact Algebra.TensorProduct.one_def.symm

/-- `2 • plusIdempotent z = ratInclude R (1 + z)` in `ℚ ⊗[ℤ] R`. -/
@[grind =] theorem two_nsmul_plusIdempotent (z : R) :
    2 • plusIdempotent z = ratInclude R (1 + z) := by
  rw [plusIdempotent_def, TensorProduct.smul_tmul', ratInclude_apply]; norm_num

@[simp] theorem two_mul_plusIdempotent (z : R) :
    2 * plusIdempotent z = ratInclude R (1 + z) := by
  rw [← two_nsmul_plusIdempotent, two_nsmul, two_mul]

/-- `2 • minusIdempotent z = ratInclude R (1 - z)` in `ℚ ⊗[ℤ] R`. -/
@[grind =] theorem two_nsmul_minusIdempotent (z : R) :
    2 • minusIdempotent z = ratInclude R (1 - z) := by
  rw [minusIdempotent_def, TensorProduct.smul_tmul', ratInclude_apply]; norm_num

@[simp] theorem two_mul_minusIdempotent (z : R) :
    2 * minusIdempotent z = ratInclude R (1 - z) := by
  rw [← two_nsmul_minusIdempotent, two_nsmul, two_mul]

section WithCentralInvolution
variable (z : R) [IsCentralInvolution z]

private lemma z_mul_z : z * z = 1 := by simpa [sq] using IsCentralInvolution.sq_eq_one (z := z)

/-- `plusIdempotent z` is idempotent when `z` is a central involution. -/
@[simp, grind =] theorem plusIdempotent_mul_self :
    plusIdempotent z * plusIdempotent z = plusIdempotent z := by
  rw [plusIdempotent_def, Algebra.TensorProduct.tmul_mul_tmul]
  have hmul : (1 + z) * (1 + z) = (2 : ℤ) • (1 + z) := by
    simp only [mul_add, add_mul, one_mul, mul_one, z_mul_z z, two_zsmul]; abel
  rw [hmul, ← TensorProduct.smul_tmul, zsmul_eq_mul]; norm_num

/-- `minusIdempotent z` is idempotent when `z` is a central involution. -/
@[simp, grind =] theorem minusIdempotent_mul_self :
    minusIdempotent z * minusIdempotent z = minusIdempotent z := by
  rw [minusIdempotent_def, Algebra.TensorProduct.tmul_mul_tmul]
  have hmul : (1 - z) * (1 - z) = (2 : ℤ) • (1 - z) := by
    simp only [mul_sub, sub_mul, one_mul, mul_one, z_mul_z z, two_zsmul]; abel
  rw [hmul, ← TensorProduct.smul_tmul, zsmul_eq_mul]; norm_num

/-- Orthogonality `plusIdempotent z * minusIdempotent z = 0`. -/
@[simp, grind =] theorem plusIdempotent_mul_minusIdempotent :
    plusIdempotent z * minusIdempotent z = 0 := by
  rw [plusIdempotent_def, minusIdempotent_def, Algebra.TensorProduct.tmul_mul_tmul]
  have hmul : (1 + z) * (1 - z) = 0 := by
    simp only [mul_sub, add_mul, one_mul, mul_one, z_mul_z z]; abel
  rw [hmul, TensorProduct.tmul_zero]

/-- Orthogonality `minusIdempotent z * plusIdempotent z = 0`. -/
@[simp, grind =] theorem minusIdempotent_mul_plusIdempotent :
    minusIdempotent z * plusIdempotent z = 0 := by
  rw [minusIdempotent_def, plusIdempotent_def, Algebra.TensorProduct.tmul_mul_tmul]
  have hmul : (1 - z) * (1 + z) = 0 := by
    simp only [mul_add, sub_mul, one_mul, mul_one, z_mul_z z]; abel
  rw [hmul, TensorProduct.tmul_zero]

/-- `plusIdempotent z` lies in `Set.center (ℚ ⊗[ℤ] R)`. -/
theorem plusIdempotent_mem_center : plusIdempotent z ∈ Set.center (ℚ ⊗[ℤ] R) := by
  rw [_root_.Semigroup.mem_center_iff]; intro w
  refine TensorProduct.inductionOn w (fun q r ↦ ?_)
    (fun _ _ hx hy ↦ by rw [add_mul, mul_add, hx, hy])
  rw [plusIdempotent_def, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_comm q (1 / 2 : ℚ), mul_add, add_mul, mul_one, one_mul,
    _root_.Semigroup.mem_center_iff.mp (IsCentralInvolution.mem_center (z := z)) r]

/-- `minusIdempotent z` lies in `Set.center (ℚ ⊗[ℤ] R)`. -/
theorem minusIdempotent_mem_center : minusIdempotent z ∈ Set.center (ℚ ⊗[ℤ] R) := by
  rw [_root_.Semigroup.mem_center_iff]; intro w
  refine TensorProduct.inductionOn w (fun q r ↦ ?_)
    (fun _ _ hx hy ↦ by rw [add_mul, mul_add, hx, hy])
  rw [minusIdempotent_def, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_comm q (1 / 2 : ℚ), mul_sub, sub_mul, mul_one, one_mul,
    _root_.Semigroup.mem_center_iff.mp (IsCentralInvolution.mem_center (z := z)) r]
end WithCentralInvolution
end RationalIdempotents

section ProjectionRings
variable {R : Type*} [Ring R]

private lemma corner_mul_eq {e : ℚ ⊗[ℤ] R} (he_idem : e * e = e)
    (he_cent : e ∈ Set.center (ℚ ⊗[ℤ] R)) (r s : R) :
    (e * ratInclude R r) * (e * ratInclude R s) = e * ratInclude R (r * s) := by
  have hc := _root_.Semigroup.mem_center_iff.mp he_cent (ratInclude R r)
  calc (e * ratInclude R r) * (e * ratInclude R s)
    _ = e * ((ratInclude R r * e) * ratInclude R s) := by simp only [mul_assoc]
    _ = e * ((e * ratInclude R r) * ratInclude R s) := by rw [hc]
    _ = (e * e) * (ratInclude R r * ratInclude R s) := by simp only [mul_assoc]
    _ = e * ratInclude R (r * s) := by rw [he_idem, map_mul]

/-- Unital corner `Ring` structure on `{x : ℚ ⊗[ℤ] R // ∃ r : R, x = e * ratInclude R r}` for any
central idempotent `e ∈ ℚ ⊗[ℤ] R`. -/
@[instance_reducible]
noncomputable def idempotentCornerRing (e : ℚ ⊗[ℤ] R) (he_idem : e * e = e)
    (he_cent : e ∈ Set.center (ℚ ⊗[ℤ] R)) :
    Ring {x : ℚ ⊗[ℤ] R // ∃ r : R, x = e * ratInclude R r} where
  zero := ⟨0, 0, by rw [map_zero, mul_zero]⟩
  one := ⟨e, 1, by rw [map_one, mul_one]⟩
  add a b := ⟨a.val + b.val, by
    obtain ⟨r, hr⟩ := a.property; obtain ⟨s, hs⟩ :=
        b.property; exact ⟨r + s, by rw [hr, hs, map_add, mul_add]⟩⟩
  neg a := ⟨-a.val, by obtain ⟨r, hr⟩ := a.property; exact ⟨-r, by rw [hr, map_neg, mul_neg]⟩⟩
  sub a b := ⟨a.val - b.val, by
    obtain ⟨r, hr⟩ := a.property; obtain ⟨s, hs⟩ :=
        b.property; exact ⟨r - s, by rw [hr, hs, map_sub, mul_sub]⟩⟩
  mul a b := ⟨a.val * b.val, by
    obtain ⟨r, hr⟩ := a.property; obtain ⟨s, hs⟩ := b.property
    exact ⟨r * s, by rw [hr, hs, corner_mul_eq he_idem he_cent]⟩⟩
  nsmul n a := ⟨n • a.val, by
    obtain ⟨r, hr⟩ := a.property; exact ⟨n • r, by rw [hr, map_nsmul, mul_smul_comm]⟩⟩
  zsmul n a := ⟨n • a.val, by
    obtain ⟨r, hr⟩ := a.property; exact ⟨n • r, by rw [hr, map_zsmul, mul_smul_comm]⟩⟩
  natCast n := ⟨n • e, n, by rw [map_natCast, ← nsmul_one, mul_smul_comm, mul_one]⟩
  intCast n := ⟨n • e, n, by rw [map_intCast, ← zsmul_one, mul_smul_comm, mul_one]⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (zero_smul _ _)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.val n)
  zsmul_zero' _ := Subtype.ext (zero_smul _ _)
  zsmul_succ' n a := Subtype.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := Subtype.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.val)
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul a := Subtype.ext (by
    obtain ⟨r, hr⟩ := a.property; change e * a.val = a.val; rw [hr, ← mul_assoc, he_idem])
  mul_one a := Subtype.ext (by
    obtain ⟨r, hr⟩ := a.property; change a.val * e = a.val
    rw [_root_.Semigroup.mem_center_iff.mp he_cent a.val, hr, ← mul_assoc, he_idem])
  left_distrib _ _ _ := Subtype.ext (mul_add _ _ _)
  right_distrib _ _ _ := Subtype.ext (add_mul _ _ _)
  zero_mul _ := Subtype.ext (zero_mul _)
  mul_zero _ := Subtype.ext (mul_zero _)
  natCast_zero := Subtype.ext (zero_smul _ _)
  natCast_succ n := Subtype.ext (by change (n + 1) • e = n • e + e; rw [add_nsmul, one_nsmul])
  intCast_ofNat n := Subtype.ext (natCast_zsmul e n)
  intCast_negSucc n := Subtype.ext (negSucc_zsmul e n)

/-- Surjective ring homomorphism from `R` onto the corner ring of a central idempotent `e`. -/
noncomputable def toIdempotentCorner (e : ℚ ⊗[ℤ] R) (he_idem : e * e = e)
    (he_cent : e ∈ Set.center (ℚ ⊗[ℤ] R)) :
    let _ := idempotentCornerRing e he_idem he_cent
    R →+* {x : ℚ ⊗[ℤ] R // ∃ r : R, x = e * ratInclude R r} :=
  let _ := idempotentCornerRing e he_idem he_cent
  { toFun := fun r ↦ ⟨e * ratInclude R r, r, rfl⟩
    map_one' := Subtype.ext <| show e * ratInclude R 1 = e by rw [map_one, mul_one]
    map_mul' := fun r s ↦ Subtype.ext <| show e * ratInclude R (r * s) =
        (e * ratInclude R r) * (e * ratInclude R s) from (corner_mul_eq he_idem he_cent r s).symm
    map_zero' := Subtype.ext <| show e * ratInclude R 0 = 0 by rw [map_zero, mul_zero]
    map_add' := fun r s ↦ Subtype.ext <| show e * ratInclude R (r + s) =
        e * ratInclude R r + e * ratInclude R s by rw [map_add, mul_add] }

/-- The plus-projection ring `R_+ = e_+ R ⊆ ℚ ⊗[ℤ] R` associated with `z : R`. -/
abbrev PlusProjRing (z : R) : Type _ :=
  {x : ℚ ⊗[ℤ] R // ∃ r : R, x = plusIdempotent z * ratInclude R r}

/-- The minus-projection ring `R_- = e_- R ⊆ ℚ ⊗[ℤ] R` associated with `z : R`. -/
abbrev MinusProjRing (z : R) : Type _ :=
  {x : ℚ ⊗[ℤ] R // ∃ r : R, x = minusIdempotent z * ratInclude R r}

section CornerStructure
variable (z : R) [IsCentralInvolution z]

/-- Corner unital `Ring` structure on `PlusProjRing z` with identity `plusIdempotent z`. -/
noncomputable instance instRingPlusProjRing : Ring (PlusProjRing z) :=
  idempotentCornerRing (plusIdempotent z) (plusIdempotent_mul_self z) (plusIdempotent_mem_center z)

/-- Corner unital `Ring` structure on `MinusProjRing z` with identity `minusIdempotent z`. -/
noncomputable instance instRingMinusProjRing : Ring (MinusProjRing z) :=
  idempotentCornerRing (minusIdempotent z) (minusIdempotent_mul_self z)
    (minusIdempotent_mem_center z)

theorem PlusProjRing.val_zero : (0 : PlusProjRing z).val = 0 := by rfl

theorem PlusProjRing.val_one : (1 : PlusProjRing z).val = plusIdempotent z := by rfl

theorem PlusProjRing.val_add (a b : PlusProjRing z) : (a + b).val = a.val + b.val := by rfl

theorem PlusProjRing.val_two_mul (a : PlusProjRing z) :
    ((2 : PlusProjRing z) * a).val = 2 • a.val := by rw [two_mul, PlusProjRing.val_add, two_nsmul]

theorem MinusProjRing.val_zero : (0 : MinusProjRing z).val = 0 := by rfl

theorem MinusProjRing.val_one : (1 : MinusProjRing z).val = minusIdempotent z := by rfl

theorem MinusProjRing.val_add (a b : MinusProjRing z) : (a + b).val = a.val + b.val := by rfl

theorem MinusProjRing.val_two_mul (b : MinusProjRing z) :
    ((2 : MinusProjRing z) * b).val = 2 • b.val := by rw [two_mul, MinusProjRing.val_add, two_nsmul]

/-- Canonical surjective ring homomorphism `π_+ : R →+* PlusProjRing z`. -/
noncomputable def toPlusProj : R →+* PlusProjRing z :=
  toIdempotentCorner (plusIdempotent z) (plusIdempotent_mul_self z) (plusIdempotent_mem_center z)

theorem toPlusProj_def (r : R) : (toPlusProj z r).val = plusIdempotent z * ratInclude R r := by rfl

@[simp, grind =] theorem val_toPlusProj_apply (r : R) :
    (toPlusProj z r).val = plusIdempotent z * ratInclude R r := by rfl

/-- Canonical surjective ring homomorphism `π_- : R →+* MinusProjRing z`. -/
noncomputable def toMinusProj : R →+* MinusProjRing z :=
  toIdempotentCorner (minusIdempotent z) (minusIdempotent_mul_self z) (minusIdempotent_mem_center z)

theorem toMinusProj_def (r : R) : (toMinusProj z r).val = minusIdempotent z * ratInclude R r :=
    by rfl

@[simp, grind =] theorem val_toMinusProj_apply (r : R) :
    (toMinusProj z r).val = minusIdempotent z * ratInclude R r := by rfl

/-- `toPlusProj z` is surjective. -/
theorem toPlusProj_surjective : Function.Surjective (toPlusProj z) :=
  fun ⟨_, r, hr⟩ ↦ ⟨r, Subtype.ext hr.symm⟩

/-- `toMinusProj z` is surjective. -/
theorem toMinusProj_surjective : Function.Surjective (toMinusProj z) :=
  fun ⟨_, r, hr⟩ ↦ ⟨r, Subtype.ext hr.symm⟩

/-- Decomposition `(toPlusProj z r).1 + (toMinusProj z r).1 = ratInclude R r` in `ℚ ⊗[ℤ] R`. -/
@[grind =] theorem val_toPlusProj_add_val_toMinusProj (r : R) :
    (toPlusProj z r).val + (toMinusProj z r).val = ratInclude R r := by
  rw [val_toPlusProj_apply, val_toMinusProj_apply, ← add_mul, plusIdempotent_add_minusIdempotent,
    one_mul]

variable {z} in
/-- **Joint injectivity of `(toPlusProj z, toMinusProj z)`**: over an additively torsion-free ring
`R`, `toPlusProj z r = toPlusProj z s` and `toMinusProj z r = toMinusProj z s` imply `r = s`. -/
theorem eq_of_toPlusProj_eq_of_toMinusProj_eq [IsAddTorsionFree R] {r s : R}
    (hplus : toPlusProj z r = toPlusProj z s) (hminus : toMinusProj z r = toMinusProj z s) :
    r = s := by
  apply ratInclude_injective R
  rw [← val_toPlusProj_add_val_toMinusProj z r, ← val_toPlusProj_add_val_toMinusProj z s,
    hplus, hminus]

private lemma plusIdempotent_mul_val_plusProjRing (a : PlusProjRing z) :
    plusIdempotent z * a.val = a.val := by
  obtain ⟨r, hr⟩ := a.property; rw [hr, ← mul_assoc, plusIdempotent_mul_self]

private lemma minusIdempotent_mul_val_plusProjRing (a : PlusProjRing z) :
    minusIdempotent z * a.val = 0 := by
  obtain ⟨r, hr⟩ := a.property; rw [hr, ← mul_assoc, minusIdempotent_mul_plusIdempotent, zero_mul]

private lemma minusIdempotent_mul_val_minusProjRing (b : MinusProjRing z) :
    minusIdempotent z * b.val = b.val := by
  obtain ⟨r, hr⟩ := b.property; rw [hr, ← mul_assoc, minusIdempotent_mul_self]

private lemma plusIdempotent_mul_val_minusProjRing (b : MinusProjRing z) :
    plusIdempotent z * b.val = 0 := by
  obtain ⟨r, hr⟩ := b.property; rw [hr, ← mul_assoc, plusIdempotent_mul_minusIdempotent, zero_mul]

/-- The subdirect-kernel ideal `𝔞_+ = R_+ ∩ im(ratInclude R)` of `PlusProjRing z`. -/
noncomputable def aPlusIdeal : Ideal (PlusProjRing z) :=
  Ideal.map (toPlusProj z) (RingHom.ker (toMinusProj z))

theorem aPlusIdeal_def :
    aPlusIdeal z = Ideal.map (toPlusProj z) (RingHom.ker (toMinusProj z)) := by rfl

/-- `aPlusIdeal z` is a two-sided ideal of `PlusProjRing z`. -/
instance instIsTwoSidedAPlusIdeal : (aPlusIdeal z).IsTwoSided := by
  have : RingHomSurjective (toPlusProj z) := ⟨toPlusProj_surjective z⟩
  rw [aPlusIdeal_def]; infer_instance

/-- The subdirect-kernel ideal `𝔞_- = R_- ∩ im(ratInclude R)` of `MinusProjRing z`. -/
noncomputable def aMinusIdeal : Ideal (MinusProjRing z) :=
  Ideal.map (toMinusProj z) (RingHom.ker (toPlusProj z))

theorem aMinusIdeal_def :
    aMinusIdeal z = Ideal.map (toMinusProj z) (RingHom.ker (toPlusProj z)) := by rfl

/-- `aMinusIdeal z` is a two-sided ideal of `MinusProjRing z`. -/
instance instIsTwoSidedAMinusIdeal : (aMinusIdeal z).IsTwoSided := by
  have : RingHomSurjective (toMinusProj z) := ⟨toMinusProj_surjective z⟩
  rw [aMinusIdeal_def]; infer_instance

variable {z} in
@[simp, grind =] theorem mem_aPlusIdeal_iff {a : PlusProjRing z} :
    a ∈ aPlusIdeal z ↔ ∃ r : R, a.val = ratInclude R r := by
  rw [aPlusIdeal_def, Ideal.mem_map_iff_of_surjective (toPlusProj z) (toPlusProj_surjective z)]
  refine ⟨fun ⟨r, hr, heq⟩ ↦ ⟨r, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r, ?_, ?_⟩⟩
  · rw [← heq, ← val_toPlusProj_add_val_toMinusProj z r, RingHom.mem_ker.mp hr,
      MinusProjRing.val_zero, add_zero]
  · rw [RingHom.mem_ker]; apply Subtype.ext
    rw [val_toMinusProj_apply, ← hr, minusIdempotent_mul_val_plusProjRing, MinusProjRing.val_zero]
  · apply Subtype.ext; rw [val_toPlusProj_apply, ← hr, plusIdempotent_mul_val_plusProjRing]

variable {z} in
@[simp, grind =] theorem mem_aMinusIdeal_iff {b : MinusProjRing z} :
    b ∈ aMinusIdeal z ↔ ∃ r : R, b.val = ratInclude R r := by
  rw [aMinusIdeal_def, Ideal.mem_map_iff_of_surjective (toMinusProj z) (toMinusProj_surjective z)]
  refine ⟨fun ⟨r, hr, heq⟩ ↦ ⟨r, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r, ?_, ?_⟩⟩
  · rw [← heq, ← val_toPlusProj_add_val_toMinusProj z r, RingHom.mem_ker.mp hr,
      PlusProjRing.val_zero, zero_add]
  · rw [RingHom.mem_ker]; apply Subtype.ext
    rw [val_toPlusProj_apply, ← hr, plusIdempotent_mul_val_minusProjRing, PlusProjRing.val_zero]
  · apply Subtype.ext; rw [val_toMinusProj_apply, ← hr, minusIdempotent_mul_val_minusProjRing]

/-- For every `r : R`, `toPlusProj z r ∈ aPlusIdeal z ↔ toMinusProj z r ∈ aMinusIdeal z`. -/
theorem toPlusProj_mem_aPlusIdeal_iff_toMinusProj_mem_aMinusIdeal (r : R) :
    toPlusProj z r ∈ aPlusIdeal z ↔ toMinusProj z r ∈ aMinusIdeal z := by
  rw [mem_aPlusIdeal_iff, mem_aMinusIdeal_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨r - u, by rw [map_sub, ← val_toPlusProj_add_val_toMinusProj z r, hu]; abel⟩,
    fun ⟨v, hv⟩ ↦ ⟨r - v, by rw [map_sub, ← val_toPlusProj_add_val_toMinusProj z r, hv]; abel⟩⟩

variable {z} in
/-- For every `a : PlusProjRing z`, `2 * a ∈ aPlusIdeal z`. -/
theorem two_mul_mem_aPlusIdeal (a : PlusProjRing z) : 2 * a ∈ aPlusIdeal z := by
  obtain ⟨r, hr⟩ := a.property
  exact mem_aPlusIdeal_iff.mpr ⟨(1 + z) * r, by
    rw [PlusProjRing.val_two_mul, hr, ← smul_mul_assoc, two_nsmul_plusIdempotent, map_mul]⟩

variable {z} in
/-- For every `b : MinusProjRing z`, `2 * b ∈ aMinusIdeal z`. -/
theorem two_mul_mem_aMinusIdeal (b : MinusProjRing z) : 2 * b ∈ aMinusIdeal z := by
  obtain ⟨r, hr⟩ := b.property
  exact mem_aMinusIdeal_iff.mpr ⟨(1 - z) * r, by
    rw [MinusProjRing.val_two_mul, hr, ← smul_mul_assoc, two_nsmul_minusIdempotent, map_mul]⟩

variable {z} in
@[simp] theorem two_mul_eq_zero_in_quotient_aPlusIdeal (q : PlusProjRing z ⧸ aPlusIdeal z) :
    2 * q = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (two_mul_mem_aPlusIdeal a)

variable {z} in
@[simp] theorem two_mul_eq_zero_in_quotient_aMinusIdeal (q : MinusProjRing z ⧸ aMinusIdeal z) :
    2 * q = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (two_mul_mem_aMinusIdeal b)

/-- `(1 + z) R = 2 R_+` inside `ℚ ⊗[ℤ] R`. -/
theorem ratInclude_one_add_mul_eq_two_mul_plusProjRing :
    {x : ℚ ⊗[ℤ] R | ∃ r : R, x = ratInclude R ((1 + z) * r)} =
      {x : ℚ ⊗[ℤ] R | ∃ a : PlusProjRing z, x = ((2 : PlusProjRing z) * a).val} := by
  ext x; refine ⟨fun ⟨r, hr⟩ ↦ ⟨toPlusProj z r, ?_⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  · rw [hr, PlusProjRing.val_two_mul, val_toPlusProj_apply, ← smul_mul_assoc,
      two_nsmul_plusIdempotent, map_mul]
  · obtain ⟨r, hr⟩ := a.property
    exact ⟨r, by rw [ha, PlusProjRing.val_two_mul, hr, ← smul_mul_assoc,
      two_nsmul_plusIdempotent, map_mul]⟩

/-- `(1 - z) R = 2 R_-` inside `ℚ ⊗[ℤ] R`. -/
theorem ratInclude_one_sub_mul_eq_two_mul_minusProjRing :
    {x : ℚ ⊗[ℤ] R | ∃ r : R, x = ratInclude R ((1 - z) * r)} =
      {x : ℚ ⊗[ℤ] R | ∃ b : MinusProjRing z, x = ((2 : MinusProjRing z) * b).val} := by
  ext x; refine ⟨fun ⟨r, hr⟩ ↦ ⟨toMinusProj z r, ?_⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  · rw [hr, MinusProjRing.val_two_mul, val_toMinusProj_apply, ← smul_mul_assoc,
      two_nsmul_minusIdempotent, map_mul]
  · obtain ⟨r, hr⟩ := b.property
    exact ⟨r, by rw [hb, MinusProjRing.val_two_mul, hr, ← smul_mul_assoc,
      two_nsmul_minusIdempotent, map_mul]⟩

private lemma ratInclude_two_mul (r : R) : ratInclude R (2 * r) = 2 • ratInclude R r := by
  rw [two_mul, map_add, two_nsmul]

private lemma eq_of_two_nsmul_eq_zero {w : ℚ ⊗[ℤ] R} (h : 2 • w = 0) : w = 0 := by
  have hhalf := congrArg ((1 / 2 : ℚ) • ·) h
  rwa [smul_zero, ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul,
    show (1 / 2 : ℚ) * (2 : ℕ) = 1 by norm_num, one_smul] at hhalf

/-- Exact `2`-lattice intersection identity `2R ∩ R_+ = 2 𝔞_+` inside `ℚ ⊗[ℤ] R`. -/
theorem ratInclude_two_mul_inter_range_plusProjRing_eq :
    ({x : ℚ ⊗[ℤ] R | ∃ r : R, x = ratInclude R (2 * r)} ∩
      Set.range (Subtype.val : PlusProjRing z → ℚ ⊗[ℤ] R)) =
      {x : ℚ ⊗[ℤ] R | ∃ a ∈ aPlusIdeal z, x = ((2 : PlusProjRing z) * a).val} := by
  ext x; refine ⟨fun ⟨⟨r, hr⟩, ⟨a, ha⟩⟩ ↦ ?_, fun ⟨a, ha_mem, hx⟩ ↦ ?_⟩
  · have hmin_zero : minusIdempotent z * ratInclude R r = 0 := eq_of_two_nsmul_eq_zero <| by
      rw [← mul_smul_comm, ← ratInclude_two_mul, ← hr, ← ha, minusIdempotent_mul_val_plusProjRing]
    have hplus_eq : (toPlusProj z r).val = ratInclude R r := by
      rw [← val_toPlusProj_add_val_toMinusProj z r, val_toMinusProj_apply, hmin_zero, add_zero]
    exact ⟨toPlusProj z r, mem_aPlusIdeal_iff.mpr ⟨r, hplus_eq⟩,
      by rw [PlusProjRing.val_two_mul, hplus_eq, hr, ratInclude_two_mul]⟩
  · obtain ⟨r, hr⟩ := mem_aPlusIdeal_iff.mp ha_mem
    exact ⟨⟨r, by rw [hx, PlusProjRing.val_two_mul, hr, ratInclude_two_mul]⟩, ⟨2 * a, hx.symm⟩⟩

/-- Exact `2`-lattice intersection identity `2R ∩ R_- = 2 𝔞_-` inside `ℚ ⊗[ℤ] R`. -/
theorem ratInclude_two_mul_inter_range_minusProjRing_eq :
    ({x : ℚ ⊗[ℤ] R | ∃ r : R, x = ratInclude R (2 * r)} ∩
      Set.range (Subtype.val : MinusProjRing z → ℚ ⊗[ℤ] R)) =
      {x : ℚ ⊗[ℤ] R | ∃ b ∈ aMinusIdeal z, x = ((2 : MinusProjRing z) * b).val} := by
  ext x; refine ⟨fun ⟨⟨r, hr⟩, ⟨b, hb⟩⟩ ↦ ?_, fun ⟨b, hb_mem, hx⟩ ↦ ?_⟩
  · have hplus_zero : plusIdempotent z * ratInclude R r = 0 := eq_of_two_nsmul_eq_zero <| by
      rw [← mul_smul_comm, ← ratInclude_two_mul, ← hr, ← hb, plusIdempotent_mul_val_minusProjRing]
    have hmin_eq : (toMinusProj z r).val = ratInclude R r := by
      rw [← val_toPlusProj_add_val_toMinusProj z r, val_toPlusProj_apply, hplus_zero, zero_add]
    exact ⟨toMinusProj z r, mem_aMinusIdeal_iff.mpr ⟨r, hmin_eq⟩,
      by rw [MinusProjRing.val_two_mul, hmin_eq, hr, ratInclude_two_mul]⟩
  · obtain ⟨r, hr⟩ := mem_aMinusIdeal_iff.mp hb_mem
    exact ⟨⟨r, by rw [hx, MinusProjRing.val_two_mul, hr, ratInclude_two_mul]⟩, ⟨2 * b, hx.symm⟩⟩

/-- Inclusion `2R ∩ R_+ ⊆ 2 R_+` inside `ℚ ⊗[ℤ] R`. -/
theorem ratInclude_two_mul_inter_range_plusProjRing_subset :
    ({x : ℚ ⊗[ℤ] R | ∃ r : R, x = ratInclude R (2 * r)} ∩
      Set.range (Subtype.val : PlusProjRing z → ℚ ⊗[ℤ] R)) ⊆
      {x : ℚ ⊗[ℤ] R | ∃ a : PlusProjRing z, x = ((2 : PlusProjRing z) * a).val} := by
  rw [ratInclude_two_mul_inter_range_plusProjRing_eq]; rintro x ⟨a, -, rfl⟩; exact ⟨a, rfl⟩

/-- Inclusion `2R ∩ R_- ⊆ 2 R_-` inside `ℚ ⊗[ℤ] R`. -/
theorem ratInclude_two_mul_inter_range_minusProjRing_subset :
    ({x : ℚ ⊗[ℤ] R | ∃ r : R, x = ratInclude R (2 * r)} ∩
      Set.range (Subtype.val : MinusProjRing z → ℚ ⊗[ℤ] R)) ⊆
      {x : ℚ ⊗[ℤ] R | ∃ b : MinusProjRing z, x = ((2 : MinusProjRing z) * b).val} := by
  rw [ratInclude_two_mul_inter_range_minusProjRing_eq]; rintro x ⟨b, -, rfl⟩; exact ⟨b, rfl⟩

omit [IsCentralInvolution z] in
private noncomputable def subdirectQuotHom {A B : Type*} [Ring A] [Ring B]
    (π₁ : R →+* A) (hπ₁ : Function.Surjective π₁) (π₂ : R →+* B)
    (J : Ideal B) [J.IsTwoSided] (hJ : Ideal.map π₂ (RingHom.ker π₁) ≤ J) : A →+* B ⧸ J :=
  have hwell (a : A) (r : R) (hr : π₁ r = a) :
      Ideal.Quotient.mk J (π₂ (hπ₁ a).choose) = Ideal.Quotient.mk J (π₂ r) := by
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
    exact hJ (Ideal.mem_map_of_mem π₂
      (RingHom.mem_ker.mpr (by rw [map_sub, (hπ₁ a).choose_spec, hr, sub_self])))
  { toFun := fun a ↦ Ideal.Quotient.mk J (π₂ (hπ₁ a).choose)
    map_one' := (hwell 1 1 (map_one _)).trans (by simp)
    map_mul' := fun a b ↦ by
      obtain ⟨r, rfl⟩ := hπ₁ a; obtain ⟨s, rfl⟩ := hπ₁ b
      rw [← map_mul, hwell _ (r * s) rfl, hwell _ r rfl, hwell _ s rfl, map_mul, map_mul]
    map_zero' := (hwell 0 0 (map_zero _)).trans (by simp)
    map_add' := fun a b ↦ by
      obtain ⟨r, rfl⟩ := hπ₁ a; obtain ⟨s, rfl⟩ := hπ₁ b
      rw [← map_add, hwell _ (r + s) rfl, hwell _ r rfl, hwell _ s rfl, map_add, map_add] }

omit [IsCentralInvolution z] in
private lemma subdirectQuotHom_apply {A B : Type*} [Ring A] [Ring B]
    (π₁ : R →+* A) (hπ₁ : Function.Surjective π₁) (π₂ : R →+* B)
    (J : Ideal B) [J.IsTwoSided] (hJ : Ideal.map π₂ (RingHom.ker π₁) ≤ J) (r : R) :
    subdirectQuotHom π₁ hπ₁ π₂ J hJ (π₁ r) = Ideal.Quotient.mk J (π₂ r) := by
  change Ideal.Quotient.mk J (π₂ (hπ₁ (π₁ r)).choose) = Ideal.Quotient.mk J (π₂ r)
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
  exact hJ (Ideal.mem_map_of_mem π₂
    (RingHom.mem_ker.mpr (by rw [map_sub, (hπ₁ (π₁ r)).choose_spec, sub_self])))

/-- Canonical isomorphism `(PlusProjRing z ⧸ aPlusIdeal z) ≃+* (MinusProjRing z ⧸ aMinusIdeal z)`
identifying the common subdirect quotient of `R_+` and `R_-`. -/
noncomputable def commonQuotientEquiv :
    (PlusProjRing z ⧸ aPlusIdeal z) ≃+* (MinusProjRing z ⧸ aMinusIdeal z) :=
  let fwd := subdirectQuotHom (toPlusProj z) (toPlusProj_surjective z) (toMinusProj z)
    (aMinusIdeal z) (aMinusIdeal_def z).ge
  let bwd := subdirectQuotHom (toMinusProj z) (toMinusProj_surjective z) (toPlusProj z)
    (aPlusIdeal z) (aPlusIdeal_def z).ge
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift (aPlusIdeal z) fwd fun a ha ↦ by
      obtain ⟨r, rfl⟩ := toPlusProj_surjective z a
      rw [subdirectQuotHom_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact (toPlusProj_mem_aPlusIdeal_iff_toMinusProj_mem_aMinusIdeal z r).mp ha)
    (Ideal.Quotient.lift (aMinusIdeal z) bwd fun b hb ↦ by
      obtain ⟨r, rfl⟩ := toMinusProj_surjective z b
      rw [subdirectQuotHom_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact (toPlusProj_mem_aPlusIdeal_iff_toMinusProj_mem_aMinusIdeal z r).mpr hb)
    (Ideal.Quotient.ringHom_ext <| RingHom.ext fun b ↦ by
      obtain ⟨r, rfl⟩ := toMinusProj_surjective z b; simp [fwd, bwd, subdirectQuotHom_apply])
    (Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ by
      obtain ⟨r, rfl⟩ := toPlusProj_surjective z a; simp [fwd, bwd, subdirectQuotHom_apply])

@[simp, grind =] theorem commonQuotientEquiv_mk_toPlusProj (r : R) :
    commonQuotientEquiv z (Ideal.Quotient.mk (aPlusIdeal z) (toPlusProj z r)) =
      Ideal.Quotient.mk (aMinusIdeal z) (toMinusProj z r) :=
  subdirectQuotHom_apply (toPlusProj z) (toPlusProj_surjective z) (toMinusProj z)
    (aMinusIdeal z) (aMinusIdeal_def z).ge r

@[simp, grind =] theorem commonQuotientEquiv_symm_mk_toMinusProj (r : R) :
    (commonQuotientEquiv z).symm (Ideal.Quotient.mk (aMinusIdeal z) (toMinusProj z r)) =
      Ideal.Quotient.mk (aPlusIdeal z) (toPlusProj z r) :=
  subdirectQuotHom_apply (toMinusProj z) (toMinusProj_surjective z) (toPlusProj z)
    (aPlusIdeal z) (aPlusIdeal_def z).ge r

/-- Projection `MinusProjRing z →+* PlusProjRing z ⧸ aPlusIdeal z` obtained by composing
`Ideal.Quotient.mk (aMinusIdeal z)` with `(commonQuotientEquiv z).symm`. -/
noncomputable def minusQuotientToPlusQuotient :
    MinusProjRing z →+* (PlusProjRing z ⧸ aPlusIdeal z) :=
  (commonQuotientEquiv z).symm.toRingHom.comp (Ideal.Quotient.mk (aMinusIdeal z))

theorem minusQuotientToPlusQuotient_def :
    minusQuotientToPlusQuotient z =
      (commonQuotientEquiv z).symm.toRingHom.comp (Ideal.Quotient.mk (aMinusIdeal z)) := by rfl

@[simp, grind =] theorem minusQuotientToPlusQuotient_apply (b : MinusProjRing z) :
    minusQuotientToPlusQuotient z b =
      (commonQuotientEquiv z).symm (Ideal.Quotient.mk (aMinusIdeal z) b) := by rfl

/-- **Central-involution subdirect-product pullback isomorphism**: for any additively torsion-free
ring `R` and central involution `z : R`, `R` is canonically isomorphic to the fiber product of
`PlusProjRing z` and `MinusProjRing z` over `PlusProjRing z ⧸ aPlusIdeal z`. -/
noncomputable def centralInvolutionPullbackEquiv [IsAddTorsionFree R] :
    R ≃+* (Ideal.Quotient.mk (aPlusIdeal z)).pullback (minusQuotientToPlusQuotient z) :=
  RingHom.equivPullbackOfSurjective
    (Ideal.Quotient.mk (aPlusIdeal z)) (minusQuotientToPlusQuotient z)
    (toPlusProj z) (toMinusProj z) (toPlusProj_surjective z) (toMinusProj_surjective z)
    (RingHom.ext fun r ↦ by simp)
    (by
      rw [eq_bot_iff]; intro r hr; obtain ⟨hrplus, hrminus⟩ := Submodule.mem_inf.mp hr
      exact (Submodule.mem_bot _).mpr <| eq_of_toPlusProj_eq_of_toMinusProj_eq
        ((RingHom.mem_ker.mp hrplus).trans (map_zero (toPlusProj z)).symm)
        ((RingHom.mem_ker.mp hrminus).trans (map_zero (toMinusProj z)).symm))
    (fun r hr ↦ by
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        aPlusIdeal_def, Ideal.mem_map_iff_of_surjective (toPlusProj z) (toPlusProj_surjective z)]
        at hr
      obtain ⟨u, hu_ker, hu_eq⟩ := hr
      have hdiff : r - u ∈ RingHom.ker (toPlusProj z) := by
        rw [RingHom.mem_ker, map_sub, hu_eq, sub_self]
      have hsum := Submodule.add_mem_sup hdiff hu_ker
      rwa [sub_add_cancel] at hsum)

@[simp, grind =] theorem pullbackFst_centralInvolutionPullbackEquiv [IsAddTorsionFree R] (r : R) :
    (Ideal.Quotient.mk (aPlusIdeal z)).pullbackFst (minusQuotientToPlusQuotient z)
      (centralInvolutionPullbackEquiv z r) = toPlusProj z r := by
  simp [centralInvolutionPullbackEquiv]

@[simp, grind =] theorem pullbackSnd_centralInvolutionPullbackEquiv [IsAddTorsionFree R] (r : R) :
    (Ideal.Quotient.mk (aPlusIdeal z)).pullbackSnd (minusQuotientToPlusQuotient z)
      (centralInvolutionPullbackEquiv z r) = toMinusProj z r := by
  simp [centralInvolutionPullbackEquiv]

private noncomputable def ratMapAut (Θ : R ≃+* R) : (ℚ ⊗[ℤ] R) ≃+* (ℚ ⊗[ℤ] R) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℤ] ℚ)
    (AlgEquiv.ofCommutes Θ fun _ ↦ by simp)).toRingEquiv

private lemma ratMapAut_tmul (Θ : R ≃+* R) (q : ℚ) (r : R) :
    ratMapAut Θ (q ⊗ₜ[ℤ] r) = q ⊗ₜ[ℤ] (Θ r) := rfl

private lemma ratMapAut_symm_apply (Θ : R ≃+* R) (w : ℚ ⊗[ℤ] R) :
    (ratMapAut Θ).symm w = ratMapAut Θ.symm w := by
  apply (ratMapAut Θ).injective; rw [RingEquiv.apply_symm_apply]
  refine TensorProduct.inductionOn w (fun q r ↦ ?_) (fun _ _ hx hy ↦ by
    rw [map_add, map_add, ← hx, ← hy])
  rw [ratMapAut_tmul, ratMapAut_tmul, Θ.apply_symm_apply]

omit [IsCentralInvolution z] in
private lemma ratMapAut_minusIdempotent {Θ : R ≃+* R} (hΘz : Θ z = z) :
    ratMapAut Θ (minusIdempotent z) = minusIdempotent z := by
  rw [minusIdempotent_def, ratMapAut_tmul, map_sub, map_one, hΘz]

/-- Restriction of a `z`-fixing ring automorphism `Θ : R ≃+* R` to `MinusProjRing z`. -/
noncomputable def minusProjAut (Θ : R ≃+* R) (hΘz : Θ z = z) :
    MinusProjRing z ≃+* MinusProjRing z where
  toFun b := ⟨ratMapAut Θ b.val, by
    obtain ⟨r, hr⟩ := b.property
    exact ⟨Θ r, by rw [hr, map_mul, ratMapAut_minusIdempotent z hΘz]; rfl⟩⟩
  invFun b := ⟨ratMapAut Θ.symm b.val, by
    have hsymm : Θ.symm z = z := Θ.injective (by rw [Θ.apply_symm_apply, hΘz])
    obtain ⟨r, hr⟩ := b.property
    exact ⟨Θ.symm r, by rw [hr, map_mul, ratMapAut_minusIdempotent z hsymm]; rfl⟩⟩
  left_inv b := Subtype.ext <| show ratMapAut Θ.symm (ratMapAut Θ b.val) = b.val by
    rw [← ratMapAut_symm_apply, RingEquiv.symm_apply_apply]
  right_inv b := Subtype.ext <| show ratMapAut Θ (ratMapAut Θ.symm b.val) = b.val by
    rw [← ratMapAut_symm_apply, RingEquiv.apply_symm_apply]
  map_mul' a b :=
      Subtype.ext <| show ratMapAut Θ (a.val * b.val) = ratMapAut Θ a.val * ratMapAut Θ b.val
    from map_mul (ratMapAut Θ) a.val b.val
  map_add' a b :=
      Subtype.ext <| show ratMapAut Θ (a.val + b.val) = ratMapAut Θ a.val + ratMapAut Θ b.val
    from map_add (ratMapAut Θ) a.val b.val

theorem minusProjAut_def (Θ : R ≃+* R) (hΘz : Θ z = z) (r : R) :
    minusProjAut z Θ hΘz (toMinusProj z r) = toMinusProj z (Θ r) :=
  Subtype.ext <| show ratMapAut Θ (minusIdempotent z * ratInclude R r) =
      minusIdempotent z * ratInclude R (Θ r) by
    rw [map_mul, ratMapAut_minusIdempotent z hΘz]; rfl

@[simp, grind =] theorem minusProjAut_toMinusProj (Θ : R ≃+* R) (hΘz : Θ z = z) (r : R) :
    minusProjAut z Θ hΘz (toMinusProj z r) = toMinusProj z (Θ r) := minusProjAut_def z Θ hΘz r

@[simp] theorem minusProjAut_symm (Θ : R ≃+* R) (hΘz : Θ z = z) :
    (minusProjAut z Θ hΘz).symm =
      minusProjAut z Θ.symm (Θ.injective (by rw [Θ.apply_symm_apply, hΘz])) := by ext b; rfl

/-- If `Θ : R ≃+* R` fixes `z` and satisfies `Θ r - r ∈ 2R` for all `r : R`, then `minusProjAut`
acts trivially modulo `aMinusIdeal z`. -/
theorem minusProjAut_sub_self_mem_aMinusIdeal (Θ : R ≃+* R) (hΘz : Θ z = z)
    (hΘ2 : ∀ r : R, ∃ d : R, Θ r - r = 2 * d) (b : MinusProjRing z) :
    minusProjAut z Θ hΘz b - b ∈ aMinusIdeal z := by
  obtain ⟨r, rfl⟩ := toMinusProj_surjective z b; obtain ⟨d, hd⟩ := hΘ2 r
  rw [minusProjAut_toMinusProj, ← map_sub, hd, map_mul, map_ofNat]
  exact two_mul_mem_aMinusIdeal (toMinusProj z d)

private lemma symm_two_div_of_two_div (Θ : R ≃+* R)
    (hΘ2 : ∀ r : R, ∃ d : R, Θ r - r = 2 * d) (r : R) : ∃ d : R, Θ.symm r - r = 2 * d := by
  obtain ⟨d, hd⟩ := hΘ2 (Θ.symm r); rw [Θ.apply_symm_apply] at hd
  exact ⟨-d, by rw [mul_neg, ← hd]; abel⟩

/-- **Central-involution automorphism gluing**: given `Θ : R ≃+* R` on an additively torsion-free
ring `R` with `Θ z = z` and `∀ r, ∃ d, Θ r - r = 2 * d`, `(RingEquiv.refl _, minusProjAut z Θ hΘz)`
glues along `centralInvolutionPullbackEquiv z` to an automorphism of `R`. -/
noncomputable def glueCentralInvolutionAut [IsAddTorsionFree R] (Θ : R ≃+* R) (hΘz : Θ z = z)
    (hΘ2 : ∀ r : R, ∃ d : R, Θ r - r = 2 * d) : R ≃+* R :=
  (centralInvolutionPullbackEquiv z).glueViaPullback
    (RingEquiv.refl (PlusProjRing z)) (minusProjAut z Θ hΘz)
    (fun _ y hxy ↦ by
      rw [RingEquiv.refl_apply, hxy, minusQuotientToPlusQuotient_apply,
        minusQuotientToPlusQuotient_apply]
      congr 1; rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← neg_sub]
      exact (aMinusIdeal z).neg_mem (minusProjAut_sub_self_mem_aMinusIdeal z Θ hΘz hΘ2 y))
    (fun _ y hxy ↦ by
      have hsymm_z : Θ.symm z = z := Θ.injective (by rw [Θ.apply_symm_apply, hΘz])
      rw [RingEquiv.symm_refl, RingEquiv.refl_apply, hxy, minusProjAut_symm,
        minusQuotientToPlusQuotient_apply, minusQuotientToPlusQuotient_apply]
      congr 1; rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← neg_sub]
      exact (aMinusIdeal z).neg_mem (minusProjAut_sub_self_mem_aMinusIdeal z Θ.symm hsymm_z
        (symm_two_div_of_two_div Θ hΘ2) y))

@[simp, grind =] theorem toPlusProj_glueCentralInvolutionAut [IsAddTorsionFree R]
    (Θ : R ≃+* R) (hΘz : Θ z = z) (hΘ2 : ∀ r : R, ∃ d : R, Θ r - r = 2 * d) (r : R) :
    toPlusProj z (glueCentralInvolutionAut z Θ hΘz hΘ2 r) = toPlusProj z r := by
  rw [← pullbackFst_centralInvolutionPullbackEquiv z (glueCentralInvolutionAut z Θ hΘz hΘ2 r),
    glueCentralInvolutionAut, RingEquiv.pullbackFst_glueViaPullback,
    pullbackFst_centralInvolutionPullbackEquiv, RingEquiv.refl_apply]

@[simp, grind =] theorem toMinusProj_glueCentralInvolutionAut [IsAddTorsionFree R]
    (Θ : R ≃+* R) (hΘz : Θ z = z) (hΘ2 : ∀ r : R, ∃ d : R, Θ r - r = 2 * d) (r : R) :
    toMinusProj z (glueCentralInvolutionAut z Θ hΘz hΘ2 r) =
      minusProjAut z Θ hΘz (toMinusProj z r) := by
  rw [← pullbackSnd_centralInvolutionPullbackEquiv z (glueCentralInvolutionAut z Θ hΘz hΘ2 r),
    glueCentralInvolutionAut, RingEquiv.pullbackSnd_glueViaPullback,
    pullbackSnd_centralInvolutionPullbackEquiv]

/-- Rational tensor formula `ratInclude R (λ r) = e_+ * ratInclude R r + e_- * ratInclude R (Θ r)`.
-/
theorem ratInclude_glueCentralInvolutionAut [IsAddTorsionFree R]
    (Θ : R ≃+* R) (hΘz : Θ z = z) (hΘ2 : ∀ r : R, ∃ d : R, Θ r - r = 2 * d) (r : R) :
    ratInclude R (glueCentralInvolutionAut z Θ hΘz hΘ2 r) =
      plusIdempotent z * ratInclude R r + minusIdempotent z * ratInclude R (Θ r) := by
  rw [← val_toPlusProj_add_val_toMinusProj z (glueCentralInvolutionAut z Θ hΘz hΘ2 r),
    toPlusProj_glueCentralInvolutionAut, toMinusProj_glueCentralInvolutionAut,
    minusProjAut_toMinusProj, val_toPlusProj_apply, val_toMinusProj_apply]

/-- Integral formula `2 * λ r = (1 + z) * r + (1 - z) * Θ r` in `R`. -/
theorem two_mul_glueCentralInvolutionAut [IsAddTorsionFree R]
    (Θ : R ≃+* R) (hΘz : Θ z = z) (hΘ2 : ∀ r : R, ∃ d : R, Θ r - r = 2 * d) (r : R) :
    2 * glueCentralInvolutionAut z Θ hΘz hΘ2 r = (1 + z) * r + (1 - z) * Θ r := by
  apply ratInclude_injective R
  rw [ratInclude_two_mul, ratInclude_glueCentralInvolutionAut, smul_add, ← smul_mul_assoc,
    ← smul_mul_assoc, two_nsmul_plusIdempotent, two_nsmul_minusIdempotent, ← map_mul, ← map_mul,
    ← map_add]

/-- **Uniqueness of `glueCentralInvolutionAut`**: any `φ' : R ≃+* R` acting as the identity on
`toPlusProj z` and as `minusProjAut z Θ hΘz` on `toMinusProj z` equals
`glueCentralInvolutionAut z Θ hΘz hΘ2`. -/
theorem eq_glueCentralInvolutionAut [IsAddTorsionFree R]
    (Θ : R ≃+* R) (hΘz : Θ z = z) (hΘ2 : ∀ r : R, ∃ d : R, Θ r - r = 2 * d) {φ' : R ≃+* R}
    (hplus : ∀ r : R, toPlusProj z (φ' r) = toPlusProj z r)
    (hminus : ∀ r : R, toMinusProj z (φ' r) = minusProjAut z Θ hΘz (toMinusProj z r)) :
    φ' = glueCentralInvolutionAut z Θ hΘz hΘ2 :=
  RingEquiv.eq_glueViaPullback (centralInvolutionPullbackEquiv z) _ _ _ _
    (fun r ↦ by simp [hplus r]) (fun r ↦ by simp [hminus r])
end CornerStructure
end ProjectionRings
end Ring

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

namespace MonoidAlgebra
section PullbackWitnesses

private lemma card_top_multiplicative_zmod_two_aux :
    Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) = 2 := by
  rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]; decide

/-- `Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) = 2`. -/
theorem card_top_multiplicative_zmod_two :
    Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) = 2 :=
  card_top_multiplicative_zmod_two_aux

/-- Positive `[Nontrivial]` witness: the mod-`|Y|` corner ring in the normal-subgroup pullback of
`MonoidAlgebra ℤ (Multiplicative (ZMod 2))` at `Y = ⊤` is nontrivial. -/
theorem nontrivial_modCard_top_zmod_two :
    Nontrivial
      (MonoidAlgebra (ZMod (Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2)))))
        (Multiplicative (ZMod 2) ⧸ (⊤ : Subgroup (Multiplicative (ZMod 2))))) := by
  have : Fact (1 < Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2)))) :=
    ⟨by rw [card_top_multiplicative_zmod_two]; decide⟩
  infer_instance

/-- Local `Fintype` instance on `(⊤ : Subgroup (Multiplicative (ZMod 2)))` for witness checks. -/
local instance instPullbackFintypeTopZModTwo :
    Fintype (⊤ : Subgroup (Multiplicative (ZMod 2))) :=
  Fintype.ofEquiv (Multiplicative (ZMod 2)) Subgroup.topEquiv.symm.toEquiv

/-- Positive `[Nontrivial]` witness: `normalSubgroupPullbackEquiv` realizes
`MonoidAlgebra ℤ (Multiplicative (ZMod 2))` as a nontrivial fiber product over `ZMod 2`. -/
theorem nontrivial_normalSubgroupPullback_zmod_two :
    Nontrivial
      ((quotientModCardRingHom (⊤ : Subgroup (Multiplicative (ZMod 2)))).pullback
        (normQuotientToModCardRingHom (⊤ : Subgroup (Multiplicative (ZMod 2))))) :=
  (normalSubgroupPullbackEquiv
    (⊤ : Subgroup (Multiplicative (ZMod 2)))).symm.toEquiv.nontrivial

/-- Any central involution `g ∈ Set.center G` (`g ^ 2 = 1`) in a group `G` yields a central
involution `single g 1` in `MonoidAlgebra R G` over any semiring `R`. -/
theorem isCentralInvolution_single (R : Type*) [Semiring R] {G : Type*} [Group G]
    {g : G} (hg_cent : g ∈ Set.center G) (hg_sq : g ^ 2 = 1) :
    Ring.IsCentralInvolution (single g (1 : R)) where
  mem_center := _root_.Semigroup.mem_center_iff.mpr fun x ↦ by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => rw [add_mul, mul_add, ha, hb]
    | single h r =>
      rw [single_mul_single, single_mul_single, mul_one, one_mul,
        _root_.Semigroup.mem_center_iff.mp hg_cent h]
  sq_eq_one := by rw [sq, single_mul_single, one_mul, ← sq, hg_sq, one_def]

/-- Local central-involution witness for `single (Multiplicative.ofAdd 1) 1` in `ℤ[C₂]`. -/
local instance instPullbackCentralInvolutionSingleOfAddOne :
    Ring.IsCentralInvolution (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ)) :=
  isCentralInvolution_single ℤ (_root_.Semigroup.mem_center_iff.mpr fun x ↦ mul_comm x _)
    (by decide)

/-- Positive `[Nontrivial]` witness: `PlusProjRing` at the generator of `C₂` inside
`ℚ ⊗[ℤ] MonoidAlgebra ℤ (Multiplicative (ZMod 2))` is nontrivial. -/
theorem nontrivial_plusProjRing_zmod_two :
    Nontrivial (Ring.PlusProjRing (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ))) := by
  let z : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) :=
    single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ)
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have h2 := congrArg (fun a : Ring.PlusProjRing z ↦ ((2 : Ring.PlusProjRing z) * a).val) h10
  rw [Ring.PlusProjRing.val_two_mul, mul_zero, Ring.PlusProjRing.val_zero,
    Ring.PlusProjRing.val_one, Ring.two_nsmul_plusIdempotent, ← map_zero (Ring.ratInclude _)] at h2
  have hc := congrArg (fun w : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) ↦ w.coeff 1)
    (Ring.ratInclude_injective _ h2)
  simp [one_def, coeff_add, coeff_single, TauCeti.one_ne_ofAdd_one] at hc

/-- Positive `[Nontrivial]` witness: `MinusProjRing` at the generator of `C₂` inside
`ℚ ⊗[ℤ] MonoidAlgebra ℤ (Multiplicative (ZMod 2))` is nontrivial. -/
theorem nontrivial_minusProjRing_zmod_two :
    Nontrivial (Ring.MinusProjRing (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ))) := by
  let z : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) :=
    single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ)
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have h2 := congrArg (fun b : Ring.MinusProjRing z ↦ ((2 : Ring.MinusProjRing z) * b).val) h10
  rw [Ring.MinusProjRing.val_two_mul, mul_zero, Ring.MinusProjRing.val_zero,
    Ring.MinusProjRing.val_one, Ring.two_nsmul_minusIdempotent,
    ← map_zero (Ring.ratInclude _)] at h2
  have hc := congrArg (fun w : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) ↦ w.coeff 1)
    (Ring.ratInclude_injective _ h2)
  simp [one_def, coeff_sub, coeff_single, TauCeti.one_ne_ofAdd_one] at hc

/-- Sharpness witness on `ℤ[C₂]`: at `z = single (Multiplicative.ofAdd 1) 1`, the inclusion
`2R ∩ R_+ ⊆ 2 R_+` is strict (`1 + z ∈ 2 R_+ \ 2R`). -/
theorem ratInclude_two_mul_inter_range_plusProjRing_ne_two_mul_zmod_two :
    ({x : ℚ ⊗[ℤ] MonoidAlgebra ℤ (Multiplicative (ZMod 2)) |
        ∃ r, x = Ring.ratInclude _ (2 * r)} ∩
      Set.range (Subtype.val :
        Ring.PlusProjRing (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ)) → _)) ≠
      {x | ∃ a : Ring.PlusProjRing (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ)),
        x = ((2 : Ring.PlusProjRing
          (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ))) * a).val} := by
  let z : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) :=
    single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ)
  intro heq
  have hmem_rhs : Ring.ratInclude _ (1 + z) ∈
      {x | ∃ a : Ring.PlusProjRing z, x = ((2 : Ring.PlusProjRing z) * a).val} :=
    ⟨1, by rw [Ring.PlusProjRing.val_two_mul, Ring.PlusProjRing.val_one,
      Ring.two_nsmul_plusIdempotent]⟩
  rw [← heq] at hmem_rhs; obtain ⟨⟨r, hr⟩, -⟩ := hmem_rhs
  have hc := congrArg (fun w : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) ↦ w.coeff 1)
    (Ring.ratInclude_injective _ hr)
  have hlhs : (1 + z).coeff 1 = 1 := by
    simp [z, one_def, coeff_add, coeff_single, TauCeti.one_ne_ofAdd_one]
  have hrhs : (2 * r).coeff 1 = 2 * r.coeff 1 := by
    rw [two_mul, coeff_add, add_apply]; ring
  omega
end PullbackWitnesses
end MonoidAlgebra

namespace Ideal

/-- Sharpness witness: on `ℤ` with `U = V = Ideal.span {(2 : ℤ)}`, `U ⊓ V ≠ ⊥`. -/
theorem span_two_inf_span_two_ne_bot :
    (Ideal.span {(2 : ℤ)} ⊓ Ideal.span {(2 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
  rw [inf_idem]; intro hbot
  have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸ Ideal.mem_span_singleton_self (2 : ℤ)
  rw [Submodule.mem_bot] at h2; omega

/-- Sharpness counterexample to `Ideal.equivPullbackOfInfEqBot` when `U ⊓ V = ⊥` is omitted:
on `ℤ` with `U = V = Ideal.span {(2 : ℤ)}`, the diagonal map `ℤ →+* (ℤ ⧸ U) × (ℤ ⧸ V)` is not
injective (`2 ≠ 0` maps to `(0, 0)`). -/
theorem not_injective_quotientMk_prod_span_two :
    ¬ Function.Injective
      ((Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})).prod
        (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}))) := by
  intro hinj
  let π : ℤ →+* ℤ ⧸ Ideal.span {(2 : ℤ)} := Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})
  have h0 : π 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self 2)
  have h20 : (π.prod π) 2 = (π.prod π) 0 := by
    rw [RingHom.prod_apply, RingHom.prod_apply, h0, map_zero]
  exact (by decide : (2 : ℤ) ≠ 0) (hinj h20)

end Ideal
