/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.AlgebraicGeometry.Variety.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.Nullstellensatz
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.ComparableCover
import TauCeti.AlgebraicGeometry.AffineScheme.Factorial
import TauCeti.AlgebraicGeometry.AffineScheme.Factorization
import TauCeti.AlgebraicGeometry.AffineScheme.PrimesOver
import TauCeti.AlgebraicGeometry.AffineScheme.PullbackOpen
import TauCeti.AlgebraicGeometry.AffineScheme.RelativeHom
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.Topology.Constructible.Jacobson

/-!
# Generic Isomorphism of Injective Dominant Morphisms in Characteristic Zero

Over an algebraically closed field `K` of characteristic zero, any dominant `K`-morphism `f : X ⟶ Y`
between algebraic varieties over `K` that is injective on closed points restricts to an isomorphism
`f ∣_ U : (f ⁻¹ᵁ U).toScheme ⟶ U` over a dense open subscheme `U ⊆ Y`. We establish the
closed-point Chevalley bridge in arbitrary characteristic, prove the affine and global generic
isomorphism theorems in characteristic zero, and construct non-degenerate characteristic-zero and
characteristic-two witnesses.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.specLocalizationAwayXHom`: canonical open immersion
  `Spec (Localization.Away X) ⟶ Spec K[X]` over `K = AlgebraicClosure ℚ`.
* `AlgebraicGeometry.Scheme.Hom.specRelativeFrobeniusPolyZModTwo`: `K`-linear relative Frobenius
  endomorphism `X ↦ X²` on the affine line over `K = AlgebraicClosure (ZMod 2)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isClosed_image_closedPoint`,
  `AlgebraicGeometry.Scheme.Hom.image_inter_closedPoints_of_isConstructible`: closed-point Chevalley
  bridge over an arbitrary algebraically closed field.
* `AlgebraicGeometry.Scheme.Hom.exists_basicOpen_isIso_specMap_of_injOn_closedPoints`,
  `AlgebraicGeometry.Scheme.Hom.exists_dense_isIso_morphismRestrict_of_injOn_closedPoints`: affine
  and global generic isomorphism theorems in characteristic zero.
* `AlgebraicGeometry.Scheme.Hom.specLocalizationAwayXHom_def`,
  `AlgebraicGeometry.Scheme.Hom.not_isIso_specLocalizationAwayXHom`,
  `AlgebraicGeometry.Scheme.Hom.injOn_closedPoints_and_exists_dense_isIso_specLocalizationAwayXHom`:
  characteristic-zero witness separating generic isomorphism from global isomorphism.
* `AlgebraicGeometry.Scheme.Hom.specRelativeFrobeniusPolyZModTwo_def`,
  `AlgebraicGeometry.Scheme.Hom.isDominant_and_injOn_closedPoints_specRelativeFrobeniusPolyZModTwo`:
  characteristic-two relative Frobenius sharpness witness showing `[CharZero K]` is necessary.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, Graduate Texts in Mathematics 21, Springer, 1975,
  §§4.6–4.7, doi:10.1007/978-1-4684-9443-3, ISBN 9781468494457.
* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer, 1991,
  §§AG.10–AG.17, doi:10.1007/978-1-4612-0941-6, ISBN 9781461269540.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  Chapter II, §§3–4, doi:10.1007/978-1-4757-3849-0, ISBN 0-387-90244-9.
* H. Kraft, *Geometrische Methoden in der Invariantentheorie*, Aspekte der Mathematik D1, Vieweg,
  1984, Appendix 1.
* Klaus Bongartz, *On normal forms for the similarity classes of matrices and pairs of
  matrices*, arXiv:2502.10926 (2025) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-! ### Closed-point Chevalley bridge over algebraically closed fields -/

private lemma nonempty_inter_closed_inter_closedPoints {Z : Type*} [TopologicalSpace Z]
    [JacobsonSpace Z] {S C : Set Z} (hS : Topology.IsConstructible S) (hC : IsClosed C)
    (hne : (S ∩ C).Nonempty) : (S ∩ C ∩ closedPoints Z).Nonempty := by
  induction S, hS using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun _ hs _ ht ↦ ⟨hs.1.union ht.1, hs.2.union ht.2⟩,
      fun _ hs _ ht ↦ ⟨hs.1.inter ht.1, hs.2.inter_isOpen ht.2 ht.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty, .empty⟩
  | top_mem => exact ⟨isOpen_univ, .univ⟩
  | sdiff U hU V hV =>
    exact _root_.nonempty_inter_closedPoints hne
      ((hU.1.isLocallyClosed.inter hV.1.isClosed_compl.isLocallyClosed).inter hC.isLocallyClosed)
  | sup s _ t _ hs ht =>
    obtain ⟨z, hz | hz, hzC⟩ := hne
    · obtain ⟨w, ⟨hw, hwC⟩, hwc⟩ := hs ⟨z, hz, hzC⟩
      exact ⟨w, ⟨Or.inl hw, hwC⟩, hwc⟩
    · obtain ⟨w, ⟨hw, hwC⟩, hwc⟩ := ht ⟨z, hz, hzC⟩
      exact ⟨w, ⟨Or.inr hw, hwC⟩, hwc⟩

/-- Any `K`-morphism from a scheme locally of finite type over an algebraically closed field `K`
maps closed points to closed points. -/
theorem isClosed_image_closedPoint {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of K))] {x : X} (hx : x ∈ closedPoints X) :
    f x ∈ closedPoints Y := by
  have hx' : IsClosed ({x} : Set X) := mem_closedPoints_iff.mp hx
  have hsec : (pointOfClosedPoint (X ↘ Spec (.of K)) x hx' ≫ f) ≫ (Y ↘ Spec (.of K)) = 𝟙 _ := by
    rw [Category.assoc, comp_over f (Spec (.of K)), pointOfClosedPoint_comp]
  have hp := (Scheme.Hom.comp_apply (pointOfClosedPoint (X ↘ Spec (.of K)) x hx') f _).trans
    (congrArg f (pointOfClosedPoint_apply (X ↘ Spec (.of K)) x hx' (IsLocalRing.closedPoint K)))
  exact mem_closedPoints_iff.mpr (hp ▸ TauCeti.AlgebraicGeometry.isClosed_singleton_of_section hsec)

/-- For a `K`-morphism `f : X ⟶ Y` with `X` locally of finite type over an algebraically closed
field `K`, the closed points of the image of any constructible subset `S ⊆ X` coincide with the
image of `S ∩ closedPoints X`. -/
theorem image_inter_closedPoints_of_isConstructible {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of K))] {S : Set X} (hS : Topology.IsConstructible S) :
    (f '' S) ∩ closedPoints Y = f '' (S ∩ closedPoints X) := by
  ext y
  refine ⟨?_, fun ⟨x, ⟨hxS, hxc⟩, hxy⟩ ↦
    ⟨⟨x, hxS, hxy⟩, hxy ▸ isClosed_image_closedPoint (K := K) f hxc⟩⟩
  rintro ⟨⟨x, hxS, rfl⟩, hyc⟩
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of K))
  obtain ⟨x', ⟨hx'S, hx'f⟩, hx'c⟩ := nonempty_inter_closed_inter_closedPoints hS
    ((mem_closedPoints_iff.mp hyc).preimage f.continuous) ⟨x, hxS, rfl⟩
  exact ⟨x', ⟨hx'S, hx'c⟩, hx'f⟩

/-! ### Nullstellensatz, integral extensions, and `K`-algebra homomorphisms -/

private lemma algHom_eq_of_ker_eq {K : Type u} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    {ψ₁ ψ₂ : R →ₐ[K] K} (h : RingHom.ker ψ₁.toRingHom = RingHom.ker ψ₂.toRingHom) : ψ₁ = ψ₂ := by
  ext r
  have hr : r - algebraMap K R (ψ₁ r) ∈ RingHom.ker ψ₁.toRingHom := by simp [RingHom.mem_ker]
  rw [h, RingHom.mem_ker] at hr
  exact (sub_eq_zero.mp (by simpa using hr : ψ₂ r - ψ₁ r = 0)).symm

private lemma ker_algHom_isMaximal {K : Type u} [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (ψ : R →ₐ[K] K) : (RingHom.ker ψ.toRingHom).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective ψ.toRingHom fun k ↦ ⟨algebraMap K R k, ψ.commutes k⟩

private lemma exists_algHom_of_isMaximal {K : Type u} [Field K] [IsAlgClosed K] {R : Type u}
    [CommRing R] [Algebra K R] [Algebra.FiniteType K R] (𝔪 : Ideal R) [𝔪.IsMaximal] :
    ∃ ψ : R →ₐ[K] K, RingHom.ker ψ.toRingHom = 𝔪 := by
  let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType K R›
  have hint_hom := MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing
    ((Ideal.Quotient.mkₐ K 𝔪).comp g).toRingHom (Ideal.Quotient.mk_surjective.comp hg)
  have hcomp_eq : (((Ideal.Quotient.mkₐ K 𝔪).comp g).toRingHom.comp MvPolynomial.C) =
      algebraMap K (R ⧸ 𝔪) := by ext k; simp
  rw [hcomp_eq] at hint_hom
  have : Algebra.IsAlgebraic K (R ⧸ 𝔪) := (⟨hint_hom⟩ : Algebra.IsIntegral K _).isAlgebraic
  refine ⟨(IsAlgClosed.lift : (R ⧸ 𝔪) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K 𝔪), ?_⟩
  ext r; simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

private lemma finiteType_localization_away {K : Type u} [CommRing K] {R : Type u} [CommRing R]
    [Algebra K R] [Algebra.FiniteType K R] (h : R) : Algebra.FiniteType K (Localization.Away h) :=
  Algebra.FiniteType.trans ‹Algebra.FiniteType K R›
    (RingHom.finiteType_algebraMap.mp (RingHom.finiteType_holdsForLocalizationAway _ h))

private lemma awayMap_injective_of_injective {R S : Type u} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Injective f) (h : R) :
    Function.Injective (Localization.awayMap f h) := by
  have : IsLocalization (Submonoid.map f (Submonoid.powers h)) (Localization.Away (f h)) := by
    rw [Submonoid.map_powers]; infer_instance
  exact IsLocalization.map_injective_of_injective (Submonoid.powers h) (Localization.Away h)
    (Localization.Away (f h)) hf

private lemma isScalarTower_localizationAway_awayMap {K R S : Type u} [CommRing K] [CommRing R]
    [CommRing S] [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (a : R) :
    let _ : Algebra (Localization.Away a) (Localization.Away (f.toRingHom a)) :=
      (Localization.awayMap f.toRingHom a).toAlgebra
    IsScalarTower K (Localization.Away a) (Localization.Away (f.toRingHom a)) := by
  let _ : Algebra (Localization.Away a) (Localization.Away (f.toRingHom a)) :=
    (Localization.awayMap f.toRingHom a).toAlgebra
  refine .of_algebraMap_eq fun k ↦ ?_
  change algebraMap K (Localization.Away (f.toRingHom a)) k =
    Localization.awayMap f.toRingHom a (algebraMap R (Localization.Away a) (algebraMap K R k))
  rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
  change _ = algebraMap S (Localization.Away (f.toRingHom a)) (f (algebraMap K R k))
  rw [f.commutes]
  exact IsScalarTower.algebraMap_apply K S (Localization.Away (f.toRingHom a)) k

private lemma exists_algHom_ne_zero {K : Type u} [Field K] [IsAlgClosed K] {A : Type u}
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] {a : A} (ha : a ≠ 0) :
    ∃ α : A →ₐ[K] K, α a ≠ 0 := by
  have : Nontrivial (Localization.Away a) := (IsLocalization.injective (Localization.Away a)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha))).nontrivial
  have : Algebra.FiniteType K (Localization.Away a) := finiteType_localization_away a
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (Localization.Away a)
  obtain ⟨ψ, -⟩ := exists_algHom_of_isMaximal (K := K) 𝔪
  exact ⟨ψ.comp (IsScalarTower.toAlgHom K A (Localization.Away a)),
    ((IsLocalization.Away.algebraMap_isUnit a).map ψ.toRingHom).ne_zero⟩

private lemma exists_algHom_ext_of_isIntegral {K : Type u} [Field K] [IsAlgClosed K]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S]
    [IsScalarTower K R S] [Algebra.FiniteType K S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) (γ : R →ₐ[K] K) :
    ∃ ψ : S →ₐ[K] K, ψ.comp (IsScalarTower.toAlgHom K R S) = γ := by
  let 𝔪 : Ideal R := RingHom.ker γ.toRingHom
  have h𝔪 : 𝔪.IsMaximal := ker_algHom_isMaximal γ
  obtain ⟨𝔓, h𝔓_max, h𝔓_over⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral 𝔪
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  obtain ⟨ψ, hψ_ker⟩ := exists_algHom_of_isMaximal (K := K) 𝔓
  refine ⟨ψ, algHom_eq_of_ker_eq (Ideal.ext fun r ↦ ?_)⟩
  rw [RingHom.mem_ker]
  change ψ.toRingHom (algebraMap R S r) = 0 ↔ r ∈ 𝔪
  rw [← RingHom.mem_ker, hψ_ker, ← Ideal.mem_comap, ← Ideal.under_def, h𝔓_over]

private lemma algHom_eq_of_injOn_closedPoints {K : Type u} [Field K] {A B : Type u}
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B)
    (hinj : Set.InjOn (Spec.map (CommRingCat.ofHom φ.toRingHom)) (closedPoints (Spec (.of B))))
    {ψ₁ ψ₂ : B →ₐ[K] K} (hcomp : ψ₁.comp φ = ψ₂.comp φ) : ψ₁ = ψ₂ := by
  let p₁ : Spec (.of B) := ⟨RingHom.ker ψ₁.toRingHom, (ker_algHom_isMaximal ψ₁).isPrime⟩
  let p₂ : Spec (.of B) := ⟨RingHom.ker ψ₂.toRingHom, (ker_algHom_isMaximal ψ₂).isPrime⟩
  have hp₁ := mem_closedPoints_iff.mpr
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal p₁).mpr (ker_algHom_isMaximal ψ₁))
  have hp₂ := mem_closedPoints_iff.mpr
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal p₂).mpr (ker_algHom_isMaximal ψ₂))
  refine algHom_eq_of_ker_eq (congrArg PrimeSpectrum.asIdeal (hinj hp₁ hp₂ (PrimeSpectrum.ext ?_)))
  ext a
  rw [congrArg PrimeSpectrum.asIdeal (Spec.map_apply (CommRingCat.ofHom φ.toRingHom) p₁),
    congrArg PrimeSpectrum.asIdeal (Spec.map_apply (CommRingCat.ofHom φ.toRingHom) p₂)]
  change (ψ₁.comp φ) a = 0 ↔ (ψ₂.comp φ) a = 0
  rw [hcomp]

private lemma exists_away_isIntegral_of_isAlgebraic {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S] [Algebra.FiniteType R S] [Algebra.IsAlgebraic R S] :
    ∃ h : R, h ≠ 0 ∧
      ∀ ⦃a : R⦄, a ≠ 0 → h ∣ a → (Localization.awayMap (algebraMap R S) a).IsIntegral := by
  classical
  obtain ⟨T, hT⟩ := ‹Algebra.FiniteType R S›
  choose p hp_ne hp_eval using fun s : T ↦ Algebra.IsAlgebraic.isAlgebraic (R := R) (s : S)
  refine ⟨∏ s : T, (p s).leadingCoeff,
    Finset.prod_ne_zero_iff.mpr fun s _ ↦ Polynomial.leadingCoeff_ne_zero.mpr (hp_ne s),
    fun {a} ha hdvd ↦ ?_⟩
  let Ra := Localization.Away a
  let Sa := Localization.Away (algebraMap R S a)
  let _ : Algebra Ra Sa := (Localization.awayMap (algebraMap R S) a).toAlgebra
  have : IsScalarTower R Ra Sa := .of_algebraMap_eq fun r ↦ by
    change algebraMap R Sa r = Localization.awayMap (algebraMap R S) a (algebraMap R Ra r)
    rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq,
      IsScalarTower.algebraMap_apply R S Sa]
  have hinjRa : Function.Injective (algebraMap R Ra) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha))
  have : Nontrivial Ra := hinjRa.nontrivial
  have hT_int : ∀ s ∈ (T : Set S), _root_.IsIntegral Ra (algebraMap S Sa s) := fun s hs ↦ by
    let st : T := ⟨s, hs⟩
    obtain ⟨q, hq⟩ :=
      (Finset.dvd_prod_of_mem (fun x : T ↦ (p x).leadingCoeff) (Finset.mem_univ st)).trans hdvd
    let u : Ra := algebraMap R Ra q * IsLocalization.Away.invSelf a
    have hu : algebraMap R Ra (p st).leadingCoeff * u = 1 := by
      rw [show algebraMap R Ra (p st).leadingCoeff * u =
        algebraMap R Ra ((p st).leadingCoeff * q) * IsLocalization.Away.invSelf a by
          simp [u, mul_assoc], ← hq, IsLocalization.Away.mul_invSelf]
    refine ⟨(p st).map (algebraMap R Ra) * Polynomial.C u,
      Polynomial.monic_mul_C_of_leadingCoeff_mul_eq_one
        (by rwa [Polynomial.leadingCoeff_map_of_injective hinjRa]), ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_map, show (algebraMap Ra Sa).comp (algebraMap R Ra) =
      (algebraMap S Sa).comp (algebraMap R S) from
        RingHom.ext fun r ↦ (IsScalarTower.algebraMap_apply R Ra Sa r).symm,
      ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hp_eval st, map_zero, zero_mul]
  have hS_int : ∀ b : S, _root_.IsIntegral Ra (algebraMap S Sa b) := fun b ↦ by
    induction (hT ▸ Algebra.mem_top : b ∈ Algebra.adjoin R (T : Set S)) using
      Algebra.adjoin_induction with
    | mem x hx => exact hT_int x hx
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply R S Sa, IsScalarTower.algebraMap_apply R Ra Sa]
      exact isIntegral_algebraMap
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy
  intro z
  obtain ⟨⟨b, _, n, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (algebraMap R S a)) z
  have h1 : algebraMap S Sa (algebraMap R S a) *
      algebraMap Ra Sa (IsLocalization.Away.invSelf a) = 1 := by
    rw [← IsScalarTower.algebraMap_apply R S Sa, IsScalarTower.algebraMap_apply R Ra Sa,
      ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hpow : algebraMap S Sa (algebraMap R S a ^ n) *
      algebraMap Ra Sa (IsLocalization.Away.invSelf a ^ n) = 1 := by
    rw [map_pow, map_pow, ← mul_pow, h1, one_pow]
  change _root_.IsIntegral Ra z
  rw [show z = algebraMap S Sa b * algebraMap Ra Sa (IsLocalization.Away.invSelf a ^ n) by
    rw [← hz, mul_assoc, hpow, mul_one]]
  exact (hS_int b).mul isIntegral_algebraMap

/-! ### Step 2: Algebraic fraction-field extension from closed-point injectivity -/

private lemma exists_two_eval_ne_zero {K : Type u} [Field K] [IsAlgClosed K] {σ : Type u}
    (i₀ : σ) {H : MvPolynomial σ K} (hH : H ≠ 0) :
    ∃ v₁ v₂ : σ → K, v₁ i₀ ≠ v₂ i₀ ∧ MvPolynomial.eval v₁ H ≠ 0 ∧ MvPolynomial.eval v₂ H ≠ 0 := by
  classical
  obtain ⟨v₁, hv₁⟩ := not_forall.mp fun hall : ∀ v, MvPolynomial.eval v H = 0 ↦
    hH (MvPolynomial.funext fun v ↦ by simp [hall v])
  let g : Polynomial K := MvPolynomial.eval₂ Polynomial.C
    (Function.update (fun i ↦ Polynomial.C (v₁ i)) i₀ Polynomial.X) H
  have hgeval : ∀ k : K, g.eval k = MvPolynomial.eval (Function.update v₁ i₀ k) H := fun k ↦ by
    change (Polynomial.evalRingHom k).comp (MvPolynomial.eval₂Hom Polynomial.C
      (Function.update (fun i ↦ Polynomial.C (v₁ i)) i₀ Polynomial.X)) H = _
    congr 1
    ext x
    · simp
    · by_cases hx : x = i₀ <;> simp [hx]
  have hg_ne : g ≠ 0 := fun hg0 ↦ hv₁ (by
    have h1 := hgeval (v₁ i₀)
    rwa [Function.update_eq_self, hg0, Polynomial.eval_zero, eq_comm] at h1)
  obtain ⟨k₂, hk₂⟩ := Infinite.exists_notMem_finset (insert (v₁ i₀) g.roots.toFinset)
  simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots hg_ne,
    Polynomial.IsRoot.def, not_or] at hk₂
  exact ⟨v₁, Function.update v₁ i₀ k₂, by rw [Function.update_self]; exact Ne.symm hk₂.1, hv₁,
    by rw [← hgeval k₂]; exact hk₂.2⟩

private lemma isAlgebraic_of_injOn_closedPoints {K : Type u} [Field K] [IsAlgClosed K]
    {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (φ : A →ₐ[K] B) (hφ : Function.Injective φ)
    (hinj : Set.InjOn (Spec.map (CommRingCat.ofHom φ.toRingHom)) (closedPoints (Spec (.of B)))) :
    let _ : Algebra A B := φ.toRingHom.toAlgebra; Algebra.IsAlgebraic A B := by
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have : IsScalarTower K A B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hφ
  have : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType K A B
  -- Step 1: Choose a finite generating set and extract a transcendence basis `t` of `B / A`.
  obtain ⟨S, hS⟩ := ‹Algebra.FiniteType A B›
  have : Algebra.IsAlgebraic (Algebra.adjoin A (S : Set B)) B :=
    ⟨fun b ↦ ⟨Polynomial.X - Polynomial.C ⟨b, hS ▸ Algebra.mem_top⟩,
      (Polynomial.monic_X_sub_C _).ne_zero, by simp⟩⟩
  obtain ⟨t, -, ht⟩ := exists_isTranscendenceBasis_subset (R := A) (A := B) (S : Set B)
  by_cases ht_emp : t = ∅
  · have halg0 := ht.isAlgebraic
    rw [show Set.range ((↑) : t → B) = ∅ by simp [ht_emp], Algebra.adjoin_empty] at halg0
    have : Algebra.IsAlgebraic A (⊥ : Subalgebra A B) :=
      (⟨fun ⟨_, hx⟩ ↦ by obtain ⟨a, rfl⟩ := Algebra.mem_bot.mp hx; exact isIntegral_algebraMap⟩ :
        Algebra.IsIntegral A (⊥ : Subalgebra A B)).isAlgebraic
    exact Algebra.IsAlgebraic.trans A (⊥ : Subalgebra A B) B
  · -- Step 2: If `t` is nonempty, localize `A[t] ↪ B` to an integral extension `(A[t])_h₀ ↪ B_h₀`.
    exfalso
    obtain ⟨t₀, ht₀⟩ := Set.ne_empty_iff_nonempty.mp ht_emp
    let R₀ : Subalgebra A B := Algebra.adjoin A (Set.range ((↑) : t → B))
    have : Algebra.IsAlgebraic R₀ B := ht.isAlgebraic
    have : Algebra.FiniteType R₀ B := Algebra.FiniteType.of_restrictScalars_finiteType A R₀ B
    obtain ⟨h₀, hh₀, hint_all⟩ := exists_away_isIntegral_of_isAlgebraic (R := R₀) (S := B)
    have hint := hint_all hh₀ dvd_rfl
    let e : MvPolynomial t A ≃ₐ[A] R₀ := ht.1.aevalEquiv
    let H : MvPolynomial t A := e.symm h₀
    have hH : H ≠ 0 := fun h0 ↦ hh₀ (by simpa [H] using congrArg e h0)
    obtain ⟨m, hm⟩ : ∃ m, H.coeff m ≠ 0 := by
      by_contra! hall
      exact hH (MvPolynomial.ext _ _ fun m ↦ by simp [hall m])
    -- Step 3: Specialize `A →ₐ[K] K` with `H ≠ 0` and pick two points `v₁ t₀ ≠ v₂ t₀`.
    obtain ⟨α, hα⟩ := exists_algHom_ne_zero (K := K) hm
    let HK : MvPolynomial t K := MvPolynomial.map α.toRingHom H
    have hHK : HK ≠ 0 := fun h0 ↦ hα (by
      simpa [HK, MvPolynomial.coeff_map] using congrArg (fun P : MvPolynomial t K ↦ P.coeff m) h0)
    obtain ⟨v₁, v₂, hv12, hv₁, hv₂⟩ := exists_two_eval_ne_zero (⟨t₀, ht₀⟩ : t) hHK
    -- Step 4: Lift each `vᵢ` along Going-Up to `B →ₐ[K] K`, contradicting closed-point injectivity.
    have mkHom : ∀ (v : t → K), MvPolynomial.eval v HK ≠ 0 →
        ∃ ψ : B →ₐ[K] K, ψ.comp φ = α ∧ ψ t₀ = v ⟨t₀, ht₀⟩ := fun v hv ↦ by
      let β_ring : R₀ →+* K := (MvPolynomial.eval₂Hom α.toRingHom v).comp e.symm.toRingHom
      let β : R₀ →ₐ[K] K :=
        { β_ring with
          commutes' := fun k ↦ by
            have hk : e.symm (algebraMap K R₀ k) = MvPolynomial.C (algebraMap K A k) :=
              e.injective (by
                rw [e.apply_symm_apply, IsScalarTower.algebraMap_apply K A R₀]
                exact (e.commutes (algebraMap K A k)).symm)
            change (MvPolynomial.eval₂Hom α.toRingHom v) (e.symm (algebraMap K R₀ k)) = k
            rw [hk, MvPolynomial.eval₂Hom_C]
            exact α.commutes k }
      have hu : IsUnit (β h₀) := IsUnit.mk0 _ (by
        change MvPolynomial.eval₂ α.toRingHom v H ≠ 0
        rwa [← MvPolynomial.eval_map])
      let β_loc : Localization.Away h₀ →ₐ[K] K :=
        { IsLocalization.Away.lift h₀ hu with
          commutes' := fun k ↦ by
            change IsLocalization.Away.lift h₀ hu
              (algebraMap R₀ (Localization.Away h₀) (algebraMap K R₀ k)) = k
            rw [IsLocalization.Away.lift_eq]
            exact β.commutes k }
      let Bh := Localization.Away (h₀ : B)
      have : Algebra.FiniteType K Bh := finiteType_localization_away (h₀ : B)
      let _ : Algebra (Localization.Away h₀) Bh :=
        (Localization.awayMap R₀.val.toRingHom h₀).toAlgebra
      have : Algebra.IsIntegral (Localization.Away h₀) Bh := ⟨hint⟩
      have : IsScalarTower K (Localization.Away h₀) Bh :=
        isScalarTower_localizationAway_awayMap (R₀.val.restrictScalars K) h₀
      have hinj_bh : Function.Injective (algebraMap (Localization.Away h₀) Bh) :=
        awayMap_injective_of_injective (f := R₀.val.toRingHom) Subtype.val_injective h₀
      obtain ⟨ψ_loc, hψ_loc⟩ := exists_algHom_ext_of_isIntegral (K := K) (S := Bh) hinj_bh β_loc
      let ψ : B →ₐ[K] K := ψ_loc.comp (IsScalarTower.toAlgHom K B Bh)
      have hψR₀ : ∀ r : R₀, ψ r.val = β r := fun r ↦ by
        have hr : algebraMap B Bh r.val =
            algebraMap (Localization.Away h₀) Bh (algebraMap R₀ (Localization.Away h₀) r) := by
          change _ = Localization.awayMap R₀.val.toRingHom h₀ (algebraMap R₀ _ r)
          rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
          rfl
        change ψ_loc (algebraMap B Bh r.val) = β r
        rw [hr]
        simpa [β_loc, IsLocalization.Away.lift_eq] using
          DFunLike.congr_fun hψ_loc (algebraMap R₀ (Localization.Away h₀) r)
      refine ⟨ψ, ?_, ?_⟩
      · ext a
        change ψ (algebraMap A R₀ a).val = α a
        rw [hψR₀]
        have he : e.symm (algebraMap A R₀ a) = MvPolynomial.C a := e.injective (by simp)
        change (MvPolynomial.eval₂Hom α.toRingHom v) (e.symm (algebraMap A R₀ a)) = α a
        rw [he, MvPolynomial.eval₂Hom_C]
        rfl
      · have h1 := hψR₀ ⟨t₀, Algebra.subset_adjoin ⟨⟨t₀, ht₀⟩, rfl⟩⟩
        change ψ t₀ = β ⟨t₀, Algebra.subset_adjoin ⟨⟨t₀, ht₀⟩, rfl⟩⟩ at h1
        rw [h1]
        have he : e.symm ⟨t₀, Algebra.subset_adjoin ⟨⟨t₀, ht₀⟩, rfl⟩⟩ =
            MvPolynomial.X (⟨t₀, ht₀⟩ : t) := e.injective (by
          rw [e.apply_symm_apply]
          ext
          exact (MvPolynomial.aeval_X ((↑) : t → B) ⟨t₀, ht₀⟩).symm)
        change (MvPolynomial.eval₂Hom α.toRingHom v) (e.symm _) = v ⟨t₀, ht₀⟩
        rw [he, MvPolynomial.eval₂Hom_X']
    obtain ⟨ψ₁, hψ₁A, hψ₁t⟩ := mkHom v₁ hv₁
    obtain ⟨ψ₂, hψ₂A, hψ₂t⟩ := mkHom v₂ hv₂
    have heqψ : ψ₁ = ψ₂ := algHom_eq_of_injOn_closedPoints φ hinj (hψ₁A.trans hψ₂A.symm)
    exact hv12 (hψ₁t.symm.trans ((DFunLike.congr_fun heqψ t₀).trans hψ₂t))

/-! ### Step 3: Degree-one fraction-field extension and affine generic isomorphism -/

private lemma algebraMap_fractionRing_ne_zero {A : Type u} [CommRing A] {a : A}
    (ha : a ≠ 0) : algebraMap A (FractionRing A) a ≠ 0 :=
  fun h0 ↦ ha ((IsFractionRing.injective A (FractionRing A)) (h0.trans (map_zero _).symm))

private lemma fractionRingMap_algebraMap {A B : Type u} [CommRing A]
    [CommRing B] [IsDomain B] {j : A →+* B} (hj : Function.Injective j) (a : A) :
    IsFractionRing.map (K := FractionRing A) (L := FractionRing B) hj
      (algebraMap A (FractionRing A) a) = algebraMap B (FractionRing B) (j a) :=
  IsLocalization.map_eq (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective j hj) a

private noncomputable def awayToFractionRing {A : Type u} [CommRing A] [IsDomain A] {a : A}
    (ha : a ≠ 0) : Localization.Away a →+* FractionRing A :=
  IsLocalization.Away.lift a (IsUnit.mk0 _ (algebraMap_fractionRing_ne_zero ha))

private lemma awayToFractionRing_algebraMap {A : Type u} [CommRing A] [IsDomain A] {a : A}
    (ha : a ≠ 0) (r : A) : awayToFractionRing ha (algebraMap A (Localization.Away a) r) =
      algebraMap A (FractionRing A) r :=
  IsLocalization.Away.lift_eq a _ r

private lemma awayToFractionRing_mul_invSelf {A : Type u} [CommRing A] [IsDomain A] {a : A}
    (ha : a ≠ 0) (r : A) : awayToFractionRing ha
      (algebraMap A (Localization.Away a) r * IsLocalization.Away.invSelf a) *
        algebraMap A (FractionRing A) a = algebraMap A (FractionRing A) r := by
  rw [← awayToFractionRing_algebraMap ha a, ← map_mul, mul_assoc,
    mul_comm (IsLocalization.Away.invSelf a), IsLocalization.Away.mul_invSelf, mul_one,
    awayToFractionRing_algebraMap]

private lemma awayToFractionRing_injective {A : Type u} [CommRing A] [IsDomain A] {a : A}
    (ha : a ≠ 0) : Function.Injective (awayToFractionRing ha) := by
  refine (RingHom.injective_iff_ker_eq_bot _).mpr (eq_bot_iff.mpr fun x hx ↦ ?_)
  obtain ⟨⟨r, _, n, rfl⟩, hxr⟩ := IsLocalization.surj (Submonoid.powers a) x
  dsimp only at hxr
  have hmap := congrArg (awayToFractionRing ha) hxr
  rw [map_mul, RingHom.mem_ker.mp hx, zero_mul, awayToFractionRing_algebraMap] at hmap
  have hr : r = 0 :=
    (IsFractionRing.injective A (FractionRing A)) (hmap.symm.trans (map_zero _).symm)
  subst hr
  exact ((IsLocalization.Away.algebraMap_isUnit a).pow n).mul_right_inj.mp
    (by rw [mul_zero, mul_comm, ← map_pow, hxr, map_zero])

private lemma mem_range_awayToFractionRing_of_dvd {A : Type u} [CommRing A] [IsDomain A]
    (f : FractionRing A) {a : A} (ha : a ≠ 0)
    (hdvd : ((IsLocalization.sec (nonZeroDivisors A) f).2 : A) ∣ a) :
    f ∈ (awayToFractionRing ha).range := by
  obtain ⟨d, hd⟩ := hdvd
  let num : A := (IsLocalization.sec (nonZeroDivisors A) f).1
  let den : A := (IsLocalization.sec (nonZeroDivisors A) f).2
  refine ⟨algebraMap A (Localization.Away a) (num * d) * IsLocalization.Away.invSelf a, ?_⟩
  apply mul_right_cancel₀ (algebraMap_fractionRing_ne_zero
    (mem_nonZeroDivisors_iff_ne_zero.mp (IsLocalization.sec (nonZeroDivisors A) f).2.property))
  rw [IsLocalization.sec_spec (nonZeroDivisors A) f]
  apply mul_right_cancel₀ (algebraMap_fractionRing_ne_zero ha)
  rw [mul_right_comm, awayToFractionRing_mul_invSelf ha, ← map_mul,
    show num * d * den = num * (den * d) by ring, ← hd, map_mul]

private noncomputable def polyDenom {A : Type u} [CommRing A]
    (q : Polynomial (FractionRing A)) : A :=
  ∏ i ∈ q.support, (IsLocalization.sec (nonZeroDivisors A) (q.coeff i)).2

private lemma polyDenom_ne_zero {A : Type u} [CommRing A] [IsDomain A]
    (q : Polynomial (FractionRing A)) : polyDenom q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦
    mem_nonZeroDivisors_iff_ne_zero.mp (IsLocalization.sec (nonZeroDivisors A)
        (q.coeff i)).2.property

private lemma poly_mem_lifts_of_dvd {A : Type u} [CommRing A] [IsDomain A]
    (q : Polynomial (FractionRing A)) {a : A} (ha : a ≠ 0) (hdvd : polyDenom q ∣ a) :
    q ∈ Polynomial.lifts (awayToFractionRing ha) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro i
  by_cases hi : i ∈ q.support
  · exact mem_range_awayToFractionRing_of_dvd (q.coeff i) ha
      ((Finset.dvd_prod_of_mem _ hi).trans hdvd)
  · rw [Polynomial.notMem_support_iff.mp hi]
    exact ⟨0, map_zero _⟩

private lemma exists_two_roots_of_separable {K : Type u} [Field K] [IsAlgClosed K]
    {P : Polynomial K} (hsep : P.Separable) (hdeg : 2 ≤ P.natDegree) :
    ∃ r₁ r₂ : K, r₁ ≠ r₂ ∧ P.eval r₁ = 0 ∧ P.eval r₂ = 0 := by
  have hP0 : P.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (by rintro rfl; simp at hdeg)]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root P hP0
  obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁
  have hQ_ne : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hPQ; subst hPQ; simp at hdeg
  have hQ_deg : Q.degree ≠ 0 := by
    have hnd := hPQ ▸ Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r₁) hQ_ne
    rw [Polynomial.natDegree_X_sub_C] at hnd
    rw [Polynomial.degree_eq_natDegree hQ_ne]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨r₂, hr₂⟩ := IsAlgClosed.exists_root Q hQ_deg
  refine ⟨r₁, r₂, fun heq ↦ ?_, hr₁.eq_zero,
    by rw [hPQ, Polynomial.eval_mul, hr₂.eq_zero, mul_zero]⟩
  subst heq
  obtain ⟨Q', hQQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hr₂
  exact Polynomial.not_isUnit_X_sub_C r₁ (hsep.squarefree _ ⟨Q', by rw [hPQ, hQQ', mul_assoc]⟩)

private lemma dvd_of_aeval_eq_zero_of_minpoly {R S F E : Type u} [CommRing R] [Nontrivial R]
    [CommRing S] [Field F] [Field E] [Algebra R S] [Algebra F E] {ιF : R →+* F}
    (hιF : Function.Injective ιF) (ιE : S →+* E)
    (hcomm : (algebraMap F E).comp ιF = ιE.comp (algebraMap R S)) {b : S} {P₀ Q : Polynomial R}
    (hP₀_monic : P₀.Monic) (hb_root : Polynomial.aeval b P₀ = 0)
    (hP₀_map : P₀.map ιF = minpoly F (ιE b)) (hQ : Polynomial.aeval b Q = 0) : P₀ ∣ Q := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hP₀_monic]
  by_contra hrem_ne
  have hdeg_lt : (Q %ₘ P₀).degree < P₀.degree := Polynomial.degree_modByMonic_lt Q hP₀_monic
  have hrem_root : Polynomial.aeval b (Q %ₘ P₀) = 0 := by
    have hdiv := congrArg (Polynomial.aeval b) (Polynomial.modByMonic_add_div Q P₀)
    rwa [map_add, map_mul, hb_root, zero_mul, add_zero, hQ] at hdiv
  let remF : Polynomial F := (Q %ₘ P₀).map ιF
  have hremF_ne : remF ≠ 0 := (Polynomial.map_ne_zero_iff hιF).mpr hrem_ne
  have hremF_root : Polynomial.aeval (ιE b) remF = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomm, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, hrem_root, map_zero]
  have hle := Polynomial.degree_le_of_dvd (minpoly.dvd F (ιE b) hremF_root) hremF_ne
  rw [Polynomial.degree_map_eq_of_injective hιF, ← hP₀_map,
    Polynomial.degree_map_eq_of_injective hιF] at hle
  exact not_lt_of_ge hle hdeg_lt

private lemma surjective_fractionRingMap_of_injOn_closedPoints
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (φ : A →ₐ[K] B) (hφ : Function.Injective φ)
    (hinj : Set.InjOn (Spec.map (CommRingCat.ofHom φ.toRingHom)) (closedPoints (Spec (.of B)))) :
    Function.Surjective (IsFractionRing.map (A := A) (B := B) (K := FractionRing A)
      (L := FractionRing B) (j := φ.toRingHom) hφ) := by
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have : IsScalarTower K A B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have : Algebra.IsAlgebraic A B := isAlgebraic_of_injOn_closedPoints φ hφ hinj
  let F := FractionRing A
  let E := FractionRing B
  let φF : F →+* E := IsFractionRing.map (K := F) (L := E) (j := φ.toRingHom) hφ
  let _ : Algebra F E := φF.toAlgebra
  have : IsScalarTower A F E := .of_algebraMap_eq fun a ↦ by
    change algebraMap A E a = φF (algebraMap A F a)
    rw [fractionRingMap_algebraMap hφ, IsScalarTower.algebraMap_apply A B E]
    rfl
  -- Step 1: Assume `φF` is not surjective and choose `b : B` whose image misses `Set.range φF`.
  by_contra hnsurj
  obtain ⟨b, hb_notMem⟩ : ∃ b : B, algebraMap B E b ∉ Set.range φF := by
    by_contra! hall
    apply hnsurj
    intro e
    obtain ⟨⟨b₁, b₂, hb₂⟩, he⟩ := IsLocalization.surj (nonZeroDivisors B) e
    dsimp only at he
    obtain ⟨f₁, hf₁⟩ := hall b₁
    obtain ⟨f₂, hf₂⟩ := hall b₂
    have hb₂E := algebraMap_fractionRing_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hb₂)
    refine ⟨f₁ / f₂, mul_right_cancel₀ hb₂E ?_⟩
    change φF (f₁ / f₂) * algebraMap B E b₂ = e * algebraMap B E b₂
    rw [he, map_div₀, hf₁, hf₂, div_mul_cancel₀ _ hb₂E]
  -- Step 2: Take the minimal polynomial `P` of `β = b` over `F`; `deg P ≥ 2` and `P` is separable.
  let β : E := algebraMap B E b
  have halgβA : IsAlgebraic A β := by
    obtain ⟨p, hp0, hpb⟩ := Algebra.IsAlgebraic.isAlgebraic (R := A) b
    exact ⟨p, hp0, by rw [Polynomial.aeval_def, IsScalarTower.algebraMap_eq A B E,
      ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpb, map_zero]⟩
  have hintβ : _root_.IsIntegral F β :=
    isAlgebraic_iff_isIntegral.mp ((IsFractionRing.isAlgebraic_iff A F E).mp halgβA)
  let P : Polynomial F := minpoly F β
  have hP_monic : P.Monic := minpoly.monic hintβ
  have hP_irr : Irreducible P := minpoly.irreducible hintβ
  have hP_aeval : Polynomial.aeval β P = 0 := minpoly.aeval F β
  have hP_deg : 2 ≤ P.natDegree := by
    have hpos : 0 < P.natDegree := hP_irr.natDegree_pos
    by_contra hlt
    have h1 : P.natDegree = 1 := by omega
    have hPX : P = Polynomial.X + Polynomial.C (P.coeff 0) :=
      (Polynomial.eq_X_add_C_of_natDegree_le_one h1.le).trans
        (by rw [← h1, hP_monic.coeff_natDegree, Polynomial.C_1, one_mul])
    rw [hPX, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hP_aeval
    exact hb_notMem ⟨-P.coeff 0, by
      change φF (-P.coeff 0) = β
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left hP_aeval).symm⟩
  have : CharZero F :=
    (((algebraMap A F).comp (algebraMap K A)).charZero_iff (RingHom.injective _)).mp inferInstance
  obtain ⟨u, v, huv⟩ := (hP_irr.separable : ∃ u v, u * P + v * Polynomial.derivative P = 1)
  -- Step 3: Clear denominators of `P`, `u`, `v` and ensure integrality over `A_a`.
  have : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType K A B
  obtain ⟨d₁, hd₁, hint_all⟩ := exists_away_isIntegral_of_isAlgebraic (R := A) (S := B)
  let a : A := d₁ * polyDenom P * polyDenom u * polyDenom v
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero hd₁ (polyDenom_ne_zero P)) (polyDenom_ne_zero u)) (polyDenom_ne_zero v)
  let Aa := Localization.Away a
  let Ba := Localization.Away (φ.toRingHom a)
  have hιF_inj := awayToFractionRing_injective ha
  have hφa : φ.toRingHom a ≠ 0 := fun h0 ↦ ha (hφ (h0.trans (map_zero φ).symm))
  have hιE_inj := awayToFractionRing_injective hφa
  let _ : Algebra Aa Ba := (Localization.awayMap φ.toRingHom a).toAlgebra
  have : Algebra.IsIntegral Aa Ba :=
    ⟨hint_all ha ⟨polyDenom P * polyDenom u * polyDenom v, by ring⟩⟩
  have hcomm_ι : φF.comp (awayToFractionRing ha) =
      (awayToFractionRing hφa).comp (algebraMap Aa Ba) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    ext x
    change φF (awayToFractionRing ha (algebraMap A Aa x)) =
      awayToFractionRing hφa (Localization.awayMap φ.toRingHom a (algebraMap A Aa x))
    rw [awayToFractionRing_algebraMap, Localization.awayMap, IsLocalization.Away.map,
      IsLocalization.map_eq, awayToFractionRing_algebraMap, fractionRingMap_algebraMap hφ]
  obtain ⟨P₀, hP₀_map, hP₀_deg, hP₀_monic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (poly_mem_lifts_of_dvd P ha ⟨d₁ * polyDenom u * polyDenom v, by ring⟩) hP_monic
  obtain ⟨u₀, hu₀_map⟩ := (Polynomial.mem_lifts u).mp
    (poly_mem_lifts_of_dvd u ha ⟨d₁ * polyDenom P * polyDenom v, by ring⟩)
  obtain ⟨v₀, hv₀_map⟩ := (Polynomial.mem_lifts v).mp
    (poly_mem_lifts_of_dvd v ha ⟨d₁ * polyDenom P * polyDenom u, by ring⟩)
  have huv₀ : u₀ * P₀ + v₀ * Polynomial.derivative P₀ = 1 :=
    Polynomial.map_injective (awayToFractionRing ha) hιF_inj (by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
        hP₀_map, hu₀_map, hv₀_map, huv, Polynomial.map_one])
  -- Step 4: Specialize `A_a →ₐ[K] K`; separable `P₀` splits with two distinct roots `r₁ ≠ r₂`.
  let b_a : Ba := algebraMap B Ba b
  have hb_a_root : Polynomial.aeval b_a P₀ = 0 := hιE_inj (by
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, ← hcomm_ι, ← Polynomial.eval₂_map,
      hP₀_map, awayToFractionRing_algebraMap hφa b]
    exact hP_aeval)
  let aev : Polynomial Aa →ₐ[Aa] Ba := Polynomial.aeval b_a
  let R₁ : Subalgebra Aa Ba := aev.range
  have : Algebra.IsIntegral R₁ Ba := Algebra.IsIntegral.tower_top Aa
  have : IsDomain Aa := hιF_inj.isDomain (awayToFractionRing ha)
  have : Algebra.FiniteType K Aa := finiteType_localization_away a
  have : Algebra.FiniteType K Ba := finiteType_localization_away (φ.toRingHom a)
  have : IsScalarTower K Aa Ba := isScalarTower_localizationAway_awayMap φ a
  have : IsScalarTower K Aa R₁ :=
    .of_algebraMap_eq fun k ↦ Subtype.ext (IsScalarTower.algebraMap_apply K Aa Ba k)
  obtain ⟨α, -⟩ := exists_algHom_ne_zero (K := K) (A := Aa) one_ne_zero
  let PK : Polynomial K := P₀.map α.toRingHom
  have hPK_sep : PK.Separable := ⟨u₀.map α.toRingHom, v₀.map α.toRingHom, by
    simpa only [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
      Polynomial.map_one] using congrArg (Polynomial.map α.toRingHom) huv₀⟩
  obtain ⟨r₁, r₂, hr12, hr₁, hr₂⟩ := exists_two_roots_of_separable hPK_sep
    (by rw [hP₀_monic.natDegree_map α.toRingHom, hP₀_deg]; exact hP_deg)
  -- Step 5: Extend each root to `B →ₐ[K] K` via Going-Up, contradicting closed-point injectivity.
  have mkRootHom : ∀ (r : K), PK.eval r = 0 →
      ∃ ψ : B →ₐ[K] K, ψ.comp φ = α.comp (IsScalarTower.toAlgHom K A Aa) ∧ ψ b = r := fun r hr ↦ by
    let ev : Polynomial Aa →+* K := Polynomial.eval₂RingHom α.toRingHom r
    have hker_le : RingHom.ker aev.rangeRestrict.toRingHom ≤ RingHom.ker ev := fun Q hQ ↦ by
      obtain ⟨M, rfl⟩ := dvd_of_aeval_eq_zero_of_minpoly hιF_inj (awayToFractionRing hφa) hcomm_ι
        hP₀_monic hb_a_root (by rwa [awayToFractionRing_algebraMap hφa b])
        (Subtype.ext_iff.mp (RingHom.mem_ker.mp hQ))
      have hevP : ev P₀ = PK.eval r := by change P₀.eval₂ _ r = _; rw [Polynomial.eval_map]
      rw [RingHom.mem_ker, map_mul, hevP, hr, zero_mul]
    let γ_ring : R₁ →+* K := RingHom.liftOfRightInverse aev.rangeRestrict.toRingHom _
      (Function.surjective_iff_hasRightInverse.mp aev.rangeRestrict_surjective).choose_spec
      ⟨ev, hker_le⟩
    have hγ_aeval : ∀ Q : Polynomial Aa, γ_ring (aev.rangeRestrict Q) = ev Q :=
      RingHom.liftOfRightInverse_comp_apply _ _ _ _
    let γ : R₁ →ₐ[K] K :=
      { γ_ring with
        commutes' := fun k ↦ by
          have hk : (algebraMap K R₁ k : R₁) =
              aev.rangeRestrict (Polynomial.C (algebraMap K Aa k)) := by
            ext
            simp [aev, IsScalarTower.algebraMap_apply K Aa Ba]
          change γ_ring (algebraMap K R₁ k) = k
          rw [hk, hγ_aeval]
          exact (Polynomial.eval₂_C α.toRingHom r).trans (α.commutes k) }
    obtain ⟨ψ_a, hψ_a⟩ := exists_algHom_ext_of_isIntegral (K := K) (S := Ba) Subtype.val_injective γ
    have hψR₁ : ∀ z : R₁, ψ_a z.val = γ z := fun z ↦ DFunLike.congr_fun hψ_a z
    refine ⟨ψ_a.comp (IsScalarTower.toAlgHom K B Ba), ?_, ?_⟩
    · ext x
      change ψ_a (algebraMap B Ba (φ x)) = α (algebraMap A Aa x)
      let xR₁ : R₁ := aev.rangeRestrict (Polynomial.C (algebraMap A Aa x))
      have hx_eq : algebraMap B Ba (φ x) = xR₁.val := by
        change algebraMap B Ba (φ x) = Polynomial.aeval b_a (Polynomial.C (algebraMap A Aa x))
        rw [Polynomial.aeval_C]
        change _ = Localization.awayMap φ.toRingHom a (algebraMap A Aa x)
        rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
        rfl
      rw [hx_eq, hψR₁ xR₁]
      exact (hγ_aeval _).trans (Polynomial.eval₂_C α.toRingHom r)
    · change ψ_a b_a = r
      let bR₁ : R₁ := aev.rangeRestrict Polynomial.X
      have hb_eq : b_a = bR₁.val := (Polynomial.aeval_X b_a).symm
      rw [hb_eq, hψR₁ bR₁]
      exact (hγ_aeval _).trans (Polynomial.eval₂_X α.toRingHom r)
  obtain ⟨ψ₁, hψ₁A, hψ₁b⟩ := mkRootHom r₁ hr₁
  obtain ⟨ψ₂, hψ₂A, hψ₂b⟩ := mkRootHom r₂ hr₂
  have heqψ : ψ₁ = ψ₂ := algHom_eq_of_injOn_closedPoints φ hinj (hψ₁A.trans hψ₂A.symm)
  exact hr12 (hψ₁b.symm.trans ((DFunLike.congr_fun heqψ b).trans hψ₂b))

/-- Over an algebraically closed field `K` of characteristic zero, the spectrum morphism of an
injective `K`-algebra homomorphism `φ : A →ₐ[K] B` between finitely generated `K`-domains that is
injective on closed points restricts to an isomorphism over a nonempty basic open `D(a)`. -/
theorem exists_basicOpen_isIso_specMap_of_injOn_closedPoints
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (φ : A →ₐ[K] B) (hφ : Function.Injective φ)
    (hinj : Set.InjOn (Spec.map (CommRingCat.ofHom φ.toRingHom)) (closedPoints (Spec (.of B)))) :
    ∃ a : A, a ≠ 0 ∧
      IsIso (Spec.map (CommRingCat.ofHom φ.toRingHom) ∣_ PrimeSpectrum.basicOpen a) := by
  classical
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have : IsScalarTower K A B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  let φF : FractionRing A →+* FractionRing B :=
    IsFractionRing.map (K := FractionRing A) (L := FractionRing B) (j := φ.toRingHom) hφ
  let eFE : FractionRing A ≃+* FractionRing B := RingEquiv.ofBijective φF
    ⟨RingHom.injective _, surjective_fractionRingMap_of_injOn_closedPoints φ hφ hinj⟩
  have : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType K A B
  obtain ⟨S, hS⟩ := ‹Algebra.FiniteType A B›
  let fGen : S → FractionRing A := fun s ↦ eFE.symm (algebraMap B (FractionRing B) s.val)
  let a : A := ∏ s : S, (IsLocalization.sec (nonZeroDivisors A) (fGen s)).2
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦
    mem_nonZeroDivisors_iff_ne_zero.mp (IsLocalization.sec (nonZeroDivisors A) (fGen s)).2.property
  let Aa := Localization.Away a
  let ιF : Aa →+* FractionRing A := awayToFractionRing ha
  have hιF_inj : Function.Injective ιF := awayToFractionRing_injective ha
  let gBF : B →+* FractionRing A := eFE.symm.toRingHom.comp (algebraMap B (FractionRing B))
  have hgBF_inj : Function.Injective gBF :=
    eFE.symm.injective.comp (IsFractionRing.injective B (FractionRing B))
  have hgBF_A (x : A) : gBF (algebraMap A B x) = ιF (algebraMap A Aa x) := eFE.injective (by
    change eFE (eFE.symm _) = φF (awayToFractionRing ha (algebraMap A Aa x))
    rw [eFE.apply_symm_apply, awayToFractionRing_algebraMap, fractionRingMap_algebraMap hφ]
    rfl)
  have hrange : ∀ b : B, gBF b ∈ ιF.range := fun b ↦ by
    induction (hS ▸ Algebra.mem_top : b ∈ Algebra.adjoin A (S : Set B)) using
      Algebra.adjoin_induction with
    | mem x hx =>
      exact mem_range_awayToFractionRing_of_dvd (fGen ⟨x, hx⟩) ha
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨x, hx⟩ : S)))
    | algebraMap r => exact ⟨algebraMap A Aa r, (hgBF_A r).symm⟩
    | add x y _ _ hx hy => rw [map_add]; exact ιF.range.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact ιF.range.mul_mem hx hy
  let eRange : Aa ≃+* ιF.range := RingEquiv.ofBijective ιF.rangeRestrict
    ⟨fun _ _ h ↦ hιF_inj (Subtype.ext_iff.mp h), ιF.rangeRestrict_surjective⟩
  let liftBAa : B →+* Aa := eRange.symm.toRingHom.comp (gBF.codRestrict ιF.range hrange)
  have hlift_spec : ∀ b : B, ιF (liftBAa b) = gBF b := fun b ↦
    Subtype.ext_iff.mp (eRange.apply_symm_apply ⟨gBF b, hrange b⟩)
  have hlift_inj : Function.Injective liftBAa := fun _ _ h12 ↦
    hgBF_inj (by rw [← hlift_spec, ← hlift_spec, h12])
  let _ : Algebra B Aa := liftBAa.toAlgebra
  have : IsScalarTower A B Aa := .of_algebraMap_eq fun x ↦
    hιF_inj ((hgBF_A x).symm.trans (hlift_spec (algebraMap A B x)).symm)
  exact ⟨a, ha, isIso_SpecMap_morphismRestrict_basicOpen_of_injective a hlift_inj⟩

/-! ### Global generic isomorphism for varieties in characteristic zero -/

private lemma closedPoints_map_of_iso {Z₁ Z₂ : Scheme.{u}} (e : Z₁ ≅ Z₂) {z : Z₁}
    (hz : z ∈ closedPoints Z₁) : e.hom z ∈ closedPoints Z₂ := by
  rw [mem_closedPoints_iff] at hz ⊢
  exact (Set.image_singleton (f := Scheme.homeoOfIso e) (a := z)) ▸
    (Scheme.homeoOfIso e).isClosed_image.mpr hz

/-- **Generic Isomorphism of Injective Dominant Morphisms in Characteristic Zero**: over an
algebraically closed field `K` of characteristic zero, any dominant `K`-morphism `f : X ⟶ Y`
between varieties over `K` injective on `closedPoints X` restricts to an isomorphism over a dense
open subscheme `U : Y.Opens`. -/
theorem exists_dense_isIso_morphismRestrict_of_injOn_closedPoints
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.IsVarietyOver (X := X) K] [Scheme.IsVarietyOver (X := Y) K]
    (f : X ⟶ Y) [f.IsOver (Spec (.of K))] [IsDominant f] (hinj : Set.InjOn f (closedPoints X)) :
    ∃ U : Y.Opens, Dense (U : Set Y) ∧ IsIso (f ∣_ U) := by
  have : IsIntegral X := Scheme.IsVarietyOver.toIsIntegral (K := K)
  have : IsIntegral Y := Scheme.IsVarietyOver.toIsIntegral (K := K)
  have : IsNoetherian X := Scheme.IsVarietyOver.isNoetherian (K := K)
  have : IsNoetherian Y := Scheme.IsVarietyOver.isNoetherian (K := K)
  have : JacobsonSpace Y := Scheme.IsVarietyOver.jacobsonSpace (K := K)
  have : LocallyOfFiniteType (f ≫ (Y ↘ Spec (.of K))) := by
    rw [comp_over f (Spec (.of K))]; infer_instance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f (Y ↘ Spec (.of K))
  have : LocallyOfFinitePresentation f := ⟨fun {U} hU {V} hV e ↦ by
    have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    exact RingHom.FinitePresentation.of_finiteType.mp (f.finiteType_appLE hU hV e)⟩
  have : QuasiCompact f := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  -- Step 1: Pick nonempty affine opens `V ⊆ Y` and `W ⊆ f⁻¹(V)`; `f(W) ∩ f(Wᶜ) = ∅`.
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  obtain ⟨V, hV, hy₀V, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (show y₀ ∈ ⊤ from trivial)
  have : Nonempty V := ⟨⟨y₀, hy₀V⟩⟩
  obtain ⟨⟨x₀, hx₀⟩⟩ := (inferInstance : Nonempty (f ⁻¹ᵁ V))
  obtain ⟨W, hW, hx₀W, hWV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx₀
  have hW_cons : Topology.IsConstructible (W : Set X) :=
    (TopologicalSpace.NoetherianSpace.isCompact (W : Set X)).isConstructible W.is_open'
  have hfW_cons := f.isConstructible_image hW_cons
  have hfWc_cons := f.isConstructible_image hW_cons.compl
  have hdisj : (f '' (W : Set X)) ∩ (f '' (W : Set X)ᶜ) = ∅ := by
    by_contra hne
    obtain ⟨y, ⟨hyW, hyWc⟩, hyc⟩ :=
      (hfW_cons.inter hfWc_cons).nonempty_inter_closedPoints (Set.ne_empty_iff_nonempty.mp hne)
    obtain ⟨x₁, ⟨hx₁W, hx₁c⟩, hx₁f⟩ : y ∈ f '' ((W : Set X) ∩ closedPoints X) := by
      rw [← image_inter_closedPoints_of_isConstructible (K := K) f hW_cons]; exact ⟨hyW, hyc⟩
    obtain ⟨x₂, ⟨hx₂Wc, hx₂c⟩, hx₂f⟩ : y ∈ f '' ((W : Set X)ᶜ ∩ closedPoints X) := by
      rw [← image_inter_closedPoints_of_isConstructible (K := K) f hW_cons.compl]
      exact ⟨hyWc, hyc⟩
    exact hx₂Wc (hinj hx₁c hx₂c (hx₁f.trans hx₂f.symm) ▸ hx₁W)
  -- Step 2: Find nonempty basic affine `U₀ = D_V(r) ⊆ interior (f '' W)` so `f⁻¹(U₀) ⊆ W`.
  have hdW : Dense (f '' (W : Set X)) := dense_iff_inter_open.mpr fun O hO hOne ↦ by
    obtain ⟨_, hyO, ⟨x, rfl⟩⟩ := f.denseRange.inter_open_nonempty O hO hOne
    obtain ⟨z, _, hzW, hzO⟩ := (IrreducibleSpace.isIrreducible_univ X).2 W (f ⁻¹' O) W.is_open'
      (hO.preimage f.continuous) ⟨x₀, trivial, hx₀W⟩ ⟨x, trivial, hyO⟩
    exact ⟨f z, hzO, ⟨z, hzW, rfl⟩⟩
  obtain ⟨y₁, hy₁V, hy₁I⟩ :=
      (hfW_cons.dense_interior hdW).inter_open_nonempty V V.is_open' ⟨y₀, hy₀V⟩
  obtain ⟨r, hrU₁, hy₁r⟩ := hV.exists_basicOpen_le
    (V := V ⊓ ⟨interior (f '' (W : Set X)), isOpen_interior⟩) ⟨y₁, hy₁V, hy₁I⟩ hy₁V
  let U₀ : Y.Opens := Y.basicOpen r
  have : Nonempty U₀ := ⟨⟨y₁, hy₁r⟩⟩
  have hpre_le_W : f ⁻¹ᵁ U₀ ≤ W := fun x hx ↦ by
    by_contra hxW
    exact (hdisj ▸ (⟨interior_subset (hrU₁ hx).2, ⟨x, hxW, rfl⟩⟩ :
      f x ∈ (f '' (W : Set X)) ∩ (f '' (W : Set X)ᶜ)) : f x ∈ (∅ : Set Y))
  have hpre_eq : f ⁻¹ᵁ U₀ = X.basicOpen (X.presheaf.map (homOfLE hWV).op (f.app V r)) := by
    rw [X.basicOpen_res, ← Scheme.preimage_basicOpen f r]; exact (inf_of_le_right hpre_le_W).symm
  have hX₀_aff : IsAffineOpen (f ⁻¹ᵁ U₀) := hpre_eq ▸ hW.basicOpen _
  -- Step 3: Reduce `g = f ∣_ U₀ : X₀ ⟶ Y₀` to affine spectra and apply the affine theorem.
  let X₀ : Scheme.{u} := (f ⁻¹ᵁ U₀).toScheme
  let Y₀ : Scheme.{u} := U₀.toScheme
  have : IsAffine X₀ := hX₀_aff
  have : IsAffine Y₀ := hV.basicOpen r
  let g : X₀ ⟶ Y₀ := f ∣_ U₀
  have : g.IsOver (Spec (.of K)) := ⟨by
    rw [← comp_over U₀.ι (Spec (.of K)), ← Category.assoc, morphismRestrict_ι, Category.assoc,
      comp_over f (Spec (.of K)), comp_over]⟩
  have : IsDominant g := ⟨dense_iff_inter_open.mpr fun O hO ⟨y, hyO⟩ ↦ by
    obtain ⟨_, ⟨y', hy'O, hy'eq⟩, ⟨x, hfx⟩⟩ := f.denseRange.inter_open_nonempty
      (U₀.ι ''ᵁ ⟨O, hO⟩) (U₀.ι ''ᵁ ⟨O, hO⟩).is_open' ⟨U₀.ι y, ⟨y, hyO, rfl⟩⟩
    let x' : X₀ := ⟨x, by change f x ∈ U₀; rw [hfx, ← hy'eq]; exact y'.property⟩
    have hgy : g x' = y' := U₀.ι.isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply g U₀.ι x', morphismRestrict_ι, Scheme.Hom.comp_apply]
      exact hfx.trans hy'eq.symm)
    exact ⟨g x', hgy ▸ hy'O, ⟨x', rfl⟩⟩⟩
  have : IsIntegral X₀ := Scheme.IsVarietyOver.toIsIntegral (K := K)
  have : IsIntegral Y₀ := Scheme.IsVarietyOver.toIsIntegral (K := K)
  obtain ⟨αY, hαY⟩ := Spec.map_surjective (Y₀.isoSpec.inv ≫ (Y₀ ↘ Spec (.of K)))
  let _ : Algebra K Γ(Y₀, ⊤) := αY.hom.toAlgebra
  have : Hom.IsOver Y₀.isoSpec.symm.hom (Spec (.of K)) :=
    ⟨by rw [specOverSpec_over]; exact hαY.symm⟩
  obtain ⟨hdomA, hftA⟩ := (Scheme.isVarietyOver_spec_iff K Γ(Y₀, ⊤)).mp
    ((Scheme.isVarietyOver_iff_of_iso K Y₀.isoSpec.symm).mpr inferInstance)
  let _ : Algebra K Γ(X₀, ⊤) := (αY ≫ g.appTop).hom.toAlgebra
  have hnat_inv : Spec.map g.appTop ≫ Y₀.isoSpec.inv = X₀.isoSpec.inv ≫ g := by
    rw [← cancel_mono Y₀.isoSpec.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← Scheme.isoSpec_hom_naturality g, Iso.inv_hom_id_assoc]
  have : Hom.IsOver X₀.isoSpec.symm.hom (Spec (.of K)) := ⟨by
    rw [specOverSpec_over]
    change X₀.isoSpec.inv ≫ (X₀ ↘ Spec (.of K)) = Spec.map (αY ≫ g.appTop)
    rw [Spec.map_comp, hαY, ← Category.assoc, hnat_inv, Category.assoc, comp_over g (Spec (.of K))]⟩
  obtain ⟨hdomB, hftB⟩ := (Scheme.isVarietyOver_spec_iff K Γ(X₀, ⊤)).mp
    ((Scheme.isVarietyOver_iff_of_iso K X₀.isoSpec.symm).mpr inferInstance)
  let φ : Γ(Y₀, ⊤) →ₐ[K] Γ(X₀, ⊤) := { g.appTop.hom with commutes' := fun _ ↦ rfl }
  have hφ : Function.Injective φ := fun x₁ x₂ hx ↦ g.appLE_injective_of_isDominant ⊤ ⊤ le_rfl
    (by change (X₀.presheaf.map _).hom (φ x₁) = (X₀.presheaf.map _).hom (φ x₂); rw [hx])
  have hinj_g : Set.InjOn g (closedPoints X₀) := fun x₁ hx₁ x₂ hx₂ heq ↦
    (f ⁻¹ᵁ U₀).ι.isOpenEmbedding.injective (hinj
      (isClosed_image_closedPoint (K := K) (f ⁻¹ᵁ U₀).ι hx₁)
      (isClosed_image_closedPoint (K := K) (f ⁻¹ᵁ U₀).ι hx₂) (by
        have hcomp := congrArg U₀.ι heq
        rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι] at hcomp))
  have hspec_eq : Spec.map (CommRingCat.ofHom φ.toRingHom) =
      X₀.isoSpec.inv ≫ g ≫ Y₀.isoSpec.hom := by
    change Spec.map g.appTop = _
    rw [← Category.assoc, ← hnat_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hinj_spec : Set.InjOn (Spec.map (CommRingCat.ofHom φ.toRingHom))
      (closedPoints (Spec Γ(X₀, ⊤))) := fun p₁ hp₁ p₂ hp₂ hp12 ↦ by
    rw [hspec_eq, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply] at hp12
    exact (Scheme.homeoOfIso X₀.isoSpec.symm).injective (hinj_g
      (closedPoints_map_of_iso X₀.isoSpec.symm hp₁) (closedPoints_map_of_iso X₀.isoSpec.symm hp₂)
      ((Scheme.homeoOfIso Y₀.isoSpec).injective hp12))
  -- Step 4: Pull back the resulting basic open `D(a)` to a dense open `U ⊆ Y`.
  obtain ⟨a, ha, hiso_spec⟩ := exists_basicOpen_isIso_specMap_of_injOn_closedPoints φ hφ hinj_spec
  let O_spec : (Spec Γ(Y₀, ⊤)).Opens := PrimeSpectrum.basicOpen a
  let O₀ : Y₀.Opens := Y₀.isoSpec.hom ⁻¹ᵁ O_spec
  have hg_eq : g = X₀.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Y₀.isoSpec.inv := by
    change g = X₀.isoSpec.hom ≫ Spec.map g.appTop ≫ Y₀.isoSpec.inv
    rw [← Category.assoc, Scheme.isoSpec_hom_naturality g, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hiso_gO₀ : IsIso (g ∣_ O₀) := by
    rw [hg_eq, morphismRestrict_comp, morphismRestrict_comp]
    have h1 := (isPullback_morphismRestrict X₀.isoSpec.hom
      ((Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Y₀.isoSpec.inv) ⁻¹ᵁ O₀)).isIso_fst_of_isIso
    have hO_eq : Y₀.isoSpec.inv ⁻¹ᵁ O₀ = O_spec := by
      change (Y₀.isoSpec.inv ≫ Y₀.isoSpec.hom) ⁻¹ᵁ O_spec = O_spec
      rw [Iso.inv_hom_id]
      rfl
    have h2 := (MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictEq _ hO_eq) |>.mpr hiso_spec
    have h3 := (isPullback_morphismRestrict Y₀.isoSpec.inv O₀).isIso_fst_of_isIso
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (@IsIso.comp_isIso _ _ _ _ _ _ _ h2 h3)
  let U : Y.Opens := U₀.ι ''ᵁ O₀
  let p_gen : Spec Γ(Y₀, ⊤) := ⟨⊥, inferInstance⟩
  have hy_mem : U₀.ι (Y₀.isoSpec.inv p_gen) ∈ U := ⟨Y₀.isoSpec.inv p_gen, by
    change (Y₀.isoSpec.inv ≫ Y₀.isoSpec.hom) p_gen ∈ O_spec
    rw [Iso.inv_hom_id]
    change a ∉ (⊥ : Ideal Γ(Y₀, ⊤))
    simpa using ha, rfl⟩
  exact ⟨U, U.is_open'.dense ⟨_, hy_mem⟩,
    (MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict f U₀ O₀) |>.mp hiso_gO₀⟩

/-! ### Non-degenerate witnesses and positive-characteristic sharpness -/

/-- The canonical open-immersion `K`-morphism
`Spec (.of (Localization.Away X)) ⟶ Spec (.of K[X])` over `K = AlgebraicClosure ℚ`. -/
@[expose] noncomputable def specLocalizationAwayXHom :
    Spec (.of (Localization.Away (Polynomial.X : Polynomial (AlgebraicClosure ℚ)))) ⟶
      Spec (.of (Polynomial (AlgebraicClosure ℚ))) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (AlgebraicClosure ℚ))
    (Localization.Away (Polynomial.X : Polynomial (AlgebraicClosure ℚ)))))

/-- Unfolded formula for `specLocalizationAwayXHom`. -/
theorem specLocalizationAwayXHom_def :
    specLocalizationAwayXHom = Spec.map (CommRingCat.ofHom
      (algebraMap (Polynomial (AlgebraicClosure ℚ))
        (Localization.Away (Polynomial.X : Polynomial (AlgebraicClosure ℚ))))) := by
  unfold specLocalizationAwayXHom; rfl

/-- The morphism `specLocalizationAwayXHom` is not globally an isomorphism, since the origin
`(X)` of the affine line lies outside its image. -/
theorem not_isIso_specLocalizationAwayXHom : ¬ IsIso specLocalizationAwayXHom := fun hiso ↦ by
  have hX_prime : (Ideal.span ({Polynomial.X} : Set (Polynomial (AlgebraicClosure ℚ)))).IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  obtain ⟨q, hq⟩ := (Scheme.homeoOfIso (asIso specLocalizationAwayXHom)).surjective
    ⟨Ideal.span {Polynomial.X}, hX_prime⟩
  have hmem : Polynomial.X ∈ (specLocalizationAwayXHom q).asIdeal :=
    hq ▸ Ideal.subset_span (Set.mem_singleton _)
  let A₀ := Polynomial (AlgebraicClosure ℚ)
  let B₀ := Localization.Away (Polynomial.X : A₀)
  rw [specLocalizationAwayXHom_def, congrArg PrimeSpectrum.asIdeal
    (Spec.map_apply (CommRingCat.ofHom (algebraMap A₀ B₀)) q)] at hmem
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal hmem
    (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : A₀)))

private lemma isDominant_specMap_of_injective {A B : Type u} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] {φ : A →+* B} (hφ : Function.Injective φ) :
    IsDominant (Spec.map (CommRingCat.ofHom φ)) := by
  rw [isDominant_iff_genericPoint_eq, genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
  exact PrimeSpectrum.ext ((RingHom.injective_iff_ker_eq_bot φ).mp hφ)

/-- Over `AlgebraicClosure ℚ`, `specLocalizationAwayXHom` is a dominant `K`-morphism between
nontrivial varieties that is injective on closed points and restricts to an isomorphism over a
dense open subscheme while not being globally an isomorphism. -/
theorem injOn_closedPoints_and_exists_dense_isIso_specLocalizationAwayXHom :
    let K₀ := AlgebraicClosure ℚ; let Y₀ := Spec (.of (Polynomial K₀))
    let X₀ := Spec (.of (Localization.Away (Polynomial.X : Polynomial K₀)))
    Nontrivial X₀ ∧ Nontrivial Y₀ ∧ X₀.IsVarietyOver K₀ ∧ Y₀.IsVarietyOver K₀ ∧
      specLocalizationAwayXHom.IsOver (Spec (.of K₀)) ∧ IsDominant specLocalizationAwayXHom ∧
      Set.InjOn specLocalizationAwayXHom (closedPoints X₀) ∧
      (∃ U : Y₀.Opens, Dense (U : Set Y₀) ∧ IsIso (specLocalizationAwayXHom ∣_ U)) := by
  let K₀ := AlgebraicClosure ℚ
  let A₀ := Polynomial K₀
  let B₀ := Localization.Away (Polynomial.X : A₀)
  have hinj_alg : Function.Injective (algebraMap A₀ B₀) := IsLocalization.injective _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))
  have : IsDomain B₀ :=
    (awayToFractionRing_injective (Polynomial.X_ne_zero : (Polynomial.X : A₀) ≠ 0)).isDomain _
  have : Algebra.FiniteType K₀ B₀ := finiteType_localization_away (Polynomial.X : A₀)
  have : specLocalizationAwayXHom.IsOver (Spec (.of K₀)) := ⟨by
    rw [specLocalizationAwayXHom_def, specOverSpec_over, specOverSpec_over, ← Spec.map_comp]; rfl⟩
  have : IsDominant specLocalizationAwayXHom := by
    rw [specLocalizationAwayXHom_def]
    exact isDominant_specMap_of_injective hinj_alg
  have hinj_all : Function.Injective specLocalizationAwayXHom := fun q₁ q₂ h12 ↦ by
    rw [specLocalizationAwayXHom_def] at h12
    exact PrimeSpectrum.localization_comap_injective (R := A₀) (S := B₀)
      (Submonoid.powers (Polynomial.X : A₀))
      ((Spec.map_apply (CommRingCat.ofHom (algebraMap A₀ B₀)) q₁).symm.trans
        (h12.trans (Spec.map_apply (CommRingCat.ofHom (algebraMap A₀ B₀)) q₂)))
  have hnontrivX : Nontrivial (Spec (.of B₀)) := by
    let ev1 : B₀ →+* K₀ := IsLocalization.Away.lift Polynomial.X
      (show IsUnit (Polynomial.evalRingHom (1 : K₀) Polynomial.X) by simp)
    have hker_max : (RingHom.ker ev1).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective ev1 fun k ↦ ⟨algebraMap K₀ B₀ k, by
        rw [IsScalarTower.algebraMap_apply K₀ A₀ B₀, IsLocalization.Away.lift_eq]
        exact Polynomial.eval_C⟩
    refine ⟨⟨⊥, inferInstance⟩, ⟨RingHom.ker ev1, hker_max.isPrime⟩, fun heq ↦ ?_⟩
    have hmem : algebraMap A₀ B₀ (Polynomial.X - 1) ∈ RingHom.ker ev1 := by
      rw [RingHom.mem_ker, IsLocalization.Away.lift_eq]
      change Polynomial.eval (1 : K₀) (Polynomial.X - 1) = 0
      simp
    have hbot : (⊥ : Ideal B₀) = RingHom.ker ev1 := congrArg PrimeSpectrum.asIdeal heq
    rw [← hbot, Ideal.mem_bot] at hmem
    have hX1 : (Polynomial.X - 1 : Polynomial K₀) = 0 := hinj_alg (hmem.trans (map_zero _).symm)
    have hc := congrArg (Polynomial.eval (0 : K₀)) hX1
    simp at hc
  exact ⟨hnontrivX, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hinj_all.injOn, exists_dense_isIso_morphismRestrict_of_injOn_closedPoints (K := K₀)
      specLocalizationAwayXHom hinj_all.injOn⟩

/-- The `K`-linear relative Frobenius endomorphism `t ↦ t²` on the affine line over
`K = AlgebraicClosure (ZMod 2)`. -/
@[expose] noncomputable def specRelativeFrobeniusPolyZModTwo :
    Spec (.of (Polynomial (AlgebraicClosure (ZMod 2)))) ⟶
      Spec (.of (Polynomial (AlgebraicClosure (ZMod 2)))) :=
  Spec.map (CommRingCat.ofHom
    (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial (AlgebraicClosure (ZMod 2)))).toRingHom)

/-- Unfolded formula for `specRelativeFrobeniusPolyZModTwo`. -/
theorem specRelativeFrobeniusPolyZModTwo_def :
    specRelativeFrobeniusPolyZModTwo = Spec.map (CommRingCat.ofHom
      (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial (AlgebraicClosure (ZMod 2)))).toRingHom) :=
  by unfold specRelativeFrobeniusPolyZModTwo; rfl

/-- Over `AlgebraicClosure (ZMod 2)`, `specRelativeFrobeniusPolyZModTwo` is a dominant `K`-morphism
of nontrivial varieties injective on closed points that fails to be an isomorphism over any dense
open subscheme, showing `[CharZero K]` is necessary. -/
theorem isDominant_and_injOn_closedPoints_specRelativeFrobeniusPolyZModTwo :
    let K₂ := AlgebraicClosure (ZMod 2); let X₂ := Spec (.of (Polynomial K₂))
    Nontrivial X₂ ∧ X₂.IsVarietyOver K₂ ∧
      specRelativeFrobeniusPolyZModTwo.IsOver (Spec (.of K₂)) ∧
      IsDominant specRelativeFrobeniusPolyZModTwo ∧
      Set.InjOn specRelativeFrobeniusPolyZModTwo (closedPoints X₂) ∧
      ¬ ∃ U : X₂.Opens, Dense (U : Set X₂) ∧ IsIso (specRelativeFrobeniusPolyZModTwo ∣_ U) := by
  let K₂ := AlgebraicClosure (ZMod 2)
  let A₂ := Polynomial K₂
  let φ₂ : A₂ →ₐ[K₂] A₂ := Polynomial.aeval (Polynomial.X ^ 2 : A₂)
  have : CharP K₂ 2 := (Algebra.charP_iff (ZMod 2) K₂ 2).mp inferInstance
  have h2zero : (2 : K₂) = 0 := CharP.cast_eq_zero K₂ 2
  have hφ₂_comp : ∀ p : A₂, φ₂ p = p.comp (Polynomial.X ^ 2) := fun _ ↦ rfl
  have hX2_deg : (Polynomial.X ^ 2 : A₂).natDegree = 2 := Polynomial.natDegree_X_pow 2
  -- Step 1: Show `φ₂` is injective, hence `specRelativeFrobeniusPolyZModTwo` is dominant over `K₂`.
  have hφ₂_inj : Function.Injective φ₂ :=
    (RingHom.injective_iff_ker_eq_bot φ₂.toRingHom).mpr (eq_bot_iff.mpr fun p hp ↦ by
      by_contra hp0
      have hlc : (φ₂ p).leadingCoeff ≠ 0 := by
        rw [hφ₂_comp, Polynomial.leadingCoeff_comp (by rw [hX2_deg]; decide),
          (Polynomial.monic_X_pow 2).leadingCoeff, one_pow, mul_one]
        exact Polynomial.leadingCoeff_ne_zero.mpr hp0
      have hp' : φ₂ p = 0 := hp
      exact hlc (by rw [hp', Polynomial.leadingCoeff_zero]))
  have hover : specRelativeFrobeniusPolyZModTwo.IsOver (Spec (.of K₂)) := ⟨by
    rw [specRelativeFrobeniusPolyZModTwo_def, specOverSpec_over, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun k ↦ φ₂.commutes k))⟩
  have hdom : IsDominant specRelativeFrobeniusPolyZModTwo := by
    rw [specRelativeFrobeniusPolyZModTwo_def]
    exact isDominant_specMap_of_injective hφ₂_inj
  -- Step 2: Prove closed-point injectivity using `(c₁ - c₂)² = 0` in characteristic `2`.
  have hinj_cp : Set.InjOn specRelativeFrobeniusPolyZModTwo (closedPoints (Spec (.of A₂))) :=
    fun q₁ hq₁ q₂ hq₂ h12 ↦ by
      rw [specRelativeFrobeniusPolyZModTwo_def] at h12
      have := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q₁).mp (mem_closedPoints_iff.mp hq₁)
      have := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q₂).mp (mem_closedPoints_iff.mp hq₂)
      obtain ⟨ψ₁, hker₁⟩ := exists_algHom_of_isMaximal (K := K₂) q₁.asIdeal
      obtain ⟨ψ₂, hker₂⟩ := exists_algHom_of_isMaximal (K := K₂) q₂.asIdeal
      have hcomp_ker : RingHom.ker (ψ₁.comp φ₂).toRingHom = RingHom.ker (ψ₂.comp φ₂).toRingHom := by
        ext p
        change φ₂ p ∈ RingHom.ker ψ₁.toRingHom ↔ φ₂ p ∈ RingHom.ker ψ₂.toRingHom
        rw [hker₁, hker₂]
        exact Eq.to_iff (congrArg (p ∈ ·) ((congrArg PrimeSpectrum.asIdeal
          (Spec.map_apply (CommRingCat.ofHom φ₂.toRingHom) q₁)).symm.trans
            ((congrArg _ h12).trans (congrArg PrimeSpectrum.asIdeal
              (Spec.map_apply (CommRingCat.ofHom φ₂.toRingHom) q₂)))))
      have hsq : ψ₁ Polynomial.X ^ 2 = ψ₂ Polynomial.X ^ 2 := by
        simpa [φ₂] using DFunLike.congr_fun (algHom_eq_of_ker_eq hcomp_ker) Polynomial.X
      have hdiff_sq : (ψ₁ Polynomial.X - ψ₂ Polynomial.X) ^ 2 = 0 := by
        rw [sub_sq, hsq, h2zero]; ring_nf; rw [h2zero, mul_zero]
      have hψ_eq := Polynomial.algHom_ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdiff_sq))
      exact PrimeSpectrum.ext
        (hker₁.symm.trans ((congrArg (RingHom.ker ∘ AlgHom.toRingHom) hψ_eq).trans hker₂))
  -- Step 3: Rule out an isomorphism over any nonempty open `U` by comparing `natDegree` mod `2`.
  refine ⟨inferInstance, inferInstance, hover, hdom, hinj_cp, fun ⟨U, hU_dense, _⟩ ↦ ?_⟩
  obtain ⟨y, hyU⟩ := hU_dense.nonempty
  obtain ⟨_, ⟨r, rfl⟩, hyr, hrU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hyU
  have hr : r ≠ 0 := fun h0 ↦ (hyr : r ∉ y.asIdeal) (h0 ▸ y.asIdeal.zero_mem)
  let V : U.toScheme.Opens := U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen r
  have : IsIso (specRelativeFrobeniusPolyZModTwo ∣_ U ∣_ V) :=
    (isPullback_morphismRestrict (specRelativeFrobeniusPolyZModTwo ∣_ U) V).isIso_fst_of_isIso
  have hUV : U.ι ''ᵁ V = PrimeSpectrum.basicOpen r :=
    (U.functor_map_eq_inf (PrimeSpectrum.basicOpen r)).trans (inf_of_le_left hrU)
  have hiso_Dr : IsIso (specRelativeFrobeniusPolyZModTwo ∣_ PrimeSpectrum.basicOpen r) :=
    (MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict specRelativeFrobeniusPolyZModTwo U V ≪≫
        morphismRestrictEq _ hUV) |>.mp inferInstance
  rw [specRelativeFrobeniusPolyZModTwo_def] at hiso_Dr
  let awayHom : CommRingCat.of (Localization.Away r) ⟶
      CommRingCat.of (Localization.Away (φ₂.toRingHom r)) :=
    CommRingCat.ofHom (Localization.awayMap φ₂.toRingHom r)
  have : IsIso (Spec.map awayHom) := (MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (SpecMapRestrictBasicOpenIso (CommRingCat.ofHom φ₂.toRingHom) r) |>.mp hiso_Dr
  let eAway := (Scheme.ΓSpecIso _).symm ≪≫ Scheme.Γ.mapIso (asIso (Spec.map awayHom)).op ≪≫
    Scheme.ΓSpecIso _
  have haway_eq : awayHom = eAway.hom := by
    rw [← cancel_epi (Scheme.ΓSpecIso _).hom, ← Scheme.ΓSpecIso_naturality awayHom]
    dsimp [eAway]; rw [Iso.hom_inv_id_assoc]; rfl
  have hsurj : Function.Surjective (Localization.awayMap φ₂.toRingHom r) := by
    change Function.Surjective awayHom.hom
    rw [haway_eq]
    exact eAway.commRingCatIsoToRingEquiv.surjective
  obtain ⟨z, hz⟩ := hsurj (algebraMap A₂ (Localization.Away (φ₂.toRingHom r)) Polynomial.X)
  obtain ⟨⟨p, _, n, rfl⟩, hzp⟩ := IsLocalization.surj (Submonoid.powers r) z
  dsimp only at hzp
  have hmap := congrArg (Localization.awayMap φ₂.toRingHom r) hzp
  rw [map_mul, hz, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq,
    IsLocalization.map_eq, ← map_mul] at hmap
  have hφr : φ₂.toRingHom r ≠ 0 := fun h0 ↦ hr (hφ₂_inj (h0.trans (map_zero φ₂).symm))
  have hpoly_eq : Polynomial.X * φ₂ (r ^ n) = φ₂ p :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hφr)) hmap
  have hφrn_ne : φ₂ (r ^ n) ≠ 0 :=
    fun h0 ↦ pow_ne_zero n hr (hφ₂_inj (h0.trans (map_zero φ₂).symm))
  have hdeg := congrArg Polynomial.natDegree hpoly_eq
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hφrn_ne, Polynomial.natDegree_X,
    hφ₂_comp, hφ₂_comp, Polynomial.natDegree_comp, Polynomial.natDegree_comp, hX2_deg] at hdeg
  omega

end AlgebraicGeometry.Scheme.Hom
