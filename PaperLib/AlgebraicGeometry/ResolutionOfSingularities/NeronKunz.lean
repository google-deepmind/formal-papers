/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Basic
public import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Length
public import TauCeti.RingTheory.Perfect.PerfectClosure
public import TauCeti.RingTheory.Perfect.Tor
public import TauCeti.RingTheory.RegularLocalRing.Frobenius
public import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Basic
import Mathlib.RingTheory.Flat.CategoryTheory

/-!
# Kunz's Converse and the Radu–André Criterion

This module proves Kunz's converse (flatness of the Frobenius endomorphism on a Noetherian ring of
prime characteristic `p` implies regularity) and the Radu–André converse (flatness of the relative
Frobenius on a flat homomorphism of Noetherian rings of prime characteristic `p` implies that the
homomorphism is regular).

## Main declarations

* `Algebra.isRegularLocalRing_of_flat_frobenius`: local Kunz converse for Noetherian local rings
  of prime characteristic `p`.
* `Algebra.isRegularRing_of_flat_frobenius`: global Kunz converse for Noetherian rings of prime
  characteristic `p`.
* `Algebra.FrobBase`: copy of a commutative ring `A` viewed as an `A`-algebra via Frobenius.
* `Algebra.instCommRingFrobBase`, `Algebra.instAlgebraFrobBase`, `Algebra.frobBaseEquiv`,
  `Algebra.frobBaseEquiv_apply`, `Algebra.frobBaseEquiv_symm_apply`,
  `Algebra.algebraMap_frobBase`, `Algebra.nontrivial_frobBase`: ring/algebra structure,
  evaluation API, and nontriviality witness for `FrobBase`.
* `Algebra.relativeFrobenius`, `Algebra.relativeFrobenius_tmul`,
  `Algebra.relativeFrobenius_tmul_one`, `Algebra.relativeFrobenius_self_bijective`: relative
  Frobenius homomorphism `FrobBase A p ⊗[A] R →+* R`, evaluation lemmas, and self-algebra witness.
* `Algebra.regularAlgebraMap_of_flat_relativeFrobenius`: Radu–André converse for flat
  homomorphisms of Noetherian rings of prime characteristic `p`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory IsLocalRing
open scoped TensorProduct

namespace Algebra

/-! ### 1. Kunz's Converse: Flat Frobenius Implies Regularity -/

section KunzConverse

private abbrev kunzTensorRes {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) (X : ModuleCat.{u} R) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  (((tensoringLeft _).obj X).mapHomologicalComplex _).obj P.complex

private lemma kunz_isZero_Tor_iff {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) (X : ModuleCat.{u} R) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) n).obj X).obj M) ↔
      IsZero ((kunzTensorRes P X).homology n) :=
  ⟨fun h ↦ h.of_iso (P.isoLeftDerivedObj _ n).symm, fun h ↦ h.of_iso (P.isoLeftDerivedObj _ n)⟩

private abbrev kunzTensorResSC {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) (S : ShortComplex (ModuleCat.{u} R)) :
    ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk
    ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.f) _).app P.complex)
    ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.g) _).app P.complex)
    (by ext n : 2; simp [← comp_whiskerRight])

private lemma kunz_shortExact_tensorResSC {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) :
    (kunzTensorResSC P S).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have : Module.Flat R (P.complex.X n) := Module.Flat.of_projective
  refine .mk' (Module.Flat.rTensor_shortComplex_exact _ S hS.exact) ?_ ?_
  · rw [ModuleCat.mono_iff_injective]
    exact Module.Flat.rTensor_preserves_injective_linearMap _
      ((ModuleCat.mono_iff_injective _).1 hS.mono_f)
  · rw [ModuleCat.epi_iff_surjective]
    exact LinearMap.rTensor_surjective _ ((ModuleCat.epi_iff_surjective _).1 hS.epi_g)

/-- Dimension shifting for `Tor` in the first variable toward the kernel `S.X₁`. -/
private theorem isZero_Tor_succ_X₁ {R : Type u} [CommRing R] {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (M : ModuleCat.{u} R) {n : ℕ}
    (h₃ : IsZero (((Tor (ModuleCat.{u} R) (n + 2)).obj S.X₃).obj M))
    (h₂ : IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj S.X₂).obj M)) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj S.X₁).obj M) := by
  let P := CategoryTheory.projectiveResolution M
  have hT := kunz_shortExact_tensorResSC P hS
  rw [kunz_isZero_Tor_iff P] at h₃ h₂ ⊢
  exact (hT.homology_exact₁ (n + 2) (n + 1) rfl).isZero_X₂ (h₃.eq_of_src _ _) (h₂.eq_of_tgt _ _)

/-- Symmetry between `Tor` and `Tor'` in `ModuleCat R` induced by the braiding. -/
private noncomputable def torIsoTor' {R : Type u} [CommRing R] (n : ℕ)
    (X M : ModuleCat.{u} R) :
    ((Tor (ModuleCat.{u} R) n).obj X).obj M ≅ ((Tor' (ModuleCat.{u} R) n).obj M).obj X := by
  let α : (tensoringLeft (ModuleCat.{u} R)).obj X ≅ (tensoringRight (ModuleCat.{u} R)).obj X :=
    NatIso.ofComponents (fun Y ↦ BraidedCategory.braiding X Y) (fun f ↦ by
      simp [tensoringLeft, tensoringRight])
  let e : (((tensoringLeft (ModuleCat.{u} R)).obj X).leftDerived n).obj M ≅
      (((tensoringRight (ModuleCat.{u} R)).obj X).leftDerived n).obj M :=
    { hom := (NatTrans.leftDerived α.hom n).app M
      inv := (NatTrans.leftDerived α.inv n).app M
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← NatTrans.leftDerived_comp, α.hom_inv_id,
          NatTrans.leftDerived_id]
        rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← NatTrans.leftDerived_comp, α.inv_hom_id,
          NatTrans.leftDerived_id]
        rfl }
  exact e

/-- Over a Noetherian local ring, if `Tor_{k+1}(X, M) = 0` for every module `M` and `X` is
finitely generated, then `X` has projective dimension at most `k`. -/
private theorem hasProjectiveDimensionLE_of_isZero_Tor {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] :
    ∀ (k : ℕ) (X : ModuleCat.{u} R) [Module.Finite R X],
      (∀ M : ModuleCat.{u} R, IsZero (((Tor (ModuleCat.{u} R) (k + 1)).obj X).obj M)) →
      HasProjectiveDimensionLE X k
  | 0, X, _, hTor => by
    have hflat : Module.Flat R X :=
      ModuleCat.flat_of_isZero_Tor'_one X fun M ↦ (hTor M).of_iso (torIsoTor' 1 X M).symm
    have hfp : Module.FinitePresentation R X := Module.finitePresentation_of_finite R X
    have hfree : Module.Free R X := Module.free_of_flat_of_isLocalRing
    have hproj : Module.Projective R X := Module.Projective.of_free
    exact projective_iff_hasProjectiveDimensionLT_one.mp
      (ModuleCat.projective_of_categoryTheory_projective X)
  | k + 1, X, _, hTor => by
    obtain ⟨d, f, hf⟩ := Module.Finite.exists_fin' R X
    let S := f.shortComplexKer
    have hS : S.ShortExact := f.shortExact_shortComplexKer hf
    have : Module.Finite R S.X₁ := inferInstanceAs (Module.Finite R f.ker)
    have : Module.Flat R S.X₂ := Module.Flat.of_free
    have : Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective _
    have hX₁ : HasProjectiveDimensionLE S.X₁ k :=
      hasProjectiveDimensionLE_of_isZero_Tor k S.X₁ fun M ↦
        isZero_Tor_succ_X₁ hS M (hTor M) (ModuleCat.isZero_Tor_succ_of_flat S.X₂ M k)
    exact (hS.hasProjectiveDimensionLT_X₃_iff k inferInstance).2 hX₁

/-- **Kunz's Theorem (Converse, Local Case)**: A Noetherian local ring of prime characteristic `p`
whose Frobenius endomorphism is flat is a regular local ring. -/
theorem isRegularLocalRing_of_flat_frobenius {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (hF : (frobenius R p).Flat) : IsRegularLocalRing R := by
  classical
  have hp : p.Prime := Fact.out
  have : ExpChar R p := .prime hp
  let P := PerfectClosure R p
  let i : R →+* P := PerfectClosure.of R p
  have hi_flat : i.Flat := RingHom.Flat.of_isPerfectClosure i p hF
  have hi_inj : Function.Injective i := IsPerfectClosure.injective_of_flat_frobenius i p hF
  -- Pick a finite generating set `x : Fin m → R` of `maximalIdeal R`.
  have hfg : (maximalIdeal R).FG := (maximalIdeal R).fg_of_isNoetherianRing
  obtain ⟨s, hs⟩ := hfg
  let eFin := s.equivFin
  let m : ℕ := s.card
  let x : Fin m → R := fun j ↦ (eFin.symm j).val
  have hx_span : Ideal.span (Set.range x) = maximalIdeal R := by
    rw [← hs]
    congr 1
    ext r
    simp only [Set.mem_range, x, Finset.mem_coe]
    constructor
    · rintro ⟨j, rfl⟩; exact (eFin.symm j).property
    · intro hr; exact ⟨eFin ⟨r, hr⟩, by simp⟩
  let J : Ideal P := (Ideal.span (Set.range (i ∘ x))).radical
  -- `J` is a proper ideal of `P`.
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : P) ∈ Ideal.span (Set.range (i ∘ x)) := by
      have : (1 : P) ∈ J := htop ▸ Submodule.mem_top
      obtain ⟨k, hk⟩ := this
      rwa [one_pow] at hk
    rw [Ideal.mem_span_range_iff_exists_fun] at h1
    obtain ⟨c, hc⟩ := h1
    obtain ⟨n, a, ha⟩ := IsPRadical.pow_mem_of_finite i p c
    have hsum : i (∑ j : Fin m, a j * x j ^ p ^ n) = 1 := by
      rw [map_sum]
      simp_rw [map_mul, map_pow]
      have hterm : ∀ j : Fin m, i (a j) * i (x j) ^ p ^ n = (c j * i (x j)) ^ p ^ n := fun j ↦ by
        rw [mul_pow, ← ha j]
      simp_rw [hterm]
      have h1' : (∑ j : Fin m, c j * i (x j)) ^ p ^ n = 1 := by
        change (∑ j : Fin m, c j * (i ∘ x) j) ^ p ^ n = 1
        rw [hc, one_pow]
      rwa [← sum_pow_char_pow]
    have h1R : ∑ j : Fin m, a j * x j ^ p ^ n = 1 := hi_inj (hsum.trans (map_one i).symm)
    have hmem : (1 : R) ∈ maximalIdeal R := by
      rw [← h1R]
      refine Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ ?_
      have hxj : x j ∈ maximalIdeal R := hx_span ▸ Ideal.subset_span ⟨j, rfl⟩
      exact Ideal.pow_mem_of_mem _ hxj (p ^ n) (pow_pos hp.pos n)
    exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one)
  have hNontriv : Nontrivial (P ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_ne_top
  -- `R ⧸ maximalIdeal R` is a direct summand of `P ⧸ J` as an `R`-module.
  let κ := R ⧸ maximalIdeal R
  let : Field κ := Ideal.Quotient.field (maximalIdeal R)
  let fR : R →+* P ⧸ J := (Ideal.Quotient.mk J).comp i
  have hker : maximalIdeal R ≤ RingHom.ker fR := by
    rw [← hx_span, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change Ideal.Quotient.mk J (i (x j)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.le_radical (Ideal.subset_span ⟨j, rfl⟩)
  let φ : κ →+* P ⧸ J := Ideal.Quotient.lift (maximalIdeal R) fR hker
  let : Algebra κ (P ⧸ J) := φ.toAlgebra
  -- Find a `κ`-linear retraction `r : P ⧸ J →ₗ[κ] κ` with `r 1 = 1`.
  let ιK : κ →ₗ[κ] P ⧸ J := Algebra.linearMap κ (P ⧸ J)
  have hιK_inj : Function.Injective ιK := RingHom.injective φ
  obtain ⟨rK, hrK⟩ := LinearMap.exists_leftInverse_of_injective ιK
    (LinearMap.ker_eq_bot.mpr hιK_inj)
  -- Restrict scalars to `R` to obtain a split monomorphism in `ModuleCat R`.
  let Qmod : ModuleCat.{u} R :=
    (ModuleCat.restrictScalars i).obj (ModuleCat.of P (P ⧸ J))
  let toQ : ↥Qmod → P ⧸ J := _root_.id
  let ofQ : P ⧸ J → ↥Qmod := _root_.id
  let ιR : ModuleCat.of R κ ⟶ Qmod :=
    ModuleCat.homEquiv.symm
      { toFun := fun a ↦ ofQ (φ a)
        map_add' := fun a b ↦ map_add φ a b
        map_smul' := fun r a ↦ by
          change ofQ (φ (r • a)) = ofQ (i r • φ a)
          have h1 : r • a = Ideal.Quotient.mk (maximalIdeal R) r * a := rfl
          rw [h1, map_mul]
          rfl }
  let rR : Qmod ⟶ ModuleCat.of R κ :=
    ModuleCat.homEquiv.symm
      { toFun := fun z ↦ rK (toQ z)
        map_add' := fun z₁ z₂ ↦ rK.map_add (toQ z₁) (toQ z₂)
        map_smul' := fun r z ↦ by
          change rK (i r • toQ z) = r • rK (toQ z)
          have h1 : i r • toQ z = Ideal.Quotient.mk (maximalIdeal R) r • toQ z := by
            change Ideal.Quotient.mk J (i r) * toQ z =
              φ (Ideal.Quotient.mk (maximalIdeal R) r) * toQ z
            rfl
          rw [h1, rK.map_smul]
          rfl }
  have hcomp : ιR ≫ rR = 𝟙 (ModuleCat.of R κ) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro a
    exact LinearMap.congr_fun hrK a
  -- Therefore `Tor_{m+1}^R(κ, M) = 0` for every `M : ModuleCat R`.
  have hTor : ∀ M : ModuleCat.{u} R,
      IsZero (((Tor (ModuleCat.{u} R) (m + 1)).obj (ModuleCat.of R κ)).obj M) := by
    intro M
    have hQ : IsZero (((Tor (ModuleCat.{u} R) (m + 1)).obj Qmod).obj M) :=
      TauCeti.isZero_Tor_restrictScalars_quotient_radical_span_range p hi_flat M (i ∘ x)
        (Nat.lt_succ_self m)
    refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
    have hnat : (((Tor (ModuleCat.{u} R) (m + 1)).map ιR).app M) ≫
        (((Tor (ModuleCat.{u} R) (m + 1)).map rR).app M) =
        𝟙 (((Tor (ModuleCat.{u} R) (m + 1)).obj (ModuleCat.of R κ)).obj M) := by
      rw [← NatTrans.comp_app, ← Functor.map_comp, hcomp, CategoryTheory.Functor.map_id]
      rfl
    rw [← hnat, hQ.eq_of_tgt (((Tor (ModuleCat.{u} R) (m + 1)).map ιR).app M) 0, zero_comp]
  have hpd : HasProjectiveDimensionLE (ModuleCat.of R κ) m :=
    hasProjectiveDimensionLE_of_isZero_Tor m (ModuleCat.of R κ) hTor
  have hpd' : HasProjectiveDimensionLE
      (ModuleCat.of R (Shrink.{u} (R ⧸ maximalIdeal R))) m :=
    hasProjectiveDimensionLT_of_iso (Shrink.linearEquiv.{u} R κ).symm.toModuleIso (m + 1)
  exact TauCeti.IsRegularLocalRing.of_hasProjectiveDimensionLE m

/-- **Kunz's Theorem (Converse, Global Case)**: A Noetherian ring of prime characteristic `p` whose
Frobenius endomorphism is flat is a regular ring. -/
theorem isRegularRing_of_flat_frobenius {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hF : (frobenius R p).Flat) :
    IsRegularRing R := by
  have hp : p.Prime := Fact.out
  have : ExpChar R p := .prime hp
  refine isRegularRing_iff.mpr fun J hJ ↦ ?_
  have hQ : J.comap (frobenius R p) = J.comap (RingHom.id R) := by
    ext a
    exact hJ.pow_mem_iff_mem p hp.pos
  have : CharP (Localization.AtPrime J) p := (CharP.charP_iff_prime_eq_zero hp).2 <| by
    rw [← map_natCast (algebraMap R _), CharP.cast_eq_zero, map_zero]
  have : ExpChar (Localization.AtPrime J) p := .prime hp
  -- Transfer flatness of Frobenius from `R` to `Localization.AtPrime J`.
  have hloc : (Localization.localRingHom (J.comap (frobenius R p)) J (frobenius R p) rfl).Flat :=
    RingHom.Flat.localRingHom hF J (J.comap (frobenius R p)) rfl
  have hcomp : Localization.localRingHom (J.comap (frobenius R p)) J (frobenius R p) rfl =
      (frobenius (Localization.AtPrime J) p).comp
        (Localization.localRingHom (J.comap (frobenius R p)) J (RingHom.id R) hQ) :=
    IsLocalization.ringHom_ext (J.comap (frobenius R p)).primeCompl <| RingHom.ext fun a ↦ by
      simp [Localization.localRingHom_to_map, frobenius_def]
  have heq : J.comap (frobenius R p) = J := hQ
  let e : Localization.AtPrime (J.comap (frobenius R p)) ≃+* Localization.AtPrime J :=
    IsLocalization.ringEquivOfRingEquiv (M := (J.comap (frobenius R p)).primeCompl)
      (T := J.primeCompl) (Localization.AtPrime (J.comap (frobenius R p)))
      (Localization.AtPrime J) (RingEquiv.refl R) (by
        ext r
        simp [heq])
  have he_eq : Localization.localRingHom (J.comap (frobenius R p)) J (RingHom.id R) hQ =
      e.toRingHom :=
    IsLocalization.ringHom_ext (J.comap (frobenius R p)).primeCompl <| RingHom.ext fun a ↦ by
      simp [e, Localization.localRingHom_to_map]
  have hF_loc : (frobenius (Localization.AtPrime J) p).Flat := by
    have h1 : (Localization.localRingHom (J.comap (frobenius R p)) J (frobenius R p) rfl).comp
        e.symm.toRingHom = frobenius (Localization.AtPrime J) p := by
      rw [hcomp, he_eq, RingHom.comp_assoc, RingEquiv.toRingHom_comp_symm_toRingHom,
        RingHom.comp_id]
    rw [← h1]
    exact (RingHom.Flat.of_bijective (f := e.symm.toRingHom) e.symm.bijective).comp hloc
  exact isRegularLocalRing_of_flat_frobenius p hF_loc

end KunzConverse

/-! ### 2. Radu–André Converse: Flat Relative Frobenius Implies Regular Algebra Map -/

section RaduAndre

/-- A copy of a commutative ring `A` viewed as an `A`-algebra via the `p`-th power Frobenius
`a ↦ a ^ p`. -/
@[ext]
structure FrobBase (A : Type u) (p : ℕ) where
  /-- The underlying element of `A`. -/
  val : A

/-- The commutative ring structure on `FrobBase A p`, inherited componentwise from `A`. -/
instance instCommRingFrobBase {A : Type u} [CommRing A] {p : ℕ} : CommRing (FrobBase A p) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  mul x y := ⟨x.val * y.val⟩
  one := ⟨1⟩
  npow n x := ⟨x.val ^ n⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add_assoc a b c := congrArg FrobBase.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg FrobBase.mk (zero_add a.val)
  add_zero a := congrArg FrobBase.mk (add_zero a.val)
  add_comm a b := congrArg FrobBase.mk (add_comm a.val b.val)
  neg_add_cancel a := congrArg FrobBase.mk (neg_add_cancel a.val)
  sub_eq_add_neg a b := congrArg FrobBase.mk (sub_eq_add_neg a.val b.val)
  nsmul_zero a := congrArg FrobBase.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg FrobBase.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg FrobBase.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg FrobBase.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg FrobBase.mk (SubNegMonoid.zsmul_neg' n a.val)
  left_distrib a b c := congrArg FrobBase.mk (left_distrib a.val b.val c.val)
  right_distrib a b c := congrArg FrobBase.mk (right_distrib a.val b.val c.val)
  zero_mul a := congrArg FrobBase.mk (zero_mul a.val)
  mul_zero a := congrArg FrobBase.mk (mul_zero a.val)
  mul_assoc a b c := congrArg FrobBase.mk (mul_assoc a.val b.val c.val)
  one_mul a := congrArg FrobBase.mk (one_mul a.val)
  mul_one a := congrArg FrobBase.mk (mul_one a.val)
  mul_comm a b := congrArg FrobBase.mk (mul_comm a.val b.val)
  npow_zero a := congrArg FrobBase.mk (pow_zero a.val)
  npow_succ n a := congrArg FrobBase.mk (pow_succ a.val n)
  natCast_zero := congrArg FrobBase.mk Nat.cast_zero
  natCast_succ n := congrArg FrobBase.mk (Nat.cast_succ n)
  intCast_ofNat n := congrArg FrobBase.mk (Int.cast_natCast n)
  intCast_negSucc n := congrArg FrobBase.mk (Int.cast_negSucc n)

/-- The canonical ring isomorphism `FrobBase A p ≃+* A`. -/
def frobBaseEquiv (A : Type u) [CommRing A] (p : ℕ) : FrobBase A p ≃+* A where
  toFun := FrobBase.val
  invFun := FrobBase.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Evaluating `frobBaseEquiv A p` extracts the underlying element of `A`. -/
@[simp]
theorem frobBaseEquiv_apply {A : Type u} [CommRing A] {p : ℕ} (x : FrobBase A p) :
    frobBaseEquiv A p x = x.val := rfl

/-- Evaluating `(frobBaseEquiv A p).symm` wraps an element of `A` into `FrobBase A p`. -/
@[simp]
theorem frobBaseEquiv_symm_apply {A : Type u} [CommRing A] (p : ℕ) (a : A) :
    (frobBaseEquiv A p).symm a = ⟨a⟩ := rfl

/-- If `A` is nontrivial, then `FrobBase A p` is nontrivial. -/
theorem nontrivial_frobBase {A : Type u} [CommRing A] [Nontrivial A] (p : ℕ) :
    Nontrivial (FrobBase A p) :=
  (frobBaseEquiv A p).symm.injective.nontrivial

/-- The Frobenius `A`-algebra structure on `FrobBase A p` sending `a ↦ ⟨a ^ p⟩`. -/
noncomputable instance instAlgebraFrobBase (A : Type u) [CommRing A] (p : ℕ)
    [Fact p.Prime] [CharP A p] : Algebra A (FrobBase A p) :=
  have : ExpChar A p := .prime Fact.out
  ((frobBaseEquiv A p).symm.toRingHom.comp (frobenius A p)).toAlgebra

/-- The Frobenius `A`-algebra map sends `a : A` to `⟨a ^ p⟩ : FrobBase A p`. -/
@[simp]
theorem algebraMap_frobBase (A : Type u) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p] (a : A) :
    algebraMap A (FrobBase A p) a = ⟨a ^ p⟩ := by
  change (frobBaseEquiv A p).symm (a ^ p) = ⟨a ^ p⟩
  rfl

/-- The **relative Frobenius** homomorphism `FrobBase A p ⊗[A] R →+* R`, sending
`⟨a⟩ ⊗ₜ r ↦ algebraMap A R a * r ^ p`. -/
noncomputable def relativeFrobenius (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]
    (p : ℕ) [Fact p.Prime] [CharP A p] : FrobBase A p ⊗[A] R →+* R := by
  classical
  by_cases hN : Nontrivial R
  · have hp : p.Prime := Fact.out
    have : CharP R p := (CharP.charP_iff_prime_eq_zero hp).2 <| by
      rw [← map_natCast (algebraMap A R), CharP.cast_eq_zero, map_zero]
    have : ExpChar R p := .prime hp
    let : Algebra A (FrobBase R p) :=
      ((frobBaseEquiv R p).symm.toRingHom.comp ((frobenius R p).comp (algebraMap A R))).toAlgebra
    let f : FrobBase A p →ₐ[A] FrobBase R p :=
      { toFun := fun x ↦ ⟨algebraMap A R x.val⟩
        map_one' := congrArg FrobBase.mk (map_one _)
        map_mul' := fun x y ↦ congrArg FrobBase.mk (map_mul _ _ _)
        map_zero' := congrArg FrobBase.mk (map_zero _)
        map_add' := fun x y ↦ congrArg FrobBase.mk (map_add _ _ _)
        commutes' := fun a ↦ congrArg FrobBase.mk (map_pow (algebraMap A R) a p) }
    let g : R →ₐ[A] FrobBase R p :=
      { toRingHom := (frobBaseEquiv R p).symm.toRingHom.comp (frobenius R p)
        commutes' := fun _ ↦ rfl }
    exact (frobBaseEquiv R p).toRingHom.comp
      (Algebra.TensorProduct.lift f g (fun _ _ ↦ mul_comm _ _)).toRingHom
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hN
    exact
      { toFun := fun _ ↦ 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ ↦ Subsingleton.elim _ _ }

/-- The relative Frobenius sends a pure tensor `⟨a⟩ ⊗ₜ r` to `algebraMap A R a * r ^ p`. -/
@[simp]
theorem relativeFrobenius_tmul (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]
    (p : ℕ) [Fact p.Prime] [CharP A p] (a : A) (r : R) :
    relativeFrobenius A R p (⟨a⟩ ⊗ₜ[A] r) = algebraMap A R a * r ^ p := by
  classical
  dsimp only [relativeFrobenius]
  split_ifs with hN
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.toRingHom_eq_coe, frobBaseEquiv_apply]
    rfl
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hN
    exact Subsingleton.elim _ _

/-- On `⟨a⟩ ⊗ₜ 1`, the relative Frobenius reduces to `algebraMap A R a`. -/
theorem relativeFrobenius_tmul_one (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]
    (p : ℕ) [Fact p.Prime] [CharP A p] (a : A) :
    relativeFrobenius A R p (⟨a⟩ ⊗ₜ[A] (1 : R)) = algebraMap A R a := by
  rw [relativeFrobenius_tmul, one_pow, mul_one]

/-- For the identity `A`-algebra, the relative Frobenius `FrobBase A p ⊗[A] A →+* A` is
bijective. -/
theorem relativeFrobenius_self_bijective (A : Type u) [CommRing A] (p : ℕ)
    [Fact p.Prime] [CharP A p] :
    Function.Bijective (relativeFrobenius A A p) := by
  let e : FrobBase A p ⊗[A] A ≃ A :=
    (_root_.TensorProduct.rid A (FrobBase A p)).toEquiv.trans (frobBaseEquiv A p).toEquiv
  have heq : (relativeFrobenius A A p : FrobBase A p ⊗[A] A → A) = e := by
    funext z
    induction z using TensorProduct.inductionOn with
    | tmul x r =>
      cases x with | mk a =>
      rw [relativeFrobenius_tmul]
      change a * r ^ p = (r • (⟨a⟩ : FrobBase A p)).val
      change a * r ^ p = r ^ p * a
      exact mul_comm a (r ^ p)
    | add z₁ z₂ h₁ h₂ =>
      change relativeFrobenius A A p (z₁ + z₂) =
        frobBaseEquiv A p (_root_.TensorProduct.rid A (FrobBase A p) (z₁ + z₂))
      rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) h₁ h₂
  rw [heq]
  exact e.bijective

/-- Forward ring homomorphism transferring `B₁ ⊗[A₁] R → B₂ ⊗[A₂] R` across ring isomorphisms,
bundled with its value on pure tensors. -/
private noncomputable def baseChangeTensorFwd {A₁ A₂ B₁ B₂ R : Type u} [CommRing A₁] [CommRing A₂]
    [CommRing B₁] [CommRing B₂] [CommRing R] [Algebra A₁ B₁] [Algebra A₂ B₂]
    [Algebra A₁ R] [Algebra A₂ R] (eA : A₁ ≃+* A₂) (eB : B₁ ≃+* B₂)
    (hB : ∀ a : A₁, eB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (eA a))
    (hR : ∀ a : A₁, algebraMap A₂ R (eA a) = algebraMap A₁ R a) :
    { f : B₁ ⊗[A₁] R →+* B₂ ⊗[A₂] R // ∀ b r, f (b ⊗ₜ[A₁] r) = eB b ⊗ₜ[A₂] r } := by
  let : Algebra A₁ (B₂ ⊗[A₂] R) :=
    ((Algebra.TensorProduct.includeLeftRingHom (R := A₂) (A := B₂) (B := R)).comp
      ((algebraMap A₂ B₂).comp eA.toRingHom)).toAlgebra
  let fwdL : B₁ →ₐ[A₁] B₂ ⊗[A₂] R :=
    { toFun := fun b ↦ eB b ⊗ₜ[A₂] (1 : R)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun x y ↦ by rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      map_zero' := by rw [map_zero, TensorProduct.zero_tmul]
      map_add' := fun x y ↦ by rw [map_add, TensorProduct.add_tmul]
      commutes' := fun a ↦ by
        change eB (algebraMap A₁ B₁ a) ⊗ₜ[A₂] (1 : R) = algebraMap A₂ B₂ (eA a) ⊗ₜ[A₂] (1 : R)
        rw [hB a] }
  let fwdR : R →ₐ[A₁] B₂ ⊗[A₂] R :=
    { toFun := fun r ↦ (1 : B₂) ⊗ₜ[A₂] r
      map_one' := rfl
      map_mul' := fun r₁ r₂ ↦ by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      map_zero' := TensorProduct.tmul_zero _ _
      map_add' := fun r₁ r₂ ↦ TensorProduct.tmul_add _ _ _
      commutes' := fun a ↦ by
        change (1 : B₂) ⊗ₜ[A₂] (algebraMap A₁ R a) = algebraMap A₂ B₂ (eA a) ⊗ₜ[A₂] (1 : R)
        rw [← hR a, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one] }
  refine ⟨(Algebra.TensorProduct.lift fwdL fwdR (fun _ _ ↦ Commute.all _ _)).toRingHom,
    fun b r ↦ ?_⟩
  change (Algebra.TensorProduct.lift fwdL fwdR (fun _ _ ↦ Commute.all _ _)) (b ⊗ₜ[A₁] r) = _
  rw [Algebra.TensorProduct.lift_tmul]
  change (eB b ⊗ₜ[A₂] (1 : R)) * ((1 : B₂) ⊗ₜ[A₂] r) = eB b ⊗ₜ[A₂] r
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Transfer a tensor product `B₁ ⊗[A₁] R` across ring isomorphisms `A₁ ≃+* A₂` and `B₁ ≃+* B₂`. -/
private noncomputable def baseChangeTensorEquiv {A₁ A₂ B₁ B₂ R : Type u} [CommRing A₁]
    [CommRing A₂] [CommRing B₁] [CommRing B₂] [CommRing R] [Algebra A₁ B₁] [Algebra A₂ B₂]
    [Algebra A₁ R] [Algebra A₂ R] (eA : A₁ ≃+* A₂) (eB : B₁ ≃+* B₂)
    (hB : ∀ a : A₁, eB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (eA a))
    (hR : ∀ a : A₁, algebraMap A₂ R (eA a) = algebraMap A₁ R a) :
    B₁ ⊗[A₁] R ≃+* B₂ ⊗[A₂] R :=
  have hB' : ∀ a : A₂, eB.symm (algebraMap A₂ B₂ a) = algebraMap A₁ B₁ (eA.symm a) := fun a ↦ by
    have h : eB (algebraMap A₁ B₁ (eA.symm a)) = algebraMap A₂ B₂ a := by
      rw [hB, eA.apply_symm_apply]
    rw [← h, eB.symm_apply_apply]
  have hR' : ∀ a : A₂, algebraMap A₁ R (eA.symm a) = algebraMap A₂ R a := fun a ↦ by
    rw [← hR (eA.symm a), eA.apply_symm_apply]
  let fwd := baseChangeTensorFwd eA eB hB hR
  let bwd := baseChangeTensorFwd eA.symm eB.symm hB' hR'
  { toFun := fwd.val
    invFun := bwd.val
    left_inv := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul b r =>
        rw [fwd.property, bwd.property, eB.symm_apply_apply]
      | add z₁ z₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    right_inv := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul b r =>
        rw [bwd.property, fwd.property, eB.apply_symm_apply]
      | add z₁ z₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    map_mul' := map_mul fwd.val
    map_add' := map_add fwd.val }

private theorem baseChangeTensorEquiv_tmul {A₁ A₂ B₁ B₂ R : Type u} [CommRing A₁] [CommRing A₂]
    [CommRing B₁] [CommRing B₂] [CommRing R] [Algebra A₁ B₁] [Algebra A₂ B₂]
    [Algebra A₁ R] [Algebra A₂ R] (eA : A₁ ≃+* A₂) (eB : B₁ ≃+* B₂)
    (hB : ∀ a : A₁, eB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (eA a))
    (hR : ∀ a : A₁, algebraMap A₂ R (eA a) = algebraMap A₁ R a) (b : B₁) (r : R) :
    baseChangeTensorEquiv eA eB hB hR (b ⊗ₜ[A₁] r) = eB b ⊗ₜ[A₂] r :=
  (baseChangeTensorFwd eA eB hB hR).property b r

/-- **Radu–André Theorem (Converse)**: If `A → R` is a flat homomorphism of Noetherian rings of
prime characteristic `p` whose relative Frobenius `FrobBase A p ⊗[A] R → R` is flat, then
`A → R` is a regular ring map. -/
theorem regularAlgebraMap_of_flat_relativeFrobenius {A R : Type u} [CommRing A] [CommRing R]
    [Algebra A R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP A p]
    [Module.Flat A R] (hΦ : (relativeFrobenius A R p).Flat) :
    TauCeti.Excellence.RegularAlgebraMap A R := by
  have hp : p.Prime := Fact.out
  have : ExpChar A p := .prime hp
  refine ⟨inferInstance, fun P hP ↦ ⟨inferInstance, fun L _ _ _ _ ↦ ?_⟩⟩
  -- Transfer regularity from `L ⊗[A] R` to `L ⊗[κ(P)] (κ(P) ⊗[A] R)` via `cancelBaseChange`.
  let : Algebra A L := ((algebraMap P.ResidueField L).comp (algebraMap A P.ResidueField)).toAlgebra
  have : IsScalarTower A P.ResidueField L := .of_algebraMap_eq' rfl
  let eCancel : L ⊗[P.ResidueField] (P.Fiber R) ≃ₐ[L] L ⊗[A] R :=
    Algebra.TensorProduct.cancelBaseChange A P.ResidueField L L R
  suffices hReg : IsRegularRing (L ⊗[A] R) from
    IsRegularRing.of_ringEquiv eCancel.symm.toRingEquiv
  -- `L ⊗[A] R` is Noetherian since `P.Fiber R` is Noetherian and `L / κ(P)` is finite.
  have hNoethL : IsNoetherianRing (L ⊗[P.ResidueField] P.Fiber R) := by
    let : Algebra (P.Fiber R) (L ⊗[P.ResidueField] P.Fiber R) :=
      Algebra.TensorProduct.rightAlgebra
    have : Module.Finite (P.Fiber R) (L ⊗[P.ResidueField] P.Fiber R) := by
      let eComm : (P.Fiber R) ⊗[P.ResidueField] L ≃ₗ[P.Fiber R] L ⊗[P.ResidueField] P.Fiber R :=
        { toLinearMap :=
            { toFun := (TensorProduct.comm P.ResidueField (P.Fiber R) L).toLinearMap
              map_add' := map_add _
              map_smul' := fun b z ↦ by
                induction z using TensorProduct.inductionOn with
                | tmul b' x =>
                  change x ⊗ₜ[P.ResidueField] (b * b') =
                    (1 ⊗ₜ[P.ResidueField] b) * (x ⊗ₜ[P.ResidueField] b')
                  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
                | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂] }
          invFun := (TensorProduct.comm P.ResidueField (P.Fiber R) L).symm
          left_inv := (TensorProduct.comm P.ResidueField (P.Fiber R) L).left_inv
          right_inv := (TensorProduct.comm P.ResidueField (P.Fiber R) L).right_inv }
      exact Module.Finite.equiv eComm
    exact Algebra.FiniteType.isNoetherianRing (P.Fiber R) (L ⊗[P.ResidueField] P.Fiber R)
  have hNoeth : IsNoetherianRing (L ⊗[A] R) :=
    isNoetherianRing_of_ringEquiv _ eCancel.toRingEquiv
  rcases subsingleton_or_nontrivial (L ⊗[A] R) with _ | _
  · exact isRegularRing_iff.mpr fun q hq ↦ absurd (Subsingleton.elim q ⊤) hq.ne_top
  -- Compute characteristics of `L` and `L ⊗[A] R`.
  have hCharL : CharP L p := (CharP.charP_iff_prime_eq_zero hp).2 <| by
    rw [← map_natCast (algebraMap A L), CharP.cast_eq_zero, map_zero]
  have : ExpChar L p := .prime hp
  have hCharLR : CharP (L ⊗[A] R) p :=
    charP_of_injective_algebraMap (algebraMap L (L ⊗[A] R)).injective p
  have : ExpChar (L ⊗[A] R) p := .prime hp
  -- Show `(frobenius (L ⊗[A] R) p).Flat` by factoring through the base change of `Φ`.
  let FA := FrobBase A p
  let FL := FrobBase L p
  let : Algebra A FL :=
    ((frobBaseEquiv L p).symm.toRingHom.comp ((frobenius L p).comp (algebraMap A L))).toAlgebra
  have : IsScalarTower A L FL := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra FA FL :=
    { smul := fun a x ↦ ⟨algebraMap A L a.val * x.val⟩
      algebraMap :=
        { toFun := fun a ↦ ⟨algebraMap A L a.val⟩
          map_one' := congrArg FrobBase.mk (map_one _)
          map_mul' := fun a b ↦ congrArg FrobBase.mk (map_mul _ _ _)
          map_zero' := congrArg FrobBase.mk (map_zero _)
          map_add' := fun a b ↦ congrArg FrobBase.mk (map_add _ _ _) }
      commutes' := fun a x ↦ congrArg FrobBase.mk (mul_comm _ _)
      smul_def' := fun _ _ ↦ rfl }
  have : IsScalarTower A FA FL := .of_algebraMap_eq fun a ↦
    congrArg FrobBase.mk (map_pow (algebraMap A L) a p).symm
  let : Algebra FA R := ((algebraMap A R).comp (frobBaseEquiv A p).toRingHom).toAlgebra
  -- View `relativeFrobenius A R p` as an `FA`-algebra homomorphism.
  let Φ : FA ⊗[A] R →ₐ[FA] R :=
    { toRingHom := relativeFrobenius A R p
      commutes' := fun a ↦ by
        change relativeFrobenius A R p (a ⊗ₜ[A] 1) = algebraMap A R a.val
        rw [show a = ⟨a.val⟩ from rfl, relativeFrobenius_tmul, one_pow, mul_one] }
  -- Step 1: `includeRight : L ⊗[A] R →+* FL ⊗[L] (L ⊗[A] R)` is flat (since `L` is a field).
  have : Module.Flat L FL := Module.Flat.of_free
  have hf₁ : (Algebra.TensorProduct.includeRight (R := L) (A := FL)
      (B := L ⊗[A] R)).toRingHom.Flat := by
    rw [RingHom.Flat]
    let : Algebra (L ⊗[A] R) (FL ⊗[L] (L ⊗[A] R)) :=
      (Algebra.TensorProduct.includeRight (R := L) (A := FL) (B := L ⊗[A] R)).toRingHom.toAlgebra
    let eComm : (L ⊗[A] R) ⊗[L] FL ≃ₗ[L ⊗[A] R] FL ⊗[L] (L ⊗[A] R) :=
      { toLinearMap :=
          { toFun := (TensorProduct.comm L (L ⊗[A] R) FL).toLinearMap
            map_add' := map_add _
            map_smul' := fun b z ↦ by
              induction z using TensorProduct.inductionOn with
              | tmul b' x =>
                change x ⊗ₜ[L] (b * b') = (1 ⊗ₜ[L] b) * (x ⊗ₜ[L] b')
                rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
              | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂] }
        invFun := (TensorProduct.comm L (L ⊗[A] R) FL).symm
        left_inv := (TensorProduct.comm L (L ⊗[A] R) FL).left_inv
        right_inv := (TensorProduct.comm L (L ⊗[A] R) FL).right_inv }
    exact Module.Flat.of_linearEquiv eComm.symm
  -- Step 2: `FL ⊗[L] (L ⊗[A] R) ≃+* FL ⊗[FA] (FA ⊗[A] R)`.
  let e₁ : FL ⊗[L] (L ⊗[A] R) ≃ₐ[FL] FL ⊗[FA] (FA ⊗[A] R) :=
    (Algebra.TensorProduct.cancelBaseChange A L FL FL R).trans
      (Algebra.TensorProduct.cancelBaseChange A FA FL FL R).symm
  -- Step 3: Base change `ψ := id ⊗ Φ : FL ⊗[FA] (FA ⊗[A] R) →+* FL ⊗[FA] R` is flat.
  let ψ : FL ⊗[FA] (FA ⊗[A] R) →ₐ[FL] FL ⊗[FA] R :=
    Algebra.TensorProduct.map (AlgHom.id FL FL) Φ
  have hψ : ψ.toRingHom.Flat := by
    let : Algebra (FA ⊗[A] R) R := Φ.toRingHom.toAlgebra
    have : IsScalarTower FA (FA ⊗[A] R) R := .of_algebraMap_eq fun a ↦ (Φ.commutes a).symm
    have : Module.Flat (FA ⊗[A] R) R := hΦ
    let S := FL ⊗[FA] (FA ⊗[A] R)
    let : Algebra (FA ⊗[A] R) S := Algebra.TensorProduct.rightAlgebra
    let : Algebra S (FL ⊗[FA] R) := ψ.toRingHom.toAlgebra
    let : Algebra (FA ⊗[A] R) (FL ⊗[FA] R) :=
      (ψ.toRingHom.comp (algebraMap (FA ⊗[A] R) S)).toAlgebra
    have : IsScalarTower (FA ⊗[A] R) S (FL ⊗[FA] R) := .of_algebraMap_eq' rfl
    let gR : R →ₐ[FA ⊗[A] R] FL ⊗[FA] R :=
      { toFun := fun r ↦ (1 : FL) ⊗ₜ[FA] r
        map_one' := rfl
        map_mul' := fun r₁ r₂ ↦ by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        map_zero' := TensorProduct.tmul_zero _ _
        map_add' := fun r₁ r₂ ↦ TensorProduct.tmul_add _ _ _
        commutes' := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul a r =>
            change (1 : FL) ⊗ₜ[FA] (relativeFrobenius A R p (a ⊗ₜ[A] r)) =
              ψ ((1 : FL) ⊗ₜ[FA] (a ⊗ₜ[A] r))
            simp [ψ, Φ]
          | add z₁ z₂ h₁ h₂ =>
            simp only [map_add, TensorProduct.tmul_add] at h₁ h₂ ⊢
            rw [h₁, h₂] }
    let eBC_fwd : S ⊗[FA ⊗[A] R] R →ₐ[S] FL ⊗[FA] R :=
      Algebra.TensorProduct.lift (Algebra.ofId S (FL ⊗[FA] R)) gR (fun _ _ ↦ Commute.all _ _)
    let eBC_bwd : FL ⊗[FA] R →ₗ[FA] S ⊗[FA ⊗[A] R] R :=
      _root_.TensorProduct.lift
        (LinearMap.mk₂ FA
          (fun (x : FL) (r : R) ↦ (x ⊗ₜ[FA] (1 : FA ⊗[A] R)) ⊗ₜ[FA ⊗[A] R] r)
          (fun x₁ x₂ r ↦ by rw [TensorProduct.add_tmul, TensorProduct.add_tmul])
          (fun a x r ↦ by rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul'])
          (fun x r₁ r₂ ↦ TensorProduct.tmul_add _ _ _)
          (fun a x r ↦ by
            have ha : a • r = (algebraMap FA (FA ⊗[A] R) a) • r :=
              (IsScalarTower.algebraMap_smul (FA ⊗[A] R) a r).symm
            rw [ha, ← TensorProduct.smul_tmul]
            have hs : (algebraMap FA (FA ⊗[A] R) a) • (x ⊗ₜ[FA] (1 : FA ⊗[A] R)) =
                a • (x ⊗ₜ[FA] (1 : FA ⊗[A] R)) := by
              change ((1 : FL) ⊗ₜ[FA] (algebraMap FA (FA ⊗[A] R) a)) *
                (x ⊗ₜ[FA] (1 : FA ⊗[A] R)) = (a • x) ⊗ₜ[FA] (1 : FA ⊗[A] R)
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
                Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
            rw [hs]
            exact TensorProduct.smul_tmul' a (x ⊗ₜ[FA] (1 : FA ⊗[A] R)) r))
    have heBC_bwd (x : FL) (r : R) :
        eBC_bwd (x ⊗ₜ[FA] r) = (x ⊗ₜ[FA] (1 : FA ⊗[A] R)) ⊗ₜ[FA ⊗[A] R] r := rfl
    let eBC : S ⊗[FA ⊗[A] R] R ≃ₗ[S] FL ⊗[FA] R :=
      { toLinearMap := eBC_fwd.toLinearMap
        invFun := eBC_bwd
        left_inv := fun z ↦ by
          change eBC_bwd (eBC_fwd z) = z
          induction z using TensorProduct.inductionOn with
          | tmul s r =>
            induction s using TensorProduct.inductionOn with
            | tmul x t =>
              have hf : eBC_fwd ((x ⊗ₜ[FA] t) ⊗ₜ[FA ⊗[A] R] r) = x ⊗ₜ[FA] (Φ t * r) := by
                change ψ (x ⊗ₜ[FA] t) * ((1 : FL) ⊗ₜ[FA] r) = x ⊗ₜ[FA] (Φ t * r)
                simp [ψ, Algebra.TensorProduct.tmul_mul_tmul]
              rw [hf, heBC_bwd]
              have hΦt : Φ t * r = t • r := rfl
              rw [hΦt, ← TensorProduct.smul_tmul]
              congr 1
              change ((1 : FL) ⊗ₜ[FA] t) * (x ⊗ₜ[FA] (1 : FA ⊗[A] R)) = x ⊗ₜ[FA] t
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
            | add s₁ s₂ h₁ h₂ =>
              simp only [TensorProduct.add_tmul] at h₁ h₂ ⊢
              rw [map_add, map_add, h₁, h₂]
          | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
        right_inv := fun z ↦ by
          change eBC_fwd (eBC_bwd z) = z
          induction z using TensorProduct.inductionOn with
          | tmul x r =>
            rw [heBC_bwd]
            change ψ (x ⊗ₜ[FA] (1 : FA ⊗[A] R)) * ((1 : FL) ⊗ₜ[FA] r) = x ⊗ₜ[FA] r
            rw [show ψ (x ⊗ₜ[FA] 1) = x ⊗ₜ[FA] 1 from by simp [ψ],
              Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂] }
    exact Module.Flat.of_linearEquiv eBC.symm
  -- Step 4: `e₂ : FL ⊗[FA] R ≃+* L ⊗[A] R` sending `⟨x⟩ ⊗ₜ r ↦ x ⊗ₜ r`.
  let e₂ : FL ⊗[FA] R ≃+* L ⊗[A] R :=
    baseChangeTensorEquiv (frobBaseEquiv A p) (frobBaseEquiv L p) (fun _ ↦ rfl) (fun _ ↦ rfl)
  -- Verify the composite equals `frobenius (L ⊗[A] R) p`.
  let fComp : L ⊗[A] R →+* L ⊗[A] R :=
    e₂.toRingHom.comp (ψ.toRingHom.comp (e₁.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := L) (A := FL) (B := L ⊗[A] R)).toRingHom))
  have hfComp_eq : fComp = frobenius (L ⊗[A] R) p := by
    apply RingHom.ext; intro z
    induction z using TensorProduct.inductionOn with
    | tmul x r =>
      have h1 : (Algebra.TensorProduct.includeRight (R := L) (A := FL) (B := L ⊗[A] R))
          (x ⊗ₜ[A] r) = (1 : FL) ⊗ₜ[L] (x ⊗ₜ[A] r) := rfl
      have h2 : e₁ ((1 : FL) ⊗ₜ[L] (x ⊗ₜ[A] r)) =
          (⟨x ^ p⟩ : FL) ⊗ₜ[FA] ((1 : FA) ⊗ₜ[A] r) := by
        simp only [e₁, AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_tmul,
          Algebra.TensorProduct.cancelBaseChange_symm_tmul]
        congr 1
        change (⟨x ^ p⟩ : FL) * (1 : FL) = ⟨x ^ p⟩
        rw [mul_one]
      have h3 : ψ ((⟨x ^ p⟩ : FL) ⊗ₜ[FA] ((1 : FA) ⊗ₜ[A] r)) =
          (⟨x ^ p⟩ : FL) ⊗ₜ[FA] (r ^ p) := by
        change (⟨x ^ p⟩ : FL) ⊗ₜ[FA] (relativeFrobenius A R p ((⟨1⟩ : FA) ⊗ₜ[A] r)) = _
        rw [relativeFrobenius_tmul, map_one, one_mul]
      have h4 : e₂ ((⟨x ^ p⟩ : FL) ⊗ₜ[FA] (r ^ p)) = (x ^ p) ⊗ₜ[A] (r ^ p) :=
        baseChangeTensorEquiv_tmul (frobBaseEquiv A p) (frobBaseEquiv L p)
          (fun _ ↦ rfl) (fun _ ↦ rfl) ⟨x ^ p⟩ (r ^ p)
      change e₂ (ψ (e₁ ((Algebra.TensorProduct.includeRight (R := L) (A := FL) (B := L ⊗[A] R))
        (x ⊗ₜ[A] r)))) = (x ⊗ₜ[A] r) ^ p
      rw [h1, h2, h3, h4, Algebra.TensorProduct.tmul_pow]
    | add z₁ z₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  have hFrob_flat : (frobenius (L ⊗[A] R) p).Flat := by
    rw [← hfComp_eq]
    exact ((hf₁.comp (RingHom.Flat.of_bijective (f := e₁.toRingHom) e₁.bijective)).comp hψ).comp
      (RingHom.Flat.of_bijective (f := e₂.toRingHom) e₂.bijective)
  exact isRegularRing_of_flat_frobenius p hFrob_flat

end RaduAndre

end Algebra
