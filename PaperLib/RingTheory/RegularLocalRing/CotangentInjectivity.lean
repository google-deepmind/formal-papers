/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Smooth.Basic

import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.Smooth.Regular

/-!
# Cotangent Injectivity Criteria for Regular Local Rings and Smooth Algebras

This module establishes injectivity criteria for local ring homomorphisms between regular local
rings and for homomorphisms of smooth algebras from cotangent injectivity or derivation pullback
surjectivity at a rational point, proved under standard Lean axioms:

1. **Cotangent injectivity for regular local rings**: for a local ring homomorphism `f : R →+* S`
   between regular local rings with surjective residue field map `IsLocalRing.ResidueField.map f`,
   if `f` reflects membership in the square of the maximal ideal (equivalently, the induced map
   `Ideal.mapCotangent` on Zariski cotangent spaces is injective), then `f` is injective. The
   proof proceeds by induction on the embedding dimension
   `(IsLocalRing.maximalIdeal R).spanFinrank`, passing to regular quotients modulo a parameter and
   applying Krull's intersection theorem.
2. **Smooth algebra injectivity from rational-point cotangent or derivation surjectivity**: for a
   `k`-algebra homomorphism `f : A →ₐ[k] C` between smooth `k`-algebras with `A` an integral domain
   and a `k`-rational point `p : C →ₐ[k] k`, surjectivity of derivation pullback at `p` (or
   reflection of `(ker p) ^ 2` into `(ker (p.comp f)) ^ 2`) implies injectivity of `f`.

## Main results

* `PaperLib.RingTheory.RegularLocalRing.mapCotangent_injective_iff`
* `PaperLib.RingTheory.RegularLocalRing.injective_of_preimage_maximalIdeal_sq`
* `PaperLib.RingTheory.RegularLocalRing.injective_of_cotangent_injective`
* `PaperLib.RingTheory.RegularLocalRing.injective_of_preimage_ker_sq_of_smooth`
* `PaperLib.RingTheory.RegularLocalRing.injective_of_surjective_derivation_of_smooth`
* `PaperLib.RingTheory.RegularLocalRing.injective_of_surjective_derivationComp_of_smooth`

## References

* [H. Matsumura, *Commutative Ring Theory*][matsumura1987], §§14, 19, 23, 25.
* [D. Eisenbud, *Commutative algebra*][Eisenbud1995], Ch. 5, 16, 19.
* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald],
  Ch. 10, 11.

## Tags

regular local ring, Zariski cotangent space, smooth algebra, derivation, injectivity
-/

public section

namespace PaperLib.RingTheory.RegularLocalRing

open IsLocalRing

section LocalRing

/-- For an `A`-algebra homomorphism `f : R →ₐ[A] S` between commutative local rings mapping
`maximalIdeal R` into `maximalIdeal S`, injectivity of the induced cotangent map
`Ideal.mapCotangent` is equivalent to the ideal-theoretic condition
`∀ x ∈ maximalIdeal R, f x ∈ maximalIdeal S ^ 2 → x ∈ maximalIdeal R ^ 2`. -/
theorem mapCotangent_injective_iff {A R S : Type*} [CommRing A] [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra A R] [Algebra A S] (f : R →ₐ[A] S)
    (h : maximalIdeal R ≤ (maximalIdeal S).comap f) :
    Function.Injective (Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) f h) ↔
      ∀ x ∈ maximalIdeal R, f x ∈ maximalIdeal S ^ 2 → x ∈ maximalIdeal R ^ 2 := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hinj x hx hfx
    have h0 : Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) f h
        ((maximalIdeal R).toCotangent ⟨x, hx⟩) = 0 := by
      rw [Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq_zero]
      exact hfx
    have h1 := hinj _ h0
    rwa [Ideal.toCotangent_eq_zero] at h1
  · intro hpre v hv
    obtain ⟨x, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
    rw [Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq_zero] at hv
    rw [Ideal.toCotangent_eq_zero]
    exact hpre x.val x.property hv

private lemma exists_mem_maximalIdeal_notMem_sq_of_spanFinrank_pos {R : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (hpos : 0 < (maximalIdeal R).spanFinrank) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 := by
  have hnotfield : ¬ IsField R := fun hf ↦ by
    have hbot : maximalIdeal R = ⊥ := isField_iff_maximalIdeal_eq.mp hf
    rw [hbot, Submodule.spanFinrank_bot] at hpos
    exact lt_irrefl 0 hpos
  exact not_le_iff_exists_mem_notMem.mp
    ((IsLocalRing.maximalIdeal_sq_lt_maximalIdeal R).mpr hnotfield).not_ge

private lemma isLocalHom_quotientMap {R S : Type*} [CommRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] {I : Ideal R} {J : Ideal S}
    (hle : I ≤ J.comap f) [IsLocalRing (S ⧸ J)] :
    IsLocalHom (Ideal.quotientMap J f hle) := by
  have : IsLocalHom (Ideal.Quotient.mk J) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  constructor
  intro a ha
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.quotientMap_mk] at ha
  have hfr_unit : IsUnit (f r) := by
    by_contra hnot
    exact (mem_maximalIdeal _).mp (map_nonunit (Ideal.Quotient.mk J) (f r)
      ((mem_maximalIdeal _).mpr hnot)) ha
  exact (isUnit_of_map_unit f r hfr_unit).map (Ideal.Quotient.mk I)

private lemma surjective_residueField_quotientMap {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) [IsLocalHom f]
    (hres : Function.Surjective (ResidueField.map f)) {I : Ideal R} {J : Ideal S}
    (hle : I ≤ J.comap f) [IsLocalRing (R ⧸ I)] [IsLocalRing (S ⧸ J)]
    [IsLocalHom (Ideal.quotientMap J f hle)] :
    Function.Surjective (ResidueField.map (Ideal.quotientMap J f hle)) := by
  have : IsLocalHom (Ideal.Quotient.mk J) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  intro z
  obtain ⟨s', rfl⟩ := residue_surjective z
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s'
  obtain ⟨u, hu⟩ := hres (residue S s)
  obtain ⟨r, rfl⟩ := residue_surjective u
  rw [ResidueField.map_residue] at hu
  have hsub : f r - s ∈ maximalIdeal S := by
    rw [← residue_eq_zero_iff, map_sub, hu, sub_self]
  refine ⟨residue (R ⧸ I) (Ideal.Quotient.mk I r), ?_⟩
  rw [ResidueField.map_residue, Ideal.quotientMap_mk, ← sub_eq_zero, ← map_sub,
    residue_eq_zero_iff, ← map_sub]
  exact map_nonunit (Ideal.Quotient.mk J) (f r - s) hsub

private lemma quotientMap_preimage_maximalIdeal_sq {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) [IsLocalHom f]
    (hres : Function.Surjective (ResidueField.map f))
    (hcot : ∀ x ∈ maximalIdeal R, f x ∈ maximalIdeal S ^ 2 → x ∈ maximalIdeal R ^ 2)
    {x : R} (hx_mem : x ∈ maximalIdeal R)
    [IsLocalRing (R ⧸ Ideal.span {x})] [IsLocalRing (S ⧸ Ideal.span {f x})] :
    let hle : Ideal.span {x} ≤ (Ideal.span {f x}).comap f :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span rfl))
    ∀ y' ∈ maximalIdeal (R ⧸ Ideal.span {x}),
      Ideal.quotientMap (Ideal.span {f x}) f hle y' ∈ maximalIdeal (S ⧸ Ideal.span {f x}) ^ 2 →
      y' ∈ maximalIdeal (R ⧸ Ideal.span {x}) ^ 2 := by
  intro hle y' hy' hfy'
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
  have hmapR : (maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span {x})) =
      maximalIdeal (R ⧸ Ideal.span {x}) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmapS : (maximalIdeal S).map (Ideal.Quotient.mk (Ideal.span {f x})) =
      maximalIdeal (S ⧸ Ideal.span {f x}) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hy_mem : y ∈ maximalIdeal R := by
    rw [← hmapR, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy'
    obtain ⟨y₀, hy₀, heq⟩ := hy'
    have hdiff : y - y₀ ∈ Ideal.span {x} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, heq, sub_self]
    have hsub_m : y - y₀ ∈ maximalIdeal R :=
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem)) hdiff
    simpa using add_mem hsub_m hy₀
  rw [Ideal.quotientMap_mk, ← hmapS, ← Ideal.map_pow,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hfy'
  obtain ⟨w, hw, heq⟩ := hfy'
  have hdiff : f y - w ∈ Ideal.span {f x} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, heq, sub_self]
  rw [Ideal.mem_span_singleton] at hdiff
  obtain ⟨s, hs⟩ := hdiff
  obtain ⟨u, hu⟩ := hres (residue S s)
  obtain ⟨r, rfl⟩ := residue_surjective u
  rw [ResidueField.map_residue] at hu
  have hsr : s - f r ∈ maximalIdeal S := by
    rw [← residue_eq_zero_iff, map_sub, hu, sub_self]
  have hcomb_mem : y - r * x ∈ maximalIdeal R :=
    sub_mem hy_mem (Ideal.mul_mem_left _ r hx_mem)
  have hcomb_sq : f (y - r * x) ∈ maximalIdeal S ^ 2 := by
    have hid : f (y - r * x) = w + (s - f r) * f x := by
      rw [map_sub, map_mul]
      have hfy_eq : f y = w + f x * s := eq_add_of_sub_eq' hs
      rw [hfy_eq]
      ring
    rw [hid]
    exact add_mem hw (by rw [pow_two]; exact Ideal.mul_mem_mul hsr (map_nonunit f x hx_mem))
  have hyr_sq : y - r * x ∈ maximalIdeal R ^ 2 := hcot (y - r * x) hcomb_mem hcomb_sq
  rw [← hmapR, ← Ideal.map_pow]
  have hmk_eq : Ideal.Quotient.mk (Ideal.span {x}) y =
      Ideal.Quotient.mk (Ideal.span {x}) (y - r * x) := by
    rw [map_sub, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x)),
      mul_zero, sub_zero]
  rw [hmk_eq]
  exact Ideal.mem_map_of_mem _ hyr_sq

private lemma injective_of_preimage_maximalIdeal_sq_aux :
    ∀ (d : ℕ) {R S : Type*} [CommRing R] [IsRegularLocalRing R] [CommRing S] [IsRegularLocalRing S]
      (f : R →+* S) [IsLocalHom f]
      (_ : (maximalIdeal R).spanFinrank = d)
      (_ : Function.Surjective (ResidueField.map f))
      (_ : ∀ x ∈ maximalIdeal R, f x ∈ maximalIdeal S ^ 2 → x ∈ maximalIdeal R ^ 2),
      Function.Injective f
  | 0, R, S, _, _, _, _, f, _, hd, _, _ => by
    rw [injective_iff_map_eq_zero]
    intro a hfa
    by_contra ha
    have hcard : Module.finrank (ResidueField R) (CotangentSpace R) = 0 := by
      rw [Module.finrank, IsLocalRing.rank_cotangentSpace_eq_spanrank_maximalIdeal]
      exact hd
    have hfield : IsField R := (IsLocalRing.finrank_cotangentSpace_eq_zero_iff).mp hcard
    obtain ⟨b, hb⟩ := hfield.mul_inv_cancel ha
    have ha_unit : IsUnit a := IsUnit.of_mul_eq_one b hb
    have h0_unit : IsUnit (0 : S) := hfa ▸ ha_unit.map f
    exact not_isUnit_zero h0_unit
  | d + 1, R, S, _, _, _, _, f, _, hd, hres, hcot => by
    -- Step 1: Choose a regular parameter `x ∈ 𝔪_R \ 𝔪_R²` and pass to `R ⧸ (x) → S ⧸ (f x)`.
    obtain ⟨x, hx_mem, hx_not_sq⟩ :=
      exists_mem_maximalIdeal_notMem_sq_of_spanFinrank_pos
        (by omega : 0 < (maximalIdeal R).spanFinrank)
    have hx_ne : x ≠ 0 := fun h0 ↦ hx_not_sq (h0 ▸ zero_mem _)
    have hfx_mem : f x ∈ maximalIdeal S := map_nonunit f x hx_mem
    have hfx_not_sq : f x ∉ maximalIdeal S ^ 2 := fun h ↦ hx_not_sq (hcot x hx_mem h)
    have hfx_ne : f x ≠ 0 := fun h0 ↦ hfx_not_sq (h0 ▸ zero_mem _)
    have : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
      TauCeti.IsRegularLocalRing.quotient_span_singleton hx_mem hx_not_sq
    have : IsRegularLocalRing (S ⧸ Ideal.span {f x}) :=
      TauCeti.IsRegularLocalRing.quotient_span_singleton hfx_mem hfx_not_sq
    have hd' : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = d := by
      have hadd :=
        TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one
          (R := R) hx_ne
      omega
    -- Step 2: Verify the induction hypotheses for the induced quotient homomorphism `f'`.
    have hle : Ideal.span {x} ≤ (Ideal.span {f x}).comap f :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span rfl))
    let f' : R ⧸ Ideal.span {x} →+* S ⧸ Ideal.span {f x} :=
      Ideal.quotientMap (Ideal.span {f x}) f hle
    have : IsLocalHom f' := isLocalHom_quotientMap f hle
    have hres' : Function.Surjective (ResidueField.map f') :=
      surjective_residueField_quotientMap f hres hle
    have hcot' := quotientMap_preimage_maximalIdeal_sq f hres hcot hx_mem
    have hf'_inj : Function.Injective f' :=
      injective_of_preimage_maximalIdeal_sq_aux d f' hd' hres' hcot'
    -- Step 3: Factor elements of `ker f` by arbitrary powers of `x` and apply Krull intersection.
    have : IsDomain S := TauCeti.IsRegularLocalRing.isDomain
    rw [injective_iff_map_eq_zero]
    intro a hfa
    have hpow : ∀ n : ℕ, ∃ b : R, a = x ^ n * b ∧ f b = 0 := by
      intro n
      induction n with
      | zero => exact ⟨a, by simp, hfa⟩
      | succ n ih =>
        obtain ⟨b, rfl, hfb⟩ := ih
        have hmk_zero : Ideal.Quotient.mk (Ideal.span {x}) b = 0 := by
          apply hf'_inj
          rw [map_zero, Ideal.quotientMap_mk, hfb, map_zero]
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk_zero
        obtain ⟨b', rfl⟩ := hmk_zero
        have hfb' : f b' = 0 := by
          rw [map_mul] at hfb
          exact (mul_eq_zero.mp hfb).resolve_left hfx_ne
        exact ⟨b', by ring, hfb'⟩
    have ha_iInf : a ∈ ⨅ n : ℕ, maximalIdeal R ^ n := by
      rw [Ideal.mem_iInf]
      intro n
      obtain ⟨b, rfl, _⟩ := hpow n
      exact Ideal.mul_mem_right b _ (Ideal.pow_mem_pow hx_mem n)
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top,
      Ideal.mem_bot] at ha_iInf
    exact ha_iInf

/-- A local ring homomorphism `f : R →+* S` between regular local rings with surjective residue
field map is injective if every `x ∈ maximalIdeal R` satisfying `f x ∈ maximalIdeal S ^ 2` lies in
`maximalIdeal R ^ 2`. -/
theorem injective_of_preimage_maximalIdeal_sq {R S : Type*}
    [CommRing R] [IsRegularLocalRing R] [CommRing S] [IsRegularLocalRing S]
    (f : R →+* S) [IsLocalHom f]
    (hres : Function.Surjective (ResidueField.map f))
    (hcot : ∀ x ∈ maximalIdeal R, f x ∈ maximalIdeal S ^ 2 → x ∈ maximalIdeal R ^ 2) :
    Function.Injective f :=
  injective_of_preimage_maximalIdeal_sq_aux (maximalIdeal R).spanFinrank f rfl hres hcot

/-- A local `A`-algebra homomorphism `f : R →ₐ[A] S` between regular local rings with surjective
residue field map is injective if the induced cotangent map `Ideal.mapCotangent` is injective. -/
theorem injective_of_cotangent_injective {A R S : Type*} [CommRing A]
    [CommRing R] [IsRegularLocalRing R] [CommRing S] [IsRegularLocalRing S]
    [Algebra A R] [Algebra A S] (f : R →ₐ[A] S) [IsLocalHom f]
    (h : maximalIdeal R ≤ (maximalIdeal S).comap f)
    (hres : Function.Surjective (ResidueField.map (f : R →+* S)))
    (hcot : Function.Injective (Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) f h)) :
    Function.Injective f :=
  injective_of_preimage_maximalIdeal_sq (f : R →+* S) hres
    ((mapCotangent_injective_iff f h).mp hcot)

end LocalRing

section SmoothAlgebra

private lemma isMaximal_ker_algHom_field {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (q : A →ₐ[k] k) : (RingHom.ker q.toRingHom).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective q.toRingHom fun c ↦ ⟨algebraMap k A c, q.commutes c⟩

private lemma surjective_residueField_localRingHom {k A C : Type*} [Field k]
    [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]
    (f : A →ₐ[k] C) (p : C →ₐ[k] k) :
    let mA : Ideal A := RingHom.ker (p.comp f).toRingHom
    let mC : Ideal C := RingHom.ker p.toRingHom
    have : mA.IsMaximal := isMaximal_ker_algHom_field (p.comp f)
    have : mC.IsMaximal := isMaximal_ker_algHom_field p
    have hcomap : mA = mC.comap f.toRingHom := by ext a; rfl
    Function.Surjective (ResidueField.map
      (Localization.localRingHom mA mC f.toRingHom hcomap)) := by
  intro mA mC _ _ hcomap z
  let R := Localization.AtPrime mA
  let S := Localization.AtPrime mC
  let fLoc : R →+* S := Localization.localRingHom mA mC f.toRingHom hcomap
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨c, u, rfl⟩ := IsLocalization.exists_mk'_eq mC.primeCompl s
  have hpu : p u ≠ 0 := u.property
  let t : k := p c * (p u)⁻¹
  refine ⟨IsLocalRing.residue R (algebraMap A R (algebraMap k A t)), ?_⟩
  rw [IsLocalRing.ResidueField.map_residue]
  have hfLoc_t : fLoc (algebraMap A R (algebraMap k A t)) =
      algebraMap C S (algebraMap k C t) := by
    rw [Localization.localRingHom_to_map]
    change algebraMap C S (f (algebraMap k A t)) = algebraMap C S (algebraMap k C t)
    rw [f.commutes]
  rw [hfLoc_t, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  have hnum_mem : algebraMap k C t * u - c ∈ mC := by
    simp only [mC, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, t]
    rw [mul_assoc, inv_mul_cancel₀ hpu, mul_one, sub_self]
  have hnum_loc : algebraMap C S (algebraMap k C t * u - c) ∈ IsLocalRing.maximalIdeal S :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S mC _).mpr hnum_mem
  have hmul_eq : (algebraMap C S (algebraMap k C t) - IsLocalization.mk' S c u) *
      algebraMap C S u = algebraMap C S (algebraMap k C t * u - c) := by
    rw [sub_mul, ← map_mul, IsLocalization.mk'_spec, ← map_sub]
  have hmk_eq : algebraMap C S (algebraMap k C t) - IsLocalization.mk' S c u =
      algebraMap C S (algebraMap k C t * u - c) * IsLocalization.mk' S 1 u := by
    rw [← hmul_eq, mul_assoc, IsLocalization.mk'_spec', map_one, mul_one]
  rw [hmk_eq]
  exact Ideal.mul_mem_right _ _ hnum_loc

private lemma preimage_maximalIdeal_sq_localRingHom {k A C : Type*} [Field k]
    [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]
    (f : A →ₐ[k] C) (p : C →ₐ[k] k)
    (hcot : ∀ a ∈ RingHom.ker (p.comp f).toRingHom,
      f a ∈ RingHom.ker p.toRingHom ^ 2 → a ∈ RingHom.ker (p.comp f).toRingHom ^ 2) :
    let mA : Ideal A := RingHom.ker (p.comp f).toRingHom
    let mC : Ideal C := RingHom.ker p.toRingHom
    have : mA.IsMaximal := isMaximal_ker_algHom_field (p.comp f)
    have : mC.IsMaximal := isMaximal_ker_algHom_field p
    have hcomap : mA = mC.comap f.toRingHom := by ext a; rfl
    let fLoc := Localization.localRingHom mA mC f.toRingHom hcomap
    ∀ x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime mA),
      fLoc x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime mC) ^ 2 →
      x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime mA) ^ 2 := by
  intro mA mC _ _ hcomap fLoc x hx hfx
  let R := Localization.AtPrime mA
  let S := Localization.AtPrime mC
  obtain ⟨a, u, rfl⟩ := IsLocalization.exists_mk'_eq mA.primeCompl x
  have ha_mem : a ∈ mA := (IsLocalization.AtPrime.mk'_mem_maximal_iff R mA a u).mp hx
  have hfa_sq : f a ∈ mC ^ 2 := by
    rw [Localization.localRingHom_mk'] at hfx
    have hfu_mem : f u ∈ mC.primeCompl :=
      Localization.le_comap_primeCompl_iff.mpr hcomap.ge u.property
    have hmul_mem : algebraMap C S (f a) ∈ IsLocalRing.maximalIdeal S ^ 2 := by
      have hmk : IsLocalization.mk' S (f a) (⟨f u, hfu_mem⟩ : mC.primeCompl) *
          algebraMap C S (f u) = algebraMap C S (f a) :=
        IsLocalization.mk'_spec S (f a) (⟨f u, hfu_mem⟩ : mC.primeCompl)
      rw [← hmk]
      exact Ideal.mul_mem_right _ _ hfx
    rw [← IsLocalization.AtPrime.under_maximalIdeal_pow mC S 2]
    exact hmul_mem
  have ha_sq : a ∈ mA ^ 2 := hcot a ha_mem hfa_sq
  have ha_loc : algebraMap A R a ∈ IsLocalRing.maximalIdeal R ^ 2 := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal_pow mA R 2] at ha_sq
    exact ha_sq
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  exact Ideal.mul_mem_right _ _ ha_loc

/-- Let `k` be a field and `f : A →ₐ[k] C` a `k`-algebra homomorphism between smooth `k`-algebras
with `A` an integral domain. If `p : C →ₐ[k] k` is a `k`-rational point such that every
`a ∈ ker (p ∘ f)` with `f a ∈ (ker p) ^ 2` lies in `(ker (p ∘ f)) ^ 2`, then `f` is injective. -/
theorem injective_of_preimage_ker_sq_of_smooth {k A C : Type*} [Field k]
    [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]
    [Algebra.Smooth k A] [Algebra.Smooth k C] [IsDomain A]
    (f : A →ₐ[k] C) (p : C →ₐ[k] k)
    (hcot : ∀ a ∈ RingHom.ker (p.comp f).toRingHom,
      f a ∈ RingHom.ker p.toRingHom ^ 2 → a ∈ RingHom.ker (p.comp f).toRingHom ^ 2) :
    Function.Injective f := by
  let q := p.comp f
  let mA : Ideal A := RingHom.ker q.toRingHom
  let mC : Ideal C := RingHom.ker p.toRingHom
  have hmA_max : mA.IsMaximal := isMaximal_ker_algHom_field q
  have hmC_max : mC.IsMaximal := isMaximal_ker_algHom_field p
  have : IsRegularRing A := TauCeti.IsRegularRing.of_smooth (R := k) (S := A)
  have : IsRegularRing C := TauCeti.IsRegularRing.of_smooth (R := k) (S := C)
  let R := Localization.AtPrime mA
  let S := Localization.AtPrime mC
  have : IsRegularLocalRing R := IsRegularRing.isRegularLocalRing_localization mA
  have : IsRegularLocalRing S := IsRegularRing.isRegularLocalRing_localization mC
  have hcomap : mA = mC.comap f.toRingHom := by ext a; rfl
  let fLoc : R →+* S := Localization.localRingHom mA mC f.toRingHom hcomap
  have : IsLocalHom fLoc := Localization.isLocalHom_localRingHom mA mC f.toRingHom hcomap
  have hfLoc_inj : Function.Injective fLoc :=
    injective_of_preimage_maximalIdeal_sq fLoc
      (surjective_residueField_localRingHom f p)
      (preimage_maximalIdeal_sq_localRingHom f p hcot)
  have hAR_inj : Function.Injective (algebraMap A R) :=
    FaithfulSMul.algebraMap_injective A R
  intro a₁ a₂ hfa
  apply hAR_inj
  apply hfLoc_inj
  rw [Localization.localRingHom_to_map, Localization.localRingHom_to_map]
  change algebraMap C S (f a₁) = algebraMap C S (f a₂)
  rw [hfa]

private noncomputable def cotangentFunctionalDerivation {k A M_A : Type*} [Field k]
    [CommRing A] [Algebra k A] [AddCommGroup M_A] [Module k M_A] [Module A M_A]
    (q : A →ₐ[k] k) (eA : M_A ≃ₗ[k] k)
    (hA : ∀ (a : A) (m : M_A), eA (a • m) = q a * eA m)
    (φ : (RingHom.ker q.toRingHom).Cotangent →ₗ[k] k) :
    Derivation k A M_A :=
  let mA : Ideal A := RingHom.ker q.toRingHom
  let toCotK : mA →ₗ[k] mA.Cotangent := mA.toCotangent.restrictScalars k
  have hsub_mem : ∀ x : A, x - algebraMap k A (q x) ∈ mA := fun x ↦ by
    simp [mA, RingHom.mem_ker]
  let dFun : A →ₗ[k] M_A :=
    { toFun := fun x ↦ eA.symm (φ (toCotK ⟨x - algebraMap k A (q x), hsub_mem x⟩))
      map_add' := fun x y ↦ by
        have hxy : (⟨x + y - algebraMap k A (q (x + y)), hsub_mem (x + y)⟩ : mA) =
            ⟨x - algebraMap k A (q x), hsub_mem x⟩ +
            ⟨y - algebraMap k A (q y), hsub_mem y⟩ := by
          ext; simp only [Submodule.coe_add, map_add]; ring
        rw [hxy, map_add, map_add, map_add]
      map_smul' := fun c x ↦ by
        have hcx : (⟨c • x - algebraMap k A (q (c • x)), hsub_mem (c • x)⟩ : mA) =
            c • ⟨x - algebraMap k A (q x), hsub_mem x⟩ := by
          ext
          change c • x - algebraMap k A (q (c • x)) = c • (x - algebraMap k A (q x))
          rw [map_smul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def, map_mul]
          ring
        rw [RingHom.id_apply, hcx, map_smul, map_smul, map_smul] }
  Derivation.mk' dFun fun x y ↦ by
    apply eA.injective
    rw [map_add, hA, hA]
    simp only [dFun, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
    let ux : mA := ⟨x - algebraMap k A (q x), hsub_mem x⟩
    let uy : mA := ⟨y - algebraMap k A (q y), hsub_mem y⟩
    have hdiff : toCotK (⟨x * y - algebraMap k A (q (x * y)), hsub_mem (x * y)⟩ -
        (q x • uy + q y • ux)) = 0 := by
      change mA.toCotangent _ = 0
      rw [Ideal.toCotangent_eq_zero]
      have heq : ((⟨x * y - algebraMap k A (q (x * y)), hsub_mem (x * y)⟩ -
          (q x • uy + q y • ux) : mA) : A) = ux.val * uy.val := by
        change x * y - algebraMap k A (q (x * y)) - (q x • uy.val + q y • ux.val) = ux.val * uy.val
        simp only [Algebra.smul_def, map_mul, ux, uy]
        ring
      rw [heq, pow_two]
      exact Ideal.mul_mem_mul ux.property uy.property
    have hcot_eq : toCotK ⟨x * y - algebraMap k A (q (x * y)), hsub_mem (x * y)⟩ =
        q x • toCotK uy + q y • toCotK ux := by
      rw [← sub_eq_zero, ← map_smul, ← map_smul, ← map_add, ← map_sub]
      exact hdiff
    rw [hcot_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Derivation-pullback injectivity criterion for smooth algebras, parameterized by arbitrary
one-dimensional `k`-modules `M_A`, `M_C` carrying the point actions of `p ∘ f` and `p`. -/
theorem injective_of_surjective_derivation_of_smooth {k A C M_A M_C : Type*} [Field k]
    [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]
    [Algebra.Smooth k A] [Algebra.Smooth k C] [IsDomain A]
    [AddCommGroup M_A] [Module k M_A] [Module A M_A]
    [AddCommGroup M_C] [Module k M_C] [Module C M_C]
    (f : A →ₐ[k] C) (p : C →ₐ[k] k)
    (eA : M_A ≃ₗ[k] k) (eC : M_C ≃ₗ[k] k)
    (hA : ∀ (a : A) (m : M_A), eA (a • m) = p (f a) * eA m)
    (hC : ∀ (c : C) (m : M_C), eC (c • m) = p c * eC m)
    (hsurj : ∀ d : Derivation k A M_A, ∃ d' : Derivation k C M_C,
      ∀ a : A, eC (d' (f a)) = eA (d a)) :
    Function.Injective f := by
  apply injective_of_preimage_ker_sq_of_smooth f p
  intro a ha hfa
  by_contra ha_not
  let q := p.comp f
  let mA : Ideal A := RingHom.ker q.toRingHom
  let mC : Ideal C := RingHom.ker p.toRingHom
  let toCotK : mA →ₗ[k] mA.Cotangent := mA.toCotangent.restrictScalars k
  have hv_ne : toCotK ⟨a, ha⟩ ≠ 0 := by
    change mA.toCotangent ⟨a, ha⟩ ≠ 0
    rw [ne_eq, Ideal.toCotangent_eq_zero]
    exact ha_not
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hv_ne
  let d : Derivation k A M_A := cotangentFunctionalDerivation q eA hA φ
  obtain ⟨d', hd'⟩ := hsurj d
  have hda : eA (d a) = φ (toCotK ⟨a, ha⟩) := by
    have hqa : q a = 0 := ha
    change eA (eA.symm (φ (toCotK ⟨a - algebraMap k A (q a), _⟩))) = _
    rw [LinearEquiv.apply_symm_apply]
    congr 2
    ext
    simp [hqa]
  have hd'_zero : ∀ c ∈ mC ^ 2, eC (d' c) = 0 := by
    intro c hc
    rw [pow_two] at hc
    refine Submodule.mul_induction_on hc ?_ ?_
    · intro x hx y hy
      rw [Derivation.leibniz, map_add, hC, hC]
      have hpx : p x = 0 := hx
      have hpy : p y = 0 := hy
      rw [hpx, hpy, zero_mul, zero_mul, add_zero]
    · intro x y hx hy
      rw [map_add, map_add, hx, hy, add_zero]
  have hzero : φ (toCotK ⟨a, ha⟩) = 0 := by
    rw [← hda, ← hd' a]
    exact hd'_zero (f a) hfa
  exact hφ hzero

/-- Specialization of `injective_of_surjective_derivation_of_smooth` to `k`-valued point
derivations equipped with the module structures `RingHom.toModule (p.comp f).toRingHom` and
`RingHom.toModule p.toRingHom`. -/
theorem injective_of_surjective_derivationComp_of_smooth {k A C : Type*} [Field k]
    [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]
    [Algebra.Smooth k A] [Algebra.Smooth k C] [IsDomain A]
    (f : A →ₐ[k] C) (p : C →ₐ[k] k)
    (hsurj : ∀ d : @Derivation k A k _ _ _ _ (RingHom.toModule (p.comp f).toRingHom) _,
      ∃ d' : @Derivation k C k _ _ _ _ (RingHom.toModule p.toRingHom) _,
        ∀ a : A, d' (f a) = d a) :
    Function.Injective f :=
  @injective_of_surjective_derivation_of_smooth k A C k k _ _ _ _ _ _ _ _ _ _
    (RingHom.toModule (p.comp f).toRingHom) _ _ (RingHom.toModule p.toRingHom)
    f p (LinearEquiv.refl k k) (LinearEquiv.refl k k)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsurj

end SmoothAlgebra

section Examples

-- Jointly satisfiable non-identity sanity check on smooth polynomial algebras over `ℚ`.
example : Function.Injective (MvPolynomial.rename (Fin.castSucc : Fin 1 → Fin 2) :
    MvPolynomial (Fin 1) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ) := by
  have : Algebra.Smooth ℚ (MvPolynomial (Fin 1) ℚ) := {}
  have : Algebra.Smooth ℚ (MvPolynomial (Fin 2) ℚ) := {}
  let f : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.rename Fin.castSucc
  let p : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ := MvPolynomial.aeval fun _ ↦ (0 : ℚ)
  let g : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 1) ℚ :=
    MvPolynomial.aeval fun i : Fin 2 ↦ if i = 0 then MvPolynomial.X 0 else 0
  have hgf : g.comp f = AlgHom.id ℚ (MvPolynomial (Fin 1) ℚ) := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [f, g]
  have hpg : (p.comp f).comp g = p := by
    ext j
    by_cases hj : j = 0 <;> simp [f, p, g, hj]
  refine injective_of_preimage_ker_sq_of_smooth f p fun a _ hfa ↦ ?_
  have hle : RingHom.ker p.toRingHom ≤ (RingHom.ker (p.comp f).toRingHom).comap g.toRingHom := by
    intro c hc
    change (p.comp f) (g c) = 0
    rw [← AlgHom.comp_apply, hpg]
    exact hc
  have hmap : (RingHom.ker p.toRingHom).map g.toRingHom ≤ RingHom.ker (p.comp f).toRingHom :=
    Ideal.map_le_iff_le_comap.mpr hle
  have hgfa : g (f a) ∈ (RingHom.ker p.toRingHom ^ 2).map g.toRingHom :=
    Ideal.mem_map_of_mem g.toRingHom hfa
  rw [Ideal.map_pow] at hgfa
  have ha_eq : g (f a) = a := by rw [← AlgHom.comp_apply, hgf, AlgHom.id_apply]
  rw [ha_eq] at hgfa
  exact Ideal.pow_right_mono hmap 2 hgfa

end Examples

end PaperLib.RingTheory.RegularLocalRing
