/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.AlgebraicGeometry.Variety.GenericSequence
public import PaperLib.RingTheory.GradedAlgebra.MultigradedHilbertSeries
public import Mathlib.Topology.NoetherianSpace
public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm

import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger
import TauCeti.RingTheory.MvPolynomial.Groebner.Finite
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous

/-!
# Generic Gröbner Basis Specialization and Finiteness of Multigraded Hilbert Series

This module establishes the Gröbner-theoretic foundation for generic Hilbert series in polynomial
families over arbitrary fields:

1. **Non-injective Gröbner basis specialization**: any ring homomorphism `φ : R →+* S` that does
   not annihilate the leading coefficients of a Gröbner basis `G` or of its nonzero S-polynomials
   specializes `G` to a Gröbner basis of `Ideal.span (map φ '' G)` with the same standard
   monomials.
2. **Generic specialization on irreducible Zariski subsets**: for any polynomial family
   `F : Fin r → MvPolynomial σ (MvPolynomial τ k)` of weighted homogeneous polynomials over a field
   `k` and any Zariski-irreducible subset `Z ⊆ (τ → k)`, there exists `h ∉ vanishingIdeal k Z`
   such that the multigraded Hilbert series of `k[x_σ] ⧸ (F(x))` is constant on
   `Z ∩ {x | eval x h ≠ 0}`.
3. **Finiteness of Hilbert series in polynomial families**: by Noetherian induction on Zariski
   closed subsets, the set of multigraded Hilbert series attained as `x` varies over `τ → k` is
   finite over any field `k`.

## Main declarations

* `MonomialOrder.toWithBotSyn_withBotDegree_map_le`,
  `MonomialOrder.sPolynomial_map_of_leadingCoeff_ne_zero`,
  `MonomialOrder.IsRemainder.map_zero_of_leadingCoeff_ne_zero`,
  `MonomialOrder.IsGroebnerBasis.map_span_of_leadingCoeff_isUnit`,
  `MonomialOrder.IsGroebnerBasis.standardMonomials_map_span_eq`: Gröbner specialization along
  arbitrary coefficient homomorphisms preserving leading coefficients.
* `GradedAlgebra.exists_notMem_vanishingIdeal_const_multiHilbertSeries`: generic constancy of the
  multigraded Hilbert series of a weighted homogeneous polynomial family on a nonempty principal
  open subset of any Zariski-irreducible set `Z ⊆ (τ → k)`.
* `GradedAlgebra.finite_range_multiHilbertSeries_eval`: finiteness of the set of multigraded
  Hilbert series attained by a weighted homogeneous polynomial family over any field `k`.
* `GradedAlgebra.finite_range_multiHilbertSeries_eval_witness`: concrete witness for a linear
  family in `ℚ[x, y]`.

## References

* Ralf Fröberg, *Hilbert series of generic ideals in products of projective spaces*,
  arXiv:2102.11516 (2021) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Gröbner basis specialization under arbitrary coefficient homomorphisms -/

namespace MonomialOrder

open MvPolynomial

section Specialization

variable {σ R S : Type*} {m : MonomialOrder σ} [CommRing R] [CommRing S]

/-- Mapping coefficients never increases the `WithBot` degree of a polynomial. -/
theorem toWithBotSyn_withBotDegree_map_le (φ : R →+* S) (f : MvPolynomial σ R) :
    m.toWithBotSyn (m.withBotDegree (map φ f)) ≤ m.toWithBotSyn (m.withBotDegree f) := by
  by_cases hφf : map φ f = 0
  · rw [hφf, withBotDegree_zero, toWithBotSyn_apply_bot]
    exact bot_le
  · have hf : f ≠ 0 := fun h ↦ hφf (by rw [h, map_zero])
    rw [(m.withBotDegree_eq_coe_degree_iff _).2 hφf, (m.withBotDegree_eq_coe_degree_iff _).2 hf,
      toWithBotSyn_apply_coe, toWithBotSyn_apply_coe, WithBot.coe_le_coe]
    exact m.le_degree (support_map_subset φ f (m.degree_mem_support hφf))

/-- If a coefficient homomorphism does not annihilate `m.leadingCoeff f`, it preserves
`m.withBotDegree f`. -/
theorem withBotDegree_map_of_leadingCoeff_ne_zero (φ : R →+* S) {f : MvPolynomial σ R}
    (hf : φ (m.leadingCoeff f) ≠ 0) :
    m.withBotDegree (map φ f) = m.withBotDegree f := by
  have hf0 : f ≠ 0 := fun h ↦ hf (by rw [h, leadingCoeff_zero, map_zero])
  have hφf0 : map φ f ≠ 0 := by
    rw [← m.leadingCoeff_ne_zero_iff, m.leadingCoeff_map_of_leadingCoeff_ne_zero φ hf]
    exact hf
  rw [(m.withBotDegree_eq_coe_degree_iff _).2 hφf0, (m.withBotDegree_eq_coe_degree_iff _).2 hf0,
    m.degree_map_of_leadingCoeff_ne_zero φ hf]

/-- A coefficient homomorphism that does not annihilate the leading coefficients of `f` and `g`
commutes with `m.sPolynomial f g`. -/
theorem sPolynomial_map_of_leadingCoeff_ne_zero (φ : R →+* S) {f g : MvPolynomial σ R}
    (hf : φ (m.leadingCoeff f) ≠ 0) (hg : φ (m.leadingCoeff g) ≠ 0) :
    m.sPolynomial (map φ f) (map φ g) = map φ (m.sPolynomial f g) := by
  simp only [sPolynomial, map_sub, map_mul, map_monomial,
    m.degree_map_of_leadingCoeff_ne_zero φ hf, m.degree_map_of_leadingCoeff_ne_zero φ hg,
    m.leadingCoeff_map_of_leadingCoeff_ne_zero φ hf,
    m.leadingCoeff_map_of_leadingCoeff_ne_zero φ hg]

private theorem toWithBotSyn_withBotDegree_add_le' (p q : MvPolynomial σ S) :
    m.toWithBotSyn (m.withBotDegree (p + q)) ≤
      max (m.toWithBotSyn (m.withBotDegree p)) (m.toWithBotSyn (m.withBotDegree q)) := by
  classical
  by_cases hpq : p + q = 0
  · rw [hpq, withBotDegree_zero, toWithBotSyn_apply_bot]
    exact bot_le
  · have hmem : m.degree (p + q) ∈ (p + q).support := m.degree_mem_support hpq
    have hor := Finset.mem_union.1 (support_add hmem)
    rw [(m.withBotDegree_eq_coe_degree_iff _).2 hpq, toWithBotSyn_apply_coe]
    rcases hor with hp | hq
    · have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp
      refine le_trans ?_ (le_max_left _ _)
      rw [(m.withBotDegree_eq_coe_degree_iff _).2 hp0, toWithBotSyn_apply_coe, WithBot.coe_le_coe]
      exact m.le_degree hp
    · have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq
      refine le_trans ?_ (le_max_right _ _)
      rw [(m.withBotDegree_eq_coe_degree_iff _).2 hq0, toWithBotSyn_apply_coe, WithBot.coe_le_coe]
      exact m.le_degree hq

private theorem add_toWithBotSyn_withBotDegree_sum_le {ι : Type*} (s : Finset ι)
    (a d : WithBot m.syn) (f : ι → MvPolynomial σ S)
    (h : ∀ i ∈ s, a + m.toWithBotSyn (m.withBotDegree (f i)) ≤ d) :
    a + m.toWithBotSyn (m.withBotDegree (∑ i ∈ s, f i)) ≤ d := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [withBotDegree_zero, toWithBotSyn_apply_bot]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    have h1 := h x (Finset.mem_insert_self x s)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hmax : m.toWithBotSyn (m.withBotDegree (f x + ∑ i ∈ s, f i)) ≤
        max (m.toWithBotSyn (m.withBotDegree (f x)))
          (m.toWithBotSyn (m.withBotDegree (∑ i ∈ s, f i))) :=
      toWithBotSyn_withBotDegree_add_le' (f x) (∑ i ∈ s, f i)
    refine le_trans (add_le_add le_rfl hmax) ?_
    rcases le_total (m.toWithBotSyn (m.withBotDegree (f x)))
        (m.toWithBotSyn (m.withBotDegree (∑ i ∈ s, f i))) with hle | hle
    · rwa [max_eq_right hle]
    · rwa [max_eq_left hle]

/-- Specialization of a zero-remainder division along a coefficient homomorphism `φ` that does not
annihilate `m.leadingCoeff f` (if `f ≠ 0`) or `m.leadingCoeff b` for nonzero `b ∈ B`. -/
theorem IsRemainder.map_zero_of_leadingCoeff_ne_zero (φ : R →+* S)
    {f : MvPolynomial σ R} {B : Set (MvPolynomial σ R)}
    (h : m.IsRemainder f B 0)
    (hf : f = 0 ∨ φ (m.leadingCoeff f) ≠ 0)
    (hB : ∀ b ∈ B, b ≠ 0 → φ (m.leadingCoeff b) ≠ 0) :
    m.IsRemainder (map φ f) (map φ '' B) 0 := by
  classical
  rcases hf with rfl | hfne
  · rw [map_zero, isRemainder_zero_left_iff]
  · obtain ⟨g, hfg, hdeg⟩ := h.exists_linearCombination
    let e : B → map φ '' B := fun b ↦ ⟨map φ b.val, Set.mem_image_of_mem _ b.property⟩
    let g₁ : B →₀ MvPolynomial σ S := g.mapRange (map φ) (map_zero _)
    let g' : (map φ '' B) →₀ MvPolynomial σ S := g₁.mapDomain e
    refine isRemainder_iff.2 ⟨⟨g', ?_, ?_⟩, by simp⟩
    · rw [add_zero, Finsupp.linearCombination_mapDomain, hfg, add_zero,
        Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
      refine Finsupp.sum_congr fun b _ ↦ ?_
      simp [e, smul_eq_mul, map_mul]
    · intro b'
      rw [m.withBotDegree_map_of_leadingCoeff_ne_zero φ hfne]
      by_cases hb'0 : (b' : MvPolynomial σ S) = 0
      · simp [hb'0, withBotDegree_zero, toWithBotSyn_apply_bot]
      · have hg'b' : g' b' = ∑ b ∈ g₁.support, if b' = e b then g₁ b else 0 := by
          simp only [g', Finsupp.mapDomain_apply, Finsupp.sum, Finsupp.single_apply]
        rw [hg'b']
        refine add_toWithBotSyn_withBotDegree_sum_le _ _ _ _ fun b _ ↦ ?_
        split_ifs with hfb
        · have hbeq : map φ (b : MvPolynomial σ R) = (b' : MvPolynomial σ S) :=
            (congrArg Subtype.val hfb).symm
          have hb0 : (b : MvPolynomial σ R) ≠ 0 := fun h0 ↦ hb'0 (by rw [← hbeq, h0, map_zero])
          have hble : m.withBotDegree (b' : MvPolynomial σ S) =
              m.withBotDegree (b : MvPolynomial σ R) := by
            rw [← hbeq, m.withBotDegree_map_of_leadingCoeff_ne_zero φ (hB b.val b.property hb0)]
          rw [hble]
          have hg1 : g₁ b = map φ (g b) := Finsupp.mapRange_apply
          rw [hg1]
          exact le_trans (add_le_add le_rfl (toWithBotSyn_withBotDegree_map_le φ (g b))) (hdeg b)
        · simp [withBotDegree_zero, toWithBotSyn_apply_bot]

/-- **Gröbner basis specialization**: if `G` is a Gröbner basis of `Ideal.span G` over `R` and
`φ : R →+* S` sends the leading coefficients of all nonzero elements of `G` to units in `S` and
does not annihilate the leading coefficients of any nonzero S-polynomial of `G`, then
`map φ '' G` is a Gröbner basis of `Ideal.span (map φ '' G)` over `S`. -/
theorem IsGroebnerBasis.map_span_of_leadingCoeff_isUnit (φ : R →+* S)
    {G : Set (MvPolynomial σ R)} (hG : m.IsGroebnerBasis G (Ideal.span G))
    (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (φ (m.leadingCoeff g)))
    (hS : ∀ g₁ ∈ G, ∀ g₂ ∈ G, m.sPolynomial g₁ g₂ ≠ 0 →
      φ (m.leadingCoeff (m.sPolynomial g₁ g₂)) ≠ 0) :
    m.IsGroebnerBasis (map φ '' G) (Ideal.span (map φ '' G)) := by
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · refine .mk Ideal.subset_span (Subsingleton.elim _ _)
  · have hG_ne : ∀ g ∈ G, g ≠ 0 → φ (m.leadingCoeff g) ≠ 0 := fun g hg hg0 ↦
      (hG_unit g hg hg0).ne_zero
    refine isGroebnerBasis_span_of_isRemainder_sPolynomial_zero ?_ ?_
    · rintro _ ⟨g, hg, rfl⟩ hg0
      have hg'0 : g ≠ 0 := fun h ↦ hg0 (by rw [h, map_zero])
      rw [m.leadingCoeff_map_of_leadingCoeff_ne_zero φ (hG_ne g hg hg'0)]
      exact hG_unit g hg hg'0
    · rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
      by_cases hg₁0 : g₁ = 0
      · subst hg₁0; simp [sPolynomial, isRemainder_zero_left_iff]
      by_cases hg₂0 : g₂ = 0
      · subst hg₂0; simp [sPolynomial, isRemainder_zero_left_iff]
      rw [sPolynomial_map_of_leadingCoeff_ne_zero φ (hG_ne g₁ hg₁ hg₁0) (hG_ne g₂ hg₂ hg₂0)]
      refine (hG.isRemainder_sPolynomial_zero hg₁ hg₂).map_zero_of_leadingCoeff_ne_zero φ ?_ hG_ne
      by_cases hsp : m.sPolynomial g₁ g₂ = 0
      · exact Or.inl hsp
      · exact Or.inr (hS g₁ hg₁ g₂ hg₂ hsp)

/-- Under the hypotheses of `IsGroebnerBasis.map_span_of_leadingCoeff_isUnit` with `[Nontrivial S]`,
specialization preserves the exact set of standard monomials. -/
theorem IsGroebnerBasis.standardMonomials_map_span_eq [Nontrivial S] (φ : R →+* S)
    {G : Set (MvPolynomial σ R)} (hG : m.IsGroebnerBasis G (Ideal.span G))
    (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (φ (m.leadingCoeff g)))
    (hS : ∀ g₁ ∈ G, ∀ g₂ ∈ G, m.sPolynomial g₁ g₂ ≠ 0 →
      φ (m.leadingCoeff (m.sPolynomial g₁ g₂)) ≠ 0) :
    m.standardMonomials (Ideal.span (map φ '' G)) = m.standardMonomials (Ideal.span G) := by
  have hG_ne : ∀ g ∈ G, g ≠ 0 → φ (m.leadingCoeff g) ≠ 0 := fun g hg hg0 ↦
    (hG_unit g hg hg0).ne_zero
  have hG' := hG.map_span_of_leadingCoeff_isUnit φ hG_unit hS
  ext c
  rw [hG'.mem_standardMonomials_iff, hG.mem_standardMonomials_iff]
  constructor
  · intro hc g hg hg0
    have hφg0 : map φ g ≠ 0 := by
      rw [← m.leadingCoeff_ne_zero_iff,
        m.leadingCoeff_map_of_leadingCoeff_ne_zero φ (hG_ne g hg hg0)]
      exact hG_ne g hg hg0
    have hdeg := m.degree_map_of_leadingCoeff_ne_zero φ (hG_ne g hg hg0)
    rw [← hdeg]
    exact hc (map φ g) (Set.mem_image_of_mem _ hg) hφg0
  · rintro hc _ ⟨g, hg, rfl⟩ hφg0
    have hg0 : g ≠ 0 := fun h ↦ hφg0 (by rw [h, map_zero])
    rw [m.degree_map_of_leadingCoeff_ne_zero φ (hG_ne g hg hg0)]
    exact hc g hg hg0

end Specialization

end MonomialOrder

/-! ### 3. Generic constancy on irreducible sets and finiteness of Hilbert series -/

namespace GradedAlgebra

open AlgebraicGeometry MonomialOrder MvPolynomial TauCeti.GradedAlgebra TopologicalSpace

private theorem exists_common_denom {A : Type*} [CommRing A] [IsDomain A]
    (S : Finset (FractionRing A)) :
    ∃ s : A, s ≠ 0 ∧ ∀ q ∈ S, ∃ a : A, algebraMap A (FractionRing A) s * q = algebraMap A _ a := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert q S hq ih =>
    obtain ⟨s, hs0, hs⟩ := ih
    obtain ⟨a, d, hd_mem, hqeq⟩ := IsFractionRing.div_surjective (A := A) q
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd_mem
    refine ⟨s * d, mul_ne_zero hs0 hd0, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hxS
    · refine ⟨s * a, ?_⟩
      have hd_ne : algebraMap A (FractionRing A) d ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective A _)).2 hd0
      rw [map_mul, map_mul, ← hqeq, mul_assoc, mul_div_cancel₀ _ hd_ne]
    · obtain ⟨b, hb⟩ := hs x hxS
      refine ⟨d * b, ?_⟩
      rw [map_mul, map_mul, mul_comm (algebraMap A _ s), mul_assoc, hb]

private theorem exists_lift_finset_localization {A σ : Type*} [CommRing A] [IsDomain A]
    (P : Finset (MvPolynomial σ (FractionRing A))) (U : Finset (FractionRing A)) :
    ∃ s : A, ∃ hs : s ≠ 0,
      let ιs : Localization.Away s →+* FractionRing A :=
        IsLocalization.Away.lift (x := s) (g := algebraMap A (FractionRing A))
          (isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective A _)).2 hs))
      (∀ p ∈ P, ∃ p' : MvPolynomial σ (Localization.Away s), map ιs p' = p) ∧
      (∀ u ∈ U, ∃ u' : Localization.Away s, ιs u' = u) := by
  classical
  let coeffs : Finset (FractionRing A) := U ∪ P.biUnion fun p ↦ p.support.image p.coeff
  obtain ⟨s, hs0, hs⟩ := exists_common_denom coeffs
  have hmk_mul : ∀ a : A, (algebraMap A (Localization.Away s) s) *
      Localization.mk a ⟨s, Submonoid.mem_powers s⟩ = algebraMap A (Localization.Away s) a := by
    intro a
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, one_mul]
    exact Localization.mk_eq_mk_iff.2 (Localization.r_iff_exists.2 ⟨1, by simp [mul_comm]⟩)
  refine ⟨s, hs0, ?_, ?_⟩
  · intro p hp
    have hcoeff : ∀ c ∈ p.support, ∃ z : Localization.Away s,
        IsLocalization.Away.lift (x := s) (g := algebraMap A (FractionRing A))
          (isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective A _)).2 hs0)) z =
          p.coeff c := by
      intro c hc
      have hmem : p.coeff c ∈ coeffs := Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image_of_mem _ hc⟩)
      obtain ⟨a, ha⟩ := hs (p.coeff c) hmem
      refine ⟨Localization.mk a ⟨s, Submonoid.mem_powers s⟩, ?_⟩
      have hsne : algebraMap A (FractionRing A) s ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective A _)).2 hs0
      apply mul_left_cancel₀ hsne
      rw [ha]
      have hlift := congrArg
        (IsLocalization.Away.lift (x := s) (g := algebraMap A (FractionRing A))
          (isUnit_iff_ne_zero.2 hsne)) (hmk_mul a)
      simpa only [map_mul, IsLocalization.Away.lift_eq] using hlift
    choose z hz using hcoeff
    refine ⟨∑ c ∈ p.support.attach, monomial c.val (z c.val c.property), ?_⟩
    rw [map_sum]
    conv_rhs => rw [p.as_sum]
    rw [← Finset.sum_attach p.support]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_monomial, hz c.val c.property]
  · intro u hu
    obtain ⟨a, ha⟩ := hs u (Finset.mem_union_left _ hu)
    refine ⟨Localization.mk a ⟨s, Submonoid.mem_powers s⟩, ?_⟩
    have hsne : algebraMap A (FractionRing A) s ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A _)).2 hs0
    apply mul_left_cancel₀ hsne
    rw [ha]
    have hlift := congrArg
      (IsLocalization.Away.lift (x := s) (g := algebraMap A (FractionRing A))
        (isUnit_iff_ne_zero.2 hsne)) (hmk_mul a)
    simpa only [map_mul, IsLocalization.Away.lift_eq] using hlift

private theorem localization_away_lift_injective {A : Type*} [CommRing A] [IsDomain A]
    {s : A} (hs : s ≠ 0) :
    Function.Injective (IsLocalization.Away.lift (x := s) (g := algebraMap A (FractionRing A))
      (isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective A _)).2 hs)) :
        Localization.Away s →+* FractionRing A) := by
  let ιs : Localization.Away s →+* FractionRing A :=
    IsLocalization.Away.lift (x := s) (g := algebraMap A (FractionRing A))
      (isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective A _)).2 hs))
  rw [injective_iff_map_eq_zero]
  intro z hz
  change ιs z = 0 at hz
  obtain ⟨⟨a, t⟩, hmul⟩ := IsLocalization.surj (Submonoid.powers s) z
  have ha0 : algebraMap A (FractionRing A) a = 0 := by
    have h := congrArg ιs hmul
    rw [map_mul, hz, zero_mul] at h
    simpa only [ιs, IsLocalization.Away.lift_eq] using h.symm
  have ha : a = 0 := (map_eq_zero_iff _ (IsFractionRing.injective A _)).1 ha0
  subst ha
  rw [map_zero] at hmul
  exact (IsLocalization.map_units (Localization.Away s) t).mul_left_eq_zero.1 hmul

/-- **Generic constancy of multigraded Hilbert series on an irreducible Zariski subset.**
Let `k` be a field, `σ` a finite type, `τ` an index type, `w : σ → (ι →₀ ℕ)` an arbitrary
multidegree weight, and `F : Fin r → MvPolynomial σ (MvPolynomial τ k)` a family of weighted
homogeneous polynomials with coefficients in `k[τ]`. For any Zariski-irreducible subset
`Z ⊆ (τ → k)`, there exist `h ∉ MvPolynomial.vanishingIdeal k Z` and `H : MvPowerSeries ι ℤ` such
that for every `x ∈ Z` with `eval x h ≠ 0`, the specialized ideal `(F₁(x), …, F_r(x))` has
multigraded Hilbert series `H`. -/
theorem exists_notMem_vanishingIdeal_const_multiHilbertSeries {ι σ τ k : Type*} [Field k]
    [Finite σ] (w : σ → (ι →₀ ℕ)) {r : ℕ} {d : Fin r → (ι →₀ ℕ)}
    (F : Fin r → MvPolynomial σ (MvPolynomial τ k))
    (hF : ∀ l, IsWeightedHomogeneous w (F l) (d l))
    {Z : Set (τ → k)} (hZ : @IsIrreducible (τ → k) (affineZariskiTopology k τ) Z) :
    ∃ h : MvPolynomial τ k, h ∉ MvPolynomial.vanishingIdeal k Z ∧
      ∃ H : MvPowerSeries ι ℤ, ∀ x ∈ Z, eval x h ≠ 0 →
        multiHilbertSeries k
          (quotientPiece (weightedHomogeneousSubmodule k w)
            (Ideal.span (Set.range fun l ↦ map (eval x) (F l)))) = H := by
  classical
  -- Equip `σ` with a degLex monomial order using `Finite.equivFin σ`.
  let eσ : σ ≃ Fin (Nat.card σ) := Finite.equivFin σ
  let _ : LinearOrder σ := LinearOrder.lift' eσ eσ.injective
  have _ : WellFoundedGT σ := Finite.wellFounded_of_trans_of_irrefl _
  let m : MonomialOrder σ := MonomialOrder.degLex
  -- Form the domain `A = k[τ] ⧸ I(Z)` and its fraction field `K = FractionRing A`.
  let P : Ideal (MvPolynomial τ k) := MvPolynomial.vanishingIdeal k Z
  have _ : P.IsPrime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hZ
  let A := MvPolynomial τ k ⧸ P
  let K := FractionRing A
  let qP : MvPolynomial τ k →+* A := Ideal.Quotient.mk P
  let jAK : A →+* K := algebraMap A K
  let FK : Fin r → MvPolynomial σ K := fun l ↦ map (jAK.comp qP) (F l)
  let IK : Ideal (MvPolynomial σ K) := Ideal.span (Set.range FK)
  -- Extract a finite monic Gröbner basis `GK` of `IK` over `K`.
  obtain ⟨GK, hGK_monic, hGK⟩ := m.exists_finset_monic_isGroebnerBasis IK
  have hGK_ne0 : ∀ g ∈ GK, g ≠ 0 := fun g hg ↦ (hGK_monic g hg).ne_zero
  -- Express each `g ∈ GK` as a `K[σ]`-combination of `FK`, and each `FK l` in terms of `GK`.
  have hg_mem : ∀ g ∈ GK, ∃ c : Fin r → MvPolynomial σ K, g = ∑ l, c l * FK l := by
    intro g hg
    have hgI : g ∈ Ideal.span (Set.range FK) := hGK.subset hg
    rw [Ideal.mem_span_range_iff_exists_fun] at hgI
    obtain ⟨c, hc⟩ := hgI
    exact ⟨c, hc.symm⟩
  choose cG hcG using hg_mem
  have hF_mem : ∀ l : Fin r, ∃ c : GK → MvPolynomial σ K, FK l = ∑ g : GK, c g * g.val := by
    intro l
    have hlI : FK l ∈ Ideal.span (GK : Set (MvPolynomial σ K)) := by
      rw [← hGK.ideal_eq_span]
      exact Ideal.subset_span ⟨l, rfl⟩
    rw [← Subtype.range_coe (s := (GK : Set (MvPolynomial σ K))),
      Ideal.mem_span_range_iff_exists_fun] at hlI
    obtain ⟨c, hc⟩ := hlI
    exact ⟨c, hc.symm⟩
  choose cF hcF using hF_mem
  -- For every `(g₁, g₂) ∈ GK × GK`, extract the zero-remainder division witness of `S(g₁, g₂)`.
  have hS_rem : ∀ p : GK × GK,
      ∃ q : (GK : Set (MvPolynomial σ K)) →₀ MvPolynomial σ K,
        m.sPolynomial p.1.val p.2.val =
          Finsupp.linearCombination _ (fun b : (GK : Set (MvPolynomial σ K)) ↦ b.val) q ∧
        ∀ b : (GK : Set (MvPolynomial σ K)),
          m.toWithBotSyn (m.withBotDegree b.val) +
            m.toWithBotSyn (m.withBotDegree (q b)) ≤
            m.toWithBotSyn (m.withBotDegree (m.sPolynomial p.1.val p.2.val)) := by
    intro ⟨g₁, g₂⟩
    obtain ⟨q, hq, hdeg⟩ :=
      (hGK.isRemainder_sPolynomial_zero g₁.property g₂.property).exists_linearCombination
    exact ⟨q, by simpa using hq, hdeg⟩
  choose qS hqS_eq hqS_deg using hS_rem
  -- Collect all finitely many polynomials over `K` and inverses of nonzero S-poly leading coeffs.
  let allPolys : Finset (MvPolynomial σ K) :=
    GK ∪
    (GK.attach.biUnion fun g ↦ Finset.univ.image (cG g.val g.property)) ∪
    (Finset.univ.biUnion fun l : Fin r ↦ Finset.univ.image (cF l)) ∪
    (Finset.univ.biUnion fun p : GK × GK ↦ Finset.univ.image (fun b : GK ↦ qS p b))
  let invS : Finset K :=
    Finset.univ.image fun p : GK × GK ↦
      if m.sPolynomial p.1.val p.2.val = 0 then 1
      else (m.leadingCoeff (m.sPolynomial p.1.val p.2.val))⁻¹
  -- Clear denominators into `Localization.Away s` for a single nonzero `s ∈ A`.
  obtain ⟨s, hs0, hliftP, hliftU⟩ := exists_lift_finset_localization allPolys invS
  let ιs : Localization.Away s →+* K :=
    IsLocalization.Away.lift (x := s) (g := algebraMap A K)
      (isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective A _)).2 hs0))
  have hιs_inj : Function.Injective ιs := localization_away_lift_injective hs0
  have hmap_ιs_inj : Function.Injective (map ιs : MvPolynomial σ _ →+* MvPolynomial σ K) :=
    map_injective ιs hιs_inj
  -- Lift `s ∈ A = k[τ] ⧸ P` to `h ∈ k[τ] \ P`.
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective s
  have hh_notMem : h ∉ P := fun hm ↦ hs0 (Ideal.Quotient.eq_zero_iff_mem.2 hm)
  -- Lift every element of `GK`, `cG`, `cF`, `qS` into `MvPolynomial σ (Localization.Away s)`.
  have hG_in : ∀ g ∈ GK, g ∈ allPolys := fun g hg ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hg))
  choose gLoc hgLoc0 using fun g : GK ↦ hliftP g.val (hG_in g.val g.property)
  have hgLoc (g : GK) : map ιs (gLoc g) = g.val := hgLoc0 g
  have hcG_in : ∀ (g : GK) (l : Fin r), cG g.val g.property l ∈ allPolys := fun g l ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨g, Finset.mem_attach _ _,
        Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩)))
  choose cGLoc hcGLoc0 using fun (g : GK) (l : Fin r) ↦ hliftP (cG g.val g.property l) (hcG_in g l)
  have hcGLoc (g : GK) (l : Fin r) : map ιs (cGLoc g l) = cG g.val g.property l := hcGLoc0 g l
  have hcF_in : ∀ (l : Fin r) (g : GK), cF l g ∈ allPolys := fun l g ↦
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ g)⟩))
  choose cFLoc hcFLoc0 using fun (l : Fin r) (g : GK) ↦ hliftP (cF l g) (hcF_in l g)
  have hcFLoc (l : Fin r) (g : GK) : map ιs (cFLoc l g) = cF l g := hcFLoc0 l g
  have hqS_in : ∀ (p : GK × GK) (b : GK), qS p b ∈ allPolys := fun p b ↦
    Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩)
  choose qSLoc hqSLoc0 using fun (p : GK × GK) (b : GK) ↦ hliftP (qS p b) (hqS_in p b)
  have hqSLoc (p : GK × GK) (b : GK) : map ιs (qSLoc p b) = qS p b := hqSLoc0 p b
  let jALoc : A →+* Localization.Away (qP h) := algebraMap A (Localization.Away (qP h))
  let FLoc : Fin r → MvPolynomial σ (Localization.Away (qP h)) := fun l ↦ map (jALoc.comp qP) (F l)
  have hιs_FLoc (l : Fin r) : map ιs (FLoc l) = FK l := by
    dsimp only [FLoc, FK]
    rw [map_map]
    refine congrArg (fun ψ ↦ map ψ (F l)) (RingHom.ext fun p ↦ ?_)
    exact IsLocalization.lift_eq _ (qP p)
  -- Verify `GLoc := range gLoc` is a Gröbner basis of `Ideal.span (range FLoc)`.
  let GLoc : Set (MvPolynomial σ (Localization.Away (qP h))) := Set.range gLoc
  have hGLoc_monic : ∀ g : GK, m.leadingCoeff (gLoc g) = 1 := fun g ↦ by
    apply hιs_inj
    rw [← m.leadingCoeff_map_of_injective hιs_inj, hgLoc g,
      (hGK_monic g.val g.property).leadingCoeff_eq_one, map_one]
  have hGLoc_span_eq : Ideal.span GLoc = Ideal.span (Set.range FLoc) := by
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨g, rfl⟩
      have heq : gLoc g = ∑ l : Fin r, cGLoc g l * FLoc l := by
        apply hmap_ιs_inj
        rw [hgLoc g, map_sum, hcG g.val g.property]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_mul, hcGLoc g l, hιs_FLoc l]
      rw [heq]
      exact Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)
    · rintro _ ⟨l, rfl⟩
      have heq : FLoc l = ∑ g : GK, cFLoc l g * gLoc g := by
        apply hmap_ιs_inj
        rw [hιs_FLoc l, map_sum, hcF l]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [map_mul, hcFLoc l g, hgLoc g]
      rw [heq]
      exact Ideal.sum_mem _ fun g _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨g, rfl⟩)
  have hGLoc_gb : m.IsGroebnerBasis GLoc (Ideal.span GLoc) := by
    refine isGroebnerBasis_span_of_isRemainder_sPolynomial_zero ?_ ?_
    · rintro _ ⟨g, rfl⟩ _
      rw [hGLoc_monic g]
      exact isUnit_one
    · rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
      let q_src : GK →₀ MvPolynomial σ (Localization.Away (qP h)) :=
        Finsupp.equivFunOnFinite.symm fun g : GK ↦ qSLoc (g₁, g₂) g
      let eG : GK → GLoc := fun g ↦ ⟨gLoc g, ⟨g, rfl⟩⟩
      let q_dom : GLoc →₀ MvPolynomial σ (Localization.Away (qP h)) := q_src.mapDomain eG
      refine isRemainder_iff.2 ⟨⟨q_dom, ?_, ?_⟩, by simp⟩
      · rw [add_zero, Finsupp.linearCombination_mapDomain]
        apply hmap_ιs_inj
        rw [← m.sPolynomial_map_of_injective hιs_inj, hgLoc g₁, hgLoc g₂, hqS_eq (g₁, g₂),
          Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum,
          Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [q_src, eG, smul_eq_mul, map_mul, hqSLoc, hgLoc]
      · intro b'
        have hS_inj : m.withBotDegree (m.sPolynomial (gLoc g₁) (gLoc g₂)) =
            m.withBotDegree (m.sPolynomial g₁.val g₂.val) := by
          rw [← m.withBotDegree_map_of_injective hιs_inj, ← m.sPolynomial_map_of_injective hιs_inj,
            hgLoc g₁, hgLoc g₂]
        have hq_sum : q_dom b' = ∑ g ∈ q_src.support, if b' = eG g then q_src g else 0 := by
          simp only [q_dom, Finsupp.mapDomain_apply, Finsupp.sum, Finsupp.single_apply]
        rw [hS_inj, hq_sum]
        refine add_toWithBotSyn_withBotDegree_sum_le _ _ _ _ fun g _ ↦ ?_
        split_ifs with hfg
        · have hgeq : gLoc g = b'.val := (congrArg Subtype.val hfg).symm
          have hb'_deg : m.withBotDegree b'.val = m.withBotDegree g.val := by
            rw [← hgeq, ← m.withBotDegree_map_of_injective hιs_inj, hgLoc g]
          have hq_deg : m.withBotDegree (q_src g) = m.withBotDegree (qS (g₁, g₂) g) := by
            rw [← m.withBotDegree_map_of_injective hιs_inj]
            simp [q_src, hqSLoc]
          rw [hb'_deg, hq_deg]
          exact hqS_deg (g₁, g₂) g
        · simp [withBotDegree_zero, toWithBotSyn_apply_bot]
  -- Every nonzero S-polynomial of `GLoc` has unit leading coeff in `Localization.Away (qP h)`.
  have hS_unit : ∀ g₁ ∈ GLoc, ∀ g₂ ∈ GLoc, m.sPolynomial g₁ g₂ ≠ 0 →
      IsUnit (m.leadingCoeff (m.sPolynomial g₁ g₂)) := by
    rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩ hne
    have hK_ne : m.sPolynomial g₁.val g₂.val ≠ 0 := fun h0 ↦ hne <| hmap_ιs_inj <| by
      rw [← m.sPolynomial_map_of_injective hιs_inj, hgLoc g₁, hgLoc g₂, h0, map_zero]
    have hmem : (m.leadingCoeff (m.sPolynomial g₁.val g₂.val))⁻¹ ∈ invS := by
      refine Finset.mem_image.2 ⟨(g₁, g₂), Finset.mem_univ _, ?_⟩
      simp [hK_ne]
    obtain ⟨u', hu'⟩ := hliftU _ hmem
    refine isUnit_iff_exists_inv.2 ⟨u', hιs_inj ?_⟩
    rw [map_mul, ← m.leadingCoeff_map_of_injective hιs_inj,
      ← m.sPolynomial_map_of_injective hιs_inj, hgLoc g₁, hgLoc g₂, hu', map_one,
      mul_inv_cancel₀ (m.leadingCoeff_ne_zero_iff.2 hK_ne)]
  -- The constant Hilbert series is determined by `m.standardMonomials (Ideal.span GLoc)`.
  let H : MvPowerSeries ι ℤ :=
    fun α ↦ (Nat.card ↥(m.standardMonomials (Ideal.span GLoc) ∩ {c | Finsupp.weight w c = α}) : ℤ)
  refine ⟨h, hh_notMem, H, fun x hxZ hxh ↦ ?_⟩
  -- Build the specialization homomorphism `φx : Localization.Away (qP h) →+* k`.
  have hker : P ≤ RingHom.ker (eval x) := fun p hp ↦ by
    rw [RingHom.mem_ker, ← aeval_eq_eval]
    exact hp x hxZ
  let evA : A →+* k := Ideal.Quotient.lift P (eval x) hker
  have hevA_s : IsUnit (evA (qP h)) := by
    rw [isUnit_iff_ne_zero]
    exact hxh
  let φx : Localization.Away (qP h) →+* k := IsLocalization.Away.lift (x := qP h) (g := evA) hevA_s
  have hφx_FLoc (l : Fin r) : map φx (FLoc l) = map (eval x) (F l) := by
    dsimp only [FLoc]
    rw [map_map]
    refine congrArg (fun ψ ↦ map ψ (F l)) (RingHom.ext fun p ↦ ?_)
    change φx (jALoc (qP p)) = eval x p
    rw [show φx (jALoc (qP p)) = evA (qP p) from IsLocalization.lift_eq _ (qP p)]
    exact Ideal.Quotient.lift_mk P (eval x) hker
  have hIx_eq :
      Ideal.span (Set.range fun l ↦ map (eval x) (F l)) = Ideal.span (map φx '' GLoc) := by
    have h1 : (Set.range fun l ↦ map (eval x) (F l)) = map φx '' Set.range FLoc := by
      ext p; simp [hφx_FLoc]
    rw [h1, ← Ideal.map_span, ← hGLoc_span_eq, Ideal.map_span]
  have hstd_eq : m.standardMonomials (Ideal.span (map φx '' GLoc)) =
      m.standardMonomials (Ideal.span GLoc) := by
    refine hGLoc_gb.standardMonomials_map_span_eq φx ?_ ?_
    · rintro _ ⟨g, rfl⟩ _
      rw [hGLoc_monic g, map_one]
      exact isUnit_one
    · intro g₁ hg₁ g₂ hg₂ hsp
      exact ((hS_unit g₁ hg₁ g₂ hg₂ hsp).map φx).ne_zero
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k w) :=
    MvPolynomial.weightedGradedAlgebra k w
  have hIx_hom : (Ideal.span (Set.range fun l ↦ map (eval x) (F l))).IsHomogeneous
      (weightedHomogeneousSubmodule k w) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨l, rfl⟩
    refine ⟨d l, fun c hc ↦ hF l (MvPolynomial.mem_support_iff.1
      (MvPolynomial.support_map_subset _ _ (MvPolynomial.mem_support_iff.2 hc)))⟩
  ext α
  rw [coeff_multiHilbertSeries, quotientPiece_def,
    m.finrank_map_weightedHomogeneousSubmodule hIx_hom α, hIx_eq, hstd_eq]
  rfl

/-- **Finiteness of multigraded Hilbert series in polynomial families.**
For any field `k`, finite variable sets `σ` and `τ`, multidegree weight `w : σ → (ι →₀ ℕ)`,
and weighted homogeneous polynomial family `F : Fin r → MvPolynomial σ (MvPolynomial τ k)`,
only finitely many multigraded Hilbert series occur among the specializations `(F₁(x), …, F_r(x))`
as `x` varies over `τ → k`. -/
theorem finite_range_multiHilbertSeries_eval {ι σ τ k : Type*} [Field k]
    [Finite σ] [Finite τ] (w : σ → (ι →₀ ℕ)) {r : ℕ} {d : Fin r → (ι →₀ ℕ)}
    (F : Fin r → MvPolynomial σ (MvPolynomial τ k))
    (hF : ∀ l, IsWeightedHomogeneous w (F l) (d l)) :
    Set.Finite (Set.range fun x : τ → k ↦
      multiHilbertSeries k
        (quotientPiece (weightedHomogeneousSubmodule k w)
          (Ideal.span (Set.range fun l ↦ map (eval x) (F l))))) := by
  let _ : TopologicalSpace (τ → k) := affineZariskiTopology k τ
  have _ : NoetherianSpace (τ → k) := noetherianSpace_affineZariski
  let Φ : (τ → k) → MvPowerSeries ι ℤ := fun x ↦
    multiHilbertSeries k
      (quotientPiece (weightedHomogeneousSubmodule k w)
        (Ideal.span (Set.range fun l ↦ map (eval x) (F l))))
  suffices hclosed : ∀ Z : Closeds (τ → k), (Φ '' (Z : Set (τ → k))).Finite by
    simpa [Set.image_univ] using hclosed ⊤
  intro Z
  induction Z using WellFoundedLT.induction with
  | ind Z ih =>
    rcases eq_or_ne Z ⊥ with rfl | hZne
    · simp
    · by_cases hirr : IsPreirreducible (Z : Set (τ → k))
      · have hZirr : IsIrreducible (Z : Set (τ → k)) := ⟨Closeds.coe_nonempty.2 hZne, hirr⟩
        obtain ⟨h, hh, H, hH⟩ :=
          exists_notMem_vanishingIdeal_const_multiHilbertSeries w F hF hZirr
        let Vh : Closeds (τ → k) :=
          ⟨MvPolynomial.zeroLocus k (Ideal.span {h}), isClosed_affineZariski_zeroLocus _⟩
        have hlt : Z ⊓ Vh < Z := by
          refine inf_lt_left.2 fun hle ↦ hh ?_
          intro x hxZ
          have hxVh : x ∈ MvPolynomial.zeroLocus k (Ideal.span {h}) := hle hxZ
          exact hxVh h (Ideal.subset_span rfl)
        have hfin_sub : (Φ '' ((Z ⊓ Vh : Closeds (τ → k)) : Set (τ → k))).Finite := ih _ hlt
        refine ((Set.finite_singleton H).union hfin_sub).subset ?_
        rintro _ ⟨x, hxZ, rfl⟩
        by_cases hxh : eval x h = 0
        · right
          refine ⟨x, ⟨hxZ, ?_⟩, rfl⟩
          change x ∈ MvPolynomial.zeroLocus k (Ideal.span {h})
          rw [MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq]
          rintro _ rfl
          simpa [aeval_eq_eval] using hxh
        · left
          exact hH x hxZ hxh
      · simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hirr
        obtain ⟨z₁, z₂, hz₁, hz₂, hcov, hz₁', hz₂'⟩ := hirr
        let Z₁ : Closeds (τ → k) := ⟨z₁, hz₁⟩
        let Z₂ : Closeds (τ → k) := ⟨z₂, hz₂⟩
        have h1 : (Φ '' ((Z ⊓ Z₁ : Closeds (τ → k)) : Set (τ → k))).Finite :=
          ih (Z ⊓ Z₁) (inf_lt_left.2 hz₁')
        have h2 : (Φ '' ((Z ⊓ Z₂ : Closeds (τ → k)) : Set (τ → k))).Finite :=
          ih (Z ⊓ Z₂) (inf_lt_left.2 hz₂')
        refine (h1.union h2).subset ?_
        rintro _ ⟨x, hxZ, rfl⟩
        rcases hcov hxZ with hx1 | hx2
        · exact Or.inl ⟨x, ⟨hxZ, hx1⟩, rfl⟩
        · exact Or.inr ⟨x, ⟨hxZ, hx2⟩, rfl⟩

/-! ### 4. Concrete witness -/

/-- Witness: a 2-parameter family of linear forms `t₀ x + t₁ y` in `ℚ[x, y]` attains only
finitely many bigraded Hilbert series as `(t₀, t₁)` varies over `ℚ²`. -/
theorem finite_range_multiHilbertSeries_eval_witness :
    let w : Fin 2 → (Unit →₀ ℕ) := fun _ ↦ Finsupp.single () 1
    let F : Fin 1 → MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℚ) := fun _ ↦
      C (X 0) * X 0 + C (X 1) * X 1
    Set.Finite (Set.range fun t : Fin 2 → ℚ ↦
      multiHilbertSeries ℚ
        (quotientPiece (weightedHomogeneousSubmodule ℚ w)
          (Ideal.span (Set.range fun l : Fin 1 ↦ map (eval t) (F l))))) := by
  intro w F
  refine finite_range_multiHilbertSeries_eval w (d := fun _ ↦ Finsupp.single () 1) F fun _ ↦ ?_
  exact (IsWeightedHomogeneous.C_mul (isWeightedHomogeneous_X _ w 0) _).add
    (IsWeightedHomogeneous.C_mul (isWeightedHomogeneous_X _ w 1) _)

end GradedAlgebra
