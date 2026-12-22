/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.ZMod.Basic

/-!
# Intersection Graphs of Ideals in Commutative Rings

This module develops the theory of the intersection graph of proper nonzero ideals of a semiring
or commutative ring `R`, together with product-ideal decomposition, ideal-complement calculus,
chain and cardinality properties for local principal ideal rings (PIRs), and general diameter
and connectedness theorems. All results are proved unconditionally under standard Lean axioms.

1. **Proper nonzero ideals and the intersection graph**: defines `Ideal.nonTrivialIdeals R`
   and the simple graph `Ideal.intersectionGraph R` on proper nonzero ideals where distinct
   `I, J` are adjacent iff `I ⊓ J ≠ ⊥`, together with ring-isomorphism invariance
   `Ideal.ringEquivIntersectionGraphCongr`.
2. **Product-of-ideals lattice and cardinality API**: complements `Ideal.piOrderIso` with
   lattice identities (`Ideal.pi_bot`, `Ideal.pi_top`, `Ideal.pi_inf`, `Ideal.pi_inj`,
   `Ideal.pi_eq_bot_iff`, `Ideal.pi_eq_top_iff`, `Ideal.pi_inf_ne_bot_iff`), ideal cardinality
   formulas (`Ideal.card_ideal_pi`, `Ideal.card_ideal_pi_eq_prod`, `Ideal.fintypeCard_ideal_pi`,
   `Ideal.card_nonTrivialIdeals_pi`), and the componentwise complement `Ideal.idealComplement`.
3. **Local PIR and Artinian local PIR ideal structure**: proves total ordering of ideals
   (`IsLocalRing.ideal_le_or_le_of_isPrincipalIdealRing`), nonzero pairwise intersection
   (`IsLocalRing.inf_ne_bot_of_isPrincipalIdealRing`), nontriviality of `maximalIdeal`
   outside fields (`IsLocalRing.maximalIdeal_mem_nonTrivialIdeals`), finiteness of `Ideal R` for
   Artinian local PIRs (`IsLocalRing.finite_ideal_of_isArtinianRing_of_isPrincipalIdealRing`), and
   the exact ideal count `IsLocalRing.card_ideal_eq_nonTrivial_add_two`.
4. **Connectedness and extended-distance bound `edist ≤ 2`**: proves the general
   common-neighbor criterion `Ideal.intersectionGraph_edist_le_two_of_exists_common`, deduces
   `edist u v ≤ 2` whenever `Ideal.nonTrivialIdeals R` is infinite
   (`Ideal.intersectionGraph_edist_le_two_of_infinite`), proves connectedness and `edist ≤ 2`
   for finite products `Π i, R i` with `3 ≤ |ι|` or `2 ≤ |ι|` and at least one factor having a
   proper nonzero ideal (`Ideal.intersectionGraph_pi_connected_and_edist_le_two`), proves
   completeness of `Ideal.intersectionGraph R` for local PIRs, and records concrete examples on
   `Fin 2 → F`, `Fin 3 → F`, and `ZMod 4`.

## Main definitions

* `Ideal.nonTrivialIdeals`: the set of proper nonzero ideals `{I : Ideal R | I ≠ ⊥ ∧ I ≠ ⊤}`.
* `Ideal.intersectionGraph`: the simple graph on `Ideal.nonTrivialIdeals R` joining distinct
  ideals with nonzero intersection.
* `Ideal.ringEquivIntersectionGraphCongr`: graph isomorphism induced by a `RingEquiv`.
* `Ideal.idealComplement`: componentwise complement sending `I i = ⊥` to `⊤` and `I i ≠ ⊥` to
  `⊥`.

## Main results

* `Ideal.isField_iff_nonTrivialIdeals_eq_empty`,
  `Ideal.card_ideal_eq_nonTrivial_add_two_of_nontrivial`: field characterization and ideal count.
* `Ideal.pi_inf`, `Ideal.pi_eq_bot_iff`, `Ideal.pi_eq_top_iff`, `Ideal.pi_inf_ne_bot_iff`,
  `Ideal.card_ideal_pi`, `Ideal.card_nonTrivialIdeals_pi`,
  `Ideal.pi_idealComplement_mem_nonTrivialIdeals`: product-ideal lattice, counting, and
  complement API.
* `IsLocalRing.ideal_le_or_le_of_isPrincipalIdealRing`,
  `IsLocalRing.inf_ne_bot_of_isPrincipalIdealRing`,
  `IsLocalRing.finite_ideal_of_isArtinianRing_of_isPrincipalIdealRing`: local PIR and Artinian
  local PIR ideal theory.
* `Ideal.intersectionGraph_edist_le_two_of_exists_common`,
  `Ideal.intersectionGraph_connected_of_exists_common`,
  `Ideal.intersectionGraph_edist_le_two_of_infinite`,
  `Ideal.intersectionGraph_connected_of_infinite`,
  `Ideal.intersectionGraph_pi_connected_and_edist_le_two`,
  `Ideal.intersectionGraph_eq_top_of_isLocalRing_of_isPrincipalIdealRing`,
  `Ideal.not_connected_intersectionGraph_fin_two_field`,
  `Ideal.connected_intersectionGraph_fin_three_field`,
  `Ideal.connected_intersectionGraph_zmod_four`: connectedness, diameter bounds, completeness,
  and concrete examples.

## References

* I. Chakrabarty, S. Ghosh, T. K. Mukherjee, and M. K. Sen, *Intersection graphs of ideals of
  rings*, Discrete Mathematics **309** (2009), no. 17, 5381–5392,
  doi:10.1016/j.disc.2008.11.034.
* S. Akbari, R. Nikandish, and M. J. Nikmehr, *Some Results on the Intersection Graphs of Ideals
  of Rings*, Journal of Algebra and Its Applications **12** (2012), no. 4, 1250200,
  doi:10.1142/s0219498812502003.
* E. Dodongeh, A. Moussavi, R. Nikandish, *Strong resolving graph of the intersection graph in
  commutative rings*, arXiv:2309.13284 (2023) (source licensed under CC BY 4.0).

## Tags

ideal, intersection graph, principal ideal ring, local ring, direct product
-/

public section

namespace Ideal

/-! ### 1. Proper Nonzero Ideals and the Ideal Intersection Graph -/

section BasicGraph

/-- The set of proper nonzero ideals of a semiring `R`. -/
@[expose] def nonTrivialIdeals (R : Type*) [Semiring R] : Set (Ideal R) :=
  {I : Ideal R | I ≠ ⊥ ∧ I ≠ ⊤}

/-- Definitional unfolding of `Ideal.nonTrivialIdeals`. -/
lemma nonTrivialIdeals_def (R : Type*) [Semiring R] :
    nonTrivialIdeals R = {I : Ideal R | I ≠ ⊥ ∧ I ≠ ⊤} :=
  rfl

/-- Membership characterization for `Ideal.nonTrivialIdeals`. -/
@[simp, grind =]
theorem mem_nonTrivialIdeals_iff {R : Type*} [Semiring R] {I : Ideal R} :
    I ∈ nonTrivialIdeals R ↔ I ≠ ⊥ ∧ I ≠ ⊤ :=
  Iff.rfl

/-- A division semiring has no proper nonzero ideals. -/
@[simp]
theorem nonTrivialIdeals_eq_empty_of_divisionSemiring (K : Type*) [DivisionSemiring K] :
    nonTrivialIdeals K = ∅ := by
  ext I
  simp only [mem_nonTrivialIdeals_iff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  intro hbot
  exact (Ideal.eq_bot_or_top I).resolve_left hbot

/-- A nontrivial commutative ring is a field if and only if it has no proper nonzero ideals. -/
theorem isField_iff_nonTrivialIdeals_eq_empty {R : Type*} [CommRing R] [Nontrivial R] :
    IsField R ↔ nonTrivialIdeals R = ∅ := by
  refine ⟨fun hF ↦ ?_, fun hempty ↦ ?_⟩
  · let _ := hF.toField
    exact nonTrivialIdeals_eq_empty_of_divisionSemiring R
  · obtain ⟨m, hm, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal R) bot_ne_top
    have hm_bot : m = ⊥ := by_contra fun hm0 ↦
      Set.eq_empty_iff_forall_notMem.mp hempty m ⟨hm0, hm.ne_top⟩
    exact Ring.isField_iff_maximal_bot.mpr (hm_bot ▸ hm)

private noncomputable def idealEquivNonTrivialSumFinTwo (R : Type*) [Semiring R] [Nontrivial R] :
    Ideal R ≃ nonTrivialIdeals R ⊕ Fin 2 where
  toFun I := by
    classical
    exact if h1 : I = ⊥ then Sum.inr 0
      else if h2 : I = ⊤ then Sum.inr 1
      else Sum.inl ⟨I, h1, h2⟩
  invFun
    | Sum.inl I => I.val
    | Sum.inr 0 => ⊥
    | Sum.inr 1 => ⊤
  left_inv I := by
    classical
    by_cases h1 : I = ⊥
    · simp [h1]
    · by_cases h2 : I = ⊤
      · simp [h2]
      · simp [h1, h2]
  right_inv x := by
    classical
    rcases x with ⟨I, h1, h2⟩ | i
    · simp [h1, h2]
    · fin_cases i
      · simp
      · simp [top_ne_bot]

/-- In any nontrivial semiring `R` with finitely many ideals, the total number of ideals equals
the number of proper nonzero ideals plus `2` (accounting for `⊥` and `⊤`). -/
theorem card_ideal_eq_nonTrivial_add_two_of_nontrivial (R : Type*) [Semiring R] [Nontrivial R]
    [Finite (Ideal R)] :
    Nat.card (Ideal R) = Nat.card (nonTrivialIdeals R) + 2 := by
  have : Finite (nonTrivialIdeals R) := Subtype.finite
  rw [Nat.card_congr (idealEquivNonTrivialSumFinTwo R), Nat.card_sum, Nat.card_fin]

/-- The intersection graph of proper nonzero ideals of a semiring `R`: vertices are elements of
`Ideal.nonTrivialIdeals R`, and two distinct ideals are adjacent if and only if their intersection
is nonzero. -/
@[expose] def intersectionGraph (R : Type*) [Semiring R] : SimpleGraph (nonTrivialIdeals R) where
  Adj I J := I ≠ J ∧ I.val ⊓ J.val ≠ ⊥
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [inf_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `Ideal.intersectionGraph`. -/
lemma intersectionGraph_def (R : Type*) [Semiring R] :
    intersectionGraph R =
      ({ Adj := fun I J ↦ I ≠ J ∧ I.val ⊓ J.val ≠ ⊥
         symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [inf_comm]; exact h.2⟩⟩
         loopless := ⟨fun _ h ↦ h.1 rfl⟩ } : SimpleGraph (nonTrivialIdeals R)) :=
  rfl

/-- Adjacency characterization for `Ideal.intersectionGraph`. -/
@[simp, grind =]
theorem intersectionGraph_adj {R : Type*} [Semiring R] (I J : nonTrivialIdeals R) :
    (intersectionGraph R).Adj I J ↔ I ≠ J ∧ I.val ⊓ J.val ≠ ⊥ :=
  Iff.rfl

/-- A ring isomorphism `e : R ≃+* S` induces a graph isomorphism between `Ideal.intersectionGraph R`
and `Ideal.intersectionGraph S`. -/
@[expose] def ringEquivIntersectionGraphCongr {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) :
    intersectionGraph R ≃g intersectionGraph S where
  toFun I := ⟨I.val.map (e : R →+* S), by
    have hI := I.property
    rw [mem_nonTrivialIdeals_iff] at hI ⊢
    refine ⟨fun h ↦ hI.1 ?_, fun h ↦ hI.2 ?_⟩
    · exact e.idealComapOrderIso.symm.injective
        (h.trans (OrderIso.map_bot e.idealComapOrderIso.symm).symm)
    · exact e.idealComapOrderIso.symm.injective
        (h.trans (OrderIso.map_top e.idealComapOrderIso.symm).symm)⟩
  invFun J := ⟨J.val.comap (e : R →+* S), by
    have hJ := J.property
    rw [mem_nonTrivialIdeals_iff] at hJ ⊢
    refine ⟨fun h ↦ hJ.1 ?_, fun h ↦ hJ.2 ?_⟩
    · exact e.idealComapOrderIso.injective
        (h.trans (OrderIso.map_bot e.idealComapOrderIso).symm)
    · exact e.idealComapOrderIso.injective
        (h.trans (OrderIso.map_top e.idealComapOrderIso).symm)⟩
  left_inv I := Subtype.ext (e.idealComapOrderIso.symm.left_inv I.val)
  right_inv J := Subtype.ext (e.idealComapOrderIso.symm.right_inv J.val)
  map_rel_iff' {I J} := by
    simp only [Equiv.coe_fn_mk, intersectionGraph_adj, ne_eq, Subtype.mk.injEq]
    have hinj := e.idealComapOrderIso.symm.injective
    have h1 : I.val.map (e : R →+* S) = J.val.map (e : R →+* S) ↔ I = J := by
      rw [Subtype.ext_iff]
      exact hinj.eq_iff
    have hinf : I.val.map (e : R →+* S) ⊓ J.val.map (e : R →+* S) =
        (I.val ⊓ J.val).map (e : R →+* S) :=
      (OrderIso.map_inf e.idealComapOrderIso.symm I.val J.val).symm
    have h2 : I.val.map (e : R →+* S) ⊓ J.val.map (e : R →+* S) = ⊥ ↔ I.val ⊓ J.val = ⊥ := by
      rw [hinf, ← OrderIso.map_bot e.idealComapOrderIso.symm]
      exact hinj.eq_iff
    rw [h1, h2]

/-- Definitional unfolding of `Ideal.ringEquivIntersectionGraphCongr`. -/
lemma ringEquivIntersectionGraphCongr_def {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (I : nonTrivialIdeals R) :
    (ringEquivIntersectionGraphCongr e I : Ideal S) = I.val.map e :=
  rfl

/-- Forward evaluation of `Ideal.ringEquivIntersectionGraphCongr` on underlying ideals. -/
@[simp, grind =]
theorem ringEquivIntersectionGraphCongr_apply {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (I : nonTrivialIdeals R) :
    (ringEquivIntersectionGraphCongr e I : Ideal S) = I.val.map (e : R →+* S) :=
  rfl

/-- Inverse evaluation of `Ideal.ringEquivIntersectionGraphCongr` on underlying ideals. -/
@[simp, grind =]
theorem ringEquivIntersectionGraphCongr_symm_apply {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (J : nonTrivialIdeals S) :
    ((ringEquivIntersectionGraphCongr e).symm J : Ideal R) = J.val.comap (e : R →+* S) :=
  rfl

end BasicGraph

/-! ### 2. Product-of-Ideals Lattice, Cardinality, and Complement API -/

section ProductIdeals

/-- Forward evaluation of `Ideal.piOrderIso` at coordinate `i`. -/
theorem piOrderIso_apply {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)] [Finite ι]
    (I : Ideal (Π i, R i)) (i : ι) :
    piOrderIso I i = I.map (Pi.evalRingHom R i) :=
  rfl

/-- Inverse evaluation of `Ideal.piOrderIso` as `Ideal.pi`. -/
theorem piOrderIso_symm_apply {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)] [Finite ι]
    (I : Π i, Ideal (R i)) :
    piOrderIso.symm I = pi I :=
  rfl

/-- The product of the bottom ideals across all coordinates is the bottom ideal. -/
theorem pi_bot {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)] :
    pi (⊥ : Π i, Ideal (R i)) = ⊥ := by
  ext x
  simp only [mem_pi, Pi.bot_apply, mem_bot]
  exact funext_iff.symm

/-- The product of the top ideals across all coordinates is the top ideal. -/
theorem pi_top {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)] :
    pi (⊤ : Π i, Ideal (R i)) = ⊤ := by
  ext x
  simp [mem_pi]

/-- Binary infimum commutes with `Ideal.pi`. -/
theorem pi_inf {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)]
    (I J : Π i, Ideal (R i)) :
    pi I ⊓ pi J = pi (I ⊓ J) := by
  ext x
  simp only [mem_inf, mem_pi, Pi.inf_apply]
  exact forall_and.symm

/-- `Ideal.pi` is injective on tuples of ideals. -/
theorem pi_inj {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)]
    {I J : Π i, Ideal (R i)} :
    pi I = pi J ↔ I = J := by
  simp only [le_antisymm_iff, pi_le_pi_iff]

/-- A product ideal `Ideal.pi I` equals `⊥` if and only if `I = ⊥`. -/
theorem pi_eq_bot_iff {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)]
    {I : Π i, Ideal (R i)} :
    pi I = ⊥ ↔ I = ⊥ := by
  rw [← pi_inj, pi_bot]

/-- A product ideal `Ideal.pi I` equals `⊤` if and only if `I = ⊤`. -/
theorem pi_eq_top_iff {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)]
    {I : Π i, Ideal (R i)} :
    pi I = ⊤ ↔ I = ⊤ := by
  rw [← pi_inj, pi_top]

attribute [local simp, local grind =] piOrderIso_apply piOrderIso_symm_apply pi_bot pi_top
  pi_inf pi_inj pi_eq_bot_iff pi_eq_top_iff

/-- Two product ideals `Ideal.pi I` and `Ideal.pi J` intersect nontrivially if and only if
`I i ⊓ J i ≠ ⊥` at some coordinate `i`. -/
theorem pi_inf_ne_bot_iff {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)]
    {I J : Π i, Ideal (R i)} :
    pi I ⊓ pi J ≠ ⊥ ↔ ∃ i, I i ⊓ J i ≠ ⊥ := by
  rw [pi_inf, ne_eq, pi_eq_bot_iff, funext_iff]
  push Not
  simp

/-- The cardinality of the ideal lattice of a finite direct product of semirings equals the
finprod of the cardinalities of the factor ideal lattices. -/
theorem card_ideal_pi {ι : Type*} [Finite ι] (R : ι → Type*) [∀ i, Semiring (R i)] :
    Nat.card (Ideal (Π i, R i)) = ∏ᶠ i, Nat.card (Ideal (R i)) := by
  classical
  have := Fintype.ofFinite ι
  rw [finprod_eq_prod_of_fintype, Nat.card_congr piOrderIso.toEquiv, Nat.card_pi]

/-- For a `Fintype` index set `ι`, `Nat.card (Ideal (Π i, R i))` equals
`∏ i, Nat.card (Ideal (R i))`. -/
theorem card_ideal_pi_eq_prod {ι : Type*} [Fintype ι] (R : ι → Type*) [∀ i, Semiring (R i)] :
    Nat.card (Ideal (Π i, R i)) = ∏ i, Nat.card (Ideal (R i)) := by
  rw [Nat.card_congr piOrderIso.toEquiv, Nat.card_pi]

/-- `Fintype.card` version of the ideal cardinality product formula on `Π i, R i`. -/
theorem fintypeCard_ideal_pi {ι : Type*} [Fintype ι] (R : ι → Type*) [∀ i, Semiring (R i)]
    [Fintype (Ideal (Π i, R i))] [∀ i, Fintype (Ideal (R i))] :
    Fintype.card (Ideal (Π i, R i)) = ∏ i, Fintype.card (Ideal (R i)) := by
  simp_rw [Fintype.card_eq_nat_card]
  exact card_ideal_pi_eq_prod R

/-- For a finite direct product `Π i, R i` whose total number of ideals is at least `2`, the
number of proper nonzero ideals equals `(∏ i, Nat.card (Ideal (R i))) - 2`. -/
theorem card_nonTrivialIdeals_pi {ι : Type*} [Fintype ι] (R : ι → Type*)
    [∀ i, Semiring (R i)] [∀ i, Finite (Ideal (R i))]
    (h2 : 2 ≤ ∏ i, Nat.card (Ideal (R i))) :
    Nat.card (nonTrivialIdeals (Π i, R i)) = (∏ i, Nat.card (Ideal (R i))) - 2 := by
  have hfin : Finite (Ideal (Π i, R i)) := Finite.of_equiv _ piOrderIso.symm.toEquiv
  have hcard : Nat.card (Ideal (Π i, R i)) = ∏ i, Nat.card (Ideal (R i)) :=
    card_ideal_pi_eq_prod R
  have hnt : Nontrivial (Π i, R i) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    have hsubIdeal : Subsingleton (Ideal (Π i, R i)) :=
      ⟨fun I J ↦ Ideal.ext fun x ↦ by simp [Subsingleton.elim x 0]⟩
    have h1 : Nat.card (Ideal (Π i, R i)) = 1 := @Nat.card_unique _ ⟨⊥⟩ hsubIdeal
    omega
  have hsum := card_ideal_eq_nonTrivial_add_two_of_nontrivial (Π i, R i)
  omega

/-- Componentwise complement of a tuple of ideals `I : Π i, Ideal (R i)`, sending coordinate `i`
to `⊤` if `I i = ⊥` and to `⊥` otherwise. -/
@[expose] noncomputable def idealComplement {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)]
    (I : Π i, Ideal (R i)) : Π i, Ideal (R i) :=
  fun i ↦ by classical exact if I i = ⊥ then ⊤ else ⊥

/-- Definitional unfolding of `Ideal.idealComplement`. -/
lemma idealComplement_def {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)]
    (I : Π i, Ideal (R i)) :
    idealComplement I = fun i ↦ by classical exact if I i = ⊥ then ⊤ else ⊥ :=
  rfl

/-- Coordinate evaluation of `Ideal.idealComplement`. -/
@[grind =]
theorem idealComplement_apply {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)]
    (I : Π i, Ideal (R i)) (i : ι) :
    idealComplement I i = by classical exact if I i = ⊥ then ⊤ else ⊥ :=
  rfl

end ProductIdeals

end Ideal

namespace PaperLib.Ideal

open _root_.Ideal (idealComplement idealComplement_apply)

/-- At a zero coordinate `I i = ⊥`, `Ideal.idealComplement I i` equals `⊤`. -/
@[simp]
theorem idealComplement_apply_of_eq_bot {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)]
    {I : Π i, Ideal (R i)} {i : ι} (h : I i = ⊥) :
    idealComplement I i = ⊤ := by
  classical
  simp [idealComplement_apply, h]

/-- At a nonzero coordinate `I i ≠ ⊥`, `Ideal.idealComplement I i` equals `⊥`. -/
@[simp]
theorem idealComplement_apply_of_ne_bot {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)]
    {I : Π i, Ideal (R i)} {i : ι} (h : I i ≠ ⊥) :
    idealComplement I i = ⊥ := by
  classical
  simp [idealComplement_apply, h]

/-- Pointwise disjointness of `I i` and `Ideal.idealComplement I i`. -/
@[simp, grind =]
theorem inf_idealComplement_apply {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)]
    (I : Π i, Ideal (R i)) (i : ι) :
    I i ⊓ idealComplement I i = ⊥ := by
  by_cases h : I i = ⊥ <;> simp [h]

/-- Symmetric pointwise disjointness of `Ideal.idealComplement I i` and `I i`. -/
@[simp, grind =]
theorem idealComplement_inf_apply {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)]
    (I : Π i, Ideal (R i)) (i : ι) :
    idealComplement I i ⊓ I i = ⊥ := by
  rw [inf_comm, inf_idealComplement_apply]

end PaperLib.Ideal

namespace Ideal

section ProductIdeals

attribute [local simp, local grind =] pi_eq_bot_iff pi_eq_top_iff

/-- Every tuple of ideals `I` is disjoint from `Ideal.idealComplement I`. -/
@[simp, grind =]
theorem inf_idealComplement {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)]
    (I : Π i, Ideal (R i)) :
    I ⊓ idealComplement I = ⊥ :=
  funext fun i ↦ PaperLib.Ideal.inf_idealComplement_apply I i

/-- Symmetric form of `Ideal.inf_idealComplement`. -/
@[simp, grind =]
theorem idealComplement_inf {ι : Type*} {R : ι → Type*} [∀ i, Semiring (R i)]
    (I : Π i, Ideal (R i)) :
    idealComplement I ⊓ I = ⊥ := by
  rw [inf_comm, inf_idealComplement]

/-- If `I` vanishes at some coordinate `i` and every factor `R i` is nontrivial, then
`Ideal.idealComplement I ≠ ⊥`. -/
theorem idealComplement_ne_bot_of_exists_eq_bot {ι : Type*} {R : ι → Type*}
    [∀ i, Semiring (R i)] [∀ i, Nontrivial (R i)] {I : Π i, Ideal (R i)}
    (h : ∃ i, I i = ⊥) :
    idealComplement I ≠ ⊥ := by
  obtain ⟨i, hi⟩ := h
  intro hbot
  have hci : idealComplement I i = ⊥ := congrFun hbot i
  rw [PaperLib.Ideal.idealComplement_apply_of_eq_bot hi] at hci
  exact top_ne_bot hci

/-- If `I` is nonzero at some coordinate `i` and every factor `R i` is nontrivial, then
`Ideal.idealComplement I ≠ ⊤`. -/
theorem idealComplement_ne_top_of_exists_ne_bot {ι : Type*} {R : ι → Type*}
    [∀ i, Semiring (R i)] [∀ i, Nontrivial (R i)] {I : Π i, Ideal (R i)}
    (h : ∃ i, I i ≠ ⊥) :
    idealComplement I ≠ ⊤ := by
  obtain ⟨i, hi⟩ := h
  intro htop
  have hci : idealComplement I i = ⊤ := congrFun htop i
  rw [PaperLib.Ideal.idealComplement_apply_of_ne_bot hi] at hci
  exact bot_ne_top hci

/-- If `I` has both a zero coordinate and a nonzero coordinate over nontrivial factors, then
`Ideal.pi (Ideal.idealComplement I)` is a proper nonzero ideal of `Π i, R i`. -/
theorem pi_idealComplement_mem_nonTrivialIdeals {ι : Type*} {R : ι → Type*}
    [∀ i, Semiring (R i)] [∀ i, Nontrivial (R i)] {I : Π i, Ideal (R i)}
    (hbot : ∃ i, I i = ⊥) (hne : ∃ j, I j ≠ ⊥) :
    pi (idealComplement I) ∈ nonTrivialIdeals (Π i, R i) := by
  simp [idealComplement_ne_bot_of_exists_eq_bot hbot,
    idealComplement_ne_top_of_exists_ne_bot hne]

end ProductIdeals

end Ideal

/-! ### 3. Local Principal Ideal Rings and Artinian Local Principal Ideal Rings -/

namespace IsLocalRing

section LocalPIR

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- In a commutative local principal ideal ring `R`, the lattice of ideals is totally ordered. -/
theorem ideal_le_or_le_of_isPrincipalIdealRing [IsPrincipalIdealRing R] (I J : Ideal R) :
    I ≤ J ∨ J ≤ I := by
  obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal I
  obtain ⟨b, rfl⟩ := IsPrincipalIdealRing.principal J
  obtain ⟨c, hc⟩ := IsPrincipalIdealRing.principal (Ideal.span ({a, b} : Set R))
  rw [Ideal.submodule_span_eq] at hc
  have haK : a ∈ Ideal.span ({c} : Set R) := by
    rw [← hc]
    exact Ideal.subset_span (by simp)
  have hbK : b ∈ Ideal.span ({c} : Set R) := by
    rw [← hc]
    exact Ideal.subset_span (by simp)
  have hcK : c ∈ Ideal.span ({a, b} : Set R) := by
    rw [hc]
    exact Ideal.mem_span_singleton_self c
  obtain ⟨x, ha⟩ := Ideal.mem_span_singleton'.mp haK
  obtain ⟨y, hb⟩ := Ideal.mem_span_singleton'.mp hbK
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hcK
  have hc_eq : (u * x + v * y) * c = c := by
    calc
      (u * x + v * y) * c = u * (x * c) + v * (y * c) := by ring
      _ = u * a + v * b := by rw [ha, hb]
      _ = c := huv
  rcases isUnit_or_isUnit_one_sub_self (u * x + v * y) with hunit | hunit
  · rcases isUnit_or_isUnit_of_isUnit_add hunit with hux | hvy
    · right
      obtain ⟨ux, hux_eq⟩ := isUnit_of_mul_isUnit_right hux
      have ha_unit : Ideal.span ({a} : Set R) = Ideal.span {c} := by
        rw [← ha, ← hux_eq, Ideal.span_singleton_mul_left_unit ux.isUnit]
      rw [Ideal.submodule_span_eq, Ideal.submodule_span_eq, ha_unit, ← hc]
      exact Ideal.span_mono (by simp)
    · left
      obtain ⟨vy, hvy_eq⟩ := isUnit_of_mul_isUnit_right hvy
      have hb_unit : Ideal.span ({b} : Set R) = Ideal.span {c} := by
        rw [← hb, ← hvy_eq, Ideal.span_singleton_mul_left_unit vy.isUnit]
      rw [Ideal.submodule_span_eq, Ideal.submodule_span_eq, hb_unit, ← hc]
      exact Ideal.span_mono (by simp)
  · left
    have hmul0 : (1 - (u * x + v * y)) * c = 0 := by
      rw [sub_mul, one_mul, hc_eq, sub_self]
    have hc0 : c = 0 := hunit.mul_right_eq_zero.mp hmul0
    have ha0 : a = 0 := by rw [← ha, hc0, mul_zero]
    simp [ha0]

/-- In a commutative local principal ideal ring `R`, any two nonzero ideals have nonzero
intersection. -/
theorem inf_ne_bot_of_isPrincipalIdealRing [IsPrincipalIdealRing R]
    {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    I ⊓ J ≠ ⊥ := by
  rcases ideal_le_or_le_of_isPrincipalIdealRing I J with hIJ | hJI
  · rwa [inf_eq_left.mpr hIJ]
  · rwa [inf_eq_right.mpr hJI]

/-- In a commutative local ring `R` that is not a field, `maximalIdeal R` is a proper nonzero
ideal. -/
theorem maximalIdeal_mem_nonTrivialIdeals (hR : ¬ IsField R) :
    maximalIdeal R ∈ Ideal.nonTrivialIdeals R :=
  ⟨mt isField_iff_maximalIdeal_eq.mpr hR, (maximalIdeal.isMaximal R).ne_top⟩

private lemma isUnit_of_mem_span_pow_notMem_succ {π : R}
    (hπ : maximalIdeal R = Ideal.span {π}) {k : ℕ} {x : R}
    (hxk : x ∈ Ideal.span {π ^ k}) (hxk1 : x ∉ Ideal.span {π ^ (k + 1)}) :
    ∃ u : Rˣ, x = (u : R) * π ^ k := by
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hxk
  have hum : u ∉ maximalIdeal R := by
    intro hum
    rw [hπ, Ideal.mem_span_singleton'] at hum
    obtain ⟨r, rfl⟩ := hum
    apply hxk1
    rw [← hu, mul_assoc, ← pow_succ']
    exact Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩
  obtain ⟨u', rfl⟩ := notMem_maximalIdeal.mp hum
  exact ⟨u', hu.symm⟩

/-- Every commutative Artinian local principal ideal ring `R` has finitely many ideals. -/
theorem finite_ideal_of_isArtinianRing_of_isPrincipalIdealRing
    [IsArtinianRing R] [IsPrincipalIdealRing R] :
    Finite (Ideal R) := by
  classical
  obtain ⟨π, hπ⟩ := IsPrincipalIdealRing.principal (maximalIdeal R)
  have hπ' : maximalIdeal R = Ideal.span {π} := hπ
  have hnil : ∃ n : ℕ, maximalIdeal R ^ n = ⊥ := by
    rw [← ringJacobson_eq_maximalIdeal]
    exact IsArtinianRing.isNilpotent_jacobson R
  obtain ⟨n, hn⟩ := hnil
  have hn_pos : 0 < n := by
    refine Nat.pos_of_ne_zero fun h0 ↦ top_ne_bot (α := Ideal R) ?_
    simp [h0] at hn
  have hpow_span : ∀ k : ℕ, maximalIdeal R ^ k = Ideal.span {π ^ k} := fun k ↦ by
    rw [hπ', Ideal.span_singleton_pow]
  have hsurj : Function.Surjective (fun k : Fin (n + 1) ↦ Ideal.span ({π ^ (k : ℕ)} : Set R)) := by
    intro I
    obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal I
    by_cases ha0 : a = 0
    · refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_⟩
      have hbot : Ideal.span ({π ^ n} : Set R) = ⊥ := by
        rw [← hpow_span n, hn]
      simp [ha0, hbot]
    · have hex : ∃ m : ℕ, a ∉ Ideal.span ({π ^ (m + 1)} : Set R) := by
        refine ⟨n - 1, ?_⟩
        rw [Nat.sub_add_cancel hn_pos, ← hpow_span n, hn, Ideal.mem_bot]
        exact ha0
      set k := Nat.find hex
      have hk_lt : k < n := by
        have hle : k ≤ n - 1 := Nat.find_min' hex (by
          rw [Nat.sub_add_cancel hn_pos, ← hpow_span n, hn, Ideal.mem_bot]
          exact ha0)
        exact lt_of_le_of_lt hle (Nat.sub_lt hn_pos Nat.zero_lt_one)
      have hak : a ∈ Ideal.span ({π ^ k} : Set R) := by
        cases hk_eq : k with
        | zero =>
          rw [pow_zero, Ideal.span_singleton_one]
          exact Submodule.mem_top
        | succ j =>
          by_contra hnot
          have hlt : j < Nat.find hex := by omega
          exact Nat.find_min hex hlt hnot
      have hak1 : a ∉ Ideal.span ({π ^ (k + 1)} : Set R) := Nat.find_spec hex
      obtain ⟨u, ha_eq⟩ := isUnit_of_mem_span_pow_notMem_succ hπ' hak hak1
      refine ⟨⟨k, Nat.lt_succ_of_lt hk_lt⟩, ?_⟩
      rw [Ideal.submodule_span_eq, ha_eq, Ideal.span_singleton_mul_left_unit u.isUnit]
  exact Finite.of_surjective _ hsurj

/-- In a commutative local ring `R` with finitely many ideals, `Nat.card (Ideal R)` equals
`Nat.card (Ideal.nonTrivialIdeals R) + 2`. -/
theorem card_ideal_eq_nonTrivial_add_two [Finite (Ideal R)] :
    Nat.card (Ideal R) = Nat.card (Ideal.nonTrivialIdeals R) + 2 :=
  Ideal.card_ideal_eq_nonTrivial_add_two_of_nontrivial R

/-- In a commutative local ring `R` with finitely many ideals that is not a field, there is at
least one proper nonzero ideal. -/
theorem one_le_card_nonTrivialIdeals_of_not_isField [Finite (Ideal R)] (hR : ¬ IsField R) :
    1 ≤ Nat.card (Ideal.nonTrivialIdeals R) :=
  Set.Nonempty.natCard_pos (Set.toFinite _) ⟨_, maximalIdeal_mem_nonTrivialIdeals hR⟩

end LocalPIR

end IsLocalRing

/-! ### 4. Connectedness and Diameter Bound `edist ≤ 2` -/

namespace Ideal

section DiameterAndConnectedness

/-- If every pair of distinct disjoint proper nonzero ideals `I, J` of a semiring `R` admits a
proper nonzero ideal `K` meeting both `I` and `J` nontrivially, then every pair of vertices in
`Ideal.intersectionGraph R` has extended distance at most `2`. -/
theorem intersectionGraph_edist_le_two_of_exists_common {R : Type*} [Semiring R]
    (h : ∀ ⦃I J : Ideal R⦄, I ∈ nonTrivialIdeals R → J ∈ nonTrivialIdeals R →
      I ≠ J → I ⊓ J = ⊥ →
      ∃ K ∈ nonTrivialIdeals R, I ⊓ K ≠ ⊥ ∧ J ⊓ K ≠ ⊥)
    (u v : nonTrivialIdeals R) :
    (intersectionGraph R).edist u v ≤ 2 := by
  by_cases huv : u = v
  · subst huv
    simp
  · by_cases hadj : u.val ⊓ v.val = ⊥
    · obtain ⟨K, hK, hIK, hJK⟩ := h u.property v.property (Subtype.coe_ne_coe.mpr huv) hadj
      let w : nonTrivialIdeals R := ⟨K, hK⟩
      have huw : u ≠ w := by
        rintro rfl
        exact hJK (by rw [inf_comm]; exact hadj)
      have hwv : w ≠ v := by
        rintro rfl
        exact hIK hadj
      have hadj1 : (intersectionGraph R).Adj u w := ⟨huw, hIK⟩
      have hadj2 : (intersectionGraph R).Adj w v := ⟨hwv, by rw [inf_comm]; exact hJK⟩
      have hwalk := (SimpleGraph.Walk.cons hadj1
        (SimpleGraph.Walk.cons hadj2 SimpleGraph.Walk.nil)).edist_le
      simpa using hwalk
    · have hadj1 : (intersectionGraph R).Adj u v := ⟨huv, hadj⟩
      exact le_trans (SimpleGraph.edist_le hadj1.toWalk) one_le_two

/-- If every pair of distinct disjoint proper nonzero ideals of `R` has a common proper nonzero
ideal meeting both nontrivially and `Ideal.nonTrivialIdeals R` is nonempty, then
`Ideal.intersectionGraph R` is connected. -/
theorem intersectionGraph_connected_of_exists_common {R : Type*} [Semiring R]
    (hne : (nonTrivialIdeals R).Nonempty)
    (h : ∀ ⦃I J : Ideal R⦄, I ∈ nonTrivialIdeals R → J ∈ nonTrivialIdeals R →
      I ≠ J → I ⊓ J = ⊥ →
      ∃ K ∈ nonTrivialIdeals R, I ⊓ K ≠ ⊥ ∧ J ⊓ K ≠ ⊥) :
    (intersectionGraph R).Connected := by
  have : Nonempty (nonTrivialIdeals R) := hne.to_subtype
  refine ⟨fun u v ↦ SimpleGraph.reachable_of_edist_ne_top ?_⟩
  exact ne_top_of_le_ne_top (by simp) (intersectionGraph_edist_le_two_of_exists_common h u v)

private lemma exists_common_of_sup_eq_top_of_exists_lt {R : Type*} [CommRing R]
    {I J I' : Ideal R} (hJ : J ≠ ⊥) (hdisj : I ⊓ J = ⊥)
    (hI'0 : I' ≠ ⊥) (hI'I : I' < I) :
    ∃ K ∈ nonTrivialIdeals R, I ⊓ K ≠ ⊥ ∧ J ⊓ K ≠ ⊥ := by
  refine ⟨I' ⊔ J, ⟨fun hbot ↦ hI'0 (le_bot_iff.mp (le_sup_left.trans_eq hbot)),
    fun htop ↦ hI'I.ne (le_antisymm hI'I.le fun x hxI ↦ ?_)⟩,
    fun hbot ↦ hI'0 (le_bot_iff.mp (le_inf hI'I.le le_sup_left |>.trans_eq hbot)),
    by rw [inf_eq_left.mpr le_sup_right]; exact hJ⟩
  have hxtop : x ∈ I' ⊔ J := htop ▸ Submodule.mem_top
  obtain ⟨a, haI', b, hbJ, rfl⟩ := Submodule.mem_sup.mp hxtop
  have hbI : b ∈ I := by simpa using I.sub_mem hxI (hI'I.le haI')
  have hb0 : b = 0 := by rw [← Ideal.mem_bot, ← hdisj]; exact ⟨hbI, hbJ⟩
  simpa [hb0] using haI'

private lemma exists_common_of_infinite_nonTrivialIdeals {R : Type*} [CommRing R]
    (hinf : Infinite (nonTrivialIdeals R))
    {I J : Ideal R} (hI : I ∈ nonTrivialIdeals R) (hJ : J ∈ nonTrivialIdeals R)
    (_hIJ : I ≠ J) (hdisj : I ⊓ J = ⊥) :
    ∃ K ∈ nonTrivialIdeals R, I ⊓ K ≠ ⊥ ∧ J ⊓ K ≠ ⊥ := by
  by_cases hsup : I ⊔ J = ⊤
  · by_cases hminI : ∃ I' : Ideal R, I' ≠ ⊥ ∧ I' < I
    · obtain ⟨I', hI'0, hI'I⟩ := hminI
      exact exists_common_of_sup_eq_top_of_exists_lt hJ.1 hdisj hI'0 hI'I
    · by_cases hminJ : ∃ J' : Ideal R, J' ≠ ⊥ ∧ J' < J
      · obtain ⟨J', hJ'0, hJ'J⟩ := hminJ
        obtain ⟨K, hK, hJK, hIK⟩ :=
          exists_common_of_sup_eq_top_of_exists_lt hI.1
            (by rw [inf_comm]; exact hdisj) hJ'0 hJ'J
        exact ⟨K, hK, hIK, hJK⟩
      · push Not at hminI hminJ
        exfalso
        have hone : (1 : R) ∈ I ⊔ J := hsup ▸ Submodule.mem_top
        obtain ⟨e, heI, f, hfJ, hef⟩ := Submodule.mem_sup.mp hone
        have hsub : (nonTrivialIdeals R : Set (Ideal R)) ⊆ {I, J} := by
          intro M hM
          have hM_eq : M = (M ⊓ I) ⊔ (M ⊓ J) := by
            refine le_antisymm (fun x hxM ↦ ?_) (sup_le inf_le_left inf_le_left)
            have hx1 : x = x * e + x * f := by
              calc
                x = x * 1 := (mul_one x).symm
                _ = x * (e + f) := by rw [hef]
                _ = x * e + x * f := mul_add x e f
            rw [hx1]
            exact Submodule.add_mem _
              (Submodule.mem_sup_left ⟨M.mul_mem_right e hxM, I.mul_mem_left x heI⟩)
              (Submodule.mem_sup_right ⟨M.mul_mem_right f hxM, J.mul_mem_left x hfJ⟩)
          have hMI : M ⊓ I = ⊥ ∨ M ⊓ I = I := by
            by_cases hbot : M ⊓ I = ⊥
            · exact Or.inl hbot
            · exact Or.inr (eq_of_le_of_not_lt inf_le_right (hminI (M ⊓ I) hbot))
          have hMJ : M ⊓ J = ⊥ ∨ M ⊓ J = J := by
            by_cases hbot : M ⊓ J = ⊥
            · exact Or.inl hbot
            · exact Or.inr (eq_of_le_of_not_lt inf_le_right (hminJ (M ⊓ J) hbot))
          rcases hMI with hMI | hMI <;> rcases hMJ with hMJ | hMJ
          · exact absurd (by simpa [hMI, hMJ] using hM_eq) hM.1
          · exact Or.inr (by simpa [hMI, hMJ] using hM_eq)
          · exact Or.inl (by simpa [hMI, hMJ] using hM_eq)
          · exact absurd (by simpa [hMI, hMJ, hsup] using hM_eq) hM.2
        have hfin : (nonTrivialIdeals R : Set (Ideal R)).Finite :=
          (Set.toFinite ({I, J} : Set (Ideal R))).subset hsub
        exact (Set.infinite_coe_iff.mp hinf) hfin
  · refine ⟨I ⊔ J, ⟨fun hbot ↦ hI.1 (le_bot_iff.mp (le_sup_left.trans_eq hbot)), hsup⟩, ?_, ?_⟩
    · rw [inf_eq_left.mpr le_sup_left]
      exact hI.1
    · rw [inf_eq_left.mpr le_sup_right]
      exact hJ.1

/-- If a commutative ring `R` has infinitely many proper nonzero ideals, then every pair of
vertices in `Ideal.intersectionGraph R` has extended distance at most `2`. -/
theorem intersectionGraph_edist_le_two_of_infinite {R : Type*} [CommRing R]
    (hinf : Infinite (nonTrivialIdeals R)) :
    ∀ u v : nonTrivialIdeals R, (intersectionGraph R).edist u v ≤ 2 :=
  intersectionGraph_edist_le_two_of_exists_common (fun _ _ ↦
    exists_common_of_infinite_nonTrivialIdeals hinf)

/-- If a commutative ring `R` has infinitely many proper nonzero ideals, then
`Ideal.intersectionGraph R` is connected. -/
theorem intersectionGraph_connected_of_infinite {R : Type*} [CommRing R]
    (hinf : Infinite (nonTrivialIdeals R)) :
    (intersectionGraph R).Connected :=
  intersectionGraph_connected_of_exists_common
    (Set.Infinite.nonempty (Set.infinite_coe_iff.mp hinf))
    (fun _ _ ↦ exists_common_of_infinite_nonTrivialIdeals hinf)

private lemma pi_mem_nonTrivialIdeals_of_coords {ι : Type*} {R : ι → Type*}
    [∀ i, Semiring (R i)] {C : Π i, Ideal (R i)}
    {i₁ i₂ : ι} (hbot : C i₁ ≠ ⊥) (htop : C i₂ ≠ ⊤) :
    pi C ∈ nonTrivialIdeals (Π i, R i) :=
  ⟨fun h ↦ hbot (congrFun (pi_eq_bot_iff.mp h) i₁),
    fun h ↦ htop (congrFun (pi_eq_top_iff.mp h) i₂)⟩

private lemma exists_common_pi_of_witness {ι : Type*} {R : ι → Type*}
    [∀ i, Semiring (R i)] {A B C : Π i, Ideal (R i)}
    {i₁ i₂ : ι} (kA kB : ι) (hbot : C i₁ ≠ ⊥) (htop : C i₂ ≠ ⊤)
    (hA : A kA ⊓ C kA ≠ ⊥) (hB : B kB ⊓ C kB ≠ ⊥) :
    ∃ K ∈ nonTrivialIdeals (Π i, R i), pi A ⊓ K ≠ ⊥ ∧ pi B ⊓ K ≠ ⊥ :=
  ⟨pi C, pi_mem_nonTrivialIdeals_of_coords hbot htop,
    pi_inf_ne_bot_iff.mpr ⟨kA, hA⟩, pi_inf_ne_bot_iff.mpr ⟨kB, hB⟩⟩

private lemma exists_common_pi {ι : Type*} [Fintype ι] (R : ι → Type*)
    [∀ i, CommRing (R i)] [∀ i, Nontrivial (R i)]
    (hcard : 3 ≤ Fintype.card ι ∨
      (2 ≤ Fintype.card ι ∧ ∃ i, (nonTrivialIdeals (R i)).Nonempty))
    {I J : Ideal (Π i, R i)} (hI : I ∈ nonTrivialIdeals (Π i, R i))
    (hJ : J ∈ nonTrivialIdeals (Π i, R i)) (_hIJ : I ≠ J) (_hdisj : I ⊓ J = ⊥) :
    ∃ K ∈ nonTrivialIdeals (Π i, R i), I ⊓ K ≠ ⊥ ∧ J ⊓ K ≠ ⊥ := by
  classical
  have h2 : 2 ≤ Fintype.card ι := hcard.elim (fun h ↦ by omega) And.left
  let A : Π i, Ideal (R i) := piOrderIso I
  let B : Π i, Ideal (R i) := piOrderIso J
  have hIA : I = pi A := (piOrderIso.symm_apply_apply I).symm
  have hJB : J = pi B := (piOrderIso.symm_apply_apply J).symm
  rw [hIA] at hI ⊢
  rw [hJB] at hJ ⊢
  by_cases hboth : ∃ k, A k ≠ ⊥ ∧ B k ≠ ⊥
  · obtain ⟨k, hAk, hBk⟩ := hboth
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card ι) k
    exact exists_common_pi_of_witness (C := Function.update (fun _ ↦ ⊥) k ⊤) k k
      (i₁ := k) (i₂ := j) (by simp) (by simp [hj])
      (by simpa using hAk) (by simpa using hBk)
  · push Not at hboth
    obtain ⟨iA, hAiA⟩ : ∃ i, A i ≠ ⊥ := by
      rw [mem_nonTrivialIdeals_iff, ne_eq, pi_eq_bot_iff, funext_iff] at hI
      simpa using hI.1
    obtain ⟨iB, hBiB⟩ : ∃ i, B i ≠ ⊥ := by
      rw [mem_nonTrivialIdeals_iff, ne_eq, pi_eq_bot_iff, funext_iff] at hJ
      simpa using hJ.1
    have hBiA : B iA = ⊥ := hboth iA hAiA
    have hiAB : iA ≠ iB := by
      rintro rfl
      exact hBiB hBiA
    by_cases hAiA_top : A iA = ⊤
    · by_cases hBiB_top : B iB = ⊤
      · rcases hcard with h3 | ⟨_, i₀, M, hM⟩
        · have hsub : ({iA, iB} : Finset ι).card < (Finset.univ : Finset ι).card := by
            have hle : ({iA, iB} : Finset ι).card ≤ 2 := Finset.card_le_two
            rw [Finset.card_univ]
            omega
          obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          exact exists_common_pi_of_witness
            (C := fun i ↦ if i = iA ∨ i = iB then ⊤ else ⊥) iA iB
            (i₁ := iA) (i₂ := j) (by simp) (by simp [hj.1, hj.2])
            (by simp [hAiA]) (by simp [hBiB])
        · by_cases hi₀A : i₀ = iA
          · subst hi₀A
            exact exists_common_pi_of_witness (C := Function.update (fun _ ↦ ⊤) i₀ M) i₀ iB
              (i₁ := i₀) (i₂ := i₀) (by simp [hM.1]) (by simp [hM.2])
              (by simp [hAiA_top, hM.1]) (by simpa [hiAB.symm] using hBiB)
          · by_cases hi₀B : i₀ = iB
            · subst hi₀B
              exact exists_common_pi_of_witness (C := Function.update (fun _ ↦ ⊤) i₀ M) iA i₀
                (i₁ := i₀) (i₂ := i₀) (by simp [hM.1]) (by simp [hM.2])
                (by simpa [hiAB] using hAiA) (by simp [hBiB_top, hM.1])
            · exact exists_common_pi_of_witness
                (C := fun i ↦ if i = iA ∨ i = iB then ⊤ else ⊥) iA iB
                (i₁ := iA) (i₂ := i₀) (by simp) (by simp [hi₀A, hi₀B])
                (by simp [hAiA]) (by simp [hBiB])
      · exact exists_common_pi_of_witness (C := Function.update (fun _ ↦ ⊤) iB (B iB)) iA iB
          (i₁ := iB) (i₂ := iB) (by simp [hBiB]) (by simp [hBiB_top])
          (by simp [hiAB, hAiA]) (by simp [hBiB])
    · exact exists_common_pi_of_witness (C := Function.update (fun _ ↦ ⊤) iA (A iA)) iA iB
        (i₁ := iA) (i₂ := iA) (by simp [hAiA]) (by simp [hAiA_top])
        (by simp [hAiA]) (by simp [hiAB.symm, hBiB])

/-- For a finite family of nontrivial commutative rings `(R i)_{i ∈ ι}`, if either `3 ≤ |ι|` or
`2 ≤ |ι|` and at least one factor `R i` admits a proper nonzero ideal, then
`Ideal.intersectionGraph (Π i, R i)` is connected and every pair of vertices has extended
distance at most `2`. -/
theorem intersectionGraph_pi_connected_and_edist_le_two {ι : Type*} [Fintype ι]
    (R : ι → Type*) [∀ i, CommRing (R i)] [∀ i, Nontrivial (R i)]
    (hcard : 3 ≤ Fintype.card ι ∨
      (2 ≤ Fintype.card ι ∧ ∃ i, (nonTrivialIdeals (R i)).Nonempty)) :
    (intersectionGraph (Π i, R i)).Connected ∧
      ∀ u v : nonTrivialIdeals (Π i, R i), (intersectionGraph (Π i, R i)).edist u v ≤ 2 := by
  classical
  have h2 : 2 ≤ Fintype.card ι := hcard.elim (fun h ↦ by omega) And.left
  obtain ⟨i₁, i₂, hi₁₂⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  let K₀ : Π i, Ideal (R i) := fun i ↦ if i = i₁ then ⊤ else ⊥
  have hne : (nonTrivialIdeals (Π i, R i)).Nonempty :=
    ⟨pi K₀, pi_mem_nonTrivialIdeals_of_coords (i₁ := i₁) (i₂ := i₂)
      (by simp [K₀]) (by simp [K₀, hi₁₂.symm])⟩
  have hcommon : ∀ ⦃I J : Ideal (Π i, R i)⦄,
      I ∈ nonTrivialIdeals (Π i, R i) → J ∈ nonTrivialIdeals (Π i, R i) →
      I ≠ J → I ⊓ J = ⊥ →
      ∃ K ∈ nonTrivialIdeals (Π i, R i), I ⊓ K ≠ ⊥ ∧ J ⊓ K ≠ ⊥ :=
    fun _ _ ↦ exists_common_pi R hcard
  exact ⟨intersectionGraph_connected_of_exists_common hne hcommon,
    intersectionGraph_edist_le_two_of_exists_common hcommon⟩

/-- Over a commutative local principal ideal ring `R`, `Ideal.intersectionGraph R` is a complete
graph (`⊤`). -/
theorem intersectionGraph_eq_top_of_isLocalRing_of_isPrincipalIdealRing (R : Type*)
    [CommRing R] [IsLocalRing R] [IsPrincipalIdealRing R] :
    intersectionGraph R = ⊤ := by
  ext u v
  simp only [intersectionGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
  intro _
  exact IsLocalRing.inf_ne_bot_of_isPrincipalIdealRing u.property.1 v.property.1

/-- Over a commutative local principal ideal ring `R`, every pair of vertices in
`Ideal.intersectionGraph R` has extended distance at most `1`. -/
theorem intersectionGraph_edist_le_one_of_isLocalRing_of_isPrincipalIdealRing (R : Type*)
    [CommRing R] [IsLocalRing R] [IsPrincipalIdealRing R] (u v : nonTrivialIdeals R) :
    (intersectionGraph R).edist u v ≤ 1 := by
  rw [intersectionGraph_eq_top_of_isLocalRing_of_isPrincipalIdealRing R]
  by_cases huv : u = v
  · subst huv
    simp
  · have hadj : (⊤ : SimpleGraph (nonTrivialIdeals R)).Adj u v := huv
    exact le_trans (SimpleGraph.edist_le hadj.toWalk) (by simp)

/-- Over a commutative local principal ideal ring `R` that is not a field,
`Ideal.intersectionGraph R` is connected. -/
theorem intersectionGraph_connected_of_isLocalRing_of_isPrincipalIdealRing (R : Type*)
    [CommRing R] [IsLocalRing R] [IsPrincipalIdealRing R] (hR : ¬ IsField R) :
    (intersectionGraph R).Connected := by
  rw [intersectionGraph_eq_top_of_isLocalRing_of_isPrincipalIdealRing R]
  have : Nonempty (nonTrivialIdeals R) :=
    ⟨⟨IsLocalRing.maximalIdeal R, IsLocalRing.maximalIdeal_mem_nonTrivialIdeals hR⟩⟩
  exact SimpleGraph.connected_top

/-- Sharpness witness for `Ideal.intersectionGraph_pi_connected_and_edist_le_two`: over any
field `F`, the product `Fin 2 → F` has two disjoint proper nonzero ideals `(⊤, ⊥)` and
`(⊥, ⊤)` and is therefore disconnected. -/
theorem not_connected_intersectionGraph_fin_two_field (F : Type*) [Field F] :
    ¬ (intersectionGraph (Fin 2 → F)).Connected := by
  intro hconn
  let A : Fin 2 → Ideal F := fun i ↦ if i = 0 then ⊤ else ⊥
  let B : Fin 2 → Ideal F := fun i ↦ if i = 1 then ⊤ else ⊥
  have hA : pi A ∈ nonTrivialIdeals (Fin 2 → F) :=
    pi_mem_nonTrivialIdeals_of_coords (i₁ := 0) (i₂ := 1) (by simp [A]) (by simp [A])
  have hB : pi B ∈ nonTrivialIdeals (Fin 2 → F) :=
    pi_mem_nonTrivialIdeals_of_coords (i₁ := 1) (i₂ := 0) (by simp [B]) (by simp [B])
  have hne : (⟨pi A, hA⟩ : nonTrivialIdeals (Fin 2 → F)) ≠ ⟨pi B, hB⟩ := by
    intro heq
    have hpi : pi A = pi B := congrArg Subtype.val heq
    rw [pi_inj] at hpi
    have h0 : A 0 = B 0 := congrFun hpi 0
    simp [A, B] at h0
  have hex : ∃ z, (intersectionGraph (Fin 2 → F)).Adj ⟨pi A, hA⟩ z := by
    obtain ⟨w⟩ := hconn ⟨pi A, hA⟩ ⟨pi B, hB⟩
    generalize hA_eq : (⟨pi A, hA⟩ : nonTrivialIdeals (Fin 2 → F)) = u at w
    cases w with
    | nil => exact absurd hA_eq hne
    | @cons _ z _ hadj _ => exact ⟨z, hA_eq ▸ hadj⟩
  obtain ⟨z, hadj⟩ := hex
  have hC : ∃ C : Fin 2 → Ideal F, z.val = pi C :=
    ⟨piOrderIso z.val, (piOrderIso.symm_apply_apply z.val).symm⟩
  obtain ⟨C, hCz⟩ := hC
  have hadj' : pi A ≠ pi C ∧ pi A ⊓ pi C ≠ ⊥ := by
    simpa [intersectionGraph_adj, hCz, Subtype.ext_iff] using hadj
  rw [ne_eq, pi_inj, pi_inf_ne_bot_iff] at hadj'
  obtain ⟨i, hi⟩ := hadj'.2
  have hi0 : i = 0 := by
    fin_cases i
    · rfl
    · simp [A] at hi
  subst hi0
  have hC0_ne : C 0 ≠ ⊥ := by
    simpa [A] using hi
  have hC0 : C 0 = ⊤ := (Ideal.eq_bot_or_top (C 0)).resolve_left hC0_ne
  have hC1_ne : C 1 ≠ ⊤ := by
    intro hC1
    apply z.property.2
    rw [hCz, pi_eq_top_iff]
    funext k
    fin_cases k
    · exact hC0
    · exact hC1
  have hC1 : C 1 = ⊥ := (Ideal.eq_bot_or_top (C 1)).resolve_right hC1_ne
  apply hadj'.1
  funext k
  fin_cases k
  · simp [A, hC0]
  · simp [A, hC1]

/-- Positive benchmark for `Ideal.intersectionGraph_pi_connected_and_edist_le_two`: over any
field `F`, the triple product `Fin 3 → F` has connected intersection graph. -/
theorem connected_intersectionGraph_fin_three_field (F : Type*) [Field F] :
    (intersectionGraph (Fin 3 → F)).Connected :=
  (intersectionGraph_pi_connected_and_edist_le_two (fun _ : Fin 3 ↦ F)
    (Or.inl (by simp))).1

/-- Positive benchmark: the local principal ideal ring `ZMod 4` has connected intersection
graph (`Ideal.intersectionGraph_connected_of_isLocalRing_of_isPrincipalIdealRing`). -/
theorem connected_intersectionGraph_zmod_four :
    (intersectionGraph (ZMod 4)).Connected := by
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  have hloc : IsLocalRing (ZMod 4) := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
    fin_cases a
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr ⟨⟨3, 3, rfl, rfl⟩, rfl⟩
    · exact Or.inl ⟨⟨3, 3, rfl, rfl⟩, rfl⟩
  have hpir : IsPrincipalIdealRing (ZMod 4) :=
    IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod 4)) ZMod.intCast_surjective
  have hnotfield : ¬ IsField (ZMod 4) := by
    intro hF
    obtain ⟨x, hx⟩ := hF.mul_inv_cancel (show (2 : ZMod 4) ≠ 0 by decide)
    revert hx
    fin_cases x <;> decide
  exact intersectionGraph_connected_of_isLocalRing_of_isPrincipalIdealRing (ZMod 4) hnotfield

end DiameterAndConnectedness

end Ideal
