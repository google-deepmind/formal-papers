/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism
public import PaperLib.RingTheory.TwoSidedIdeal.Mul
public import TauCeti.RingTheory.Idempotents.Corner.Basic

import Mathlib.RingTheory.TwoSidedIdeal.BigOperators

/-!
# Rings with Commuting Ideals, Noncommutative CRT Equivalences, and Comaximal Ideal Products

This module develops the theory of **rings with commuting ideals** (CI-rings), proves the four-way
TFAE characterization of the noncommutative Chinese Remainder Theorem, and establishes finite
comaximal product-equals-intersection laws and quotient-by-product ring isomorphisms in CI-rings,
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Ring.IsCommutingIdealRing`: typeclass for (possibly non-unital, possibly non-associative) rings
  whose two-sided ideals commute under ideal multiplication (`I * J = J * I`).
* `TwoSidedIdeal.quotientFinProdRingEquivPi`, `TwoSidedIdeal.quotientNoncommProdRingEquivPi`:
  quotient-by-product Chinese Remainder Theorem ring isomorphisms over finite CI-ring ideal
  families.

## Main results

* `Ring.isCommutingIdealRing_def`, `Ring.isCommutingIdealRing_iff`,
  `Ring.instIsCommutingIdealRingOfCommRing`, `Ring.instIsCommutingIdealRingOfIsSimpleRing`,
  `Ring.instIsCommutingIdealRingMulOpposite`, `Ring.isCommutingIdealRing_mulOpposite_iff`,
  `Ring.isCommutingIdealRing_of_surjective`, `Ring.isCommutingIdealRing_iff_of_ringEquiv`,
  `TwoSidedIdeal.mul_comm_of_isCommutingIdealRing`, `TwoSidedIdeal.commute_of_isCommutingIdealRing`,
  `TwoSidedIdeal.pairwise_commute_of_isCommutingIdealRing`,
  `TwoSidedIdeal.Quotient.instIsCommutingIdealRing`:
  characterizations, fundamental instances, opposite invariance, and homomorphic invariance for
  CI-rings.
* `Prod.instIsCommutingIdealRing`, `Prod.isCommutingIdealRing_iff`,
  `Pi.instIsCommutingIdealRing`, `Pi.isCommutingIdealRing_iff`,
  `Matrix.instIsCommutingIdealRing`, `Matrix.isCommutingIdealRing_iff`,
  `IsIdempotentElem.Corner.instIsCommutingIdealRing`:
  permanence of CI-rings under finite direct products, matrix rings, and idempotent corners.
* `TwoSidedIdeal.crt_tfae`: four-way TFAE characterization of the noncommutative Chinese Remainder
  Theorem over arbitrary unital rings.
* `TwoSidedIdeal.listProd_eq_foldr_inf_of_pairwise_sup_eq_top`,
  `TwoSidedIdeal.listMapProd_eq_iInf_of_pairwise_sup_eq_top`,
  `TwoSidedIdeal.finProd_eq_iInf_of_pairwise_sup_eq_top`,
  `TwoSidedIdeal.noncommProd_eq_iInf_of_pairwise_sup_eq_top_of_commute`,
  `TwoSidedIdeal.noncommProd_eq_iInf_of_pairwise_sup_eq_top`,
  `TwoSidedIdeal.quotientFinProdRingEquivPi_mk`,
  `TwoSidedIdeal.quotientFinProdRingEquivPi_mk_apply`,
  `TwoSidedIdeal.quotientNoncommProdRingEquivPi_mk`,
  `TwoSidedIdeal.quotientNoncommProdRingEquivPi_mk_apply`:
  finite comaximal ideal product equals intersection and evaluation laws in CI-rings.
* `Ring.isCommutingIdealRing_matrix_fin_two_int`, `Ring.exists_mul_ne_comm_matrix_fin_two_int`,
  `Ring.not_isCommutingIdealRing_upperTriangularTwoInt`: concrete witnesses separating CI-rings
  strictly between commutative rings and general noncommutative rings.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics 131,
  Springer, New York, 2001, doi:10.1007/978-1-4419-8616-0.
* N. Jacobson, *Basic Algebra. II*, 2nd ed., W. H. Freeman and Company, New York, 1989.
* N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, ISBN 3-540-64243-9.
* Marat Nasrutdinov, Serge Tronin, *RSA cryptosystem for rings with commuting ideals*,
  arXiv:2206.14775 (2022) (source licensed under CC BY 4.0).

## Tags

commuting ideals, CI-ring, two-sided ideal, Chinese remainder theorem, idempotent corner
-/

public section

/-! ### 1. Rings with commuting ideals (CI-rings) -/

namespace Ring

/-- A (possibly non-unital, possibly non-associative) ring `R` is a **ring with commuting ideals**
(CI-ring) if multiplication of two-sided ideals in `R` is commutative: `I * J = J * I` for all
`I, J : TwoSidedIdeal R`. -/
class IsCommutingIdealRing (R : Type*) [NonUnitalNonAssocRing R] : Prop where
  /-- Two-sided ideal multiplication in `R` is commutative. -/
  mul_comm (I J : TwoSidedIdeal R) : I * J = J * I

/-- Definitional unfolding of `Ring.IsCommutingIdealRing`. -/
theorem isCommutingIdealRing_def {R : Type*} [NonUnitalNonAssocRing R] :
    IsCommutingIdealRing R ↔ ∀ I J : TwoSidedIdeal R, I * J = J * I :=
  ⟨fun h ↦ h.mul_comm, fun h ↦ ⟨h⟩⟩

/-- Characterization of `Ring.IsCommutingIdealRing R` by pairwise commutativity of two-sided ideal
multiplication. -/
@[simp, grind =]
theorem isCommutingIdealRing_iff {R : Type*} [NonUnitalNonAssocRing R] :
    IsCommutingIdealRing R ↔ ∀ I J : TwoSidedIdeal R, I * J = J * I :=
  isCommutingIdealRing_def

/-- Every commutative unital ring is a ring with commuting ideals. -/
instance instIsCommutingIdealRingOfCommRing {R : Type*} [CommRing R] :
    IsCommutingIdealRing R where
  mul_comm := TwoSidedIdeal.mul_comm

/-- Every simple (possibly non-unital, possibly non-associative) ring is a ring with commuting
ideals (its only two-sided ideals are `⊥` and `⊤`). -/
instance instIsCommutingIdealRingOfIsSimpleRing {R : Type*} [NonUnitalNonAssocRing R]
    [IsSimpleRing R] : IsCommutingIdealRing R where
  mul_comm I J := by
    rcases eq_bot_or_eq_top I with rfl | rfl
    · simp
    · rcases eq_bot_or_eq_top J with rfl | rfl
      · simp
      · rfl

/-- The opposite ring `Rᵐᵒᵖ` of a (possibly non-unital, possibly non-associative) CI-ring `R` is
a CI-ring. -/
instance instIsCommutingIdealRingMulOpposite {R : Type*} [NonUnitalNonAssocRing R]
    [IsCommutingIdealRing R] : IsCommutingIdealRing Rᵐᵒᵖ where
  mul_comm I J := by
    apply TwoSidedIdeal.opOrderIso.symm.injective
    change (I * J).unop = (J * I).unop
    rw [TwoSidedIdeal.unop_mul, TwoSidedIdeal.unop_mul, IsCommutingIdealRing.mul_comm]

/-- A (possibly non-unital, possibly non-associative) ring `R` is a CI-ring if and only if its
opposite ring `Rᵐᵒᵖ` is a CI-ring. -/
theorem isCommutingIdealRing_mulOpposite_iff {R : Type*} [NonUnitalNonAssocRing R] :
    IsCommutingIdealRing Rᵐᵒᵖ ↔ IsCommutingIdealRing R := by
  refine ⟨fun h ↦ ⟨fun I J ↦ ?_⟩, fun _ ↦ instIsCommutingIdealRingMulOpposite⟩
  apply TwoSidedIdeal.opOrderIso.injective
  change (I * J).op = (J * I).op
  rw [TwoSidedIdeal.op_mul, TwoSidedIdeal.op_mul, h.mul_comm]

/-- The CI-ring property passes to surjective homomorphic images of associative (possibly
non-unital) rings. -/
theorem isCommutingIdealRing_of_surjective {R S F : Type*} [NonUnitalRing R] [NonUnitalRing S]
    [FunLike F R S] [NonUnitalRingHomClass F R S] (f : F) (hf : Function.Surjective f)
    [IsCommutingIdealRing R] : IsCommutingIdealRing S where
  mul_comm I J := by
    rw [← TwoSidedIdeal.map_comap_of_surjective f hf I,
      ← TwoSidedIdeal.map_comap_of_surjective f hf J,
      ← TwoSidedIdeal.map_mul_of_surjective f hf,
      ← TwoSidedIdeal.map_mul_of_surjective f hf,
      IsCommutingIdealRing.mul_comm (I.comap f) (J.comap f)]

/-- Being a CI-ring is invariant under ring isomorphisms between associative (possibly non-unital)
rings. -/
theorem isCommutingIdealRing_iff_of_ringEquiv {R S : Type*} [NonUnitalRing R] [NonUnitalRing S]
    (e : R ≃+* S) : IsCommutingIdealRing R ↔ IsCommutingIdealRing S :=
  ⟨fun _ ↦ isCommutingIdealRing_of_surjective e e.surjective,
    fun _ ↦ isCommutingIdealRing_of_surjective e.symm e.symm.surjective⟩

end Ring

namespace TwoSidedIdeal

/-- In a ring with commuting ideals, any two two-sided ideals commute under multiplication. -/
theorem mul_comm_of_isCommutingIdealRing {R : Type*} [NonUnitalNonAssocRing R]
    [Ring.IsCommutingIdealRing R] (I J : TwoSidedIdeal R) : I * J = J * I :=
  Ring.IsCommutingIdealRing.mul_comm I J

/-- In a ring with commuting ideals, any two two-sided ideals satisfy `Commute I J`. -/
theorem commute_of_isCommutingIdealRing {R : Type*} [NonUnitalNonAssocRing R]
    [Ring.IsCommutingIdealRing R] (I J : TwoSidedIdeal R) : Commute I J :=
  mul_comm_of_isCommutingIdealRing I J

/-- In a ring with commuting ideals, any family of two-sided ideals commutes pairwise on any
set. -/
theorem pairwise_commute_of_isCommutingIdealRing {R ι : Type*} [NonUnitalNonAssocRing R]
    [Ring.IsCommutingIdealRing R] (s : Set ι) (A : ι → TwoSidedIdeal R) :
    s.Pairwise (Function.onFun Commute A) :=
  fun _ _ _ _ _ ↦ commute_of_isCommutingIdealRing _ _

/-- Every quotient ring `R ⧸ I` of an associative (possibly non-unital) CI-ring is a CI-ring. -/
instance Quotient.instIsCommutingIdealRing {R : Type*} [NonUnitalRing R]
    [Ring.IsCommutingIdealRing R] (I : TwoSidedIdeal R) : Ring.IsCommutingIdealRing (R ⧸ I) :=
  Ring.isCommutingIdealRing_of_surjective (Quotient.mk I) (Quotient.mk_surjective I)

end TwoSidedIdeal

/-! ### 2. Closure properties: products, matrices, and idempotent corners -/

namespace Pi

private lemma mem_twoSidedIdeal_iff_forall_eval {ι : Type*} [Finite ι] {R : ι → Type*}
    [∀ i, Ring (R i)] (I : TwoSidedIdeal (∀ i, R i)) (x : ∀ i, R i) :
    x ∈ I ↔ ∀ i, x i ∈ I.map (Pi.evalRingHom R i) := by
  classical
  cases nonempty_fintype ι
  refine ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
  · exact (TwoSidedIdeal.mem_map_iff_of_surjective
      (f := Pi.evalRingHom R i) (Function.surjective_eval i)).mpr ⟨x, hx, rfl⟩
  · have hsum : x = ∑ i : ι, Pi.single i (1 : R i) * x := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [hsum]
    refine TwoSidedIdeal.finsetSum_mem I Finset.univ _ fun i _hi ↦ ?_
    obtain ⟨y, hy, hyi⟩ := (TwoSidedIdeal.mem_map_iff_of_surjective
      (f := Pi.evalRingHom R i) (Function.surjective_eval i)).mp (hx i)
    have heq : Pi.single i (1 : R i) * x = Pi.single i (1 : R i) * y := by
      rw [← Pi.single_mul_left (1 : R i) (f := x), ← Pi.single_mul_left (1 : R i) (f := y),
        one_mul, one_mul, ← Pi.evalRingHom_apply R i y, hyi]
    rw [heq]
    exact I.mul_mem_left (Pi.single i 1) y hy

/-- Any finite direct product of unital CI-rings is a CI-ring. -/
instance instIsCommutingIdealRing {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, Ring (R i)]
    [∀ i, Ring.IsCommutingIdealRing (R i)] : Ring.IsCommutingIdealRing (∀ i, R i) where
  mul_comm I J := by
    ext x
    rw [mem_twoSidedIdeal_iff_forall_eval (I * J), mem_twoSidedIdeal_iff_forall_eval (J * I)]
    refine forall_congr' fun i ↦ ?_
    rw [TwoSidedIdeal.map_mul_of_surjective (Pi.evalRingHom R i) (Function.surjective_eval i),
      TwoSidedIdeal.map_mul_of_surjective (Pi.evalRingHom R i) (Function.surjective_eval i),
      TwoSidedIdeal.mul_comm_of_isCommutingIdealRing]

/-- A finite direct product `∀ i, R i` of unital rings is a CI-ring if and only if every factor
`R i` is a CI-ring. -/
theorem isCommutingIdealRing_iff {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, Ring (R i)] :
    Ring.IsCommutingIdealRing (∀ i, R i) ↔ ∀ i, Ring.IsCommutingIdealRing (R i) :=
  ⟨fun _ i ↦ Ring.isCommutingIdealRing_of_surjective (Pi.evalRingHom R i)
      (Function.surjective_eval i),
    fun _ ↦ instIsCommutingIdealRing⟩

end Pi

namespace Prod

private lemma mem_twoSidedIdeal_iff_fst_snd {R S : Type*} [Ring R] [Ring S]
    (I : TwoSidedIdeal (R × S)) (x : R × S) :
    x ∈ I ↔ x.1 ∈ I.map (RingHom.fst R S) ∧ x.2 ∈ I.map (RingHom.snd R S) := by
  refine ⟨fun hx ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · exact (TwoSidedIdeal.mem_map_iff_of_surjective
      (f := RingHom.fst R S) Prod.fst_surjective).mpr ⟨x, hx, rfl⟩
  · exact (TwoSidedIdeal.mem_map_iff_of_surjective
      (f := RingHom.snd R S) Prod.snd_surjective).mpr ⟨x, hx, rfl⟩
  · obtain ⟨y, hy, hy1⟩ :=
      (TwoSidedIdeal.mem_map_iff_of_surjective
        (f := RingHom.fst R S) Prod.fst_surjective).mp h1
    obtain ⟨z, hz, hz2⟩ :=
      (TwoSidedIdeal.mem_map_iff_of_surjective
        (f := RingHom.snd R S) Prod.snd_surjective).mp h2
    have hdecomp : x = ((1 : R), (0 : S)) * y + ((0 : R), (1 : S)) * z := by
      ext
      · simpa using hy1.symm
      · simpa using hz2.symm
    rw [hdecomp]
    exact I.add_mem (I.mul_mem_left (1, 0) y hy) (I.mul_mem_left (0, 1) z hz)

/-- The direct product `R × S` of two unital CI-rings is a CI-ring. -/
instance instIsCommutingIdealRing {R S : Type*} [Ring R] [Ring S]
    [Ring.IsCommutingIdealRing R] [Ring.IsCommutingIdealRing S] :
    Ring.IsCommutingIdealRing (R × S) where
  mul_comm I J := by
    ext x
    rw [mem_twoSidedIdeal_iff_fst_snd (I * J), mem_twoSidedIdeal_iff_fst_snd (J * I),
      TwoSidedIdeal.map_mul_of_surjective (RingHom.fst R S) Prod.fst_surjective,
      TwoSidedIdeal.map_mul_of_surjective (RingHom.fst R S) Prod.fst_surjective,
      TwoSidedIdeal.map_mul_of_surjective (RingHom.snd R S) Prod.snd_surjective,
      TwoSidedIdeal.map_mul_of_surjective (RingHom.snd R S) Prod.snd_surjective,
      TwoSidedIdeal.mul_comm_of_isCommutingIdealRing (I.map (RingHom.fst R S)),
      TwoSidedIdeal.mul_comm_of_isCommutingIdealRing (I.map (RingHom.snd R S))]

/-- The direct product `R × S` of two unital rings is a CI-ring if and only if both `R` and `S`
are CI-rings. -/
theorem isCommutingIdealRing_iff {R S : Type*} [Ring R] [Ring S] :
    Ring.IsCommutingIdealRing (R × S) ↔
      Ring.IsCommutingIdealRing R ∧ Ring.IsCommutingIdealRing S :=
  ⟨fun _ ↦ ⟨Ring.isCommutingIdealRing_of_surjective (RingHom.fst R S) Prod.fst_surjective,
      Ring.isCommutingIdealRing_of_surjective (RingHom.snd R S) Prod.snd_surjective⟩,
    fun ⟨_, _⟩ ↦ instIsCommutingIdealRing⟩

end Prod

namespace Matrix

/-- For any finite index type `n` (possibly empty), the matrix ring `Matrix n n R` over a unital
CI-ring `R` is a CI-ring. -/
instance instIsCommutingIdealRing {R : Type*} [Ring R] [Ring.IsCommutingIdealRing R]
    (n : Type*) [Fintype n] : Ring.IsCommutingIdealRing (Matrix n n R) where
  mul_comm I J := by
    classical
    rcases isEmpty_or_nonempty n with hEmpty | hNonempty
    · ext M
      have hM : M = 0 := Subsingleton.elim M 0
      rw [hM]
      exact ⟨fun _ ↦ (J * I).zero_mem, fun _ ↦ (I * J).zero_mem⟩
    · obtain ⟨I₀, rfl⟩ := (TwoSidedIdeal.orderIsoMatrix (R := R) (n := n)).surjective I
      obtain ⟨J₀, rfl⟩ := (TwoSidedIdeal.orderIsoMatrix (R := R) (n := n)).surjective J
      change I₀.matrix n * J₀.matrix n = J₀.matrix n * I₀.matrix n
      rw [← TwoSidedIdeal.matrix_mul n I₀ J₀, ← TwoSidedIdeal.matrix_mul n J₀ I₀,
        TwoSidedIdeal.mul_comm_of_isCommutingIdealRing I₀ J₀]

/-- For a nonempty finite index type `n`, the matrix ring `Matrix n n R` over a unital ring `R`
is a CI-ring if and only if `R` is a CI-ring. -/
theorem isCommutingIdealRing_iff {R : Type*} [Ring R] (n : Type*) [Fintype n] [Nonempty n] :
    Ring.IsCommutingIdealRing (Matrix n n R) ↔ Ring.IsCommutingIdealRing R := by
  classical
  refine ⟨fun h ↦ ⟨fun I J ↦ ?_⟩, fun _ ↦ instIsCommutingIdealRing n⟩
  apply (TwoSidedIdeal.orderIsoMatrix (R := R) (n := n)).injective
  change (I * J).matrix n = (J * I).matrix n
  rw [TwoSidedIdeal.matrix_mul, TwoSidedIdeal.matrix_mul, h.mul_comm]

end Matrix

namespace IsIdempotentElem.Corner

private lemma compress_neg {R : Type*} [NonUnitalRing R] {e : R} (he : IsIdempotentElem e)
    (x : R) : he.compress (-x) = -he.compress x :=
  Subtype.ext <| by simp [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_neg]

private lemma compress_mul_corner_mul {R : Type*} [Ring R] {e : R} (he : IsIdempotentElem e)
    (r : R) (a : he.Corner) (s : R) :
    he.compress (r * a.val * s) = he.compress r * a * he.compress s := by
  apply Subtype.ext
  simp only [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_mul]
  calc
    e * (r * a.val * s) * e = e * r * (e * a.val * e) * s * e := by
      rw [he.mul_corner_val a, he.corner_val_mul a]
      simp only [mul_assoc]
    _ = (e * r * e) * a.val * (e * s * e) := by
      simp only [mul_assoc]

private lemma compress_mul_mul_mem_of_mem_span {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) (A : TwoSidedIdeal he.Corner) {x : R}
    (hx : x ∈ TwoSidedIdeal.span ((fun a : he.Corner ↦ a.val) '' (A : Set he.Corner))) :
    ∀ r s : R, he.compress (r * x * s) ∈ A := by
  induction hx using TwoSidedIdeal.span_induction with
  | mem w hw =>
    rintro r s
    obtain ⟨a, ha, rfl⟩ := hw
    rw [compress_mul_corner_mul he r a s]
    exact A.mul_mem_right _ (he.compress s) (A.mul_mem_left (he.compress r) a ha)
  | zero =>
    intro r s
    rw [mul_zero, zero_mul, he.compress_zero]
    exact A.zero_mem
  | add u v _hu _hv ihu ihv =>
    intro r s
    rw [mul_add, add_mul, he.compress_add]
    exact A.add_mem (ihu r s) (ihv r s)
  | neg u _hu ihu =>
    intro r s
    rw [mul_neg, neg_mul, compress_neg he]
    exact A.neg_mem (ihu r s)
  | left_absorb u v _hv ihv =>
    intro r s
    simpa only [mul_assoc] using ihv (r * u) s
  | right_absorb u v _hv ihv =>
    intro r s
    simpa only [mul_assoc] using ihv r (u * s)

private lemma compress_mem_of_mem_span {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) (A : TwoSidedIdeal he.Corner) {x : R}
    (hx : x ∈ TwoSidedIdeal.span ((fun a : he.Corner ↦ a.val) '' (A : Set he.Corner))) :
    he.compress x ∈ A := by
  simpa only [one_mul, mul_one] using compress_mul_mul_mem_of_mem_span he A hx 1 1

private lemma compress_mul_mul_mem_mul_of_mem_span {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) (A B : TwoSidedIdeal he.Corner) {y : R}
    (hy : y ∈ TwoSidedIdeal.span ((fun b : he.Corner ↦ b.val) '' (B : Set he.Corner))) :
    ∀ (r : R) {a' : R},
      a' ∈ TwoSidedIdeal.span ((fun a : he.Corner ↦ a.val) '' (A : Set he.Corner)) →
      he.compress (r * y * a') ∈ B * A := by
  induction hy using TwoSidedIdeal.span_induction with
  | mem w hw =>
    intro r a' ha'
    obtain ⟨b, hb, rfl⟩ := hw
    rw [compress_mul_corner_mul he r b a']
    exact TwoSidedIdeal.mul_mem_mul (B.mul_mem_left (he.compress r) b hb)
      (compress_mem_of_mem_span he A ha')
  | zero =>
    intro r a' _ha'
    rw [mul_zero, zero_mul, he.compress_zero]
    exact (B * A).zero_mem
  | add u v _hu _hv ihu ihv =>
    intro r a' ha'
    rw [mul_add, add_mul, he.compress_add]
    exact (B * A).add_mem (ihu r ha') (ihv r ha')
  | neg u _hu ihu =>
    intro r a' ha'
    rw [mul_neg, neg_mul, compress_neg he]
    exact (B * A).neg_mem (ihu r ha')
  | left_absorb u v _hv ihv =>
    intro r a' ha'
    simpa only [mul_assoc] using ihv (r * u) ha'
  | right_absorb u v _hv ihv =>
    intro r a' ha'
    simpa only [mul_assoc] using ihv r
      ((TwoSidedIdeal.span ((fun a : he.Corner ↦ a.val) '' (A : Set he.Corner))).mul_mem_left
        u a' ha')

private lemma mul_le_mul_comm_corner {R : Type*} [Ring R] [Ring.IsCommutingIdealRing R] {e : R}
    (he : IsIdempotentElem e) (A B : TwoSidedIdeal he.Corner) : A * B ≤ B * A := by
  let A' : TwoSidedIdeal R :=
    TwoSidedIdeal.span ((fun a : he.Corner ↦ a.val) '' (A : Set he.Corner))
  let B' : TwoSidedIdeal R :=
    TwoSidedIdeal.span ((fun b : he.Corner ↦ b.val) '' (B : Set he.Corner))
  have hcompress : ∀ z ∈ B' * A', he.compress z ∈ B * A := by
    intro z hz
    refine TwoSidedIdeal.mul_induction_on hz (fun b' hb' a' ha' ↦ ?_) ?_ ?_ ?_
    · simpa only [one_mul] using compress_mul_mul_mem_mul_of_mem_span he A B hb' 1 ha'
    · rw [he.compress_zero]; exact (B * A).zero_mem
    · intro u v hu hv; rw [he.compress_add]; exact (B * A).add_mem hu hv
    · intro u hu; rw [compress_neg he]; exact (B * A).neg_mem hu
  refine TwoSidedIdeal.mul_le.mpr fun a ha b hb ↦ ?_
  have hab' : (a * b).val ∈ B' * A' := by
    rw [← TwoSidedIdeal.mul_comm_of_isCommutingIdealRing A' B', IsIdempotentElem.Corner.val_mul]
    exact TwoSidedIdeal.mul_mem_mul (TwoSidedIdeal.subset_span ⟨a, ha, rfl⟩)
      (TwoSidedIdeal.subset_span ⟨b, hb, rfl⟩)
  simpa only [he.compress_val] using hcompress (a * b).val hab'

/-- Every idempotent corner `eRe` (`he.Corner`) of a unital CI-ring `R` is a CI-ring. -/
instance instIsCommutingIdealRing {R : Type*} [Ring R] [Ring.IsCommutingIdealRing R] {e : R}
    (he : IsIdempotentElem e) : Ring.IsCommutingIdealRing he.Corner where
  mul_comm A B := le_antisymm (mul_le_mul_comm_corner he A B) (mul_le_mul_comm_corner he B A)

end IsIdempotentElem.Corner

/-! ### 3. Noncommutative CRT TFAE and comaximal ideal products in CI-rings -/

namespace TwoSidedIdeal

section NoncommutativeCRTTFAE

variable {R : Type*} [Ring R]

/-- **Four-way TFAE characterization of the noncommutative Chinese Remainder Theorem**: for any
finite family `A : ι → TwoSidedIdeal R` of two-sided ideals in a unital associative ring `R`,
bijectivity of `quotientToPi A`, surjectivity of `piQuotientMk A`, simultaneous solvability of
congruences `r - x i ∈ A i`, and pairwise comaximality `Pairwise (fun i j ↦ A i ⊔ A j = ⊤)` are
all equivalent. -/
theorem crt_tfae {ι : Type*} [Finite ι] (A : ι → TwoSidedIdeal R) :
    List.TFAE
      [ Function.Bijective (quotientToPi A)
      , Function.Surjective (piQuotientMk A)
      , ∀ x : ι → R, ∃ r : R, ∀ i, r - x i ∈ A i
      , Pairwise fun i j ↦ A i ⊔ A j = ⊤ ] := by
  tfae_have 1 → 2 := fun h y ↦ by
    obtain ⟨z, rfl⟩ := h.2 y
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective (⨅ i, A i) z
    exact ⟨x, (piQuotientMk_def A x).trans (quotientToPi_mk A x).symm⟩
  tfae_have 2 → 3 := fun h x ↦ by
    obtain ⟨r, hr⟩ := h (fun i ↦ Quotient.mk (A i) (x i))
    refine ⟨r, fun i ↦ ?_⟩
    have hri : Quotient.mk (A i) r = Quotient.mk (A i) (x i) := by
      simpa only [piQuotientMk_apply] using congr_fun hr i
    exact Quotient.eq.mp hri
  tfae_have 3 → 4 := fun h i j hij ↦ by
    classical
    obtain ⟨r, hr⟩ := h (fun k ↦ if k = i then (1 : R) else 0)
    have hri : r - 1 ∈ A i := by simpa only [↓reduceIte] using hr i
    have hrj : r ∈ A j := by simpa only [hij.symm, ↓reduceIte, sub_zero] using hr j
    rw [← one_mem_iff, mem_sup]
    refine ⟨1 - r, ?_, r, hrj, sub_add_cancel 1 r⟩
    rw [← neg_sub r 1]
    exact (A i).neg_mem hri
  tfae_have 4 → 1 := fun h ↦ quotientToPi_bijective A h
  tfae_finish

end NoncommutativeCRTTFAE

section ComaximalProductsAux

variable {R : Type*} [Ring R]

private lemma sup_foldr_inf_eq_top {I : TwoSidedIdeal R} :
    ∀ {l : List (TwoSidedIdeal R)}, (∀ J ∈ l, I ⊔ J = ⊤) → I ⊔ l.foldr (· ⊓ ·) ⊤ = ⊤
  | [], _ => by simp
  | J :: l, h => by
    simp only [List.foldr_cons]
    exact sup_inf_eq_top (h J (List.mem_cons_self ..))
      (sup_foldr_inf_eq_top fun K hK ↦ h K (List.mem_cons_of_mem J hK))

private lemma foldr_inf_map_eq_biInf {ι : Type*} (A : ι → TwoSidedIdeal R) :
    ∀ l : List ι, (l.map A).foldr (· ⊓ ·) ⊤ = ⨅ i ∈ l, A i
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.foldr_cons, List.mem_cons, iInf_or, iInf_inf_eq,
      iInf_iInf_eq_left, foldr_inf_map_eq_biInf A l]

/-- In an arbitrary unital associative ring, if `A : ι → TwoSidedIdeal R` is pairwise comaximal
and pairwise commuting on a finite set `s : Finset ι`, then the unordered product
`s.noncommProd A hcomm` equals the intersection `⨅ i ∈ s, A i`. -/
theorem noncommProd_eq_iInf_of_pairwise_sup_eq_top_of_commute {ι : Type*} (s : Finset ι)
    (A : ι → TwoSidedIdeal R) (hA : Set.Pairwise (s : Set ι) fun i j ↦ A i ⊔ A j = ⊤)
    (hcomm : (s : Set ι).Pairwise (Function.onFun Commute A)) :
    s.noncommProd A hcomm = ⨅ i ∈ s, A i := by
  induction s using Finset.cons_induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, one_eq_top]
    simp
  | cons a s ha ih =>
    rw [Finset.noncommProd_cons]
    have hinf : (⨅ i ∈ Finset.cons a s ha, A i) = A a ⊓ ⨅ i ∈ s, A i := by
      simp only [Finset.mem_cons, iInf_or, iInf_inf_eq, iInf_iInf_eq_left]
    rw [hinf]
    have hAs : Set.Pairwise (s : Set ι) fun i j ↦ A i ⊔ A j = ⊤ :=
      hA.mono (Finset.coe_subset.mpr (Finset.subset_cons ha))
    have hcomm_s : (s : Set ι).Pairwise (Function.onFun Commute A) :=
      hcomm.mono (Finset.coe_subset.mpr (Finset.subset_cons ha))
    have hcomm_prod : Commute (A a) (s.noncommProd A hcomm_s) :=
      Finset.noncommProd_commute s A hcomm_s (A a) fun i hi ↦
        hcomm (Finset.mem_cons_self a s) (Finset.mem_cons_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    rw [ih hAs] at hcomm_prod ⊢
    have hsup : A a ⊔ (⨅ i ∈ s, A i) = ⊤ := sup_biInf_eq_top fun i hi ↦
      hA (Finset.mem_cons_self a s) (Finset.mem_cons_of_mem hi) (fun h ↦ ha (h ▸ hi))
    exact (inf_eq_mul_of_sup_eq_top_of_mul_comm hsup hcomm_prod.eq).symm

end ComaximalProductsAux

section ComaximalProducts

variable {R : Type*} [Ring R] [Ring.IsCommutingIdealRing R]

/-- In a unital CI-ring, the product of a pairwise comaximal list of two-sided ideals equals their
folded intersection. -/
theorem listProd_eq_foldr_inf_of_pairwise_sup_eq_top :
    ∀ {l : List (TwoSidedIdeal R)}, l.Pairwise (fun I J ↦ I ⊔ J = ⊤) →
      l.prod = l.foldr (· ⊓ ·) ⊤
  | [], _ => by simp [one_eq_top]
  | I :: l, h => by
    rw [List.pairwise_cons] at h
    rw [List.prod_cons, List.foldr_cons, listProd_eq_foldr_inf_of_pairwise_sup_eq_top h.2]
    exact (inf_eq_mul_of_sup_eq_top_of_mul_comm (sup_foldr_inf_eq_top h.1)
      (mul_comm_of_isCommutingIdealRing I _)).symm

/-- In a unital CI-ring, for any duplicate-free list `l : List ι` and pairwise comaximal family
`A : ι → TwoSidedIdeal R`, the ordered product `(l.map A).prod` equals the indexed intersection
`⨅ i ∈ l, A i`. -/
theorem listMapProd_eq_iInf_of_pairwise_sup_eq_top {ι : Type*} (A : ι → TwoSidedIdeal R)
    {l : List ι} (hl : l.Nodup) (hA : Pairwise fun i j ↦ A i ⊔ A j = ⊤) :
    (l.map A).prod = ⨅ i ∈ l, A i := by
  have hpair : (l.map A).Pairwise (fun I J ↦ I ⊔ J = ⊤) := by
    rw [List.pairwise_map]
    exact hl.imp_of_mem fun {_ _ _ _} hne ↦ hA hne
  rw [listProd_eq_foldr_inf_of_pairwise_sup_eq_top hpair, foldr_inf_map_eq_biInf]

/-- In a unital CI-ring, for any finite tuple `A : Fin n → TwoSidedIdeal R` of pairwise comaximal
two-sided ideals, the ordered product `(List.ofFn A).prod` equals `⨅ i, A i`. -/
theorem finProd_eq_iInf_of_pairwise_sup_eq_top {n : ℕ} (A : Fin n → TwoSidedIdeal R)
    (hA : Pairwise fun i j ↦ A i ⊔ A j = ⊤) :
    (List.ofFn A).prod = ⨅ i, A i := by
  have hmap : List.ofFn A = (List.finRange n).map A := List.ofFn_eq_map
  rw [hmap, listMapProd_eq_iInf_of_pairwise_sup_eq_top A (List.nodup_finRange n) hA]
  simp [List.mem_finRange]

/-- In a unital CI-ring, for any finite set `s : Finset ι` and family `A : ι → TwoSidedIdeal R`
pairwise comaximal on `s`, the unordered commutative product `s.noncommProd A _` equals
`⨅ i ∈ s, A i`. -/
theorem noncommProd_eq_iInf_of_pairwise_sup_eq_top {ι : Type*} (s : Finset ι)
    (A : ι → TwoSidedIdeal R) (hA : Set.Pairwise (s : Set ι) fun i j ↦ A i ⊔ A j = ⊤) :
    s.noncommProd A (fun _ _ _ _ _ ↦ mul_comm_of_isCommutingIdealRing _ _) = ⨅ i ∈ s, A i :=
  noncommProd_eq_iInf_of_pairwise_sup_eq_top_of_commute s A hA _

/-- **Quotient-by-product Chinese Remainder Theorem** (ordered `Fin n` version) in a unital
CI-ring: for pairwise comaximal `A : Fin n → TwoSidedIdeal R`,
`R ⧸ (List.ofFn A).prod ≃+* ∀ i, R ⧸ A i`. -/
noncomputable def quotientFinProdRingEquivPi {n : ℕ} (A : Fin n → TwoSidedIdeal R)
    (hA : Pairwise fun i j ↦ A i ⊔ A j = ⊤) :
    R ⧸ (List.ofFn A).prod ≃+* ∀ i, R ⧸ A i :=
  (quotEquivOfEq (finProd_eq_iInf_of_pairwise_sup_eq_top A hA)).trans
    (quotientInfRingEquivPi A hA)

/-- Evaluation of `quotientFinProdRingEquivPi A hA` on a quotient class. -/
@[grind =]
theorem quotientFinProdRingEquivPi_mk {n : ℕ} (A : Fin n → TwoSidedIdeal R)
    (hA : Pairwise fun i j ↦ A i ⊔ A j = ⊤) (x : R) :
    quotientFinProdRingEquivPi A hA (Quotient.mk (List.ofFn A).prod x) =
      fun i ↦ Quotient.mk (A i) x := by
  rw [quotientFinProdRingEquivPi, RingEquiv.trans_apply, quotEquivOfEq_mk,
    quotientInfRingEquivPi_mk]

/-- Coordinate evaluation of `quotientFinProdRingEquivPi A hA` on a quotient class. -/
@[simp, grind =]
theorem quotientFinProdRingEquivPi_mk_apply {n : ℕ} (A : Fin n → TwoSidedIdeal R)
    (hA : Pairwise fun i j ↦ A i ⊔ A j = ⊤) (x : R) (i : Fin n) :
    quotientFinProdRingEquivPi A hA (Quotient.mk (List.ofFn A).prod x) i = Quotient.mk (A i) x := by
  rw [quotientFinProdRingEquivPi_mk]

/-- **Quotient-by-product Chinese Remainder Theorem** (`Fintype` unordered version) in a unital
CI-ring: for pairwise comaximal `A : ι → TwoSidedIdeal R`,
`R ⧸ Finset.univ.noncommProd A _ ≃+* ∀ i, R ⧸ A i`. -/
noncomputable def quotientNoncommProdRingEquivPi {ι : Type*} [Fintype ι]
    (A : ι → TwoSidedIdeal R) (hA : Pairwise fun i j ↦ A i ⊔ A j = ⊤) :
    R ⧸ (Finset.univ.noncommProd A (fun _ _ _ _ _ ↦ mul_comm_of_isCommutingIdealRing _ _)) ≃+*
      ∀ i, R ⧸ A i :=
  (quotEquivOfEq <| by
    simpa only [Finset.mem_univ, iInf_true] using
      noncommProd_eq_iInf_of_pairwise_sup_eq_top Finset.univ A
        (fun i _ j _ hij ↦ hA hij)).trans (quotientInfRingEquivPi A hA)

/-- Evaluation of `quotientNoncommProdRingEquivPi A hA` on a quotient class. -/
@[grind =]
theorem quotientNoncommProdRingEquivPi_mk {ι : Type*} [Fintype ι]
    (A : ι → TwoSidedIdeal R) (hA : Pairwise fun i j ↦ A i ⊔ A j = ⊤) (x : R) :
    quotientNoncommProdRingEquivPi A hA
      (Quotient.mk
        (Finset.univ.noncommProd A (fun _ _ _ _ _ ↦ mul_comm_of_isCommutingIdealRing _ _)) x) =
      fun i ↦ Quotient.mk (A i) x := by
  rw [quotientNoncommProdRingEquivPi, RingEquiv.trans_apply, quotEquivOfEq_mk,
    quotientInfRingEquivPi_mk]

/-- Coordinate evaluation of `quotientNoncommProdRingEquivPi A hA` on a quotient class. -/
@[simp, grind =]
theorem quotientNoncommProdRingEquivPi_mk_apply {ι : Type*} [Fintype ι]
    (A : ι → TwoSidedIdeal R) (hA : Pairwise fun i j ↦ A i ⊔ A j = ⊤) (x : R) (i : ι) :
    quotientNoncommProdRingEquivPi A hA
      (Quotient.mk
        (Finset.univ.noncommProd A (fun _ _ _ _ _ ↦ mul_comm_of_isCommutingIdealRing _ _)) x) i =
      Quotient.mk (A i) x := by
  rw [quotientNoncommProdRingEquivPi_mk]

end ComaximalProducts

end TwoSidedIdeal

/-! ### 4. Concrete separation witnesses -/

namespace Ring

/-- Positive witness: `Matrix (Fin 2) (Fin 2) ℤ` is a ring with commuting ideals. -/
theorem isCommutingIdealRing_matrix_fin_two_int :
    IsCommutingIdealRing (Matrix (Fin 2) (Fin 2) ℤ) :=
  inferInstance

/-- `Matrix (Fin 2) (Fin 2) ℤ` is noncommutative, showing that CI-rings strictly extend
commutative rings. -/
theorem exists_mul_ne_comm_matrix_fin_two_int :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 0 1
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  refine ⟨A, B, fun h ↦ ?_⟩
  have h01 : (A * B) 0 1 = (B * A) 0 1 := congr($h 0 1)
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Negative witness: the `2 × 2` upper-triangular integer matrix ring
`TwoSidedIdeal.upperTriangularTwoInt` is not a ring with commuting ideals. -/
theorem not_isCommutingIdealRing_upperTriangularTwoInt :
    ¬ IsCommutingIdealRing TwoSidedIdeal.upperTriangularTwoInt := fun h ↦
  TwoSidedIdeal.upperTriRowZeroIdeal_mul_ne_comm
    (h.mul_comm TwoSidedIdeal.upperTriRowZeroIdeal TwoSidedIdeal.upperTriColOneIdeal)

end Ring
