/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Hyperstructure.FinsetSum
public import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Classical Krasner, Sign, and Tropical Hyperfields

This module constructs the four foundational concrete hyperfields of valuation theory, real
algebraic geometry, and tropical geometry (Krasner 1983, Viro 2001/2010, Baker and Bowler 2019,
and Bowler and Su 2021), all verified unconditionally under standard Lean axioms:

1. **Two-element Krasner hyperfield (`Hyperstructure.KrasnerHyper`)**: `𝕂 = {0, 1}` with
   `1 + 1 = {0, 1}`, double distributivity, the terminal homomorphism `ofHyperfield`, and the
   char-zero quotient isomorphism `krasnerEquivQuotientTop` onto `F / Fˣ`.
2. **Three-element sign hyperfield (`Hyperstructure.SignHyper`)**: `𝕊 = {-1, 0, 1}` with
   `1 + (-1) = Set.univ`, double distributivity, and the surjective ordered-field sign homomorphism
   `ofLinearOrderedField`.
3. **Max-plus and min-plus tropical hyperfields (`Hyperstructure.MaxTropHyper`,
   `Hyperstructure.MinTropHyper`)**: carriers `WithBot G` and `WithTop G`, `KrasnerHyperfield` and
   double-distributivity structures, functorial lifts `mapHom`, max–min duality
   `equivMinTropHyper`, and finite-set hypersum / bend-locus characterizations.
4. **Krull additive valuation bridge (`AddValuation.toMaxTropHyperHom`)**: canonical unital
   hyperring homomorphism from `DiscreteHyper R` to `MaxTropHyper G` attached to an additive Krull
   valuation `v : AddValuation R (WithTop G)`.

## Main definitions

* `Hyperstructure.KrasnerHyper`, `Hyperstructure.KrasnerHyper.ofHyperfield`,
  `Hyperstructure.KrasnerHyper.krasnerEquivQuotientTop`: the two-element Krasner hyperfield, its
  terminal homomorphism from any Krasner hyperfield, and its characteristic-zero quotient
  realization.
* `Hyperstructure.SignHyper`, `Hyperstructure.SignHyper.ofLinearOrderedField`: the three-element
  sign hyperfield and the canonical sign homomorphism from an ordered field.
* `Hyperstructure.MaxTropHyper`, `Hyperstructure.MaxTropHyper.ofVal`,
  `Hyperstructure.MaxTropHyper.valOrderIso`, `Hyperstructure.MaxTropHyper.mapHom`: the max-plus
  tropical hyperfield on `WithBot G` and its functoriality along strictly monotone additive maps.
* `Hyperstructure.MinTropHyper`, `Hyperstructure.MinTropHyper.ofVal`,
  `Hyperstructure.MaxTropHyper.equivMinTropHyper`: the min-plus tropical hyperfield on `WithTop G`
  and its sign-reversing isomorphism with `MaxTropHyper G`.
* `AddValuation.toMaxTropHyperHom`: tropical hyperring homomorphism induced by a Krull additive
  valuation.

## Main results

* `Hyperstructure.KrasnerHyper.instKrasnerHyperfield`,
  `Hyperstructure.KrasnerHyper.isDoublyDistributive`, `Hyperstructure.KrasnerHyper.eq_ofHyperfield`:
  hyperfield, double-distributivity, and terminality theorems for `KrasnerHyper`.
* `Hyperstructure.SignHyper.instKrasnerHyperfield`,
  `Hyperstructure.SignHyper.isDoublyDistributive`,
  `Hyperstructure.SignHyper.ofLinearOrderedField_surjective`: hyperfield, double-distributivity, and
  surjectivity theorems for `SignHyper`.
* `Hyperstructure.MaxTropHyper.instKrasnerHyperfield`,
  `Hyperstructure.MaxTropHyper.isDoublyDistributive`,
  `Hyperstructure.MinTropHyper.instKrasnerHyperfield`,
  `Hyperstructure.MinTropHyper.isDoublyDistributive`: hyperfield and double-distributivity
  structures on `MaxTropHyper G` and `MinTropHyper G`.
* `Hyperstructure.MaxTropHyper.haddFinset_eq_singleton_of_unique_max`,
  `Hyperstructure.MaxTropHyper.haddFinset_eq_Iic_of_two_max`,
  `Hyperstructure.MaxTropHyper.zero_mem_haddFinset_iff`: finite tropical hypersum and bend-locus
  characterizations.
* `AddValuation.toMaxTropHyperHom_eq_ofVal_iff`,
  `AddValuation.toMaxTropHyperHom_surjective_iff`: value-group and surjectivity criteria for the
  valuation-to-tropical homomorphism.

## References

* M. Krasner, *A class of hyperrings and hyperfields*, Int. J. Math. Math. Sci. **6** (1983),
  no. 2, 307–311, `doi:10.1155/s0161171283000265`.
* O. Viro, *Dequantization of real algebraic geometry on logarithmic paper*, European Congress of
  Mathematics, Birkhäuser, 2001, 135–146, `doi:10.1007/978-3-0348-8268-2_8`.
* O. Viro, *Hyperfields for tropical geometry I. Hyperfields and dequantization*,
  `arXiv:1006.3034`, `doi:10.48550/arxiv.1006.3034`.
* M. Baker and N. Bowler, *Matroids over partial hyperstructures*, Adv. Math. **343** (2019),
  821–863, `doi:10.1016/j.aim.2018.12.004`.
* N. Bowler and T. Su, *Classification of doubly distributive skew hyperfields and stringent
  hypergroups*, J. Algebra **574** (2021), 669–698, `doi:10.1016/j.jalgebra.2021.01.031`.
* P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
* B. Davvaz, *Polygroup Theory and Related Systems*, World Scientific, 2012,
  `doi:10.1142/8593`.
* James Maxwell, *Generalising Kapranov's Theorem For Tropical Geometry Over Hyperfields*,
  arXiv:2108.01524 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Hyperstructure

/-! ### Section 1: The Two-Element Krasner Hyperfield (`KrasnerHyper`) -/

/-- The classical two-element Krasner hyperfield `𝕂 = {0, 1}` with `1 + 1 = {0, 1}`. -/
inductive KrasnerHyper : Type
  /-- Scalar additive identity `0` of `KrasnerHyper`. -/ | zero
  /-- Multiplicative identity `1` of `KrasnerHyper`. -/ | one
  deriving DecidableEq

namespace KrasnerHyper

/-- Finite enumeration `{zero, one}` of `KrasnerHyper`. -/
instance instFintype : Fintype KrasnerHyper := ⟨{.zero, .one}, fun x ↦ by cases x <;> simp⟩

/-- `KrasnerHyper` has cardinality `2`. -/
@[simp] theorem card_eq : Fintype.card KrasnerHyper = 2 := by decide

/-- Zero `0` on `KrasnerHyper`. -/
instance instZero : Zero KrasnerHyper := ⟨.zero⟩

/-- One `1` on `KrasnerHyper`. -/
instance instOne : One KrasnerHyper := ⟨.one⟩

/-- Negation `-x = x` on `KrasnerHyper`. -/
instance instNeg : Neg KrasnerHyper := ⟨id⟩

/-- Inversion `x⁻¹ = x` on `KrasnerHyper`. -/
instance instInv : Inv KrasnerHyper := ⟨id⟩

/-- Multiplication on `KrasnerHyper`. -/
instance instMul : Mul KrasnerHyper := ⟨fun | .one, .one => .one | _, _ => .zero⟩

/-- Division on `KrasnerHyper`. -/
instance instDiv : Div KrasnerHyper := ⟨(· * ·)⟩

/-- Multivalued hyperaddition on `KrasnerHyper` (`0 + x = x + 0 = {x}`, `1 + 1 = {0, 1}`). -/
instance instHyperAdd : HyperAdd KrasnerHyper :=
  ⟨fun | .zero, y => {y} | x, .zero => {x} | .one, .one => {.zero, .one}⟩

private def memHadd (a b w : KrasnerHyper) : Bool :=
  match a, b with | .zero, y => w == y | x, .zero => w == x | .one, .one => true

private lemma mem_hadd_eq (a b w : KrasnerHyper) :
    (w ∈ HyperAdd.hadd a b) = (memHadd a b w = true) := by
  cases a <;> cases b <;> cases w <;> simp [HyperAdd.hadd, memHadd]

/-- Every element of `KrasnerHyper` is `0` or `1`. -/
theorem eq_zero_or_eq_one (x : KrasnerHyper) : x = 0 ∨ x = 1 := by
  cases x; exacts [.inl rfl, .inr rfl]

/-- `0 ≠ 1` in `KrasnerHyper`. -/
theorem zero_ne_one : (0 : KrasnerHyper) ≠ 1 := by decide

/-- `1 ≠ 0` in `KrasnerHyper`. -/
theorem one_ne_zero : (1 : KrasnerHyper) ≠ 0 := by decide

/-- Negation in `KrasnerHyper` is the identity. -/
@[simp, grind =] theorem neg_eq_self (x : KrasnerHyper) : -x = x := rfl

/-- Inversion in `KrasnerHyper` is the identity. -/
@[simp, grind =] theorem inv_eq_self (x : KrasnerHyper) : x⁻¹ = x := rfl

/-- Left hyperaddition with `0` in `KrasnerHyper`. -/
theorem hadd_zero_left (x : KrasnerHyper) : HyperAdd.hadd 0 x = {x} := by cases x <;> rfl

/-- Right hyperaddition with `0` in `KrasnerHyper`. -/
theorem hadd_zero_right (x : KrasnerHyper) : HyperAdd.hadd x 0 = {x} := by cases x <;> rfl

/-- In `KrasnerHyper`, `1 + 1 = {0, 1}`. -/
@[simp, grind =] theorem hadd_one_one : HyperAdd.hadd (1 : KrasnerHyper) 1 = {0, 1} := rfl

/-- Constructive `KrasnerHyperfield` instance on `KrasnerHyper`. -/
instance instKrasnerHyperfield : KrasnerHyperfield KrasnerHyper where
  hadd_nonempty x y := by
    cases x <;> cases y; exacts [⟨.zero, rfl⟩, ⟨.one, rfl⟩, ⟨.one, rfl⟩, ⟨.zero, .inl rfl⟩]
  hadd_assoc a b c := by
    ext w; cases a <;> cases b <;> cases c <;> cases w <;>
      simp only [mem_haddRight_iff, mem_haddLeft_iff, mem_hadd_eq] <;> decide
  zero_hadd := hadd_zero_left
  hadd_zero := hadd_zero_right
  mem_hadd_rev {x y z} hz := by
    revert hz; cases x <;> cases y <;> cases z <;> simp only [mem_hadd_eq] <;> decide
  hadd_comm x y := by cases x <;> cases y <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  div_eq_mul_inv _ _ := rfl
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  inv_zero := rfl
  mul_inv_cancel a ha := by cases a; exacts [(ha rfl).elim, rfl]
  mul_hadd x y z := by
    ext w; cases x <;> cases y <;> cases z <;> cases w <;>
      simp only [Set.mem_image, mem_hadd_eq] <;> decide
  hadd_mul x y z := by
    ext w; cases x <;> cases y <;> cases z <;> cases w <;>
      simp only [Set.mem_image, mem_hadd_eq] <;> decide

/-- The Krasner hyperfield `𝕂` is doubly distributive. -/
theorem isDoublyDistributive : CommKrasnerHyperring.IsDoublyDistributive KrasnerHyper := by
  rw [CommKrasnerHyperring.isDoublyDistributive_iff]; intro x y z w; ext u
  cases x <;> cases y <;> cases z <;> cases w <;> cases u <;>
    simp only [Set.mem_image2, mem_haddSet_iff, mem_hadd_eq] <;> decide

/-- Canonical hyperfield homomorphism `H → KrasnerHyper` sending `0 ↦ 0` and `x ≠ 0` to `1`. -/
noncomputable def ofHyperfield (H : Type*) [KrasnerHyperfield H] : HyperringHom H KrasnerHyper where
  toFun x := @ite KrasnerHyper (x = 0) (Classical.propDecidable _) 0 1
  map_zero' := by simp
  image_hadd_subset' x y := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hx : x = 0
    · subst hx; rw [Polygroup.zero_hadd, Set.mem_singleton_iff] at hz; subst hz; simp
    by_cases hy : y = 0
    · subst hy; rw [Polygroup.hadd_zero, Set.mem_singleton_iff] at hz; subst hz; simp [hx]
    simp only [hx, hy, ↓reduceIte, hadd_one_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact eq_zero_or_eq_one _
  map_mul' x y := by
    by_cases hx : x = 0; · simp [hx]
    by_cases hy : y = 0; · simp [hy]
    simp [hx, hy, mul_ne_zero hx hy]
  map_one' := by simp [_root_.one_ne_zero]

/-- `ofHyperfield H` maps `0` to `0`. -/
theorem ofHyperfield_zero (H : Type*) [KrasnerHyperfield H] : ofHyperfield H 0 = 0 :=
  (ofHyperfield H).map_zero

/-- `ofHyperfield H` maps every nonzero element to `1`. -/
@[simp, grind =] theorem ofHyperfield_of_ne_zero {H : Type*} [KrasnerHyperfield H] {x : H}
    (hx : x ≠ 0) : ofHyperfield H x = 1 := by
  change @ite KrasnerHyper (x = 0) (Classical.propDecidable _) 0 1 = 1; simp [hx]

/-- Kernel characterization of `ofHyperfield H`: `ofHyperfield H x = 0 ↔ x = 0`. -/
@[grind =] theorem ofHyperfield_eq_zero_iff {H : Type*} [KrasnerHyperfield H] {x : H} :
    ofHyperfield H x = 0 ↔ x = 0 := (ofHyperfield H).map_eq_zero_iff

/-- Preimage of `1` under `ofHyperfield H`: `ofHyperfield H x = 1 ↔ x ≠ 0`. -/
@[simp, grind =] theorem ofHyperfield_eq_one_iff {H : Type*} [KrasnerHyperfield H] {x : H} :
    ofHyperfield H x = 1 ↔ x ≠ 0 :=
  ⟨fun h h0 ↦ one_ne_zero (h.symm.trans (h0 ▸ (ofHyperfield H).map_zero)), ofHyperfield_of_ne_zero⟩

/-- Terminality of `KrasnerHyper`: every `HyperringHom H KrasnerHyper` equals `ofHyperfield H`. -/
theorem eq_ofHyperfield {H : Type*} [KrasnerHyperfield H] (f : HyperringHom H KrasnerHyper) :
    f = ofHyperfield H := DFunLike.ext f _ fun x ↦ by
  by_cases hx : x = 0; · subst hx; simp
  exact (eq_zero_or_eq_one (f x)).resolve_left (fun h0 ↦ hx (f.map_eq_zero_iff.mp h0)) |>.trans
    (ofHyperfield_of_ne_zero hx).symm

/-- Over any characteristic-zero field `F`, `KrasnerHyper` is isomorphic to `F / Fˣ`. -/
noncomputable def krasnerEquivQuotientTop (F : Type*) [Field F] [CharZero F] :
    KrasnerEquiv KrasnerHyper (KrasnerQuotient (⊤ : Subgroup Fˣ)) where
  toEquiv :=
    { toFun := fun | .zero => 0 | .one => 1, invFun := ofHyperfield _
      left_inv := fun x ↦ by cases x <;> simp <;> rfl
      right_inv := fun q ↦ by
        rcases KrasnerQuotient.eq_zero_or_eq_one_of_top q with rfl | rfl <;> simp }
  map_zero' := rfl
  image_hadd' x y := by
    let f : KrasnerHyper → KrasnerQuotient (⊤ : Subgroup Fˣ) := fun | .zero => 0 | .one => 1
    have hf0 : f 0 = 0 := rfl; have hf1 : f 1 = 1 := rfl
    change f '' HyperAdd.hadd x y = HyperAdd.hadd (f x) (f y)
    rcases eq_zero_or_eq_one x with rfl | rfl <;> rcases eq_zero_or_eq_one y with rfl | rfl <;>
      simp [hf0, hf1, KrasnerQuotient.hadd_one_one_top_of_charZero]
  map_mul' x y := by cases x <;> cases y <;> simp

end KrasnerHyper

/-! ### Section 2: The Three-Element Sign Hyperfield (`SignHyper`) -/

/-- The classical three-element sign hyperfield `𝕊 = {-1, 0, 1}`. -/
inductive SignHyper : Type
  /-- Scalar additive identity `0` of `SignHyper`. -/ | zero
  /-- Positive unit `1` of `SignHyper`. -/ | pos
  /-- Negative unit `-1` of `SignHyper`. -/ | neg
  deriving DecidableEq

namespace SignHyper

/-- Finite enumeration `{zero, pos, neg}` of `SignHyper`. -/
instance instFintype : Fintype SignHyper := ⟨{.zero, .pos, .neg}, fun x ↦ by cases x <;> simp⟩

/-- `SignHyper` has cardinality `3`. -/
@[simp] theorem card_eq : Fintype.card SignHyper = 3 := by decide

/-- Zero `0` on `SignHyper`. -/
instance instZero : Zero SignHyper := ⟨.zero⟩

/-- One `1 = pos` on `SignHyper`. -/
instance instOne : One SignHyper := ⟨.pos⟩

/-- Sign negation on `SignHyper`. -/
instance instNeg : Neg SignHyper := ⟨fun | .zero => .zero | .pos => .neg | .neg => .pos⟩

/-- Rule-of-signs multiplication on `SignHyper`. -/
instance instMul : Mul SignHyper :=
  ⟨fun | .zero, _ => .zero | _, .zero => .zero | .pos, x => x | x, .pos => x | .neg, .neg => .pos⟩

/-- Inversion `x⁻¹ = x` on `SignHyper`. -/
instance instInv : Inv SignHyper := ⟨id⟩

/-- Division on `SignHyper`. -/
instance instDiv : Div SignHyper := ⟨(· * ·)⟩

/-- Sign hyperaddition on `SignHyper`. -/
instance instHyperAdd : HyperAdd SignHyper :=
  ⟨fun | .zero, y => {y} | x, .zero => {x} | .pos, .pos => {.pos} | .neg, .neg => {.neg}
       | .pos, .neg => Set.univ | .neg, .pos => Set.univ⟩

private def memHadd (a b w : SignHyper) : Bool :=
  match a, b with
  | .zero, y => w == y | x, .zero => w == x
  | .pos, .pos => w == .pos | .neg, .neg => w == .neg | .pos, .neg | .neg, .pos => true

private lemma mem_hadd_eq (a b w : SignHyper) :
    (w ∈ HyperAdd.hadd a b) = (memHadd a b w = true) := by
  cases a <;> cases b <;> cases w <;> simp [HyperAdd.hadd, memHadd]

/-- Definitional equation for `0` in `SignHyper`. -/
theorem zero_eq_zero : (0 : SignHyper) = .zero := rfl

/-- Definitional equation for `1` in `SignHyper`. -/
theorem one_eq_pos : (1 : SignHyper) = .pos := rfl

/-- Definitional equation for `-1` in `SignHyper`. -/
theorem neg_one_eq_neg : (-1 : SignHyper) = .neg := rfl

/-- Inversion in `SignHyper` is the identity. -/
@[simp, grind =] theorem inv_eq_self (x : SignHyper) : x⁻¹ = x := rfl

/-- Every element of `SignHyper` is `0`, `1`, or `-1`. -/
theorem eq_zero_or_eq_one_or_eq_neg_one (x : SignHyper) : x = 0 ∨ x = 1 ∨ x = -1 := by
  cases x; exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]

/-- In `SignHyper`, `1 + 1 = {1}`. -/
@[simp, grind =] theorem hadd_one_one : HyperAdd.hadd (1 : SignHyper) 1 = {1} := rfl

/-- In `SignHyper`, `(-1) + (-1) = {-1}`. -/
@[simp, grind =] theorem hadd_neg_one_neg_one : HyperAdd.hadd (-1 : SignHyper) (-1) = {-1} := rfl

/-- In `SignHyper`, `1 + (-1) = Set.univ`. -/
@[simp, grind =] theorem hadd_one_neg_one : HyperAdd.hadd (1 : SignHyper) (-1) = Set.univ := rfl

/-- In `SignHyper`, `(-1) + 1 = Set.univ`. -/
@[simp, grind =] theorem hadd_neg_one_one : HyperAdd.hadd (-1 : SignHyper) 1 = Set.univ := rfl

/-- Constructive `KrasnerHyperfield` instance on `SignHyper`. -/
instance instKrasnerHyperfield : KrasnerHyperfield SignHyper where
  hadd_nonempty x y := by
    cases x <;> cases y; exacts [⟨.zero, rfl⟩, ⟨.pos, rfl⟩, ⟨.neg, rfl⟩, ⟨.pos, rfl⟩,
      ⟨.pos, rfl⟩, ⟨.pos, trivial⟩, ⟨.neg, rfl⟩, ⟨.pos, trivial⟩, ⟨.neg, rfl⟩]
  hadd_assoc a b c := by
    ext w; cases a <;> cases b <;> cases c <;> cases w <;>
      simp only [mem_haddRight_iff, mem_haddLeft_iff, mem_hadd_eq] <;> decide
  zero_hadd x := by cases x <;> rfl
  hadd_zero x := by cases x <;> rfl
  mem_hadd_rev {x y z} hz := by
    revert hz; cases x <;> cases y <;> cases z <;> simp only [mem_hadd_eq] <;> decide
  hadd_comm x y := by cases x <;> cases y <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  div_eq_mul_inv _ _ := rfl
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv_zero := rfl
  mul_inv_cancel a ha := by cases a; exacts [(ha rfl).elim, rfl, rfl]
  mul_hadd x y z := by
    ext w; cases x <;> cases y <;> cases z <;> cases w <;>
      simp only [Set.mem_image, mem_hadd_eq] <;> decide
  hadd_mul x y z := by
    ext w; cases x <;> cases y <;> cases z <;> cases w <;>
      simp only [Set.mem_image, mem_hadd_eq] <;> decide

/-- The sign hyperfield `𝕊` is doubly distributive. -/
theorem isDoublyDistributive : CommKrasnerHyperring.IsDoublyDistributive SignHyper := by
  rw [CommKrasnerHyperring.isDoublyDistributive_iff]; intro x y z w; ext u
  cases x <;> cases y <;> cases z <;> cases w <;> cases u <;>
    simp only [Set.mem_image2, mem_haddSet_iff, mem_hadd_eq] <;> decide

private noncomputable def signFun {K : Type*} [Zero K] [LT K] (a : K) : SignHyper :=
  @ite SignHyper (a = 0) (Classical.propDecidable _) 0
    (@ite SignHyper (0 < a) (Classical.propDecidable _) 1 (-1))

private lemma signFun_zero {K : Type*} [Zero K] [LT K] : signFun (0 : K) = 0 := by simp [signFun]

private lemma signFun_pos {K : Type*} [Zero K] [Preorder K] {a : K} (ha : 0 < a) :
    signFun a = 1 := by simp [signFun, ha.ne', ha]

private lemma signFun_neg {K : Type*} [Zero K] [Preorder K] {a : K} (ha : a < 0) :
    signFun a = -1 := by simp [signFun, ha.ne, not_lt_of_gt ha]

/-- Canonical surjective sign homomorphism `DiscreteHyper K → SignHyper` on an ordered field. -/
noncomputable def ofLinearOrderedField (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : HyperringHom (DiscreteHyper K) SignHyper where
  toFun x := signFun x.val
  map_zero' := signFun_zero
  image_hadd_subset' := by
    rintro ⟨a⟩ ⟨b⟩ _ ⟨z, hz, rfl⟩; rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff] at hz; subst hz
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rcases lt_trichotomy b 0 with hb | rfl | hb
      exacts [by simp [signFun_neg ha, signFun_neg hb, signFun_neg (add_neg ha hb)],
        by simp [signFun_neg ha, signFun_zero], by simp [signFun_neg ha, signFun_pos hb]]
    · simp [signFun_zero]
    · rcases lt_trichotomy b 0 with hb | rfl | hb
      exacts [by simp [signFun_pos ha, signFun_neg hb], by simp [signFun_pos ha, signFun_zero],
        by simp [signFun_pos ha, signFun_pos hb, signFun_pos (add_pos ha hb)]]
  map_mul' := by
    rintro ⟨a⟩ ⟨b⟩; rw [DiscreteHyper.val_mul]
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rcases lt_trichotomy b 0 with hb | rfl | hb
      · rw [signFun_neg ha, signFun_neg hb, signFun_pos (mul_pos_of_neg_of_neg ha hb)]; rfl
      · simp [signFun_zero]
      · rw [signFun_neg ha, signFun_pos hb, signFun_neg (mul_neg_of_neg_of_pos ha hb)]; rfl
    · simp [signFun_zero]
    · rcases lt_trichotomy b 0 with hb | rfl | hb
      · rw [signFun_pos ha, signFun_neg hb, signFun_neg (mul_neg_of_pos_of_neg ha hb)]; rfl
      · simp [signFun_zero]
      · rw [signFun_pos ha, signFun_pos hb, signFun_pos (mul_pos ha hb)]; rfl
  map_one' := signFun_pos zero_lt_one

section OrderedFieldAPI
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `ofLinearOrderedField K` maps `0` to `0`. -/
theorem ofLinearOrderedField_zero : ofLinearOrderedField K 0 = 0 :=
  (ofLinearOrderedField K).map_zero

/-- `ofLinearOrderedField K` maps positive elements to `1`. -/
@[simp, grind =] theorem ofLinearOrderedField_of_pos {x : DiscreteHyper K} (hx : 0 < x.val) :
    ofLinearOrderedField K x = 1 := signFun_pos hx

/-- `ofLinearOrderedField K` maps negative elements to `-1`. -/
@[simp, grind =] theorem ofLinearOrderedField_of_neg {x : DiscreteHyper K} (hx : x.val < 0) :
    ofLinearOrderedField K x = -1 := signFun_neg hx

/-- `ofLinearOrderedField K` is surjective onto `SignHyper`. -/
@[simp] theorem ofLinearOrderedField_surjective : Function.Surjective (ofLinearOrderedField K) :=
  fun | .zero => ⟨0, (ofLinearOrderedField K).map_zero⟩
      | .pos => ⟨1, (ofLinearOrderedField K).map_one⟩
      | .neg => ⟨-1, ofLinearOrderedField_of_neg (neg_lt_zero.mpr zero_lt_one)⟩

end OrderedFieldAPI

end SignHyper

/-! ### Section 3: Max-Plus and Min-Plus Tropical Hyperfields (`MaxTropHyper`, `MinTropHyper`) -/

/-- The max-plus tropical hyperfield carrier `G ∪ {-∞}` (`WithBot G`). -/
@[ext] structure MaxTropHyper (G : Type*) where
  /-- Underlying `WithBot G` value of an element of `MaxTropHyper G`. -/ val : WithBot G

/-- The min-plus tropical hyperfield carrier `G ∪ {+∞}` (`WithTop G`). -/
@[ext] structure MinTropHyper (G : Type*) where
  /-- Underlying `WithTop G` value of an element of `MinTropHyper G`. -/ val : WithTop G

namespace MaxTropHyper

section Basic
variable {G : Type*}

/-- Zero `0 = ⟨⊥⟩` in `MaxTropHyper G`. -/
instance instZero : Zero (MaxTropHyper G) := ⟨⟨⊥⟩⟩

/-- One `1 = ⟨↑0⟩` in `MaxTropHyper G`. -/
instance instOne [Zero G] : One (MaxTropHyper G) := ⟨⟨((0 : G) : WithBot G)⟩⟩

/-- Negation `-x = x` in `MaxTropHyper G`. -/
instance instNeg : Neg (MaxTropHyper G) := ⟨id⟩

/-- Multiplication `x * y = ⟨x.val + y.val⟩` in `MaxTropHyper G`. -/
instance instMul [Add G] : Mul (MaxTropHyper G) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Inversion `x⁻¹ = ⟨x.val.map (- ·)⟩` in `MaxTropHyper G`. -/
instance instInv [Neg G] : Inv (MaxTropHyper G) := ⟨fun x ↦ ⟨x.val.map Neg.neg⟩⟩

/-- Embedding of a finite group value `g : G` into `MaxTropHyper G`. -/
def ofVal (g : G) : MaxTropHyper G := ⟨(g : WithBot G)⟩

/-- Underlying `WithBot G` value of `0 : MaxTropHyper G` is `⊥`. -/
@[simp, grind =] theorem val_zero : (0 : MaxTropHyper G).val = ⊥ := rfl

/-- Underlying `WithBot G` value of `1 : MaxTropHyper G` is `(0 : G)`. -/
@[simp, grind =] theorem val_one [Zero G] : (1 : MaxTropHyper G).val = (0 : G) := rfl

/-- Underlying `WithBot G` value of `ofVal g` is `(g : WithBot G)`. -/
@[simp, grind =] theorem val_ofVal (g : G) : (ofVal g).val = (g : WithBot G) := by rfl

/-- Underlying `WithBot G` value of `x * y` is `x.val + y.val`. -/
@[simp, grind =] theorem val_mul [Add G] (x y : MaxTropHyper G) :
    (x * y).val = x.val + y.val := rfl

/-- Negation in `MaxTropHyper G` is the identity. -/
@[simp, grind =] theorem neg_eq_self (x : MaxTropHyper G) : -x = x := rfl

/-- `ofVal 0 = 1` in `MaxTropHyper G`. -/
@[simp, grind =] theorem ofVal_zero [Zero G] : ofVal (0 : G) = 1 := by rfl

/-- `ofVal` sends addition in `G` to multiplication in `MaxTropHyper G`. -/
@[simp, grind =] theorem ofVal_add [Add G] (a b : G) : ofVal (a + b) = ofVal a * ofVal b := by rfl

/-- `ofVal` sends negation in `G` to inversion in `MaxTropHyper G`. -/
@[simp, grind =] theorem ofVal_neg [Neg G] (a : G) : ofVal (-a) = (ofVal a)⁻¹ := by rfl

/-- Every embedded value `ofVal g` is nonzero in `MaxTropHyper G`. -/
@[simp] theorem ofVal_ne_zero (g : G) : ofVal g ≠ 0 := fun h ↦
  WithBot.coe_ne_bot (congrArg MaxTropHyper.val h)

/-- Injectivity of `ofVal : G → MaxTropHyper G`. -/
@[simp, grind =] theorem ofVal_inj {a b : G} : ofVal a = ofVal b ↔ a = b :=
  ⟨fun h ↦ WithBot.coe_inj.mp (congrArg MaxTropHyper.val h), congrArg ofVal⟩

/-- Every element of `MaxTropHyper G` is either `0` or `ofVal g` for some `g : G`. -/
theorem eq_zero_or_exists_ofVal (x : MaxTropHyper G) : x = 0 ∨ ∃ g : G, x = ofVal g := by
  rcases x with ⟨w⟩; induction w using WithBot.recBotCoe with
  | bot => exact .inl rfl | coe g => exact .inr ⟨g, rfl⟩

/-- `MonoidWithZero` structure on `MaxTropHyper G`. -/
instance instMonoidWithZero [AddMonoid G] : MonoidWithZero (MaxTropHyper G) where
  mul_assoc a b c := MaxTropHyper.ext (add_assoc a.val b.val c.val)
  one_mul a := MaxTropHyper.ext (zero_add a.val); mul_one a := MaxTropHyper.ext (add_zero a.val)
  zero_mul a := MaxTropHyper.ext (WithBot.bot_add a.val)
  mul_zero a := MaxTropHyper.ext (WithBot.add_bot a.val)

/-- `CommGroupWithZero` structure on `MaxTropHyper G`. -/
instance instCommGroupWithZero [AddCommGroup G] : CommGroupWithZero (MaxTropHyper G) where
  mul_comm a b := MaxTropHyper.ext (add_comm a.val b.val)
  exists_pair_ne := ⟨0, 1, by rw [← ofVal_zero]; exact (ofVal_ne_zero (0 : G)).symm⟩
  inv_zero := rfl
  mul_inv_cancel a ha := by
    rcases eq_zero_or_exists_ofVal a with rfl | ⟨g, rfl⟩; · exact (ha rfl).elim
    rw [← ofVal_neg, ← ofVal_add, add_neg_cancel, ofVal_zero]

/-- `ofVal` sends `ℕ`-scalar multiples in `G` to powers in `MaxTropHyper G`. -/
@[simp, grind =] theorem ofVal_nsmul [AddMonoid G] (n : ℕ) (a : G) :
    ofVal (n • a) = ofVal a ^ n := by
  induction n with | zero => simp | succ n ih => rw [succ_nsmul, ofVal_add, ih, pow_succ]

/-- `ofVal` sends `ℤ`-scalar multiples in `G` to integer powers in `MaxTropHyper G`. -/
@[simp, grind =] theorem ofVal_zsmul [AddCommGroup G] (n : ℤ) (a : G) :
    ofVal (n • a) = ofVal a ^ n := by
  cases n with
  | ofNat n => simp [ofVal_nsmul]
  | negSucc n => rw [negSucc_zsmul, ofVal_neg, ofVal_nsmul, zpow_negSucc]

/-- Partial order on `MaxTropHyper G`. -/
instance instPartialOrder [PartialOrder G] : PartialOrder (MaxTropHyper G) :=
  PartialOrder.lift val fun _ _ ↦ MaxTropHyper.ext

/-- Linear order on `MaxTropHyper G`. -/
instance instLinearOrder [LinearOrder G] : LinearOrder (MaxTropHyper G) :=
  LinearOrder.lift' val fun _ _ ↦ MaxTropHyper.ext

/-- Bottom element `⊥ = 0` on `MaxTropHyper G`. -/
instance instOrderBot [PartialOrder G] : OrderBot (MaxTropHyper G) where
  bot := 0; bot_le x := bot_le (α := WithBot G) (a := x.val)

/-- The bottom element `⊥` of `MaxTropHyper G` is `0`. -/
@[simp] theorem bot_eq_zero [PartialOrder G] : (⊥ : MaxTropHyper G) = 0 := rfl

/-- Every element of `MaxTropHyper G` satisfies `0 ≤ x`. -/
@[simp] theorem zero_le [PartialOrder G] (x : MaxTropHyper G) : 0 ≤ x := bot_le

/-- `ofVal` preserves and reflects `≤`. -/
@[simp, grind =] theorem ofVal_le_ofVal [PartialOrder G] {a b : G} : ofVal a ≤ ofVal b ↔ a ≤ b :=
  WithBot.coe_le_coe

/-- `ofVal` preserves and reflects `<`. -/
@[simp, grind =] theorem ofVal_lt_ofVal [PartialOrder G] {a b : G} : ofVal a < ofVal b ↔ a < b :=
  WithBot.coe_lt_coe

/-- Canonical order isomorphism `MaxTropHyper G ≃o WithBot G`. -/
def valOrderIso [PartialOrder G] : MaxTropHyper G ≃o WithBot G :=
  ⟨⟨val, MaxTropHyper.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

/-- Evaluation of `valOrderIso` on `x : MaxTropHyper G`. -/
@[simp, grind =] theorem valOrderIso_apply [PartialOrder G] (x : MaxTropHyper G) :
    valOrderIso x = x.val := by rfl

/-- Evaluation of `valOrderIso.symm` on `w : WithBot G`. -/
@[simp, grind =] theorem valOrderIso_symm_apply [PartialOrder G] (w : WithBot G) :
    valOrderIso.symm w = ⟨w⟩ := by rfl

end Basic

section Hypergroup
variable {G : Type*} [LinearOrder G]

/-- Tropical max-plus hyperaddition: `{z | z ≤ x}` when `x = y`, and `{max x y}` when `x ≠ y`. -/
instance instHyperAdd : HyperAdd (MaxTropHyper G) :=
  ⟨fun x y ↦ if x = y then {z | z ≤ x} else {max x y}⟩

/-- Unfolding equation for hyperaddition in `MaxTropHyper G`. -/
lemma hadd_def (x y : MaxTropHyper G) :
    HyperAdd.hadd x y = if x = y then {z | z ≤ x} else {max x y} := rfl

/-- Hyperaddition of equal elements in `MaxTropHyper G` is `{z | z ≤ x}`. -/
theorem hadd_of_eq {x y : MaxTropHyper G} (h : x = y) : HyperAdd.hadd x y = {z | z ≤ x} := by
  simp [hadd_def, h]

/-- Hyperaddition of an element with itself in `MaxTropHyper G` is `{z | z ≤ x}`. -/
@[simp, grind =] theorem hadd_self (x : MaxTropHyper G) : HyperAdd.hadd x x = {z | z ≤ x} := by
  simp [hadd_def]

/-- Hyperaddition of distinct elements in `MaxTropHyper G` is `{max x y}`. -/
theorem hadd_of_ne {x y : MaxTropHyper G} (h : x ≠ y) : HyperAdd.hadd x y = {max x y} := by
  simp [hadd_def, h]

/-- Pointwise membership characterization for hyperaddition in `MaxTropHyper G`. -/
theorem mem_hadd_iff {x y z : MaxTropHyper G} :
    z ∈ HyperAdd.hadd x y ↔ (x = y ∧ z ≤ x) ∨ (x ≠ y ∧ z = max x y) := by
  by_cases h : x = y <;> simp [hadd_def, h]

private lemma le_max_of_mem_hadd {x y z : MaxTropHyper G} (hz : z ∈ HyperAdd.hadd x y) :
    z ≤ max x y := by
  rcases mem_hadd_iff.mp hz with ⟨rfl, hzx⟩ | ⟨_, rfl⟩
  exacts [by simpa only [max_self] using hzx, le_rfl]

private lemma max_mem_hadd (x y : MaxTropHyper G) : max x y ∈ HyperAdd.hadd x y := by
  by_cases h : x = y <;> simp [hadd_def, h]

private lemma hadd_comm_aux (x y : MaxTropHyper G) : HyperAdd.hadd x y = HyperAdd.hadd y x := by
  by_cases h : x = y; · subst h; rfl
  rw [hadd_of_ne h, hadd_of_ne (Ne.symm h), max_comm]

private lemma haddRight_eq_haddLeft (A : Set (MaxTropHyper G)) (x : MaxTropHyper G) :
    haddRight A x = haddLeft x A := by
  ext w; simp [mem_haddRight_iff, mem_haddLeft_iff, hadd_comm_aux]

private lemma rev_aux {x y z : MaxTropHyper G} (hz : z ∈ HyperAdd.hadd x y) :
    x ∈ HyperAdd.hadd z y := by
  rcases mem_hadd_iff.mp hz with ⟨rfl, hzx⟩ | ⟨hne, rfl⟩
  · by_cases h : z = x; · subst h; simp
    rw [hadd_of_ne h, max_eq_right hzx]; rfl
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le, hadd_self]; exact hlt.le
    · rw [max_eq_left hgt.le, hadd_of_ne hgt.ne', max_eq_left hgt.le]; rfl

private lemma haddLeft_Iic_of_le {x m : MaxTropHyper G} (hxm : x ≤ m) :
    haddLeft x {z | z ≤ m} = {z | z ≤ m} := by
  ext w; rw [mem_haddLeft_iff]; refine ⟨fun ⟨z, hzm, hw⟩ ↦ ?_, fun hwm ↦ ?_⟩
  · exact (le_max_of_mem_hadd hw).trans (max_le hxm hzm)
  · rcases le_or_gt w x with hwx | hxw
    exacts [⟨x, hxm, by rw [hadd_self]; exact hwx⟩,
      ⟨w, hwm, by rw [hadd_of_ne hxw.ne, max_eq_right hxw.le]; rfl⟩]

private lemma haddLeft_of_gt {x : MaxTropHyper G} {A : Set (MaxTropHyper G)} (hA : A.Nonempty)
    (hgt : ∀ u ∈ A, u < x) : haddLeft x A = {x} := by
  rcases hA with ⟨u₀, hu₀⟩; ext w; simp only [mem_haddLeft_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨u, hu, hw⟩ ↦ ?_, fun hw ↦ ⟨u₀, hu₀, ?_⟩⟩
  · have hlt := hgt u hu; rwa [hadd_of_ne hlt.ne', max_eq_left hlt.le, Set.mem_singleton_iff] at hw
  · have hlt := hgt u₀ hu₀; rw [hw, hadd_of_ne hlt.ne', max_eq_left hlt.le]; rfl

private lemma hadd_assoc_of_le {a c : MaxTropHyper G} (b : MaxTropHyper G) (hac : a ≤ c) :
    haddRight (HyperAdd.hadd a b) c = haddLeft a (HyperAdd.hadd b c) := by
  rcases lt_or_eq_of_le hac with hac | rfl
  · rcases lt_trichotomy b c with hbc | rfl | hcb
    · rw [hadd_of_ne hbc.ne, max_eq_right hbc.le, haddLeft_singleton, hadd_of_ne hac.ne,
        max_eq_right hac.le, haddRight_eq_haddLeft,
        haddLeft_of_gt ⟨max a b, max_mem_hadd a b⟩ fun u hu ↦
          lt_of_le_of_lt (le_max_of_mem_hadd hu) (max_lt hac hbc)]
    · rw [hadd_of_ne hac.ne, max_eq_right hac.le, haddRight_singleton, hadd_self,
        haddLeft_Iic_of_le hac.le]
    · have hab := hac.trans hcb
      rw [hadd_of_ne hab.ne, max_eq_right hab.le, haddRight_singleton, hadd_of_ne hcb.ne',
        max_eq_left hcb.le, haddLeft_singleton, hadd_of_ne hab.ne, max_eq_right hab.le]
  · rcases lt_trichotomy a b with hab | rfl | hba
    · rw [hadd_of_ne hab.ne, max_eq_right hab.le, haddRight_singleton, hadd_of_ne hab.ne',
        max_eq_left hab.le, haddLeft_singleton, hadd_of_ne hab.ne, max_eq_right hab.le]
    · rw [hadd_self, haddRight_eq_haddLeft, haddLeft_Iic_of_le le_rfl]
    · rw [hadd_of_ne hba.ne', max_eq_left hba.le, haddRight_singleton, hadd_self,
        hadd_of_ne hba.ne, max_eq_right hba.le, haddLeft_singleton, hadd_self]

/-- `Polygroup` structure on `MaxTropHyper G` for any linear order `G`. -/
instance instPolygroup : Polygroup (MaxTropHyper G) where
  hadd_nonempty x y := by exact ⟨max x y, max_mem_hadd x y⟩
  hadd_assoc a b c := by
    rcases le_total a c with hac | hca; · exact hadd_assoc_of_le b hac
    rw [haddRight_eq_haddLeft, hadd_comm_aux a b, ← hadd_assoc_of_le b hca,
      haddRight_eq_haddLeft, hadd_comm_aux c b]
  zero_hadd x := by
    by_cases hx : (0 : MaxTropHyper G) = x; · subst hx; ext z; simp [le_antisymm_iff]
    rw [hadd_of_ne hx, max_eq_right (zero_le x)]
  hadd_zero x := by
    rw [hadd_comm_aux]
    by_cases hx : (0 : MaxTropHyper G) = x; · subst hx; ext z; simp [le_antisymm_iff]
    rw [hadd_of_ne hx, max_eq_right (zero_le x)]
  mem_hadd_rev {x y z} hz := by
    rw [neg_eq_self, neg_eq_self]
    exact ⟨rev_aux hz, hadd_comm_aux z x ▸ rev_aux (hadd_comm_aux x y ▸ hz)⟩

/-- `AddCanonicalHypergroup` structure on `MaxTropHyper G`. -/
instance instAddCanonicalHypergroup : AddCanonicalHypergroup (MaxTropHyper G) where
  hadd_comm x y := by exact hadd_comm_aux x y

private lemma haddSet_singleton_of_lt {ι : Type*} (t : Finset ι) (g : ι → MaxTropHyper G)
    (m : MaxTropHyper G) (hlt : ∀ i ∈ t, g i < m) :
    haddSet {m} (AddCanonicalHypergroup.haddFinset t g) = {m} := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t' hj ih =>
    have hjm := hlt j (Finset.mem_insert_self j t')
    rw [AddCanonicalHypergroup.haddFinset_insert hj, ← haddSet_singleton_left,
      ← AddMartyHypergroup.haddSet_assoc, haddSet_singleton_singleton,
      hadd_of_ne hjm.ne', max_eq_left hjm.le, ih fun i hi ↦ hlt i (Finset.mem_insert_of_mem hi)]

private lemma haddSet_Iic_of_le {ι : Type*} (t : Finset ι) (g : ι → MaxTropHyper G)
    (m : MaxTropHyper G) (hle : ∀ i ∈ t, g i ≤ m) :
    haddSet {z | z ≤ m} (AddCanonicalHypergroup.haddFinset t g) = {z | z ≤ m} := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t' hj ih =>
    rw [AddCanonicalHypergroup.haddFinset_insert hj, ← haddSet_singleton_left,
      ← AddMartyHypergroup.haddSet_assoc, haddSet_singleton_right, haddRight_eq_haddLeft,
      haddLeft_Iic_of_le (hle j (Finset.mem_insert_self j t')),
      ih fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)]

/-- When `g` attains a strict unique maximum on `s` at `i₀`, its hypersum equals `{g i₀}`. -/
theorem haddFinset_eq_singleton_of_unique_max {ι : Type*} {s : Finset ι}
    {g : ι → MaxTropHyper G} {i₀ : ι} (hi₀ : i₀ ∈ s) (hmax : ∀ i ∈ s, i ≠ i₀ → g i < g i₀) :
    AddCanonicalHypergroup.haddFinset s g = {g i₀} := by
  classical
  rw [← Finset.insert_erase hi₀, AddCanonicalHypergroup.haddFinset_insert (Finset.notMem_erase _ _),
    ← haddSet_singleton_left]
  exact haddSet_singleton_of_lt (s.erase i₀) g (g i₀) fun i hi ↦
    hmax i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)

/-- When the maximum of `g` on `s` is attained twice (`i₁ ≠ i₂`), its hypersum is `{z ≤ g i₁}`. -/
theorem haddFinset_eq_Iic_of_two_max {ι : Type*} {s : Finset ι} {g : ι → MaxTropHyper G}
    {i₁ i₂ : ι} (hi₁ : i₁ ∈ s) (hi₂ : i₂ ∈ s) (hne : i₁ ≠ i₂) (heq : g i₁ = g i₂)
    (hmax : ∀ i ∈ s, g i ≤ g i₁) :
    AddCanonicalHypergroup.haddFinset s g = {z | z ≤ g i₁} := by
  classical
  let t := (s.erase i₁).erase i₂
  have hs : s = insert i₁ (insert i₂ t) := by
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩), Finset.insert_erase hi₁]
  rw [hs, AddCanonicalHypergroup.haddFinset_insert (by simp [t, hne]),
    AddCanonicalHypergroup.haddFinset_insert (Finset.notMem_erase i₂ _), ← haddSet_singleton_left,
    ← haddSet_singleton_left (g i₂), ← AddMartyHypergroup.haddSet_assoc,
    haddSet_singleton_singleton, hadd_of_eq heq]
  exact haddSet_Iic_of_le t g (g i₁) fun i hi ↦
    hmax i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))

/-- Tropical bend-locus criterion: `0 ∈ AddCanonicalHypergroup.haddFinset s g` iff all terms are `0`
or the maximum on `s` is attained at two or more distinct indices. -/
theorem zero_mem_haddFinset_iff {ι : Type*} (s : Finset ι) (g : ι → MaxTropHyper G) :
    (0 : MaxTropHyper G) ∈ AddCanonicalHypergroup.haddFinset s g ↔
      (∀ i ∈ s, g i = 0) ∨
        ∃ i₁ ∈ s, ∃ i₂ ∈ s, i₁ ≠ i₂ ∧ g i₁ = g i₂ ∧ ∀ k ∈ s, g k ≤ g i₁ := by
  classical
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · by_cases hall : ∀ i ∈ s, g i = 0; · exact .inl hall
    push Not at hall; rcases hall with ⟨j, hjs, hgj⟩
    obtain ⟨i₁, hi₁s, hmax⟩ := s.exists_max_image g ⟨j, hjs⟩
    have hgi₁ : g i₁ ≠ 0 := fun h ↦ hgj (le_antisymm (h ▸ hmax j hjs) (zero_le _))
    by_cases htwo : ∃ i₂ ∈ s, i₁ ≠ i₂ ∧ g i₁ = g i₂
    · rcases htwo with ⟨i₂, hi₂s, hne, heq⟩; exact .inr ⟨i₁, hi₁s, i₂, hi₂s, hne, heq, hmax⟩
    · have huniq : ∀ i ∈ s, i ≠ i₁ → g i < g i₁ := fun i his hne ↦
        lt_of_le_of_ne (hmax i his) fun heq ↦ htwo ⟨i, his, hne.symm, heq.symm⟩
      rw [haddFinset_eq_singleton_of_unique_max hi₁s huniq, Set.mem_singleton_iff] at h0
      exact (hgi₁ h0.symm).elim
  · rintro (hall | ⟨i₁, hi₁, i₂, hi₂, hne, heq, hmax⟩)
    · rw [AddCanonicalHypergroup.haddFinset_congr rfl hall,
        AddCanonicalHypergroup.haddFinset_zero_const]; exact Set.mem_singleton 0
    · rw [haddFinset_eq_Iic_of_two_max hi₁ hi₂ hne heq hmax]; exact zero_le _
end Hypergroup

section OrderedAddCommGroup
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private lemma mul_le_mul_of_le {a b c d : MaxTropHyper G} (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d := add_le_add (α := WithBot G) hab hcd

private lemma mul_lt_mul_left_of_ne_zero {x y z : MaxTropHyper G} (hx : x ≠ 0) (hyz : y < z) :
    x * y < x * z := WithBot.add_lt_add_left (fun h ↦ hx (MaxTropHyper.ext h)) hyz

private lemma mul_hadd_aux (x y z : MaxTropHyper G) :
    (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z) := by
  by_cases hx : x = 0
  · subst hx; ext w; simp only [zero_mul, hadd_self, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hw⟩ ↦ hw ▸ le_rfl, fun hw ↦
      ⟨max y z, max_mem_hadd y z, (zero_mul (max y z)).trans (le_antisymm hw (zero_le w)).symm⟩⟩
  · have hinj : Function.Injective (x * ·) := fun a b hab ↦ by
      dsimp only at hab; rw [← inv_mul_cancel_left₀ hx a, hab, inv_mul_cancel_left₀ hx b]
    by_cases hyz : y = z
    · subst hyz; rw [hadd_self, hadd_self]; ext w
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨u, hu, hw⟩ ↦ hw ▸ mul_le_mul_of_le le_rfl hu, fun hw ↦
        ⟨x⁻¹ * w, by simpa only [inv_mul_cancel_left₀ hx y] using
          mul_le_mul_of_le (le_rfl : x⁻¹ ≤ x⁻¹) hw, mul_inv_cancel_left₀ hx w⟩⟩
    · rw [hadd_of_ne hyz, hadd_of_ne (hinj.ne hyz), Set.image_singleton]; congr 1
      rcases lt_or_gt_of_ne hyz with hlt | hgt
      exacts [by rw [max_eq_right hlt.le, max_eq_right (mul_lt_mul_left_of_ne_zero hx hlt).le],
        by rw [max_eq_left hgt.le, max_eq_left (mul_lt_mul_left_of_ne_zero hx hgt).le]]

/-- Constructive `KrasnerHyperfield` instance on `MaxTropHyper G`. -/
instance instKrasnerHyperfield : KrasnerHyperfield (MaxTropHyper G) where
  mul_hadd x y z := by exact mul_hadd_aux x y z
  hadd_mul x y z := by simpa only [mul_comm z] using mul_hadd_aux z x y

private lemma isDoublyDistributive_of_le {x y z w : MaxTropHyper G} (hyx : y ≤ x) (hwz : w ≤ z) :
    Set.image2 (· * ·) (HyperAdd.hadd x y) (HyperAdd.hadd z w) =
      haddSet (HyperAdd.hadd (x * z) (x * w)) (HyperAdd.hadd (y * z) (y * w)) := by
  refine Set.Subset.antisymm (CommKrasnerHyperring.image2_mul_hadd_subset x y z w) fun t ht ↦ ?_
  rcases mem_haddSet_iff.mp ht with ⟨p, hp, q, hq, htpq⟩
  have hp_le := (le_max_of_mem_hadd hp).trans (max_le le_rfl (mul_le_mul_of_le le_rfl hwz))
  have hq_le := (le_max_of_mem_hadd hq).trans (max_le le_rfl (mul_le_mul_of_le le_rfl hwz))
  have ht_le := (le_max_of_mem_hadd htpq).trans
    (max_le hp_le (hq_le.trans (mul_le_mul_of_le hyx le_rfl)))
  have hx_mem : x ∈ HyperAdd.hadd x y := by have h := max_mem_hadd x y; rwa [max_eq_left hyx] at h
  have hz_mem : z ∈ HyperAdd.hadd z w := by have h := max_mem_hadd z w; rwa [max_eq_left hwz] at h
  by_cases hx : x = 0
  · rw [le_antisymm (by simpa [hx] using ht_le) (zero_le t)]
    exact ⟨0, hx ▸ hx_mem, z, hz_mem, zero_mul z⟩
  by_cases hz : z = 0
  · rw [le_antisymm (by simpa [hz] using ht_le) (zero_le t)]
    exact ⟨x, hx_mem, 0, hz ▸ hz_mem, mul_zero x⟩
  by_cases hxy : x = y
  · refine ⟨t * z⁻¹, ?_, z, hz_mem, by dsimp only; rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]⟩
    rw [hadd_of_eq hxy, Set.mem_ofPred_eq]
    simpa only [mul_assoc, mul_inv_cancel₀ hz, mul_one] using
      mul_le_mul_of_le ht_le (le_rfl : z⁻¹ ≤ z⁻¹)
  by_cases hzw : z = w
  · refine ⟨x, hx_mem, x⁻¹ * t, ?_, by dsimp only; exact mul_inv_cancel_left₀ hx t⟩
    rw [hadd_of_eq hzw, Set.mem_ofPred_eq]
    simpa only [inv_mul_cancel_left₀ hx z] using mul_le_mul_of_le (le_rfl : x⁻¹ ≤ x⁻¹) ht_le
  have hxw_lt := mul_lt_mul_left_of_ne_zero hx (lt_of_le_of_ne hwz (Ne.symm hzw))
  have hyz_lt : y * z < x * z := by
    rw [mul_comm y z, mul_comm x z]
    exact mul_lt_mul_left_of_ne_zero hz (lt_of_le_of_ne hyx (Ne.symm hxy))
  rw [hadd_of_ne hxw_lt.ne', max_eq_left hxw_lt.le, Set.mem_singleton_iff] at hp
  have hq_lt := lt_of_le_of_lt hq_le hyz_lt
  rw [hp, hadd_of_ne hq_lt.ne', max_eq_left hq_lt.le, Set.mem_singleton_iff] at htpq
  exact ⟨x, hx_mem, z, hz_mem, htpq.symm⟩

/-- Every max-plus tropical hyperfield `MaxTropHyper G` is doubly distributive. -/
theorem isDoublyDistributive : CommKrasnerHyperring.IsDoublyDistributive (MaxTropHyper G) := by
  rw [CommKrasnerHyperring.isDoublyDistributive_iff]; intro x y z w
  have hzw : ∀ u v : MaxTropHyper G, v ≤ u →
      Set.image2 (· * ·) (HyperAdd.hadd u v) (HyperAdd.hadd z w) =
        haddSet (HyperAdd.hadd (u * z) (u * w)) (HyperAdd.hadd (v * z) (v * w)) := fun u v huv ↦ by
    rcases le_total w z with hwz | hzw; · exact isDoublyDistributive_of_le huv hwz
    rw [AddCanonicalHypergroup.hadd_comm z w, AddCanonicalHypergroup.hadd_comm (u * z) (u * w),
      AddCanonicalHypergroup.hadd_comm (v * z) (v * w)]
    exact isDoublyDistributive_of_le huv hzw
  rcases le_total y x with hyx | hxy; · exact hzw x y hyx
  rw [AddCanonicalHypergroup.hadd_comm x y,
    AddCanonicalHypergroup.haddSet_comm (HyperAdd.hadd (x * z) (x * w))]
  exact hzw y x hxy

end OrderedAddCommGroup

section Functoriality
variable {G₁ G₂ : Type*} [AddMonoid G₁] [LinearOrder G₁] [AddMonoid G₂] [LinearOrder G₂]

/-- Functorial lift of a strictly monotone additive homomorphism `φ : G₁ →+ G₂`. -/
def mapHom (φ : G₁ →+ G₂) (hφ : StrictMono φ) :
    HyperringHom (MaxTropHyper G₁) (MaxTropHyper G₂) where
  toFun x := ⟨x.val.map φ⟩
  map_zero' := rfl
  image_hadd_subset' x y := by
    have hf : StrictMono (fun u : MaxTropHyper G₁ ↦ (⟨u.val.map φ⟩ : MaxTropHyper G₂)) := by
      rintro ⟨a⟩ ⟨b⟩ hab
      induction a using WithBot.recBotCoe with
      | bot =>
        induction b using WithBot.recBotCoe with
        | bot => exact (lt_irrefl _ hab).elim | coe b => exact WithBot.bot_lt_coe (φ b)
      | coe a =>
        induction b using WithBot.recBotCoe with
        | bot => exact (not_lt_of_ge (zero_le _) hab).elim
        | coe b => exact WithBot.coe_lt_coe.mpr (hφ (WithBot.coe_lt_coe.mp hab))
    rintro _ ⟨z, hz, rfl⟩
    by_cases hxy : x = y
    · subst hxy; rw [hadd_self] at hz ⊢; exact hf.monotone hz
    · rw [hadd_of_ne hxy, Set.mem_singleton_iff] at hz; subst hz
      rw [hadd_of_ne (hf.injective.ne hxy), Set.mem_singleton_iff]; exact hf.monotone.map_max
  map_mul' x y := by
    rcases eq_zero_or_exists_ofVal x with rfl | ⟨a, rfl⟩; · exact (zero_mul _).symm
    rcases eq_zero_or_exists_ofVal y with rfl | ⟨b, rfl⟩; · exact (mul_zero _).symm
    exact MaxTropHyper.ext (by simp [ofVal, ← WithBot.coe_add, φ.map_add])
  map_one' := MaxTropHyper.ext (by simp [φ.map_zero])

/-- `mapHom φ hφ` maps `0` to `0`. -/
theorem mapHom_zero (φ : G₁ →+ G₂) (hφ : StrictMono φ) : mapHom φ hφ 0 = 0 := by rfl

/-- Evaluation of `mapHom φ hφ` on `ofVal g`. -/
@[simp, grind =] theorem mapHom_ofVal (φ : G₁ →+ G₂) (hφ : StrictMono φ) (g : G₁) :
    mapHom φ hφ (ofVal g) = ofVal (φ g) := by rfl

end Functoriality

end MaxTropHyper

namespace MinTropHyper

section Basic
variable {G : Type*}

/-- Zero `0 = ⟨⊤⟩` in `MinTropHyper G`. -/
instance instZero : Zero (MinTropHyper G) := ⟨⟨⊤⟩⟩

/-- One `1 = ⟨↑0⟩` in `MinTropHyper G`. -/
instance instOne [Zero G] : One (MinTropHyper G) := ⟨⟨((0 : G) : WithTop G)⟩⟩

/-- Negation `-x = x` in `MinTropHyper G`. -/
instance instNeg : Neg (MinTropHyper G) := ⟨id⟩

/-- Multiplication `x * y = ⟨x.val + y.val⟩` in `MinTropHyper G`. -/
instance instMul [Add G] : Mul (MinTropHyper G) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Inversion `x⁻¹ = ⟨x.val.map (- ·)⟩` in `MinTropHyper G`. -/
instance instInv [Neg G] : Inv (MinTropHyper G) := ⟨fun x ↦ ⟨x.val.map Neg.neg⟩⟩

/-- Partial order on `MinTropHyper G`. -/
instance instPartialOrder [PartialOrder G] : PartialOrder (MinTropHyper G) :=
  PartialOrder.lift val fun _ _ ↦ MinTropHyper.ext

/-- Linear order on `MinTropHyper G`. -/
instance instLinearOrder [LinearOrder G] : LinearOrder (MinTropHyper G) :=
  LinearOrder.lift' val fun _ _ ↦ MinTropHyper.ext

/-- Top element `⊤ = 0` on `MinTropHyper G`. -/
instance instOrderTop [PartialOrder G] : OrderTop (MinTropHyper G) where
  top := 0; le_top x := le_top (α := WithTop G) (a := x.val)

/-- Tropical min-plus hyperaddition: `{z | x ≤ z}` when `x = y`, and `{min x y}` when `x ≠ y`. -/
instance instHyperAdd [LinearOrder G] : HyperAdd (MinTropHyper G) :=
  ⟨fun x y ↦ if x = y then {z | x ≤ z} else {min x y}⟩

/-- Unfolding equation for hyperaddition in `MinTropHyper G`. -/
lemma hadd_def [LinearOrder G] (x y : MinTropHyper G) :
    HyperAdd.hadd x y = if x = y then {z | x ≤ z} else {min x y} := rfl

/-- Embedding of a finite group value `g : G` into `MinTropHyper G`. -/
def ofVal (g : G) : MinTropHyper G := ⟨(g : WithTop G)⟩

/-- Underlying `WithTop G` value of `0 : MinTropHyper G` is `⊤`. -/
@[simp, grind =] theorem val_zero : (0 : MinTropHyper G).val = ⊤ := rfl

/-- Underlying `WithTop G` value of `ofVal g` is `(g : WithTop G)`. -/
@[simp, grind =] theorem val_ofVal (g : G) : (ofVal g).val = (g : WithTop G) := by rfl

/-- Negation in `MinTropHyper G` is the identity. -/
@[simp, grind =] theorem neg_eq_self (x : MinTropHyper G) : -x = x := rfl

/-- `CommGroupWithZero` structure on `MinTropHyper G` induced by `AddCommGroup G`. -/
instance instCommGroupWithZero [AddCommGroup G] : CommGroupWithZero (MinTropHyper G) where
  mul_assoc a b c := MinTropHyper.ext (add_assoc a.val b.val c.val)
  one_mul a := MinTropHyper.ext (zero_add a.val); mul_one a := MinTropHyper.ext (add_zero a.val)
  zero_mul a := MinTropHyper.ext (WithTop.top_add a.val)
  mul_zero a := MinTropHyper.ext (WithTop.add_top a.val)
  mul_comm a b := MinTropHyper.ext (add_comm a.val b.val); inv_zero := rfl
  exists_pair_ne := ⟨0, 1, fun h ↦ WithTop.coe_ne_top (congrArg MinTropHyper.val h.symm)⟩
  mul_inv_cancel a ha := by
    rcases a with ⟨w⟩; induction w using WithTop.recTopCoe with
    | top => exact (ha rfl).elim
    | coe g =>
      exact MinTropHyper.ext (by
        change (g : WithTop G) + ((-g : G) : WithTop G) = (0 : G)
        rw [← WithTop.coe_add, add_neg_cancel])

end Basic

end MinTropHyper

private def maxToMin {G : Type*} [Neg G] : MaxTropHyper G → MinTropHyper G
  | ⟨⊥⟩ => 0 | ⟨(g : G)⟩ => MinTropHyper.ofVal (-g)

private def minToMax {G : Type*} [Neg G] : MinTropHyper G → MaxTropHyper G
  | ⟨⊤⟩ => 0 | ⟨(g : G)⟩ => MaxTropHyper.ofVal (-g)

/-- Sign-reversing Krasner isomorphism `MaxTropHyper G ≃ MinTropHyper G` (`g ↦ -g`). -/
def MaxTropHyper.equivMinTropHyper {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] : KrasnerEquiv (MaxTropHyper G) (MinTropHyper G) where
  toEquiv :=
    { toFun := maxToMin, invFun := minToMax
      left_inv := fun | ⟨⊥⟩ => rfl | ⟨(g : G)⟩ => congrArg MaxTropHyper.ofVal (neg_neg g)
      right_inv := fun | ⟨⊤⟩ => rfl | ⟨(g : G)⟩ => congrArg MinTropHyper.ofVal (neg_neg g) }
  map_zero' := rfl
  image_hadd' x y := by
    have he_inv : ∀ w : MinTropHyper G, maxToMin (minToMax w) = w :=
      fun | ⟨⊤⟩ => rfl | ⟨(g : G)⟩ => congrArg MinTropHyper.ofVal (neg_neg g)
    have hanti : ∀ {a b : MaxTropHyper G}, a ≤ b ↔ maxToMin b ≤ maxToMin a := fun {a b} ↦ by
      rcases MaxTropHyper.eq_zero_or_exists_ofVal a with rfl | ⟨ga, rfl⟩ <;>
        rcases MaxTropHyper.eq_zero_or_exists_ofVal b with rfl | ⟨gb, rfl⟩
      · exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
      · exact ⟨fun _ ↦ le_top, fun _ ↦ MaxTropHyper.zero_le _⟩
      · exact ⟨fun h ↦ (MaxTropHyper.ofVal_ne_zero ga (le_antisymm h bot_le)).elim,
          fun h ↦ (WithTop.coe_ne_top (congrArg MinTropHyper.val (top_unique h))).elim⟩
      · exact MaxTropHyper.ofVal_le_ofVal.trans
          (neg_le_neg_iff.symm.trans WithTop.coe_le_coe.symm)
    have hinj : Function.Injective (maxToMin (G := G)) :=
      fun a b h ↦ le_antisymm (hanti.mpr h.ge) (hanti.mpr h.le)
    change maxToMin '' HyperAdd.hadd x y = HyperAdd.hadd (maxToMin x) (maxToMin y)
    by_cases hxy : x = y
    · subst hxy; rw [MaxTropHyper.hadd_self, MinTropHyper.hadd_def]; simp only [↓reduceIte]
      ext w; simp only [Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨z, hz, hw⟩ ↦ hw ▸ hanti.mp hz,
        fun hw ↦ ⟨minToMax w, hanti.mpr ((he_inv w).symm ▸ hw), he_inv w⟩⟩
    · rw [MaxTropHyper.hadd_of_ne hxy, MinTropHyper.hadd_def, Set.image_singleton]
      simp only [hinj.ne hxy, ↓reduceIte]; congr 1
      rcases le_total x y with hle | hge
      exacts [by rw [max_eq_right hle, min_eq_right (hanti.mp hle)],
        by rw [max_eq_left hge, min_eq_left (hanti.mp hge)]]
  map_mul' x y := by
    rcases MaxTropHyper.eq_zero_or_exists_ofVal x with rfl | ⟨a, rfl⟩; · exact (zero_mul _).symm
    rcases MaxTropHyper.eq_zero_or_exists_ofVal y with rfl | ⟨b, rfl⟩; · exact (mul_zero _).symm
    rw [← MaxTropHyper.ofVal_add]; apply MinTropHyper.ext
    change ((-(a + b) : G) : WithTop G) = (-a : G) + (-b : G)
    rw [← WithTop.coe_add, neg_add]

/-- Action of `MaxTropHyper.equivMinTropHyper` on finite values `ofVal g`. -/
@[simp, grind =] theorem MaxTropHyper.equivMinTropHyper_ofVal {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] (g : G) :
    MaxTropHyper.equivMinTropHyper (MaxTropHyper.ofVal g) = MinTropHyper.ofVal (-g) := by rfl

/-- Action of `MaxTropHyper.equivMinTropHyper.symm` on finite values `ofVal g`. -/
@[simp, grind =] theorem MaxTropHyper.equivMinTropHyper_symm_ofVal {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] (g : G) :
    MaxTropHyper.equivMinTropHyper.symm (MinTropHyper.ofVal g) = MaxTropHyper.ofVal (-g) := by rfl

namespace MinTropHyper

section Hyperfield
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private lemma mul_hadd_aux (x y z : MinTropHyper G) :
    (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z) := by
  let e := (MaxTropHyper.equivMinTropHyper (G := G)).symm
  apply Set.image_injective.mpr (EquivLike.injective e)
  rw [e.image_hadd, e.map_mul, e.map_mul, ← NonUnitalKrasnerHyperring.mul_hadd, ← e.image_hadd,
    Set.image_image, Set.image_image]
  exact Set.image_congr fun _ _ ↦ e.map_mul _ _

/-- Constructive `KrasnerHyperfield` instance on `MinTropHyper G` via `equivMinTropHyper`. -/
instance instKrasnerHyperfield : KrasnerHyperfield (MinTropHyper G) where
  hadd_nonempty x y := by
    let e := MaxTropHyper.equivMinTropHyper (G := G)
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.image_hadd]
    exact (Polygroup.hadd_nonempty _ _).image e
  hadd_assoc a b c := by
    let e := (MaxTropHyper.equivMinTropHyper (G := G)).symm
    apply Set.image_injective.mpr (EquivLike.injective e)
    rw [← haddSet_singleton_right, ← haddSet_singleton_left, ← e.coe_toKrasnerHom,
      e.toKrasnerHom.image_haddSet, e.toKrasnerHom.image_haddSet, e.coe_toKrasnerHom, e.image_hadd,
      e.image_hadd, Set.image_singleton, Set.image_singleton, haddSet_singleton_right,
      haddSet_singleton_left]
    exact Polygroup.hadd_assoc (e a) (e b) (e c)
  zero_hadd _ := Set.image_injective.mpr
    (EquivLike.injective (MaxTropHyper.equivMinTropHyper (G := G)).symm) (by simp)
  hadd_zero _ := Set.image_injective.mpr
    (EquivLike.injective (MaxTropHyper.equivMinTropHyper (G := G)).symm) (by simp)
  mem_hadd_rev {x y z} hz := by
    let e := (MaxTropHyper.equivMinTropHyper (G := G)).symm
    rw [neg_eq_self, neg_eq_self]
    have hz' : e z ∈ HyperAdd.hadd (e x) (e y) := e.image_hadd x y ▸ ⟨z, hz, rfl⟩
    rcases Polygroup.mem_hadd_rev hz' with ⟨h1, h2⟩
    rw [MaxTropHyper.neg_eq_self, ← e.image_hadd] at h1 h2
    rcases h1 with ⟨u, hu, hux⟩; rcases h2 with ⟨v, hv, hvy⟩
    exact ⟨EquivLike.injective e hux ▸ hu, EquivLike.injective e hvy ▸ hv⟩
  hadd_comm _ _ := Set.image_injective.mpr
    (EquivLike.injective (MaxTropHyper.equivMinTropHyper (G := G)).symm)
    (by simp [AddCanonicalHypergroup.hadd_comm])
  mul_hadd x y z := by exact mul_hadd_aux x y z
  hadd_mul x y z := by simpa only [mul_comm z] using mul_hadd_aux z x y

/-- Every min-plus tropical hyperfield `MinTropHyper G` is doubly distributive. -/
theorem isDoublyDistributive : CommKrasnerHyperring.IsDoublyDistributive (MinTropHyper G) :=
  (MaxTropHyper.equivMinTropHyper (G := G)).isDoublyDistributive_iff.mp
    MaxTropHyper.isDoublyDistributive

end Hyperfield

end MinTropHyper

end Hyperstructure

/-! ### Section 4: Krull Additive Valuations as Tropical Hyperring Homomorphisms -/

namespace AddValuation

section TropicalBridge
variable {R G : Type*} [Ring R] [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private def toMinTropHyperHom (v : AddValuation R (WithTop G)) :
    Hyperstructure.HyperringHom (DiscreteHyper R) (Hyperstructure.MinTropHyper G) where
  toFun x := ⟨v x.val⟩
  map_zero' := Hyperstructure.MinTropHyper.ext v.map_zero
  image_hadd_subset' := by
    rintro ⟨x⟩ ⟨y⟩ _ ⟨z, hz, rfl⟩; rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff] at hz; subst hz
    rw [Hyperstructure.MinTropHyper.hadd_def]
    by_cases hxy : (⟨v x⟩ : Hyperstructure.MinTropHyper G) = ⟨v y⟩
    · have hv : v x = v y := congrArg Hyperstructure.MinTropHyper.val hxy
      simp only [hxy, ↓reduceIte, Set.mem_ofPred_eq]
      exact (min_self (v y)).symm.trans_le (hv ▸ v.map_add x y)
    · have hv : v x ≠ v y := fun h ↦ hxy (Hyperstructure.MinTropHyper.ext h)
      simp only [hxy, ↓reduceIte, Set.mem_singleton_iff]
      rcases le_total (v x) (v y) with hle | hge
      · have hle' : (⟨v x⟩ : Hyperstructure.MinTropHyper G) ≤ ⟨v y⟩ := hle
        rw [min_eq_left hle', v.map_add_of_distinct_val hv, min_eq_left hle]
      · have hge' : (⟨v y⟩ : Hyperstructure.MinTropHyper G) ≤ ⟨v x⟩ := hge
        rw [min_eq_right hge', v.map_add_of_distinct_val hv, min_eq_right hge]
  map_mul' x y := Hyperstructure.MinTropHyper.ext (v.map_mul x.val y.val)
  map_one' := Hyperstructure.MinTropHyper.ext v.map_one

/-- Canonical unital Krasner hyperring homomorphism `DiscreteHyper R → MaxTropHyper G` attached to a
Krull additive valuation `v : AddValuation R (WithTop G)`. -/
noncomputable def toMaxTropHyperHom (v : AddValuation R (WithTop G)) :
    Hyperstructure.HyperringHom (DiscreteHyper R) (Hyperstructure.MaxTropHyper G) :=
  Hyperstructure.MaxTropHyper.equivMinTropHyper.symm.toHyperringHom.comp (toMinTropHyperHom v)

private lemma toMaxTropHyperHom_mk (v : AddValuation R (WithTop G)) (x : R) :
    v.toMaxTropHyperHom ⟨x⟩ = Hyperstructure.MaxTropHyper.equivMinTropHyper.symm ⟨v x⟩ := by
  simp only [toMaxTropHyperHom, Hyperstructure.HyperringHom.comp_apply,
    KrasnerEquiv.toHyperringHom_apply]; rfl

/-- `v.toMaxTropHyperHom` maps `0` to `0`. -/
theorem toMaxTropHyperHom_zero (v : AddValuation R (WithTop G)) :
    v.toMaxTropHyperHom 0 = 0 := v.toMaxTropHyperHom.map_zero

/-- Kernel characterization of `v.toMaxTropHyperHom`: `v.toMaxTropHyperHom ⟨x⟩ = 0 ↔ v x = ⊤`. -/
@[simp, grind =] theorem toMaxTropHyperHom_eq_zero_iff (v : AddValuation R (WithTop G)) {x : R} :
    v.toMaxTropHyperHom ⟨x⟩ = 0 ↔ v x = ⊤ := by
  let e := Hyperstructure.MaxTropHyper.equivMinTropHyper (G := G)
  rw [toMaxTropHyperHom_mk, ← e.symm.map_zero, (EquivLike.injective e.symm).eq_iff]
  exact ⟨congrArg Hyperstructure.MinTropHyper.val, Hyperstructure.MinTropHyper.ext⟩

/-- Value-group fiber characterization: `v.toMaxTropHyperHom ⟨x⟩ = ofVal g ↔ v x = -g`. -/
@[simp, grind =] theorem toMaxTropHyperHom_eq_ofVal_iff (v : AddValuation R (WithTop G)) {x : R}
    {g : G} : v.toMaxTropHyperHom ⟨x⟩ = Hyperstructure.MaxTropHyper.ofVal g ↔
      v x = ((-g : G) : WithTop G) := by
  let e := Hyperstructure.MaxTropHyper.equivMinTropHyper (G := G)
  rw [toMaxTropHyperHom_mk, ← e.symm_apply_apply (Hyperstructure.MaxTropHyper.ofVal g),
    (EquivLike.injective e.symm).eq_iff, Hyperstructure.MaxTropHyper.equivMinTropHyper_ofVal]
  exact ⟨congrArg Hyperstructure.MinTropHyper.val, Hyperstructure.MinTropHyper.ext⟩

/-- `v.toMaxTropHyperHom` is surjective if and only if `v` is surjective onto `WithTop G`. -/
@[simp] theorem toMaxTropHyperHom_surjective_iff (v : AddValuation R (WithTop G)) :
    Function.Surjective v.toMaxTropHyperHom ↔ Function.Surjective v := by
  refine ⟨fun hsurj w ↦ ?_, fun hsurj y ↦ ?_⟩
  · induction w using WithTop.recTopCoe with
    | top => exact ⟨0, v.map_zero⟩
    | coe g =>
      obtain ⟨⟨x⟩, hx⟩ := hsurj (Hyperstructure.MaxTropHyper.ofVal (-g))
      exact ⟨x, by simpa using (v.toMaxTropHyperHom_eq_ofVal_iff (x := x) (g := -g)).mp hx⟩
  · rcases Hyperstructure.MaxTropHyper.eq_zero_or_exists_ofVal y with rfl | ⟨g, rfl⟩
    · exact ⟨0, v.toMaxTropHyperHom.map_zero⟩
    · obtain ⟨x, hx⟩ := hsurj ((-g : G) : WithTop G)
      exact ⟨⟨x⟩, v.toMaxTropHyperHom_eq_ofVal_iff.mpr hx⟩

end TropicalBridge

end AddValuation
