/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Hyperstructure.Multiring

/-!
# General Marshall Quotients of Multirings and Commutative Rings

This module develops Marshall's multiplicative submonoid quotient `A / S` (`MarshallQuotient S`)
for any multiring `A` and any multiplicative submonoid `S : Submonoid A` (not necessarily
consisting of units), together with its specialization to unit subgroups of commutative rings and
functoriality under `RingEquiv` and `Pi` products. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Marshall's congruence relation and quotient (`marshallRel`, `marshallSetoid`,
   `MarshallQuotient`)**: the relation `a ~_S b ↔ ∃ s ∈ S, ∃ t ∈ S, a * s = b * t` on any
   `[MulOneClass A]`, equivalence properties over `[CommMonoid A]`, quotient carrier
   `MarshallQuotient S`, canonical projection `MarshallQuotient.mk S`, elimination principles
   (`ind`, `ind₂`, `ind₃`), equality characterization `mk_eq_mk_iff`, and absorption
   `mk_mul_mem_eq`.
2. **Quotient `Multiring` structure and canonical morphisms (`MarshallQuotient.instMultiring`,
   `MarshallQuotient.mkInclHom`, `MarshallQuotient.botKrasnerEquiv`)**: well-defined quotient
   operations (`0`, `1`, `-`, `*`, and `HyperAdd.hadd`), characterizations `mem_hadd_mk_iff` and
   `mk_add_mem_hadd`, full `AddCanonicalHypergroup` and `Multiring` instances using only weak
   distributivity (`Multiring.mem_hadd_mul_of_mem`), the surjective unital `KrasnerInclHom`
   `mkInclHom S`, and the discrete isomorphism `botKrasnerEquiv` at `S = ⊥`.
3. **Unit-subgroup specialization and `KrasnerQuotient` bridge
   (`Subgroup.toDiscreteHyperSubmonoid`, `MarshallQuotient.krasnerQuotientEquiv`)**: embedding of
   `N : Subgroup Rˣ` as a submonoid of `DiscreteHyper R`, simplified equality and hyperaddition
   characterizations, Krasner isomorphism `krasnerQuotientEquiv N` onto `KrasnerQuotient N`,
   diamond-free `CommKrasnerHyperring` upgrade `instCommKrasnerHyperringOfUnitSubgroup`,
   unit/zero characterizations, and `Nontrivial` preservation.
4. **Ring-equivalence and product functoriality (`MarshallQuotient.piEquiv`,
   `MarshallQuotient.ringEquivCongr`)**: `KrasnerEquiv` transport across `RingEquiv`s into
   products `∀ i, Rᵢ i` and single-ring equivalences `R ≃+* R'` with matching submonoids.
5. **Concrete non-unit submonoid witness (`Submonoid.powers (⟨2⟩ : DiscreteHyper ℤ)`)**:
   explicit proof that `2 : ℤ` is not a unit while `mk S ⟨2⟩ = 1`, `mk S ⟨1⟩ ≠ 0`,
   `mk S ⟨3⟩ ∈ HyperAdd.hadd (1 : MarshallQuotient S) 1`, and `mk S ⟨3⟩ ≠ 1`, yielding
   `exists_marshallQuotient_nonUnit_submonoid`.

## Main definitions

- `marshallRel`, `marshallSetoid`, `MarshallQuotient`, `MarshallQuotient.mk`: Marshall's
  submonoid congruence, setoid, quotient carrier, and canonical projection.
- `MarshallQuotient.instZero`, `MarshallQuotient.instOne`, `MarshallQuotient.instNeg`,
  `MarshallQuotient.instHyperAdd`, `MarshallQuotient.instMul`,
  `MarshallQuotient.instCommMonoidWithZero`, `MarshallQuotient.instAddCanonicalHypergroup`,
  `MarshallQuotient.instMultiring`: quotient multiring operations and typeclass instances.
- `MarshallQuotient.mkInclHom`, `MarshallQuotient.botKrasnerEquiv`: canonical inclusion morphism
  and trivial-submonoid Krasner equivalence.
- `Subgroup.toDiscreteHyperSubmonoid`, `MarshallQuotient.krasnerQuotientEquiv`,
  `MarshallQuotient.instCommKrasnerHyperringOfUnitSubgroup`: unit-subgroup submonoid, Krasner
  quotient isomorphism, and commutative Krasner hyperring upgrade.
- `MarshallQuotient.piEquiv`, `MarshallQuotient.ringEquivCongr`: product and ring-isomorphism
  functoriality for `MarshallQuotient`.

## Main results

- `MarshallQuotient.mk_eq_mk_iff`, `MarshallQuotient.mk_mul_mem_eq`,
  `MarshallQuotient.mem_hadd_mk_iff`, `MarshallQuotient.mk_add_mem_hadd`: equality, absorption,
  and hyperaddition characterizations in `MarshallQuotient S`.
- `MarshallQuotient.mk_eq_mk_iff_of_unitSubgroup`,
  `MarshallQuotient.mem_hadd_mk_iff_of_unitSubgroup`,
  `MarshallQuotient.isUnit_mk_iff_of_unitSubgroup`,
  `MarshallQuotient.mk_eq_zero_iff_of_unitSubgroup`,
  `MarshallQuotient.instNontrivialOfUnitSubgroup`: specialized unit-subgroup criteria and
  nontriviality.
- `marshallQuotientIntPowersTwo_not_isUnit_two`, `marshallQuotientIntPowersTwo_mk_two`,
  `marshallQuotientIntPowersTwo_mk_one_ne_zero`,
  `marshallQuotientIntPowersTwo_mk_three_mem_hadd`,
  `marshallQuotientIntPowersTwo_mk_three_ne_one`, `exists_marshallQuotient_nonUnit_submonoid`:
  concrete witness of a nontrivial Marshall quotient by a non-unit submonoid with genuinely
  multivalued `1 + 1`.

## References

- Murray Marshall, *Real reduced multirings and multifields*, Journal of Pure and Applied Algebra
  **205** (2006), no. 2, 452–468, `doi:10.1016/j.jpaa.2005.07.011`.
- Marc Krasner, *A class of hyperrings and hyperfields*, International Journal of Mathematics and
  Mathematical Sciences **6** (1983), no. 2, 307–311, `doi:10.1155/s0161171283000265`.
- Piergiulio Corsini and Violeta Leoreanu, *Applications of Hyperstructure Theory*, Advances in
  Mathematics, vol. 5, Springer, 2003, `doi:10.1007/978-1-4757-3714-1`.
- David Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics, vol. 150, Springer-Verlag, New York, 1995, `doi:10.1007/978-1-4612-5350-1`.
* Lucas Colucci, Mathuzalem Ferreira de Lima, Kaique Matias de Andrade Roberto, *Marshall
  Quotients of the Rings $\mathbb Z/n\mathbb Z$*, arXiv:2608.22435 (2026) (source licensed under
  CC BY 4.0).

## Tags

hyperstructure, multiring, Marshall quotient, Krasner hyperring, multiplicative submonoid
-/

public section

/-! ### Section 1: Marshall Submonoid Relation, Setoid, and Quotient Carrier -/

section MarshallRelation
variable {A : Type*} [MulOneClass A]

/-- Marshall's multiplicative submonoid relation `a ~_S b`: `a` and `b` agree after right
multiplication by suitable elements of `S : Submonoid A` (`∃ s ∈ S, ∃ t ∈ S, a * s = b * t`). -/
@[expose] def marshallRel (S : Submonoid A) (a b : A) : Prop :=
  ∃ s ∈ S, ∃ t ∈ S, a * s = b * t

/-- Definitional unfolding of `marshallRel`. -/
lemma marshallRel_def (S : Submonoid A) (a b : A) :
    marshallRel S a b = ∃ s ∈ S, ∃ t ∈ S, a * s = b * t := rfl

/-- Characterization of `marshallRel S a b` by common right multiples in `S`. -/
@[grind =] lemma marshallRel_iff {S : Submonoid A} {a b : A} :
    marshallRel S a b ↔ ∃ s ∈ S, ∃ t ∈ S, a * s = b * t := Iff.rfl

/-- Reflexivity of `marshallRel S` witnessed by `1 ∈ S`. -/
lemma marshallRel_refl (S : Submonoid A) (a : A) : marshallRel S a a :=
  ⟨1, S.one_mem, 1, S.one_mem, rfl⟩

/-- Symmetry of `marshallRel S`. -/
lemma marshallRel_symm {S : Submonoid A} {a b : A} (h : marshallRel S a b) :
    marshallRel S b a := by
  rcases h with ⟨s, hs, t, ht, hst⟩
  exact ⟨t, ht, s, hs, hst.symm⟩

end MarshallRelation

section MarshallSetoid
variable {A : Type*} [CommMonoid A]

/-- Transitivity of `marshallRel S` in a commutative monoid `A`. -/
lemma marshallRel_trans {S : Submonoid A} {a b c : A}
    (hab : marshallRel S a b) (hbc : marshallRel S b c) : marshallRel S a c := by
  rcases hab with ⟨s₁, hs₁, t₁, ht₁, h₁⟩
  rcases hbc with ⟨s₂, hs₂, t₂, ht₂, h₂⟩
  refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, t₂ * t₁, S.mul_mem ht₂ ht₁, ?_⟩
  rw [← mul_assoc, h₁, mul_right_comm, h₂, mul_assoc]

/-- Setoid on `A` induced by Marshall's submonoid congruence `marshallRel S`. -/
@[expose] def marshallSetoid (S : Submonoid A) : Setoid A :=
  ⟨marshallRel S, marshallRel_refl S, marshallRel_symm, marshallRel_trans⟩

/-- Marshall's multiplicative quotient `A / S` of a commutative monoid (or multiring) `A` modulo
a multiplicative submonoid `S : Submonoid A`. -/
@[expose] def MarshallQuotient (S : Submonoid A) : Type _ := Quotient (marshallSetoid S)

end MarshallSetoid

namespace MarshallQuotient

section QuotientAPI
variable {A : Type*} [CommMonoid A]

/-- Canonical projection `A → MarshallQuotient S` sending `x` to its `S`-congruence class. -/
@[expose] def mk (S : Submonoid A) (x : A) : MarshallQuotient S := Quotient.mk'' x

/-- Definitional unfolding of `MarshallQuotient.mk`. -/
lemma mk_def (S : Submonoid A) (x : A) : mk S x = Quotient.mk'' x := rfl

/-- Elimination principle for `MarshallQuotient S` through `MarshallQuotient.mk S`. -/
@[elab_as_elim] protected theorem ind {S : Submonoid A} {P : MarshallQuotient S → Prop}
    (h : ∀ x : A, P (mk S x)) (q : MarshallQuotient S) : P q := Quotient.ind h q

/-- Binary elimination principle for `MarshallQuotient S` through `MarshallQuotient.mk S`. -/
@[elab_as_elim] protected theorem ind₂ {S : Submonoid A}
    {P : MarshallQuotient S → MarshallQuotient S → Prop}
    (h : ∀ x y : A, P (mk S x) (mk S y)) (q₁ q₂ : MarshallQuotient S) : P q₁ q₂ :=
  Quotient.ind₂ h q₁ q₂

/-- Ternary elimination principle for `MarshallQuotient S` through `MarshallQuotient.mk S`. -/
@[elab_as_elim] protected theorem ind₃ {S : Submonoid A}
    {P : MarshallQuotient S → MarshallQuotient S → MarshallQuotient S → Prop}
    (h : ∀ x y z : A, P (mk S x) (mk S y) (mk S z)) (q₁ q₂ q₃ : MarshallQuotient S) :
    P q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ h

/-- The canonical projection `MarshallQuotient.mk S` is surjective. -/
theorem mk_surjective (S : Submonoid A) : Function.Surjective (mk S) := Quotient.mk''_surjective

/-- Congruence equality in `MarshallQuotient S`:
`mk S x = mk S y ↔ ∃ s ∈ S, ∃ t ∈ S, x * s = y * t`. -/
@[grind =] theorem mk_eq_mk_iff {S : Submonoid A} {x y : A} :
    mk S x = mk S y ↔ ∃ s ∈ S, ∃ t ∈ S, x * s = y * t := Quotient.eq''

/-- Multiplying on the right by any element `s ∈ S` preserves the `MarshallQuotient S` class. -/
theorem mk_mul_mem_eq {S : Submonoid A} {s : A} (hs : s ∈ S) (x : A) :
    mk S (x * s) = mk S x :=
  mk_eq_mk_iff.mpr ⟨1, S.one_mem, s, hs, mul_one (x * s)⟩

end QuotientAPI

/-! ### Section 2: `Multiring` Structure, Canonical Inclusion, and Trivial-Submonoid Equivalence -/

section CommMonoidOps
variable {A : Type*} [CommMonoid A]

/-- Multiplicative identity `1 = mk S 1` on `MarshallQuotient S`. -/
instance instOne (S : Submonoid A) : One (MarshallQuotient S) := ⟨mk S 1⟩

/-- The congruence class of `1 : A` is `1` in `MarshallQuotient S`. -/
@[simp, grind =] theorem mk_one (S : Submonoid A) : mk S (1 : A) = 1 := rfl

/-- Well-defined quotient multiplication `mk S x * mk S y = mk S (x * y)` on
`MarshallQuotient S`. -/
instance instMul (S : Submonoid A) : Mul (MarshallQuotient S) where
  mul := Quotient.map₂' (· * ·) fun x₁ x₂ ⟨s₁, hs₁, t₁, ht₁, hx⟩ y₁ y₂ ⟨s₂, hs₂, t₂, ht₂, hy⟩ ↦ by
    refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, t₁ * t₂, S.mul_mem ht₁ ht₂, ?_⟩
    calc
      x₁ * y₁ * (s₁ * s₂) = (x₁ * s₁) * (y₁ * s₂) := by ac_rfl
      _ = (x₂ * t₁) * (y₂ * t₂) := by rw [hx, hy]
      _ = x₂ * y₂ * (t₁ * t₂) := by ac_rfl

/-- Quotient multiplication on classes: `mk S x * mk S y = mk S (x * y)`. -/
@[simp, grind =] theorem mk_mul (S : Submonoid A) (x y : A) :
    mk S x * mk S y = mk S (x * y) := rfl

end CommMonoidOps

section CommMonoidWithZeroOps
variable {A : Type*} [CommMonoidWithZero A]

/-- Scalar zero `0 = mk S 0` on `MarshallQuotient S`. -/
instance instZero (S : Submonoid A) : Zero (MarshallQuotient S) := ⟨mk S 0⟩

/-- The congruence class of `0 : A` is `0` in `MarshallQuotient S`. -/
@[simp, grind =] theorem mk_zero (S : Submonoid A) : mk S (0 : A) = 0 := rfl

/-- Commutative monoid-with-zero structure on `MarshallQuotient S` for any `CommMonoidWithZero A`
and `S : Submonoid A`. -/
instance instCommMonoidWithZero (S : Submonoid A) :
    CommMonoidWithZero (MarshallQuotient S) where
  mul_assoc := MarshallQuotient.ind₃ fun a b c ↦ by simp only [mk_mul, mul_assoc]
  one_mul := MarshallQuotient.ind fun a ↦ by simp only [← mk_one S, mk_mul, one_mul]
  mul_one := MarshallQuotient.ind fun a ↦ by simp only [← mk_one S, mk_mul, mul_one]
  zero_mul := MarshallQuotient.ind fun a ↦ by simp only [← mk_zero S, mk_mul, zero_mul]
  mul_zero := MarshallQuotient.ind fun a ↦ by simp only [← mk_zero S, mk_mul, mul_zero]
  mul_comm := MarshallQuotient.ind₂ fun a b ↦ by simp only [mk_mul, mul_comm]
  npow n := Quotient.map' (· ^ n) fun x₁ x₂ ⟨s, hs, t, ht, hst⟩ ↦
    ⟨s ^ n, S.pow_mem hs n, t ^ n, S.pow_mem ht n, by rw [← mul_pow, ← mul_pow, hst]⟩
  npow_zero := MarshallQuotient.ind fun a ↦ by
    change mk S (a ^ 0) = 1; simp only [pow_zero, mk_one]
  npow_succ n := MarshallQuotient.ind fun a ↦ by
    change mk S (a ^ (n + 1)) = mk S (a ^ n) * mk S a; rw [pow_succ, mk_mul]

end CommMonoidWithZeroOps

section MultiringStructure
variable {A : Type*} [Multiring A]

/-- Well-defined unary negation `-mk S x = mk S (-x)` on `MarshallQuotient S`, proved via
`Multiring.neg_mul`. -/
instance instNeg (S : Submonoid A) : Neg (MarshallQuotient S) where
  neg := Quotient.map' (- ·) fun _ _ ⟨s, hs, t, ht, hst⟩ ↦
    ⟨s, hs, t, ht, by rw [Multiring.neg_mul, Multiring.neg_mul, hst]⟩

/-- Negating the class of `x` yields the class of `-x`. -/
@[simp, grind =] theorem neg_mk (S : Submonoid A) (x : A) : -mk S x = mk S (-x) := rfl

/-- Marshall hyperaddition on `MarshallQuotient S`, well-defined using only weak distributivity
`Multiring.mem_hadd_mul_of_mem`. -/
instance instHyperAdd (S : Submonoid A) : HyperAdd (MarshallQuotient S) where
  hadd := Quotient.lift₂
    (fun a b : A ↦ {q | ∃ s ∈ S, ∃ t ∈ S, ∃ v ∈ S, ∃ c : A,
      c * v ∈ HyperAdd.hadd (a * s) (b * t) ∧ q = mk S c})
    fun _ _ _ _ ha hb ↦ by
      have hsub : ∀ {x₁ x₂ y₁ y₂ : A}, marshallRel S x₁ x₂ → marshallRel S y₁ y₂ →
          {q : MarshallQuotient S | ∃ s ∈ S, ∃ t ∈ S, ∃ v ∈ S, ∃ c : A,
            c * v ∈ HyperAdd.hadd (x₁ * s) (y₁ * t) ∧ q = mk S c} ⊆
            {q : MarshallQuotient S | ∃ s ∈ S, ∃ t ∈ S, ∃ v ∈ S, ∃ c : A,
              c * v ∈ HyperAdd.hadd (x₂ * s) (y₂ * t) ∧ q = mk S c} := by
        rintro x₁ x₂ y₁ y₂ ⟨sx, hsx, tx, htx, hx⟩ ⟨sy, hsy, ty, hty, hy⟩
          q ⟨s, hs, t, ht, v, hv, c, hc, rfl⟩
        refine ⟨tx * s * sy, S.mul_mem (S.mul_mem htx hs) hsy,
          ty * t * sx, S.mul_mem (S.mul_mem hty ht) hsx,
          v * sx * sy, S.mul_mem (S.mul_mem hv hsx) hsy, c, ?_, rfl⟩
        have hm := Multiring.mem_hadd_mul_of_mem (z := sx * sy) hc
        have hl : c * v * (sx * sy) = c * (v * sx * sy) := by ac_rfl
        have hx' : x₁ * s * (sx * sy) = x₂ * (tx * s * sy) := by
          calc x₁ * s * (sx * sy) = x₁ * sx * (s * sy) := by ac_rfl
            _ = x₂ * (tx * s * sy) := by rw [hx]; ac_rfl
        have hy' : y₁ * t * (sx * sy) = y₂ * (ty * t * sx) := by
          calc y₁ * t * (sx * sy) = y₁ * sy * (t * sx) := by ac_rfl
            _ = y₂ * (ty * t * sx) := by rw [hy]; ac_rfl
        rwa [hl, hx', hy'] at hm
      exact Set.Subset.antisymm (hsub ha hb) (hsub (marshallRel_symm ha) (marshallRel_symm hb))

/-- Membership characterization for hyperaddition in `MarshallQuotient S`:
`mk S c ∈ mk S a + mk S b ↔ ∃ s ∈ S, ∃ t ∈ S, ∃ v ∈ S, c * v ∈ a * s + b * t`. -/
@[grind =] theorem mem_hadd_mk_iff {S : Submonoid A} {a b c : A} :
    mk S c ∈ HyperAdd.hadd (mk S a) (mk S b) ↔
      ∃ s ∈ S, ∃ t ∈ S, ∃ v ∈ S, c * v ∈ HyperAdd.hadd (a * s) (b * t) := by
  change mk S c ∈ {q : MarshallQuotient S | ∃ s ∈ S, ∃ t ∈ S, ∃ v ∈ S, ∃ d : A,
    d * v ∈ HyperAdd.hadd (a * s) (b * t) ∧ q = mk S d} ↔ _
  simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨s, hs, t, ht, v, hv, d, hd, hmk⟩
    rcases mk_eq_mk_iff.mp hmk with ⟨p, hp, q, hq, hcpq⟩
    refine ⟨s * q, S.mul_mem hs hq, t * q, S.mul_mem ht hq, p * v, S.mul_mem hp hv, ?_⟩
    have hm := Multiring.mem_hadd_mul_of_mem (z := q) hd
    have hl : d * v * q = c * (p * v) := by
      calc
        d * v * q = (d * q) * v := by ac_rfl
        _ = (c * p) * v := by rw [hcpq]
        _ = c * (p * v) := mul_assoc c p v
    rwa [hl, mul_assoc a s q, mul_assoc b t q] at hm
  · rintro ⟨s, hs, t, ht, v, hv, hc⟩; exact ⟨s, hs, t, ht, v, hv, c, hc, rfl⟩

/-- Any element of `HyperAdd.hadd a b` in `A` projects into `HyperAdd.hadd (mk S a) (mk S b)`. -/
theorem mk_add_mem_hadd (S : Submonoid A) {a b c : A} (hc : c ∈ HyperAdd.hadd a b) :
    mk S c ∈ HyperAdd.hadd (mk S a) (mk S b) :=
  mem_hadd_mk_iff.mpr ⟨1, S.one_mem, 1, S.one_mem, 1, S.one_mem, by simpa only [mul_one] using hc⟩

private lemma haddRight_subset_haddLeft (S : Submonoid A) (a b c : A) :
    haddRight (HyperAdd.hadd (mk S a) (mk S b)) (mk S c) ⊆
      haddLeft (mk S a) (HyperAdd.hadd (mk S b) (mk S c)) := by
  intro q hq
  refine MarshallQuotient.ind (fun w hw ↦ ?_) q hq
  rw [mem_haddRight_iff] at hw
  rcases hw with ⟨q₁, hq₁, hqw⟩
  revert hq₁ hqw
  refine MarshallQuotient.ind (fun d hd₁ hdw ↦ ?_) q₁
  rcases mem_hadd_mk_iff.mp hd₁ with ⟨s₁, hs₁, t₁, ht₁, v₁, hv₁, hd_mem⟩
  rcases mem_hadd_mk_iff.mp hdw with ⟨s₂, hs₂, t₂, ht₂, v₂, hv₂, hw_mem⟩
  -- Step 1: Scale both ambient hyperaddition witnesses to match `d * s₂ * v₁`.
  have h1 := Multiring.mem_hadd_mul_of_mem (z := s₂) hd_mem
  have h2 := Multiring.mem_hadd_mul_of_mem (z := v₁) hw_mem
  rw [mul_right_comm d v₁ s₂, mul_assoc a, mul_assoc b] at h1
  rw [mul_assoc w, mul_assoc c] at h2
  -- Step 2: Reassociate in `A` via `Polygroup.hadd_assoc` and project back to `MarshallQuotient S`.
  have h_right : w * (v₂ * v₁) ∈
      haddRight (HyperAdd.hadd (a * (s₁ * s₂)) (b * (t₁ * s₂))) (c * (t₂ * v₁)) :=
    mem_haddRight_iff.mpr ⟨d * s₂ * v₁, h1, h2⟩
  rw [Polygroup.hadd_assoc, mem_haddLeft_iff] at h_right
  rcases h_right with ⟨e, he, hwe⟩
  refine mem_haddLeft_iff.mpr ⟨mk S e,
    mem_hadd_mk_iff.mpr ⟨t₁ * s₂, S.mul_mem ht₁ hs₂, t₂ * v₁, S.mul_mem ht₂ hv₁,
      1, S.one_mem, by simpa only [mul_one] using he⟩,
    mem_hadd_mk_iff.mpr ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, 1, S.one_mem,
      v₂ * v₁, S.mul_mem hv₂ hv₁, by simpa only [mul_one] using hwe⟩⟩

/-- Canonical hypergroup structure on `MarshallQuotient S` for any `Multiring A` and any
`S : Submonoid A`. -/
instance instAddCanonicalHypergroup (S : Submonoid A) :
    AddCanonicalHypergroup (MarshallQuotient S) :=
  -- Step 1: Verify commutativity and additive identity on quotient representatives.
  have hcomm : ∀ x y : MarshallQuotient S, HyperAdd.hadd x y = HyperAdd.hadd y x :=
    MarshallQuotient.ind₂ fun a b ↦ by
      ext q; refine MarshallQuotient.ind (fun c ↦ ?_) q
      simp only [mem_hadd_mk_iff]
      exact ⟨fun ⟨s, hs, t, ht, v, hv, hc⟩ ↦
          ⟨t, ht, s, hs, v, hv, by rwa [AddCanonicalHypergroup.hadd_comm]⟩,
        fun ⟨t, ht, s, hs, v, hv, hc⟩ ↦
          ⟨s, hs, t, ht, v, hv, by rwa [AddCanonicalHypergroup.hadd_comm]⟩⟩
  have hzero : ∀ q : MarshallQuotient S, HyperAdd.hadd (0 : MarshallQuotient S) q = {q} :=
    MarshallQuotient.ind fun a ↦ by
      ext q; refine MarshallQuotient.ind (fun c ↦ ?_) q
      simp only [Set.mem_singleton_iff, ← mk_zero S, mem_hadd_mk_iff, zero_mul,
        Polygroup.zero_hadd, mk_eq_mk_iff]
      exact ⟨fun ⟨_, _, t, ht, v, hv, hc⟩ ↦ ⟨v, hv, t, ht, hc⟩,
        fun ⟨v, hv, t, ht, hc⟩ ↦ ⟨1, S.one_mem, t, ht, v, hv, hc⟩⟩
  -- Step 2: Assemble nonemptiness, two-sided associativity (via commutativity), and reversibility.
  { hadd_nonempty := MarshallQuotient.ind₂ fun a b ↦
      let ⟨c, hc⟩ := Polygroup.hadd_nonempty a b
      ⟨mk S c, mk_add_mem_hadd S hc⟩
    hadd_assoc := MarshallQuotient.ind₃ fun a b c ↦ by
      refine Set.Subset.antisymm (haddRight_subset_haddLeft S a b c) fun q hq ↦ ?_
      rw [mem_haddLeft_iff] at hq; rcases hq with ⟨e, he, hqe⟩
      have hq' : q ∈ haddRight (HyperAdd.hadd (mk S c) (mk S b)) (mk S a) :=
        mem_haddRight_iff.mpr ⟨e, by rwa [hcomm], by rwa [hcomm]⟩
      have hq'' := haddRight_subset_haddLeft S c b a hq'
      rw [mem_haddLeft_iff] at hq''; rcases hq'' with ⟨u, hu, hqu⟩
      exact mem_haddRight_iff.mpr ⟨u, by rwa [hcomm], by rwa [hcomm]⟩
    zero_hadd := hzero
    hadd_zero := fun q ↦ (hcomm q 0).trans (hzero q)
    mem_hadd_rev := fun {qx qy qz} hz ↦ by
      revert hz
      refine MarshallQuotient.ind₃ (fun a b c hc ↦ ?_) qx qy qz
      rcases mem_hadd_mk_iff.mp hc with ⟨s, hs, t, ht, v, hv, hcv⟩
      obtain ⟨ha, hb⟩ := Polygroup.mem_hadd_rev hcv
      rw [← Multiring.neg_mul] at ha hb
      exact ⟨by rw [neg_mk]; exact mem_hadd_mk_iff.mpr ⟨v, hv, t, ht, s, hs, ha⟩,
        by rw [neg_mk]; exact mem_hadd_mk_iff.mpr ⟨s, hs, v, hv, t, ht, hb⟩⟩
    hadd_comm := hcomm }

/-- Full `Multiring` structure on `MarshallQuotient S` for any `Multiring A` and any
`S : Submonoid A`. -/
instance instMultiring (S : Submonoid A) : Multiring (MarshallQuotient S) :=
  { instAddCanonicalHypergroup S, instCommMonoidWithZero S with
    hadd_mul_subset := fun qx qy qz ↦ by
      revert qx qy qz
      refine MarshallQuotient.ind₃ (fun a b d ↦ ?_)
      rintro q' ⟨q, hq, rfl⟩
      revert hq
      refine MarshallQuotient.ind (fun c hc ↦ ?_) q
      rcases mem_hadd_mk_iff.mp hc with ⟨s, hs, t, ht, v, hv, hcv⟩
      have hm := Multiring.mem_hadd_mul_of_mem (z := d) hcv
      rw [mul_right_comm c v d, mul_right_comm a s d, mul_right_comm b t d] at hm
      exact mem_hadd_mk_iff.mpr ⟨s, hs, t, ht, v, hv, hm⟩ }

section MultiringDiamondChecks
example (S : Submonoid A) :
    (instMultiring S).toAddCanonicalHypergroup = instAddCanonicalHypergroup S := rfl

example (S : Submonoid A) :
    (instMultiring S).toCommMonoidWithZero = instCommMonoidWithZero S := rfl

example (S : Submonoid A) : (instMultiring S).toZero = instZero S := rfl

example (S : Submonoid A) : (instMultiring S).toOne = instOne S := rfl

example (S : Submonoid A) : (instMultiring S).toMul = instMul S := rfl

example (S : Submonoid A) : (instMultiring S).toNeg = instNeg S := rfl

example (S : Submonoid A) : (instMultiring S).toHyperAdd = instHyperAdd S := rfl
end MultiringDiamondChecks

/-- Canonical surjective unital `KrasnerInclHom` from `A` onto `MarshallQuotient S`. -/
@[expose] def mkInclHom (S : Submonoid A) : KrasnerInclHom A (MarshallQuotient S) where
  toFun := mk S
  map_zero' := mk_zero S
  image_hadd_subset' _ _ := by
    rintro _ ⟨z, hz, rfl⟩; exact mk_add_mem_hadd S hz
  map_mul' x y := (mk_mul S x y).symm

/-- Definitional unfolding of `MarshallQuotient.mkInclHom`. -/
lemma mkInclHom_def (S : Submonoid A) :
    mkInclHom S =
      ⟨⟨mk S, mk_zero S, fun _ _ ↦ by rintro _ ⟨z, hz, rfl⟩; exact mk_add_mem_hadd S hz⟩,
       fun x y ↦ (mk_mul S x y).symm⟩ := rfl

/-- Evaluation of `MarshallQuotient.mkInclHom S` at an element `x : A`. -/
@[simp, grind =] theorem mkInclHom_apply (S : Submonoid A) (x : A) :
    mkInclHom S x = mk S x := rfl

/-- `MarshallQuotient.mkInclHom S` preserves the multiplicative identity `1`. -/
theorem mkInclHom_one (S : Submonoid A) : mkInclHom S 1 = 1 := rfl

/-- `MarshallQuotient.mkInclHom S` is surjective. -/
theorem mkInclHom_surjective (S : Submonoid A) : Function.Surjective (mkInclHom S) :=
  mk_surjective S

/-- At the trivial submonoid `⊥ : Submonoid A`, `MarshallQuotient ⊥` is canonically isomorphic as a
multiring (`KrasnerEquiv`) to `A`. -/
@[expose] def botKrasnerEquiv : KrasnerEquiv (MarshallQuotient (⊥ : Submonoid A)) A where
  toFun := Quotient.lift (fun x : A ↦ x) fun _ _ ⟨s, hs, t, ht, hxy⟩ ↦ by
    simpa only [Submonoid.mem_bot.mp hs, Submonoid.mem_bot.mp ht, mul_one] using hxy
  invFun := mk (⊥ : Submonoid A)
  left_inv := MarshallQuotient.ind fun _ ↦ rfl
  right_inv _ := rfl
  map_zero' := rfl
  image_hadd' := MarshallQuotient.ind₂ fun x y ↦ by
    let f : MarshallQuotient (⊥ : Submonoid A) → A :=
      Quotient.lift (fun z : A ↦ z) fun _ _ ⟨s, hs, t, ht, hxy⟩ ↦ by
        simpa only [Submonoid.mem_bot.mp hs, Submonoid.mem_bot.mp ht, mul_one] using hxy
    have hf : ∀ z : A, f (mk (⊥ : Submonoid A) z) = z := fun _ ↦ rfl
    change f '' HyperAdd.hadd (mk (⊥ : Submonoid A) x) (mk (⊥ : Submonoid A) y) =
      HyperAdd.hadd (f (mk (⊥ : Submonoid A) x)) (f (mk (⊥ : Submonoid A) y))
    rw [hf, hf]
    ext z; simp only [Set.mem_image]; constructor
    · rintro ⟨q, hq, hqz⟩; revert hq hqz
      refine MarshallQuotient.ind (fun w hw hwz ↦ ?_) q
      rw [hf] at hwz
      rcases mem_hadd_mk_iff.mp hw with ⟨s, hs, t, ht, v, hv, hmem⟩
      rw [hwz] at hmem
      simpa only [Submonoid.mem_bot.mp hs, Submonoid.mem_bot.mp ht, Submonoid.mem_bot.mp hv,
        mul_one] using hmem
    · intro hz; exact ⟨mk (⊥ : Submonoid A) z, mk_add_mem_hadd (⊥ : Submonoid A) hz, rfl⟩
  map_mul' := MarshallQuotient.ind₂ fun _ _ ↦ rfl

/-- Forward evaluation of `MarshallQuotient.botKrasnerEquiv` on a quotient class. -/
@[simp, grind =] theorem botKrasnerEquiv_mk (x : A) :
    botKrasnerEquiv (mk (⊥ : Submonoid A) x) = x := rfl

/-- Inverse evaluation of `MarshallQuotient.botKrasnerEquiv` on an element of `A`. -/
@[simp, grind =] theorem botKrasnerEquiv_symm_apply (x : A) :
    botKrasnerEquiv.symm x = mk (⊥ : Submonoid A) x := rfl

end MultiringStructure

end MarshallQuotient

/-! ### Section 3: `DiscreteHyper` Unit-Subgroup Specialization and `KrasnerQuotient` Bridge -/

section UnitSubgroupDef

/-- Submonoid of `DiscreteHyper R` consisting of wrapped units belonging to `N : Subgroup Rˣ`. -/
@[expose] def Subgroup.toDiscreteHyperSubmonoid {R : Type*} [Monoid R] (N : Subgroup Rˣ) :
    Submonoid (DiscreteHyper R) where
  carrier := {x : DiscreteHyper R | ∃ u ∈ N, x.val = (u : R)}
  one_mem' := ⟨1, N.one_mem, by simp⟩
  mul_mem' := by
    rintro x y ⟨u, hu, hxu⟩ ⟨v, hv, hyv⟩
    exact ⟨u * v, N.mul_mem hu hv, by rw [DiscreteHyper.val_mul, hxu, hyv, Units.val_mul]⟩

/-- Membership characterization for `Subgroup.toDiscreteHyperSubmonoid`. -/
@[grind =] theorem Subgroup.mem_toDiscreteHyperSubmonoid_iff {R : Type*} [Monoid R]
    {N : Subgroup Rˣ} {x : DiscreteHyper R} :
    x ∈ N.toDiscreteHyperSubmonoid ↔ ∃ u ∈ N, x.val = (u : R) := Iff.rfl

end UnitSubgroupDef

namespace MarshallQuotient

private lemma mem_discreteHyper_hadd_mul_iff {R : Type*} [CommRing R] (a b c s t v : R) :
    ((⟨c⟩ : DiscreteHyper R) * ⟨v⟩) ∈
        HyperAdd.hadd ((⟨a⟩ : DiscreteHyper R) * ⟨s⟩) ((⟨b⟩ : DiscreteHyper R) * ⟨t⟩) ↔
      c * v = a * s + b * t := by
  rw [← DiscreteHyper.mk_mul, ← DiscreteHyper.mk_mul, ← DiscreteHyper.mk_mul,
    DiscreteHyper.hadd_mk, Set.mem_singleton_iff, DiscreteHyper.mk.injEq]

private lemma mem_hadd_mk_discreteHyper_iff {R : Type*} [CommRing R]
    {S : Submonoid (DiscreteHyper R)} {a b c : R} :
    mk S ⟨c⟩ ∈ HyperAdd.hadd (mk S ⟨a⟩) (mk S ⟨b⟩) ↔
      ∃ s t v : R, (⟨s⟩ : DiscreteHyper R) ∈ S ∧ (⟨t⟩ : DiscreteHyper R) ∈ S ∧
        (⟨v⟩ : DiscreteHyper R) ∈ S ∧ c * v = a * s + b * t := by
  rw [mem_hadd_mk_iff]; constructor
  · rintro ⟨⟨s⟩, hs, ⟨t⟩, ht, ⟨v⟩, hv, hcv⟩
    exact ⟨s, t, v, hs, ht, hv, (mem_discreteHyper_hadd_mul_iff a b c s t v).mp hcv⟩
  · rintro ⟨s, t, v, hs, ht, hv, hcv⟩
    exact ⟨⟨s⟩, hs, ⟨t⟩, ht, ⟨v⟩, hv, (mem_discreteHyper_hadd_mul_iff a b c s t v).mpr hcv⟩

section UnitSubgroupBridge
variable {R : Type*} [CommRing R]

/-- Congruence equality in `MarshallQuotient N.toDiscreteHyperSubmonoid` coincides with right
unit-orbit equality modulo `N`. -/
theorem mk_eq_mk_iff_of_unitSubgroup {N : Subgroup Rˣ} {a b : R} :
    mk N.toDiscreteHyperSubmonoid ⟨a⟩ = mk N.toDiscreteHyperSubmonoid ⟨b⟩ ↔
      ∃ u ∈ N, b = a * (u : R) := by
  rw [mk_eq_mk_iff]; constructor
  · rintro ⟨s, hs, t, ht, hst⟩
    rcases Subgroup.mem_toDiscreteHyperSubmonoid_iff.mp hs with ⟨u, hu, hsu⟩
    rcases Subgroup.mem_toDiscreteHyperSubmonoid_iff.mp ht with ⟨v, hv, htv⟩
    have hval := congrArg DiscreteHyper.val hst
    rw [DiscreteHyper.val_mul, DiscreteHyper.val_mul, hsu, htv] at hval
    refine ⟨u * v⁻¹, N.mul_mem hu (N.inv_mem hv), ?_⟩
    calc
      b = (b * (v : R)) * ((v⁻¹ : Rˣ) : R) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (a * (u : R)) * ((v⁻¹ : Rˣ) : R) := by rw [hval]
      _ = a * ((u * v⁻¹ : Rˣ) : R) := by rw [mul_assoc, Units.val_mul]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨(u : R)⟩, ⟨u, hu, rfl⟩, 1, Submonoid.one_mem _, ?_⟩
    exact DiscreteHyper.ext (by simp)

/-- Hyperaddition membership characterization in `MarshallQuotient N.toDiscreteHyperSubmonoid`:
`mk _ ⟨c⟩ ∈ mk _ ⟨a⟩ + mk _ ⟨b⟩ ↔ ∃ u ∈ N, ∃ v ∈ N, ∃ w ∈ N, c * w = a * u + b * v`. -/
theorem mem_hadd_mk_iff_of_unitSubgroup {N : Subgroup Rˣ} {a b c : R} :
    mk N.toDiscreteHyperSubmonoid ⟨c⟩ ∈
        HyperAdd.hadd (mk N.toDiscreteHyperSubmonoid ⟨a⟩) (mk N.toDiscreteHyperSubmonoid ⟨b⟩) ↔
      ∃ u ∈ N, ∃ v ∈ N, ∃ w ∈ N, c * (w : R) = a * (u : R) + b * (v : R) := by
  rw [mem_hadd_mk_discreteHyper_iff]; constructor
  · rintro ⟨s, t, z, hs, ht, hz, hmem⟩
    rcases Subgroup.mem_toDiscreteHyperSubmonoid_iff.mp hs with ⟨u, hu, hsu⟩
    rcases Subgroup.mem_toDiscreteHyperSubmonoid_iff.mp ht with ⟨v, hv, htv⟩
    rcases Subgroup.mem_toDiscreteHyperSubmonoid_iff.mp hz with ⟨w, hw, hzw⟩
    change s = (u : R) at hsu; change t = (v : R) at htv; change z = (w : R) at hzw
    exact ⟨u, hu, v, hv, w, hw, by rwa [← hsu, ← htv, ← hzw]⟩
  · rintro ⟨u, hu, v, hv, w, hw, hc⟩
    exact ⟨u, v, w, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, ⟨w, hw, rfl⟩, hc⟩

/-- Canonical Krasner hyperring isomorphism between the Marshall quotient modulo
`N.toDiscreteHyperSubmonoid` and Krasner's unit-orbit quotient `KrasnerQuotient N`. -/
@[expose] def krasnerQuotientEquiv (N : Subgroup Rˣ) :
    KrasnerEquiv (MarshallQuotient N.toDiscreteHyperSubmonoid) (KrasnerQuotient N) where
  toFun := Quotient.lift (fun x : DiscreteHyper R ↦ KrasnerQuotient.mk N x.val) fun x y hxy ↦
    KrasnerQuotient.mk_eq_mk_iff.mpr
      (mk_eq_mk_iff_of_unitSubgroup.mp (Quotient.sound hxy))
  invFun := Quotient.lift (fun a : R ↦ mk N.toDiscreteHyperSubmonoid ⟨a⟩) fun a b hab ↦
    mk_eq_mk_iff_of_unitSubgroup.mpr (krasnerOrbitRel_iff.mp hab)
  left_inv := MarshallQuotient.ind fun _ ↦ rfl
  right_inv := KrasnerQuotient.ind fun _ ↦ rfl
  map_zero' := rfl
  image_hadd' := MarshallQuotient.ind₂ fun x y ↦ by
    rcases x with ⟨a⟩; rcases y with ⟨b⟩
    let f : MarshallQuotient N.toDiscreteHyperSubmonoid → KrasnerQuotient N :=
      Quotient.lift (fun z : DiscreteHyper R ↦ KrasnerQuotient.mk N z.val) fun z₁ z₂ hz ↦
        KrasnerQuotient.mk_eq_mk_iff.mpr
          (mk_eq_mk_iff_of_unitSubgroup.mp (Quotient.sound hz))
    have hf : ∀ d : R, f (mk N.toDiscreteHyperSubmonoid ⟨d⟩) = KrasnerQuotient.mk N d :=
      fun _ ↦ rfl
    change f '' HyperAdd.hadd (mk N.toDiscreteHyperSubmonoid ⟨a⟩)
        (mk N.toDiscreteHyperSubmonoid ⟨b⟩) =
      HyperAdd.hadd (f (mk N.toDiscreteHyperSubmonoid ⟨a⟩))
        (f (mk N.toDiscreteHyperSubmonoid ⟨b⟩))
    rw [hf, hf]; ext q; refine KrasnerQuotient.ind (fun c ↦ ?_) q
    simp only [Set.mem_image, KrasnerQuotient.mem_hadd_mk_iff]; constructor
    · rintro ⟨q', hq', hqc⟩; revert hq' hqc
      refine MarshallQuotient.ind (fun w hw hwc ↦ ?_) q'
      rcases w with ⟨d⟩; rw [hf] at hwc
      rcases KrasnerQuotient.mk_eq_mk_iff.mp hwc with ⟨r, hr, hcr⟩
      rcases mem_hadd_mk_iff_of_unitSubgroup.mp hw with ⟨u, hu, v, hv, s, hs, hd⟩
      refine ⟨u * s⁻¹ * r, N.mul_mem (N.mul_mem hu (N.inv_mem hs)) hr,
        v * s⁻¹ * r, N.mul_mem (N.mul_mem hv (N.inv_mem hs)) hr, ?_⟩
      calc c = (d * ((s : R) * ((s⁻¹ : Rˣ) : R))) * (r : R) := by rw [Units.mul_inv, mul_one, hcr]
        _ = a * ((u * s⁻¹ * r : Rˣ) : R) + b * ((v * s⁻¹ * r : Rˣ) : R) := by
          rw [← mul_assoc d, hd]; simp only [Units.val_mul, add_mul, mul_assoc]
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨mk N.toDiscreteHyperSubmonoid ⟨a * (u : R) + b * (v : R)⟩,
        mem_hadd_mk_iff_of_unitSubgroup.mpr ⟨u, hu, v, hv, 1, N.one_mem, mul_one _⟩, rfl⟩
  map_mul' := MarshallQuotient.ind₂ fun _ _ ↦ rfl

/-- Forward evaluation of `MarshallQuotient.krasnerQuotientEquiv N` on a class `mk _ ⟨a⟩`. -/
@[simp, grind =] theorem krasnerQuotientEquiv_mk (N : Subgroup Rˣ) (a : R) :
    krasnerQuotientEquiv N (mk N.toDiscreteHyperSubmonoid ⟨a⟩) = KrasnerQuotient.mk N a := rfl

/-- Inverse evaluation of `MarshallQuotient.krasnerQuotientEquiv N` on a coset class
`KrasnerQuotient.mk N a`. -/
@[simp, grind =] theorem krasnerQuotientEquiv_symm_mk (N : Subgroup Rˣ) (a : R) :
    (krasnerQuotientEquiv N).symm (KrasnerQuotient.mk N a) =
      mk N.toDiscreteHyperSubmonoid ⟨a⟩ := rfl

/-- `MarshallQuotient.krasnerQuotientEquiv N` preserves the multiplicative identity `1`. -/
theorem krasnerQuotientEquiv_one (N : Subgroup Rˣ) :
    krasnerQuotientEquiv N 1 = 1 := rfl

/-- Commutative unital Krasner hyperring structure on `MarshallQuotient N.toDiscreteHyperSubmonoid`
for any `N : Subgroup Rˣ`, sharing the exact `AddCanonicalHypergroup` and `CommMonoidWithZero`
instances of `MarshallQuotient.instMultiring` without typeclass diamonds. -/
instance instCommKrasnerHyperringOfUnitSubgroup (N : Subgroup Rˣ) :
    CommKrasnerHyperring (MarshallQuotient N.toDiscreteHyperSubmonoid) :=
  let hadd_mul_fn : ∀ x y z : MarshallQuotient N.toDiscreteHyperSubmonoid,
      (· * z) '' HyperAdd.hadd x y = HyperAdd.hadd (x * z) (y * z) := fun x y z ↦ by
    let e := krasnerQuotientEquiv N
    calc (· * z) '' HyperAdd.hadd x y
        = (· * z) '' (e.symm '' HyperAdd.hadd (e x) (e y)) := by
          rw [e.symm.image_hadd, e.symm_apply_apply, e.symm_apply_apply]
      _ = e.symm '' ((· * e z) '' HyperAdd.hadd (e x) (e y)) := by
          rw [Set.image_image, Set.image_image]
          exact Set.image_congr fun q _ ↦ by rw [e.symm.map_mul, e.symm_apply_apply]
      _ = e.symm '' HyperAdd.hadd (e x * e z) (e y * e z) := by
          rw [NonUnitalKrasnerHyperring.hadd_mul]
      _ = HyperAdd.hadd (x * z) (y * z) := by
          rw [e.symm.image_hadd, e.symm.map_mul, e.symm.map_mul, e.symm_apply_apply,
            e.symm_apply_apply, e.symm_apply_apply]
  { instAddCanonicalHypergroup N.toDiscreteHyperSubmonoid,
    instCommMonoidWithZero N.toDiscreteHyperSubmonoid with
    mul_hadd := fun x y z ↦ by simpa only [mul_comm x] using hadd_mul_fn y z x
    hadd_mul := hadd_mul_fn }

section UnitSubgroupDiamondChecks
example (N : Subgroup Rˣ) :
    (instCommKrasnerHyperringOfUnitSubgroup N).toAddCanonicalHypergroup =
      (instMultiring N.toDiscreteHyperSubmonoid).toAddCanonicalHypergroup := rfl

example (N : Subgroup Rˣ) :
    (instCommKrasnerHyperringOfUnitSubgroup N).toCommMonoidWithZero =
      (instMultiring N.toDiscreteHyperSubmonoid).toCommMonoidWithZero := rfl

example (N : Subgroup Rˣ) :
    CommKrasnerHyperring.toMultiring (MarshallQuotient N.toDiscreteHyperSubmonoid) =
      instMultiring N.toDiscreteHyperSubmonoid := rfl

example (N : Subgroup Rˣ) :
    (inferInstance : AddCanonicalHypergroup (MarshallQuotient N.toDiscreteHyperSubmonoid)) =
      (instMultiring N.toDiscreteHyperSubmonoid).toAddCanonicalHypergroup := rfl

example (N : Subgroup Rˣ) :
    (inferInstance : CommMonoidWithZero (MarshallQuotient N.toDiscreteHyperSubmonoid)) =
      (instMultiring N.toDiscreteHyperSubmonoid).toCommMonoidWithZero := rfl
end UnitSubgroupDiamondChecks

/-- An element `mk N.toDiscreteHyperSubmonoid ⟨a⟩` is a unit in the Marshall quotient if and only
if `a` is a unit in `R`. -/
theorem isUnit_mk_iff_of_unitSubgroup {N : Subgroup Rˣ} {a : R} :
    IsUnit (mk N.toDiscreteHyperSubmonoid ⟨a⟩) ↔ IsUnit a := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := isUnit_iff_exists_inv.mp h
    revert hq
    refine MarshallQuotient.ind (fun y hy ↦ ?_) q
    rcases y with ⟨b⟩
    rw [mk_mul, ← DiscreteHyper.mk_mul, ← mk_one N.toDiscreteHyperSubmonoid,
      ← DiscreteHyper.mk_one, mk_eq_mk_iff_of_unitSubgroup] at hy
    rcases hy with ⟨u, _, hu⟩
    exact isUnit_iff_exists_inv.mpr ⟨b * (u : R), by rw [← mul_assoc, ← hu]⟩
  · intro h
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
    exact isUnit_iff_exists_inv.mpr ⟨mk N.toDiscreteHyperSubmonoid ⟨b⟩, by
      rw [mk_mul, ← DiscreteHyper.mk_mul, hb, DiscreteHyper.mk_one, mk_one]⟩

/-- The zero class in `MarshallQuotient N.toDiscreteHyperSubmonoid` is `{0}`:
`mk N.toDiscreteHyperSubmonoid ⟨a⟩ = 0 ↔ a = 0`. -/
@[simp, grind =] theorem mk_eq_zero_iff_of_unitSubgroup {N : Subgroup Rˣ} {a : R} :
    mk N.toDiscreteHyperSubmonoid ⟨a⟩ = 0 ↔ a = 0 := by
  rw [← mk_zero N.toDiscreteHyperSubmonoid, ← DiscreteHyper.mk_zero,
    mk_eq_mk_iff_of_unitSubgroup]
  constructor
  · rintro ⟨u, -, hu⟩
    exact Eq.symm (by simpa [mul_assoc] using congrArg (· * ((u⁻¹ : Rˣ) : R)) hu)
  · rintro rfl; exact ⟨1, N.one_mem, by simp⟩

/-- Over any nontrivial commutative ring `R`, `MarshallQuotient N.toDiscreteHyperSubmonoid` is
nontrivial for every unit subgroup `N : Subgroup Rˣ`. -/
instance instNontrivialOfUnitSubgroup [Nontrivial R] (N : Subgroup Rˣ) :
    Nontrivial (MarshallQuotient N.toDiscreteHyperSubmonoid) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (mk_eq_zero_iff_of_unitSubgroup.mp h)⟩⟩

end UnitSubgroupBridge

/-! ### Section 4: `RingEquiv` and `Pi` Product Functoriality on `MarshallQuotient` -/

section Functoriality

private lemma pi_rel_of_eq {R : Type*} [CommRing R] {ι : Type*} {Rᵢ : ι → Type*}
    [∀ i, CommRing (Rᵢ i)] (e : R ≃+* ∀ i, Rᵢ i) (S : Submonoid (DiscreteHyper R))
    (Sᵢ : ∀ i, Submonoid (DiscreteHyper (Rᵢ i)))
    (heS : ∀ u : R, (⟨u⟩ : DiscreteHyper R) ∈ S ↔ ∀ i, (⟨e u i⟩ : DiscreteHyper (Rᵢ i)) ∈ Sᵢ i)
    {f g : ∀ i, Rᵢ i} (h : ∀ i, mk (Sᵢ i) ⟨f i⟩ = mk (Sᵢ i) ⟨g i⟩) :
    mk S ⟨e.symm f⟩ = mk S ⟨e.symm g⟩ := by
  classical
  have hst : ∀ i, ∃ s t : Rᵢ i, (⟨s⟩ : DiscreteHyper (Rᵢ i)) ∈ Sᵢ i ∧
      (⟨t⟩ : DiscreteHyper (Rᵢ i)) ∈ Sᵢ i ∧ f i * s = g i * t := fun i ↦ by
    obtain ⟨s, hs, t, ht, hfg⟩ := mk_eq_mk_iff.mp (h i)
    exact ⟨s.val, t.val, hs, ht, congrArg DiscreteHyper.val hfg⟩
  choose s t hs ht hfg using hst
  have hsS : (⟨e.symm s⟩ : DiscreteHyper R) ∈ S :=
    (heS (e.symm s)).mpr fun i ↦ by simpa only [RingEquiv.apply_symm_apply] using hs i
  have htS : (⟨e.symm t⟩ : DiscreteHyper R) ∈ S :=
    (heS (e.symm t)).mpr fun i ↦ by simpa only [RingEquiv.apply_symm_apply] using ht i
  refine mk_eq_mk_iff.mpr ⟨⟨e.symm s⟩, hsS, ⟨e.symm t⟩, htS, DiscreteHyper.ext ?_⟩
  change e.symm f * e.symm s = e.symm g * e.symm t
  rw [← map_mul, ← map_mul]
  exact congrArg e.symm (funext hfg)

/-- Product functoriality on `MarshallQuotient`: any ring isomorphism `e : R ≃+* ∀ i, Rᵢ i`
sending a submonoid `S ≤ DiscreteHyper R` onto the coordinatewise preimage of `Sᵢ` induces a
`KrasnerEquiv` between `MarshallQuotient S` and `∀ i, MarshallQuotient (Sᵢ i)`. -/
@[expose] noncomputable def piEquiv {R : Type*} [CommRing R] {ι : Type*} {Rᵢ : ι → Type*}
    [∀ i, CommRing (Rᵢ i)] (e : R ≃+* ∀ i, Rᵢ i) (S : Submonoid (DiscreteHyper R))
    (Sᵢ : ∀ i, Submonoid (DiscreteHyper (Rᵢ i)))
    (heS : ∀ u : R, (⟨u⟩ : DiscreteHyper R) ∈ S ↔ ∀ i, (⟨e u i⟩ : DiscreteHyper (Rᵢ i)) ∈ Sᵢ i) :
    KrasnerEquiv (MarshallQuotient S) (∀ i, MarshallQuotient (Sᵢ i)) where
  toFun := Quotient.lift (fun (x : DiscreteHyper R) i ↦ mk (Sᵢ i) ⟨e x.val i⟩) fun x y hxy ↦
    funext fun i ↦ by
      obtain ⟨s, hs, t, ht, hst⟩ := mk_eq_mk_iff.mp (Quotient.sound hxy)
      refine mk_eq_mk_iff.mpr ⟨⟨e s.val i⟩, (heS s.val).mp hs i, ⟨e t.val i⟩,
        (heS t.val).mp ht i, DiscreteHyper.ext ?_⟩
      simpa only [DiscreteHyper.val_mul, map_mul, Pi.mul_apply] using
        congrArg (fun r ↦ e r i) (congrArg DiscreteHyper.val hst)
  invFun q := mk S ⟨e.symm fun i ↦ (Quotient.out (q i)).val⟩
  left_inv := MarshallQuotient.ind fun x ↦ by
    change mk S ⟨e.symm fun i ↦ (Quotient.out (mk (Sᵢ i) ⟨e x.val i⟩)).val⟩ = mk S x
    have hx : mk S x = mk S ⟨e.symm (e x.val)⟩ :=
      congrArg (mk S) (DiscreteHyper.ext (e.symm_apply_apply x.val).symm)
    rw [hx]
    exact pi_rel_of_eq e S Sᵢ heS fun i ↦ Quotient.out_eq (mk (Sᵢ i) ⟨e x.val i⟩)
  right_inv q := funext fun i ↦ by
    change mk (Sᵢ i) ⟨e (e.symm fun j ↦ (Quotient.out (q j)).val) i⟩ = q i
    simp only [RingEquiv.apply_symm_apply]
    exact Quotient.out_eq (q i)
  map_zero' := funext fun i ↦ by
    change mk (Sᵢ i) ⟨e 0 i⟩ = 0; simp only [map_zero, Pi.zero_apply, DiscreteHyper.mk_zero,
      mk_zero]
  image_hadd' := MarshallQuotient.ind₂ fun x y ↦ by
    rcases x with ⟨a⟩; rcases y with ⟨b⟩
    let Φ : MarshallQuotient S → ∀ i, MarshallQuotient (Sᵢ i) :=
      Quotient.lift (fun (z : DiscreteHyper R) i ↦ mk (Sᵢ i) ⟨e z.val i⟩) fun z₁ z₂ hz ↦
        funext fun i ↦ by
          obtain ⟨s, hs, t, ht, hst⟩ := mk_eq_mk_iff.mp (Quotient.sound hz)
          refine mk_eq_mk_iff.mpr ⟨⟨e s.val i⟩, (heS s.val).mp hs i, ⟨e t.val i⟩,
            (heS t.val).mp ht i, DiscreteHyper.ext ?_⟩
          simpa only [DiscreteHyper.val_mul, map_mul, Pi.mul_apply] using
            congrArg (fun r ↦ e r i) (congrArg DiscreteHyper.val hst)
    have hΦ : ∀ c : R, Φ (mk S ⟨c⟩) = fun i ↦ mk (Sᵢ i) ⟨e c i⟩ := fun _ ↦ rfl
    change Φ '' HyperAdd.hadd (mk S ⟨a⟩) (mk S ⟨b⟩) =
      HyperAdd.hadd (Φ (mk S ⟨a⟩)) (Φ (mk S ⟨b⟩))
    rw [hΦ, hΦ]
    ext q; simp only [Set.mem_image, Pi.mem_hadd_iff]; constructor
    -- Step 1: Forward inclusion via coordinatewise projection of a global witness in `S`.
    · rintro ⟨q', hq', rfl⟩; revert hq'
      refine MarshallQuotient.ind (fun w hw i ↦ ?_) q'
      rcases w with ⟨c⟩
      rcases mem_hadd_mk_discreteHyper_iff.mp hw with ⟨s, t, v, hs, ht, hv, hcv⟩
      refine mem_hadd_mk_discreteHyper_iff.mpr
        ⟨e s i, e t i, e v i, (heS s).mp hs i, (heS t).mp ht i, (heS v).mp hv i, ?_⟩
      simpa only [map_mul, map_add, Pi.mul_apply, Pi.add_apply] using congrArg (fun r ↦ e r i) hcv
    -- Step 2: Reverse inclusion via coordinatewise choice and pullback along `e.symm`.
    · intro hq
      classical
      have hex : ∀ i, ∃ c s t v : Rᵢ i, (⟨s⟩ : DiscreteHyper (Rᵢ i)) ∈ Sᵢ i ∧
          (⟨t⟩ : DiscreteHyper (Rᵢ i)) ∈ Sᵢ i ∧ (⟨v⟩ : DiscreteHyper (Rᵢ i)) ∈ Sᵢ i ∧
          c * v = e a i * s + e b i * t ∧ q i = mk (Sᵢ i) ⟨c⟩ := fun i ↦ by
        obtain ⟨c₀, hc₀⟩ := mk_surjective (Sᵢ i) (q i); rcases c₀ with ⟨c⟩
        have hqi := hq i; rw [← hc₀] at hqi
        obtain ⟨s, t, v, hs, ht, hv, hcv⟩ := mem_hadd_mk_discreteHyper_iff.mp hqi
        exact ⟨c, s, t, v, hs, ht, hv, hcv, hc₀.symm⟩
      choose c s t v hs ht hv hcv hqc using hex
      have hsS : (⟨e.symm s⟩ : DiscreteHyper R) ∈ S :=
        (heS (e.symm s)).mpr fun i ↦ by simpa only [RingEquiv.apply_symm_apply] using hs i
      have htS : (⟨e.symm t⟩ : DiscreteHyper R) ∈ S :=
        (heS (e.symm t)).mpr fun i ↦ by simpa only [RingEquiv.apply_symm_apply] using ht i
      have hvS : (⟨e.symm v⟩ : DiscreteHyper R) ∈ S :=
        (heS (e.symm v)).mpr fun i ↦ by simpa only [RingEquiv.apply_symm_apply] using hv i
      refine ⟨mk S ⟨e.symm c⟩, mem_hadd_mk_discreteHyper_iff.mpr
          ⟨e.symm s, e.symm t, e.symm v, hsS, htS, hvS, ?_⟩, ?_⟩
      · have heq : c * v = e a * s + e b * t := funext hcv
        simpa only [map_mul, map_add, RingEquiv.symm_apply_apply] using congrArg e.symm heq
      · rw [hΦ]; exact funext fun i ↦ by simpa only [RingEquiv.apply_symm_apply] using (hqc i).symm
  map_mul' := MarshallQuotient.ind₂ fun x y ↦ funext fun i ↦ by
    change mk (Sᵢ i) ⟨e (x.val * y.val) i⟩ =
      mk (Sᵢ i) ⟨e x.val i⟩ * mk (Sᵢ i) ⟨e y.val i⟩
    simp only [map_mul, Pi.mul_apply, mk_mul, DiscreteHyper.mk_mul]

/-- Forward evaluation of `MarshallQuotient.piEquiv` on a class `mk S ⟨a⟩`. -/
@[simp, grind =] theorem piEquiv_mk {R : Type*} [CommRing R] {ι : Type*} {Rᵢ : ι → Type*}
    [∀ i, CommRing (Rᵢ i)] (e : R ≃+* ∀ i, Rᵢ i) (S : Submonoid (DiscreteHyper R))
    (Sᵢ : ∀ i, Submonoid (DiscreteHyper (Rᵢ i)))
    (heS : ∀ u : R, (⟨u⟩ : DiscreteHyper R) ∈ S ↔ ∀ i, (⟨e u i⟩ : DiscreteHyper (Rᵢ i)) ∈ Sᵢ i)
    (a : R) :
    piEquiv e S Sᵢ heS (mk S ⟨a⟩) = fun i ↦ mk (Sᵢ i) ⟨e a i⟩ := rfl

/-- Inverse evaluation of `MarshallQuotient.piEquiv` on a tuple of quotient classes. -/
@[simp, grind .] theorem piEquiv_symm_apply {R : Type*} [CommRing R] {ι : Type*} {Rᵢ : ι → Type*}
    [∀ i, CommRing (Rᵢ i)] (e : R ≃+* ∀ i, Rᵢ i) (S : Submonoid (DiscreteHyper R))
    (Sᵢ : ∀ i, Submonoid (DiscreteHyper (Rᵢ i)))
    (heS : ∀ u : R, (⟨u⟩ : DiscreteHyper R) ∈ S ↔ ∀ i, (⟨e u i⟩ : DiscreteHyper (Rᵢ i)) ∈ Sᵢ i)
    (f : ∀ i, Rᵢ i) :
    (piEquiv e S Sᵢ heS).symm (fun i ↦ mk (Sᵢ i) ⟨f i⟩) = mk S ⟨e.symm f⟩ := by
  apply EquivLike.injective (piEquiv e S Sᵢ heS)
  rw [(piEquiv e S Sᵢ heS).apply_symm_apply, piEquiv_mk]
  simp only [RingEquiv.apply_symm_apply]

/-- `MarshallQuotient.piEquiv` preserves the multiplicative identity `1`. -/
theorem piEquiv_one {R : Type*} [CommRing R] {ι : Type*} {Rᵢ : ι → Type*}
    [∀ i, CommRing (Rᵢ i)] (e : R ≃+* ∀ i, Rᵢ i) (S : Submonoid (DiscreteHyper R))
    (Sᵢ : ∀ i, Submonoid (DiscreteHyper (Rᵢ i)))
    (heS : ∀ u : R, (⟨u⟩ : DiscreteHyper R) ∈ S ↔ ∀ i, (⟨e u i⟩ : DiscreteHyper (Rᵢ i)) ∈ Sᵢ i) :
    piEquiv e S Sᵢ heS 1 = 1 :=
  KrasnerEquiv.map_one _

/-- Ring-equivalence congruence on `MarshallQuotient`: any ring isomorphism `e : R ≃+* R'`
matching submonoids `S ≤ DiscreteHyper R` and `S' ≤ DiscreteHyper R'` induces a `KrasnerEquiv`
between `MarshallQuotient S` and `MarshallQuotient S'`. -/
@[expose] def ringEquivCongr {R R' : Type*} [CommRing R] [CommRing R'] (e : R ≃+* R')
    (S : Submonoid (DiscreteHyper R)) (S' : Submonoid (DiscreteHyper R'))
    (heS : ∀ u : R, (⟨u⟩ : DiscreteHyper R) ∈ S ↔ (⟨e u⟩ : DiscreteHyper R') ∈ S') :
    KrasnerEquiv (MarshallQuotient S) (MarshallQuotient S') where
  toFun := Quotient.lift (fun x : DiscreteHyper R ↦ mk S' ⟨e x.val⟩) fun x y hxy ↦ by
    obtain ⟨s, hs, t, ht, hst⟩ := mk_eq_mk_iff.mp (Quotient.sound hxy)
    refine mk_eq_mk_iff.mpr ⟨⟨e s.val⟩, (heS s.val).mp hs, ⟨e t.val⟩, (heS t.val).mp ht,
      DiscreteHyper.ext ?_⟩
    simpa only [DiscreteHyper.val_mul, map_mul] using congrArg e (congrArg DiscreteHyper.val hst)
  invFun := Quotient.lift (fun y : DiscreteHyper R' ↦ mk S ⟨e.symm y.val⟩) fun x y hxy ↦ by
    obtain ⟨s, hs, t, ht, hst⟩ := mk_eq_mk_iff.mp (Quotient.sound hxy)
    have hsS : (⟨e.symm s.val⟩ : DiscreteHyper R) ∈ S :=
      (heS (e.symm s.val)).mpr (by simpa only [RingEquiv.apply_symm_apply] using hs)
    have htS : (⟨e.symm t.val⟩ : DiscreteHyper R) ∈ S :=
      (heS (e.symm t.val)).mpr (by simpa only [RingEquiv.apply_symm_apply] using ht)
    refine mk_eq_mk_iff.mpr ⟨⟨e.symm s.val⟩, hsS, ⟨e.symm t.val⟩, htS, DiscreteHyper.ext ?_⟩
    simpa only [DiscreteHyper.val_mul, map_mul] using
      congrArg e.symm (congrArg DiscreteHyper.val hst)
  left_inv := MarshallQuotient.ind fun x ↦ by
    change mk S ⟨e.symm (e x.val)⟩ = mk S x; simp only [RingEquiv.symm_apply_apply]
  right_inv := MarshallQuotient.ind fun y ↦ by
    change mk S' ⟨e (e.symm y.val)⟩ = mk S' y; simp only [RingEquiv.apply_symm_apply]
  map_zero' := by change mk S' ⟨e 0⟩ = 0; simp only [map_zero, DiscreteHyper.mk_zero, mk_zero]
  image_hadd' := MarshallQuotient.ind₂ fun x y ↦ by
    rcases x with ⟨a⟩; rcases y with ⟨b⟩
    let f : MarshallQuotient S → MarshallQuotient S' :=
      Quotient.lift (fun z : DiscreteHyper R ↦ mk S' ⟨e z.val⟩) fun z₁ z₂ hz ↦ by
        obtain ⟨s, hs, t, ht, hst⟩ := mk_eq_mk_iff.mp (Quotient.sound hz)
        refine mk_eq_mk_iff.mpr ⟨⟨e s.val⟩, (heS s.val).mp hs, ⟨e t.val⟩, (heS t.val).mp ht,
          DiscreteHyper.ext ?_⟩
        simpa only [DiscreteHyper.val_mul, map_mul] using
          congrArg e (congrArg DiscreteHyper.val hst)
    have hf : ∀ c : R, f (mk S ⟨c⟩) = mk S' ⟨e c⟩ := fun _ ↦ rfl
    change f '' HyperAdd.hadd (mk S ⟨a⟩) (mk S ⟨b⟩) =
      HyperAdd.hadd (f (mk S ⟨a⟩)) (f (mk S ⟨b⟩))
    rw [hf, hf]; ext q; refine MarshallQuotient.ind (fun w ↦ ?_) q; rcases w with ⟨c'⟩
    simp only [Set.mem_image, mem_hadd_mk_discreteHyper_iff]; constructor
    -- Step 1: Push a hyperaddition witness forward through `e` and adjust by the `S'` equivalence.
    · rintro ⟨q', hq', hqc⟩; revert hq' hqc
      refine MarshallQuotient.ind (fun z hz hzc ↦ ?_) q'; rcases z with ⟨c⟩
      rw [hf] at hzc
      rcases mk_eq_mk_iff.mp hzc with ⟨p, hp, r, hr, hpr⟩
      rcases mem_hadd_mk_discreteHyper_iff.mp hz with ⟨s, t, v, hs, ht, hv, hcv⟩
      refine ⟨e s * p.val, e t * p.val, r.val * e v,
        S'.mul_mem ((heS s).mp hs) hp, S'.mul_mem ((heS t).mp ht) hp,
        S'.mul_mem hr ((heS v).mp hv), ?_⟩
      have hpr' : e c * p.val = c' * r.val := by
        simpa only [DiscreteHyper.val_mul] using congrArg DiscreteHyper.val hpr
      have hecv : e c * e v = e a * e s + e b * e t := by
        simpa only [map_mul, map_add] using congrArg e hcv
      calc c' * (r.val * e v) = (c' * r.val) * e v := (mul_assoc _ _ _).symm
        _ = (e c * e v) * p.val := by rw [← hpr', mul_right_comm]
        _ = e a * (e s * p.val) + e b * (e t * p.val) := by
          rw [hecv, add_mul, mul_assoc, mul_assoc]
    -- Step 2: Pull an `S'` hyperaddition witness back to `S` along `e.symm`.
    · rintro ⟨s', t', v', hs', ht', hv', hcv'⟩
      have hsS : (⟨e.symm s'⟩ : DiscreteHyper R) ∈ S :=
        (heS (e.symm s')).mpr (by simpa only [RingEquiv.apply_symm_apply] using hs')
      have htS : (⟨e.symm t'⟩ : DiscreteHyper R) ∈ S :=
        (heS (e.symm t')).mpr (by simpa only [RingEquiv.apply_symm_apply] using ht')
      have hvS : (⟨e.symm v'⟩ : DiscreteHyper R) ∈ S :=
        (heS (e.symm v')).mpr (by simpa only [RingEquiv.apply_symm_apply] using hv')
      refine ⟨mk S ⟨e.symm c'⟩, mem_hadd_mk_discreteHyper_iff.mpr
          ⟨e.symm s', e.symm t', e.symm v', hsS, htS, hvS, ?_⟩, ?_⟩
      · simpa only [map_mul, map_add, RingEquiv.symm_apply_apply] using congrArg e.symm hcv'
      · rw [hf]; simp only [RingEquiv.apply_symm_apply]
  map_mul' := MarshallQuotient.ind₂ fun x y ↦ by
    change mk S' ⟨e (x.val * y.val)⟩ = mk S' ⟨e x.val⟩ * mk S' ⟨e y.val⟩
    simp only [map_mul, mk_mul, DiscreteHyper.mk_mul]

/-- Forward evaluation of `MarshallQuotient.ringEquivCongr` on a class `mk S ⟨a⟩`. -/
@[simp, grind =] theorem ringEquivCongr_mk {R R' : Type*} [CommRing R] [CommRing R']
    (e : R ≃+* R') (S : Submonoid (DiscreteHyper R)) (S' : Submonoid (DiscreteHyper R'))
    (heS : ∀ u : R, (⟨u⟩ : DiscreteHyper R) ∈ S ↔ (⟨e u⟩ : DiscreteHyper R') ∈ S') (a : R) :
    ringEquivCongr e S S' heS (mk S ⟨a⟩) = mk S' ⟨e a⟩ := rfl

/-- Inverse evaluation of `MarshallQuotient.ringEquivCongr` on a class `mk S' ⟨b⟩`. -/
@[simp, grind =] theorem ringEquivCongr_symm_mk {R R' : Type*} [CommRing R] [CommRing R']
    (e : R ≃+* R') (S : Submonoid (DiscreteHyper R)) (S' : Submonoid (DiscreteHyper R'))
    (heS : ∀ u : R, (⟨u⟩ : DiscreteHyper R) ∈ S ↔ (⟨e u⟩ : DiscreteHyper R') ∈ S') (b : R') :
    (ringEquivCongr e S S' heS).symm (mk S' ⟨b⟩) = mk S ⟨e.symm b⟩ := rfl

end Functoriality

end MarshallQuotient

/-! ### Section 5: Concrete Non-Unit Submonoid Witness -/

section NonUnitSubmonoidWitness

/-- The integer `2` is not a unit in `ℤ`. -/
theorem marshallQuotientIntPowersTwo_not_isUnit_two : ¬ IsUnit (2 : ℤ) := by
  intro h
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
  omega

/-- In `MarshallQuotient (Submonoid.powers (⟨2⟩ : DiscreteHyper ℤ))`, the class of `2` equals
`1`. -/
theorem marshallQuotientIntPowersTwo_mk_two :
    MarshallQuotient.mk (Submonoid.powers (⟨2⟩ : DiscreteHyper ℤ)) ⟨2⟩ = 1 := by
  rw [← MarshallQuotient.mk_one (Submonoid.powers (⟨2⟩ : DiscreteHyper ℤ)),
    ← DiscreteHyper.mk_one, ← mul_one (⟨2⟩ : DiscreteHyper ℤ), mul_comm]
  exact MarshallQuotient.mk_mul_mem_eq (Submonoid.mem_powers (⟨2⟩ : DiscreteHyper ℤ)) 1

/-- In `MarshallQuotient (Submonoid.powers (⟨2⟩ : DiscreteHyper ℤ))`, `mk S ⟨1⟩` is nonzero. -/
theorem marshallQuotientIntPowersTwo_mk_one_ne_zero :
    MarshallQuotient.mk (Submonoid.powers (⟨2⟩ : DiscreteHyper ℤ)) ⟨1⟩ ≠ 0 := by
  intro h
  rw [← MarshallQuotient.mk_zero (Submonoid.powers (⟨2⟩ : DiscreteHyper ℤ)),
    ← DiscreteHyper.mk_zero, MarshallQuotient.mk_eq_mk_iff] at h
  rcases h with ⟨s, hs, t, -, hst⟩
  rcases (Submonoid.mem_powers_iff s ⟨2⟩).mp hs with ⟨n, rfl⟩
  have hval := congrArg DiscreteHyper.val hst
  have hpow : (((⟨2⟩ : DiscreteHyper ℤ) ^ n : DiscreteHyper ℤ)).val = (2 : ℤ) ^ n := rfl
  rw [DiscreteHyper.val_mul, DiscreteHyper.val_mul, hpow] at hval
  simp only [one_mul, zero_mul] at hval
  exact pow_ne_zero n (by decide) hval

/-- In `MarshallQuotient (Submonoid.powers (⟨2⟩ : DiscreteHyper ℤ))`, `mk S ⟨3⟩ ∈ 1 + 1`. -/
theorem marshallQuotientIntPowersTwo_mk_three_mem_hadd :
    MarshallQuotient.mk (Submonoid.powers (⟨2⟩ : DiscreteHyper ℤ)) ⟨3⟩ ∈
      HyperAdd.hadd (1 : MarshallQuotient (Submonoid.powers (⟨2⟩ : DiscreteHyper ℤ))) 1 := by
  have h3 : (⟨3⟩ : DiscreteHyper ℤ) ∈ HyperAdd.hadd (⟨2⟩ : DiscreteHyper ℤ) ⟨1⟩ := by
    rw [DiscreteHyper.hadd_mk]; exact Set.mem_singleton _
  have hmem := MarshallQuotient.mk_add_mem_hadd (Submonoid.powers (⟨2⟩ : DiscreteHyper ℤ)) h3
  rwa [marshallQuotientIntPowersTwo_mk_two, DiscreteHyper.mk_one,
    MarshallQuotient.mk_one] at hmem

/-- In `MarshallQuotient (Submonoid.powers (⟨2⟩ : DiscreteHyper ℤ))`, `mk S ⟨3⟩ ≠ 1`. -/
theorem marshallQuotientIntPowersTwo_mk_three_ne_one :
    MarshallQuotient.mk (Submonoid.powers (⟨2⟩ : DiscreteHyper ℤ)) ⟨3⟩ ≠ 1 := by
  intro h
  rw [← MarshallQuotient.mk_one (Submonoid.powers (⟨2⟩ : DiscreteHyper ℤ)),
    ← DiscreteHyper.mk_one, MarshallQuotient.mk_eq_mk_iff] at h
  rcases h with ⟨s, hs, t, ht, hst⟩
  rcases (Submonoid.mem_powers_iff s ⟨2⟩).mp hs with ⟨m, rfl⟩
  rcases (Submonoid.mem_powers_iff t ⟨2⟩).mp ht with ⟨n, rfl⟩
  have hval := congrArg DiscreteHyper.val hst
  have hm : (((⟨2⟩ : DiscreteHyper ℤ) ^ m : DiscreteHyper ℤ)).val = (2 : ℤ) ^ m := rfl
  have hn : (((⟨2⟩ : DiscreteHyper ℤ) ^ n : DiscreteHyper ℤ)).val = (2 : ℤ) ^ n := rfl
  rw [DiscreteHyper.val_mul, DiscreteHyper.val_mul, hm, hn, one_mul] at hval
  change (3 : ℤ) * 2 ^ m = 2 ^ n at hval
  have hnat : (3 : ℕ) * 2 ^ m = 2 ^ n := by exact_mod_cast hval
  have hdvd : 3 ∣ 2 ^ n := ⟨2 ^ m, hnat.symm⟩
  have hcop : Nat.Coprime 3 (2 ^ n) := Nat.Coprime.pow_right n (by decide)
  exact absurd (hcop.eq_one_of_dvd hdvd) (by decide)

/-- Non-unit submonoid witness for Marshall's quotient: there exist a commutative ring `R` and a
submonoid `S : Submonoid (DiscreteHyper R)` containing a non-unit `x : R` such that
`MarshallQuotient S` is nontrivial, `mk S ⟨x⟩ = 1`, and `1 + 1` in `MarshallQuotient S` is
genuinely multivalued. -/
theorem exists_marshallQuotient_nonUnit_submonoid :
    ∃ (R : Type) (hR : CommRing R)
      (S : @Submonoid (DiscreteHyper R)
        (@Monoid.toMulOneClass (DiscreteHyper R)
          (@DiscreteHyper.instMonoid R hR.toMonoid))),
      @Nontrivial (@MarshallQuotient (DiscreteHyper R)
          (@DiscreteHyper.instCommMonoid R hR.toCommMonoid) S) ∧
        (∃ x : R, ¬ @IsUnit R hR.toMonoid x ∧ (⟨x⟩ : DiscreteHyper R) ∈ S ∧
          @MarshallQuotient.mk (DiscreteHyper R)
            (@DiscreteHyper.instCommMonoid R hR.toCommMonoid) S ⟨x⟩ =
            (@MarshallQuotient.instOne (DiscreteHyper R)
              (@DiscreteHyper.instCommMonoid R hR.toCommMonoid) S).one) ∧
        (@HyperAdd.hadd (@MarshallQuotient (DiscreteHyper R)
            (@DiscreteHyper.instCommMonoid R hR.toCommMonoid) S)
          (@MarshallQuotient.instHyperAdd (DiscreteHyper R)
            (@CommKrasnerHyperring.toMultiring (DiscreteHyper R)
              (@DiscreteHyper.instCommKrasnerHyperring R hR)) S)
          (@MarshallQuotient.instOne (DiscreteHyper R)
            (@DiscreteHyper.instCommMonoid R hR.toCommMonoid) S).one
          (@MarshallQuotient.instOne (DiscreteHyper R)
            (@DiscreteHyper.instCommMonoid R hR.toCommMonoid) S).one).Nontrivial := by
  let S := Submonoid.powers (⟨2⟩ : DiscreteHyper ℤ)
  refine ⟨ℤ, inferInstance, S,
    ⟨⟨1, 0, by simpa only [← MarshallQuotient.mk_one S, ← DiscreteHyper.mk_one,
        ← MarshallQuotient.mk_zero S, ← DiscreteHyper.mk_zero] using
        marshallQuotientIntPowersTwo_mk_one_ne_zero⟩⟩,
    ⟨2, marshallQuotientIntPowersTwo_not_isUnit_two, Submonoid.mem_powers _,
      marshallQuotientIntPowersTwo_mk_two⟩, ?_⟩
  have h11 : (1 : MarshallQuotient S) ∈ HyperAdd.hadd (1 : MarshallQuotient S) 1 := by
    have h2 : (⟨2⟩ : DiscreteHyper ℤ) ∈ HyperAdd.hadd (⟨1⟩ : DiscreteHyper ℤ) ⟨1⟩ := by
      rw [DiscreteHyper.hadd_mk]; exact Set.mem_singleton _
    have hmem := MarshallQuotient.mk_add_mem_hadd S h2
    rwa [marshallQuotientIntPowersTwo_mk_two, DiscreteHyper.mk_one,
      MarshallQuotient.mk_one] at hmem
  exact ⟨MarshallQuotient.mk S ⟨3⟩, marshallQuotientIntPowersTwo_mk_three_mem_hadd,
    1, h11, marshallQuotientIntPowersTwo_mk_three_ne_one⟩

end NonUnitSubmonoidWitness

end
