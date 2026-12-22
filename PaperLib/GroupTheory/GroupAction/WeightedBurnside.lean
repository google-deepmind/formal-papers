module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith

/-!
# Weighted Form of Burnside's Lemma

This module develops the weighted Cauchy–Frobenius–Burnside orbit-counting identity for a group
`G` acting on a type `X` via `MulAction G X`. Given a weight function `w : X → M` that is constant
along `G`-orbits (`∀ g x, w (g • x) = w x`), `MulAction.orbitWeight w hw` descends `w` to the
orbit quotient `MulAction.orbitRel.Quotient G X`. Transporting the weight sum across Mathlib's
incidence bijection `MulAction.sigmaFixedByEquivOrbitsProdGroup G X` between
`Σ g : G, fixedBy X g` and `orbitRel.Quotient G X × G` yields the weighted Burnside formula at
three natural algebraic levels:

1. **Additive-monoid scalar-multiplication and natural-number forms (`[AddCommMonoid M]`)**:
   Multiplying the orbit-weight sum by `|G|` equals the double sum of `w` over group elements
   `g : G` and their fixed points `fixedBy X g`, formulated for `finsum` (`Nat.card`), `Fintype`
   sums, `Finset.filter` fixed-point sums, and `ℕ`-valued weights.
2. **Commutative `ℚ`-algebra and characteristic-zero field forms**:
   When the weight codomain is a commutative `ℚ`-algebra (`[CommRing R] [Algebra ℚ R]`) or a field
   of characteristic zero (`[Field F] [CharZero F]`), `|G|` is invertible and the total orbit
   weight equals `|G|⁻¹` times the sum of fixed-point weights.
3. **Constant-weight specialization and concrete witnesses**:
   Setting `w = 1` recovers ordinary Burnside's lemma both in `ℕ` (`Nat.card`) and in any
   commutative `ℚ`-algebra. Concrete witnesses verify the weighted Burnside identity for the
   diagonal action of `Equiv.Perm (Fin 3)` on `Fin 3 × Fin 3` and show that orbit-invariance of
   `w` cannot be omitted (`Multiplicative (ZMod 2)` acting on `Fin 2` by swapping `0` and `1`).

## Main declarations

- `MulAction.orbitWeight`, `MulAction.orbitWeight_def`, `MulAction.orbitWeight_mk`,
  `MulAction.orbitWeight_mk''`, `MulAction.orbitWeight_out`: descent of an orbit-invariant weight
  `w : X → M` to `orbitRel.Quotient G X` and its evaluation APIs.
- `MulAction.finsum_card_nsmul_sum_orbitWeight`,
  `MulAction.card_nsmul_sum_orbitWeight_eq_sum_sum_fixedBy`,
  `MulAction.card_nsmul_sum_orbitWeight_eq_sum_filter`,
  `MulAction.natCard_mul_finsum_orbitWeight_eq_finsum_fixedBy`,
  `MulAction.card_mul_sum_orbitWeight_eq_sum_sum_fixedBy`: additive-monoid and `ℕ`-valued
  weighted Burnside identities.
- `MulAction.finsum_orbitWeight_eq_inv_card_mul_sum_fixedBy`,
  `MulAction.sum_orbitWeight_eq_inv_card_mul_sum_fixedBy`,
  `MulAction.sum_orbitWeight_eq_inv_card_mul_sum_filter`: weighted Burnside identities over a
  commutative `ℚ`-algebra.
- `MulAction.finsum_orbitWeight_eq_div_card_mul_sum_fixedBy`,
  `MulAction.sum_orbitWeight_eq_div_card_mul_sum_fixedBy`,
  `MulAction.sum_orbitWeight_eq_div_card_mul_sum_filter`: weighted Burnside identities over a
  field of characteristic zero.
- `MulAction.natCard_orbitRel_quotient_mul_natCard_eq_sum_card_fixedBy`,
  `MulAction.card_orbitRel_quotient_eq_inv_card_mul_sum_card_fixedBy`: constant-weight `w = 1`
  specializations recovering ordinary Burnside's lemma.
- `MulAction.finsum_orbitWeight_perm_fin_three_prod`,
  `MulAction.exists_non_orbitInvariant_weight_zmod_two_fin_two`: concrete positive benchmark on
  `Equiv.Perm (Fin 3)` acting on `Fin 3 × Fin 3` and hypothesis-sharpness counterexample on
  `Multiplicative (ZMod 2)` acting on `Fin 2`.

## References

* Marius Tărnăuceanu, *A new Menon-type identity derived from group actions*, arXiv:2105.12241
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MulAction

/-! ### 1. Orbit-invariant weights and quotient descent -/

section OrbitWeight

variable {G X M : Type*} [Group G] [MulAction G X]

/-- Descend an orbit-invariant weight function `w : X → M` satisfying `∀ g x, w (g • x) = w x`
to the orbit quotient `MulAction.orbitRel.Quotient G X`. -/
def orbitWeight (w : X → M) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) :
    orbitRel.Quotient G X → M :=
  Quotient.lift w fun _ _ h ↦ by
    rcases orbitRel_apply.mp h with ⟨g, rfl⟩
    exact hw g _

/-- Explicit `Quotient.lift` unfolding equation for `MulAction.orbitWeight`. -/
theorem orbitWeight_def (w : X → M) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) :
    orbitWeight w hw =
      Quotient.lift w fun _ _ h ↦ by
        rcases orbitRel_apply.mp h with ⟨g, rfl⟩
        exact hw g _ :=
  rfl

/-- Evaluating `MulAction.orbitWeight` on `Quotient.mk (orbitRel G X) x` recovers `w x`. -/
@[simp, grind =]
theorem orbitWeight_mk (w : X → M) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) (x : X) :
    orbitWeight w hw (Quotient.mk (orbitRel G X) x) = w x :=
  rfl

/-- Evaluating `MulAction.orbitWeight` on `Quotient.mk'' x` recovers `w x`. -/
@[simp, grind =]
theorem orbitWeight_mk'' (w : X → M) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) (x : X) :
    orbitWeight w hw (Quotient.mk'' x) = w x :=
  rfl

/-- Evaluating an orbit-invariant weight `w` at the canonical representative `ω.out` of an orbit
`ω : orbitRel.Quotient G X` equals `orbitWeight w hw ω`. -/
@[grind =_]
theorem orbitWeight_out (w : X → M) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x)
    (ω : orbitRel.Quotient G X) :
    w ω.out = orbitWeight w hw ω := by
  conv_rhs => rw [← Quotient.out_eq' ω]
  rfl

end OrbitWeight

/-! ### 2. Additive-monoid and natural-number forms of Weighted Burnside's Lemma -/

section AddCommMonoid

variable {G X : Type*} [Group G] [MulAction G X]

/-- **Weighted Burnside's Lemma (`Fintype` additive-monoid form)**: for a finite group `G` acting
on `X` with finite orbit space and finite fixed-point sets, `|G|` times the sum of orbit weights
equals the sum over `g : G` of the weights of points fixed by `g`. -/
theorem card_nsmul_sum_orbitWeight_eq_sum_sum_fixedBy {M : Type*} [AddCommMonoid M]
    [Fintype G] [Fintype (orbitRel.Quotient G X)] [∀ g : G, Fintype (fixedBy X g)]
    (w : X → M) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) :
    Fintype.card G • ∑ ω : orbitRel.Quotient G X, orbitWeight w hw ω =
      ∑ g : G, ∑ x : fixedBy X g, w x := by
  have h1 : (∑ g : G, ∑ x : fixedBy X g, w x) =
      ∑ p : Σ g : G, fixedBy X g, w p.2.val :=
    (Fintype.sum_sigma (f := fun p : Σ g : G, fixedBy X g ↦ w p.2.val)).symm
  have h2 : (∑ p : Σ g : G, fixedBy X g, w p.2.val) =
      ∑ q : orbitRel.Quotient G X × G, orbitWeight w hw q.1 :=
    Fintype.sum_equiv (sigmaFixedByEquivOrbitsProdGroup G X)
      (fun p ↦ w p.2.val) (fun q ↦ orbitWeight w hw q.1) (fun _ ↦ rfl)
  have h3 : (∑ q : orbitRel.Quotient G X × G, orbitWeight w hw q.1) =
      Fintype.card G • ∑ ω : orbitRel.Quotient G X, orbitWeight w hw ω := by
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_const, Finset.card_univ]
  rw [h1, h2, h3]

/-- **Weighted Burnside's Lemma (`Finite` / `finsum` additive-monoid form)**: for a finite group
`G` acting on a finite type `X`, `Nat.card G` times the finite-support sum of orbit weights equals
the iterated `finsum` of `w` over `g : G` and `fixedBy X g`. -/
theorem finsum_card_nsmul_sum_orbitWeight {M : Type*} [AddCommMonoid M]
    [Finite G] [Finite X] (w : X → M) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) :
    Nat.card G • ∑ᶠ ω : orbitRel.Quotient G X, orbitWeight w hw ω =
      ∑ᶠ g : G, ∑ᶠ x : fixedBy X g, w x := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (orbitRel.Quotient G X)
  let _ (g : G) := Fintype.ofFinite (fixedBy X g)
  rw [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp_rw [finsum_eq_sum_of_fintype]
  exact card_nsmul_sum_orbitWeight_eq_sum_sum_fixedBy w hw

/-- **Weighted Burnside's Lemma (`Finset.filter` additive-monoid form)**: for a finite group `G`
acting on a finite type `X` with decidable equality, `|G|` times the sum of orbit weights equals
the sum over `g : G` of `w x` across `{x ∈ univ | g • x = x}`. -/
theorem card_nsmul_sum_orbitWeight_eq_sum_filter {M : Type*} [AddCommMonoid M]
    [Fintype G] [Fintype X] [Fintype (orbitRel.Quotient G X)] [DecidableEq X]
    (w : X → M) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) :
    Fintype.card G • ∑ ω : orbitRel.Quotient G X, orbitWeight w hw ω =
      ∑ g : G, ∑ x ∈ Finset.univ.filter (fun x : X ↦ g • x = x), w x := by
  classical
  let _ (g : G) := Fintype.ofFinite (fixedBy X g)
  rw [card_nsmul_sum_orbitWeight_eq_sum_sum_fixedBy w hw]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  exact (Finset.sum_subtype _ (fun _ ↦ by simp [mem_fixedBy]) w).symm

/-- **Weighted Burnside's Lemma (`Nat.card` multiplication form)**: for `ℕ`-valued orbit-invariant
weights on a finite `G`-set `X`, `Nat.card G` multiplied by the sum of orbit weights equals the
iterated `finsum` of fixed-point weights. -/
theorem natCard_mul_finsum_orbitWeight_eq_finsum_fixedBy
    [Finite G] [Finite X] (w : X → ℕ) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) :
    Nat.card G * ∑ᶠ ω : orbitRel.Quotient G X, orbitWeight w hw ω =
      ∑ᶠ g : G, ∑ᶠ x : fixedBy X g, w x := by
  rw [← smul_eq_mul]
  exact finsum_card_nsmul_sum_orbitWeight w hw

/-- **Weighted Burnside's Lemma (`Fintype.card` multiplication form)**: for `ℕ`-valued
orbit-invariant weights, `Fintype.card G` multiplied by the sum of orbit weights equals the double
sum of fixed-point weights. -/
theorem card_mul_sum_orbitWeight_eq_sum_sum_fixedBy
    [Fintype G] [Fintype (orbitRel.Quotient G X)] [∀ g : G, Fintype (fixedBy X g)]
    (w : X → ℕ) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) :
    Fintype.card G * ∑ ω : orbitRel.Quotient G X, orbitWeight w hw ω =
      ∑ g : G, ∑ x : fixedBy X g, w x := by
  rw [← smul_eq_mul]
  exact card_nsmul_sum_orbitWeight_eq_sum_sum_fixedBy w hw

end AddCommMonoid

/-! ### 3. Commutative `ℚ`-algebra forms of Weighted Burnside's Lemma -/

section RatAlgebra

variable {G X R : Type*} [Group G] [MulAction G X] [CommRing R] [Algebra ℚ R]

private lemma algebraMap_inv_nat_mul_cast {n : ℕ} (hn : n ≠ 0) :
    algebraMap ℚ R (n : ℚ)⁻¹ * (n : R) = 1 := by
  have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hcast : (n : R) = algebraMap ℚ R (n : ℚ) := by simp
  rw [hcast, ← map_mul, inv_mul_cancel₀ hq, map_one]

/-- **Weighted Burnside's Lemma (`ℚ`-algebra `finsum` form)**: for an orbit-invariant weight
valued in a commutative `ℚ`-algebra `R` on a finite `G`-set `X`, the sum of orbit weights equals
`algebraMap ℚ R (Nat.card G)⁻¹` times the iterated `finsum` of fixed-point weights. -/
theorem finsum_orbitWeight_eq_inv_card_mul_sum_fixedBy
    [Finite G] [Finite X] (w : X → R) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) :
    ∑ᶠ ω : orbitRel.Quotient G X, orbitWeight w hw ω =
      algebraMap ℚ R (Nat.card G : ℚ)⁻¹ * ∑ᶠ g : G, ∑ᶠ x : fixedBy X g, w x := by
  rw [← finsum_card_nsmul_sum_orbitWeight w hw, nsmul_eq_mul, ← mul_assoc,
    algebraMap_inv_nat_mul_cast Nat.card_pos.ne', one_mul]

/-- **Weighted Burnside's Lemma (`ℚ`-algebra `Fintype` form)**: for an orbit-invariant weight
valued in a commutative `ℚ`-algebra `R`, the sum of orbit weights equals
`algebraMap ℚ R (Fintype.card G)⁻¹` times the sum of fixed-point weights. -/
theorem sum_orbitWeight_eq_inv_card_mul_sum_fixedBy
    [Fintype G] [Fintype (orbitRel.Quotient G X)] [∀ g : G, Fintype (fixedBy X g)]
    (w : X → R) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) :
    ∑ ω : orbitRel.Quotient G X, orbitWeight w hw ω =
      algebraMap ℚ R (Fintype.card G : ℚ)⁻¹ * ∑ g : G, ∑ x : fixedBy X g, w x := by
  rw [← card_nsmul_sum_orbitWeight_eq_sum_sum_fixedBy w hw, nsmul_eq_mul, ← mul_assoc,
    algebraMap_inv_nat_mul_cast Fintype.card_ne_zero, one_mul]

/-- **Weighted Burnside's Lemma (`ℚ`-algebra `Finset.filter` form)**: for an orbit-invariant weight
valued in a commutative `ℚ`-algebra `R` on a finite `G`-set `X` with decidable equality, the sum of
orbit weights equals `algebraMap ℚ R (Fintype.card G)⁻¹` times the filtered fixed-point sum. -/
theorem sum_orbitWeight_eq_inv_card_mul_sum_filter
    [Fintype G] [Fintype X] [Fintype (orbitRel.Quotient G X)] [DecidableEq X]
    (w : X → R) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) :
    ∑ ω : orbitRel.Quotient G X, orbitWeight w hw ω =
      algebraMap ℚ R (Fintype.card G : ℚ)⁻¹ *
        ∑ g : G, ∑ x ∈ Finset.univ.filter (fun x : X ↦ g • x = x), w x := by
  rw [← card_nsmul_sum_orbitWeight_eq_sum_filter w hw, nsmul_eq_mul, ← mul_assoc,
    algebraMap_inv_nat_mul_cast Fintype.card_ne_zero, one_mul]

end RatAlgebra

/-! ### 4. Characteristic-zero field forms of Weighted Burnside's Lemma -/

section CharZeroField

variable {G X F : Type*} [Group G] [MulAction G X] [Field F] [CharZero F]

/-- **Weighted Burnside's Lemma (characteristic-zero field `finsum` form)**: for an orbit-invariant
weight valued in a field `F` of characteristic zero on a finite `G`-set `X`, the sum of orbit
weights equals `(1 / |G|) * ∑ᶠ g, ∑ᶠ x : fixedBy X g, w x`. -/
theorem finsum_orbitWeight_eq_div_card_mul_sum_fixedBy
    [Finite G] [Finite X] (w : X → F) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) :
    ∑ᶠ ω : orbitRel.Quotient G X, orbitWeight w hw ω =
      (1 / (Nat.card G : F)) * ∑ᶠ g : G, ∑ᶠ x : fixedBy X g, w x := by
  have hpos : (Nat.card G : F) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← finsum_card_nsmul_sum_orbitWeight w hw, nsmul_eq_mul, ← mul_assoc,
    one_div_mul_cancel hpos, one_mul]

/-- **Weighted Burnside's Lemma (characteristic-zero field `Fintype` form)**: for an
orbit-invariant weight valued in a field `F` of characteristic zero, the sum of orbit weights
equals `(1 / |G|) * ∑ g, ∑ x : fixedBy X g, w x`. -/
theorem sum_orbitWeight_eq_div_card_mul_sum_fixedBy
    [Fintype G] [Fintype (orbitRel.Quotient G X)] [∀ g : G, Fintype (fixedBy X g)]
    (w : X → F) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) :
    ∑ ω : orbitRel.Quotient G X, orbitWeight w hw ω =
      (1 / (Fintype.card G : F)) * ∑ g : G, ∑ x : fixedBy X g, w x := by
  have hpos : (Fintype.card G : F) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← card_nsmul_sum_orbitWeight_eq_sum_sum_fixedBy w hw, nsmul_eq_mul, ← mul_assoc,
    one_div_mul_cancel hpos, one_mul]

/-- **Weighted Burnside's Lemma (characteristic-zero field `Finset.filter` form)**: for an
orbit-invariant weight valued in a field `F` of characteristic zero on a finite `G`-set `X` with
decidable equality, the sum of orbit weights equals `(1 / |G|)` times the filtered fixed-point
sum. -/
theorem sum_orbitWeight_eq_div_card_mul_sum_filter
    [Fintype G] [Fintype X] [Fintype (orbitRel.Quotient G X)] [DecidableEq X]
    (w : X → F) (hw : ∀ g : G, ∀ x : X, w (g • x) = w x) :
    ∑ ω : orbitRel.Quotient G X, orbitWeight w hw ω =
      (1 / (Fintype.card G : F)) *
        ∑ g : G, ∑ x ∈ Finset.univ.filter (fun x : X ↦ g • x = x), w x := by
  have hpos : (Fintype.card G : F) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← card_nsmul_sum_orbitWeight_eq_sum_filter w hw, nsmul_eq_mul, ← mul_assoc,
    one_div_mul_cancel hpos, one_mul]

end CharZeroField

/-! ### 5. Constant-weight `w = 1` specialization (ordinary Burnside's lemma) -/

section ConstantWeight

variable {G X : Type*} [Group G] [MulAction G X]

/-- Specializing `MulAction.card_nsmul_sum_orbitWeight_eq_sum_sum_fixedBy` to the constant weight
`w = 1` recovers ordinary Burnside's lemma in `Nat.card` form: `|X / G| * |G| = ∑ᶠ g, |Fix(g)|`. -/
theorem natCard_orbitRel_quotient_mul_natCard_eq_sum_card_fixedBy
    [Finite G] [Finite X] :
    Nat.card (orbitRel.Quotient G X) * Nat.card G =
      ∑ᶠ g : G, Nat.card (fixedBy X g) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (orbitRel.Quotient G X)
  let _ (g : G) := Fintype.ofFinite (fixedBy X g)
  have h := card_nsmul_sum_orbitWeight_eq_sum_sum_fixedBy (G := G) (X := X)
    (fun _ : X ↦ (1 : ℕ)) (fun _ _ ↦ rfl)
  have hconst_orb : ∀ ω : orbitRel.Quotient G X,
      orbitWeight (G := G) (fun _ : X ↦ (1 : ℕ)) (fun _ _ ↦ rfl) ω = 1 :=
    fun ω ↦ Quotient.inductionOn ω fun _ ↦ rfl
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
  simp_rw [Nat.card_eq_fintype_card]
  simpa [hconst_orb, mul_comm] using h

/-- Specializing `MulAction.sum_orbitWeight_eq_inv_card_mul_sum_fixedBy` to the constant weight
`w = 1` in any commutative `ℚ`-algebra `R` expresses the orbit count `(Fintype.card (X / G) : R)`
as `|G|⁻¹ * ∑ g, |Fix(g)|`. -/
theorem card_orbitRel_quotient_eq_inv_card_mul_sum_card_fixedBy
    {R : Type*} [CommRing R] [Algebra ℚ R]
    [Fintype G] [Fintype (orbitRel.Quotient G X)] [∀ g : G, Fintype (fixedBy X g)] :
    (Fintype.card (orbitRel.Quotient G X) : R) =
      algebraMap ℚ R (Fintype.card G : ℚ)⁻¹ *
        ∑ g : G, (Fintype.card (fixedBy X g) : R) := by
  have h := sum_orbitWeight_eq_inv_card_mul_sum_fixedBy (G := G) (X := X)
    (fun _ : X ↦ (1 : R)) (fun _ _ ↦ rfl)
  have hconst_orb : ∀ ω : orbitRel.Quotient G X,
      orbitWeight (G := G) (fun _ : X ↦ (1 : R)) (fun _ _ ↦ rfl) ω = 1 :=
    fun ω ↦ Quotient.inductionOn ω fun _ ↦ rfl
  simpa [hconst_orb] using h

end ConstantWeight

/-! ### 6. Concrete non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Concrete positive witness for Weighted Burnside's Lemma: `Equiv.Perm (Fin 3)` (of order `6`)
acts diagonally on `Fin 3 × Fin 3` with two orbits—the diagonal (weight `1`) and off-diagonal pairs
(weight `2`)—so the orbit-weight sum and `(1 / 6)` times the fixed-point weight sum (`18`) both
equal `3`. -/
theorem finsum_orbitWeight_perm_fin_three_prod :
    let w : Fin 3 × Fin 3 → ℚ := fun p ↦ if p.1 = p.2 then 1 else 2
    have hw : ∀ (g : Equiv.Perm (Fin 3)) (p : Fin 3 × Fin 3), w (g • p) = w p :=
      fun g p ↦ by simp [w]
    (∑ᶠ ω : orbitRel.Quotient (Equiv.Perm (Fin 3)) (Fin 3 × Fin 3), orbitWeight w hw ω) = 3 ∧
      (1 / (Fintype.card (Equiv.Perm (Fin 3)) : ℚ)) *
        (∑ g : Equiv.Perm (Fin 3),
          ∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ g • p = p), w p) = 3 ∧
      Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  dsimp only
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  have hsum_nat : (∑ g : Equiv.Perm (Fin 3),
      ∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ g • p = p),
        (if p.1 = p.2 then (1 : ℕ) else 2)) = 18 := by
    decide
  have hsum : (∑ g : Equiv.Perm (Fin 3),
      ∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ g • p = p),
        (if p.1 = p.2 then (1 : ℚ) else 2)) = 18 := by
    have hcast := congrArg (Nat.cast (R := ℚ)) hsum_nat
    push_cast at hcast
    simpa [apply_ite (Nat.cast (R := ℚ))] using hcast
  have hrhs : (1 / (Fintype.card (Equiv.Perm (Fin 3)) : ℚ)) *
      (∑ g : Equiv.Perm (Fin 3),
        ∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ g • p = p),
          (if p.1 = p.2 then (1 : ℚ) else 2)) = 3 := by
    rw [hcard, hsum]
    norm_num
  refine ⟨?_, hrhs, hcard⟩
  classical
  let _ := Fintype.ofFinite (orbitRel.Quotient (Equiv.Perm (Fin 3)) (Fin 3 × Fin 3))
  rw [finsum_eq_sum_of_fintype,
    sum_orbitWeight_eq_div_card_mul_sum_filter
      (fun p : Fin 3 × Fin 3 ↦ if p.1 = p.2 then (1 : ℚ) else 2) (fun g p ↦ by simp),
    hrhs]

/-- Hypothesis-sharpness counterexample showing orbit-invariance cannot be dropped: when
`Multiplicative (ZMod 2)` acts on `Fin 2` via `Equiv.swap 0 1` and `w i = (i.val : ℚ)`, `w` is not
orbit-invariant and the representative sum `∑ᶠ ω, w ω.out` (an integer `0` or `1`) differs from the
fixed-point average `(1 / 2) * ∑ g, ∑ i ∈ Fix(g), w i = 1 / 2`. -/
theorem exists_non_orbitInvariant_weight_zmod_two_fin_two :
    ∃ (hom : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 2)),
      hom (Multiplicative.ofAdd 1) = Equiv.swap 0 1 ∧
      ∃ (act : MulAction (Multiplicative (ZMod 2)) (Fin 2)),
        act = MulAction.compHom (Fin 2) hom ∧
        let w : Fin 2 → ℚ := fun i ↦ (i.val : ℚ)
        (∃ (g : Multiplicative (ZMod 2)) (i : Fin 2), w (g • i) ≠ w i) ∧
        (∑ᶠ ω : orbitRel.Quotient (Multiplicative (ZMod 2)) (Fin 2), w ω.out) ≠
          (1 / (Fintype.card (Multiplicative (ZMod 2)) : ℚ)) *
            ∑ g : Multiplicative (ZMod 2),
              ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ g • i = i), w i := by
  let hom : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 2) :=
    { toFun := fun g ↦ (Equiv.swap (0 : Fin 2) 1) ^ g.toAdd.val
      map_one' := rfl
      map_mul' := by
        intro a b
        have key : ∀ x y : ZMod 2,
            (Equiv.swap (0 : Fin 2) 1) ^ (x + y).val =
              (Equiv.swap (0 : Fin 2) 1) ^ x.val * (Equiv.swap (0 : Fin 2) 1) ^ y.val := by
          decide
        exact key a.toAdd b.toAdd }
  refine ⟨hom, ?_, MulAction.compHom (Fin 2) hom, rfl, ?_⟩
  · ext i; fin_cases i <;> decide
  · let _ : MulAction (Multiplicative (ZMod 2)) (Fin 2) := MulAction.compHom (Fin 2) hom
    dsimp only
    constructor
    · refine ⟨Multiplicative.ofAdd 1, 0, ?_⟩
      have hsmul : (Multiplicative.ofAdd (1 : ZMod 2)) • (0 : Fin 2) = 1 := by decide
      rw [hsmul]
      norm_num
    · have huniq : Subsingleton (orbitRel.Quotient (Multiplicative (ZMod 2)) (Fin 2)) := by
        refine ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun i j ↦ Quotient.sound' ?_⟩
        rw [orbitRel_apply, mem_orbit_iff]
        fin_cases i <;> fin_cases j
        · exact ⟨1, by decide⟩
        · exact ⟨Multiplicative.ofAdd 1, by decide⟩
        · exact ⟨Multiplicative.ofAdd 1, by decide⟩
        · exact ⟨1, by decide⟩
      let q₀ : orbitRel.Quotient (Multiplicative (ZMod 2)) (Fin 2) := Quotient.mk'' 0
      have hlhs : (∑ᶠ ω : orbitRel.Quotient (Multiplicative (ZMod 2)) (Fin 2), (ω.out.val : ℚ)) =
          (q₀.out.val : ℚ) :=
        finsum_eq_single _ q₀ (fun ω hω ↦ (hω (Subsingleton.elim _ _)).elim)
      have hcard : Fintype.card (Multiplicative (ZMod 2)) = 2 := by decide
      have hsum_nat : (∑ g : Multiplicative (ZMod 2),
          ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ g • i = i), i.val) = 1 := by
        have h : (∑ x : ZMod 2,
            ∑ i ∈ Finset.univ.filter
              (fun i : Fin 2 ↦ ((Equiv.swap (0 : Fin 2) 1) ^ x.val) i = i), i.val) = 1 := by
          decide
        exact (Fintype.sum_equiv Multiplicative.toAdd _ _ fun _ ↦ rfl).trans h
      have hsum : (∑ g : Multiplicative (ZMod 2),
          ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ g • i = i), (i.val : ℚ)) = 1 := by
        have hcast := congrArg (Nat.cast (R := ℚ)) hsum_nat
        push_cast at hcast
        exact hcast
      rw [hlhs, hcard, hsum]
      intro heq
      have hmul : (q₀.out.val : ℚ) * 2 = 1 := by linarith
      have hnat : q₀.out.val * 2 = 1 := by exact_mod_cast hmul
      omega

end Witnesses

end MulAction
