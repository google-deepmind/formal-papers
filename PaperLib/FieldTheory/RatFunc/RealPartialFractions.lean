/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.IsRealClosed.Polynomial
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta

/-!
# Real Partial Fraction Decomposition and Factorization in `RatFunc`

This module develops the real partial fraction decomposition and canonical rational-function
factorization over an arbitrary ordered real closed field `R`, building on the real fundamental
theorem of algebra (`PaperLib.FieldTheory.IsRealClosed.Polynomial`) and the algebraic partial
fraction theorem (`Mathlib.Algebra.Polynomial.PartialFractions`):

1. **Monic irreducible quadratics and pairwise coprimality**:
   characterizes monic irreducible quadratic polynomials over an ordered real closed field `R` as
   `X ^ 2 + C a * X + C b` with negative discriminant `a ^ 2 - 4 * b < 0` (and hence `0 < b`) via
   `Polynomial.monic_irreducible_quadratic_iff` and
   `Polynomial.coeff_zero_pos_of_monic_irreducible_quadratic`, and establishes pairwise coprimality
   for distinct linear factors `X - C r`, distinct monic irreducibles, and linear versus
   degree-`2` irreducible factors.
2. **Real polynomial factorization**:
   groups repeated linear and quadratic factors in the real fundamental theorem of algebra to
   factor every nonzero `p : R[X]` into powers of distinct linear and monic irreducible quadratic
   polynomials (`Polynomial.exists_realFactors`), and specializes to squarefree polynomials with
   all exponents equal to `1` (`Polynomial.exists_realFactors_of_squarefree`).
3. **General, squarefree, and unique real partial fractions in `RatFunc R`**:
   decomposes every `f : RatFunc R` into a polynomial quotient `P : R[X]` (with sharp degree
   bounds relative to `f.num` and `f.denom`), a sum over distinct real poles `d i` of powers
   `(X - C (d i)) ^ (r + 1)` with constant numerators `D i r`, and a sum over distinct
   irreducible quadratics `X ^ 2 + C (a l) * X + C (b l)` (`a l ^ 2 - 4 * b l < 0`) with linear
   numerators `A l r * X + B l r` (`RatFunc.exists_realPartialFraction`), specializes to
   squarefree denominators (`RatFunc.exists_realPartialFraction_of_squarefree`), and proves
   uniqueness for fixed denominator factors (`RatFunc.realPartialFraction_unique`).
4. **Canonical rational factorization and witnesses**:
   factors any nonzero `f : RatFunc R` into its nonzero leading scalar and disjoint powers of
   distinct linear and irreducible quadratic polynomials in numerator and denominator
   (`RatFunc.exists_realFactorization`), accompanied by concrete computations over `ℝ` and a
   separating witness over `ℚ` showing `IsRealClosed` cannot be dropped.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `Polynomial.isCoprime_X_sub_C_of_ne`, `Polynomial.isCoprime_of_monic_irreducible_of_ne`,
  `Polynomial.isCoprime_X_sub_C_of_irreducible_natDegree_two`: field-level coprimality of
  linear and irreducible factors.
* `Polynomial.monic_irreducible_quadratic_iff`,
  `Polynomial.coeff_zero_pos_of_monic_irreducible_quadratic`,
  `Polynomial.isCoprime_quadratic_of_ne`, `Polynomial.isCoprime_X_sub_C_quadratic`:
  negative-discriminant characterization and coprimality of monic irreducible quadratics over
  ordered real closed fields.
* `Polynomial.exists_realFactors`, `Polynomial.exists_realFactors_of_squarefree`: grouped
  real polynomial factorization for general nonzero and squarefree polynomials.
* `RatFunc.exists_realPartialFraction`, `RatFunc.exists_realPartialFraction_of_squarefree`,
  `RatFunc.realPartialFraction_unique`: general, squarefree-denominator, and unique real partial
  fraction decompositions in `RatFunc R`.
* `RatFunc.exists_realFactorization`: canonical reduced factorization of nonzero rational
  functions over `R`.
* `RatFunc.partialFraction_inv_X_sq_sub_one_real`,
  `RatFunc.partialFraction_X_div_sq_mul_quad_real`,
  `RatFunc.not_exists_realPartialFraction_rat_witness`: concrete decompositions over `ℝ` and
  separating counterexample over `ℚ`.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. IV, Sections
  1--5; Ch. VI, Section 2, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu2006] (2006),
  Algorithms and Computation in Mathematics 10, Ch. 2, Section 2.1, doi:10.1007/3-540-33099-2, ISBN
  978-3-540-33098-1.
* Andrew Mackay, *Representation of arbitrary rational functions and polynomials by non-Foster
  resistor-capacitor-inductor networks*, arXiv:2609.06047 (2026) (source licensed under CC BY
  4.0).

## Tags

real closed field, rational function, partial fraction decomposition, irreducible quadratic
-/

public section

namespace Polynomial

section QuadraticAndCoprime

private lemma quadratic_natDegree {R : Type*} [Semiring R] [Nontrivial R] (a b : R) :
    (X ^ 2 + C a * X + C b).natDegree = 2 := by
  compute_degree!

private lemma quadratic_monic {R : Type*} [CommRing R] [Nontrivial R] (a b : R) :
    (X ^ 2 + C a * X + C b).Monic := by
  have hlt : (C a * X + C b).degree < (X ^ 2 : R[X]).degree := by
    rw [degree_X_pow 2]
    exact degree_linear_lt
  simpa only [add_assoc] using (monic_X_pow 2).add_of_left hlt

private lemma quadratic_coeff_one {R : Type*} [CommRing R] (a b : R) :
    (X ^ 2 + C a * X + C b).coeff 1 = a := by
  simp

private lemma quadratic_coeff_zero {R : Type*} [CommRing R] (a b : R) :
    (X ^ 2 + C a * X + C b).coeff 0 = b := by
  simp

private lemma quadratic_inj {R : Type*} [CommRing R] {a₁ b₁ a₂ b₂ : R}
    (h : X ^ 2 + C a₁ * X + C b₁ = X ^ 2 + C a₂ * X + C b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := congrArg (fun p : R[X] ↦ p.coeff 1) h
  have h0 := congrArg (fun p : R[X] ↦ p.coeff 0) h
  simp only [quadratic_coeff_one, quadratic_coeff_zero] at h1 h0
  exact ⟨h1, h0⟩

section FieldCoprime

variable {R : Type*} [Field R]

/-- Over any field `R`, distinct monic linear polynomials `X - C a` and `X - C b` are coprime. -/
theorem isCoprime_X_sub_C_of_ne {a b : R} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) :=
  isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit

/-- Over any field `R`, distinct monic irreducible polynomials are coprime. -/
theorem isCoprime_of_monic_irreducible_of_ne {p q : R[X]}
    (hp : p.Monic) (hpi : Irreducible p) (hq : q.Monic) (hqi : Irreducible q) (hpq : p ≠ q) :
    IsCoprime p q := by
  rcases hpi.isCoprime_or_dvd q with hcop | ⟨u, hu⟩
  · exact hcop
  · exfalso
    rcases hqi.isUnit_or_isUnit hu with hpu | hu_unit
    · exact hpi.not_isUnit hpu
    · exact hpq (eq_of_monic_of_associated hp hq ⟨hu_unit.unit, hu.symm⟩)

/-- Over any field `R`, every linear polynomial `X - C r` is coprime to every irreducible
polynomial `q` of degree `2`. -/
theorem isCoprime_X_sub_C_of_irreducible_natDegree_two (r : R) {q : R[X]}
    (hqi : Irreducible q) (hqd : q.natDegree = 2) :
    IsCoprime (X - C r) q := by
  rcases (irreducible_X_sub_C r).isCoprime_or_dvd q with hcop | hdvd
  · exact hcop
  · exfalso
    exact hqi.not_isRoot_of_natDegree_ne_one (by omega) (dvd_iff_isRoot.mp hdvd)

end FieldCoprime

section RealClosedQuadratic

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- Over an ordered real closed field `R`, a polynomial `q : R[X]` is monic, irreducible, and of
degree `2` if and only if `q = X ^ 2 + C a * X + C b` for some `a, b : R` with negative
discriminant `a ^ 2 - 4 * b < 0` (which in particular forces `0 < b`). -/
theorem monic_irreducible_quadratic_iff {q : R[X]} :
    q.Monic ∧ Irreducible q ∧ q.natDegree = 2 ↔
      ∃ a b : R, a ^ 2 - 4 * b < 0 ∧ q = X ^ 2 + C a * X + C b := by
  constructor
  · rintro ⟨hqm, hqi, hqd⟩
    refine ⟨q.coeff 1, q.coeff 0, ?_, ?_⟩
    · have hdisc := (irreducible_iff_natDegree_or_discrim_neg.mp hqi).resolve_left (by omega)
      have hc2 : q.coeff 2 = 1 := by
        simpa only [Monic.def, leadingCoeff, hqd] using hqm
      simpa only [discrim, hc2, mul_one] using hdisc.2
    · have hrepr := eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le hqd.le)
      have hc2 : q.coeff 2 = 1 := by
        simpa only [Monic.def, leadingCoeff, hqd] using hqm
      simpa only [hc2, C_1, one_mul] using hrepr
  · rintro ⟨a, b, hdisc, rfl⟩
    have hdeg : (X ^ 2 + C a * X + C b).natDegree = 2 := quadratic_natDegree a b
    have hc2 : (X ^ 2 + C a * X + C b).coeff 2 = 1 := by
      simpa only [Monic.def, leadingCoeff, hdeg] using quadratic_monic a b
    refine ⟨quadratic_monic a b, ?_, hdeg⟩
    refine irreducible_iff_natDegree_or_discrim_neg.mpr (.inr ⟨hdeg, ?_⟩)
    simpa only [discrim, hc2, quadratic_coeff_one, quadratic_coeff_zero, mul_one] using hdisc

/-- Over an ordered real closed field `R`, every monic irreducible quadratic polynomial has
strictly positive constant term `0 < q.coeff 0`. -/
theorem coeff_zero_pos_of_monic_irreducible_quadratic {q : R[X]}
    (hqm : q.Monic) (hqi : Irreducible q) (hqd : q.natDegree = 2) :
    0 < q.coeff 0 := by
  obtain ⟨a, b, hdisc, hq⟩ := monic_irreducible_quadratic_iff.mp ⟨hqm, hqi, hqd⟩
  have hb : q.coeff 0 = b := by rw [hq, quadratic_coeff_zero]
  rw [hb]
  linarith [sq_nonneg a]

/-- Over an ordered real closed field `R`, distinct monic quadratics with negative discriminant
are coprime. -/
theorem isCoprime_quadratic_of_ne {a₁ b₁ a₂ b₂ : R}
    (h₁ : a₁ ^ 2 - 4 * b₁ < 0) (h₂ : a₂ ^ 2 - 4 * b₂ < 0) (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    IsCoprime (X ^ 2 + C a₁ * X + C b₁) (X ^ 2 + C a₂ * X + C b₂) := by
  have hq₁ := monic_irreducible_quadratic_iff.mpr ⟨a₁, b₁, h₁, rfl⟩
  have hq₂ := monic_irreducible_quadratic_iff.mpr ⟨a₂, b₂, h₂, rfl⟩
  refine isCoprime_of_monic_irreducible_of_ne hq₁.1 hq₁.2.1 hq₂.1 hq₂.2.1 fun heq ↦ ?_
  obtain ⟨ha, hb⟩ := quadratic_inj heq
  exact hne (Prod.ext ha hb)

/-- Over an ordered real closed field `R`, any linear factor `X - C r` is coprime to any monic
quadratic `X ^ 2 + C a * X + C b` with negative discriminant. -/
theorem isCoprime_X_sub_C_quadratic (r : R) {a b : R} (h : a ^ 2 - 4 * b < 0) :
    IsCoprime (X - C r) (X ^ 2 + C a * X + C b) := by
  have hq := monic_irreducible_quadratic_iff.mpr ⟨a, b, h, rfl⟩
  exact isCoprime_X_sub_C_of_irreducible_natDegree_two r hq.2.1 hq.2.2

end RealClosedQuadratic

end QuadraticAndCoprime

section RealFactors

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Grouped Real Polynomial Factorization.** Over an ordered real closed field `R`, every
nonzero polynomial `p : R[X]` factors as its leading coefficient times a product of positive
powers of pairwise distinct monic linear factors `X - C (d i)` and positive powers of pairwise
distinct monic irreducible quadratics `X ^ 2 + C (a l) * X + C (b l)` with `a l ^ 2 - 4 * b l < 0`,
with degrees summing to `p.natDegree`. -/
theorem exists_realFactors {p : R[X]} (hp : p ≠ 0) :
    ∃ (m n : ℕ) (d : Fin m → R) (j : Fin m → ℕ)
      (a b : Fin n → R) (k : Fin n → ℕ),
      Function.Injective d ∧
      Function.Injective (fun l ↦ (a l, b l)) ∧
      (∀ i, 0 < j i) ∧
      (∀ l, 0 < k l ∧ a l ^ 2 - 4 * b l < 0) ∧
      (∑ i, j i) + 2 * (∑ l, k l) = p.natDegree ∧
      p = C p.leadingCoeff *
        (∏ i : Fin m, (X - C (d i)) ^ j i) *
        (∏ l : Fin n, (X ^ 2 + C (a l) * X + C (b l)) ^ k l) := by
  classical
  -- Step 1: Enumerate distinct real roots and distinct monic irreducible quadratic factors.
  obtain ⟨Q, hQ, hp_eq⟩ := exists_prod_linear_mul_quadratics_of_isRealClosed hp
  let eLin := p.roots.toFinset.equivFin.symm
  let eQuad := Q.toFinset.equivFin.symm
  let m : ℕ := p.roots.toFinset.card
  let n : ℕ := Q.toFinset.card
  let d : Fin m → R := fun i ↦ (eLin i).val
  let j : Fin m → ℕ := fun i ↦ p.rootMultiplicity (d i)
  let qf : Fin n → R[X] := fun l ↦ (eQuad l).val
  let a : Fin n → R := fun l ↦ (qf l).coeff 1
  let b : Fin n → R := fun l ↦ (qf l).coeff 0
  let k : Fin n → ℕ := fun l ↦ Q.count (qf l)
  have hq_mem : ∀ l : Fin n, qf l ∈ Q := fun l ↦ Multiset.mem_toFinset.mp (eQuad l).property
  have hq_spec : ∀ l : Fin n,
      (qf l).Monic ∧ Irreducible (qf l) ∧ (qf l).natDegree = 2 := fun l ↦ hQ _ (hq_mem l)
  have hq_form : ∀ l : Fin n,
      a l ^ 2 - 4 * b l < 0 ∧ qf l = X ^ 2 + C (a l) * X + C (b l) := by
    intro l
    obtain ⟨a', b', hdisc, heq⟩ := monic_irreducible_quadratic_iff.mp (hq_spec l)
    have ha : a l = a' := by
      dsimp [a]
      rw [heq, quadratic_coeff_one]
    have hb : b l = b' := by
      dsimp [b]
      rw [heq, quadratic_coeff_zero]
    rw [ha, hb]
    exact ⟨hdisc, heq⟩
  -- Step 2: Verify injectivity of factor parameters and positivity of multiplicities.
  have hd_inj : Function.Injective d :=
    Subtype.coe_injective.comp eLin.injective
  have hab_inj : Function.Injective (fun l ↦ (a l, b l)) := by
    intro l₁ l₂ hpair
    have hq_eq : qf l₁ = qf l₂ := by
      rw [(hq_form l₁).2, (hq_form l₂).2]
      have ha : a l₁ = a l₂ := congrArg Prod.fst hpair
      have hb : b l₁ = b l₂ := congrArg Prod.snd hpair
      rw [ha, hb]
    exact eQuad.injective (Subtype.ext hq_eq)
  have hj_pos : ∀ i : Fin m, 0 < j i := by
    intro i
    have hmem : d i ∈ p.roots := Multiset.mem_toFinset.mp (eLin i).property
    exact (rootMultiplicity_pos hp).mpr (isRoot_of_mem_roots hmem)
  have hk_spec : ∀ l : Fin n, 0 < k l ∧ a l ^ 2 - 4 * b l < 0 :=
    fun l ↦ ⟨Multiset.count_pos.mpr (hq_mem l), (hq_form l).1⟩
  -- Step 3: Regroup multiset products into indexed finite products.
  have hlin_prod :
      (p.roots.map fun r ↦ X - C r).prod = ∏ i : Fin m, (X - C (d i)) ^ j i := by
    rw [prod_multiset_root_eq_finset_root, ← Finset.prod_coe_sort p.roots.toFinset]
    exact (Fintype.prod_equiv eLin (fun i ↦ (X - C (d i)) ^ j i)
      (fun r ↦ (X - C r.val) ^ p.rootMultiplicity r.val) fun _ ↦ rfl).symm
  have hquad_prod :
      Q.prod = ∏ l : Fin n, (X ^ 2 + C (a l) * X + C (b l)) ^ k l := by
    rw [Finset.prod_multiset_count, ← Finset.prod_coe_sort Q.toFinset]
    refine (Fintype.prod_equiv eQuad
      (fun l ↦ (X ^ 2 + C (a l) * X + C (b l)) ^ k l)
      (fun q ↦ q.val ^ Q.count q.val) fun l ↦ ?_).symm
    dsimp [k, qf]
    rw [← (hq_form l).2]
  have hp_fact : p = C p.leadingCoeff *
      (∏ i : Fin m, (X - C (d i)) ^ j i) *
      (∏ l : Fin n, (X ^ 2 + C (a l) * X + C (b l)) ^ k l) := by
    rw [← hlin_prod, ← hquad_prod]
    exact hp_eq
  -- Step 4: Match total degree using monicity of the linear and quadratic products.
  have hlin_monic : (∏ i : Fin m, (X - C (d i)) ^ j i).Monic :=
    monic_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C (d i)).pow (j i)
  have hquad_monic : (∏ l : Fin n, (X ^ 2 + C (a l) * X + C (b l)) ^ k l).Monic :=
    monic_prod_of_monic _ _ fun l _ ↦ (quadratic_monic (a l) (b l)).pow (k l)
  have hdeg : (∑ i : Fin m, j i) + 2 * (∑ l : Fin n, k l) = p.natDegree := by
    have hdeg_lin : (∏ i : Fin m, (X - C (d i)) ^ j i).natDegree = ∑ i : Fin m, j i := by
      rw [natDegree_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C (d i)).pow (j i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    have hdeg_quad :
        (∏ l : Fin n, (X ^ 2 + C (a l) * X + C (b l)) ^ k l).natDegree =
          2 * ∑ l : Fin n, k l := by
      rw [natDegree_prod_of_monic _ _ fun l _ ↦ (quadratic_monic (a l) (b l)).pow (k l),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [natDegree_pow, quadratic_natDegree, mul_comm]
    conv_rhs => rw [hp_fact]
    rw [mul_assoc, natDegree_C_mul (leadingCoeff_ne_zero.mpr hp),
      natDegree_mul hlin_monic.ne_zero hquad_monic.ne_zero, hdeg_lin, hdeg_quad]
  exact ⟨m, n, d, j, a, b, k, hd_inj, hab_inj, hj_pos, hk_spec, hdeg, hp_fact⟩

private lemma exp_eq_one_of_squarefree {S : Type*} [CommRing S] {p q : S}
    (hp : Squarefree p) (hq : Irreducible q) {e : ℕ} (he_pos : 0 < e) (hdvd : q ^ e ∣ p) :
    e = 1 := by
  by_contra hne
  have hge : 2 ≤ e := by omega
  have hsq : q * q ∣ p := by
    rw [← sq]
    exact (pow_dvd_pow q hge).trans hdvd
  exact hq.not_isUnit (hp q hsq)

/-- **Squarefree Real Polynomial Factorization.** Over an ordered real closed field `R`, every
squarefree polynomial `p : R[X]` factors as its leading coefficient times a product of pairwise
distinct monic linear factors `X - C (d i)` and pairwise distinct monic irreducible quadratics
`X ^ 2 + C (a l) * X + C (b l)` with `a l ^ 2 - 4 * b l < 0` and `m + 2 * n = p.natDegree`. -/
theorem exists_realFactors_of_squarefree {p : R[X]} (hp : Squarefree p) :
    ∃ (m n : ℕ) (d : Fin m → R) (a b : Fin n → R),
      Function.Injective d ∧
      Function.Injective (fun l ↦ (a l, b l)) ∧
      (∀ l, a l ^ 2 - 4 * b l < 0) ∧
      m + 2 * n = p.natDegree ∧
      p = C p.leadingCoeff *
        (∏ i : Fin m, (X - C (d i))) *
        (∏ l : Fin n, (X ^ 2 + C (a l) * X + C (b l))) := by
  obtain ⟨m, n, d, j, a, b, k, hd, hab, hj, hk, hdeg, hp_eq⟩ :=
    exists_realFactors hp.ne_zero
  have hj_one : ∀ i : Fin m, j i = 1 := fun i ↦
    exp_eq_one_of_squarefree hp (irreducible_X_sub_C (d i)) (hj i) <| by
      rw [hp_eq]
      exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _) _
  have hk_one : ∀ l : Fin n, k l = 1 := fun l ↦
    exp_eq_one_of_squarefree hp
      (monic_irreducible_quadratic_iff.mpr ⟨a l, b l, (hk l).2, rfl⟩).2.1 (hk l).1 <| by
        rw [hp_eq]
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ l)) _
  refine ⟨m, n, d, a, b, hd, hab, fun l ↦ (hk l).2, ?_, ?_⟩
  · simpa [hj_one, hk_one] using hdeg
  · simpa [hj_one, hk_one] using hp_eq

end RealFactors

end Polynomial

namespace RatFunc

open Polynomial

private noncomputable def rfFactor {R : Type*} [CommRing R] {m n : ℕ}
    (d : Fin m → R) (a b : Fin n → R) : Fin m ⊕ Fin n → R[X]
  | .inl i => Polynomial.X - Polynomial.C (d i)
  | .inr l => Polynomial.X ^ 2 + Polynomial.C (a l) * Polynomial.X + Polynomial.C (b l)

private lemma rfFactor_monic {R : Type*} [CommRing R] [Nontrivial R] {m n : ℕ}
    (d : Fin m → R) (a b : Fin n → R) (z : Fin m ⊕ Fin n) :
    (rfFactor d a b z).Monic := by
  cases z with
  | inl i => exact monic_X_sub_C (d i)
  | inr l => exact quadratic_monic (a l) (b l)

private lemma rfFactor_inv_mul_cancel {R : Type*} [Field R] {m n : ℕ}
    (d : Fin m → R) (a b : Fin n → R) (z : Fin m ⊕ Fin n) :
    (algebraMap R[X] (RatFunc R) (rfFactor d a b z))⁻¹ *
      algebraMap R[X] (RatFunc R) (rfFactor d a b z) = 1 :=
  inv_mul_cancel₀ (algebraMap_ne_zero (rfFactor_monic d a b z).ne_zero)

section PartialFractionHelpers

variable {R : Type*} [Field R]

private lemma rfFactor_rem_inl_eq_C {m n : ℕ} {d : Fin m → R} {a b : Fin n → R}
    {i : Fin m} {rem : R[X]} (hdeg : rem.degree < (rfFactor d a b (.inl i)).degree) :
    rem = Polynomial.C (rem.coeff 0) := by
  by_cases hr0 : rem = 0
  · simp [hr0]
  · have hnat : rem.natDegree < (rfFactor d a b (.inl i)).natDegree :=
      natDegree_lt_natDegree hr0 hdeg
    have hg1 : (rfFactor d a b (.inl i)).natDegree = 1 := by simp [rfFactor]
    exact eq_C_of_natDegree_eq_zero (by omega)

private lemma rfFactor_rem_inr_eq_linear {m n : ℕ} {d : Fin m → R} {a b : Fin n → R}
    {l : Fin n} {rem : R[X]} (hdeg : rem.degree < (rfFactor d a b (.inr l)).degree) :
    rem = Polynomial.C (rem.coeff 1) * Polynomial.X + Polynomial.C (rem.coeff 0) := by
  by_cases hr0 : rem = 0
  · simp [hr0]
  · have hnat : rem.natDegree < (rfFactor d a b (.inr l)).natDegree :=
      natDegree_lt_natDegree hr0 hdeg
    have hg2 : (rfFactor d a b (.inr l)).natDegree = 2 := by
      dsimp [rfFactor]
      exact quadratic_natDegree (a l) (b l)
    exact eq_X_add_C_of_natDegree_le_one (by omega)

private lemma partialFraction_num_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : RatFunc R} {g : ι → R[X]} {np : ι → ℕ} {gi : ι → RatFunc R}
    (hgi : ∀ z, gi z * algebraMap R[X] (RatFunc R) (g z) = 1)
    {P : R[X]} {rem : (z : ι) → Fin (np z) → R[X]}
    (hprod : ∏ z : ι, g z ^ np z = f.denom)
    (hpf : algebraMap R[X] (RatFunc R) f.num * ∏ z : ι, gi z ^ np z =
      algebraMap R[X] (RatFunc R) P +
        ∑ z : ι, ∑ r : Fin (np z), algebraMap R[X] (RatFunc R) (rem z r) * gi z ^ (r.val + 1)) :
    f.num = P * f.denom +
      ∑ z : ι, ∑ r : Fin (np z),
        rem z r * g z ^ (np z - (r.val + 1)) * ∏ w ∈ Finset.univ.erase z, g w ^ np w := by
  apply RatFunc.algebraMap_injective R
  have hmul := congrArg (· * algebraMap R[X] (RatFunc R) (∏ z : ι, g z ^ np z)) hpf
  have hlhs : (algebraMap R[X] (RatFunc R) f.num * ∏ z : ι, gi z ^ np z) *
      algebraMap R[X] (RatFunc R) (∏ z : ι, g z ^ np z) =
      algebraMap R[X] (RatFunc R) f.num := by
    rw [mul_assoc, map_prod]
    have hprod_one : (∏ z : ι, gi z ^ np z) *
        (∏ z : ι, algebraMap R[X] (RatFunc R) (g z ^ np z)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun z _ ↦ ?_
      rw [map_pow, ← mul_pow, hgi z, one_pow]
    rw [hprod_one, mul_one]
  have hterm : ∀ z : ι, ∀ r : Fin (np z),
      (algebraMap R[X] (RatFunc R) (rem z r) * gi z ^ (r.val + 1)) *
        algebraMap R[X] (RatFunc R) (∏ w : ι, g w ^ np w) =
        algebraMap R[X] (RatFunc R)
          (rem z r * g z ^ (np z - (r.val + 1)) * ∏ w ∈ Finset.univ.erase z, g w ^ np w) := by
    intro z r
    have hpow : g z ^ np z = g z ^ (r.val + 1) * g z ^ (np z - (r.val + 1)) := by
      rw [← pow_add]
      congr 1
      have := r.isLt
      omega
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z), hpow, map_mul, map_mul, map_pow]
    calc
      algebraMap R[X] (RatFunc R) (rem z r) * gi z ^ (r.val + 1) *
          (algebraMap R[X] (RatFunc R) (g z) ^ (r.val + 1) *
            algebraMap R[X] (RatFunc R) (g z ^ (np z - (r.val + 1))) *
            algebraMap R[X] (RatFunc R) (∏ w ∈ Finset.univ.erase z, g w ^ np w))
          = algebraMap R[X] (RatFunc R) (rem z r) *
              (gi z * algebraMap R[X] (RatFunc R) (g z)) ^ (r.val + 1) *
              algebraMap R[X] (RatFunc R) (g z ^ (np z - (r.val + 1))) *
              algebraMap R[X] (RatFunc R) (∏ w ∈ Finset.univ.erase z, g w ^ np w) := by
        rw [mul_pow]
        ring
      _ = algebraMap R[X] (RatFunc R)
            (rem z r * g z ^ (np z - (r.val + 1)) * ∏ w ∈ Finset.univ.erase z, g w ^ np w) := by
        rw [hgi z, one_pow, mul_one, ← map_mul, ← map_mul]
  rw [hlhs, add_mul, Finset.sum_mul] at hmul
  simp_rw [Finset.sum_mul, hterm] at hmul
  rw [← map_mul, hprod] at hmul
  simpa only [map_add, map_sum] using hmul

private lemma partialFraction_remSum_degree_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : RatFunc R} {g : ι → R[X]} {np : ι → ℕ}
    (hg : ∀ z, (g z).Monic)
    {rem : (z : ι) → Fin (np z) → R[X]}
    (hprod : ∏ z : ι, g z ^ np z = f.denom)
    (hrem_deg : ∀ z ∈ (Finset.univ : Finset ι), ∀ r, (rem z r).degree < (g z).degree) :
    (∑ z : ι, ∑ r : Fin (np z),
      rem z r * g z ^ (np z - (r.val + 1)) * ∏ w ∈ Finset.univ.erase z, g w ^ np w).degree <
      f.denom.degree := by
  have hden_pos : (⊥ : WithBot ℕ) < f.denom.degree :=
    bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (denom_ne_zero f))
  refine (degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff hden_pos]
  intro z _
  refine (degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff hden_pos]
  intro r _
  by_cases hr0 : rem z r = 0
  · simpa only [hr0, zero_mul, degree_zero] using hden_pos
  · have hg_mon : (g z).Monic := hg z
    have hC_mon : (∏ w ∈ Finset.univ.erase z, g w ^ np w).Monic :=
      monic_prod_of_monic _ _ fun w _ ↦ (hg w).pow (np w)
    have hrem_nat : (rem z r).natDegree < (g z).natDegree :=
      natDegree_lt_natDegree hr0 (hrem_deg z (Finset.mem_univ z) r)
    have hterm_nat :
        (rem z r * g z ^ (np z - (r.val + 1)) *
          ∏ w ∈ Finset.univ.erase z, g w ^ np w).natDegree < f.denom.natDegree := by
      have h1 : (rem z r * g z ^ (np z - (r.val + 1))).natDegree ≤
          (rem z r).natDegree + (g z ^ (np z - (r.val + 1))).natDegree := natDegree_mul_le
      have h2 : (rem z r * g z ^ (np z - (r.val + 1)) *
          ∏ w ∈ Finset.univ.erase z, g w ^ np w).natDegree ≤
          (rem z r * g z ^ (np z - (r.val + 1))).natDegree +
            (∏ w ∈ Finset.univ.erase z, g w ^ np w).natDegree := natDegree_mul_le
      have h3 : (g z ^ (np z - (r.val + 1))).natDegree = (np z - (r.val + 1)) * (g z).natDegree :=
        hg_mon.natDegree_pow _
      have h4 : f.denom.natDegree =
          np z * (g z).natDegree + (∏ w ∈ Finset.univ.erase z, g w ^ np w).natDegree := by
        rw [← hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z),
          natDegree_mul (hg_mon.pow _).ne_zero hC_mon.ne_zero, hg_mon.natDegree_pow _]
      have hle_exp : (rem z r).natDegree + (np z - (r.val + 1)) * (g z).natDegree <
          np z * (g z).natDegree := by
        have hr_le : r.val + 1 ≤ np z := r.isLt
        calc
          (rem z r).natDegree + (np z - (r.val + 1)) * (g z).natDegree
              < (g z).natDegree + (np z - (r.val + 1)) * (g z).natDegree :=
            Nat.add_lt_add_right hrem_nat _
          _ = (1 + (np z - (r.val + 1))) * (g z).natDegree := by rw [add_mul, one_mul]
          _ ≤ np z * (g z).natDegree := Nat.mul_le_mul_right _ (by omega)
      omega
    exact degree_le_natDegree.trans_lt
      (by simpa only [degree_eq_natDegree (denom_ne_zero f)] using Nat.cast_lt.mpr hterm_nat)

private lemma natDegree_num_eq_add_of_num_eq_quo_mul_denom {f : RatFunc R} {P remSum : R[X]}
    (hpoly_num : f.num = P * f.denom + remSum) (hrem_deg : remSum.degree < f.denom.degree)
    (hP0 : P ≠ 0) :
    f.num.natDegree = P.natDegree + f.denom.natDegree := by
  have hPf : remSum.degree < (P * f.denom).degree := by
    refine hrem_deg.trans_le ?_
    rw [degree_mul, degree_eq_natDegree (denom_ne_zero f)]
    exact le_add_of_nonneg_left (zero_le_degree_iff.mpr hP0)
  have hnum_deg : f.num.degree = (P * f.denom).degree := by
    rw [hpoly_num, degree_add_eq_left_of_degree_lt hPf]
  have hnum_ne : f.num ≠ 0 := by
    rw [← degree_ne_bot, hnum_deg]
    exact degree_ne_bot.mpr (mul_ne_zero hP0 (denom_ne_zero f))
  rw [← Nat.cast_inj (R := WithBot ℕ), ← degree_eq_natDegree hnum_ne, hnum_deg, degree_mul,
    degree_eq_natDegree hP0, degree_eq_natDegree (denom_ne_zero f), Nat.cast_add]

end PartialFractionHelpers

section PartialFractions

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

private lemma rfFactor_pairwise_coprime {m n : ℕ} {d : Fin m → R} {a b : Fin n → R}
    (hd : Function.Injective d) (hab : Function.Injective (fun l ↦ (a l, b l)))
    (hdisc : ∀ l, a l ^ 2 - 4 * b l < 0) :
    Set.Pairwise (Finset.univ : Finset (Fin m ⊕ Fin n)) fun z₁ z₂ ↦
      IsCoprime (rfFactor d a b z₁) (rfFactor d a b z₂) := by
  intro z₁ _ z₂ _ hne
  cases z₁ with
  | inl i₁ =>
    cases z₂ with
    | inl i₂ => exact isCoprime_X_sub_C_of_ne fun h ↦ hne (congrArg Sum.inl (hd h))
    | inr l₂ => exact isCoprime_X_sub_C_quadratic (d i₁) (hdisc l₂)
  | inr l₁ =>
    cases z₂ with
    | inl i₂ => exact (isCoprime_X_sub_C_quadratic (d i₂) (hdisc l₁)).symm
    | inr l₂ =>
      exact isCoprime_quadratic_of_ne (hdisc l₁) (hdisc l₂)
        fun h ↦ hne (congrArg Sum.inr (hab h))

private lemma exists_realPartialFraction_of_denom_eq (f : RatFunc R)
    {m n : ℕ} {d : Fin m → R} {j : Fin m → ℕ} {a b : Fin n → R} {k : Fin n → ℕ}
    (hd : Function.Injective d) (hab : Function.Injective (fun l ↦ (a l, b l)))
    (hdisc : ∀ l, a l ^ 2 - 4 * b l < 0)
    (hdenom : f.denom = (∏ i : Fin m, (Polynomial.X - Polynomial.C (d i)) ^ j i) *
      (∏ l : Fin n, (Polynomial.X ^ 2 + Polynomial.C (a l) * Polynomial.X +
        Polynomial.C (b l)) ^ k l)) :
    ∃ (P : R[X]) (D : (i : Fin m) → Fin (j i) → R) (A B : (l : Fin n) → Fin (k l) → R),
      (f.num.natDegree < f.denom.natDegree → P = 0) ∧
      (f.denom.natDegree ≤ f.num.natDegree →
        P.natDegree ≤ f.num.natDegree - f.denom.natDegree) ∧
      f = algebraMap R[X] (RatFunc R) P +
        (∑ i : Fin m, ∑ r : Fin (j i),
          RatFunc.C (D i r) / (RatFunc.X - RatFunc.C (d i)) ^ (r.val + 1)) +
        (∑ l : Fin n, ∑ r : Fin (k l),
          (RatFunc.C (A l r) * RatFunc.X + RatFunc.C (B l r)) /
            (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l)) ^ (r.val + 1)) := by
  classical
  -- Step 1: Apply algebraic partial fractions to the coprime monic denominator factors.
  let g := rfFactor d a b
  let np : Fin m ⊕ Fin n → ℕ := Sum.elim j k
  let gi : Fin m ⊕ Fin n → RatFunc R := fun z ↦ (algebraMap R[X] (RatFunc R) (g z))⁻¹
  have hg : ∀ z ∈ (Finset.univ : Finset (Fin m ⊕ Fin n)), (g z).Monic :=
    fun z _ ↦ rfFactor_monic d a b z
  have hgg := rfFactor_pairwise_coprime hd hab hdisc
  have hgi : ∀ z ∈ (Finset.univ : Finset (Fin m ⊕ Fin n)),
      gi z * algebraMap R[X] (RatFunc R) (g z) = 1 :=
    fun z _ ↦ rfFactor_inv_mul_cancel d a b z
  obtain ⟨P, rem, hrem_deg, hpf⟩ :=
    Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
      f.num hg hgg np hgi
  -- Step 2: Extract scalar coefficients from degree-bounded linear and quadratic remainders.
  let D : (i : Fin m) → Fin (j i) → R := fun i r ↦ (rem (.inl i) r).coeff 0
  let A : (l : Fin n) → Fin (k l) → R := fun l r ↦ (rem (.inr l) r).coeff 1
  let B : (l : Fin n) → Fin (k l) → R := fun l r ↦ (rem (.inr l) r).coeff 0
  have hrem_inl : ∀ (i : Fin m) (r : Fin (j i)), rem (.inl i) r = Polynomial.C (D i r) :=
    fun i r ↦ rfFactor_rem_inl_eq_C (hrem_deg (.inl i) (Finset.mem_univ _) r)
  have hrem_inr : ∀ (l : Fin n) (r : Fin (k l)),
      rem (.inr l) r = Polynomial.C (A l r) * Polynomial.X + Polynomial.C (B l r) :=
    fun l r ↦ rfFactor_rem_inr_eq_linear (hrem_deg (.inr l) (Finset.mem_univ _) r)
  have hprod_g : ∏ z : Fin m ⊕ Fin n, g z ^ np z = f.denom := by
    rw [Fintype.prod_sum_type, hdenom]
    rfl
  -- Step 3: Reassemble the partial fraction identity in `RatFunc R`.
  have hf_eq : f = algebraMap R[X] (RatFunc R) P +
      (∑ i : Fin m, ∑ r : Fin (j i),
        RatFunc.C (D i r) / (RatFunc.X - RatFunc.C (d i)) ^ (r.val + 1)) +
      (∑ l : Fin n, ∑ r : Fin (k l),
        (RatFunc.C (A l r) * RatFunc.X + RatFunc.C (B l r)) /
          (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l)) ^ (r.val + 1)) := by
    have hlhs : algebraMap R[X] (RatFunc R) f.num * ∏ z : Fin m ⊕ Fin n, gi z ^ np z = f := by
      have hprod_inv : ∏ z : Fin m ⊕ Fin n, gi z ^ np z =
          (algebraMap R[X] (RatFunc R) f.denom)⁻¹ := by
        rw [← hprod_g, map_prod]
        simp only [gi, inv_pow, ← map_pow, Finset.prod_inv_distrib]
      rw [hprod_inv, ← div_eq_mul_inv, num_div_denom]
    rw [← hlhs, hpf, Fintype.sum_sum_type, ← add_assoc]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hrem_inl i r, algebraMap_C]
      simp only [gi, g, rfFactor, map_sub, algebraMap_X, algebraMap_C, inv_pow, div_eq_mul_inv]
    · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hrem_inr l r]
      simp only [gi, g, rfFactor, map_add, map_mul, map_pow, algebraMap_X, algebraMap_C,
        inv_pow, div_eq_mul_inv]
  -- Step 4: Clear denominators to establish the sharp degree bounds on `P`.
  have hpoly_num := partialFraction_num_eq (rfFactor_inv_mul_cancel d a b) hprod_g hpf
  have hrem_deg_lt := partialFraction_remSum_degree_lt (rfFactor_monic d a b) hprod_g hrem_deg
  have hP_lt : f.num.natDegree < f.denom.natDegree → P = 0 := by
    intro hlt
    by_contra hP0
    have hnum_nat := natDegree_num_eq_add_of_num_eq_quo_mul_denom hpoly_num hrem_deg_lt hP0
    omega
  have hP_le : f.denom.natDegree ≤ f.num.natDegree →
      P.natDegree ≤ f.num.natDegree - f.denom.natDegree := by
    intro _
    by_cases hP0 : P = 0
    · simp [hP0]
    · have hnum_nat := natDegree_num_eq_add_of_num_eq_quo_mul_denom hpoly_num hrem_deg_lt hP0
      omega
  exact ⟨P, D, A, B, hP_lt, hP_le, hf_eq⟩

/-- **General Real Partial Fraction Decomposition.** Over an ordered real closed field `R`, every
rational function `f : RatFunc R` decomposes as a polynomial `P : R[X]` (zero when
`f.num.natDegree < f.denom.natDegree`, and of degree at most `f.num.natDegree - f.denom.natDegree`
otherwise) plus a sum of partial fractions with distinct linear denominators
`(X - C (d i)) ^ (r + 1)` and distinct monic negative-discriminant quadratic denominators
`(X ^ 2 + C (a l) * X + C (b l)) ^ (r + 1)`. -/
theorem exists_realPartialFraction (f : RatFunc R) :
    ∃ (P : R[X]) (m n : ℕ) (d : Fin m → R) (j : Fin m → ℕ)
      (a b : Fin n → R) (k : Fin n → ℕ)
      (D : (i : Fin m) → Fin (j i) → R)
      (A B : (l : Fin n) → Fin (k l) → R),
      Function.Injective d ∧
      Function.Injective (fun l ↦ (a l, b l)) ∧
      (∀ i, 0 < j i) ∧
      (∀ l, 0 < k l ∧ a l ^ 2 - 4 * b l < 0) ∧
      (∑ i, j i) + 2 * (∑ l, k l) = f.denom.natDegree ∧
      (f.num.natDegree < f.denom.natDegree → P = 0) ∧
      (f.denom.natDegree ≤ f.num.natDegree →
        P.natDegree ≤ f.num.natDegree - f.denom.natDegree) ∧
      f = algebraMap R[X] (RatFunc R) P +
        (∑ i : Fin m, ∑ r : Fin (j i),
          RatFunc.C (D i r) / (RatFunc.X - RatFunc.C (d i)) ^ (r.val + 1)) +
        (∑ l : Fin n, ∑ r : Fin (k l),
          (RatFunc.C (A l r) * RatFunc.X + RatFunc.C (B l r)) /
            (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l)) ^ (r.val + 1)) := by
  obtain ⟨m, n, d, j, a, b, k, hd, hab, hj, hk, hdeg, hf_den⟩ :=
    Polynomial.exists_realFactors (denom_ne_zero f)
  rw [(monic_denom f).leadingCoeff, Polynomial.C_1, one_mul] at hf_den
  obtain ⟨P, D, A, B, hlt, hle, hf_eq⟩ :=
    exists_realPartialFraction_of_denom_eq f hd hab (fun l ↦ (hk l).2) hf_den
  exact ⟨P, m, n, d, j, a, b, k, D, A, B, hd, hab, hj, hk, hdeg, hlt, hle, hf_eq⟩

/-- **Squarefree-Denominator Real Partial Fraction Decomposition.** Over an ordered real closed
field `R`, if `f : RatFunc R` has squarefree denominator, then all denominator factors occur to
exponent `1`, yielding a simple-pole and simple-irreducible-quadratic partial fraction
decomposition with `m + 2 * n = f.denom.natDegree`. -/
theorem exists_realPartialFraction_of_squarefree {f : RatFunc R} (hf : Squarefree f.denom) :
    ∃ (P : R[X]) (m n : ℕ) (d : Fin m → R)
      (a b : Fin n → R) (D : Fin m → R) (A B : Fin n → R),
      Function.Injective d ∧
      Function.Injective (fun l ↦ (a l, b l)) ∧
      (∀ l, a l ^ 2 - 4 * b l < 0) ∧
      m + 2 * n = f.denom.natDegree ∧
      (f.num.natDegree < f.denom.natDegree → P = 0) ∧
      (f.denom.natDegree ≤ f.num.natDegree →
        P.natDegree ≤ f.num.natDegree - f.denom.natDegree) ∧
      f = algebraMap R[X] (RatFunc R) P +
        (∑ i : Fin m, RatFunc.C (D i) / (RatFunc.X - RatFunc.C (d i))) +
        (∑ l : Fin n,
          (RatFunc.C (A l) * RatFunc.X + RatFunc.C (B l)) /
            (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l))) := by
  obtain ⟨m, n, d, a, b, hd, hab, hdisc, hdeg, hf_den⟩ :=
    Polynomial.exists_realFactors_of_squarefree hf
  rw [(monic_denom f).leadingCoeff, Polynomial.C_1, one_mul] at hf_den
  have hf_den' : f.denom = (∏ i : Fin m, (Polynomial.X - Polynomial.C (d i)) ^ 1) *
      (∏ l : Fin n, (Polynomial.X ^ 2 + Polynomial.C (a l) * Polynomial.X +
        Polynomial.C (b l)) ^ 1) := by
    simpa only [pow_one] using hf_den
  obtain ⟨P, D, A, B, hlt, hle, hf_eq⟩ :=
    exists_realPartialFraction_of_denom_eq f hd hab hdisc hf_den'
  refine ⟨P, m, n, d, a, b, (fun i ↦ D i 0), (fun l ↦ A l 0), (fun l ↦ B l 0),
    hd, hab, hdisc, hdeg, hlt, hle, ?_⟩
  simpa only [Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one] using hf_eq

/-- **Uniqueness of Real Partial Fraction Decomposition.** For a fixed collection of pairwise
distinct linear factors `X - C (d i)` and pairwise distinct negative-discriminant monic quadratics
`X ^ 2 + C (a l) * X + C (b l)` over an ordered real closed field `R`, the polynomial quotient `P`
and all partial-fraction scalar coefficients `D`, `A`, `B` are uniquely determined. -/
theorem realPartialFraction_unique {m n : ℕ} {d : Fin m → R} {j : Fin m → ℕ}
    {a b : Fin n → R} {k : Fin n → ℕ}
    (hd : Function.Injective d) (hab : Function.Injective (fun l ↦ (a l, b l)))
    (hdisc : ∀ l, a l ^ 2 - 4 * b l < 0)
    {P₁ P₂ : R[X]} {D₁ D₂ : (i : Fin m) → Fin (j i) → R}
    {A₁ A₂ B₁ B₂ : (l : Fin n) → Fin (k l) → R}
    (heq :
      algebraMap R[X] (RatFunc R) P₁ +
        (∑ i : Fin m, ∑ r : Fin (j i),
          RatFunc.C (D₁ i r) / (RatFunc.X - RatFunc.C (d i)) ^ (r.val + 1)) +
        (∑ l : Fin n, ∑ r : Fin (k l),
          (RatFunc.C (A₁ l r) * RatFunc.X + RatFunc.C (B₁ l r)) /
            (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l)) ^ (r.val + 1)) =
      algebraMap R[X] (RatFunc R) P₂ +
        (∑ i : Fin m, ∑ r : Fin (j i),
          RatFunc.C (D₂ i r) / (RatFunc.X - RatFunc.C (d i)) ^ (r.val + 1)) +
        (∑ l : Fin n, ∑ r : Fin (k l),
          (RatFunc.C (A₂ l r) * RatFunc.X + RatFunc.C (B₂ l r)) /
            (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l)) ^ (r.val + 1))) :
    P₁ = P₂ ∧ (∀ i r, D₁ i r = D₂ i r) ∧ (∀ l r, A₁ l r = A₂ l r) ∧ (∀ l r, B₁ l r = B₂ l r) := by
  classical
  -- Step 1: Assemble the monic pairwise-coprime factor basis and degree bounds.
  let g := rfFactor d a b
  let np : Fin m ⊕ Fin n → ℕ := Sum.elim j k
  let gi : Fin m ⊕ Fin n → RatFunc R := fun z ↦ (algebraMap R[X] (RatFunc R) (g z))⁻¹
  have hg : ∀ z ∈ (Finset.univ : Finset (Fin m ⊕ Fin n)), (g z).Monic :=
    fun z _ ↦ rfFactor_monic d a b z
  have hgg := rfFactor_pairwise_coprime hd hab hdisc
  have hgi : ∀ z ∈ (Finset.univ : Finset (Fin m ⊕ Fin n)),
      gi z * algebraMap R[X] (RatFunc R) (g z) = 1 :=
    fun z _ ↦ rfFactor_inv_mul_cancel d a b z
  let mkRem : ((i : Fin m) → Fin (j i) → R) → ((l : Fin n) → Fin (k l) → R) →
      ((l : Fin n) → Fin (k l) → R) → (z : Fin m ⊕ Fin n) → Fin (np z) → R[X]
    | D, _, _, .inl i => fun r ↦ Polynomial.C (D i r)
    | _, A, B, .inr l => fun r ↦ Polynomial.C (A l r) * Polynomial.X + Polynomial.C (B l r)
  have hrem_deg : ∀ D A B, ∀ z ∈ (Finset.univ : Finset (Fin m ⊕ Fin n)), ∀ r,
      (mkRem D A B z r).degree < (g z).degree := by
    intro D A B z _ r
    cases z with
    | inl i =>
      rw [show (g (.inl i)).degree = 1 by simp [g, rfFactor, degree_X_sub_C]]
      exact degree_C_le.trans_lt (by decide)
    | inr l =>
      have hdeg2 : (g (.inr l)).degree = 2 := by
        rw [degree_eq_natDegree (rfFactor_monic d a b (.inr l)).ne_zero]
        dsimp [g, rfFactor]
        rw [quadratic_natDegree]
        rfl
      rw [hdeg2]
      exact degree_linear_lt
  -- Step 2: Rewrite both sides into the indexed sum form and apply algebraic uniqueness.
  have hrew : ∀ P D A B,
      algebraMap R[X] (RatFunc R) P +
        (∑ i : Fin m, ∑ r : Fin (j i),
          RatFunc.C (D i r) / (RatFunc.X - RatFunc.C (d i)) ^ (r.val + 1)) +
        (∑ l : Fin n, ∑ r : Fin (k l),
          (RatFunc.C (A l r) * RatFunc.X + RatFunc.C (B l r)) /
            (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l)) ^ (r.val + 1)) =
      algebraMap R[X] (RatFunc R) P +
        ∑ z ∈ (Finset.univ : Finset (Fin m ⊕ Fin n)), ∑ r : Fin (np z),
          algebraMap R[X] (RatFunc R) (mkRem D A B z r) * gi z ^ (r.val + 1) := by
    intro P D A B
    rw [Fintype.sum_sum_type, ← add_assoc]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      simp [mkRem, gi, g, rfFactor, div_eq_mul_inv]
    · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      simp [mkRem, gi, g, rfFactor, div_eq_mul_inv]
  rw [hrew P₁ D₁ A₁ B₁, hrew P₂ D₂ A₂ B₂] at heq
  obtain ⟨hP, hR⟩ := Polynomial.quo_add_sum_rem_mul_pow_inverse_unique
    hg hgg hgi (fun z hz r ↦ hrem_deg D₁ A₁ B₁ z hz r)
    (fun z hz r ↦ hrem_deg D₂ A₂ B₂ z hz r) heq
  -- Step 3: Compare coefficients of the equal remainder polynomials.
  refine ⟨hP, fun i r ↦ ?_, fun l r ↦ ?_, fun l r ↦ ?_⟩
  · have hc := congrArg (fun p : R[X] ↦ p.coeff 0) (congrFun (hR (.inl i) (Finset.mem_univ _)) r)
    simpa [mkRem] using hc
  · have hc := congrArg (fun p : R[X] ↦ p.coeff 1) (congrFun (hR (.inr l) (Finset.mem_univ _)) r)
    simpa [mkRem] using hc
  · have hc := congrArg (fun p : R[X] ↦ p.coeff 0) (congrFun (hR (.inr l) (Finset.mem_univ _)) r)
    simpa [mkRem] using hc

end PartialFractions

section Factorization

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Real Rational Function Factorization.** Over an ordered real closed field `R`, every
nonzero rational function `f : RatFunc R` factors as `RatFunc.C c` (`c ≠ 0`) times a ratio of
products of positive powers of pairwise distinct linear factors `X - C (α i)` and `X - C (β j)`
(with `α i ≠ β j`) and a ratio of products of positive powers of pairwise distinct monic
negative-discriminant quadratic factors (disjoint between numerator and denominator). -/
theorem exists_realFactorization {f : RatFunc R} (hf : f ≠ 0) :
    ∃ (c : R) (u v w x : ℕ)
      (α : Fin u → R) (p : Fin u → ℕ) (β : Fin v → R) (q : Fin v → ℕ)
      (γ ε : Fin w → R) (p' : Fin w → ℕ) (ξ η : Fin x → R) (q' : Fin x → ℕ),
      c ≠ 0 ∧
      Function.Injective α ∧
      Function.Injective β ∧
      (∀ i j, α i ≠ β j) ∧
      Function.Injective (fun l ↦ (γ l, ε l)) ∧
      Function.Injective (fun r ↦ (ξ r, η r)) ∧
      (∀ l r, (γ l, ε l) ≠ (ξ r, η r)) ∧
      (∀ i, 0 < p i) ∧
      (∀ j, 0 < q j) ∧
      (∀ l, 0 < p' l ∧ γ l ^ 2 - 4 * ε l < 0) ∧
      (∀ r, 0 < q' r ∧ ξ r ^ 2 - 4 * η r < 0) ∧
      (∑ i, p i) + 2 * (∑ l, p' l) = f.num.natDegree ∧
      (∑ j, q j) + 2 * (∑ r, q' r) = f.denom.natDegree ∧
      f = RatFunc.C c *
        ((∏ i : Fin u, (RatFunc.X - RatFunc.C (α i)) ^ p i) /
          (∏ j : Fin v, (RatFunc.X - RatFunc.C (β j)) ^ q j)) *
        ((∏ l : Fin w,
          (RatFunc.X ^ 2 + RatFunc.C (γ l) * RatFunc.X + RatFunc.C (ε l)) ^ p' l) /
         (∏ r : Fin x,
          (RatFunc.X ^ 2 + RatFunc.C (ξ r) * RatFunc.X + RatFunc.C (η r)) ^ q' r)) := by
  -- Step 1: Factor the nonzero reduced numerator and monic denominator separately.
  have hnum0 : f.num ≠ 0 := RatFunc.num_ne_zero hf
  obtain ⟨u, w, α, p, γ, ε, p', hα, hγε, hp, hp', hdeg_num, hnum_eq⟩ :=
    Polynomial.exists_realFactors hnum0
  obtain ⟨v, x, β, q, ξ, η, q', hβ, hξη, hq, hq', hdeg_den, hden_eq⟩ :=
    Polynomial.exists_realFactors (denom_ne_zero f)
  rw [(monic_denom f).leadingCoeff, Polynomial.C_1, one_mul] at hden_eq
  -- Step 2: Deduce disjointness of numerator and denominator factors from coprimality.
  have hcop := isCoprime_num_denom f
  have hdisj_lin : ∀ i j, α i ≠ β j := by
    intro i j heq
    have hdvd_num : Polynomial.X - Polynomial.C (α i) ∣ f.num := by
      rw [hnum_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        ((dvd_pow_self _ (hp i).ne').trans
          (Finset.dvd_prod_of_mem (fun i' ↦ (Polynomial.X - Polynomial.C (α i')) ^ p i')
            (Finset.mem_univ i))) _) _
    have hdvd_den : Polynomial.X - Polynomial.C (α i) ∣ f.denom := by
      rw [hden_eq, heq]
      exact dvd_mul_of_dvd_left
        ((dvd_pow_self _ (hq j).ne').trans
          (Finset.dvd_prod_of_mem (fun j' ↦ (Polynomial.X - Polynomial.C (β j')) ^ q j')
            (Finset.mem_univ j))) _
    exact (irreducible_X_sub_C (α i)).not_isUnit (hcop.isUnit_of_dvd' hdvd_num hdvd_den)
  have hdisj_quad : ∀ l r, (γ l, ε l) ≠ (ξ r, η r) := by
    intro l r heq
    have hγ : γ l = ξ r := congrArg Prod.fst heq
    have hε : ε l = η r := congrArg Prod.snd heq
    let g := Polynomial.X ^ 2 + Polynomial.C (γ l) * Polynomial.X + Polynomial.C (ε l)
    have hgi : Irreducible g :=
      (monic_irreducible_quadratic_iff.mpr ⟨γ l, ε l, (hp' l).2, rfl⟩).2.1
    have hdvd_num : g ∣ f.num := by
      rw [hnum_eq]
      exact dvd_mul_of_dvd_right
        ((dvd_pow_self _ (hp' l).1.ne').trans
          (Finset.dvd_prod_of_mem
            (fun l' ↦ (Polynomial.X ^ 2 + Polynomial.C (γ l') * Polynomial.X +
              Polynomial.C (ε l')) ^ p' l') (Finset.mem_univ l))) _
    have hdvd_den : g ∣ f.denom := by
      rw [hden_eq]
      refine dvd_mul_of_dvd_right ?_ _
      have hdvd_r : g ∣ (Polynomial.X ^ 2 + Polynomial.C (ξ r) * Polynomial.X +
          Polynomial.C (η r)) ^ q' r := by
        rw [← hγ, ← hε]
        exact dvd_pow_self g (hq' r).1.ne'
      exact hdvd_r.trans
        (Finset.dvd_prod_of_mem
          (fun r' ↦ (Polynomial.X ^ 2 + Polynomial.C (ξ r') * Polynomial.X +
            Polynomial.C (η r')) ^ q' r') (Finset.mem_univ r))
    exact hgi.not_isUnit (hcop.isUnit_of_dvd' hdvd_num hdvd_den)
  -- Step 3: Substitute both factorizations into `f = f.num / f.denom` in `RatFunc R`.
  refine ⟨f.num.leadingCoeff, u, v, w, x, α, p, β, q, γ, ε, p', ξ, η, q',
    Polynomial.leadingCoeff_ne_zero.mpr hnum0, hα, hβ, hdisj_lin, hγε, hξη, hdisj_quad,
    hp, hq, hp', hq', hdeg_num, hdeg_den, ?_⟩
  conv_lhs => rw [← num_div_denom f, hnum_eq, hden_eq]
  simp only [map_mul, map_prod, map_pow, map_add, map_sub, algebraMap_C, algebraMap_X]
  ring

end Factorization

section Witnesses

private lemma exists_ratFunc_div_pow_mul_eq_algebraMap {R : Type*} [Field R]
    (num g Q : R[X]) (hg : g.Monic) {r m : ℕ} (hr : r < m) (hdvd : g ^ m ∣ Q) :
    ∃ P : R[X],
      (algebraMap R[X] (RatFunc R) num / (algebraMap R[X] (RatFunc R) g) ^ (r + 1)) *
        algebraMap R[X] (RatFunc R) Q = algebraMap R[X] (RatFunc R) P := by
  obtain ⟨C, hC⟩ := (pow_dvd_pow g (by omega : r + 1 ≤ m)).trans hdvd
  refine ⟨num * C, ?_⟩
  have hne : (algebraMap R[X] (RatFunc R) g) ^ (r + 1) ≠ 0 :=
    pow_ne_zero _ (algebraMap_ne_zero hg.ne_zero)
  have hden : algebraMap R[X] (RatFunc R) Q =
      (algebraMap R[X] (RatFunc R) g) ^ (r + 1) * algebraMap R[X] (RatFunc R) C := by
    rw [hC, map_mul, map_pow]
  rw [hden, ← mul_assoc, div_mul_cancel₀ _ hne, map_mul]

/-- Concrete squarefree real partial fraction decomposition of `1 / (X ^ 2 - 1)` in
`RatFunc ℝ`. -/
theorem partialFraction_inv_X_sq_sub_one_real :
    Squarefree (Polynomial.X ^ 2 - 1 : ℝ[X]) ∧
      (1 : RatFunc ℝ) / (RatFunc.X ^ 2 - 1) =
        RatFunc.C (1 / 2 : ℝ) / (RatFunc.X - 1) +
          RatFunc.C (-1 / 2 : ℝ) / (RatFunc.X + 1) := by
  refine ⟨?_, ?_⟩
  · have hfac : (Polynomial.X ^ 2 - 1 : ℝ[X]) = (Polynomial.X - 1) * (Polynomial.X + 1) := by ring
    rw [hfac, squarefree_mul_iff]
    refine ⟨?_, (irreducible_X_sub_C 1).squarefree, ?_⟩
    · simpa [Polynomial.C_1, sub_neg_eq_add] using
        (isCoprime_X_sub_C_of_ne (by norm_num : (1 : ℝ) ≠ -1)).isRelPrime
    · simpa [Polynomial.C_1, sub_neg_eq_add] using (irreducible_X_sub_C (-1 : ℝ)).squarefree
  · have h1 : (RatFunc.X - 1 : RatFunc ℝ) ≠ 0 := by
      simpa using algebraMap_ne_zero (X_sub_C_ne_zero (1 : ℝ))
    have h2 : (RatFunc.X + 1 : RatFunc ℝ) ≠ 0 := by
      simpa [Polynomial.C_1, sub_neg_eq_add] using algebraMap_ne_zero (X_sub_C_ne_zero (-1 : ℝ))
    have h12 : (RatFunc.X ^ 2 - 1 : RatFunc ℝ) ≠ 0 := by
      rw [show (RatFunc.X ^ 2 - 1 : RatFunc ℝ) = (RatFunc.X - 1) * (RatFunc.X + 1) by ring]
      exact mul_ne_zero h1 h2
    field_simp [h1, h2, h12]
    simp only [map_neg, map_div₀, map_one, map_ofNat]
    ring

/-- Concrete non-squarefree real partial fraction decomposition of
`X / ((X - 1) ^ 2 * (X ^ 2 + 1))` in `RatFunc ℝ`, featuring both a repeated real pole and a
negative-discriminant irreducible quadratic (`0 ^ 2 - 4 * 1 < 0`). -/
theorem partialFraction_X_div_sq_mul_quad_real :
    ((0 : ℝ) ^ 2 - 4 * 1 < 0) ∧
      (RatFunc.X : RatFunc ℝ) / ((RatFunc.X - 1) ^ 2 * (RatFunc.X ^ 2 + 1)) =
        RatFunc.C (1 / 2 : ℝ) / (RatFunc.X - 1) ^ 2 +
          RatFunc.C (-1 / 2 : ℝ) / (RatFunc.X ^ 2 + 1) := by
  refine ⟨by norm_num, ?_⟩
  have h1 : (RatFunc.X - 1 : RatFunc ℝ) ≠ 0 := by
    simpa using algebraMap_ne_zero (X_sub_C_ne_zero (1 : ℝ))
  have h2 : (RatFunc.X ^ 2 + 1 : RatFunc ℝ) ≠ 0 := by
    have hne : (Polynomial.X ^ 2 + 1 : ℝ[X]) ≠ 0 := by
      simpa using (quadratic_monic (0 : ℝ) 1).ne_zero
    simpa using algebraMap_ne_zero hne
  field_simp [h1, h2]
  simp only [map_neg, map_div₀, map_one, map_ofNat]
  ring

/-- Separating witness over `ℚ`: `1 / (X ^ 2 - 2) : RatFunc ℚ` admits no partial fraction
decomposition into linear factors `X - C (d i)` and negative-discriminant quadratic factors
`X ^ 2 + C (a l) * X + C (b l)` (`a l ^ 2 - 4 * b l < 0`), demonstrating that `IsRealClosed`
cannot be dropped in `RatFunc.exists_realPartialFraction`. -/
theorem not_exists_realPartialFraction_rat_witness :
    ¬ ∃ (P : ℚ[X]) (m n : ℕ) (d : Fin m → ℚ) (j : Fin m → ℕ)
      (a b : Fin n → ℚ) (k : Fin n → ℕ)
      (D : (i : Fin m) → Fin (j i) → ℚ)
      (A B : (l : Fin n) → Fin (k l) → ℚ),
      (∀ l, a l ^ 2 - 4 * b l < 0) ∧
      (1 : RatFunc ℚ) / (RatFunc.X ^ 2 - RatFunc.C 2) = algebraMap ℚ[X] (RatFunc ℚ) P +
        (∑ i : Fin m, ∑ r : Fin (j i),
          RatFunc.C (D i r) / (RatFunc.X - RatFunc.C (d i)) ^ (r.val + 1)) +
        (∑ l : Fin n, ∑ r : Fin (k l),
          (RatFunc.C (A l r) * RatFunc.X + RatFunc.C (B l r)) /
            (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l)) ^ (r.val + 1)) := by
  -- Step 1: Clear the hypothetical denominator product `Q` to deduce `(X ^ 2 - C 2) ∣ Q`.
  rintro ⟨P, m, n, d, j, a, b, k, D, A, B, hdisc, heq⟩
  let g := rfFactor d a b
  let np : Fin m ⊕ Fin n → ℕ := Sum.elim j k
  let Q : ℚ[X] := ∏ z : Fin m ⊕ Fin n, g z ^ np z
  have hg_mon : ∀ z, (g z).Monic := rfFactor_monic d a b
  have hmul : ∃ R : ℚ[X],
      ((1 : RatFunc ℚ) / (RatFunc.X ^ 2 - RatFunc.C 2)) *
        algebraMap ℚ[X] (RatFunc ℚ) Q = algebraMap ℚ[X] (RatFunc ℚ) R := by
    have hin_inl : ∀ i : Fin m, ∀ r : Fin (j i), ∃ R : ℚ[X],
        (RatFunc.C (D i r) / (RatFunc.X - RatFunc.C (d i)) ^ (r.val + 1)) *
          algebraMap ℚ[X] (RatFunc ℚ) Q = algebraMap ℚ[X] (RatFunc ℚ) R := by
      intro i r
      rw [← algebraMap_C (D i r), show (RatFunc.X - RatFunc.C (d i) : RatFunc ℚ) =
        algebraMap ℚ[X] (RatFunc ℚ) (g (.inl i)) by
        simp [g, rfFactor]]
      exact exists_ratFunc_div_pow_mul_eq_algebraMap (Polynomial.C (D i r)) (g (.inl i)) Q
        (hg_mon (.inl i)) r.isLt (Finset.dvd_prod_of_mem _ (Finset.mem_univ (Sum.inl i)))
    have hin_inr : ∀ l : Fin n, ∀ r : Fin (k l), ∃ R : ℚ[X],
        ((RatFunc.C (A l r) * RatFunc.X + RatFunc.C (B l r)) /
          (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l)) ^ (r.val + 1)) *
          algebraMap ℚ[X] (RatFunc ℚ) Q = algebraMap ℚ[X] (RatFunc ℚ) R := by
      intro l r
      rw [show (RatFunc.C (A l r) * RatFunc.X + RatFunc.C (B l r) : RatFunc ℚ) =
          algebraMap ℚ[X] (RatFunc ℚ)
            (Polynomial.C (A l r) * Polynomial.X + Polynomial.C (B l r)) by simp,
        show (RatFunc.X ^ 2 + RatFunc.C (a l) * RatFunc.X + RatFunc.C (b l) : RatFunc ℚ) =
          algebraMap ℚ[X] (RatFunc ℚ) (g (.inr l)) by simp [g, rfFactor]]
      exact exists_ratFunc_div_pow_mul_eq_algebraMap
        (Polynomial.C (A l r) * Polynomial.X + Polynomial.C (B l r)) (g (.inr l)) Q
        (hg_mon (.inr l)) r.isLt (Finset.dvd_prod_of_mem _ (Finset.mem_univ (Sum.inr l)))
    choose R₁ hR₁ using hin_inl
    choose R₂ hR₂ using hin_inr
    refine ⟨P * Q + (∑ i, ∑ r, R₁ i r) + (∑ l, ∑ r, R₂ l r), ?_⟩
    rw [heq, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.sum_mul, hR₁, hR₂, ← map_sum, ← map_mul, ← map_add]
  obtain ⟨R, hR⟩ := hmul
  have hp_mon : (Polynomial.X ^ 2 - Polynomial.C 2 : ℚ[X]).Monic := by
    simpa only [Polynomial.C_0, zero_mul, add_zero, Polynomial.C_neg, ← sub_eq_add_neg] using
      quadratic_monic (0 : ℚ) (-2)
  have hdvd_Q : (Polynomial.X ^ 2 - Polynomial.C 2 : ℚ[X]) ∣ Q := by
    refine ⟨R, RatFunc.algebraMap_injective ℚ ?_⟩
    have hne : (RatFunc.X ^ 2 - RatFunc.C 2 : RatFunc ℚ) ≠ 0 := by
      simpa using algebraMap_ne_zero hp_mon.ne_zero
    have hmul' := congrArg (· * (RatFunc.X ^ 2 - RatFunc.C 2 : RatFunc ℚ)) hR
    rw [mul_right_comm, div_mul_cancel₀ _ hne, one_mul] at hmul'
    rw [hmul', map_mul, map_sub, map_pow, algebraMap_X, algebraMap_C]
    ring
  -- Step 2: Use irreducibility of `X ^ 2 - C 2 : ℚ[X]` to extract a dividing factor `g z`.
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C 2 : ℚ[X]) := by
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [Finset.mem_Icc, hdeg]; decide)
      fun x hx ↦ ?_
    rw [IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hx
    have hnat : IsSquare (2 : ℕ) :=
      (Rat.isSquare_natCast_iff (n := 2)).mp ⟨x, by rw [← sq]; linear_combination -hx⟩
    obtain ⟨k, hk⟩ := hnat
    rcases le_or_gt k 1 with hk1 | hk2
    · interval_cases k <;> omega
    · nlinarith
  obtain ⟨z, _, hz_dvd⟩ := Prime.exists_mem_finset_dvd hirr.prime hdvd_Q
  have hgz : (Polynomial.X ^ 2 - Polynomial.C 2 : ℚ[X]) ∣ g z :=
    Prime.dvd_of_dvd_pow hirr.prime hz_dvd
  -- Step 3: Rule out linear factors by degree and quadratic factors by discriminant sign.
  cases z with
  | inl i =>
    have hle := natDegree_le_of_dvd hgz (X_sub_C_ne_zero (d i))
    dsimp [g, rfFactor] at hle
    have h1 : (Polynomial.X - Polynomial.C (d i) : ℚ[X]).natDegree = 1 := natDegree_X_sub_C _
    have h2 : (Polynomial.X ^ 2 - Polynomial.C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    omega
  | inr l =>
    obtain ⟨u, hu⟩ := hgz
    have hgl_ne : g (.inr l) ≠ 0 := (hg_mon (.inr l)).ne_zero
    have hu_ne : u ≠ 0 := right_ne_zero_of_mul (hu ▸ hgl_ne)
    have hdeg_sum := natDegree_mul hp_mon.ne_zero hu_ne
    have h2 : (Polynomial.X ^ 2 - Polynomial.C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    have h2' : (g (.inr l)).natDegree = 2 := by
      dsimp [g, rfFactor]
      exact quadratic_natDegree (a l) (b l)
    have hu_deg : u.natDegree = 0 := by
      rw [← hu, h2', h2] at hdeg_sum
      omega
    have hu_lc : u.leadingCoeff = 1 := by
      have hlc := congrArg leadingCoeff hu
      rw [(hg_mon (.inr l)).leadingCoeff, leadingCoeff_mul, hp_mon.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hu_one : u = 1 := by
      rw [eq_C_of_natDegree_eq_zero hu_deg]
      have h0 : u.coeff 0 = 1 := by
        simpa only [leadingCoeff, hu_deg] using hu_lc
      rw [h0, Polynomial.C_1]
    rw [hu_one, mul_one] at hu
    have hc1 := congrArg (fun p : ℚ[X] ↦ p.coeff 1) hu
    have hc0 := congrArg (fun p : ℚ[X] ↦ p.coeff 0) hu
    simp [g, rfFactor] at hc1 hc0
    have ha0 : a l = 0 := by linarith
    have hb2 : b l = -2 := by linarith
    have hbad := hdisc l
    rw [ha0, hb2] at hbad
    norm_num at hbad

end Witnesses

end RatFunc
