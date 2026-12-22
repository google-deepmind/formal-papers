module

public import PaperLib.FieldTheory.IsRealClosed.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Algebra.Polynomial.RealClosed.Quadratic
import TauCeti.Algebra.Polynomial.RealClosed.Sign
import TauCeti.Data.Finset.Jumps
import TauCeti.FieldTheory.RealClosure.AbstractRolle

/-!
# Polynomial Factorization, Positivity, Sums of Squares, and Extrema over Real Closed Fields

This module develops the univariate polynomial theory over arbitrary real closed fields `R`,
separating purely algebraic order-free factorization results over `[Field R] [IsRealClosed R]`
from ordered positivity, sum-of-squares, and extremal theorems over
`[Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]`:

1. **Irreducible polynomial classification and conjugate quadratic divisibility**:
   over any real closed field `R` (without fixing an order), every irreducible polynomial in `R[X]`
   has degree `1` or `2` (`Polynomial.natDegree_eq_one_or_two_of_irreducible`), and irreducibility
   is characterized equivalently by degree `1` or root-free degree `2`
   (`Polynomial.irreducible_iff_of_isRealClosed`), or over an ordered real closed field by negative
   quadratic discriminant (`Polynomial.irreducible_iff_natDegree_or_discrim_neg`). Evaluating in a
   quadratic algebra commutes with `star` (`Polynomial.aeval_star_quadraticAlgebra`), so any
   non-scalar root `z` in the complexification `QuadraticAlgebra R (-1) 0` yields conjugate linear
   divisibility in `R[i][X]` (`Polynomial.mul_star_dvd_map_quadraticAlgebra`) and irreducible monic
   quadratic divisibility in `R[X]` (`Polynomial.quadratic_dvd_of_aeval_quadraticAlgebra_eq_zero`,
   `Polynomial.irreducible_quadratic_of_im_ne_zero`).
2. **Real fundamental theorem of algebra and root-multiplicity consequences**:
   every nonzero polynomial `p : R[X]` over a real closed field factors into its leading
   coefficient, linear factors over `p.roots`, and monic irreducible quadratics
   (`Polynomial.exists_prod_linear_mul_quadratics_of_isRealClosed`). Consequently
   `p.natDegree - p.roots.card` is always even (`Polynomial.even_natDegree_sub_card_roots`), every
   odd-degree polynomial has a root in `R` of odd multiplicity
   (`Polynomial.exists_odd_rootMultiplicity_of_odd_natDegree`), and root multiplicities in any
   quadratic algebra `QuadraticAlgebra R a b` are invariant under conjugation
   (`Polynomial.rootMultiplicity_star_quadraticAlgebra`).
3. **Univariate positivity and two-square Positivstellensatz (`List.TFAE`)**:
   over an ordered real closed field, every globally nonnegative polynomial `p : R[X]` is a sum of
   two squares in `R[X]` (`Polynomial.exists_eq_add_sq_of_forall_eval_nonneg`), giving the four-way
   equivalence (`Polynomial.forall_eval_nonneg_tfae`) between global nonnegativity, representation
   as `a ^ 2 + b ^ 2`, `IsSumSq p`, and positivity of the leading coefficient with even degree and
   even root multiplicities; strict global positivity is characterized by
   `0 < p.leadingCoeff ∧ p.roots = 0` (`Polynomial.forall_eval_pos_iff`).
4. **Algebraic extreme value theorem and coercive global minima**:
   over any ordered real closed field (including non-Archimedean fields where closed intervals are
   neither compact nor Dedekind complete), every polynomial attains its minimum and maximum on
   `Set.Icc a b` (`Polynomial.exists_isMinOn_Icc`, `Polynomial.exists_isMaxOn_Icc`), and every
   even-degree polynomial with positive leading coefficient attains a global minimum on `R`
   (`Polynomial.exists_forall_eval_le_of_even_natDegree`), accompanied by concrete witnesses on
   `ℝ[X]` (`Polynomial.real_quartic_pos_sum_two_sq_and_min`) and a separating witness on `ℚ[X]`
   (`Polynomial.rat_forall_eval_nonneg_and_not_sum_two_sq`).

## Main declarations
- `Polynomial.natDegree_eq_one_or_two_of_irreducible`
- `Polynomial.irreducible_iff_of_isRealClosed`
- `Polynomial.irreducible_iff_natDegree_or_discrim_neg`
- `Polynomial.aeval_star_quadraticAlgebra`
- `Polynomial.map_quadratic_eq_mul_star`
- `Polynomial.mul_star_dvd_map_quadraticAlgebra`
- `Polynomial.quadratic_dvd_of_aeval_quadraticAlgebra_eq_zero`
- `Polynomial.irreducible_quadratic_of_im_ne_zero`
- `Polynomial.exists_prod_linear_mul_quadratics_of_isRealClosed`
- `Polynomial.existsUnique_prod_linear_mul_quadratics_of_isRealClosed`
- `Polynomial.even_natDegree_sub_card_roots`
- `Polynomial.exists_odd_rootMultiplicity_of_odd_natDegree`
- `Polynomial.rootMultiplicity_star_quadraticAlgebra`
- `Polynomial.exists_eq_add_sq_of_forall_eval_nonneg`
- `Polynomial.forall_eval_nonneg_tfae`
- `Polynomial.forall_eval_pos_iff`
- `Polynomial.exists_isMinOn_Icc`
- `Polynomial.exists_isMaxOn_Icc`
- `Polynomial.exists_forall_eval_le_of_even_natDegree`
- `Polynomial.real_quartic_pos_sum_two_sq_and_min`
- `Polynomial.rat_forall_eval_nonneg_and_not_sum_two_sq`

## References

* Labib Haddad, *A propos des nombres de Conway: Lettre à un ami*, arXiv:2101.11790 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

/-! ### Irreducible polynomial classification and conjugate quadratic divisibility -/

section OrderFreeIrreducible

variable {R : Type*} [Field R] [IsRealClosed R]

/-- Over a real closed field, every irreducible polynomial has degree `1` or `2`. -/
theorem natDegree_eq_one_or_two_of_irreducible {p : R[X]} (hp : Irreducible p) :
    p.natDegree = 1 ∨ p.natDegree = 2 := by
  have hle : p.natDegree ≤ 2 := p.natDegree_le_two_of_irreducible hp
  have hpos : 0 < p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
  omega

/-- Over a real closed field `R`, a polynomial `p : R[X]` is irreducible if and only if either
`p.natDegree = 1`, or `p.natDegree = 2` and `p` has no root in `R`. -/
theorem irreducible_iff_of_isRealClosed {p : R[X]} :
    Irreducible p ↔ p.natDegree = 1 ∨ (p.natDegree = 2 ∧ ∀ x : R, ¬ p.IsRoot x) := by
  constructor
  · intro hp
    rcases natDegree_eq_one_or_two_of_irreducible hp with h1 | h2
    · exact .inl h1
    · exact .inr ⟨h2, fun x ↦ hp.not_isRoot_of_natDegree_ne_one (by omega)⟩
  · rintro (h1 | ⟨h2, hnr⟩)
    · exact irreducible_of_degree_eq_one
        ((degree_eq_iff_natDegree_eq_of_pos Nat.zero_lt_one).mpr h1)
    · exact irreducible_of_degree_le_three_of_not_isRoot (by rw [Finset.mem_Icc, h2]; decide) hnr

end OrderFreeIrreducible

section OrderedIrreducible

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- Over an ordered real closed field `R`, a polynomial `p : R[X]` is irreducible if and only if
either `p.natDegree = 1`, or `p.natDegree = 2` and the quadratic discriminant
`discrim (p.coeff 2) (p.coeff 1) (p.coeff 0)` is strictly negative. -/
theorem irreducible_iff_natDegree_or_discrim_neg {p : R[X]} :
    Irreducible p ↔
      p.natDegree = 1 ∨ (p.natDegree = 2 ∧ discrim (p.coeff 2) (p.coeff 1) (p.coeff 0) < 0) := by
  constructor
  · intro hp
    rcases natDegree_eq_one_or_two_of_irreducible hp with h1 | h2
    · exact .inl h1
    · refine .inr ⟨h2, ?_⟩
      have hrepr := eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le h2.le)
      have ha : p.coeff 2 ≠ 0 := by
        simpa only [leadingCoeff, h2] using leadingCoeff_ne_zero.mpr hp.ne_zero
      exact (TauCeti.irreducible_quadratic_iff_discrim_neg ha).mp (hrepr ▸ hp)
  · rintro (h1 | ⟨h2, hd⟩)
    · exact irreducible_of_degree_eq_one
        ((degree_eq_iff_natDegree_eq_of_pos Nat.zero_lt_one).mpr h1)
    · have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree)
      have hrepr := eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le h2.le)
      have ha : p.coeff 2 ≠ 0 := by
        simpa only [leadingCoeff, h2] using leadingCoeff_ne_zero.mpr hp0
      rw [hrepr]
      exact (TauCeti.irreducible_quadratic_iff_discrim_neg ha).mpr hd

end OrderedIrreducible

section ConjugateQuadraticDivisibility

/-- Polynomial evaluation into any quadratic algebra `QuadraticAlgebra R a b` over a commutative
ring `R` commutes with the quadratic involution `star`. -/
@[simp, grind =]
theorem aeval_star_quadraticAlgebra {R : Type*} [CommRing R] {a b : R}
    (p : R[X]) (z : QuadraticAlgebra R a b) :
    aeval (star z) p = star (aeval z p) :=
  aeval_algHom_apply (QuadraticAlgebra.starAlgEquiv (R := R) (a := a) (b := b)).toAlgHom z p

/-- Over any commutative ring `R`, the monic quadratic
`X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)` in `R[X]` associated with
`z : QuadraticAlgebra R (-1) 0` factors after base change to `QuadraticAlgebra R (-1) 0` as
`(X - C (star z)) * (X - C z)`. -/
theorem map_quadratic_eq_mul_star {R : Type*} [CommRing R] (z : QuadraticAlgebra R (-1) 0) :
    (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)).map
        (algebraMap R (QuadraticAlgebra R (-1) 0)) =
      (X - C (star z)) * (X - C z) := by
  have hadd : algebraMap R _ (2 * z.re) = z + star z := by
    rw [← QuadraticAlgebra.algebraMap_trace_eq_add_star, QuadraticAlgebra.trace_def]
    simp
  have hmul : algebraMap R _ (z.re ^ 2 + z.im ^ 2) = z * star z := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, QuadraticAlgebra.norm_def]
    congr 1
    ring
  calc
    (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)).map
        (algebraMap R (QuadraticAlgebra R (-1) 0)) =
      X ^ 2 - C (algebraMap R _ (2 * z.re)) * X +
        C (algebraMap R _ (z.re ^ 2 + z.im ^ 2)) := by
        rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
          map_X, map_C, map_C]
    _ = (X - C (star z)) * (X - C z) := by
        rw [hadd, hmul, C_add, C_mul]
        ring

section RealClosed

open scoped TauCeti.RealClosure

variable {R : Type*} [Field R] [IsRealClosed R]

/-- If `z` is a root of `p : R[X]` in `QuadraticAlgebra R (-1) 0` with `z.im ≠ 0`, then the
product `(X - C (star z)) * (X - C z)` divides `p` after base change to
`QuadraticAlgebra R (-1) 0`. -/
theorem mul_star_dvd_map_quadraticAlgebra (p : R[X]) {z : QuadraticAlgebra R (-1) 0}
    (h0 : aeval z p = 0) (hz : z.im ≠ 0) :
    (X - C (star z)) * (X - C z) ∣ p.map (algebraMap R (QuadraticAlgebra R (-1) 0)) := by
  apply IsCoprime.mul_dvd
  · refine isCoprime_X_sub_C_of_isUnit_sub <| .mk0 _ <| sub_ne_zero.mpr fun heq ↦ ?_
    have him := congrArg QuadraticAlgebra.im heq
    simp only [QuadraticAlgebra.im_star] at him
    exact hz (mul_right_cancel₀ (two_ne_zero (α := R)) (by linear_combination -him))
  · rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def, aeval_star_quadraticAlgebra, h0,
      star_zero]
  · rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def, h0]

/-- If `z` is a root of `p : R[X]` in `QuadraticAlgebra R (-1) 0` with `z.im ≠ 0`, then the monic
quadratic `X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)` divides `p` in `R[X]`. -/
theorem quadratic_dvd_of_aeval_quadraticAlgebra_eq_zero (p : R[X])
    {z : QuadraticAlgebra R (-1) 0} (h0 : aeval z p = 0) (hz : z.im ≠ 0) :
    X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) ∣ p := by
  rw [← map_dvd_map' (algebraMap R (QuadraticAlgebra R (-1) 0)), map_quadratic_eq_mul_star]
  exact mul_star_dvd_map_quadraticAlgebra p h0 hz

/-- For any element `z : QuadraticAlgebra R (-1) 0` over a real closed field `R` with `z.im ≠ 0`,
its minimal quadratic `X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)` is irreducible in
`R[X]`. -/
theorem irreducible_quadratic_of_im_ne_zero {z : QuadraticAlgebra R (-1) 0} (hz : z.im ≠ 0) :
    Irreducible (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) : R[X]) := by
  have hdeg : (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) : R[X]).natDegree = 2 := by
    compute_degree!
  rw [irreducible_iff_of_isRealClosed]
  refine .inr ⟨hdeg, fun x hx ↦ ?_⟩
  rw [IsRoot.def] at hx
  have heval : (x - z.re) ^ 2 + z.im ^ 2 = 0 := by
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hx
    linear_combination hx
  let := IsRealClosed.linearOrder R
  have := IsRealClosed.isStrictOrderedRing R
  have him_pos : 0 < z.im ^ 2 := sq_pos_of_ne_zero hz
  have hre_nonneg : 0 ≤ (x - z.re) ^ 2 := sq_nonneg _
  linarith

end RealClosed

end ConjugateQuadraticDivisibility

/-! ### Real fundamental theorem of algebra and complexification root decomposition -/

section RealFTA

section CommRing

/-- For any polynomial `p : R[X]` over a commutative ring `R`, root multiplicities after base
change to `QuadraticAlgebra R a b` are invariant under the quadratic involution `star`. -/
@[simp, grind =]
theorem rootMultiplicity_star_quadraticAlgebra {R : Type*} [CommRing R] {a b : R}
    (p : R[X]) (z : QuadraticAlgebra R a b) :
    rootMultiplicity (star z) (p.map (algebraMap R (QuadraticAlgebra R a b))) =
      rootMultiplicity z (p.map (algebraMap R (QuadraticAlgebra R a b))) := by
  let q := p.map (algebraMap R (QuadraticAlgebra R a b))
  let f : QuadraticAlgebra R a b →+* QuadraticAlgebra R a b :=
    (QuadraticAlgebra.starAlgEquiv (R := R) (a := a) (b := b)).toRingEquiv.toRingHom
  have hf : Function.Injective f :=
    (QuadraticAlgebra.starAlgEquiv (R := R) (a := a) (b := b)).injective
  have hcomm : f.comp (algebraMap R (QuadraticAlgebra R a b)) =
      algebraMap R (QuadraticAlgebra R a b) :=
    RingHom.ext fun r ↦
      (QuadraticAlgebra.starAlgEquiv (R := R) (a := a) (b := b)).commutes r
  have hmap : q.map f = q := by
    dsimp [q]
    rw [Polynomial.map_map, hcomm]
  have heq := eq_rootMultiplicity_map (p := q) hf z
  rw [hmap] at heq
  exact heq.symm

end CommRing

variable {R : Type*} [Field R] [IsRealClosed R]

private lemma exists_prod_monic_irreducible_quadratics {q : R[X]} (hqm : q.Monic)
    (hqr : q.roots = 0) :
    ∃ Q : Multiset R[X], (∀ g ∈ Q, g.Monic ∧ Irreducible g ∧ g.natDegree = 2) ∧ Q.prod = q := by
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨0, by simp, ?_⟩
      have hlc : q.coeff 0 = 1 := by
        simpa only [Monic.def, leadingCoeff, hn] using hqm
      rw [eq_C_of_natDegree_eq_zero hn, hlc, C_1]
      rfl
    · have hdeg_pos : 0 < q.natDegree := by omega
      have hnu : ¬ IsUnit q := not_isUnit_of_natDegree_pos q hdeg_pos
      obtain ⟨f, hfi, hfdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hqm.ne_zero
      have hf0 : f ≠ 0 := hfi.ne_zero
      let g : R[X] := f * C f.leadingCoeff⁻¹
      have hgm : g.Monic := monic_mul_leadingCoeff_inv hf0
      have hgi : Irreducible g := irreducible_mul_leadingCoeff_inv.mpr hfi
      have hgdvd : g ∣ q := by
        refine dvd_trans ⟨C f.leadingCoeff, ?_⟩ hfdvd
        dsimp [g]
        rw [mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf0), C_1, mul_one]
      have hgdeg : g.natDegree = 2 := by
        rcases natDegree_eq_one_or_two_of_irreducible hgi with hg1 | hg2
        · exfalso
          obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one
            ((degree_eq_iff_natDegree_eq_of_pos Nat.zero_lt_one).mpr hg1)
          have hqx : q.IsRoot x := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hx).trans hgdvd)
          have hmem : x ∈ q.roots := (mem_roots hqm.ne_zero).mpr hqx
          simp [hqr] at hmem
        · exact hg2
      obtain ⟨r, rfl⟩ := hgdvd
      have hrm : r.Monic := hgm.of_mul_monic_left hqm
      have hrr : r.roots = 0 := by
        rw [roots_mul (mul_ne_zero hgm.ne_zero hrm.ne_zero), add_eq_zero] at hqr
        exact hqr.2
      have hrdeg : r.natDegree < n := by
        have hmul_deg := natDegree_mul hgm.ne_zero hrm.ne_zero
        omega
      obtain ⟨Q', hQ', rfl⟩ := ih r.natDegree hrdeg hrm hrr rfl
      refine ⟨g ::ₘ Q', ?_, by simp⟩
      intro h hh
      rcases Multiset.mem_cons.mp hh with rfl | hh'
      · exact ⟨hgm, hgi, hgdeg⟩
      · exact hQ' h hh'

/-- **Real Fundamental Theorem of Algebra.** Every nonzero polynomial `p` over a real closed field
`R` factors as its leading coefficient times the product of linear factors `X - C r` over its
multiset of roots in `R` times a product of monic irreducible degree-`2` polynomials over `R`. -/
theorem exists_prod_linear_mul_quadratics_of_isRealClosed {p : R[X]} (hp : p ≠ 0) :
    ∃ Q : Multiset R[X],
      (∀ q ∈ Q, q.Monic ∧ Irreducible q ∧ q.natDegree = 2) ∧
        p = C p.leadingCoeff * (p.roots.map fun r ↦ X - C r).prod * Q.prod := by
  obtain ⟨q, hmul, _, hqroots⟩ := p.exists_prod_multiset_X_sub_C_mul
  have hq0 : q ≠ 0 := fun h0 ↦ hp (by rw [← hmul, h0, mul_zero])
  have hl_monic : (p.roots.map fun r ↦ X - C r).prod.Monic := monic_multisetProd_X_sub_C p.roots
  have hqlc : q.leadingCoeff = p.leadingCoeff := by
    have hlc := congrArg leadingCoeff hmul
    rwa [leadingCoeff_mul, hl_monic.leadingCoeff, one_mul] at hlc
  let qm : R[X] := q * C q.leadingCoeff⁻¹
  have hqmm : qm.Monic := monic_mul_leadingCoeff_inv hq0
  have hqmr : qm.roots = 0 := by
    dsimp [qm]
    rw [mul_comm, roots_C_mul _ (inv_ne_zero (leadingCoeff_ne_zero.mpr hq0)), hqroots]
  obtain ⟨Q, hQ, hQprod⟩ := exists_prod_monic_irreducible_quadratics hqmm hqmr
  refine ⟨Q, hQ, ?_⟩
  have hq_eq : q = C p.leadingCoeff * Q.prod := by
    rw [hQprod]
    dsimp [qm]
    rw [mul_comm q _, ← mul_assoc, ← C_mul, ← hqlc,
      mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hq0), C_1, one_mul]
  calc
    p = (p.roots.map fun r ↦ X - C r).prod * q := hmul.symm
    _ = (p.roots.map fun r ↦ X - C r).prod * (C p.leadingCoeff * Q.prod) := by rw [hq_eq]
    _ = C p.leadingCoeff * (p.roots.map fun r ↦ X - C r).prod * Q.prod := by ring

/-- **Real Fundamental Theorem of Algebra (existence and uniqueness).** For every nonzero
polynomial `p` over a real closed field `R`, there exists a unique multiset `Q` of monic
irreducible degree-`2` polynomials in `R[X]` such that
`p = C p.leadingCoeff * (p.roots.map fun r ↦ X - C r).prod * Q.prod`. -/
theorem existsUnique_prod_linear_mul_quadratics_of_isRealClosed {p : R[X]} (hp : p ≠ 0) :
    ∃! Q : Multiset R[X],
      (∀ q ∈ Q, q.Monic ∧ Irreducible q ∧ q.natDegree = 2) ∧
        p = C p.leadingCoeff * (p.roots.map fun r ↦ X - C r).prod * Q.prod := by
  obtain ⟨Q, hQ, hpQ⟩ := exists_prod_linear_mul_quadratics_of_isRealClosed hp
  refine ⟨Q, ⟨hQ, hpQ⟩, fun Q' ⟨hQ', hpQ'⟩ ↦ ?_⟩
  have hlin_ne : C p.leadingCoeff * (p.roots.map fun r ↦ X - C r).prod ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp))
      (monic_multisetProd_X_sub_C p.roots).ne_zero
  have hprod_eq : Q'.prod = Q.prod := mul_left_cancel₀ hlin_ne (hpQ'.symm.trans hpQ)
  have hrel := UniqueFactorizationMonoid.factors_unique
    (fun q hq ↦ (hQ' q hq).2.1) (fun q hq ↦ (hQ q hq).2.1) (Associated.of_eq hprod_eq)
  exact Multiset.rel_eq.mp (hrel.mono fun a ha b hb hab ↦
    eq_of_monic_of_associated (hQ' a ha).1 (hQ b hb).1 hab)

/-- Over a real closed field `R`, the difference between the degree of any polynomial `p : R[X]`
and the number of its roots in `R` (counted with multiplicity) is even. -/
theorem even_natDegree_sub_card_roots (p : R[X]) :
    Even (p.natDegree - p.roots.card) := by
  by_cases hp : p = 0
  · subst hp
    simp
  · obtain ⟨Q, hQ, hp_eq⟩ := exists_prod_linear_mul_quadratics_of_isRealClosed hp
    have hQm : Q.prod.Monic := by
      simpa using monic_multiset_prod_of_monic Q id fun q hq ↦ (hQ q hq).1
    have hl_monic : (p.roots.map fun r ↦ X - C r).prod.Monic := monic_multisetProd_X_sub_C p.roots
    have hdeg_Q : Even Q.prod.natDegree := by
      rw [natDegree_multiset_prod_of_monic (t := Q) fun q hq ↦ (hQ q hq).1]
      have hmap : Q.map natDegree = Multiset.replicate Q.card 2 := by
        rw [Multiset.eq_replicate]
        refine ⟨by simp, fun d hd ↦ ?_⟩
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
        exact (hQ q hq).2.2
      rw [hmap, Multiset.sum_replicate, smul_eq_mul, mul_comm]
      exact even_two_mul _
    have hdeg_p : p.natDegree = p.roots.card + Q.prod.natDegree := by
      conv_lhs => rw [hp_eq]
      rw [mul_assoc, natDegree_C_mul (leadingCoeff_ne_zero.mpr hp),
        natDegree_mul hl_monic.ne_zero hQm.ne_zero, natDegree_multiset_prod_X_sub_C_eq_card]
    rw [hdeg_p, Nat.add_sub_cancel_left]
    exact hdeg_Q

/-- Every polynomial of odd natural degree over a real closed field `R` has at least one root in
`R` of odd multiplicity. -/
theorem exists_odd_rootMultiplicity_of_odd_natDegree {p : R[X]} (hp : Odd p.natDegree) :
    ∃ r : R, Odd (p.rootMultiplicity r) := by
  classical
  have hle : p.roots.card ≤ p.natDegree := p.card_roots'
  have heven := even_natDegree_sub_card_roots p
  have hodd_card : Odd p.roots.card := by
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    obtain ⟨a, ha⟩ := heven
    obtain ⟨b, hb⟩ := hnot
    obtain ⟨c, hc⟩ := hp
    omega
  have hsum : p.roots.card = ∑ r ∈ p.roots.toFinset, p.rootMultiplicity r := by
    simpa only [count_roots] using (Multiset.toFinset_sum_count_eq p.roots).symm
  rw [hsum] at hodd_card
  by_contra! hall
  have heven_sum : Even (∑ r ∈ p.roots.toFinset, p.rootMultiplicity r) :=
    Finset.even_sum _ fun r _ ↦ hall r
  exact Nat.not_even_iff_odd.mpr hodd_card heven_sum

end RealFTA

/-! ### Univariate positivity and two-square Positivstellensatz (`List.TFAE`) -/

section PositivityAndSOS

private lemma exists_eq_add_sq_mul {S : Type*} [CommRing S] {p q : S}
    (hp : ∃ a b : S, p = a ^ 2 + b ^ 2) (hq : ∃ c d : S, q = c ^ 2 + d ^ 2) :
    ∃ u v : S, p * q = u ^ 2 + v ^ 2 := by
  obtain ⟨a, b, rfl⟩ := hp
  obtain ⟨c, d, rfl⟩ := hq
  exact ⟨a * c - b * d, a * d + b * c, by ring⟩

private lemma exists_eq_add_sq_multiset_prod {S : Type*} [CommRing S] (M : Multiset S)
    (hM : ∀ x ∈ M, ∃ a b : S, x = a ^ 2 + b ^ 2) :
    ∃ a b : S, M.prod = a ^ 2 + b ^ 2 := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | cons x M ih =>
    rw [Multiset.prod_cons]
    exact exists_eq_add_sq_mul (hM x (Multiset.mem_cons_self x M))
      (ih fun y hy ↦ hM y (Multiset.mem_cons_of_mem hy))

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

private lemma exists_eq_add_sq_of_monic_irreducible_quadratic {q : R[X]}
    (hqm : q.Monic) (hqi : Irreducible q) (hqd : q.natDegree = 2) :
    ∃ a b : R[X], q = a ^ 2 + b ^ 2 := by
  have hrepr0 := eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le hqd.le)
  have hc2 : q.coeff 2 = 1 := by
    simpa only [Monic.def, leadingCoeff, hqd] using hqm
  have hdisc : discrim (1 : R) (q.coeff 1) (q.coeff 0) < 0 := by
    rw [← hc2]
    exact (TauCeti.irreducible_quadratic_iff_discrim_neg (hc2 ▸ one_ne_zero)).mp (hrepr0 ▸ hqi)
  have hnonneg : 0 ≤ q.coeff 0 - (q.coeff 1 / 2) ^ 2 := by
    rw [discrim] at hdisc
    linarith
  obtain ⟨s, hs⟩ := IsSquare.of_nonneg hnonneg
  refine ⟨X + C (q.coeff 1 / 2), C s, ?_⟩
  have h1 : C (q.coeff 1) = 2 * C (q.coeff 1 / 2) := by
    rw [← C_ofNat, ← C_mul, mul_div_cancel₀ _ two_ne_zero]
  have h0 : C (q.coeff 0) = C (q.coeff 1 / 2) ^ 2 + C s ^ 2 := by
    rw [← C_pow, ← C_pow, ← C_add]
    congr 1
    linear_combination hs
  calc
    q = C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := hrepr0
    _ = X ^ 2 + 2 * C (q.coeff 1 / 2) * X + (C (q.coeff 1 / 2) ^ 2 + C s ^ 2) := by
      rw [hc2, C_1, one_mul, h1, h0]
    _ = (X + C (q.coeff 1 / 2)) ^ 2 + C s ^ 2 := by ring

private lemma nonneg_conditions_of_forall_eval_nonneg {p : R[X]} (hp0 : p ≠ 0)
    (hp : ∀ x : R, 0 ≤ p.eval x) :
    0 < p.leadingCoeff ∧ Even p.natDegree ∧ ∀ r : R, Even (p.rootMultiplicity r) := by
  classical
  have hlc_ne : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  obtain ⟨B₂, hB₂⟩ := p.exists_sign_atTop
  have hlc_pos : 0 < p.leadingCoeff := by
    by_contra hnot
    have hlc_neg : p.leadingCoeff < 0 := lt_of_le_of_ne (le_of_not_gt hnot) hlc_ne
    have hs := hB₂ (B₂ + 1) (lt_add_one B₂)
    rw [sign_neg hlc_neg] at hs
    have hneg := sign_eq_neg_one_iff.mp hs
    linarith [hp (B₂ + 1)]
  have heven_deg : Even p.natDegree := by
    by_contra hnot
    rw [Nat.not_even_iff_odd] at hnot
    obtain ⟨B₁, hB₁⟩ := p.exists_sign_atBot
    have hs := hB₁ (B₁ - 1) (sub_one_lt B₁)
    rw [hnot.neg_one_pow, mul_neg_one, sign_neg (neg_lt_zero.mpr hlc_pos)] at hs
    have hneg := sign_eq_neg_one_iff.mp hs
    linarith [hp (B₁ - 1)]
  refine ⟨hlc_pos, heven_deg, fun r ↦ ?_⟩
  by_contra hodd_r
  rw [Nat.not_even_iff_odd] at hodd_r
  obtain ⟨u, hru, _, hu_gap⟩ := p.roots.toFinset.exists_right_gap (lt_add_one r)
  obtain ⟨l, _, hlr, hl_gap⟩ := p.roots.toFinset.exists_left_gap (sub_one_lt r)
  have hz : ∀ x ∈ Set.Icc l u, x ≠ r → p.eval x ≠ 0 := by
    intro x hx hxr hx0
    have hxmem : x ∈ p.roots.toFinset := by simpa [mem_roots hp0] using hx0
    rcases lt_trichotomy x r with hlt | rfl | hgt
    · exact hx.1.not_gt (hl_gap x hxmem hlt)
    · exact hxr rfl
    · exact hx.2.not_gt (hu_gap x hxmem hgt)
  have hchange := (p.sign_eval_eq_neg_sign_eval_iff_odd_rootMultiplicity hlr hru hz).mpr hodd_r
  have hpl_ne : p.eval l ≠ 0 := hz l ⟨le_rfl, (hlr.trans hru).le⟩ hlr.ne
  have hpu_ne : p.eval u ≠ 0 := hz u ⟨(hlr.trans hru).le, le_rfl⟩ hru.ne'
  have hpl_pos : 0 < p.eval l := lt_of_le_of_ne (hp l) hpl_ne.symm
  have hpu_pos : 0 < p.eval u := lt_of_le_of_ne (hp u) hpu_ne.symm
  rw [sign_pos hpl_pos, sign_pos hpu_pos] at hchange
  exact absurd hchange (by decide)

private lemma exists_eq_add_sq_of_conditions {p : R[X]} (hp0 : p ≠ 0) (hlc : 0 < p.leadingCoeff)
    (hmult : ∀ r : R, Even (p.rootMultiplicity r)) :
    ∃ a b : R[X], p = a ^ 2 + b ^ 2 := by
  classical
  obtain ⟨Q, hQ, hp_eq⟩ := exists_prod_linear_mul_quadratics_of_isRealClosed hp0
  obtain ⟨c, hc⟩ := IsSquare.of_nonneg hlc.le
  have hlin_sq : ∃ g : R[X], (p.roots.map fun r ↦ X - C r).prod = g ^ 2 := by
    refine ⟨∏ r ∈ p.roots.toFinset, (X - C r) ^ (p.rootMultiplicity r / 2), ?_⟩
    rw [prod_multiset_root_eq_finset_root, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← pow_mul]
    congr 1
    obtain ⟨m, hm⟩ := hmult r
    omega
  obtain ⟨g, hg⟩ := hlin_sq
  obtain ⟨u, v, huv⟩ := exists_eq_add_sq_multiset_prod Q fun q hq ↦
    exists_eq_add_sq_of_monic_irreducible_quadratic (hQ q hq).1 (hQ q hq).2.1 (hQ q hq).2.2
  refine ⟨C c * g * u, C c * g * v, ?_⟩
  have hclc : C p.leadingCoeff = C c ^ 2 := by
    rw [hc, C_mul, sq]
  rw [hp_eq, hclc, hg, huv]
  ring

/-- **Univariate Two-Square Positivstellensatz.** Over an ordered real closed field `R`, every
polynomial `p : R[X]` that takes nonnegative values on all of `R` is a sum of two squares in
`R[X]`. -/
theorem exists_eq_add_sq_of_forall_eval_nonneg {p : R[X]} (hp : ∀ x : R, 0 ≤ p.eval x) :
    ∃ a b : R[X], p = a ^ 2 + b ^ 2 := by
  by_cases hp0 : p = 0
  · exact ⟨0, 0, by simp [hp0]⟩
  · obtain ⟨hlc, _, hmult⟩ := nonneg_conditions_of_forall_eval_nonneg hp0 hp
    exact exists_eq_add_sq_of_conditions hp0 hlc hmult

/-- **Equivalent characterizations (`List.TFAE`) of globally nonnegative polynomials** over an
ordered real closed field `R`:
1. `∀ x : R, 0 ≤ p.eval x`;
2. `∃ a b : R[X], p = a ^ 2 + b ^ 2`;
3. `IsSumSq p`;
4. `p = 0 ∨ (0 < p.leadingCoeff ∧ Even p.natDegree ∧ ∀ r : R, Even (p.rootMultiplicity r))`. -/
theorem forall_eval_nonneg_tfae (p : R[X]) :
    [∀ x : R, 0 ≤ p.eval x,
      ∃ a b : R[X], p = a ^ 2 + b ^ 2,
      IsSumSq p,
      p = 0 ∨ (0 < p.leadingCoeff ∧ Even p.natDegree ∧
        ∀ r : R, Even (p.rootMultiplicity r))].TFAE := by
  tfae_have 1 → 4 := fun hp ↦ by
    by_cases hp0 : p = 0
    · exact .inl hp0
    · exact .inr (nonneg_conditions_of_forall_eval_nonneg hp0 hp)
  tfae_have 4 → 2 := by
    rintro (rfl | ⟨hlc, _, hmult⟩)
    · exact ⟨0, 0, by simp⟩
    · exact exists_eq_add_sq_of_conditions (leadingCoeff_ne_zero.mp hlc.ne') hlc hmult
  tfae_have 2 → 3 := by
    rintro ⟨a, b, rfl⟩
    exact (IsSquare.sq a).isSumSq.add (IsSquare.sq b).isSumSq
  tfae_have 3 → 1 := fun hp x ↦ (hp.map (Polynomial.evalRingHom x)).nonneg
  tfae_finish

/-- Over an ordered real closed field `R`, a polynomial `p : R[X]` is strictly positive at every
point of `R` if and only if `0 < p.leadingCoeff` and `p.roots = 0`. -/
theorem forall_eval_pos_iff {p : R[X]} :
    (∀ x : R, 0 < p.eval x) ↔ 0 < p.leadingCoeff ∧ p.roots = 0 := by
  constructor
  · intro hp
    have hp0 : p ≠ 0 := fun h ↦ by simpa [h] using hp 0
    have hlc : 0 < p.leadingCoeff :=
      (nonneg_conditions_of_forall_eval_nonneg hp0 fun x ↦ (hp x).le).1
    exact ⟨hlc, (roots_eq_zero_iff_not_isRoot hp0).mpr fun x ↦ (hp x).ne'⟩
  · rintro ⟨hlc, hroots⟩ x
    have hp0 : p ≠ 0 := leadingCoeff_ne_zero.mp hlc.ne'
    obtain ⟨Q, hQ, hp_eq⟩ := exists_prod_linear_mul_quadratics_of_isRealClosed hp0
    rw [hroots, Multiset.map_zero, Multiset.prod_zero, mul_one] at hp_eq
    have hQpos : 0 < (Q.prod).eval x := by
      rw [eval_multiset_prod]
      refine Multiset.prod_pos fun v hv ↦ ?_
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hv
      exact (TauCeti.irreducible_quadratic_eval_pos_iff_leadingCoeff_pos (hQ q hq).2.1
        (hQ q hq).2.2 x).mpr (by rw [(hQ q hq).1.leadingCoeff]; exact zero_lt_one)
    rw [hp_eq, eval_mul, eval_C]
    exact mul_pos hlc hQpos

end PositivityAndSOS

/-! ### Algebraic extreme value theorem on closed intervals and coercive global extrema -/

section Extrema

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Algebraic Extreme Value Theorem (minimum).** Over any ordered real closed field `R`, every
polynomial `p : R[X]` attains its minimum on every nonempty closed interval `Set.Icc a b`. -/
theorem exists_isMinOn_Icc (p : R[X]) {a b : R} (hab : a ≤ b) :
    ∃ x ∈ Set.Icc a b, IsMinOn (fun t ↦ p.eval t) (Set.Icc a b) x := by
  classical
  by_cases hp' : p.derivative = 0
  · refine ⟨a, ⟨le_rfl, hab⟩, fun x _ ↦ ?_⟩
    rw [eq_C_of_derivative_eq_zero hp']
    simp
  let S : Finset R :=
    insert a (insert b (p.derivative.roots.toFinset.filter fun c ↦ a ≤ c ∧ c ≤ b))
  have haS : a ∈ S := Finset.mem_insert_self a _
  have hbS : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have hS_sub : ∀ c ∈ S, c ∈ Set.Icc a b := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact ⟨le_rfl, hab⟩
    · rcases Finset.mem_insert.mp hc' with rfl | hc''
      · exact ⟨hab, le_rfl⟩
      · exact (Finset.mem_filter.mp hc'').2
  obtain ⟨x₀, hx₀S, hminS⟩ := S.exists_min_image (fun t ↦ p.eval t) ⟨a, haS⟩
  refine ⟨x₀, hS_sub x₀ hx₀S, fun x hx ↦ ?_⟩
  by_cases hxS : x ∈ S
  · exact hminS x hxS
  · have hax : a < x := hx.1.lt_of_ne fun h ↦ hxS (h ▸ haS)
    have hxb : x < b := hx.2.lt_of_ne fun h ↦ hxS (h.symm ▸ hbS)
    obtain ⟨u, huS, hux, hu_max⟩ := S.exists_next_left ⟨a, haS, hax⟩
    obtain ⟨v, hvS, hxv, hv_min⟩ := S.exists_next_right ⟨b, hbS, hxb⟩
    have hu_ab : u ∈ Set.Icc a b := hS_sub u huS
    have hv_ab : v ∈ Set.Icc a b := hS_sub v hvS
    have hd_ne : ∀ t ∈ Set.Ioo u v, p.derivative.eval t ≠ 0 := by
      intro t ht hdt
      have htS : t ∈ S := Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
        Finset.mem_filter.mpr ⟨by simpa [mem_roots hp'] using hdt,
          hu_ab.1.trans ht.1.le, ht.2.le.trans hv_ab.2⟩
      rcases lt_trichotomy t x with htx | rfl | hxt
      · exact ht.1.not_ge (hu_max t htS htx)
      · exact hxS htS
      · exact ht.2.not_ge (hv_min t htS hxt)
    have hsign_eq : ∀ t ∈ Set.Ioo u v,
        SignType.sign (p.derivative.eval t) = SignType.sign (p.derivative.eval x) := by
      intro t ht
      have hno : ∀ w ∈ Set.uIcc t x, p.derivative.eval w ≠ 0 := by
        intro w hw
        refine hd_ne w ?_
        rcases Set.mem_uIcc.mp hw with hw' | hw' <;>
          exact ⟨by linarith [ht.1, hux, hw'.1], by linarith [ht.2, hxv, hw'.2]⟩
      rcases le_total t x with htx | hxt
      · exact p.derivative.sign_eval_const htx fun w hw ↦ hno w (Set.uIcc_of_le htx ▸ hw)
      · exact (p.derivative.sign_eval_const hxt fun w hw ↦ hno w (Set.uIcc_of_ge hxt ▸ hw)).symm
    rcases (hd_ne x ⟨hux, hxv⟩).lt_or_gt with hx_neg | hx_pos
    · have hd_nonpos : ∀ t ∈ Set.Ioo u v, p.derivative.eval t ≤ 0 := fun t ht ↦ by
        have hs := hsign_eq t ht
        rw [sign_neg hx_neg] at hs
        exact (sign_eq_neg_one_iff.mp hs).le
      have hant := p.antitoneOn_of_derivative_nonpos hd_nonpos
      exact (hminS v hvS).trans (hant ⟨hux.le, hxv.le⟩ ⟨(hux.trans hxv).le, le_rfl⟩ hxv.le)
    · have hd_nonneg : ∀ t ∈ Set.Ioo u v, 0 ≤ p.derivative.eval t := fun t ht ↦ by
        have hs := hsign_eq t ht
        rw [sign_pos hx_pos] at hs
        exact (sign_eq_one_iff.mp hs).le
      have hmon := p.monotoneOn_of_derivative_nonneg hd_nonneg
      exact (hminS u huS).trans (hmon ⟨le_rfl, (hux.trans hxv).le⟩ ⟨hux.le, hxv.le⟩ hux.le)

/-- **Algebraic Extreme Value Theorem (maximum).** Over any ordered real closed field `R`, every
polynomial `p : R[X]` attains its maximum on every nonempty closed interval `Set.Icc a b`. -/
theorem exists_isMaxOn_Icc (p : R[X]) {a b : R} (hab : a ≤ b) :
    ∃ x ∈ Set.Icc a b, IsMaxOn (fun t ↦ p.eval t) (Set.Icc a b) x := by
  obtain ⟨x, hx, hmin⟩ := exists_isMinOn_Icc (-p) hab
  refine ⟨x, hx, fun t ht ↦ ?_⟩
  simpa using hmin ht

/-- Over any ordered real closed field `R`, every polynomial of even degree with positive leading
coefficient attains a global minimum on `R`. -/
theorem exists_forall_eval_le_of_even_natDegree {p : R[X]} (hlc : 0 < p.leadingCoeff)
    (heven : Even p.natDegree) :
    ∃ x₀ : R, ∀ x : R, p.eval x₀ ≤ p.eval x := by
  by_cases hdeg0 : p.natDegree = 0
  · refine ⟨0, fun x ↦ ?_⟩
    rw [eq_C_of_natDegree_eq_zero hdeg0]
    simp
  · let q : R[X] := p - C (p.eval 0 + 1)
    have hq_deg : q.natDegree = p.natDegree := natDegree_sub_C
    have hq_lc : q.leadingCoeff = p.leadingCoeff := by
      dsimp [q]
      rw [sub_eq_add_neg, ← C_neg, leadingCoeff_add_of_degree_lt'
        (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg0)))]
    obtain ⟨B₁, hB₁⟩ := q.exists_sign_atBot
    obtain ⟨B₂, hB₂⟩ := q.exists_sign_atTop
    let a : R := min (B₁ - 1) 0
    let b : R := max (B₂ + 1) 0
    have hab : a ≤ b := (min_le_right _ _).trans (le_max_right _ _)
    have h0_mem : (0 : R) ∈ Set.Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
    obtain ⟨x₀, _, hmin⟩ := p.exists_isMinOn_Icc hab
    refine ⟨x₀, fun x ↦ ?_⟩
    by_cases hx : x ∈ Set.Icc a b
    · exact hmin hx
    · have hp0 : p.eval x₀ ≤ p.eval 0 := hmin h0_mem
      have hqx_pos : 0 < q.eval x := by
        rcases lt_or_ge x a with hxa | hax
        · have hxB₁ : x < B₁ := (hxa.trans_le (min_le_left _ _)).trans (sub_one_lt B₁)
          have hs := hB₁ x hxB₁
          rw [hq_deg, heven.neg_one_pow, mul_one, hq_lc, sign_pos hlc] at hs
          exact sign_eq_one_iff.mp hs
        · have hbx : b < x := lt_of_not_ge fun hxb ↦ hx ⟨hax, hxb⟩
          have hB₂x : B₂ < x := ((lt_add_one B₂).trans_le (le_max_left _ _)).trans hbx
          have hs := hB₂ x hB₂x
          rw [hq_lc, sign_pos hlc] at hs
          exact sign_eq_one_iff.mp hs
      have hpx : p.eval 0 + 1 < p.eval x := by
        dsimp [q] at hqx_pos
        simp only [eval_sub, eval_C] at hqx_pos
        linarith
      linarith

end Extrema

/-! ### Non-vacuity and separating witnesses -/

section Witnesses

/-- Concrete positive witness on `ℝ[X]`: the quartic `X ^ 4 - 2 * X ^ 2 + 2 : ℝ[X]` is strictly
positive everywhere on `ℝ`, decomposes as the sum of two squares `(X ^ 2 - 1) ^ 2 + 1 ^ 2`, and
attains its global minimum on `ℝ` (at `x₀ = 1` with minimum value `1`). -/
theorem real_quartic_pos_sum_two_sq_and_min :
    (∀ x : ℝ, 0 < (X ^ 4 - 2 * X ^ 2 + 2 : ℝ[X]).eval x) ∧
      (X ^ 4 - 2 * X ^ 2 + 2 : ℝ[X]) = (X ^ 2 - 1) ^ 2 + 1 ^ 2 ∧
      ∃ x₀ : ℝ, ∀ x : ℝ,
        (X ^ 4 - 2 * X ^ 2 + 2 : ℝ[X]).eval x₀ ≤ (X ^ 4 - 2 * X ^ 2 + 2 : ℝ[X]).eval x := by
  refine ⟨fun x ↦ ?_, by ring, 1, fun x ↦ ?_⟩
  · have heval : (X ^ 4 - 2 * X ^ 2 + 2 : ℝ[X]).eval x = (x ^ 2 - 1) ^ 2 + 1 := by
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
      ring
    rw [heval]
    positivity
  · simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
    nlinarith [sq_nonneg (x ^ 2 - 1)]

/-- Separating witness on `ℚ[X]` showing `IsRealClosed` cannot be weakened to `IsSemireal` or to
an ordered field in `Polynomial.exists_eq_add_sq_of_forall_eval_nonneg`: the polynomial
`X ^ 2 + C 2 : ℚ[X]` is everywhere nonnegative on `ℚ`, yet is not a sum of two squares in
`ℚ[X]`. -/
theorem rat_forall_eval_nonneg_and_not_sum_two_sq :
    (∀ x : ℚ, 0 ≤ (X ^ 2 + C 2 : ℚ[X]).eval x) ∧
      ¬ ∃ a b : ℚ[X], (X ^ 2 + C 2 : ℚ[X]) = a ^ 2 + b ^ 2 := by
  refine ⟨fun x ↦ by simp only [eval_add, eval_pow, eval_X, eval_C]; positivity, ?_⟩
  rintro ⟨a, b, hab⟩
  let m : ℕ := max a.natDegree b.natDegree
  have hm_le : m ≤ 1 := by
    by_contra! hm2
    have hcoeff0 : (X ^ 2 + C 2 : ℚ[X]).coeff (2 * m) = 0 := by
      rw [coeff_eq_zero_of_natDegree_lt]
      have hd : (X ^ 2 + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
      omega
    have hsq_coeff : ∀ q : ℚ[X], q.natDegree ≤ m →
        0 ≤ (q ^ 2).coeff (2 * m) ∧ (q.natDegree = m → 0 < (q ^ 2).coeff (2 * m)) := by
      intro q hqm
      rcases hqm.eq_or_lt with hqeq | hqlt
      · have hq0 : q ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < q.natDegree)
        have hd2 : (q ^ 2).natDegree = 2 * m := by rw [natDegree_pow, hqeq]
        rw [← hd2, coeff_natDegree, leadingCoeff_pow]
        have hpos : 0 < q.leadingCoeff ^ 2 := sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hq0)
        exact ⟨hpos.le, fun _ ↦ hpos⟩
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; omega)]
        exact ⟨le_rfl, fun h ↦ absurd h hqlt.ne⟩
    have ha_c := hsq_coeff a (le_max_left _ _)
    have hb_c := hsq_coeff b (le_max_right _ _)
    have hpos : 0 < (a ^ 2 + b ^ 2).coeff (2 * m) := by
      rw [coeff_add]
      rcases max_choice a.natDegree b.natDegree with hmax | hmax
      · linarith [ha_c.2 hmax.symm, hb_c.1]
      · linarith [ha_c.1, hb_c.2 hmax.symm]
    rw [← hab, hcoeff0] at hpos
    exact lt_irrefl 0 hpos
  have hadeg : a.natDegree ≤ 1 := (le_max_left _ _).trans hm_le
  have hbdeg : b.natDegree ≤ 1 := (le_max_right _ _).trans hm_le
  have hev (x : ℚ) : x ^ 2 + 2 =
      (a.coeff 1 * x + a.coeff 0) ^ 2 + (b.coeff 1 * x + b.coeff 0) ^ 2 := by
    have h := congrArg (eval x) hab
    have ha_eq : a = C (a.coeff 1) * X + C (a.coeff 0) := eq_X_add_C_of_natDegree_le_one hadeg
    have hb_eq : b = C (b.coeff 1) * X + C (b.coeff 0) := eq_X_add_C_of_natDegree_le_one hbdeg
    conv_rhs at h => rw [ha_eq, hb_eq]
    simpa only [eval_add, eval_pow, eval_mul, eval_C, eval_X] using h
  have h0 := hev 0
  have h1 := hev 1
  have hm1 := hev (-1)
  have hbf : (a.coeff 1 * b.coeff 0 - a.coeff 0 * b.coeff 1) ^ 2 = 2 := by
    have hc2 : a.coeff 1 ^ 2 + b.coeff 1 ^ 2 = 1 := by
      linear_combination -(h1 + hm1 - 2 * h0) / 2
    have hc1 : a.coeff 1 * a.coeff 0 + b.coeff 1 * b.coeff 0 = 0 := by
      linear_combination -(h1 - hm1) / 4
    have hc0 : a.coeff 0 ^ 2 + b.coeff 0 ^ 2 = 2 := by
      linear_combination -h0
    calc
      (a.coeff 1 * b.coeff 0 - a.coeff 0 * b.coeff 1) ^ 2 =
          (a.coeff 1 ^ 2 + b.coeff 1 ^ 2) * (a.coeff 0 ^ 2 + b.coeff 0 ^ 2) -
            (a.coeff 1 * a.coeff 0 + b.coeff 1 * b.coeff 0) ^ 2 := by ring
      _ = 1 * 2 - 0 ^ 2 := by rw [hc2, hc0, hc1]
      _ = 2 := by norm_num
  have hsq2 : IsSquare (2 : ℚ) :=
    ⟨a.coeff 1 * b.coeff 0 - a.coeff 0 * b.coeff 1, by linear_combination -hbf⟩
  have hnat : IsSquare (2 : ℕ) := (Rat.isSquare_natCast_iff (n := 2)).mp (by simpa using hsq2)
  obtain ⟨k, hk⟩ := hnat
  rcases le_or_gt k 1 with hk1 | hk2
  · interval_cases k <;> omega
  · nlinarith

end Witnesses

end Polynomial

end
