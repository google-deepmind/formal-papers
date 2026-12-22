module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BasicSeries
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Sequence

/-!
# Askey--Wilson Monomials and Polynomials

This module develops the foundational algebraic and polynomial theory of the four-parameter
Askey--Wilson polynomials in the normalization of Koekoek, Lesky, and Swarttouw (*Hypergeometric
Orthogonal Polynomials and Their q-Analogues*, 2010, §14.1) and Askey and Wilson (1985):

1. **Askey--Wilson monomials (generalized powers)** `Polynomial.askeyWilsonMonomial`: Joukowsky
   and anchor evaluations, degree and leading-coefficient formulas, polynomial-space bases, and
   strict positivity on `[-1, 1]` for `0 < a < 1`, `0 ≤ q ≤ 1`.
2. **Askey--Wilson polynomials** `Polynomial.askeyWilsonPoly`: pole-free polynomial definition via
   cancelled shifted $q$-Pochhammer factors, low-degree evaluations, terminating `${}_4\phi_3$`
   Joukowsky representation, anchor value, exact degree and leading coefficients, and basis
   property in `Polynomial.degreeLE`.

All declarations are proved under standard Lean axioms.

## References

* Iván Area, *Bernstein-type bases on $q$-quadratic lattices and Askey--Wilson / $q$-Racah
  connection coefficients*, arXiv:2608.04802 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Polynomial

/-! ### 1. Private Helpers -/

private lemma qPochhammer_ne_zero_of_le {K : Type*} [Field K] {a q : K} {k m : ℕ}
    (hk : k ≤ m) (hm : TauCeti.qPochhammer a q m ≠ 0) :
    TauCeti.qPochhammer a q k ≠ 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [TauCeti.qPochhammer_add] at hm
  exact left_ne_zero_of_mul hm

private lemma degree_C_mul_le' {R : Type*} [CommRing R] (c : R) (p : R[X]) :
    (C c * p).degree ≤ p.degree :=
  (degree_mul_le (C c) p).trans (le_trans (add_le_add degree_C_le le_rfl) (zero_add _).le)

private lemma natDegree_C_sub_C_mul_X {R : Type*} [CommRing R] [IsDomain R] (u : R) {v : R}
    (hv : v ≠ 0) : (C u - C v * X).natDegree = 1 := by
  have hrew : C u - C v * X = C (-v) * X + C u := by
    rw [map_neg]
    ring
  have hdeg : (C (-v) * X + C u).degree = ((1 : ℕ) : WithBot ℕ) := by
    rw [degree_add_eq_left_of_degree_lt]
    · rw [degree_C_mul (neg_ne_zero.mpr hv), degree_X, Nat.cast_one]
    · exact degree_C_le.trans_lt
        (by rw [degree_C_mul (neg_ne_zero.mpr hv), degree_X]; exact zero_lt_one)
  rw [hrew]
  exact natDegree_eq_of_degree_eq_some hdeg

private lemma qPochhammer_q_neg_pow_self {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n * q ^ n =
      (-1 : K) ^ n * q ^ (-(n.choose 2 : ℤ)) * TauCeti.qPochhammer q q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift : q ^ (-((n + 1 : ℕ) : ℤ)) * q = q ^ (-(n : ℤ)) := by
      have hexp : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
      simpa [hexp] using (zpow_add_one₀ hq (-((n + 1 : ℕ) : ℤ))).symm
    have hfac : (1 - q ^ (-((n + 1 : ℕ) : ℤ))) * q =
        -q ^ (-(n : ℤ)) * (1 - q ^ (n + 1)) := by
      have h2 : q ^ (-(n : ℤ)) * q ^ (n + 1) = q := by
        rw [← zpow_natCast q (n + 1), ← zpow_add₀ hq]
        have : -(n : ℤ) + ((n + 1 : ℕ) : ℤ) = 1 := by push_cast; ring
        rw [this, zpow_one]
      calc
        (1 - q ^ (-((n + 1 : ℕ) : ℤ))) * q = q - q ^ (-((n + 1 : ℕ) : ℤ)) * q := by ring
        _ = q - q ^ (-(n : ℤ)) := by rw [hshift]
        _ = -q ^ (-(n : ℤ)) + q ^ (-(n : ℤ)) * q ^ (n + 1) := by rw [h2]; ring
        _ = -q ^ (-(n : ℤ)) * (1 - q ^ (n + 1)) := by ring
    have hch : (((n + 1).choose 2 : ℕ) : ℤ) = (n.choose 2 : ℤ) + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      push_cast; ring
    have hpow : q ^ (-(n : ℤ)) * q ^ (-(n.choose 2 : ℤ)) = q ^ (-((n + 1).choose 2 : ℤ)) := by
      rw [← zpow_add₀ hq, hch]; ring_nf
    calc
      TauCeti.qPochhammer (q ^ (-((n + 1 : ℕ) : ℤ))) q (n + 1) * q ^ (n + 1)
        = (1 - q ^ (-((n + 1 : ℕ) : ℤ))) * q *
            (TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n * q ^ n) := by
          rw [TauCeti.qPochhammer_succ', hshift, pow_succ]; ring
      _ = (-q ^ (-(n : ℤ)) * (1 - q ^ (n + 1))) *
            ((-1 : K) ^ n * q ^ (-(n.choose 2 : ℤ)) * TauCeti.qPochhammer q q n) := by
          rw [hfac, ih]
      _ = ((-1 : K) * (-1 : K) ^ n) * (q ^ (-(n : ℤ)) * q ^ (-(n.choose 2 : ℤ))) *
            (TauCeti.qPochhammer q q n * (1 - q * q ^ n)) := by
          rw [pow_succ']; ring
      _ = (-1 : K) ^ (n + 1) * q ^ (-((n + 1).choose 2 : ℤ)) *
            TauCeti.qPochhammer q q (n + 1) := by
          rw [← pow_succ', hpow, TauCeti.qPochhammer_succ]

/-! ### 2. Askey--Wilson Monomials (Generalized Powers) -/

section Monomials

/-- The `k`-th Askey--Wilson monomial (generalized power)
`φ_k(X; a | q) = ∏ j < k, (1 + a^2 q^{2j} - 2 a q^j X)` in `R[X]`. -/
noncomputable def askeyWilsonMonomial {R : Type*} [CommRing R] (a q : R) (k : ℕ) : R[X] :=
  ∏ j ∈ Finset.range k, (C (1 + a ^ 2 * q ^ (2 * j)) - C (2 * a * q ^ j) * X)

/-- Definitional expansion of `Polynomial.askeyWilsonMonomial`. -/
theorem askeyWilsonMonomial_def {R : Type*} [CommRing R] (a q : R) (k : ℕ) :
    askeyWilsonMonomial a q k =
      ∏ j ∈ Finset.range k, (C (1 + a ^ 2 * q ^ (2 * j)) - C (2 * a * q ^ j) * X) := by
  rfl

/-- Degree-`0` Askey--Wilson monomial is `1`. -/
@[simp, grind =]
theorem askeyWilsonMonomial_zero {R : Type*} [CommRing R] (a q : R) :
    askeyWilsonMonomial a q 0 = 1 := by
  simp [askeyWilsonMonomial_def]

/-- Degree-`1` Askey--Wilson monomial `φ_1(X; a | q) = 1 + a^2 - 2 a X`. -/
theorem askeyWilsonMonomial_one {R : Type*} [CommRing R] (a q : R) :
    askeyWilsonMonomial a q 1 = C (1 + a ^ 2) - C (2 * a) * X := by
  simp [askeyWilsonMonomial_def]

/-- Rightward step recurrence for `Polynomial.askeyWilsonMonomial`. -/
theorem askeyWilsonMonomial_succ {R : Type*} [CommRing R] (a q : R) (k : ℕ) :
    askeyWilsonMonomial a q (k + 1) =
      askeyWilsonMonomial a q k * (C (1 + a ^ 2 * q ^ (2 * k)) - C (2 * a * q ^ k) * X) := by
  rw [askeyWilsonMonomial_def, askeyWilsonMonomial_def, prod_range_succ]

/-- Leftward $q$-shift recurrence
`φ_{k+1}(X; a | q) = (1 + a^2 - 2 a X) * φ_k(X; a q | q)`. -/
theorem askeyWilsonMonomial_succ_left {R : Type*} [CommRing R] (a q : R) (k : ℕ) :
    askeyWilsonMonomial a q (k + 1) =
      (C (1 + a ^ 2) - C (2 * a) * X) * askeyWilsonMonomial (a * q) q k := by
  rw [askeyWilsonMonomial_def, askeyWilsonMonomial_def, prod_range_succ',
    mul_comm (∏ j ∈ Finset.range k, _)]
  simp only [mul_zero, pow_zero, mul_one]
  refine congrArg ((C (1 + a ^ 2) - C (2 * a) * X) * ·) (prod_congr rfl fun j _ ↦ ?_)
  have h1 : (a * q) ^ 2 * q ^ (2 * j) = a ^ 2 * q ^ (2 * (j + 1)) := by
    rw [mul_pow, mul_assoc, ← pow_add, show 2 + 2 * j = 2 * (j + 1) by ring]
  have h2 : 2 * (a * q) * q ^ j = 2 * a * q ^ (j + 1) := by
    rw [pow_succ']
    ring
  rw [h1, h2]

/-- Ring homomorphisms commute with `Polynomial.askeyWilsonMonomial`. -/
theorem map_askeyWilsonMonomial {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a q : R) (k : ℕ) :
    (askeyWilsonMonomial a q k).map f = askeyWilsonMonomial (f a) (f q) k := by
  simp [askeyWilsonMonomial_def, Polynomial.map_prod, map_add, map_mul, map_pow,
    map_one, map_ofNat]

/-- Pointwise evaluation of `Polynomial.askeyWilsonMonomial`. -/
theorem eval_askeyWilsonMonomial {R : Type*} [CommRing R] (a q : R) (k : ℕ) (x : R) :
    (askeyWilsonMonomial a q k).eval x =
      ∏ j ∈ Finset.range k, (1 + a ^ 2 * q ^ (2 * j) - 2 * a * q ^ j * x) := by
  rw [askeyWilsonMonomial_def, eval_prod]
  refine prod_congr rfl fun j _ ↦ ?_
  simp

/-- Joukowsky evaluation of `Polynomial.askeyWilsonMonomial`:
`φ_k((z + z⁻¹) / 2; a | q) = (a z; q)_k (a z⁻¹; q)_k` for `z ≠ 0` and `2 ≠ 0`. -/
theorem eval_askeyWilsonMonomial_joukowsky {K : Type*} [Field K] [NeZero (2 : K)]
    (a q : K) (k : ℕ) {z : K} (hz : z ≠ 0) :
    (askeyWilsonMonomial a q k).eval ((z + z⁻¹) / 2) =
      TauCeti.qPochhammer (a * z) q k * TauCeti.qPochhammer (a * z⁻¹) q k := by
  rw [eval_askeyWilsonMonomial, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
    ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hz1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have hq : q ^ (2 * j) = q ^ j * q ^ j := by rw [← pow_add, two_mul]
  rw [hq]
  calc
    1 + a ^ 2 * (q ^ j * q ^ j) - 2 * a * q ^ j * ((z + z⁻¹) / 2)
      = 1 + (a * q ^ j) ^ 2 * (z * z⁻¹) - a * q ^ j * (z + z⁻¹) := by
        rw [hz1, mul_one]; field_simp [h2]
    _ = (1 - a * z * q ^ j) * (1 - a * z⁻¹ * q ^ j) := by ring

/-- Anchor evaluation `φ_k((a + a⁻¹) / 2; a | q) = δ_{k, 0}` for `a ≠ 0` and `2 ≠ 0`. -/
@[simp, grind =]
theorem eval_askeyWilsonMonomial_anchor {K : Type*} [Field K] [NeZero (2 : K)]
    {a : K} (ha : a ≠ 0) (q : K) (k : ℕ) :
    (askeyWilsonMonomial a q k).eval ((a + a⁻¹) / 2) = if k = 0 then 1 else 0 := by
  rw [eval_askeyWilsonMonomial_joukowsky a q k ha]
  cases k with
  | zero => simp
  | succ m =>
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
    have ha1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
    rw [ha1, TauCeti.qPochhammer_one_left, mul_zero]

/-- Upper degree bound `(askeyWilsonMonomial a q k).degree ≤ k`. -/
theorem degree_askeyWilsonMonomial_le {R : Type*} [CommRing R] (a q : R) (k : ℕ) :
    (askeyWilsonMonomial a q k).degree ≤ (k : WithBot ℕ) := by
  rw [askeyWilsonMonomial_def]
  refine (degree_prod_le _ _).trans ?_
  have hfac : ∀ j ∈ Finset.range k,
      (C (1 + a ^ 2 * q ^ (2 * j)) - C (2 * a * q ^ j) * X).degree ≤ (1 : WithBot ℕ) :=
    fun j _ ↦ (degree_sub_le _ _).trans
      (max_le (degree_C_le.trans (by decide)) ((degree_C_mul_le' _ _).trans degree_X_le))
  have hsum : ∑ _j ∈ Finset.range k, (1 : WithBot ℕ) = (k : WithBot ℕ) := by
    simp
  exact (Finset.sum_le_sum hfac).trans_eq hsum

/-- Exact degree of `askeyWilsonMonomial a q k` over `[CommRing R] [IsDomain R] [NeZero (2 : R)]`
when `a ≠ 0` and `q ≠ 0`. -/
theorem natDegree_askeyWilsonMonomial {R : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)]
    {a q : R} (ha : a ≠ 0) (hq : q ≠ 0) (k : ℕ) :
    (askeyWilsonMonomial a q k).natDegree = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfac_ne : (C (1 + a ^ 2 * q ^ (2 * k)) - C (2 * a * q ^ k) * X : R[X]) ≠ 0 := by
      intro h0
      have hdeg := congrArg natDegree h0
      have hcoeff_ne : (2 : R) * a * q ^ k ≠ 0 :=
        mul_ne_zero (mul_ne_zero (NeZero.ne (2 : R)) ha) (pow_ne_zero k hq)
      rw [natDegree_C_sub_C_mul_X _ hcoeff_ne, natDegree_zero] at hdeg
      exact one_ne_zero hdeg
    have hpk_ne : askeyWilsonMonomial a q k ≠ 0 := by
      rw [askeyWilsonMonomial_def]
      refine prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_
      have hdeg := congrArg natDegree h0
      have hcoeff_ne : (2 : R) * a * q ^ j ≠ 0 :=
        mul_ne_zero (mul_ne_zero (NeZero.ne (2 : R)) ha) (pow_ne_zero j hq)
      rw [natDegree_C_sub_C_mul_X _ hcoeff_ne, natDegree_zero] at hdeg
      exact one_ne_zero hdeg
    have hcoeff_ne : (2 : R) * a * q ^ k ≠ 0 :=
      mul_ne_zero (mul_ne_zero (NeZero.ne (2 : R)) ha) (pow_ne_zero k hq)
    rw [askeyWilsonMonomial_succ, natDegree_mul hpk_ne hfac_ne, ih,
      natDegree_C_sub_C_mul_X _ hcoeff_ne]

/-- Exact leading coefficient `(-2 * a) ^ k * q ^ (k.choose 2)` of `askeyWilsonMonomial a q k`. -/
theorem leadingCoeff_askeyWilsonMonomial {R : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)]
    {a q : R} (ha : a ≠ 0) (hq : q ≠ 0) (k : ℕ) :
    (askeyWilsonMonomial a q k).leadingCoeff = (-2 * a) ^ k * q ^ (k.choose 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcoeff_ne : (2 : R) * a * q ^ k ≠ 0 :=
      mul_ne_zero (mul_ne_zero (NeZero.ne (2 : R)) ha) (pow_ne_zero k hq)
    have hfac_lc :
        (C (1 + a ^ 2 * q ^ (2 * k)) - C (2 * a * q ^ k) * X : R[X]).leadingCoeff =
          -(2 * a * q ^ k) := by
      have hdeg := natDegree_C_sub_C_mul_X (1 + a ^ 2 * q ^ (2 * k)) hcoeff_ne
      rw [leadingCoeff, hdeg, coeff_sub, coeff_C, coeff_mul_X, coeff_C_zero]
      simp
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [askeyWilsonMonomial_succ, leadingCoeff_mul, ih, hfac_lc, hch, pow_succ, pow_add]
    ring

/-- The degree-ordered Askey--Wilson monomials `{φ_k(·; a | q)}_{k ≤ n}` form a `K`-basis of
`Polynomial.degreeLE K n` whenever `a ≠ 0`, `q ≠ 0`, and `2 ≠ 0` in `K`. -/
noncomputable def askeyWilsonMonomialBasis {K : Type*} [Field K] [NeZero (2 : K)]
    (a q : K) (n : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    Module.Basis (Fin (n + 1)) K (Polynomial.degreeLE K n) := by
  let S : Polynomial.Sequence K :=
    { elems' := fun k ↦ askeyWilsonMonomial a q k
      degree_eq' := fun k ↦ by
        have hne : askeyWilsonMonomial a q k ≠ 0 := by
          intro h0
          have hlc := leadingCoeff_askeyWilsonMonomial ha hq k
          rw [h0, leadingCoeff_zero] at hlc
          have hne' : (-2 * a) ^ k * q ^ (k.choose 2) ≠ 0 :=
            mul_ne_zero (pow_ne_zero k (mul_ne_zero (neg_ne_zero.mpr (NeZero.ne (2 : K))) ha))
              (pow_ne_zero _ hq)
          exact hne' hlc.symm
        rw [degree_eq_natDegree hne, natDegree_askeyWilsonMonomial ha hq k] }
  have hunit : ∀ i ≤ n, IsUnit (S i).leadingCoeff := fun i _ ↦ by
    change IsUnit (askeyWilsonMonomial a q i).leadingCoeff
    rw [leadingCoeff_askeyWilsonMonomial ha hq i]
    exact IsUnit.mk0 _
      (mul_ne_zero (pow_ne_zero i (mul_ne_zero (neg_ne_zero.mpr (NeZero.ne (2 : K))) ha))
        (pow_ne_zero _ hq))
  have hspan : ⊤ ≤ Submodule.span K (Set.range fun i : Fin (n + 1) ↦
      (⟨askeyWilsonMonomial a q i,
        mem_degreeLE.mpr ((degree_askeyWilsonMonomial_le a q i).trans
          (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ i.isLt)))⟩ :
        Polynomial.degreeLE K n)) := by
    have hsp := S.span_degreeLE hunit
    intro p _
    have hp : (p : K[X]) ∈ Submodule.span K (S '' Set.Iic n) := hsp.symm ▸ p.property
    have himg : S '' Set.Iic n = (Polynomial.degreeLE K n).subtype ''
        Set.range (fun i : Fin (n + 1) ↦
          (⟨askeyWilsonMonomial a q i,
            mem_degreeLE.mpr ((degree_askeyWilsonMonomial_le a q i).trans
              (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ i.isLt)))⟩ :
            Polynomial.degreeLE K n)) := by
      ext f
      simp only [Set.mem_image, Set.mem_Iic, Set.mem_range, Submodule.coe_subtype,
        exists_exists_eq_and]
      exact ⟨fun ⟨i, hi, hf⟩ ↦ ⟨⟨i, Nat.lt_succ_of_le hi⟩, hf⟩,
        fun ⟨i, hf⟩ ↦ ⟨i.val, Nat.le_of_lt_succ i.isLt, hf⟩⟩
    rw [himg, ← Submodule.map_span] at hp
    rcases hp with ⟨y, hy, hyp⟩
    exact Subtype.ext hyp ▸ hy
  have hli : LinearIndependent K (fun i : Fin (n + 1) ↦
      (⟨askeyWilsonMonomial a q i,
        mem_degreeLE.mpr ((degree_askeyWilsonMonomial_le a q i).trans
          (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ i.isLt)))⟩ :
        Polynomial.degreeLE K n)) :=
    LinearIndependent.of_comp (Polynomial.degreeLE K n).subtype
      (S.linearIndependent.comp (Fin.val : Fin (n + 1) → ℕ) Fin.val_injective)
  exact Module.Basis.mk hli hspan

/-- The `i`-th basis vector of `askeyWilsonMonomialBasis` is `askeyWilsonMonomial a q i`. -/
@[simp]
theorem coe_askeyWilsonMonomialBasis_apply {K : Type*} [Field K] [NeZero (2 : K)]
    (a q : K) (n : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) (i : Fin (n + 1)) :
    ((askeyWilsonMonomialBasis a q n ha hq i : Polynomial.degreeLE K n) : K[X]) =
      askeyWilsonMonomial a q i := by
  simp [askeyWilsonMonomialBasis]

/-- Strict positivity of `askeyWilsonMonomial a q k` on `[-1, 1]` over `ℝ` when `0 < a < 1`
and `0 ≤ q ≤ 1`. -/
theorem eval_askeyWilsonMonomial_pos_on_Icc {a q : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 < (askeyWilsonMonomial a q k).eval x := by
  rw [eval_askeyWilsonMonomial]
  refine Finset.prod_pos fun j _ ↦ ?_
  have hqj_le : q ^ j ≤ 1 := pow_le_one₀ hq0 hq1
  have hqj_nonneg : 0 ≤ q ^ j := pow_nonneg hq0 j
  have haq_lt : a * q ^ j < 1 := (mul_le_of_le_one_right ha0.le hqj_le).trans_lt ha1
  have hsq : 0 < (1 - a * q ^ j) ^ 2 := sq_pos_of_pos (sub_pos.mpr haq_lt)
  have hrem : 0 ≤ 2 * a * q ^ j * (1 - x) := by
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    positivity
  have hid : 1 + a ^ 2 * q ^ (2 * j) - 2 * a * q ^ j * x =
      (1 - a * q ^ j) ^ 2 + 2 * a * q ^ j * (1 - x) := by
    rw [mul_comm 2 j, pow_mul]
    ring
  rw [hid]
  linarith

end Monomials

/-! ### 3. Askey--Wilson Polynomials -/

section AskeyWilsonPoly

/-- The `n`-th Askey--Wilson polynomial `p_n(X; a, b, c, d | q)` in `K[X]` (Koekoek--Lesky--
Swarttouw 2010, §14.1, Eq. (14.1.1)), defined without poles in `(ab, ac, ad; q)_n` by cancelling
the `(ab, ac, ad; q)_k` factors against `(ab, ac, ad; q)_n`. -/
noncomputable def askeyWilsonPoly {K : Type*} [Field K] (a b c d q : K) (n : ℕ) : K[X] :=
  a ^ (-(n : ℤ)) • ∑ k ∈ Finset.range (n + 1),
    C ((TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k *
        TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q k * q ^ k *
        TauCeti.qPochhammer (a * b * q ^ k) q (n - k) *
        TauCeti.qPochhammer (a * c * q ^ k) q (n - k) *
        TauCeti.qPochhammer (a * d * q ^ k) q (n - k)) /
      TauCeti.qPochhammer q q k) * askeyWilsonMonomial a q k

/-- Definitional expansion of `Polynomial.askeyWilsonPoly`. -/
theorem askeyWilsonPoly_def {K : Type*} [Field K] (a b c d q : K) (n : ℕ) :
    askeyWilsonPoly a b c d q n =
      a ^ (-(n : ℤ)) • ∑ k ∈ Finset.range (n + 1),
        C ((TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k *
            TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q k * q ^ k *
            TauCeti.qPochhammer (a * b * q ^ k) q (n - k) *
            TauCeti.qPochhammer (a * c * q ^ k) q (n - k) *
            TauCeti.qPochhammer (a * d * q ^ k) q (n - k)) /
          TauCeti.qPochhammer q q k) * askeyWilsonMonomial a q k := by
  rfl

/-- Degree-`0` Askey--Wilson polynomial `p_0(X; a, b, c, d | q) = 1`. -/
@[simp, grind =]
theorem askeyWilsonPoly_zero {K : Type*} [Field K] (a b c d q : K) :
    askeyWilsonPoly a b c d q 0 = 1 := by
  simp [askeyWilsonPoly_def]

/-- Degree-`1` Askey--Wilson polynomial in terms of `askeyWilsonMonomial a q 1`. -/
theorem askeyWilsonPoly_one_monomial {K : Type*} [Field K] (a b c d : K) {q : K}
    (hq : q ≠ 0) (hq1 : 1 - q ≠ 0) :
    askeyWilsonPoly a b c d q 1 =
      C (a⁻¹ * (1 - a * b) * (1 - a * c) * (1 - a * d)) -
        C (a⁻¹ * (1 - a * b * c * d)) * askeyWilsonMonomial a q 1 := by
  rw [askeyWilsonPoly_def, sum_range_succ, sum_range_one]
  simp only [Nat.cast_one, Int.reduceNeg, zpow_neg, zpow_one, Nat.sub_zero, Nat.sub_self,
    pow_zero, pow_one, mul_one, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, div_one,
    askeyWilsonMonomial_zero, sub_self, zpow_zero, smul_add]
  have hqfac : (1 - q⁻¹) * (1 - a * b * c * d) * q / (1 - q) = -(1 - a * b * c * d) := by
    field_simp [hq, hq1]
    ring
  rw [hqfac, map_neg, neg_mul, smul_neg, smul_eq_C_mul, smul_eq_C_mul,
    ← mul_assoc, ← map_mul, ← map_mul, ← sub_eq_add_neg]
  ring_nf

/-- Simplified degree-`1` Askey--Wilson polynomial
`p_1(X; a, b, c, d | q) = 2(1 - abcd) X - (a + b + c + d - abc - abd - acd - bcd)`. -/
theorem askeyWilsonPoly_one {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (b c d : K) {q : K}
    (hq : q ≠ 0) (hq1 : 1 - q ≠ 0) :
    askeyWilsonPoly a b c d q 1 =
      C (2 * (1 - a * b * c * d)) * X -
        C (a + b + c + d - a * b * c - a * b * d - a * c * d - b * c * d) := by
  rw [askeyWilsonPoly_one_monomial a b c d hq hq1, askeyWilsonMonomial_one]
  have hmul : C (a⁻¹ * (1 - a * b * c * d)) * (C (1 + a ^ 2) - C (2 * a) * X) =
      C (a⁻¹ * (1 - a * b * c * d) * (1 + a ^ 2)) -
        C (a⁻¹ * (1 - a * b * c * d) * (2 * a)) * X := by
    rw [mul_sub, ← mul_assoc, ← C_mul, ← C_mul]
  have hconst : a + b + c + d - a * b * c - a * b * d - a * c * d - b * c * d =
      a⁻¹ * (1 - a * b * c * d) * (1 + a ^ 2) -
        a⁻¹ * (1 - a * b) * (1 - a * c) * (1 - a * d) := by
    field_simp [ha]
    ring
  have hlin : a⁻¹ * (1 - a * b * c * d) * (2 * a) = 2 * (1 - a * b * c * d) := by
    field_simp [ha]
  rw [hmul, hlin, hconst, map_sub]
  ring

/-- Field homomorphisms commute with `Polynomial.askeyWilsonPoly`. -/
theorem map_askeyWilsonPoly {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (a b c d q : K) (n : ℕ) :
    (askeyWilsonPoly a b c d q n).map f =
      askeyWilsonPoly (f a) (f b) (f c) (f d) (f q) n := by
  rw [askeyWilsonPoly_def, askeyWilsonPoly_def, smul_eq_C_mul, smul_eq_C_mul, Polynomial.map_mul,
    map_C, map_zpow₀, Polynomial.map_sum]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, map_C, map_askeyWilsonMonomial]
  congr 2
  simp only [map_div₀, map_mul, map_pow, TauCeti.map_qPochhammer, map_zpow₀]

private lemma askeyWilson_joukowsky_term {K : Type*} [Field K]
    {a_inv c qk D₁ D₂ P₁ P₂ P₃ B₁ B₂ B₃ Qq Bb Bc Bd : K}
    (hB₁ : B₁ ≠ 0) (hB₂ : B₂ ≠ 0) (hB₃ : B₃ ≠ 0)
    (h1 : Bb = B₁ * P₁) (h2 : Bc = B₂ * P₂) (h3 : Bd = B₃ * P₃) :
    a_inv * (c * qk * P₁ * P₂ * P₃ / Qq * (D₁ * D₂)) =
      a_inv * Bb * Bc * Bd * (c * D₁ * D₂ * qk / (Qq * B₁ * B₂ * B₃)) := by
  subst h1 h2 h3
  field_simp [hB₁, hB₂, hB₃]

/-- Terminating `${}_4\phi_3$` Joukowsky representation of `Polynomial.askeyWilsonPoly`
(KLS Eq. (14.1.1)). -/
theorem eval_askeyWilsonPoly_joukowsky_eq_terminating4Phi3 {K : Type*} [Field K] [NeZero (2 : K)]
    (a b c d q : K) (n : ℕ) {z : K} (hz : z ≠ 0)
    (hab : TauCeti.qPochhammer (a * b) q n ≠ 0)
    (hac : TauCeti.qPochhammer (a * c) q n ≠ 0)
    (had : TauCeti.qPochhammer (a * d) q n ≠ 0) :
    (askeyWilsonPoly a b c d q n).eval ((z + z⁻¹) / 2) =
      a ^ (-(n : ℤ)) * TauCeti.qPochhammer (a * b) q n * TauCeti.qPochhammer (a * c) q n *
        TauCeti.qPochhammer (a * d) q n *
          Hypergeometric.terminating4Phi3 n (a * b * c * d * q ^ ((n : ℤ) - 1)) (a * z)
            (a * z⁻¹) (a * b) (a * c) (a * d) q q := by
  rw [askeyWilsonPoly_def, eval_smul, smul_eq_mul, eval_finsetSum,
    Hypergeometric.terminating4Phi3_eq_sum_range, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [eval_mul, eval_C, eval_askeyWilsonMonomial_joukowsky a q k hz]
  have hadd_b := TauCeti.qPochhammer_add (a * b) q k (n - k)
  have hadd_c := TauCeti.qPochhammer_add (a * c) q k (n - k)
  have hadd_d := TauCeti.qPochhammer_add (a * d) q k (n - k)
  rw [Nat.add_sub_of_le hkn] at hadd_b hadd_c hadd_d
  exact askeyWilson_joukowsky_term (qPochhammer_ne_zero_of_le hkn hab)
    (qPochhammer_ne_zero_of_le hkn hac) (qPochhammer_ne_zero_of_le hkn had)
    hadd_b hadd_c hadd_d

/-- Anchor evaluation of `askeyWilsonPoly` at `(a + a⁻¹) / 2` for `a ≠ 0` and `2 ≠ 0`. -/
@[simp, grind =]
theorem eval_askeyWilsonPoly_anchor {K : Type*} [Field K] [NeZero (2 : K)]
    {a : K} (ha : a ≠ 0) (b c d q : K) (n : ℕ) :
    (askeyWilsonPoly a b c d q n).eval ((a + a⁻¹) / 2) =
      a ^ (-(n : ℤ)) * TauCeti.qPochhammer (a * b) q n * TauCeti.qPochhammer (a * c) q n *
        TauCeti.qPochhammer (a * d) q n := by
  rw [askeyWilsonPoly_def, eval_smul, smul_eq_mul, eval_finsetSum, sum_eq_single 0]
  · simp [mul_assoc]
  · intro k _ hk0
    simp [eval_askeyWilsonMonomial_anchor ha q k, hk0]
  · intro h0
    exact absurd (mem_range.mpr (Nat.succ_pos n)) h0

/-- Upper degree bound `(askeyWilsonPoly a b c d q n).degree ≤ n`. -/
theorem degree_askeyWilsonPoly_le {K : Type*} [Field K] (a b c d q : K) (n : ℕ) :
    (askeyWilsonPoly a b c d q n).degree ≤ (n : WithBot ℕ) := by
  rw [askeyWilsonPoly_def, smul_eq_C_mul]
  refine (degree_C_mul_le' _ _).trans ((degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_))
  refine (degree_C_mul_le' _ _).trans ((degree_askeyWilsonMonomial_le a q k).trans ?_)
  exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (mem_range.mp hk))

/-- Upper natural-degree bound `(askeyWilsonPoly a b c d q n).natDegree ≤ n`. -/
theorem natDegree_askeyWilsonPoly_le {K : Type*} [Field K] (a b c d q : K) (n : ℕ) :
    (askeyWilsonPoly a b c d q n).natDegree ≤ n :=
  natDegree_le_of_degree_le (degree_askeyWilsonPoly_le a b c d q n)

/-- Exact `n`-th coefficient of `askeyWilsonPoly a b c d q n`:
`2 ^ n * (a b c d q ^ (n - 1); q)_n` whenever `a ≠ 0`, `q ≠ 0`, `(q; q)_n ≠ 0`. -/
theorem coeff_askeyWilsonPoly_self {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (b c d : K)
    {q : K} (hq : q ≠ 0) (n : ℕ) (hqq : TauCeti.qPochhammer q q n ≠ 0) :
    (askeyWilsonPoly a b c d q n).coeff n =
      2 ^ n * TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q n := by
  rw [askeyWilsonPoly_def, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, finsetSum_coeff,
    sum_range_succ]
  have hlt : ∑ k ∈ range n,
      (C ((TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k *
          TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q k * q ^ k *
          TauCeti.qPochhammer (a * b * q ^ k) q (n - k) *
          TauCeti.qPochhammer (a * c * q ^ k) q (n - k) *
          TauCeti.qPochhammer (a * d * q ^ k) q (n - k)) /
        TauCeti.qPochhammer q q k) * askeyWilsonMonomial a q k).coeff n = 0 :=
    sum_eq_zero fun k hk ↦ coeff_eq_zero_of_degree_lt <| (degree_C_mul_le' _ _).trans_lt
      ((degree_askeyWilsonMonomial_le a q k).trans_lt (WithBot.coe_lt_coe.mpr (mem_range.mp hk)))
  rw [hlt, zero_add]
  simp only [Nat.sub_self, TauCeti.qPochhammer_zero, mul_one, coeff_C_mul]
  by_cases h2 : (2 : K) = 0
  · cases n with
    | zero => simp
    | succ m =>
      have hmn : (askeyWilsonMonomial a q (m + 1)).coeff (m + 1) = 0 := by
        have hconst : askeyWilsonMonomial a q (m + 1) =
            C (∏ j ∈ range (m + 1), (1 + a ^ 2 * q ^ (2 * j))) := by
          rw [askeyWilsonMonomial_def, map_prod]
          refine prod_congr rfl fun j _ ↦ ?_
          simp [h2]
        rw [hconst, coeff_C]
        simp
      simp [h2, hmn]
  · have : NeZero (2 : K) := ⟨h2⟩
    have hlc : (askeyWilsonMonomial a q n).coeff n = (-2 * a) ^ n * q ^ (n.choose 2) := by
      have h := leadingCoeff_askeyWilsonMonomial ha hq n
      rwa [leadingCoeff, natDegree_askeyWilsonMonomial ha hq n] at h
    rw [hlc]
    have hqneg : TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n * q ^ n =
        (-1 : K) ^ n * q ^ (-(n.choose 2 : ℤ)) * TauCeti.qPochhammer q q n :=
      qPochhammer_q_neg_pow_self hq n
    have ha_pow : a ^ (-(n : ℤ)) * a ^ n = 1 := by
      rw [← zpow_natCast a n, ← zpow_add₀ ha, neg_add_cancel, zpow_zero]
    have hq_pow : q ^ (-(n.choose 2 : ℤ)) * q ^ (n.choose 2) = 1 := by
      rw [← zpow_natCast q (n.choose 2), ← zpow_add₀ hq, neg_add_cancel, zpow_zero]
    have hsign : (-1 : K) ^ n * (-2 * a) ^ n = 2 ^ n * a ^ n := by
      rw [show (-2 * a : K) = (-1 : K) * (2 * a) by ring, mul_pow, mul_pow, ← mul_assoc,
        ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    calc
      a ^ (-(n : ℤ)) *
          ((TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n *
              TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q n * q ^ n /
              TauCeti.qPochhammer q q n) *
            ((-2 * a) ^ n * q ^ (n.choose 2)))
        = a ^ (-(n : ℤ)) *
            (((TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n * q ^ n) *
                TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q n /
                TauCeti.qPochhammer q q n) *
              ((-2 * a) ^ n * q ^ (n.choose 2))) := by ring
      _ = a ^ (-(n : ℤ)) *
            (((-1 : K) ^ n * q ^ (-(n.choose 2 : ℤ)) *
                TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q n) *
              ((-2 * a) ^ n * q ^ (n.choose 2))) := by
          rw [hqneg]
          congr 2
          field_simp [hqq]
      _ = (a ^ (-(n : ℤ)) * a ^ n) * (q ^ (-(n.choose 2 : ℤ)) * q ^ (n.choose 2)) *
            ((-1 : K) ^ n * (-2 * a) ^ n *
              TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q n) /
            a ^ n := by
          have han : a ^ n ≠ 0 := pow_ne_zero n ha
          field_simp [han]
      _ = 2 ^ n * TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q n := by
          rw [ha_pow, hq_pow, hsign]
          have han : a ^ n ≠ 0 := pow_ne_zero n ha
          field_simp [han]

/-- Exact degree of `askeyWilsonPoly a b c d q n` in `WithBot ℕ`. -/
theorem degree_askeyWilsonPoly {K : Type*} [Field K] [NeZero (2 : K)] {a : K} (ha : a ≠ 0)
    (b c d : K) {q : K} (hq : q ≠ 0) (n : ℕ) (hqq : TauCeti.qPochhammer q q n ≠ 0)
    (habcd : TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q n ≠ 0) :
    (askeyWilsonPoly a b c d q n).degree = (n : WithBot ℕ) := by
  refine le_antisymm (degree_askeyWilsonPoly_le a b c d q n) (le_degree_of_ne_zero ?_)
  rw [coeff_askeyWilsonPoly_self ha b c d hq n hqq]
  exact mul_ne_zero (pow_ne_zero n (NeZero.ne (2 : K))) habcd

/-- Exact natural degree `natDegree = n` of `askeyWilsonPoly a b c d q n`. -/
theorem natDegree_askeyWilsonPoly {K : Type*} [Field K] [NeZero (2 : K)] {a : K} (ha : a ≠ 0)
    (b c d : K) {q : K} (hq : q ≠ 0) (n : ℕ) (hqq : TauCeti.qPochhammer q q n ≠ 0)
    (habcd : TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q n ≠ 0) :
    (askeyWilsonPoly a b c d q n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_askeyWilsonPoly ha b c d hq n hqq habcd)

/-- Exact leading coefficient of `askeyWilsonPoly a b c d q n`. -/
theorem leadingCoeff_askeyWilsonPoly {K : Type*} [Field K] [NeZero (2 : K)] {a : K} (ha : a ≠ 0)
    (b c d : K) {q : K} (hq : q ≠ 0) (n : ℕ) (hqq : TauCeti.qPochhammer q q n ≠ 0)
    (habcd : TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q n ≠ 0) :
    (askeyWilsonPoly a b c d q n).leadingCoeff =
      2 ^ n * TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q n := by
  rw [leadingCoeff, natDegree_askeyWilsonPoly ha b c d hq n hqq habcd,
    coeff_askeyWilsonPoly_self ha b c d hq n hqq]

/-- The Askey--Wilson polynomials `{p_m(·; a, b, c, d | q)}_{m ≤ n}` form a `K`-basis of
`Polynomial.degreeLE K n` whenever `a ≠ 0`, `q ≠ 0`, `(q; q)_m ≠ 0` (`m ≤ n`), and
`(abcd q^{m-1}; q)_m ≠ 0` (`1 ≤ m ≤ n`). -/
noncomputable def askeyWilsonBasis {K : Type*} [Field K] [NeZero (2 : K)]
    (a b c d q : K) (n : ℕ) (ha : a ≠ 0) (hq : q ≠ 0)
    (hqq : ∀ m ≤ n, TauCeti.qPochhammer q q m ≠ 0)
    (habcd : ∀ m, 1 ≤ m → m ≤ n →
      TauCeti.qPochhammer (a * b * c * d * q ^ ((m : ℤ) - 1)) q m ≠ 0) :
    Module.Basis (Fin (n + 1)) K (Polynomial.degreeLE K n) := by
  have habcd' : ∀ m ≤ n,
      TauCeti.qPochhammer (a * b * c * d * q ^ ((m : ℤ) - 1)) q m ≠ 0 := by
    intro m hm
    cases m with
    | zero => simp
    | succ k => exact habcd (k + 1) (Nat.succ_pos k) hm
  let S : Polynomial.Sequence K :=
    { elems' := fun m ↦ if m ≤ n then askeyWilsonPoly a b c d q m else X ^ m
      degree_eq' := fun m ↦ by
        by_cases hm : m ≤ n
        · simp only [hm, ↓reduceIte]
          exact degree_askeyWilsonPoly ha b c d hq m (hqq m hm) (habcd' m hm)
        · simp only [hm, ↓reduceIte, degree_X_pow] }
  have hunit : ∀ i ≤ n, IsUnit (S i).leadingCoeff := fun i hi ↦ by
    have hSi : S i = askeyWilsonPoly a b c d q i := by simp [S, hi]
    rw [hSi, leadingCoeff_askeyWilsonPoly ha b c d hq i (hqq i hi) (habcd' i hi)]
    exact IsUnit.mk0 _ (mul_ne_zero (pow_ne_zero i (NeZero.ne (2 : K))) (habcd' i hi))
  have hmem : ∀ i : Fin (n + 1), askeyWilsonPoly a b c d q i ∈ Polynomial.degreeLE K n := fun i ↦
    mem_degreeLE.mpr ((degree_askeyWilsonPoly_le a b c d q i).trans
      (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ i.isLt)))
  have hspan : ⊤ ≤ Submodule.span K (Set.range fun i : Fin (n + 1) ↦
      (⟨askeyWilsonPoly a b c d q i, hmem i⟩ : Polynomial.degreeLE K n)) := by
    have hsp := S.span_degreeLE hunit
    intro p _
    have hp : (p : K[X]) ∈ Submodule.span K (S '' Set.Iic n) := hsp.symm ▸ p.property
    have himg : S '' Set.Iic n = (Polynomial.degreeLE K n).subtype ''
        Set.range (fun i : Fin (n + 1) ↦
          (⟨askeyWilsonPoly a b c d q i, hmem i⟩ : Polynomial.degreeLE K n)) := by
      ext f
      simp only [Set.mem_image, Set.mem_Iic, Set.mem_range, Submodule.coe_subtype,
        exists_exists_eq_and]
      refine ⟨fun ⟨i, hi, hf⟩ ↦ ⟨⟨i, Nat.lt_succ_of_le hi⟩, ?_⟩,
        fun ⟨i, hf⟩ ↦ ⟨i.val, Nat.le_of_lt_succ i.isLt, ?_⟩⟩
      · change askeyWilsonPoly a b c d q i = f
        simpa [S, hi] using hf
      · simpa [S, Nat.le_of_lt_succ i.isLt] using hf
    rw [himg, ← Submodule.map_span] at hp
    rcases hp with ⟨y, hy, hyp⟩
    exact Subtype.ext hyp ▸ hy
  have hli : LinearIndependent K (fun i : Fin (n + 1) ↦
      (⟨askeyWilsonPoly a b c d q i, hmem i⟩ : Polynomial.degreeLE K n)) := by
    have hS_eq : (fun i : Fin (n + 1) ↦ askeyWilsonPoly a b c d q i) = S ∘ Fin.val := by
      ext i
      simp [S, Nat.le_of_lt_succ i.isLt]
    have hcomp : LinearIndependent K (fun i : Fin (n + 1) ↦ askeyWilsonPoly a b c d q i) := by
      rw [hS_eq]
      exact S.linearIndependent.comp (Fin.val : Fin (n + 1) → ℕ) Fin.val_injective
    exact LinearIndependent.of_comp (Polynomial.degreeLE K n).subtype hcomp
  exact Module.Basis.mk hli hspan

/-- The `i`-th basis vector of `askeyWilsonBasis` is `askeyWilsonPoly a b c d q i`. -/
@[simp]
theorem coe_askeyWilsonBasis_apply {K : Type*} [Field K] [NeZero (2 : K)]
    (a b c d q : K) (n : ℕ) (ha : a ≠ 0) (hq : q ≠ 0)
    (hqq : ∀ m ≤ n, TauCeti.qPochhammer q q m ≠ 0)
    (habcd : ∀ m, 1 ≤ m → m ≤ n →
      TauCeti.qPochhammer (a * b * c * d * q ^ ((m : ℤ) - 1)) q m ≠ 0)
    (i : Fin (n + 1)) :
    ((askeyWilsonBasis a b c d q n ha hq hqq habcd i : Polynomial.degreeLE K n) : K[X]) =
      askeyWilsonPoly a b c d q i := by
  simp [askeyWilsonBasis]

end AskeyWilsonPoly

end Polynomial
