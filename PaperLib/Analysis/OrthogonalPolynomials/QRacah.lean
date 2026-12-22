module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BasicSeries
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Degree.Domain

/-!
# $q$-Racah and $q$-Hahn Orthogonal Polynomials

This module develops the univariate polynomial theory, hypergeometric lattice evaluations,
second-order $q$-difference equation, and Askey-scheme degeneration limits of the $q$-Racah and
$q$-Hahn polynomials in the normalization of Koekoek, Lesky, and Swarttouw (*Hypergeometric
Orthogonal Polynomials and Their q-Analogues*, Springer, 2010, §14.2 and §14.6) and Askey and
Wilson (*A set of orthogonal polynomials that generalize the Racah coefficients or $6$-$j$
symbols*, SIAM J. Math. Anal. 10 (1979), 1008–1016):

1. **$q$-Racah lattice, monomials, and polynomials** (`Polynomial.qRacahNode`,
   `Polynomial.qRacahMonomial`, `Polynomial.qRacahPoly`): Laurent and discrete $q$-quadratic node
   evaluations as terminating `${}_4\phi_3$` sums, origin normalization, degree and leading
   coefficients, and field-homomorphism functoriality.
2. **Second-order $q$-Racah difference equation** (`Polynomial.qRacahB`, `Polynomial.qRacahD`,
   `Polynomial.qRacahEigenvalue`, `Polynomial.secondOrderDiffOp_qRacahPoly`): KLS Eq. (14.2.6)
   via the two-term bidiagonal action on the $q$-Racah monomial basis.
3. **$q$-Hahn polynomials and degeneration limits** (`Polynomial.qHahnMonomial`,
   `Polynomial.qHahnPoly`, `Polynomial.eval_qHahnPoly_pow`,
   `Polynomial.tendsto_qRacahPoly_eval_qHahnPoly`,
   `Polynomial.tendsto_qRacahPoly_eval_racahPolynomial`): ${}_3\phi_2$ lattice evaluation,
   $\delta \to 0$ degeneration from $q$-Racah to $q$-Hahn, and $q \to 1^-$ classical limit to
   `Hypergeometric.racahPolynomial`.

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
      _ = (-1 : K) ^ (n + 1) * (q ^ (-(n : ℤ)) * q ^ (-(n.choose 2 : ℤ))) *
            (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1))) := by
          rw [pow_succ]; ring
      _ = (-1 : K) ^ (n + 1) * q ^ (-((n + 1).choose 2 : ℤ)) *
            TauCeti.qPochhammer q q (n + 1) := by
          rw [hpow, TauCeti.qPochhammer_succ, ← pow_succ']

/-! ### 2. $q$-Racah Nodes, Monomials, and Polynomials -/

/-- The discrete $q$-quadratic node $\mu(x) = q^{-x} + \gamma \delta q^{x+1}$ ($x \in \mathbb{Z}$)
of the $q$-Racah polynomials (KLS Eq. (14.2.1)). -/
noncomputable def qRacahNode {K : Type*} [Field K] (γ δ q : K) (x : ℤ) : K :=
  q ^ (-x) + γ * δ * q ^ (x + 1)

/-- Definitional expansion of `Polynomial.qRacahNode`. -/
theorem qRacahNode_def {K : Type*} [Field K] (γ δ q : K) (x : ℤ) :
    qRacahNode γ δ q x = q ^ (-x) + γ * δ * q ^ (x + 1) := by
  rfl

/-- Initial node value `qRacahNode γ δ q 0 = 1 + γ * δ * q`. -/
@[simp, grind =]
theorem qRacahNode_zero {K : Type*} [Field K] (γ δ q : K) :
    qRacahNode γ δ q 0 = 1 + γ * δ * q := by
  simp [qRacahNode_def]

/-- The $k$-th $q$-Racah generalized-power monomial
$\psi_k(X; \gamma, \delta \mid q) = \prod_{j=0}^{k-1} (1 + \gamma\delta q^{2j+1} - q^j X) \in R[X]$,
which evaluates at $u + \gamma\delta q u^{-1}$ to $(u; q)_k (\gamma\delta q u^{-1}; q)_k$. -/
noncomputable def qRacahMonomial {R : Type*} [CommRing R] (γ δ q : R) (k : ℕ) : R[X] :=
  ∏ j ∈ range k, (C (1 + γ * δ * q ^ (2 * j + 1)) - C (q ^ j) * X)

/-- Definitional expansion of `Polynomial.qRacahMonomial`. -/
theorem qRacahMonomial_def {R : Type*} [CommRing R] (γ δ q : R) (k : ℕ) :
    qRacahMonomial γ δ q k =
      ∏ j ∈ range k, (C (1 + γ * δ * q ^ (2 * j + 1)) - C (q ^ j) * X) := by
  rfl

/-- Degree-`0` $q$-Racah monomial `qRacahMonomial γ δ q 0 = 1`. -/
@[simp, grind =]
theorem qRacahMonomial_zero {R : Type*} [CommRing R] (γ δ q : R) :
    qRacahMonomial γ δ q 0 = 1 := by
  simp [qRacahMonomial_def]

/-- Step recurrence for `qRacahMonomial`. -/
theorem qRacahMonomial_succ {R : Type*} [CommRing R] (γ δ q : R) (k : ℕ) :
    qRacahMonomial γ δ q (k + 1) =
      qRacahMonomial γ δ q k * (C (1 + γ * δ * q ^ (2 * k + 1)) - C (q ^ k) * X) := by
  rw [qRacahMonomial_def, prod_range_succ, ← qRacahMonomial_def]

/-- Laurent evaluation of `qRacahMonomial` at `u + γ * δ * q * u⁻¹` (`u ≠ 0`). -/
theorem eval_qRacahMonomial_laurent {K : Type*} [Field K] (γ δ q : K) (k : ℕ)
    {u : K} (hu : u ≠ 0) :
    (qRacahMonomial γ δ q k).eval (u + γ * δ * q * u⁻¹) =
      TauCeti.qPochhammer u q k * TauCeti.qPochhammer (γ * δ * q * u⁻¹) q k := by
  rw [qRacahMonomial_def, eval_prod, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
    ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [eval_sub, eval_C, eval_mul, eval_C, eval_X, show q ^ (2 * j + 1) = q * q ^ j * q ^ j by ring]
  field_simp [hu]
  ring

/-- Discrete lattice evaluation of `qRacahMonomial` at `qRacahNode γ δ q x` (`q ≠ 0`). -/
@[simp, grind =]
theorem eval_qRacahMonomial_node {K : Type*} [Field K] (γ δ : K) {q : K} (hq : q ≠ 0)
    (k : ℕ) (x : ℤ) :
    (qRacahMonomial γ δ q k).eval (qRacahNode γ δ q x) =
      TauCeti.qPochhammer (q ^ (-x)) q k * TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q k := by
  have hu : q ^ (-x) ≠ 0 := zpow_ne_zero (-x) hq
  have hnode : qRacahNode γ δ q x = q ^ (-x) + γ * δ * q * (q ^ (-x))⁻¹ := by
    rw [qRacahNode_def, zpow_neg, inv_inv, zpow_add_one₀ hq]
    ring
  have hinv : γ * δ * q * (q ^ (-x))⁻¹ = γ * δ * q ^ (x + 1) := by
    rw [zpow_neg, inv_inv, zpow_add_one₀ hq]
    ring
  rw [hnode, eval_qRacahMonomial_laurent γ δ q k hu, hinv]

/-- Degree bound `(qRacahMonomial γ δ q k).degree ≤ k`. -/
theorem degree_qRacahMonomial_le {R : Type*} [CommRing R] (γ δ q : R) (k : ℕ) :
    (qRacahMonomial γ δ q k).degree ≤ (k : WithBot ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qRacahMonomial_succ]
    have h1 : (C (1 + γ * δ * q ^ (2 * k + 1)) - C (q ^ k) * X).degree ≤ 1 := by
      refine (degree_sub_le _ _).trans (max_le (degree_C_le.trans (by decide)) ?_)
      exact (degree_C_mul_X_le _).trans le_rfl
    exact (degree_mul_le _ _).trans ((add_le_add ih h1).trans (by norm_cast))

/-- Exact `natDegree = k` of `qRacahMonomial γ δ q k` over a domain when `q ≠ 0`. -/
theorem natDegree_qRacahMonomial {R : Type*} [CommRing R] [IsDomain R] (γ δ : R) {q : R}
    (hq : q ≠ 0) (k : ℕ) :
    (qRacahMonomial γ δ q k).natDegree = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfac_deg := natDegree_C_sub_C_mul_X (1 + γ * δ * q ^ (2 * k + 1)) (pow_ne_zero k hq)
    have hfac_ne : C (1 + γ * δ * q ^ (2 * k + 1)) - C (q ^ k) * X ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hfac_deg
      exact zero_ne_one hfac_deg
    have hmon_ne : qRacahMonomial γ δ q k ≠ 0 := by
      cases k with
      | zero => simp
      | succ m =>
        intro h0
        rw [h0, natDegree_zero] at ih
        exact Nat.succ_ne_zero m ih.symm
    rw [qRacahMonomial_succ, natDegree_mul hmon_ne hfac_ne, ih, hfac_deg]

/-- Leading coefficient `(-1)^k q^{k.choose 2}` of `qRacahMonomial γ δ q k` over a domain. -/
theorem leadingCoeff_qRacahMonomial {R : Type*} [CommRing R] [IsDomain R] (γ δ : R) {q : R}
    (hq : q ≠ 0) (k : ℕ) :
    (qRacahMonomial γ δ q k).leadingCoeff = (-1 : R) ^ k * q ^ (k.choose 2) := by
  rw [qRacahMonomial_def, leadingCoeff_prod]
  have hfac : ∀ j ∈ range k,
      (C (1 + γ * δ * q ^ (2 * j + 1)) - C (q ^ j) * X).leadingCoeff = (-1 : R) * q ^ j := by
    intro j _
    rw [leadingCoeff, natDegree_C_sub_C_mul_X _ (pow_ne_zero j hq), coeff_sub, coeff_C_succ,
      coeff_C_mul, coeff_X_one, mul_one, zero_sub, neg_one_mul]
  rw [prod_congr rfl hfac, prod_mul_distrib, prod_const, card_range, Finset.prod_pow_eq_pow_sum,
    Finset.sum_range_id, ← Nat.choose_two_right]

/-- The $m$-th $q$-Racah polynomial $R_m(X; \alpha, \beta, \gamma, \delta \mid q) \in K[X]$
(Koekoek, Lesky, and Swarttouw 2010, Eq. (14.2.1)). -/
noncomputable def qRacahPoly {K : Type*} [Field K] (α β γ δ q : K) (m : ℕ) : K[X] :=
  ∑ k ∈ range (m + 1),
    C ((TauCeti.qPochhammer (q ^ (-(m : ℤ))) q k *
        TauCeti.qPochhammer (α * β * q ^ (m + 1)) q k * q ^ k) /
      (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (α * q) q k *
        TauCeti.qPochhammer (β * δ * q) q k * TauCeti.qPochhammer (γ * q) q k)) *
    qRacahMonomial γ δ q k

/-- Definitional expansion of `Polynomial.qRacahPoly`. -/
theorem qRacahPoly_def {K : Type*} [Field K] (α β γ δ q : K) (m : ℕ) :
    qRacahPoly α β γ δ q m =
      ∑ k ∈ range (m + 1),
        C ((TauCeti.qPochhammer (q ^ (-(m : ℤ))) q k *
            TauCeti.qPochhammer (α * β * q ^ (m + 1)) q k * q ^ k) /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (α * q) q k *
            TauCeti.qPochhammer (β * δ * q) q k * TauCeti.qPochhammer (γ * q) q k)) *
        qRacahMonomial γ δ q k := by
  rfl

/-- Degree-`0` $q$-Racah polynomial `qRacahPoly α β γ δ q 0 = 1`. -/
@[simp, grind =]
theorem qRacahPoly_zero {K : Type*} [Field K] (α β γ δ q : K) :
    qRacahPoly α β γ δ q 0 = 1 := by
  simp [qRacahPoly_def]

/-- Laurent hypergeometric evaluation of `qRacahPoly` at `u + γ * δ * q * u⁻¹` (`u ≠ 0`). -/
theorem eval_qRacahPoly_laurent {K : Type*} [Field K] (α β γ δ q : K) (m : ℕ)
    {u : K} (hu : u ≠ 0) :
    (qRacahPoly α β γ δ q m).eval (u + γ * δ * q * u⁻¹) =
      Hypergeometric.terminating4Phi3 m (α * β * q ^ (m + 1)) u (γ * δ * q * u⁻¹)
        (α * q) (β * δ * q) (γ * q) q q := by
  rw [qRacahPoly_def, Hypergeometric.terminating4Phi3_eq_sum_range, eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_qRacahMonomial_laurent γ δ q k hu, div_mul_eq_mul_div]
  congr 1
  ring

/-- Discrete lattice ${}_4\phi_3$ evaluation of `qRacahPoly` at `qRacahNode γ δ q x`
(KLS Eq. (14.2.1)). -/
@[simp, grind =]
theorem eval_qRacahPoly_node {K : Type*} [Field K] (α β γ δ : K) {q : K} (hq : q ≠ 0)
    (m : ℕ) (x : ℤ) :
    (qRacahPoly α β γ δ q m).eval (qRacahNode γ δ q x) =
      Hypergeometric.terminating4Phi3 m (α * β * q ^ (m + 1)) (q ^ (-x)) (γ * δ * q ^ (x + 1))
        (α * q) (β * δ * q) (γ * q) q q := by
  rw [qRacahPoly_def, Hypergeometric.terminating4Phi3_eq_sum_range, eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_qRacahMonomial_node γ δ hq k x, div_mul_eq_mul_div]
  congr 1
  ring

/-- Origin normalization `(qRacahPoly α β γ δ q m).eval (qRacahNode γ δ q 0) = 1` (`q ≠ 0`). -/
theorem eval_qRacahPoly_node_zero {K : Type*} [Field K] (α β γ δ : K) {q : K} (hq : q ≠ 0)
    (m : ℕ) :
    (qRacahPoly α β γ δ q m).eval (qRacahNode γ δ q 0) = 1 := by
  rw [eval_qRacahPoly_node α β γ δ hq m 0, neg_zero, zpow_zero,
    Hypergeometric.terminating4Phi3_eq_sum_range, sum_eq_single 0]
  · simp
  · intro k _ hk0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    simp
  · simp

/-- Compatibility of `qRacahPoly` with field homomorphisms. -/
theorem map_qRacahPoly {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (α β γ δ q : K) (m : ℕ) :
    (qRacahPoly α β γ δ q m).map f = qRacahPoly (f α) (f β) (f γ) (f δ) (f q) m := by
  rw [qRacahPoly_def, qRacahPoly_def, Polynomial.map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C]
  congr 1
  · apply congrArg C
    simp [TauCeti.map_qPochhammer]
  · simp [qRacahMonomial_def, Polynomial.map_prod]

/-- Degree bound `(qRacahPoly α β γ δ q m).degree ≤ m`. -/
theorem degree_qRacahPoly_le {K : Type*} [Field K] (α β γ δ q : K) (m : ℕ) :
    (qRacahPoly α β γ δ q m).degree ≤ (m : WithBot ℕ) := by
  rw [qRacahPoly_def]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  exact (degree_mul_le _ _).trans
    ((add_le_add degree_C_le (degree_qRacahMonomial_le γ δ q k)).trans
      (by simpa using WithBot.coe_le_coe.mpr hkm))

/-- Natural-degree bound `(qRacahPoly α β γ δ q m).natDegree ≤ m`. -/
theorem natDegree_qRacahPoly_le {K : Type*} [Field K] (α β γ δ q : K) (m : ℕ) :
    (qRacahPoly α β γ δ q m).natDegree ≤ m :=
  natDegree_le_iff_degree_le.mpr (degree_qRacahPoly_le α β γ δ q m)

/-- Top coefficient `[X^m] (qRacahPoly α β γ δ q m)` (`q ≠ 0`, `(q; q)_m ≠ 0`). -/
theorem coeff_qRacahPoly_self {K : Type*} [Field K] (α β γ δ : K) {q : K} (hq : q ≠ 0) (m : ℕ)
    (hqq : TauCeti.qPochhammer q q m ≠ 0) :
    (qRacahPoly α β γ δ q m).coeff m =
      TauCeti.qPochhammer (α * β * q ^ (m + 1)) q m /
        (TauCeti.qPochhammer (α * q) q m * TauCeti.qPochhammer (β * δ * q) q m *
          TauCeti.qPochhammer (γ * q) q m) := by
  rw [qRacahPoly_def, ← lcoeff_apply, map_sum, sum_range_succ]
  have hlow : ∑ k ∈ range m,
      (lcoeff K m) (C ((TauCeti.qPochhammer (q ^ (-(m : ℤ))) q k *
          TauCeti.qPochhammer (α * β * q ^ (m + 1)) q k * q ^ k) /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (α * q) q k *
          TauCeti.qPochhammer (β * δ * q) q k * TauCeti.qPochhammer (γ * q) q k)) *
        qRacahMonomial γ δ q k) = 0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    rw [lcoeff_apply]
    refine coeff_eq_zero_of_degree_lt ?_
    have hkm : k < m := mem_range.mp hk
    exact (degree_mul_le _ _).trans_lt
      ((add_le_add degree_C_le (degree_qRacahMonomial_le γ δ q k)).trans_lt
        (by simpa using WithBot.coe_lt_coe.mpr hkm))
  rw [hlow, zero_add, lcoeff_apply, coeff_C_mul]
  have hlc : (qRacahMonomial γ δ q m).coeff m = (-1 : K) ^ m * q ^ (m.choose 2) := by
    have h := leadingCoeff_qRacahMonomial γ δ hq m
    rwa [leadingCoeff, natDegree_qRacahMonomial γ δ hq m] at h
  rw [hlc]
  have hqneg := qPochhammer_q_neg_pow_self hq m
  have hq_pow : q ^ (-(m.choose 2 : ℤ)) * q ^ (m.choose 2) = 1 := by
    rw [← zpow_natCast q (m.choose 2), ← zpow_add₀ hq, neg_add_cancel, zpow_zero]
  have hsign : (-1 : K) ^ m * (-1 : K) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  set D := TauCeti.qPochhammer (α * q) q m * TauCeti.qPochhammer (β * δ * q) q m *
    TauCeti.qPochhammer (γ * q) q m
  set U := TauCeti.qPochhammer (α * β * q ^ (m + 1)) q m
  rw [show TauCeti.qPochhammer q q m * TauCeti.qPochhammer (α * q) q m *
      TauCeti.qPochhammer (β * δ * q) q m * TauCeti.qPochhammer (γ * q) q m =
    TauCeti.qPochhammer q q m * D by dsimp only [D]; ring]
  calc
    (TauCeti.qPochhammer (q ^ (-(m : ℤ))) q m * U * q ^ m) /
        (TauCeti.qPochhammer q q m * D) * ((-1 : K) ^ m * q ^ (m.choose 2))
      = ((TauCeti.qPochhammer (q ^ (-(m : ℤ))) q m * q ^ m) * U *
          ((-1 : K) ^ m * q ^ (m.choose 2))) / (TauCeti.qPochhammer q q m * D) := by ring
    _ = ((-1 : K) ^ m * (-1 : K) ^ m) * (q ^ (-(m.choose 2 : ℤ)) * q ^ (m.choose 2)) *
          TauCeti.qPochhammer q q m * U / (TauCeti.qPochhammer q q m * D) := by
        rw [hqneg]; ring
    _ = U / D := by
        rw [hsign, hq_pow, one_mul, one_mul, mul_div_mul_left U D hqq]

/-- Exact degree `(qRacahPoly α β γ δ q m).degree = m` under nonvanishing parameter hypotheses. -/
theorem degree_qRacahPoly {K : Type*} [Field K] (α β γ δ : K) {q : K} (hq : q ≠ 0) (m : ℕ)
    (hqq : TauCeti.qPochhammer q q m ≠ 0)
    (hab : TauCeti.qPochhammer (α * β * q ^ (m + 1)) q m ≠ 0)
    (haq : TauCeti.qPochhammer (α * q) q m ≠ 0)
    (hbdq : TauCeti.qPochhammer (β * δ * q) q m ≠ 0)
    (hgq : TauCeti.qPochhammer (γ * q) q m ≠ 0) :
    (qRacahPoly α β γ δ q m).degree = (m : WithBot ℕ) := by
  refine le_antisymm (degree_qRacahPoly_le α β γ δ q m) (le_degree_of_ne_zero ?_)
  rw [coeff_qRacahPoly_self α β γ δ hq m hqq]
  exact div_ne_zero hab (mul_ne_zero (mul_ne_zero haq hbdq) hgq)

/-- Exact natural degree `(qRacahPoly α β γ δ q m).natDegree = m`. -/
theorem natDegree_qRacahPoly {K : Type*} [Field K] (α β γ δ : K) {q : K} (hq : q ≠ 0) (m : ℕ)
    (hqq : TauCeti.qPochhammer q q m ≠ 0)
    (hab : TauCeti.qPochhammer (α * β * q ^ (m + 1)) q m ≠ 0)
    (haq : TauCeti.qPochhammer (α * q) q m ≠ 0)
    (hbdq : TauCeti.qPochhammer (β * δ * q) q m ≠ 0)
    (hgq : TauCeti.qPochhammer (γ * q) q m ≠ 0) :
    (qRacahPoly α β γ δ q m).natDegree = m :=
  natDegree_eq_of_degree_eq_some (degree_qRacahPoly α β γ δ hq m hqq hab haq hbdq hgq)

/-! ### 3. Second-Order $q$-Racah Difference Equation (KLS Eq. (14.2.6)) -/

/-- The $m$-th $q$-Racah eigenvalue $(q^{-m} - 1)(1 - \alpha \beta q^{m+1})$
(KLS Eq. (14.2.6)). -/
noncomputable def qRacahEigenvalue {K : Type*} [Field K] (α β q : K) (m : ℕ) : K :=
  (q ^ (-(m : ℤ)) - 1) * (1 - α * β * q ^ (m + 1))

/-- Definitional expansion of `Polynomial.qRacahEigenvalue`. -/
theorem qRacahEigenvalue_def {K : Type*} [Field K] (α β q : K) (m : ℕ) :
    qRacahEigenvalue α β q m = (q ^ (-(m : ℤ)) - 1) * (1 - α * β * q ^ (m + 1)) := by
  rfl

/-- Forward difference rate $B(x)$ of the $q$-Racah difference operator (KLS Eq. (14.2.6)). -/
noncomputable def qRacahB {K : Type*} [Field K] (α β γ δ q : K) (x : ℤ) : K :=
  ((1 - α * q ^ (x + 1)) * (1 - β * δ * q ^ (x + 1)) *
      (1 - γ * q ^ (x + 1)) * (1 - γ * δ * q ^ (x + 1))) /
    ((1 - γ * δ * q ^ (2 * x + 1)) * (1 - γ * δ * q ^ (2 * x + 2)))

/-- Definitional expansion of `Polynomial.qRacahB`. -/
theorem qRacahB_def {K : Type*} [Field K] (α β γ δ q : K) (x : ℤ) :
    qRacahB α β γ δ q x =
      ((1 - α * q ^ (x + 1)) * (1 - β * δ * q ^ (x + 1)) *
          (1 - γ * q ^ (x + 1)) * (1 - γ * δ * q ^ (x + 1))) /
        ((1 - γ * δ * q ^ (2 * x + 1)) * (1 - γ * δ * q ^ (2 * x + 2))) := by
  rfl

/-- Backward difference rate $D(x)$ of the $q$-Racah difference operator (KLS Eq. (14.2.6)). -/
noncomputable def qRacahD {K : Type*} [Field K] (α β γ δ q : K) (x : ℤ) : K :=
  (q * (1 - q ^ x) * (1 - δ * q ^ x) * (β - γ * q ^ x) * (α - γ * δ * q ^ x)) /
    ((1 - γ * δ * q ^ (2 * x)) * (1 - γ * δ * q ^ (2 * x + 1)))

/-- Definitional expansion of `Polynomial.qRacahD`. -/
theorem qRacahD_def {K : Type*} [Field K] (α β γ δ q : K) (x : ℤ) :
    qRacahD α β γ δ q x =
      (q * (1 - q ^ x) * (1 - δ * q ^ x) * (β - γ * q ^ x) * (α - γ * δ * q ^ x)) /
        ((1 - γ * δ * q ^ (2 * x)) * (1 - γ * δ * q ^ (2 * x + 1))) := by
  rfl

/-- Two-term bidiagonal action of the $q$-Racah difference operator on
`x ↦ (qRacahMonomial γ δ q k).eval (qRacahNode γ δ q x)`. -/
theorem secondOrderDiffOp_qRacahMonomial {K : Type*} [Field K] (α β γ δ : K) {q : K}
    (hq : q ≠ 0) (k : ℕ) (x : ℤ)
    (hd0 : 1 - γ * δ * q ^ (2 * x) ≠ 0)
    (hd1 : 1 - γ * δ * q ^ (2 * x + 1) ≠ 0)
    (hd2 : 1 - γ * δ * q ^ (2 * x + 2) ≠ 0) :
    Hypergeometric.secondOrderDiffOp (qRacahB α β γ δ q) (qRacahD α β γ δ q)
        (fun y ↦ (qRacahMonomial γ δ q k).eval (qRacahNode γ δ q y)) x =
      if k = 0 then 0 else
        qRacahEigenvalue α β q k * (qRacahMonomial γ δ q k).eval (qRacahNode γ δ q x) -
          (q ^ (-(k : ℤ)) - 1) * (1 - α * q ^ k) * (1 - β * δ * q ^ k) * (1 - γ * q ^ k) *
            (qRacahMonomial γ δ q (k - 1)).eval (qRacahNode γ δ q x) := by
  cases k with
  | zero =>
    simp [Hypergeometric.secondOrderDiffOp_apply]
  | succ r =>
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero r), Nat.add_sub_cancel,
      Hypergeometric.secondOrderDiffOp_apply,
      eval_qRacahMonomial_node γ δ hq (r + 1) (x + 1),
      eval_qRacahMonomial_node γ δ hq (r + 1) (x - 1),
      eval_qRacahMonomial_node γ δ hq (r + 1) x,
      eval_qRacahMonomial_node γ δ hq r x]
    set X := q ^ x
    have hX : X ≠ 0 := zpow_ne_zero x hq
    set Q := q ^ r
    have hQ : Q ≠ 0 := pow_ne_zero r hq
    set ψ₁ := TauCeti.qPochhammer (q ^ (-x)) q r
    set ψ₂ := TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q r
    set ψ := ψ₁ * ψ₂
    have hqx1 : q ^ (x + 1) = q * X := by rw [zpow_add_one₀ hq, mul_comm]
    have hqnx : q ^ (-x) = X⁻¹ := zpow_neg q x
    have hq2x : q ^ (2 * x) = X ^ 2 := by
      rw [two_mul, zpow_add₀ hq, sq]
    have hq2x1 : q ^ (2 * x + 1) = q * X ^ 2 := by
      rw [zpow_add_one₀ hq, hq2x, mul_comm]
    have hq2x2 : q ^ (2 * x + 2) = q ^ 2 * X ^ 2 := by
      rw [show 2 * x + 2 = (2 * x + 1) + 1 by ring, zpow_add_one₀ hq, hq2x1]
      ring
    have hplus :
        (1 - γ * δ * q ^ (x + 1)) *
          (TauCeti.qPochhammer (q ^ (-(x + 1))) q (r + 1) *
              TauCeti.qPochhammer (γ * δ * q ^ (x + 1 + 1)) q (r + 1) -
            TauCeti.qPochhammer (q ^ (-x)) q (r + 1) *
              TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q (r + 1)) =
        ψ * (1 - γ * δ * q * Q * X) * (-(q ^ (-((r + 1 : ℕ) : ℤ)) - 1)) * Q * X⁻¹ *
          (1 - γ * δ * q ^ (2 * x + 2)) := by
      have hp1 : TauCeti.qPochhammer (q ^ (-(x + 1))) q (r + 1) = (1 - q⁻¹ * X⁻¹) * ψ₁ := by
        dsimp only [ψ₁]
        rw [TauCeti.qPochhammer_succ',
          show q ^ (-(x + 1)) * q = q ^ (-x) by rw [← zpow_add_one₀ hq]; congr 1; ring,
          show q ^ (-(x + 1)) = q⁻¹ * X⁻¹ by
            rw [neg_add, zpow_add₀ hq, zpow_neg_one, hqnx, mul_comm]]
      have hp2 : (1 - γ * δ * q ^ (x + 1)) *
          TauCeti.qPochhammer (γ * δ * q ^ (x + 1 + 1)) q (r + 1) =
          ψ₂ * (1 - γ * δ * q * Q * X) * (1 - γ * δ * q ^ 2 * Q * X) := by
        dsimp only [ψ₂]
        rw [show γ * δ * q ^ (x + 1 + 1) = γ * δ * q ^ (x + 1) * q by
            rw [zpow_add_one₀ hq]; ring,
          ← TauCeti.qPochhammer_succ', TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
          pow_succ q r]
        rw [show γ * δ * q ^ (x + 1) * Q = γ * δ * q * Q * X by rw [hqx1]; ring,
          show γ * δ * q ^ (x + 1) * (Q * q) = γ * δ * q ^ 2 * Q * X by rw [hqx1]; ring]
      have hp3 : TauCeti.qPochhammer (q ^ (-x)) q (r + 1) = ψ₁ * (1 - Q * X⁻¹) := by
        dsimp only [ψ₁]
        rw [TauCeti.qPochhammer_succ, show q ^ (-x) * Q = Q * X⁻¹ by rw [hqnx]; ring]
      have hp4 : TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q (r + 1) =
          ψ₂ * (1 - γ * δ * q * Q * X) := by
        dsimp only [ψ₂]
        rw [TauCeti.qPochhammer_succ, show γ * δ * q ^ (x + 1) * Q = γ * δ * q * Q * X by
          rw [hqx1]; ring]
      calc
        (1 - γ * δ * q ^ (x + 1)) *
            (TauCeti.qPochhammer (q ^ (-(x + 1))) q (r + 1) *
                TauCeti.qPochhammer (γ * δ * q ^ (x + 1 + 1)) q (r + 1) -
              TauCeti.qPochhammer (q ^ (-x)) q (r + 1) *
                TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q (r + 1))
          = TauCeti.qPochhammer (q ^ (-(x + 1))) q (r + 1) *
              ((1 - γ * δ * q ^ (x + 1)) *
                TauCeti.qPochhammer (γ * δ * q ^ (x + 1 + 1)) q (r + 1)) -
            (1 - γ * δ * q ^ (x + 1)) * TauCeti.qPochhammer (q ^ (-x)) q (r + 1) *
              TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q (r + 1) := by ring
        _ = ψ * (1 - γ * δ * q * Q * X) *
              ((1 - q⁻¹ * X⁻¹) * (1 - γ * δ * q ^ 2 * Q * X) -
                (1 - γ * δ * q * X) * (1 - Q * X⁻¹)) := by
              rw [hp1, hp2, hp3, hp4, hqx1]; dsimp only [ψ]; ring
        _ = ψ * (1 - γ * δ * q * Q * X) * (-(q ^ (-((r + 1 : ℕ) : ℤ)) - 1)) * Q * X⁻¹ *
              (1 - γ * δ * q ^ (2 * x + 2)) := by
              rw [hq2x2, zpow_neg, zpow_natCast, pow_succ q r]
              dsimp only [Q]
              field_simp [hq, hQ, hX]
              ring
    have hminus :
        (1 - q ^ x) *
          (TauCeti.qPochhammer (q ^ (-(x - 1))) q (r + 1) *
              TauCeti.qPochhammer (γ * δ * q ^ (x - 1 + 1)) q (r + 1) -
            TauCeti.qPochhammer (q ^ (-x)) q (r + 1) *
              TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q (r + 1)) =
        ψ * (1 - Q * X⁻¹) * (-(q ^ (-((r + 1 : ℕ) : ℤ)) - 1)) * q * Q *
          (1 - γ * δ * q ^ (2 * x)) := by
      have h1qx : 1 - q ^ x = -X * (1 - q ^ (-x)) := by
        rw [hqnx]; field_simp [hX]; ring
      have hm1 : (1 - q ^ (-x)) * TauCeti.qPochhammer (q ^ (-(x - 1))) q (r + 1) =
          ψ₁ * (1 - Q * X⁻¹) * (1 - q * Q * X⁻¹) := by
        dsimp only [ψ₁]
        rw [show q ^ (-(x - 1)) = q ^ (-x) * q by
            rw [← zpow_add_one₀ hq]; congr 1; ring,
          ← TauCeti.qPochhammer_succ', TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
          pow_succ q r]
        rw [show q ^ (-x) * Q = Q * X⁻¹ by rw [hqnx]; ring,
          show q ^ (-x) * (Q * q) = q * Q * X⁻¹ by rw [hqnx]; ring]
      have hm2 : TauCeti.qPochhammer (γ * δ * q ^ (x - 1 + 1)) q (r + 1) =
          (1 - γ * δ * X) * ψ₂ := by
        dsimp only [ψ₂]
        rw [sub_add_cancel, TauCeti.qPochhammer_succ',
          show γ * δ * X * q = γ * δ * q ^ (x + 1) by rw [hqx1]; ring]
      have hp3 : TauCeti.qPochhammer (q ^ (-x)) q (r + 1) = ψ₁ * (1 - Q * X⁻¹) := by
        dsimp only [ψ₁]
        rw [TauCeti.qPochhammer_succ, show q ^ (-x) * Q = Q * X⁻¹ by rw [hqnx]; ring]
      have hp4 : TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q (r + 1) =
          ψ₂ * (1 - γ * δ * q * Q * X) := by
        dsimp only [ψ₂]
        rw [TauCeti.qPochhammer_succ, show γ * δ * q ^ (x + 1) * Q = γ * δ * q * Q * X by
          rw [hqx1]; ring]
      calc
        (1 - q ^ x) *
            (TauCeti.qPochhammer (q ^ (-(x - 1))) q (r + 1) *
                TauCeti.qPochhammer (γ * δ * q ^ (x - 1 + 1)) q (r + 1) -
              TauCeti.qPochhammer (q ^ (-x)) q (r + 1) *
                TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q (r + 1))
          = -X * (((1 - q ^ (-x)) * TauCeti.qPochhammer (q ^ (-(x - 1))) q (r + 1)) *
                TauCeti.qPochhammer (γ * δ * q ^ (x - 1 + 1)) q (r + 1) -
              (1 - q ^ (-x)) * TauCeti.qPochhammer (q ^ (-x)) q (r + 1) *
                TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q (r + 1)) := by
              rw [h1qx]; ring
        _ = -X * (ψ * (1 - Q * X⁻¹) *
              ((1 - q * Q * X⁻¹) * (1 - γ * δ * X) -
                (1 - X⁻¹) * (1 - γ * δ * q * Q * X))) := by
              rw [hm1, hm2, hp3, hp4, hqnx]; dsimp only [ψ]; ring
        _ = ψ * (1 - Q * X⁻¹) * (-(q ^ (-((r + 1 : ℕ) : ℤ)) - 1)) * q * Q *
              (1 - γ * δ * q ^ (2 * x)) := by
              rw [hq2x, zpow_neg, zpow_natCast, pow_succ q r]
              dsimp only [Q]
              field_simp [hq, hQ, hX]
              ring
    have hB_eq : qRacahB α β γ δ q x *
        (TauCeti.qPochhammer (q ^ (-(x + 1))) q (r + 1) *
            TauCeti.qPochhammer (γ * δ * q ^ (x + 1 + 1)) q (r + 1) -
          TauCeti.qPochhammer (q ^ (-x)) q (r + 1) *
            TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q (r + 1)) =
        ψ * (q ^ (-((r + 1 : ℕ) : ℤ)) - 1) *
          (-(1 - α * q * X) * (1 - β * δ * q * X) * (1 - γ * q * X) *
            (1 - γ * δ * q * Q * X) * Q * X⁻¹ / (1 - γ * δ * q ^ (2 * x + 1))) := by
      have hsplit : ((1 - α * q ^ (x + 1)) * (1 - β * δ * q ^ (x + 1)) *
            (1 - γ * q ^ (x + 1)) * (1 - γ * δ * q ^ (x + 1))) /
            ((1 - γ * δ * q ^ (2 * x + 1)) * (1 - γ * δ * q ^ (2 * x + 2))) *
          (TauCeti.qPochhammer (q ^ (-(x + 1))) q (r + 1) *
              TauCeti.qPochhammer (γ * δ * q ^ (x + 1 + 1)) q (r + 1) -
            TauCeti.qPochhammer (q ^ (-x)) q (r + 1) *
              TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q (r + 1)) =
          ((1 - α * q ^ (x + 1)) * (1 - β * δ * q ^ (x + 1)) * (1 - γ * q ^ (x + 1))) /
            ((1 - γ * δ * q ^ (2 * x + 1)) * (1 - γ * δ * q ^ (2 * x + 2))) *
          ((1 - γ * δ * q ^ (x + 1)) *
            (TauCeti.qPochhammer (q ^ (-(x + 1))) q (r + 1) *
                TauCeti.qPochhammer (γ * δ * q ^ (x + 1 + 1)) q (r + 1) -
              TauCeti.qPochhammer (q ^ (-x)) q (r + 1) *
                TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q (r + 1))) := by ring
      rw [qRacahB_def, hsplit, hplus, hqx1, div_mul_eq_mul_div, ← mul_div_assoc,
        div_eq_div_iff (mul_ne_zero hd1 hd2) hd1]
      ring
    have hD_eq : qRacahD α β γ δ q x *
        (TauCeti.qPochhammer (q ^ (-(x - 1))) q (r + 1) *
            TauCeti.qPochhammer (γ * δ * q ^ (x - 1 + 1)) q (r + 1) -
          TauCeti.qPochhammer (q ^ (-x)) q (r + 1) *
            TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q (r + 1)) =
        ψ * (q ^ (-((r + 1 : ℕ) : ℤ)) - 1) *
          (-q ^ 2 * Q * (1 - δ * X) * (β - γ * X) * (α - γ * δ * X) * (1 - Q * X⁻¹) /
            (1 - γ * δ * q ^ (2 * x + 1))) := by
      have hsplit : (q * (1 - X) * (1 - δ * X) * (β - γ * X) *
            (α - γ * δ * X)) /
            ((1 - γ * δ * q ^ (2 * x)) * (1 - γ * δ * q ^ (2 * x + 1))) *
          (TauCeti.qPochhammer (q ^ (-(x - 1))) q (r + 1) *
              TauCeti.qPochhammer (γ * δ * q ^ (x - 1 + 1)) q (r + 1) -
            TauCeti.qPochhammer (q ^ (-x)) q (r + 1) *
              TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q (r + 1)) =
          (q * (1 - δ * X) * (β - γ * X) * (α - γ * δ * X)) /
            ((1 - γ * δ * q ^ (2 * x)) * (1 - γ * δ * q ^ (2 * x + 1))) *
          ((1 - q ^ x) *
            (TauCeti.qPochhammer (q ^ (-(x - 1))) q (r + 1) *
                TauCeti.qPochhammer (γ * δ * q ^ (x - 1 + 1)) q (r + 1) -
              TauCeti.qPochhammer (q ^ (-x)) q (r + 1) *
                TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q (r + 1))) := by
        change _ = (q * (1 - δ * X) * (β - γ * X) * (α - γ * δ * X)) /
            ((1 - γ * δ * q ^ (2 * x)) * (1 - γ * δ * q ^ (2 * x + 1))) *
          ((1 - X) * _)
        ring
      rw [qRacahD_def]
      change (q * (1 - X) * (1 - δ * X) * (β - γ * X) * (α - γ * δ * X)) /
          ((1 - γ * δ * q ^ (2 * x)) * (1 - γ * δ * q ^ (2 * x + 1))) * _ = _
      rw [hsplit, hminus, div_mul_eq_mul_div, ← mul_div_assoc,
        div_eq_div_iff (mul_ne_zero hd0 hd1) hd1]
      ring
    have hrhs :
        qRacahEigenvalue α β q (r + 1) *
            (TauCeti.qPochhammer (q ^ (-x)) q (r + 1) *
              TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q (r + 1)) -
          (q ^ (-((r + 1 : ℕ) : ℤ)) - 1) * (1 - α * q ^ (r + 1)) *
            (1 - β * δ * q ^ (r + 1)) * (1 - γ * q ^ (r + 1)) * ψ =
        ψ * (q ^ (-((r + 1 : ℕ) : ℤ)) - 1) *
          ((1 - α * β * q ^ 2 * Q) * (1 - Q * X⁻¹) * (1 - γ * δ * q * Q * X) -
            (1 - α * q * Q) * (1 - β * δ * q * Q) * (1 - γ * q * Q)) := by
      have hp3 : TauCeti.qPochhammer (q ^ (-x)) q (r + 1) = ψ₁ * (1 - Q * X⁻¹) := by
        dsimp only [ψ₁]
        rw [TauCeti.qPochhammer_succ, show q ^ (-x) * Q = Q * X⁻¹ by rw [hqnx]; ring]
      have hp4 : TauCeti.qPochhammer (γ * δ * q ^ (x + 1)) q (r + 1) =
          ψ₂ * (1 - γ * δ * q * Q * X) := by
        dsimp only [ψ₂]
        rw [TauCeti.qPochhammer_succ, show γ * δ * q ^ (x + 1) * Q = γ * δ * q * Q * X by
          rw [hqx1]; ring]
      rw [qRacahEigenvalue_def, hp3, hp4,
        show q ^ (r + 1 + 1) = q ^ 2 * Q by dsimp only [Q]; ring,
        show q ^ (r + 1) = q * Q by dsimp only [Q]; ring]
      dsimp only [ψ]
      ring
    rw [hB_eq, hD_eq, hrhs, ← mul_add]
    congr 1
    rw [← add_div, div_eq_iff hd1, hq2x1]
    field_simp [hX]
    ring

/-- **Second-order $q$-Racah difference equation** (KLS Eq. (14.2.6)):
for `q ≠ 0`, nonzero denominators in `qRacahPoly`, and nondegenerate lattice denominators at `x`,
`B(x)(R_m(μ(x+1)) - R_m(μ(x))) + D(x)(R_m(μ(x-1)) - R_m(μ(x))) = λ_m R_m(μ(x))`. -/
theorem secondOrderDiffOp_qRacahPoly {K : Type*} [Field K] (α β γ δ : K) {q : K}
    (hq : q ≠ 0) (m : ℕ)
    (hqq : ∀ k ≤ m, TauCeti.qPochhammer q q k ≠ 0)
    (haq : ∀ k ≤ m, TauCeti.qPochhammer (α * q) q k ≠ 0)
    (hbdq : ∀ k ≤ m, TauCeti.qPochhammer (β * δ * q) q k ≠ 0)
    (hgq : ∀ k ≤ m, TauCeti.qPochhammer (γ * q) q k ≠ 0)
    (x : ℤ)
    (hd0 : 1 - γ * δ * q ^ (2 * x) ≠ 0)
    (hd1 : 1 - γ * δ * q ^ (2 * x + 1) ≠ 0)
    (hd2 : 1 - γ * δ * q ^ (2 * x + 2) ≠ 0) :
    Hypergeometric.secondOrderDiffOp (qRacahB α β γ δ q) (qRacahD α β γ δ q)
        (fun y ↦ (qRacahPoly α β γ δ q m).eval (qRacahNode γ δ q y)) x =
      qRacahEigenvalue α β q m * (qRacahPoly α β γ δ q m).eval (qRacahNode γ δ q x) := by
  let ψ : ℕ → ℤ → K := fun k y ↦ (qRacahMonomial γ δ q k).eval (qRacahNode γ δ q y)
  let eig : ℕ → K := fun k ↦ qRacahEigenvalue α β q k
  let sub : ℕ → K := fun k ↦
    -((q ^ (-(k : ℤ)) - 1) * (1 - α * q ^ k) * (1 - β * δ * q ^ k) * (1 - γ * q ^ k))
  let coeff : ℕ → K := fun k ↦
    (TauCeti.qPochhammer (q ^ (-(m : ℤ))) q k *
        TauCeti.qPochhammer (α * β * q ^ (m + 1)) q k * q ^ k) /
      (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (α * q) q k *
        TauCeti.qPochhammer (β * δ * q) q k * TauCeti.qPochhammer (γ * q) q k)
  have hrec : ∀ k < m, (eig k - eig m) * coeff k + coeff (k + 1) * sub (k + 1) = 0 := by
    intro k hkm
    have hqq1 : TauCeti.qPochhammer q q (k + 1) ≠ 0 := hqq (k + 1) hkm
    have haq1 : TauCeti.qPochhammer (α * q) q (k + 1) ≠ 0 := haq (k + 1) hkm
    have hbdq1 : TauCeti.qPochhammer (β * δ * q) q (k + 1) ≠ 0 := hbdq (k + 1) hkm
    have hgq1 : TauCeti.qPochhammer (γ * q) q (k + 1) ≠ 0 := hgq (k + 1) hkm
    have hqq0 : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_ne_zero_of_le (Nat.le_succ k) hqq1
    have haq0 : TauCeti.qPochhammer (α * q) q k ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.le_succ k) haq1
    have hbdq0 : TauCeti.qPochhammer (β * δ * q) q k ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.le_succ k) hbdq1
    have hgq0 : TauCeti.qPochhammer (γ * q) q k ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.le_succ k) hgq1
    have h1qk : 1 - q ^ (k + 1) ≠ 0 := by
      have h' := hqq1; rw [TauCeti.qPochhammer_succ, ← pow_succ'] at h'
      exact right_ne_zero_of_mul h'
    have h1aq : 1 - α * q ^ (k + 1) ≠ 0 := by
      have h' := haq1
      rw [TauCeti.qPochhammer_succ, show α * q * q ^ k = α * q ^ (k + 1) by
        rw [pow_succ']; ring] at h'
      exact right_ne_zero_of_mul h'
    have h1bdq : 1 - β * δ * q ^ (k + 1) ≠ 0 := by
      have h' := hbdq1
      rw [TauCeti.qPochhammer_succ, show β * δ * q * q ^ k = β * δ * q ^ (k + 1) by
        rw [pow_succ']; ring] at h'
      exact right_ne_zero_of_mul h'
    have h1gq : 1 - γ * q ^ (k + 1) ≠ 0 := by
      have h' := hgq1
      rw [TauCeti.qPochhammer_succ, show γ * q * q ^ k = γ * q ^ (k + 1) by
        rw [pow_succ']; ring] at h'
      exact right_ne_zero_of_mul h'
    dsimp only [coeff, eig, sub]
    rw [qRacahEigenvalue_def, qRacahEigenvalue_def,
      TauCeti.qPochhammer_succ (q ^ (-(m : ℤ))) q k,
      TauCeti.qPochhammer_succ (α * β * q ^ (m + 1)) q k,
      TauCeti.qPochhammer_succ q q k, ← pow_succ' q k,
      TauCeti.qPochhammer_succ (α * q) q k,
      TauCeti.qPochhammer_succ (β * δ * q) q k,
      TauCeti.qPochhammer_succ (γ * q) q k,
      show α * q * q ^ k = α * q ^ (k + 1) by rw [pow_succ']; ring,
      show β * δ * q * q ^ k = β * δ * q ^ (k + 1) by rw [pow_succ']; ring,
      show γ * q * q ^ k = γ * q ^ (k + 1) by rw [pow_succ']; ring]
    set N0 := TauCeti.qPochhammer (q ^ (-(m : ℤ))) q k *
      TauCeti.qPochhammer (α * β * q ^ (m + 1)) q k * q ^ k
    set D0 := TauCeti.qPochhammer q q k * TauCeti.qPochhammer (α * q) q k *
      TauCeti.qPochhammer (β * δ * q) q k * TauCeti.qPochhammer (γ * q) q k
    have hD0 : D0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hqq0 haq0) hbdq0) hgq0
    have hnum1 :
        TauCeti.qPochhammer (q ^ (-(m : ℤ))) q k * (1 - q ^ (-(m : ℤ)) * q ^ k) *
          (TauCeti.qPochhammer (α * β * q ^ (m + 1)) q k *
            (1 - α * β * q ^ (m + 1) * q ^ k)) * q ^ (k + 1) =
        N0 * q * (1 - q ^ (-(m : ℤ)) * q ^ k) * (1 - α * β * q ^ (m + 1) * q ^ k) := by
      dsimp only [N0]; rw [pow_succ q k]; ring
    have hden1 :
        TauCeti.qPochhammer q q k * (1 - q ^ (k + 1)) *
          (TauCeti.qPochhammer (α * q) q k * (1 - α * q ^ (k + 1))) *
          (TauCeti.qPochhammer (β * δ * q) q k * (1 - β * δ * q ^ (k + 1))) *
          (TauCeti.qPochhammer (γ * q) q k * (1 - γ * q ^ (k + 1))) =
        D0 * (1 - q ^ (k + 1)) * (1 - α * q ^ (k + 1)) *
          (1 - β * δ * q ^ (k + 1)) * (1 - γ * q ^ (k + 1)) := by
      dsimp only [D0]; ring
    have hq_rel :
        q ^ (-((k + 1 : ℕ) : ℤ)) - 1 = (1 - q ^ (k + 1)) * q ^ (-((k + 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      field_simp [pow_ne_zero (k + 1) hq]
    have heig_rel :
        -(1 - q ^ (-(m : ℤ)) * q ^ k) * (1 - α * β * q ^ (m + 1) * q ^ k) *
            q * q ^ (-((k + 1 : ℕ) : ℤ)) =
          (q ^ (-(m : ℤ)) - 1) * (1 - α * β * q ^ (m + 1)) -
            (q ^ (-(k : ℤ)) - 1) * (1 - α * β * q ^ (k + 1)) := by
      rw [show q ^ (-((k + 1 : ℕ) : ℤ)) = q⁻¹ * (q ^ k)⁻¹ by
          rw [zpow_neg, zpow_natCast, pow_succ, mul_inv, mul_comm],
        zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, pow_succ q k]
      field_simp [hq, pow_ne_zero m hq, pow_ne_zero k hq]
      ring
    rw [hnum1, hden1, hq_rel]
    set f1 := 1 - q ^ (k + 1)
    set f2 := 1 - α * q ^ (k + 1)
    set f3 := 1 - β * δ * q ^ (k + 1)
    set f4 := 1 - γ * q ^ (k + 1)
    have hcancel :
        N0 * q * (1 - q ^ (-(m : ℤ)) * q ^ k) * (1 - α * β * q ^ (m + 1) * q ^ k) /
            (D0 * f1 * f2 * f3 * f4) *
          -(f1 * q ^ (-((k + 1 : ℕ) : ℤ)) * f2 * f3 * f4) =
        (N0 / D0) * (-(1 - q ^ (-(m : ℤ)) * q ^ k) * (1 - α * β * q ^ (m + 1) * q ^ k) *
          q * q ^ (-((k + 1 : ℕ) : ℤ))) := by
      field_simp [hD0, h1qk, h1aq, h1bdq, h1gq]
    rw [hcancel, heig_rel]
    ring
  let Lx : (ℤ → K) → K := fun f ↦
    Hypergeometric.secondOrderDiffOp (qRacahB α β γ δ q) (qRacahD α β γ δ q) f x
  have hfun : (fun y ↦ (qRacahPoly α β γ δ q m).eval (qRacahNode γ δ q y)) =
      ∑ k ∈ range (m + 1), coeff k • ψ k := by
    ext y
    simp [qRacahPoly_def, ψ, coeff, Finset.sum_apply, eval_finsetSum]
  have hLx_sum : Lx (∑ k ∈ range (m + 1), coeff k • ψ k) =
      ∑ k ∈ range (m + 1), coeff k * Lx (ψ k) := by
    simp only [Lx, Hypergeometric.secondOrderDiffOp_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← sum_sub_distrib, mul_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ by ring
  let T : ℕ → K := fun k ↦ if k = 0 then 0 else if k ≤ m then coeff k * sub k * ψ (k - 1) x else 0
  have htel : ∀ k ∈ range (m + 1),
      coeff k * Lx (ψ k) - eig m * (coeff k * ψ k x) = T k - T (k + 1) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    cases k with
    | zero =>
      have h0 : Lx (ψ 0) = eig 0 * ψ 0 x := by
        dsimp only [Lx]
        rw [secondOrderDiffOp_qRacahMonomial α β γ δ hq 0 x hd0 hd1 hd2]
        simp [eig, qRacahEigenvalue_def]
      rw [h0]
      by_cases hm0 : m = 0
      · subst hm0; simp [T]; ring
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hr0 := hrec 0 hm1
        simp only [T, zero_add, one_ne_zero, ↓reduceIte, hm1, Nat.sub_self, zero_sub]
        linear_combination (ψ 0 x) * hr0
    | succ r =>
      have hk_eq : Lx (ψ (r + 1)) = eig (r + 1) * ψ (r + 1) x + sub (r + 1) * ψ r x := by
        dsimp only [Lx]
        rw [secondOrderDiffOp_qRacahMonomial α β γ δ hq (r + 1) x hd0 hd1 hd2,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero r), Nat.add_sub_cancel]
        dsimp only [eig, sub, ψ]; ring
      rw [hk_eq]
      by_cases hlt : r + 1 < m
      · have hle2 : r + 1 + 1 ≤ m := hlt
        have hr := hrec (r + 1) hlt
        simp only [T, Nat.succ_ne_zero, ↓reduceIte, hkm, hle2, Nat.add_sub_cancel]
        linear_combination (ψ (r + 1) x) * hr
      · have heq : r + 1 = m := by omega
        subst heq
        have hnle : ¬ (r + 1 + 1 ≤ r + 1) := by omega
        simp only [T, Nat.succ_ne_zero, ↓reduceIte, le_rfl, hnle, Nat.add_sub_cancel]
        ring
  have hdiff0 : ∑ k ∈ range (m + 1), (coeff k * Lx (ψ k) - eig m * (coeff k * ψ k x)) = 0 := by
    rw [sum_congr rfl htel, Finset.sum_range_sub' T (m + 1)]
    have hnle : ¬ (m + 1 ≤ m) := by omega
    simp [T, hnle]
  rw [sum_sub_distrib, ← mul_sum, sub_eq_zero] at hdiff0
  change Lx (fun y ↦ (qRacahPoly α β γ δ q m).eval (qRacahNode γ δ q y)) = _
  rw [hfun, hLx_sum, hdiff0]
  have hval_sum : (qRacahPoly α β γ δ q m).eval (qRacahNode γ δ q x) =
      ∑ k ∈ range (m + 1), coeff k * ψ k x := by
    have h := congrFun hfun x
    simpa [Finset.sum_apply] using h
  rw [hval_sum]

/-! ### 4. $q$-Hahn Polynomials and Askey-Scheme Degeneration Limits -/

/-- The $k$-th $q$-Hahn generalized-power monomial $\prod_{j=0}^{k-1} (1 - q^j X) \in R[X]$,
which evaluates at $u$ to $(u; q)_k$. -/
noncomputable def qHahnMonomial {R : Type*} [CommRing R] (q : R) (k : ℕ) : R[X] :=
  ∏ j ∈ range k, (1 - C (q ^ j) * X)

/-- Definitional expansion of `Polynomial.qHahnMonomial`. -/
theorem qHahnMonomial_def {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    qHahnMonomial q k = ∏ j ∈ range k, (1 - C (q ^ j) * X) := by
  rfl

/-- The $m$-th $q$-Hahn polynomial $Q_m(X; \alpha, \beta, N \mid q) \in K[X]$
(Koekoek, Lesky, and Swarttouw 2010, Eq. (14.6.1)). -/
noncomputable def qHahnPoly {K : Type*} [Field K] (α β : K) (N : ℕ) (q : K) (m : ℕ) : K[X] :=
  ∑ k ∈ range (m + 1),
    C ((TauCeti.qPochhammer (q ^ (-(m : ℤ))) q k *
        TauCeti.qPochhammer (α * β * q ^ (m + 1)) q k * q ^ k) /
      (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (α * q) q k *
        TauCeti.qPochhammer (q ^ (-(N : ℤ))) q k)) *
    qHahnMonomial q k

/-- Definitional expansion of `Polynomial.qHahnPoly`. -/
theorem qHahnPoly_def {K : Type*} [Field K] (α β : K) (N : ℕ) (q : K) (m : ℕ) :
    qHahnPoly α β N q m =
      ∑ k ∈ range (m + 1),
        C ((TauCeti.qPochhammer (q ^ (-(m : ℤ))) q k *
            TauCeti.qPochhammer (α * β * q ^ (m + 1)) q k * q ^ k) /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (α * q) q k *
            TauCeti.qPochhammer (q ^ (-(N : ℤ))) q k)) *
        qHahnMonomial q k := by
  rfl

/-- Degree-`0` $q$-Hahn polynomial `qHahnPoly α β N q 0 = 1`. -/
@[simp, grind =]
theorem qHahnPoly_zero {K : Type*} [Field K] (α β : K) (N : ℕ) (q : K) :
    qHahnPoly α β N q 0 = 1 := by
  simp [qHahnPoly_def, qHahnMonomial_def]

/-- Degree bound `(qHahnPoly α β N q m).degree ≤ m`. -/
theorem degree_qHahnPoly_le {K : Type*} [Field K] (α β : K) (N : ℕ) (q : K) (m : ℕ) :
    (qHahnPoly α β N q m).degree ≤ (m : WithBot ℕ) := by
  rw [qHahnPoly_def]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hmon : (qHahnMonomial q k).degree ≤ (k : WithBot ℕ) := by
    rw [qHahnMonomial_def]
    refine (degree_prod_le _ _).trans ?_
    have hsum : ∑ j ∈ range k, (1 - C (q ^ j) * X).degree ≤ ∑ _j ∈ range k, (1 : WithBot ℕ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      refine (degree_sub_le _ _).trans (max_le (degree_one_le.trans (by decide)) ?_)
      exact (degree_C_mul_X_le _).trans le_rfl
    exact hsum.trans (by simp)
  exact (degree_mul_le _ _).trans
    ((add_le_add degree_C_le hmon).trans (by simpa using WithBot.coe_le_coe.mpr hkm))

/-- Evaluation of `qHahnPoly` at an arbitrary argument `u : K` as a terminating ${}_3\phi_2$ sum. -/
@[simp, grind =]
theorem eval_qHahnPoly_laurent {K : Type*} [Field K] (α β : K) (N : ℕ) (q : K) (m : ℕ) (u : K) :
    (qHahnPoly α β N q m).eval u =
      Hypergeometric.terminating3Phi2 m (α * β * q ^ (m + 1)) u
        (α * q) (q ^ (-(N : ℤ))) q q := by
  rw [qHahnPoly_def, Hypergeometric.terminating3Phi2_eq_sum_range, eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hmon : (qHahnMonomial q k).eval u = TauCeti.qPochhammer u q k := by
    rw [qHahnMonomial_def, eval_prod, TauCeti.qPochhammer_def]
    refine prod_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  rw [eval_mul, eval_C, hmon, div_mul_eq_mul_div]
  congr 1
  ring

/-- Evaluation of `qHahnPoly` at the $q$-linear node `q ^ (-x)` (KLS Eq. (14.6.1)). -/
theorem eval_qHahnPoly_pow {K : Type*} [Field K] (α β : K) (N : ℕ) (q : K) (m : ℕ) (x : ℤ) :
    (qHahnPoly α β N q m).eval (q ^ (-x)) =
      Hypergeometric.terminating3Phi2 m (α * β * q ^ (m + 1)) (q ^ (-x))
        (α * q) (q ^ (-(N : ℤ))) q q :=
  eval_qHahnPoly_laurent α β N q m (q ^ (-x))

/-- Degeneration of $q$-Racah lattice evaluations to $q$-Hahn lattice evaluations as $\delta \to 0$
with $\gamma = q^{-N-1}$ (KLS §14.2 $\to$ §14.6). -/
theorem tendsto_qRacahPoly_eval_qHahnPoly {ι : Type*} {K : Type*} [NontriviallyNormedField K]
    (l : Filter ι) (α β : K) (N : ℕ) {q : K} (hq : q ≠ 0) (m : ℕ) (x : ℤ)
    (δ : ι → K) (hδ : Filter.Tendsto δ l (nhds 0))
    (hqq : ∀ k ≤ m, TauCeti.qPochhammer q q k ≠ 0)
    (haq : ∀ k ≤ m, TauCeti.qPochhammer (α * q) q k ≠ 0)
    (hqN : ∀ k ≤ m, TauCeti.qPochhammer (q ^ (-(N : ℤ))) q k ≠ 0) :
    Filter.Tendsto
      (fun i ↦ (qRacahPoly α β (q ^ (-(N : ℤ) - 1)) (δ i) q m).eval
        (qRacahNode (q ^ (-(N : ℤ) - 1)) (δ i) q x))
      l (nhds ((qHahnPoly α β N q m).eval (q ^ (-x)))) := by
  simp_rw [eval_qRacahPoly_node α β _ _ hq m x, eval_qHahnPoly_pow]
  have hγq : q ^ (-(N : ℤ) - 1) * q = q ^ (-(N : ℤ)) := by
    rw [← zpow_add_one₀ hq]; congr 1; ring
  simp_rw [hγq]
  have hu3 : Filter.Tendsto (fun i ↦ q ^ (-(N : ℤ) - 1) * δ i * q ^ (x + 1)) l (nhds 0) := by
    simpa using (hδ.const_mul (q ^ (-(N : ℤ) - 1))).mul_const (q ^ (x + 1))
  have hl2 : Filter.Tendsto (fun i ↦ β * δ i * q) l (nhds 0) := by
    simpa using (hδ.const_mul β).mul_const q
  exact Hypergeometric.tendsto_terminating4Phi3_terminating3Phi2 m
    tendsto_const_nhds tendsto_const_nhds hu3 hl2 hqq haq hqN

/-- Classical $q \to 1^-$ limit from `qRacahPoly` evaluated at `qRacahNode` to
`Hypergeometric.racahPolynomial` evaluated at the quadratic lattice node `x * (x + γ + δ + 1)`
(KLS §14.2 $\to$ §9.2). -/
theorem tendsto_qRacahPoly_eval_racahPolynomial (m : ℕ) (α β γ δ : ℂ) (x : ℤ)
    (hden : ∀ k ≤ m, (ascPochhammer ℂ k).eval (α + 1) ≠ 0 ∧
      (ascPochhammer ℂ k).eval (β + δ + 1) ≠ 0 ∧ (ascPochhammer ℂ k).eval (γ + 1) ≠ 0) :
    Filter.Tendsto
      (fun q : ℝ ↦
        (qRacahPoly ((q : ℂ) ^ α) ((q : ℂ) ^ β) ((q : ℂ) ^ γ) ((q : ℂ) ^ δ) (q : ℂ) m).eval
          (qRacahNode ((q : ℂ) ^ γ) ((q : ℂ) ^ δ) (q : ℂ) x))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds ((Hypergeometric.racahPolynomial m α β γ δ).eval
        ((x : ℂ) * ((x : ℂ) + γ + δ + 1)))) := by
  rw [Hypergeometric.racahPolynomial_eval_lattice]
  have hlim := Hypergeometric.tendsto_terminating4Phi3_terminating4F3One m
    ((m : ℂ) + α + β + 1) (-(x : ℂ)) ((x : ℂ) + γ + δ + 1) (α + 1) (β + δ + 1) (γ + 1) hden
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with q _ hq0
  have hq_nz : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq0)
  rw [eval_qRacahPoly_node _ _ _ _ hq_nz m x]
  have hp1 : (q : ℂ) ^ ((m : ℂ) + α + β + 1) =
      (q : ℂ) ^ α * (q : ℂ) ^ β * (q : ℂ) ^ (m + 1) := by
    rw [show (m : ℂ) + α + β + 1 = α + β + ((m + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ hq_nz, Complex.cpow_add _ _ hq_nz, Complex.cpow_natCast]
  have hp2 : (q : ℂ) ^ (-(x : ℂ)) = (q : ℂ) ^ (-x) := by
    rw [show -(x : ℂ) = ((-x : ℤ) : ℂ) by push_cast; rfl, Complex.cpow_intCast]
  have hp3 : (q : ℂ) ^ ((x : ℂ) + γ + δ + 1) =
      (q : ℂ) ^ γ * (q : ℂ) ^ δ * (q : ℂ) ^ (x + 1) := by
    rw [show (x : ℂ) + γ + δ + 1 = γ + δ + ((x + 1 : ℤ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ hq_nz, Complex.cpow_add _ _ hq_nz, Complex.cpow_intCast]
  have hp4 : (q : ℂ) ^ (α + 1) = (q : ℂ) ^ α * (q : ℂ) := by
    rw [Complex.cpow_add _ _ hq_nz, Complex.cpow_one]
  have hp5 : (q : ℂ) ^ (β + δ + 1) = (q : ℂ) ^ β * (q : ℂ) ^ δ * (q : ℂ) := by
    rw [Complex.cpow_add _ _ hq_nz, Complex.cpow_add _ _ hq_nz, Complex.cpow_one]
  have hp6 : (q : ℂ) ^ (γ + 1) = (q : ℂ) ^ γ * (q : ℂ) := by
    rw [Complex.cpow_add _ _ hq_nz, Complex.cpow_one]
  rw [hp1, hp2, hp3, hp4, hp5, hp6]

end Polynomial
