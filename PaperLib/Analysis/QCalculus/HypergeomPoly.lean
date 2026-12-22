module

public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.RingTheory.HabiroRing.QFallingFactorial

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Polynomial $q$-Derivatives and Terminating Basic Hypergeometric Polynomials

Algebraic theory in $K[X]$ (over an arbitrary field `K`, with commutative-semiring generality for
scaling composition and evaluation bridges over normed and nontrivially normed fields `𝕜`) of:

1. **Extension lemmas for the canonical polynomial Jackson $q$-derivative `QAnalogue.polyQDeriv`**:
   identifying `QAnalogue.polyQScale q p` with `p.comp (C q * X)`, establishing the scaling
   composition rule $D_q(p(c X)) = c \, (D_q p)(c X)$, field quotient coefficient, exact degree
   and leading-coefficient formulas, and pointwise agreement with the analytic Jackson operator
   `QCalculus.qDeriv` over nontrivially normed fields `𝕜`.
2. **Terminating basic hypergeometric polynomials `qHypergeomPoly`**: the polynomial
   ${}_{r + 1}\phi_s(q^{-n}, a_1, \dots, a_r; b_1, \dots, b_s; q, X) \in K[X]$ over any field `K`
   and its specializations `phi10Poly`, `phi11Poly`, `phi20Poly`, and `phi21Poly`, together with
   explicit coefficient formulas, degree and leading-coefficient results, the $q$-binomial
   factorization ${}_1\phi_0(q^{-n}; -; q, X) = \prod_{j = 1}^n (1 - q^{-j} X)$, and evaluation
   bridges to `QCalculus.basicHypergeom`, `QCalculus.phi11`, and `QCalculus.phi21` over normed
   fields `𝕜`.
3. **$q$-derivative shift formula**: the parameter-shifting identity for
   `QAnalogue.polyQDeriv q (qHypergeomPoly (n + 1) a b q)` and its specialization
   `polyQDeriv_phi21Poly`.
4. **Koekoek--Lesky--Swarttouw reciprocal polynomial identities**: polynomial reflection
   (`Polynomial.reflect n`) and nonzero-point evaluation identities linking
   ${}_1\phi_1 \leftrightarrow {}_2\phi_1$, ${}_2\phi_1 \leftrightarrow {}_2\phi_1$, and
   ${}_2\phi_0 \leftrightarrow {}_2\phi_1$ (with exact prefactor $q^{-n^2}$).
5. **Non-vacuity and sharpness witnesses**: concrete evaluations of `QAnalogue.polyQDeriv`,
   `phi10Poly`, `phi20Poly`, and `phi21Poly`, including an $n = 2$, $q = 1 / 2$, $a = 3$, $x = 1$
   witness confirming `eval_phi20Poly_eq_phi21Poly` and proving that replacing $q^{n^2}$ by $q^n$
   fails.

## Main declarations

* `QCalculus.polyQScale_eq_comp`, `QCalculus.polyQDeriv_comp_C_mul_X`,
  `QCalculus.coeff_polyQDeriv_eq_div`, `QCalculus.natDegree_polyQDeriv`,
  `QCalculus.leadingCoeff_polyQDeriv`, `QCalculus.eval_polyQDeriv_eq_qDeriv`.
* `QCalculus.qHypergeomPolyCoeff`, `QCalculus.qHypergeomPoly`, `QCalculus.phi10Poly`,
  `QCalculus.phi11Poly`, `QCalculus.phi20Poly`, `QCalculus.phi21Poly`,
  `QCalculus.phi10Poly_eq_prod`, `QCalculus.eval_qHypergeomPoly_eq_basicHypergeom`,
  `QCalculus.eval_phi11Poly_eq_phi11`, `QCalculus.eval_phi21Poly_eq_phi21`.
* `QCalculus.polyQDeriv_qHypergeomPoly`, `QCalculus.polyQDeriv_phi21Poly`.
* `QCalculus.phi11Poly_reflect_eq_phi21Poly`, `QCalculus.eval_phi11Poly_eq_phi21Poly`,
  `QCalculus.phi21Poly_reflect_eq_phi21Poly`, `QCalculus.eval_phi21Poly_eq_phi21Poly`,
  `QCalculus.phi20Poly_reflect_eq_phi21Poly`, `QCalculus.eval_phi20Poly_eq_phi21Poly`.
* `QCalculus.polyQDeriv_witness_pos`, `QCalculus.eval_phi20Poly_eq_phi21Poly_witness_pos`,
  `QCalculus.eval_phi20Poly_ne_wrong_prefactor_witness_neg`.

## References

* Andrei Martinez-Finkelshtein, Rafael Morales, Daniel Perales, *Zeros of orthogonal little
  q-Jacobi polynomials: interlacing and monotonicity*, arXiv:2506.05492 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace QCalculus

/-! ### Polynomial Jackson $q$-derivative extension lemmas -/

section PolyQDerivCommSemiring

variable {R : Type*} [CommSemiring R]

private lemma coeff_comp_C_mul_X (p : R[X]) (c : R) (i : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff i = p.coeff i * c ^ i := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp₁, hp₂, add_mul]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply,
      Polynomial.coeff_monomial_apply]
    split_ifs with h
    · subst h; rfl
    · rw [zero_mul]

/-- The $q$-scaling algebra endomorphism `QAnalogue.polyQScale q` agrees with polynomial
composition `p.comp (C q * X)` over any commutative semiring `R`. -/
theorem polyQScale_eq_comp (q : R) (p : R[X]) :
    QAnalogue.polyQScale q p = p.comp (Polynomial.C q * Polynomial.X) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, Polynomial.add_comp, hp₁, hp₂]
  | monomial n a =>
    rw [QAnalogue.polyQScale_monomial, Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow,
      ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]

/-- Scaling composition rule $D_q(p(c X)) = c \, (D_q p)(c X)$ for `QAnalogue.polyQDeriv` in
$R[X]$ over a commutative semiring `R`. -/
theorem polyQDeriv_comp_C_mul_X (q c : R) (p : R[X]) :
    QAnalogue.polyQDeriv q (p.comp (Polynomial.C c * Polynomial.X)) =
      Polynomial.C c * (QAnalogue.polyQDeriv q p).comp (Polynomial.C c * Polynomial.X) := by
  ext i
  rw [QAnalogue.coeff_polyQDeriv, Polynomial.coeff_C_mul, coeff_comp_C_mul_X, coeff_comp_C_mul_X,
    QAnalogue.coeff_polyQDeriv, pow_succ']
  ring

end PolyQDerivCommSemiring

section PolyQDerivField

variable {K : Type*} [Field K]

/-- Quotient coefficient formula $(D_q p)_i = \frac{1 - q^{i + 1}}{1 - q} p_{i + 1}$ for
`QAnalogue.polyQDeriv` over a field `K` when $q \ne 1$. -/
theorem coeff_polyQDeriv_eq_div {q : K} (hq : q ≠ 1) (p : K[X]) (i : ℕ) :
    (QAnalogue.polyQDeriv q p).coeff i = ((1 - q ^ (i + 1)) / (1 - q)) * p.coeff (i + 1) := by
  rw [QAnalogue.coeff_polyQDeriv, qInt_eq_one_sub_pow_div hq, mul_comm]

/-- Exact degree formula $\deg(D_q p) = \deg p - 1$ for `QAnalogue.polyQDeriv` over a field `K`
when $1 \le \deg p$ and $[\deg p]_q \ne 0$. -/
theorem natDegree_polyQDeriv {q : K} {p : K[X]} (hp : 1 ≤ p.natDegree)
    (hqn : QAnalogue.qInt q p.natDegree ≠ 0) :
    (QAnalogue.polyQDeriv q p).natDegree = p.natDegree - 1 := by
  have hp0 : p ≠ 0 := by
    intro h
    subst h
    simp at hp
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [QAnalogue.coeff_polyQDeriv, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [QAnalogue.coeff_polyQDeriv, Nat.sub_add_cancel hp]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0) hqn

/-- Exact leading-coefficient formula $\mathrm{lc}(D_q p) = [\deg p]_q \, \mathrm{lc}(p)$ for
`QAnalogue.polyQDeriv` over a field `K` when $1 \le \deg p$ and $[\deg p]_q \ne 0$. -/
theorem leadingCoeff_polyQDeriv {q : K} {p : K[X]} (hp : 1 ≤ p.natDegree)
    (hqn : QAnalogue.qInt q p.natDegree ≠ 0) :
    (QAnalogue.polyQDeriv q p).leadingCoeff = QAnalogue.qInt q p.natDegree * p.leadingCoeff := by
  rw [Polynomial.leadingCoeff, natDegree_polyQDeriv hp hqn, QAnalogue.coeff_polyQDeriv,
    Nat.sub_add_cancel hp, Polynomial.leadingCoeff, mul_comm]

end PolyQDerivField

section PolyQDerivNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Evaluation bridge: for $q \ne 1$ over a nontrivially normed field `𝕜`, evaluating the
algebraic polynomial $q$-derivative `QAnalogue.polyQDeriv q p` at any $x \in \mathbb{k}$ agrees
with the analytic Jackson $q$-derivative `QCalculus.qDeriv q (fun t ↦ p.eval t) x`. -/
theorem eval_polyQDeriv_eq_qDeriv {q : 𝕜} (hq : q ≠ 1) (p : 𝕜[X]) (x : 𝕜) :
    (QAnalogue.polyQDeriv q p).eval x = qDeriv q (fun t ↦ p.eval t) x := by
  by_cases hx : x = 0
  · subst hx
    rw [qDeriv_zero, p.deriv, ← Polynomial.coeff_zero_eq_eval_zero,
      ← Polynomial.coeff_zero_eq_eval_zero, QAnalogue.coeff_polyQDeriv,
      Polynomial.coeff_derivative]
    simp
  · rw [qDeriv_of_ne_zero hx]
    have hmul := congrArg (Polynomial.eval x) (QAnalogue.one_sub_mul_X_mul_polyQDeriv q p)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
      QAnalogue.eval_polyQScale] at hmul
    have hden : (1 - q) * x ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hq.symm) hx
    exact eq_div_of_mul_eq hden (by rw [mul_comm]; exact hmul)

end PolyQDerivNormedField

/-! ### Terminating basic hypergeometric polynomials -/

section QHypergeomPolyField

variable {K : Type*} [Field K]

/-- The $k$-th coefficient of the terminating basic hypergeometric polynomial
${}_{r + 1}\phi_s(q^{-n}, a_1, \dots, a_r; b_1, \dots, b_s; q, X)$ over a field `K`. -/
def qHypergeomPolyCoeff {r s : ℕ} (n : ℕ) (a : Fin r → K) (b : Fin s → K) (q : K) (k : ℕ) : K :=
  (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * (∏ j, TauCeti.qPochhammer (a j) q k) /
      ((∏ j, TauCeti.qPochhammer (b j) q k) * TauCeti.qPochhammer q q k)) *
    ((-1 : K) ^ k * q ^ (k.choose 2)) ^ ((s : ℤ) - r)

/-- Defining formula for `QCalculus.qHypergeomPolyCoeff`. -/
theorem qHypergeomPolyCoeff_def {r s : ℕ} (n : ℕ) (a : Fin r → K) (b : Fin s → K) (q : K)
    (k : ℕ) :
    qHypergeomPolyCoeff n a b q k =
      (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * (∏ j, TauCeti.qPochhammer (a j) q k) /
          ((∏ j, TauCeti.qPochhammer (b j) q k) * TauCeti.qPochhammer q q k)) *
        ((-1 : K) ^ k * q ^ (k.choose 2)) ^ ((s : ℤ) - r) := rfl

/-- The constant-term coefficient of `QCalculus.qHypergeomPolyCoeff` is `1`. -/
@[simp, grind =]
theorem qHypergeomPolyCoeff_zero {r s : ℕ} (n : ℕ) (a : Fin r → K) (b : Fin s → K) (q : K) :
    qHypergeomPolyCoeff n a b q 0 = 1 := by
  simp [qHypergeomPolyCoeff_def]

/-- Truncation vanishing: `qHypergeomPolyCoeff n a b q k = 0` for $n < k$ when $q \ne 0$. -/
theorem qHypergeomPolyCoeff_eq_zero_of_lt {r s : ℕ} {n k : ℕ} (hnk : n < k)
    (a : Fin r → K) (b : Fin s → K) {q : K} (hq : q ≠ 0) :
    qHypergeomPolyCoeff n a b q k = 0 := by
  rw [qHypergeomPolyCoeff_def, qPochhammer_inv_pow_eq_zero_of_lt hq hnk, zero_mul, zero_div,
    zero_mul]

/-- Terminating basic hypergeometric polynomial
${}_{r + 1}\phi_s(q^{-n}, a_1, \dots, a_r; b_1, \dots, b_s; q, X) \in K[X]$ over a field `K`. -/
noncomputable def qHypergeomPoly {r s : ℕ} (n : ℕ) (a : Fin r → K) (b : Fin s → K) (q : K) :
    K[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (qHypergeomPolyCoeff n a b q k)

/-- Defining finite-sum formula for `QCalculus.qHypergeomPoly`. -/
theorem qHypergeomPoly_def {r s : ℕ} (n : ℕ) (a : Fin r → K) (b : Fin s → K) (q : K) :
    qHypergeomPoly n a b q =
      ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (qHypergeomPolyCoeff n a b q k) := rfl

/-- Specialization ${}_1\phi_0(q^{-n}; -; q, X) \in K[X]$. -/
noncomputable def phi10Poly (n : ℕ) (q : K) : K[X] :=
  qHypergeomPoly (r := 0) (s := 0) n ![] ![] q

/-- Defining specialization formula for `QCalculus.phi10Poly`. -/
theorem phi10Poly_def (n : ℕ) (q : K) :
    phi10Poly n q = qHypergeomPoly (r := 0) (s := 0) n ![] ![] q := rfl

/-- Specialization ${}_1\phi_1(q^{-n}; b; q, X) \in K[X]$. -/
noncomputable def phi11Poly (n : ℕ) (b q : K) : K[X] :=
  qHypergeomPoly (r := 0) (s := 1) n ![] ![b] q

/-- Defining specialization formula for `QCalculus.phi11Poly`. -/
theorem phi11Poly_def (n : ℕ) (b q : K) :
    phi11Poly n b q = qHypergeomPoly (r := 0) (s := 1) n ![] ![b] q := rfl

/-- Specialization ${}_2\phi_0(q^{-n}, a; -; q, X) \in K[X]$. -/
noncomputable def phi20Poly (n : ℕ) (a q : K) : K[X] :=
  qHypergeomPoly (r := 1) (s := 0) n ![a] ![] q

/-- Defining specialization formula for `QCalculus.phi20Poly`. -/
theorem phi20Poly_def (n : ℕ) (a q : K) :
    phi20Poly n a q = qHypergeomPoly (r := 1) (s := 0) n ![a] ![] q := rfl

/-- Specialization ${}_2\phi_1(q^{-n}, a; b; q, X) \in K[X]$. -/
noncomputable def phi21Poly (n : ℕ) (a b q : K) : K[X] :=
  qHypergeomPoly (r := 1) (s := 1) n ![a] ![b] q

/-- Defining specialization formula for `QCalculus.phi21Poly`. -/
theorem phi21Poly_def (n : ℕ) (a b q : K) :
    phi21Poly n a b q = qHypergeomPoly (r := 1) (s := 1) n ![a] ![b] q := rfl

/-- Coefficient formula for `QCalculus.qHypergeomPoly`: equals `qHypergeomPolyCoeff n a b q k`
for $k \le n$ and `0` for $n < k$. -/
@[simp, grind =]
theorem coeff_qHypergeomPoly {r s : ℕ} (n : ℕ) (a : Fin r → K) (b : Fin s → K) (q : K) (k : ℕ) :
    (qHypergeomPoly n a b q).coeff k = if k ≤ n then qHypergeomPolyCoeff n a b q k else 0 := by
  rw [qHypergeomPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

/-- Coefficient formula for `QCalculus.phi10Poly`. -/
@[simp, grind =]
theorem coeff_phi10Poly (n : ℕ) (q : K) (k : ℕ) :
    (phi10Poly n q).coeff k =
      if k ≤ n then TauCeti.qPochhammer ((q ^ n)⁻¹) q k / TauCeti.qPochhammer q q k else 0 := by
  rw [phi10Poly_def, coeff_qHypergeomPoly]
  split_ifs with hkn
  · simp [qHypergeomPolyCoeff_def]
  · rfl

/-- Coefficient formula for `QCalculus.phi11Poly`. -/
@[simp, grind =]
theorem coeff_phi11Poly (n : ℕ) (b q : K) (k : ℕ) :
    (phi11Poly n b q).coeff k =
      if k ≤ n then
        (TauCeti.qPochhammer ((q ^ n)⁻¹) q k /
            (TauCeti.qPochhammer b q k * TauCeti.qPochhammer q q k)) *
          ((-1 : K) ^ k * q ^ (k.choose 2))
      else 0 := by
  rw [phi11Poly_def, coeff_qHypergeomPoly]
  split_ifs with hkn
  · simp [qHypergeomPolyCoeff_def]
  · rfl

/-- Coefficient formula for `QCalculus.phi20Poly`. -/
@[simp, grind =]
theorem coeff_phi20Poly (n : ℕ) (a q : K) (k : ℕ) :
    (phi20Poly n a q).coeff k =
      if k ≤ n then
        (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer a q k /
            TauCeti.qPochhammer q q k) *
          ((-1 : K) ^ k * q ^ (k.choose 2))⁻¹
      else 0 := by
  rw [phi20Poly_def, coeff_qHypergeomPoly]
  split_ifs with hkn
  · simp [qHypergeomPolyCoeff_def]
  · rfl

/-- Coefficient formula for `QCalculus.phi21Poly`. -/
@[simp, grind =]
theorem coeff_phi21Poly (n : ℕ) (a b q : K) (k : ℕ) :
    (phi21Poly n a b q).coeff k =
      if k ≤ n then
        TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer a q k /
          (TauCeti.qPochhammer b q k * TauCeti.qPochhammer q q k)
      else 0 := by
  rw [phi21Poly_def, coeff_qHypergeomPoly]
  split_ifs with hkn
  · simp [qHypergeomPolyCoeff_def]
  · rfl

/-- Evaluation of `QCalculus.qHypergeomPoly` at `0` equals `1`. -/
@[simp]
theorem eval_qHypergeomPoly_zero {r s : ℕ} (n : ℕ) (a : Fin r → K) (b : Fin s → K) (q : K) :
    (qHypergeomPoly n a b q).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  simp

/-- Degree-zero terminating basic hypergeometric polynomial equals `1`. -/
@[simp]
theorem qHypergeomPoly_zero {r s : ℕ} (a : Fin r → K) (b : Fin s → K) (q : K) :
    qHypergeomPoly 0 a b q = 1 := by
  ext k
  cases k with
  | zero => simp
  | succ k => simp [Polynomial.coeff_one]

/-- Degree upper bound `(qHypergeomPoly n a b q).natDegree ≤ n`. -/
theorem natDegree_qHypergeomPoly_le {r s : ℕ} (n : ℕ) (a : Fin r → K) (b : Fin s → K) (q : K) :
    (qHypergeomPoly n a b q).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp [Nat.not_le_of_gt hk]

/-- Exact degree formula `(qHypergeomPoly n a b q).natDegree = n` when the degree-$n$ coefficient
is nonzero. -/
theorem natDegree_qHypergeomPoly {r s : ℕ} {n : ℕ} {a : Fin r → K} {b : Fin s → K} {q : K}
    (hn : qHypergeomPolyCoeff n a b q n ≠ 0) :
    (qHypergeomPoly n a b q).natDegree = n := by
  apply le_antisymm (natDegree_qHypergeomPoly_le n a b q)
  refine Polynomial.le_natDegree_of_ne_zero ?_
  simpa using hn

/-- Leading coefficient formula `(qHypergeomPoly n a b q).leadingCoeff =
qHypergeomPolyCoeff n a b q n` when the degree-$n$ coefficient is nonzero. -/
theorem leadingCoeff_qHypergeomPoly {r s : ℕ} {n : ℕ} {a : Fin r → K} {b : Fin s → K} {q : K}
    (hn : qHypergeomPolyCoeff n a b q n ≠ 0) :
    (qHypergeomPoly n a b q).leadingCoeff = qHypergeomPolyCoeff n a b q n := by
  rw [Polynomial.leadingCoeff, natDegree_qHypergeomPoly hn, coeff_qHypergeomPoly]
  simp

private lemma qPochhammer_ne_zero_of_le {a q : K} {m n : ℕ} (hmn : m ≤ n)
    (hn : TauCeti.qPochhammer a q n ≠ 0) : TauCeti.qPochhammer a q m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff] at hn ⊢
  exact fun k hk ↦ hn k (lt_of_lt_of_le hk hmn)

/-- Finite $q$-binomial factorization of ${}_1\phi_0(q^{-n}; -; q, X)$ over any field `K`:
for $q \ne 0$ and $(q; q)_n \ne 0$,
`phi10Poly n q = ∏ j ∈ Finset.Icc 1 n, (1 - C ((q ^ j)⁻¹) * X)`. -/
theorem phi10Poly_eq_prod {q : K} (hq : q ≠ 0) {n : ℕ} (hn : TauCeti.qPochhammer q q n ≠ 0) :
    phi10Poly n q = ∏ j ∈ Finset.Icc 1 n, (1 - Polynomial.C ((q ^ j)⁻¹) * Polynomial.X) := by
  induction n with
  | zero => simp [phi10Poly_def]
  | succ n ih =>
    have hn' : TauCeti.qPochhammer q q n ≠ 0 := qPochhammer_ne_zero_of_le (Nat.le_succ n) hn
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), ← ih hn']
    ext k
    rw [mul_sub, mul_one, Polynomial.coeff_sub, mul_left_comm, Polynomial.coeff_C_mul]
    cases k with
    | zero => simp
    | succ m =>
      rw [Polynomial.coeff_mul_X, coeff_phi10Poly, coeff_phi10Poly, coeff_phi10Poly]
      by_cases hmn : m + 1 ≤ n + 1
      · simp only [hmn, Nat.le_of_succ_le_succ hmn, ↓reduceIte]
        have hqn : q ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hq
        have hqq_m : TauCeti.qPochhammer q q m ≠ 0 := qPochhammer_ne_zero_of_le (by omega) hn
        have hqq_m1 : TauCeti.qPochhammer q q (m + 1) ≠ 0 := qPochhammer_ne_zero_of_le hmn hn
        have hstep1 : TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q (m + 1) =
            (1 - (q ^ (n + 1))⁻¹) * TauCeti.qPochhammer ((q ^ n)⁻¹) q m := by
          rw [TauCeti.qPochhammer_succ']
          congr 2
          rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hq, mul_one]
        have hden : TauCeti.qPochhammer q q (m + 1) =
            TauCeti.qPochhammer q q m * (1 - q ^ (m + 1)) := by
          rw [TauCeti.qPochhammer_succ, ← pow_succ']
        have h1q : 1 - q ^ (m + 1) ≠ 0 := fun h0 ↦ hqq_m1 (by rw [hden, h0, mul_zero])
        by_cases hmn' : m + 1 ≤ n
        · simp only [hmn', ↓reduceIte]
          rw [hstep1, hden, TauCeti.qPochhammer_succ ((q ^ n)⁻¹) q m]
          field_simp [hqq_m, h1q, hq, pow_ne_zero n hq]
          rw [pow_succ q n, pow_succ q m]; ring
        · have hmeq : m = n := by omega
          subst hmeq
          simp only [hmn', ↓reduceIte, zero_sub]
          rw [hstep1, hden]
          field_simp [hqq_m, h1q, hqn]; ring
      · simp only [hmn, show ¬ m + 1 ≤ n by omega, show ¬ m ≤ n by omega, ↓reduceIte]; ring

end QHypergeomPolyField

section QHypergeomPolyNormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Evaluation bridge: for $q \ne 0$ over a normed field `𝕜`, evaluating
`QCalculus.qHypergeomPoly n a b q` at $x$ equals
`QCalculus.basicHypergeom (Fin.cons ((q ^ n)⁻¹) a) b q x`. -/
theorem eval_qHypergeomPoly_eq_basicHypergeom {r s : ℕ} {q : 𝕜} (hq : q ≠ 0) (n : ℕ)
    (a : Fin r → 𝕜) (b : Fin s → 𝕜) (x : 𝕜) :
    (qHypergeomPoly n a b q).eval x = basicHypergeom (Fin.cons ((q ^ n)⁻¹) a) b q x := by
  rw [basicHypergeom_eq_sum_range_of_inv_pow b hq x n 0 (by simp), qHypergeomPoly_def]
  rw [show (∑ k ∈ Finset.range (n + 1),
        Polynomial.monomial k (qHypergeomPolyCoeff n a b q k)).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (Polynomial.monomial k (qHypergeomPolyCoeff n a b q k)).eval x from
    map_sum (Polynomial.evalRingHom x) _ _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_monomial, qHypergeomPolyCoeff_def, basicHypergeomTerm_def,
    Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  have hexp : ((1 : ℤ) + (s : ℤ) - ((r + 1 : ℕ) : ℤ)) = (s : ℤ) - r := by omega
  rw [hexp, mul_comm (TauCeti.qPochhammer q q k)]

/-- Evaluation bridge for `QCalculus.phi11Poly`: for $q \ne 0$ over a normed field `𝕜`,
`(phi11Poly n b q).eval x = phi11 ((q ^ n)⁻¹) b q x`. -/
theorem eval_phi11Poly_eq_phi11 {q : 𝕜} (hq : q ≠ 0) (n : ℕ) (b x : 𝕜) :
    (phi11Poly n b q).eval x = phi11 ((q ^ n)⁻¹) b q x := by
  rw [phi11Poly_def, eval_qHypergeomPoly_eq_basicHypergeom hq, phi11_def]; rfl

/-- Evaluation bridge for `QCalculus.phi21Poly`: for $q \ne 0$ over a normed field `𝕜`,
`(phi21Poly n a b q).eval x = phi21 ((q ^ n)⁻¹) a b q x`. -/
theorem eval_phi21Poly_eq_phi21 {q : 𝕜} (hq : q ≠ 0) (n : ℕ) (a b x : 𝕜) :
    (phi21Poly n a b q).eval x = phi21 ((q ^ n)⁻¹) a b q x := by
  rw [phi21Poly_def, eval_qHypergeomPoly_eq_basicHypergeom hq, phi21_def]; rfl

end QHypergeomPolyNormedField

/-! ### Polynomial $q$-derivative of `qHypergeomPoly` -/

section QDerivHypergeomPoly

variable {K : Type*} [Field K]

/-- $q$-derivative shift identity for `QCalculus.qHypergeomPoly` over a field `K`:
for $q \ne 0$, $q \ne 1$, $(q; q)_{n + 1} \ne 0$, and $1 - b_j \ne 0$ for all $j$, applying
`QAnalogue.polyQDeriv q` shifts $n + 1 \mapsto n$, multiplies every parameter $a_j, b_j$ by $q$,
and scales the indeterminate by $q^{s - r}$. -/
theorem polyQDeriv_qHypergeomPoly {r s : ℕ} {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {n : ℕ}
    (hqn : TauCeti.qPochhammer q q (n + 1) ≠ 0) (a : Fin r → K) {b : Fin s → K}
    (hb : ∀ j, 1 - b j ≠ 0) :
    QAnalogue.polyQDeriv q (qHypergeomPoly (n + 1) a b q) =
      Polynomial.C (((-1 : K) ^ ((s : ℤ) - r)) *
          ((1 - (q ^ (n + 1))⁻¹) * ∏ j, (1 - a j)) / ((1 - q) * ∏ j, (1 - b j))) *
        (qHypergeomPoly n (fun j ↦ q * a j) (fun j ↦ q * b j) q).comp
          (Polynomial.C (q ^ ((s : ℤ) - r)) * Polynomial.X) := by
  ext k
  rw [coeff_polyQDeriv_eq_div hq1, coeff_qHypergeomPoly, Polynomial.coeff_C_mul,
    coeff_comp_C_mul_X, coeff_qHypergeomPoly]
  by_cases hkn : k ≤ n
  · simp only [Nat.succ_le_succ hkn, hkn, ↓reduceIte, qHypergeomPolyCoeff_def]
    have hq_inv : (q ^ (n + 1))⁻¹ * q = (q ^ n)⁻¹ := by
      rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hq0, mul_one]
    have hqn_step : TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q (k + 1) =
        (1 - (q ^ (n + 1))⁻¹) * TauCeti.qPochhammer ((q ^ n)⁻¹) q k := by
      rw [TauCeti.qPochhammer_succ', hq_inv]
    have ha_prod : (∏ j : Fin r, TauCeti.qPochhammer (a j) q (k + 1)) =
        (∏ j : Fin r, (1 - a j)) * (∏ j : Fin r, TauCeti.qPochhammer (q * a j) q k) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [TauCeti.qPochhammer_succ', mul_comm (a j) q]
    have hb_prod : (∏ j : Fin s, TauCeti.qPochhammer (b j) q (k + 1)) =
        (∏ j : Fin s, (1 - b j)) * (∏ j : Fin s, TauCeti.qPochhammer (q * b j) q k) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [TauCeti.qPochhammer_succ', mul_comm (b j) q]
    have hqq : TauCeti.qPochhammer q q (k + 1) =
        TauCeti.qPochhammer q q k * (1 - q ^ (k + 1)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_succ']
    have h1qk : 1 - q ^ (k + 1) ≠ 0 := fun h0 ↦
      qPochhammer_ne_zero_of_le (Nat.succ_le_succ hkn) hqn (by rw [hqq, h0, mul_zero])
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
    have hsign : ((-1 : K) ^ (k + 1) * q ^ ((k + 1).choose 2)) ^ ((s : ℤ) - r) =
        ((-1 : K) ^ ((s : ℤ) - r)) * (q ^ ((s : ℤ) - r)) ^ k *
          ((-1 : K) ^ k * q ^ (k.choose 2)) ^ ((s : ℤ) - r) := by
      rw [pow_succ (-1 : K) k, hch, pow_add q (k.choose 2) k,
        show (-1 : K) ^ k * -1 * (q ^ (k.choose 2) * q ^ k) =
            ((-1 : K) * q ^ k) * ((-1 : K) ^ k * q ^ (k.choose 2)) by ring,
        mul_zpow, mul_zpow, ← zpow_natCast q k, ← zpow_mul, mul_comm (k : ℤ), zpow_mul,
        zpow_natCast]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    have hbp : (∏ j : Fin s, (1 - b j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hb j
    rw [hqn_step, ha_prod, hb_prod, hqq, hsign]
    by_cases hden : (∏ j : Fin s, TauCeti.qPochhammer (q * b j) q k) *
        TauCeti.qPochhammer q q k = 0
    · have hden' : (∏ j : Fin s, (1 - b j)) *
          (∏ j : Fin s, TauCeti.qPochhammer (q * b j) q k) *
          (TauCeti.qPochhammer q q k * (1 - q ^ (k + 1))) = 0 := by
        linear_combination ((∏ j : Fin s, (1 - b j)) * (1 - q ^ (k + 1))) * hden
      rw [hden, hden', div_zero, div_zero]; ring
    · field_simp [h1q, h1qk, hbp, hden]
  · simp only [show ¬ k + 1 ≤ n + 1 by omega, hkn, ↓reduceIte]; ring

/-- Specialization of `QCalculus.polyQDeriv_qHypergeomPoly` to `QCalculus.phi21Poly`:
for $q \ne 0$, $q \ne 1$, $(q; q)_{n + 1} \ne 0$, and $1 - b \ne 0$,
`QAnalogue.polyQDeriv q (phi21Poly (n + 1) a b q)` equals
`C (((1 - (q ^ (n + 1))⁻¹) * (1 - a)) / ((1 - q) * (1 - b))) * phi21Poly n (q * a) (q * b) q`. -/
theorem polyQDeriv_phi21Poly {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {n : ℕ}
    (hqn : TauCeti.qPochhammer q q (n + 1) ≠ 0) (a : K) {b : K} (hb : 1 - b ≠ 0) :
    QAnalogue.polyQDeriv q (phi21Poly (n + 1) a b q) =
      Polynomial.C (((1 - (q ^ (n + 1))⁻¹) * (1 - a)) / ((1 - q) * (1 - b))) *
        phi21Poly n (q * a) (q * b) q := by
  have h := polyQDeriv_qHypergeomPoly (r := 1) (s := 1) hq0 hq1 hqn ![a] (b := ![b])
    (fun j ↦ by fin_cases j; exact hb)
  have hcomp : qHypergeomPoly n (fun j : Fin 1 ↦ q * ![a] j) (fun j : Fin 1 ↦ q * ![b] j) q =
      phi21Poly n (q * a) (q * b) q := by
    rw [phi21Poly_def]; congr 1 <;> (ext j; fin_cases j; simp)
  rw [phi21Poly_def, h]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, sub_self, zpow_zero, one_mul,
    Polynomial.C_1, Polynomial.comp_X]
  rw [hcomp]

end QDerivHypergeomPoly

/-! ### Koekoek--Lesky--Swarttouw reciprocal polynomial identities -/

section ReciprocalIdentities

variable {K : Type*} [Field K]

private lemma choose_two_int (m : ℕ) : (2 : ℤ) * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  have h : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  rcases m with _ | m
  · simp
  · have h' : (2 : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) * (m : ℤ) := by
      exact_mod_cast h
    push_cast at h' ⊢; linarith

private lemma neg_one_pow_sq (m : ℕ) : ((-1 : K) ^ m) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma qPochhammer_rev_eq_div {q a : K} (hq : q ≠ 0) (ha : a ≠ 0) {n j : ℕ}
    (hjn : j ≤ n) (hanj : TauCeti.qPochhammer a q (n - j) ≠ 0) :
    TauCeti.qPochhammer (a⁻¹ * q ^ (1 - (n : ℤ))) q j =
      (TauCeti.qPochhammer a q n / TauCeti.qPochhammer a q (n - j)) *
        (-1 : K) ^ j * (a ^ j)⁻¹ * q ^ ((j + 1).choose 2) * (q ^ (n * j))⁻¹ := by
  have hadd : TauCeti.qPochhammer a q n =
      TauCeti.qPochhammer a q (n - j) * TauCeti.qPochhammer (a * q ^ (n - j)) q j := by
    conv_lhs => rw [← Nat.sub_add_cancel hjn]
    exact TauCeti.qPochhammer_add a q (n - j) j
  have harg : a * q ^ (n - j) = (a * q ^ n) * (q ^ j)⁻¹ := by
    have hqn : q ^ n = q ^ (n - j) * q ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
    rw [hqn, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hq), mul_one]
  have hrev := qPochhammer_mul_inv_pow_eq hq (mul_ne_zero ha (pow_ne_zero n hq)) j
  have hqdiv : q / (a * q ^ n) = a⁻¹ * q ^ (1 - (n : ℤ)) := by
    rw [zpow_sub₀ hq, zpow_one, zpow_natCast]; field_simp [hq, ha, pow_ne_zero n hq]
  rw [hqdiv] at hrev
  rw [hadd, harg, hrev, mul_pow, ← pow_mul]
  field_simp [hq, ha, hanj, pow_ne_zero j ha, pow_ne_zero (n * j) hq,
    pow_ne_zero ((j + 1).choose 2) hq]
  rw [neg_one_pow_sq, mul_one]

private lemma eval_reflect_eq {p : K[X]} {n : ℕ} (hp : p.natDegree ≤ n) {x : K} (hx : x ≠ 0) :
    p.eval x = x ^ n * (p.reflect n).eval x⁻¹ := by
  have : Invertible x := invertibleOfNonzero hx
  have h := Polynomial.eval₂_reflect_mul_pow (RingHom.id K) x n p hp
  simp only [Polynomial.eval₂_id, invOf_eq_inv] at h
  rw [mul_comm, h]

private lemma revAt_of_not_le {n j : ℕ} (h : ¬ j ≤ n) : Polynomial.revAt n j = j := by
  change (if j ≤ n then n - j else j) = j; simp [h]

/-- Koekoek--Lesky--Swarttouw reciprocal polynomial identity (${}_1\phi_1 \leftrightarrow
{}_2\phi_1$) in $K[X]$ over a field `K`: for $q \ne 0$, $b \ne 0$, $(b; q)_n \ne 0$, and
$(q; q)_n \ne 0$, reversing `phi11Poly n b q` at degree `n` yields a scaled `phi21Poly` with lower
parameter `0`. -/
theorem phi11Poly_reflect_eq_phi21Poly {q b : K} (hq : q ≠ 0) (hb0 : b ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q n ≠ 0) (hqn : TauCeti.qPochhammer q q n ≠ 0) :
    (phi11Poly n b q).reflect n =
      Polynomial.C ((TauCeti.qPochhammer b q n * q ^ n)⁻¹) *
        (phi21Poly n (b⁻¹ * q ^ (1 - (n : ℤ))) 0 q).comp
          (Polynomial.C (b * q ^ (n + 1)) * Polynomial.X) := by
  ext j
  rw [Polynomial.coeff_reflect, Polynomial.coeff_C_mul, coeff_comp_C_mul_X, coeff_phi21Poly,
    coeff_phi11Poly]
  by_cases hjn : j ≤ n
  · rw [Polynomial.revAt_le hjn]
    simp only [Nat.sub_le n j, hjn, ↓reduceIte, TauCeti.qPochhammer_zero_left, one_mul]
    have hqq_j : TauCeti.qPochhammer q q j ≠ 0 := qPochhammer_ne_zero_of_le hjn hqn
    have hqq_nj : TauCeti.qPochhammer q q (n - j) ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.sub_le n j) hqn
    have hbnj : TauCeti.qPochhammer b q (n - j) ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.sub_le n j) hb
    have hq_inv_nj := qPochhammer_inv_pow_eq hq (Nat.sub_le n j) (by rwa [Nat.sub_sub_self hjn])
    rw [Nat.sub_sub_self hjn] at hq_inv_nj
    rw [hq_inv_nj, qPochhammer_inv_pow_eq hq hjn hqq_nj, qPochhammer_rev_eq_div hq hb0 hjn hbnj,
      mul_pow, ← pow_mul]
    have hq_nz : ∀ m : ℕ, q ^ m ≠ 0 := fun m ↦ pow_ne_zero m hq
    field_simp [hb, hbnj, hqq_j, hqq_nj, pow_ne_zero j hb0, hq_nz]
    rw [neg_one_pow_sq, neg_one_pow_sq, one_mul, mul_one, sq, sq]
    simp only [← pow_add]
    congr 1
    have h1 := choose_two_int (n - j)
    have h2 := choose_two_int j
    have h3 := choose_two_int (j + 1)
    zify [hjn] at h1 h2 h3 ⊢; linarith
  · rw [revAt_of_not_le hjn]; simp only [hjn, ↓reduceIte]; ring

/-- Pointwise evaluation form of the ${}_1\phi_1 \leftrightarrow {}_2\phi_1$ reciprocal identity:
for $q \ne 0$, $b \ne 0$, $(b; q)_n \ne 0$, $(q; q)_n \ne 0$, and $x \ne 0$, expresses
`(phi11Poly n b q).eval x` in terms of `phi21Poly n (b⁻¹ * q ^ (1 - n)) 0 q` evaluated at
$b q^{n + 1} / x$. -/
theorem eval_phi11Poly_eq_phi21Poly {q b : K} (hq : q ≠ 0) (hb0 : b ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q n ≠ 0) (hqn : TauCeti.qPochhammer q q n ≠ 0)
    {x : K} (hx : x ≠ 0) :
    (phi11Poly n b q).eval x =
      (x ^ n / (TauCeti.qPochhammer b q n * q ^ n)) *
        (phi21Poly n (b⁻¹ * q ^ (1 - (n : ℤ))) 0 q).eval (b * q ^ (n + 1) / x) := by
  have hdeg : (phi11Poly n b q).natDegree ≤ n := natDegree_qHypergeomPoly_le n ![] ![b] q
  rw [eval_reflect_eq hdeg hx, phi11Poly_reflect_eq_phi21Poly hq hb0 hb hqn]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
    ← div_eq_mul_inv]
  ring

/-- Koekoek--Lesky--Swarttouw reciprocal polynomial identity (${}_2\phi_1 \leftrightarrow
{}_2\phi_1$) in $K[X]$ over a field `K`: for $q \ne 0$, $a \ne 0$, $b \ne 0$, $(a; q)_n \ne 0$,
$(b; q)_n \ne 0$, and $(q; q)_n \ne 0$, reversing `phi21Poly n a b q` at degree `n` yields a scaled
`phi21Poly` with inverted and shifted parameters. -/
theorem phi21Poly_reflect_eq_phi21Poly {q a b : K} (hq : q ≠ 0) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    {n : ℕ} (ha : TauCeti.qPochhammer a q n ≠ 0) (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hqn : TauCeti.qPochhammer q q n ≠ 0) :
    (phi21Poly n a b q).reflect n =
      Polynomial.C ((TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n) *
          (q ^ (n + n.choose 2))⁻¹ * (-1 : K) ^ n) *
        (phi21Poly n (b⁻¹ * q ^ (1 - (n : ℤ))) (a⁻¹ * q ^ (1 - (n : ℤ))) q).comp
          (Polynomial.C (b * q ^ (n + 1) / a) * Polynomial.X) := by
  ext j
  rw [Polynomial.coeff_reflect, Polynomial.coeff_C_mul, coeff_comp_C_mul_X, coeff_phi21Poly,
    coeff_phi21Poly]
  by_cases hjn : j ≤ n
  · rw [Polynomial.revAt_le hjn]
    simp only [Nat.sub_le n j, hjn, ↓reduceIte]
    have hqq_j : TauCeti.qPochhammer q q j ≠ 0 := qPochhammer_ne_zero_of_le hjn hqn
    have hqq_nj : TauCeti.qPochhammer q q (n - j) ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.sub_le n j) hqn
    have hanj : TauCeti.qPochhammer a q (n - j) ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.sub_le n j) ha
    have hbnj : TauCeti.qPochhammer b q (n - j) ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.sub_le n j) hb
    have hq_inv_nj := qPochhammer_inv_pow_eq hq (Nat.sub_le n j) (by rwa [Nat.sub_sub_self hjn])
    rw [Nat.sub_sub_self hjn] at hq_inv_nj
    rw [hq_inv_nj, qPochhammer_inv_pow_eq hq hjn hqq_nj, qPochhammer_rev_eq_div hq ha0 hjn hanj,
      qPochhammer_rev_eq_div hq hb0 hjn hbnj, div_pow, mul_pow, ← pow_mul]
    have hq_nz : ∀ m : ℕ, q ^ m ≠ 0 := fun m ↦ pow_ne_zero m hq
    field_simp [ha, hb, hanj, hbnj, hqq_j, hqq_nj, pow_ne_zero j ha0, pow_ne_zero j hb0,
      pow_ne_zero j (by norm_num : (-1 : K) ≠ 0), hq_nz]
    have hsign_eq : (-1 : K) ^ n * (-1 : K) ^ j = (-1 : K) ^ (n - j) := by
      conv_lhs => rw [← Nat.sub_add_cancel hjn]
      rw [pow_add, mul_assoc, ← sq, neg_one_pow_sq, mul_one]
    have hq_exp : q ^ ((n - j).choose 2) * q ^ (n + n.choose 2) * q ^ (n * j) =
        q ^ (n * (n - j)) * q ^ (j.choose 2) * q ^ ((n + 1) * j) := by
      simp only [← pow_add]; congr 1
      have h1 := choose_two_int (n - j)
      have h2 := choose_two_int j
      have h3 := choose_two_int n
      zify [hjn] at h1 h2 h3 ⊢; linarith
    calc
      (-1 : K) ^ (n - j) * q ^ (n - j).choose 2 * q ^ (n + n.choose 2) * q ^ (n * j)
          = (-1 : K) ^ (n - j) * (q ^ (n - j).choose 2 * q ^ (n + n.choose 2) * q ^ (n * j)) := by
            ring
      _ = ((-1 : K) ^ n * (-1 : K) ^ j) *
            (q ^ (n * (n - j)) * q ^ j.choose 2 * q ^ ((n + 1) * j)) := by rw [hsign_eq, hq_exp]
      _ = q ^ (n * (n - j)) * (-1 : K) ^ n * (-1 : K) ^ j * q ^ j.choose 2 *
            q ^ ((n + 1) * j) := by ring
  · rw [revAt_of_not_le hjn]; simp only [hjn, ↓reduceIte]; ring

/-- Pointwise evaluation form of the ${}_2\phi_1 \leftrightarrow {}_2\phi_1$ reciprocal identity:
for $q \ne 0$, $a \ne 0$, $b \ne 0$, $(a; q)_n \ne 0$, $(b; q)_n \ne 0$, $(q; q)_n \ne 0$, and
$z \ne 0$, expresses `(phi21Poly n a b q).eval z` in terms of
`phi21Poly n (b⁻¹ * q ^ (1 - n)) (a⁻¹ * q ^ (1 - n)) q` evaluated at $b q^{n + 1} / (a z)$. -/
theorem eval_phi21Poly_eq_phi21Poly {q a b : K} (hq : q ≠ 0) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    {n : ℕ} (ha : TauCeti.qPochhammer a q n ≠ 0) (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hqn : TauCeti.qPochhammer q q n ≠ 0) {z : K} (hz : z ≠ 0) :
    (phi21Poly n a b q).eval z =
      (TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n) * (q ^ (n + n.choose 2))⁻¹ *
        (-z) ^ n *
        (phi21Poly n (b⁻¹ * q ^ (1 - (n : ℤ))) (a⁻¹ * q ^ (1 - (n : ℤ))) q).eval
          (b * q ^ (n + 1) / (a * z)) := by
  have hdeg : (phi21Poly n a b q).natDegree ≤ n := natDegree_qHypergeomPoly_le n ![a] ![b] q
  rw [eval_reflect_eq hdeg hz, phi21Poly_reflect_eq_phi21Poly hq ha0 hb0 ha hb hqn]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
    neg_eq_neg_one_mul z, mul_pow]
  rw [show b * q ^ (n + 1) / a * z⁻¹ = b * q ^ (n + 1) / (a * z) by field_simp [ha0, hz]]; ring

/-- Koekoek--Lesky--Swarttouw reciprocal polynomial identity (${}_2\phi_0 \leftrightarrow
{}_2\phi_1$, with exact prefactor $q^{-n^2}$) in $K[X]$ over a field `K`: for $q \ne 0$, $a \ne 0$,
$(a; q)_n \ne 0$, and $(q; q)_n \ne 0$, reversing `phi20Poly n a q` at degree `n` yields
$q^{-n^2} (a; q)_n$ times `phi21Poly n 0 (a⁻¹ * q ^ (1 - n)) q` composed with
$(q^{n + 1} / a) X$. -/
theorem phi20Poly_reflect_eq_phi21Poly {q a : K} (hq : q ≠ 0) (ha0 : a ≠ 0) {n : ℕ}
    (ha : TauCeti.qPochhammer a q n ≠ 0) (hqn : TauCeti.qPochhammer q q n ≠ 0) :
    (phi20Poly n a q).reflect n =
      Polynomial.C ((q ^ (n ^ 2))⁻¹ * TauCeti.qPochhammer a q n) *
        (phi21Poly n 0 (a⁻¹ * q ^ (1 - (n : ℤ))) q).comp
          (Polynomial.C (q ^ (n + 1) / a) * Polynomial.X) := by
  ext j
  rw [Polynomial.coeff_reflect, Polynomial.coeff_C_mul, coeff_comp_C_mul_X, coeff_phi21Poly,
    coeff_phi20Poly]
  by_cases hjn : j ≤ n
  · rw [Polynomial.revAt_le hjn]
    simp only [Nat.sub_le n j, hjn, ↓reduceIte, TauCeti.qPochhammer_zero_left, mul_one]
    have hqq_j : TauCeti.qPochhammer q q j ≠ 0 := qPochhammer_ne_zero_of_le hjn hqn
    have hqq_nj : TauCeti.qPochhammer q q (n - j) ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.sub_le n j) hqn
    have hanj : TauCeti.qPochhammer a q (n - j) ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.sub_le n j) ha
    have hq_inv_nj := qPochhammer_inv_pow_eq hq (Nat.sub_le n j) (by rwa [Nat.sub_sub_self hjn])
    rw [Nat.sub_sub_self hjn] at hq_inv_nj
    rw [hq_inv_nj, qPochhammer_inv_pow_eq hq hjn hqq_nj, qPochhammer_rev_eq_div hq ha0 hjn hanj,
      div_pow, ← pow_mul]
    have hq_nz : ∀ m : ℕ, q ^ m ≠ 0 := fun m ↦ pow_ne_zero m hq
    field_simp [ha, hanj, hqq_j, hqq_nj, pow_ne_zero j ha0,
      pow_ne_zero j (by norm_num : (-1 : K) ≠ 0),
      pow_ne_zero (n - j) (by norm_num : (-1 : K) ≠ 0), hq_nz]
    simp only [← pow_add]; congr 1
    have h2 := choose_two_int j
    have h3 := choose_two_int (j + 1)
    zify [hjn] at h2 h3 ⊢; nlinarith
  · rw [revAt_of_not_le hjn]; simp only [hjn, ↓reduceIte]; ring

/-- Pointwise evaluation form of the ${}_2\phi_0 \leftrightarrow {}_2\phi_1$ reciprocal identity
with exact prefactor $q^{-n^2}$: for $q \ne 0$, $a \ne 0$, $(a; q)_n \ne 0$, $(q; q)_n \ne 0$,
and $x \ne 0$, expresses `(phi20Poly n a q).eval x` as
$(x^n / q^{n^2}) (a; q)_n$ times `phi21Poly n 0 (a⁻¹ * q ^ (1 - n)) q` evaluated at
$q^{n + 1} / (a x)$. -/
theorem eval_phi20Poly_eq_phi21Poly {q a : K} (hq : q ≠ 0) (ha0 : a ≠ 0) {n : ℕ}
    (ha : TauCeti.qPochhammer a q n ≠ 0) (hqn : TauCeti.qPochhammer q q n ≠ 0)
    {x : K} (hx : x ≠ 0) :
    (phi20Poly n a q).eval x =
      (x ^ n / q ^ (n ^ 2)) * TauCeti.qPochhammer a q n *
        (phi21Poly n 0 (a⁻¹ * q ^ (1 - (n : ℤ))) q).eval (q ^ (n + 1) / (a * x)) := by
  have hdeg : (phi20Poly n a q).natDegree ≤ n := natDegree_qHypergeomPoly_le n ![a] ![] q
  rw [eval_reflect_eq hdeg hx, phi20Poly_reflect_eq_phi21Poly hq ha0 ha hqn]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
  rw [show q ^ (n + 1) / a * x⁻¹ = q ^ (n + 1) / (a * x) by field_simp [ha0, hx], div_eq_mul_inv]
  ring

end ReciprocalIdentities

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness for `QAnalogue.polyQDeriv` over `ℚ`:
$D_{1/2}(X^2 + 3 X + 5) = (3 / 2) X + 3$. -/
theorem polyQDeriv_witness_pos :
    QAnalogue.polyQDeriv (1 / 2 : ℚ) ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.C 3 * Polynomial.X +
        Polynomial.C 5) =
      Polynomial.C (3 / 2 : ℚ) * Polynomial.X + Polynomial.C 3 := by
  rw [map_add, map_add, QAnalogue.polyQDeriv_X_pow,
    show Polynomial.C (3 : ℚ) * Polynomial.X = (3 : ℚ) • Polynomial.X from
      (Polynomial.smul_eq_C_mul (3 : ℚ)).symm,
    map_smul, QAnalogue.polyQDeriv_X, QAnalogue.polyQDeriv_C, Polynomial.smul_eq_C_mul]
  have h2 : QAnalogue.qInt (1 / 2 : ℚ) 2 = 3 / 2 := by
    rw [QAnalogue.qInt_def, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  rw [h2]; simp

/-- Positive non-vacuity witness for `QCalculus.eval_phi20Poly_eq_phi21Poly` at
$n = 2$, $q = 1 / 2$, $a = 3$, $x = 1$ over `ℚ`, confirming both sides equal $5$. -/
theorem eval_phi20Poly_eq_phi21Poly_witness_pos :
    (phi20Poly 2 (3 : ℚ) (1 / 2)).eval 1 =
      ((1 : ℚ) ^ 2 / (1 / 2 : ℚ) ^ (2 ^ 2)) * TauCeti.qPochhammer (3 : ℚ) (1 / 2) 2 *
        (phi21Poly 2 0 ((3 : ℚ)⁻¹ * (1 / 2 : ℚ) ^ (1 - (2 : ℤ))) (1 / 2)).eval
          ((1 / 2 : ℚ) ^ (2 + 1) / (3 * 1)) := by
  have ha : TauCeti.qPochhammer (3 : ℚ) (1 / 2) 2 ≠ 0 := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]; norm_num
  have hqn : TauCeti.qPochhammer (1 / 2 : ℚ) (1 / 2) 2 ≠ 0 := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]; norm_num
  exact eval_phi20Poly_eq_phi21Poly (by norm_num) (by norm_num) ha hqn (by norm_num)

/-- Negative sharpness witness for the $q^{-n^2}$ prefactor in
`QCalculus.eval_phi20Poly_eq_phi21Poly` at $n = 2$, $q = 1 / 2$, $a = 3$, $x = 1$ over `ℚ`:
replacing $q^{n^2} = (1 / 2)^4$ by $q^n = (1 / 2)^2$ produces $5 / 4 \ne 5$. -/
theorem eval_phi20Poly_ne_wrong_prefactor_witness_neg :
    (phi20Poly 2 (3 : ℚ) (1 / 2)).eval 1 ≠
      ((1 : ℚ) ^ 2 / (1 / 2 : ℚ) ^ 2) * TauCeti.qPochhammer (3 : ℚ) (1 / 2) 2 *
        (phi21Poly 2 0 ((3 : ℚ)⁻¹ * (1 / 2 : ℚ) ^ (1 - (2 : ℤ))) (1 / 2)).eval
          ((1 / 2 : ℚ) ^ (2 + 1) / (3 * 1)) := by
  rw [eval_phi20Poly_eq_phi21Poly_witness_pos]
  have hval : (phi21Poly 2 0 ((3 : ℚ)⁻¹ * (1 / 2 : ℚ) ^ (1 - (2 : ℤ))) (1 / 2)).eval
      ((1 / 2 : ℚ) ^ (2 + 1) / (3 * 1)) = 5 / 16 := by
    rw [phi21Poly_def, qHypergeomPoly_def]
    rw [show (∑ k ∈ Finset.range (2 + 1),
          Polynomial.monomial k (qHypergeomPolyCoeff 2 ![0]
            ![(3 : ℚ)⁻¹ * (1 / 2 : ℚ) ^ (1 - (2 : ℤ))] (1 / 2) k)).eval
          ((1 / 2 : ℚ) ^ (2 + 1) / (3 * 1)) =
        ∑ k ∈ Finset.range (2 + 1),
          (Polynomial.monomial k (qHypergeomPolyCoeff 2 ![0]
            ![(3 : ℚ)⁻¹ * (1 / 2 : ℚ) ^ (1 - (2 : ℤ))] (1 / 2) k)).eval
            ((1 / 2 : ℚ) ^ (2 + 1) / (3 * 1)) from
      map_sum (Polynomial.evalRingHom _) _ _]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.eval_monomial,
      qHypergeomPolyCoeff_def, Fin.prod_univ_one, Matrix.cons_val_zero, sub_self, zpow_zero,
      mul_one, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero_left]
    norm_num
  have hpoch : TauCeti.qPochhammer (3 : ℚ) (1 / 2) 2 = 1 := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]; norm_num
  rw [hval, hpoch]; norm_num

end Witnesses

end QCalculus
