module

public import PaperLib.Algebra.CharP.ArtinSchreier
public import Mathlib.Algebra.Polynomial.HasseDeriv

import Mathlib.FieldTheory.Finite.Basic
import PaperLib.Algebra.Polynomial.HasseDeriv
import TauCeti.Algebra.Polynomial.Expand

/-!
# Kloosterman Frobenius Trace Polynomials and Pole-Cleared Hasse Derivatives

This module develops the pole-cleared Kloosterman Frobenius trace polynomials $H(X)$ and
$\widetilde{H}(X) = X^{p^d - p^{d-1}} H(X)$ over commutative semirings and finite fields of
arbitrary prime characteristic $p$, their degree bounds, evaluations on $E^\times$,
characteristic-$p$ Artin–Schreier telescoping identities, and recursive pole-cleared
Hasse-derivative jets for $\widetilde{H}$ and $\widetilde{H}^j$.

## Main declarations

* `Polynomial.kloostermanTracePoly`, `Polynomial.kloostermanTracePoly_def`,
  `Polynomial.shiftedKloostermanTracePoly`, `Polynomial.shiftedKloostermanTracePoly_def`:
  pole-cleared Frobenius trace polynomials $H(X)$ and $\widetilde{H}(X)$ with `_def` expansions,
  `@[simp, grind =]` base cases, and `map_*` functoriality.
* `Polynomial.natDegree_kloostermanTracePoly_le`,
  `Polynomial.natDegree_shiftedKloostermanTracePoly_le`,
  `Polynomial.eval_zero_shiftedKloostermanTracePoly`: degree bounds and vanishing at $0$.
* `Polynomial.eval_kloostermanTracePoly`, `Polynomial.eval_shiftedKloostermanTracePoly`,
  `Polynomial.kloostermanTracePoly_pow_sub_shiftedKloostermanTracePoly`,
  `Polynomial.shiftedKloostermanTracePoly_pow_sub`: evaluations on $E^\times$ and
  characteristic-$p$ Artin–Schreier polynomial identities.
* `Polynomial.exists_X_pow_mul_hasseDeriv_shiftedKloostermanTracePoly_eq`,
  `Polynomial.exists_eval_eq_pow_mul_hasseDeriv_shiftedKloostermanTracePoly_pow`: pole-cleared
  Hasse-derivative polynomial jets of $\widetilde{H}$ and $\widetilde{H}^j$.
-/

@[expose] public section

namespace Polynomial

/-! ### Kloosterman trace polynomials and Artin–Schreier polynomial identities -/
section KloostermanTracePolySemiring
variable {R : Type*} [CommSemiring R]

/-- The pole-cleared Kloosterman Frobenius trace polynomial
$H(X) = \sum_{i = 0}^{d - 1} X^{p^{d - 1} - p^i} (a X^2 + b)^{p^i} \in R[X]$ over a commutative
semiring $R$. -/
noncomputable def kloostermanTracePoly (p d : ℕ) (a b : R) : R[X] :=
  ∑ i ∈ Finset.range d, X ^ (p ^ (d - 1) - p ^ i) * (C a * X ^ 2 + C b) ^ p ^ i

/-- Defining sum expansion of `Polynomial.kloostermanTracePoly`. -/
theorem kloostermanTracePoly_def (p d : ℕ) (a b : R) :
    kloostermanTracePoly p d a b =
      ∑ i ∈ Finset.range d, X ^ (p ^ (d - 1) - p ^ i) * (C a * X ^ 2 + C b) ^ p ^ i := rfl

/-- At $d = 0$, `Polynomial.kloostermanTracePoly` vanishes. -/
@[simp, grind =] theorem kloostermanTracePoly_zero_right (p : ℕ) (a b : R) :
    kloostermanTracePoly p 0 a b = 0 := by simp [kloostermanTracePoly_def]

/-- At $d = 1$, `Polynomial.kloostermanTracePoly` equals $a X^2 + b$. -/
@[simp, grind =] theorem kloostermanTracePoly_one_right (p : ℕ) (a b : R) :
    kloostermanTracePoly p 1 a b = C a * X ^ 2 + C b := by simp [kloostermanTracePoly_def]

/-- Ring homomorphisms commute with `Polynomial.kloostermanTracePoly`. -/
theorem map_kloostermanTracePoly {S : Type*} [CommSemiring S] (φ : R →+* S) (p d : ℕ) (a b : R) :
    (kloostermanTracePoly p d a b).map φ = kloostermanTracePoly p d (φ a) (φ b) := by
  simp [kloostermanTracePoly_def, Polynomial.map_sum]

/-- The shifted Kloosterman Frobenius trace polynomial
$\widetilde{H}(X) = X^{p^d - p^{d - 1}} H(X) \in R[X]$ over a commutative semiring $R$. -/
noncomputable def shiftedKloostermanTracePoly (p d : ℕ) (a b : R) : R[X] :=
  X ^ (p ^ d - p ^ (d - 1)) * kloostermanTracePoly p d a b

/-- Defining product expansion of `Polynomial.shiftedKloostermanTracePoly`. -/
theorem shiftedKloostermanTracePoly_def (p d : ℕ) (a b : R) :
    shiftedKloostermanTracePoly p d a b =
      X ^ (p ^ d - p ^ (d - 1)) * kloostermanTracePoly p d a b := rfl

/-- At $d = 0$, `Polynomial.shiftedKloostermanTracePoly` vanishes. -/
@[simp, grind =] theorem shiftedKloostermanTracePoly_zero_right (p : ℕ) (a b : R) :
    shiftedKloostermanTracePoly p 0 a b = 0 := by simp [shiftedKloostermanTracePoly_def]

/-- Ring homomorphisms commute with `Polynomial.shiftedKloostermanTracePoly`. -/
theorem map_shiftedKloostermanTracePoly {S : Type*} [CommSemiring S] (φ : R →+* S) (p d : ℕ)
    (a b : R) : (shiftedKloostermanTracePoly p d a b).map φ =
      shiftedKloostermanTracePoly p d (φ a) (φ b) := by
  simp [shiftedKloostermanTracePoly_def, map_kloostermanTracePoly]

private lemma natDegree_C_mul_X_sq_add_C_le (a b : R) : (C a * X ^ 2 + C b).natDegree ≤ 2 :=
  (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le a (X ^ 2)).trans (natDegree_X_pow_le 2)) (by rw [natDegree_C]; omega))

/-- For $p \ge 1$ and any $d \in \mathbb{N}$, `Polynomial.kloostermanTracePoly p d a b` has natural
degree at most $2 p^{d - 1}$. -/
theorem natDegree_kloostermanTracePoly_le {p : ℕ} (hp : 1 ≤ p) (d : ℕ) (a b : R) :
    (kloostermanTracePoly p d a b).natDegree ≤ 2 * p ^ (d - 1) := by
  rw [kloostermanTracePoly_def]; refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩; rw [Finset.mem_range] at hi
  have hpi : p ^ i ≤ p ^ (d - 1) := Nat.pow_le_pow_right hp (by omega)
  have hX := natDegree_X_pow_le (R := R) (p ^ (d - 1) - p ^ i)
  have hpow : ((C a * X ^ 2 + C b) ^ p ^ i).natDegree ≤ p ^ i * 2 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (natDegree_C_mul_X_sq_add_C_le a b))
  exact natDegree_mul_le.trans (by omega)

/-- For $p \ge 1$ and any $d \in \mathbb{N}$, `Polynomial.shiftedKloostermanTracePoly p d a b` has
natural degree at most $p^d + p^{d - 1}$. -/
theorem natDegree_shiftedKloostermanTracePoly_le {p : ℕ} (hp : 1 ≤ p) (d : ℕ) (a b : R) :
    (shiftedKloostermanTracePoly p d a b).natDegree ≤ p ^ d + p ^ (d - 1) := by
  rw [shiftedKloostermanTracePoly_def]
  have hpd : p ^ (d - 1) ≤ p ^ d := Nat.pow_le_pow_right hp (Nat.sub_le d 1)
  have hX := natDegree_X_pow_le (R := R) (p ^ d - p ^ (d - 1))
  have hk := natDegree_kloostermanTracePoly_le hp d a b
  exact natDegree_mul_le.trans (by omega)

/-- For $p \ge 2$ and $d \ge 1$, `Polynomial.shiftedKloostermanTracePoly p d a b` vanishes at
$0$. -/
@[simp] theorem eval_zero_shiftedKloostermanTracePoly {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (a b : R) : (shiftedKloostermanTracePoly p d a b).eval 0 = 0 := by
  have hlt : p ^ (d - 1) < p ^ d := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [shiftedKloostermanTracePoly_def, eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
end KloostermanTracePolySemiring
section KloostermanTracePolyEvalAndFrob

/-- Over a field $E$ of exponential characteristic $p$, for $d \ge 1$ and any $x \in E^\times$,
evaluating `Polynomial.kloostermanTracePoly p d a b` at $x$ yields
$x^{p^{d - 1}} \mathrm{Tr}_{p, d}(a x + b x^{-1})$. -/
theorem eval_kloostermanTracePoly {E : Type*} [Field E] (p : ℕ) [ExpChar E p] {d : ℕ}
    (hd : 1 ≤ d) (a b : E) {x : E} (hx : x ≠ 0) :
    (kloostermanTracePoly p d a b).eval x =
      x ^ p ^ (d - 1) * ExpChar.frobeniusTrace E p d (a * x + b * x⁻¹) := by
  rw [kloostermanTracePoly_def, eval_finsetSum, ExpChar.frobeniusTrace_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
  have hpi : p ^ i ≤ p ^ (d - 1) := Nat.pow_le_pow_right (expChar_pos E p) (by omega)
  simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X]
  have hrat : a * x + b * x⁻¹ = (a * x ^ 2 + b) * x⁻¹ := by
    rw [add_mul, sq, mul_assoc a, mul_assoc x, mul_inv_cancel₀ hx, mul_one]
  rw [hrat, mul_pow, inv_pow, show x ^ p ^ (d - 1) = x ^ (p ^ (d - 1) - p ^ i) * x ^ p ^ i by
    rw [← pow_add, Nat.sub_add_cancel hpi], mul_assoc, mul_left_comm (x ^ p ^ i),
    mul_inv_cancel₀ (pow_ne_zero _ hx), mul_one]

/-- Over a finite field $E$ of exponential characteristic $p$ and cardinality $|E| = p^d$, for any
$x \in E^\times$, evaluating `Polynomial.shiftedKloostermanTracePoly p d a b` at $x$ yields
$x \cdot \mathrm{Tr}_{p, d}(a x + b x^{-1})$. -/
theorem eval_shiftedKloostermanTracePoly {E : Type*} [Field E] [Fintype E] (p d : ℕ) [ExpChar E p]
    (hcard : Fintype.card E = p ^ d) (a b : E) {x : E} (hx : x ≠ 0) :
    (shiftedKloostermanTracePoly p d a b).eval x =
      x * ExpChar.frobeniusTrace E p d (a * x + b * x⁻¹) := by
  have hd : 1 ≤ d := by
    rcases eq_or_ne d 0 with rfl | _
    · have := Fintype.one_lt_card (α := E); simp [hcard] at this
    · omega
  have hpd : p ^ (d - 1) ≤ p ^ d := Nat.pow_le_pow_right (expChar_pos E p) (Nat.sub_le d 1)
  rw [shiftedKloostermanTracePoly_def, eval_mul, eval_pow, eval_X,
    eval_kloostermanTracePoly p hd a b hx, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hpd,
    ← hcard, FiniteField.pow_card]

/-- Unweighted Artin–Schreier telescoping identity in exponential characteristic $p$: for $d \ge 1$
and $g(X) = a X^2 + b$, $H(X)^p - \widetilde{H}(X) = g(X)^{p^d} - X^{p^d - 1} g(X)$. -/
theorem kloostermanTracePoly_pow_sub_shiftedKloostermanTracePoly {R : Type*} [CommRing R]
    (p : ℕ) [ExpChar R p] {d : ℕ} (hd : 1 ≤ d) (a b : R) :
    kloostermanTracePoly p d a b ^ p - shiftedKloostermanTracePoly p d a b =
      (C a * X ^ 2 + C b) ^ p ^ d - X ^ (p ^ d - 1) * (C a * X ^ 2 + C b) := by
  have hp : 1 ≤ p := expChar_pos R p
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  set g : R[X] := C a * X ^ 2 + C b
  have hshift : shiftedKloostermanTracePoly p (m + 1) a b =
      ∑ i ∈ Finset.range (m + 1), X ^ (p ^ (m + 1) - p ^ i) * g ^ p ^ i := by
    rw [shiftedKloostermanTracePoly_def, kloostermanTracePoly_def, Nat.add_sub_cancel,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
    have h1 : p ^ i ≤ p ^ m := Nat.pow_le_pow_right hp (by omega)
    have h2 : p ^ m ≤ p ^ (m + 1) := Nat.pow_le_pow_right hp (Nat.le_succ m)
    rw [← mul_assoc, ← pow_add, show p ^ (m + 1) - p ^ m + (p ^ m - p ^ i) = p ^ (m + 1) - p ^ i
      by omega]
  have hfrob : kloostermanTracePoly p (m + 1) a b ^ p =
      ∑ i ∈ Finset.range (m + 1), X ^ (p ^ (m + 1) - p ^ (i + 1)) * g ^ p ^ (i + 1) := by
    change frobenius R[X] p (kloostermanTracePoly p (m + 1) a b) = _
    rw [kloostermanTracePoly_def, Nat.add_sub_cancel, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [frobenius_def]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.sub_mul, ← pow_succ, ← pow_succ]
  rw [hfrob, hshift, Finset.sum_range_succ, Finset.sum_range_succ' _ m]
  simp only [Nat.sub_self, pow_zero, one_mul, pow_one]; abel

/-- Characteristic-$p$ Artin–Schreier polynomial identity for
`Polynomial.shiftedKloostermanTracePoly`: for $d \ge 1$, $Q = p^d$, and $g(X) = a X^2 + b$,
$\widetilde{H}(X)^p - X^{(p - 1) Q} \widetilde{H}(X) =
(X^{p - 1} g(X))^Q - X^{(p - 1) Q} (X^{Q - 1} g(X))$. -/
theorem shiftedKloostermanTracePoly_pow_sub {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    {d : ℕ} (hd : 1 ≤ d) (a b : R) :
    shiftedKloostermanTracePoly p d a b ^ p -
        X ^ ((p - 1) * p ^ d) * shiftedKloostermanTracePoly p d a b =
      (X ^ (p - 1) * (C a * X ^ 2 + C b)) ^ p ^ d -
        X ^ ((p - 1) * p ^ d) * (X ^ (p ^ d - 1) * (C a * X ^ 2 + C b)) := by
  have hexp : (p ^ d - p ^ (d - 1)) * p = (p - 1) * p ^ d := by
    have hp_pow : p ^ (d - 1) * p = p ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [Nat.sub_mul, hp_pow, Nat.sub_mul, one_mul, mul_comm]
  have hmul := congrArg ((X : R[X]) ^ ((p - 1) * p ^ d) * ·)
    (kloostermanTracePoly_pow_sub_shiftedKloostermanTracePoly p hd a b)
  rw [mul_sub, mul_sub, show (X : R[X]) ^ ((p - 1) * p ^ d) * kloostermanTracePoly p d a b ^ p =
      shiftedKloostermanTracePoly p d a b ^ p by
        rw [shiftedKloostermanTracePoly_def, mul_pow, ← pow_mul, hexp],
    show (X : R[X]) ^ ((p - 1) * p ^ d) * (C a * X ^ 2 + C b) ^ p ^ d =
      (X ^ (p - 1) * (C a * X ^ 2 + C b)) ^ p ^ d by rw [mul_pow, ← pow_mul]] at hmul
  exact hmul
end KloostermanTracePolyEvalAndFrob

/-! ### Pole-cleared Hasse derivatives in characteristic p -/
section HasseClearing
private lemma exists_X_pow_mul_hasseDeriv_rhs_eq {E : Type*} [Field E] {Q : ℕ} (a b : E) {k : ℕ}
    (hk1 : 1 ≤ k) (hkQ : k < Q) :
    ∃ E_k : E[X], E_k.natDegree ≤ 2 * k ∧
      X ^ (2 * k) * hasseDeriv k (X ^ (Q - 1) * (C a * X ^ 2 + C b)) = X ^ Q * E_k := by
  refine ⟨C (((Q + 1).choose k : E) * a) * X ^ (k + 1) +
    C (((Q - 1).choose k : E) * b) * X ^ (k - 1),
    (natDegree_add_le _ _).trans (max_le
      (((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)).trans (by omega))
      (((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)).trans (by omega))), ?_⟩
  have hexp : (X : E[X]) ^ (Q - 1) * (C a * X ^ 2 + C b) =
      monomial (Q + 1) a + monomial (Q - 1) b := by
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, mul_add, mul_left_comm, ← pow_add,
      show Q - 1 + 2 = Q + 1 by omega, mul_comm (X ^ (Q - 1))]
  rw [hexp, map_add, hasseDeriv_monomial, hasseDeriv_monomial, ← C_mul_X_pow_eq_monomial,
    ← C_mul_X_pow_eq_monomial, mul_add, mul_add]
  congr 1 <;> rw [mul_left_comm (X ^ (2 * k)), ← pow_add]
  · rw [show 2 * k + (Q + 1 - k) = Q + (k + 1) by omega, pow_add]; ring
  · rw [show 2 * k + (Q - 1 - k) = Q + (k - 1) by omega, pow_add]; ring

/-- Over a finite field $E$ of characteristic $p$ and cardinality $Q = |E| = p^d$, for every
$1 \le k < Q$ there exists $D_k \in E[X]$ of natural degree at most $2 k$ such that
$X^{2 k} \partial^{(k)} \widetilde{H}(X) = X^Q D_k(X)$. -/
theorem exists_X_pow_mul_hasseDeriv_shiftedKloostermanTracePoly_eq {E : Type*} [Field E]
    [Fintype E] (p d : ℕ) [Fact p.Prime] [CharP E p] (hcard : Fintype.card E = p ^ d) (a b : E)
    {k : ℕ} (hk1 : 1 ≤ k) (hkQ : k < Fintype.card E) :
    ∃ D : E[X], D.natDegree ≤ 2 * k ∧
      X ^ (2 * k) * hasseDeriv k (shiftedKloostermanTracePoly p d a b) =
        X ^ Fintype.card E * D := by
  have hd : 1 ≤ d := by
    rcases eq_or_ne d 0 with rfl | _
    · have := Fintype.one_lt_card (α := E); simp [hcard] at this
    · omega
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    set Q := Fintype.card E; set H_tilde := shiftedKloostermanTracePoly p d a b
    set g : E[X] := C a * X ^ 2 + C b
    have hid := shiftedKloostermanTracePoly_pow_sub p hd a b; rw [← hcard] at hid
    have hkp : k < p ^ d := hcard ▸ hkQ
    have hpow0 : hasseDeriv k ((X ^ (p - 1) * g) ^ Q) = 0 := by
      rw [hcard]
      exact hasseDeriv_pow_expChar_pow_eq_zero (Nat.not_dvd_of_pos_of_lt hk1 hkp) _
    have hexpX : (X : E[X]) ^ ((p - 1) * Q) = expand E (p ^ d) (X ^ (p - 1)) := by
      rw [hcard, map_pow, expand_X, ← pow_mul, mul_comm]
    have hderiv := congrArg (hasseDeriv k) hid
    rw [map_sub, map_sub, hpow0, zero_sub, hexpX,
      hasseDeriv_expand_mul hkp (X ^ (p - 1)) H_tilde,
      hasseDeriv_expand_mul hkp (X ^ (p - 1)) (X ^ (Q - 1) * g), ← hexpX] at hderiv
    obtain ⟨E_k, hE_deg, hE_eq⟩ := exists_X_pow_mul_hasseDeriv_rhs_eq a b hk1 hkQ
    have hrel : X ^ ((p - 1) * Q) * (X ^ (2 * k) * hasseDeriv k H_tilde) =
        X ^ (2 * k) * hasseDeriv k (H_tilde ^ p) + X ^ ((p - 1) * Q) * (X ^ Q * E_k) := by
      rw [← hE_eq]; linear_combination -X ^ (2 * k) * hderiv
    have hX_ne : (X : E[X]) ^ ((p - 1) * Q) ≠ 0 := pow_ne_zero _ X_ne_zero
    by_cases hdvd : p ∣ k
    · obtain ⟨m, rfl⟩ := hdvd
      have hm1 : 1 ≤ m := by rcases eq_or_ne m 0 with rfl | _ <;> [simp at hk1; omega]
      have hmk : m < p * m := by nlinarith
      obtain ⟨D_m, hDm_deg, hDm_eq⟩ := ih m hmk hm1 (hmk.trans hkQ)
      refine ⟨D_m ^ p + E_k, (natDegree_add_le _ _).trans
        (max_le (natDegree_pow_le.trans (by nlinarith)) hE_deg), mul_left_cancel₀ hX_ne ?_⟩
      rw [hrel, hasseDeriv_mul_pow_char (p := p) H_tilde m,
        show (X : E[X]) ^ (2 * (p * m)) * (hasseDeriv m H_tilde) ^ p =
          X ^ ((p - 1) * Q) * (X ^ Q * D_m ^ p) by
          rw [show 2 * (p * m) = 2 * m * p by ring, pow_mul, ← mul_pow, hDm_eq, mul_pow,
            ← pow_mul, show Q * p = (p - 1) * Q + Q by rw [mul_comm, Nat.sub_mul, one_mul,
              Nat.sub_add_cancel (Nat.le_mul_of_pos_left Q (by omega))], pow_add, mul_assoc]]
      ring
    · refine ⟨E_k, hE_deg, mul_left_cancel₀ hX_ne ?_⟩
      rw [hrel, hasseDeriv_pow_expChar_eq_zero hdvd, mul_zero, zero_add]

/-- Over a finite field $E$ of characteristic $p$ and cardinality $Q = |E| = p^d$, for every
$c \in E$, $j \in \mathbb{N}$, and $r < Q$, there exists $B \in E[X]$ of natural degree at most
$2 r + j$ such that $x^{2 r} (\partial^{(r)}(\widetilde{H}^j))(x) = B(x)$ whenever
$\widetilde{H}(x) = c x$. -/
theorem exists_eval_eq_pow_mul_hasseDeriv_shiftedKloostermanTracePoly_pow {E : Type*} [Field E]
    [Fintype E] (p d : ℕ) [Fact p.Prime] [CharP E p] (hcard : Fintype.card E = p ^ d)
    (a b c : E) :
    ∀ (j : ℕ) {r : ℕ}, r < Fintype.card E →
      ∃ B : E[X], B.natDegree ≤ 2 * r + j ∧
        ∀ x : E, (shiftedKloostermanTracePoly p d a b).eval x = c * x →
          x ^ (2 * r) * (hasseDeriv r (shiftedKloostermanTracePoly p d a b ^ j)).eval x = B.eval x
  | 0, r, _ => by
    rcases eq_or_ne r 0 with rfl | hr0
    · exact ⟨1, by simp, fun x _ ↦ by simp⟩
    · refine ⟨0, by simp, fun x _ ↦ ?_⟩
      rw [pow_zero, hasseDeriv_apply_one (k := r) (Nat.pos_of_ne_zero hr0), eval_zero, mul_zero]
  | j + 1, r, hrQ => by
    set Q := Fintype.card E; set H_tilde := shiftedKloostermanTracePoly p d a b
    have hstep (ij : ℕ × ℕ) : ∃ P_ij : E[X], ij ∈ Finset.antidiagonal r →
        P_ij.natDegree ≤ 2 * r + (j + 1) ∧
          ∀ x : E, H_tilde.eval x = c * x →
            x ^ (2 * r) * ((hasseDeriv ij.1 (H_tilde ^ j)).eval x *
              (hasseDeriv ij.2 H_tilde).eval x) = P_ij.eval x := by
      by_cases hij : ij ∈ Finset.antidiagonal r
      · rw [Finset.mem_antidiagonal] at hij
        obtain ⟨B₁, hB₁_deg, hB₁_eq⟩ :=
          exists_eval_eq_pow_mul_hasseDeriv_shiftedKloostermanTracePoly_pow p d hcard a b c j
            (r := ij.1) (by omega)
        rcases eq_or_ne ij.2 0 with h2 | h2
        · refine ⟨B₁ * (C c * X), fun _ ↦ ⟨natDegree_mul_le.trans ?_, fun x hx ↦ ?_⟩⟩
          · have := (natDegree_C_mul_le c X).trans natDegree_X_le; omega
          · rw [h2, hasseDeriv_zero', hx, show 2 * r = 2 * ij.1 by omega, ← mul_assoc,
              hB₁_eq x hx, eval_mul, eval_mul, eval_C, eval_X]
        · obtain ⟨D₂, hD₂_deg, hD₂_eq⟩ :=
            exists_X_pow_mul_hasseDeriv_shiftedKloostermanTracePoly_eq p d hcard a b
              (by omega : 1 ≤ ij.2) (by omega : ij.2 < Q)
          refine ⟨B₁ * (X * D₂), fun _ ↦ ⟨natDegree_mul_le.trans ?_, fun x hx ↦ ?_⟩⟩
          · have := natDegree_mul_le.trans (add_le_add (natDegree_X_le (R := E)) hD₂_deg); omega
          · have hev₂ := congrArg (eval x) hD₂_eq
            rw [eval_mul, eval_pow, eval_X, eval_mul, eval_pow, eval_X, FiniteField.pow_card]
              at hev₂
            rw [eval_mul, eval_mul, eval_X, ← hB₁_eq x hx, ← hev₂,
              show 2 * r = 2 * ij.1 + 2 * ij.2 by omega, pow_add]; ring
      · exact ⟨0, fun h ↦ (hij h).elim⟩
    choose P_fn hP using hstep
    refine ⟨∑ ij ∈ Finset.antidiagonal r, P_fn ij, (natDegree_sum_le _ _).trans ?_, fun x hx ↦ ?_⟩
    · rw [Finset.fold_max_le]; exact ⟨Nat.zero_le _, fun ij hij ↦ (hP ij hij).1⟩
    · rw [pow_succ, hasseDeriv_mul, eval_finsetSum, Finset.mul_sum, eval_finsetSum]
      exact Finset.sum_congr rfl fun ij hij ↦ by rw [eval_mul, (hP ij hij).2 x hx]
end HasseClearing

end Polynomial
