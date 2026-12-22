module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.PermutationPolynomial

import PaperLib.FieldTheory.Finite.SubfieldLattice
import TauCeti.FieldTheory.Finite.Four
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Wu–Yuan's Local-Method Permutation Criterion and Compositional Inverse

This module formalizes Wu and Yuan's local-method criterion and explicit compositional inverse
formula (Wu–Yuan, *Des. Codes Cryptogr.*, 2023, Theorem 3) for univariate polynomials over a
degree-$n$ finite field extension $E / F$ ($q = |F|$, $n = [E : F]$) built as linear combinations
of powers of norm-one twisted trace polynomials:

1. **Local-method polynomials and structure matrices (`FiniteField.localTraceCoeff`,
   `FiniteField.localTracePoly`, `FiniteField.localMethodPoly`, `FiniteField.localMethodD1`,
   `FiniteField.localMethodD2`)**: over any commutative ring $R$, the twisted trace coefficients
   $c_0(a) = 1$ and $c_{j + 1}(a) = a^{1 + \sum_{t = 0}^{j - 1} q^{n - 1 - t}}$, the $q$-linearized
   polynomial $A_a(X) = \sum_{j = 0}^{n - 1} c_j(a) X^{q^{n - 1 - j}}$, the local-method polynomial
   $f(X) = A_{a_0}(X)^{m_0} + \sum_{i = 1}^{n - 1} u_i A_{a_i}(X)^{m_i}$, and the $n \times n$
   structure matrices $D_1$ and $D_2$.
2. **Frobenius covariance and matrix-vector evaluation (`FiniteField.eval_localTracePoly_pow_card`,
   `FiniteField.eval_localTracePoly_pow_mul_pow_card_pow`,
   `FiniteField.localMethodD2_mulVec_pow`,
   `FiniteField.localMethodD1_mulVec_eval_localTracePoly_pow`)**: when $a \in E$ has relative norm
   $a^{\sum_{k = 0}^{n - 1} q^k} = 1$, evaluating $A_a(x)$ satisfies $A_a(x)^q = a^q A_a(x)$, its
   $m$-th power satisfies $(A_a(x)^m)^{q^r} = a^{m \sum_{j = 1}^r q^j} A_a(x)^m$, and the Frobenius
   orbits of $x$ and $f(x)$ satisfy $D_2 (x^{q^{n - 1 - j}})_j = (A_{a_i}(x))_i$ and
   $D_1 (A_{a_i}(x)^{m_i})_i = (f(x)^{q^r})_r$.
3. **Wu–Yuan's permutation criterion (`FiniteField.isPermutation_localMethodPoly_iff`)**: for
   $1 < n$, norm-one parameters $a_i$, and positive exponents $m_i > 0$, $f$ permutes $E$ if and
   only if $\gcd(\prod_i m_i, q - 1) = 1$ and $\det(D_1 D_2) \neq 0$, proved by decomposing
   $x \mapsto f(x)$ through the cardinality-$q$ Frobenius eigenspaces
   $S_i = \{z \in E : z^q = a_i^q z\}$ and $T_i = \{w \in E : w^q = a_i^{m_i q} w\}$ via Hilbert's
   Theorem 90.
4. **Wu–Yuan's explicit compositional inverse (`FiniteField.exists_pos_localMethodInvExp`,
   `FiniteField.localMethodInvPoly`, `FiniteField.eval_localMethodInvPoly_eval`,
   `FiniteField.eval_localMethodPoly_eval_inv`)**: existence of positive integer exponents
   $r_i, s_i > 0$ solving $m_i r_i \equiv 1 + s_i (q - 1) \pmod{q^n - 1}$, and proof that
   `localMethodInvPoly` is the two-sided evaluation inverse of `localMethodPoly` on $E$, together
   with concrete positive and negative witnesses on `GaloisField 2 2` over `ZMod 2`.

## Main declarations

* `FiniteField.localTraceCoeff`, `FiniteField.localTracePoly`, `FiniteField.localMethodPoly`,
  `FiniteField.localMethodD1`, `FiniteField.localMethodD2`: twisted trace polynomials, local-method
  polynomials, and structure matrices $D_1, D_2$.
* `FiniteField.isQLinearized_localTracePoly`, `FiniteField.localTracePoly_one_eq`,
  `FiniteField.localTracePoly_three`: $q$-linearized structure, untwisted trace specialization, and
  explicit cubic expansion.
* `FiniteField.eval_localTracePoly_pow_card`,
  `FiniteField.eval_localTracePoly_pow_mul_pow_card_pow`,
  `FiniteField.localMethodD2_mulVec_pow`,
  `FiniteField.localMethodD1_mulVec_eval_localTracePoly_pow`: Frobenius covariance and matrix-vector
  evaluation identities.
* `FiniteField.isPermutation_localMethodPoly_iff`,
  `FiniteField.isPermutation_localMethodPoly_iff_of_eq`: Wu–Yuan's permutation criterion.
* `FiniteField.exists_pos_localMethodInvExp`, `FiniteField.localMethodInvPoly`,
  `FiniteField.eval_localMethodInvPoly_eval`, `FiniteField.eval_localMethodPoly_eval_inv`:
  compositional inverse exponents, polynomial, and two-sided inverse theorems.
* `FiniteField.exists_isPermutation_localMethodPoly_galoisField_two_two`,
  `FiniteField.exists_not_isPermutation_localMethodPoly_galoisField_two_two`: concrete positive and
  negative witnesses on `GaloisField 2 2` over `ZMod 2`.

## References

* Sartaj Ul Hasan, Ramandeep Kaur, *Some new classes of permutation polynomials and their
  compositional inverses*, arXiv:2407.12688 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial

namespace FiniteField

/-! ### 1. Local-Method Polynomials and Structure Matrices -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The $j$-th twisted trace coefficient $c_j(a) \in R$ associated to base parameter $q$, degree
parameter $n$, and twist $a \in R$: $c_0(a) = 1$ and
$c_{j + 1}(a) = a^{1 + \sum_{t = 0}^{j - 1} q^{n - 1 - t}}$. -/
def localTraceCoeff (q n : ℕ) (a : R) : ℕ → R
  | 0 => 1
  | j + 1 => a ^ (1 + ∑ t ∈ Finset.range j, q ^ (n - 1 - t))

/-- Explicit match unfolding of `FiniteField.localTraceCoeff`. -/
theorem localTraceCoeff_def (q n : ℕ) (a : R) (j : ℕ) :
    localTraceCoeff q n a j =
      match j with
      | 0 => 1
      | j + 1 => a ^ (1 + ∑ t ∈ Finset.range j, q ^ (n - 1 - t)) := by
  cases j <;> rfl

/-- Successor unfolding of `FiniteField.localTraceCoeff`. -/
theorem localTraceCoeff_succ (q n : ℕ) (a : R) (j : ℕ) :
    localTraceCoeff q n a (j + 1) = a ^ (1 + ∑ t ∈ Finset.range j, q ^ (n - 1 - t)) := rfl

/-- At $j = 0$, `FiniteField.localTraceCoeff` equals $1$. -/
@[simp, grind =]
theorem localTraceCoeff_zero (q n : ℕ) (a : R) : localTraceCoeff q n a 0 = 1 := rfl

/-- At $j = 1$, `FiniteField.localTraceCoeff` equals $a$. -/
@[simp]
theorem localTraceCoeff_one (q n : ℕ) (a : R) : localTraceCoeff q n a 1 = a := by
  simp [localTraceCoeff_succ]

/-- At $n = 3$ and $j = 2$, `FiniteField.localTraceCoeff q 3 a 2` equals $a^{1 + q^2}$. -/
@[simp]
theorem localTraceCoeff_three_two (q : ℕ) (a : R) :
    localTraceCoeff q 3 a 2 = a ^ (1 + q ^ 2) := by
  simp [localTraceCoeff_succ]

/-- At $a = 1$, every coefficient `FiniteField.localTraceCoeff q n 1 j` equals $1$. -/
theorem localTraceCoeff_one_left (q n j : ℕ) : localTraceCoeff q n (1 : R) j = 1 := by
  cases j <;> simp [localTraceCoeff_succ]

/-- Wu–Yuan's $q$-linearized twisted trace polynomial
$A_a(X) = \sum_{j = 0}^{n - 1} c_j(a) X^{q^{n - 1 - j}} \in R[X]$. -/
noncomputable def localTracePoly (q n : ℕ) (a : R) : R[X] :=
  ∑ j ∈ Finset.range n, C (localTraceCoeff q n a j) * X ^ (q ^ (n - 1 - j))

/-- Definitional unfolding of `FiniteField.localTracePoly`. -/
theorem localTracePoly_def (q n : ℕ) (a : R) :
    localTracePoly q n a =
      ∑ j ∈ Finset.range n, C (localTraceCoeff q n a j) * X ^ (q ^ (n - 1 - j)) := rfl

/-- Evaluating `FiniteField.localTracePoly q n a` at $x \in R$. -/
@[simp, grind =]
theorem eval_localTracePoly (q n : ℕ) (a x : R) :
    (localTracePoly q n a).eval x =
      ∑ j ∈ Finset.range n, localTraceCoeff q n a j * x ^ (q ^ (n - 1 - j)) := by
  rw [localTracePoly_def, ← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_X_pow]

/-- For all $q, n \in \mathbb{N}$ and $a \in R$, `FiniteField.localTracePoly q n a` is
$q$-linearized. -/
theorem isQLinearized_localTracePoly (q n : ℕ) (a : R) :
    (localTracePoly q n a).IsQLinearized q := by
  rw [localTracePoly_def, ← Polynomial.mem_qLinearizedSubmodule]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [Polynomial.mem_qLinearizedSubmodule]
  exact Polynomial.IsQLinearized.C_mul_X_pow q (n - 1 - j) (localTraceCoeff q n a j)

/-- At $a = 1$, `FiniteField.localTracePoly q n 1` is the untwisted relative trace polynomial
$\sum_{k = 0}^{n - 1} X^{q^k}$. -/
theorem localTracePoly_one_eq (q n : ℕ) :
    localTracePoly q n (1 : R) = ∑ k ∈ Finset.range n, (X : R[X]) ^ (q ^ k) := by
  rw [localTracePoly_def]
  simp_rw [localTraceCoeff_one_left, map_one, one_mul]
  exact Finset.sum_range_reflect (fun k ↦ (X : R[X]) ^ (q ^ k)) n

/-- Explicit expansion of `FiniteField.localTracePoly` for cubic extensions ($n = 3$):
$A_a(X) = X^{q^2} + a X^q + a^{1 + q^2} X$. -/
theorem localTracePoly_three (q : ℕ) (a : R) :
    localTracePoly q 3 a = X ^ (q ^ 2) + C a * X ^ q + C (a ^ (1 + q ^ 2)) * X := by
  rw [localTracePoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Wu–Yuan's local-method polynomial
$f(X) = A_{a_0}(X)^{m_0} + \sum_{i = 1}^{n - 1} u_i A_{a_i}(X)^{m_i} \in R[X]$. -/
noncomputable def localMethodPoly (q n : ℕ) (a u : Fin n → R) (m : Fin n → ℕ) : R[X] :=
  ∑ i : Fin n, C (if (i : ℕ) = 0 then 1 else u i) * (localTracePoly q n (a i)) ^ (m i)

/-- Definitional unfolding of `FiniteField.localMethodPoly`. -/
theorem localMethodPoly_def (q n : ℕ) (a u : Fin n → R) (m : Fin n → ℕ) :
    localMethodPoly q n a u m =
      ∑ i : Fin n, C (if (i : ℕ) = 0 then 1 else u i) * (localTracePoly q n (a i)) ^ (m i) := rfl

/-- Evaluating `FiniteField.localMethodPoly q n a u m` at $x \in R$. -/
@[simp, grind =]
theorem eval_localMethodPoly (q n : ℕ) (a u : Fin n → R) (m : Fin n → ℕ) (x : R) :
    (localMethodPoly q n a u m).eval x =
      ∑ i : Fin n,
        (if (i : ℕ) = 0 then 1 else u i) * ((localTracePoly q n (a i)).eval x) ^ (m i) := by
  rw [localMethodPoly_def, ← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow]

/-- Wu–Yuan's first $n \times n$ structure matrix $D_1$, with entry
$(D_1)_{r, i} = \tilde{u}_i^{q^r} a_i^{m_i \sum_{j = 1}^r q^j}$ where $\tilde{u}_0 = 1$ and
$\tilde{u}_i = u_i$ for $i > 0$. -/
def localMethodD1 (q n : ℕ) (a u : Fin n → R) (m : Fin n → ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (r i : Fin n) ↦
    (if (i : ℕ) = 0 then 1 else u i) ^ (q ^ (r : ℕ)) *
      (a i) ^ (m i * ∑ j ∈ Finset.Icc 1 (r : ℕ), q ^ j)

/-- Definitional unfolding of `FiniteField.localMethodD1`. -/
theorem localMethodD1_def (q n : ℕ) (a u : Fin n → R) (m : Fin n → ℕ) :
    localMethodD1 q n a u m =
      Matrix.of fun (r i : Fin n) ↦
        (if (i : ℕ) = 0 then 1 else u i) ^ (q ^ (r : ℕ)) *
          (a i) ^ (m i * ∑ j ∈ Finset.Icc 1 (r : ℕ), q ^ j) := rfl

/-- Entrywise evaluation of `FiniteField.localMethodD1`. -/
@[simp, grind =]
theorem localMethodD1_apply (q n : ℕ) (a u : Fin n → R) (m : Fin n → ℕ) (r i : Fin n) :
    localMethodD1 q n a u m r i =
      (if (i : ℕ) = 0 then 1 else u i) ^ (q ^ (r : ℕ)) *
        (a i) ^ (m i * ∑ j ∈ Finset.Icc 1 (r : ℕ), q ^ j) := rfl

/-- Wu–Yuan's second $n \times n$ structure matrix $D_2$, with $(i, j)$-entry
`localTraceCoeff q n (a i) j`. -/
def localMethodD2 (q n : ℕ) (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦ localTraceCoeff q n (a i) (j : ℕ)

/-- Definitional unfolding of `FiniteField.localMethodD2`. -/
theorem localMethodD2_def (q n : ℕ) (a : Fin n → R) :
    localMethodD2 q n a = Matrix.of fun (i j : Fin n) ↦ localTraceCoeff q n (a i) (j : ℕ) := rfl

/-- Entrywise evaluation of `FiniteField.localMethodD2`. -/
@[simp, grind =]
theorem localMethodD2_apply (q n : ℕ) (a : Fin n → R) (i j : Fin n) :
    localMethodD2 q n a i j = localTraceCoeff q n (a i) (j : ℕ) := rfl

/-- Over any commutative ring $R$, multiplying `localMethodD2 q n a` by the reversed Frobenius
power vector $(x^{q^{n - 1 - j}})_{j \in \mathrm{Fin}\,n}$ evaluates the tuple of twisted trace
polynomials $(A_{a_i}(x))_{i \in \mathrm{Fin}\,n}$. -/
theorem localMethodD2_mulVec_pow (q n : ℕ) (a : Fin n → R) (x : R) :
    (localMethodD2 q n a).mulVec (fun j : Fin n ↦ x ^ (q ^ (n - 1 - (j : ℕ)))) =
      fun i : Fin n ↦ (localTracePoly q n (a i)).eval x := by
  ext i
  rw [Matrix.mulVec, dotProduct, eval_localTracePoly,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ localTraceCoeff q n (a i) j * x ^ (q ^ (n - 1 - j))) n]
  rfl

end CommRing

/-! ### 2. Frobenius Covariance and Matrix-Vector Evaluation -/

section FrobeniusCovariance

private lemma q_add_sum_Icc_mul (q r : ℕ) :
    q + (∑ j ∈ Finset.Icc 1 r, q ^ j) * q = ∑ j ∈ Finset.Icc 1 (r + 1), q ^ j := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : 1 ≤ r + 1 := by omega
    have h2 : 1 ≤ r + 2 := by omega
    rw [Finset.sum_Icc_succ_top h1, Finset.sum_Icc_succ_top h2, add_mul, ← add_assoc, ih,
      ← pow_succ]

private lemma pow_pow_eq_of_pow_eq_mul {M : Type*} [CommMonoid M] {w a : M} {q m : ℕ}
    (hw : w ^ q = a ^ (m * q) * w) (r : ℕ) :
    w ^ (q ^ r) = a ^ (m * ∑ j ∈ Finset.Icc 1 r, q ^ j) * w := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih, mul_pow, hw, ← mul_assoc, ← pow_mul, ← pow_add]
    congr 2
    rw [mul_assoc, ← mul_add, add_comm, q_add_sum_Icc_mul]

variable {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]

private lemma sum_pow_F_algebra (q r : ℕ) (hq : Nat.card F = q) {ι : Type*} (s : Finset ι)
    (g : ι → E) :
    (∑ i ∈ s, g i) ^ (q ^ r) = ∑ i ∈ s, (g i) ^ (q ^ r) := by
  subst hq
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  simpa only [TauCeti.FiniteField.frobeniusAlgHom_pow_apply] using
    map_sum (FiniteField.frobeniusAlgHom F E ^ r) g s

/-- Explicit-$(q, n)$ form of **Frobenius covariance** for `FiniteField.localTracePoly`: in a
finite field extension $E / F$ with $|F| = q$ and $[E : F] = n$, if
$a^{\sum_{k = 0}^{n - 1} q^k} = 1$, then $A_a(x)^q = a^q A_a(x)$ for every $x \in E$. -/
theorem eval_localTracePoly_pow_card_of_eq {q n : ℕ} (hq : Nat.card F = q)
    (hdim : Module.finrank F E = n) {a : E}
    (ha : a ^ (∑ k ∈ Finset.range n, q ^ k) = 1) (x : E) :
    ((localTracePoly q n a).eval x) ^ q = a ^ q * (localTracePoly q n a).eval x := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype E := Fintype.ofFinite E
  have _ : Module.Finite F E := Module.Finite.of_finite
  have hn_pos : 0 < n := hdim ▸ Module.finrank_pos
  have hcardE : Fintype.card E = q ^ n := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E), hq, hdim]
  have hpow_qn : ∀ z : E, z ^ (q ^ n) = z := fun z ↦ by
    rw [← hcardE]
    exact FiniteField.pow_card z
  rcases Nat.exists_eq_succ_of_ne_zero hn_pos.ne' with ⟨m, rfl⟩
  rw [eval_localTracePoly]
  have hpow_sum := sum_pow_F_algebra q 1 hq (Finset.range (m + 1))
    (fun j ↦ localTraceCoeff q (m + 1) a j * x ^ (q ^ (m + 1 - 1 - j)))
  simp only [pow_one] at hpow_sum
  rw [hpow_sum]
  simp_rw [mul_pow]
  rw [Finset.sum_range_succ', Finset.sum_range_succ, mul_add]
  have h_zero_term :
      (localTraceCoeff q (m + 1) a 0) ^ q * (x ^ (q ^ (m + 1 - 1 - 0))) ^ q =
        a ^ q * (localTraceCoeff q (m + 1) a m * x ^ (q ^ (m + 1 - 1 - m))) := by
    have hlast_coeff : a ^ q * localTraceCoeff q (m + 1) a m = 1 := by
      rcases m with _ | r
      · simp only [Finset.range_one, Finset.sum_singleton, pow_zero, pow_one] at ha
        simp [ha]
      · rw [localTraceCoeff_succ, ← pow_add]
        have hrefl : ∑ t ∈ Finset.range r, q ^ (r + 2 - 1 - t) =
            ∑ k ∈ Finset.range r, q ^ (k + 1 + 1) := by
          rw [← Finset.sum_range_reflect (fun k ↦ q ^ (k + 1 + 1)) r]
          exact Finset.sum_congr rfl fun t ht ↦ congrArg (q ^ ·) (by
            have := Finset.mem_range.mp ht; omega)
        have hexp : q + (1 + ∑ t ∈ Finset.range r, q ^ (r + 2 - 1 - t)) =
            ∑ k ∈ Finset.range (r + 2), q ^ k := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, pow_one, hrefl]; omega
        rw [hexp, ha]
    rw [localTraceCoeff_zero, one_pow, one_mul, show m + 1 - 1 - 0 = m by omega, ← pow_mul,
      ← pow_succ, hpow_qn, show m + 1 - 1 - m = 0 by omega, pow_zero, pow_one, ← mul_assoc,
      hlast_coeff, one_mul]
  rw [h_zero_term, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hk_exp : (x ^ (q ^ (m + 1 - 1 - (k + 1)))) ^ q = x ^ (q ^ (m + 1 - 1 - k)) := by
    rw [← pow_mul, ← pow_succ]; exact congrArg (x ^ ·) (congrArg (q ^ ·) (by omega))
  rw [hk_exp, ← mul_assoc]
  congr 1
  rcases k with _ | s
  · simp
  · rw [localTraceCoeff_succ, localTraceCoeff_succ, ← pow_mul, ← pow_add, Finset.sum_range_succ']
    have hsum_mul : (∑ i ∈ Finset.range s, q ^ (m + 1 - 1 - (i + 1))) * q =
        ∑ i ∈ Finset.range s, q ^ (m + 1 - 1 - i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← pow_succ]; exact congrArg (q ^ ·) (by have := Finset.mem_range.mp hi; omega)
    have hm0 : q ^ (m + 1 - 1 - 0) * q = q ^ (m + 1) := (pow_succ q m).symm
    have hshift : (1 + ((∑ i ∈ Finset.range s, q ^ (m + 1 - 1 - (i + 1))) + q ^ (m + 1 - 1 - 0))) *
        q = q + (∑ i ∈ Finset.range s, q ^ (m + 1 - 1 - i)) + q ^ (m + 1) := by
      calc (1 + ((∑ i ∈ Finset.range s, q ^ (m + 1 - 1 - (i + 1))) + q ^ (m + 1 - 1 - 0))) * q
          = q + (∑ i ∈ Finset.range s, q ^ (m + 1 - 1 - (i + 1))) * q +
              q ^ (m + 1 - 1 - 0) * q := by ring
        _ = q + (∑ i ∈ Finset.range s, q ^ (m + 1 - 1 - i)) + q ^ (m + 1) := by
            rw [hsum_mul, hm0]
    rw [hshift, pow_add, hpow_qn a, pow_add, pow_add, pow_add, pow_one]
    ring

/-- **Frobenius covariance** for `FiniteField.localTracePoly`: in a finite field extension $E / F$
with $q = |F|$ and $n = [E : F]$, if $a^{\sum_{k = 0}^{n - 1} q^k} = 1$, then
$A_a(x)^q = a^q A_a(x)$ for every $x \in E$. -/
theorem eval_localTracePoly_pow_card {a : E}
    (ha : a ^ (∑ k ∈ Finset.range (Module.finrank F E), Nat.card F ^ k) = 1) (x : E) :
    ((localTracePoly (Nat.card F) (Module.finrank F E) a).eval x) ^ Nat.card F =
      a ^ Nat.card F * (localTracePoly (Nat.card F) (Module.finrank F E) a).eval x :=
  eval_localTracePoly_pow_card_of_eq rfl rfl ha x

/-- Explicit-$(q, n)$ iterated Frobenius covariance for powers of `FiniteField.localTracePoly`:
under $a^{\sum_{k = 0}^{n - 1} q^k} = 1$, for all $m, r \in \mathbb{N}$ and $x \in E$,
$(A_a(x)^m)^{q^r} = a^{m \sum_{j = 1}^r q^j} A_a(x)^m$. -/
theorem eval_localTracePoly_pow_mul_pow_card_pow_of_eq {q n : ℕ} (hq : Nat.card F = q)
    (hdim : Module.finrank F E = n) {a : E}
    (ha : a ^ (∑ k ∈ Finset.range n, q ^ k) = 1) (m r : ℕ) (x : E) :
    (((localTracePoly q n a).eval x) ^ m) ^ (q ^ r) =
      a ^ (m * ∑ j ∈ Finset.Icc 1 r, q ^ j) * ((localTracePoly q n a).eval x) ^ m := by
  refine pow_pow_eq_of_pow_eq_mul ?_ r
  rw [← pow_mul, mul_comm m q, pow_mul, eval_localTracePoly_pow_card_of_eq hq hdim ha x, mul_pow,
    ← pow_mul, mul_comm q m]

/-- Iterated Frobenius covariance for powers of `FiniteField.localTracePoly`: in $E / F$ with
$q = |F|$ and $n = [E : F]$, if $a^{\sum_{k = 0}^{n - 1} q^k} = 1$, then for all
$m, r \in \mathbb{N}$ and $x \in E$, $(A_a(x)^m)^{q^r} = a^{m \sum_{j = 1}^r q^j} A_a(x)^m$. -/
theorem eval_localTracePoly_pow_mul_pow_card_pow {a : E}
    (ha : a ^ (∑ k ∈ Finset.range (Module.finrank F E), Nat.card F ^ k) = 1)
    (m r : ℕ) (x : E) :
    (((localTracePoly (Nat.card F) (Module.finrank F E) a).eval x) ^ m) ^ (Nat.card F ^ r) =
      a ^ (m * ∑ j ∈ Finset.Icc 1 r, Nat.card F ^ j) *
        ((localTracePoly (Nat.card F) (Module.finrank F E) a).eval x) ^ m :=
  eval_localTracePoly_pow_mul_pow_card_pow_of_eq rfl rfl ha m r x

/-- Explicit-$(q, n)$ matrix-vector evaluation identity for `FiniteField.localMethodD1`: under
$a_i^{\sum_{k = 0}^{n - 1} q^k} = 1$, multiplying `localMethodD1 q n a u m` by
$(A_{a_i}(x)^{m_i})_{i \in \mathrm{Fin}\,n}$ yields the Frobenius orbit
$(f(x)^{q^r})_{r \in \mathrm{Fin}\,n}$. -/
theorem localMethodD1_mulVec_eval_localTracePoly_pow_of_eq {q n : ℕ} (hq : Nat.card F = q)
    (hdim : Module.finrank F E = n) {a : Fin n → E} (u : Fin n → E) (m : Fin n → ℕ)
    (ha : ∀ i : Fin n, a i ^ (∑ k ∈ Finset.range n, q ^ k) = 1) (x : E) :
    (localMethodD1 q n a u m).mulVec
        (fun i : Fin n ↦ ((localTracePoly q n (a i)).eval x) ^ (m i)) =
      fun r : Fin n ↦ ((localMethodPoly q n a u m).eval x) ^ (q ^ (r : ℕ)) := by
  ext r
  rw [Matrix.mulVec, dotProduct, eval_localMethodPoly, sum_pow_F_algebra q (r : ℕ) hq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, eval_localTracePoly_pow_mul_pow_card_pow_of_eq hq hdim (ha i) (m i) (r : ℕ) x,
    localMethodD1_apply, mul_assoc]

/-- Matrix-vector evaluation identity for `FiniteField.localMethodD1` with $q = |F|$ and
$n = [E : F]$. -/
theorem localMethodD1_mulVec_eval_localTracePoly_pow
    {a : Fin (Module.finrank F E) → E} (u : Fin (Module.finrank F E) → E)
    (m : Fin (Module.finrank F E) → ℕ)
    (ha : ∀ i : Fin (Module.finrank F E),
      a i ^ (∑ k ∈ Finset.range (Module.finrank F E), Nat.card F ^ k) = 1)
    (x : E) :
    (localMethodD1 (Nat.card F) (Module.finrank F E) a u m).mulVec
        (fun i : Fin (Module.finrank F E) ↦
          ((localTracePoly (Nat.card F) (Module.finrank F E) (a i)).eval x) ^ (m i)) =
      fun r : Fin (Module.finrank F E) ↦
        ((localMethodPoly (Nat.card F) (Module.finrank F E) a u m).eval x) ^
          (Nat.card F ^ (r : ℕ)) :=
  localMethodD1_mulVec_eval_localTracePoly_pow_of_eq rfl rfl u m ha x

end FrobeniusCovariance

/-! ### 3. Wu–Yuan's Permutation Criterion -/

section PermutationCriterion

private lemma bijective_pi_congr {ι : Type*} {A B : ι → Type*}
    [∀ i, Finite (B i)] (z₀ : ∀ i, A i)
    (hcard : ∀ i, Nat.card (A i) = Nat.card (B i)) (f : ∀ i, A i → B i) :
    Function.Bijective (fun (g : ∀ i, A i) i ↦ f i (g i)) ↔ ∀ i, Function.Bijective (f i) := by
  classical
  refine ⟨fun h i ↦ (Nat.bijective_iff_injective_and_card (f i)).mpr ⟨fun a₁ a₂ ha ↦ ?_, hcard i⟩,
    fun hf ↦ ⟨fun g₁ g₂ hg ↦ funext fun i ↦ (hf i).1 (congrFun hg i), fun g ↦ ?_⟩⟩
  · have heq : (fun j ↦ f j (Function.update z₀ i a₁ j)) =
        (fun j ↦ f j (Function.update z₀ i a₂ j)) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simpa using ha
      · simp [hj]
    simpa using congrFun (h.1 heq) i
  · choose g hg using fun i ↦ (hf i).2 (g i)
    exact ⟨g, funext hg⟩

private lemma det_ne_zero_of_mulVec_eq_pow_of_surjective {K : Type*} [Field K] [Finite K]
    {q n : ℕ} (hq : 1 < q) (hn : 0 < n) (hcardK : Nat.card K = q ^ n)
    {D : Matrix (Fin n) (Fin n) K} {α : Type*} {v : α → Fin n → K} {Φ : α → K}
    (hsurj : Function.Surjective Φ)
    (hmul : ∀ w : α, D.mulVec (v w) = fun r : Fin n ↦ (Φ w) ^ (q ^ (r : ℕ))) :
    D.det ≠ 0 := by
  let _ : Fintype K := Fintype.ofFinite K
  intro hdet0
  obtain ⟨c, hc_ne, hc_vec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
  let p : K[X] := ∑ r : Fin n, monomial (r : ℕ) (c r)
  have hp_ne : p ≠ 0 := fun hp0 ↦ hc_ne <| funext fun r ↦ by
    simpa [p, Finsupp.single_apply, Fin.val_inj] using
      congrArg (fun f : K[X] ↦ f.coeff (r : ℕ)) hp0
  have hp_deg : p.natDegree < n := by
    refine (natDegree_sum_le Finset.univ fun r : Fin n ↦ monomial (r : ℕ) (c r)).trans_lt ?_
    rw [Finset.fold_max_lt]
    exact ⟨hn, fun r _ ↦ (natDegree_monomial_le (c r)).trans_lt r.isLt⟩
  let L : K[X] := Polynomial.qLinearizedMap K q p
  have hL_ne : L ≠ 0 := (Polynomial.qLinearizedMap_eq_zero_iff hq).not.mpr hp_ne
  have hL_deg : L.natDegree < Fintype.card K := by
    rw [Polynomial.natDegree_qLinearizedMap hq hp_ne, ← Nat.card_eq_fintype_card, hcardK]
    exact (Nat.pow_lt_pow_iff_right hq).mpr hp_deg
  have hL_eval : ∀ y : K, L.eval y = 0 := fun y ↦ by
    obtain ⟨w, rfl⟩ := hsurj y
    have hL_sum : L.eval (Φ w) = ∑ r : Fin n, c r * (Φ w) ^ (q ^ (r : ℕ)) := by
      simp only [L, p, map_sum, Polynomial.qLinearizedMap_monomial]
      rw [← coe_evalRingHom, map_sum]
      simp only [coe_evalRingHom, eval_monomial]
    rw [hL_sum]
    change c ⬝ᵥ (fun r : Fin n ↦ (Φ w) ^ (q ^ (r : ℕ))) = 0
    rw [← hmul w, Matrix.dotProduct_mulVec, hc_vec, zero_dotProduct]
  exact hL_ne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero L Function.injective_id hL_eval hL_deg)

variable {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]

/-- Given a unit $\beta \in E^\times$, scaling `algebraMap F E` by $\beta$ identifies $F$
bijectively with the Frobenius eigenspace $\{z \in E : z^{|F|} = \beta^{|F| - 1} z\}$. -/
private noncomputable def frobeniusEigenspaceEquiv (β : Eˣ) :
    F ≃ {z : E // z ^ Nat.card F = (β : E) ^ (Nat.card F - 1) * z} :=
  Equiv.ofBijective
    (fun c ↦
      ⟨(β : E) * algebraMap F E c, by
        let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
        let _ : Fintype F := Fintype.ofFinite F
        have hq : 1 ≤ Nat.card F := Finite.one_lt_card.le
        rw [mul_pow, Nat.card_eq_fintype_card, ← map_pow, FiniteField.pow_card,
          ← Nat.card_eq_fintype_card, ← mul_assoc]
        congr 1
        conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ]⟩)
    (by
      let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
      refine ⟨fun c₁ c₂ h ↦ (algebraMap F E).injective
        (mul_left_cancel₀ β.ne_zero (congrArg Subtype.val h)), fun z ↦ ?_⟩
      have hmem : (↑β⁻¹ : E) * z.val ∈ Set.range (algebraMap F E) := by
        rw [← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap]
        have hq : 1 ≤ Nat.card F := Finite.one_lt_card.le
        have hβ : (β : E) ^ Nat.card F = (β : E) * (β : E) ^ (Nat.card F - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ']
        rw [mul_pow, z.property, Units.val_inv_eq_inv_val, inv_pow, hβ]
        field_simp [β.ne_zero]
      obtain ⟨c, hc⟩ := hmem
      refine ⟨c, Subtype.ext ?_⟩
      change (β : E) * algebraMap F E c = z.val
      rw [hc]
      simp)

private lemma exists_units_pow_card_sub_one_of_sum_pow_eq_one {q n : ℕ} (hq : Nat.card F = q)
    (hdim : Module.finrank F E = n) {a : E} (ha : a ^ (∑ k ∈ Finset.range n, q ^ k) = 1) :
    ∃ b : Eˣ, (b : E) ^ (q - 1) = a := by
  subst hq; subst hdim
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hq_gt1 : 1 < Nat.card F := Finite.one_lt_card
  have hgeom_int : (((∑ k ∈ Finset.range (Module.finrank F E), Nat.card F ^ k) *
      (Nat.card F - 1) : ℕ) : ℤ) =
        ((Nat.card F ^ Module.finrank F E - 1 : ℕ) : ℤ) := by
    have hpow_ge1 : 1 ≤ Nat.card F ^ Module.finrank F E :=
      Nat.one_le_pow _ _ (zero_lt_one.trans hq_gt1)
    rw [Nat.cast_mul, Nat.cast_sub hq_gt1.le, Nat.cast_sub hpow_ge1, Nat.cast_one]
    simpa using geom_sum_mul (Nat.card F : ℤ) (Module.finrank F E)
  have hgeom : (∑ k ∈ Finset.range (Module.finrank F E), Nat.card F ^ k) * (Nat.card F - 1) =
      Nat.card E - 1 := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := E)]
    exact Int.ofNat.inj hgeom_int
  have hdiv : (Nat.card E - 1) / (Nat.card F - 1) =
      ∑ k ∈ Finset.range (Module.finrank F E), Nat.card F ^ k := by
    rw [← hgeom, Nat.mul_div_cancel _ (by omega)]
  have hnorm : Algebra.norm F a = 1 := by
    apply (algebraMap F E).injective
    rw [map_one, FiniteField.algebraMap_norm_eq_pow, hdiv, ha]
  exact (FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one a).mp hnorm

private lemma bijective_triple_iff_of_card_eq {A B C D : Type*} [Finite B] [Finite C]
    (hAB : Nat.card A = Nat.card B) (hBC : Nat.card B = Nat.card C)
    (hCD : Nat.card C = Nat.card D) {ψ : A → B} {p : B → C} {φ : C → D} :
    Function.Bijective (φ ∘ p ∘ ψ) ↔
      Function.Bijective ψ ∧ Function.Bijective p ∧ Function.Bijective φ := by
  refine ⟨fun hcomp ↦ ?_, fun ⟨hψ, hp, hφ⟩ ↦ hφ.comp (hp.comp hψ)⟩
  have hψ_inj : Function.Injective ψ := fun x y hxy ↦
    hcomp.1 (by simp [Function.comp_apply, hxy])
  have hψ : Function.Bijective ψ :=
    (Nat.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hAB⟩
  let eψ : A ≃ B := Equiv.ofBijective ψ hψ
  have hφp : Function.Bijective (φ ∘ p) := by
    have heq : φ ∘ p = (φ ∘ p ∘ ψ) ∘ eψ.symm := by
      ext b
      change φ (p b) = φ (p (eψ (eψ.symm b)))
      rw [eψ.apply_symm_apply]
    rw [heq]
    exact hcomp.comp eψ.symm.bijective
  have hp_inj : Function.Injective p := fun x y hxy ↦ hφp.1 (congrArg φ hxy)
  have hp : Function.Bijective p :=
    (Nat.bijective_iff_injective_and_card p).mpr ⟨hp_inj, hBC⟩
  have hφ_surj : Function.Surjective φ := hφp.2.of_comp
  have hφ : Function.Bijective φ :=
    (Nat.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, hCD⟩
  exact ⟨hψ, hp, hφ⟩

/-- Explicit-$(q, n)$ form of **Wu–Yuan's local-method permutation criterion** (Wu–Yuan, 2023,
Theorem 3): in a finite field extension $E / F$ with $|F| = q$ and $[E : F] = n > 1$, if
$a_i^{\sum_{k = 0}^{n - 1} q^k} = 1$ and $m_i > 0$ for every $i \in \mathrm{Fin}\,n$, then
`localMethodPoly q n a u m` permutes $E$ if and only if
$\gcd(\prod_i m_i, q - 1) = 1$ and $\det(D_1 D_2) \neq 0$. -/
theorem isPermutation_localMethodPoly_iff_of_eq {q n : ℕ} (hq : Nat.card F = q)
    (hdim : Module.finrank F E = n) (hn : 1 < n) {a u : Fin n → E} {m : Fin n → ℕ}
    (ha : ∀ i : Fin n, a i ^ (∑ k ∈ Finset.range n, q ^ k) = 1)
    (hm : ∀ i : Fin n, 0 < m i) :
    (localMethodPoly q n a u m).IsPermutation ↔
      (∏ i : Fin n, m i).Coprime (q - 1) ∧
        (localMethodD1 q n a u m * localMethodD2 q n a).det ≠ 0 := by
  classical
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype E := Fintype.ofFinite E
  have hq_gt1 : 1 < q := hq ▸ Finite.one_lt_card
  have hcardE : Nat.card E = q ^ n := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := E), hq, hdim]
  choose b hb using fun i : Fin n ↦ exists_units_pow_card_sub_one_of_sum_pow_eq_one hq hdim (ha i)
  let β : Fin n → Eˣ := fun i ↦ b i ^ q
  have hβ_pow : ∀ i : Fin n, (β i : E) ^ (q - 1) = (a i) ^ q := fun i ↦ by
    change ((b i : E) ^ q) ^ (q - 1) = (a i) ^ q; rw [← pow_mul, mul_comm, pow_mul, hb i]
  have hβm_pow : ∀ i : Fin n, ((β i ^ m i : Eˣ) : E) ^ (q - 1) = (a i) ^ (m i * q) := fun i ↦ by
    rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm (m i), pow_mul, hβ_pow i, ← pow_mul,
      mul_comm q]
  let S : Fin n → Type _ := fun i ↦ {z : E // z ^ q = (a i) ^ q * z}
  let T : Fin n → Type _ := fun i ↦ {w : E // w ^ q = (a i) ^ (m i * q) * w}
  have _ : ∀ i, Finite (S i) := fun _ ↦ Subtype.finite
  have _ : ∀ i, Finite (T i) := fun _ ↦ Subtype.finite
  let eS : ∀ i : Fin n, F ≃ S i := fun i ↦
    (frobeniusEigenspaceEquiv (β i)).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [hq, hβ_pow i])
  let eT : ∀ i : Fin n, F ≃ T i := fun i ↦
    (frobeniusEigenspaceEquiv (β i ^ m i)).trans
      (Equiv.subtypeEquivRight fun _ ↦ by rw [hq, hβm_pow i])
  have hcardS : ∀ i : Fin n, Nat.card (S i) = q := fun i ↦ by rw [← Nat.card_congr (eS i), hq]
  have hcardT : ∀ i : Fin n, Nat.card (T i) = q := fun i ↦ by rw [← Nat.card_congr (eT i), hq]
  have hcardPiS : Nat.card (∀ i : Fin n, S i) = q ^ n := by rw [Nat.card_pi]; simp_rw [hcardS]; simp
  have hcardPiT : Nat.card (∀ i : Fin n, T i) = q ^ n := by rw [Nat.card_pi]; simp_rw [hcardT]; simp
  let zeroS : ∀ i : Fin n, S i := fun i ↦ ⟨0, by rw [zero_pow (by omega), mul_zero]⟩
  let Ψ : E → ∀ i : Fin n, S i := fun x i ↦
    ⟨(localTracePoly q n (a i)).eval x, eval_localTracePoly_pow_card_of_eq hq hdim (ha i) x⟩
  let P_coord : ∀ i : Fin n, S i → T i := fun i z ↦
    ⟨z.val ^ m i, by
      rw [← pow_mul, mul_comm (m i) q, pow_mul, z.property, mul_pow, ← pow_mul, mul_comm q (m i)]⟩
  let P : (∀ i : Fin n, S i) → (∀ i : Fin n, T i) := fun z i ↦ P_coord i (z i)
  let Φ : (∀ i : Fin n, T i) → E := fun w ↦
    ∑ i : Fin n, (if (i : ℕ) = 0 then 1 else u i) * (w i).val
  have hcomp_eq : (fun x : E ↦ (localMethodPoly q n a u m).eval x) = Φ ∘ P ∘ Ψ := by
    ext x; simp [Φ, P, P_coord, Ψ]
  have hΨ_iff : Function.Bijective Ψ ↔ (localMethodD2 q n a).det ≠ 0 := by
    refine ⟨fun hΨ hdet0 ↦ ?_, fun hdet ↦ ?_⟩
    · obtain ⟨c, hc_ne, hc_vec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
      have hex_i : ∃ i₀ : Fin n, c i₀ ≠ 0 := by by_contra! hall; exact hc_ne (funext hall)
      obtain ⟨i₀, hci₀⟩ := hex_i
      have _ : Nontrivial (S i₀) :=
        Finite.one_lt_card_iff_nontrivial.mp (by rw [hcardS i₀]; exact hq_gt1)
      obtain ⟨z₀, hz₀_ne⟩ := exists_ne (zeroS i₀)
      let target : ∀ i : Fin n, S i := fun i ↦ if h : i = i₀ then h ▸ z₀ else zeroS i
      obtain ⟨x, hx⟩ := hΨ.2 target
      have hdot_zero : c ⬝ᵥ (fun i : Fin n ↦ (Ψ x i).val) = 0 := by
        change c ⬝ᵥ (fun i : Fin n ↦ (localTracePoly q n (a i)).eval x) = 0
        rw [← localMethodD2_mulVec_pow, Matrix.dotProduct_mulVec, hc_vec, zero_dotProduct]
      have hdot_ne : c ⬝ᵥ (fun i : Fin n ↦ (Ψ x i).val) ≠ 0 := by
        rw [hx, dotProduct, Finset.sum_eq_single i₀]
        · simp only [target, dite_eq_left rfl]
          exact mul_ne_zero hci₀ fun h0 ↦ hz₀_ne (Subtype.ext h0)
        · intro i _ hi; simp [target, zeroS, hi]
        · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
      exact hdot_ne hdot_zero
    · rw [Nat.bijective_iff_injective_and_card]
      refine ⟨fun x₁ x₂ hx ↦ ?_, hcardE.trans hcardPiS.symm⟩
      have hmul0 : (localMethodD2 q n a).mulVec
          (fun j : Fin n ↦ (x₁ - x₂) ^ (q ^ (n - 1 - (j : ℕ)))) = 0 := by
        rw [localMethodD2_mulVec_pow]; ext i
        have hqL : (localTracePoly q n (a i)).IsQLinearized (Nat.card F) :=
          hq ▸ isQLinearized_localTracePoly q n (a i)
        rw [Pi.zero_apply, hqL.eval_sub, sub_eq_zero]; exact congrArg Subtype.val (congrFun hx i)
      have hlast := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul0) ⟨n - 1, by omega⟩
      simpa [show n - 1 - (n - 1) = 0 by omega, sub_eq_zero] using hlast
  have hP_iff : Function.Bijective P ↔ (∏ i : Fin n, m i).Coprime (q - 1) := by
    rw [Nat.coprime_prod_left_iff,
      bijective_pi_congr zeroS (fun i ↦ (hcardS i).trans (hcardT i).symm) P_coord]
    simp only [Finset.mem_univ, forall_true_left]
    refine forall_congr' fun i ↦ ?_
    have hconj : (fun c : F ↦ c ^ m i) = (eT i).symm ∘ P_coord i ∘ eS i := by
      ext c; apply (eT i).injective
      rw [Function.comp_apply, Function.comp_apply, (eT i).apply_symm_apply]
      apply Subtype.ext
      change ((β i ^ m i : Eˣ) : E) * algebraMap F E (c ^ m i) =
        ((β i : E) * algebraMap F E c) ^ m i
      rw [Units.val_pow_eq_pow_val, map_pow, mul_pow]
    have hbij_pow : Function.Bijective (P_coord i) ↔ Function.Bijective (fun c : F ↦ c ^ m i) := by
      rw [hconj]
      exact ⟨fun h ↦ (eT i).symm.bijective.comp (h.comp (eS i).bijective), fun h ↦ by
        simpa [Function.comp_def] using ((eT i).bijective.comp h).comp (eS i).symm.bijective⟩
    rw [hbij_pow, ← hq, ← FiniteField.isPermutation_X_pow_iff (hm i), Polynomial.isPermutation_iff]
    simp
  have hΦ_mulVec : ∀ w : ∀ i : Fin n, T i,
      (localMethodD1 q n a u m).mulVec (fun i : Fin n ↦ (w i).val) =
        fun r : Fin n ↦ (Φ w) ^ (q ^ (r : ℕ)) := fun w ↦ by
    ext r; rw [Matrix.mulVec, dotProduct]
    change ∑ i : Fin n, localMethodD1 q n a u m r i * (w i).val =
      (∑ i : Fin n, (if (i : ℕ) = 0 then 1 else u i) * (w i).val) ^ (q ^ (r : ℕ))
    rw [sum_pow_F_algebra q (r : ℕ) hq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, pow_pow_eq_of_pow_eq_mul (w i).property (r : ℕ), localMethodD1_apply, mul_assoc]
  have hΦ_iff : Function.Bijective Φ ↔ (localMethodD1 q n a u m).det ≠ 0 :=
    ⟨fun hΦ ↦ det_ne_zero_of_mulVec_eq_pow_of_surjective hq_gt1 (zero_lt_one.trans hn) hcardE
      hΦ.2 hΦ_mulVec, fun hdet ↦ (Nat.bijective_iff_injective_and_card Φ).mpr ⟨fun w₁ w₂ hw ↦ by
        let diffT : ∀ i : Fin n, T i := fun i ↦ ⟨(w₁ i).val - (w₂ i).val, by
          have hsub := TauCeti.FiniteField.sub_pow_natCard F E (w₁ i).val (w₂ i).val
          rw [hq] at hsub; rw [hsub, (w₁ i).property, (w₂ i).property, ← mul_sub]⟩
        have hΦ_diff : Φ diffT = 0 := by
          have hsplit : Φ diffT = Φ w₁ - Φ w₂ := by simp only [Φ, diffT, mul_sub, sum_sub_distrib]
          rw [hsplit, hw, sub_self]
        have hmul0 : (localMethodD1 q n a u m).mulVec (fun i : Fin n ↦ (diffT i).val) = 0 := by
          rw [hΦ_mulVec diffT, hΦ_diff]; ext r
          exact zero_pow (pow_pos (zero_lt_one.trans hq_gt1) (r : ℕ)).ne'
        ext i; exact sub_eq_zero.mp (congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul0) i),
      hcardPiT.trans hcardE.symm⟩⟩
  rw [Polynomial.isPermutation_iff, hcomp_eq,
    bijective_triple_iff_of_card_eq (hcardE.trans hcardPiS.symm) (hcardPiS.trans hcardPiT.symm)
      (hcardPiT.trans hcardE.symm),
    hΨ_iff, hP_iff, hΦ_iff, Matrix.det_mul, mul_ne_zero_iff]
  tauto

/-- **Wu–Yuan's local-method permutation criterion** (Wu–Yuan, *Des. Codes Cryptogr.*, 2023,
Theorem 3): in a finite field extension $E / F$ with $q = |F|$ and $n = [E : F] > 1$, if
$a_i^{\sum_{k = 0}^{n - 1} q^k} = 1$ and $m_i > 0$ for every $i \in \mathrm{Fin}\,n$, then
`localMethodPoly q n a u m` is a permutation polynomial of $E$ if and only if
$\gcd(\prod_i m_i, q - 1) = 1$ and $\det(D_1 D_2) \neq 0$. -/
theorem isPermutation_localMethodPoly_iff (hn : 1 < Module.finrank F E)
    {a u : Fin (Module.finrank F E) → E} {m : Fin (Module.finrank F E) → ℕ}
    (ha : ∀ i : Fin (Module.finrank F E),
      a i ^ (∑ k ∈ Finset.range (Module.finrank F E), Nat.card F ^ k) = 1)
    (hm : ∀ i : Fin (Module.finrank F E), 0 < m i) :
    (localMethodPoly (Nat.card F) (Module.finrank F E) a u m).IsPermutation ↔
      (∏ i : Fin (Module.finrank F E), m i).Coprime (Nat.card F - 1) ∧
        (localMethodD1 (Nat.card F) (Module.finrank F E) a u m *
          localMethodD2 (Nat.card F) (Module.finrank F E) a).det ≠ 0 :=
  isPermutation_localMethodPoly_iff_of_eq rfl rfl hn ha hm

end PermutationCriterion

/-! ### 4. Wu–Yuan's Compositional Inverse -/

section CompositionalInverse

/-- For $1 < q$, $0 < m$, and $\gcd(m, q - 1) = 1$, there exist positive integers $r, s > 0$ such
that $m r \equiv 1 + s (q - 1) \pmod{q^n - 1}$. -/
theorem exists_pos_localMethodInvExp {q : ℕ} (n : ℕ) {m : ℕ} (hq : 1 < q) (hm : 0 < m)
    (hcop : m.Coprime (q - 1)) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ m * r ≡ 1 + s * (q - 1) [MOD q ^ n - 1] := by
  let u : ℤ := Nat.gcdA m (q - 1)
  let v : ℤ := Nat.gcdB m (q - 1)
  have hbez : (1 : ℤ) = (m : ℤ) * u + ((q - 1 : ℕ) : ℤ) * v := by
    simpa [u, v, hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab m (q - 1)
  let k : ℕ := u.natAbs + v.natAbs + 1
  let R : ℤ := u + (k : ℤ) * ((q - 1 : ℕ) : ℤ)
  let S : ℤ := -v + (k : ℤ) * (m : ℤ)
  have hR_pos : 1 ≤ R := by
    have hqm1 : (1 : ℤ) ≤ ((q - 1 : ℕ) : ℤ) := by omega
    have hk_le : (k : ℤ) * 1 ≤ (k : ℤ) * ((q - 1 : ℕ) : ℤ) :=
      Int.mul_le_mul_of_nonneg_left hqm1 (by positivity)
    dsimp only [R, k] at hk_le ⊢
    omega
  have hS_pos : 1 ≤ S := by
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := by omega
    have hk_le : (k : ℤ) * 1 ≤ (k : ℤ) * (m : ℤ) :=
      Int.mul_le_mul_of_nonneg_left hm1 (by positivity)
    dsimp only [S, k] at hk_le ⊢
    omega
  refine ⟨R.toNat, S.toNat, by omega, by omega, ?_⟩
  have heq_int : ((m * R.toNat : ℕ) : ℤ) = ((1 + S.toNat * (q - 1) : ℕ) : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    dsimp only [R, S]
    linear_combination -hbez
  have heq_nat : m * R.toNat = 1 + S.toNat * (q - 1) := Int.ofNat.inj heq_int
  rw [heq_nat]

/-- Wu–Yuan's explicit compositional inverse polynomial
$g(X) = \sum_{i = 0}^{n - 1} (D_2^{-1})_{n - 1, i} a_i^{-q s_i}
  \bigl(\sum_{j = 0}^{n - 1} (D_1^{-1})_{i, j} X^{q^j}\bigr)^{r_i} \in E[X]$. -/
noncomputable def localMethodInvPoly {E : Type*} [Field E] (q n : ℕ)
    (a u : Fin n → E) (m r s : Fin n → ℕ) : E[X] :=
  let D1inv := (localMethodD1 q n a u m)⁻¹
  let D2inv := (localMethodD2 q n a)⁻¹
  ∑ i : Fin n,
    C (D2inv ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) zero_lt_one⟩ i *
      ((a i)⁻¹) ^ (q * s i)) *
      (∑ j : Fin n, C (D1inv i j) * X ^ (q ^ (j : ℕ))) ^ (r i)

/-- Definitional unfolding of `FiniteField.localMethodInvPoly`. -/
theorem localMethodInvPoly_def {E : Type*} [Field E] (q n : ℕ)
    (a u : Fin n → E) (m r s : Fin n → ℕ) :
    localMethodInvPoly q n a u m r s =
      let D1inv := (localMethodD1 q n a u m)⁻¹
      let D2inv := (localMethodD2 q n a)⁻¹
      ∑ i : Fin n,
        C (D2inv ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) zero_lt_one⟩ i *
          ((a i)⁻¹) ^ (q * s i)) *
          (∑ j : Fin n, C (D1inv i j) * X ^ (q ^ (j : ℕ))) ^ (r i) :=
  rfl

/-- Evaluating `FiniteField.localMethodInvPoly q n a u m r s` at $x \in E$. -/
@[simp, grind =]
theorem eval_localMethodInvPoly {E : Type*} [Field E] (q n : ℕ)
    (a u : Fin n → E) (m r s : Fin n → ℕ) (x : E) :
    (localMethodInvPoly q n a u m r s).eval x =
      ∑ i : Fin n,
        ((localMethodD2 q n a)⁻¹ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) zero_lt_one⟩ i *
          ((a i)⁻¹) ^ (q * s i)) *
          (∑ j : Fin n, (localMethodD1 q n a u m)⁻¹ i j * x ^ (q ^ (j : ℕ))) ^ (r i) := by
  rw [localMethodInvPoly_def, ← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rw [← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_X_pow]

private lemma pow_eq_of_pow_eq_one_of_modEq {M : Type*} [Monoid M] {z : M} {d a b : ℕ}
    (hz : z ^ d = 1) (hab : a ≡ b [MOD d]) : z ^ a = z ^ b := by
  rw [← Nat.div_add_mod a d, ← Nat.div_add_mod b d, pow_add, pow_add, pow_mul, pow_mul]
  simp only [hz, one_pow, one_mul]
  rw [hab]

section InverseEval

variable {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]

/-- Explicit-$(q, n)$ left-inverse identity for `FiniteField.localMethodInvPoly`: evaluating
`localMethodInvPoly` at `(localMethodPoly q n a u m).eval x` recovers $x$ for every $x \in E$. -/
theorem eval_localMethodInvPoly_eval_of_eq {q n : ℕ} (hq : Nat.card F = q)
    (hdim : Module.finrank F E = n) (hn : 1 < n) {a u : Fin n → E} {m r s : Fin n → ℕ}
    (ha : ∀ i : Fin n, a i ^ (∑ k ∈ Finset.range n, q ^ k) = 1) (hm : ∀ i : Fin n, 0 < m i)
    (hf : (localMethodPoly q n a u m).IsPermutation)
    (hrs : ∀ i : Fin n, 0 < r i ∧ m i * r i ≡ 1 + s i * (q - 1) [MOD q ^ n - 1]) (x : E) :
    (localMethodInvPoly q n a u m r s).eval ((localMethodPoly q n a u m).eval x) = x := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype E := Fintype.ofFinite E
  have hq_gt1 : 1 < q := hq ▸ Finite.one_lt_card
  have hcardE : Fintype.card E = q ^ n := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E), hq, hdim]
  have hdet_prod : (localMethodD1 q n a u m * localMethodD2 q n a).det ≠ 0 :=
    ((isPermutation_localMethodPoly_iff_of_eq hq hdim hn ha hm).mp hf).2
  rw [Matrix.det_mul] at hdet_prod
  have hD1_unit : IsUnit (localMethodD1 q n a u m).det := (left_ne_zero_of_mul hdet_prod).isUnit
  have hD2_unit : IsUnit (localMethodD2 q n a).det := (right_ne_zero_of_mul hdet_prod).isUnit
  set y := (localMethodPoly q n a u m).eval x
  have hinner : ∀ i : Fin n,
      ∑ j : Fin n, (localMethodD1 q n a u m)⁻¹ i j * y ^ (q ^ (j : ℕ)) =
        ((localTracePoly q n (a i)).eval x) ^ (m i) := fun i ↦ by
    change ((localMethodD1 q n a u m)⁻¹.mulVec (fun j : Fin n ↦ y ^ (q ^ (j : ℕ)))) i = _
    rw [← localMethodD1_mulVec_eval_localTracePoly_pow_of_eq hq hdim u m ha x,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hD1_unit, Matrix.one_mulVec]
  have hrecover : ∀ i : Fin n,
      ((a i)⁻¹) ^ (q * s i) * (((localTracePoly q n (a i)).eval x) ^ (m i)) ^ (r i) =
        (localTracePoly q n (a i)).eval x := fun i ↦ by
    set z := (localTracePoly q n (a i)).eval x
    by_cases hz : z = 0
    · rw [hz, ← pow_mul, zero_pow (Nat.mul_pos (hm i) (hrs i).1).ne', mul_zero]
    · have hzq : z ^ q = (a i) ^ q * z := eval_localTracePoly_pow_card_of_eq hq hdim (ha i) x
      have hz_qm1 : z ^ (q - 1) = (a i) ^ q := by
        apply mul_right_cancel₀ hz
        rw [← pow_succ, show q - 1 + 1 = q by omega, hzq]
      have hai_ne : a i ≠ 0 := fun hai0 ↦ by
        rw [hai0, zero_pow (by omega : q ≠ 0)] at hz_qm1; exact pow_ne_zero (q - 1) hz hz_qm1
      have hz_ord : z ^ (q ^ n - 1) = 1 := by
        rw [← hcardE]; exact FiniteField.pow_card_sub_one_eq_one z hz
      have hz_mr : (z ^ m i) ^ r i = z * (a i) ^ (q * s i) := by
        rw [← pow_mul, pow_eq_of_pow_eq_one_of_modEq hz_ord (hrs i).2, pow_add, pow_one,
          mul_comm (s i) (q - 1), pow_mul, hz_qm1, ← pow_mul]
      rw [hz_mr, inv_pow]; field_simp [pow_ne_zero (q * s i) hai_ne]
  rw [eval_localMethodInvPoly]
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  have hterm : ∀ i : Fin n,
      ((localMethodD2 q n a)⁻¹ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) zero_lt_one⟩ i *
        ((a i)⁻¹) ^ (q * s i)) *
        (∑ j : Fin n, (localMethodD1 q n a u m)⁻¹ i j * y ^ (q ^ (j : ℕ))) ^ (r i) =
      (localMethodD2 q n a)⁻¹ lastIdx i *
        (localTracePoly q n (a i)).eval x := fun i ↦ by rw [hinner i, mul_assoc, hrecover i]
  simp_rw [hterm]
  change ((localMethodD2 q n a)⁻¹.mulVec (fun i : Fin n ↦ (localTracePoly q n (a i)).eval x))
    lastIdx = x
  rw [← localMethodD2_mulVec_pow, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hD2_unit,
    Matrix.one_mulVec, show n - 1 - (lastIdx : ℕ) = 0 by change n - 1 - (n - 1) = 0; omega,
    pow_zero, pow_one]

/-- Explicit-$(q, n)$ right-inverse identity for `FiniteField.localMethodInvPoly`: evaluating
`localMethodPoly q n a u m` at `(localMethodInvPoly q n a u m r s).eval x` recovers $x$ for every
$x \in E$. -/
theorem eval_localMethodPoly_eval_inv_of_eq {q n : ℕ} (hq : Nat.card F = q)
    (hdim : Module.finrank F E = n) (hn : 1 < n) {a u : Fin n → E} {m r s : Fin n → ℕ}
    (ha : ∀ i : Fin n, a i ^ (∑ k ∈ Finset.range n, q ^ k) = 1) (hm : ∀ i : Fin n, 0 < m i)
    (hf : (localMethodPoly q n a u m).IsPermutation)
    (hrs : ∀ i : Fin n, 0 < r i ∧ m i * r i ≡ 1 + s i * (q - 1) [MOD q ^ n - 1]) (x : E) :
    (localMethodPoly q n a u m).eval ((localMethodInvPoly q n a u m r s).eval x) = x := by
  obtain ⟨x₀, rfl⟩ := hf.2 x
  rw [eval_localMethodInvPoly_eval_of_eq hq hdim hn ha hm hf hrs x₀]

/-- **Wu–Yuan's compositional inverse theorem (left inverse)**: in $E / F$ with $q = |F|$ and
$n = [E : F] > 1$, under norm-one parameters $a_i$, positive exponents $m_i > 0$, permutation
hypothesis `hf`, and modular inverse exponents $r_i > 0$,
$m_i r_i \equiv 1 + s_i (q - 1) \pmod{q^n - 1}$, evaluating `localMethodInvPoly` at
`(localMethodPoly q n a u m).eval x` recovers $x$ for every $x \in E$. -/
theorem eval_localMethodInvPoly_eval (hn : 1 < Module.finrank F E)
    {a u : Fin (Module.finrank F E) → E} {m r s : Fin (Module.finrank F E) → ℕ}
    (ha : ∀ i : Fin (Module.finrank F E),
      a i ^ (∑ k ∈ Finset.range (Module.finrank F E), Nat.card F ^ k) = 1)
    (hm : ∀ i : Fin (Module.finrank F E), 0 < m i)
    (hf : (localMethodPoly (Nat.card F) (Module.finrank F E) a u m).IsPermutation)
    (hrs : ∀ i : Fin (Module.finrank F E),
      0 < r i ∧
        m i * r i ≡ 1 + s i * (Nat.card F - 1) [MOD Nat.card F ^ Module.finrank F E - 1])
    (x : E) :
    (localMethodInvPoly (Nat.card F) (Module.finrank F E) a u m r s).eval
        ((localMethodPoly (Nat.card F) (Module.finrank F E) a u m).eval x) = x :=
  eval_localMethodInvPoly_eval_of_eq rfl rfl hn ha hm hf hrs x

/-- **Wu–Yuan's compositional inverse theorem (right inverse)**: in $E / F$ with $q = |F|$ and
$n = [E : F] > 1$, evaluating `localMethodPoly` at `(localMethodInvPoly q n a u m r s).eval x`
recovers $x$ for every $x \in E$. -/
theorem eval_localMethodPoly_eval_inv (hn : 1 < Module.finrank F E)
    {a u : Fin (Module.finrank F E) → E} {m r s : Fin (Module.finrank F E) → ℕ}
    (ha : ∀ i : Fin (Module.finrank F E),
      a i ^ (∑ k ∈ Finset.range (Module.finrank F E), Nat.card F ^ k) = 1)
    (hm : ∀ i : Fin (Module.finrank F E), 0 < m i)
    (hf : (localMethodPoly (Nat.card F) (Module.finrank F E) a u m).IsPermutation)
    (hrs : ∀ i : Fin (Module.finrank F E),
      0 < r i ∧
        m i * r i ≡ 1 + s i * (Nat.card F - 1) [MOD Nat.card F ^ Module.finrank F E - 1])
    (x : E) :
    (localMethodPoly (Nat.card F) (Module.finrank F E) a u m).eval
        ((localMethodInvPoly (Nat.card F) (Module.finrank F E) a u m r s).eval x) = x :=
  eval_localMethodPoly_eval_inv_of_eq rfl rfl hn ha hm hf hrs x

end InverseEval

end CompositionalInverse

/-! ### 5. Concrete Positive and Negative Witnesses on `GaloisField 2 2` over `ZMod 2` -/

section Witnesses

/-- Concrete positive witness on `GaloisField 2 2` over `ZMod 2` ($q = 2$, $n = 2$): there exist
norm-one parameters $a_0 = 1$, $a_1 = \omega \neq 1$, $u = (1, 1)$, and non-linearized exponents
$m = (1, 2)$ satisfying every hypothesis of `isPermutation_localMethodPoly_iff` such that
`localMethodPoly 2 2 a u m` is a permutation polynomial of `GaloisField 2 2` with two-sided
compositional inverse `localMethodInvPoly 2 2 a u m (fun _ ↦ 2) ![1, 3]`. -/
theorem exists_isPermutation_localMethodPoly_galoisField_two_two :
    ∃ (a u : Fin 2 → GaloisField 2 2) (m r s : Fin 2 → ℕ),
      (∀ i : Fin 2, a i ^ (∑ k ∈ Finset.range 2, 2 ^ k) = 1) ∧
      (∀ i : Fin 2, 0 < m i) ∧ m 1 = 2 ∧ (localMethodPoly 2 2 a u m).IsPermutation ∧
      ∀ x : GaloisField 2 2,
        (localMethodInvPoly 2 2 a u m r s).eval ((localMethodPoly 2 2 a u m).eval x) = x ∧
          (localMethodPoly 2 2 a u m).eval ((localMethodInvPoly 2 2 a u m r s).eval x) = x := by
  have hcard4 : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 two_ne_zero
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hdim : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 two_ne_zero
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard4
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have hω_ne1 : ω ≠ 1 :=
    ((TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hcard4).mp hω).2
  let a : Fin 2 → GaloisField 2 2 := fun i ↦ if (i : ℕ) = 0 then 1 else ω
  let u : Fin 2 → GaloisField 2 2 := fun _ ↦ 1
  let m : Fin 2 → ℕ := fun i ↦ if (i : ℕ) = 0 then 1 else 2
  let r : Fin 2 → ℕ := fun _ ↦ 2
  let s : Fin 2 → ℕ := fun i ↦ if (i : ℕ) = 0 then 1 else 3
  have ha : ∀ i : Fin 2, a i ^ (∑ k ∈ Finset.range 2, 2 ^ k) = 1 := fun i ↦ by
    fin_cases i <;> simp [a, Finset.sum_range_succ, hω3]
  have hm : ∀ i : Fin 2, 0 < m i := fun i ↦ by fin_cases i <;> decide
  have hD1 : (localMethodD1 2 2 a u m).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [localMethodD1_apply, a, u, m, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    rw [show (∑ j ∈ Finset.Icc 1 0, 2 ^ j) = 0 by decide,
      show (∑ j ∈ Finset.Icc 1 1, 2 ^ j) = 2 by decide]
    have hω4 : ω ^ (2 * 2) = ω := by calc ω ^ 4 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω3, one_mul]
    simpa [hω4, sub_eq_zero] using hω_ne1
  have hD2 : (localMethodD2 2 2 a).det ≠ 0 := by
    rw [Matrix.det_fin_two]; simpa [a, sub_eq_zero] using hω_ne1
  have hf : (localMethodPoly 2 2 a u m).IsPermutation := by
    rw [isPermutation_localMethodPoly_iff_of_eq hq hdim (by decide) ha hm]
    exact ⟨Nat.coprime_one_right _, by rw [Matrix.det_mul]; exact mul_ne_zero hD1 hD2⟩
  have hrs : ∀ i : Fin 2, 0 < r i ∧ m i * r i ≡ 1 + s i * (2 - 1) [MOD 2 ^ 2 - 1] := fun i ↦ by
    fin_cases i <;> decide
  exact ⟨a, u, m, r, s, ha, hm, rfl, hf, fun x ↦
    ⟨eval_localMethodInvPoly_eval_of_eq hq hdim (by decide) ha hm hf hrs x,
      eval_localMethodPoly_eval_inv_of_eq hq hdim (by decide) ha hm hf hrs x⟩⟩

/-- Concrete negative witness on `GaloisField 2 2` over `ZMod 2` ($q = 2$, $n = 2$): choosing equal
norm-one twists $a = (1, 1)$ with $u = (1, 1)$ and $m = (1, 1)$ satisfies $a_i^3 = 1$, $m_i > 0$,
and $\gcd(m_0 m_1, q - 1) = 1$, yet $\det(D_1 D_2) = 0$ so `localMethodPoly 2 2 a u m` is not a
permutation polynomial of `GaloisField 2 2`. -/
theorem exists_not_isPermutation_localMethodPoly_galoisField_two_two :
    ∃ (a u : Fin 2 → GaloisField 2 2) (m : Fin 2 → ℕ),
      (∀ i : Fin 2, a i ^ (∑ k ∈ Finset.range 2, 2 ^ k) = 1) ∧ (∀ i : Fin 2, 0 < m i) ∧
      (∏ i : Fin 2, m i).Coprime (2 - 1) ∧ ¬ (localMethodPoly 2 2 a u m).IsPermutation := by
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hdim : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 two_ne_zero
  let a : Fin 2 → GaloisField 2 2 := fun _ ↦ 1
  let u : Fin 2 → GaloisField 2 2 := fun _ ↦ 1
  let m : Fin 2 → ℕ := fun _ ↦ 1
  have ha : ∀ i : Fin 2, a i ^ (∑ k ∈ Finset.range 2, 2 ^ k) = 1 := fun _ ↦ by simp [a]
  have hm : ∀ i : Fin 2, 0 < m i := fun _ ↦ by decide
  refine ⟨a, u, m, ha, hm, Nat.coprime_one_right _, ?_⟩
  rw [isPermutation_localMethodPoly_iff_of_eq hq hdim (by decide) ha hm]
  rintro ⟨_, hdet⟩
  apply hdet
  rw [Matrix.det_mul, Matrix.det_fin_two (localMethodD2 2 2 a)]
  simp [a]

end Witnesses

end FiniteField
