module

public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitGates
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs

import PaperLib.Analysis.Polynomial.FejerRiesz
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Quantum Signal Processing and Parity-Constrained Polynomials

This module formalizes single-qubit Quantum Signal Processing (QSP) over `ℂ[X]` and real-polynomial
QSP synthesis over `ℝ[X]` under standard Lean axioms:

1. **Polynomial conjugation and parity**: `polyConj` (coefficientwise complex conjugation on
   `Polynomial ℂ`) and `HasParity p k` (asserting that all nonzero coefficients of `p` have
   degree congruent to `k` modulo `2`), with full algebraic and evaluation APIs.
2. **Quantum Signal Processing (`exists_qspCircuitMatrix_eq_iff`)**: For the signal unitary
   $U(t) = \begin{pmatrix} t & \sqrt{1-t^2} \\ \sqrt{1-t^2} & -t \end{pmatrix}$ ($|t| \le 1$) and
   phase sequence $\Phi = (\phi_0, \dots, \phi_d) \in \mathbb{R}^{d+1}$,
   $$U_\Phi(t) = (-i)^d e^{i\phi_0 Z} \prod_{j=1}^d \bigl[U(t) e^{i\phi_j Z}\bigr]
     = \begin{pmatrix} p(t) & -q(t)\sqrt{1-t^2} \\ q^*(t)\sqrt{1-t^2} & p^*(t) \end{pmatrix}$$
   for all $t \in [-1, 1]$ if and only if $\deg(p) \le d$, $\deg(q) \le d - 1$ ($q = 0$ when
   $d = 0$), $p$ has parity $d \bmod 2$, $q$ has parity $(d - 1) \bmod 2$, and
   $|p(t)|^2 + (1 - t^2)|q(t)|^2 = 1$ for all $t \in [-1, 1]$.
3. **Real-polynomial QSP without complementary-polynomial assumption
   (`exists_qspPolyPair_of_realPoly`, `exists_qspCircuitMatrix_realPoly`)**: Every real polynomial
   $f \in \mathbb{R}[X]$ of degree $\le d$, parity $d \bmod 2$, and $|f(t)| \le 1$ on $[-1, 1]$
   lifts via Fejér–Riesz spectral factorization to a valid QSP pair $(p, q)$ satisfying
   $\mathrm{Re}(i^d p(t)) = f(t)$ and $|p(t)|^2 + (1 - t^2)|q(t)|^2 = 1$ on $[-1, 1]$, hence to a
   realizing phase vector $\Phi \in \mathbb{R}^{d+1}$.

## Main declarations

- `QuantumInformation.polyConj`, `QuantumInformation.HasParity`.
- `QuantumInformation.qspSignalMatrix`, `QuantumInformation.qspCircuitMatrix`,
  `QuantumInformation.qspPolyPair`, `QuantumInformation.qspTargetMatrix`,
  `QuantumInformation.exists_qspCircuitMatrix_eq_iff`.
- `QuantumInformation.exists_qspPolyPair_of_realPoly`,
  `QuantumInformation.exists_qspCircuitMatrix_realPoly`.

## References

* Diyi Liu, Weijie Du, Lin Lin, James P. Vary, Chao Yang, *An Efficient Quantum Circuit for
  Block Encoding a Pairing Hamiltonian*, arXiv:2402.11205 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix Kronecker ComplexConjugate

namespace QuantumInformation

/-! ### 1. Polynomial coefficient conjugation and parity -/

section PolynomialParity

/-- Coefficientwise complex conjugation of a complex polynomial:
`polyConj (∑ k, a_k X^k) = ∑ k, conj a_k X^k`. -/
noncomputable def polyConj (p : Polynomial ℂ) : Polynomial ℂ :=
  p.map (starRingEnd ℂ)

/-- Definitional expansion of `polyConj`. -/
lemma polyConj_def (p : Polynomial ℂ) : polyConj p = p.map (starRingEnd ℂ) := by
  rfl

/-- Coefficient evaluation of `polyConj`. -/
@[simp, grind =]
lemma polyConj_coeff (p : Polynomial ℂ) (k : ℕ) :
    (polyConj p).coeff k = star (p.coeff k) := by
  simp [polyConj_def]

@[simp] lemma polyConj_zero : polyConj 0 = 0 := by simp [polyConj_def]

@[simp] lemma polyConj_one : polyConj 1 = 1 := by simp [polyConj_def]

@[simp] lemma polyConj_X : polyConj Polynomial.X = Polynomial.X := by simp [polyConj_def]

@[simp] lemma polyConj_C (c : ℂ) : polyConj (Polynomial.C c) = Polynomial.C (star c) := by
  simp [polyConj_def]

@[simp] lemma polyConj_add (p q : Polynomial ℂ) :
    polyConj (p + q) = polyConj p + polyConj q := by
  simp [polyConj_def]

@[simp] lemma polyConj_sub (p q : Polynomial ℂ) :
    polyConj (p - q) = polyConj p - polyConj q := by
  simp [polyConj_def]

@[simp] lemma polyConj_neg (p : Polynomial ℂ) : polyConj (-p) = -polyConj p := by
  simp [polyConj_def]

@[simp] lemma polyConj_mul (p q : Polynomial ℂ) :
    polyConj (p * q) = polyConj p * polyConj q := by
  simp [polyConj_def]

@[simp] lemma polyConj_pow (p : Polynomial ℂ) (k : ℕ) :
    polyConj (p ^ k) = polyConj p ^ k := by
  simp [polyConj_def]

@[simp] lemma polyConj_smul (c : ℂ) (p : Polynomial ℂ) :
    polyConj (c • p) = star c • polyConj p := by
  ext k
  simp

/-- Evaluating `polyConj p` at a real point `(t : ℂ)` yields `star (p.eval (t : ℂ))`. -/
@[simp]
theorem polyConj_eval_ofReal (p : Polynomial ℂ) (t : ℝ) :
    (polyConj p).eval (t : ℂ) = star (p.eval (t : ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a => simp [polyConj_def]

/-- Predicate asserting that `p : Polynomial ℂ` has parity `k mod 2`: all coefficients of degree
not congruent to `k` modulo `2` vanish. -/
def HasParity (p : Polynomial ℂ) (k : ℕ) : Prop :=
  ∀ n : ℕ, n % 2 ≠ k % 2 → p.coeff n = 0

/-- Unfolding characterization of `HasParity`. -/
lemma hasParity_iff (p : Polynomial ℂ) (k : ℕ) :
    HasParity p k ↔ ∀ n : ℕ, n % 2 ≠ k % 2 → p.coeff n = 0 :=
  Iff.rfl

/-- The zero polynomial has every parity. -/
@[simp]
lemma hasParity_zero (k : ℕ) : HasParity 0 k := by
  intro n _
  simp

/-- A constant polynomial `Polynomial.C c` has even parity (`k % 2 = 0`). -/
lemma hasParity_C (c : ℂ) {k : ℕ} (hk : k % 2 = 0) : HasParity (Polynomial.C c) k := by
  intro n hn
  rw [Polynomial.coeff_C]
  split_ifs with h
  · subst h
    exact absurd hk.symm hn
  · rfl

/-- Sum of polynomials of the same parity has the same parity. -/
lemma hasParity_add {p q : Polynomial ℂ} {k : ℕ} (hp : HasParity p k) (hq : HasParity q k) :
    HasParity (p + q) k := by
  intro n hn
  rw [Polynomial.coeff_add, hp n hn, hq n hn, add_zero]

/-- Difference of polynomials of the same parity has the same parity. -/
lemma hasParity_sub {p q : Polynomial ℂ} {k : ℕ} (hp : HasParity p k) (hq : HasParity q k) :
    HasParity (p - q) k := by
  intro n hn
  rw [Polynomial.coeff_sub, hp n hn, hq n hn, sub_zero]

/-- Scalar multiple of a polynomial preserves parity. -/
lemma hasParity_smul (c : ℂ) {p : Polynomial ℂ} {k : ℕ} (hp : HasParity p k) :
    HasParity (c • p) k := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hp n hn, mul_zero]

/-- Multiplying by `X` shifts parity by `1`. -/
lemma hasParity_X_mul {p : Polynomial ℂ} {k : ℕ} (hp : HasParity p k) :
    HasParity (Polynomial.X * p) (k + 1) := by
  intro n hn
  cases n with
  | zero =>
    simp
  | succ m =>
    rw [Polynomial.coeff_X_mul]
    exact hp m (by omega)

/-- Multiplying by `1 - X^2` preserves parity. -/
lemma hasParity_one_sub_X_sq_mul {p : Polynomial ℂ} {k : ℕ} (hp : HasParity p k) :
    HasParity ((1 - Polynomial.X ^ 2) * p) k := by
  rw [sub_mul, one_mul, sq, mul_assoc]
  refine hasParity_sub hp ?_
  have h1 := hasParity_X_mul (hasParity_X_mul hp)
  intro n hn
  exact h1 n (by omega)

/-- Coefficient conjugation preserves parity. -/
lemma hasParity_polyConj {p : Polynomial ℂ} {k : ℕ} (hp : HasParity p k) :
    HasParity (polyConj p) k := by
  intro n hn
  rw [polyConj_coeff, hp n hn, star_zero]

/-- Parity depends only on `k % 2`. -/
lemma hasParity_of_mod_eq {p : Polynomial ℂ} {k₁ k₂ : ℕ} (hk : k₁ % 2 = k₂ % 2) :
    HasParity p k₁ ↔ HasParity p k₂ := by
  simp [hasParity_iff, hk]

end PolynomialParity

/-! ### 2. Quantum Signal Processing (QSP) theorem -/

section QSPTheorem

/-- QSP signal unitary $U(t) = \begin{pmatrix} t & \sqrt{1-t^2}\\ \sqrt{1-t^2} & -t \end{pmatrix}$
on `Bool`. -/
noncomputable def qspSignalMatrix (t : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b : Bool ↦
    match a, b with
    | false, false => (t : ℂ)
    | false, true => (Real.sqrt (1 - t ^ 2) : ℂ)
    | true, false => (Real.sqrt (1 - t ^ 2) : ℂ)
    | true, true => -(t : ℂ)

@[simp, grind =] lemma qspSignalMatrix_false_false (t : ℝ) :
    qspSignalMatrix t false false = (t : ℂ) := by rfl

@[simp, grind =] lemma qspSignalMatrix_false_true (t : ℝ) :
    qspSignalMatrix t false true = (Real.sqrt (1 - t ^ 2) : ℂ) := by rfl

@[simp, grind =] lemma qspSignalMatrix_true_false (t : ℝ) :
    qspSignalMatrix t true false = (Real.sqrt (1 - t ^ 2) : ℂ) := by rfl

@[simp, grind =] lemma qspSignalMatrix_true_true (t : ℝ) :
    qspSignalMatrix t true true = -(t : ℂ) := by rfl

private lemma one_sub_sq_nonneg_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : 0 ≤ 1 - t ^ 2 := by
  nlinarith [abs_le.mp ht]

private lemma sq_add_sqrt_one_sub_sq {t : ℝ} (ht : |t| ≤ 1) :
    (t : ℂ) * (t : ℂ) + (Real.sqrt (1 - t ^ 2) : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Real.mul_self_sqrt (one_sub_sq_nonneg_of_abs_le_one ht)]
  push_cast
  ring

/-- For $|t| \le 1$, `qspSignalMatrix t` is Hermitian and involutive: $U(t)^2 = I_2$. -/
theorem qspSignalMatrix_mul_self {t : ℝ} (ht : |t| ≤ 1) :
    qspSignalMatrix t * qspSignalMatrix t = 1 := by
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, qspSignalMatrix_false_false,
      qspSignalMatrix_false_true, qspSignalMatrix_true_false, qspSignalMatrix_true_true,
      Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · linear_combination sq_add_sqrt_one_sub_sq ht
  · ring
  · ring
  · linear_combination sq_add_sqrt_one_sub_sq ht

/-- For $|t| \le 1$, `qspSignalMatrix t` belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem qspSignalMatrix_mem_unitaryGroup {t : ℝ} (ht : |t| ≤ 1) :
    qspSignalMatrix t ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hherm : (qspSignalMatrix t)ᴴ = qspSignalMatrix t := by
    ext a b
    cases a <;> cases b <;> simp
  rw [hherm, qspSignalMatrix_mul_self ht]

/-- QSP phase-modulated product matrix
$U_{\Phi_d}(t) = (-i)^d e^{i\phi_0 Z} \prod_{j=1}^d \bigl[U(t) e^{i\phi_j Z}\bigr]$. -/
noncomputable def qspCircuitMatrix : {d : ℕ} → (Fin (d + 1) → ℝ) → ℝ → Matrix Bool Bool ℂ
  | 0, Φ, _ => phaseZBool (Φ 0)
  | d + 1, Φ, t =>
    qspCircuitMatrix (fun j : Fin (d + 1) ↦ Φ j.castSucc) t *
      ((-Complex.I) • (qspSignalMatrix t * phaseZBool (Φ (Fin.last (d + 1)))))

/-- Unfolding equation for `qspCircuitMatrix` at degree `0`. -/
@[simp]
lemma qspCircuitMatrix_zero (Φ : Fin 1 → ℝ) (t : ℝ) :
    qspCircuitMatrix Φ t = phaseZBool (Φ 0) := by
  rfl

/-- Unfolding equation for `qspCircuitMatrix` at degree `d + 1`. -/
lemma qspCircuitMatrix_succ {d : ℕ} (Φ : Fin (d + 2) → ℝ) (t : ℝ) :
    qspCircuitMatrix Φ t =
      qspCircuitMatrix (fun j : Fin (d + 1) ↦ Φ j.castSucc) t *
        ((-Complex.I) • (qspSignalMatrix t * phaseZBool (Φ (Fin.last (d + 1))))) := by
  rfl

/-- For every $|t| \le 1$ and phase vector $\Phi$, `qspCircuitMatrix Φ t` is unitary. -/
theorem qspCircuitMatrix_mem_unitaryGroup {d : ℕ} (Φ : Fin (d + 1) → ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    qspCircuitMatrix Φ t ∈ Matrix.unitaryGroup Bool ℂ := by
  induction d with
  | zero => exact phaseZBool_mem_unitaryGroup (Φ 0)
  | succ d ih =>
    rw [qspCircuitMatrix_succ]
    refine Submonoid.mul_mem _ (ih _) ?_
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      star_neg, Complex.star_def, Complex.conj_I, neg_neg, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    have hneg : -Complex.I * Complex.I = (1 : ℂ) := by ring_nf; simp
    rw [hneg, one_smul, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp
      (Submonoid.mul_mem _ (qspSignalMatrix_mem_unitaryGroup ht)
        (phaseZBool_mem_unitaryGroup (Φ (Fin.last (d + 1)))))

/-- Target matrix $\begin{pmatrix} p(t) & -q(t)\sqrt{1-t^2}\\ q^*(t)\sqrt{1-t^2} & p^*(t)
\end{pmatrix}$ of a QSP polynomial pair `(p, q)`. -/
noncomputable def qspTargetMatrix (p q : Polynomial ℂ) (t : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b : Bool ↦
    match a, b with
    | false, false => p.eval (t : ℂ)
    | false, true => -q.eval (t : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ)
    | true, false => (polyConj q).eval (t : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ)
    | true, true => (polyConj p).eval (t : ℂ)

@[simp, grind =] lemma qspTargetMatrix_false_false (p q : Polynomial ℂ) (t : ℝ) :
    qspTargetMatrix p q t false false = p.eval (t : ℂ) := by rfl

@[simp, grind =] lemma qspTargetMatrix_false_true (p q : Polynomial ℂ) (t : ℝ) :
    qspTargetMatrix p q t false true = -q.eval (t : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ) := by rfl

@[simp, grind =] lemma qspTargetMatrix_true_false (p q : Polynomial ℂ) (t : ℝ) :
    qspTargetMatrix p q t true false =
      (polyConj q).eval (t : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ) := by rfl

@[simp, grind =] lemma qspTargetMatrix_true_true (p q : Polynomial ℂ) (t : ℝ) :
    qspTargetMatrix p q t true true = (polyConj p).eval (t : ℂ) := by rfl

/-- Canonical QSP polynomial pair `(p, q)` generated recursively by a phase vector
`Φ : Fin (d + 1) → ℝ`. -/
noncomputable def qspPolyPair : {d : ℕ} → (Fin (d + 1) → ℝ) → Polynomial ℂ × Polynomial ℂ
  | 0, Φ => (Polynomial.C (Complex.exp (Complex.I * Φ 0)), 0)
  | d + 1, Φ =>
    let pq := qspPolyPair (fun j : Fin (d + 1) ↦ Φ j.castSucc)
    let φ := Φ (Fin.last (d + 1))
    ( (-Complex.I * Complex.exp (Complex.I * φ)) • (Polynomial.X * pq.1) +
        (Complex.I * Complex.exp (Complex.I * φ)) • ((1 - Polynomial.X ^ 2) * pq.2),
      (Complex.I * Complex.exp (-Complex.I * φ)) • pq.1 +
        (Complex.I * Complex.exp (-Complex.I * φ)) • (Polynomial.X * pq.2) )

/-- Base-case unfolding equation for `qspPolyPair` at degree `0`. -/
@[simp]
lemma qspPolyPair_zero (Φ : Fin 1 → ℝ) :
    qspPolyPair Φ = (Polynomial.C (Complex.exp (Complex.I * Φ 0)), 0) := by
  rfl

/-- Step unfolding equation for `qspPolyPair` at degree `d + 1`. -/
lemma qspPolyPair_succ {d : ℕ} (Φ : Fin (d + 2) → ℝ) :
    qspPolyPair Φ =
      let pq := qspPolyPair (fun j : Fin (d + 1) ↦ Φ j.castSucc)
      let φ := Φ (Fin.last (d + 1))
      ( (-Complex.I * Complex.exp (Complex.I * φ)) • (Polynomial.X * pq.1) +
          (Complex.I * Complex.exp (Complex.I * φ)) • ((1 - Polynomial.X ^ 2) * pq.2),
        (Complex.I * Complex.exp (-Complex.I * φ)) • pq.1 +
          (Complex.I * Complex.exp (-Complex.I * φ)) • (Polynomial.X * pq.2) ) := by
  rfl

private lemma qspTargetMatrix_step (p q : Polynomial ℂ) (φ t : ℝ) (ht : |t| ≤ 1) :
    let p' : Polynomial ℂ :=
      (-Complex.I * Complex.exp (Complex.I * φ)) • (Polynomial.X * p) +
        (Complex.I * Complex.exp (Complex.I * φ)) • ((1 - Polynomial.X ^ 2) * q)
    let q' : Polynomial ℂ :=
      (Complex.I * Complex.exp (-Complex.I * φ)) • p +
        (Complex.I * Complex.exp (-Complex.I * φ)) • (Polynomial.X * q)
    qspTargetMatrix p q t * ((-Complex.I) • (qspSignalMatrix t * phaseZBool φ)) =
      qspTargetMatrix p' q' t := by
  intro p' q'
  have hsqrt : (Real.sqrt (1 - t ^ 2) : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ) = 1 - (t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (one_sub_sq_nonneg_of_abs_le_one ht)]
    push_cast
    ring
  have hconj1 : star (-Complex.I * Complex.exp (Complex.I * φ)) =
      Complex.I * Complex.exp (-Complex.I * φ) := by
    simp [← Complex.exp_conj]
  have hconj2 : star (Complex.I * Complex.exp (Complex.I * φ)) =
      -Complex.I * Complex.exp (-Complex.I * φ) := by
    simp [← Complex.exp_conj]
  have hconj3 : star (Complex.I * Complex.exp (-Complex.I * φ)) =
      -Complex.I * Complex.exp (Complex.I * φ) := by
    simp [← Complex.exp_conj]
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      qspTargetMatrix_false_false, qspTargetMatrix_false_true, qspTargetMatrix_true_false,
      qspTargetMatrix_true_true, qspSignalMatrix_false_false, qspSignalMatrix_false_true,
      qspSignalMatrix_true_false, qspSignalMatrix_true_true, phaseZBool_apply, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero, p', q', Polynomial.smul_eq_C_mul,
      polyConj_add, polyConj_mul, polyConj_sub, polyConj_one, polyConj_C, polyConj_X, polyConj_pow,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, hconj1, hconj2, hconj3]
  · linear_combination (q.eval (t : ℂ) * (Complex.I * Complex.exp (Complex.I * φ))) * hsqrt
  · ring
  · ring
  · linear_combination
      ((polyConj q).eval (t : ℂ) * (-Complex.I * Complex.exp (-Complex.I * φ))) * hsqrt

/-- Exact realization of `qspCircuitMatrix Φ t` as
`qspTargetMatrix (qspPolyPair Φ).1 (qspPolyPair Φ).2 t` for all $t \in [-1, 1]$. -/
theorem qspCircuitMatrix_eq_qspTargetMatrix_qspPolyPair {d : ℕ} (Φ : Fin (d + 1) → ℝ)
    {t : ℝ} (ht : |t| ≤ 1) :
    qspCircuitMatrix Φ t = qspTargetMatrix (qspPolyPair Φ).1 (qspPolyPair Φ).2 t := by
  induction d with
  | zero =>
    ext a b
    cases a <;> cases b <;> simp [← Complex.exp_conj]
  | succ d ih =>
    rw [qspCircuitMatrix_succ, ih (fun j : Fin (d + 1) ↦ Φ j.castSucc)]
    exact qspTargetMatrix_step _ _ (Φ (Fin.last (d + 1))) t ht

private lemma natDegree_X_mul_le' (r : Polynomial ℂ) :
    (Polynomial.X * r).natDegree ≤ r.natDegree + 1 :=
  Polynomial.natDegree_mul_le.trans (by simp [Nat.add_comm])

private lemma mul_star_self_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ)
  rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private lemma qspPolyPair_props {d : ℕ} (Φ : Fin (d + 1) → ℝ) :
    (qspPolyPair Φ).1.natDegree ≤ d ∧
      (d = 0 → (qspPolyPair Φ).2 = 0) ∧
      (0 < d → (qspPolyPair Φ).2.natDegree ≤ d - 1 ∧ HasParity (qspPolyPair Φ).2 (d - 1)) ∧
      HasParity (qspPolyPair Φ).1 d := by
  induction d with
  | zero =>
    refine ⟨by simp [qspPolyPair_zero], fun _ ↦ rfl, fun h ↦ absurd h (by omega),
      hasParity_C _ (by omega)⟩
  | succ d ih =>
    obtain ⟨hpdeg, hq0, hqdeg, hppar⟩ := ih (fun j : Fin (d + 1) ↦ Φ j.castSucc)
    set p := (qspPolyPair (fun j : Fin (d + 1) ↦ Φ j.castSucc)).1 with hp_def
    set q := (qspPolyPair (fun j : Fin (d + 1) ↦ Φ j.castSucc)).2 with hq_def
    refine ⟨?_, fun h ↦ absurd h (by omega), fun _ ↦ ⟨?_, ?_⟩, ?_⟩
    · have h1 : (Polynomial.X * p).natDegree ≤ d + 1 :=
        (natDegree_X_mul_le' p).trans (by omega)
      have h2 : ((1 - Polynomial.X ^ 2) * q).natDegree ≤ d + 1 := by
        rcases eq_or_ne q 0 with hqzero | hqne
        · rw [hqzero]
          simp
        · refine (Polynomial.natDegree_mul_le).trans ?_
          have hdeg12 : (1 - Polynomial.X ^ 2 : Polynomial ℂ).natDegree ≤ 2 := by compute_degree!
          cases d with
          | zero => exact absurd (hq0 rfl) hqne
          | succ d' =>
            have hqd := (hqdeg (by omega)).1
            omega
      rw [qspPolyPair_succ]
      dsimp only
      rw [← hp_def, ← hq_def]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_smul_le _ _).trans h1)
        ((Polynomial.natDegree_smul_le _ _).trans h2))
    · rw [Nat.add_sub_cancel, qspPolyPair_succ]
      dsimp only
      rw [← hp_def, ← hq_def]
      have h2 : (Polynomial.X * q).natDegree ≤ d := by
        cases d with
        | zero =>
          rw [hq0 rfl]
          simp
        | succ d' =>
          exact (natDegree_X_mul_le' q).trans (by have := (hqdeg (by omega)).1; omega)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_smul_le _ _).trans hpdeg)
        ((Polynomial.natDegree_smul_le _ _).trans h2))
    · rw [Nat.add_sub_cancel, qspPolyPair_succ]
      dsimp only
      rw [← hp_def, ← hq_def]
      refine hasParity_add (hasParity_smul _ hppar) (hasParity_smul _ ?_)
      cases d with
      | zero =>
        rw [hq0 rfl, mul_zero]
        exact hasParity_zero _
      | succ d' =>
        have hqp := (hqdeg (by omega)).2
        exact (hasParity_of_mod_eq (by omega)).mp (hasParity_X_mul hqp)
    · rw [qspPolyPair_succ]
      dsimp only
      rw [← hp_def, ← hq_def]
      refine hasParity_add (hasParity_smul _ (hasParity_X_mul hppar)) (hasParity_smul _ ?_)
      cases d with
      | zero =>
        rw [hq0 rfl, mul_zero]
        exact hasParity_zero _
      | succ d' =>
        have hqp := (hqdeg (by omega)).2
        exact (hasParity_of_mod_eq (by omega)).mp (hasParity_one_sub_X_sq_mul hqp)

private lemma normSq_add_from_unitary {p q : Polynomial ℂ} {t : ℝ} (ht : |t| ≤ 1)
    (hU : qspTargetMatrix p q t ∈ Matrix.unitaryGroup Bool ℂ) :
    ‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  have h00 := congrFun (congrFun hU false) false
  rw [Matrix.mul_apply, Fintype.sum_bool] at h00
  simp only [Matrix.conjTranspose_apply, qspTargetMatrix_false_false, qspTargetMatrix_false_true,
    Matrix.one_apply, ↓reduceIte] at h00
  have hterm2 : (-q.eval (t : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ)) *
      star (-q.eval (t : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ)) =
      ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) ^ 2 * (q.eval (t : ℂ) * star (q.eval (t : ℂ))) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, map_neg]
    ring
  rw [hterm2, mul_star_self_eq, mul_star_self_eq] at h00
  have hsq : (Real.sqrt (1 - t ^ 2)) ^ 2 = 1 - t ^ 2 :=
    Real.sq_sqrt (one_sub_sq_nonneg_of_abs_le_one ht)
  have hre : ‖p.eval (t : ℂ)‖ ^ 2 + (Real.sqrt (1 - t ^ 2)) ^ 2 * ‖q.eval (t : ℂ)‖ ^ 2 = 1 := by
    exact_mod_cast (by simpa [add_comm] using h00 :
      ((‖p.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) +
        ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) ^ 2 * ((‖q.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1)
  rwa [hsq] at hre

private lemma polynomial_eq_of_eval_ofReal_eq_on_Icc {f g : Polynomial ℂ}
    (h : ∀ t : ℝ, |t| ≤ 1 → f.eval (t : ℂ) = g.eval (t : ℂ)) : f = g := by
  have hset : {z : ℂ | ∃ t : ℝ, |t| ≤ 1 ∧ z = (t : ℂ)} =
      Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
    ext z
    simp [abs_le, eq_comm]
  have hinf : Set.Infinite {z : ℂ | ∃ t : ℝ, |t| ≤ 1 ∧ z = (t : ℂ)} := by
    rw [hset]
    exact Set.Infinite.image (fun a _ b _ hab ↦ Complex.ofReal_injective hab)
      (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1))
  have heq : f - g = 0 := Polynomial.eq_zero_of_infinite_isRoot (f - g) <| by
    refine hinf.mono ?_
    rintro z ⟨t, ht, rfl⟩
    simp [Polynomial.IsRoot, h t ht]
  exact sub_eq_zero.mp heq

private lemma leading_norm_eq_of_qsp_unitary {d : ℕ} (hd : 0 < d) {p q : Polynomial ℂ}
    (hpdeg : p.natDegree ≤ d) (hqdeg : q.natDegree ≤ d - 1)
    (hnorm : ∀ t : ℝ, |t| ≤ 1 →
      ‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1) :
    ‖p.coeff d‖ = ‖q.coeff (d - 1)‖ := by
  let R : Polynomial ℂ := p * polyConj p + (1 - Polynomial.X ^ 2) * (q * polyConj q) - 1
  have hR0 : R = 0 := by
    refine polynomial_eq_of_eval_ofReal_eq_on_Icc fun t ht ↦ ?_
    have hn : (‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 : ℝ) = (1 : ℝ) :=
      hnorm t ht
    have hC : ((‖p.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) +
        (1 - (t : ℂ) ^ 2) * ((‖q.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast hn
    rw [← mul_star_self_eq, ← mul_star_self_eq] at hC
    simp only [R, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero,
      polyConj_eval_ofReal]
    linear_combination hC
  have hcoeff : R.coeff (2 * d) = 0 := by rw [hR0, Polynomial.coeff_zero]
  have hp2d : (p * polyConj p).coeff (2 * d) = p.coeff d * star (p.coeff d) := by
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (d, d) ?_
      (fun h ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.two_mul d).symm) h), polyConj_coeff]
    rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hne' : a ≠ d ∨ b ≠ d := not_and_or.mp (Prod.ext_iff.not.mp hne)
    have hor : d < a ∨ d < b := by omega
    rcases hor with ha | hb
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpdeg ha), zero_mul]
    · rw [polyConj_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpdeg hb),
        star_zero, mul_zero]
  have hq2d : ((1 - Polynomial.X ^ 2) * (q * polyConj q)).coeff (2 * d) =
      -(q.coeff (d - 1) * star (q.coeff (d - 1))) := by
    have hcq : (polyConj q).natDegree ≤ d - 1 := (Polynomial.natDegree_map_le).trans hqdeg
    have hdegq : (q * polyConj q).natDegree ≤ 2 * (d - 1) :=
      Polynomial.natDegree_mul_le.trans (by omega)
    rw [sub_mul, one_mul, Polynomial.coeff_sub,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_sub, neg_inj]
    have hidx : 2 * d = 2 + 2 * (d - 1) := by omega
    have h1 : 2 + 2 * (d - 1) = (1 + 2 * (d - 1)) + 1 := by omega
    have h2 : 1 + 2 * (d - 1) = 2 * (d - 1) + 1 := by omega
    rw [hidx, sq, mul_assoc, h1, Polynomial.coeff_X_mul, h2, Polynomial.coeff_X_mul,
      Polynomial.coeff_mul, Finset.sum_eq_single (d - 1, d - 1) ?_
        (fun h ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.two_mul (d - 1)).symm) h),
      polyConj_coeff]
    rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hne' : a ≠ d - 1 ∨ b ≠ d - 1 := not_and_or.mp (Prod.ext_iff.not.mp hne)
    have hor : d - 1 < a ∨ d - 1 < b := by omega
    rcases hor with ha | hb
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hqdeg ha), zero_mul]
    · rw [polyConj_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hqdeg hb),
        star_zero, mul_zero]
  have h12d : (1 : Polynomial ℂ).coeff (2 * d) = 0 := by
    rw [Polynomial.coeff_one]
    split_ifs with h
    · omega
    · rfl
  simp only [R, Polynomial.coeff_sub, Polynomial.coeff_add, hp2d, hq2d, h12d, sub_zero] at hcoeff
  have hns : ‖p.coeff d‖ ^ 2 = ‖q.coeff (d - 1)‖ ^ 2 := by
    rw [← Complex.ofReal_inj, ← mul_star_self_eq, ← mul_star_self_eq]
    linear_combination hcoeff
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hns

private lemma exp_I_mul_arg_eq {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * z.arg) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul, mul_comm] at h
  exact h

private lemma qsp_backward_aux :
    ∀ d : ℕ, ∀ p q : Polynomial ℂ,
      p.natDegree ≤ d →
      (d = 0 → q = 0) →
      (0 < d → q.natDegree ≤ d - 1 ∧ HasParity q (d - 1)) →
      HasParity p d →
      (∀ t : ℝ, |t| ≤ 1 → ‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1) →
      ∃ Φ : Fin (d + 1) → ℝ, ∀ t : ℝ, |t| ≤ 1 → qspCircuitMatrix Φ t = qspTargetMatrix p q t := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro p q hpdeg hq0 hqdeg hppar hnorm
    rcases eq_or_ne d 0 with rfl | hd0
    · obtain rfl := hq0 rfl
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hpdeg)
      have hc1 : ‖c‖ = 1 := by
        have h0 : ‖c‖ ^ 2 = 1 := by simpa using hnorm 0 (by norm_num)
        nlinarith [norm_nonneg c]
      have hconj_exp : Complex.exp (-(Complex.I * c.arg)) = star c := by
        calc
          Complex.exp (-(Complex.I * c.arg))
              = Complex.exp (star (Complex.I * (c.arg : ℂ))) := by simp
          _ = star (Complex.exp (Complex.I * (c.arg : ℂ))) := Complex.exp_conj _
          _ = star c := by rw [exp_I_mul_arg_eq hc1]
      refine ⟨fun _ ↦ Complex.arg c, fun t _ ↦ ?_⟩
      ext a b
      cases a <;> cases b <;>
        simp [exp_I_mul_arg_eq hc1, hconj_exp]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      obtain ⟨hqdeg', hqpar⟩ := hqdeg hdpos
      by_cases hpd0 : p.coeff d = 0
      · have hqd0 : q.coeff (d - 1) = 0 := by
          have hln := leading_norm_eq_of_qsp_unitary hdpos hpdeg hqdeg' hnorm
          rw [hpd0, norm_zero, eq_comm, norm_eq_zero] at hln
          exact hln
        rcases eq_or_ne d 1 with rfl | hd1
        · have hp0 : p = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by
            rcases Nat.lt_trichotomy n 1 with hn | rfl | hn
            · obtain rfl : n = 0 := by omega
              exact hppar 0 (by omega)
            · exact hpd0
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpdeg hn)
          have hq0' : q = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by
            rcases eq_or_ne n 0 with rfl | hn
            · exact hqd0
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hqdeg' (by omega))
          have hcontra := hnorm 0 (by norm_num)
          simp [hp0, hq0'] at hcontra
        · have hd2 : 2 ≤ d := by omega
          have hpdeg2 : p.natDegree ≤ d - 2 :=
            Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
              rcases eq_or_ne n d with rfl | hnd
              · exact hpd0
              · rcases eq_or_ne n (d - 1) with rfl | hnd1
                · exact hppar (d - 1) (by omega)
                · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hqdeg2 : (d - 2 = 0 → q = 0) ∧
              (0 < d - 2 → q.natDegree ≤ d - 3 ∧ HasParity q (d - 3)) := by
            refine ⟨fun hd20 ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_,
              fun hd2pos ↦ ⟨?_, ?_⟩⟩
            · have hd_eq : d = 2 := by omega
              subst hd_eq
              rcases eq_or_ne n 0 with rfl | hn0
              · exact hqpar 0 (by omega)
              · rcases eq_or_ne n 1 with rfl | hn1
                · exact hqd0
                · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
                rcases eq_or_ne n (d - 1) with rfl | hnd1
                · exact hqd0
                · rcases eq_or_ne n (d - 2) with rfl | hnd2
                  · exact hqpar (d - 2) (by omega)
                  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            · exact (hasParity_of_mod_eq (by omega)).mp hqpar
          obtain ⟨Ψ, hΨ⟩ := ih (d - 2) (by omega) p q hpdeg2 hqdeg2.1 hqdeg2.2
            ((hasParity_of_mod_eq (by omega)).mp hppar) hnorm
          let Φ : Fin (d + 1) → ℝ := fun j ↦
            if h : (j : ℕ) ≤ d - 2 then Ψ ⟨j, by omega⟩
            else if (j : ℕ) = d - 1 then 0 else Real.pi
          refine ⟨Φ, fun t ht ↦ ?_⟩
          have hstep2 :
              qspCircuitMatrix Φ t =
                qspCircuitMatrix Ψ t *
                  ((-Complex.I) • (qspSignalMatrix t * phaseZBool 0)) *
                  ((-Complex.I) • (qspSignalMatrix t * phaseZBool Real.pi)) := by
            obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
            have hprefix0 : (fun j : Fin (m + 1) ↦ Φ j.castSucc.castSucc) = Ψ := by
              ext j
              have hj : (j : ℕ) ≤ m := by omega
              simp [Φ, hj]
            have hlast1 : Φ (Fin.last (m + 2)) = Real.pi := by simp [Φ]
            have hlast0 : Φ (Fin.last (m + 1)).castSucc = 0 := by simp [Φ]
            rw [qspCircuitMatrix_succ Φ t,
              qspCircuitMatrix_succ (fun j : Fin (m + 2) ↦ Φ j.castSucc) t,
              hprefix0, hlast0, hlast1]
          have hcancel :
              ((-Complex.I) • (qspSignalMatrix t * phaseZBool 0)) *
                ((-Complex.I) • (qspSignalMatrix t * phaseZBool Real.pi)) = 1 := by
            have hp0 : phaseZBool 0 = 1 := by ext a b; cases a <;> cases b <;> simp
            have hppi : phaseZBool Real.pi = (-1 : Matrix Bool Bool ℂ) := by
              ext a b
              cases a <;> cases b <;>
                simp [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
            rw [hp0, hppi, Matrix.mul_one, Matrix.mul_neg, Matrix.mul_one,
              smul_neg, ← neg_smul, neg_neg, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
              qspSignalMatrix_mul_self ht]
            have hI : Complex.I * -Complex.I = (1 : ℂ) := by ring_nf; simp
            rw [hI, one_smul]
          rw [hstep2, Matrix.mul_assoc, hcancel, Matrix.mul_one, hΨ t ht]
      · have hqd0 : q.coeff (d - 1) ≠ 0 := by
          intro hqzero
          have hln := leading_norm_eq_of_qsp_unitary hdpos hpdeg hqdeg' hnorm
          rw [hqzero, norm_zero, norm_eq_zero] at hln
          exact hpd0 hln
        have hnorm_eq := leading_norm_eq_of_qsp_unitary hdpos hpdeg hqdeg' hnorm
        let z : ℂ := -(p.coeff d / q.coeff (d - 1))
        have hz1 : ‖z‖ = 1 := by
          simp [z, hnorm_eq, div_self (norm_ne_zero_iff.mpr hqd0)]
        let φ : ℝ := Complex.arg z / 2
        have hexp2 : Complex.exp (2 * Complex.I * φ) = z := by
          have h2 : (2 * Complex.I * (φ : ℂ)) = Complex.I * Complex.arg z := by
            simp only [φ]
            push_cast
            ring
          rw [h2, exp_I_mul_arg_eq hz1]
        have hlead_cancel :
            Complex.exp (-Complex.I * φ) * p.coeff d +
              Complex.exp (Complex.I * φ) * q.coeff (d - 1) = 0 := by
          have hexp_split : Complex.exp (Complex.I * φ) =
              Complex.exp (-Complex.I * φ) * Complex.exp (2 * Complex.I * φ) := by
            rw [← Complex.exp_add]
            ring_nf
          rw [hexp_split, hexp2]
          simp only [z]
          field_simp [hqd0]
          ring
        let q' : Polynomial ℂ :=
          (-Complex.I * Complex.exp (-Complex.I * φ)) • p +
            (-Complex.I * Complex.exp (Complex.I * φ)) • (Polynomial.X * q)
        let p' : Polynomial ℂ :=
          -(Polynomial.X * q') + (-Complex.I * Complex.exp (Complex.I * φ)) • q
        have hq'deg : (d - 1 = 0 → q' = 0) ∧
            (0 < d - 1 → q'.natDegree ≤ d - 2 ∧ HasParity q' (d - 2)) := by
          have hq'coeff : ∀ n : ℕ, d - 1 ≤ n → q'.coeff n = 0 := by
            intro n hn
            rcases eq_or_ne n d with rfl | hnd
            · have hxq : (Polynomial.X * q).coeff n = q.coeff (n - 1) := by
                obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
                simp [Polynomial.coeff_X_mul]
              simp only [q', Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
                hxq]
              linear_combination (-Complex.I) * hlead_cancel
            · rcases eq_or_ne n (d - 1) with rfl | hnd1
              · simp only [q', Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
                have hp_even := hppar (d - 1) (by omega)
                have hxq_even : (Polynomial.X * q).coeff (d - 1) = 0 := by
                  cases hm : d - 1 with
                  | zero => simp
                  | succ m =>
                    rw [Polynomial.coeff_X_mul]
                    exact hqpar m (by omega)
                rw [hp_even, hxq_even, mul_zero, mul_zero, add_zero]
              · have hgt : d < n := by omega
                have h1 : p.coeff n = 0 :=
                  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpdeg hgt)
                have h2 : (Polynomial.X * q).coeff n = 0 :=
                  Polynomial.coeff_eq_zero_of_natDegree_lt
                    (lt_of_le_of_lt ((natDegree_X_mul_le' q).trans (by omega)) hgt)
                simp [q', h1, h2]
          refine ⟨fun hd10 ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ hq'coeff n (by omega),
            fun hd1pos ↦ ⟨?_, ?_⟩⟩
          · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ hq'coeff n (by omega)
          · refine hasParity_add (hasParity_smul _ ((hasParity_of_mod_eq (by omega)).mp hppar))
              (hasParity_smul _ ((hasParity_of_mod_eq (by omega)).mp (hasParity_X_mul hqpar)))
        have hp'deg : p'.natDegree ≤ d - 1 := by
          have h1 : (Polynomial.X * q').natDegree ≤ d - 1 := by
            cases hm : d - 1 with
            | zero =>
              have hqz : q' = 0 := hq'deg.1 hm
              rw [hqz]
              simp
            | succ m =>
              exact (natDegree_X_mul_le' q').trans
                (by have := (hq'deg.2 (by omega)).1; omega)
          exact (Polynomial.natDegree_add_le _ _).trans (max_le
            ((Polynomial.natDegree_neg _).le.trans h1)
            ((Polynomial.natDegree_smul_le _ _).trans hqdeg'))
        have hp'par : HasParity p' (d - 1) := by
          refine hasParity_add ?_ (hasParity_smul _ hqpar)
          intro n hn
          rw [Polynomial.coeff_neg]
          cases hm : d - 1 with
          | zero =>
            have hqz : q' = 0 := hq'deg.1 hm
            rw [hqz]
            simp
          | succ m =>
            have h1 := hasParity_X_mul (hq'deg.2 (by omega)).2
            rw [neg_eq_zero]
            exact h1 n (by omega)
        have hstep_poly : ∀ t : ℝ, |t| ≤ 1 →
            qspTargetMatrix p' q' t * ((-Complex.I) • (qspSignalMatrix t * phaseZBool φ)) =
              qspTargetMatrix p q t := by
          intro t ht
          have hst := qspTargetMatrix_step p' q' φ t ht
          have hp_eq :
              (-Complex.I * Complex.exp (Complex.I * φ)) • (Polynomial.X * p') +
                (Complex.I * Complex.exp (Complex.I * φ)) • ((1 - Polynomial.X ^ 2) * q') = p := by
            have hcc : (-Complex.I * Complex.exp (Complex.I * φ)) *
                (-Complex.I * Complex.exp (-Complex.I * φ)) = (-1 : ℂ) := by
              calc
                (-Complex.I * Complex.exp (Complex.I * φ)) *
                    (-Complex.I * Complex.exp (-Complex.I * φ))
                    = (-Complex.I * -Complex.I) *
                        (Complex.exp (Complex.I * φ) * Complex.exp (-Complex.I * φ)) := by ring
                _ = (-1 : ℂ) * 1 := by
                      rw [← Complex.exp_add]
                      simp [mul_comm]
                _ = -1 := by ring
            ext k
            have hid : Polynomial.X * p' - (1 - Polynomial.X ^ 2) * q' =
                -q' + (-Complex.I * Complex.exp (Complex.I * φ)) • (Polynomial.X * q) := by
              dsimp only [p']
              rw [mul_add, mul_neg, sub_mul, one_mul, ← mul_assoc, ← sq, Algebra.smul_def,
                Algebra.smul_def, ← mul_assoc, mul_comm Polynomial.X (algebraMap ℂ _ _), mul_assoc]
              abel
            have hc := congrArg (fun f : Polynomial ℂ ↦ f.coeff k) hid
            simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_neg,
              AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hc
            simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
            calc
              (-Complex.I * Complex.exp (Complex.I * φ)) * (Polynomial.X * p').coeff k +
                  (Complex.I * Complex.exp (Complex.I * φ)) * ((1 - Polynomial.X ^ 2) * q').coeff k
                  = (-Complex.I * Complex.exp (Complex.I * φ)) *
                      ((Polynomial.X * p').coeff k - ((1 - Polynomial.X ^ 2) * q').coeff k) := by
                    ring
              _ = (-Complex.I * Complex.exp (Complex.I * φ)) *
                    (-q'.coeff k +
                      (-Complex.I * Complex.exp (Complex.I * φ)) * (Polynomial.X * q).coeff k) := by
                  rw [hc]
              _ = -((-Complex.I * Complex.exp (Complex.I * φ)) *
                    (-Complex.I * Complex.exp (-Complex.I * φ))) * p.coeff k := by
                  simp only [q', Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
                    smul_eq_mul]
                  ring
              _ = p.coeff k := by rw [hcc]; ring
          have hq_eq :
              (Complex.I * Complex.exp (-Complex.I * φ)) • p' +
                (Complex.I * Complex.exp (-Complex.I * φ)) • (Polynomial.X * q') = q := by
            have hcc : (Complex.I * Complex.exp (-Complex.I * φ)) *
                (-Complex.I * Complex.exp (Complex.I * φ)) = (1 : ℂ) := by
              calc
                (Complex.I * Complex.exp (-Complex.I * φ)) *
                    (-Complex.I * Complex.exp (Complex.I * φ))
                    = (Complex.I * -Complex.I) *
                        (Complex.exp (-Complex.I * φ) * Complex.exp (Complex.I * φ)) := by ring
                _ = (1 : ℂ) * 1 := by
                      rw [← Complex.exp_add]
                      simp
                _ = 1 := by ring
            dsimp only [p']
            rw [smul_add, smul_neg, neg_add_cancel_comm, smul_smul, hcc, one_smul]
          dsimp only at hst
          rw [hp_eq, hq_eq] at hst
          exact hst
        have hnorm' : ∀ t : ℝ, |t| ≤ 1 →
            ‖p'.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q'.eval (t : ℂ)‖ ^ 2 = 1 := by
          intro t ht
          refine normSq_add_from_unitary ht ?_
          have hstep := hstep_poly t ht
          have hgate : ((-Complex.I) • (qspSignalMatrix t * phaseZBool φ)) ∈
              Matrix.unitaryGroup Bool ℂ := by
            rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
              Matrix.mul_smul, Matrix.smul_mul, smul_smul]
            have hneg : Complex.I * -Complex.I = (1 : ℂ) := by ring_nf; simp
            rw [hneg, one_smul, ← Matrix.star_eq_conjTranspose]
            exact Matrix.mem_unitaryGroup_iff.mp
              (Submonoid.mul_mem _ (qspSignalMatrix_mem_unitaryGroup ht)
                (phaseZBool_mem_unitaryGroup φ))
          have hU_orig : qspTargetMatrix p q t ∈ Matrix.unitaryGroup Bool ℂ := by
            rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
            have hp_norm := mul_star_self_eq (p.eval (t : ℂ))
            have hq_norm := mul_star_self_eq (q.eval (t : ℂ))
            have hr_sq : (Real.sqrt (1 - t ^ 2) : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ) =
                ((1 - t ^ 2 : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (one_sub_sq_nonneg_of_abs_le_one ht)]
            have hr_star : star (Real.sqrt (1 - t ^ 2) : ℂ) = (Real.sqrt (1 - t ^ 2) : ℂ) := by
              simp
            have hnC : ((‖p.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) +
                ((1 - t ^ 2 : ℝ) : ℂ) * ((‖q.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
              exact_mod_cast hnorm t ht
            ext a b
            cases a <;> cases b <;>
              simp only [Matrix.mul_apply, Fintype.sum_bool, qspTargetMatrix_false_false,
                qspTargetMatrix_false_true, qspTargetMatrix_true_false, qspTargetMatrix_true_true,
                Matrix.conjTranspose_apply, Matrix.one_apply, Bool.false_eq_true,
                Bool.true_eq_false, ↓reduceIte, polyConj_eval_ofReal, star_mul, star_neg,
                star_star, hr_star]
            · linear_combination hp_norm + ((1 - t ^ 2 : ℝ) : ℂ) * hq_norm +
                (q.eval (t : ℂ) * star (q.eval (t : ℂ))) * hr_sq + hnC
            · ring
            · ring
            · linear_combination hp_norm + ((1 - t ^ 2 : ℝ) : ℂ) * hq_norm +
                (q.eval (t : ℂ) * star (q.eval (t : ℂ))) * hr_sq + hnC
          have hgate_star : star ((-Complex.I) • (qspSignalMatrix t * phaseZBool φ)) ∈
              Matrix.unitaryGroup Bool ℂ := by
            rw [Matrix.mem_unitaryGroup_iff, star_star]
            exact Matrix.mem_unitaryGroup_iff'.mp hgate
          have hinv := Submonoid.mul_mem _ hU_orig hgate_star
          have hprod_eq :
              qspTargetMatrix p q t * star ((-Complex.I) • (qspSignalMatrix t * phaseZBool φ)) =
                qspTargetMatrix p' q' t := by
            rw [← hstep, Matrix.mul_assoc]
            have hmulstar :
                ((-Complex.I) • (qspSignalMatrix t * phaseZBool φ)) *
                  star ((-Complex.I) • (qspSignalMatrix t * phaseZBool φ)) = 1 :=
              Matrix.mem_unitaryGroup_iff.mp hgate
            rw [hmulstar, Matrix.mul_one]
          rwa [← hprod_eq]
        obtain ⟨Ψ, hΨ⟩ := ih (d - 1) (by omega) p' q' hp'deg hq'deg.1 hq'deg.2 hp'par hnorm'
        obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        let Φ : Fin (m + 2) → ℝ := Fin.snoc Ψ φ
        refine ⟨Φ, fun t ht ↦ ?_⟩
        rw [qspCircuitMatrix_succ]
        have hprefix : (fun j : Fin (m + 1) ↦ Φ j.castSucc) = Ψ := by
          ext j
          simp [Φ, Fin.snoc_castSucc]
        have hlast : Φ (Fin.last (m + 1)) = φ := by
          simp [Φ, Fin.snoc_last]
        rw [hprefix, hlast, hΨ t ht, hstep_poly t ht]

private lemma continuous_poly_eval_ofReal (f : Polynomial ℂ) :
    Continuous fun s : ℝ ↦ f.eval (s : ℂ) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simp_rw [Polynomial.eval_monomial]
    exact continuous_const.mul (Complex.continuous_ofReal.pow n)

private lemma polynomial_eval_ofReal_zero_of_open {f : Polynomial ℂ}
    (hopen : ∀ s : ℝ, |s| < 1 → f.eval (s : ℂ) = 0) :
    ∀ t : ℝ, |t| ≤ 1 → f.eval (t : ℂ) = 0 := by
  intro t ht
  have hcont : Continuous fun s : ℝ ↦ f.eval (s : ℂ) := continuous_poly_eval_ofReal f
  by_cases ht1 : |t| = 1
  · rcases eq_or_eq_neg_of_abs_eq ht1 with rfl | rfl
    · have hlim : Filter.Tendsto (fun s : ℝ ↦ f.eval (s : ℂ))
          (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds (f.eval (1 : ℂ))) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ s : ℝ in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)), f.eval (s : ℂ) = 0 := by
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with s hs
        exact hopen s (abs_lt.mpr hs)
      have h0 : Filter.Tendsto (fun s : ℝ ↦ f.eval (s : ℂ))
          (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds 0) :=
        tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      simpa using tendsto_nhds_unique hlim h0
    · have hlim : Filter.Tendsto (fun s : ℝ ↦ f.eval (s : ℂ))
          (nhdsWithin (-1 : ℝ) (Set.Ioi (-1 : ℝ))) (nhds (f.eval ((-1 : ℝ) : ℂ))) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ s : ℝ in nhdsWithin (-1 : ℝ) (Set.Ioi (-1 : ℝ)), f.eval (s : ℂ) = 0 := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with s hs
        exact hopen s (abs_lt.mpr hs)
      have h0 : Filter.Tendsto (fun s : ℝ ↦ f.eval (s : ℂ))
          (nhdsWithin (-1 : ℝ) (Set.Ioi (-1 : ℝ))) (nhds 0) :=
        tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      exact tendsto_nhds_unique hlim h0
  · exact hopen t (lt_of_le_of_ne ht ht1)

private lemma qspTargetMatrix_inj_on_Icc {d : ℕ} {p₁ q₁ p₂ q₂ : Polynomial ℂ}
    (hq₁0 : d = 0 → q₁ = 0) (hq₂0 : d = 0 → q₂ = 0)
    (h : ∀ t : ℝ, |t| ≤ 1 → qspTargetMatrix p₁ q₁ t = qspTargetMatrix p₂ q₂ t) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hp_eq : p₁ = p₂ := polynomial_eq_of_eval_ofReal_eq_on_Icc fun t ht ↦ by
    have h1 := congrFun (congrFun (h t ht) false) false
    simpa using h1
  refine ⟨hp_eq, ?_⟩
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [hq₁0 rfl, hq₂0 rfl]
  · refine polynomial_eq_of_eval_ofReal_eq_on_Icc fun t ht ↦ ?_
    have hopen : ∀ s : ℝ, |s| < 1 → (q₁ - q₂).eval (s : ℂ) = 0 := fun s hs ↦ by
      have hsqpos : 0 < Real.sqrt (1 - s ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hs])
      have h1 : q₁.eval (s : ℂ) = q₂.eval (s : ℂ) ∨ Real.sqrt (1 - s ^ 2) = 0 := by
        simpa using congrFun (congrFun (h s (le_of_lt hs)) false) true
      rcases h1 with hq' | hsr
      · simp [hq']
      · exact absurd hsr hsqpos.ne'
    simpa [sub_eq_zero] using polynomial_eval_ofReal_zero_of_open hopen t ht

/-- **Quantum Signal Processing (QSP) Theorem**:
There exists a phase sequence $\Phi = (\phi_0, \dots, \phi_d) \in \mathbb{R}^{d+1}$ realizing
$$(-i)^d e^{i\phi_0 Z} \prod_{j=1}^d \bigl[U(t) e^{i\phi_j Z}\bigr]
  = \begin{pmatrix} p(t) & -q(t)\sqrt{1-t^2}\\ q^*(t)\sqrt{1-t^2} & p^*(t) \end{pmatrix}$$
for all $t \in [-1, 1]$ if and only if $p, q \in \mathbb{C}[X]$ satisfy:
1. $\deg(p) \le d$ and $\deg(q) \le d - 1$ (interpreted as $q = 0$ when $d = 0$);
2. $p$ has parity $d \bmod 2$ and $q$ has parity $(d - 1) \bmod 2$;
3. $|p(t)|^2 + (1 - t^2)|q(t)|^2 = 1$ for all $t \in [-1, 1]$. -/
theorem exists_qspCircuitMatrix_eq_iff (d : ℕ) (p q : Polynomial ℂ) :
    (∃ Φ : Fin (d + 1) → ℝ, ∀ t : ℝ, |t| ≤ 1 → qspCircuitMatrix Φ t = qspTargetMatrix p q t) ↔
      p.natDegree ≤ d ∧
      (d = 0 → q = 0) ∧
      (0 < d → q.natDegree ≤ d - 1 ∧ HasParity q (d - 1)) ∧
      HasParity p d ∧
      (∀ t : ℝ, |t| ≤ 1 →
        ‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1) := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨hpdeg, hq0, hqdeg, hppar⟩ := qspPolyPair_props Φ
    have hpq_eq : p = (qspPolyPair Φ).1 ∧ q = (qspPolyPair Φ).2 := by
      rcases eq_or_ne d 0 with rfl | hd0
      · have hp_eq : p = (qspPolyPair Φ).1 := polynomial_eq_of_eval_ofReal_eq_on_Icc fun t ht ↦ by
          have h1 := congrFun (congrFun (hΦ t ht) false) false
          have h2 := congrFun (congrFun
            (qspCircuitMatrix_eq_qspTargetMatrix_qspPolyPair Φ ht) false) false
          simpa using h1.symm.trans h2
        have hq_eq : q = 0 := polynomial_eq_of_eval_ofReal_eq_on_Icc fun t ht ↦ by
          have hopen : ∀ s : ℝ, |s| < 1 → q.eval (s : ℂ) = 0 := fun s hs ↦ by
            have h1 := congrFun (congrFun (hΦ s (le_of_lt hs)) false) true
            have h2 := congrFun (congrFun
              (qspCircuitMatrix_eq_qspTargetMatrix_qspPolyPair Φ (le_of_lt hs)) false) true
            have hsqpos : 0 < Real.sqrt (1 - s ^ 2) :=
              Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hs])
            have hmul : -q.eval (s : ℂ) * (Real.sqrt (1 - s ^ 2) : ℂ) = 0 := by
              simpa [hq0 rfl] using h1.symm.trans h2
            rcases mul_eq_zero.mp hmul with hq' | hsr
            · exact neg_eq_zero.mp hq'
            · exact absurd (Complex.ofReal_injective hsr) hsqpos.ne'
          simpa using polynomial_eval_ofReal_zero_of_open hopen t ht
        exact ⟨hp_eq, hq_eq.trans (hq0 rfl).symm⟩
      · refine qspTargetMatrix_inj_on_Icc (fun h ↦ absurd h hd0) (fun h ↦ absurd h hd0)
          fun t ht ↦ (hΦ t ht).symm.trans (qspCircuitMatrix_eq_qspTargetMatrix_qspPolyPair Φ ht)
    rw [hpq_eq.1, hpq_eq.2]
    refine ⟨hpdeg, hq0, hqdeg, hppar, fun t ht ↦ ?_⟩
    refine normSq_add_from_unitary ht ?_
    rw [← qspCircuitMatrix_eq_qspTargetMatrix_qspPolyPair Φ ht]
    exact qspCircuitMatrix_mem_unitaryGroup Φ ht
  · rintro ⟨hpdeg, hq0, hqdeg, hppar, hnorm⟩
    exact qsp_backward_aux d p q hpdeg hq0 hqdeg hppar hnorm

private lemma eval_map_ofReal_complex_qsp (g : Polynomial ℝ) (t : ℝ) :
    (g.map (algebraMap ℝ ℂ)).eval (t : ℂ) = ((g.eval t : ℝ) : ℂ) := by
  induction g using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Complex.ofReal_add, hp₁, hp₂]
  | monomial k a => simp [Complex.coe_algebraMap]

private lemma hasParity_of_eval_neg {p : Polynomial ℂ} {k : ℕ}
    (h : ∀ x : ℂ, p.eval (-x) = (-1 : ℂ) ^ k * p.eval x) : HasParity p k := by
  have hcomp : p.comp (-Polynomial.X) = Polynomial.C ((-1 : ℂ) ^ k) * p :=
    polynomial_eq_of_eval_ofReal_eq_on_Icc fun t _ ↦ by
      rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]; exact h (t : ℂ)
  have hcoeff (q : Polynomial ℂ) (n : ℕ) :
      (q.comp (-Polynomial.X)).coeff n = (-1 : ℂ) ^ n * q.coeff n := by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ => simp only [Polynomial.add_comp, Polynomial.coeff_add, hq₁, hq₂]; ring
    | monomial j a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, neg_pow,
        show (-1 : Polynomial ℂ) ^ j = Polynomial.C ((-1 : ℂ) ^ j) from by
          rw [← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow],
        ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
      split_ifs with hn <;> simp [hn, mul_comm]
  intro n hn
  have heq := congrArg (fun q : Polynomial ℂ ↦ q.coeff n) hcomp
  rw [hcoeff p n, Polynomial.coeff_C_mul] at heq
  have hpow (m : ℕ) : (-1 : ℂ) ^ m = if m % 2 = 0 then 1 else -1 := by
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · obtain ⟨r, rfl⟩ := Nat.dvd_of_mod_eq_zero hm; simp [pow_mul]
    · rw [show m = 2 * (m / 2) + 1 by omega, pow_add, pow_mul, ite_eq_right (by omega)]; norm_num
  rw [hpow n, hpow k] at heq
  rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1 <;>
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · exact absurd (hn0.trans hk0.symm) hn
  · simp only [hn0, hk1, ↓reduceIte, one_ne_zero, one_mul, neg_one_mul] at heq
    exact (mul_eq_zero.mp (by linear_combination heq : (2 : ℂ) * p.coeff n = 0)).resolve_left
      (by norm_num)
  · simp only [hn1, hk0, one_ne_zero, ↓reduceIte, one_mul, neg_one_mul] at heq
    exact (mul_eq_zero.mp (by linear_combination -heq : (2 : ℂ) * p.coeff n = 0)).resolve_left
      (by norm_num)
  · exact absurd (hn1.trans hk1.symm) hn

private lemma int_negOnePow_natCast_complex (m : ℕ) :
    ((m : ℤ).negOnePow : ℂ) = (-1 : ℂ) ^ m := by
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [Int.negOnePow_even _ ⟨r, by omega⟩, Units.val_one, Int.cast_one, ← two_mul, pow_mul]
    norm_num
  · rw [Int.negOnePow_odd _ ⟨r, by omega⟩, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, pow_add, pow_mul]
    norm_num

private lemma hasParity_chebyshev_T (m : ℕ) :
    HasParity (Polynomial.Chebyshev.T ℂ (m : ℤ)) m :=
  hasParity_of_eval_neg fun _ ↦ by
    rw [Polynomial.Chebyshev.T_eval_neg, int_negOnePow_natCast_complex]

private lemma hasParity_chebyshev_U (m : ℕ) :
    HasParity (Polynomial.Chebyshev.U ℂ (m : ℤ)) m :=
  hasParity_of_eval_neg fun _ ↦ by
    rw [Polynomial.Chebyshev.U_eval_neg, int_negOnePow_natCast_complex]

private lemma coeff_laurent_mul_T (f : LaurentPolynomial ℝ) (a m : ℤ) :
    (f * LaurentPolynomial.T a).coeff m = f.coeff (m - a) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [add_mul, hp, hq]
  | C_mul_T n r =>
    rw [mul_assoc, ← LaurentPolynomial.T_add, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single]
    by_cases h : n + a = m
    · simp [show n = m - a by omega]
    · simp [h, show n ≠ m - a by omega]

private lemma coeff_laurent_C_mul (r : ℝ) (f : LaurentPolynomial ℝ) (m : ℤ) :
    (LaurentPolynomial.C r * f).coeff m = r * f.coeff m := by
  rw [← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

private lemma coeff_laurent_sum {ι : Type*} (s : Finset ι) (g : ι → LaurentPolynomial ℝ)
    (m : ℤ) : (∑ x ∈ s, g x).coeff m = ∑ x ∈ s, (g x).coeff m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      add_apply, ih]

private lemma laurent_W_pow_coeff_eq_zero (k : ℕ) :
    let W : LaurentPolynomial ℝ := LaurentPolynomial.C (1 / 4 : ℝ) * LaurentPolynomial.T (-1) +
      LaurentPolynomial.C (1 / 2 : ℝ) + LaurentPolynomial.C (1 / 4 : ℝ) * LaurentPolynomial.T 1
    ∀ m : ℤ, (k : ℤ) < |m| → (W ^ k).coeff m = 0 := by
  intro W; induction k with
  | zero =>
    intro m hm; rw [pow_zero]; change (1 : LaurentPolynomial ℝ).coeff m = 0
    rw [← map_one LaurentPolynomial.C, LaurentPolynomial.C_apply,
      ite_eq_right (fun h ↦ by simp [h] at hm)]
  | succ k ih =>
    intro m hm; rw [pow_succ]
    have hW_expand : W ^ k * W =
        LaurentPolynomial.C (1 / 4 : ℝ) * (W ^ k * LaurentPolynomial.T (-1)) +
        LaurentPolynomial.C (1 / 2 : ℝ) * W ^ k +
        LaurentPolynomial.C (1 / 4 : ℝ) * (W ^ k * LaurentPolynomial.T 1) := by
      dsimp only [W]; ring
    rw [hW_expand, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
      add_apply, coeff_laurent_C_mul, coeff_laurent_C_mul, coeff_laurent_C_mul,
      coeff_laurent_mul_T, coeff_laurent_mul_T, ih (m - -1) (by rw [lt_abs] at hm ⊢; omega),
      ih m (by omega), ih (m - 1) (by rw [lt_abs] at hm ⊢; omega)]; ring

private lemma laurent_W_invert :
    let W : LaurentPolynomial ℝ := LaurentPolynomial.C (1 / 4 : ℝ) * LaurentPolynomial.T (-1) +
      LaurentPolynomial.C (1 / 2 : ℝ) + LaurentPolynomial.C (1 / 4 : ℝ) * LaurentPolynomial.T 1
    LaurentPolynomial.invert W = W := by
  intro W; dsimp only [W]
  simp only [map_add, map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, neg_neg]
  ring

private lemma realPoly_even_part_eval_sq {d : ℕ} {f : Polynomial ℝ} (hf_deg : f.natDegree ≤ d)
    (hf_par : HasParity (f.map (algebraMap ℝ ℂ)) d) :
    let P : Polynomial ℝ := 1 - f ^ 2
    let H : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (P.coeff (2 * k))
    H.natDegree ≤ d ∧ ∀ t : ℝ, H.eval (t ^ 2) = 1 - (f.eval t) ^ 2 := by
  intro P H
  have hP_deg : P.natDegree ≤ 2 * d := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (by rw [Polynomial.natDegree_one]; omega)
      ((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left 2 hf_deg)))
  have hP_odd (k : ℕ) : P.coeff (2 * k + 1) = 0 := by
    dsimp only [P]
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right (by omega), zero_sub, neg_eq_zero,
      sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun j hj_mem ↦ ?_
    rw [Finset.mem_range] at hj_mem
    by_cases hj : j % 2 = d % 2
    · have hc := hf_par _ (show (2 * k + 1 - j) % 2 ≠ d % 2 by omega)
      rw [Polynomial.coeff_map, Complex.coe_algebraMap, Complex.ofReal_eq_zero] at hc
      rw [hc, mul_zero]
    · have hc := hf_par _ hj
      rw [Polynomial.coeff_map, Complex.coe_algebraMap, Complex.ofReal_eq_zero] at hc
      rw [hc, zero_mul]
  have hP_sum :
      P = ∑ k ∈ Finset.range (d + 1), Polynomial.monomial (2 * k) (P.coeff (2 * k)) := by
    ext n; rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_monomial_apply]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · by_cases hk : k ≤ d
      · rw [Finset.sum_eq_single k (fun x _ hx ↦ ite_eq_right (by omega))
          (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h), ite_eq_left (by omega), two_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg.trans_lt (by omega))]
        exact (Finset.sum_eq_zero fun x hx ↦
          ite_eq_right (by rw [Finset.mem_range] at hx; omega)).symm
    · rw [hP_odd k]; exact (Finset.sum_eq_zero fun x _ ↦ ite_eq_right (by omega)).symm
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (Polynomial.natDegree_monomial_le _).trans (by rw [Finset.mem_range] at hk; omega), fun t ↦ ?_⟩
  rw [← show P.eval t = 1 - (f.eval t) ^ 2 by simp [P]]; conv_rhs => rw [hP_sum]
  simp only [H, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul]

private lemma laurent_W_cos_poly_props (d : ℕ) (H : Polynomial ℝ) :
    let W : LaurentPolynomial ℝ := LaurentPolynomial.C (1 / 4 : ℝ) * LaurentPolynomial.T (-1) +
      LaurentPolynomial.C (1 / 2 : ℝ) + LaurentPolynomial.C (1 / 4 : ℝ) * LaurentPolynomial.T 1
    let L : LaurentPolynomial ℝ := H.eval₂ LaurentPolynomial.C W
    H.natDegree ≤ d →
    (∀ n ∈ Finset.Icc (-(d : ℤ)) d, L.coeff (-n) = L.coeff n) ∧
      ∀ ψ : ℝ, Polynomial.unitCircleTrigSum d (fun n ↦ (L.coeff n : ℂ)) ψ =
        ((H.eval ((1 + Real.cos ψ) / 2) : ℝ) : ℂ) := by
  intro W L hH_deg
  have hL_deg (m : ℤ) (hm : (d : ℤ) < |m|) : L.coeff m = 0 := by
    have hH_sum : H = ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (H.coeff k) := by
      ext j; rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_monomial_apply]
      by_cases hj : j ≤ d
      · rw [Finset.sum_ite_eq (Finset.range (d + 1)) j,
          ite_eq_left (Finset.mem_range.mpr (by omega))]
      · rw [Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by rw [Finset.mem_range] at hk; omega)]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (hH_deg.trans_lt (by omega))
    dsimp only [L]; rw [hH_sum, ← Polynomial.coe_eval₂RingHom, map_sum, coeff_laurent_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, coeff_laurent_C_mul,
      laurent_W_pow_coeff_eq_zero k m (by omega), mul_zero]
  have hL_inv : LaurentPolynomial.invert L = L := by
    let invHom : LaurentPolynomial ℝ →+* LaurentPolynomial ℝ :=
      LaurentPolynomial.invert.toRingEquiv.toRingHom
    have hcomp : invHom.comp LaurentPolynomial.C = LaurentPolynomial.C := by
      ext r; simp [invHom, LaurentPolynomial.invert_C]
    change invHom (H.eval₂ LaurentPolynomial.C W) = H.eval₂ LaurentPolynomial.C W
    rw [Polynomial.hom_eval₂ H LaurentPolynomial.C invHom W, hcomp,
      show invHom W = W from laurent_W_invert]
  refine ⟨fun n _ ↦ by rw [← LaurentPolynomial.invert_apply, hL_inv], fun ψ ↦ ?_⟩
  let u : ℂˣ := Units.mk0 (Complex.exp (ψ * Complex.I)) (Complex.exp_ne_zero _)
  have hu_val (n : ℤ) : ((u ^ n : ℂˣ) : ℂ) = Complex.exp ((n : ℂ) * ψ * Complex.I) := by
    simp only [u, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    rw [← Complex.exp_intCast_mul]
    congr 1
    ring
  have hu_W : LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) u W =
      (((1 + Real.cos ψ) / 2 : ℝ) : ℂ) := by
    dsimp only [W]; simp only [map_add, map_mul, LaurentPolynomial.eval₂_C,
      LaurentPolynomial.eval₂_T, hu_val, Complex.coe_algebraMap]
    rw [show (((-1 : ℤ) : ℂ) * ψ * Complex.I) = ((-ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (((1 : ℤ) : ℂ) * ψ * Complex.I) = (ψ : ℂ) * Complex.I by push_cast; ring]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg]; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
  have heval_eq : LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) u L =
      ((H.eval ((1 + Real.cos ψ) / 2) : ℝ) : ℂ) := by
    dsimp only [L]; rw [Polynomial.hom_eval₂, hu_W]
    have hcomp : (LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) u).comp LaurentPolynomial.C =
        algebraMap ℝ ℂ := by ext r; simp
    rw [hcomp, ← Polynomial.eval_map, eval_map_ofReal_complex_qsp]
  have hL_sum : L = ∑ n ∈ Finset.Icc (-(d : ℤ)) d,
      LaurentPolynomial.C (L.coeff n) * LaurentPolynomial.T n := by
    ext m; rw [coeff_laurent_sum]
    simp_rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases hm : m ∈ Finset.Icc (-(d : ℤ)) d
    · rw [Finset.sum_ite_eq (Finset.Icc (-(d : ℤ)) d) m, ite_eq_left hm]
    · rw [Finset.sum_ite_eq (Finset.Icc (-(d : ℤ)) d) m, ite_eq_right hm]
      rw [Finset.mem_Icc] at hm; exact hL_deg m (by rw [lt_abs]; omega)
  rw [← heval_eq]; conv_rhs => rw [hL_sum, map_sum]
  dsimp only [Polynomial.unitCircleTrigSum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, hu_val,
      Complex.coe_algebraMap]

private lemma chebyshev_qsp_decomp_props (d : ℕ) (A : Polynomial ℝ) (hA_deg : A.natDegree ≤ d) :
    let g : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (A.coeff k) * Polynomial.Chebyshev.T ℝ ((2 * (k : ℤ) - d).natAbs : ℤ)
    let q₀ : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1),
      if (2 * (k : ℤ) - d) = 0 then 0 else
        Polynomial.C (A.coeff k * if 0 < 2 * (k : ℤ) - d then 1 else -1) *
          Polynomial.Chebyshev.U ℝ (((2 * (k : ℤ) - d).natAbs - 1 : ℕ) : ℤ)
    g.natDegree ≤ d ∧ q₀.natDegree ≤ d - 1 ∧
      HasParity (g.map (algebraMap ℝ ℂ)) d ∧
      HasParity (q₀.map (algebraMap ℝ ℂ)) (d - 1) ∧
      ∀ θ : ℝ, (g.eval (Real.cos θ)) ^ 2 + (Real.sin θ * q₀.eval (Real.cos θ)) ^ 2 =
        ‖(A.map (algebraMap ℝ ℂ)).eval (Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))‖ ^ 2 := by
  intro g q₀
  have hg_deg : g.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    rcases le_or_gt 0 (2 * (k : ℤ) - d) with h | h <;> omega
  have hq₀_deg : q₀.natDegree ≤ d - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    by_cases h0 : 2 * (k : ℤ) - d = 0
    · rw [ite_eq_left h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · rw [ite_eq_right h0]; refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.Chebyshev.natDegree_U,
        ← Int.natCast_succ, Int.natAbs_natCast]
      have hpos : 0 < (2 * (k : ℤ) - d).natAbs := Int.natAbs_pos.mpr h0
      rcases le_or_gt 0 (2 * (k : ℤ) - d) with h | h <;> omega
  have hg_par : HasParity (g.map (algebraMap ℝ ℂ)) d := by
    dsimp only [g]; rw [Polynomial.map_sum]
    refine Finset.sum_induction _ (fun s ↦ HasParity s d)
      (fun _ _ ha hb ↦ hasParity_add ha hb) (hasParity_zero d) fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.Chebyshev.map_T,
      ← Polynomial.smul_eq_C_mul]
    refine hasParity_smul _ ((hasParity_of_mod_eq ?_).mp (hasParity_chebyshev_T _))
    rcases le_or_gt 0 (2 * (k : ℤ) - d) with h | h <;> omega
  have hq₀_par : HasParity (q₀.map (algebraMap ℝ ℂ)) (d - 1) := by
    dsimp only [q₀]; rw [Polynomial.map_sum]
    refine Finset.sum_induction _ (fun s ↦ HasParity s (d - 1))
      (fun _ _ ha hb ↦ hasParity_add ha hb) (hasParity_zero (d - 1)) fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    by_cases h0 : 2 * (k : ℤ) - d = 0
    · rw [ite_eq_left h0, Polynomial.map_zero]; exact hasParity_zero (d - 1)
    · rw [ite_eq_right h0, Polynomial.map_mul, Polynomial.map_C, Polynomial.Chebyshev.map_U,
        ← Polynomial.smul_eq_C_mul]
      refine hasParity_smul _ ((hasParity_of_mod_eq ?_).mp (hasParity_chebyshev_U _))
      have hpos : 0 < (2 * (k : ℤ) - d).natAbs := Int.natAbs_pos.mpr h0
      rcases le_or_gt 0 (2 * (k : ℤ) - d) with h | h <;> omega
  refine ⟨hg_deg, hq₀_deg, hg_par, hq₀_par, fun θ ↦ ?_⟩
  let AC : Polynomial ℂ := A.map (algebraMap ℝ ℂ)
  let w : ℂ := Complex.exp (-(d : ℂ) * θ * Complex.I) *
    AC.eval (Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))
  have hA_sum : A = ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (A.coeff k) := by
    ext j; rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_monomial_apply]
    by_cases hj : j ≤ d
    · rw [Finset.sum_ite_eq (Finset.range (d + 1)) j,
        ite_eq_left (Finset.mem_range.mpr (by omega))]
    · rw [Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by rw [Finset.mem_range] at hk; omega)]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (hA_deg.trans_lt (by omega))
  have hexp_term (k : ℕ) : Complex.exp (-(d : ℂ) * θ * Complex.I) *
      (((A.coeff k : ℝ) : ℂ) * Complex.exp ((k : ℂ) * (((2 * θ : ℝ) : ℂ) * Complex.I))) =
      ((A.coeff k : ℝ) : ℂ) *
        Complex.exp ((((2 * (k : ℤ) - d : ℤ) : ℝ) : ℂ) * θ * Complex.I) := by
    have hex : Complex.exp (-(d : ℂ) * θ * Complex.I) *
        Complex.exp ((k : ℂ) * (((2 * θ : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((((2 * (k : ℤ) - d : ℤ) : ℝ) : ℂ) * θ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [mul_left_comm, hex]
  have hw_re : w.re = g.eval (Real.cos θ) := by
    dsimp only [w, AC]
    conv_lhs => rw [hA_sum, Polynomial.map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
    rw [Complex.re_sum]; dsimp only [g]; rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.map_monomial, Polynomial.eval_monomial, Complex.coe_algebraMap,
      ← Complex.exp_natCast_mul, hexp_term k, Complex.re_ofReal_mul,
      show ((((2 * (k : ℤ) - d : ℤ) : ℝ) : ℂ) * θ * Complex.I) =
        (((((2 * (k : ℤ) - d : ℤ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
    have hcos_abs : Real.cos (((2 * (k : ℤ) - d : ℤ) : ℝ) * θ) =
        Real.cos ((((2 * (k : ℤ) - d).natAbs : ℕ) : ℝ) * θ) := by
      rcases le_or_gt 0 (2 * (k : ℤ) - d) with h | h
      · rw [show ((2 * (k : ℤ) - d : ℤ) : ℝ) = ((2 * (k : ℤ) - d).natAbs : ℝ) from by
          rw [← Int.natAbs_of_nonneg h]; simp]
      · rw [show ((2 * (k : ℤ) - d : ℤ) : ℝ) = -((2 * (k : ℤ) - d).natAbs : ℝ) from by
          have h1 := Int.ofNat_natAbs_of_nonpos h.le
          rw [← show -((2 * (k : ℤ) - d).natAbs : ℤ) = 2 * (k : ℤ) - d by linarith]; simp,
          neg_mul, Real.cos_neg]
    have hcosT := Polynomial.Chebyshev.T_real_cos θ (((2 * (k : ℤ) - d).natAbs : ℕ) : ℤ)
    rw [Int.cast_natCast] at hcosT
    rw [hcos_abs, Polynomial.eval_mul, Polynomial.eval_C, ← hcosT]
  have hw_im : w.im = Real.sin θ * q₀.eval (Real.cos θ) := by
    dsimp only [w, AC]
    conv_lhs => rw [hA_sum, Polynomial.map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
    rw [Complex.im_sum]; dsimp only [q₀]; rw [Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.map_monomial, Polynomial.eval_monomial, Complex.coe_algebraMap,
      ← Complex.exp_natCast_mul, hexp_term k, Complex.im_ofReal_mul,
      show ((((2 * (k : ℤ) - d : ℤ) : ℝ) : ℂ) * θ * Complex.I) =
        (((((2 * (k : ℤ) - d : ℤ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
    by_cases h0 : 2 * (k : ℤ) - d = 0
    · simp [h0]
    · rw [ite_eq_right h0, Polynomial.eval_mul, Polynomial.eval_C]
      have hpos_nat_sub : ((((2 * (k : ℤ) - d).natAbs - 1 : ℕ) : ℤ) : ℝ) + 1 =
          ((2 * (k : ℤ) - d).natAbs : ℝ) := by
        have hlt : 0 < (2 * (k : ℤ) - d).natAbs := Int.natAbs_pos.mpr h0
        rw [Int.cast_natCast]
        exact_mod_cast (show (2 * (k : ℤ) - d).natAbs - 1 + 1 = (2 * (k : ℤ) - d).natAbs by omega)
      have hu := Polynomial.Chebyshev.U_real_cos θ (((2 * (k : ℤ) - d).natAbs - 1 : ℕ) : ℤ)
      by_cases hpos : 0 < 2 * (k : ℤ) - d
      · rw [ite_eq_left hpos, mul_one]
        have hpos_nat : ((2 * (k : ℤ) - d : ℤ) : ℝ) = ((2 * (k : ℤ) - d).natAbs : ℝ) := by
          rw [← Int.natAbs_of_nonneg hpos.le]; simp
        rw [show Real.sin (((2 * (k : ℤ) - d : ℤ) : ℝ) * θ) = (Polynomial.Chebyshev.U ℝ
          (((2 * (k : ℤ) - d).natAbs - 1 : ℕ) : ℤ)).eval (Real.cos θ) * Real.sin θ by
          rw [hpos_nat, ← hpos_nat_sub]; exact hu.symm]; ring
      · rw [ite_eq_right hpos]
        have hneg_nat : ((2 * (k : ℤ) - d : ℤ) : ℝ) = -((2 * (k : ℤ) - d).natAbs : ℝ) := by
          have h1 := Int.ofNat_natAbs_of_nonpos (not_lt.mp hpos)
          rw [← show -((2 * (k : ℤ) - d).natAbs : ℤ) = 2 * (k : ℤ) - d by linarith]; simp
        rw [show Real.sin (((2 * (k : ℤ) - d : ℤ) : ℝ) * θ) = -((Polynomial.Chebyshev.U ℝ
          (((2 * (k : ℤ) - d).natAbs - 1 : ℕ) : ℤ)).eval (Real.cos θ) * Real.sin θ) by
          rw [hneg_nat, neg_mul, Real.sin_neg, ← hpos_nat_sub, ← hu]]; ring
  have hw_normSq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hw_norm : ‖w‖ ^ 2 = ‖AC.eval (Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))‖ ^ 2 := by
    dsimp only [w]; rw [norm_mul, show ‖Complex.exp (-(d : ℂ) * θ * Complex.I)‖ = 1 by
      rw [show (-(d : ℂ) * θ * Complex.I) = ((-(d : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I], one_mul]
  rw [← hw_re, ← hw_im, hw_normSq, hw_norm]

/-- **Real-Polynomial QSP Pair Existence (Gilyén–Su–Low–Wiebe 2019, Theorem 4)**:
For every degree bound $d \in \mathbb{N}$ and real polynomial $f \in \mathbb{R}[X]$ of degree
$\le d$, parity $d \bmod 2$, and $|f(t)| \le 1$ for all $t \in [-1, 1]$, there exist complex
polynomials $p, q \in \mathbb{C}[X]$ such that $\deg(p) \le d$, $p$ has parity $d \bmod 2$,
$q = 0$ if $d = 0$ and $\deg(q) \le d - 1$ with parity $(d - 1) \bmod 2$ if $d > 0$,
$|p(t)|^2 + (1 - t^2)|q(t)|^2 = 1$ for all $t \in [-1, 1]$, and
$\mathrm{Re}\bigl(i^d p(t)\bigr) = f(t)$ for all $t \in \mathbb{R}$. -/
theorem exists_qspPolyPair_of_realPoly (d : ℕ) (f : Polynomial ℝ)
    (hf_deg : f.natDegree ≤ d) (hf_par : HasParity (f.map (algebraMap ℝ ℂ)) d)
    (hf_bound : ∀ t : ℝ, |t| ≤ 1 → |f.eval t| ≤ 1) :
    ∃ p q : Polynomial ℂ,
      p.natDegree ≤ d ∧
      (d = 0 → q = 0) ∧
      (0 < d → q.natDegree ≤ d - 1 ∧ HasParity q (d - 1)) ∧
      HasParity p d ∧
      (∀ t : ℝ, |t| ≤ 1 →
        ‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1) ∧
      (∀ t : ℝ, (Complex.I ^ d * p.eval (t : ℂ)).re = f.eval t) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · have hf_C : f = Polynomial.C (f.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf_deg)
    let a : ℝ := f.coeff 0
    have ha : |a| ≤ 1 := by
      have h0 := hf_bound 0 (by norm_num); rwa [hf_C, Polynomial.eval_C] at h0
    have ha_sq : 0 ≤ 1 - a ^ 2 := by nlinarith [abs_le.mp ha]
    let p : Polynomial ℂ := Polynomial.C ((a : ℂ) + Complex.I * (Real.sqrt (1 - a ^ 2) : ℂ))
    refine ⟨p, 0, (Polynomial.natDegree_C _).le, fun _ ↦ rfl, fun h ↦ absurd h (by omega),
      hasParity_C _ (by rfl), fun t _ ↦ ?_, fun t ↦ ?_⟩
    · dsimp only [p]; rw [Polynomial.eval_C, Polynomial.eval_zero, norm_zero, zero_pow two_ne_zero,
        mul_zero, add_zero, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul,
        zero_add, Real.mul_self_sqrt ha_sq]
      ring
    · dsimp only [p]; rw [pow_zero, one_mul, Polynomial.eval_C, hf_C, Polynomial.eval_C]; simp [a]
  · obtain ⟨H_deg, hH_eval⟩ := realPoly_even_part_eval_sq hf_deg hf_par
    let P : Polynomial ℝ := 1 - f ^ 2
    let H : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (P.coeff (2 * k))
    let W : LaurentPolynomial ℝ := LaurentPolynomial.C (1 / 4 : ℝ) * LaurentPolynomial.T (-1) +
      LaurentPolynomial.C (1 / 2 : ℝ) + LaurentPolynomial.C (1 / 4 : ℝ) * LaurentPolynomial.T 1
    let L : LaurentPolynomial ℝ := H.eval₂ LaurentPolynomial.C W
    obtain ⟨hL_symm, hL_eval⟩ := laurent_W_cos_poly_props d H H_deg
    have hL_nonneg : ∀ ψ : ℝ, 0 ≤
        (Polynomial.unitCircleTrigSum d (fun n ↦ (L.coeff n : ℂ)) ψ).re := by
      intro ψ; rw [hL_eval ψ, Complex.ofReal_re]
      have hcos_sq : (Real.cos (ψ / 2)) ^ 2 = (1 + Real.cos ψ) / 2 := by
        have h2 := Real.cos_two_mul (ψ / 2)
        rw [show 2 * (ψ / 2) = ψ by ring] at h2; linarith [Real.cos_sq_add_sin_sq (ψ / 2)]
      rw [← hcos_sq, hH_eval (Real.cos (ψ / 2))]
      nlinarith [abs_le.mp (hf_bound (Real.cos (ψ / 2)) (Real.abs_cos_le_one _))]
    obtain ⟨A, hA_deg, hA, _⟩ := Polynomial.exists_real_trig_fejerRiesz_factorization hL_symm
      hL_nonneg
    let g : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (A.coeff k) * Polynomial.Chebyshev.T ℝ ((2 * (k : ℤ) - d).natAbs : ℤ)
    let q₀ : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1),
      if (2 * (k : ℤ) - d) = 0 then 0 else
        Polynomial.C (A.coeff k * if 0 < 2 * (k : ℤ) - d then 1 else -1) *
          Polynomial.Chebyshev.U ℝ (((2 * (k : ℤ) - d).natAbs - 1 : ℕ) : ℤ)
    obtain ⟨hg_deg, hq₀_deg, hg_par, hq₀_par, hcheb_id⟩ := chebyshev_qsp_decomp_props d A hA_deg
    have htrig_id (θ : ℝ) : (g.eval (Real.cos θ)) ^ 2 +
        (Real.sin θ * q₀.eval (Real.cos θ)) ^ 2 = 1 - (f.eval (Real.cos θ)) ^ 2 := by
      have hA_eq := hA (2 * θ); rw [hL_eval (2 * θ), Complex.ofReal_re] at hA_eq
      have hcos_sq : (Real.cos θ) ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
        have h2 := Real.cos_two_mul θ; linarith [Real.cos_sq_add_sin_sq θ]
      rw [← hcos_sq, hH_eval (Real.cos θ)] at hA_eq
      exact (hcheb_id θ).trans hA_eq.symm
    let p : Polynomial ℂ :=
      (-Complex.I) ^ d • (f.map (algebraMap ℝ ℂ) + Complex.I • g.map (algebraMap ℝ ℂ))
    let q : Polynomial ℂ := q₀.map (algebraMap ℝ ℂ)
    have hp_eval (t : ℝ) : p.eval (t : ℂ) = (-Complex.I) ^ d *
        (((f.eval t : ℝ) : ℂ) + Complex.I * ((g.eval t : ℝ) : ℂ)) := by
      dsimp only [p]; rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_add, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        eval_map_ofReal_complex_qsp, eval_map_ofReal_complex_qsp]
    refine ⟨p, q, ?_, fun h ↦ absurd h hd0, fun _ ↦ ⟨?_, hq₀_par⟩, ?_, fun t ht ↦ ?_, fun t ↦ ?_⟩
    · exact (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans
        (max_le (Polynomial.natDegree_map_le.trans hf_deg)
          ((Polynomial.natDegree_smul_le _ _).trans (Polynomial.natDegree_map_le.trans hg_deg))))
    · exact Polynomial.natDegree_map_le.trans hq₀_deg
    · exact hasParity_smul _ (hasParity_add hf_par (hasParity_smul _ hg_par))
    · set θ : ℝ := Real.arccos t
      have hcos_t : Real.cos θ = t := Real.cos_arccos (abs_le.mp ht).1 (abs_le.mp ht).2
      have hsin_sq : Real.sin θ ^ 2 = 1 - t ^ 2 := by
        have h := Real.cos_sq_add_sin_sq θ; rw [hcos_t] at h; linarith
      have hid := htrig_id θ; rw [hcos_t] at hid
      have hp_norm : ‖p.eval (t : ℂ)‖ ^ 2 = f.eval t ^ 2 + g.eval t ^ 2 := by
        rw [hp_eval t, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have hq_norm : ‖q.eval (t : ℂ)‖ ^ 2 = q₀.eval t ^ 2 := by
        dsimp only [q]
        rw [eval_map_ofReal_complex_qsp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hp_norm, hq_norm, ← hsin_sq]; linear_combination hid
    · have hI2 : Complex.I * (-Complex.I) = (1 : ℂ) := by ring_nf; simp
      have hprod : Complex.I ^ d * p.eval (t : ℂ) =
          ((f.eval t : ℝ) : ℂ) + Complex.I * ((g.eval t : ℝ) : ℂ) := by
        rw [hp_eval t, ← mul_assoc, ← mul_pow, hI2, one_pow, one_mul]
      rw [hprod]; simp

/-- **Real-Polynomial QSP Phase Sequence Existence**:
For every degree bound $d \in \mathbb{N}$ and real polynomial $f \in \mathbb{R}[X]$ of degree
$\le d$, parity $d \bmod 2$, and $|f(t)| \le 1$ for all $t \in [-1, 1]$, there exists a phase
sequence $\Phi \in \mathbb{R}^{d+1}$ whose single-qubit QSP circuit matrix satisfies
$\mathrm{Re}\bigl(i^d (U_\Phi(t))_{0,0}\bigr) = f(t)$ for all $t \in [-1, 1]$. -/
theorem exists_qspCircuitMatrix_realPoly (d : ℕ) (f : Polynomial ℝ)
    (hf_deg : f.natDegree ≤ d) (hf_par : HasParity (f.map (algebraMap ℝ ℂ)) d)
    (hf_bound : ∀ t : ℝ, |t| ≤ 1 → |f.eval t| ≤ 1) :
    ∃ Φ : Fin (d + 1) → ℝ, ∀ t : ℝ, |t| ≤ 1 →
      (Complex.I ^ d * qspCircuitMatrix Φ t false false).re = f.eval t := by
  obtain ⟨p, q, hpdeg, hq0, hqdeg, hppar, hnorm, hre⟩ :=
    exists_qspPolyPair_of_realPoly d f hf_deg hf_par hf_bound
  obtain ⟨Φ, hΦ⟩ :=
    (exists_qspCircuitMatrix_eq_iff d p q).mpr ⟨hpdeg, hq0, hqdeg, hppar, hnorm⟩
  refine ⟨Φ, fun t ht ↦ ?_⟩
  rw [hΦ t ht, qspTargetMatrix_false_false, hre t]

end QSPTheorem

end QuantumInformation
