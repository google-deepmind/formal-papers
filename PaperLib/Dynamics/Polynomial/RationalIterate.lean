module

public import PaperLib.Dynamics.Polynomial.IterateTaylorCongruence
public import PaperLib.Dynamics.Polynomial.ProjectiveLine
public import Mathlib.Algebra.Polynomial.Homogenize

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.Polynomial.Homogenize.Basic
import TauCeti.Algebra.Polynomial.Homogenize.Evaluation
import TauCeti.Algebra.Polynomial.Homogenize.Roots
import TauCeti.Algebra.Polynomial.Homogenize.SignVariations
import TauCeti.Algebra.Polynomial.Homogenize.Substitution

/-!
# Dehomogenized Univariate Rational Iterates on the Projective Line

This module formalizes degree-$d$ homogenized univariate polynomial composition $\Phi_d(p; A, B)$
(`Polynomial.homComp`) and its bridge to `Polynomial.homogenize` and `MvPolynomial.mvComp`,
dehomogenized univariate iterate polynomial pairs $(p_n, q_n)$ of formal degree $d$
(`Polynomial.iteratePair`, `Polynomial.iterateP`, `Polynomial.iterateQ`), coprime rational map pairs
(`Polynomial.IsRationalMapPair`), preservation of coprimality and formal degree $d^n$ under
iteration, compatibility of projective evaluation (`Polynomial.evalP1`) with iteration,
`Polynomial.polyIterate` at $q = 1$, and `P1.equivProjectivization`, degree criteria at $\infty$,
and iterated projective and affine preimage fibers (`Polynomial.iteratedPreimageP1`,
`Polynomial.iteratedPreimageParentP1`, `Polynomial.iteratedPreimage`).

## Main declarations
- `Polynomial.homComp`, `Polynomial.aeval_homogenize_eq_homComp`, `Polynomial.homogenize_homComp`,
  `Polynomial.homComp_one_right`: degree-$d$ homogenized univariate polynomial composition
  $\Phi_d(p; A, B)$, its homogenization bridge, and specialization at $B = 1$ to `Polynomial.comp`.
- `Polynomial.iteratePair`, `Polynomial.iterateP`, `Polynomial.iterateQ`: dehomogenized iterate
  polynomial pairs $(p_n, q_n)$ of formal degree $d$.
- `Polynomial.IsRationalMapPair`, `Polynomial.isRationalMapPair_iff_hasNoCommonProjRoot`,
  `Polynomial.IsRationalMapPair.hasNoCommonProjRoot`, `Polynomial.IsRationalMapPair.iterate`:
  coprime rational map pairs of formal degree $d$, projective root characterization, and
  preservation of coprimality and formal degree $d^n$ under iteration.
- `Polynomial.evalP1`, `Polynomial.evalP1_iterate`, `Polynomial.iterateP_one_right`,
  `Polynomial.evalP1_iterate_one_right_finite`, `Polynomial.equivProjectivization_evalP1`: induced
  rational maps on $\mathbb{P}^1(L)$, compatibility with iteration, specialization at $q = 1$ to
  `Polynomial.polyIterate`, and conjugacy across `P1.equivProjectivization`.
- `Polynomial.iteratedPreimageP1`, `Polynomial.iteratedPreimageParentP1`,
  `Polynomial.iteratedPreimage`: projective and affine $n$-th iterated preimage fibers and the
  preimage-tree parent map.

## Source correspondence
- Section
- Definition: `Polynomial.homComp`, `Polynomial.homComp_def`,
  `Polynomial.natDegree_homComp_le`, `Polynomial.homComp_zero`, `Polynomial.homComp_add`,
  `Polynomial.homComp_sub`, `Polynomial.homComp_sum`, `Polynomial.homComp_C_mul`,
  `Polynomial.homComp_C`, `Polynomial.homComp_one`, `Polynomial.homComp_one_X`,
  `Polynomial.homComp_X_pow`, `Polynomial.homComp_C_mul_X_pow`, `Polynomial.homComp_mul`,
  `Polynomial.homComp_X_one`, `Polynomial.map_homComp`, `Polynomial.aeval_homComp`,
  `Polynomial.eval_homComp`, `Polynomial.homComp_eq_sum_range_natDegree`,
  `Polynomial.homComp_one_right`, `Polynomial.homComp_C_mul_right`, `Polynomial.homComp_X_sub_C`,
  `Polynomial.homComp_X_sub_C_pow`, `Polynomial.homComp_X_sub_C_pow_eq`,
  `Polynomial.iteratePair`, `Polynomial.iteratePair_zero`, `Polynomial.iteratePair_succ`,
  `Polynomial.iterateP`, `Polynomial.iterateP_def`, `Polynomial.iterateQ`,
  `Polynomial.iterateQ_def`, `Polynomial.iterateP_zero`, `Polynomial.iterateQ_zero`,
  `Polynomial.iterateP_one`, `Polynomial.iterateQ_one`, `Polynomial.iterateP_succ`,
  `Polynomial.iterateQ_succ`, `Polynomial.iterateP_succ'`, `Polynomial.iterateQ_succ'`,
  `Polynomial.iterateP_succ_of_ge`, `Polynomial.iterateQ_succ_of_ge`,
  `Polynomial.iterateP_succ_of_le`, `Polynomial.iterateQ_succ_of_le`,
  `Polynomial.natDegree_iterateP_le`, `Polynomial.natDegree_iterateQ_le`,
  `Polynomial.IsRationalMapPair`, `Polynomial.isRationalMapPair_def`,
  `Polynomial.isRationalMapPair_iff`, `Polynomial.IsRationalMapPair.ne_zero_or_ne_zero`,
  `Polynomial.IsRationalMapPair.max_natDegree`, `Polynomial.IsRationalMapPair.isCoprime`,
  `Polynomial.IsRationalMapPair.natDegree_left_le`,
  `Polynomial.IsRationalMapPair.natDegree_right_le`, `Polynomial.IsRationalMapPair.coeff_ne_zero`,
  `Polynomial.IsRationalMapPair.natDegree_right_eq_of_coeff_ne_zero`,
  `Polynomial.IsRationalMapPair.natDegree_left_eq_of_coeff_ne_zero`,
  `Polynomial.isRationalMapPair_X_sq_add_one_X_sq`, `Polynomial.exists_isRationalMapPair`,
  `Polynomial.not_isRationalMapPair_X_sq_X`, `Polynomial.exists_not_isRationalMapPair`,
  `Polynomial.evalP1`, `Polynomial.evalP1_def`, `Polynomial.evalP1_finite`,
  `Polynomial.evalP1_infty`, `Polynomial.evalP1_C_mul`, `Polynomial.iteratedPreimageP1`,
  `Polynomial.iteratedPreimageP1_def`, `Polynomial.mem_iteratedPreimageP1_iff`,
  `Polynomial.iteratedPreimageP1_zero`, `Polynomial.evalP1_mem_iteratedPreimageP1`,
  `Polynomial.iteratedPreimageParentP1`, `Polynomial.iteratedPreimageParentP1_def`,
  `Polynomial.coe_iteratedPreimageParentP1`, `Polynomial.iteratedPreimage`,
  `Polynomial.iteratedPreimage_def`, `Polynomial.mem_iteratedPreimage_iff`,
  `Polynomial.iteratedPreimage_zero`
- Proposition:
  `Polynomial.aeval_homogenize_eq_homComp`, `Polynomial.homogenize_homComp`,
  `Polynomial.homogenize_iterateP`, `Polynomial.homogenize_iterateQ`,
  `Polynomial.aeval_X_one_homIterateP`, `Polynomial.aeval_X_one_homIterateQ`,
  `Polynomial.iterateP_add`, `Polynomial.iterateQ_add`, `Polynomial.map_iterateP`,
  `Polynomial.map_iterateQ`, `Polynomial.iterateP_C_mul`, `Polynomial.iterateQ_C_mul`,
  `Polynomial.iterateQ_one_right`, `Polynomial.iterateP_one_right`,
  `Polynomial.iteratePair_one_right`, `Polynomial.isRationalMapPair_iff_hasNoCommonProjRoot`,
  `Polynomial.IsRationalMapPair.hasNoCommonProjRoot`, `Polynomial.IsRationalMapPair.iterate`,
  `Polynomial.IsRationalMapPair.isCoprime_iterate`,
  `Polynomial.IsRationalMapPair.max_natDegree_iterate`, `Polynomial.evalP1_iterate`,
  `Polynomial.evalP1_iterate_add`, `Polynomial.mem_iteratedPreimageP1_iff_evalP1_iterate`,
  `Polynomial.evalP1_one_right_finite`, `Polynomial.evalP1_iterate_one_right_finite`,
  `Polynomial.equivProjectivization_evalP1`, `Polynomial.equivProjectivization_evalP1_iterate`,
  `Polynomial.IsRationalMapPair.natDegree_right_eq_of_evalP1_infty_ne_infty`,
  `Polynomial.IsRationalMapPair.natDegree_left_eq_of_evalP1_infty_ne_zero`,
  `Polynomial.IsRationalMapPair.natDegree_iterateP_of_iterate_infty_ne_zero`,
  `Polynomial.evalP1_X_sq_add_one_div_X_sq_finite_one`,
  `Polynomial.evalP1_X_sq_add_one_div_X_sq_finite_zero`,
  `Polynomial.evalP1_X_sq_add_one_div_X_sq_infty`
-/

@[expose] public section

namespace Polynomial

section HomCompSemiring

variable {R S : Type*} [CommSemiring R]

/-- Degree-$d$ homogenized univariate polynomial composition
$\Phi_d(p; A, B) := \sum_{i=0}^d p_i A^i B^{d - i} \in R[X]$ over a commutative semiring $R$. -/
noncomputable def homComp (d : ℕ) (p A B : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * A ^ i * B ^ (d - i)

/-- Explicit finite-sum unfolding of `Polynomial.homComp`. -/
lemma homComp_def (d : ℕ) (p A B : R[X]) :
    homComp d p A B = ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * A ^ i * B ^ (d - i) := rfl

/-- If $\deg A \le m$ and $\deg B \le m$, then $\deg \Phi_d(p; A, B) \le d m$. -/
lemma natDegree_homComp_le (d : ℕ) (p : R[X]) {A B : R[X]} {m : ℕ}
    (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m) :
    (homComp d p A B).natDegree ≤ d * m := by
  rw [homComp_def]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (C (p.coeff i) * A ^ i * B ^ (d - i)).natDegree
      ≤ (C (p.coeff i) * A ^ i).natDegree + (B ^ (d - i)).natDegree := natDegree_mul_le
    _ ≤ (A ^ i).natDegree + (B ^ (d - i)).natDegree :=
        Nat.add_le_add_right (natDegree_C_mul_le _ _) _
    _ ≤ i * m + (d - i) * m :=
        Nat.add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_left i hA))
          (natDegree_pow_le.trans (Nat.mul_le_mul_left (d - i) hB))
    _ = d * m := by rw [← Nat.add_mul, Nat.add_sub_of_le hi_le]

/-- `Polynomial.homComp` coincides with evaluating `Polynomial.homogenize` at $(A, B)$. -/
lemma aeval_homogenize_eq_homComp (d : ℕ) (p A B : R[X]) :
    MvPolynomial.aeval ![A, B] (p.homogenize d) = homComp d p A B := by
  rw [aeval_homogenize_eq_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, homComp_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← C_eq_algebraMap, mul_assoc]

private lemma aeval_X_one_mvComp_homogenize (d m : ℕ) (p : R[X]) {A B : R[X]}
    (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m) :
    MvPolynomial.aeval ![X, 1]
      (MvPolynomial.mvComp (p.homogenize d) (A.homogenize m) (B.homogenize m)) =
      homComp d p A B := by
  rw [MvPolynomial.aeval_mvComp, aeval_homogenize_X_one A hA, aeval_homogenize_X_one B hB,
    aeval_homogenize_eq_homComp]

/-- Applying `Polynomial.homogenize` to `Polynomial.homComp` at degree $d m$ equals the bivariate
composition `MvPolynomial.mvComp` of the homogenizations whenever $\deg A \le m$ and
$\deg B \le m$. -/
lemma homogenize_homComp (d m : ℕ) (p : R[X]) {A B : R[X]}
    (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m) :
    (homComp d p A B).homogenize (d * m) =
      MvPolynomial.mvComp (p.homogenize d) (A.homogenize m) (B.homogenize m) :=
  homogenize_eq_of_isHomogeneous
    ((isHomogeneous_homogenize p).mvComp (isHomogeneous_homogenize A) (isHomogeneous_homogenize B))
    (aeval_X_one_mvComp_homogenize d m p hA hB)

/-- Degree-$d$ homogenized composition of $0 \in R[X]$ with $(A, B)$ vanishes. -/
@[simp, grind =] lemma homComp_zero (d : ℕ) (A B : R[X]) : homComp d 0 A B = 0 := by
  simp [homComp_def]

/-- Additivity of `Polynomial.homComp` in the outer polynomial. -/
lemma homComp_add (d : ℕ) (p q A B : R[X]) :
    homComp d (p + q) A B = homComp d p A B + homComp d q A B := by
  rw [← aeval_homogenize_eq_homComp, ← aeval_homogenize_eq_homComp,
    ← aeval_homogenize_eq_homComp, homogenize_add, map_add]

/-- Finite-sum linearity of `Polynomial.homComp` in the outer polynomial. -/
lemma homComp_sum {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → R[X]) (A B : R[X]) :
    homComp d (∑ i ∈ s, f i) A B = ∑ i ∈ s, homComp d (f i) A B := by
  simp only [← aeval_homogenize_eq_homComp, homogenize_finsetSum, map_sum]

/-- Scalar linearity of `Polynomial.homComp` in the outer polynomial. -/
lemma homComp_C_mul (d : ℕ) (c : R) (p A B : R[X]) :
    homComp d (C c * p) A B = C c * homComp d p A B := by
  rw [← aeval_homogenize_eq_homComp, ← aeval_homogenize_eq_homComp, homogenize_C_mul,
    map_mul, MvPolynomial.aeval_C, C_eq_algebraMap]

/-- Degree-$d$ homogenized composition of $C c \in R[X]$ with $(A, B)$ equals $C c \cdot B^d$. -/
lemma homComp_C (d : ℕ) (c : R) (A B : R[X]) : homComp d (C c) A B = C c * B ^ d := by
  rw [← aeval_homogenize_eq_homComp, homogenize_C]; simp [C_eq_algebraMap]

/-- Degree-$d$ homogenized composition of $1 \in R[X]$ with $(A, B)$ equals $B^d$. -/
@[simp, grind =] lemma homComp_one (d : ℕ) (A B : R[X]) : homComp d 1 A B = B ^ d := by
  simpa using homComp_C d (1 : R) A B

/-- Degree-$1$ homogenized composition of $X \in R[X]$ with $(A, B)$ equals $A$. -/
@[simp, grind =] lemma homComp_one_X (A B : R[X]) : homComp 1 X A B = A := by
  rw [← aeval_homogenize_eq_homComp, homogenize_X one_ne_zero]; simp

/-- For $k \le m$, the degree-$m$ homogenized composition of $X^k$ with $(A, B)$ equals
$A^k B^{m - k}$. -/
lemma homComp_X_pow {m k : ℕ} (hk : k ≤ m) (A B : R[X]) :
    homComp m (X ^ k) A B = A ^ k * B ^ (m - k) := by
  rw [← aeval_homogenize_eq_homComp, homogenize_X_pow hk]; simp

/-- For $k \le m$, the degree-$m$ homogenized composition of $C c \cdot X^k$ with $(A, B)$ equals
$C c \cdot A^k B^{m - k}$. -/
lemma homComp_C_mul_X_pow {m k : ℕ} (hk : k ≤ m) (c : R) (A B : R[X]) :
    homComp m (C c * X ^ k) A B = C c * A ^ k * B ^ (m - k) := by
  rw [homComp_C_mul, homComp_X_pow hk, mul_assoc]

/-- Multiplicativity of `Polynomial.homComp` when $\deg p \le m$ and $\deg q \le n$. -/
lemma homComp_mul {p q : R[X]} {m n : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (A B : R[X]) : homComp (m + n) (p * q) A B = homComp m p A B * homComp n q A B := by
  simp only [← aeval_homogenize_eq_homComp, homogenize_mul p q hm hn, map_mul]

/-- Evaluating `Polynomial.homComp` at $(X, 1)$ recovers $p$ when $\deg p \le d$. -/
lemma homComp_X_one {p : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) : homComp d p X 1 = p := by
  rw [← aeval_homogenize_eq_homComp, aeval_homogenize_X_one p hp]

/-- Compatibility of `Polynomial.homComp` with `Polynomial.map` along a ring homomorphism
$f : R \to S$. -/
lemma map_homComp [CommSemiring S] (f : R →+* S) (d : ℕ) (p A B : R[X]) :
    (homComp d p A B).map f = homComp d (p.map f) (A.map f) (B.map f) := by
  simp [homComp_def, Polynomial.map_sum]

/-- Algebra evaluation of `Polynomial.homComp` via `Polynomial.homogenize`. -/
lemma aeval_homComp [CommSemiring S] [Algebra R S] (d : ℕ) (p A B : R[X]) (x : S) :
    aeval x (homComp d p A B) =
      MvPolynomial.aeval ![aeval x A, aeval x B] (p.homogenize d) := by
  rw [← aeval_homogenize_eq_homComp]
  induction p.homogenize d using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => fin_cases i <;> simp [hf]

/-- Pointwise evaluation formula for `Polynomial.homComp` at $x \in R$. -/
lemma eval_homComp (d : ℕ) (p A B : R[X]) (x : R) :
    (homComp d p A B).eval x =
      ∑ i ∈ Finset.range (d + 1), p.coeff i * (A.eval x) ^ i * (B.eval x) ^ (d - i) := by
  simp [homComp_def, eval_finsetSum]

/-- Truncated sum formula for `Polynomial.homComp` up to `p.natDegree` when $\deg p \le d$. -/
lemma homComp_eq_sum_range_natDegree {p : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) (A B : R[X]) :
    homComp d p A B =
      ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * A ^ i * B ^ (d - i) := by
  rw [homComp_def]; symm
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hp 1)) fun i _ hi ↦ ?_
  rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hi
  simp [coeff_eq_zero_of_natDegree_lt hi]

/-- Specializing `Polynomial.homComp` at $B = 1$ recovers polynomial composition $p \circ A$
whenever $\deg p \le d$. -/
lemma homComp_one_right {p : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) (A : R[X]) :
    homComp d p A 1 = p.comp A := by
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  simp [homComp_def, sum_comp]

/-- Homogeneous rescaling of $(p, q)$ by $c \in R$ in `Polynomial.homComp`:
$\Phi_d(g; c p, c q) = c^d \Phi_d(g; p, q)$. -/
lemma homComp_C_mul_right (d : ℕ) (g : R[X]) (c : R) (p q : R[X]) :
    homComp d g (C c * p) (C c * q) = C (c ^ d) * homComp d g p q := by
  rw [← aeval_homogenize_eq_homComp, ← aeval_homogenize_eq_homComp,
    MvPolynomial.aeval_scale_of_isHomogeneous (isHomogeneous_homogenize g), C_pow]

end HomCompSemiring

section HomCompCommRing

variable {R : Type*} [CommRing R]

/-- Compatibility of `Polynomial.homComp` with subtraction in the outer polynomial. -/
lemma homComp_sub (d : ℕ) (p q A B : R[X]) :
    homComp d (p - q) A B = homComp d p A B - homComp d q A B := by
  rw [← aeval_homogenize_eq_homComp, ← aeval_homogenize_eq_homComp,
    ← aeval_homogenize_eq_homComp, homogenize_sub, map_sub]

/-- For $y_0 \in R$ and $A, B \in R[X]$, $\Phi_1(X - y_0; A, B) = A - y_0 B$. -/
lemma homComp_X_sub_C (y₀ : R) (A B : R[X]) :
    homComp 1 (X - C y₀) A B = A - C y₀ * B := by
  rw [homComp_sub, homComp_one_X, homComp_C, pow_one]

/-- For $y_0 \in R$, $A, B \in R[X]$, and $k \in \mathbb{N}$,
$\Phi_k((X - y_0)^k; A, B) = \Phi_1(X - y_0; A, B)^k$. -/
lemma homComp_X_sub_C_pow (y₀ : R) (A B : R[X]) (k : ℕ) :
    homComp k ((X - C y₀) ^ k) A B = (homComp 1 (X - C y₀) A B) ^ k := by
  induction k with
  | zero => simp [homComp_one]
  | succ k ih =>
    have hk_le : ((X - C y₀) ^ k).natDegree ≤ k :=
      natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k (natDegree_X_sub_C_le y₀))
    rw [pow_succ, pow_succ, homComp_mul hk_le (natDegree_X_sub_C_le y₀), ih]

/-- For $y_0 \in R$, $A, B \in R[X]$, and $k \in \mathbb{N}$,
$\Phi_k((X - y_0)^k; A, B) = (A - y_0 B)^k$. -/
lemma homComp_X_sub_C_pow_eq (y₀ : R) (A B : R[X]) (k : ℕ) :
    homComp k ((X - C y₀) ^ k) A B = (A - C y₀ * B) ^ k := by
  rw [homComp_X_sub_C_pow, homComp_X_sub_C]

end HomCompCommRing

section DehomogenizedIterates

variable {R S : Type*} [CommSemiring R]

/-- Dehomogenized iterate polynomial pairs $(p_n, q_n)$ of formal degree $d$ for $p, q \in R[X]$,
defined recursively by $(p_0, q_0) = (X, 1)$ and
$(p_{n+1}, q_{n+1}) = (\Phi_d(p; p_n, q_n), \Phi_d(q; p_n, q_n))$. -/
noncomputable def iteratePair (d : ℕ) (p q : R[X]) : ℕ → R[X] × R[X]
  | 0 => (X, 1)
  | n + 1 =>
    (homComp d p (iteratePair d p q n).1 (iteratePair d p q n).2,
    homComp d q (iteratePair d p q n).1 (iteratePair d p q n).2)

/-- Base case of `Polynomial.iteratePair`: the $0$-th dehomogenized iterate pair is $(X, 1)$. -/
@[simp, grind =] lemma iteratePair_zero (d : ℕ) (p q : R[X]) : iteratePair d p q 0 = (X, 1) := rfl

/-- Recursive step of `Polynomial.iteratePair` applying `Polynomial.homComp` to $(p, q)$ and the
$n$-th iterate pair. -/
@[simp, grind =] lemma iteratePair_succ (d : ℕ) (p q : R[X]) (n : ℕ) :
    iteratePair d p q (n + 1) =
      (homComp d p (iteratePair d p q n).1 (iteratePair d p q n).2,
      homComp d q (iteratePair d p q n).1 (iteratePair d p q n).2) := rfl

/-- Numerator polynomial $p_n$ of the $n$-th dehomogenized iterate pair $(p_n, q_n)$. -/
noncomputable def iterateP (d : ℕ) (p q : R[X]) (n : ℕ) : R[X] := (iteratePair d p q n).1

/-- Definitional projection of `Polynomial.iterateP` from `Polynomial.iteratePair`. -/
lemma iterateP_def (d : ℕ) (p q : R[X]) (n : ℕ) :
    iterateP d p q n = (iteratePair d p q n).1 := rfl

/-- Denominator polynomial $q_n$ of the $n$-th dehomogenized iterate pair $(p_n, q_n)$. -/
noncomputable def iterateQ (d : ℕ) (p q : R[X]) (n : ℕ) : R[X] := (iteratePair d p q n).2

/-- Definitional projection of `Polynomial.iterateQ` from `Polynomial.iteratePair`. -/
lemma iterateQ_def (d : ℕ) (p q : R[X]) (n : ℕ) :
    iterateQ d p q n = (iteratePair d p q n).2 := rfl

/-- The $0$-th iterate numerator $p_0$ of `Polynomial.iterateP` equals $X$. -/
@[simp, grind =] lemma iterateP_zero (d : ℕ) (p q : R[X]) : iterateP d p q 0 = X := rfl

/-- The $0$-th iterate denominator $q_0$ of `Polynomial.iterateQ` equals $1$. -/
@[simp, grind =] lemma iterateQ_zero (d : ℕ) (p q : R[X]) : iterateQ d p q 0 = 1 := rfl

/-- Left-hand recursion $p_{n+1} = \Phi_d(p; p_n, q_n)$ for `Polynomial.iterateP`. -/
@[simp, grind =] lemma iterateP_succ (d : ℕ) (p q : R[X]) (n : ℕ) :
    iterateP d p q (n + 1) = homComp d p (iterateP d p q n) (iterateQ d p q n) := rfl

/-- Left-hand recursion $q_{n+1} = \Phi_d(q; p_n, q_n)$ for `Polynomial.iterateQ`. -/
@[simp, grind =] lemma iterateQ_succ (d : ℕ) (p q : R[X]) (n : ℕ) :
    iterateQ d p q (n + 1) = homComp d q (iterateP d p q n) (iterateQ d p q n) := rfl

/-- When $\deg p \le d$, the first iterate numerator $p_1$ equals $p$. -/
lemma iterateP_one {d : ℕ} {p : R[X]} (hp : p.natDegree ≤ d) (q : R[X]) :
    iterateP d p q 1 = p := homComp_X_one hp

/-- When $\deg q \le d$, the first iterate denominator $q_1$ equals $q$. -/
lemma iterateQ_one {d : ℕ} (p : R[X]) {q : R[X]} (hq : q.natDegree ≤ d) :
    iterateQ d p q 1 = q := homComp_X_one hq

/-- Explicit truncated expansion for $p_{n+1}$ when $\deg q \le \deg p$. -/
lemma iterateP_succ_of_ge {p q : R[X]} (h : q.natDegree ≤ p.natDegree) (n : ℕ) :
    iterateP (max p.natDegree q.natDegree) p q (n + 1) =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        C (p.coeff i) * (iterateP (max p.natDegree q.natDegree) p q n) ^ i *
          (iterateQ (max p.natDegree q.natDegree) p q n) ^ (p.natDegree - i) := by
  rw [max_eq_left h, iterateP_succ, homComp_def]

/-- Explicit truncated expansion for $q_{n+1}$ when $\deg q \le \deg p$. -/
lemma iterateQ_succ_of_ge {p q : R[X]} (h : q.natDegree ≤ p.natDegree) (n : ℕ) :
    iterateQ (max p.natDegree q.natDegree) p q (n + 1) =
      ∑ i ∈ Finset.range (q.natDegree + 1),
        C (q.coeff i) * (iterateP (max p.natDegree q.natDegree) p q n) ^ i *
          (iterateQ (max p.natDegree q.natDegree) p q n) ^ (p.natDegree - i) := by
  rw [max_eq_left h, iterateQ_succ, homComp_eq_sum_range_natDegree h]

/-- Explicit truncated expansion for $p_{n+1}$ when $\deg p \le \deg q$. -/
lemma iterateP_succ_of_le {p q : R[X]} (h : p.natDegree ≤ q.natDegree) (n : ℕ) :
    iterateP (max p.natDegree q.natDegree) p q (n + 1) =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        C (p.coeff i) * (iterateP (max p.natDegree q.natDegree) p q n) ^ i *
          (iterateQ (max p.natDegree q.natDegree) p q n) ^ (q.natDegree - i) := by
  rw [max_eq_right h, iterateP_succ, homComp_eq_sum_range_natDegree h]

/-- Explicit truncated expansion for $q_{n+1}$ when $\deg p \le \deg q$. -/
lemma iterateQ_succ_of_le {p q : R[X]} (h : p.natDegree ≤ q.natDegree) (n : ℕ) :
    iterateQ (max p.natDegree q.natDegree) p q (n + 1) =
      ∑ i ∈ Finset.range (q.natDegree + 1),
        C (q.coeff i) * (iterateP (max p.natDegree q.natDegree) p q n) ^ i *
          (iterateQ (max p.natDegree q.natDegree) p q n) ^ (q.natDegree - i) := by
  rw [max_eq_right h, iterateQ_succ, homComp_def]

private lemma natDegree_iteratePair_le (d : ℕ) (p q : R[X]) (n : ℕ) :
    (iterateP d p q n).natDegree ≤ d ^ n ∧ (iterateQ d p q n).natDegree ≤ d ^ n := by
  induction n with
  | zero => simp [natDegree_X_le]
  | succ n ih =>
    rw [pow_succ', iterateP_succ, iterateQ_succ]
    exact ⟨natDegree_homComp_le d p ih.1 ih.2, natDegree_homComp_le d q ih.1 ih.2⟩

/-- For every $n \in \mathbb{N}$, the iterate numerator $p_n$ satisfies $\deg p_n \le d^n$. -/
lemma natDegree_iterateP_le (d : ℕ) (p q : R[X]) (n : ℕ) :
    (iterateP d p q n).natDegree ≤ d ^ n :=
  (natDegree_iteratePair_le d p q n).1

/-- For every $n \in \mathbb{N}$, the iterate denominator $q_n$ satisfies $\deg q_n \le d^n$. -/
lemma natDegree_iterateQ_le (d : ℕ) (p q : R[X]) (n : ℕ) :
    (iterateQ d p q n).natDegree ≤ d ^ n :=
  (natDegree_iteratePair_le d p q n).2

private lemma homogenize_iteratePair (d : ℕ) (p q : R[X]) (n : ℕ) :
    (iterateP d p q n).homogenize (d ^ n) =
        MvPolynomial.homIterateP (p.homogenize d) (q.homogenize d) n ∧
      (iterateQ d p q n).homogenize (d ^ n) =
        MvPolynomial.homIterateQ (p.homogenize d) (q.homogenize d) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', iterateP_succ, iterateQ_succ,
      homogenize_homComp d (d ^ n) p (natDegree_iterateP_le d p q n)
        (natDegree_iterateQ_le d p q n),
      homogenize_homComp d (d ^ n) q (natDegree_iterateP_le d p q n)
        (natDegree_iterateQ_le d p q n),
      ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- Homogenizing $p_n$ to degree $d^n$ recovers the homogeneous iterate $P_n$. -/
lemma homogenize_iterateP (d : ℕ) (p q : R[X]) (n : ℕ) :
    (iterateP d p q n).homogenize (d ^ n) =
      MvPolynomial.homIterateP (p.homogenize d) (q.homogenize d) n :=
  (homogenize_iteratePair d p q n).1

/-- Homogenizing $q_n$ to degree $d^n$ recovers the homogeneous iterate $Q_n$. -/
lemma homogenize_iterateQ (d : ℕ) (p q : R[X]) (n : ℕ) :
    (iterateQ d p q n).homogenize (d ^ n) =
      MvPolynomial.homIterateQ (p.homogenize d) (q.homogenize d) n :=
  (homogenize_iteratePair d p q n).2

/-- Dehomogenizing $P_n$ at $(X, 1)$ recovers $p_n$. -/
@[simp] lemma aeval_X_one_homIterateP (d : ℕ) (p q : R[X]) (n : ℕ) :
    MvPolynomial.aeval ![X, 1] (MvPolynomial.homIterateP (p.homogenize d) (q.homogenize d) n) =
      iterateP d p q n := by
  rw [← homogenize_iterateP, aeval_homogenize_X_one _ (natDegree_iterateP_le d p q n)]

/-- Dehomogenizing $Q_n$ at $(X, 1)$ recovers $q_n$. -/
@[simp] lemma aeval_X_one_homIterateQ (d : ℕ) (p q : R[X]) (n : ℕ) :
    MvPolynomial.aeval ![X, 1] (MvPolynomial.homIterateQ (p.homogenize d) (q.homogenize d) n) =
      iterateQ d p q n := by
  rw [← homogenize_iterateQ, aeval_homogenize_X_one _ (natDegree_iterateQ_le d p q n)]

/-- Addition law $p_{m+n} = \Phi_{d^m}(p_m; p_n, q_n)$ for `Polynomial.iterateP`. -/
lemma iterateP_add (d : ℕ) (p q : R[X]) (m n : ℕ) :
    iterateP d p q (m + n) =
      homComp (d ^ m) (iterateP d p q m) (iterateP d p q n) (iterateQ d p q n) := by
  rw [← aeval_X_one_homIterateP, MvPolynomial.homIterateP_add, ← homogenize_iterateP,
    ← homogenize_iterateP d p q n, ← homogenize_iterateQ d p q n,
    aeval_X_one_mvComp_homogenize (d ^ m) (d ^ n) _
      (natDegree_iterateP_le d p q n) (natDegree_iterateQ_le d p q n)]

/-- Addition law $q_{m+n} = \Phi_{d^m}(q_m; p_n, q_n)$ for `Polynomial.iterateQ`. -/
lemma iterateQ_add (d : ℕ) (p q : R[X]) (m n : ℕ) :
    iterateQ d p q (m + n) =
      homComp (d ^ m) (iterateQ d p q m) (iterateP d p q n) (iterateQ d p q n) := by
  rw [← aeval_X_one_homIterateQ, MvPolynomial.homIterateQ_add, ← homogenize_iterateQ,
    ← homogenize_iterateP d p q n, ← homogenize_iterateQ d p q n,
    aeval_X_one_mvComp_homogenize (d ^ m) (d ^ n) _
      (natDegree_iterateP_le d p q n) (natDegree_iterateQ_le d p q n)]

/-- Right-hand recursion $p_{n+1} = \Phi_{d^n}(p_n; p, q)$ when $\deg p \le d$ and
$\deg q \le d$. -/
lemma iterateP_succ' {d : ℕ} {p q : R[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (n : ℕ) :
    iterateP d p q (n + 1) = homComp (d ^ n) (iterateP d p q n) p q := by
  rw [iterateP_add d p q n 1, iterateP_one hp, iterateQ_one p hq]

/-- Right-hand recursion $q_{n+1} = \Phi_{d^n}(q_n; p, q)$ when $\deg p \le d$ and
$\deg q \le d$. -/
lemma iterateQ_succ' {d : ℕ} {p q : R[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (n : ℕ) :
    iterateQ d p q (n + 1) = homComp (d ^ n) (iterateQ d p q n) p q := by
  rw [iterateQ_add d p q n 1, iterateP_one hp, iterateQ_one p hq]

private lemma map_iteratePair [CommSemiring S] (f : R →+* S) (d : ℕ) (p q : R[X]) (n : ℕ) :
    (iterateP d p q n).map f = iterateP d (p.map f) (q.map f) n ∧
      (iterateQ d p q n).map f = iterateQ d (p.map f) (q.map f) n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [iterateP_succ, iterateQ_succ, map_homComp, ih.1, ih.2, and_self]

/-- Compatibility of `Polynomial.iterateP` with `Polynomial.map` along a ring homomorphism
$f : R \to S$. -/
lemma map_iterateP [CommSemiring S] (f : R →+* S) (d : ℕ) (p q : R[X]) (n : ℕ) :
    (iterateP d p q n).map f = iterateP d (p.map f) (q.map f) n :=
  (map_iteratePair f d p q n).1

/-- Compatibility of `Polynomial.iterateQ` with `Polynomial.map` along a ring homomorphism
$f : R \to S$. -/
lemma map_iterateQ [CommSemiring S] (f : R →+* S) (d : ℕ) (p q : R[X]) (n : ℕ) :
    (iterateQ d p q n).map f = iterateQ d (p.map f) (q.map f) n :=
  (map_iteratePair f d p q n).2

/-- Scaling $(p, q)$ by a constant $c \in R$ scales $p_n$ by $c^{\sum_{i < n} d^i}$. -/
lemma iterateP_C_mul (d : ℕ) (p q : R[X]) (c : R) (n : ℕ) :
    iterateP d (C c * p) (C c * q) n = C (c ^ Nat.geomSumExp d n) * iterateP d p q n := by
  rw [← aeval_X_one_homIterateP, homogenize_C_mul, homogenize_C_mul,
    MvPolynomial.homIterateP_C_mul (isHomogeneous_homogenize p) (isHomogeneous_homogenize q),
    map_mul, MvPolynomial.aeval_C, C_eq_algebraMap, aeval_X_one_homIterateP]

/-- Scaling $(p, q)$ by a constant $c \in R$ scales $q_n$ by $c^{\sum_{i < n} d^i}$. -/
lemma iterateQ_C_mul (d : ℕ) (p q : R[X]) (c : R) (n : ℕ) :
    iterateQ d (C c * p) (C c * q) n = C (c ^ Nat.geomSumExp d n) * iterateQ d p q n := by
  rw [← aeval_X_one_homIterateQ, homogenize_C_mul, homogenize_C_mul,
    MvPolynomial.homIterateQ_C_mul (isHomogeneous_homogenize p) (isHomogeneous_homogenize q),
    map_mul, MvPolynomial.aeval_C, C_eq_algebraMap, aeval_X_one_homIterateQ]

/-- At denominator $q = 1$, the dehomogenized iterate denominator $q_n$ equals $1$ for all $n$. -/
@[simp, grind =] lemma iterateQ_one_right (d : ℕ) (p : R[X]) (n : ℕ) : iterateQ d p 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [homComp_one, ih]

/-- Specializing `Polynomial.iterateP` at $q = 1$ when $\deg p \le d$ recovers the $n$-th
polynomial composition iterate `Polynomial.polyIterate`. -/
lemma iterateP_one_right {d : ℕ} {p : R[X]} (hp : p.natDegree ≤ d) (n : ℕ) :
    iterateP d p 1 n = p.polyIterate n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterateP_succ, ih, iterateQ_one_right, homComp_one_right hp, polyIterate_succ]

/-- Specializing `Polynomial.iteratePair` at $q = 1$ when $\deg p \le d$ yields $(p^{[n]}, 1)$. -/
lemma iteratePair_one_right {d : ℕ} {p : R[X]} (hp : p.natDegree ≤ d) (n : ℕ) :
    iteratePair d p 1 n = (p.polyIterate n, 1) :=
  Prod.ext (iterateP_one_right hp n) (iterateQ_one_right d p n)

/-- Predicate stating that $(p, q) \in R[X]^2$ is a rational map pair of formal degree $d$:
at least one of $p, q$ is nonzero, $\max(\deg p, \deg q) = d$, and $p$ and $q$ are coprime in
$R[X]$. -/
def IsRationalMapPair (d : ℕ) (p q : R[X]) : Prop :=
  (p ≠ 0 ∨ q ≠ 0) ∧ max p.natDegree q.natDegree = d ∧ IsCoprime p q

/-- Definitional equality for `Polynomial.IsRationalMapPair`. -/
lemma isRationalMapPair_def (d : ℕ) (p q : R[X]) :
    IsRationalMapPair d p q =
      ((p ≠ 0 ∨ q ≠ 0) ∧ max p.natDegree q.natDegree = d ∧ IsCoprime p q) := rfl

/-- Equivalence characterization of `Polynomial.IsRationalMapPair`. -/
@[simp, grind =] lemma isRationalMapPair_iff (d : ℕ) (p q : R[X]) :
    IsRationalMapPair d p q ↔
      (p ≠ 0 ∨ q ≠ 0) ∧ max p.natDegree q.natDegree = d ∧ IsCoprime p q := Iff.rfl

namespace IsRationalMapPair

/-- At least one of $p, q$ in a rational map pair is nonzero. -/
lemma ne_zero_or_ne_zero {d : ℕ} {p q : R[X]} (h : IsRationalMapPair d p q) :
    p ≠ 0 ∨ q ≠ 0 := h.1

/-- The maximum of the natural degrees of $p$ and $q$ in a rational map pair equals $d$. -/
lemma max_natDegree {d : ℕ} {p q : R[X]} (h : IsRationalMapPair d p q) :
    max p.natDegree q.natDegree = d := h.2.1

/-- The numerator and denominator of a rational map pair are coprime in $R[X]$. -/
lemma isCoprime {d : ℕ} {p q : R[X]} (h : IsRationalMapPair d p q) :
    IsCoprime p q := h.2.2

/-- For a rational map pair $(p, q)$ of formal degree $d$, $\deg p \le d$. -/
lemma natDegree_left_le {d : ℕ} {p q : R[X]} (h : IsRationalMapPair d p q) :
    p.natDegree ≤ d := h.max_natDegree ▸ le_max_left _ _

/-- For a rational map pair $(p, q)$ of formal degree $d$, $\deg q \le d$. -/
lemma natDegree_right_le {d : ℕ} {p q : R[X]} (h : IsRationalMapPair d p q) :
    q.natDegree ≤ d := h.max_natDegree ▸ le_max_right _ _

/-- For a rational map pair $(p, q)$ of formal degree $d$, at least one of $p_d$ and $q_d$ is
nonzero. -/
lemma coeff_ne_zero {d : ℕ} {p q : R[X]} (h : IsRationalMapPair d p q) :
    p.coeff d ≠ 0 ∨ q.coeff d ≠ 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · rcases h.ne_zero_or_ne_zero with hp | hq
    · left
      have hp0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero h.natDegree_left_le
      rw [← hp0]
      exact leadingCoeff_ne_zero.mpr hp
    · right
      have hq0 : q.natDegree = 0 := Nat.eq_zero_of_le_zero h.natDegree_right_le
      rw [← hq0]
      exact leadingCoeff_ne_zero.mpr hq
  · rcases max_choice p.natDegree q.natDegree with hmax | hmax
    · left
      have hpd : p.natDegree = d := hmax.symm.trans h.max_natDegree
      have hp : p ≠ 0 := fun hp0 ↦ hd (by simp [hp0] at hpd; exact hpd.symm)
      rw [← hpd]
      exact leadingCoeff_ne_zero.mpr hp
    · right
      have hqd : q.natDegree = d := hmax.symm.trans h.max_natDegree
      have hq : q ≠ 0 := fun hq0 ↦ hd (by simp [hq0] at hqd; exact hqd.symm)
      rw [← hqd]
      exact leadingCoeff_ne_zero.mpr hq

/-- If $(p, q)$ is a rational map pair of formal degree $d$ and $q_d \neq 0$, then $\deg q = d$. -/
lemma natDegree_right_eq_of_coeff_ne_zero {d : ℕ} {p q : R[X]}
    (h : IsRationalMapPair d p q) (hqd : q.coeff d ≠ 0) : q.natDegree = d :=
  le_antisymm h.natDegree_right_le (le_natDegree_of_ne_zero hqd)

/-- If $(p, q)$ is a rational map pair of formal degree $d$ and $p_d \neq 0$, then $\deg p = d$. -/
lemma natDegree_left_eq_of_coeff_ne_zero {d : ℕ} {p q : R[X]}
    (h : IsRationalMapPair d p q) (hpd : p.coeff d ≠ 0) : p.natDegree = d :=
  le_antisymm h.natDegree_left_le (le_natDegree_of_ne_zero hpd)

end IsRationalMapPair

end DehomogenizedIterates

section Witnesses

/-- Concrete witness that $(X^2 + 1, X^2)$ over $\mathbb{Q}$ satisfies
`Polynomial.IsRationalMapPair` of formal degree $2$. -/
lemma isRationalMapPair_X_sq_add_one_X_sq :
    IsRationalMapPair 2 (X ^ 2 + 1 : ℚ[X]) (X ^ 2) := by
  refine ⟨Or.inr (pow_ne_zero 2 X_ne_zero), ?_, 1, -1, by ring⟩
  have h1 : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have h2 : (X ^ 2 : ℚ[X]).natDegree = 2 := natDegree_X_pow 2
  omega

/-- Concrete degree-$2$ witness that `Polynomial.IsRationalMapPair` is satisfiable over
$\mathbb{Q}$. -/
lemma exists_isRationalMapPair : ∃ p q : ℚ[X], IsRationalMapPair 2 p q :=
  ⟨X ^ 2 + 1, X ^ 2, isRationalMapPair_X_sq_add_one_X_sq⟩

/-- Concrete witness that $(X^2, X)$ over $\mathbb{Q}$ fails `Polynomial.IsRationalMapPair` of
formal degree $2$. -/
lemma not_isRationalMapPair_X_sq_X : ¬ IsRationalMapPair 2 (X ^ 2 : ℚ[X]) X :=
  fun h ↦ by obtain ⟨a, b, hab⟩ := h.isCoprime; simpa using congrArg (eval 0) hab

/-- Concrete degree-$2$ witness that `Polynomial.IsRationalMapPair` is non-tautological over
$\mathbb{Q}$. -/
lemma exists_not_isRationalMapPair : ∃ p q : ℚ[X], ¬ IsRationalMapPair 2 p q :=
  ⟨X ^ 2, X, not_isRationalMapPair_X_sq_X⟩

end Witnesses

section ProjectiveEvaluation

variable {R L : Type*} [CommSemiring R] [Field L] [Algebra R L]

variable (L) in
/-- Projective evaluation on $\mathbb{P}^1(L)$ of a univariate polynomial pair $(p, q) \in R[X]^2$
of formal degree $d$, induced by $(p^{\mathrm{hom}, d}, q^{\mathrm{hom}, d})$. -/
noncomputable def evalP1 (d : ℕ) (p q : R[X]) (z : P1 L) : P1 L :=
  MvPolynomial.homEvalP1 L (p.homogenize d) (q.homogenize d) z

variable (L) in
/-- Definitional unfolding of `Polynomial.evalP1`. -/
lemma evalP1_def (d : ℕ) (p q : R[X]) (z : P1 L) :
    evalP1 L d p q z = MvPolynomial.homEvalP1 L (p.homogenize d) (q.homogenize d) z := rfl

/-- Evaluating `Polynomial.evalP1` at an affine point `P1.finite x` gives $[p(x) : q(x)]$ whenever
$\deg p \le d$ and $\deg q \le d$. -/
@[simp] lemma evalP1_finite {d : ℕ} {p q : R[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (x : L) :
    evalP1 L d p q (P1.finite x) = P1.mkHom (aeval x p) (aeval x q) := by
  rw [evalP1_def, MvPolynomial.homEvalP1_finite,
    aeval_homogenize_of_eq_one hp (![x, 1]) rfl,
    aeval_homogenize_of_eq_one hq (![x, 1]) rfl]
  rfl

/-- Evaluating `Polynomial.evalP1` at `P1.infty` gives $[p_d : q_d]$ over $L$. -/
@[simp] lemma evalP1_infty (d : ℕ) (p q : R[X]) :
    evalP1 L d p q P1.infty =
      P1.mkHom (algebraMap R L (p.coeff d)) (algebraMap R L (q.coeff d)) := by
  rw [evalP1_def, MvPolynomial.homEvalP1_infty,
    p.aeval_homogenize_of_eq_zero d ![1, 0] rfl,
    q.aeval_homogenize_of_eq_zero d ![1, 0] rfl]
  simp

/-- Evaluating $\phi_{d, p, 1, L}$ at an affine point `P1.finite x` when $\deg p \le d$ gives
`P1.finite (aeval x p)`. -/
lemma evalP1_one_right_finite {d : ℕ} {p : R[X]} (hp : p.natDegree ≤ d) (x : L) :
    evalP1 L d p 1 (P1.finite x) = P1.finite (aeval x p) := by
  rw [evalP1_finite hp (by simp), map_one, P1.mkHom_one]

/-- Iterating $\phi_{d, p, 1, L}$ on an affine point `P1.finite x` when $\deg p \le d$ agrees with
evaluating `Polynomial.polyIterate`. -/
lemma evalP1_iterate_one_right_finite {d : ℕ} {p : R[X]} (hp : p.natDegree ≤ d) (n : ℕ) (x : L) :
    (evalP1 L d p 1)^[n] (P1.finite x) = P1.finite (aeval x (p.polyIterate n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, evalP1_one_right_finite hp, polyIterate_succ, aeval_comp]

variable (L) in
/-- The $n$-th projective iterated preimage fiber
$\phi_{d, p, q, L}^{-n}(\alpha) = \{\beta \in \mathbb{P}^1(L) \mid \phi_{d, p, q, L}^{[n]}(\beta) =
\alpha\}$. -/
def iteratedPreimageP1 (d : ℕ) (p q : R[X]) (n : ℕ) (α : P1 L) : Set (P1 L) :=
  {β : P1 L | (evalP1 L d p q)^[n] β = α}

variable (L) in
/-- Definitional unfolding of `Polynomial.iteratedPreimageP1`. -/
lemma iteratedPreimageP1_def (d : ℕ) (p q : R[X]) (n : ℕ) (α : P1 L) :
    iteratedPreimageP1 L d p q n α = {β : P1 L | (evalP1 L d p q)^[n] β = α} := rfl

/-- Membership in `Polynomial.iteratedPreimageP1` holds if and only if
$\phi_{d, p, q, L}^{[n]}(\beta) = \alpha$. -/
@[simp, grind =] lemma mem_iteratedPreimageP1_iff (d : ℕ) (p q : R[X]) (n : ℕ) (α β : P1 L) :
    β ∈ iteratedPreimageP1 L d p q n α ↔ (evalP1 L d p q)^[n] β = α := Iff.rfl

/-- At $n = 0$, the projective preimage fiber $\phi_{d, p, q, L}^{-0}(\alpha)$ is $\{\alpha\}$. -/
@[simp] lemma iteratedPreimageP1_zero (d : ℕ) (p q : R[X]) (α : P1 L) :
    iteratedPreimageP1 L d p q 0 α = {α} := rfl

/-- Applying `Polynomial.evalP1` sends level $n + 1$ of the projective preimage fiber into level
$n$. -/
lemma evalP1_mem_iteratedPreimageP1 {d : ℕ} {p q : R[X]} {n : ℕ} {α β : P1 L}
    (hβ : β ∈ iteratedPreimageP1 L d p q (n + 1) α) :
    evalP1 L d p q β ∈ iteratedPreimageP1 L d p q n α := by
  rwa [mem_iteratedPreimageP1_iff, Function.iterate_succ_apply] at hβ

variable (L) in
/-- The preimage-tree parent map $\beta \mapsto \phi_{d, p, q, L}(\beta)$ from level $n + 1$ to
level $n$ of `Polynomial.iteratedPreimageP1`. -/
noncomputable def iteratedPreimageParentP1 (d : ℕ) (p q : R[X]) (n : ℕ) (α : P1 L)
    (β : iteratedPreimageP1 L d p q (n + 1) α) : iteratedPreimageP1 L d p q n α :=
  ⟨evalP1 L d p q β.val, evalP1_mem_iteratedPreimageP1 β.property⟩

variable (L) in
/-- Definitional unfolding of `Polynomial.iteratedPreimageParentP1`. -/
lemma iteratedPreimageParentP1_def (d : ℕ) (p q : R[X]) (n : ℕ) (α : P1 L)
    (β : iteratedPreimageP1 L d p q (n + 1) α) :
    iteratedPreimageParentP1 L d p q n α β =
      ⟨evalP1 L d p q β.val, evalP1_mem_iteratedPreimageP1 β.property⟩ := rfl

/-- Coercing `Polynomial.iteratedPreimageParentP1` to $\mathbb{P}^1(L)$ evaluates
`Polynomial.evalP1`. -/
@[simp, grind =] lemma coe_iteratedPreimageParentP1 (d : ℕ) (p q : R[X]) (n : ℕ) (α : P1 L)
    (β : iteratedPreimageP1 L d p q (n + 1) α) :
    (iteratedPreimageParentP1 L d p q n α β : P1 L) = evalP1 L d p q β.val := rfl

variable (L) in
/-- The $n$-th affine iterated preimage fiber
$\{\beta \in L \mid \phi_{d, p, q, L}^{[n]}(\iota(\beta)) = \iota(\alpha)\}$ of a finite target
$\alpha \in L$. -/
def iteratedPreimage (d : ℕ) (p q : R[X]) (n : ℕ) (α : L) : Set L :=
  {β : L | (evalP1 L d p q)^[n] (P1.finite β) = P1.finite α}

variable (L) in
/-- Definitional unfolding of `Polynomial.iteratedPreimage`. -/
lemma iteratedPreimage_def (d : ℕ) (p q : R[X]) (n : ℕ) (α : L) :
    iteratedPreimage L d p q n α =
      {β : L | (evalP1 L d p q)^[n] (P1.finite β) = P1.finite α} := rfl

/-- Membership in `Polynomial.iteratedPreimage` holds if and only if applying the $n$-fold iterate
of `Polynomial.evalP1` to `P1.finite β` yields `P1.finite α`. -/
@[simp, grind =] lemma mem_iteratedPreimage_iff (d : ℕ) (p q : R[X]) (n : ℕ) (α β : L) :
    β ∈ iteratedPreimage L d p q n α ↔
      (evalP1 L d p q)^[n] (P1.finite β) = P1.finite α := Iff.rfl

/-- At $n = 0$, the affine preimage fiber is $\{\alpha\}$. -/
@[simp] lemma iteratedPreimage_zero (d : ℕ) (p q : R[X]) (α : L) :
    iteratedPreimage L d p q 0 α = {α} := by ext β; simp

end ProjectiveEvaluation

section FieldBase

variable {K L : Type*} [Field K]

/-- For a rational map pair $(p, q)$ of formal degree $d$ over a field $K$,
$\phi_{d, p, q, K}(\infty) \neq \infty$ implies $\deg q = d$. -/
lemma IsRationalMapPair.natDegree_right_eq_of_evalP1_infty_ne_infty {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (hinf : evalP1 K d p q P1.infty ≠ P1.infty) :
    q.natDegree = d :=
  h.natDegree_right_eq_of_coeff_ne_zero fun hqd0 ↦ hinf (by simp [evalP1_infty, hqd0])

/-- For a rational map pair $(p, q)$ of formal degree $d$ over a field $K$,
$\phi_{d, p, q, K}(\infty) \neq \iota(0)$ implies $\deg p = d$. -/
lemma IsRationalMapPair.natDegree_left_eq_of_evalP1_infty_ne_zero {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (h0 : evalP1 K d p q P1.infty ≠ P1.finite 0) :
    p.natDegree = d :=
  h.natDegree_left_eq_of_coeff_ne_zero fun hpd0 ↦
    h.coeff_ne_zero.elim (fun hpd ↦ hpd hpd0)
      (fun hqd ↦ h0 (by simp [evalP1_infty, hpd0, hqd]))

section Extension

variable [Field L] [Algebra K L]

/-- Scaling $(p, q)$ by a nonzero scalar $c \in K^\times$ leaves `Polynomial.evalP1` unchanged. -/
@[simp] lemma evalP1_C_mul (d : ℕ) (p q : K[X]) {c : K} (hc : c ≠ 0) (z : P1 L) :
    evalP1 L d (C c * p) (C c * q) z = evalP1 L d p q z := by
  rw [evalP1_def, homogenize_C_mul, homogenize_C_mul, MvPolynomial.homEvalP1_C_mul _ _ hc,
    evalP1_def]

/-- Any rational map pair $(p, q)$ of formal degree $d$ over a field $K$ has no common projective
root in any field extension $L/K$. -/
lemma IsRationalMapPair.hasNoCommonProjRoot {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q) :
    MvPolynomial.HasNoCommonProjRoot L (p.homogenize d) (q.homogenize d) := by
  rw [MvPolynomial.hasNoCommonProjRoot_iff]
  intro z w hz hw
  by_cases hw0 : w = 0
  · subst hw0
    rw [p.aeval_homogenize_of_eq_zero d ![z, 0] rfl] at hz
    rw [q.aeval_homogenize_of_eq_zero d ![z, 0] rfl] at hw
    simp only [Matrix.cons_val_zero] at hz hw
    refine ⟨?_, rfl⟩
    by_contra hz0
    rcases h.coeff_ne_zero with hpd | hqd
    · exact hpd ((map_eq_zero_iff _ (RingHom.injective _)).mp
        ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero d hz0)))
    · exact hqd ((map_eq_zero_iff _ (RingHom.injective _)).mp
        ((mul_eq_zero.mp hw).resolve_right (pow_ne_zero d hz0)))
  · rw [aeval_homogenize h.natDegree_left_le ![z, w] hw0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero, mul_eq_zero,
      or_iff_left (pow_ne_zero d hw0)] at hz
    rw [aeval_homogenize h.natDegree_right_le ![z, w] hw0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero, mul_eq_zero,
      or_iff_left (pow_ne_zero d hw0)] at hw
    obtain ⟨a, b, hab⟩ := h.isCoprime
    have h1 := congrArg (aeval (z / w)) hab
    simp [hz, hw] at h1

/-- Over a field $K$ with field extension $L/K$, if $(p, q) \in K[X]^2$ is a rational map pair of
formal degree $d$, then evaluating $(p_n, q_n)$ at formal degree $d^n$ on $\mathbb{P}^1(L)$ agrees
with the $n$-fold iterate of $\phi_{d, p, q, L}$. -/
theorem evalP1_iterate {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (n : ℕ) (z : P1 L) :
    evalP1 L (d ^ n) (iterateP d p q n) (iterateQ d p q n) z = (evalP1 L d p q)^[n] z := by
  rw [evalP1_def, homogenize_iterateP, homogenize_iterateQ,
    MvPolynomial.homEvalP1_homIterate (isHomogeneous_homogenize p) (isHomogeneous_homogenize q)
      h.hasNoCommonProjRoot]
  rfl

/-- Over a field $K$ with field extension $L/K$, if $(p, q) \in K[X]^2$ is a rational map pair of
formal degree $d$, then projective evaluation of the iterate pairs on $\mathbb{P}^1(L)$ satisfies
$\phi_{d^{m+n}, p_{m+n}, q_{m+n}, L}(z) = \phi_{d^m, p_m, q_m, L}(\phi_{d^n, p_n, q_n, L}(z))$. -/
lemma evalP1_iterate_add {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (m n : ℕ) (z : P1 L) :
    evalP1 L (d ^ (m + n)) (iterateP d p q (m + n)) (iterateQ d p q (m + n)) z =
      evalP1 L (d ^ m) (iterateP d p q m) (iterateQ d p q m)
        (evalP1 L (d ^ n) (iterateP d p q n) (iterateQ d p q n) z) := by
  rw [evalP1_iterate h (m + n), Function.iterate_add_apply, ← evalP1_iterate h n,
    ← evalP1_iterate h m]

/-- Over a field $K$ with field extension $L/K$, for a rational map pair $(p, q) \in K[X]^2$ of
formal degree $d$, membership in $\phi_{d, p, q, L}^{-n}(\alpha)$ is equivalent to
$\phi_{d^n, p_n, q_n, L}(\beta) = \alpha$. -/
lemma mem_iteratedPreimageP1_iff_evalP1_iterate {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (n : ℕ) (α β : P1 L) :
    β ∈ iteratedPreimageP1 L d p q n α ↔
      evalP1 L (d ^ n) (iterateP d p q n) (iterateQ d p q n) β = α := by
  rw [mem_iteratedPreimageP1_iff, evalP1_iterate h]

/-- `P1.equivProjectivization` conjugates `Polynomial.evalP1` for a rational map pair $(p, q)$ to
`MvPolynomial.homEvalProjectivization` of $(p^{\mathrm{hom}, d}, q^{\mathrm{hom}, d})$. -/
lemma equivProjectivization_evalP1 {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (z : P1 L) :
    P1.equivProjectivization L (evalP1 L d p q z) =
      MvPolynomial.homEvalProjectivization (isHomogeneous_homogenize p)
        (isHomogeneous_homogenize q) h.hasNoCommonProjRoot (P1.equivProjectivization L z) :=
  MvPolynomial.equivProjectivization_homEvalP1 _ _ h.hasNoCommonProjRoot z

/-- `P1.equivProjectivization` conjugates the $n$-fold iterate of `Polynomial.evalP1` to the
$n$-fold iterate of `MvPolynomial.homEvalProjectivization`. -/
lemma equivProjectivization_evalP1_iterate {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (n : ℕ) (z : P1 L) :
    P1.equivProjectivization L ((evalP1 L d p q)^[n] z) =
      (MvPolynomial.homEvalProjectivization (isHomogeneous_homogenize p)
        (isHomogeneous_homogenize q) h.hasNoCommonProjRoot)^[n] (P1.equivProjectivization L z) :=
  Function.Semiconj.iterate_right (equivProjectivization_evalP1 h) n z

section IsAlgClosed

variable [IsAlgClosed L]

private lemma isCoprime_iff_no_common_root (p q : K[X]) :
    IsCoprime p q ↔ ∀ z : L, aeval z p = 0 → aeval z q ≠ 0 := by
  classical
  refine ⟨fun ⟨a, b, hab⟩ z hzp hzq ↦ ?_, fun hroot ↦ ?_⟩
  · have h1 := congrArg (aeval z) hab
    simp [hzp, hzq] at h1
  · rw [← EuclideanDomain.gcd_isUnit_iff]
    by_contra hnot
    set g := EuclideanDomain.gcd p q
    have hg_deg : (g.map (algebraMap K L)).degree ≠ 0 := by
      rw [degree_map]; exact fun hdeg ↦ hnot (isUnit_iff_degree_eq_zero.mpr hdeg)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (g.map (algebraMap K L)) hg_deg
    have hzp : aeval z p = 0 := by
      rw [aeval_def, ← eval_map]
      exact eval_eq_zero_of_dvd_of_eval_eq_zero
        (Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_left p q)) hz
    have hzq : aeval z q = 0 := by
      rw [aeval_def, ← eval_map]
      exact eval_eq_zero_of_dvd_of_eval_eq_zero
        (Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_right p q)) hz
    exact hroot z hzp hzq

/-- Over a field $K$ with algebraically closed extension $L/K$, for polynomials $p, q \in K[X]$ of
degree $\le d$, `Polynomial.IsRationalMapPair` is equivalent to their degree-$d$ homogenizations
having no common projective root over $L$. -/
theorem isRationalMapPair_iff_hasNoCommonProjRoot {d : ℕ} {p q : K[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    IsRationalMapPair d p q ↔
      MvPolynomial.HasNoCommonProjRoot L (p.homogenize d) (q.homogenize d) := by
  refine ⟨fun h ↦ h.hasNoCommonProjRoot, fun h ↦ ?_⟩
  rw [MvPolynomial.hasNoCommonProjRoot_iff_forall_p1
    (isHomogeneous_homogenize p) (isHomogeneous_homogenize q)] at h
  have hinf := h P1.infty
  rw [P1.toVec_infty, p.aeval_homogenize_of_eq_zero d ![1, 0] rfl,
    q.aeval_homogenize_of_eq_zero d ![1, 0] rfl] at hinf
  simp only [Matrix.cons_val_zero, one_pow, mul_one, ne_eq,
    map_eq_zero_iff _ (RingHom.injective _)] at hinf
  have hne : p ≠ 0 ∨ q ≠ 0 :=
    hinf.imp (fun hpd hp0 ↦ hpd (by simp [hp0])) (fun hqd hq0 ↦ hqd (by simp [hq0]))
  have hmax : max p.natDegree q.natDegree = d := by
    refine le_antisymm (max_le hp hq) ?_
    exact hinf.elim
      (fun hpd ↦ (le_natDegree_of_ne_zero hpd).trans (le_max_left _ _))
      (fun hqd ↦ (le_natDegree_of_ne_zero hqd).trans (le_max_right _ _))
  refine ⟨hne, hmax, (isCoprime_iff_no_common_root (L := L) p q).mpr fun z hzp hzq ↦ ?_⟩
  have hfin := h (P1.finite z)
  rw [P1.toVec_finite, aeval_homogenize_of_eq_one hp (![z, 1]) rfl,
    aeval_homogenize_of_eq_one hq (![z, 1]) rfl, Matrix.cons_val_zero] at hfin
  exact hfin.elim (fun hpz ↦ hpz hzp) (fun hqz ↦ hqz hzq)

end IsAlgClosed

end Extension

/-- If $(p, q)$ is a rational map pair of formal degree $d$ over a field $K$, then for every
$n \in \mathbb{N}$, $(p_n, q_n)$ is a rational map pair of formal degree $d^n$. -/
theorem IsRationalMapPair.iterate {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (n : ℕ) :
    IsRationalMapPair (d ^ n) (iterateP d p q n) (iterateQ d p q n) := by
  rw [isRationalMapPair_iff_hasNoCommonProjRoot (L := AlgebraicClosure K)
    (natDegree_iterateP_le d p q n) (natDegree_iterateQ_le d p q n),
    homogenize_iterateP, homogenize_iterateQ]
  exact (h.hasNoCommonProjRoot (L := AlgebraicClosure K)).homIterate n

/-- If $(p, q) \in K[X]^2$ is a rational map pair of formal degree $d$ over a field $K$, then
$p_n$ and $q_n$ are coprime in $K[X]$ for every $n \in \mathbb{N}$. -/
lemma IsRationalMapPair.isCoprime_iterate {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (n : ℕ) :
    IsCoprime (iterateP d p q n) (iterateQ d p q n) := (h.iterate n).isCoprime

/-- If $(p, q) \in K[X]^2$ is a rational map pair of formal degree $d$ over a field $K$, then
$\max(\deg p_n, \deg q_n) = d^n$ for every $n \in \mathbb{N}$. -/
lemma IsRationalMapPair.max_natDegree_iterate {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (n : ℕ) :
    max (iterateP d p q n).natDegree (iterateQ d p q n).natDegree = d ^ n :=
  (h.iterate n).max_natDegree

/-- For a rational map pair $(p, q)$ of formal degree $d$ over a field $K$, if
$\phi_{d, p, q, K}^{[k]}(\infty) \neq \iota(0)$, then $\deg p_k = d^k$. -/
lemma IsRationalMapPair.natDegree_iterateP_of_iterate_infty_ne_zero {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) {k : ℕ}
    (hk : (evalP1 K d p q)^[k] P1.infty ≠ P1.finite 0) :
    (iterateP d p q k).natDegree = d ^ k := by
  rw [← evalP1_iterate h k P1.infty] at hk
  exact (h.iterate k).natDegree_left_eq_of_evalP1_infty_ne_zero hk

end FieldBase

section ConcreteQuadraticEvaluations

/-- For $\phi(z) = (z^2 + 1) / z^2$ over $\mathbb{Q}$, $\phi(\iota(1)) = \iota(2)$ in
$\mathbb{P}^1(\mathbb{Q})$. -/
lemma evalP1_X_sq_add_one_div_X_sq_finite_one :
    evalP1 ℚ 2 (X ^ 2 + 1 : ℚ[X]) (X ^ 2 : ℚ[X]) (P1.finite 1) = P1.finite 2 := by
  have hp : (X ^ 2 + 1 : ℚ[X]).natDegree ≤ 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  rw [evalP1_finite hp (natDegree_X_pow_le 2)]; norm_num

/-- For $\phi(z) = (z^2 + 1) / z^2$ over $\mathbb{Q}$, $\phi(\iota(0)) = \infty$ in
$\mathbb{P}^1(\mathbb{Q})$. -/
lemma evalP1_X_sq_add_one_div_X_sq_finite_zero :
    evalP1 ℚ 2 (X ^ 2 + 1 : ℚ[X]) (X ^ 2 : ℚ[X]) (P1.finite 0) = P1.infty := by
  have hp : (X ^ 2 + 1 : ℚ[X]).natDegree ≤ 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  rw [evalP1_finite hp (natDegree_X_pow_le 2)]; simp

/-- For $\phi(z) = (z^2 + 1) / z^2$ over $\mathbb{Q}$, $\phi(\infty) = \iota(1)$ in
$\mathbb{P}^1(\mathbb{Q})$. -/
lemma evalP1_X_sq_add_one_div_X_sq_infty :
    evalP1 ℚ 2 (X ^ 2 + 1 : ℚ[X]) (X ^ 2 : ℚ[X]) P1.infty = P1.finite 1 := by
  rw [evalP1_infty]; simp [coeff_one]

end ConcreteQuadraticEvaluations

end Polynomial
