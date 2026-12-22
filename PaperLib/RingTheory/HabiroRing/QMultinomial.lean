module

public import PaperLib.RingTheory.HabiroRing.QAnalogue

import Mathlib.Algebra.Polynomial.Monic

/-!
# Characteristic-Free Gaussian $q$-Multinomial Coefficients

Over an arbitrary semiring, Gaussian $q$-multinomial coefficients
$\binom{a_1 + \cdots + a_r}{a_1, \ldots, a_r}_q$ cannot be defined by dividing by $q$-factorials,
since $[k]_q!$ vanishes at roots of unity and in positive characteristic. This module constructs
characteristic-free $q$-multinomial coefficients recursively from Gaussian $q$-binomial
coefficients, establishes their denominator-cleared $q$-factorial identity, append decomposition,
specialization at $q = 1$, and full permutation invariance over any semiring, and proves monicity,
regularity, and exact degree formulas for the universal polynomials $\binom{\sum l}{l}_X$ and
their power substitutions $\binom{\sum l}{l}_{X^m}$.

## Main declarations

- `QAnalogue.qMultinom`: characteristic-free Gaussian $q$-multinomial coefficient
  $\binom{a_1 + \cdots + a_r}{a_1, \ldots, a_r}_q$ over a semiring `A`.
- `QAnalogue.qMultinom_mul_prod_qFactorial`, `QAnalogue.qMultinom_append`,
  `QAnalogue.qMultinom_one_left_mul_prod_factorial`, `QAnalogue.qMultinom_perm`,
  `QAnalogue.qMultinom_reverse`: denominator-cleared $q$-factorial identity, list-append
  decomposition, $q = 1$ specialization, and permutation invariance.
- `QAnalogue.polyQMultinom`: universal polynomial $q$-multinomial coefficient
  $\binom{\sum l}{l}_X \in R[X]$ over a semiring `R`.
- `QAnalogue.monic_polyQBinom`, `QAnalogue.isRegular_polyQBinom`,
  `QAnalogue.natDegree_polyQBinom`, `QAnalogue.monic_polyQMultinom`,
  `QAnalogue.isRegular_polyQMultinom`, `QAnalogue.natDegree_polyQMultinom`,
  `QAnalogue.two_mul_natDegree_polyQMultinom`, `QAnalogue.monic_qMultinom_X_pow`,
  `QAnalogue.natDegree_qMultinom_X_pow`: monicity, regularity (under additive cancellation), and
  exact degree formulas for polynomial $q$-binomial and $q$-multinomial coefficients.
- `QAnalogue.qMultinom_X_pow_eight_one_two`, `QAnalogue.qMultinom_X_pow_eight_one_one_one`,
  `QAnalogue.qMultinom_X_pow_four_one_two`, `QAnalogue.not_monic_qMultinom_X_pow_zero`: concrete
  polynomial witnesses and sharpness of $m > 0$ for monicity of $\binom{\sum l}{l}_{X^m}$.

## References

* M. J. Kronenburg, *Computation of q-Binomial Coefficients with the $P(n,m)$ Integer Partition
  Function*, arXiv:2205.15013 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QAnalogue

section QMultinomSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The characteristic-free Gaussian $q$-multinomial coefficient
$\binom{a_1 + \cdots + a_r}{a_1, \ldots, a_r}_q$ in a semiring `A`, defined recursively by
$\binom{0}{}_q = 1$ and
$\binom{a + \sum l}{a, l}_q = \binom{a + \sum l}{a}_q \binom{\sum l}{l}_q$. -/
def qMultinom (q : A) : List ℕ → A
  | [] => 1
  | a :: l => qBinom q (a + l.sum) a * qMultinom q l

/-- Explicit structural unfolding of `QAnalogue.qMultinom` in a semiring `A`. -/
lemma qMultinom_def (q : A) (l : List ℕ) :
    qMultinom q l =
      match l with
      | [] => 1
      | a :: l => qBinom q (a + l.sum) a * qMultinom q l := by
  cases l <;> rfl

/-- Empty-list base case $\binom{0}{}_q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qMultinom_nil (q : A) : qMultinom q [] = 1 := rfl

/-- Recursive head-splitting step
$\binom{a + \sum l}{a, l}_q = \binom{a + \sum l}{a}_q \binom{\sum l}{l}_q$ in a semiring `A`. -/
@[grind =] lemma qMultinom_cons (q : A) (a : ℕ) (l : List ℕ) :
    qMultinom q (a :: l) = qBinom q (a + l.sum) a * qMultinom q l := rfl

/-- Singleton evaluation $\binom{a}{a}_q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qMultinom_singleton (q : A) (a : ℕ) : qMultinom q [a] = 1 := by
  simp [qMultinom_cons]

/-- Two-part evaluation $\binom{a + b}{a, b}_q = \binom{a + b}{a}_q$ in a semiring `A`. -/
@[simp, grind =] lemma qMultinom_pair (q : A) (a b : ℕ) :
    qMultinom q [a, b] = qBinom q (a + b) a := by
  simp [qMultinom_cons]

/-- Leading zeros leave `QAnalogue.qMultinom` unchanged in a semiring `A`. -/
@[simp, grind =] lemma qMultinom_zero_cons (q : A) (l : List ℕ) :
    qMultinom q (0 :: l) = qMultinom q l := by
  simp [qMultinom_cons]

/-- Every ring homomorphism between semirings preserves Gaussian $q$-multinomial coefficients. -/
lemma map_qMultinom (f : A →+* B) (q : A) (l : List ℕ) :
    f (qMultinom q l) = qMultinom (f q) l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [qMultinom_cons, map_qBinom, ih]

/-- Specialization of a two-part $q$-multinomial coefficient at $q = 1$ recovers the binomial
coefficient $\binom{a + b}{a}$ in any semiring `A`. -/
lemma qMultinom_one_left_pair (a b : ℕ) :
    qMultinom (1 : A) [a, b] = (Nat.choose (a + b) a : A) := by
  rw [qMultinom_pair, qBinom_one_left]

end QMultinomSemiring

section PolyQMultinomSemiring
open scoped Polynomial

variable (R : Type*) [Semiring R]

/-- The universal polynomial Gaussian $q$-multinomial coefficient $\binom{\sum l}{l}_X \in R[X]$
over a semiring `R`. -/
noncomputable def polyQMultinom (l : List ℕ) : R[X] := qMultinom (Polynomial.X : R[X]) l

/-- Explicit unfolding of `QAnalogue.polyQMultinom` in terms of `QAnalogue.qMultinom`. -/
lemma polyQMultinom_def (l : List ℕ) :
    polyQMultinom R l = qMultinom (Polynomial.X : R[X]) l := rfl

/-- Empty-list base case $\binom{0}{}_X = 1$ in $R[X]$. -/
@[simp, grind =] lemma polyQMultinom_nil : polyQMultinom R [] = 1 := rfl

/-- Recursive head-splitting step for `QAnalogue.polyQMultinom` in $R[X]$. -/
@[grind =] lemma polyQMultinom_cons (a : ℕ) (l : List ℕ) :
    polyQMultinom R (a :: l) = polyQBinom R (a + l.sum) a * polyQMultinom R l := rfl

/-- Singleton evaluation $\binom{a}{a}_X = 1$ in $R[X]$. -/
@[simp, grind =] lemma polyQMultinom_singleton (a : ℕ) : polyQMultinom R [a] = 1 :=
  qMultinom_singleton _ a

/-- Two-part evaluation $\binom{a + b}{a, b}_X = \binom{a + b}{a}_X$ in $R[X]$. -/
@[simp, grind =] lemma polyQMultinom_pair (a b : ℕ) :
    polyQMultinom R [a, b] = polyQBinom R (a + b) a :=
  qMultinom_pair _ a b

/-- Leading zeros leave `QAnalogue.polyQMultinom` unchanged in $R[X]$. -/
@[simp, grind =] lemma polyQMultinom_zero_cons (l : List ℕ) :
    polyQMultinom R (0 :: l) = polyQMultinom R l :=
  qMultinom_zero_cons _ l

end PolyQMultinomSemiring

section EvalMapPolyQMultinom
open scoped Polynomial

/-- Evaluating `QAnalogue.polyQMultinom` at $q \in R$ recovers `QAnalogue.qMultinom` over a
commutative semiring `R`. -/
@[simp, grind =] lemma eval_polyQMultinom {R : Type*} [CommSemiring R] (q : R) (l : List ℕ) :
    (polyQMultinom R l).eval q = qMultinom q l := by
  simpa [polyQMultinom_def] using
    map_qMultinom (Polynomial.evalRingHom q) (Polynomial.X : R[X]) l

/-- Mapping `QAnalogue.polyQMultinom` along a ring homomorphism $f : R \to+* S$ gives
`QAnalogue.polyQMultinom` over `S`. -/
@[simp, grind =]
lemma map_polyQMultinom {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (l : List ℕ) :
    (polyQMultinom R l).map f = polyQMultinom S l := by
  simpa [polyQMultinom_def] using
    map_qMultinom (Polynomial.mapRingHom f) (Polynomial.X : R[X]) l

/-- Algebra evaluation of `QAnalogue.polyQMultinom` at $q \in A$ recovers `QAnalogue.qMultinom`
for any `R`-algebra `A`. -/
@[simp, grind =]
lemma aeval_polyQMultinom {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (q : A) (l : List ℕ) :
    Polynomial.aeval q (polyQMultinom R l) = qMultinom q l := by
  simpa [polyQMultinom_def] using
    map_qMultinom (Polynomial.aeval q).toRingHom (Polynomial.X : R[X]) l

/-- Substituting a polynomial $p \in R[X]$ into `QAnalogue.polyQMultinom` recovers
`QAnalogue.qMultinom p` over a commutative semiring `R`. -/
lemma polyQMultinom_comp {R : Type*} [CommSemiring R] (p : R[X]) (l : List ℕ) :
    (polyQMultinom R l).comp p = qMultinom p l := by
  simpa [polyQMultinom_def, Polynomial.comp] using
    map_qMultinom (Polynomial.eval₂RingHom Polynomial.C p) (Polynomial.X : R[X]) l

/-- Substituting $X^m$ into `QAnalogue.polyQMultinom` recovers `QAnalogue.qMultinom (X ^ m)` over a
commutative semiring `R`. -/
lemma polyQMultinom_comp_X_pow (R : Type*) [CommSemiring R] (m : ℕ) (l : List ℕ) :
    (polyQMultinom R l).comp (Polynomial.X ^ m) = qMultinom (Polynomial.X ^ m) l :=
  polyQMultinom_comp (Polynomial.X ^ m : R[X]) l

end EvalMapPolyQMultinom

section QMultinomIdentities
open scoped Polynomial

private lemma qMultinom_mul_prod_qFactorial_comm {A : Type*} [CommSemiring A]
    (q : A) (l : List ℕ) :
    qMultinom q l * (l.map (qFactorial q)).prod = qFactorial q l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    calc
      qMultinom q (a :: l) * ((a :: l).map (qFactorial q)).prod
        = qBinom q (a + l.sum) a * qFactorial q a *
            (qMultinom q l * (l.map (qFactorial q)).prod) := by
          simp only [qMultinom_cons, List.map_cons, List.prod_cons]
          ring
      _ = qBinom q (a + l.sum) a * qFactorial q a * qFactorial q l.sum := by rw [ih]
      _ = qFactorial q (a + l.sum) := by
          simpa [Nat.add_sub_cancel_left] using
            qBinom_mul_qFactorial_mul_qFactorial q (Nat.le_add_right a l.sum)
      _ = qFactorial q (a :: l).sum := by simp

/-- Denominator-cleared $q$-factorial identity in any semiring `A`:
$\binom{\sum l}{l}_q \prod_{a \in l} [a]_q! = [\sum l]_q!$. -/
theorem qMultinom_mul_prod_qFactorial {A : Type*} [Semiring A] (q : A) (l : List ℕ) :
    qMultinom q l * (l.map (qFactorial q)).prod = qFactorial q l.sum := by
  have hN := qMultinom_mul_prod_qFactorial_comm (Polynomial.X : ℕ[X]) l
  have h := congrArg (Polynomial.aeval q) hN
  simpa only [map_mul, map_list_prod, List.map_map, Function.comp_def, ← polyQMultinom_def,
    ← polyQFactorial_def, aeval_polyQMultinom, aeval_polyQFactorial] using h

/-- Polynomial denominator-cleared $q$-factorial identity
$\binom{\sum l}{l}_X \prod_{a \in l} [a]_X! = [\sum l]_X!$ in $R[X]$ over any semiring `R`. -/
theorem polyQMultinom_mul_prod_polyQFactorial (R : Type*) [Semiring R] (l : List ℕ) :
    polyQMultinom R l * (l.map (polyQFactorial R)).prod = polyQFactorial R l.sum :=
  qMultinom_mul_prod_qFactorial (Polynomial.X : R[X]) l

/-- Specialization at $q = 1$ in any semiring `A`:
$\binom{\sum l}{l}_1 \prod_{a \in l} a! = (\sum l)!$. -/
theorem qMultinom_one_left_mul_prod_factorial {A : Type*} [Semiring A] (l : List ℕ) :
    qMultinom (1 : A) l * ((l.map Nat.factorial).prod : A) = (l.sum.factorial : A) := by
  have h := qMultinom_mul_prod_qFactorial (1 : A) l
  have hprod : (l.map (qFactorial (1 : A))).prod = ((l.map Nat.factorial).prod : A) := by
    have hmap : l.map (qFactorial (1 : A)) = (l.map Nat.factorial).map (Nat.castRingHom A) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, ← map_list_prod (Nat.castRingHom A)]
    rfl
  simpa [hprod] using h

private lemma isRegular_prod_map_polyQFactorial (R : Type*) [CommRing R] (l : List ℕ) :
    IsRegular (l.map (polyQFactorial R)).prod := by
  induction l with
  | nil => simpa using isRegular_one
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (isRegular_polyQFactorial R a).mul ih

/-- List-append decomposition of Gaussian $q$-multinomial coefficients in any semiring `A`:
$\binom{\sum l_1 + \sum l_2}{l_1 \mathbin{+\!+} l_2}_q =
\binom{\sum l_1 + \sum l_2}{\sum l_1}_q \binom{\sum l_1}{l_1}_q \binom{\sum l_2}{l_2}_q$. -/
theorem qMultinom_append {A : Type*} [Semiring A] (q : A) (l₁ l₂ : List ℕ) :
    qMultinom q (l₁ ++ l₂) =
      qBinom q (l₁.sum + l₂.sum) l₁.sum * qMultinom q l₁ * qMultinom q l₂ := by
  have hZ : polyQMultinom ℤ (l₁ ++ l₂) =
      polyQBinom ℤ (l₁.sum + l₂.sum) l₁.sum * polyQMultinom ℤ l₁ * polyQMultinom ℤ l₂ := by
    apply (isRegular_prod_map_polyQFactorial ℤ (l₁ ++ l₂)).right
    have h1 := polyQMultinom_mul_prod_polyQFactorial ℤ l₁
    have h2 := polyQMultinom_mul_prod_polyQFactorial ℤ l₂
    have h12 := polyQMultinom_mul_prod_polyQFactorial ℤ (l₁ ++ l₂)
    have hbin : polyQBinom ℤ (l₁.sum + l₂.sum) l₁.sum * polyQFactorial ℤ l₁.sum *
        polyQFactorial ℤ l₂.sum = polyQFactorial ℤ (l₁.sum + l₂.sum) := by
      simpa [polyQBinom_def, polyQFactorial_def, Nat.add_sub_cancel_left] using
        qBinom_mul_qFactorial_mul_qFactorial (Polynomial.X : ℤ[X])
          (Nat.le_add_right l₁.sum l₂.sum)
    calc
      polyQMultinom ℤ (l₁ ++ l₂) * ((l₁ ++ l₂).map (polyQFactorial ℤ)).prod
        = polyQFactorial ℤ (l₁ ++ l₂).sum := h12
      _ = polyQFactorial ℤ (l₁.sum + l₂.sum) := by simp
      _ = polyQBinom ℤ (l₁.sum + l₂.sum) l₁.sum * polyQFactorial ℤ l₁.sum *
            polyQFactorial ℤ l₂.sum := hbin.symm
      _ = polyQBinom ℤ (l₁.sum + l₂.sum) l₁.sum *
            (polyQMultinom ℤ l₁ * (l₁.map (polyQFactorial ℤ)).prod) *
            (polyQMultinom ℤ l₂ * (l₂.map (polyQFactorial ℤ)).prod) := by rw [h1, h2]
      _ = polyQBinom ℤ (l₁.sum + l₂.sum) l₁.sum * polyQMultinom ℤ l₁ * polyQMultinom ℤ l₂ *
            ((l₁ ++ l₂).map (polyQFactorial ℤ)).prod := by
          simp only [List.map_append, List.prod_append]
          ring
  have hN : polyQMultinom ℕ (l₁ ++ l₂) =
      polyQBinom ℕ (l₁.sum + l₂.sum) l₁.sum * polyQMultinom ℕ l₁ * polyQMultinom ℕ l₂ := by
    apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    simpa [Polynomial.map_mul, map_polyQBinom, map_polyQMultinom] using hZ
  have h := congrArg (Polynomial.aeval q) hN
  simpa only [map_mul, aeval_polyQBinom, aeval_polyQMultinom] using h

/-- Polynomial list-append decomposition of `QAnalogue.polyQMultinom` in $R[X]$ over any
semiring `R`. -/
theorem polyQMultinom_append (R : Type*) [Semiring R] (l₁ l₂ : List ℕ) :
    polyQMultinom R (l₁ ++ l₂) =
      polyQBinom R (l₁.sum + l₂.sum) l₁.sum * polyQMultinom R l₁ * polyQMultinom R l₂ :=
  qMultinom_append (Polynomial.X : R[X]) l₁ l₂

/-- Permutation invariance of Gaussian $q$-multinomial coefficients in any semiring `A`: if
$l_1$ is a permutation of $l_2$, then $\binom{\sum l_1}{l_1}_q = \binom{\sum l_2}{l_2}_q$. -/
theorem qMultinom_perm {A : Type*} [Semiring A] (q : A) {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    qMultinom q l₁ = qMultinom q l₂ := by
  have hZ : polyQMultinom ℤ l₁ = polyQMultinom ℤ l₂ := by
    apply (isRegular_prod_map_polyQFactorial ℤ l₁).right
    calc
      polyQMultinom ℤ l₁ * (l₁.map (polyQFactorial ℤ)).prod
        = polyQFactorial ℤ l₁.sum := polyQMultinom_mul_prod_polyQFactorial ℤ l₁
      _ = polyQFactorial ℤ l₂.sum := by rw [h.sum_eq]
      _ = polyQMultinom ℤ l₂ * (l₂.map (polyQFactorial ℤ)).prod :=
          (polyQMultinom_mul_prod_polyQFactorial ℤ l₂).symm
      _ = polyQMultinom ℤ l₂ * (l₁.map (polyQFactorial ℤ)).prod := by
          rw [(h.map (polyQFactorial ℤ)).prod_eq]
  have hN : polyQMultinom ℕ l₁ = polyQMultinom ℕ l₂ := by
    apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    simpa [map_polyQMultinom] using hZ
  have hA := congrArg (Polynomial.aeval q) hN
  simpa only [aeval_polyQMultinom] using hA

/-- Reversal invariance of Gaussian $q$-multinomial coefficients in any semiring `A`. -/
@[simp, grind =] lemma qMultinom_reverse {A : Type*} [Semiring A] (q : A) (l : List ℕ) :
    qMultinom q l.reverse = qMultinom q l :=
  qMultinom_perm q l.reverse_perm

/-- Permutation invariance of `QAnalogue.polyQMultinom` in $R[X]$ over any semiring `R`. -/
theorem polyQMultinom_perm (R : Type*) [Semiring R] {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    polyQMultinom R l₁ = polyQMultinom R l₂ :=
  qMultinom_perm (Polynomial.X : R[X]) h

/-- Reversal invariance of `QAnalogue.polyQMultinom` in $R[X]$ over any semiring `R`. -/
@[simp, grind =] lemma polyQMultinom_reverse (R : Type*) [Semiring R] (l : List ℕ) :
    polyQMultinom R l.reverse = polyQMultinom R l :=
  qMultinom_reverse (Polynomial.X : R[X]) l

end QMultinomIdentities

section MonicityRegularityDegree
open scoped Polynomial

private lemma exists_max_ne_coeff {R : Type*} [Semiring R] {q r : R[X]} (hne : q ≠ r) :
    ∃ d, q.coeff d ≠ r.coeff d ∧ ∀ j, d < j → q.coeff j = r.coeff j := by
  classical
  let S : Finset ℕ := (q.support ∪ r.support).filter fun k ↦ q.coeff k ≠ r.coeff k
  have hmemS : ∀ {k}, q.coeff k ≠ r.coeff k → k ∈ S := by
    intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_, hk⟩
    by_cases hq : q.coeff k = 0
    · right
      exact Polynomial.mem_support_iff.mpr (by simpa [hq] using Ne.symm hk)
    · left
      exact Polynomial.mem_support_iff.mpr hq
  have hS : S.Nonempty := by
    have hex : ∃ k, q.coeff k ≠ r.coeff k := by
      by_contra hall
      push Not at hall
      exact hne (AddMonoidAlgebra.ext (Finsupp.ext hall))
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, hmemS hk⟩
  refine ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun j hj ↦ ?_⟩
  by_contra hjne
  exact (not_le_of_gt hj) (Finset.le_max' S j (hmemS hjne))

private lemma monic_isRegular_of_isCancelAdd {R : Type*} [Semiring R] [IsCancelAdd R]
    {p : R[X]} (hp : p.Monic) : IsRegular p := by
  classical
  refine ⟨fun q r hqr ↦ ?_, fun q r hqr ↦ ?_⟩
  · by_contra hne
    obtain ⟨d, hd_ne, htop⟩ := exists_max_ne_coeff hne
    have hcoeff : (p * q).coeff (p.natDegree + d) = (p * r).coeff (p.natDegree + d) :=
      congrArg (fun f ↦ f.coeff (p.natDegree + d)) hqr
    have hmem : (p.natDegree, d) ∈ Finset.antidiagonal (p.natDegree + d) :=
      Finset.mem_antidiagonal.mpr rfl
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
      ← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at hcoeff
    have herase :
        ∑ x ∈ (Finset.antidiagonal (p.natDegree + d)).erase (p.natDegree, d),
            p.coeff x.1 * q.coeff x.2 =
          ∑ x ∈ (Finset.antidiagonal (p.natDegree + d)).erase (p.natDegree, d),
            p.coeff x.1 * r.coeff x.2 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxsum : x.1 + x.2 = p.natDegree + d :=
        Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
      have hxne : x ≠ (p.natDegree, d) := Finset.ne_of_mem_erase hx
      have hx1ne : x.1 ≠ p.natDegree := fun h1 ↦ hxne (Prod.ext h1 (by omega))
      rcases lt_or_gt_of_ne hx1ne with hlt | hgt
      · rw [htop x.2 (by omega)]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul, zero_mul]
    rw [herase] at hcoeff
    have heq := add_right_cancel hcoeff
    rw [← Polynomial.leadingCoeff, hp.leadingCoeff, one_mul, one_mul] at heq
    exact hd_ne heq
  · by_contra hne
    obtain ⟨d, hd_ne, htop⟩ := exists_max_ne_coeff hne
    have hcoeff : (q * p).coeff (d + p.natDegree) = (r * p).coeff (d + p.natDegree) :=
      congrArg (fun f ↦ f.coeff (d + p.natDegree)) hqr
    have hmem : (d, p.natDegree) ∈ Finset.antidiagonal (d + p.natDegree) :=
      Finset.mem_antidiagonal.mpr rfl
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
      ← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at hcoeff
    have herase :
        ∑ x ∈ (Finset.antidiagonal (d + p.natDegree)).erase (d, p.natDegree),
            q.coeff x.1 * p.coeff x.2 =
          ∑ x ∈ (Finset.antidiagonal (d + p.natDegree)).erase (d, p.natDegree),
            r.coeff x.1 * p.coeff x.2 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxsum : x.1 + x.2 = d + p.natDegree :=
        Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
      have hxne : x ≠ (d, p.natDegree) := Finset.ne_of_mem_erase hx
      have hx2ne : x.2 ≠ p.natDegree := fun h2 ↦ hxne (Prod.ext (by omega) h2)
      rcases lt_or_gt_of_ne hx2ne with hlt | hgt
      · rw [htop x.1 (by omega)]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, mul_zero]
    rw [herase] at hcoeff
    have heq := add_right_cancel hcoeff
    rw [← Polynomial.leadingCoeff, hp.leadingCoeff, mul_one, mul_one] at heq
    exact hd_ne heq

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma choose_two_add (a b : ℕ) :
    Nat.choose (a + b) 2 = a * b + Nat.choose a 2 + Nat.choose b 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, choose_two_succ, choose_two_succ, ih, Nat.mul_succ]
    omega

private lemma sum_map_choose_two_le (l : List ℕ) :
    (l.map (fun k ↦ Nat.choose k 2)).sum ≤ Nat.choose l.sum 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, choose_two_add]
    omega

private lemma monic_polyQBinom_nat {n k : ℕ} (h : k ≤ n) : (polyQBinom ℕ n k).Monic := by
  have hprod :
      polyQBinom ℤ n k * (polyQFactorial ℤ k * polyQFactorial ℤ (n - k)) =
        polyQFactorial ℤ n := by
    simpa [polyQBinom_def, polyQFactorial_def] using qBinom_mul_qFactorial (Polynomial.X : ℤ[X]) h
  have hfac : (polyQFactorial ℤ k * polyQFactorial ℤ (n - k)).Monic :=
    (monic_polyQFactorial ℤ k).mul (monic_polyQFactorial ℤ (n - k))
  have hZ : (polyQBinom ℤ n k).Monic :=
    hfac.of_mul_monic_right (hprod.symm ▸ monic_polyQFactorial ℤ n)
  rw [Polynomial.Monic.def]
  apply Nat.cast_injective (R := ℤ)
  have hmap := map_polyQBinom (Nat.castRingHom ℤ) n k
  have hlc : ((polyQBinom ℕ n k).map (Nat.castRingHom ℤ)).leadingCoeff =
      ((polyQBinom ℕ n k).leadingCoeff : ℤ) :=
    Polynomial.leadingCoeff_map_of_injective Nat.cast_injective _
  rw [hmap, hZ.leadingCoeff] at hlc
  simpa using hlc.symm

/-- For $k \le n$, the universal Gaussian $q$-binomial polynomial $\binom{n}{k}_X \in R[X]$ is
monic over any semiring `R`. -/
theorem monic_polyQBinom (R : Type*) [Semiring R] {n k : ℕ} (h : k ≤ n) :
    (polyQBinom R n k).Monic := by
  rw [← map_polyQBinom (Nat.castRingHom R) n k]
  exact (monic_polyQBinom_nat h).map (Nat.castRingHom R)

/-- For $k \le n$, the universal Gaussian $q$-binomial polynomial $\binom{n}{k}_X \in R[X]$ is a
regular element over any semiring `R` with additive cancellation (in particular, over $\mathbb{N}$
and over any ring). -/
theorem isRegular_polyQBinom (R : Type*) [Semiring R] [IsCancelAdd R] {n k : ℕ} (h : k ≤ n) :
    IsRegular (polyQBinom R n k) :=
  monic_isRegular_of_isCancelAdd (monic_polyQBinom R h)

/-- Over a nontrivial semiring `R`, the universal Gaussian $q$-binomial polynomial
$\binom{n}{k}_X \in R[X]$ has exact degree $k (n - k)$ whenever $k \le n$. -/
theorem natDegree_polyQBinom (R : Type*) [Semiring R] [Nontrivial R] {n k : ℕ} (h : k ≤ n) :
    (polyQBinom R n k).natDegree = k * (n - k) := by
  have hdegZ : (polyQBinom ℤ n k).natDegree = k * (n - k) := by
    have hprod :
        polyQBinom ℤ n k * (polyQFactorial ℤ k * polyQFactorial ℤ (n - k)) =
          polyQFactorial ℤ n := by
      simpa [polyQBinom_def, polyQFactorial_def] using
        qBinom_mul_qFactorial (Polynomial.X : ℤ[X]) h
    have hfac : (polyQFactorial ℤ k * polyQFactorial ℤ (n - k)).Monic :=
      (monic_polyQFactorial ℤ k).mul (monic_polyQFactorial ℤ (n - k))
    have hdeg := congrArg Polynomial.natDegree hprod
    rw [(monic_polyQBinom ℤ h).natDegree_mul hfac,
      (monic_polyQFactorial ℤ k).natDegree_mul (monic_polyQFactorial ℤ (n - k)),
      natDegree_polyQFactorial, natDegree_polyQFactorial, natDegree_polyQFactorial] at hdeg
    have hch : Nat.choose n 2 = k * (n - k) + Nat.choose k 2 + Nat.choose (n - k) 2 := by
      simpa [Nat.add_sub_of_le h] using choose_two_add k (n - k)
    omega
  have hdegN : (polyQBinom ℕ n k).natDegree = k * (n - k) := by
    rw [← hdegZ, ← map_polyQBinom (Nat.castRingHom ℤ) n k,
      (monic_polyQBinom_nat h).natDegree_map (Nat.castRingHom ℤ)]
  rw [← map_polyQBinom (Nat.castRingHom R) n k,
    (monic_polyQBinom_nat h).natDegree_map (Nat.castRingHom R), hdegN]

/-- Every universal polynomial $q$-multinomial coefficient $\binom{\sum l}{l}_X \in R[X]$ is monic
over any semiring `R`. -/
theorem monic_polyQMultinom (R : Type*) [Semiring R] (l : List ℕ) : (polyQMultinom R l).Monic := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [polyQMultinom_cons]
    exact (monic_polyQBinom R (Nat.le_add_right a l.sum)).mul ih

/-- Every universal polynomial $q$-multinomial coefficient $\binom{\sum l}{l}_X \in R[X]$ is a
regular element over any semiring `R` with additive cancellation (in particular, over $\mathbb{N}$
and over any ring). -/
theorem isRegular_polyQMultinom (R : Type*) [Semiring R] [IsCancelAdd R] (l : List ℕ) :
    IsRegular (polyQMultinom R l) :=
  monic_isRegular_of_isCancelAdd (monic_polyQMultinom R l)

/-- Over a nontrivial semiring `R`, the universal polynomial $q$-multinomial coefficient
$\binom{\sum l}{l}_X \in R[X]$ has exact degree
$\binom{\sum l}{2} - \sum_{k \in l} \binom{k}{2}$. -/
theorem natDegree_polyQMultinom (R : Type*) [Semiring R] [Nontrivial R] (l : List ℕ) :
    (polyQMultinom R l).natDegree =
      Nat.choose l.sum 2 - (l.map (fun k ↦ Nat.choose k 2)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hle := sum_map_choose_two_le l
    rw [polyQMultinom_cons,
      (monic_polyQBinom R (Nat.le_add_right a l.sum)).natDegree_mul (monic_polyQMultinom R l),
      natDegree_polyQBinom R (Nat.le_add_right a l.sum), Nat.add_sub_cancel_left, ih]
    simp only [List.map_cons, List.sum_cons, choose_two_add]
    omega

/-- Doubled-degree identity over a nontrivial semiring `R`:
$2 \deg \binom{\sum l}{l}_X + \sum_{k \in l} k^2 = (\sum l)^2$. -/
theorem two_mul_natDegree_polyQMultinom (R : Type*) [Semiring R] [Nontrivial R] (l : List ℕ) :
    2 * (polyQMultinom R l).natDegree + (l.map (· ^ 2)).sum = l.sum ^ 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [polyQMultinom_cons,
      (monic_polyQBinom R (Nat.le_add_right a l.sum)).natDegree_mul (monic_polyQMultinom R l),
      natDegree_polyQBinom R (Nat.le_add_right a l.sum), Nat.add_sub_cancel_left]
    simp only [List.map_cons, List.sum_cons]
    calc
      2 * (a * l.sum + (polyQMultinom R l).natDegree) + (a ^ 2 + (l.map (· ^ 2)).sum)
        = a ^ 2 + 2 * a * l.sum + (2 * (polyQMultinom R l).natDegree + (l.map (· ^ 2)).sum) := by
          ring
      _ = a ^ 2 + 2 * a * l.sum + l.sum ^ 2 := by rw [ih]
      _ = (a + l.sum) ^ 2 := by ring

/-- For every positive exponent $m > 0$, the substituted polynomial $q$-multinomial coefficient
$\binom{\sum l}{l}_{X^m} \in R[X]$ is monic over any commutative semiring `R`. -/
theorem monic_qMultinom_X_pow (R : Type*) [CommSemiring R] {m : ℕ} (hm : 0 < m) (l : List ℕ) :
    (qMultinom (Polynomial.X ^ m : R[X]) l).Monic := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Polynomial.monic_of_subsingleton _
  · rw [← polyQMultinom_comp_X_pow]
    exact (monic_polyQMultinom R l).comp (Polynomial.monic_X_pow m) (by simp [hm.ne'])

/-- Over a nontrivial commutative semiring `R`, the substituted polynomial $q$-multinomial
coefficient $\binom{\sum l}{l}_{X^m} \in R[X]$ has exact degree
$m \bigl(\binom{\sum l}{2} - \sum_{k \in l} \binom{k}{2}\bigr)$ for every $m \in \mathbb{N}$
(including $m = 0$). -/
theorem natDegree_qMultinom_X_pow (R : Type*) [CommSemiring R] [Nontrivial R]
    (m : ℕ) (l : List ℕ) :
    (qMultinom (Polynomial.X ^ m : R[X]) l).natDegree =
      m * (Nat.choose l.sum 2 - (l.map (fun k ↦ Nat.choose k 2)).sum) := by
  rw [← polyQMultinom_comp_X_pow, Polynomial.natDegree_comp_eq_of_mul_ne_zero]
  · rw [natDegree_polyQMultinom, Polynomial.natDegree_X_pow, mul_comm]
  · simp [(monic_polyQMultinom R l).leadingCoeff]

end MonicityRegularityDegree

section ConcreteWitnesses
open scoped Polynomial

/-- Concrete polynomial evaluation $\binom{3}{1, 2}_{X^8} = 1 + X^8 + X^{16}$ in $\mathbb{Z}[X]$. -/
theorem qMultinom_X_pow_eight_one_two :
    qMultinom (Polynomial.X ^ 8 : ℤ[X]) [1, 2] = 1 + Polynomial.X ^ 8 + Polynomial.X ^ 16 := by
  rw [qMultinom_pair, show (1 + 2 : ℕ) = 3 from rfl, qBinom_one_right]
  simp only [qInt_succ, qInt_zero, zero_add, pow_zero, pow_one, ← pow_mul]

/-- Concrete polynomial evaluation
$\binom{3}{1, 1, 1}_{X^8} = (1 + X^8)(1 + X^8 + X^{16})$ in $\mathbb{Z}[X]$. -/
theorem qMultinom_X_pow_eight_one_one_one :
    qMultinom (Polynomial.X ^ 8 : ℤ[X]) [1, 1, 1] =
      (1 + Polynomial.X ^ 8) * (1 + Polynomial.X ^ 8 + Polynomial.X ^ 16) := by
  rw [qMultinom_cons, show [1, 1].sum = 2 from rfl, show (1 + 2 : ℕ) = 3 from rfl,
    qMultinom_pair, show (1 + 1 : ℕ) = 2 from rfl, qBinom_one_right, qBinom_one_right]
  simp only [qInt_succ, qInt_zero, zero_add, pow_zero, pow_one, ← pow_mul]
  ring

/-- Concrete polynomial evaluation $\binom{3}{1, 2}_{X^4} = 1 + X^4 + X^8$ in $\mathbb{Z}[X]$. -/
theorem qMultinom_X_pow_four_one_two :
    qMultinom (Polynomial.X ^ 4 : ℤ[X]) [1, 2] = 1 + Polynomial.X ^ 4 + Polynomial.X ^ 8 := by
  rw [qMultinom_pair, show (1 + 2 : ℕ) = 3 from rfl, qBinom_one_right]
  simp only [qInt_succ, qInt_zero, zero_add, pow_zero, pow_one, ← pow_mul]

/-- Sharpness witness for `QAnalogue.monic_qMultinom_X_pow`: at $m = 0$,
$\binom{2}{1, 1}_{X^0} = 2 \in \mathbb{Z}[X]$ is not monic. -/
theorem not_monic_qMultinom_X_pow_zero :
    ¬ (qMultinom (Polynomial.X ^ 0 : ℤ[X]) [1, 1]).Monic := by
  intro hmon
  have hval : qMultinom (Polynomial.X ^ 0 : ℤ[X]) [1, 1] = Polynomial.C (2 : ℤ) := by
    rw [pow_zero, qMultinom_one_left_pair]
    norm_num
  rw [hval, Polynomial.Monic.def, Polynomial.leadingCoeff_C] at hmon
  omega

end ConcreteWitnesses

end QAnalogue
