module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Nonnegative-Coefficient Multivariate Polynomials and Admissible Functions on Positive Orthants

Theory of multivariate polynomials with nonnegative coefficients and admissible (subtraction-free
rational) functions on positive orthants `{x : σ → K | ∀ i, 0 < x i}`.

1. **Nonnegative-coefficient polynomials (`MvPolynomial.IsNonnegCoeff`,
   `MvPolynomial.nonnegCoeffSubsemiring`)**: `p.IsNonnegCoeff` holds when `0 ≤ p.coeff d` for
   every `d : σ →₀ ℕ`. Closed under `0`, `1`, `C c` (`0 ≤ c`), `X i`, `monomial d c`, `+`, `•`,
   `*`, `^`, `∑`, `∏`, `rename`, order-preserving `map`, and substitution `aeval`, with
   no-cancellation laws `(p + q).support = p.support ∪ q.support` and `rename f p = 0 ↔ p = 0`.
2. **Positivity, monomial lower bounds, and monotonicity**: on `{x | ∀ i, 0 ≤ x i}`, evaluation
   of `p.IsNonnegCoeff` is nonnegative, monotone, and dominates every monomial term; on
   `{x | ∀ i, 0 < x i}`, it is strictly positive whenever `p ≠ 0`, yielding `aeval x p = 0 ↔ p = 0`.
3. **Diagonal-right univariate specialization (`MvPolynomial.diagRightHom`)**: the `R`-algebra
   homomorphism `MvPolynomial (σ ⊕ τ) R →ₐ[R] Polynomial (MvPolynomial σ R)` fixing
   `X (Sum.inl i) ↦ Polynomial.C (X i)` and mapping every `X (Sum.inr j) ↦ Polynomial.X`,
   preserving nonnegative coefficients degreewise and non-vanishing on nonzero polynomials.
4. **Admissible / subtraction-free rational functions (`MvPolynomial.IsAdmissibleFunOver`,
   `MvPolynomial.IsAdmissibleFun`)**: functions agreeing on `{x | ∀ i, 0 < x i}` with
   `aeval x p / aeval x q` for nonnegative-coefficient `p, q : MvPolynomial σ R` with `q ≠ 0`
   (unifying Lusztig's `ℕ`-admissible functions `IsAdmissibleFunOver ℕ` and real subtraction-free
   rational functions `IsAdmissibleFun`). Proves the always-zero / strictly-positive dichotomy and
   closure under constants, coordinates, `+`, `*`, `^`, `∑`, `∏`, `⁻¹`, `/`, reindexing, and
   composition without finiteness assumptions on index sets.
5. **Continuity and boundary restriction on real positive orthants**: every `R`-admissible real
   function is continuous on `{x : σ → ℝ | ∀ i, 0 < x i}`. If an `R`-admissible function on
   `ℝ_{>0}^σ × ℝ_{>0}^τ` extends continuously to `ℝ_{>0}^σ × ℝ_{\ge 0}^τ` (or has right-hand
   limits along `t ↦ (x, t, ..., t)` as `t → 0⁺`), then its boundary restriction `x ↦ f (x, 0)` is
   again `R`-admissible (Galashin--Karp--Lam boundary admissibility criterion).
6. **Non-vacuity and sharpness witnesses**: positive `ℕ`-admissible witness
   `(x₀ + x₁) / (1 + x₀ x₁)` on `Fin 2 → ℝ`, negative witness `x₀ - x₁`, a boundary-cancellation
   witness on `Fin 2 ⊕ Fin 2 → ℝ`, and a discontinuity sharpness counterexample.

## Main declarations

* `MvPolynomial.IsNonnegCoeff`, `MvPolynomial.isNonnegCoeff_def`,
  `MvPolynomial.nonnegCoeffSubsemiring`, `MvPolynomial.mem_nonnegCoeffSubsemiring`.
* `MvPolynomial.IsNonnegCoeff.aeval_nonneg`, `MvPolynomial.IsNonnegCoeff.eval_nonneg`,
  `MvPolynomial.IsNonnegCoeff.monomial_le_aeval`, `MvPolynomial.IsNonnegCoeff.monomial_le_eval`,
  `MvPolynomial.IsNonnegCoeff.aeval_pos`, `MvPolynomial.IsNonnegCoeff.eval_pos`,
  `MvPolynomial.IsNonnegCoeff.aeval_eq_zero_iff`, `MvPolynomial.IsNonnegCoeff.eval_eq_zero_iff`,
  `MvPolynomial.IsNonnegCoeff.aeval_mono`, `MvPolynomial.IsNonnegCoeff.eval_mono`.
* `MvPolynomial.diagRightHom`, `MvPolynomial.eval_map_diagRightHom`,
  `MvPolynomial.IsNonnegCoeff.coeff_diagRightHom`,
  `MvPolynomial.IsNonnegCoeff.diagRightHom_ne_zero`.
* `MvPolynomial.IsAdmissibleFunOver`, `MvPolynomial.IsAdmissibleFun`,
  `MvPolynomial.isAdmissibleFunOver_def`, `MvPolynomial.isAdmissibleFun_iff`,
  `MvPolynomial.isAdmissibleFunOver_nat_iff`, `MvPolynomial.IsAdmissibleFunOver.toIsAdmissibleFun`,
  `MvPolynomial.IsAdmissibleFunOver.eq_zero_or_forall_pos`,
  `MvPolynomial.IsAdmissibleFunOver.add`, `MvPolynomial.IsAdmissibleFunOver.mul`,
  `MvPolynomial.IsAdmissibleFunOver.pow`, `MvPolynomial.IsAdmissibleFunOver.inv`,
  `MvPolynomial.IsAdmissibleFunOver.div`, `MvPolynomial.IsAdmissibleFunOver.comp`.
* `MvPolynomial.IsAdmissibleFunOver.continuousOn`,
  `MvPolynomial.IsAdmissibleFunOver.restrict_left_of_tendsto_diag`,
  `MvPolynomial.IsAdmissibleFunOver.restrict_left_of_continuousOn`,
  `MvPolynomial.IsAdmissibleFunOver.restrict_zero_of_continuousOn_prod`,
  `MvPolynomial.IsAdmissibleFunOver.boundary_eq_zero_or_forall_pos`.
* `MvPolynomial.isAdmissibleFunOver_nat_example_fin_two`,
  `MvPolynomial.not_isNonnegCoeff_X_zero_sub_X_one`,
  `MvPolynomial.not_isAdmissibleFun_sub_fin_two`,
  `MvPolynomial.isAdmissibleFunOver_boundary_cancellation_witness`,
  `MvPolynomial.not_isAdmissibleFun_discontinuous_boundary_witness`.

## References

* Huanchen Bao, Xuhua He, *Product structure and regularity theorem for totally nonnegative flag
  varieties*, arXiv:2203.02137 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. Nonnegative-coefficient multivariate polynomials -/

section IsNonnegCoeff

variable {σ τ R : Type*} [CommSemiring R] [PartialOrder R]

/-- A multivariate polynomial `p : MvPolynomial σ R` has nonnegative coefficients if `0 ≤ p.coeff d`
for every multi-index `d : σ →₀ ℕ`. -/
def IsNonnegCoeff (p : MvPolynomial σ R) : Prop :=
  ∀ d : σ →₀ ℕ, 0 ≤ p.coeff d

/-- Definitional characterization of `MvPolynomial.IsNonnegCoeff`. -/
theorem isNonnegCoeff_def {p : MvPolynomial σ R} :
    p.IsNonnegCoeff ↔ ∀ d : σ →₀ ℕ, 0 ≤ p.coeff d :=
  Iff.rfl

/-- Every coefficient of a nonnegative-coefficient polynomial is nonnegative. -/
theorem IsNonnegCoeff.coeff_nonneg {p : MvPolynomial σ R} (hp : p.IsNonnegCoeff) (d : σ →₀ ℕ) :
    0 ≤ p.coeff d :=
  hp d

/-- Every monomial in the support of a nonnegative-coefficient polynomial has strictly positive
coefficient. -/
theorem IsNonnegCoeff.coeff_pos_of_mem_support {p : MvPolynomial σ R} (hp : p.IsNonnegCoeff)
    {d : σ →₀ ℕ} (hd : d ∈ p.support) : 0 < p.coeff d :=
  lt_of_le_of_ne (hp d) (Ne.symm (mem_support_iff.mp hd))

/-- A nonzero polynomial with nonnegative coefficients has at least one strictly positive
coefficient. -/
theorem IsNonnegCoeff.exists_coeff_pos_of_ne_zero {p : MvPolynomial σ R} (hp : p.IsNonnegCoeff)
    (h0 : p ≠ 0) : ∃ d : σ →₀ ℕ, 0 < p.coeff d := by
  obtain ⟨d, hd⟩ := support_nonempty.mpr h0
  exact ⟨d, hp.coeff_pos_of_mem_support hd⟩

@[simp]
theorem isNonnegCoeff_zero : (0 : MvPolynomial σ R).IsNonnegCoeff := fun _ ↦ by simp

@[simp]
theorem isNonnegCoeff_monomial_iff {d : σ →₀ ℕ} {c : R} :
    (monomial d c : MvPolynomial σ R).IsNonnegCoeff ↔ 0 ≤ c := by
  classical
  refine ⟨fun h ↦ by simpa [coeff_monomial] using h d, fun hc e ↦ ?_⟩
  by_cases hed : e = d
  · subst hed; simpa [coeff_monomial] using hc
  · simp [coeff_monomial, hed]

@[simp]
theorem isNonnegCoeff_C_iff {c : R} : (C c : MvPolynomial σ R).IsNonnegCoeff ↔ 0 ≤ c := by
  classical
  refine ⟨fun h ↦ by simpa [coeff_C] using h 0, fun hc d ↦ ?_⟩
  by_cases hd : d = 0
  · subst hd; simpa [coeff_C] using hc
  · simp [coeff_C, hd]

@[simp]
theorem isNonnegCoeff_one [ZeroLEOneClass R] : (1 : MvPolynomial σ R).IsNonnegCoeff := by
  simpa using (isNonnegCoeff_C_iff (σ := σ)).mpr (zero_le_one : (0 : R) ≤ 1)

@[simp]
theorem isNonnegCoeff_X [ZeroLEOneClass R] (i : σ) : (X i : MvPolynomial σ R).IsNonnegCoeff := by
  rw [X]
  exact isNonnegCoeff_monomial_iff.mpr zero_le_one

@[simp]
theorem isNonnegCoeff_of_canonicallyOrdered [CanonicallyOrderedAdd R] (p : MvPolynomial σ R) :
    p.IsNonnegCoeff := fun _ ↦ zero_le

/-- Pointwise order-preserving base change preserves nonnegative coefficients. -/
theorem IsNonnegCoeff.map {S : Type*} [CommSemiring S] [PartialOrder S]
    {φ : R →+* S} (hφ : ∀ r : R, 0 ≤ r → 0 ≤ φ r)
    {p : MvPolynomial σ R} (hp : p.IsNonnegCoeff) : (map φ p).IsNonnegCoeff := fun d ↦ by
  rw [coeff_map]
  exact hφ _ (hp d)

section IsOrderedAddMonoid

variable [IsOrderedAddMonoid R]

/-- The sum of two nonnegative-coefficient polynomials has nonnegative coefficients. -/
theorem IsNonnegCoeff.add {p q : MvPolynomial σ R} (hp : p.IsNonnegCoeff) (hq : q.IsNonnegCoeff) :
    (p + q).IsNonnegCoeff := fun d ↦ add_nonneg (hp d) (hq d)

/-- Any finite sum of nonnegative-coefficient polynomials has nonnegative coefficients. -/
theorem IsNonnegCoeff.sum {ι : Type*} {s : Finset ι} {f : ι → MvPolynomial σ R}
    (hf : ∀ i ∈ s, (f i).IsNonnegCoeff) : (∑ i ∈ s, f i).IsNonnegCoeff := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Variable renaming preserves nonnegative coefficients. -/
theorem IsNonnegCoeff.rename (f : σ → τ) {p : MvPolynomial σ R} (hp : p.IsNonnegCoeff) :
    (MvPolynomial.rename f p).IsNonnegCoeff := by
  rw [p.as_sum, map_sum]
  exact IsNonnegCoeff.sum fun d _ ↦ by
    rw [rename_monomial]
    exact isNonnegCoeff_monomial_iff.mpr (hp d)

end IsOrderedAddMonoid

section IsOrderedCancelAddMonoid

variable [IsOrderedCancelAddMonoid R]

/-- Adding two nonnegative-coefficient polynomials causes no cancellation of monomials. -/
theorem IsNonnegCoeff.support_add [DecidableEq σ] {p q : MvPolynomial σ R}
    (hp : p.IsNonnegCoeff) (hq : q.IsNonnegCoeff) :
    (p + q).support = p.support ∪ q.support := by
  ext d
  have hadd : (p + q).coeff d = p.coeff d + q.coeff d := rfl
  simp only [mem_support_iff, hadd, Finset.mem_union]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra h'
    push Not at h'
    exact h (by simp [h'.1, h'.2])
  · rintro (h | h) h0
    · exact h ((add_eq_zero_iff_of_nonneg (hp d) (hq d)).mp h0).1
    · exact h ((add_eq_zero_iff_of_nonneg (hp d) (hq d)).mp h0).2

/-- A sum of two nonnegative-coefficient polynomials vanishes iff both summands vanish. -/
theorem IsNonnegCoeff.add_eq_zero_iff {p q : MvPolynomial σ R} (hp : p.IsNonnegCoeff)
    (hq : q.IsNonnegCoeff) : p + q = 0 ↔ p = 0 ∧ q = 0 := by
  classical
  rw [← support_eq_empty, hp.support_add hq, Finset.union_eq_empty,
    support_eq_empty, support_eq_empty]

/-- Variable renaming never annihilates a nonzero nonnegative-coefficient polynomial. -/
theorem IsNonnegCoeff.rename_eq_zero_iff (f : σ → τ) {p : MvPolynomial σ R}
    (hp : p.IsNonnegCoeff) : MvPolynomial.rename f p = 0 ↔ p = 0 := by
  classical
  refine ⟨fun h0 ↦ ?_, by rintro rfl; simp⟩
  by_contra hp0
  obtain ⟨d, hd⟩ := support_nonempty.mpr hp0
  have hcoeff : (MvPolynomial.rename f p).coeff (Finsupp.mapDomain f d) = 0 := by simp [h0]
  rw [p.as_sum, map_sum, coeff_sum] at hcoeff
  have hle : p.coeff d ≤
      ∑ e ∈ p.support,
        (MvPolynomial.rename f (monomial e (p.coeff e))).coeff (Finsupp.mapDomain f d) := by
    refine (Finset.single_le_sum (f := fun e ↦
      (MvPolynomial.rename f (monomial e (p.coeff e))).coeff (Finsupp.mapDomain f d))
      (fun e _ ↦ by rw [rename_monomial]; exact (isNonnegCoeff_monomial_iff.mpr (hp e)) _)
      hd).trans_eq' ?_
    simp [rename_monomial, coeff_monomial]
  exact ((hp.coeff_pos_of_mem_support hd).trans_le hle).ne' hcoeff

end IsOrderedCancelAddMonoid

section IsOrderedRing

variable [IsOrderedRing R]

/-- Multiplying a nonnegative-coefficient polynomial by a nonnegative scalar preserves nonnegative
coefficients. -/
theorem IsNonnegCoeff.smul {c : R} (hc : 0 ≤ c) {p : MvPolynomial σ R} (hp : p.IsNonnegCoeff) :
    (c • p).IsNonnegCoeff := fun d ↦ by
  rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
  exact mul_nonneg hc (hp d)

/-- The product of two nonnegative-coefficient polynomials has nonnegative coefficients. -/
theorem IsNonnegCoeff.mul {p q : MvPolynomial σ R} (hp : p.IsNonnegCoeff) (hq : q.IsNonnegCoeff) :
    (p * q).IsNonnegCoeff := fun d ↦ by
  classical
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)

end IsOrderedRing

end IsNonnegCoeff

/-- The subsemiring of `MvPolynomial σ R` consisting of polynomials with nonnegative
coefficients. -/
def nonnegCoeffSubsemiring (σ R : Type*) [CommSemiring R] [PartialOrder R] [IsOrderedRing R] :
    Subsemiring (MvPolynomial σ R) where
  carrier := {p | p.IsNonnegCoeff}
  mul_mem' hp hq := hp.mul hq
  one_mem' := isNonnegCoeff_one
  add_mem' hp hq := hp.add hq
  zero_mem' := isNonnegCoeff_zero

section NonnegCoeffSubsemiring

variable {σ τ R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

@[simp]
theorem mem_nonnegCoeffSubsemiring {p : MvPolynomial σ R} :
    p ∈ nonnegCoeffSubsemiring σ R ↔ p.IsNonnegCoeff :=
  Iff.rfl

/-- Natural powers of a nonnegative-coefficient polynomial have nonnegative coefficients. -/
theorem IsNonnegCoeff.pow {p : MvPolynomial σ R} (hp : p.IsNonnegCoeff) (n : ℕ) :
    (p ^ n).IsNonnegCoeff :=
  (nonnegCoeffSubsemiring σ R).pow_mem hp n

/-- Any finite product of nonnegative-coefficient polynomials has nonnegative coefficients. -/
theorem IsNonnegCoeff.prod {ι : Type*} {s : Finset ι} {f : ι → MvPolynomial σ R}
    (hf : ∀ i ∈ s, (f i).IsNonnegCoeff) : (∏ i ∈ s, f i).IsNonnegCoeff :=
  (nonnegCoeffSubsemiring σ R).prod_mem hf

/-- Substituting nonnegative-coefficient polynomials into a nonnegative-coefficient polynomial
yields a nonnegative-coefficient polynomial. -/
theorem IsNonnegCoeff.comp_aeval {f : σ → MvPolynomial τ R} {p : MvPolynomial σ R}
    (hp : p.IsNonnegCoeff) (hf : ∀ i, (f i).IsNonnegCoeff) :
    (MvPolynomial.aeval f p).IsNonnegCoeff := by
  rw [p.as_sum, map_sum]
  refine IsNonnegCoeff.sum fun d _ ↦ ?_
  rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
  refine (isNonnegCoeff_C_iff.mpr (hp d)).mul (IsNonnegCoeff.prod fun i _ ↦ ?_)
  rw [map_pow, aeval_X]
  exact (hf i).pow _

end NonnegCoeffSubsemiring

/-! ### 2. Evaluation positivity, monomial bounds, and monotonicity on positive orthants -/

section EvalPositivity

variable {σ R S : Type*} [CommSemiring R] [PartialOrder R]
  [CommSemiring S] [PartialOrder S] [Algebra R S]

private lemma finsuppProd_pow_nonneg [IsOrderedRing S] {x : σ → S} (hx : ∀ i, 0 ≤ x i)
    (d : σ →₀ ℕ) : 0 ≤ d.prod fun i k ↦ x i ^ k :=
  Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) _

private lemma finsuppProd_pow_pos [IsStrictOrderedRing S] {x : σ → S} (hx : ∀ i, 0 < x i)
    (d : σ →₀ ℕ) : 0 < d.prod fun i k ↦ x i ^ k :=
  Finset.prod_pos fun i _ ↦ pow_pos (hx i) _

/-- Evaluating a nonnegative-coefficient polynomial at a point of the nonnegative orthant yields a
nonnegative value. -/
theorem IsNonnegCoeff.aeval_nonneg [IsOrderedRing S] [SMulPosMono R S]
    {p : MvPolynomial σ R} (hp : p.IsNonnegCoeff) {x : σ → S} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ aeval x p := by
  rw [aeval_def, eval₂_eq]
  exact Finset.sum_nonneg fun d _ ↦
    mul_nonneg (algebraMap_nonneg S (hp d)) (finsuppProd_pow_nonneg hx d)

/-- Specialized `MvPolynomial.eval` form of `IsNonnegCoeff.aeval_nonneg`. -/
theorem IsNonnegCoeff.eval_nonneg [IsOrderedRing R] {p : MvPolynomial σ R} (hp : p.IsNonnegCoeff)
    {x : σ → R} (hx : ∀ i, 0 ≤ x i) : 0 ≤ eval x p := by
  simpa using hp.aeval_nonneg (S := R) hx

/-- On the nonnegative orthant, a nonnegative-coefficient polynomial dominates every individual
monomial term. -/
theorem IsNonnegCoeff.monomial_le_aeval [IsOrderedRing S] [SMulPosMono R S]
    {p : MvPolynomial σ R} (hp : p.IsNonnegCoeff) {x : σ → S} (hx : ∀ i, 0 ≤ x i) (d : σ →₀ ℕ) :
    algebraMap R S (p.coeff d) * (d.prod fun i k ↦ x i ^ k) ≤ aeval x p := by
  classical
  by_cases hd : d ∈ p.support
  · rw [aeval_def, eval₂_eq]
    exact Finset.single_le_sum (f := fun e ↦ algebraMap R S (p.coeff e) * e.prod fun i k ↦ x i ^ k)
      (fun e _ ↦ mul_nonneg (algebraMap_nonneg S (hp e)) (finsuppProd_pow_nonneg hx e)) hd
  · rw [notMem_support_iff.mp hd, map_zero, zero_mul]
    exact hp.aeval_nonneg hx

/-- Specialized `MvPolynomial.eval` form of `IsNonnegCoeff.monomial_le_aeval`. -/
theorem IsNonnegCoeff.monomial_le_eval [IsOrderedRing R] {p : MvPolynomial σ R}
    (hp : p.IsNonnegCoeff) {x : σ → R} (hx : ∀ i, 0 ≤ x i) (d : σ →₀ ℕ) :
    p.coeff d * (d.prod fun i k ↦ x i ^ k) ≤ eval x p := by
  simpa using hp.monomial_le_aeval (S := R) hx d

/-- A nonzero nonnegative-coefficient polynomial is strictly positive at every point of the
positive orthant. -/
theorem IsNonnegCoeff.aeval_pos [IsStrictOrderedRing S] [SMulPosStrictMono R S]
    {p : MvPolynomial σ R} (hp : p.IsNonnegCoeff) (h0 : p ≠ 0) {x : σ → S}
    (hx : ∀ i, 0 < x i) : 0 < aeval x p := by
  obtain ⟨d, hd⟩ := hp.exists_coeff_pos_of_ne_zero h0
  exact (mul_pos (algebraMap_pos S hd) (finsuppProd_pow_pos hx d)).trans_le
    (hp.monomial_le_aeval (fun i ↦ (hx i).le) d)

/-- Specialized `MvPolynomial.eval` form of `IsNonnegCoeff.aeval_pos`. -/
theorem IsNonnegCoeff.eval_pos [IsStrictOrderedRing R] {p : MvPolynomial σ R}
    (hp : p.IsNonnegCoeff) (h0 : p ≠ 0) {x : σ → R} (hx : ∀ i, 0 < x i) : 0 < eval x p := by
  simpa using hp.aeval_pos (S := R) h0 hx

/-- At any single point of the positive orthant, a nonnegative-coefficient polynomial vanishes
if and only if it is the zero polynomial. -/
theorem IsNonnegCoeff.aeval_eq_zero_iff [IsStrictOrderedRing S] [SMulPosStrictMono R S]
    {p : MvPolynomial σ R} (hp : p.IsNonnegCoeff) {x : σ → S} (hx : ∀ i, 0 < x i) :
    aeval x p = 0 ↔ p = 0 :=
  ⟨fun h ↦ by by_contra h0; exact (hp.aeval_pos h0 hx).ne' h, by rintro rfl; simp⟩

/-- Specialized `MvPolynomial.eval` form of `IsNonnegCoeff.aeval_eq_zero_iff`. -/
theorem IsNonnegCoeff.eval_eq_zero_iff [IsStrictOrderedRing R] {p : MvPolynomial σ R}
    (hp : p.IsNonnegCoeff) {x : σ → R} (hx : ∀ i, 0 < x i) : eval x p = 0 ↔ p = 0 := by
  simpa using hp.aeval_eq_zero_iff (S := R) hx

/-- Evaluation of a nonnegative-coefficient polynomial is monotone on the nonnegative orthant. -/
theorem IsNonnegCoeff.aeval_mono [IsOrderedRing S] [SMulPosMono R S]
    {p : MvPolynomial σ R} (hp : p.IsNonnegCoeff) {x y : σ → S}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : aeval x p ≤ aeval y p := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq]
  refine Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left ?_ (algebraMap_nonneg S (hp d))
  exact Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hx i) _)
    (fun i _ ↦ pow_le_pow_left₀ (hx i) (hxy i) _)

/-- Specialized `MvPolynomial.eval` form of `IsNonnegCoeff.aeval_mono`. -/
theorem IsNonnegCoeff.eval_mono [IsOrderedRing R] {p : MvPolynomial σ R}
    (hp : p.IsNonnegCoeff) {x y : σ → R} (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) :
    eval x p ≤ eval y p := by
  simpa using hp.aeval_mono (S := R) hx hxy

end EvalPositivity

/-! ### 3. Diagonal-right specialization into univariate polynomials -/

/-- The `R`-algebra homomorphism `MvPolynomial (σ ⊕ τ) R →ₐ[R] Polynomial (MvPolynomial σ R)`
fixing `X (Sum.inl i) ↦ Polynomial.C (X i)` and specializing every right variable
`X (Sum.inr j) ↦ Polynomial.X`. -/
noncomputable def diagRightHom (σ τ R : Type*) [CommSemiring R] :
    MvPolynomial (σ ⊕ τ) R →ₐ[R] Polynomial (MvPolynomial σ R) :=
  aeval (Sum.elim (fun i ↦ Polynomial.C (X i)) (fun _ ↦ Polynomial.X))

private def polyNonnegSubsemiring (σ R : Type*) [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] : Subsemiring (Polynomial (MvPolynomial σ R)) where
  carrier := {P | ∀ k : ℕ, (P.coeff k).IsNonnegCoeff}
  mul_mem' hP hQ k := by
    rw [Polynomial.coeff_mul]
    exact IsNonnegCoeff.sum fun a _ ↦ (hP a.1).mul (hQ a.2)
  one_mem' k := by
    by_cases hk : k = 0
    · subst hk; simp
    · simp [Polynomial.coeff_one, hk]
  add_mem' hP hQ k := by
    rw [Polynomial.coeff_add]
    exact (hP k).add (hQ k)
  zero_mem' k := by simp

section DiagRightHom

variable {σ τ R : Type*} [CommSemiring R]

/-- Definitional unfolding of `MvPolynomial.diagRightHom`. -/
theorem diagRightHom_def :
    diagRightHom σ τ R = aeval (Sum.elim (fun i ↦ Polynomial.C (X i)) (fun _ ↦ Polynomial.X)) :=
  rfl

@[simp]
theorem diagRightHom_X_inl (i : σ) :
    diagRightHom σ τ R (X (Sum.inl i)) = Polynomial.C (X i) := by
  simp [diagRightHom]

@[simp]
theorem diagRightHom_X_inr (j : τ) :
    diagRightHom σ τ R (X (Sum.inr j)) = Polynomial.X := by
  simp [diagRightHom]

theorem diagRightHom_C (r : R) :
    diagRightHom σ τ R (C r) = Polynomial.C (C r) := by
  simp [diagRightHom]

/-- Evaluating `diagRightHom σ τ R p` at `(x : σ → S)` and `t : S` agrees with evaluating `p` at
`Sum.elim x (fun _ ↦ t)`. -/
theorem eval_map_diagRightHom {S : Type*} [CommSemiring S] [Algebra R S]
    (p : MvPolynomial (σ ⊕ τ) R) (x : σ → S) (t : S) :
    ((diagRightHom σ τ R p).map (aeval x).toRingHom).eval t =
      aeval (Sum.elim x (fun _ ↦ t)) p := by
  let ψ : Polynomial (MvPolynomial σ R) →+* S :=
    (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (aeval x).toRingHom)
  change (ψ.comp (diagRightHom σ τ R).toRingHom) p = (aeval (Sum.elim x (fun _ ↦ t))).toRingHom p
  congr 1
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun s ↦ ?_)
  · simp [ψ]
  · cases s <;> simp [ψ]

private lemma C_mem_polyNonnegSubsemiring [PartialOrder R] [IsOrderedRing R]
    {q : MvPolynomial σ R} (hq : q.IsNonnegCoeff) :
    Polynomial.C q ∈ polyNonnegSubsemiring σ R := fun k ↦ by
  by_cases hk : k = 0
  · subst hk; simpa using hq
  · simp [Polynomial.coeff_C, hk]

private lemma X_mem_polyNonnegSubsemiring [PartialOrder R] [IsOrderedRing R] :
    (Polynomial.X : Polynomial (MvPolynomial σ R)) ∈ polyNonnegSubsemiring σ R := fun k ↦ by
  by_cases hk : k = 1
  · subst hk; simp
  · simp [Polynomial.coeff_X, hk]

/-- Every `T`-coefficient of `diagRightHom σ τ R p` has nonnegative coefficients whenever `p`
does. -/
theorem IsNonnegCoeff.coeff_diagRightHom [PartialOrder R] [IsOrderedRing R]
    {p : MvPolynomial (σ ⊕ τ) R} (hp : p.IsNonnegCoeff) (k : ℕ) :
    ((diagRightHom σ τ R p).coeff k).IsNonnegCoeff := by
  suffices diagRightHom σ τ R p ∈ polyNonnegSubsemiring σ R from this k
  rw [p.as_sum, map_sum]
  refine (polyNonnegSubsemiring σ R).sum_mem fun d _ ↦ ?_
  rw [monomial_eq, map_mul, diagRightHom_C, Finsupp.prod, map_prod]
  refine (polyNonnegSubsemiring σ R).mul_mem
    (C_mem_polyNonnegSubsemiring (isNonnegCoeff_C_iff.mpr (hp d)))
    ((polyNonnegSubsemiring σ R).prod_mem fun s _ ↦ ?_)
  rw [map_pow]
  cases s with
  | inl i =>
    rw [diagRightHom_X_inl]
    exact (polyNonnegSubsemiring σ R).pow_mem (C_mem_polyNonnegSubsemiring (isNonnegCoeff_X i)) _
  | inr j =>
    rw [diagRightHom_X_inr]
    exact (polyNonnegSubsemiring σ R).pow_mem X_mem_polyNonnegSubsemiring _

/-- Diagonal-right specialization never annihilates a nonzero nonnegative-coefficient polynomial
when `R` embeds order-strictly into a strictly ordered semiring `S`. -/
theorem IsNonnegCoeff.diagRightHom_ne_zero {S : Type*} [PartialOrder R]
    [CommSemiring S] [PartialOrder S] [IsStrictOrderedRing S] [Algebra R S] [SMulPosStrictMono R S]
    {p : MvPolynomial (σ ⊕ τ) R} (hp : p.IsNonnegCoeff) (h0 : p ≠ 0) :
    diagRightHom σ τ R p ≠ 0 := by
  intro hzero
  have heval : aeval (Sum.elim (fun _ : σ ↦ (1 : S)) (fun _ : τ ↦ (1 : S))) p = 0 := by
    rw [← eval_map_diagRightHom, hzero]
    simp
  have hpos : 0 < aeval (Sum.elim (fun _ : σ ↦ (1 : S)) (fun _ : τ ↦ (1 : S))) p :=
    hp.aeval_pos h0 fun s ↦ by cases s <;> exact zero_lt_one
  exact hpos.ne' heval

end DiagRightHom

/-! ### 4. Admissible (subtraction-free rational) functions on positive orthants -/

/-- A function `f : (σ → K) → K` is `R`-admissible (subtraction-free rational with coefficients in
`R`) on `{x : σ → K | ∀ i, 0 < x i}` if there exist nonnegative-coefficient polynomials
`p, q : MvPolynomial σ R` with `q ≠ 0` such that `f x = aeval x p / aeval x q` for every strictly
positive `x`. -/
def IsAdmissibleFunOver (R : Type*) {σ K : Type*} [CommSemiring R] [PartialOrder R]
    [Semifield K] [PartialOrder K] [Algebra R K] (f : (σ → K) → K) : Prop :=
  ∃ p q : MvPolynomial σ R, p.IsNonnegCoeff ∧ q.IsNonnegCoeff ∧ q ≠ 0 ∧
    ∀ x : σ → K, (∀ i, 0 < x i) → f x = aeval x p / aeval x q

/-- A function `f : (σ → K) → K` is admissible (subtraction-free rational) on the positive orthant
`{x : σ → K | ∀ i, 0 < x i}` if it is `K`-admissible. -/
def IsAdmissibleFun {σ K : Type*} [Semifield K] [PartialOrder K] (f : (σ → K) → K) : Prop :=
  IsAdmissibleFunOver K f

section AdmissibleFun

variable {σ τ R K : Type*} [CommSemiring R] [PartialOrder R]
  [Semifield K] [PartialOrder K] [Algebra R K]

/-- Definitional characterization of `MvPolynomial.IsAdmissibleFunOver`. -/
theorem isAdmissibleFunOver_def {f : (σ → K) → K} :
    IsAdmissibleFunOver R f ↔
      ∃ p q : MvPolynomial σ R, p.IsNonnegCoeff ∧ q.IsNonnegCoeff ∧ q ≠ 0 ∧
        ∀ x : σ → K, (∀ i, 0 < x i) → f x = aeval x p / aeval x q :=
  Iff.rfl

/-- Definitional characterization of `MvPolynomial.IsAdmissibleFun` in terms of `MvPolynomial.eval`.
-/
theorem isAdmissibleFun_iff {f : (σ → K) → K} :
    IsAdmissibleFun f ↔
      ∃ p q : MvPolynomial σ K, p.IsNonnegCoeff ∧ q.IsNonnegCoeff ∧ q ≠ 0 ∧
        ∀ x : σ → K, (∀ i, 0 < x i) → f x = eval x p / eval x q := by
  simp [IsAdmissibleFun, IsAdmissibleFunOver]

/-- Characterization of `ℕ`-admissible functions (ratios of polynomials with nonnegative integer
coefficients and nonzero denominator). -/
theorem isAdmissibleFunOver_nat_iff {f : (σ → K) → K} :
    IsAdmissibleFunOver ℕ f ↔
      ∃ p q : MvPolynomial σ ℕ, q ≠ 0 ∧
        ∀ x : σ → K, (∀ i, 0 < x i) → f x = aeval x p / aeval x q :=
  ⟨fun ⟨p, q, _, _, hq0, h⟩ ↦ ⟨p, q, hq0, h⟩,
   fun ⟨p, q, hq0, h⟩ ↦ ⟨p, q, isNonnegCoeff_of_canonicallyOrdered p,
     isNonnegCoeff_of_canonicallyOrdered q, hq0, h⟩⟩

/-- Congruence on the positive orthant preserves `R`-admissibility. -/
theorem IsAdmissibleFunOver.congr {f g : (σ → K) → K} (hf : IsAdmissibleFunOver R f)
    (hfg : ∀ x : σ → K, (∀ i, 0 < x i) → f x = g x) : IsAdmissibleFunOver R g := by
  obtain ⟨p, q, hp, hq, hq0, heq⟩ := hf
  exact ⟨p, q, hp, hq, hq0, fun x hx ↦ (hfg x hx).symm.trans (heq x hx)⟩

/-- Every ratio `aeval · p / aeval · q` of nonnegative-coefficient polynomials with `q ≠ 0` is
`R`-admissible. -/
theorem IsAdmissibleFunOver.of_div_aeval {p q : MvPolynomial σ R}
    (hp : p.IsNonnegCoeff) (hq : q.IsNonnegCoeff) (hq0 : q ≠ 0) :
    IsAdmissibleFunOver R (fun x : σ → K ↦ aeval x p / aeval x q) :=
  ⟨p, q, hp, hq, hq0, fun _ _ ↦ rfl⟩

/-- Every nonnegative-coefficient polynomial defines an `R`-admissible function. -/
theorem IsAdmissibleFunOver.of_aeval [ZeroLEOneClass R] [Nontrivial R]
    {p : MvPolynomial σ R} (hp : p.IsNonnegCoeff) :
    IsAdmissibleFunOver R (fun x : σ → K ↦ aeval x p) :=
  ⟨p, 1, hp, isNonnegCoeff_one, one_ne_zero, fun _ _ ↦ by simp⟩

/-- Every `R`-admissible function is `K`-admissible when `R → K` preserves strict positivity. -/
theorem IsAdmissibleFunOver.toIsAdmissibleFun [IsStrictOrderedRing K] [SMulPosStrictMono R K]
    {f : (σ → K) → K} (hf : IsAdmissibleFunOver R f) : IsAdmissibleFun f := by
  obtain ⟨p, q, hp, hq, hq0, heq⟩ := hf
  refine ⟨map (algebraMap R K) p, map (algebraMap R K) q,
    hp.map (fun _ hr ↦ algebraMap_nonneg K hr), hq.map (fun _ hr ↦ algebraMap_nonneg K hr), ?_,
    fun x hx ↦ ?_⟩
  · obtain ⟨d, hd⟩ := hq.exists_coeff_pos_of_ne_zero hq0
    intro hzero
    have hcoeff : (map (algebraMap R K) q).coeff d = 0 := by simp [hzero]
    rw [coeff_map] at hcoeff
    exact (algebraMap_pos K hd).ne' hcoeff
  · simpa [aeval_def, eval_map] using heq x hx

/-- The constant zero function is `R`-admissible. -/
theorem isAdmissibleFunOver_zero [ZeroLEOneClass R] [Nontrivial R] :
    IsAdmissibleFunOver R (fun _ : σ → K ↦ (0 : K)) :=
  ⟨0, 1, isNonnegCoeff_zero, isNonnegCoeff_one, one_ne_zero, fun _ _ ↦ by simp⟩

/-- The constant one function is `R`-admissible. -/
theorem isAdmissibleFunOver_one [ZeroLEOneClass R] [Nontrivial R] :
    IsAdmissibleFunOver R (fun _ : σ → K ↦ (1 : K)) :=
  ⟨1, 1, isNonnegCoeff_one, isNonnegCoeff_one, one_ne_zero, fun _ _ ↦ by simp⟩

/-- Every nonnegative constant from `R` defines an `R`-admissible constant function. -/
theorem isAdmissibleFunOver_const [ZeroLEOneClass R] [Nontrivial R] {c : R} (hc : 0 ≤ c) :
    IsAdmissibleFunOver R (fun _ : σ → K ↦ algebraMap R K c) :=
  ⟨C c, 1, isNonnegCoeff_C_iff.mpr hc, isNonnegCoeff_one, one_ne_zero, fun _ _ ↦ by simp⟩

/-- Every nonnegative constant in `K` defines an admissible constant function. -/
theorem isAdmissibleFun_const [ZeroLEOneClass K] {c : K} (hc : 0 ≤ c) :
    IsAdmissibleFun (fun _ : σ → K ↦ c) := by
  simpa [IsAdmissibleFun] using isAdmissibleFunOver_const (R := K) (σ := σ) (K := K) hc

/-- Every coordinate projection `x ↦ x i` is `R`-admissible. -/
theorem isAdmissibleFunOver_coord [ZeroLEOneClass R] [Nontrivial R] (i : σ) :
    IsAdmissibleFunOver R (fun x : σ → K ↦ x i) :=
  ⟨X i, 1, isNonnegCoeff_X i, isNonnegCoeff_one, one_ne_zero, fun _ _ ↦ by simp⟩

/-- The reciprocal of a non-identically-zero `R`-admissible function is `R`-admissible. -/
theorem IsAdmissibleFunOver.inv {f : (σ → K) → K} (hf : IsAdmissibleFunOver R f)
    (h0 : ∃ x : σ → K, (∀ i, 0 < x i) ∧ f x ≠ 0) :
    IsAdmissibleFunOver R (fun x ↦ (f x)⁻¹) := by
  obtain ⟨p, q, hp, hq, hq0, hf'⟩ := hf
  have hp0 : p ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx, hne⟩ := h0
    exact hne (by rw [hf' x hx, map_zero, zero_div])
  refine ⟨q, p, hq, hp, hp0, fun x hx ↦ ?_⟩
  dsimp only
  rw [hf' x hx, inv_div]

end AdmissibleFun

private lemma mul_ne_zero_of_isNonnegCoeff {σ R : Type*} [CommSemiring R] [PartialOrder R]
    (K : Type*) [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [Algebra R K]
    [SMulPosStrictMono R K] {p q : MvPolynomial σ R}
    (hp : p.IsNonnegCoeff) (hq : q.IsNonnegCoeff) (hp0 : p ≠ 0) (hq0 : q ≠ 0) :
    p * q ≠ 0 := by
  intro hmul
  have h1 : ∀ _ : σ, (0 : K) < 1 := fun _ ↦ zero_lt_one
  have hpos : 0 < aeval (fun _ : σ ↦ (1 : K)) p * aeval (fun _ : σ ↦ (1 : K)) q :=
    mul_pos (hp.aeval_pos hp0 h1) (hq.aeval_pos hq0 h1)
  have hzero : aeval (fun _ : σ ↦ (1 : K)) p * aeval (fun _ : σ ↦ (1 : K)) q = 0 := by
    rw [← map_mul, hmul, map_zero]
  exact hpos.ne' hzero

private lemma nontrivial_of_algebra_strict {R : Type*} [CommSemiring R]
    (K : Type*) [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [Algebra R K] :
    Nontrivial R := by
  refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
  have h : (0 : K) = 1 := by
    rw [← map_zero (algebraMap R K), h01, map_one]
  exact zero_ne_one h

section PositivityAndClosure

variable {σ τ R K : Type*} [CommSemiring R] [PartialOrder R]
  [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [Algebra R K] [SMulPosStrictMono R K]

/-- Every `R`-admissible function takes nonnegative values on the positive orthant. -/
theorem IsAdmissibleFunOver.nonneg {f : (σ → K) → K} (hf : IsAdmissibleFunOver R f)
    {x : σ → K} (hx : ∀ i, 0 < x i) : 0 ≤ f x := by
  obtain ⟨p, q, hp, hq, hq0, heq⟩ := hf
  rw [heq x hx]
  exact div_nonneg (hp.aeval_nonneg fun i ↦ (hx i).le) (hq.aeval_pos hq0 hx).le

/-- **Always-zero / strictly-positive dichotomy**: an `R`-admissible function on the positive
orthant is either identically zero or strictly positive everywhere on `{x | ∀ i, 0 < x i}`. -/
theorem IsAdmissibleFunOver.eq_zero_or_forall_pos {f : (σ → K) → K}
    (hf : IsAdmissibleFunOver R f) :
    (∀ x : σ → K, (∀ i, 0 < x i) → f x = 0) ∨ (∀ x : σ → K, (∀ i, 0 < x i) → 0 < f x) := by
  obtain ⟨p, q, hp, hq, hq0, heq⟩ := hf
  by_cases hp0 : p = 0
  · exact Or.inl fun x hx ↦ by rw [heq x hx, hp0, map_zero, zero_div]
  · refine Or.inr fun x hx ↦ ?_
    rw [heq x hx]
    exact div_pos (hp.aeval_pos hp0 hx) (hq.aeval_pos hq0 hx)

/-- If an `R`-admissible function is nonzero at a single point of the positive orthant, then it is
strictly positive at every point of the positive orthant. -/
theorem IsAdmissibleFunOver.forall_pos_of_exists_ne_zero {f : (σ → K) → K}
    (hf : IsAdmissibleFunOver R f) (h : ∃ x : σ → K, (∀ i, 0 < x i) ∧ f x ≠ 0) :
    ∀ y : σ → K, (∀ i, 0 < y i) → 0 < f y := by
  rcases hf.eq_zero_or_forall_pos with hzero | hpos
  · obtain ⟨x, hx, hne⟩ := h
    exact absurd (hzero x hx) hne
  · exact hpos

/-- If an `R`-admissible function vanishes at a single point of the positive orthant, then it
vanishes identically on the positive orthant. -/
theorem IsAdmissibleFunOver.forall_eq_zero_of_exists_eq_zero {f : (σ → K) → K}
    (hf : IsAdmissibleFunOver R f) (h : ∃ x : σ → K, (∀ i, 0 < x i) ∧ f x = 0) :
    ∀ y : σ → K, (∀ i, 0 < y i) → f y = 0 := by
  rcases hf.eq_zero_or_forall_pos with hzero | hpos
  · exact hzero
  · obtain ⟨x, hx, heq⟩ := h
    exact absurd heq (hpos x hx).ne'

/-- Vanishing of an `R`-admissible function is independent of the chosen point in the positive
orthant. -/
theorem IsAdmissibleFunOver.eq_zero_iff_eq_zero {f : (σ → K) → K}
    (hf : IsAdmissibleFunOver R f) {x y : σ → K} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    f x = 0 ↔ f y = 0 :=
  ⟨fun h ↦ hf.forall_eq_zero_of_exists_eq_zero ⟨x, hx, h⟩ y hy,
   fun h ↦ hf.forall_eq_zero_of_exists_eq_zero ⟨y, hy, h⟩ x hx⟩

/-- At any point of the positive orthant, an `R`-admissible function is nonzero iff it is strictly
positive. -/
theorem IsAdmissibleFunOver.ne_zero_iff_pos {f : (σ → K) → K} (hf : IsAdmissibleFunOver R f)
    {x : σ → K} (hx : ∀ i, 0 < x i) : f x ≠ 0 ↔ 0 < f x :=
  ⟨fun h ↦ lt_of_le_of_ne (hf.nonneg hx) h.symm, ne_of_gt⟩

/-- Specialized dichotomy for `IsAdmissibleFun`. -/
theorem IsAdmissibleFun.eq_zero_or_forall_pos {f : (σ → K) → K} (hf : IsAdmissibleFun f) :
    (∀ x : σ → K, (∀ i, 0 < x i) → f x = 0) ∨ (∀ x : σ → K, (∀ i, 0 < x i) → 0 < f x) :=
  IsAdmissibleFunOver.eq_zero_or_forall_pos hf

section Closure

variable [IsOrderedRing R]

/-- The sum of two `R`-admissible functions is `R`-admissible. -/
theorem IsAdmissibleFunOver.add {f g : (σ → K) → K}
    (hf : IsAdmissibleFunOver R f) (hg : IsAdmissibleFunOver R g) :
    IsAdmissibleFunOver R (fun x ↦ f x + g x) := by
  obtain ⟨p₁, q₁, hp₁, hq₁, hq₁0, hf'⟩ := hf
  obtain ⟨p₂, q₂, hp₂, hq₂, hq₂0, hg'⟩ := hg
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, (hp₁.mul hq₂).add (hp₂.mul hq₁), hq₁.mul hq₂,
    mul_ne_zero_of_isNonnegCoeff K hq₁ hq₂ hq₁0 hq₂0, fun x hx ↦ ?_⟩
  have h1 : aeval x q₁ ≠ 0 := (hq₁.aeval_pos hq₁0 hx).ne'
  have h2 : aeval x q₂ ≠ 0 := (hq₂.aeval_pos hq₂0 hx).ne'
  dsimp only
  rw [hf' x hx, hg' x hx, div_add_div _ _ h1 h2]
  simp only [map_add, map_mul, mul_comm (aeval x q₁) (aeval x p₂)]

/-- The product of two `R`-admissible functions is `R`-admissible. -/
theorem IsAdmissibleFunOver.mul {f g : (σ → K) → K}
    (hf : IsAdmissibleFunOver R f) (hg : IsAdmissibleFunOver R g) :
    IsAdmissibleFunOver R (fun x ↦ f x * g x) := by
  obtain ⟨p₁, q₁, hp₁, hq₁, hq₁0, hf'⟩ := hf
  obtain ⟨p₂, q₂, hp₂, hq₂, hq₂0, hg'⟩ := hg
  refine ⟨p₁ * p₂, q₁ * q₂, hp₁.mul hp₂, hq₁.mul hq₂,
    mul_ne_zero_of_isNonnegCoeff K hq₁ hq₂ hq₁0 hq₂0, fun x hx ↦ ?_⟩
  dsimp only
  rw [hf' x hx, hg' x hx, div_mul_div_comm]
  simp [map_mul]

/-- Natural powers of an `R`-admissible function are `R`-admissible. -/
theorem IsAdmissibleFunOver.pow {f : (σ → K) → K} (hf : IsAdmissibleFunOver R f) (n : ℕ) :
    IsAdmissibleFunOver R (fun x ↦ f x ^ n) := by
  have := nontrivial_of_algebra_strict (R := R) K
  induction n with
  | zero => simpa using isAdmissibleFunOver_one (R := R) (σ := σ) (K := K)
  | succ n ih => simpa [pow_succ] using ih.mul hf

/-- Finite sums of `R`-admissible functions are `R`-admissible. -/
theorem IsAdmissibleFunOver.sum {ι : Type*} {s : Finset ι} {F : ι → (σ → K) → K}
    (hF : ∀ i ∈ s, IsAdmissibleFunOver R (F i)) :
    IsAdmissibleFunOver R (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  have := nontrivial_of_algebra_strict (R := R) K
  induction s using Finset.induction_on with
  | empty => simpa using isAdmissibleFunOver_zero (R := R) (σ := σ) (K := K)
  | @insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun x _ ↦ (Finset.sum_insert (f := fun i ↦ F i x) ha).symm

/-- Finite products of `R`-admissible functions are `R`-admissible. -/
theorem IsAdmissibleFunOver.prod {ι : Type*} {s : Finset ι} {F : ι → (σ → K) → K}
    (hF : ∀ i ∈ s, IsAdmissibleFunOver R (F i)) :
    IsAdmissibleFunOver R (fun x ↦ ∏ i ∈ s, F i x) := by
  classical
  have := nontrivial_of_algebra_strict (R := R) K
  induction s using Finset.induction_on with
  | empty => simpa using isAdmissibleFunOver_one (R := R) (σ := σ) (K := K)
  | @insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    exact (h1.mul h2).congr fun x _ ↦ (Finset.prod_insert (f := fun i ↦ F i x) ha).symm

/-- The quotient of two `R`-admissible functions, with non-identically-zero denominator, is
`R`-admissible. -/
theorem IsAdmissibleFunOver.div {f g : (σ → K) → K}
    (hf : IsAdmissibleFunOver R f) (hg : IsAdmissibleFunOver R g)
    (hg0 : ∃ x : σ → K, (∀ i, 0 < x i) ∧ g x ≠ 0) :
    IsAdmissibleFunOver R (fun x ↦ f x / g x) :=
  (hf.mul (hg.inv hg0)).congr fun _ _ ↦ (div_eq_mul_inv _ _).symm

/-- Precomposing an `R`-admissible function with a variable reindexing `x ↦ x ∘ φ` preserves
`R`-admissibility. -/
theorem IsAdmissibleFunOver.comp_reindex {f : (τ → K) → K}
    (hf : IsAdmissibleFunOver R f) (φ : τ → σ) :
    IsAdmissibleFunOver R (fun x : σ → K ↦ f (x ∘ φ)) := by
  obtain ⟨p, q, hp, hq, hq0, hf'⟩ := hf
  refine ⟨MvPolynomial.rename φ p, MvPolynomial.rename φ q, hp.rename φ, hq.rename φ, ?_,
    fun x hx ↦ ?_⟩
  · intro hzero
    have hpos : 0 < aeval (fun _ : σ ↦ (1 : K)) (MvPolynomial.rename φ q) := by
      rw [aeval_rename]
      exact hq.aeval_pos hq0 fun _ ↦ zero_lt_one
    exact hpos.ne' (by simp [hzero])
  · dsimp only
    rw [hf' (x ∘ φ) (fun j ↦ hx (φ j)), aeval_rename, aeval_rename]

private noncomputable def clearDenomPoly (S : Finset τ) (m : τ → ℕ)
    (a b : τ → MvPolynomial σ R) (r : MvPolynomial τ R) : MvPolynomial σ R :=
  ∑ d ∈ r.support, C (r.coeff d) * ∏ j ∈ S, (a j ^ d j * b j ^ (m j - d j))

private lemma isNonnegCoeff_clearDenomPoly {S : Finset τ} {m : τ → ℕ}
    {a b : τ → MvPolynomial σ R} (ha : ∀ j, (a j).IsNonnegCoeff) (hb : ∀ j, (b j).IsNonnegCoeff)
    {r : MvPolynomial τ R} (hr : r.IsNonnegCoeff) :
    (clearDenomPoly S m a b r).IsNonnegCoeff :=
  IsNonnegCoeff.sum fun d _ ↦ (isNonnegCoeff_C_iff.mpr (hr d)).mul
    (IsNonnegCoeff.prod fun j _ ↦ ((ha j).pow _).mul ((hb j).pow _))

omit [PartialOrder R] [LinearOrder K] [IsStrictOrderedRing K] [SMulPosStrictMono R K]
  [IsOrderedRing R] in
private lemma aeval_clearDenomPoly {S : Finset τ} {m : τ → ℕ}
    {a b : τ → MvPolynomial σ R} {r : MvPolynomial τ R}
    (hvars : r.vars ⊆ S) (hdeg : ∀ j ∈ S, r.degreeOf j ≤ m j)
    {x : σ → K} {y : τ → K}
    (hb : ∀ j ∈ S, aeval x (b j) ≠ 0)
    (hy : ∀ j ∈ S, y j = aeval x (a j) / aeval x (b j)) :
    aeval x (clearDenomPoly S m a b r) =
      (∏ j ∈ S, aeval x (b j) ^ m j) * aeval y r := by
  classical
  rw [clearDenomPoly, map_sum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [map_mul, aeval_C, map_prod]
  have hsupp : d.support ⊆ S := fun j hj ↦ hvars ((mem_vars_iff_mem_support j).mpr ⟨d, hd, hj⟩)
  have hprod : (∏ j ∈ d.support, y j ^ d j) = ∏ j ∈ S, y j ^ d j :=
    Finset.prod_subset hsupp fun j _ hj ↦ by rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
  rw [hprod, ← mul_assoc, mul_comm (∏ j ∈ S, aeval x (b j) ^ m j), mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hdj : d j ≤ m j := (le_degreeOf_of_mem_support j hd).trans (hdeg j hj)
  have hbj_pow : aeval x (b j) ^ d j ≠ 0 := pow_ne_zero _ (hb j hj)
  have hpow : aeval x (b j) ^ m j = aeval x (b j) ^ d j * aeval x (b j) ^ (m j - d j) := by
    rw [← pow_add, Nat.add_sub_of_le hdj]
  rw [map_mul, map_pow, map_pow, hy j hj, div_pow, hpow]
  field_simp [hbj_pow]

/-- **Composition of admissible functions**: if `f : (τ → K) → K` is `R`-admissible and every
coordinate `x ↦ g x j` of `g : (σ → K) → (τ → K)` is `R`-admissible and strictly positive on the
positive orthant, then `f ∘ g` is `R`-admissible. No finiteness hypothesis on `σ` or `τ` is
needed. -/
theorem IsAdmissibleFunOver.comp {f : (τ → K) → K} {g : (σ → K) → (τ → K)}
    (hf : IsAdmissibleFunOver R f)
    (hg : ∀ j : τ, IsAdmissibleFunOver R (fun x ↦ g x j))
    (hgpos : ∀ x : σ → K, (∀ i, 0 < x i) → ∀ j : τ, 0 < g x j) :
    IsAdmissibleFunOver R (fun x ↦ f (g x)) := by
  classical
  obtain ⟨p, q, hp, hq, hq0, hf'⟩ := hf
  choose a b ha hb hb0 hgeq using hg
  let S : Finset τ := p.vars ∪ q.vars
  let m : τ → ℕ := fun j ↦ max (p.degreeOf j) (q.degreeOf j)
  let p' : MvPolynomial σ R := clearDenomPoly S m a b p
  let q' : MvPolynomial σ R := clearDenomPoly S m a b q
  have heval_p : ∀ x : σ → K, (∀ i, 0 < x i) →
      aeval x p' = (∏ j ∈ S, aeval x (b j) ^ m j) * aeval (g x) p := fun x hx ↦
    aeval_clearDenomPoly Finset.subset_union_left (fun j _ ↦ le_max_left _ _)
      (fun j _ ↦ ((hb j).aeval_pos (hb0 j) hx).ne') (fun j _ ↦ hgeq j x hx)
  have heval_q : ∀ x : σ → K, (∀ i, 0 < x i) →
      aeval x q' = (∏ j ∈ S, aeval x (b j) ^ m j) * aeval (g x) q := fun x hx ↦
    aeval_clearDenomPoly Finset.subset_union_right (fun j _ ↦ le_max_right _ _)
      (fun j _ ↦ ((hb j).aeval_pos (hb0 j) hx).ne') (fun j _ ↦ hgeq j x hx)
  have hq'0 : q' ≠ 0 := by
    intro hzero
    have h1 : ∀ _ : σ, (0 : K) < 1 := fun _ ↦ zero_lt_one
    have hMpos : 0 < ∏ j ∈ S, aeval (fun _ : σ ↦ (1 : K)) (b j) ^ m j :=
      Finset.prod_pos fun j _ ↦ pow_pos ((hb j).aeval_pos (hb0 j) h1) _
    have h0 : (∏ j ∈ S, aeval (fun _ : σ ↦ (1 : K)) (b j) ^ m j) * aeval (g (fun _ ↦ 1)) q = 0 := by
      rw [← heval_q _ h1, hzero, map_zero]
    exact (mul_pos hMpos (hq.aeval_pos hq0 (hgpos _ h1))).ne' h0
  refine ⟨p', q', isNonnegCoeff_clearDenomPoly ha hb hp, isNonnegCoeff_clearDenomPoly ha hb hq,
    hq'0, fun x hx ↦ ?_⟩
  have hMne : (∏ j ∈ S, aeval x (b j) ^ m j) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ pow_pos ((hb j).aeval_pos (hb0 j) hx) _).ne'
  dsimp only
  rw [hf' (g x) (hgpos x hx), heval_p x hx, heval_q x hx, mul_div_mul_left _ _ hMne]

end Closure

end PositivityAndClosure

/-! ### 5. Continuity on real positive orthants and boundary admissibility -/

section RealContinuity

variable {σ R : Type*} [CommSemiring R] [PartialOrder R] [Algebra R ℝ] [SMulPosStrictMono R ℝ]

/-- Every `R`-admissible real function is continuous on `{x : σ → ℝ | ∀ i, 0 < x i}`. -/
theorem IsAdmissibleFunOver.continuousOn {f : (σ → ℝ) → ℝ} (hf : IsAdmissibleFunOver R f) :
    ContinuousOn f {x : σ → ℝ | ∀ i, 0 < x i} := by
  obtain ⟨p, q, _, hq, hq0, heq⟩ := hf
  have hcont : ∀ r : MvPolynomial σ R, Continuous fun x : σ → ℝ ↦ aeval x r := fun r ↦ by
    have : (fun x : σ → ℝ ↦ aeval x r) = fun x ↦ eval x (map (algebraMap R ℝ) r) := by
      ext x; simp [aeval_def, eval_map]
    rw [this]
    exact continuous_eval _
  exact ((hcont p).continuousOn.div (hcont q).continuousOn
    fun x hx ↦ (hq.aeval_pos hq0 hx).ne').congr fun x hx ↦ heq x hx

/-- Specialized continuity on the positive orthant for `IsAdmissibleFun`. -/
theorem IsAdmissibleFun.continuousOn {f : (σ → ℝ) → ℝ} (hf : IsAdmissibleFun f) :
    ContinuousOn f {x : σ → ℝ | ∀ i, 0 < x i} :=
  IsAdmissibleFunOver.continuousOn hf

end RealContinuity

private lemma exists_X_pow_mul_natTrailingDegree {A : Type*} [Semiring A] (P : Polynomial A) :
    ∃ P₁ : Polynomial A, P = Polynomial.X ^ P.natTrailingDegree * P₁ ∧
      P₁.coeff 0 = P.coeff P.natTrailingDegree := by
  obtain ⟨P₁, hP₁⟩ := (Polynomial.X_pow_dvd_iff (f := P)).mpr (fun _ hd ↦
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd)
  refine ⟨P₁, hP₁, ?_⟩
  have h := congrArg (fun Q : Polynomial A ↦ Q.coeff P.natTrailingDegree) hP₁
  simpa [Polynomial.coeff_X_pow_mul'] using h.symm

private lemma tendsto_eval_map_nhdsWithin_zero {σ R : Type*} [CommSemiring R] [Algebra R ℝ]
    (P : Polynomial (MvPolynomial σ R)) (x : σ → ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ (P.map (aeval x).toRingHom).eval t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (aeval x (P.coeff 0))) := by
  have h0 : (P.map (aeval x).toRingHom).eval 0 = aeval x (P.coeff 0) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    rfl
  rw [← h0]
  exact (Polynomial.continuous _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_pow_zero_nhdsWithin {k : ℕ} (hk : k ≠ 0) :
    Filter.Tendsto (fun t : ℝ ↦ t ^ k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) := by
  simpa [zero_pow hk] using
    ((continuous_pow k).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

section RealBoundary

variable {σ τ R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
  [Algebra R ℝ] [SMulPosStrictMono R ℝ]

/-- **Diagonal-limit boundary admissibility theorem**: if `f : (σ ⊕ τ → ℝ) → ℝ` is `R`-admissible
on the positive orthant and, for every strictly positive `x : σ → ℝ`, the diagonal ray
`t ↦ f (Sum.elim x (fun _ ↦ t))` converges to `f (Sum.elim x 0)` as `t → 0⁺`, then the boundary
restriction `x ↦ f (Sum.elim x 0)` is again `R`-admissible. -/
theorem IsAdmissibleFunOver.restrict_left_of_tendsto_diag {f : (σ ⊕ τ → ℝ) → ℝ}
    (hf : IsAdmissibleFunOver R f)
    (htendsto : ∀ x : σ → ℝ, (∀ i, 0 < x i) →
      Filter.Tendsto (fun t : ℝ ↦ f (Sum.elim x (fun _ ↦ t)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (f (Sum.elim x 0)))) :
    IsAdmissibleFunOver R (fun x : σ → ℝ ↦ f (Sum.elim x 0)) := by
  have := nontrivial_of_algebra_strict (R := R) ℝ
  obtain ⟨p, q, hp, hq, hq0, hfeq⟩ := hf
  let P : Polynomial (MvPolynomial σ R) := diagRightHom σ τ R p
  let Q : Polynomial (MvPolynomial σ R) := diagRightHom σ τ R q
  have hPcoeff : ∀ k, (P.coeff k).IsNonnegCoeff := hp.coeff_diagRightHom
  have hQcoeff : ∀ k, (Q.coeff k).IsNonnegCoeff := hq.coeff_diagRightHom
  have hQ0 : Q ≠ 0 := hq.diagRightHom_ne_zero (S := ℝ) hq0
  have hray : ∀ (x : σ → ℝ), (∀ i, 0 < x i) → ∀ {t : ℝ}, 0 < t →
      f (Sum.elim x (fun _ ↦ t)) =
        (P.map (aeval x).toRingHom).eval t / (Q.map (aeval x).toRingHom).eval t := by
    intro x hx t ht
    rw [hfeq _ (fun s ↦ by cases s with | inl i => exact hx i | inr _ => exact ht),
      eval_map_diagRightHom, eval_map_diagRightHom]
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  by_cases hP0 : P = 0
  · refine (isAdmissibleFunOver_zero (R := R) (σ := σ) (K := ℝ)).congr fun x hx ↦ ?_
    have hconst : Filter.Tendsto (fun t : ℝ ↦ f (Sum.elim x (fun _ ↦ t)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hray x hx ht, hP0]
      simp
    exact tendsto_nhds_unique hconst (htendsto x hx)
  · let a := P.natTrailingDegree
    let b := Q.natTrailingDegree
    obtain ⟨P₁, hP₁, hP₁0⟩ := exists_X_pow_mul_natTrailingDegree P
    obtain ⟨Q₁, hQ₁, hQ₁0⟩ := exists_X_pow_mul_natTrailingDegree Q
    have hPa0 : P.coeff a ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hP0
    have hQb0 : Q.coeff b ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hQ0
    have hratio : ∀ (x : σ → ℝ), (∀ i, 0 < x i) →
        Filter.Tendsto
          (fun t : ℝ ↦ (P₁.map (aeval x).toRingHom).eval t /
            (Q₁.map (aeval x).toRingHom).eval t)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (aeval x (P.coeff a) / aeval x (Q.coeff b))) := by
      intro x hx
      have hP₁t := tendsto_eval_map_nhdsWithin_zero P₁ x
      have hQ₁t := tendsto_eval_map_nhdsWithin_zero Q₁ x
      rw [hP₁0] at hP₁t; rw [hQ₁0] at hQ₁t
      exact hP₁t.div hQ₁t ((hQcoeff b).aeval_pos hQb0 hx).ne'
    have hpow_eval : ∀ (x : σ → ℝ) (t : ℝ),
        (P.map (aeval x).toRingHom).eval t =
          t ^ a * (P₁.map (aeval x).toRingHom).eval t ∧
        (Q.map (aeval x).toRingHom).eval t =
          t ^ b * (Q₁.map (aeval x).toRingHom).eval t := fun x t ↦
      ⟨by conv_lhs => rw [hP₁]
          simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_pow,
            a],
       by conv_lhs => rw [hQ₁]
          simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_pow,
            b]⟩
    rcases lt_trichotomy a b with hab | hab | hba
    · exfalso
      let x₀ : σ → ℝ := fun _ ↦ 1
      have hx₀ : ∀ i : σ, 0 < x₀ i := fun _ ↦ zero_lt_one
      have hlhs : Filter.Tendsto (fun t : ℝ ↦ t ^ (b - a) * f (Sum.elim x₀ (fun _ ↦ t)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) := by
        simpa using (tendsto_pow_zero_nhdsWithin (Nat.sub_ne_zero_of_lt hab)).mul (htendsto x₀ hx₀)
      have hrhs : Filter.Tendsto (fun t : ℝ ↦ t ^ (b - a) * f (Sum.elim x₀ (fun _ ↦ t)))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (aeval x₀ (P.coeff a) / aeval x₀ (Q.coeff b))) := by
        refine (hratio x₀ hx₀).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hray x₀ hx₀ ht, (hpow_eval x₀ t).1, (hpow_eval x₀ t).2,
          show t ^ b = t ^ a * t ^ (b - a) by rw [← pow_add, Nat.add_sub_of_le hab.le]]
        have hta : t ^ a ≠ 0 := pow_ne_zero _ ht.ne'
        have htba : t ^ (b - a) ≠ 0 := pow_ne_zero _ ht.ne'
        field_simp [hta, htba]
      exact (div_pos ((hPcoeff a).aeval_pos hPa0 hx₀) ((hQcoeff b).aeval_pos hQb0 hx₀)).ne
        (tendsto_nhds_unique hlhs hrhs)
    · refine ⟨P.coeff a, Q.coeff b, hPcoeff a, hQcoeff b, hQb0, fun x hx ↦ ?_⟩
      have hlim : Filter.Tendsto (fun t : ℝ ↦ f (Sum.elim x (fun _ ↦ t)))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (aeval x (P.coeff a) / aeval x (Q.coeff b))) := by
        refine (hratio x hx).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hray x hx ht, (hpow_eval x t).1, (hpow_eval x t).2, hab]
        exact (mul_div_mul_left _ _ (pow_ne_zero b ht.ne')).symm
      exact tendsto_nhds_unique (htendsto x hx) hlim
    · refine (isAdmissibleFunOver_zero (R := R) (σ := σ) (K := ℝ)).congr fun x hx ↦ ?_
      have hmul : Filter.Tendsto
          (fun t : ℝ ↦ t ^ (a - b) *
            ((P₁.map (aeval x).toRingHom).eval t / (Q₁.map (aeval x).toRingHom).eval t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) := by
        simpa using (tendsto_pow_zero_nhdsWithin (Nat.sub_ne_zero_of_lt hba)).mul (hratio x hx)
      have hlim : Filter.Tendsto (fun t : ℝ ↦ f (Sum.elim x (fun _ ↦ t)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) := by
        refine hmul.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hray x hx ht, (hpow_eval x t).1, (hpow_eval x t).2,
          show t ^ a = t ^ b * t ^ (a - b) by rw [← pow_add, Nat.add_sub_of_le hba.le]]
        have htb : t ^ b ≠ 0 := pow_ne_zero _ ht.ne'
        field_simp [htb]
      exact tendsto_nhds_unique hlim (htendsto x hx)

/-- **Boundary restriction theorem (Galashin--Karp--Lam)**: if `f : (σ ⊕ τ → ℝ) → ℝ` is
continuous on `{z | (∀ i, 0 < z (Sum.inl i)) ∧ (∀ j, 0 ≤ z (Sum.inr j))}` and `R`-admissible on
the positive orthant `{z | ∀ k, 0 < z k}`, then its restriction `x ↦ f (Sum.elim x 0)` to the
boundary face `τ = 0` is `R`-admissible. -/
theorem IsAdmissibleFunOver.restrict_left_of_continuousOn {f : (σ ⊕ τ → ℝ) → ℝ}
    (hcont : ContinuousOn f {z : σ ⊕ τ → ℝ | (∀ i, 0 < z (Sum.inl i)) ∧ (∀ j, 0 ≤ z (Sum.inr j))})
    (hf : IsAdmissibleFunOver R f) :
    IsAdmissibleFunOver R (fun x : σ → ℝ ↦ f (Sum.elim x 0)) := by
  refine hf.restrict_left_of_tendsto_diag fun x hx ↦ ?_
  have hmem : Sum.elim x (0 : τ → ℝ) ∈
      {z : σ ⊕ τ → ℝ | (∀ i, 0 < z (Sum.inl i)) ∧ (∀ j, 0 ≤ z (Sum.inr j))} :=
    ⟨hx, fun _ ↦ le_rfl⟩
  have hpath : Filter.Tendsto (fun t : ℝ ↦ Sum.elim x (fun _ : τ ↦ t))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin (Sum.elim x 0)
        {z : σ ⊕ τ → ℝ | (∀ i, 0 < z (Sum.inl i)) ∧ (∀ j, 0 ≤ z (Sum.inr j))}) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [tendsto_pi_nhds]
      intro s
      cases s with
      | inl i => simp
      | inr j => exact Filter.tendsto_id.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨hx, fun _ ↦ le_of_lt ht⟩
  exact (hcont _ hmem).tendsto.comp hpath

/-- Product-domain form of `IsAdmissibleFunOver.restrict_left_of_continuousOn`: if
`f : (σ → ℝ) × (τ → ℝ) → ℝ` is continuous on `ℝ_{>0}^σ × ℝ_{\ge 0}^τ` and `R`-admissible on
`ℝ_{>0}^σ × ℝ_{>0}^τ`, then `x ↦ f (x, 0)` is `R`-admissible on `ℝ_{>0}^σ`. -/
theorem IsAdmissibleFunOver.restrict_zero_of_continuousOn_prod {f : (σ → ℝ) × (τ → ℝ) → ℝ}
    (hcont : ContinuousOn f {z : (σ → ℝ) × (τ → ℝ) | (∀ i, 0 < z.1 i) ∧ (∀ j, 0 ≤ z.2 j)})
    (hf : IsAdmissibleFunOver R (fun z : σ ⊕ τ → ℝ ↦ f (z ∘ Sum.inl, z ∘ Sum.inr))) :
    IsAdmissibleFunOver R (fun x : σ → ℝ ↦ f (x, 0)) := by
  have hmap : Continuous fun z : σ ⊕ τ → ℝ ↦ (z ∘ Sum.inl, z ∘ Sum.inr) :=
    Continuous.prodMk (continuous_pi fun i ↦ continuous_apply (Sum.inl i))
      (continuous_pi fun j ↦ continuous_apply (Sum.inr j))
  have hres := hf.restrict_left_of_continuousOn (hcont.comp hmap.continuousOn fun _ hz ↦ hz)
  exact hres.congr fun _ _ ↦ rfl

/-- Under the boundary-restriction hypotheses, the boundary function `x ↦ f (Sum.elim x 0)` is
either identically zero or strictly positive everywhere on `{x | ∀ i, 0 < x i}`. -/
theorem IsAdmissibleFunOver.boundary_eq_zero_or_forall_pos {f : (σ ⊕ τ → ℝ) → ℝ}
    (hcont : ContinuousOn f {z : σ ⊕ τ → ℝ | (∀ i, 0 < z (Sum.inl i)) ∧ (∀ j, 0 ≤ z (Sum.inr j))})
    (hf : IsAdmissibleFunOver R f) :
    (∀ x : σ → ℝ, (∀ i, 0 < x i) → f (Sum.elim x 0) = 0) ∨
      (∀ x : σ → ℝ, (∀ i, 0 < x i) → 0 < f (Sum.elim x 0)) :=
  (hf.restrict_left_of_continuousOn hcont).eq_zero_or_forall_pos

end RealBoundary

/-! ### 6. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness: `(x₀ + x₁) / (1 + x₀ x₁)` on `Fin 2 → ℝ` is `ℕ`-admissible, hence
`ℝ`-admissible, and strictly positive on the positive quadrant. -/
theorem isAdmissibleFunOver_nat_example_fin_two :
    IsAdmissibleFunOver ℕ (fun x : Fin 2 → ℝ ↦ (x 0 + x 1) / (1 + x 0 * x 1)) ∧
      IsAdmissibleFun (fun x : Fin 2 → ℝ ↦ (x 0 + x 1) / (1 + x 0 * x 1)) ∧
      (∀ x : Fin 2 → ℝ, (∀ i, 0 < x i) → 0 < (x 0 + x 1) / (1 + x 0 * x 1)) := by
  have hnat : IsAdmissibleFunOver ℕ (fun x : Fin 2 → ℝ ↦ (x 0 + x 1) / (1 + x 0 * x 1)) := by
    refine ((isAdmissibleFunOver_coord (R := ℕ) (0 : Fin 2)).add
      (isAdmissibleFunOver_coord (R := ℕ) (1 : Fin 2))).div
      ((isAdmissibleFunOver_one (R := ℕ)).add
        ((isAdmissibleFunOver_coord (R := ℕ) (0 : Fin 2)).mul
          (isAdmissibleFunOver_coord (R := ℕ) (1 : Fin 2)))) ?_
    exact ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by norm_num⟩
  exact ⟨hnat, hnat.toIsAdmissibleFun,
    hnat.forall_pos_of_exists_ne_zero ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by norm_num⟩⟩

/-- Negative witness for `IsNonnegCoeff`: `X 0 - X 1 : MvPolynomial (Fin 2) ℝ` has negative
coefficient `-1` at `Finsupp.single 1 1`. -/
theorem not_isNonnegCoeff_X_zero_sub_X_one :
    ¬ (X (0 : Fin 2) - X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsNonnegCoeff := by
  intro h
  have h1 := h (Finsupp.single (1 : Fin 2) 1)
  have hne : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro heq
    have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
    simp at this
  have hval : (X (0 : Fin 2) - X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).coeff
      (Finsupp.single (1 : Fin 2) 1) = -1 := by
    simp [X, coeff_monomial, hne.symm]
  linarith

/-- Negative witness for `IsAdmissibleFun`: `x ↦ x 0 - x 1` on `Fin 2 → ℝ` is not admissible
(witnessed by `x = ![1, 2]` in the positive quadrant where `x 0 - x 1 = -1 < 0`). -/
theorem not_isAdmissibleFun_sub_fin_two :
    ¬ IsAdmissibleFun (fun x : Fin 2 → ℝ ↦ x 0 - x 1) := by
  intro h
  have hpos : ∀ i : Fin 2, 0 < (![(1 : ℝ), 2] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hnonneg : (0 : ℝ) ≤ (![(1 : ℝ), 2] : Fin 2 → ℝ) 0 - (![(1 : ℝ), 2] : Fin 2 → ℝ) 1 :=
    IsAdmissibleFunOver.nonneg h hpos
  norm_num at hnonneg

/-- Boundary-cancellation witness on `Fin 2 ⊕ Fin 2 → ℝ`: the function equal to
`(y₀ x₀ + y₀ y₁) / (y₀ (x₀ + x₁) + y₀ y₁)` when `y₀ ≠ 0` and `x₀ / (x₀ + x₁)` when `y₀ = 0`
vanishes to order `1` in both numerator and denominator along `y = 0`, yet its boundary restriction
`x ↦ x₀ / (x₀ + x₁)` is `ℕ`-admissible by `IsAdmissibleFunOver.restrict_left_of_tendsto_diag`. -/
theorem isAdmissibleFunOver_boundary_cancellation_witness :
    let f : (Fin 2 ⊕ Fin 2 → ℝ) → ℝ := fun z ↦
      if z (Sum.inr 0) = 0 then z (Sum.inl 0) / (z (Sum.inl 0) + z (Sum.inl 1))
      else (z (Sum.inr 0) * z (Sum.inl 0) + z (Sum.inr 0) * z (Sum.inr 1)) /
        (z (Sum.inr 0) * (z (Sum.inl 0) + z (Sum.inl 1)) + z (Sum.inr 0) * z (Sum.inr 1))
    IsAdmissibleFunOver ℕ f ∧ IsAdmissibleFunOver ℕ (fun x : Fin 2 → ℝ ↦ f (Sum.elim x 0)) := by
  intro f
  have hf_adm : IsAdmissibleFunOver ℕ f := by
    have hnum : IsAdmissibleFunOver ℕ (fun z : Fin 2 ⊕ Fin 2 → ℝ ↦
        z (Sum.inr 0) * z (Sum.inl 0) + z (Sum.inr 0) * z (Sum.inr 1)) :=
      ((isAdmissibleFunOver_coord (Sum.inr 0)).mul (isAdmissibleFunOver_coord (Sum.inl 0))).add
        ((isAdmissibleFunOver_coord (Sum.inr 0)).mul (isAdmissibleFunOver_coord (Sum.inr 1)))
    have hden : IsAdmissibleFunOver ℕ (fun z : Fin 2 ⊕ Fin 2 → ℝ ↦
        z (Sum.inr 0) * (z (Sum.inl 0) + z (Sum.inl 1)) + z (Sum.inr 0) * z (Sum.inr 1)) :=
      ((isAdmissibleFunOver_coord (Sum.inr 0)).mul
        ((isAdmissibleFunOver_coord (Sum.inl 0)).add (isAdmissibleFunOver_coord (Sum.inl 1)))).add
        ((isAdmissibleFunOver_coord (Sum.inr 0)).mul (isAdmissibleFunOver_coord (Sum.inr 1)))
    refine (hnum.div hden ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by norm_num⟩).congr fun z hz ↦ ?_
    simp [f, (hz (Sum.inr 0)).ne']
  refine ⟨hf_adm, hf_adm.restrict_left_of_tendsto_diag fun x hx ↦ ?_⟩
  have hden0 : x 0 + x 1 ≠ 0 := (add_pos (hx 0) (hx 1)).ne'
  rw [show f (Sum.elim x 0) = x 0 / (x 0 + x 1) by simp [f]]
  have hlim : Filter.Tendsto (fun t : ℝ ↦ (x 0 + t) / (x 0 + x 1 + t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (x 0 / (x 0 + x 1))) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (x 0 + t) / (x 0 + x 1 + t)) 0 :=
      (continuousAt_const.add continuousAt_id).div
        (continuousAt_const.add continuousAt_id) (by simpa using hden0)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht.ne'
  rw [show f (Sum.elim x fun _ ↦ t) = (t * x 0 + t * t) / (t * (x 0 + x 1) + t * t) by
    simp [f, ht0]]
  field_simp [ht0]

/-- Sharpness witness for continuity in boundary restriction: on `Fin 2 ⊕ Fin 2 → ℝ`, the function
equal to `x₀` when `y₀ ≠ 0` and `-1` when `y₀ = 0` is `ℕ`-admissible on the positive orthant
`{z | ∀ k, 0 < z k}`, yet its boundary restriction `x ↦ -1` is not admissible. -/
theorem not_isAdmissibleFun_discontinuous_boundary_witness :
    let g : (Fin 2 ⊕ Fin 2 → ℝ) → ℝ := fun z ↦
      if z (Sum.inr 0) = 0 then -1 else z (Sum.inl 0)
    IsAdmissibleFunOver ℕ g ∧ ¬ IsAdmissibleFun (fun x : Fin 2 → ℝ ↦ g (Sum.elim x 0)) := by
  intro g
  refine ⟨(isAdmissibleFunOver_coord (R := ℕ) (Sum.inl 0)).congr fun z hz ↦ by
      simp [g, (hz (Sum.inr 0)).ne'], fun hadm ↦ ?_⟩
  have hnonneg : (0 : ℝ) ≤ g (Sum.elim (fun _ : Fin 2 ↦ (1 : ℝ)) 0) :=
    IsAdmissibleFunOver.nonneg hadm (fun _ ↦ zero_lt_one)
  simp [g] at hnonneg
  norm_num at hnonneg

end Witnesses

end MvPolynomial
