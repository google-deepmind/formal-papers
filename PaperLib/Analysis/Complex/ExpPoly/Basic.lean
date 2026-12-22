module

public import PaperLib.Analysis.MeromorphicDifference.GrowthOrder

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Liouville

/-!
# Complex Exponential Polynomials: Algebraic Closure, Primitives, and Growth

This module develops the basic theory of complex exponential polynomials on `ℂ`. A function
`f : ℂ → ℂ` belongs to the class `Complex.IsExpPolyOfOrderLe q` if it admits a finite
representation `f z = ∑ i : Fin n, (P i).eval z * Complex.exp ((Q i).eval z)` with polynomial
coefficients `P i : ℂ[X]` and polynomial exponents `Q i : ℂ[X]` of degree at most `q`. It is a
complex exponential polynomial (`Complex.IsExpPoly f`) if it lies in `IsExpPolyOfOrderLe q` for
some `q : ℕ`.

We establish entirety, meromorphicity, stability under the `ℂ`-algebra operations, affine
substitutions `z ↦ a * z + b`, differentiation, and iterated derivatives (packaging
`Complex.expPolySubalgebra q` as a `Subalgebra ℂ (ℂ → ℂ)`), identify the order-`0` class with
polynomial evaluation functions, construct explicit order-`1` primitives via
`Complex.expMonomialPrimitive`, prove the maximum-modulus and Nevanlinna growth upper bounds
`TauCeti.OrderLE f q` and `ValueDistribution.nevanlinnaOrder f ≤ q`, deduce the zero-free
exponential-of-polynomial factorization, and record positive and negative order witnesses.

## Main declarations

* `Complex.IsExpPolyOfOrderLe`, `Complex.isExpPolyOfOrderLe_def`, `Complex.IsExpPoly`,
  `Complex.isExpPoly_def`, `Complex.isExpPolyOfOrderLe_iff_exists_finset`: core definitions and
  finset normal-form characterization.
* `Complex.IsExpPolyOfOrderLe.differentiable`, `Complex.IsExpPolyOfOrderLe.analyticOnNhd`,
  `Complex.IsExpPolyOfOrderLe.meromorphic`, `Complex.expPolySubalgebra`,
  `Complex.mem_expPolySubalgebra`, `Complex.mem_expPolySubalgebra_iff`,
  `Complex.deriv_mem_expPolySubalgebra`, `Complex.isExpPolyOfOrderLe_zero_iff_exists_polynomial`:
  entirety, differential subalgebra structure, and order-`0` polynomial characterization.
* `Complex.expMonomialPrimitive`, `Complex.expMonomialPrimitive_def`,
  `Complex.hasDerivAt_expMonomialPrimitive`, `Complex.isExpPolyOfOrderLe_expMonomialPrimitive`,
  `Complex.exists_primitive_polynomial_eval`, `Complex.exists_primitive_isExpPolyOfOrderLe_one`:
  explicit primitives for `z ^ n * Complex.exp (w * z)` (`w ≠ 0`) and closure of order-`1`
  exponential polynomials under integration.
* `Complex.IsExpPolyOfOrderLe.orderLE`, `Complex.IsExpPolyOfOrderLe.hasOrderLE`,
  `Complex.IsExpPolyOfOrderLe.isFiniteNevanlinnaOrder`,
  `Complex.IsExpPolyOfOrderLe.nevanlinnaOrder_le`,
  `Complex.IsExpPolyOfOrderLe.exists_eq_cexp_polynomial_of_ne_zero`: growth order bounds and
  zero-free factorization `f z = Complex.exp (Q.eval z)` with `Q.natDegree ≤ q`.
* `Complex.isExpPolyOfOrderLe_cexp_pow`, `Complex.not_isExpPolyOfOrderLe_cexp_pow`,
  `Complex.not_isExpPoly_cexp_comp_cexp`: positive and negative growth witnesses.

## References

* Janne Heittokangas, Katsuya Ishizaki, Kazuya Tohge, Zhi-Tao Wen, *Dual exponential polynomials
  and a problem of Ozawa*, arXiv:2101.12473 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Asymptotics Bornology Filter Function Polynomial Set
open scoped NNReal ENNReal

namespace Complex

/-! ### Core Definitions -/

/-- A function `f : ℂ → ℂ` is a complex exponential polynomial of order at most `q : ℕ` if it
equals a finite sum `∑ i : Fin n, (P i).eval z * Complex.exp ((Q i).eval z)` where each exponent
polynomial `Q i : ℂ[X]` has `natDegree ≤ q`. -/
def IsExpPolyOfOrderLe (q : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ n : ℕ, ∃ P Q : Fin n → ℂ[X], (∀ i, (Q i).natDegree ≤ q) ∧
    ∀ z, f z = ∑ i, (P i).eval z * Complex.exp ((Q i).eval z)

/-- Explicit existential characterization of `Complex.IsExpPolyOfOrderLe`. -/
theorem isExpPolyOfOrderLe_def (q : ℕ) (f : ℂ → ℂ) :
    IsExpPolyOfOrderLe q f ↔
      ∃ n : ℕ, ∃ P Q : Fin n → ℂ[X], (∀ i, (Q i).natDegree ≤ q) ∧
        ∀ z, f z = ∑ i, (P i).eval z * Complex.exp ((Q i).eval z) :=
  Iff.rfl

/-- A function `f : ℂ → ℂ` is a complex exponential polynomial if it has exponential polynomial
order at most `q` for some `q : ℕ`. -/
def IsExpPoly (f : ℂ → ℂ) : Prop :=
  ∃ q : ℕ, IsExpPolyOfOrderLe q f

/-- Explicit existential characterization of `Complex.IsExpPoly`. -/
theorem isExpPoly_def (f : ℂ → ℂ) :
    IsExpPoly f ↔ ∃ q : ℕ, IsExpPolyOfOrderLe q f :=
  Iff.rfl

/-- Every exponential polynomial of order at most `q` is a complex exponential polynomial. -/
theorem IsExpPolyOfOrderLe.isExpPoly {q : ℕ} {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) :
    IsExpPoly f :=
  ⟨q, hf⟩

/-- `Complex.IsExpPolyOfOrderLe` is invariant under pointwise equality of functions on `ℂ`. -/
theorem IsExpPolyOfOrderLe.congr {q : ℕ} {f g : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f)
    (h : ∀ z, f z = g z) : IsExpPolyOfOrderLe q g := by
  obtain rfl : f = g := funext h
  exact hf

/-- `Complex.IsExpPoly` is invariant under pointwise equality of functions on `ℂ`. -/
theorem IsExpPoly.congr {f g : ℂ → ℂ} (hf : IsExpPoly f) (h : ∀ z, f z = g z) :
    IsExpPoly g :=
  let ⟨q, hq⟩ := hf
  ⟨q, hq.congr h⟩

/-- `Complex.IsExpPolyOfOrderLe` is monotone in the order bound `q`. -/
theorem IsExpPolyOfOrderLe.mono {q₁ q₂ : ℕ} {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q₁ f)
    (hq : q₁ ≤ q₂) : IsExpPolyOfOrderLe q₂ f := by
  rcases hf with ⟨n, P, Q, hdeg, heq⟩
  exact ⟨n, P, Q, fun i ↦ (hdeg i).trans hq, heq⟩

/-- A function `f : ℂ → ℂ` satisfies `IsExpPolyOfOrderLe q f` if and only if it is a finite sum
over a `Finset ℂ[X]` of distinct exponent polynomials of degree at most `q` weighted by polynomial
multipliers. -/
theorem isExpPolyOfOrderLe_iff_exists_finset {q : ℕ} {f : ℂ → ℂ} :
    IsExpPolyOfOrderLe q f ↔
      ∃ s : Finset ℂ[X], ∃ P : ℂ[X] → ℂ[X], (∀ Q ∈ s, Q.natDegree ≤ q) ∧
        ∀ z, f z = ∑ Q ∈ s, (P Q).eval z * Complex.exp (Q.eval z) := by
  classical
  constructor
  · rintro ⟨n, P, Q, hdeg, heq⟩
    refine ⟨Finset.univ.image Q, fun R ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ Q i = R), P i,
      fun R hR ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hR
      exact hdeg i
    · rw [heq z]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ.image Q) (g := Q)
        (fun i _ ↦ Finset.mem_image_of_mem Q (Finset.mem_univ i))
        (fun i ↦ (P i).eval z * Complex.exp ((Q i).eval z))
      rw [← hfib]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
  · rintro ⟨s, P, hdeg, heq⟩
    let e := s.equivFin
    refine ⟨s.card, fun i ↦ P (e.symm i).val, fun i ↦ (e.symm i).val,
      fun i ↦ hdeg _ (e.symm i).property, fun z ↦ ?_⟩
    rw [heq z, ← Finset.sum_coe_sort s (fun Q ↦ (P Q).eval z * Complex.exp (Q.eval z))]
    exact (Equiv.sum_comp e.symm (fun Q : s ↦ (P Q.val).eval z * Complex.exp (Q.val.eval z))).symm

/-! ### Analyticity and Algebraic/Differential Closure -/

/-- Every exponential polynomial of order at most `q` is entire (`Differentiable ℂ f`). -/
theorem IsExpPolyOfOrderLe.differentiable {q : ℕ} {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) :
    Differentiable ℂ f := by
  rcases hf with ⟨n, P, Q, -, heq⟩
  rw [funext heq]
  exact Differentiable.fun_sum fun i _ ↦ (P i).differentiable.mul (Q i).differentiable.cexp

/-- Every exponential polynomial of order at most `q` is analytic everywhere on `ℂ`. -/
theorem IsExpPolyOfOrderLe.analyticOnNhd {q : ℕ} {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) :
    AnalyticOnNhd ℂ f Set.univ :=
  hf.differentiable.differentiableOn.analyticOnNhd isOpen_univ

/-- Every exponential polynomial of order at most `q` is meromorphic on `ℂ`. -/
theorem IsExpPolyOfOrderLe.meromorphic {q : ℕ} {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) :
    Meromorphic f :=
  fun z ↦ (hf.analyticOnNhd z trivial).meromorphicAt

/-- Every complex exponential polynomial is entire (`Differentiable ℂ f`). -/
theorem IsExpPoly.differentiable {f : ℂ → ℂ} (hf : IsExpPoly f) : Differentiable ℂ f :=
  let ⟨_, hq⟩ := hf
  hq.differentiable

/-- Every complex exponential polynomial is analytic everywhere on `ℂ`. -/
theorem IsExpPoly.analyticOnNhd {f : ℂ → ℂ} (hf : IsExpPoly f) :
    AnalyticOnNhd ℂ f Set.univ :=
  hf.differentiable.differentiableOn.analyticOnNhd isOpen_univ

/-- Every complex exponential polynomial is meromorphic on `ℂ`. -/
theorem IsExpPoly.meromorphic {f : ℂ → ℂ} (hf : IsExpPoly f) : Meromorphic f :=
  fun z ↦ (hf.analyticOnNhd z trivial).meromorphicAt

/-- Every constant function on `ℂ` is an exponential polynomial of every order `q : ℕ`. -/
theorem isExpPolyOfOrderLe_const (q : ℕ) (c : ℂ) : IsExpPolyOfOrderLe q (fun _ ↦ c) :=
  ⟨1, fun _ ↦ Polynomial.C c, fun _ ↦ 0, fun _ ↦ by simp, fun z ↦ by simp⟩

/-- The zero function on `ℂ` is an exponential polynomial of every order `q : ℕ`. -/
theorem isExpPolyOfOrderLe_zero_fun (q : ℕ) : IsExpPolyOfOrderLe q (0 : ℂ → ℂ) :=
  isExpPolyOfOrderLe_const q 0

/-- The constant function `1` on `ℂ` is an exponential polynomial of every order `q : ℕ`. -/
theorem isExpPolyOfOrderLe_one_fun (q : ℕ) : IsExpPolyOfOrderLe q (1 : ℂ → ℂ) :=
  isExpPolyOfOrderLe_const q 1

/-- Every polynomial evaluation function `P.eval` is an exponential polynomial of every order
`q : ℕ`. -/
theorem isExpPolyOfOrderLe_polynomial_eval (q : ℕ) (P : ℂ[X]) :
    IsExpPolyOfOrderLe q P.eval :=
  ⟨1, fun _ ↦ P, fun _ ↦ 0, fun _ ↦ by simp, fun z ↦ by simp⟩

/-- The exponential `fun z ↦ Complex.exp (Q.eval z)` of any polynomial `Q : ℂ[X]` with
`Q.natDegree ≤ q` belongs to `IsExpPolyOfOrderLe q`. -/
theorem isExpPolyOfOrderLe_cexp_eval {q : ℕ} {Q : ℂ[X]} (hQ : Q.natDegree ≤ q) :
    IsExpPolyOfOrderLe q (fun z ↦ Complex.exp (Q.eval z)) :=
  ⟨1, fun _ ↦ 1, fun _ ↦ Q, fun _ ↦ hQ, fun z ↦ by simp⟩

/-- For `n ≤ q`, the function `fun z ↦ Complex.exp (a * z ^ n)` is an exponential polynomial of
order at most `q`. -/
theorem isExpPolyOfOrderLe_cexp_mul_pow {q n : ℕ} (a : ℂ) (hn : n ≤ q) :
    IsExpPolyOfOrderLe q (fun z ↦ Complex.exp (a * z ^ n)) := by
  refine (isExpPolyOfOrderLe_cexp_eval (Q := Polynomial.C a * Polynomial.X ^ n) ?_).congr
    fun z ↦ by simp
  exact (Polynomial.natDegree_mul_le.trans
    (add_le_add (Polynomial.natDegree_C a).le (Polynomial.natDegree_X_pow_le (R := ℂ) n))).trans
    (by simpa using hn)

/-- Sum closure of `Complex.IsExpPolyOfOrderLe`. -/
theorem IsExpPolyOfOrderLe.add {q : ℕ} {f g : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f)
    (hg : IsExpPolyOfOrderLe q g) : IsExpPolyOfOrderLe q (fun z ↦ f z + g z) := by
  rcases hf with ⟨n, P₁, Q₁, h₁, hf_eq⟩
  rcases hg with ⟨m, P₂, Q₂, h₂, hg_eq⟩
  refine ⟨n + m, Sum.elim P₁ P₂ ∘ finSumFinEquiv.symm,
    Sum.elim Q₁ Q₂ ∘ finSumFinEquiv.symm, fun i ↦ ?_, fun z ↦ ?_⟩
  · cases h : finSumFinEquiv.symm i with
    | inl j => simpa [h] using h₁ j
    | inr k => simpa [h] using h₂ k
  · dsimp only [Function.comp_apply]
    rw [hf_eq z, hg_eq z,
      Equiv.sum_comp finSumFinEquiv.symm (fun p : Fin n ⊕ Fin m ↦
        (Sum.elim P₁ P₂ p).eval z * Complex.exp ((Sum.elim Q₁ Q₂ p).eval z)),
      Fintype.sum_sum_type]
    rfl

/-- Negation closure of `Complex.IsExpPolyOfOrderLe`. -/
theorem IsExpPolyOfOrderLe.neg {q : ℕ} {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) :
    IsExpPolyOfOrderLe q (fun z ↦ -f z) := by
  rcases hf with ⟨n, P, Q, hdeg, heq⟩
  refine ⟨n, fun i ↦ -P i, Q, hdeg, fun z ↦ ?_⟩
  simp [heq z, Finset.sum_neg_distrib]

/-- Difference closure of `Complex.IsExpPolyOfOrderLe`. -/
theorem IsExpPolyOfOrderLe.sub {q : ℕ} {f g : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f)
    (hg : IsExpPolyOfOrderLe q g) : IsExpPolyOfOrderLe q (fun z ↦ f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar-multiple closure of `Complex.IsExpPolyOfOrderLe`. -/
theorem IsExpPolyOfOrderLe.const_mul {q : ℕ} {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f)
    (c : ℂ) : IsExpPolyOfOrderLe q (fun z ↦ c * f z) := by
  rcases hf with ⟨n, P, Q, hdeg, heq⟩
  refine ⟨n, fun i ↦ Polynomial.C c * P i, Q, hdeg, fun z ↦ ?_⟩
  simp [heq z, Finset.mul_sum, mul_assoc]

/-- Product closure of `Complex.IsExpPolyOfOrderLe`. -/
theorem IsExpPolyOfOrderLe.mul {q : ℕ} {f g : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f)
    (hg : IsExpPolyOfOrderLe q g) : IsExpPolyOfOrderLe q (fun z ↦ f z * g z) := by
  rcases hf with ⟨n, P₁, Q₁, h₁, hf_eq⟩
  rcases hg with ⟨m, P₂, Q₂, h₂, hg_eq⟩
  let P : Fin n × Fin m → ℂ[X] := fun p ↦ P₁ p.1 * P₂ p.2
  let Q : Fin n × Fin m → ℂ[X] := fun p ↦ Q₁ p.1 + Q₂ p.2
  refine ⟨n * m, P ∘ finProdFinEquiv.symm, Q ∘ finProdFinEquiv.symm, fun i ↦ ?_, fun z ↦ ?_⟩
  · simpa [Q] using (Polynomial.natDegree_add_le _ _).trans (max_le (h₁ _) (h₂ _))
  · dsimp only [Function.comp_apply]
    rw [hf_eq z, hg_eq z, Finset.sum_mul_sum,
      Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin n × Fin m ↦
        (P p).eval z * Complex.exp ((Q p).eval z)),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_add, Complex.exp_add]
    ring

/-- Natural-power closure of `Complex.IsExpPolyOfOrderLe`. -/
theorem IsExpPolyOfOrderLe.pow {q : ℕ} {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) (k : ℕ) :
    IsExpPolyOfOrderLe q (fun z ↦ f z ^ k) := by
  induction k with
  | zero => simpa using isExpPolyOfOrderLe_const q 1
  | succ k ih => simpa [pow_succ] using ih.mul hf

/-- Finite-sum closure of `Complex.IsExpPolyOfOrderLe`. -/
theorem IsExpPolyOfOrderLe.sum {q : ℕ} {ι : Type*} {s : Finset ι} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, IsExpPolyOfOrderLe q (F i)) :
    IsExpPolyOfOrderLe q (fun z ↦ ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isExpPolyOfOrderLe_const q 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Finite-product closure of `Complex.IsExpPolyOfOrderLe`. -/
theorem IsExpPolyOfOrderLe.prod {q : ℕ} {ι : Type*} {s : Finset ι} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, IsExpPolyOfOrderLe q (F i)) :
    IsExpPolyOfOrderLe q (fun z ↦ ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isExpPolyOfOrderLe_const q 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Closure of `Complex.IsExpPolyOfOrderLe` under affine substitution `z ↦ a * z + b`. -/
theorem IsExpPolyOfOrderLe.comp_affine {q : ℕ} {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f)
    (a b : ℂ) : IsExpPolyOfOrderLe q (fun z ↦ f (a * z + b)) := by
  rcases hf with ⟨n, P, Q, hdeg, heq⟩
  let L : ℂ[X] := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hL_deg : L.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact Polynomial.natDegree_mul_le.trans (by simp)
  refine ⟨n, fun i ↦ (P i).comp L, fun i ↦ (Q i).comp L, fun i ↦ ?_, fun z ↦ ?_⟩
  · calc ((Q i).comp L).natDegree
        ≤ (Q i).natDegree * L.natDegree := Polynomial.natDegree_comp_le
      _ ≤ q * 1 := Nat.mul_le_mul (hdeg i) hL_deg
      _ = q := mul_one q
  · dsimp only
    rw [heq (a * z + b)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [L, Polynomial.eval_comp]

/-- Closure of `Complex.IsExpPolyOfOrderLe` under complex differentiation. -/
theorem IsExpPolyOfOrderLe.deriv {q : ℕ} {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) :
    IsExpPolyOfOrderLe q (deriv f) := by
  rcases hf with ⟨n, P, Q, hdeg, heq⟩
  refine ⟨n, fun i ↦ (P i).derivative + P i * (Q i).derivative, Q, hdeg, fun z ↦ ?_⟩
  have hterm : ∀ i : Fin n, HasDerivAt
      (fun w ↦ (P i).eval w * Complex.exp ((Q i).eval w))
      (((P i).derivative + P i * (Q i).derivative).eval z * Complex.exp ((Q i).eval z)) z := by
    intro i
    have hP := (P i).hasDerivAt z
    have hQ := ((Q i).hasDerivAt z).cexp
    convert hP.mul hQ using 1
    simp only [Polynomial.eval_add, Polynomial.eval_mul]
    ring
  have hsum : HasDerivAt (fun w ↦ ∑ i : Fin n, (P i).eval w * Complex.exp ((Q i).eval w))
      (∑ i : Fin n, ((P i).derivative + P i * (Q i).derivative).eval z *
        Complex.exp ((Q i).eval z)) z :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  have hf_eq : f = fun w ↦ ∑ i : Fin n, (P i).eval w * Complex.exp ((Q i).eval w) :=
    funext heq
  rw [hf_eq, hsum.deriv]

/-- Closure of `Complex.IsExpPolyOfOrderLe` under arbitrary iterated differentiation. -/
theorem IsExpPolyOfOrderLe.iteratedDeriv {q : ℕ} {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f)
    (k : ℕ) : IsExpPolyOfOrderLe q (iteratedDeriv k f) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

/-- The `ℂ`-subalgebra of `ℂ → ℂ` consisting of all complex exponential polynomials of order at
most `q`. -/
def expPolySubalgebra (q : ℕ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | IsExpPolyOfOrderLe q f}
  mul_mem' hf hg := hf.mul hg
  one_mem' := isExpPolyOfOrderLe_one_fun q
  add_mem' hf hg := hf.add hg
  zero_mem' := isExpPolyOfOrderLe_zero_fun q
  algebraMap_mem' c := isExpPolyOfOrderLe_const q c

/-- Carrier characterization of `Complex.expPolySubalgebra`. -/
theorem expPolySubalgebra_def (q : ℕ) :
    (expPolySubalgebra q : Set (ℂ → ℂ)) = {f | IsExpPolyOfOrderLe q f} :=
  rfl

/-- Membership characterization for `Complex.expPolySubalgebra`. -/
theorem mem_expPolySubalgebra {q : ℕ} {f : ℂ → ℂ} :
    f ∈ expPolySubalgebra q ↔ IsExpPolyOfOrderLe q f :=
  Iff.rfl

/-- Simplifier characterization of membership in `Complex.expPolySubalgebra`. -/
@[simp, grind =]
theorem mem_expPolySubalgebra_iff {q : ℕ} {f : ℂ → ℂ} :
    f ∈ expPolySubalgebra q ↔ IsExpPolyOfOrderLe q f :=
  Iff.rfl

/-- `Complex.expPolySubalgebra q` is closed under complex differentiation. -/
theorem deriv_mem_expPolySubalgebra {q : ℕ} {f : ℂ → ℂ} (hf : f ∈ expPolySubalgebra q) :
    deriv f ∈ expPolySubalgebra q :=
  (mem_expPolySubalgebra_iff.mp hf).deriv

/-- Order-`0` exponential polynomials coincide with complex polynomial evaluation functions. -/
theorem isExpPolyOfOrderLe_zero_iff_exists_polynomial {f : ℂ → ℂ} :
    IsExpPolyOfOrderLe 0 f ↔ ∃ P : ℂ[X], f = P.eval := by
  refine ⟨?_, fun ⟨P, hP⟩ ↦ hP ▸ isExpPolyOfOrderLe_polynomial_eval 0 P⟩
  rintro ⟨n, P, Q, hdeg, heq⟩
  refine ⟨∑ i : Fin n, Polynomial.C (Complex.exp ((Q i).coeff 0)) * P i, funext fun z ↦ ?_⟩
  rw [heq z, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hQ0 : Q i = Polynomial.C ((Q i).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (hdeg i))
  conv_lhs => rw [hQ0]
  simp [mul_comm]

/-- The zero function is a complex exponential polynomial. -/
theorem IsExpPoly.zero : IsExpPoly (0 : ℂ → ℂ) :=
  (isExpPolyOfOrderLe_zero_fun 0).isExpPoly

/-- The constant function `1` is a complex exponential polynomial. -/
theorem IsExpPoly.one : IsExpPoly (1 : ℂ → ℂ) :=
  (isExpPolyOfOrderLe_one_fun 0).isExpPoly

/-- Every constant function on `ℂ` is a complex exponential polynomial. -/
theorem IsExpPoly.const (c : ℂ) : IsExpPoly (fun _ ↦ c) :=
  (isExpPolyOfOrderLe_const 0 c).isExpPoly

/-- Every polynomial evaluation function `P.eval` is a complex exponential polynomial. -/
theorem IsExpPoly.polynomial_eval (P : ℂ[X]) : IsExpPoly P.eval :=
  (isExpPolyOfOrderLe_polynomial_eval 0 P).isExpPoly

/-- Every exponential of a polynomial `fun z ↦ Complex.exp (Q.eval z)` is a complex exponential
polynomial. -/
theorem IsExpPoly.cexp_eval (Q : ℂ[X]) : IsExpPoly (fun z ↦ Complex.exp (Q.eval z)) :=
  (isExpPolyOfOrderLe_cexp_eval le_rfl).isExpPoly

/-- Sum closure of `Complex.IsExpPoly`. -/
theorem IsExpPoly.add {f g : ℂ → ℂ} (hf : IsExpPoly f) (hg : IsExpPoly g) :
    IsExpPoly (fun z ↦ f z + g z) :=
  let ⟨q₁, h₁⟩ := hf
  let ⟨q₂, h₂⟩ := hg
  ⟨max q₁ q₂, (h₁.mono (le_max_left _ _)).add (h₂.mono (le_max_right _ _))⟩

/-- Negation closure of `Complex.IsExpPoly`. -/
theorem IsExpPoly.neg {f : ℂ → ℂ} (hf : IsExpPoly f) : IsExpPoly (fun z ↦ -f z) :=
  let ⟨q, hq⟩ := hf
  ⟨q, hq.neg⟩

/-- Difference closure of `Complex.IsExpPoly`. -/
theorem IsExpPoly.sub {f g : ℂ → ℂ} (hf : IsExpPoly f) (hg : IsExpPoly g) :
    IsExpPoly (fun z ↦ f z - g z) :=
  let ⟨q₁, h₁⟩ := hf
  let ⟨q₂, h₂⟩ := hg
  ⟨max q₁ q₂, (h₁.mono (le_max_left _ _)).sub (h₂.mono (le_max_right _ _))⟩

/-- Scalar-multiple closure of `Complex.IsExpPoly`. -/
theorem IsExpPoly.const_mul {f : ℂ → ℂ} (hf : IsExpPoly f) (c : ℂ) :
    IsExpPoly (fun z ↦ c * f z) :=
  let ⟨q, hq⟩ := hf
  ⟨q, hq.const_mul c⟩

/-- Product closure of `Complex.IsExpPoly`. -/
theorem IsExpPoly.mul {f g : ℂ → ℂ} (hf : IsExpPoly f) (hg : IsExpPoly g) :
    IsExpPoly (fun z ↦ f z * g z) :=
  let ⟨q₁, h₁⟩ := hf
  let ⟨q₂, h₂⟩ := hg
  ⟨max q₁ q₂, (h₁.mono (le_max_left _ _)).mul (h₂.mono (le_max_right _ _))⟩

/-- Natural-power closure of `Complex.IsExpPoly`. -/
theorem IsExpPoly.pow {f : ℂ → ℂ} (hf : IsExpPoly f) (k : ℕ) :
    IsExpPoly (fun z ↦ f z ^ k) :=
  let ⟨q, hq⟩ := hf
  ⟨q, hq.pow k⟩

/-- Finite-sum closure of `Complex.IsExpPoly`. -/
theorem IsExpPoly.sum {ι : Type*} {s : Finset ι} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, IsExpPoly (F i)) : IsExpPoly (fun z ↦ ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsExpPoly.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Finite-product closure of `Complex.IsExpPoly`. -/
theorem IsExpPoly.prod {ι : Type*} {s : Finset ι} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, IsExpPoly (F i)) : IsExpPoly (fun z ↦ ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsExpPoly.const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Closure of `Complex.IsExpPoly` under affine substitution `z ↦ a * z + b`. -/
theorem IsExpPoly.comp_affine {f : ℂ → ℂ} (hf : IsExpPoly f) (a b : ℂ) :
    IsExpPoly (fun z ↦ f (a * z + b)) :=
  let ⟨q, hq⟩ := hf
  ⟨q, hq.comp_affine a b⟩

/-- Closure of `Complex.IsExpPoly` under complex differentiation. -/
theorem IsExpPoly.deriv {f : ℂ → ℂ} (hf : IsExpPoly f) : IsExpPoly (deriv f) :=
  let ⟨q, hq⟩ := hf
  ⟨q, hq.deriv⟩

/-- Closure of `Complex.IsExpPoly` under arbitrary iterated differentiation. -/
theorem IsExpPoly.iteratedDeriv {f : ℂ → ℂ} (hf : IsExpPoly f) (k : ℕ) :
    IsExpPoly (iteratedDeriv k f) :=
  let ⟨q, hq⟩ := hf
  ⟨q, hq.iteratedDeriv k⟩

/-! ### Order-One Primitives -/

/-- Explicit primitive `F_{n,w}(z)` of `z ^ n * Complex.exp (w * z)` for `n : ℕ` and `w ≠ 0`,
given by `(∑ k ∈ Finset.range (n + 1), (-1)^(n-k) * n! / (w^(n-k+1) * k!) * z^k) * exp (w * z)`. -/
noncomputable def expMonomialPrimitive (n : ℕ) (w z : ℂ) : ℂ :=
  (∑ k ∈ Finset.range (n + 1),
    ((-1 : ℂ) ^ (n - k) * (n.factorial : ℂ) / (w ^ (n - k + 1) * (k.factorial : ℂ))) * z ^ k) *
    Complex.exp (w * z)

/-- Explicit defining formula for `Complex.expMonomialPrimitive`. -/
theorem expMonomialPrimitive_def (n : ℕ) (w z : ℂ) :
    expMonomialPrimitive n w z =
      (∑ k ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (n - k) * (n.factorial : ℂ) /
          (w ^ (n - k + 1) * (k.factorial : ℂ))) * z ^ k) * Complex.exp (w * z) :=
  rfl

/-- Every `Complex.expMonomialPrimitive n w` is an exponential polynomial of order at most `1`. -/
theorem isExpPolyOfOrderLe_expMonomialPrimitive (n : ℕ) (w : ℂ) :
    IsExpPolyOfOrderLe 1 (expMonomialPrimitive n w) := by
  let P : ℂ[X] := ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((-1 : ℂ) ^ (n - k) * (n.factorial : ℂ) /
      (w ^ (n - k + 1) * (k.factorial : ℂ))) * Polynomial.X ^ k
  have h1 : IsExpPolyOfOrderLe 1 P.eval := isExpPolyOfOrderLe_polynomial_eval 1 P
  have h2 : IsExpPolyOfOrderLe 1 (fun z ↦ Complex.exp (w * z)) := by
    simpa using isExpPolyOfOrderLe_cexp_mul_pow (q := 1) w le_rfl
  refine (h1.mul h2).congr fun z ↦ ?_
  simp only [expMonomialPrimitive_def, P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- When `w ≠ 0`, `Complex.expMonomialPrimitive n w` has derivative `z ^ n * Complex.exp (w * z)`
everywhere on `ℂ`. -/
theorem hasDerivAt_expMonomialPrimitive (n : ℕ) {w : ℂ} (hw : w ≠ 0) (z : ℂ) :
    HasDerivAt (expMonomialPrimitive n w) (z ^ n * Complex.exp (w * z)) z := by
  let c : ℕ → ℂ := fun k ↦
    (-1 : ℂ) ^ (n - k) * (n.factorial : ℂ) / (w ^ (n - k + 1) * (k.factorial : ℂ))
  let P : ℂ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * Polynomial.X ^ k
  have hPeval : ∀ t : ℂ, P.eval t = ∑ k ∈ Finset.range (n + 1), c k * t ^ k := fun t ↦ by
    simp [P, Polynomial.eval_finsetSum]
  have hF_eq : expMonomialPrimitive n w = fun t ↦ P.eval t * Complex.exp (w * t) := by
    ext t
    rw [expMonomialPrimitive_def, hPeval t]
  rw [hF_eq]
  have hexp : HasDerivAt (fun t ↦ Complex.exp (w * t)) (Complex.exp (w * z) * w) z := by
    simpa using ((hasDerivAt_id z).const_mul w).cexp
  have hmul := (P.hasDerivAt z).mul hexp
  have hpoly : P.derivative.eval z + P.eval z * w = z ^ n := by
    have hderiv_eq : P.derivative.eval z =
        ∑ k ∈ Finset.range n, (c (k + 1) * ((k : ℂ) + 1)) * z ^ k := by
      have hsum_deriv : P.derivative = ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (c k) * Polynomial.derivative (Polynomial.X ^ k) := by
        simp [P]
      rw [hsum_deriv, Polynomial.eval_finsetSum, Finset.sum_range_succ']
      simp only [pow_zero, Polynomial.derivative_one, mul_zero, Polynomial.eval_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Nat.add_sub_cancel]
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    rw [hderiv_eq, hPeval z, Finset.sum_range_succ, add_mul, Finset.sum_mul, ← add_assoc,
      ← Finset.sum_add_distrib]
    have hzero : ∀ k ∈ Finset.range n,
        (c (k + 1) * ((k : ℂ) + 1)) * z ^ k + (c k * z ^ k) * w = 0 := by
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      have hk_sub : n - k = (n - (k + 1)) + 1 := by omega
      have hfact_k0 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hcoeff : c (k + 1) * ((k : ℂ) + 1) + c k * w = 0 := by
        dsimp only [c]
        rw [show n - (k + 1) + 1 = n - k by omega, hk_sub, pow_succ, pow_succ,
          Nat.factorial_succ k]
        push_cast
        field_simp [hw, hfact_k0]
        ring
      rw [mul_right_comm (c k), ← add_mul, hcoeff, zero_mul]
    rw [Finset.sum_eq_zero hzero, zero_add]
    have hcn : c n * w = 1 := by
      dsimp only [c]
      have hfact_n : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      simp only [Nat.sub_self, pow_zero, one_mul, zero_add, pow_one]
      field_simp [hw, hfact_n]
    rw [mul_right_comm, hcn, one_mul]
  convert hmul using 1
  rw [← hpoly, add_mul, mul_assoc]
  ring

/-- Every complex polynomial `P : ℂ[X]` admits a polynomial primitive `Q : ℂ[X]` with
`deriv Q.eval = P.eval`. -/
theorem exists_primitive_polynomial_eval (P : ℂ[X]) :
    ∃ Q : ℂ[X], deriv Q.eval = P.eval := by
  let Q : ℂ[X] := ∑ k ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff k / ((k : ℂ) + 1)) * Polynomial.X ^ (k + 1)
  refine ⟨Q, funext fun z ↦ ?_⟩
  rw [Q.deriv]
  have hQ_deriv : Q.derivative = ∑ k ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
    simp only [Q, Polynomial.derivative_sum, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [Nat.add_sub_cancel, ← mul_assoc, ← Polynomial.C_mul]
    simp [div_mul_cancel₀ _ hk]
  rw [hQ_deriv, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Every exponential polynomial of order at most `1` admits a primitive `F` that is also an
exponential polynomial of order at most `1` (`deriv F = f`). -/
theorem exists_primitive_isExpPolyOfOrderLe_one {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe 1 f) :
    ∃ F : ℂ → ℂ, IsExpPolyOfOrderLe 1 F ∧ deriv F = f := by
  rcases hf with ⟨n, P, Q, hdeg, heq⟩
  have hterm : ∀ i : Fin n, ∃ F_i : ℂ → ℂ, IsExpPolyOfOrderLe 1 F_i ∧
      ∀ z, HasDerivAt F_i ((P i).eval z * Complex.exp ((Q i).eval z)) z := by
    intro i
    have hQi := Polynomial.eq_X_add_C_of_natDegree_le_one (hdeg i)
    set w : ℂ := (Q i).coeff 1
    set c : ℂ := (Q i).coeff 0
    have hQi_eval : ∀ z, (Q i).eval z = w * z + c := fun z ↦ by
      conv_lhs => rw [hQi]
      simp [w, c]
    by_cases hw : w = 0
    · obtain ⟨R, hR⟩ := exists_primitive_polynomial_eval (Polynomial.C (Complex.exp c) * P i)
      refine ⟨R.eval, isExpPolyOfOrderLe_polynomial_eval 1 R, fun z ↦ ?_⟩
      have hd := R.hasDerivAt z
      have hReval : R.derivative.eval z = (Polynomial.C (Complex.exp c) * P i).eval z := by
        simpa [R.deriv] using congr_fun hR z
      rw [hReval] at hd
      convert hd using 1
      simp [hQi_eval z, hw, mul_comm]
    · let F_i : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.range ((P i).natDegree + 1),
        ((P i).coeff k * Complex.exp c) * expMonomialPrimitive k w z
      refine ⟨F_i, IsExpPolyOfOrderLe.sum fun k _ ↦
        (isExpPolyOfOrderLe_expMonomialPrimitive k w).const_mul _, fun z ↦ ?_⟩
      have hd : HasDerivAt F_i (∑ k ∈ Finset.range ((P i).natDegree + 1),
          ((P i).coeff k * Complex.exp c) * (z ^ k * Complex.exp (w * z))) z :=
        HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_expMonomialPrimitive k hw z).const_mul _
      convert hd using 1
      rw [hQi_eval z, Complex.exp_add, (P i).eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
  choose F hF_ep hF_deriv using hterm
  refine ⟨fun z ↦ ∑ i : Fin n, F i z, IsExpPolyOfOrderLe.sum fun i _ ↦ hF_ep i,
    funext fun z ↦ ?_⟩
  rw [(HasDerivAt.fun_sum fun i _ ↦ hF_deriv i z).deriv, heq z]

/-! ### Growth Order and Zero-Free Factorization -/

private lemma orderLE_cexp_eval (Q : ℂ[X]) :
    TauCeti.OrderLE (fun z ↦ Complex.exp (Q.eval z)) Q.natDegree := by
  rw [TauCeti.orderLE_def]
  intro A' hA'
  obtain ⟨C, hC⟩ := Q.isBigO_cobounded_pow_natDegree.bound
  have h1 : (fun z : ℂ ↦ Complex.exp (Q.eval z)) =O[cobounded ℂ]
      fun z : ℂ ↦ Real.exp (C * ‖z‖ ^ (Q.natDegree : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hC] with z hz
    rw [Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, Real.exp_le_exp,
      Real.rpow_natCast]
    calc (Q.eval z).re ≤ ‖Q.eval z‖ := Complex.re_le_norm _
      _ ≤ C * ‖z ^ Q.natDegree‖ := hz
      _ = C * ‖z‖ ^ Q.natDegree := by rw [norm_pow]
  exact h1.trans (TauCeti.isBigO_exp_mul_norm_rpow C hA')

/-- Every exponential polynomial of order at most `q` has maximum-modulus growth order at most `q`
(`TauCeti.OrderLE f q`). -/
theorem IsExpPolyOfOrderLe.orderLE {q : ℕ} {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) :
    TauCeti.OrderLE f q := by
  rcases hf with ⟨n, P, Q, hdeg, heq⟩
  have hf_eq : f = fun z ↦ ∑ i : Fin n, (P i).eval z * Complex.exp ((Q i).eval z) :=
    funext heq
  rw [hf_eq]
  refine TauCeti.OrderLE.sum fun i _ ↦ ?_
  have hP : TauCeti.OrderLE (P i).eval q := (P i).orderLE_eval.mono (Nat.cast_nonneg q)
  have hQ : TauCeti.OrderLE (fun z ↦ Complex.exp ((Q i).eval z)) q :=
    (orderLE_cexp_eval (Q i)).mono (Nat.cast_le.mpr (hdeg i))
  exact hP.mul hQ

/-- Every exponential polynomial of order at most `q` has Nevanlinna growth order at most `q`
(`ValueDistribution.HasOrderLE f q`). -/
theorem IsExpPolyOfOrderLe.hasOrderLE {q : ℕ} {f : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) :
    ValueDistribution.HasOrderLE f q :=
  (ValueDistribution.hasOrderLE_iff_orderLE hf.differentiable (Nat.cast_nonneg q)).mpr hf.orderLE

/-- Every exponential polynomial of order at most `q` has finite Nevanlinna order. -/
theorem IsExpPolyOfOrderLe.isFiniteNevanlinnaOrder {q : ℕ} {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) : ValueDistribution.IsFiniteNevanlinnaOrder f :=
  ⟨q, Nat.cast_nonneg q, hf.hasOrderLE⟩

/-- The extended Nevanlinna order of an exponential polynomial of order at most `q` is at most `q`.
-/
theorem IsExpPolyOfOrderLe.nevanlinnaOrder_le {q : ℕ} {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) : ValueDistribution.nevanlinnaOrder f ≤ q := by
  have hcast : ((q : ℝ≥0) : ℝ≥0∞) = (q : ℝ≥0∞) := by simp
  rw [← hcast, ValueDistribution.nevanlinnaOrder_le_coe_iff, NNReal.coe_natCast]
  exact hf.hasOrderLE

/-- Every complex exponential polynomial has finite maximum-modulus order. -/
theorem IsExpPoly.isFiniteOrder {f : ℂ → ℂ} (hf : IsExpPoly f) : TauCeti.IsFiniteOrder f :=
  let ⟨_, hq⟩ := hf
  hq.orderLE.isFiniteOrder

/-- Every complex exponential polynomial has finite Nevanlinna order. -/
theorem IsExpPoly.isFiniteNevanlinnaOrder {f : ℂ → ℂ} (hf : IsExpPoly f) :
    ValueDistribution.IsFiniteNevanlinnaOrder f :=
  let ⟨_, hq⟩ := hf
  hq.isFiniteNevanlinnaOrder

/-- **Zero-free exponential polynomial factorization**: every nowhere-vanishing exponential
polynomial `f` of order at most `q` equals `fun z ↦ Complex.exp (Q.eval z)` for some polynomial
`Q : ℂ[X]` with `Q.natDegree ≤ q`. -/
theorem IsExpPolyOfOrderLe.exists_eq_cexp_polynomial_of_ne_zero {q : ℕ} {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) (h0 : ∀ z, f z ≠ 0) :
    ∃ Q : ℂ[X], Q.natDegree ≤ q ∧ ∀ z, f z = Complex.exp (Q.eval z) := by
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) :=
    have : ContractibleSpace (Set.univ : Set ℂ) :=
      Convex.contractibleSpace convex_univ Set.univ_nonempty
    SimplyConnectedSpace.ofContractible _
  obtain ⟨g, hgd, hgeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_univ
    hf.differentiable.differentiableOn (by rintro ⟨z, -, hz⟩; exact h0 z hz)
  have hg_diff : Differentiable ℂ g := differentiableOn_univ.mp hgd
  have hg_exp : ∀ z, Complex.exp (g z) = f z := fun z ↦ hgeq (Set.mem_univ z)
  have hf_O : (fun z ↦ Complex.exp (g z)) =O[cobounded ℂ]
      fun z : ℂ ↦ Real.exp (‖z‖ ^ ((q : ℝ) + 1 / 2)) :=
    (hf.orderLE.isBigO (by linarith : (q : ℝ) < (q : ℝ) + 1 / 2)).congr_left fun z ↦
      (hg_exp z).symm
  have hg_O : g =O[cobounded ℂ] fun z : ℂ ↦ ‖z‖ ^ ((q : ℝ) + 1 / 2) :=
    hg_diff.isBigO_of_cexp_isBigO (by positivity) hf_O
  have hrpow_o : (fun x : ℝ ↦ x ^ ((q : ℝ) + 1 / 2)) =o[atTop] fun x ↦ x ^ ((q : ℝ) + 1) := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
      exact absurd h0 (Real.rpow_pos_of_pos hx _).ne'
    · refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← Real.rpow_sub hx]
      congr 1
      ring
  have hrpow_O : (fun z : ℂ ↦ ‖z‖ ^ ((q : ℝ) + 1)) =O[cobounded ℂ] (· ^ (q + 1)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), norm_pow, ← Real.rpow_natCast,
      Nat.cast_add, Nat.cast_one, one_mul]
  have hg_o : g =o[cobounded ℂ] (· ^ (q + 1)) :=
    hg_O.trans_isLittleO ((hrpow_o.comp_tendsto tendsto_norm_cobounded_atTop).trans_isBigO hrpow_O)
  obtain ⟨Q, hQdeg, rfl⟩ := hg_diff.exists_eq_polynomial_eval_of_isLittleO_pow hg_o
  exact ⟨Q, hQdeg, fun z ↦ (hg_exp z).symm⟩

/-- Every nowhere-vanishing complex exponential polynomial equals
`fun z ↦ Complex.exp (Q.eval z)` for some complex polynomial `Q : ℂ[X]`. -/
theorem IsExpPoly.exists_eq_cexp_polynomial_of_ne_zero {f : ℂ → ℂ} (hf : IsExpPoly f)
    (h0 : ∀ z, f z ≠ 0) : ∃ Q : ℂ[X], ∀ z, f z = Complex.exp (Q.eval z) :=
  let ⟨_, hq⟩ := hf
  let ⟨Q, _, hQ⟩ := hq.exists_eq_cexp_polynomial_of_ne_zero h0
  ⟨Q, hQ⟩

/-! ### Positive and Negative Witnesses -/

/-- For every `q : ℕ`, `fun z ↦ Complex.exp (z ^ q)` is an exponential polynomial of order at most
`q`. -/
theorem isExpPolyOfOrderLe_cexp_pow (q : ℕ) :
    IsExpPolyOfOrderLe q (fun z ↦ Complex.exp (z ^ q)) := by
  simpa using isExpPolyOfOrderLe_cexp_mul_pow (q := q) (n := q) 1 le_rfl

/-- For `q < k`, `fun z ↦ Complex.exp (z ^ k)` is not an exponential polynomial of order at most
`q`. -/
theorem not_isExpPolyOfOrderLe_cexp_pow {q k : ℕ} (hqk : q < k) :
    ¬ IsExpPolyOfOrderLe q (fun z ↦ Complex.exp (z ^ k)) := by
  intro h
  have hk0 : k ≠ 0 := by omega
  have hle : (k : ℝ) ≤ (q : ℝ) := (TauCeti.orderLE_cexp_pow_iff hk0).mp h.orderLE
  exact (Nat.cast_lt.mpr hqk).not_ge hle

/-- The iterated exponential `fun z ↦ Complex.exp (Complex.exp z)` is not a complex exponential
polynomial. -/
theorem not_isExpPoly_cexp_comp_cexp :
    ¬ IsExpPoly (fun z ↦ Complex.exp (Complex.exp z)) :=
  fun h ↦ TauCeti.not_isFiniteOrder_cexp_cexp h.isFiniteOrder

end Complex
