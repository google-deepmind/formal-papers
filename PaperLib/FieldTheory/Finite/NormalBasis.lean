module

public import PaperLib.LinearAlgebra.End.Cyclic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.ULift
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Finite.Minpoly.Orbit
import TauCeti.Algebra.GroupWithZero.Basic

/-!
# Trace Polynomials, Frobenius Cyclicity, and Normal Bases over Finite Fields

This module develops the geometric-sum trace polynomial, the Frobenius linear endomorphism and its
cyclicity over finite fields, normal elements and normal bases, and universe-polymorphic existence
of finite field extensions of every positive degree:

1. **The geometric-sum trace polynomial (`Polynomial.tracePoly`)**: over any semiring $R$,
   $\Phi_n(X) = \sum_{i = 0}^{n - 1} X^i \in R[X]$ satisfies the coefficient, degree, monicity, and
   nonvanishing dictionary, the ring factorization $(X - 1)\Phi_n(X) = \Phi_n(X)(X - 1) = X^n - 1$
   with exact monic quotient $(X^n - 1) /ₘ (X - 1) = \Phi_n(X)$, and the characteristic-$p$ identity
   $\Phi_p(X) = (X - 1)^{p - 1}$ in any integral domain of prime characteristic $p$.
2. **Frobenius linear endomorphism, orbits, and cyclicity (`FiniteField.frobeniusLinearMap`,
   `FiniteField.frobeniusOrbitTuple`)**: viewing the $q$-power Frobenius algebra endomorphism as an
   $F$-linear endomorphism $\phi \in \mathrm{End}_F(E)$ yields the length-$n$ Frobenius orbit tuple
   $(\phi^i(\alpha))_{i \in \mathrm{Fin}\,n}$, whose $F$-linear combinations match polynomial
   evaluation $p(\phi)(\alpha)$. When $E$ is a finite field extension of $F$ of degree
   $n = [E : F]$, evaluating $\Phi_n(\phi)$ recovers $\mathrm{Tr}_{E / F}$, the power sums of the
   Frobenius orbit recover $\mathrm{Tr}_{E / F}(\alpha^j)$, and
   $\mu_{F, \phi} = \chi_\phi = X^n - 1$, proving that $\phi$ is a cyclic $F$-linear endomorphism
   via `PaperLib.LinearAlgebra.End.Cyclic`.
3. **Normal elements and existence of degree-$n$ extensions (`FiniteField.IsNormalElement`,
   `FiniteField.exists_isNormalElement`, `FiniteField.exists_finiteField_extension`)**: an element
   $\alpha \in E$ is normal over $F$ if its Frobenius orbit $(\phi^i(\alpha))_{0 \le i < [E : F]}$
   is $F$-linearly independent; this is equivalent to being a cyclic vector for $\phi$ and to
   having full Frobenius-orbit span, yields a canonical normal basis of $E$ over $F$, forces
   injectivity of the orbit, maximal minimal-polynomial degree $[E : F]$, and nonzero trace, and
   always exists by cyclicity of $\phi$. Moreover, every finite field $F : \mathrm{Type}\,u$ admits
   a finite field extension $E : \mathrm{Type}\,u$ of any positive degree $n \ge 1$.
4. **Non-vacuity and separation witnesses**: explicit witnesses over $\mathbb{Z} / 2\mathbb{Z}$
   and over a quadratic extension of $\mathbb{Z} / 2\mathbb{Z}$ separating normal and non-normal
   elements.

## Main declarations

- `Polynomial.tracePoly`: the geometric-sum polynomial $\sum_{i = 0}^{n - 1} X^i \in R[X]$, with
  `Polynomial.coeff_tracePoly`, `Polynomial.natDegree_tracePoly`, `Polynomial.monic_tracePoly`,
  `Polynomial.X_sub_one_mul_tracePoly`, `Polynomial.X_pow_sub_one_divByMonic_X_sub_one`, and
  `Polynomial.tracePoly_prime_eq_X_sub_one_pow`.
- `FiniteField.frobeniusLinearMap`, `FiniteField.frobeniusOrbitTuple`: the $F$-linear Frobenius
  endomorphism and finite Frobenius orbit tuple, with
  `FiniteField.sum_fin_smul_frobeniusOrbitTuple_eq_aeval`,
  `FiniteField.sum_frobeniusOrbitTuple_pow_eq_algebraMap_trace`,
  `FiniteField.aeval_frobeniusLinearMap_tracePoly_eq_algebraMap_trace`,
  `FiniteField.minpoly_frobeniusLinearMap`, `FiniteField.isCyclicEnd_frobeniusLinearMap`, and
  `FiniteField.charpoly_frobeniusLinearMap`.
- `FiniteField.IsNormalElement`: normality of $\alpha \in E$ over $F$, with
  `FiniteField.isNormalElement_iff_isCyclicVector`, `FiniteField.isNormalElement_iff_span_eq_top`,
  `FiniteField.IsNormalElement.basis`, `FiniteField.IsNormalElement.injective_frobeniusOrbitTuple`,
  `FiniteField.IsNormalElement.natDegree_minpoly_eq`, `FiniteField.IsNormalElement.trace_ne_zero`,
  `FiniteField.exists_isNormalElement`, and `FiniteField.exists_finiteField_extension`.
- `FiniteField.isNormalElement_one_zmod_two`, `FiniteField.not_isNormalElement_zero_zmod_two`,
  `FiniteField.exists_quadratic_extension_normal_and_not_normal_zmod_two`: non-vacuity and
  separation witnesses.

## References

* Omer Cantor, Urban Jezernik, Andoni Zozaya, *Two-generation of traceless matrices over finite
  fields*, arXiv:2404.11240 (2024) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

/-! ### 1. The Trace / Geometric-Sum Polynomial -/

namespace Polynomial

section Semiring

variable (R : Type*) [Semiring R]

/-- The geometric-sum (trace) polynomial $\Phi_n(X) = \sum_{i = 0}^{n - 1} X^i \in R[X]$. -/
noncomputable def tracePoly (n : ℕ) : R[X] :=
  ∑ i ∈ Finset.range n, X ^ i

/-- Definitional unfolding of `Polynomial.tracePoly`. -/
theorem tracePoly_def (n : ℕ) : tracePoly R n = ∑ i ∈ Finset.range n, X ^ i := by rfl

/-- At $n = 0$, the geometric-sum polynomial vanishes: $\Phi_0(X) = 0$. -/
@[simp, grind =]
theorem tracePoly_zero : tracePoly R 0 = 0 := by
  simp [tracePoly_def]

/-- At $n = 1$, the geometric-sum polynomial is $1$: $\Phi_1(X) = 1$. -/
@[simp, grind =]
theorem tracePoly_one : tracePoly R 1 = 1 := by
  simp [tracePoly_def]

/-- At $n = 2$, the geometric-sum polynomial is $1 + X$. -/
theorem tracePoly_two : tracePoly R 2 = 1 + X := by
  simp [tracePoly_def, Finset.sum_range_succ]

/-- The $k$-th coefficient of $\Phi_n(X)$ is $1$ for $k < n$ and $0$ otherwise. -/
@[simp, grind =]
theorem coeff_tracePoly (n k : ℕ) :
    (tracePoly R n).coeff k = if k < n then 1 else 0 := by
  rw [tracePoly_def, finsetSum_coeff]
  simp only [coeff_X_pow]
  by_cases hk : k < n
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      exact ite_eq_right hik.symm
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hk))
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    refine ite_eq_right ?_
    rintro rfl
    exact hk (Finset.mem_range.mp hi)

/-- The natural degree of $\Phi_n(X)$ is at most $n - 1$. -/
theorem natDegree_tracePoly_le (n : ℕ) : (tracePoly R n).natDegree ≤ n - 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [coeff_tracePoly]
    refine ite_eq_right ?_
    omega

/-- Over a nontrivial semiring $R$, the natural degree of $\Phi_n(X)$ is $n - 1$. -/
theorem natDegree_tracePoly [Nontrivial R] (n : ℕ) : (tracePoly R n).natDegree = n - 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · refine le_antisymm (natDegree_tracePoly_le R n) ?_
    refine le_natDegree_of_ne_zero ?_
    rw [coeff_tracePoly, ite_eq_left (Nat.sub_lt (Nat.pos_of_ne_zero hn) zero_lt_one)]
    exact one_ne_zero

/-- For $1 \le n$, the geometric-sum polynomial $\Phi_n(X)$ is monic. -/
theorem monic_tracePoly {n : ℕ} (hn : 1 ≤ n) : (tracePoly R n).Monic := by
  nontriviality R
  rw [Monic.def, leadingCoeff, natDegree_tracePoly R n, coeff_tracePoly,
    ite_eq_left (Nat.sub_lt hn zero_lt_one)]

/-- Over a nontrivial semiring $R$, $\Phi_n(X) \neq 0$ whenever $1 \le n$. -/
theorem tracePoly_ne_zero [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) : tracePoly R n ≠ 0 :=
  (monic_tracePoly R hn).ne_zero

end Semiring

section Ring

variable (R : Type*) [Ring R]

/-- Left multiplication of $\Phi_n(X)$ by $X - 1$ telescopes to $X^n - 1$. -/
theorem X_sub_one_mul_tracePoly (n : ℕ) :
    (X - 1) * tracePoly R n = X ^ n - 1 := by
  rw [tracePoly_def]
  exact mul_geom_sum (X : R[X]) n

/-- Right multiplication of $\Phi_n(X)$ by $X - 1$ telescopes to $X^n - 1$. -/
theorem tracePoly_mul_X_sub_one (n : ℕ) :
    tracePoly R n * (X - 1) = X ^ n - 1 := by
  rw [tracePoly_def]
  exact geom_sum_mul (X : R[X]) n

/-- The geometric-sum polynomial $\Phi_n(X)$ divides $X^n - 1$ in $R[X]$. -/
theorem tracePoly_dvd_X_pow_sub_one (n : ℕ) : tracePoly R n ∣ X ^ n - 1 :=
  ⟨X - 1, (tracePoly_mul_X_sub_one R n).symm⟩

/-- Exact monic quotient $(X^n - 1) /ₘ (X - 1) = \Phi_n(X)$ in $R[X]$. -/
theorem X_pow_sub_one_divByMonic_X_sub_one (n : ℕ) :
    (X ^ n - 1 : R[X]) /ₘ (X - 1) = tracePoly R n := by
  rw [← X_sub_one_mul_tracePoly R n]
  exact mul_divByMonic_cancel_left (tracePoly R n) (by simpa using monic_X_sub_C (1 : R))

end Ring

section CharP

/-- In an integral domain $R$ of prime characteristic $p$, $\Phi_p(X) = (X - 1)^{p - 1}$ in
$R[X]$. -/
theorem tracePoly_prime_eq_X_sub_one_pow (R : Type*) [CommRing R] [IsDomain R] (p : ℕ)
    [Fact p.Prime] [CharP R p] :
    tracePoly R p = (X - 1) ^ (p - 1) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hmul : (X - 1 : R[X]) * tracePoly R p = (X - 1 : R[X]) * (X - 1) ^ (p - 1) := by
    rw [X_sub_one_mul_tracePoly, ← pow_succ', Nat.sub_add_cancel hp, sub_pow_char, one_pow]
  have hne : (X - 1 : R[X]) ≠ 0 := by
    simpa using X_sub_C_ne_zero (1 : R)
  exact mul_left_cancel₀ hne hmul

end CharP

end Polynomial

/-! ### 2. Frobenius Linear Endomorphism, Orbits, and Cyclicity -/

namespace FiniteField

section AlgEnd

variable (F E : Type*) [Field F] [Fintype F] [CommRing E] [Algebra F E]

/-- The $q$-power Frobenius map $x \mapsto x^{|F|}$ viewed as an $F$-linear endomorphism of an
$F$-algebra $E$. -/
def frobeniusLinearMap : Module.End F E :=
  (FiniteField.frobeniusAlgHom F E).toLinearMap

/-- Definitional unfolding of `FiniteField.frobeniusLinearMap`. -/
theorem frobeniusLinearMap_def :
    frobeniusLinearMap F E = (FiniteField.frobeniusAlgHom F E).toLinearMap := by rfl

/-- Pointwise evaluation of `FiniteField.frobeniusLinearMap F E` raises an element to the
$|F|$-th power. -/
@[simp, grind =]
theorem frobeniusLinearMap_apply (x : E) :
    frobeniusLinearMap F E x = x ^ Fintype.card F := by rfl

/-- The $k$-th iterate of `FiniteField.frobeniusLinearMap F E` raises an element to the
$|F|^k$-th power. -/
theorem frobeniusLinearMap_pow_apply (k : ℕ) (x : E) :
    (frobeniusLinearMap F E ^ k) x = x ^ Fintype.card F ^ k := by
  rw [frobeniusLinearMap_def, ← AlgHom.toEnd_apply, ← map_pow, AlgHom.toEnd_apply,
    AlgHom.toLinearMap_apply, TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
    Nat.card_eq_fintype_card]

/-- Iterates of `FiniteField.frobeniusLinearMap F E` fix every scalar in the image of $F$. -/
theorem frobeniusLinearMap_pow_algebraMap (k : ℕ) (c : F) :
    (frobeniusLinearMap F E ^ k) (algebraMap F E c) = algebraMap F E c := by
  rw [frobeniusLinearMap_pow_apply, ← map_pow, FiniteField.pow_card_pow]

/-- `FiniteField.frobeniusLinearMap F E` commutes with polynomial evaluation in $F[X]$. -/
theorem frobeniusLinearMap_aeval (p : F[X]) (x : E) :
    frobeniusLinearMap F E (Polynomial.aeval x p) =
      Polynomial.aeval (frobeniusLinearMap F E x) p := by
  change (FiniteField.frobeniusAlgHom F E) (Polynomial.aeval x p) =
    Polynomial.aeval ((FiniteField.frobeniusAlgHom F E) x) p
  exact (Polynomial.aeval_algHom_apply (FiniteField.frobeniusAlgHom F E) x p).symm

/-- Iterates of `FiniteField.frobeniusLinearMap F E` commute with polynomial evaluation in
$F[X]$. -/
theorem frobeniusLinearMap_pow_aeval (k : ℕ) (p : F[X]) (x : E) :
    (frobeniusLinearMap F E ^ k) (Polynomial.aeval x p) =
      Polynomial.aeval ((frobeniusLinearMap F E ^ k) x) p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, frobeniusLinearMap_aeval, ← mul_apply_eq_comp,
      ← pow_succ']

/-- The length-$n$ Frobenius orbit tuple $(\phi^i(\alpha))_{i \in \mathrm{Fin}\,n}$ of an element
$\alpha \in E$. -/
def frobeniusOrbitTuple (n : ℕ) (α : E) : Fin n → E :=
  fun i ↦ (frobeniusLinearMap F E ^ (i : ℕ)) α

/-- Definitional unfolding of `FiniteField.frobeniusOrbitTuple`. -/
theorem frobeniusOrbitTuple_def (n : ℕ) (α : E) :
    frobeniusOrbitTuple F E n α = fun i : Fin n ↦ (frobeniusLinearMap F E ^ (i : ℕ)) α := by rfl

/-- The $i$-th entry of `FiniteField.frobeniusOrbitTuple F E n α` is $\alpha^{|F|^i}$. -/
@[simp, grind =]
theorem frobeniusOrbitTuple_apply (n : ℕ) (α : E) (i : Fin n) :
    frobeniusOrbitTuple F E n α i = α ^ Fintype.card F ^ (i : ℕ) :=
  frobeniusLinearMap_pow_apply F E i α

/-- The length-$n$ Frobenius orbit tuple of $0$ is identically $0$. -/
@[simp, grind =]
theorem frobeniusOrbitTuple_zero (n : ℕ) :
    frobeniusOrbitTuple F E n 0 = 0 := by
  ext i
  rw [frobeniusOrbitTuple_def]
  exact map_zero (frobeniusLinearMap F E ^ (i : ℕ))

/-- An $F$-linear combination of the Frobenius orbit tuple equals evaluating the corresponding
polynomial in `FiniteField.frobeniusLinearMap F E` at $\alpha$. -/
theorem sum_fin_smul_frobeniusOrbitTuple_eq_aeval (n : ℕ) (c : Fin n → F) (α : E) :
    ∑ i : Fin n, c i • frobeniusOrbitTuple F E n α i =
      Polynomial.aeval (frobeniusLinearMap F E)
        (∑ i : Fin n, Polynomial.C (c i) * X ^ (i : ℕ)) α := by
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    LinearMap.smul_apply, frobeniusOrbitTuple_def]

/-- Evaluating the trace polynomial $\Phi_n(X)$ at `FiniteField.frobeniusLinearMap F E` sums the
length-$n$ Frobenius orbit tuple. -/
theorem aeval_frobeniusLinearMap_tracePoly_eq_sum_frobeniusOrbitTuple (n : ℕ) (α : E) :
    Polynomial.aeval (frobeniusLinearMap F E) (Polynomial.tracePoly F n) α =
      ∑ i : Fin n, frobeniusOrbitTuple F E n α i := by
  rw [Polynomial.tracePoly_def, map_sum, LinearMap.sum_apply]
  simp_rw [frobeniusOrbitTuple_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ α ^ Fintype.card F ^ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [aeval_X_pow, frobeniusLinearMap_pow_apply]

end AlgEnd

section FiniteExtension

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

/-- For any exponent $j \in \mathbb{N}$, the $j$-th power sum of the full Frobenius orbit of
$\alpha \in E$ equals $\mathrm{Tr}_{E / F}(\alpha^j)$ in $E$. -/
theorem sum_frobeniusOrbitTuple_pow_eq_algebraMap_trace (α : E) (j : ℕ) :
    ∑ i : Fin (Module.finrank F E),
        (frobeniusOrbitTuple F E (Module.finrank F E) α i) ^ j =
      algebraMap F E (Algebra.trace F E (α ^ j)) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow]
  simp_rw [frobeniusOrbitTuple_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (α ^ Fintype.card F ^ i) ^ j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, mul_comm, pow_mul, Nat.card_eq_fintype_card]

/-- The sum of the full Frobenius orbit of $\alpha \in E$ equals $\mathrm{Tr}_{E / F}(\alpha)$ in
$E$. -/
theorem sum_frobeniusOrbitTuple_eq_algebraMap_trace (α : E) :
    ∑ i : Fin (Module.finrank F E), frobeniusOrbitTuple F E (Module.finrank F E) α i =
      algebraMap F E (Algebra.trace F E α) := by
  simpa using sum_frobeniusOrbitTuple_pow_eq_algebraMap_trace F E α 1

/-- Applying $\Phi_{[E : F]}(\phi)$ to $\alpha \in E$ yields $\mathrm{Tr}_{E / F}(\alpha)$ in
$E$. -/
theorem aeval_frobeniusLinearMap_tracePoly_eq_algebraMap_trace (α : E) :
    Polynomial.aeval (frobeniusLinearMap F E)
        (Polynomial.tracePoly F (Module.finrank F E)) α =
      algebraMap F E (Algebra.trace F E α) := by
  rw [aeval_frobeniusLinearMap_tracePoly_eq_sum_frobeniusOrbitTuple,
    sum_frobeniusOrbitTuple_eq_algebraMap_trace]

/-- The minimal polynomial of `FiniteField.frobeniusLinearMap F E` over $F$ is
$X^{[E : F]} - 1$. -/
theorem minpoly_frobeniusLinearMap :
    minpoly F (frobeniusLinearMap F E) = X ^ Module.finrank F E - 1 :=
  FiniteField.minpoly_frobeniusAlgHom F E

/-- The $F$-linear Frobenius endomorphism of a finite field extension $E / F$ is cyclic. -/
theorem isCyclicEnd_frobeniusLinearMap :
    (frobeniusLinearMap F E).IsCyclicEnd := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  rw [Module.End.isCyclicEnd_iff_natDegree_minpoly_eq_finrank, minpoly_frobeniusLinearMap]
  simpa using Polynomial.natDegree_X_pow_sub_C (n := Module.finrank F E) (1 : F)

/-- The characteristic polynomial of `FiniteField.frobeniusLinearMap F E` over $F$ is
$X^{[E : F]} - 1$. -/
theorem charpoly_frobeniusLinearMap :
    (frobeniusLinearMap F E).charpoly = X ^ Module.finrank F E - 1 := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  rw [← (Module.End.isCyclicEnd_iff_minpoly_eq_charpoly.mp
    (isCyclicEnd_frobeniusLinearMap F E)), minpoly_frobeniusLinearMap]

end FiniteExtension

/-! ### 3. Normal Elements, Normal Bases, and Degree-$n$ Finite Field Extensions -/

section NormalElement

variable (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- An element $\alpha \in E$ is a *normal element* of an extension $E / F$ over a finite field $F$
if its Frobenius orbit $(\alpha^{|F|^i})_{0 \le i < [E : F]}$ is $F$-linearly independent. -/
def IsNormalElement (α : E) : Prop :=
  LinearIndependent F (frobeniusOrbitTuple F E (Module.finrank F E) α)

/-- Definitional unfolding of `FiniteField.IsNormalElement`. -/
theorem isNormalElement_def (α : E) :
    IsNormalElement F α = LinearIndependent F (frobeniusOrbitTuple F E (Module.finrank F E) α) :=
  by rfl

/-- The Frobenius orbit tuple of a normal element is injective (its $[E : F]$ conjugates are
pairwise distinct). -/
theorem IsNormalElement.injective_frobeniusOrbitTuple {α : E} (hα : IsNormalElement F α) :
    Function.Injective (frobeniusOrbitTuple F E (Module.finrank F E) α) :=
  hα.injective

variable [Finite E]

private lemma krylovSubmodule_frobeniusLinearMap_eq_span_orbit (α : E) :
    (frobeniusLinearMap F E).krylovSubmodule α =
      Submodule.span F (Set.range (frobeniusOrbitTuple F E (Module.finrank F E) α)) := by
  have hmon : (X ^ Module.finrank F E - 1 : F[X]).Monic :=
    Polynomial.monic_X_pow_sub_one Module.finrank_pos.ne'
  have haeval : Polynomial.aeval (frobeniusLinearMap F E)
      (X ^ Module.finrank F E - 1 : F[X]) α = 0 := by
    rw [← minpoly_frobeniusLinearMap F E, minpoly.aeval, LinearMap.zero_apply]
  have htrunc := Module.End.krylovSubmodule_eq_span_fin_of_aeval_eq_zero hmon haeval
  have hdeg : (X ^ Module.finrank F E - 1 : F[X]).natDegree = Module.finrank F E := by
    simpa using Polynomial.natDegree_X_pow_sub_C (n := Module.finrank F E) (1 : F)
  rw [htrunc]
  congr 1
  ext x
  simp only [Set.mem_range, frobeniusOrbitTuple_def]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast hdeg j, hj⟩, fun ⟨i, hi⟩ ↦ ⟨Fin.cast hdeg.symm i, hi⟩⟩

/-- An element $\alpha \in E$ is normal over $F$ if and only if its Frobenius orbit spans $E$ over
$F$. -/
theorem isNormalElement_iff_span_eq_top {α : E} :
    IsNormalElement F α ↔
      Submodule.span F (Set.range (frobeniusOrbitTuple F E (Module.finrank F E) α)) = ⊤ := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  rw [isNormalElement_def]
  refine ⟨fun hli ↦ ?_, fun hspan ↦ ?_⟩
  · exact Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hli).trans (Fintype.card_fin _))
  · exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (Fintype.card_fin _)

/-- An element $\alpha \in E$ is normal over $F$ if and only if $\alpha$ is a cyclic vector for
`FiniteField.frobeniusLinearMap F E`. -/
theorem isNormalElement_iff_isCyclicVector {α : E} :
    IsNormalElement F α ↔ (frobeniusLinearMap F E).IsCyclicVector α := by
  rw [isNormalElement_iff_span_eq_top, Module.End.isCyclicVector_def,
    krylovSubmodule_frobeniusLinearMap_eq_span_orbit]

/-- The normal basis $(\alpha^{|F|^i})_{0 \le i < [E : F]}$ of $E$ over $F$ generated by a normal
element $\alpha \in E$. -/
noncomputable def IsNormalElement.basis {α : E} (hα : IsNormalElement F α) :
    Module.Basis (Fin (Module.finrank F E)) F E :=
  let _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : Nonempty (Fin (Module.finrank F E)) := ⟨⟨0, Module.finrank_pos⟩⟩
  basisOfLinearIndependentOfCardEqFinrank hα (Fintype.card_fin _)

/-- Coercion of `IsNormalElement.basis` recovers the Frobenius orbit tuple. -/
theorem IsNormalElement.coe_basis {α : E} (hα : IsNormalElement F α) :
    ⇑(hα.basis F) = frobeniusOrbitTuple F E (Module.finrank F E) α := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : Nonempty (Fin (Module.finrank F E)) := ⟨⟨0, Module.finrank_pos⟩⟩
  exact coe_basisOfLinearIndependentOfCardEqFinrank hα (Fintype.card_fin _)

/-- The $i$-th element of the normal basis generated by $\alpha$ is $\alpha^{|F|^i}$. -/
@[simp, grind =]
theorem IsNormalElement.basis_apply {α : E} (hα : IsNormalElement F α)
    (i : Fin (Module.finrank F E)) :
    hα.basis F i = α ^ Fintype.card F ^ (i : ℕ) := by
  rw [hα.coe_basis F, frobeniusOrbitTuple_apply]

/-- Every normal element $\alpha \in E$ over $F$ has minimal polynomial of degree $[E : F]$ (in
particular, $E = F(\alpha)$). -/
theorem IsNormalElement.natDegree_minpoly_eq {α : E} (hα : IsNormalElement F α) :
    (minpoly F α).natDegree = Module.finrank F E := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  have hle : (minpoly F α).natDegree ≤ Module.finrank F E := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α)]
    exact Submodule.finrank_le (IntermediateField.adjoin F {α}).toSubmodule
  refine le_antisymm hle ?_
  let d := (minpoly F α).natDegree
  have hd_pos : 0 < d := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  by_contra hlt
  push Not at hlt
  have hfix : α ^ Fintype.card F ^ d = α :=
    TauCeti.FiniteField.pow_card_pow_natDegree_minpoly F (Algebra.IsIntegral.isIntegral α)
  have heq : frobeniusOrbitTuple F E (Module.finrank F E) α ⟨d, hlt⟩ =
      frobeniusOrbitTuple F E (Module.finrank F E) α ⟨0, Module.finrank_pos⟩ := by
    simp [hfix]
  have hfin := hα.injective_frobeniusOrbitTuple F heq
  exact hd_pos.ne' (congrArg Fin.val hfin)

/-- Every normal element $\alpha \in E$ over $F$ has nonzero relative trace
$\mathrm{Tr}_{E / F}(\alpha) \neq 0$. -/
theorem IsNormalElement.trace_ne_zero {α : E} (hα : IsNormalElement F α) :
    Algebra.trace F E α ≠ 0 := by
  intro htr
  have hsum : ∑ i : Fin (Module.finrank F E),
      (1 : F) • frobeniusOrbitTuple F E (Module.finrank F E) α i = 0 := by
    simp_rw [one_smul]
    rw [sum_frobeniusOrbitTuple_eq_algebraMap_trace, htr, map_zero]
  have hone : (1 : F) = 0 :=
    Fintype.linearIndependent_iff.mp hα (fun _ ↦ (1 : F)) hsum ⟨0, Module.finrank_pos⟩
  exact one_ne_zero hone

variable (E) in
/-- **Normal Basis Theorem for Finite Fields**: every finite field extension $E / F$ admits a
normal element $\alpha \in E$. -/
theorem exists_isNormalElement :
    ∃ α : E, IsNormalElement F α := by
  obtain ⟨α, hα⟩ := Module.End.isCyclicEnd_iff.mp (isCyclicEnd_frobeniusLinearMap F E)
  exact ⟨α, (isNormalElement_iff_isCyclicVector F).mpr hα⟩

end NormalElement

section ExtensionExistence

universe u

/-- Every finite field $F : \mathrm{Type}\,u$ admits a finite field extension $E : \mathrm{Type}\,u$
of any prescribed positive degree $n \ge 1$. -/
theorem exists_finiteField_extension (F : Type u) [Field F] [Finite F] {n : ℕ} (hn : 1 ≤ n) :
    ∃ (E : Type u) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
      Module.finrank F E = n := by
  obtain ⟨p, hp_char⟩ := CharP.exists F
  have _ : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have _ : NeZero n := ⟨by omega⟩
  let E := ULift.{u} (FiniteField.Extension F p n)
  let _ : Fintype E := Fintype.ofFinite E
  refine ⟨E, inferInstance, inferInstance, inferInstance, ?_⟩
  have hfin : Module.finrank F E = Module.finrank F (FiniteField.Extension F p n) :=
    (ULift.moduleEquiv (R := F) (M := FiniteField.Extension F p n)).finrank_eq
  exact hfin.trans (FiniteField.finrank_extension F p n)

end ExtensionExistence

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- In $\mathbb{F}_2 / \mathbb{F}_2$, $1$ is a normal element. -/
theorem isNormalElement_one_zmod_two : IsNormalElement (ZMod 2) (1 : ZMod 2) := by
  rw [isNormalElement_def]
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have hfin : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
  have hi : ∀ j : Fin (Module.finrank (ZMod 2) (ZMod 2)), j = i := fun j ↦
    Fin.ext (by omega)
  have hsum : g i = 0 := by
    have := hg
    rw [Finset.sum_eq_single i] at this
    · simpa [frobeniusOrbitTuple_apply] using this
    · intro j _ hji
      exact False.elim (hji (hi j))
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i))
  exact hsum

/-- In $\mathbb{F}_2 / \mathbb{F}_2$, $0$ is not a normal element. -/
theorem not_isNormalElement_zero_zmod_two : ¬ IsNormalElement (ZMod 2) (0 : ZMod 2) := by
  intro h
  have htr := h.trace_ne_zero (ZMod 2)
  rw [map_zero] at htr
  exact htr rfl

/-- Over $\mathbb{F}_2$, there exists a quadratic extension $E / \mathbb{F}_2$ possessing both a
normal element $\alpha$ and a non-normal element $\beta$ (namely $\beta = 1$). -/
theorem exists_quadratic_extension_normal_and_not_normal_zmod_two :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E),
      Module.finrank (ZMod 2) E = 2 ∧
        ∃ α β : E, IsNormalElement (ZMod 2) α ∧ ¬ IsNormalElement (ZMod 2) β := by
  obtain ⟨E, instF, instFT, instA, hdeg⟩ :=
    exists_finiteField_extension (ZMod 2) (n := 2) (by omega)
  refine ⟨E, instF, instFT, instA, hdeg, ?_⟩
  obtain ⟨α, hα⟩ := exists_isNormalElement (ZMod 2) E
  refine ⟨α, (1 : E), hα, fun h1 ↦ ?_⟩
  have hdeg1 := h1.natDegree_minpoly_eq (ZMod 2)
  rw [minpoly.one, hdeg] at hdeg1
  have h1deg : (X - 1 : (ZMod 2)[X]).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_sub_C (1 : ZMod 2)
  omega

end Witnesses

end FiniteField
