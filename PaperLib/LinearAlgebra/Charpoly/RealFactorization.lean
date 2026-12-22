module

public import PaperLib.FieldTheory.IsRealClosed.Polynomial
public import PaperLib.LinearAlgebra.End.Cyclic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import TauCeti.Algebra.Polynomial.RealClosed.Quadratic

/-!
# Real and Real-Closed Characteristic-Polynomial Factorization and Invariant Planes

This module connects univariate polynomial factorization over real closed fields (and in particular
`ℝ`) to characteristic polynomials, odd-dimensional eigenvalues, and `1`- or `2`-dimensional
invariant subspaces of linear endomorphisms:

1. **Monic quadratic degree and negative-discriminant irreducibility**:
   over any semiring `R`, every quadratic `X ^ 2 + C b * X + C c` is monic
   (`Polynomial.monic_quadratic_add`) and, when `R` is nontrivial, has natural degree `2`
   (`Polynomial.natDegree_quadratic_add`). Over a strictly ordered commutative ring, negative
   discriminant `b ^ 2 - 4 * c < 0` forces strict positivity everywhere on `R`
   (`Polynomial.eval_pos_of_discriminant_neg`), hence irreducibility over any strictly ordered
   field (`Polynomial.irreducible_quadratic_of_discriminant_neg`); over an ordered real closed
   field (including `ℝ`), irreducibility of `X ^ 2 + C b * X + C c` is equivalent to
   `b ^ 2 - 4 * c < 0` (`Polynomial.irreducible_quadratic_iff_discriminant_neg`).
2. **Complex conjugate quadratics and splitting off a linear or quadratic factor**:
   for any `z : ℂ`, the conjugate-pair quadratic `X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)` is
   monic of degree `2` (`Polynomial.monic_quadratic_of_complex`,
   `Polynomial.natDegree_quadratic_of_complex`), is irreducible when `z.im ≠ 0`
   (`Polynomial.irreducible_quadratic_of_complex`), and splits off from any nonzero `P : ℝ[X]`
   vanishing at `z` with a nonzero cofactor of strictly smaller degree
   (`Polynomial.exists_eq_quadratic_mul_of_aeval_eq_zero`). More generally, over any ordered real
   closed field `R`, every polynomial `P : R[X]` with `1 ≤ P.natDegree` splits off either a linear
   factor `X - C c` or an irreducible monic quadratic `X ^ 2 + C b * X + C c` with
   `b ^ 2 - 4 * c < 0` (`Polynomial.exists_eq_linear_or_quadratic_mul_of_natDegree_pos`).
3. **Characteristic-polynomial factorizations, odd-rank eigenvalues, and invariant planes**:
   every odd-degree real polynomial has a root in `ℝ`
   (`Polynomial.exists_isRoot_of_odd_natDegree_real`). Over an ordered real closed field `R`, the
   characteristic polynomial `f.charpoly` of any endomorphism on a positive-dimensional space
   splits off a linear or negative-discriminant irreducible quadratic factor
   (`LinearMap.exists_charpoly_eq_linear_or_quadratic_mul`). Over any real closed field `R`
   (without fixing an order), `f.charpoly` factors uniquely into linear root factors and monic
   irreducible degree-`2` factors (`LinearMap.existsUnique_charpoly_eq_prod_linear_mul_quadratics`),
   `finrank R V - f.charpoly.roots.card` is even (`LinearMap.even_finrank_sub_card_roots_charpoly`),
   every endomorphism in odd finite dimension admits an eigenvalue and eigenvector
   (`Module.End.exists_hasEigenvalue_of_odd_finrank`,
   `Module.End.exists_hasEigenvector_of_odd_finrank`), and every endomorphism on a space with
   `1 ≤ finrank R V` admits an `f`-invariant subspace `W` with `1 ≤ finrank R W ≤ 2`
   (`Module.End.exists_invtSubmodule_finrank_le_two`). On `R × R`, `Module.End.quarterTurn R` has
   no eigenvalue (`Module.End.not_hasEigenvalue_quarterTurn`) and no `1`-dimensional invariant
   subspace (`Module.End.finrank_ne_one_of_mem_invtSubmodule_quarterTurn`), witnessing sharpness of
   the upper bound `2` (`Module.End.quarterTurn_invtSubmodule_sharp`).

## Main declarations

- `Polynomial.monic_quadratic_add`, `Polynomial.natDegree_quadratic_add`
- `Polynomial.eval_pos_of_discriminant_neg`,
  `Polynomial.irreducible_quadratic_of_discriminant_neg`,
  `Polynomial.irreducible_quadratic_iff_discriminant_neg`
- `Polynomial.monic_quadratic_of_complex`, `Polynomial.natDegree_quadratic_of_complex`,
  `Polynomial.irreducible_quadratic_of_complex`,
  `Polynomial.exists_eq_quadratic_mul_of_aeval_eq_zero`
- `Polynomial.exists_eq_linear_or_quadratic_mul_of_natDegree_pos`,
  `Polynomial.exists_isRoot_of_odd_natDegree_real`
- `LinearMap.exists_charpoly_eq_linear_or_quadratic_mul`,
  `LinearMap.exists_charpoly_eq_prod_linear_mul_quadratics`,
  `LinearMap.existsUnique_charpoly_eq_prod_linear_mul_quadratics`,
  `LinearMap.even_finrank_sub_card_roots_charpoly`
- `Module.End.exists_hasEigenvalue_of_odd_finrank`,
  `Module.End.exists_hasEigenvector_of_odd_finrank`,
  `Module.End.exists_invtSubmodule_finrank_le_two`
- `Module.End.not_hasEigenvalue_quarterTurn`,
  `Module.End.finrank_ne_one_of_mem_invtSubmodule_quarterTurn`,
  `Module.End.quarterTurn_invtSubmodule_sharp`
-/

public section

namespace Polynomial

/-! ### Monic quadratic degree and negative-discriminant irreducibility -/

section MonicQuadratic

private lemma degree_linear_lt_degree_X_sq {R : Type*} [Semiring R] [Nontrivial R]
    (b c : R) :
    ((C b * X : R[X]) + C c).degree < (X ^ 2 : R[X]).degree :=
  calc ((C b * X : R[X]) + C c).degree
      ≤ max (C b * X : R[X]).degree (C c : R[X]).degree := degree_add_le _ _
    _ ≤ 1 := max_le (degree_C_mul_X_le _) (degree_C_le.trans (by decide))
    _ < (X ^ 2 : R[X]).degree := by rw [degree_X_pow]; decide

/-- Over any semiring $R$, for all $b, c \in R$, the quadratic polynomial $X^2 + b X + c \in R[X]$
is monic. -/
theorem monic_quadratic_add {R : Type*} [Semiring R] (b c : R) :
    (X ^ 2 + C b * X + C c).Monic := by
  nontriviality R
  simpa [add_assoc] using
    (monic_X_pow (R := R) 2).add_of_left (degree_linear_lt_degree_X_sq b c)

/-- Over any nontrivial semiring $R$, for all $b, c \in R$, the natural degree of
$X^2 + b X + c \in R[X]$ is $2$. -/
theorem natDegree_quadratic_add {R : Type*} [Semiring R] [Nontrivial R] (b c : R) :
    (X ^ 2 + C b * X + C c).natDegree = 2 := by
  have hd := degree_add_eq_left_of_degree_lt (degree_linear_lt_degree_X_sq b c)
  rw [← add_assoc] at hd
  exact natDegree_eq_of_degree_eq_some (hd.trans (degree_X_pow 2))

end MonicQuadratic

section OrderedDiscriminant

/-- Over any strictly ordered commutative ring $R$, if a monic quadratic polynomial
$X^2 + b X + c \in R[X]$ has strictly negative discriminant $b^2 - 4 c < 0$, then its evaluation
at every $x \in R$ is strictly positive. -/
theorem eval_pos_of_discriminant_neg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {b c : R} (h : b ^ 2 - 4 * c < 0) (x : R) :
    0 < (X ^ 2 + C b * X + C c).eval x := by
  simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C]
  have hsq : 4 * (x ^ 2 + b * x + c) = (2 * x + b) ^ 2 + (4 * c - b ^ 2) := by ring
  have hpos : 0 < 4 * (x ^ 2 + b * x + c) := by
    rw [hsq]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr (by linarith))
  exact pos_of_mul_pos_right hpos (by norm_num)

/-- Over any strictly ordered field $R$, a monic quadratic polynomial $X^2 + b X + c \in R[X]$
with strictly negative discriminant $b^2 - 4 c < 0$ is irreducible in $R[X]$. -/
theorem irreducible_quadratic_of_discriminant_neg {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {b c : R} (h : b ^ 2 - 4 * c < 0) :
    Irreducible (X ^ 2 + C b * X + C c) := by
  have hdeg : (X ^ 2 + C b * X + C c).natDegree = 2 := natDegree_quadratic_add b c
  exact irreducible_of_degree_le_three_of_not_isRoot
    (by rw [Finset.mem_Icc, hdeg]; decide)
    fun x hx ↦ (eval_pos_of_discriminant_neg h x).ne' hx

/-- Over any linearly ordered real closed field $R$ (in particular $R = \mathbb{R}$), a monic
quadratic polynomial $X^2 + b X + c \in R[X]$ is irreducible if and only if its discriminant
$b^2 - 4 c$ is strictly negative. -/
theorem irreducible_quadratic_iff_discriminant_neg {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {b c : R} :
    Irreducible (X ^ 2 + C b * X + C c) ↔ b ^ 2 - 4 * c < 0 := by
  have h1 : (X ^ 2 + C b * X + C c : R[X]) = C 1 * X ^ 2 + C b * X + C c := by simp
  rw [h1, TauCeti.irreducible_quadratic_iff_discrim_neg one_ne_zero, discrim, mul_one]

end OrderedDiscriminant

/-! ### Complex conjugate quadratics and linear-or-quadratic factorization -/

section ComplexAndRealClosedFactorization

/-- Every polynomial $P \in R[X]$ of positive degree over a field $R$ admits a monic irreducible
divisor in $R[X]$. -/
private lemma exists_monic_irreducible_dvd_of_natDegree_pos {R : Type*} [Field R] {P : R[X]}
    (hP : 1 ≤ P.natDegree) :
    ∃ g : R[X], g.Monic ∧ Irreducible g ∧ g ∣ P := by
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree)
  have hnu : ¬ IsUnit P := not_isUnit_of_natDegree_pos P (by omega)
  obtain ⟨f, hfi, hfdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hP0
  refine ⟨f * C f.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hfi.ne_zero,
    irreducible_mul_leadingCoeff_inv.mpr hfi, ?_⟩
  refine dvd_trans ⟨C f.leadingCoeff, ?_⟩ hfdvd
  rw [mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hfi.ne_zero), C_1, mul_one]

/-- For any complex number $z \in \mathbb{C}$, the real quadratic polynomial
$X^2 - 2 (\mathrm{Re}\, z) X + \|z\|^2 \in \mathbb{R}[X]$ is monic. -/
theorem monic_quadratic_of_complex (z : ℂ) :
    (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).Monic := by
  simpa only [C_neg, neg_mul, ← sub_eq_add_neg] using
    monic_quadratic_add (-(2 * z.re)) (‖z‖ ^ 2)

/-- For any complex number $z \in \mathbb{C}$, the natural degree of
$X^2 - 2 (\mathrm{Re}\, z) X + \|z\|^2 \in \mathbb{R}[X]$ is $2$. -/
theorem natDegree_quadratic_of_complex (z : ℂ) :
    (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).natDegree = 2 := by
  simpa only [C_neg, neg_mul, ← sub_eq_add_neg] using
    natDegree_quadratic_add (-(2 * z.re)) (‖z‖ ^ 2)

/-- For any non-real complex number $z \in \mathbb{C}$ ($\mathrm{Im}\, z \neq 0$), the monic real
quadratic polynomial $X^2 - 2 (\mathrm{Re}\, z) X + \|z\|^2$ is irreducible in $\mathbb{R}[X]$. -/
theorem irreducible_quadratic_of_complex {z : ℂ} (hz : z.im ≠ 0) :
    Irreducible (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]) := by
  have hdisc : (-(2 * z.re)) ^ 2 - 4 * ‖z‖ ^ 2 < 0 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hpos : 0 < z.im ^ 2 := sq_pos_of_ne_zero hz
    linarith
  simpa only [C_neg, neg_mul, ← sub_eq_add_neg] using
    irreducible_quadratic_of_discriminant_neg hdisc

/-- If a nonzero real polynomial $P \in \mathbb{R}[X]$ vanishes at a non-real complex number
$z \in \mathbb{C}$ ($\mathrm{Im}\, z \neq 0$), then $P$ factors as
$(X^2 - 2 (\mathrm{Re}\, z) X + \|z\|^2) Q$ for some nonzero $Q \in \mathbb{R}[X]$ with
$\deg Q < \deg P$. -/
theorem exists_eq_quadratic_mul_of_aeval_eq_zero {P : ℝ[X]} (hP0 : P ≠ 0)
    {z : ℂ} (haeval : aeval z P = 0) (hzim : z.im ≠ 0) :
    ∃ Q : ℝ[X], Q ≠ 0 ∧ Q.natDegree < P.natDegree ∧
      P = (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)) * Q := by
  obtain ⟨Q, hPQ⟩ := P.quadratic_dvd_of_aeval_eq_zero_im_ne_zero haeval hzim
  have hQ0 : Q ≠ 0 := fun h0 ↦ hP0 (by rw [hPQ, h0, mul_zero])
  have hM : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).Monic :=
    monic_quadratic_of_complex z
  have hdegQ : Q.natDegree < P.natDegree := by
    have h1 := natDegree_mul hM.ne_zero hQ0
    rw [← hPQ, natDegree_quadratic_of_complex] at h1
    omega
  exact ⟨Q, hQ0, hdegQ, hPQ⟩

/-- Over any linearly ordered real closed field $R$ (in particular $R = \mathbb{R}$), every
polynomial $P \in R[X]$ of positive degree $1 \le \deg P$ factors either as $(X - c) Q$ or as
$(X^2 + b X + c) Q$ where $X^2 + b X + c$ is irreducible with negative discriminant
$b^2 - 4 c < 0$, for some $b, c \in R$ and nonzero $Q \in R[X]$ with $\deg Q < \deg P$. -/
theorem exists_eq_linear_or_quadratic_mul_of_natDegree_pos {R : Type*} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] {P : R[X]}
    (hP : 1 ≤ P.natDegree) :
    ∃ (b c : R) (Q : R[X]), Q ≠ 0 ∧ Q.natDegree < P.natDegree ∧
      (P = (X - C c) * Q ∨
        b ^ 2 - 4 * c < 0 ∧ Irreducible (X ^ 2 + C b * X + C c) ∧
          P = (X ^ 2 + C b * X + C c) * Q) := by
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree)
  obtain ⟨g, hgm, hgi, Q, hPQ⟩ := exists_monic_irreducible_dvd_of_natDegree_pos hP
  have hQ0 : Q ≠ 0 := fun h0 ↦ hP0 (by rw [hPQ, h0, mul_zero])
  rcases natDegree_eq_one_or_two_of_irreducible hgi with hg1 | hg2
  · have hg_eq : g = X - C (-g.coeff 0) := by
      have hlin := eq_X_add_C_of_degree_eq_one
        ((degree_eq_iff_natDegree_eq_of_pos Nat.zero_lt_one).mpr hg1)
      have hlc : g.leadingCoeff = 1 := hgm.leadingCoeff
      conv_lhs => rw [hlin, hlc, C_1, one_mul]
      simp [sub_eq_add_neg]
    have hdegQ : Q.natDegree < P.natDegree := by
      have hm := natDegree_mul hgm.ne_zero hQ0
      rw [← hPQ, hg1] at hm
      omega
    exact ⟨0, -g.coeff 0, Q, hQ0, hdegQ, .inl (hg_eq ▸ hPQ)⟩
  · have hg_eq : g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
      have hquad := eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le hg2.le)
      have hc2 : g.coeff 2 = 1 := by simpa only [Monic.def, leadingCoeff, hg2] using hgm
      conv_lhs => rw [hquad, hc2, C_1, one_mul]
    have hirr : Irreducible (X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0)) := hg_eq ▸ hgi
    have hdisc : g.coeff 1 ^ 2 - 4 * g.coeff 0 < 0 :=
      irreducible_quadratic_iff_discriminant_neg.mp hirr
    have hdegQ : Q.natDegree < P.natDegree := by
      have hm := natDegree_mul hgm.ne_zero hQ0
      rw [← hPQ, hg2] at hm
      omega
    exact ⟨g.coeff 1, g.coeff 0, Q, hQ0, hdegQ, .inr ⟨hdisc, hirr, hg_eq ▸ hPQ⟩⟩

/-- Every real polynomial $P \in \mathbb{R}[X]$ of odd natural degree $\deg P$ admits a real root
$c \in \mathbb{R}$. -/
theorem exists_isRoot_of_odd_natDegree_real {P : ℝ[X]} (hodd : Odd P.natDegree) :
    ∃ c : ℝ, P.IsRoot c :=
  IsRealClosed.exists_isRoot_of_odd_natDegree hodd

end ComplexAndRealClosedFactorization

end Polynomial

/-! ### Characteristic-polynomial factorizations over real closed fields -/

namespace LinearMap

open Polynomial

section OrderedCharpoly

variable {R V : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [AddCommGroup V] [Module R V] [Module.Finite R V]

/-- For any linear endomorphism $f \in \mathrm{End}_R(V)$ on a finite-dimensional vector space $V$
over a linearly ordered real closed field $R$ with $1 \le \dim_R V$, the characteristic polynomial
$\chi_f \in R[X]$ splits off either a linear factor $X - c$ or an irreducible monic quadratic
factor $X^2 + b X + c$ with $b^2 - 4 c < 0$, for some $b, c \in R$ and nonzero $Q \in R[X]$ with
$\deg Q < \dim_R V$. -/
theorem exists_charpoly_eq_linear_or_quadratic_mul (hV : 1 ≤ Module.finrank R V)
    (f : V →ₗ[R] V) :
    ∃ (b c : R) (Q : R[X]), Q ≠ 0 ∧ Q.natDegree < Module.finrank R V ∧
      (f.charpoly = (X - C c) * Q ∨
        b ^ 2 - 4 * c < 0 ∧ Irreducible (X ^ 2 + C b * X + C c) ∧
          f.charpoly = (X ^ 2 + C b * X + C c) * Q) := by
  rw [← f.charpoly_natDegree]
  exact Polynomial.exists_eq_linear_or_quadratic_mul_of_natDegree_pos
    (f.charpoly_natDegree.symm ▸ hV)

end OrderedCharpoly

section OrderFreeCharpoly

variable {R V : Type*} [Field R] [IsRealClosed R] [AddCommGroup V] [Module R V] [Module.Finite R V]

/-- Over any real closed field $R$ (with no choice of order needed), the characteristic polynomial
$\chi_f \in R[X]$ of any linear endomorphism $f$ on a finite-dimensional $R$-vector space $V$
factors into linear factors $X - r$ over its multiset of roots in $R$ times a product of monic
irreducible degree-$2$ polynomials in $R[X]$. -/
theorem exists_charpoly_eq_prod_linear_mul_quadratics (f : V →ₗ[R] V) :
    ∃ Q : Multiset R[X],
      (∀ q ∈ Q, q.Monic ∧ Irreducible q ∧ q.natDegree = 2) ∧
        f.charpoly = (f.charpoly.roots.map fun r ↦ X - C r).prod * Q.prod := by
  have hlc : C f.charpoly.leadingCoeff = 1 := by
    rw [f.charpoly_monic.leadingCoeff, C_1]
  simpa only [hlc, one_mul] using
    exists_prod_linear_mul_quadratics_of_isRealClosed f.charpoly_monic.ne_zero

/-- Over any real closed field $R$ (with no choice of order needed), for every linear endomorphism
$f$ on a finite-dimensional $R$-vector space $V$, there exists a unique multiset $Q$ of monic
irreducible degree-$2$ polynomials in $R[X]$ such that $\chi_f$ equals the product of linear
factors $X - r$ over `f.charpoly.roots` times `Q.prod`. -/
theorem existsUnique_charpoly_eq_prod_linear_mul_quadratics (f : V →ₗ[R] V) :
    ∃! Q : Multiset R[X],
      (∀ q ∈ Q, q.Monic ∧ Irreducible q ∧ q.natDegree = 2) ∧
        f.charpoly = (f.charpoly.roots.map fun r ↦ X - C r).prod * Q.prod := by
  have hlc : C f.charpoly.leadingCoeff = 1 := by
    rw [f.charpoly_monic.leadingCoeff, C_1]
  simpa only [hlc, one_mul] using
    existsUnique_prod_linear_mul_quadratics_of_isRealClosed f.charpoly_monic.ne_zero

/-- Over any real closed field $R$, for any linear endomorphism $f$ on a finite-dimensional
$R$-vector space $V$, the difference between $\dim_R V$ and the number of roots of $\chi_f$ in $R$
(counted with multiplicity) is even. -/
theorem even_finrank_sub_card_roots_charpoly (f : V →ₗ[R] V) :
    Even (Module.finrank R V - f.charpoly.roots.card) := by
  rw [← f.charpoly_natDegree]
  exact even_natDegree_sub_card_roots f.charpoly

end OrderFreeCharpoly

end LinearMap

/-! ### Odd-dimensional eigenvalues, invariant planes, and quarter-turn sharpness -/

namespace Module.End

open Polynomial

section OddDimensionAndInvariantPlanes

variable {R V : Type*} [Field R] [IsRealClosed R] [AddCommGroup V] [Module R V]

/-- Over any real closed field $R$ (in particular $R = \mathbb{R}$), every linear endomorphism
$f \in \mathrm{End}_R(V)$ on an $R$-vector space $V$ of odd finite dimension $\dim_R V$ admits an
eigenvalue $\mu \in R$. -/
theorem exists_hasEigenvalue_of_odd_finrank (hodd : Odd (Module.finrank R V)) (f : End R V) :
    ∃ μ : R, f.HasEigenvalue μ := by
  have : Module.Finite R V := Module.finite_of_finrank_pos hodd.pos
  have hdeg : Odd f.charpoly.natDegree := f.charpoly_natDegree.symm ▸ hodd
  obtain ⟨μ, hμ⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hdeg
  exact ⟨μ, (hasEigenvalue_iff_isRoot_charpoly f μ).mpr hμ⟩

/-- Over any real closed field $R$ (in particular $R = \mathbb{R}$), every linear endomorphism
$f \in \mathrm{End}_R(V)$ on an $R$-vector space $V$ of odd finite dimension $\dim_R V$ admits an
eigenvalue $\mu \in R$ and a nonzero eigenvector $v \in V$. -/
theorem exists_hasEigenvector_of_odd_finrank (hodd : Odd (Module.finrank R V)) (f : End R V) :
    ∃ (μ : R) (v : V), f.HasEigenvector μ v := by
  obtain ⟨μ, hμ⟩ := exists_hasEigenvalue_of_odd_finrank hodd f
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  exact ⟨μ, v, hv⟩

/-- Over any real closed field $R$ (with no choice of order needed), every linear endomorphism
$f \in \mathrm{End}_R(V)$ on a finite-dimensional $R$-vector space $V$ with $1 \le \dim_R V$
admits a nonzero $f$-invariant subspace $W \le V$ satisfying $1 \le \dim_R W \le 2$. -/
theorem exists_invtSubmodule_finrank_le_two [FiniteDimensional R V]
    (hV : 1 ≤ Module.finrank R V) (f : End R V) :
    ∃ W ∈ f.invtSubmodule, 1 ≤ Module.finrank R W ∧ Module.finrank R W ≤ 2 := by
  classical
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank R V)
  have hm_monic : (minpoly R f).Monic := minpoly.monic (LinearMap.isIntegral f)
  have hm_pos : 1 ≤ (minpoly R f).natDegree := minpoly.natDegree_pos (LinearMap.isIntegral f)
  obtain ⟨g, hg_monic, hg_irr, h, hmh⟩ :=
    Polynomial.exists_monic_irreducible_dvd_of_natDegree_pos hm_pos
  have hh0 : h ≠ 0 := fun h0 ↦ hm_monic.ne_zero (by rw [hmh, h0, mul_zero])
  have hg_deg12 := natDegree_eq_one_or_two_of_irreducible hg_irr
  have hh_lt : h.natDegree < (minpoly R f).natDegree := by
    have hmul := natDegree_mul hg_monic.ne_zero hh0
    rw [← hmh] at hmul
    omega
  have haeval_ne : aeval f h ≠ 0 := fun h0 ↦
    hh_lt.not_ge (natDegree_le_of_dvd (minpoly.dvd R f h0) hh0)
  have hex : ∃ x : V, (aeval f h) x ≠ 0 := by
    by_contra! hall
    exact haeval_ne (LinearMap.ext hall)
  obtain ⟨x, hx⟩ := hex
  let v : V := (aeval f h) x
  have hgv : (aeval f g) v = 0 := by
    dsimp [v]
    rw [← mul_apply_eq_comp, ← map_mul, ← hmh, minpoly.aeval, LinearMap.zero_apply]
  refine ⟨f.krylovSubmodule v, f.krylovSubmodule_mem_invtSubmodule v, ?_, ?_⟩
  · have : Nontrivial (f.krylovSubmodule v) :=
      ⟨⟨v, f.mem_krylovSubmodule_self v⟩, 0, fun heq ↦ hx (congrArg Subtype.val heq)⟩
    have hpos : 0 < Module.finrank R (f.krylovSubmodule v) := Module.finrank_pos
    omega
  · rw [f.krylovSubmodule_eq_span_fin_of_aeval_eq_zero hg_monic hgv]
    have hle : Module.finrank R
        (Submodule.span R (Set.range fun j : Fin g.natDegree ↦ (f ^ (j : ℕ)) v)) ≤
        Fintype.card (Fin g.natDegree) :=
      (finrank_span_le_card _).trans (by rw [Set.toFinset_range]; exact Finset.card_image_le)
    rw [Fintype.card_fin] at hle
    omega

end OddDimensionAndInvariantPlanes

section QuarterTurnSharpness

variable {R : Type*} [Field R] [IsRealClosed R]

/-- Over any real closed field $R$, the quarter-turn rotation `Module.End.quarterTurn R` on
$R \times R$ admits no eigenvalue $\mu \in R$. -/
theorem not_hasEigenvalue_quarterTurn (μ : R) :
    ¬ (quarterTurn R).HasEigenvalue μ := by
  rw [hasEigenvalue_iff_isRoot_charpoly, charpoly_quarterTurn,
    IsRoot.def, eval_add, eval_pow, eval_X, eval_one]
  intro h
  exact IsRealClosed.not_isSquare_neg_one ⟨μ, by linear_combination -h⟩

/-- Over any real closed field $R$, no `Module.End.quarterTurn R`-invariant subspace of
$R \times R$ has dimension $1$, witnessing that the upper bound $2$ in
`Module.End.exists_invtSubmodule_finrank_le_two` is sharp. -/
theorem finrank_ne_one_of_mem_invtSubmodule_quarterTurn
    {W : Submodule R (R × R)} (hW : W ∈ (quarterTurn R).invtSubmodule) :
    Module.finrank R W ≠ 1 := by
  intro h1
  obtain ⟨v, hv_ne, hv_span⟩ := (finrank_eq_one_iff' (K := R) (V := W)).mp h1
  obtain ⟨μ, hμ⟩ := hv_span ⟨quarterTurn R v.val, hW v.property⟩
  have hv0 : (v : R × R) ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext h0)
  have heig : quarterTurn R (v : R × R) = μ • (v : R × R) :=
    (congrArg Subtype.val hμ).symm
  exact not_hasEigenvalue_quarterTurn μ
    (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr heig, hv0⟩)

end QuarterTurnSharpness

/-- Sharpness witness on $R \times R$ over any real closed field $R$: the quarter-turn rotation
`Module.End.quarterTurn R` has characteristic polynomial $X^2 + 1$, admits no eigenvalue and no
$1$-dimensional invariant subspace, while $\top \le R \times R$ is a $2$-dimensional invariant
subspace. -/
theorem quarterTurn_invtSubmodule_sharp (R : Type*) [Field R] [IsRealClosed R] :
    (quarterTurn R).charpoly = X ^ 2 + 1 ∧
      (∀ μ : R, ¬ (quarterTurn R).HasEigenvalue μ) ∧
      (∀ W ∈ (quarterTurn R).invtSubmodule, Module.finrank R W ≠ 1) ∧
      (⊤ : Submodule R (R × R)) ∈ (quarterTurn R).invtSubmodule ∧
      Module.finrank R (⊤ : Submodule R (R × R)) = 2 := by
  refine ⟨charpoly_quarterTurn R, not_hasEigenvalue_quarterTurn,
    fun _ hW ↦ finrank_ne_one_of_mem_invtSubmodule_quarterTurn hW, by simp, ?_⟩
  rw [finrank_top, Module.finrank_prod, Module.finrank_self]

end Module.End
