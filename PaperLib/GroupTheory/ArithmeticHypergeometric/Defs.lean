module

public import Mathlib.Algebra.Polynomial.Reverse
public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.GroupTheory.ArithmeticLattice.Arithmetic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Orthogonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.Matrix.IsometryMatrices.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.Basic

import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.RingTheory.Polynomial.Cyclotomic.Reflect

/-!
# Sign-Reciprocal Polynomials, Companion Inversion Duality, and Form-Arithmetic Subgroups

This module establishes the polynomial, matrix, and group-theoretic foundations for arithmetic
hypergeometric monodromy groups:

- **Sign-reciprocal polynomials** (`Polynomial.IsSignReciprocal`): a polynomial $p \in R[X]$ is
  $\varepsilon$-reciprocal of formal degree $n$ when $\deg p \le n$ and its degree-$n$ reflection
  satisfies $p.\mathrm{reflect}(n) = \varepsilon \, p$. We establish its coefficient symmetry,
  closure under ring maps and polynomial products, leading-coefficient unit and involution laws,
  root/divisibility obstructions at $\pm 1$, the parity-and-sign rigidity theorem
  `Polynomial.IsSignReciprocal.eq_one_and_even_of_isCoprime` for coprime polynomials sharing the
  same sign $\varepsilon$ over fields of characteristic $\ne 2$, canonical sign-reciprocal families
  ($X^m - 1$, $(X - 1)^n$, $(X + 1)^n$, and cyclotomic polynomials $\Phi_m$ for $m \ge 2$), and
  concrete positive and negative separation witnesses over $\mathbb{Z}$.
- **Reversal conjugacy of inverse companion matrices**: over any commutative ring $R$, conjugating
  the explicit inverse companion matrix `Matrix.companionInv d p u` by the order-reversing
  permutation `Fin.rev` yields `Matrix.companion (d + 1) (C (↑u⁻¹ : R) * p.reflect (d + 1))`
  (`Matrix.submatrix_companionInv_rev`). Consequently, `(companionInv d p u).charpoly` equals
  $u^{-1} p.\mathrm{reflect}(d + 1)$ (`Matrix.charpoly_companionInv`) and coincides with $p$ if and
  only if $p$ is sign-reciprocal of degree $d + 1$ with sign $p(0)$
  (`Matrix.charpoly_companionInv_eq_self_iff_isSignReciprocal`).
- **Bilinear form-isometry subgroups and relative form-arithmeticity**: for any Gram matrix
  $Q \in M_\alpha(R)$, `Matrix.GeneralLinearGroup.formIsometrySubgroup Q` cuts out the subgroup of
  `GL α R` preserving $Q$ (`gᵀ * Q * g = Q`), bridging to `Matrix.isometryMatrices`,
  `TauCeti.GLOrthogonal`, `TauCeti.GLSymplecticFin`, `Matrix.SpecialLinearGroup.toGL.range` in
  symplectic rank $2$, and `Matrix.specialIsometryGroup`. For $Q \in M_\alpha(\mathbb{Z})$,
  `Matrix.GeneralLinearGroup.IsFormArithmetic Q Γ` expresses that $\Gamma \le \mathrm{Aut}(Q)$ has
  finite index in $\mathrm{Aut}(Q)$, characterized via commensurability and bridged on `Fin 2` at
  `TauCeti.JFin 1 ℤ` to `Matrix.GeneralLinearGroup.IsArithmeticSubgroup`, with positive and
  negative witnesses on `GL (Fin 2) ℤ`.

## Main declarations

- `Polynomial.IsSignReciprocal`, `Polynomial.isSignReciprocal_iff_coeff`,
  `Polynomial.IsSignReciprocal.map`, `Polynomial.IsSignReciprocal.mul`:
  sign-reciprocal polynomial predicate, coefficient symmetry, functoriality, and multiplicativity.
- `Polynomial.IsSignReciprocal.coeff_zero_eq`, `Polynomial.IsSignReciprocal.mul_self_eq_one`,
  `Polynomial.IsSignReciprocal.isUnit_coeff_zero`, `Polynomial.IsSignReciprocal.eval_one`,
  `Polynomial.IsSignReciprocal.eval_neg_one`,
  `Polynomial.IsSignReciprocal.isRoot_one_of_neg_one`,
  `Polynomial.dvd_of_isSignReciprocal_neg_one`,
  `Polynomial.IsSignReciprocal.isRoot_neg_one_of_odd`,
  `Polynomial.dvd_of_isSignReciprocal_one_of_odd`,
  `Polynomial.IsSignReciprocal.eq_one_and_even_of_isCoprime`:
  constant-term and sign consequences, evaluation symmetries at $\pm 1$, linear factor
  obstructions, and the coprime parity-and-sign rigidity theorem.
- `Polynomial.isSignReciprocal_X_pow_sub_one`, `Polynomial.isSignReciprocal_X_sub_one_pow`,
  `Polynomial.isSignReciprocal_X_add_one_pow`, `Polynomial.isSignReciprocal_cyclotomic`,
  `Polynomial.isSignReciprocal_X_sq_add_two_mul_X_add_one`,
  `Polynomial.not_isSignReciprocal_X_sq_add_X_add_two`:
  canonical sign-reciprocal polynomial families and integer separation witnesses.
- `Matrix.submatrix_companionInv_rev`, `Matrix.permutationGL_revPerm_inv_mul_companionGL_inv_mul`,
  `Matrix.charpoly_companionInv`,
  `Matrix.charpoly_companionInv_eq_self_iff_isSignReciprocal`:
  `Fin.rev` similarity between `Matrix.companionInv` and the reflected companion matrix, inverse
  companion characteristic polynomial, and sign-reciprocity equivalence.
- `Matrix.GeneralLinearGroup.formIsometrySubgroup`,
  `Matrix.GeneralLinearGroup.inv_transpose_mul_eq_mul_of_mem_formIsometrySubgroup`,
  `Matrix.GeneralLinearGroup.transpose_mul_eq_mul_inv_of_mem_formIsometrySubgroup`,
  `Matrix.GeneralLinearGroup.formIsometrySubgroup_conj`,
  `Matrix.GeneralLinearGroup.formIsometrySubgroup_one_eq_GLOrthogonal`,
  `Matrix.GeneralLinearGroup.formIsometrySubgroup_JFin_eq_GLSymplecticFin`,
  `Matrix.GeneralLinearGroup.formIsometrySubgroup_JFin_one_eq_range_toGL`,
  `Matrix.GeneralLinearGroup.comap_toGL_formIsometrySubgroup_eq_specialIsometryGroup`:
  bilinear form-isometry subgroup in `GL α R`, contragredient intertwining identities, congruence
  conjugation law, and bridges to orthogonal, symplectic, and special isometry groups.
- `Matrix.GeneralLinearGroup.IsFormArithmetic`,
  `Matrix.GeneralLinearGroup.isFormArithmetic_iff_commensurable`,
  `Matrix.GeneralLinearGroup.isFormArithmetic_self`,
  `Matrix.GeneralLinearGroup.IsFormArithmetic.neg`,
  `Matrix.GeneralLinearGroup.IsFormArithmetic.comap_conj`,
  `Matrix.GeneralLinearGroup.isFormArithmetic_JFin_one_iff_isArithmeticSubgroup`,
  `Matrix.GeneralLinearGroup.isFormArithmetic_JFin_one_formIsometrySubgroup`,
  `Matrix.GeneralLinearGroup.not_isFormArithmetic_JFin_one_bot`:
  relative form-arithmeticity in `GL α ℤ`, permanence properties, rank-2 symplectic bridge to
  `IsArithmeticSubgroup`, and `[Nontrivial]` separation witnesses.
-/

public section


open PaperLib PaperLib.Matrix
open Polynomial Matrix

/-! ### Sign-reciprocal polynomials -/

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- A polynomial $p \in R[X]$ over a semiring $R$ is sign-reciprocal of formal degree $n$ with sign
$\varepsilon \in R$ if $\deg p \le n$ and its degree-$n$ reflection satisfies
$p.\mathrm{reflect}(n) = C(\varepsilon) \, p$. -/
def IsSignReciprocal (n : ℕ) (ε : R) (p : R[X]) : Prop :=
  p.degree ≤ (n : ℕ) ∧ p.reflect n = C ε * p

/-- Definitional unfolding of `Polynomial.IsSignReciprocal`. -/
lemma isSignReciprocal_def (n : ℕ) (ε : R) (p : R[X]) :
    p.IsSignReciprocal n ε = (p.degree ≤ (n : ℕ) ∧ p.reflect n = C ε * p) :=
  (rfl)

/-- Equivalence unfolding `Polynomial.IsSignReciprocal`: a polynomial $p \in R[X]$ is
$(n, \varepsilon)$-sign-reciprocal if and only if $\deg p \le n$ and
$p.\mathrm{reflect}(n) = C(\varepsilon) \, p$. -/
@[simp, grind =]
lemma isSignReciprocal_iff {n : ℕ} {ε : R} {p : R[X]} :
    p.IsSignReciprocal n ε ↔ p.degree ≤ (n : ℕ) ∧ p.reflect n = C ε * p :=
  (Iff.rfl)

/-- A sign-reciprocal polynomial of formal degree $n$ has `degree` at most $n$. -/
theorem IsSignReciprocal.degree_le {n : ℕ} {ε : R} {p : R[X]} (h : p.IsSignReciprocal n ε) :
    p.degree ≤ (n : ℕ) :=
  h.1

/-- The degree-$n$ reflection of an $(n, \varepsilon)$-sign-reciprocal polynomial equals
`C ε * p`. -/
theorem IsSignReciprocal.reflect_eq {n : ℕ} {ε : R} {p : R[X]} (h : p.IsSignReciprocal n ε) :
    p.reflect n = C ε * p :=
  h.2

/-- A sign-reciprocal polynomial of formal degree $n$ has `natDegree` at most $n$. -/
theorem IsSignReciprocal.natDegree_le {n : ℕ} {ε : R} {p : R[X]} (h : p.IsSignReciprocal n ε) :
    p.natDegree ≤ n :=
  natDegree_le_iff_degree_le.mpr h.1

/-- Coefficient characterization of `Polynomial.IsSignReciprocal`: $p$ is $(n, \varepsilon)$-sign
reciprocal if and only if $p_k = 0$ for all $k > n$ and $p_{n-i} = \varepsilon \, p_i$ for all
$i \le n$. -/
theorem isSignReciprocal_iff_coeff {n : ℕ} {ε : R} {p : R[X]} :
    p.IsSignReciprocal n ε ↔
      (∀ k > n, p.coeff k = 0) ∧ ∀ i ≤ n, p.coeff (n - i) = ε * p.coeff i := by
  rw [isSignReciprocal_iff, degree_le_iff_coeff_zero, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  have hdeg : (∀ k : ℕ, (n : WithBot ℕ) < k → p.coeff k = 0) ↔ ∀ k > n, p.coeff k = 0 :=
    forall_congr' fun k ↦ by rw [Nat.cast_lt]
  rw [hdeg]
  refine and_congr_right fun hgt ↦ ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · have hi' := h i
    rwa [coeff_reflect, revAt_le hi, coeff_C_mul] at hi'
  · rw [coeff_reflect, coeff_C_mul]
    by_cases hi : i ≤ n
    · rw [revAt_le hi, h i hi]
    · have hlt : n < i := Nat.lt_of_not_ge hi
      rw [revAt_eq_self_of_lt hlt, hgt i hlt, mul_zero]

/-- For an $(n, \varepsilon)$-sign-reciprocal polynomial $p$ and any $i \le n$,
$p_{n-i} = \varepsilon \, p_i$. -/
theorem IsSignReciprocal.coeff_sub {n : ℕ} {ε : R} {p : R[X]} (h : p.IsSignReciprocal n ε)
    {i : ℕ} (hi : i ≤ n) : p.coeff (n - i) = ε * p.coeff i :=
  (isSignReciprocal_iff_coeff.mp h).2 i hi

/-- The zero polynomial is $(n, \varepsilon)$-sign-reciprocal for every $n$ and $\varepsilon$. -/
theorem isSignReciprocal_zero (n : ℕ) (ε : R) : (0 : R[X]).IsSignReciprocal n ε :=
  ⟨by simp, by simp⟩

/-- `Polynomial.IsSignReciprocal` is preserved along any ring homomorphism $\varphi : R \to+* S$. -/
theorem IsSignReciprocal.map {S : Type*} [Semiring S] (φ : R →+* S) {n : ℕ} {ε : R} {p : R[X]}
    (h : p.IsSignReciprocal n ε) : (p.map φ).IsSignReciprocal n (φ ε) := by
  refine ⟨degree_map_le.trans h.1, ?_⟩
  rw [reflect_map, h.2, Polynomial.map_mul, map_C]

/-- If an $(n, \varepsilon)$-sign-reciprocal polynomial $p$ satisfies `p.coeff n = 1`, then its
constant coefficient equals $\varepsilon$. -/
theorem IsSignReciprocal.coeff_zero_eq {n : ℕ} {ε : R} {p : R[X]} (h : p.IsSignReciprocal n ε)
    (hc : p.coeff n = 1) : p.coeff 0 = ε := by
  have h0 := h.coeff_sub (le_refl n)
  rwa [Nat.sub_self, hc, mul_one] at h0

/-- If an $(n, \varepsilon)$-sign-reciprocal polynomial $p$ satisfies `p.coeff n = 1`, then
$\varepsilon^2 = 1$. -/
theorem IsSignReciprocal.mul_self_eq_one {n : ℕ} {ε : R} {p : R[X]} (h : p.IsSignReciprocal n ε)
    (hc : p.coeff n = 1) : ε * ε = 1 := by
  have hn := h.coeff_sub (Nat.zero_le n)
  rw [Nat.sub_zero, hc, h.coeff_zero_eq hc] at hn
  exact hn.symm

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring, the product of an $(a, \varepsilon_1)$-sign-reciprocal polynomial
and a $(b, \varepsilon_2)$-sign-reciprocal polynomial is $(a + b, \varepsilon_1 \varepsilon_2)$-sign
reciprocal. -/
theorem IsSignReciprocal.mul {a b : ℕ} {ε₁ ε₂ : R} {p q : R[X]}
    (hp : p.IsSignReciprocal a ε₁) (hq : q.IsSignReciprocal b ε₂) :
    (p * q).IsSignReciprocal (a + b) (ε₁ * ε₂) := by
  refine ⟨(degree_mul_le p q).trans ?_, ?_⟩
  · rw [Nat.cast_add]
    exact add_le_add hp.1 hq.1
  · rw [reflect_mul p q hp.natDegree_le hq.natDegree_le, hp.2, hq.2, map_mul]
    ring

/-- Over a commutative semiring, if $p$ is $(n, \varepsilon)$-sign-reciprocal and `p.coeff n = 1`,
then `p.coeff 0` is a unit. -/
theorem IsSignReciprocal.isUnit_coeff_zero {n : ℕ} {ε : R} {p : R[X]}
    (h : p.IsSignReciprocal n ε) (hc : p.coeff n = 1) : IsUnit (p.coeff 0) := by
  rw [h.coeff_zero_eq hc]
  exact isUnit_iff_exists_inv.mpr ⟨ε, h.mul_self_eq_one hc⟩

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Evaluating an $(n, \varepsilon)$-sign-reciprocal polynomial at $1$ yields
$p(1) = \varepsilon \, p(1)$. -/
theorem IsSignReciprocal.eval_one {n : ℕ} {ε : R} {p : R[X]} (h : p.IsSignReciprocal n ε) :
    p.eval 1 = ε * p.eval 1 := by
  let : Invertible (1 : R) := invertibleOne
  have hr := eval₂_reflect_mul_pow (RingHom.id R) (1 : R) n p h.natDegree_le
  rw [invOf_one, one_pow, mul_one, eval₂_id, eval₂_id, h.reflect_eq, eval_mul, eval_C] at hr
  exact hr.symm

/-- Evaluating an $(n, \varepsilon)$-sign-reciprocal polynomial at $-1$ yields
$p(-1) = \varepsilon (-1)^n p(-1)$. -/
theorem IsSignReciprocal.eval_neg_one {n : ℕ} {ε : R} {p : R[X]} (h : p.IsSignReciprocal n ε) :
    p.eval (-1) = ε * (-1) ^ n * p.eval (-1) := by
  let : Invertible (-1 : R) := ⟨-1, by ring, by ring⟩
  have hinv : (⅟(-1 : R)) = -1 := rfl
  have hr := eval₂_reflect_mul_pow (RingHom.id R) (-1 : R) n p h.natDegree_le
  rw [hinv, eval₂_id, eval₂_id, h.reflect_eq, eval_mul, eval_C] at hr
  linear_combination -hr

/-- Over a commutative ring without zero divisors in which $2 \ne 0$, every $(n, -1)$-sign
reciprocal polynomial has $1$ as a root. -/
theorem IsSignReciprocal.isRoot_one_of_neg_one [NoZeroDivisors R] [NeZero (2 : R)]
    {n : ℕ} {p : R[X]} (h : p.IsSignReciprocal n (-1)) : p.IsRoot 1 := by
  rw [IsRoot.def]
  have he := h.eval_one
  have h2 : (2 : R) * p.eval 1 = 0 := by linear_combination he
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : R))

/-- Over a commutative ring without zero divisors in which $2 \ne 0$, $X - 1$ divides every
$(n, -1)$-sign-reciprocal polynomial. -/
theorem dvd_of_isSignReciprocal_neg_one [NoZeroDivisors R] [NeZero (2 : R)]
    {n : ℕ} {p : R[X]} (h : p.IsSignReciprocal n (-1)) : X - 1 ∣ p := by
  rw [← C_1]
  exact dvd_iff_isRoot.mpr h.isRoot_one_of_neg_one

/-- Over a commutative ring without zero divisors in which $2 \ne 0$, every $(n, 1)$-sign-reciprocal
polynomial of odd formal degree $n$ has $-1$ as a root. -/
theorem IsSignReciprocal.isRoot_neg_one_of_odd [NoZeroDivisors R] [NeZero (2 : R)]
    {n : ℕ} {p : R[X]} (hn : Odd n) (h : p.IsSignReciprocal n 1) : p.IsRoot (-1) := by
  rw [IsRoot.def]
  have he := h.eval_neg_one
  rw [hn.neg_one_pow, one_mul, neg_one_mul] at he
  have h2 : (2 : R) * p.eval (-1) = 0 := by linear_combination he
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : R))

/-- Over a commutative ring without zero divisors in which $2 \ne 0$, $X + 1$ divides every
$(n, 1)$-sign-reciprocal polynomial of odd formal degree $n$. -/
theorem dvd_of_isSignReciprocal_one_of_odd [NoZeroDivisors R] [NeZero (2 : R)]
    {n : ℕ} {p : R[X]} (hn : Odd n) (h : p.IsSignReciprocal n 1) : X + 1 ∣ p := by
  have hx : (X + 1 : R[X]) = X - C (-1) := by rw [map_neg, map_one, sub_neg_eq_add]
  rw [hx]
  exact dvd_iff_isRoot.mpr (h.isRoot_neg_one_of_odd hn)

/-- For $m \ge 1$, the binomial $X^m - 1 \in R[X]$ is $(m, -1)$-sign-reciprocal. -/
theorem isSignReciprocal_X_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    (X ^ m - 1 : R[X]).IsSignReciprocal m (-1) := by
  have h1 : (1 : R[X]).degree ≤ (m : ℕ) :=
    degree_one_le.trans (WithBot.coe_le_coe.mpr (le_trans (Nat.zero_le 1) hm))
  refine ⟨(degree_sub_le (X ^ m) 1).trans (max_le (degree_X_pow_le m) h1), ?_⟩
  rw [reflect_sub, reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero, reflect_one,
    map_neg, map_one, neg_one_mul, neg_sub]

/-- For every $n \in \mathbb{N}$, $(X - 1)^n \in R[X]$ is $(n, (-1)^n)$-sign-reciprocal. -/
theorem isSignReciprocal_X_sub_one_pow (n : ℕ) :
    ((X - 1 : R[X]) ^ n).IsSignReciprocal n ((-1) ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨degree_one_le, by simp⟩
  | succ k ih =>
    have h1 : (X - 1 : R[X]).IsSignReciprocal 1 (-1) := by
      simpa using isSignReciprocal_X_pow_sub_one (R := R) (le_refl 1)
    simpa [pow_succ] using ih.mul h1

/-- For every $n \in \mathbb{N}$, $(X + 1)^n \in R[X]$ is $(n, 1)$-sign-reciprocal. -/
theorem isSignReciprocal_X_add_one_pow (n : ℕ) :
    ((X + 1 : R[X]) ^ n).IsSignReciprocal n 1 := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨degree_one_le, by simp⟩
  | succ k ih =>
    have h1 : (X + 1 : R[X]).IsSignReciprocal 1 1 := by
      have hdeg1 : (1 : R[X]).degree ≤ (1 : ℕ) :=
        degree_one_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le 1))
      refine ⟨(degree_add_le X 1).trans (max_le degree_X_le hdeg1), ?_⟩
      rw [reflect_add, reflect_one_X, reflect_one, pow_one, map_one, one_mul, add_comm]
    simpa [pow_succ] using ih.mul h1

/-- For $m \ne 1$, the $m$-th cyclotomic polynomial $\Phi_m \in R[X]$ over any commutative ring $R$
is $(\varphi(m), 1)$-sign-reciprocal (palindromic). -/
theorem isSignReciprocal_cyclotomic {m : ℕ} (hm : m ≠ 1) :
    (Polynomial.cyclotomic m R).IsSignReciprocal m.totient 1 := by
  refine ⟨degree_le_of_natDegree_le Polynomial.natDegree_cyclotomic_le, ?_⟩
  rw [Polynomial.reflect_cyclotomic hm, map_one, one_mul]

end CommRing

section Field

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- **Parity and sign rigidity for coprime sign-reciprocal polynomials**: over a field $K$ of
characteristic different from $2$, if $f, g \in K[X]$ are coprime $(d + 1, \varepsilon)$-sign
reciprocal polynomials (with the same sign $\varepsilon$) and $f$ is monic of degree $d + 1$, then
$\varepsilon = 1$ and $d + 1$ is even. -/
theorem IsSignReciprocal.eq_one_and_even_of_isCoprime {d : ℕ} {ε : K} {f g : K[X]}
    (hcop : IsCoprime f g) (hf_monic : f.Monic) (hf_deg : f.degree = (d + 1 : ℕ))
    (hf : f.IsSignReciprocal (d + 1) ε) (hg : g.IsSignReciprocal (d + 1) ε) :
    ε = 1 ∧ Even (d + 1) := by
  have hfc : f.coeff (d + 1) = 1 := by
    rw [← natDegree_eq_of_degree_eq_some hf_deg, coeff_natDegree, hf_monic.leadingCoeff]
  have hε_sq : ε * ε = 1 := hf.mul_self_eq_one hfc
  have hε : ε = 1 := by
    rcases mul_self_eq_one_iff.mp hε_sq with h1 | hneg1
    · exact h1
    · subst hneg1
      have hdf : X - 1 ∣ f := dvd_of_isSignReciprocal_neg_one hf
      have hdg : X - 1 ∣ g := dvd_of_isSignReciprocal_neg_one hg
      have hu : IsUnit (X - 1 : K[X]) := hcop.isUnit_of_dvd' hdf hdg
      have hx : (X - 1 : K[X]) = X - C 1 := by rw [map_one]
      have hdeg1 : (X - 1 : K[X]).degree = 1 := by rw [hx, degree_X_sub_C]
      exact absurd (degree_eq_zero_of_isUnit hu) (by rw [hdeg1]; decide)
  refine ⟨hε, ?_⟩
  subst hε
  by_contra hnot_even
  have hodd : Odd (d + 1) := Nat.not_even_iff_odd.mp hnot_even
  have hdf : X + 1 ∣ f := dvd_of_isSignReciprocal_one_of_odd hodd hf
  have hdg : X + 1 ∣ g := dvd_of_isSignReciprocal_one_of_odd hodd hg
  have hu : IsUnit (X + 1 : K[X]) := hcop.isUnit_of_dvd' hdf hdg
  have hx : (X + 1 : K[X]) = X - C (-1) := by rw [map_neg, map_one, sub_neg_eq_add]
  have hdeg1 : (X + 1 : K[X]).degree = 1 := by rw [hx, degree_X_sub_C]
  exact absurd (degree_eq_zero_of_isUnit hu) (by rw [hdeg1]; decide)

end Field

section IntWitnesses

/-- Concrete positive separation witness over $\mathbb{Z}$: the quadratic $X^2 + 2X + 1$ is
$(2, 1)$-sign-reciprocal. -/
theorem isSignReciprocal_X_sq_add_two_mul_X_add_one :
    (X ^ 2 + 2 * X + 1 : ℤ[X]).IsSignReciprocal 2 1 := by
  have heq : (X ^ 2 + 2 * X + 1 : ℤ[X]) = (X + 1) ^ 2 := by ring
  rw [heq]
  exact isSignReciprocal_X_add_one_pow 2

/-- Concrete negative separation witness over $\mathbb{Z}$: the monic quadratic $X^2 + X + 2$ is
not $(2, \varepsilon)$-sign-reciprocal for any $\varepsilon \in \mathbb{Z}$. -/
theorem not_isSignReciprocal_X_sq_add_X_add_two (ε : ℤ) :
    ¬ (X ^ 2 + X + 2 : ℤ[X]).IsSignReciprocal 2 ε := by
  intro h
  have h0 := h.coeff_sub (by decide : 0 ≤ 2)
  have h2 := h.coeff_sub (by decide : 2 ≤ 2)
  have hx0 : (X : ℤ[X]).coeff 0 = 0 := coeff_X_zero
  have hx2 : (X : ℤ[X]).coeff 2 = 0 := coeff_X_of_ne_one (by decide)
  have hc0 : (X ^ 2 + X + 2 : ℤ[X]).coeff 0 = 2 := by simp [coeff_X_pow, hx0]
  have hc2 : (X ^ 2 + X + 2 : ℤ[X]).coeff 2 = 1 := by simp [coeff_X_pow, hx2]
  rw [Nat.sub_zero, hc2, hc0] at h0
  rw [Nat.sub_self, hc0, hc2, mul_one] at h2
  omega

end IntWitnesses

end Polynomial

/-! ### Reversal conjugacy of inverse companion matrices -/

namespace Matrix

section CompanionInvReversal

variable {R : Type*} [CommRing R]

/-- Conjugating `Matrix.companionInv d p u` by the order-reversing involution `Fin.rev` on
`Fin (d + 1)` yields the Frobenius companion matrix of `C (↑u⁻¹ : R) * p.reflect (d + 1)` whenever
`p.coeff (d + 1) = 1`. -/
theorem submatrix_companionInv_rev {d : ℕ} {p : R[X]} {u : Rˣ} (hp : p.coeff (d + 1) = 1) :
    (companionInv d p u).submatrix Fin.rev Fin.rev =
      companion (d + 1) (C (↑u⁻¹ : R) * p.reflect (d + 1)) := by
  ext i j
  rw [submatrix_apply, companionInv_apply, companion_apply]
  by_cases hj : j.val + 1 < d + 1
  · have hjrev : j.rev.val ≠ 0 := by rw [Fin.val_rev]; omega
    rw [ite_eq_right hjrev, ite_eq_left hj]
    have hcond : (i.rev.val + 1 = j.rev.val) = (i.val = j.val + 1) :=
      propext (by rw [Fin.val_rev, Fin.val_rev]; omega)
    exact ite_congr hcond (fun _ ↦ rfl) (fun _ ↦ rfl)
  · have hjrev : j.rev.val = 0 := by rw [Fin.val_rev]; omega
    rw [ite_eq_left hjrev, ite_eq_right hj, coeff_C_mul, coeff_reflect]
    have hirev : i.rev.val < d ↔ 0 < i.val := by rw [Fin.val_rev]; omega
    by_cases hi : i.rev.val < d
    · rw [ite_eq_left hi, revAt_le (Nat.le_of_lt i.isLt)]
      have hsub : d + 1 - i.val = i.rev.val + 1 := by rw [Fin.val_rev]; omega
      rw [hsub]
      ring
    · have hi0 : i.val = 0 := by
        have := hirev.not.mp hi
        omega
      rw [ite_eq_right hi, hi0, revAt_le (Nat.zero_le _), Nat.sub_zero, hp, mul_one]

/-- Conjugating `(Matrix.companionGL d p hp0)⁻¹` in `GL (Fin (d + 1)) R` by the order-reversing
permutation matrix `TauCeti.permutationGL Fin.revPerm` yields the companion matrix of
`C (↑hp0.unit⁻¹ : R) * p.reflect (d + 1)` whenever `p.coeff (d + 1) = 1`. -/
theorem permutationGL_revPerm_inv_mul_companionGL_inv_mul {d : ℕ} {p : R[X]}
    (hp0 : IsUnit (p.coeff 0)) (hp : p.coeff (d + 1) = 1) :
    (TauCeti.permutationGL (k := R) Fin.revPerm)⁻¹ * (companionGL d p hp0)⁻¹ *
      TauCeti.permutationGL (k := R) Fin.revPerm =
      companionGL d (C (↑hp0.unit⁻¹ : R) * p.reflect (d + 1))
        (by
          rw [coeff_C_mul, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero, hp, mul_one]
          exact hp0.unit⁻¹.isUnit) := by
  ext i j
  rw [TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply, coe_companionGL_inv,
    coe_companionGL, ← submatrix_companionInv_rev hp]
  rfl

/-- If $p \in R[X]$ satisfies `p.coeff (d + 1) = 1`, `p.degree ≤ d + 1`, and `p.coeff 0 = u` for a
unit `u : Rˣ`, then the characteristic polynomial of `Matrix.companionInv d p u` equals
`C (↑u⁻¹ : R) * p.reflect (d + 1)`. -/
theorem charpoly_companionInv {d : ℕ} {p : R[X]} (hp : p.coeff (d + 1) = 1)
    (hdeg : p.degree ≤ (d + 1 : ℕ)) (u : Rˣ) (hu : p.coeff 0 = u) :
    (companionInv d p u).charpoly = C (↑u⁻¹ : R) * p.reflect (d + 1) := by
  have hre : (companionInv d p u).submatrix Fin.rev Fin.rev =
      reindex Fin.revPerm Fin.revPerm (companionInv d p u) := rfl
  rw [← charpoly_reindex Fin.revPerm (companionInv d p u), ← hre, submatrix_companionInv_rev hp]
  refine charpoly_companion_of_coeff ?_ ?_
  · rw [coeff_C_mul, coeff_reflect_self, hu, Units.inv_mul]
  · refine (degree_mul_le _ _).trans ?_
    have hdeg_refl : (p.reflect (d + 1)).degree ≤ (d + 1 : ℕ) :=
      degree_le_of_natDegree_le (natDegree_reflect_le_of_natDegree_le
        (natDegree_le_iff_degree_le.mpr hdeg))
    exact (add_le_add degree_C_le hdeg_refl).trans (by simp)

/-- Under `p.coeff (d + 1) = 1`, `p.degree ≤ d + 1`, and `p.coeff 0 = u`, the characteristic
polynomial of `Matrix.companionInv d p u` coincides with $p$ if and only if $p$ is
$(d + 1, p(0))$-sign-reciprocal. -/
theorem charpoly_companionInv_eq_self_iff_isSignReciprocal {d : ℕ} {p : R[X]}
    (hp : p.coeff (d + 1) = 1) (hdeg : p.degree ≤ (d + 1 : ℕ)) (u : Rˣ) (hu : p.coeff 0 = u) :
    (companionInv d p u).charpoly = p ↔ p.IsSignReciprocal (d + 1) (p.coeff 0) := by
  rw [charpoly_companionInv hp hdeg u hu, isSignReciprocal_iff, and_iff_right hdeg, hu]
  constructor
  · intro h
    calc p.reflect (d + 1)
        = C (u : R) * (C (↑u⁻¹ : R) * p.reflect (d + 1)) := by
          rw [← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul]
      _ = C (u : R) * p := by rw [h]
  · intro h
    rw [h, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul]

end CompanionInvReversal

/-! ### Bilinear form-isometry subgroups and relative form-arithmeticity -/

namespace GeneralLinearGroup

section FormIsometry

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]

/-- The subgroup of `GL α R` consisting of invertible matrices preserving the bilinear form with
Gram matrix `Q : Matrix α α R`, i.e. satisfying `gᵀ * Q * g = Q`. -/
def formIsometrySubgroup (Q : Matrix α α R) : Subgroup (GL α R) where
  carrier := {g : GL α R | (g : Matrix α α R) ∈ Matrix.isometryMatrices Q}
  one_mem' := Submonoid.one_mem (Matrix.isometryMatrices Q)
  mul_mem' {g h} hg hh := Submonoid.mul_mem (Matrix.isometryMatrices Q) hg hh
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq, Matrix.mem_isometryMatrices] at hg ⊢
    calc ((g⁻¹ : GL α R) : Matrix α α R)ᵀ * Q * ((g⁻¹ : GL α R) : Matrix α α R)
        = ((g⁻¹ : GL α R) : Matrix α α R)ᵀ *
            ((g : Matrix α α R)ᵀ * Q * (g : Matrix α α R)) * ((g⁻¹ : GL α R) : Matrix α α R) := by
          rw [hg]
      _ = ((g : Matrix α α R) * ((g⁻¹ : GL α R) : Matrix α α R))ᵀ * Q *
            ((g : Matrix α α R) * ((g⁻¹ : GL α R) : Matrix α α R)) := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Q := by rw [Units.mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Carrier unfolding of `Matrix.GeneralLinearGroup.formIsometrySubgroup` via
`Matrix.isometryMatrices`. -/
lemma formIsometrySubgroup_def (Q : Matrix α α R) :
    (formIsometrySubgroup Q : Set (GL α R)) =
      {g : GL α R | (g : Matrix α α R) ∈ Matrix.isometryMatrices Q} :=
  (rfl)

/-- An element `g : GL α R` belongs to `formIsometrySubgroup Q` if and only if its underlying matrix
belongs to `Matrix.isometryMatrices Q`. -/
theorem mem_formIsometrySubgroup_iff_isometryMatrices {Q : Matrix α α R} {g : GL α R} :
    g ∈ formIsometrySubgroup Q ↔ (g : Matrix α α R) ∈ Matrix.isometryMatrices Q :=
  (Iff.rfl)

/-- Membership characterization for `Matrix.GeneralLinearGroup.formIsometrySubgroup`: an invertible
matrix `g : GL α R` preserves the Gram matrix `Q` if and only if `gᵀ * Q * g = Q`. -/
@[simp, grind =]
theorem mem_formIsometrySubgroup_iff {Q : Matrix α α R} {g : GL α R} :
    g ∈ formIsometrySubgroup Q ↔ (g : Matrix α α R)ᵀ * Q * (g : Matrix α α R) = Q := by
  rw [mem_formIsometrySubgroup_iff_isometryMatrices, Matrix.mem_isometryMatrices]

/-- Contragredient intertwining identity: if `g ∈ formIsometrySubgroup Q`, then
`(g⁻¹)ᵀ * Q = Q * g`. -/
theorem inv_transpose_mul_eq_mul_of_mem_formIsometrySubgroup {Q : Matrix α α R} {g : GL α R}
    (hg : g ∈ formIsometrySubgroup Q) :
    ((g⁻¹ : GL α R) : Matrix α α R)ᵀ * Q = Q * (g : Matrix α α R) := by
  have hg' : (g : Matrix α α R)ᵀ * Q * (g : Matrix α α R) = Q := mem_formIsometrySubgroup_iff.mp hg
  calc ((g⁻¹ : GL α R) : Matrix α α R)ᵀ * Q
      = ((g⁻¹ : GL α R) : Matrix α α R)ᵀ * ((g : Matrix α α R)ᵀ * Q * (g : Matrix α α R)) := by
        rw [hg']
    _ = ((g : Matrix α α R) * ((g⁻¹ : GL α R) : Matrix α α R))ᵀ * Q * (g : Matrix α α R) := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = Q * (g : Matrix α α R) := by
        rw [Units.mul_inv, transpose_one, Matrix.one_mul]

/-- Right-inverse intertwining identity: if `g ∈ formIsometrySubgroup Q`, then
`gᵀ * Q = Q * g⁻¹`. -/
theorem transpose_mul_eq_mul_inv_of_mem_formIsometrySubgroup {Q : Matrix α α R} {g : GL α R}
    (hg : g ∈ formIsometrySubgroup Q) :
    (g : Matrix α α R)ᵀ * Q = Q * ((g⁻¹ : GL α R) : Matrix α α R) := by
  simpa only [inv_inv] using inv_transpose_mul_eq_mul_of_mem_formIsometrySubgroup (inv_mem hg)

/-- Negating the Gram matrix leaves `formIsometrySubgroup` unchanged. -/
@[simp]
theorem formIsometrySubgroup_neg (Q : Matrix α α R) :
    formIsometrySubgroup (-Q) = formIsometrySubgroup Q := by
  ext g
  simp only [mem_formIsometrySubgroup_iff, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- Any isometry of `Q` is also an isometry of every scalar multiple `c • Q`. -/
theorem le_formIsometrySubgroup_smul (c : R) (Q : Matrix α α R) :
    formIsometrySubgroup Q ≤ formIsometrySubgroup (c • Q) := by
  intro g hg
  rw [mem_formIsometrySubgroup_iff] at hg ⊢
  rw [Matrix.mul_smul, Matrix.smul_mul, hg]

/-- Scaling the Gram matrix `Q` by a unit `c` preserves `formIsometrySubgroup`. -/
theorem formIsometrySubgroup_smul_of_isUnit {c : R} (hc : IsUnit c) (Q : Matrix α α R) :
    formIsometrySubgroup (c • Q) = formIsometrySubgroup Q := by
  refine le_antisymm (fun g hg ↦ ?_) (le_formIsometrySubgroup_smul c Q)
  obtain ⟨u, rfl⟩ := hc
  have hle := le_formIsometrySubgroup_smul (↑u⁻¹ : R) ((u : R) • Q) hg
  rwa [smul_smul, Units.inv_mul, one_smul] at hle

/-- Base change along a ring homomorphism `φ : R →+* S` maps `formIsometrySubgroup Q` into
`formIsometrySubgroup (Q.map φ)`. -/
theorem map_mem_formIsometrySubgroup {S : Type*} [CommRing S] (φ : R →+* S) {Q : Matrix α α R}
    {g : GL α R} (hg : g ∈ formIsometrySubgroup Q) :
    map φ g ∈ formIsometrySubgroup (Q.map φ) :=
  Matrix.map_mem_isometryMatrices_map φ hg

/-- Congruence transformation `Q ↦ Pᵀ * Q * P` by `P : GL α R` pulls `formIsometrySubgroup Q` back
along inner conjugation `MulAut.conj P`. -/
theorem formIsometrySubgroup_conj (P : GL α R) (Q : Matrix α α R) :
    formIsometrySubgroup ((P : Matrix α α R)ᵀ * Q * (P : Matrix α α R)) =
      (formIsometrySubgroup Q).comap (MulAut.conj P).toMonoidHom := by
  ext g
  rw [mem_formIsometrySubgroup_iff, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, mem_formIsometrySubgroup_iff]
  have hlhs : ((P * g * P⁻¹ : GL α R) : Matrix α α R)ᵀ * Q *
      ((P * g * P⁻¹ : GL α R) : Matrix α α R) =
      ((P⁻¹ : GL α R) : Matrix α α R)ᵀ *
        ((g : Matrix α α R)ᵀ * ((P : Matrix α α R)ᵀ * Q * (P : Matrix α α R)) *
          (g : Matrix α α R)) * ((P⁻¹ : GL α R) : Matrix α α R) := by
    simp only [Units.val_mul, transpose_mul, Matrix.mul_assoc]
  rw [hlhs]
  constructor
  · intro h
    rw [h]
    calc ((P⁻¹ : GL α R) : Matrix α α R)ᵀ * ((P : Matrix α α R)ᵀ * Q * (P : Matrix α α R)) *
            ((P⁻¹ : GL α R) : Matrix α α R)
        = ((P : Matrix α α R) * ((P⁻¹ : GL α R) : Matrix α α R))ᵀ * Q *
            ((P : Matrix α α R) * ((P⁻¹ : GL α R) : Matrix α α R)) := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Q := by rw [Units.mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]
  · intro h
    set M := (g : Matrix α α R)ᵀ * ((P : Matrix α α R)ᵀ * Q * (P : Matrix α α R)) *
      (g : Matrix α α R)
    calc M = ((P⁻¹ : GL α R) * P : Matrix α α R)ᵀ * M * ((P⁻¹ : GL α R) * P : Matrix α α R) := by
          rw [Units.inv_mul, transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = (P : Matrix α α R)ᵀ *
            (((P⁻¹ : GL α R) : Matrix α α R)ᵀ * M * ((P⁻¹ : GL α R) : Matrix α α R)) *
            (P : Matrix α α R) := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = (P : Matrix α α R)ᵀ * Q * (P : Matrix α α R) := by rw [h]

/-- The form-isometry subgroup of the identity Gram matrix `1` is `TauCeti.GLOrthogonal α R`. -/
@[simp]
theorem formIsometrySubgroup_one_eq_GLOrthogonal :
    formIsometrySubgroup (1 : Matrix α α R) = TauCeti.GLOrthogonal α R := by
  ext g
  rw [mem_formIsometrySubgroup_iff, Matrix.mul_one, TauCeti.GLOrthogonal.mem_iff]

/-- The form-isometry subgroup of the standard `Fin (m + m)` alternating form `TauCeti.JFin m R` is
`TauCeti.GLSymplecticFin m R`. -/
@[simp]
theorem formIsometrySubgroup_JFin_eq_GLSymplecticFin (m : ℕ) :
    formIsometrySubgroup (TauCeti.JFin m R) = TauCeti.GLSymplecticFin m R := by
  ext g
  rw [mem_formIsometrySubgroup_iff, TauCeti.GLSymplecticFin.mem_iff']

/-- In rank $2$, the form-isometry subgroup of `TauCeti.JFin 1 R` coincides with the image of
`SL(Fin 2, R)` in `GL (Fin 2) R`. -/
theorem formIsometrySubgroup_JFin_one_eq_range_toGL :
    formIsometrySubgroup (TauCeti.JFin 1 R) =
      (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := R)).range := by
  rw [formIsometrySubgroup_JFin_eq_GLSymplecticFin,
    Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
  refine le_antisymm (fun g hg ↦ ?_) (fun g hg ↦ ?_)
  · rw [MonoidHom.mem_ker, Units.ext_iff, val_det_apply, Units.val_one]
    exact TauCeti.GLSymplecticFin.det_eq_one ⟨g, hg⟩
  · rw [MonoidHom.mem_ker, Units.ext_iff, val_det_apply, Units.val_one, Matrix.det_fin_two] at hg
    rw [TauCeti.GLSymplecticFin.mem_iff']
    have hJ : TauCeti.JFin 1 R = Matrix.of ![![0, -1], ![1, 0]] := by
      have e0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by
        rw [Equiv.symm_apply_eq]; rfl
      have e1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by
        rw [Equiv.symm_apply_eq]; rfl
      rw [TauCeti.JFin_eq_submatrix]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [e0, e1, Matrix.J, Matrix.fromBlocks]
    rw [hJ]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination -hg
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hg
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Pulling `formIsometrySubgroup Q` back along `Matrix.SpecialLinearGroup.toGL` recovers
`Matrix.specialIsometryGroup Q (RingHom.id R)`. -/
@[simp]
theorem comap_toGL_formIsometrySubgroup_eq_specialIsometryGroup (Q : Matrix α α R) :
    (formIsometrySubgroup Q).comap Matrix.SpecialLinearGroup.toGL =
      Matrix.specialIsometryGroup Q (RingHom.id R) := by
  ext g
  simp [Subgroup.mem_comap, mem_formIsometrySubgroup_iff, Matrix.mem_specialIsometryGroup_iff]

end FormIsometry

section FormArithmetic

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A subgroup `Γ ≤ GL α ℤ` is form-arithmetic relative to an integral Gram matrix
`Q : Matrix α α ℤ` if `Γ ≤ formIsometrySubgroup Q` and `Γ` has finite index in
`formIsometrySubgroup Q`. -/
def IsFormArithmetic (Q : Matrix α α ℤ) (Γ : Subgroup (GL α ℤ)) : Prop :=
  Γ ≤ formIsometrySubgroup Q ∧ (Γ.subgroupOf (formIsometrySubgroup Q)).FiniteIndex

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.IsFormArithmetic`. -/
lemma isFormArithmetic_def (Q : Matrix α α ℤ) (Γ : Subgroup (GL α ℤ)) :
    IsFormArithmetic Q Γ =
      (Γ ≤ formIsometrySubgroup Q ∧ (Γ.subgroupOf (formIsometrySubgroup Q)).FiniteIndex) :=
  (rfl)

/-- Equivalence unfolding `Matrix.GeneralLinearGroup.IsFormArithmetic`: a subgroup `Γ ≤ GL α ℤ` is
form-arithmetic relative to `Q` if and only if `Γ ≤ formIsometrySubgroup Q` and `Γ` has finite
index in `formIsometrySubgroup Q`. -/
@[simp, grind =]
theorem isFormArithmetic_iff {Q : Matrix α α ℤ} {Γ : Subgroup (GL α ℤ)} :
    IsFormArithmetic Q Γ ↔
      Γ ≤ formIsometrySubgroup Q ∧ (Γ.subgroupOf (formIsometrySubgroup Q)).FiniteIndex :=
  (Iff.rfl)

/-- `Γ` is form-arithmetic relative to `Q` if and only if `Γ ≤ formIsometrySubgroup Q` and `Γ` is
commensurable with `formIsometrySubgroup Q` in `GL α ℤ`. -/
theorem isFormArithmetic_iff_commensurable {Q : Matrix α α ℤ} {Γ : Subgroup (GL α ℤ)} :
    IsFormArithmetic Q Γ ↔
      Γ ≤ formIsometrySubgroup Q ∧ Γ.Commensurable (formIsometrySubgroup Q) := by
  rw [isFormArithmetic_iff]
  refine and_congr_right fun hle ↦ ⟨fun hfin ↦ ?_, fun hcomm ↦ ?_⟩
  · refine ⟨⟨hfin.index_ne_zero⟩, ⟨by simp [Subgroup.relIndex_eq_one.mpr hle]⟩⟩
  · have := hcomm.1
    exact Subgroup.IsFiniteRelIndex.to_finiteIndex_subgroupOf

/-- The full integral form-isometry subgroup `formIsometrySubgroup Q` is form-arithmetic relative to
`Q`. -/
theorem isFormArithmetic_self (Q : Matrix α α ℤ) :
    IsFormArithmetic Q (formIsometrySubgroup Q) := by
  rw [isFormArithmetic_iff, Subgroup.subgroupOf_self]
  exact ⟨le_rfl, inferInstance⟩

/-- Relative form-arithmeticity is invariant under negating the Gram matrix `Q`. -/
theorem IsFormArithmetic.neg {Q : Matrix α α ℤ} {Γ : Subgroup (GL α ℤ)}
    (h : IsFormArithmetic Q Γ) : IsFormArithmetic (-Q) Γ := by
  rwa [isFormArithmetic_iff, formIsometrySubgroup_neg]

/-- Relative form-arithmeticity pulls back under integral congruence `Q ↦ Pᵀ * Q * P` for
`P : GL α ℤ`. -/
theorem IsFormArithmetic.comap_conj (P : GL α ℤ) {Q : Matrix α α ℤ} {Γ : Subgroup (GL α ℤ)}
    (h : IsFormArithmetic Q Γ) :
    IsFormArithmetic ((P : Matrix α α ℤ)ᵀ * Q * (P : Matrix α α ℤ))
      (Γ.comap (MulAut.conj P).toMonoidHom) := by
  rw [isFormArithmetic_iff_commensurable] at h ⊢
  rw [formIsometrySubgroup_conj]
  refine ⟨Subgroup.comap_mono h.1, ?_⟩
  simpa only [Subgroup.comap_equiv_eq_map_symm, MulEquiv.toMonoidHom_eq_coe] using
    h.2.map (MulAut.conj P).symm.toMonoidHom

/-- On `GL (Fin 2) ℤ`, relative form-arithmeticity with respect to the standard alternating form
`TauCeti.JFin 1 ℤ` is equivalent to lying in `(SpecialLinearGroup.toGL).range` and being an
arithmetic subgroup of `GL (Fin 2) ℤ`. -/
theorem isFormArithmetic_JFin_one_iff_isArithmeticSubgroup {Γ : Subgroup (GL (Fin 2) ℤ)} :
    IsFormArithmetic (TauCeti.JFin 1 ℤ) Γ ↔
      Γ ≤ (Matrix.SpecialLinearGroup.toGL).range ∧ IsArithmeticSubgroup Γ := by
  rw [isFormArithmetic_iff_commensurable, formIsometrySubgroup_JFin_one_eq_range_toGL]
  refine and_congr_right fun _ ↦ ?_
  rw [isArithmeticSubgroup_iff]
  have hid : (map (Int.castRingHom ℤ) : GL (Fin 2) ℤ →* GL (Fin 2) ℤ).range = ⊤ := by
    rw [RingHom.ext_int (Int.castRingHom ℤ) (RingHom.id ℤ), map_id]
    exact MonoidHom.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
  rw [hid]
  have htop : (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := ℤ)).range.Commensurable ⊤ :=
    Subgroup.Commensurable.top_right_iff.mpr Matrix.SpecialLinearGroup.instFiniteIndexRangeToGLInt
  exact ⟨fun h ↦ h.trans htop, fun h ↦ h.trans htop.symm⟩

/-- Concrete positive witness on `GL (Fin 2) ℤ`: `formIsometrySubgroup (TauCeti.JFin 1 ℤ)` is
form-arithmetic relative to `TauCeti.JFin 1 ℤ`. -/
theorem isFormArithmetic_JFin_one_formIsometrySubgroup :
    IsFormArithmetic (TauCeti.JFin 1 ℤ) (formIsometrySubgroup (TauCeti.JFin 1 ℤ)) :=
  isFormArithmetic_self _

/-- Concrete negative witness on `GL (Fin 2) ℤ`: the trivial subgroup `⊥` is not form-arithmetic
relative to `TauCeti.JFin 1 ℤ`. -/
theorem not_isFormArithmetic_JFin_one_bot :
    ¬ IsFormArithmetic (TauCeti.JFin 1 ℤ) ⊥ := by
  rw [isFormArithmetic_JFin_one_iff_isArithmeticSubgroup]
  rintro ⟨_, h⟩
  exact not_isArithmeticSubgroup_bot_fin_two h

end FormArithmetic

end GeneralLinearGroup

end Matrix
