module

public import PaperLib.Combinatorics.SimplePolytope.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative

import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector

/-!
# Face Vectors, `f`-, `h`-, and Bivariate `H`-Polynomials of Simple Polytopes

Enumerative face-polynomial invariants of combinatorial simple polytopes: face vectors (`fVector`),
`f`-polynomials (`fPoly`), `h`-vectors and `h`-polynomials (`hVector`, `hPoly`), degree-`n`
bivariate homogenization (`homogenizePoly`), homogeneous bivariate `H`-polynomials (`biHPoly`) and
their ring evaluations (`evalBiHPoly`), Dehn–Sommerville reciprocity via
`PreAbstractSimplicialComplex.IsEulerianSphere`, combinatorial invariance, Cartesian product
multiplicativity, standard interval/cube/simplex formulas, and Buchstaber's boundary derivative
identities `(∂_α + ∂_t) H(P) = ∑_F H(G_F)`.

## Main declarations

- `homogenizePoly`, `homogenizePoly_mul`, `rename_swap_homogenizePoly_of_palindromic`,
  `pderiv_add_pderiv_homogenizePoly`: bivariate homogenization of degree-bounded integer
  polynomials, swap symmetry, and Buchstaber's total derivative operator `∂_α + ∂_t`.
- `CombPolytope.fVector`, `CombPolytope.fPoly`, `CombPolytope.hPoly`, `CombPolytope.hVector`,
  `CombPolytope.fPoly_eq_hPoly_comp_add_one`, `CombPolytope.hPoly_eq_fPoly_comp_sub_one`,
  `CombPolytope.hPoly_eval_one_eq_fVector_zero`: face counts and univariate `f`/`h`-polynomials.
- `CombPolytope.biHPoly`, `CombPolytope.biHPoly_eq_sum_fVector`, `CombPolytope.evalBiHPoly`,
  `CombPolytope.evalBiHPoly_eq_sum_hVector`, `CombPolytope.evalBiHPoly_eq_sum_fVector`:
  homogeneous bivariate `H`-polynomial and its evaluation in any commutative ring.
- `CombPolytope.IsSimpleCombPolytope.hVector_sub_eq`,
  `CombPolytope.IsSimpleCombPolytope.hPoly_reciprocal`,
  `CombPolytope.IsSimpleCombPolytope.biHPoly_swap`,
  `CombPolytope.IsSimpleCombPolytope.evalBiHPoly_swap`: Dehn–Sommerville reciprocity.
- `CombPolytope.IsCombEquiv.fVector_eq`, `CombPolytope.IsCombEquiv.fPoly_eq`,
  `CombPolytope.IsCombEquiv.hPoly_eq`, `CombPolytope.IsCombEquiv.hVector_eq`,
  `CombPolytope.IsCombEquiv.biHPoly_eq`, `CombPolytope.IsCombEquiv.evalBiHPoly_eq`,
  `CombPolytope.fPoly_prod`, `CombPolytope.hPoly_prod`, `CombPolytope.biHPoly_prod`,
  `CombPolytope.evalBiHPoly_prod`: equivalence invariance and product multiplicativity.
- `CombPolytope.fPoly_intervalCombPolytope`, `CombPolytope.hPoly_intervalCombPolytope`,
  `CombPolytope.fPoly_cubeCombPolytope`, `CombPolytope.hPoly_cubeCombPolytope`,
  `CombPolytope.biHPoly_cubeCombPolytope`, `CombPolytope.evalBiHPoly_cubeCombPolytope`,
  `CombPolytope.X_mul_fPoly_simplexCombPolytope`, `CombPolytope.hPoly_simplexCombPolytope`,
  `CombPolytope.hVector_simplexCombPolytope`, `CombPolytope.hPoly_simplexCombPolytope_sub_one`:
  standard interval, hypercube, and simplex formulas.
- `CombPolytope.IsSimpleCombPolytope.sum_fPoly_face_singleton`,
  `CombPolytope.IsSimpleCombPolytope.sum_hPoly_face_singleton`,
  `CombPolytope.IsSimpleCombPolytope.pderiv_add_pderiv_biHPoly`: Buchstaber's boundary derivative
  relations.
-/

public section

/-! ### 1. Bivariate homogenization of univariate integer polynomials -/

section Homogenization

open Polynomial

/-- Coefficient of a product of integer polynomials bounded in `natDegree` by `m` and `n`. -/
theorem coeff_mul_eq_sum_range {m n : ℕ} {p q : Polynomial ℤ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) (k : ℕ) :
    (p * q).coeff k =
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (n + 1),
        if a + b = k then p.coeff a * q.coeff b else 0 := by
  have hprod :
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (n + 1),
          (if a + b = k then p.coeff a * q.coeff b else 0) =
        ∑ x ∈ (Finset.range (m + 1) ×ˢ Finset.range (n + 1)).filter
            (fun x : ℕ × ℕ ↦ x.1 + x.2 = k),
          p.coeff x.1 * q.coeff x.2 := by
    rw [← Finset.sum_product', Finset.sum_filter]
  rw [Polynomial.coeff_mul, hprod]
  symm
  refine Finset.sum_subset (fun x hx ↦ Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hx).2)
    (fun x hx hnot ↦ ?_)
  have hab := Finset.mem_antidiagonal.mp hx
  have hgt : m < x.1 ∨ n < x.2 := by
    by_contra h; push Not at h
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hab⟩)
  rcases hgt with h1 | h2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]

/-- Degree-`n` bivariate homogenization `∑_{i = 0}^n [t^i] p(t) · α^{n - i} t^i` in `ℤ[α, t]`
(with `MvPolynomial.X 0` for `α` and `MvPolynomial.X 1` for `t`). -/
noncomputable def homogenizePoly (n : ℕ) (p : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ i ∈ Finset.range (n + 1),
    MvPolynomial.C (p.coeff i) * MvPolynomial.X 0 ^ (n - i) * MvPolynomial.X 1 ^ i

/-- Definitional expansion of `homogenizePoly`. -/
theorem homogenizePoly_def (n : ℕ) (p : Polynomial ℤ) :
    homogenizePoly n p =
      ∑ i ∈ Finset.range (n + 1),
        MvPolynomial.C (p.coeff i) * MvPolynomial.X 0 ^ (n - i) * MvPolynomial.X 1 ^ i := by rfl

/-- Homogenization is additive in the polynomial argument. -/
@[simp, grind =]
theorem homogenizePoly_add (n : ℕ) (p q : Polynomial ℤ) :
    homogenizePoly n (p + q) = homogenizePoly n p + homogenizePoly n q := by
  simp only [homogenizePoly_def, Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]

/-- Homogenization of the zero polynomial vanishes. -/
@[simp, grind =]
theorem homogenizePoly_zero (n : ℕ) : homogenizePoly n 0 = 0 := by
  simp [homogenizePoly_def]

/-- Homogenization scales by integer constants. -/
theorem homogenizePoly_C_mul (n : ℕ) (c : ℤ) (p : Polynomial ℤ) :
    homogenizePoly n (Polynomial.C c * p) = MvPolynomial.C c * homogenizePoly n p := by
  simp only [homogenizePoly_def, Polynomial.coeff_C_mul, map_mul, Finset.mul_sum, mul_assoc]

/-- Homogenization distributes over finite sums of polynomials. -/
theorem homogenizePoly_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → Polynomial ℤ) :
    homogenizePoly n (∑ i ∈ s, f i) = ∑ i ∈ s, homogenizePoly n (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Degree-`n` homogenization of `1` is `α^n`. -/
@[simp, grind =]
theorem homogenizePoly_one (n : ℕ) :
    homogenizePoly n 1 = MvPolynomial.X 0 ^ n := by
  rw [homogenizePoly_def, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0; simp [Polynomial.coeff_one, hi0]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

/-- Degree-`0` homogenization of `1` is `1`. -/
theorem homogenizePoly_zero_one : homogenizePoly 0 1 = 1 := by
  simp

/-- Degree-`1` homogenization of `X - 1` is `t - α`. -/
@[simp, grind =]
theorem homogenizePoly_one_X_sub_one :
    homogenizePoly 1 (Polynomial.X - 1) = MvPolynomial.X 1 - MvPolynomial.X 0 := by
  rw [homogenizePoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, Polynomial.coeff_sub,
    Polynomial.coeff_X_zero, zero_sub, Polynomial.coeff_X_one, Polynomial.coeff_one,
    one_ne_zero, ↓reduceIte, sub_zero, map_neg, map_one]
  ring

/-- Degree-`2` homogenization of `X` is `α * t`. -/
@[simp, grind =]
theorem homogenizePoly_two_X :
    homogenizePoly 2 Polynomial.X = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  rw [homogenizePoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Polynomial.coeff_X]

/-- Homogenization of `(1 + X)^n` in degree `n` is `(α + t)^n`. -/
theorem homogenizePoly_one_add_X_pow (n : ℕ) :
    homogenizePoly n ((1 + Polynomial.X) ^ n) = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ n := by
  rw [homogenizePoly_def, add_comm (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2)),
    (Commute.all (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 0)).add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_one_add_X_pow, ← MvPolynomial.C_eq_natCast]; ring

/-- Homogenization of a product of degree-bounded polynomials is the product of homogenizations. -/
theorem homogenizePoly_mul {m n : ℕ} {p q : Polynomial ℤ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    homogenizePoly (m + n) (p * q) = homogenizePoly m p * homogenizePoly n q := by
  rw [homogenizePoly_def, homogenizePoly_def, homogenizePoly_def, Finset.sum_mul_sum]
  simp_rw [coeff_mul_eq_sum_range hp hq, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have ha' : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hb' : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  rw [Finset.sum_eq_single (a + b)]
  · rw [ite_eq_left rfl, map_mul, show m + n - (a + b) = (m - a) + (n - b) by omega,
      pow_add, pow_add]; ring
  · intro k _ hk; rw [ite_eq_right hk.symm, map_zero, zero_mul, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h

/-- Degree-`n` homogenization of `(X - 1)^k` (`k ≤ n`) equals `α^{n - k} (t - α)^k`. -/
theorem homogenizePoly_X_sub_one_pow {n k : ℕ} (hk : k ≤ n) :
    homogenizePoly n ((Polynomial.X - 1) ^ k) =
      MvPolynomial.X 0 ^ (n - k) * (MvPolynomial.X 1 - MvPolynomial.X 0) ^ k := by
  have hpow : ∀ m : ℕ, homogenizePoly m ((Polynomial.X - 1) ^ m) =
      (MvPolynomial.X 1 - MvPolynomial.X 0) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hdeg1 : (Polynomial.X - 1 : Polynomial ℤ).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le Polynomial.X 1).trans (by simp)
      have hdegm : ((Polynomial.X - 1 : Polynomial ℤ) ^ m).natDegree ≤ m :=
        Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left m hdeg1).trans (by omega))
      rw [pow_succ, homogenizePoly_mul hdegm hdeg1, ih, homogenizePoly_one_X_sub_one, pow_succ]
  have hdeg1 : (Polynomial.X - 1 : Polynomial ℤ).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le Polynomial.X 1).trans (by simp)
  have hdegk : ((Polynomial.X - 1 : Polynomial ℤ) ^ k).natDegree ≤ k :=
    Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left k hdeg1).trans (by omega))
  have hmul := homogenizePoly_mul (m := n - k) (n := k) (p := 1) (q := (Polynomial.X - 1) ^ k)
    (by simp) hdegk
  rw [Nat.sub_add_cancel hk, one_mul, homogenizePoly_one, hpow] at hmul
  exact hmul

/-- Swapping the two variables of `homogenizePoly n p` reverses the coefficients of `p`. -/
theorem rename_swap_homogenizePoly (n : ℕ) (p : Polynomial ℤ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (homogenizePoly n p) =
      ∑ i ∈ Finset.range (n + 1),
        MvPolynomial.C (p.coeff (n - i)) * MvPolynomial.X 0 ^ (n - i) * MvPolynomial.X 1 ^ i := by
  rw [homogenizePoly_def, map_sum]
  have hterm (i : ℕ) :
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
        (MvPolynomial.C (p.coeff i) * MvPolynomial.X (0 : Fin 2) ^ (n - i) *
          MvPolynomial.X (1 : Fin 2) ^ i) =
      MvPolynomial.C (p.coeff i) * MvPolynomial.X (0 : Fin 2) ^ i *
        MvPolynomial.X (1 : Fin 2) ^ (n - i) := by
    simp only [map_mul, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X,
      Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  simp_rw [hterm]
  exact Finset.sum_bij (fun i _ ↦ n - i)
    (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
    (fun j hj ↦ ⟨n - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
      by have := Finset.mem_range.mp hj; omega⟩)
    (fun i hi ↦ by rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))])

/-- For a palindromic polynomial `p` of degree `≤ n`, `homogenizePoly n p` is symmetric under
swapping the two variables. -/
theorem rename_swap_homogenizePoly_of_palindromic {n : ℕ} {p : Polynomial ℤ}
    (hpal : ∀ i ≤ n, p.coeff (n - i) = p.coeff i) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (homogenizePoly n p) = homogenizePoly n p := by
  rw [rename_swap_homogenizePoly, homogenizePoly_def]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [hpal i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- Buchstaber's total derivative `(∂_α + ∂_t)` on a degree-`n` homogenization (`1 ≤ n`) corresponds
to `n * p - (X - 1) * p'` homogenized in degree `n - 1`. -/
theorem pderiv_add_pderiv_homogenizePoly {n : ℕ} {p : Polynomial ℤ} (hn : 1 ≤ n) :
    MvPolynomial.pderiv 0 (homogenizePoly n p) + MvPolynomial.pderiv 1 (homogenizePoly n p) =
      homogenizePoly (n - 1) ((n : Polynomial ℤ) * p - (Polynomial.X - 1) * p.derivative) := by
  have hp01 : MvPolynomial.pderiv (R := ℤ) (0 : Fin 2) (MvPolynomial.X (1 : Fin 2)) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by decide)
  have hp10 : MvPolynomial.pderiv (R := ℤ) (1 : Fin 2) (MvPolynomial.X (0 : Fin 2)) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by decide)
  rw [homogenizePoly_def, map_sum, map_sum]
  have hfirst :
      ∑ i ∈ Finset.range (n + 1), MvPolynomial.pderiv (0 : Fin 2)
        (MvPolynomial.C (p.coeff i) * MvPolynomial.X (0 : Fin 2) ^ (n - i) *
          MvPolynomial.X (1 : Fin 2) ^ i) =
      ∑ i ∈ Finset.range n,
        MvPolynomial.C (p.coeff i * ((n - i : ℕ) : ℤ)) *
          MvPolynomial.X (0 : Fin 2) ^ (n - 1 - i) * MvPolynomial.X (1 : Fin 2) ^ i := by
    have hstep (i : ℕ) : MvPolynomial.pderiv (0 : Fin 2)
        (MvPolynomial.C (p.coeff i) * MvPolynomial.X (0 : Fin 2) ^ (n - i) *
          MvPolynomial.X (1 : Fin 2) ^ i) =
        MvPolynomial.C (p.coeff i * ((n - i : ℕ) : ℤ)) *
          MvPolynomial.X (0 : Fin 2) ^ (n - i - 1) * MvPolynomial.X (1 : Fin 2) ^ i := by
      simp only [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_C,
        MvPolynomial.pderiv_X_self, hp01, smul_eq_mul, mul_zero, add_zero, mul_one, map_mul,
        MvPolynomial.C_eq_natCast]; ring
    simp_rw [hstep]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.sub_right_comm]
  have hsecond :
      ∑ i ∈ Finset.range (n + 1), MvPolynomial.pderiv (1 : Fin 2)
        (MvPolynomial.C (p.coeff i) * MvPolynomial.X (0 : Fin 2) ^ (n - i) *
          MvPolynomial.X (1 : Fin 2) ^ i) =
      ∑ i ∈ Finset.range n,
        MvPolynomial.C (p.coeff (i + 1) * ((i + 1 : ℕ) : ℤ)) *
          MvPolynomial.X (0 : Fin 2) ^ (n - 1 - i) * MvPolynomial.X (1 : Fin 2) ^ i := by
    have hstep (i : ℕ) : MvPolynomial.pderiv (1 : Fin 2)
        (MvPolynomial.C (p.coeff i) * MvPolynomial.X (0 : Fin 2) ^ (n - i) *
          MvPolynomial.X (1 : Fin 2) ^ i) =
        MvPolynomial.C (p.coeff i * (i : ℤ)) *
          MvPolynomial.X (0 : Fin 2) ^ (n - i) * MvPolynomial.X (1 : Fin 2) ^ (i - 1) := by
      simp only [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_C,
        MvPolynomial.pderiv_X_self, hp10, smul_eq_mul, mul_zero, add_zero, mul_one, map_mul,
        MvPolynomial.C_eq_natCast]; ring
    simp_rw [hstep]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero, Nat.add_sub_cancel,
      Nat.sub_add_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.sub_right_comm]
  rw [hfirst, hsecond, ← Finset.sum_add_distrib, homogenizePoly_def, show n - 1 + 1 = n by omega]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hc : ((n : Polynomial ℤ) * p - (Polynomial.X - 1) * p.derivative).coeff i =
      p.coeff i * ((n - i : ℕ) : ℤ) + p.coeff (i + 1) * ((i + 1 : ℕ) : ℤ) := by
    rw [Polynomial.coeff_sub, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, sub_mul, one_mul,
      Polynomial.coeff_sub]
    cases i with
    | zero =>
      simp only [Nat.sub_zero, Polynomial.coeff_X_mul_zero, Polynomial.coeff_derivative,
        zero_add, Nat.cast_one, mul_one]; ring
    | succ k =>
      simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      have hcast : ((n - (k + 1) : ℕ) : ℤ) = (n : ℤ) - ((k + 1 : ℕ) : ℤ) := by
        exact_mod_cast Nat.cast_sub (by omega : k + 1 ≤ n)
      rw [hcast]; push_cast; ring
  rw [hc, MvPolynomial.C_add]; ring

end Homogenization

/-! ### 2. Face vectors, `f`-, `h`-, and bivariate `H`-polynomials of `CombPolytope` -/

namespace CombPolytope

section FaceAndHPolynomials

open Polynomial

variable {F : Type*}

/-- The `k`-dimensional face count `f_k(P) = #{σ ∈ P.nerve | |σ| = P.dim - k}` for `k ≤ P.dim`,
and `0` for `P.dim < k`. -/
def fVector (P : CombPolytope F) (k : ℕ) : ℕ :=
  if k ≤ P.dim then (P.nerve.filter fun σ ↦ σ.card = P.dim - k).card else 0

/-- Definitional equation for `CombPolytope.fVector`. -/
theorem fVector_def (P : CombPolytope F) (k : ℕ) :
    P.fVector k =
      if k ≤ P.dim then (P.nerve.filter fun σ ↦ σ.card = P.dim - k).card else 0 := by rfl

/-- In-range formula `P.fVector k = #{σ ∈ P.nerve | |σ| = P.dim - k}` for `k ≤ P.dim`. -/
theorem fVector_eq_card_nerve (P : CombPolytope F) {k : ℕ} (hk : k ≤ P.dim) :
    P.fVector k = (P.nerve.filter fun σ ↦ σ.card = P.dim - k).card := by
  rw [fVector_def, ite_eq_left hk]

/-- Out-of-range vanishing `P.fVector k = 0` for `P.dim < k`. -/
theorem fVector_eq_zero_of_gt (P : CombPolytope F) {k : ℕ} (hk : P.dim < k) :
    P.fVector k = 0 := by
  rw [fVector_def, ite_eq_right (not_le.mpr hk)]

/-- Whenever `∅ ∈ P.nerve`, the top-dimensional face count equals `1`: `f_n(P) = 1`. -/
theorem fVector_dim_eq_one {P : CombPolytope F} (h0 : ∅ ∈ P.nerve) :
    P.fVector P.dim = 1 := by
  rw [fVector_eq_card_nerve P le_rfl, Nat.sub_self]
  have hfilt : (P.nerve.filter fun σ ↦ σ.card = 0) = {∅} := by
    ext σ; simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h0, h⟩⟩
  rw [hfilt, Finset.card_singleton]

/-- For a simple combinatorial polytope of dimension `≥ 1`, the facet count `f_{n - 1}(P)` equals
`Fintype.card F`. -/
theorem IsSimpleCombPolytope.fVector_dim_sub_one_eq_card [DecidableEq F] [Fintype F]
    {P : CombPolytope F} (hP : P.IsSimpleCombPolytope) (hd : 1 ≤ P.dim) :
    P.fVector (P.dim - 1) = Fintype.card F := by
  rw [fVector_eq_card_nerve P (Nat.sub_le P.dim 1), show P.dim - (P.dim - 1) = 1 by omega]
  have hfilt : (P.nerve.filter fun σ ↦ σ.card = 1) =
      Finset.univ.map ⟨fun f : F ↦ ({f} : Finset F), Finset.singleton_injective⟩ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, h1⟩ ↦ let ⟨f, hf⟩ := Finset.card_eq_one.mp h1; ⟨f, hf.symm⟩,
      fun ⟨f, hf⟩ ↦ hf ▸ ⟨hP.singleton_mem f, Finset.card_singleton f⟩⟩
  rw [hfilt, Finset.card_map, Finset.card_univ]

/-- The `f`-polynomial `f(P)(t) = ∑_{k = 0}^n f_k(P) t^k ∈ ℤ[t]`. -/
noncomputable def fPoly (P : CombPolytope F) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (P.dim + 1), Polynomial.C (P.fVector k : ℤ) * Polynomial.X ^ k

/-- Definitional equation for `CombPolytope.fPoly`. -/
theorem fPoly_def (P : CombPolytope F) :
    P.fPoly =
      ∑ k ∈ Finset.range (P.dim + 1), Polynomial.C (P.fVector k : ℤ) * Polynomial.X ^ k := by rfl

/-- The `k`-th coefficient of `P.fPoly` equals `(P.fVector k : ℤ)` for all `k : ℕ`. -/
@[simp, grind =]
theorem coeff_fPoly (P : CombPolytope F) (k : ℕ) : P.fPoly.coeff k = (P.fVector k : ℤ) := by
  rw [fPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ P.dim
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
  · rw [Finset.sum_eq_zero, fVector_eq_zero_of_gt P (not_le.mp hk), Nat.cast_zero]
    intro j hj; simp [show k ≠ j by have := Finset.mem_range.mp hj; omega]

/-- Degree bound `P.fPoly.natDegree ≤ P.dim`. -/
theorem natDegree_fPoly_le (P : CombPolytope F) : P.fPoly.natDegree ≤ P.dim :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_fPoly, fVector_eq_zero_of_gt P hk, Nat.cast_zero]

/-- Whenever every face in `P.nerve` has cardinality `≤ P.dim`,
`f(P)(t) = ∑_{σ ∈ P.nerve} t^{P.dim - |σ|}`. -/
theorem fPoly_eq_sum_nerve {P : CombPolytope F} (hcard : ∀ σ ∈ P.nerve, σ.card ≤ P.dim) :
    P.fPoly = ∑ σ ∈ P.nerve, (Polynomial.X : Polynomial ℤ) ^ (P.dim - σ.card) := by
  rw [fPoly_def]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (P.dim + 1))
    (g := fun σ : Finset F ↦ P.dim - σ.card)
    (fun σ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le P.dim σ.card)))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ P.dim := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfilt : (P.nerve.filter fun σ ↦ P.dim - σ.card = k) =
      (P.nerve.filter fun σ ↦ σ.card = P.dim - k) := by
    ext σ; simp only [Finset.mem_filter]
    exact and_congr_right fun hσ ↦ by have := hcard σ hσ; omega
  rw [Finset.sum_congr rfl (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]),
    Finset.sum_const, hfilt, ← fVector_eq_card_nerve P hkd, nsmul_eq_mul, Polynomial.C_eq_natCast]

/-- The `h`-polynomial `h(P)(t) = f(P)(t - 1) ∈ ℤ[t]`. -/
noncomputable def hPoly (P : CombPolytope F) : Polynomial ℤ :=
  P.fPoly.comp (Polynomial.X - 1)

/-- Definitional equation for `CombPolytope.hPoly`. -/
theorem hPoly_def (P : CombPolytope F) : P.hPoly = P.fPoly.comp (Polynomial.X - 1) := by rfl

/-- `h(P)(t) = f(P)(t - 1)`. -/
theorem hPoly_eq_fPoly_comp_sub_one (P : CombPolytope F) :
    P.hPoly = P.fPoly.comp (Polynomial.X - 1) := hPoly_def P

/-- Inverse relation `f(P)(t) = h(P)(t + 1)`. -/
theorem fPoly_eq_hPoly_comp_add_one (P : CombPolytope F) :
    P.fPoly = P.hPoly.comp (Polynomial.X + 1) := by
  rw [hPoly_def, Polynomial.comp_assoc]
  simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp]

/-- Explicit expansion `h(P)(t) = ∑_{k = 0}^n f_k(P) (t - 1)^k`. -/
theorem hPoly_eq_sum_fVector (P : CombPolytope F) :
    P.hPoly =
      ∑ k ∈ Finset.range (P.dim + 1), Polynomial.C (P.fVector k : ℤ) * (Polynomial.X - 1) ^ k := by
  rw [hPoly_def, fPoly_def, Polynomial.sum_comp]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Polynomial.mul_comp, Polynomial.pow_comp]

/-- Whenever every face in `P.nerve` has cardinality `≤ P.dim`,
`h(P)(t) = ∑_{σ ∈ P.nerve} (t - 1)^{P.dim - |σ|}`. -/
theorem hPoly_eq_sum_nerve {P : CombPolytope F} (hcard : ∀ σ ∈ P.nerve, σ.card ≤ P.dim) :
    P.hPoly = ∑ σ ∈ P.nerve, (Polynomial.X - 1 : Polynomial ℤ) ^ (P.dim - σ.card) := by
  rw [hPoly_def, fPoly_eq_sum_nerve hcard, Polynomial.sum_comp]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp [Polynomial.pow_comp]

/-- Degree bound `P.hPoly.natDegree ≤ P.dim`. -/
theorem natDegree_hPoly_le (P : CombPolytope F) : P.hPoly.natDegree ≤ P.dim := by
  rw [hPoly_def]
  have h1 : (Polynomial.X - 1 : Polynomial ℤ).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le Polynomial.X 1).trans (by simp)
  exact Polynomial.natDegree_comp_le.trans
    ((Nat.mul_le_mul_left _ h1).trans (by simpa using natDegree_fPoly_le P))

/-- Evaluating `h(P)` at `t = 1` recovers the vertex count `f_0(P)`. -/
theorem hPoly_eval_one_eq_fVector_zero (P : CombPolytope F) :
    P.hPoly.eval 1 = (P.fVector 0 : ℤ) := by
  rw [hPoly_def, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    sub_self, ← Polynomial.coeff_zero_eq_eval_zero, coeff_fPoly]

/-- The `i`-th `h`-number `h_i(P) = [t^i] h(P)(t)`. -/
noncomputable def hVector (P : CombPolytope F) (i : ℕ) : ℤ :=
  P.hPoly.coeff i

/-- Definitional equation for `CombPolytope.hVector`. -/
theorem hVector_def (P : CombPolytope F) (i : ℕ) : P.hVector i = P.hPoly.coeff i := by rfl

/-- The `i`-th coefficient of `P.hPoly` equals `P.hVector i`. -/
@[simp, grind =]
theorem coeff_hPoly (P : CombPolytope F) (i : ℕ) : P.hPoly.coeff i = P.hVector i := by rfl

/-- Out-of-range vanishing `P.hVector i = 0` for `P.dim < i`. -/
theorem hVector_eq_zero_of_gt (P : CombPolytope F) {i : ℕ} (hi : P.dim < i) :
    P.hVector i = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_hPoly_le P) hi)

/-- Coefficient expansion `h(P)(t) = ∑_{i = 0}^n h_i(P) t^i`. -/
theorem hPoly_eq_sum_hVector (P : CombPolytope F) :
    P.hPoly = ∑ i ∈ Finset.range (P.dim + 1), Polynomial.C (P.hVector i) * Polynomial.X ^ i := by
  ext k
  rw [coeff_hPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ P.dim
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
  · rw [Finset.sum_eq_zero, hVector_eq_zero_of_gt P (not_le.mp hk)]
    intro j hj; simp [show k ≠ j by have := Finset.mem_range.mp hj; omega]

/-- The homogeneous bivariate `H`-polynomial `H(P)(α, t) = ∑_{i = 0}^n h_i(P) α^{n - i} t^i`. -/
noncomputable def biHPoly (P : CombPolytope F) : MvPolynomial (Fin 2) ℤ :=
  homogenizePoly P.dim P.hPoly

/-- Definitional equation for `CombPolytope.biHPoly`. -/
theorem biHPoly_def (P : CombPolytope F) : P.biHPoly = homogenizePoly P.dim P.hPoly := by rfl

/-- Expansion of `P.biHPoly` in terms of `P.hVector`. -/
theorem biHPoly_eq_sum_hVector (P : CombPolytope F) :
    P.biHPoly =
      ∑ i ∈ Finset.range (P.dim + 1),
        MvPolynomial.C (P.hVector i) * MvPolynomial.X 0 ^ (P.dim - i) * MvPolynomial.X 1 ^ i := by
  rfl

/-- Expansion of `P.biHPoly` in terms of `P.fVector`:
`H(P)(α, t) = ∑_{k = 0}^n f_k(P) α^{n - k} (t - α)^k`. -/
theorem biHPoly_eq_sum_fVector (P : CombPolytope F) :
    P.biHPoly =
      ∑ k ∈ Finset.range (P.dim + 1),
        MvPolynomial.C (P.fVector k : ℤ) * MvPolynomial.X 0 ^ (P.dim - k) *
          (MvPolynomial.X 1 - MvPolynomial.X 0) ^ k := by
  rw [biHPoly_def, hPoly_eq_sum_fVector, homogenizePoly_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [homogenizePoly_C_mul,
    homogenizePoly_X_sub_one_pow (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_assoc]

/-- Evaluation of the bivariate homogeneous `H`-polynomial `H(P)(α, t)` at `(a, t)` in any
commutative ring `R`. -/
noncomputable def evalBiHPoly {R : Type*} [CommRing R] (P : CombPolytope F) (a t : R) : R :=
  MvPolynomial.eval₂ (Int.castRingHom R) (fun i : Fin 2 ↦ if i = 0 then a else t) P.biHPoly

/-- Definitional equation for `CombPolytope.evalBiHPoly`. -/
theorem evalBiHPoly_def {R : Type*} [CommRing R] (P : CombPolytope F) (a t : R) :
    P.evalBiHPoly a t =
      MvPolynomial.eval₂ (Int.castRingHom R)
        (fun i : Fin 2 ↦ if i = 0 then a else t) P.biHPoly := by rfl

/-- Evaluation expansion in terms of `P.hVector`:
`H(P)(a, t) = ∑_{i = 0}^n h_i(P) a^{n - i} t^i`. -/
theorem evalBiHPoly_eq_sum_hVector {R : Type*} [CommRing R] (P : CombPolytope F) (a t : R) :
    P.evalBiHPoly a t =
      ∑ i ∈ Finset.range (P.dim + 1), (P.hVector i : R) * a ^ (P.dim - i) * t ^ i := by
  rw [evalBiHPoly_def, biHPoly_eq_sum_hVector, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
  simp

/-- Evaluation expansion in terms of `P.fVector`:
`H(P)(a, t) = ∑_{k = 0}^n f_k(P) a^{n - k} (t - a)^k`. -/
theorem evalBiHPoly_eq_sum_fVector {R : Type*} [CommRing R] (P : CombPolytope F) (a t : R) :
    P.evalBiHPoly a t =
      ∑ k ∈ Finset.range (P.dim + 1), (P.fVector k : R) * a ^ (P.dim - k) * (t - a) ^ k := by
  rw [evalBiHPoly_def, biHPoly_eq_sum_fVector, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
  simp

/-- Evaluating `H(P)(1, t)` in any commutative ring `R` recovers `h(P)(t)`. -/
theorem evalBiHPoly_one_left_eq_eval₂ {R : Type*} [CommRing R] (P : CombPolytope F) (t : R) :
    P.evalBiHPoly (1 : R) t = P.hPoly.eval₂ (Int.castRingHom R) t := by
  rw [evalBiHPoly_eq_sum_hVector, hPoly_eq_sum_hVector, Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  simp

/-- Evaluating `H(P)(1, t)` in `ℤ` recovers `P.hPoly.eval t`. -/
@[simp, grind =]
theorem evalBiHPoly_one_left (P : CombPolytope F) (t : ℤ) :
    P.evalBiHPoly (1 : ℤ) t = P.hPoly.eval t := by
  rw [evalBiHPoly_eq_sum_hVector, hPoly_eq_sum_hVector, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Bridge from `PreAbstractSimplicialComplex.augFaceCount` to `CombPolytope.fVector`. -/
theorem augFaceCount_toPreAbstractSimplicialComplex {P : CombPolytope F}
    (h0 : ∅ ∈ P.nerve) (hP : P.IsDownwardClosed) {j : ℕ} (hj : j ≤ P.dim) :
    (P.toPreAbstractSimplicialComplex hP).augFaceCount j = P.fVector (P.dim - j) := by
  cases j with
  | zero =>
    rw [PreAbstractSimplicialComplex.augFaceCount_zero, Nat.sub_zero, fVector_dim_eq_one h0]
  | succ m =>
    rw [PreAbstractSimplicialComplex.augFaceCount_succ, PreAbstractSimplicialComplex.faceCount_def,
      fVector_eq_card_nerve P (Nat.sub_le P.dim _), Nat.sub_sub_self hj]
    have heq : {σ : Finset F | σ ∈ P.toPreAbstractSimplicialComplex hP ∧ σ.card = m + 1} =
        ((P.nerve.filter fun σ ↦ σ.card = m + 1) : Set (Finset F)) := by
      ext σ
      simp only [Set.mem_ofPred_eq, mem_toPreAbstractSimplicialComplex_iff, Finset.coe_filter]
      exact ⟨fun ⟨⟨_, hσ⟩, hc⟩ ↦ ⟨hσ, hc⟩,
        fun ⟨hσ, hc⟩ ↦ ⟨⟨Finset.card_pos.mp (by omega), hσ⟩, hc⟩⟩
    rw [heq, Set.ncard_coe_finset]

/-- For a simple combinatorial polytope, `P.hPoly` coincides with the simplicial `h`-polynomial of
its facet-intersection nerve. -/
theorem IsSimpleCombPolytope.hPoly_eq_hPolynomial [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) :
    P.hPoly = (P.toPreAbstractSimplicialComplex hP.isDownwardClosed).hPolynomial P.dim := by
  rw [hP.eulerianSphere.hPolynomial_eq_sum_X_sub_one_pow, hPoly_eq_sum_fVector]
  refine Finset.sum_bij (fun k _ ↦ P.dim - k)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
    (fun j hj ↦ ⟨P.dim - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
      by have := Finset.mem_range.mp hj; omega⟩)
    (fun k hk ↦ ?_)
  rw [augFaceCount_toPreAbstractSimplicialComplex hP.empty_mem hP.isDownwardClosed
    (Nat.sub_le P.dim k), Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- For a simple combinatorial polytope, `P.hVector i` coincides with the simplicial `h`-number
`hNumber P.dim i`. -/
theorem IsSimpleCombPolytope.hVector_eq_hNumber [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) (i : ℕ) :
    P.hVector i = (P.toPreAbstractSimplicialComplex hP.isDownwardClosed).hNumber P.dim i := by
  rw [hVector_def, hP.hPoly_eq_hPolynomial, PreAbstractSimplicialComplex.hNumber_def]

/-- Dehn–Sommerville reciprocity: `h_{n - i}(P) = h_i(P)` for every simple combinatorial polytope
`P` and `i ≤ P.dim`. -/
theorem IsSimpleCombPolytope.hVector_sub_eq [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) {i : ℕ} (hi : i ≤ P.dim) :
    P.hVector (P.dim - i) = P.hVector i := by
  rw [hP.hVector_eq_hNumber, hP.hVector_eq_hNumber]
  exact hP.eulerianSphere.hNumber_sub_eq hi

/-- Constant-term `h`-number `h_0(P) = 1` for every simple combinatorial polytope. -/
theorem IsSimpleCombPolytope.hVector_zero_eq_one [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) : P.hVector 0 = 1 := by
  rw [hP.hVector_eq_hNumber, PreAbstractSimplicialComplex.hNumber_zero]

/-- Top-degree `h`-number `h_n(P) = 1` for every simple combinatorial polytope. -/
theorem IsSimpleCombPolytope.hVector_dim_eq_one [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) : P.hVector P.dim = 1 := by
  simpa [hP.hVector_zero_eq_one] using hP.hVector_sub_eq (Nat.zero_le P.dim)

/-- Degree equality `P.hPoly.natDegree = P.dim` for every simple combinatorial polytope. -/
theorem IsSimpleCombPolytope.natDegree_hPoly [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) : P.hPoly.natDegree = P.dim :=
  le_antisymm (natDegree_hPoly_le P)
    (Polynomial.le_natDegree_of_ne_zero
      (by rw [coeff_hPoly, hP.hVector_dim_eq_one]; exact one_ne_zero))

/-- Linear `h`-number `h_1(P) = f_{n - 1}(P) - n` for every simple combinatorial polytope of
dimension `≥ 1`. -/
theorem IsSimpleCombPolytope.hVector_one_eq [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) (hd : 1 ≤ P.dim) :
    P.hVector 1 = (P.fVector (P.dim - 1) : ℤ) - P.dim := by
  rw [hP.hVector_eq_hNumber, PreAbstractSimplicialComplex.hNumber_one hd,
    ← PreAbstractSimplicialComplex.augFaceCount_succ,
    augFaceCount_toPreAbstractSimplicialComplex hP.empty_mem hP.isDownwardClosed hd]

/-- Polynomial Dehn–Sommerville reciprocity: `P.hPoly.reverse = P.hPoly`. -/
theorem IsSimpleCombPolytope.hPoly_reciprocal [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) : P.hPoly.reverse = P.hPoly := by
  ext i
  by_cases hi : i ≤ P.dim
  · rw [Polynomial.coeff_reverse, hP.natDegree_hPoly, Polynomial.revAt_le hi, coeff_hPoly,
      coeff_hPoly, hP.hVector_sub_eq hi]
  · rw [Polynomial.coeff_reverse, hP.natDegree_hPoly,
      Polynomial.revAt_eq_self_of_lt (not_le.mp hi)]

/-- Bivariate Dehn–Sommerville symmetry: `H(P)(t, α) = H(P)(α, t)`. -/
theorem IsSimpleCombPolytope.biHPoly_swap [DecidableEq F] {P : CombPolytope F}
    (hP : P.IsSimpleCombPolytope) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P.biHPoly = P.biHPoly :=
  rename_swap_homogenizePoly_of_palindromic fun _ hi ↦ hP.hVector_sub_eq hi

/-- Evaluated Dehn–Sommerville symmetry: `H(P)(t, a) = H(P)(a, t)` in any commutative ring `R`. -/
theorem IsSimpleCombPolytope.evalBiHPoly_swap [DecidableEq F] {R : Type*} [CommRing R]
    {P : CombPolytope F} (hP : P.IsSimpleCombPolytope) (a t : R) :
    P.evalBiHPoly t a = P.evalBiHPoly a t := by
  rw [evalBiHPoly_def, evalBiHPoly_def]
  conv_rhs => rw [← hP.biHPoly_swap]
  rw [MvPolynomial.eval₂_rename]
  congr 1
  ext i
  fin_cases i <;> simp

end FaceAndHPolynomials

/-! ### 3. Combinatorial invariance and product multiplicativity -/

section InvarianceAndProducts

open Polynomial

variable {F G : Type*}

/-- Combinatorial equivalence preserves face counts `f_k`. -/
theorem IsCombEquiv.fVector_eq {P : CombPolytope F} {Q : CombPolytope G}
    (h : IsCombEquiv P Q) (k : ℕ) : P.fVector k = Q.fVector k := by
  obtain ⟨e⟩ := isCombEquiv_iff.mp h
  rw [fVector_def, fVector_def, e.dim_eq]
  split_ifs with hk
  · refine Finset.card_bij (fun σ _ ↦ σ.map e.facetEquiv.toEmbedding)
      (fun σ hσ ↦ let ⟨hσP, hcard⟩ := Finset.mem_filter.mp hσ;
        Finset.mem_filter.mpr ⟨e.map_mem_nerve_iff.mpr hσP, by rwa [Finset.card_map]⟩)
      (fun _ _ _ _ heq ↦ Finset.map_injective e.facetEquiv.toEmbedding heq) (fun τ hτ ↦ ?_)
    obtain ⟨hτQ, hcard⟩ := Finset.mem_filter.mp hτ
    have hpre : τ.map e.facetEquiv.symm.toEmbedding ∈ P.nerve := by
      have hnerve := congrArg CombPolytope.nerve e.map_nerve.symm
      rwa [hnerve, mem_nerve_mapEquiv_iff] at hτQ
    exact ⟨τ.map e.facetEquiv.symm.toEmbedding,
      Finset.mem_filter.mpr ⟨hpre, by rwa [Finset.card_map]⟩, by ext x; simp⟩
  · rfl

/-- Combinatorial equivalence preserves the `f`-polynomial. -/
theorem IsCombEquiv.fPoly_eq {P : CombPolytope F} {Q : CombPolytope G}
    (h : IsCombEquiv P Q) : P.fPoly = Q.fPoly := by
  ext k; simp [h.fVector_eq k]

/-- Combinatorial equivalence preserves the `h`-polynomial. -/
theorem IsCombEquiv.hPoly_eq {P : CombPolytope F} {Q : CombPolytope G}
    (h : IsCombEquiv P Q) : P.hPoly = Q.hPoly := by
  rw [hPoly_def, hPoly_def, h.fPoly_eq]

/-- Combinatorial equivalence preserves the `h`-vector. -/
theorem IsCombEquiv.hVector_eq {P : CombPolytope F} {Q : CombPolytope G}
    (h : IsCombEquiv P Q) (i : ℕ) : P.hVector i = Q.hVector i := by
  rw [hVector_def, hVector_def, h.hPoly_eq]

/-- Combinatorial equivalence preserves the bivariate `H`-polynomial. -/
theorem IsCombEquiv.biHPoly_eq {P : CombPolytope F} {Q : CombPolytope G}
    (h : IsCombEquiv P Q) : P.biHPoly = Q.biHPoly := by
  rw [biHPoly_def, biHPoly_def, h.dim_eq, h.hPoly_eq]

/-- Combinatorial equivalence preserves ring evaluations of the bivariate `H`-polynomial. -/
theorem IsCombEquiv.evalBiHPoly_eq {R : Type*} [CommRing R] {P : CombPolytope F}
    {Q : CombPolytope G} (h : IsCombEquiv P Q) (a t : R) :
    P.evalBiHPoly a t = Q.evalBiHPoly a t := by
  rw [evalBiHPoly_def, evalBiHPoly_def, h.biHPoly_eq]

/-- Product multiplicativity of `f`-polynomials: `f(P × Q) = f(P) * f(Q)`. -/
theorem fPoly_prod {P : CombPolytope F} {Q : CombPolytope G}
    (hP : ∀ σ ∈ P.nerve, σ.card ≤ P.dim) (hQ : ∀ τ ∈ Q.nerve, τ.card ≤ Q.dim) :
    (P.prod Q).fPoly = P.fPoly * Q.fPoly := by
  have hPQ : ∀ ω ∈ (P.prod Q).nerve, ω.card ≤ (P.prod Q).dim := fun ω hω ↦ by
    obtain ⟨hl, hr⟩ := mem_nerve_prod_iff.mp hω
    have hc : ω.card = ω.toLeft.card + ω.toRight.card := by
      conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := ω), Finset.card_disjSum]
    rw [dim_prod, hc]; exact Nat.add_le_add (hP _ hl) (hQ _ hr)
  rw [fPoly_eq_sum_nerve hPQ, fPoly_eq_sum_nerve hP, fPoly_eq_sum_nerve hQ, Finset.sum_mul_sum,
    ← Finset.sum_product']
  refine Finset.sum_bij (fun ω _ ↦ (ω.toLeft, ω.toRight))
    (fun ω hω ↦ Finset.mem_product.mpr (mem_nerve_prod_iff.mp hω))
    (fun ω₁ _ ω₂ _ heq ↦ by
      obtain ⟨hl, hr⟩ := Prod.mk.inj heq
      rw [← Finset.toLeft_disjSum_toRight (u := ω₁), hl, hr, Finset.toLeft_disjSum_toRight])
    (fun p hp ↦ ⟨p.1.disjSum p.2, mem_nerve_prod_iff.mpr (by simpa using Finset.mem_product.mp hp),
      by simp⟩) (fun ω hω ↦ ?_)
  obtain ⟨hl, hr⟩ := mem_nerve_prod_iff.mp hω
  have hc : ω.card = ω.toLeft.card + ω.toRight.card := by
    conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := ω), Finset.card_disjSum]
  have := hP _ hl; have := hQ _ hr
  rw [dim_prod, hc, show P.dim + Q.dim - (ω.toLeft.card + ω.toRight.card) =
    (P.dim - ω.toLeft.card) + (Q.dim - ω.toRight.card) by omega, pow_add]

/-- Product multiplicativity of `h`-polynomials: `h(P × Q) = h(P) * h(Q)`. -/
theorem hPoly_prod {P : CombPolytope F} {Q : CombPolytope G}
    (hP : ∀ σ ∈ P.nerve, σ.card ≤ P.dim) (hQ : ∀ τ ∈ Q.nerve, τ.card ≤ Q.dim) :
    (P.prod Q).hPoly = P.hPoly * Q.hPoly := by
  rw [hPoly_def, fPoly_prod hP hQ, Polynomial.mul_comp, ← hPoly_def, ← hPoly_def]

/-- Product multiplicativity of bivariate `H`-polynomials: `H(P × Q) = H(P) * H(Q)`. -/
theorem biHPoly_prod {P : CombPolytope F} {Q : CombPolytope G}
    (hP : ∀ σ ∈ P.nerve, σ.card ≤ P.dim) (hQ : ∀ τ ∈ Q.nerve, τ.card ≤ Q.dim) :
    (P.prod Q).biHPoly = P.biHPoly * Q.biHPoly := by
  rw [biHPoly_def, dim_prod, hPoly_prod hP hQ,
    homogenizePoly_mul (natDegree_hPoly_le P) (natDegree_hPoly_le Q), ← biHPoly_def, ← biHPoly_def]

/-- Product multiplicativity of evaluated bivariate `H`-polynomials:
`H(P × Q)(a, t) = H(P)(a, t) * H(Q)(a, t)`. -/
theorem evalBiHPoly_prod {R : Type*} [CommRing R] {P : CombPolytope F} {Q : CombPolytope G}
    (hP : ∀ σ ∈ P.nerve, σ.card ≤ P.dim) (hQ : ∀ τ ∈ Q.nerve, τ.card ≤ Q.dim) (a t : R) :
    (P.prod Q).evalBiHPoly a t = P.evalBiHPoly a t * Q.evalBiHPoly a t := by
  rw [evalBiHPoly_def, biHPoly_prod hP hQ, MvPolynomial.eval₂_mul, ← evalBiHPoly_def,
    ← evalBiHPoly_def]

end InvarianceAndProducts

/-! ### 4. Exact `f`-, `h`-, and `H`-formulas for intervals, cubes, and simplices -/

section StandardModels

open Polynomial

/-- The `f`-polynomial of the standard `1`-interval `I¹` is `t + 2`. -/
theorem fPoly_intervalCombPolytope :
    intervalCombPolytope.fPoly = Polynomial.X + 2 := by
  rw [fPoly_def, dim_intervalCombPolytope, Finset.sum_range_succ, Finset.sum_range_one]
  have hf0 : intervalCombPolytope.fVector 0 = 2 := by
    rw [fVector_eq_card_nerve _ (by rw [dim_intervalCombPolytope]; exact Nat.zero_le 1),
      dim_intervalCombPolytope]
    have hfilt : (intervalCombPolytope.nerve.filter fun σ ↦ σ.card = 1 - 0) = {{0}, {1}} := by
      ext σ; simp only [Finset.mem_filter, mem_nerve_intervalCombPolytope_iff, Finset.mem_insert,
        Finset.mem_singleton, Nat.sub_zero]
      constructor
      · rintro ⟨_, h1⟩
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        fin_cases a <;> simp
      · rintro (rfl | rfl) <;> simp
    rw [hfilt]; decide
  have hf1 : intervalCombPolytope.fVector 1 = 1 := by
    simpa [dim_intervalCombPolytope] using
      fVector_dim_eq_one isSimpleCombPolytope_intervalCombPolytope.empty_mem
  rw [hf0, hf1]; norm_num; ring

/-- The `h`-polynomial of the standard `1`-interval `I¹` is `t + 1`. -/
theorem hPoly_intervalCombPolytope :
    intervalCombPolytope.hPoly = Polynomial.X + 1 := by
  rw [hPoly_def, fPoly_intervalCombPolytope, Polynomial.add_comp, Polynomial.X_comp,
    Polynomial.ofNat_comp]; ring

/-- The `f`-polynomial of the standard `n`-cube `Iⁿ` is `(t + 2)^n`. -/
theorem fPoly_cubeCombPolytope (n : ℕ) :
    (cubeCombPolytope n).fPoly = (Polynomial.X + 2) ^ n := by
  induction n with
  | zero =>
    have hf0 : (cubeCombPolytope 0).fVector 0 = 1 := by
      simpa [dim_cubeCombPolytope] using
        fVector_dim_eq_one (isSimpleCombPolytope_cubeCombPolytope 0).empty_mem
    rw [fPoly_def, dim_cubeCombPolytope, Finset.sum_range_one, hf0]; simp
  | succ n ih =>
    rw [(isCombEquiv_cubeCombPolytope_succ n).fPoly_eq,
      fPoly_prod (fun _ h ↦ (isSimpleCombPolytope_cubeCombPolytope n).card_le_dim h)
        (fun _ h ↦ isSimpleCombPolytope_intervalCombPolytope.card_le_dim h),
      ih, fPoly_intervalCombPolytope, pow_succ]

/-- The `h`-polynomial of the standard `n`-cube `Iⁿ` is `(t + 1)^n`. -/
theorem hPoly_cubeCombPolytope (n : ℕ) :
    (cubeCombPolytope n).hPoly = (Polynomial.X + 1) ^ n := by
  rw [hPoly_def, fPoly_cubeCombPolytope, Polynomial.pow_comp, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.ofNat_comp]; ring

/-- The bivariate `H`-polynomial of the standard `n`-cube `Iⁿ` is `(α + t)^n`. -/
theorem biHPoly_cubeCombPolytope (n : ℕ) :
    (cubeCombPolytope n).biHPoly = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ n := by
  rw [biHPoly_def, dim_cubeCombPolytope, hPoly_cubeCombPolytope, add_comm Polynomial.X 1,
    homogenizePoly_one_add_X_pow]

/-- Evaluation of the bivariate `H`-polynomial of the `n`-cube `Iⁿ`: `H(Iⁿ)(a, t) = (a + t)^n`. -/
@[simp, grind =]
theorem evalBiHPoly_cubeCombPolytope {R : Type*} [CommRing R] (n : ℕ) (a t : R) :
    (cubeCombPolytope n).evalBiHPoly a t = (a + t) ^ n := by
  rw [evalBiHPoly_def, biHPoly_cubeCombPolytope]
  simp [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_add, MvPolynomial.eval₂_X]

/-- The `h`-polynomial of the standard `n`-simplex `Δⁿ` equals `∑_{k = 0}^n t^k`. -/
theorem hPoly_simplexCombPolytope (n : ℕ) :
    (simplexCombPolytope n).hPoly = ∑ k ∈ Finset.range (n + 1), Polynomial.X ^ k := by
  have hS := isSimpleCombPolytope_simplexCombPolytope n
  cases n with
  | zero =>
    have hf0 : (simplexCombPolytope 0).fVector 0 = 1 := by
      simpa [dim_simplexCombPolytope] using fVector_dim_eq_one hS.empty_mem
    rw [hPoly_eq_sum_fVector, dim_simplexCombPolytope, Finset.sum_range_one,
      Finset.sum_range_one, hf0]; simp
  | succ m =>
    rw [hS.hPoly_eq_hPolynomial, dim_simplexCombPolytope]
    have hu : (Finset.univ : Finset (Fin (if m + 1 = 0 then 0 else m + 1 + 1))).card = m + 2 := by
      rw [Finset.card_univ, Fintype.card_fin]; rfl
    have hbdry : (simplexCombPolytope (m + 1)).toPreAbstractSimplicialComplex hS.isDownwardClosed =
        PreAbstractSimplicialComplex.simplexBoundary Finset.univ := SetLike.ext fun σ ↦ by
      rw [mem_toPreAbstractSimplicialComplex_iff, mem_nerve_simplexCombPolytope_iff,
        PreAbstractSimplicialComplex.mem_simplexBoundary, Finset.ssubset_univ_iff]
      refine and_congr_right fun _ ↦ ⟨fun hle heq ↦ by rw [heq, hu] at hle; omega, fun hne ↦ ?_⟩
      have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne); omega
    rw [hbdry]
    exact PreAbstractSimplicialComplex.hPolynomial_simplexBoundary hu

/-- The `h`-vector of `simplexCombPolytope n` is `1` for `k ≤ n` and `0` otherwise. -/
theorem hVector_simplexCombPolytope (n k : ℕ) :
    (simplexCombPolytope n).hVector k = if k ≤ n then 1 else 0 := by
  rw [hVector_def, hPoly_simplexCombPolytope, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by have := Finset.mem_range.mp hj; omega)

/-- Shifted-geometric formula `t · f(Δⁿ)(t) = (t + 1)^{n + 1} - 1`. -/
theorem X_mul_fPoly_simplexCombPolytope (n : ℕ) :
    Polynomial.X * (simplexCombPolytope n).fPoly = (Polynomial.X + 1) ^ (n + 1) - 1 := by
  have h1 : (Polynomial.X - 1 : Polynomial ℤ) * (simplexCombPolytope n).hPoly =
      Polynomial.X ^ (n + 1) - 1 := by
    rw [hPoly_simplexCombPolytope, mul_comm]
    exact geom_sum_mul (Polynomial.X : Polynomial ℤ) (n + 1)
  have h2 := congrArg (fun p ↦ p.comp (Polynomial.X + 1)) h1
  simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
    Polynomial.pow_comp, add_sub_cancel_right, ← fPoly_eq_hPoly_comp_add_one] at h2
  exact h2

/-- Shaving helper: `h(Δⁿ)(t) - 1 = t · h(Δⁿ⁻¹)(t)` for `1 ≤ n`. -/
theorem hPoly_simplexCombPolytope_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (simplexCombPolytope n).hPoly - 1 = Polynomial.X * (simplexCombPolytope (n - 1)).hPoly := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [hPoly_simplexCombPolytope, hPoly_simplexCombPolytope, Nat.succ_sub_one,
    Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_sub_cancel_right]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']

end StandardModels

/-! ### 5. Buchstaber's boundary derivative identities -/

section BoundaryDerivative

open Polynomial

variable {F : Type*}

/-- Counting identity over facets of a simple polytope:
`∑_{f : F} f(G_{f})(t) = n · f(P)(t) - t · f'(P)(t)`. -/
theorem IsSimpleCombPolytope.sum_fPoly_face_singleton [DecidableEq F] [Fintype F]
    {P : CombPolytope F} (hP : P.IsSimpleCombPolytope) :
    ∑ f : F, (P.face {f}).fPoly =
      (P.dim : Polynomial ℤ) * P.fPoly - Polynomial.X * P.fPoly.derivative := by
  have hface_sum (f : F) :
      (P.face {f}).fPoly =
        ∑ σ ∈ P.nerve.filter (fun σ ↦ f ∈ σ),
          (Polynomial.X : Polynomial ℤ) ^ (P.dim - σ.card) := by
    have hPf := hP.face (hP.singleton_mem f)
    have hnot_map (α : Finset (FaceFacet P {f})) :
        f ∉ α.map (Function.Embedding.subtype _) := by
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
      intro x _ hx; exact x.property.1 (Finset.mem_singleton.mpr hx)
    rw [fPoly_eq_sum_nerve (fun _ h ↦ hPf.card_le_dim h)]
    refine Finset.sum_bij (fun α _ ↦ insert f (α.map (Function.Embedding.subtype _)))
      (fun α hα ↦ by
        have hmem := (mem_nerve_face_iff hP.isDownwardClosed).mp hα
        rw [Finset.union_singleton] at hmem
        exact Finset.mem_filter.mpr ⟨hmem, Finset.mem_insert_self _ _⟩)
      (fun α₁ _ α₂ _ heq ↦ Finset.map_injective (Function.Embedding.subtype _) <| by
        simpa [Finset.erase_insert (hnot_map α₁), Finset.erase_insert (hnot_map α₂)] using
          congrArg (fun s ↦ s.erase f) heq)
      (fun σ hσ ↦ ?_)
      (fun α _ ↦ by
        rw [dim_face, Finset.card_singleton, Finset.card_insert_of_notMem (hnot_map α),
          Finset.card_map, Nat.sub_add_eq, Nat.sub_right_comm])
    obtain ⟨hσP, hfσ⟩ := Finset.mem_filter.mp hσ
    have hsub : ∀ x ∈ σ.erase f, x ∉ ({f} : Finset F) ∧ insert x {f} ∈ P.nerve := fun x hx ↦
      ⟨fun hxf ↦ (Finset.mem_erase.mp hx).1 (Finset.mem_singleton.mp hxf),
        isDownwardClosed_iff.mp hP.isDownwardClosed hσP (Finset.insert_subset_iff.mpr
          ⟨(Finset.mem_erase.mp hx).2, Finset.singleton_subset_iff.mpr hfσ⟩)⟩
    let emb : { y : F // y ∈ σ.erase f } ↪ FaceFacet P {f} :=
      ⟨fun x ↦ ⟨x.val, hsub x.val x.property⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : FaceFacet P {f} → F) h)⟩
    let α : Finset (FaceFacet P {f}) := (σ.erase f).attach.map emb
    have hmap : α.map (Function.Embedding.subtype _) = σ.erase f := by
      ext x
      simp only [α, emb, Finset.mem_map, Finset.mem_attach, true_and,
        Function.Embedding.coe_subtype]
      exact ⟨by rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩; exact ha,
        fun hx ↦ ⟨⟨x, hsub x hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩⟩
    exact ⟨α, by
      rw [mem_nerve_face_iff hP.isDownwardClosed, hmap, Finset.union_singleton,
        Finset.insert_erase hfσ]; exact hσP,
      by rw [hmap, Finset.insert_erase hfσ]⟩
  simp_rw [hface_sum]
  have hdouble :
      ∑ f : F, ∑ σ ∈ P.nerve.filter (fun σ ↦ f ∈ σ),
        (Polynomial.X : Polynomial ℤ) ^ (P.dim - σ.card) =
      ∑ σ ∈ P.nerve,
        (σ.card : Polynomial ℤ) * (Polynomial.X : Polynomial ℤ) ^ (P.dim - σ.card) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const,
      show (Finset.univ.filter fun f : F ↦ f ∈ σ) = σ by ext f; simp, nsmul_eq_mul]
  rw [hdouble, fPoly_eq_sum_nerve (fun _ h ↦ hP.card_le_dim h), map_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hle : σ.card ≤ P.dim := hP.card_le_dim hσ
  rw [Polynomial.derivative_X_pow, Polynomial.C_eq_natCast]
  cases hk : P.dim - σ.card with
  | zero => rw [show σ.card = P.dim by omega]; simp
  | succ m =>
    have hcast :
        ((m + 1 : ℕ) : Polynomial ℤ) + (σ.card : Polynomial ℤ) = (P.dim : Polynomial ℤ) := by
      exact_mod_cast (by omega : m + 1 + σ.card = P.dim)
    rw [Nat.add_sub_cancel, ← mul_assoc, mul_comm (Polynomial.X : Polynomial ℤ), mul_assoc,
      ← pow_succ', ← hcast]; ring

/-- Facet-sum identity for `h`-polynomials:
`∑_{f : F} h(G_{f})(t) = n · h(P)(t) - (t - 1) · h'(P)(t)`. -/
theorem IsSimpleCombPolytope.sum_hPoly_face_singleton [DecidableEq F] [Fintype F]
    {P : CombPolytope F} (hP : P.IsSimpleCombPolytope) :
    ∑ f : F, (P.face {f}).hPoly =
      (P.dim : Polynomial ℤ) * P.hPoly - (Polynomial.X - 1) * P.hPoly.derivative := by
  have hcomp := congrArg (fun p ↦ p.comp (Polynomial.X - 1)) hP.sum_fPoly_face_singleton
  have hderiv : P.hPoly.derivative = P.fPoly.derivative.comp (Polynomial.X - 1) := by
    rw [hPoly_def, Polynomial.derivative_comp]; simp
  rw [Polynomial.sum_comp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp,
    Polynomial.natCast_comp, Polynomial.X_comp, ← hderiv] at hcomp
  simpa only [← hPoly_def] using hcomp

/-- Buchstaber's differential relation on the bivariate `H`-polynomial:
`(∂_α + ∂_t) H(P)(α, t) = ∑_{f : F} H(G_{f})(α, t)`. -/
theorem IsSimpleCombPolytope.pderiv_add_pderiv_biHPoly [DecidableEq F] [Fintype F]
    {P : CombPolytope F} (hP : P.IsSimpleCombPolytope) :
    MvPolynomial.pderiv 0 P.biHPoly + MvPolynomial.pderiv 1 P.biHPoly =
      ∑ f : F, (P.face {f}).biHPoly := by
  rcases Nat.eq_zero_or_pos P.dim with hd0 | hdpos
  · have hempty : IsEmpty F := ⟨fun f ↦ by
      have h1 := hP.card_le_dim (hP.singleton_mem f)
      rw [Finset.card_singleton, hd0] at h1; omega⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, biHPoly_def, hd0, homogenizePoly_def,
      Finset.sum_range_one]; simp
  · rw [biHPoly_def, pderiv_add_pderiv_homogenizePoly hdpos, ← hP.sum_hPoly_face_singleton,
      homogenizePoly_sum]
    exact Finset.sum_congr rfl fun f _ ↦ by rw [biHPoly_def, dim_face, Finset.card_singleton]

end BoundaryDerivative

end CombPolytope
