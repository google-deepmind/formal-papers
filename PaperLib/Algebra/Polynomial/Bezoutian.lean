module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Univariate Polynomial Bézoutian Matrices, Bivariate Difference Quotients, and Rank

This module develops the classical Bézoutian matrix of univariate polynomials over commutative
rings and fields (Bézout 1764, Sylvester 1853, Barnett 1972, Heinig and Rost 1984):

1. **Bézoutian coefficients and matrices (`Polynomial.bezoutianCoeff`,
   `Polynomial.bezoutianMatrix`)**: characteristic-free coefficients of
   `(f(X) g(Y) - g(X) f(Y)) / (X - Y)` and its `n × n` matrix, with symmetry, alternating
   bilinearity, functoriality, and `bezoutianCoeff_step`.
2. **Bivariate and confluent identities (`Polynomial.sum_bezoutianMatrix_mul_pow_mul_sub`,
   `Polynomial.sum_bezoutianMatrix_mul_pow_eq_div`,
   `Polynomial.sum_bezoutianMatrix_mul_pow_self`)**: `(x - y) ∑_{i, j < n} B_{i, j} x^i y^j =
   f(x) g(y) - g(x) f(y)`, difference quotients for `x ≠ y`, and `f'(x) g(x) - g'(x) f(x)`.
3. **Padding invariance, rank, and coprimality (`Polynomial.rank_bezoutianMatrix_eq_of_le`,
   `Polynomial.rank_bezoutianMatrix`, `Polynomial.isUnit_bezoutianMatrix_iff_isCoprime`)**: over a
   field `K`, `(bezoutianMatrix n f g).rank = max f.natDegree g.natDegree -
   (EuclideanDomain.gcd f g).natDegree` via `AdjoinRoot f` and `bezoutianMatrix f.natDegree f 1`.
4. **Concrete witnesses and sharpness**: rank-`2` cubic witness over `ZMod 2`, full-rank coprime
   quadratic witness over `ℚ`, and degree-bound / zero-dimension sharpness counterexamples.

## Main declarations

* `Polynomial.bezoutianCoeff`, `Polynomial.bezoutianMatrix`,
  `Polynomial.bezoutianMatrix_transpose`, `Polynomial.isSymm_bezoutianMatrix`,
  `Polynomial.bezoutianMatrix_swap`, `Polynomial.bezoutianMatrix_map`.
* `Polynomial.sum_bezoutianMatrix_mul_pow_mul_sub`,
  `Polynomial.dotProduct_bezoutianMatrix_mulVec_pow_mul_sub`,
  `Polynomial.sum_bezoutianMatrix_mul_pow_eq_div`, `Polynomial.sum_bezoutianMatrix_mul_pow_self`.
* `Polynomial.rank_bezoutianMatrix_eq_of_le`, `Polynomial.rank_bezoutianMatrix`,
  `Polynomial.rank_bezoutianMatrix_mul_left_of_isCoprime`,
  `Polynomial.rank_bezoutianMatrix_of_isCoprime`,
  `Polynomial.rank_bezoutianMatrix_eq_of_isCoprime`,
  `Polynomial.isUnit_bezoutianMatrix_iff_isCoprime`,
  `Polynomial.isUnit_bezoutianMatrix_iff_isCoprime_of_pos`,
  `Polynomial.det_bezoutianMatrix_ne_zero_iff_isCoprime`.
* `Polynomial.natDegree_gcd_zmod_two_cubic_witness`,
  `Polynomial.bezoutianMatrix_zmod_two_cubic_witness`,
  `Polynomial.rank_bezoutianMatrix_zmod_two_cubic_witness`,
  `Polynomial.isUnit_bezoutianMatrix_rat_quad_witness`,
  `Polynomial.rank_bezoutianMatrix_rat_quad_witness`,
  `Polynomial.rank_bezoutianMatrix_degree_bound_sharpness`,
  `Polynomial.isUnit_bezoutianMatrix_zero_dim_sharpness`.

## References

* Hengfeng Liu, Chunming Tang, Cuiling Fan, Zhengchun Zhou, *Rank Distribution and Dynamics of
  Gram Matrices from Binary m-Sequences with Applications to LCD Codes*, arXiv:2604.26387 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

open scoped Matrix

/-! ### 1. Bézoutian Coefficients and Matrices -/

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The `(i, j)`-th Bézoutian coefficient of `f, g : R[X]`, equal to the coefficient of `X^i Y^j`
in `(f(X) g(Y) - g(X) f(Y)) / (X - Y)`. -/
def bezoutianCoeff (f g : R[X]) (i j : ℕ) : R :=
  ∑ r ∈ Finset.range (min i j + 1),
    (f.coeff (i + j + 1 - r) * g.coeff r - g.coeff (i + j + 1 - r) * f.coeff r)

/-- Definitional unfolding of `Polynomial.bezoutianCoeff`. -/
theorem bezoutianCoeff_def (f g : R[X]) (i j : ℕ) :
    bezoutianCoeff f g i j = ∑ r ∈ Finset.range (min i j + 1),
      (f.coeff (i + j + 1 - r) * g.coeff r - g.coeff (i + j + 1 - r) * f.coeff r) := by rfl

/-- Symmetry of `Polynomial.bezoutianCoeff` in the indices `i` and `j`. -/
theorem bezoutianCoeff_comm (f g : R[X]) (i j : ℕ) :
    bezoutianCoeff f g i j = bezoutianCoeff f g j i := by
  simp only [bezoutianCoeff, Nat.min_comm i j, Nat.add_comm i j]

/-- Swapping `f` and `g` negates `Polynomial.bezoutianCoeff`. -/
theorem bezoutianCoeff_swap (f g : R[X]) (i j : ℕ) :
    bezoutianCoeff g f i j = -bezoutianCoeff f g i j := by
  simp only [bezoutianCoeff, ← Finset.sum_neg_distrib, neg_sub]

/-- Diagonal vanishing of `Polynomial.bezoutianCoeff` when both polynomials coincide. -/
@[simp] theorem bezoutianCoeff_self (f : R[X]) (i j : ℕ) : bezoutianCoeff f f i j = 0 := by
  simp [bezoutianCoeff]

/-- Left zero-vanishing of `Polynomial.bezoutianCoeff`. -/
@[simp] theorem bezoutianCoeff_zero_left (g : R[X]) (i j : ℕ) : bezoutianCoeff 0 g i j = 0 := by
  simp [bezoutianCoeff]

/-- Right zero-vanishing of `Polynomial.bezoutianCoeff`. -/
@[simp] theorem bezoutianCoeff_zero_right (f : R[X]) (i j : ℕ) : bezoutianCoeff f 0 i j = 0 := by
  simp [bezoutianCoeff]

/-- Left additivity of `Polynomial.bezoutianCoeff`. -/
theorem bezoutianCoeff_add_left (f₁ f₂ g : R[X]) (i j : ℕ) :
    bezoutianCoeff (f₁ + f₂) g i j = bezoutianCoeff f₁ g i j + bezoutianCoeff f₂ g i j := by
  simp only [bezoutianCoeff, coeff_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right additivity of `Polynomial.bezoutianCoeff`. -/
theorem bezoutianCoeff_add_right (f g₁ g₂ : R[X]) (i j : ℕ) :
    bezoutianCoeff f (g₁ + g₂) i j = bezoutianCoeff f g₁ i j + bezoutianCoeff f g₂ i j := by
  simp only [bezoutianCoeff, coeff_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left negation linearity of `Polynomial.bezoutianCoeff`. -/
@[simp] theorem bezoutianCoeff_neg_left (f g : R[X]) (i j : ℕ) :
    bezoutianCoeff (-f) g i j = -bezoutianCoeff f g i j := by
  simp only [bezoutianCoeff, coeff_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right negation linearity of `Polynomial.bezoutianCoeff`. -/
@[simp] theorem bezoutianCoeff_neg_right (f g : R[X]) (i j : ℕ) :
    bezoutianCoeff f (-g) i j = -bezoutianCoeff f g i j := by
  rw [bezoutianCoeff_swap, bezoutianCoeff_neg_left, bezoutianCoeff_swap, neg_neg]

/-- Left subtraction linearity of `Polynomial.bezoutianCoeff`. -/
theorem bezoutianCoeff_sub_left (f₁ f₂ g : R[X]) (i j : ℕ) :
    bezoutianCoeff (f₁ - f₂) g i j = bezoutianCoeff f₁ g i j - bezoutianCoeff f₂ g i j := by
  rw [sub_eq_add_neg, bezoutianCoeff_add_left, bezoutianCoeff_neg_left, sub_eq_add_neg]

/-- Right subtraction linearity of `Polynomial.bezoutianCoeff`. -/
theorem bezoutianCoeff_sub_right (f g₁ g₂ : R[X]) (i j : ℕ) :
    bezoutianCoeff f (g₁ - g₂) i j = bezoutianCoeff f g₁ i j - bezoutianCoeff f g₂ i j := by
  rw [sub_eq_add_neg, bezoutianCoeff_add_right, bezoutianCoeff_neg_right, sub_eq_add_neg]

/-- Left `C`-multiplication linearity of `Polynomial.bezoutianCoeff`. -/
theorem bezoutianCoeff_C_mul_left (c : R) (f g : R[X]) (i j : ℕ) :
    bezoutianCoeff (C c * f) g i j = c * bezoutianCoeff f g i j := by
  simp only [bezoutianCoeff, coeff_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right `C`-multiplication linearity of `Polynomial.bezoutianCoeff`. -/
theorem bezoutianCoeff_C_mul_right (c : R) (f g : R[X]) (i j : ℕ) :
    bezoutianCoeff f (C c * g) i j = c * bezoutianCoeff f g i j := by
  rw [bezoutianCoeff_swap, bezoutianCoeff_C_mul_left, bezoutianCoeff_swap, mul_neg, neg_neg]

/-- Left scalar-multiplication linearity of `Polynomial.bezoutianCoeff`. -/
@[simp] theorem bezoutianCoeff_smul_left (c : R) (f g : R[X]) (i j : ℕ) :
    bezoutianCoeff (c • f) g i j = c * bezoutianCoeff f g i j := by
  rw [← C_mul', bezoutianCoeff_C_mul_left]

/-- Right scalar-multiplication linearity of `Polynomial.bezoutianCoeff`. -/
@[simp] theorem bezoutianCoeff_smul_right (c : R) (f g : R[X]) (i j : ℕ) :
    bezoutianCoeff f (c • g) i j = c * bezoutianCoeff f g i j := by
  rw [← C_mul', bezoutianCoeff_C_mul_right]

/-- Compatibility of `Polynomial.bezoutianCoeff` with ring homomorphisms. -/
theorem bezoutianCoeff_map (φ : R →+* S) (f g : R[X]) (i j : ℕ) :
    bezoutianCoeff (f.map φ) (g.map φ) i j = φ (bezoutianCoeff f g i j) := by
  simp [bezoutianCoeff]

/-- Evaluation of `Polynomial.bezoutianCoeff` along the top boundary `i = 0`. -/
theorem bezoutianCoeff_zero_index_left (f g : R[X]) (j : ℕ) :
    bezoutianCoeff f g 0 j = f.coeff (j + 1) * g.coeff 0 - g.coeff (j + 1) * f.coeff 0 := by
  simp [bezoutianCoeff]

/-- Evaluation of `Polynomial.bezoutianCoeff` along the left boundary `j = 0`. -/
theorem bezoutianCoeff_zero_index_right (f g : R[X]) (i : ℕ) :
    bezoutianCoeff f g i 0 = f.coeff (i + 1) * g.coeff 0 - g.coeff (i + 1) * f.coeff 0 := by
  simp [bezoutianCoeff]

/-- Fundamental diagonal-shift recurrence for Bézoutian coefficients:
`b_{i, j+1} - b_{i+1, j} = f_{i+1} g_{j+1} - g_{i+1} f_{j+1}` for all `i, j : ℕ`. -/
theorem bezoutianCoeff_step (f g : R[X]) (i j : ℕ) :
    bezoutianCoeff f g i (j + 1) - bezoutianCoeff f g (i + 1) j =
      f.coeff (i + 1) * g.coeff (j + 1) - g.coeff (i + 1) * f.coeff (j + 1) := by
  have hsum : i + (j + 1) + 1 = (i + 1) + j + 1 := by omega
  simp only [bezoutianCoeff, hsum]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega),
      Finset.sum_range_succ (n := i + 1), show i + 1 + j + 1 - (i + 1) = j + 1 by omega]; ring
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_right (by omega)]; ring
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega),
      Finset.sum_range_succ (n := j + 1), show i + 1 + j + 1 - (j + 1) = i + 1 by omega]; ring

/-- Vanishing of `Polynomial.bezoutianCoeff f g i j` whenever both `f` and `g` have natural degree
at most `max i j`. -/
theorem bezoutianCoeff_eq_zero_of_natDegree_le {f g : R[X]} {i j : ℕ}
    (hf : f.natDegree ≤ max i j) (hg : g.natDegree ≤ max i j) :
    bezoutianCoeff f g i j = 0 :=
  Finset.sum_eq_zero fun r hr ↦ by
    have hgt : max i j < i + j + 1 - r := by rw [Finset.mem_range] at hr; omega
    rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt hgt),
      coeff_eq_zero_of_natDegree_lt (hg.trans_lt hgt)]; ring

/-- The `n × n` Bézoutian matrix of univariate polynomials `f, g : R[X]`, with `(i, j)`-entry
`bezoutianCoeff f g i j`. -/
def bezoutianMatrix (n : ℕ) (f g : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦ bezoutianCoeff f g i j

/-- Definitional unfolding of `Polynomial.bezoutianMatrix`. -/
theorem bezoutianMatrix_def (n : ℕ) (f g : R[X]) :
    bezoutianMatrix n f g = Matrix.of fun i j : Fin n ↦ bezoutianCoeff f g i j := by rfl

/-- Entrywise evaluation of `Polynomial.bezoutianMatrix`. -/
@[simp] theorem bezoutianMatrix_apply (n : ℕ) (f g : R[X]) (i j : Fin n) :
    bezoutianMatrix n f g i j = bezoutianCoeff f g i j := by rfl

/-- Symmetry of `Polynomial.bezoutianMatrix` under matrix transposition. -/
@[simp] theorem bezoutianMatrix_transpose (n : ℕ) (f g : R[X]) :
    (bezoutianMatrix n f g)ᵀ = bezoutianMatrix n f g := by ext; simp [bezoutianCoeff_comm]

/-- Every Bézoutian matrix is symmetric (`Matrix.IsSymm`). -/
theorem isSymm_bezoutianMatrix (n : ℕ) (f g : R[X]) : (bezoutianMatrix n f g).IsSymm :=
  bezoutianMatrix_transpose n f g

/-- Swapping `f` and `g` negates `Polynomial.bezoutianMatrix`. -/
theorem bezoutianMatrix_swap (n : ℕ) (f g : R[X]) :
    bezoutianMatrix n g f = -bezoutianMatrix n f g :=
  Matrix.ext fun i j ↦ bezoutianCoeff_swap f g i j

/-- Diagonal vanishing of `Polynomial.bezoutianMatrix` when both polynomials coincide. -/
@[simp] theorem bezoutianMatrix_self (n : ℕ) (f : R[X]) : bezoutianMatrix n f f = 0 :=
  Matrix.ext fun i j ↦ bezoutianCoeff_self f i j

/-- Left zero-vanishing of `Polynomial.bezoutianMatrix`. -/
@[simp] theorem bezoutianMatrix_zero_left (n : ℕ) (g : R[X]) : bezoutianMatrix n 0 g = 0 :=
  Matrix.ext fun i j ↦ bezoutianCoeff_zero_left g i j

/-- Right zero-vanishing of `Polynomial.bezoutianMatrix`. -/
@[simp] theorem bezoutianMatrix_zero_right (n : ℕ) (f : R[X]) : bezoutianMatrix n f 0 = 0 :=
  Matrix.ext fun i j ↦ bezoutianCoeff_zero_right f i j

/-- Left additivity of `Polynomial.bezoutianMatrix`. -/
theorem bezoutianMatrix_add_left (n : ℕ) (f₁ f₂ g : R[X]) :
    bezoutianMatrix n (f₁ + f₂) g = bezoutianMatrix n f₁ g + bezoutianMatrix n f₂ g :=
  Matrix.ext fun i j ↦ bezoutianCoeff_add_left f₁ f₂ g i j

/-- Right additivity of `Polynomial.bezoutianMatrix`. -/
theorem bezoutianMatrix_add_right (n : ℕ) (f g₁ g₂ : R[X]) :
    bezoutianMatrix n f (g₁ + g₂) = bezoutianMatrix n f g₁ + bezoutianMatrix n f g₂ :=
  Matrix.ext fun i j ↦ bezoutianCoeff_add_right f g₁ g₂ i j

/-- Left negation linearity of `Polynomial.bezoutianMatrix`. -/
@[simp] theorem bezoutianMatrix_neg_left (n : ℕ) (f g : R[X]) :
    bezoutianMatrix n (-f) g = -bezoutianMatrix n f g := by ext; simp

/-- Right negation linearity of `Polynomial.bezoutianMatrix`. -/
@[simp] theorem bezoutianMatrix_neg_right (n : ℕ) (f g : R[X]) :
    bezoutianMatrix n f (-g) = -bezoutianMatrix n f g := by ext; simp

/-- Left subtraction linearity of `Polynomial.bezoutianMatrix`. -/
theorem bezoutianMatrix_sub_left (n : ℕ) (f₁ f₂ g : R[X]) :
    bezoutianMatrix n (f₁ - f₂) g = bezoutianMatrix n f₁ g - bezoutianMatrix n f₂ g :=
  Matrix.ext fun i j ↦ bezoutianCoeff_sub_left f₁ f₂ g i j

/-- Right subtraction linearity of `Polynomial.bezoutianMatrix`. -/
theorem bezoutianMatrix_sub_right (n : ℕ) (f g₁ g₂ : R[X]) :
    bezoutianMatrix n f (g₁ - g₂) = bezoutianMatrix n f g₁ - bezoutianMatrix n f g₂ :=
  Matrix.ext fun i j ↦ bezoutianCoeff_sub_right f g₁ g₂ i j

/-- Left `C`-multiplication linearity of `Polynomial.bezoutianMatrix`. -/
theorem bezoutianMatrix_C_mul_left (n : ℕ) (c : R) (f g : R[X]) :
    bezoutianMatrix n (C c * f) g = c • bezoutianMatrix n f g :=
  Matrix.ext fun i j ↦ bezoutianCoeff_C_mul_left c f g i j

/-- Right `C`-multiplication linearity of `Polynomial.bezoutianMatrix`. -/
theorem bezoutianMatrix_C_mul_right (n : ℕ) (c : R) (f g : R[X]) :
    bezoutianMatrix n f (C c * g) = c • bezoutianMatrix n f g :=
  Matrix.ext fun i j ↦ bezoutianCoeff_C_mul_right c f g i j

/-- Left scalar-multiplication linearity of `Polynomial.bezoutianMatrix`. -/
@[simp] theorem bezoutianMatrix_smul_left (n : ℕ) (c : R) (f g : R[X]) :
    bezoutianMatrix n (c • f) g = c • bezoutianMatrix n f g := by ext; simp

/-- Right scalar-multiplication linearity of `Polynomial.bezoutianMatrix`. -/
@[simp] theorem bezoutianMatrix_smul_right (n : ℕ) (c : R) (f g : R[X]) :
    bezoutianMatrix n f (c • g) = c • bezoutianMatrix n f g := by ext; simp

/-- Adding a constant-polynomial multiple of `f` to `g` leaves `bezoutianMatrix` unchanged. -/
@[simp] theorem bezoutianMatrix_add_C_mul_self_right (n : ℕ) (c : R) (f g : R[X]) :
    bezoutianMatrix n f (g + C c * f) = bezoutianMatrix n f g := by
  simp [bezoutianMatrix_add_right, bezoutianMatrix_C_mul_right]

/-- Adding a constant-polynomial multiple of `g` to `f` leaves `bezoutianMatrix` unchanged. -/
@[simp] theorem bezoutianMatrix_add_C_mul_self_left (n : ℕ) (c : R) (f g : R[X]) :
    bezoutianMatrix n (f + C c * g) g = bezoutianMatrix n f g := by
  simp [bezoutianMatrix_add_left, bezoutianMatrix_C_mul_left]

/-- Ring-homomorphism functoriality of `Polynomial.bezoutianMatrix`. -/
theorem bezoutianMatrix_map (φ : R →+* S) (n : ℕ) (f g : R[X]) :
    (bezoutianMatrix n f g).map φ = bezoutianMatrix n (f.map φ) (g.map φ) :=
  Matrix.ext fun i j ↦ (bezoutianCoeff_map φ f g i j).symm

/-- Ring-homomorphism functoriality for the determinant of `Polynomial.bezoutianMatrix`. -/
theorem det_bezoutianMatrix_map (φ : R →+* S) (n : ℕ) (f g : R[X]) :
    φ (bezoutianMatrix n f g).det = (bezoutianMatrix n (f.map φ) (g.map φ)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, bezoutianMatrix_map]

/-! ### 2. Bivariate Difference-Quotient and Confluent Evaluation Identities -/

/-- Fundamental bivariate polynomial evaluation identity for the Bézoutian matrix over any
commutative ring: if `f.natDegree ≤ n` and `g.natDegree ≤ n`, then
`(x - y) * ∑_{i, j < n} B_{i, j} x^i y^j = f(x) g(y) - g(x) f(y)` for all `x, y : R`. -/
theorem sum_bezoutianMatrix_mul_pow_mul_sub {n : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) (x y : R) :
    (x - y) * (∑ i : Fin n, ∑ j : Fin n, bezoutianMatrix n f g i j * x ^ (i : ℕ) * y ^ (j : ℕ)) =
      f.eval x * g.eval y - g.eval x * f.eval y := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hf) x, eval_eq_sum_range' (Nat.lt_succ_of_le hg) y,
    eval_eq_sum_range' (Nat.lt_succ_of_le hg) x, eval_eq_sum_range' (Nat.lt_succ_of_le hf) y,
    Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hfin : (∑ i : Fin n, ∑ j : Fin n, bezoutianMatrix n f g i j * x ^ (i : ℕ) * y ^ (j : ℕ)) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, bezoutianCoeff f g i j * x ^ i * y ^ j := by
    simp only [bezoutianMatrix_apply]
    rw [Fin.sum_univ_eq_sum_range
      (fun i ↦ ∑ j : Fin n, bezoutianCoeff f g i j * x ^ i * y ^ (j : ℕ))]
    exact Finset.sum_congr rfl fun i _ ↦
      Fin.sum_univ_eq_sum_range (fun j ↦ bezoutianCoeff f g i j * x ^ i * y ^ j) n
  have hrhs : (∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n + 1),
      (f.coeff u * x ^ u * (g.coeff v * y ^ v) - g.coeff u * x ^ u * (f.coeff v * y ^ v))) =
      ∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n + 1),
        (f.coeff u * g.coeff v - g.coeff u * f.coeff v) * x ^ u * y ^ v :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hx_term :
      x * (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, bezoutianCoeff f g i j * x ^ i * y ^ j) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n + 1),
        bezoutianCoeff f g i j * x ^ (i + 1) * y ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_range_succ,
      bezoutianCoeff_eq_zero_of_natDegree_le (hf.trans (le_max_right i n))
        (hg.trans (le_max_right i n)),
      zero_mul, zero_mul, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hy_term :
      y * (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, bezoutianCoeff f g i j * x ^ i * y ^ j) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range n,
        bezoutianCoeff f g i j * x ^ i * y ^ (j + 1) := by
    symm
    have hn : (∑ j ∈ Finset.range n, bezoutianCoeff f g n j * x ^ n * y ^ (j + 1)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [bezoutianCoeff_eq_zero_of_natDegree_le (hf.trans (le_max_left n j))
          (hg.trans (le_max_left n j)), zero_mul, zero_mul]
    rw [Finset.sum_range_succ, hn, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htop_eq : ∀ j, f.coeff 0 * g.coeff (j + 1) - g.coeff 0 * f.coeff (j + 1) =
      -bezoutianCoeff f g 0 j := fun j ↦ by rw [bezoutianCoeff_zero_index_left]; ring
  rw [hrhs, hfin, sub_mul, hx_term, hy_term, Finset.sum_range_succ' _ n]
  simp_rw [Finset.sum_range_succ' _ n]
  simp only [pow_zero, mul_one, Finset.sum_add_distrib,
    show f.coeff 0 * g.coeff 0 - g.coeff 0 * f.coeff 0 = 0 by ring, add_zero]
  simp_rw [htop_eq, neg_mul, Finset.sum_neg_distrib, ← bezoutianCoeff_zero_index_right f g,
    ← bezoutianCoeff_step f g, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Matrix-vector bilinear-form formulation of `sum_bezoutianMatrix_mul_pow_mul_sub`. -/
theorem dotProduct_bezoutianMatrix_mulVec_pow_mul_sub {n : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) (x y : R) :
    (x - y) * ((fun i : Fin n ↦ x ^ (i : ℕ)) ⬝ᵥ
      (bezoutianMatrix n f g *ᵥ fun j : Fin n ↦ y ^ (j : ℕ))) =
      f.eval x * g.eval y - g.eval x * f.eval y := by
  rw [← sum_bezoutianMatrix_mul_pow_mul_sub hf hg x y]; congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Confluent Darboux--Christoffel diagonal evaluation identity: evaluating the Bézoutian bilinear
form along `y = x` recovers the Wronskian `f'(x) g(x) - g'(x) f(x)` over any commutative ring. -/
theorem sum_bezoutianMatrix_mul_pow_self {n : ℕ} {f g : R[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) (x : R) :
    (∑ i : Fin n, ∑ j : Fin n, bezoutianMatrix n f g i j * x ^ (i : ℕ) * x ^ (j : ℕ)) =
      f.derivative.eval x * g.eval x - g.derivative.eval x * f.eval x := by
  let fP : R[X][X] := f.map C
  let gP : R[X][X] := g.map C
  have hid := sum_bezoutianMatrix_mul_pow_mul_sub
    (natDegree_map_le.trans hf : fP.natDegree ≤ n)
    (natDegree_map_le.trans hg : gP.natDegree ≤ n) X (C x)
  have hfX : fP.eval X = f := by simp [fP, eval_map, eval₂_C_X]
  have hgX : gP.eval X = g := by simp [gP, eval_map, eval₂_C_X]
  have hfC : fP.eval (C x) = C (f.eval x) := by simp [fP, eval_map, ← coe_evalRingHom]
  have hgC : gP.eval (C x) = C (g.eval x) := by simp [gP, eval_map, ← coe_evalRingHom]
  rw [hfX, hgX, hfC, hgC] at hid
  set Q : R[X] :=
    ∑ i : Fin n, ∑ j : Fin n, bezoutianMatrix n fP gP i j * X ^ (i : ℕ) * (C x) ^ (j : ℕ)
  have hderiv := congrArg (fun p : R[X] ↦ p.derivative.eval x) hid
  have hlhs : ((X - C x) * Q).derivative.eval x = Q.eval x := by simp [derivative_mul]
  have hrhs : (f * C (g.eval x) - g * C (f.eval x)).derivative.eval x =
      f.derivative.eval x * g.eval x - g.derivative.eval x * f.eval x := by
    simp [derivative_sub, derivative_mul]
  rw [hlhs, hrhs] at hderiv
  rw [← hderiv, ← coe_evalRingHom]
  simp only [Q, map_sum, map_mul, map_pow, coe_evalRingHom, eval_X, eval_C]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show bezoutianMatrix n fP gP i j = C (bezoutianMatrix n f g i j) by
    simpa [fP, gP] using (congrFun (congrFun (bezoutianMatrix_map C n f g) i) j).symm, eval_C]

end CommRing

section DifferenceQuotientField

variable {K : Type*} [Field K]

/-- Difference-quotient evaluation formula for the Bézoutian matrix over a field: for `x ≠ y` and
polynomials `f, g : K[X]` of degree at most `n`,
`∑_{i, j < n} B_{i, j} x^i y^j = (f(x) g(y) - g(x) f(y)) / (x - y)`. -/
theorem sum_bezoutianMatrix_mul_pow_eq_div {n : ℕ} {f g : K[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) {x y : K} (hxy : x ≠ y) :
    (∑ i : Fin n, ∑ j : Fin n, bezoutianMatrix n f g i j * x ^ (i : ℕ) * y ^ (j : ℕ)) =
      (f.eval x * g.eval y - g.eval x * f.eval y) / (x - y) := by
  rw [eq_div_iff (sub_ne_zero.mpr hxy), mul_comm]
  exact sum_bezoutianMatrix_mul_pow_mul_sub hf hg x y

end DifferenceQuotientField

/-! ### 3. Padding Invariance, Rank Formula, and Coprime Invertibility -/

section RankField

private lemma sum_ite_fin_eq {K : Type*} [Semiring K] {m : ℕ} (k : ℕ) (F : Fin m → K) :
    (∑ a : Fin m, (if k = (a : ℕ) then (1 : K) else 0) * F a) =
      if h : k < m then F ⟨k, h⟩ else 0 := by
  split_ifs with hk
  · rw [Fintype.sum_eq_single (⟨k, hk⟩ : Fin m) fun a ha ↦ by
      simp [show k ≠ (a : ℕ) from fun h ↦ ha (Fin.ext h.symm)]]; simp
  · exact Finset.sum_eq_zero fun a _ ↦ by simp [show k ≠ (a : ℕ) by omega]

/-- Padding invariance of the Bézoutian matrix rank: if `f.natDegree ≤ m`, `g.natDegree ≤ m`,
and `m ≤ n`, then the `n × n` and `m × m` Bézoutian matrices have the same rank. -/
theorem rank_bezoutianMatrix_eq_of_le {K : Type*} [Field K] {m n : ℕ} {f g : K[X]}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ m) (hmn : m ≤ n) :
    (bezoutianMatrix n f g).rank = (bezoutianMatrix m f g).rank := by
  refine le_antisymm ?_ ?_
  · let P : Matrix (Fin n) (Fin m) K := Matrix.of fun i a ↦ if (i : ℕ) = (a : ℕ) then 1 else 0
    have hfac : bezoutianMatrix n f g = P * bezoutianMatrix m f g * Pᵀ := by
      ext i j
      simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
        bezoutianMatrix_apply, sum_ite_fin_eq (i : ℕ)]
      simp_rw [mul_comm _ (if (j : ℕ) = _ then (1 : K) else 0), sum_ite_fin_eq (j : ℕ)]
      split_ifs with hj hi
      · rfl
      · exact bezoutianCoeff_eq_zero_of_natDegree_le
          (hf.trans ((not_lt.mp hi).trans (le_max_left _ _)))
          (hg.trans ((not_lt.mp hi).trans (le_max_left _ _)))
      · exact bezoutianCoeff_eq_zero_of_natDegree_le
          (hf.trans ((not_lt.mp hj).trans (le_max_right _ _)))
          (hg.trans ((not_lt.mp hj).trans (le_max_right _ _)))
    rw [hfac]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [← show (bezoutianMatrix n f g).submatrix (Fin.castLE hmn) (Fin.castLE hmn) =
        bezoutianMatrix m f g from Matrix.ext fun _ _ ↦ rfl]
    exact Matrix.rank_submatrix_le _ _ _

private lemma bezoutianCoeff_one_right {R : Type*} [CommRing R] (f : R[X]) (i j : ℕ) :
    bezoutianCoeff f 1 i j = f.coeff (i + j + 1) := by
  rw [bezoutianCoeff, Finset.sum_eq_single 0]
  · simp [coeff_one]
  · intro r hr hr0; rw [Finset.mem_range] at hr
    simp [coeff_one, hr0, show i + j + 1 - r ≠ 0 by omega]
  · simp

private lemma isUnit_bezoutianMatrix_one_right {K : Type*} [Field K] {f : K[X]} (hf : f.Monic) :
    IsUnit (bezoutianMatrix f.natDegree f 1) := by
  let A := bezoutianMatrix f.natDegree f 1
  let P : Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
    Matrix.of fun a j ↦ if a = j.rev then 1 else 0
  have hAP : ∀ i j : Fin f.natDegree, (A * P) i j = f.coeff ((i : ℕ) + (j.rev : ℕ) + 1) :=
    fun i j ↦ by simp [A, P, Matrix.mul_apply, bezoutianCoeff_one_right]
  have htri : (A * P).IsUpperTriangular := fun i j hij ↦ by
    have hij' : (j : ℕ) < (i : ℕ) := hij
    rw [hAP, coeff_eq_zero_of_natDegree_lt (by rw [Fin.val_rev]; omega)]
  have hdet : (A * P).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [hAP, show (i : ℕ) + (i.rev : ℕ) + 1 = f.natDegree by rw [Fin.val_rev]; omega,
      coeff_natDegree, hf.leadingCoeff]
  rw [Matrix.det_mul] at hdet
  exact (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet))

private theorem bezoutian_adjoinRoot_mul_eq {K : Type*} [Field K] {f g : K[X]}
    (hg : g.natDegree ≤ f.natDegree) :
    (X - C (AdjoinRoot.root f)) * (∑ a : Fin f.natDegree, C (∑ b : Fin f.natDegree,
        bezoutianMatrix f.natDegree f g b a • AdjoinRoot.root f ^ (b : ℕ)) * X ^ (a : ℕ)) =
      f.map (AdjoinRoot.of f) * C (AdjoinRoot.mk f g) := by
  let φ : K →+* (AdjoinRoot f)[X] := C.comp (AdjoinRoot.of f)
  have hid := sum_bezoutianMatrix_mul_pow_mul_sub
    (natDegree_map_le : (f.map φ).natDegree ≤ f.natDegree)
    (natDegree_map_le.trans hg : (g.map φ).natDegree ≤ f.natDegree) X (C (AdjoinRoot.root f))
  have heval : ∀ p : K[X], (p.map φ).eval (C (AdjoinRoot.root f)) = C (AdjoinRoot.mk f p) :=
    fun p ↦ by
      rw [eval_map, show eval₂ φ (C (AdjoinRoot.root f)) p =
          C (eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) p) by
        simpa [φ] using (hom_eval₂ p (AdjoinRoot.of f) C (AdjoinRoot.root f)).symm,
        ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]
  have hlhs : (∑ a : Fin f.natDegree, ∑ b : Fin f.natDegree, bezoutianMatrix f.natDegree
        (f.map φ) (g.map φ) a b * X ^ (a : ℕ) * C (AdjoinRoot.root f) ^ (b : ℕ)) =
      ∑ a : Fin f.natDegree, C (∑ b : Fin f.natDegree,
        bezoutianMatrix f.natDegree f g b a • AdjoinRoot.root f ^ (b : ℕ)) * X ^ (a : ℕ) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hm := congrFun (congrFun (bezoutianMatrix_map φ f.natDegree f g) a) b
    simp only [Matrix.map_apply, φ, RingHom.comp_apply, bezoutianMatrix_apply] at hm
    rw [bezoutianMatrix_apply, bezoutianMatrix_apply, ← hm, bezoutianCoeff_comm, ← map_pow,
      mul_right_comm _ (X ^ (a : ℕ)), ← map_mul, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  rw [hlhs, show (f.map φ).eval X = f.map (AdjoinRoot.of f) by
    simp [φ, ← Polynomial.map_map, eval_map, eval₂_C_X],
    heval f, heval g, AdjoinRoot.mk_self, C_0, mul_zero, sub_zero] at hid
  exact hid

private theorem bezoutian_adjoinRoot_col_eq {K : Type*} [Field K] {f g : K[X]}
    (hg : g.natDegree ≤ f.natDegree) (i : Fin f.natDegree) :
    (∑ b : Fin f.natDegree,
        bezoutianMatrix f.natDegree f g b i • AdjoinRoot.root f ^ (b : ℕ)) =
      AdjoinRoot.mk f g * ∑ b : Fin f.natDegree,
        bezoutianMatrix f.natDegree f 1 b i • AdjoinRoot.root f ^ (b : ℕ) := by
  have hg_eq := bezoutian_adjoinRoot_mul_eq (f := f) hg
  have h1_eq := bezoutian_adjoinRoot_mul_eq (f := f) (g := 1) (by simp)
  rw [map_one, C_1, mul_one] at h1_eq
  rw [← h1_eq, mul_assoc, Finset.sum_mul] at hg_eq
  simp_rw [mul_right_comm _ (X ^ _), ← C_mul, mul_comm _ (AdjoinRoot.mk f g)] at hg_eq
  have hcoeff := congrArg (fun p : (AdjoinRoot f)[X] ↦ p.coeff (i : ℕ))
    ((monic_X_sub_C (AdjoinRoot.root f)).isRegular.left hg_eq)
  simpa only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    ← Fin.ext_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hcoeff

private theorem rank_bezoutianMatrix_monic {K : Type*} [Field K] [DecidableEq K] {f g : K[X]}
    (hf : f.Monic) (hg : g.natDegree ≤ f.natDegree) :
    (bezoutianMatrix f.natDegree f g).rank =
      f.natDegree - (EuclideanDomain.gcd f g).natDegree := by
  let B := bezoutianMatrix f.natDegree f g
  let B₁ := bezoutianMatrix f.natDegree f 1
  let e₂ : (Fin f.natDegree → K) ≃ₗ[K] AdjoinRoot f :=
    (AdjoinRoot.powerBasisAux' hf).equivFun.symm
  let M : AdjoinRoot f →ₗ[K] AdjoinRoot f := Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.mk f g)
  let L : degreeLT K f.natDegree →ₗ[K] AdjoinRoot f :=
    M ∘ₗ (AdjoinRoot.degreeLTEquiv hf).toLinearMap
  have he₂_mulVec : ∀ (h : K[X]) (v : Fin f.natDegree → K),
      e₂ (bezoutianMatrix f.natDegree f h *ᵥ v) = ∑ i : Fin f.natDegree, v i •
        ∑ b : Fin f.natDegree,
          bezoutianMatrix f.natDegree f h b i • AdjoinRoot.root f ^ (b : ℕ) := fun h v ↦ by
    have he : e₂ (bezoutianMatrix f.natDegree f h *ᵥ v) = ∑ b : Fin f.natDegree,
        (bezoutianMatrix f.natDegree f h *ᵥ v) b • AdjoinRoot.root f ^ (b : ℕ) := by
      dsimp only [e₂]; rw [Module.Basis.equivFun_symm_apply]
      exact Finset.sum_congr rfl fun b _ ↦
        congrArg (_ • ·) ((AdjoinRoot.powerBasis' hf).basis_eq_pow b)
    rw [he, show (∑ b : Fin f.natDegree,
          (bezoutianMatrix f.natDegree f h *ᵥ v) b • AdjoinRoot.root f ^ (b : ℕ)) =
        ∑ b : Fin f.natDegree, ∑ i : Fin f.natDegree, v i •
          (bezoutianMatrix f.natDegree f h b i • AdjoinRoot.root f ^ (b : ℕ)) from
      Finset.sum_congr rfl fun b _ ↦ by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm _ (v i), mul_smul],
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.smul_sum).symm
  have hcomm : e₂.toLinearMap ∘ₗ B.mulVecLin = M ∘ₗ (e₂.toLinearMap ∘ₗ B₁.mulVecLin) :=
    LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Matrix.mulVecLin_apply,
        Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', M, B, B₁]
      rw [he₂_mulVec g v, he₂_mulVec 1 v, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [bezoutian_adjoinRoot_col_eq hg i, mul_smul_comm]
  have hB₁_surj : Function.Surjective B₁.mulVecLin := fun w ↦ by
    obtain ⟨U, hU⟩ := isUnit_bezoutianMatrix_one_right hf
    refine ⟨U.inv *ᵥ w, ?_⟩; change B₁ *ᵥ (U.inv *ᵥ w) = w
    dsimp only [B₁]; rw [← hU, Matrix.mulVec_mulVec, Units.val_inv, Matrix.one_mulVec]
  have hrank : B.rank = Module.finrank K (LinearMap.range L) := by
    rw [← Matrix.finrank_range_mulVecLin, ← LinearEquiv.finrank_map_eq e₂, ← LinearMap.range_comp,
      hcomm,
      LinearMap.range_comp_of_range_eq_top M
        (LinearMap.range_eq_top.mpr fun x ↦ (e₂.surjective.comp hB₁_surj) x),
      ← LinearMap.range_comp_of_range_eq_top M (AdjoinRoot.degreeLTEquiv hf).range]
  set d := EuclideanDomain.gcd f g
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hf.ne_zero (EuclideanDomain.gcd_dvd_left f g)
  obtain ⟨f₁, hf₁⟩ : d ∣ f := EuclideanDomain.gcd_dvd_left f g
  obtain ⟨g₁, hg₁⟩ : d ∣ g := EuclideanDomain.gcd_dvd_right f g
  have hf₁_ne : f₁ ≠ 0 := right_ne_zero_of_mul (hf₁ ▸ hf.ne_zero)
  have hf_deg : f.natDegree = d.natDegree + f₁.natDegree := by rw [hf₁, natDegree_mul hd hf₁_ne]
  have hcop : IsCoprime f₁ g₁ := ⟨EuclideanDomain.gcdA f g, EuclideanDomain.gcdB f g,
    mul_left_cancel₀ hd <| by
      rw [show d * (EuclideanDomain.gcdA f g * f₁ + EuclideanDomain.gcdB f g * g₁) =
          (d * f₁) * EuclideanDomain.gcdA f g + (d * g₁) * EuclideanDomain.gcdB f g by ring,
        ← hf₁, ← hg₁, ← EuclideanDomain.gcd_eq_gcd_ab f g, mul_one]⟩
  have hdvd : ∀ p : K[X], f ∣ g * p ↔ f₁ ∣ p := fun p ↦ by
    rw [hf₁, hg₁, mul_assoc, mul_dvd_mul_iff_left hd]
    exact ⟨hcop.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h g₁⟩
  have hker_iff : ∀ q : degreeLT K f.natDegree,
      q ∈ LinearMap.ker L ↔ f₁ ∣ (q : K[X]) := fun q ↦ by
    rw [LinearMap.mem_ker]
    simp only [L, M, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      AdjoinRoot.degreeLTEquiv_apply,
      Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', ← map_mul, AdjoinRoot.mk_eq_zero]
    exact hdvd (q : K[X])
  have hmul_mem : ∀ u : K[X],
      f₁ * u ∈ degreeLT K f.natDegree ↔ u ∈ degreeLT K d.natDegree := fun u ↦ by
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · rw [mem_degreeLT, mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hf₁_ne hu0),
        ← natDegree_lt_iff_degree_lt hu0, natDegree_mul hf₁_ne hu0, hf_deg]; omega
  let κ : degreeLT K d.natDegree →ₗ[K] LinearMap.ker L :=
    { toFun := fun u ↦ ⟨⟨f₁ * (u : K[X]), (hmul_mem _).mpr u.property⟩, (hker_iff _).mpr ⟨u, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (mul_add f₁ _ _))
      map_smul' := fun c _ ↦ Subtype.ext (Subtype.ext (mul_smul_comm c f₁ _)) }
  have hκ_bij : Function.Bijective κ :=
    ⟨fun _ _ huv ↦ Subtype.ext
        (mul_left_cancel₀ hf₁_ne (congrArg (fun z : LinearMap.ker L ↦ (z.val : K[X])) huv)),
      fun ⟨q, hq⟩ ↦ by
        obtain ⟨u, hu⟩ := (hker_iff q).mp hq
        exact ⟨⟨u, (hmul_mem u).mp (hu ▸ q.property)⟩, Subtype.ext (Subtype.ext hu.symm)⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_eq_card_basis (degreeLT.basis K f.natDegree), Fintype.card_fin,
    ← (LinearEquiv.ofBijective κ hκ_bij).finrank_eq,
    Module.finrank_eq_card_basis (degreeLT.basis K d.natDegree), Fintype.card_fin] at hrn
  rw [hrank]; omega

private lemma natDegree_eq_of_dvd_of_dvd {K : Type*} [Field K] {a b : K[X]}
    (ha : a ≠ 0) (hab : a ∣ b) (hba : b ∣ a) : a.natDegree = b.natDegree :=
  le_antisymm (natDegree_le_of_dvd hab (ne_zero_of_dvd_ne_zero ha hba))
    (natDegree_le_of_dvd hba ha)

private theorem rank_bezoutianMatrix_of_ne_zero {K : Type*} [Field K] [DecidableEq K]
    {f g : K[X]} (hf0 : f ≠ 0) (hg : g.natDegree ≤ f.natDegree) :
    (bezoutianMatrix f.natDegree f g).rank =
      f.natDegree - (EuclideanDomain.gcd f g).natDegree := by
  let c : K := f.leadingCoeff⁻¹
  have hc : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hf0)
  let f' : K[X] := C c * f
  have hf'_eq : f' = f * C f.leadingCoeff⁻¹ := mul_comm _ _
  have hf'_monic : f'.Monic := hf'_eq ▸ monic_mul_leadingCoeff_inv hf0
  have hf'_deg : f'.natDegree = f.natDegree := hf'_eq ▸ natDegree_mul_leadingCoeff_inv f hf0
  have hrank : (bezoutianMatrix f'.natDegree f' g).rank =
      (bezoutianMatrix f.natDegree f g).rank := by
    rw [hf'_deg, bezoutianMatrix_C_mul_left]
    exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)
  have hgcd_deg : (EuclideanDomain.gcd f' g).natDegree = (EuclideanDomain.gcd f g).natDegree :=
    (natDegree_eq_of_dvd_of_dvd (ne_zero_of_dvd_ne_zero hf0 (EuclideanDomain.gcd_dvd_left f g))
      (EuclideanDomain.dvd_gcd ((EuclideanDomain.gcd_dvd_left f g).trans (dvd_mul_left f (C c)))
        (EuclideanDomain.gcd_dvd_right f g))
      (EuclideanDomain.dvd_gcd ((dvd_C_mul hc).mp (EuclideanDomain.gcd_dvd_left f' g))
        (EuclideanDomain.gcd_dvd_right f' g))).symm
  rw [← hrank, rank_bezoutianMatrix_monic hf'_monic (hf'_deg.symm ▸ hg), hf'_deg, hgcd_deg]

/-- **Bézoutian Rank Theorem**: over any field `K`, for polynomials `f, g : K[X]` of natural
degree at most `n`, the rank of `bezoutianMatrix n f g` equals
`max f.natDegree g.natDegree - (EuclideanDomain.gcd f g).natDegree`. -/
theorem rank_bezoutianMatrix {K : Type*} [Field K] [DecidableEq K] {n : ℕ} {f g : K[X]}
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    (bezoutianMatrix n f g).rank =
      max f.natDegree g.natDegree - (EuclideanDomain.gcd f g).natDegree := by
  rw [rank_bezoutianMatrix_eq_of_le (le_max_left _ _) (le_max_right _ _) (max_le hf hg)]
  rcases le_total g.natDegree f.natDegree with hgf | hfg
  · rw [max_eq_left hgf]
    rcases eq_or_ne f 0 with rfl | hf0
    · rw [bezoutianMatrix_zero_left, Matrix.rank_zero, natDegree_zero, zero_tsub]
    · exact rank_bezoutianMatrix_of_ne_zero hf0 hgf
  · rw [max_eq_right hfg]
    rcases eq_or_ne g 0 with rfl | hg0
    · rw [bezoutianMatrix_zero_right, Matrix.rank_zero, natDegree_zero, zero_tsub]
    · have hswap : (bezoutianMatrix g.natDegree f g).rank =
          (bezoutianMatrix g.natDegree g f).rank := by
        rw [show bezoutianMatrix g.natDegree f g = (-1 : K) • bezoutianMatrix g.natDegree g f by
          rw [bezoutianMatrix_swap g.natDegree f g]; ext; simp]
        exact Matrix.rank_smul_of_mem_nonZeroDivisors _
          (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr one_ne_zero))
      have hgcd : (EuclideanDomain.gcd g f).natDegree = (EuclideanDomain.gcd f g).natDegree :=
        natDegree_eq_of_dvd_of_dvd (ne_zero_of_dvd_ne_zero hg0 (EuclideanDomain.gcd_dvd_left g f))
          (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right g f)
            (EuclideanDomain.gcd_dvd_left g f))
          (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right f g)
            (EuclideanDomain.gcd_dvd_left f g))
      rw [hswap, rank_bezoutianMatrix_of_ne_zero hg0 hfg, hgcd]

/-- Factoring out a nonzero common divisor `d` from coprime factors `f, g` gives Bézoutian rank
`max f.natDegree g.natDegree`. -/
theorem rank_bezoutianMatrix_mul_left_of_isCoprime {K : Type*} [Field K] {n : ℕ} {d f g : K[X]}
    (hd : d ≠ 0) (hfg : IsCoprime f g) (hdf : (d * f).natDegree ≤ n)
    (hdg : (d * g).natDegree ≤ n) :
    (bezoutianMatrix n (d * f) (d * g)).rank = max f.natDegree g.natDegree := by
  classical
  rw [rank_bezoutianMatrix hdf hdg]
  set G := EuclideanDomain.gcd (d * f) (d * g)
  have hdG : d ∣ G := EuclideanDomain.dvd_gcd (dvd_mul_right d f) (dvd_mul_right d g)
  obtain ⟨a, b, hab⟩ := hfg
  have hGd : G ∣ d := by
    rw [show d = a * (d * f) + b * (d * g) by
      calc d = d * (a * f + b * g) := by rw [hab, mul_one]
        _ = a * (d * f) + b * (d * g) := by ring]
    exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) a)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) b)
  rw [(natDegree_eq_of_dvd_of_dvd hd hdG hGd).symm]
  rcases eq_or_ne f 0 with rfl | hf0
  · have hg_unit : IsUnit g := ⟨⟨g, b, by simpa [mul_comm] using hab, by simpa using hab⟩, rfl⟩
    rw [mul_zero, natDegree_zero, natDegree_mul hd hg_unit.ne_zero,
      natDegree_eq_zero_of_isUnit hg_unit]; omega
  · rcases eq_or_ne g 0 with rfl | hg0
    · have hf_unit : IsUnit f := ⟨⟨f, a, by simpa [mul_comm] using hab, by simpa using hab⟩, rfl⟩
      rw [mul_zero, natDegree_zero, natDegree_mul hd hf0, natDegree_eq_zero_of_isUnit hf_unit]
      omega
    · rw [natDegree_mul hd hf0, natDegree_mul hd hg0]; omega

/-- Rank of `bezoutianMatrix n f g` when `f` and `g` are coprime of degree at most `n`. -/
theorem rank_bezoutianMatrix_of_isCoprime {K : Type*} [Field K] {n : ℕ} {f g : K[X]}
    (hfg : IsCoprime f g) (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    (bezoutianMatrix n f g).rank = max f.natDegree g.natDegree := by
  simpa using rank_bezoutianMatrix_mul_left_of_isCoprime (one_ne_zero (α := K[X])) hfg
    (by simpa using hf) (by simpa using hg)

/-- Full-rank specialization of `rank_bezoutianMatrix_of_isCoprime` when
`max f.natDegree g.natDegree = n`. -/
theorem rank_bezoutianMatrix_eq_of_isCoprime {K : Type*} [Field K] {n : ℕ} {f g : K[X]}
    (hfg : IsCoprime f g) (hdeg : max f.natDegree g.natDegree = n) :
    (bezoutianMatrix n f g).rank = n := by
  rw [rank_bezoutianMatrix_of_isCoprime hfg (hdeg ▸ le_max_left _ _) (hdeg ▸ le_max_right _ _),
    hdeg]

/-- Over any field `K`, if `f ≠ 0 ∨ g ≠ 0` and `max f.natDegree g.natDegree = n`, then
`bezoutianMatrix n f g` is invertible if and only if `f` and `g` are coprime. -/
theorem isUnit_bezoutianMatrix_iff_isCoprime {K : Type*} [Field K] {n : ℕ} {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) (hdeg : max f.natDegree g.natDegree = n) :
    IsUnit (bezoutianMatrix n f g) ↔ IsCoprime f g := by
  classical
  constructor
  · intro hu
    have hr : (bezoutianMatrix n f g).rank = n := by
      simpa using Matrix.rank_of_isUnit (bezoutianMatrix n f g) hu
    rw [rank_bezoutianMatrix (hdeg ▸ le_max_left _ _) (hdeg ▸ le_max_right _ _), hdeg] at hr
    set d := EuclideanDomain.gcd f g with hd_eq
    obtain ⟨hd0, hd_le⟩ : d ≠ 0 ∧ d.natDegree ≤ n := hne.elim
      (fun hf0 ↦ ⟨ne_zero_of_dvd_ne_zero hf0 (EuclideanDomain.gcd_dvd_left f g),
        (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left f g) hf0).trans
          (hdeg ▸ le_max_left _ _)⟩)
      (fun hg0 ↦ ⟨ne_zero_of_dvd_ne_zero hg0 (EuclideanDomain.gcd_dvd_right f g),
        (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right f g) hg0).trans
          (hdeg ▸ le_max_right _ _)⟩)
    have hd_deg : d.natDegree = 0 := by omega
    have hc0 : d.coeff 0 ≠ 0 := C_ne_zero.mp (eq_C_of_natDegree_eq_zero hd_deg ▸ hd0)
    refine ⟨C (d.coeff 0)⁻¹ * EuclideanDomain.gcdA f g,
      C (d.coeff 0)⁻¹ * EuclideanDomain.gcdB f g, ?_⟩
    rw [show C (d.coeff 0)⁻¹ * EuclideanDomain.gcdA f g * f +
        C (d.coeff 0)⁻¹ * EuclideanDomain.gcdB f g * g =
        C (d.coeff 0)⁻¹ * (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) by ring,
      ← EuclideanDomain.gcd_eq_gcd_ab f g, ← hd_eq,
      congrArg (C (d.coeff 0)⁻¹ * ·) (eq_C_of_natDegree_eq_zero hd_deg), ← C_mul,
      inv_mul_cancel₀ hc0, C_1]
  · intro hfg
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv0, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hinj : Function.Injective (bezoutianMatrix n f g).mulVecLin :=
      LinearMap.injective_iff_surjective.mpr (Matrix.mulVec_surjective_iff_rank_eq_card.mpr
        (by rw [Fintype.card_fin]; exact rank_bezoutianMatrix_eq_of_isCoprime hfg hdeg))
    exact hv0 (hinj (by simpa using hmv))

/-- Positive-dimension coprime invertibility criterion: for `0 < n` and
`max f.natDegree g.natDegree = n`, `bezoutianMatrix n f g` is a unit iff `IsCoprime f g`. -/
theorem isUnit_bezoutianMatrix_iff_isCoprime_of_pos {K : Type*} [Field K] {n : ℕ} {f g : K[X]}
    (hn : 0 < n) (hdeg : max f.natDegree g.natDegree = n) :
    IsUnit (bezoutianMatrix n f g) ↔ IsCoprime f g := by
  refine isUnit_bezoutianMatrix_iff_isCoprime ?_ hdeg
  rcases eq_or_ne f 0 with rfl | hf0
  · exact Or.inr fun hg0 ↦ by subst hg0; simp at hdeg; omega
  · exact Or.inl hf0

/-- Determinant nonvanishing criterion for the Bézoutian matrix over a field. -/
theorem det_bezoutianMatrix_ne_zero_iff_isCoprime {K : Type*} [Field K] {n : ℕ} {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) (hdeg : max f.natDegree g.natDegree = n) :
    (bezoutianMatrix n f g).det ≠ 0 ↔ IsCoprime f g := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    isUnit_bezoutianMatrix_iff_isCoprime hne hdeg]

end RankField

/-! ### 4. Concrete Base-Case and Hypothesis-Sharpness Witnesses -/

/-- Over `ZMod 2`, the cubics `X ^ 3 + 1` and `X ^ 3 + X ^ 2` have greatest common divisor of
degree `1` (associated to `X + 1`). -/
theorem natDegree_gcd_zmod_two_cubic_witness :
    (EuclideanDomain.gcd ((X : (ZMod 2)[X]) ^ 3 + 1) (X ^ 3 + X ^ 2)).natDegree = 1 := by
  let p : (ZMod 2)[X] := X + 1
  let f : (ZMod 2)[X] := X ^ 3 + 1
  let g : (ZMod 2)[X] := X ^ 3 + X ^ 2
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.ofNat_eq_zero ((ZMod 2)[X]) 2
  have hf_eq : f = p * (X ^ 2 + X + 1) := by
    rw [← sub_zero (p * _), ← zero_mul (X ^ 2 + X), ← h2]; dsimp [f, p]; ring
  have hp_bez : p = (X + 1) * f + X * g := by
    rw [← sub_zero (_ + _), ← zero_mul (X ^ 4 + X ^ 3), ← h2]; dsimp [f, g, p]; ring
  have hpg : p ∣ EuclideanDomain.gcd f g :=
    EuclideanDomain.dvd_gcd ⟨X ^ 2 + X + 1, hf_eq⟩ ⟨X ^ 2, by dsimp [g, p]; ring⟩
  have hgp : EuclideanDomain.gcd f g ∣ p := hp_bez ▸
    dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left f g) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right f g) _)
  exact (natDegree_eq_of_dvd_of_dvd (monic_X_add_C (1 : ZMod 2)).ne_zero hpg hgp).symm.trans
    (natDegree_X_add_C (1 : ZMod 2))

/-- Explicit `3 × 3` Bézoutian matrix of `X ^ 3 + 1` and `X ^ 3 + X ^ 2` over `ZMod 2`. -/
theorem bezoutianMatrix_zmod_two_cubic_witness :
    bezoutianMatrix 3 ((X : (ZMod 2)[X]) ^ 3 + 1) (X ^ 3 + X ^ 2) =
      Matrix.of ![![0, 1, 1], ![1, 1, 0], ![1, 0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [bezoutianMatrix, bezoutianCoeff, Finset.sum_range_succ, coeff_one]

/-- Concrete rank-`2` Bézoutian witness for `X ^ 3 + 1` and `X ^ 3 + X ^ 2` over `ZMod 2`. -/
theorem rank_bezoutianMatrix_zmod_two_cubic_witness :
    (bezoutianMatrix 3 ((X : (ZMod 2)[X]) ^ 3 + 1) (X ^ 3 + X ^ 2)).rank = 2 := by
  have hf : ((X : (ZMod 2)[X]) ^ 3 + 1).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hg : ((X : (ZMod 2)[X]) ^ 3 + X ^ 2).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  rw [rank_bezoutianMatrix hf.le hg.le, hf, hg, natDegree_gcd_zmod_two_cubic_witness]; omega

/-- Concrete invertible `2 × 2` Bézoutian matrix for the coprime quadratics `X ^ 2 + 1` and
`X ^ 2 + X + 1` over `ℚ`. -/
theorem isUnit_bezoutianMatrix_rat_quad_witness :
    IsUnit (bezoutianMatrix 2 ((X : ℚ[X]) ^ 2 + 1) (X ^ 2 + X + 1)) := by
  have hf : ((X : ℚ[X]) ^ 2 + 1).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hg : ((X : ℚ[X]) ^ 2 + X + 1).natDegree = 2 := by
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt
      (by simp))]; simp
  exact (isUnit_bezoutianMatrix_iff_isCoprime_of_pos (by omega)
    (by rw [hf, hg, max_self])).mpr ⟨X + 1, -X, by ring⟩

/-- Concrete full-rank (`2`) Bézoutian witness for `X ^ 2 + 1` and `X ^ 2 + X + 1` over `ℚ`. -/
theorem rank_bezoutianMatrix_rat_quad_witness :
    (bezoutianMatrix 2 ((X : ℚ[X]) ^ 2 + 1) (X ^ 2 + X + 1)).rank = 2 := by
  simpa using Matrix.rank_of_isUnit _ isUnit_bezoutianMatrix_rat_quad_witness

/-- Sharpness of the degree hypothesis in `rank_bezoutianMatrix`: truncating `X ^ 2` and `1` at
size `n = 1 < max 2 0` breaks the rank formula. -/
theorem rank_bezoutianMatrix_degree_bound_sharpness :
    (bezoutianMatrix 1 ((X : ℚ[X]) ^ 2) 1).rank ≠
      max ((X : ℚ[X]) ^ 2).natDegree (1 : ℚ[X]).natDegree -
        (EuclideanDomain.gcd ((X : ℚ[X]) ^ 2) 1).natDegree := by
  have hr : (bezoutianMatrix 1 ((X : ℚ[X]) ^ 2) 1).rank ≤ 1 := Matrix.rank_le_width _
  have hgcd : (EuclideanDomain.gcd ((X : ℚ[X]) ^ 2) 1).natDegree = 0 :=
    natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one (EuclideanDomain.gcd_dvd_right _ _))
  rw [natDegree_X_pow, natDegree_one, hgcd]; omega

/-- Sharpness of `f ≠ 0 ∨ g ≠ 0` in `isUnit_bezoutianMatrix_iff_isCoprime` at dimension `n = 0`:
`bezoutianMatrix 0 0 0` is a unit in `Matrix (Fin 0) (Fin 0) ℚ`, whereas `0` and `0` are not
coprime in `ℚ[X]`. -/
theorem isUnit_bezoutianMatrix_zero_dim_sharpness :
    max (0 : ℚ[X]).natDegree (0 : ℚ[X]).natDegree = 0 ∧
      IsUnit (bezoutianMatrix 0 (0 : ℚ[X]) 0) ∧ ¬ IsCoprime (0 : ℚ[X]) 0 := by
  refine ⟨by simp, ?_, fun ⟨_, _, h⟩ ↦ by simp at h⟩
  convert isUnit_one; ext i; exact Fin.elim0 i

end Polynomial
