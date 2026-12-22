module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Order.OrderClosed

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Topology.Algebra.Order.Field

/-!
# Richardson Extrapolation for Geometric and Dyadic Step-Size Ratios

General geometric-ratio ($r > 0, r \neq 1$; algebraically, injective $k \mapsto r^k$ on `Fin m`)
and dyadic ($r = 1/2$) Richardson extrapolation for an asymptotic error expansion in integer
powers of a step size $h$.

## Main declarations

- Core matrices and weights: `richardsonVandermonde`, `richardsonVandermonde_transpose`,
  `det_richardsonVandermonde_ne_zero`, `det_richardsonVandermonde_ne_zero_of_pos`,
  `richardsonWeight`, `dyadicRichardsonWeight`.
- Fundamental Vandermonde system and leading moment:
  `richardsonVandermonde_mulVec_richardsonWeight`, `eq_richardsonWeight_of_mulVec_eq`,
  `sum_richardsonWeight_eq_one`, `sum_richardsonWeight_mul_pow_eq_zero`,
  `sum_richardsonWeight_mul_pow_self`.
- Extrapolation operators and Neville--Richardson recursion: `richardsonCombine`,
  `dyadicRichardson`, `richardsonCombine_succ`, `dyadicRichardson_succ`.
- Exact error cancellation, quantitative bounds, and asymptotics: `richardsonCombine_sub_eq`,
  `abs_richardsonCombine_sub_le`, `richardsonCombine_isBigO`, `richardsonCombine_isBigO_nhdsGT`,
  `richardsonCombine_sub_succ_eq`, `richardsonCombine_sub_succ_isBigO`,
  `tendsto_richardsonCombine_sub_succ_div`.
- Explicit dyadic weight tables ($m = 2, 3, 4, 5, 6$): `dyadicRichardsonWeight_two`,
  `dyadicRichardsonWeight_three`, `dyadicRichardsonWeight_four`, `dyadicRichardsonWeight_five`,
  `dyadicRichardsonWeight_six`, together with explicit `dyadicRichardson` formulas and leading
  error coefficients.
- Exactness and sharpness witnesses: `det_richardsonVandermonde_one_two`,
  `richardsonCombine_poly_eq`, `richardsonCombine_pow_self`.

## References

* J. S. C. Prentice, *Evaluating a double integral using Euler's method and Richardson
  extrapolation*, arXiv:2305.07777 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace NumericalAnalysis

open Asymptotics Filter Finset Matrix Polynomial
open scoped Topology

/-! ### Richardson Vandermonde Matrix and Closed-Form Weights -/

section Algebraic

variable {𝕜 : Type*}

/-- The $m \times m$ geometric-ratio Richardson Vandermonde matrix with $(i, j)$-entry
$(r^i)^j = r^{i j}$. -/
@[expose]
def richardsonVandermonde [CommRing 𝕜] (r : 𝕜) (m : ℕ) : Matrix (Fin m) (Fin m) 𝕜 :=
  Matrix.vandermonde (fun i : Fin m ↦ r ^ (i : ℕ))

/-- Definitional equation for `richardsonVandermonde`. -/
theorem richardsonVandermonde_def [CommRing 𝕜] (r : 𝕜) (m : ℕ) :
    richardsonVandermonde r m = Matrix.vandermonde (fun i : Fin m ↦ r ^ (i : ℕ)) := rfl

/-- Entry formula for `richardsonVandermonde`. -/
@[simp, grind =]
theorem richardsonVandermonde_apply [CommRing 𝕜] (r : 𝕜) (m : ℕ) (i j : Fin m) :
    richardsonVandermonde r m i j = (r ^ (i : ℕ)) ^ (j : ℕ) := rfl

/-- Product-exponent entry formula for `richardsonVandermonde`. -/
theorem richardsonVandermonde_apply_mul [CommRing 𝕜] (r : 𝕜) (m : ℕ) (i j : Fin m) :
    richardsonVandermonde r m i j = r ^ ((i : ℕ) * (j : ℕ)) := by
  rw [richardsonVandermonde_apply, ← pow_mul]

/-- The Richardson Vandermonde matrix is symmetric: `(richardsonVandermonde r m)ᵀ` equals
`richardsonVandermonde r m`. -/
@[simp, grind =]
theorem richardsonVandermonde_transpose [CommRing 𝕜] (r : 𝕜) (m : ℕ) :
    (richardsonVandermonde r m)ᵀ = richardsonVandermonde r m := by
  ext i j
  simp only [transpose_apply, richardsonVandermonde_apply_mul, mul_comm]

/-- The determinant of `richardsonVandermonde r m` is nonzero whenever $k \mapsto r^k$ is
injective on `Fin m`. -/
theorem det_richardsonVandermonde_ne_zero [CommRing 𝕜] [IsDomain 𝕜] {r : 𝕜} {m : ℕ}
    (hr : Function.Injective (fun k : Fin m ↦ r ^ (k : ℕ))) :
    (richardsonVandermonde r m).det ≠ 0 := by
  rw [richardsonVandermonde_def, Matrix.det_vandermonde_ne_zero_iff]
  exact hr

/-- Closed-form $m$-point Richardson extrapolation weights for geometric step ratio $r$,
defined as the Lagrange basis polynomials at nodes $x_k = r^k$ evaluated at $0$:
$\alpha_k = \prod_{j \neq k} \frac{r^j}{r^j - r^k}$. -/
@[expose]
def richardsonWeight [Field 𝕜] (r : 𝕜) (m : ℕ) (k : Fin m) : 𝕜 :=
  ∏ j ∈ Finset.univ.erase k, (r ^ (j : ℕ) / (r ^ (j : ℕ) - r ^ (k : ℕ)))

/-- Definitional equation for `richardsonWeight`. -/
theorem richardsonWeight_def [Field 𝕜] (r : 𝕜) (m : ℕ) (k : Fin m) :
    richardsonWeight r m k =
      ∏ j ∈ Finset.univ.erase k, (r ^ (j : ℕ) / (r ^ (j : ℕ) - r ^ (k : ℕ))) := rfl

/-- For a single point ($m = 1$), the unique Richardson weight is $1$. -/
@[simp, grind =]
theorem richardsonWeight_one [Field 𝕜] (r : 𝕜) (k : Fin 1) :
    richardsonWeight r 1 k = 1 := by
  rw [richardsonWeight_def, Fin.eq_zero k]
  have h : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by
    ext x
    simp [Fin.eq_zero x]
  rw [h, prod_empty]

/-- Closed-form dyadic ($r = 1/2$) Richardson extrapolation weights. -/
@[expose]
def dyadicRichardsonWeight (m : ℕ) (k : Fin m) : ℝ :=
  richardsonWeight (1 / 2 : ℝ) m k

/-- Definitional equation for `dyadicRichardsonWeight`. -/
theorem dyadicRichardsonWeight_def (m : ℕ) (k : Fin m) :
    dyadicRichardsonWeight m k = richardsonWeight (1 / 2 : ℝ) m k := rfl

/-- For a single point ($m = 1$), the unique dyadic Richardson weight is $1$. -/
@[simp, grind =]
theorem dyadicRichardsonWeight_one (k : Fin 1) : dyadicRichardsonWeight 1 k = 1 :=
  richardsonWeight_one (1 / 2 : ℝ) k

end Algebraic

section RealNonsingularity

/-- On `ℝ`, the power map $k \mapsto r^k$ on `Fin m` is injective whenever $0 < r$ and
$r \neq 1$. -/
theorem injective_pow_fin_of_pos_of_ne_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) (m : ℕ) :
    Function.Injective (fun k : Fin m ↦ r ^ (k : ℕ)) := by
  intro i j hij
  exact Fin.ext (pow_right_injective₀ hr0 hr1 hij)

/-- The real Richardson Vandermonde matrix is nonsingular whenever $0 < r$ and $r \neq 1$. -/
theorem det_richardsonVandermonde_ne_zero_of_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) (m : ℕ) :
    (richardsonVandermonde r m).det ≠ 0 :=
  det_richardsonVandermonde_ne_zero (injective_pow_fin_of_pos_of_ne_one hr0 hr1 m)

/-- The dyadic ($r = 1/2$) Richardson Vandermonde matrix is nonsingular for every
$m \in \mathbb{N}$. -/
theorem det_richardsonVandermonde_half_ne_zero (m : ℕ) :
    (richardsonVandermonde (1 / 2 : ℝ) m).det ≠ 0 :=
  det_richardsonVandermonde_ne_zero_of_pos (by norm_num) (by norm_num) m

/-- Sharpness witness for the $r \neq 1$ nonsingularity condition: at $r = 1$ and $m = 2$, the
Richardson Vandermonde determinant vanishes. -/
theorem det_richardsonVandermonde_one_two :
    (richardsonVandermonde (1 : ℝ) 2).det = 0 := by
  rw [richardsonVandermonde_def, Matrix.det_vandermonde_eq_zero_iff]
  exact ⟨0, 1, by simp, by decide⟩

end RealNonsingularity

/-! ### Fundamental Vandermonde System and Leading Error-Coefficient Identity -/

section VandermondeSystem

variable {𝕜 : Type*} [Field 𝕜]

private lemma eval_zero_lagrange_basis_eq_richardsonWeight (r : 𝕜) (m : ℕ) (k : Fin m) :
    (Lagrange.basis (Finset.univ : Finset (Fin m)) (fun i : Fin m ↦ r ^ (i : ℕ)) k).eval 0 =
      richardsonWeight r m k := by
  rw [Lagrange.basis, eval_prod, richardsonWeight_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, zero_sub]
  have hneg : (r ^ (k : ℕ) - r ^ (j : ℕ))⁻¹ * -(r ^ (j : ℕ)) =
      r ^ (j : ℕ) / (r ^ (j : ℕ) - r ^ (k : ℕ)) := by
    rw [show r ^ (k : ℕ) - r ^ (j : ℕ) = -(r ^ (j : ℕ) - r ^ (k : ℕ)) by ring,
      inv_neg, neg_mul_neg, mul_comm, div_eq_mul_inv]
  exact hneg

private lemma sum_richardsonWeight_mul_eval_eq_eval_zero {r : 𝕜} {m : ℕ}
    (hr : Function.Injective (fun k : Fin m ↦ r ^ (k : ℕ)))
    {P : 𝕜[X]} (hP : P.degree < m) :
    ∑ k : Fin m, richardsonWeight r m k * P.eval (r ^ (k : ℕ)) = P.eval 0 := by
  have hP' : P.degree < #(Finset.univ : Finset (Fin m)) := by simpa using hP
  have hinterp := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin m)))
    (v := fun k : Fin m ↦ r ^ (k : ℕ)) hr.injOn hP'
  have heval := congrArg (Polynomial.eval (0 : 𝕜)) hinterp
  rw [Lagrange.interpolate_apply, eval_finsetSum] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_zero_lagrange_basis_eq_richardsonWeight, mul_comm]

/-- For $m \ge 1$ and injective $k \mapsto r^k$ on `Fin m`, the Richardson weights sum to $1$. -/
theorem sum_richardsonWeight_eq_one {r : 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hr : Function.Injective (fun k : Fin m ↦ r ^ (k : ℕ))) :
    ∑ k : Fin m, richardsonWeight r m k = 1 := by
  have hdeg : (1 : 𝕜[X]).degree < m := by
    rw [degree_one]
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  simpa using sum_richardsonWeight_mul_eval_eq_eval_zero hr hdeg

/-- For $1 \le j < m$ and injective $k \mapsto r^k$ on `Fin m`, the $j$-th moment
$\sum_{k=0}^{m-1} \alpha_k (r^k)^j$ vanishes. -/
theorem sum_richardsonWeight_mul_pow_eq_zero {r : 𝕜} {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m)
    (hr : Function.Injective (fun k : Fin m ↦ r ^ (k : ℕ))) :
    ∑ k : Fin m, richardsonWeight r m k * (r ^ (k : ℕ)) ^ j = 0 := by
  have hdeg : ((X : 𝕜[X]) ^ j).degree < m := by
    rw [degree_X_pow]
    exact_mod_cast hjm
  have h := sum_richardsonWeight_mul_eval_eq_eval_zero hr hdeg
  simpa [eval_pow, eval_X, zero_pow (Nat.ne_of_gt hj1)] using h

/-- **Fundamental Vandermonde-system theorem**: for $m \ge 1$ and injective $k \mapsto r^k$ on
`Fin m`, the closed-form weight vector `richardsonWeight r m` solves
`richardsonVandermonde r m *ᵥ richardsonWeight r m = Pi.single 0 1`. -/
theorem richardsonVandermonde_mulVec_richardsonWeight {r : 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hr : Function.Injective (fun k : Fin m ↦ r ^ (k : ℕ))) :
    richardsonVandermonde r m *ᵥ richardsonWeight r m =
      Pi.single (⟨0, hm⟩ : Fin m) (1 : 𝕜) := by
  ext i
  rw [mulVec, dotProduct]
  have hcomm : ∑ k : Fin m, richardsonVandermonde r m i k * richardsonWeight r m k =
      ∑ k : Fin m, richardsonWeight r m k * (r ^ (k : ℕ)) ^ (i : ℕ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [richardsonVandermonde_apply_mul, ← pow_mul, mul_comm (i : ℕ) (k : ℕ), mul_comm]
  rw [hcomm]
  by_cases hi : i = ⟨0, hm⟩
  · subst hi
    simp only [pow_zero, mul_one, Pi.single_eq_same]
    exact sum_richardsonWeight_eq_one hm hr
  · have hi_pos : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
    rw [Pi.single_eq_of_ne hi]
    exact sum_richardsonWeight_mul_pow_eq_zero hi_pos i.isLt hr

/-- **Uniqueness of Richardson weights**: any vector $\alpha$ solving
`richardsonVandermonde r m *ᵥ α = Pi.single 0 1` when $k \mapsto r^k$ is injective equals
`richardsonWeight r m`. -/
theorem eq_richardsonWeight_of_mulVec_eq {r : 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hr : Function.Injective (fun k : Fin m ↦ r ^ (k : ℕ))) {α : Fin m → 𝕜}
    (hα : richardsonVandermonde r m *ᵥ α = Pi.single (⟨0, hm⟩ : Fin m) (1 : 𝕜)) :
    α = richardsonWeight r m := by
  have hsub : richardsonVandermonde r m *ᵥ (α - richardsonWeight r m) = 0 := by
    rw [mulVec_sub, hα, richardsonVandermonde_mulVec_richardsonWeight hm hr, sub_self]
  exact sub_eq_zero.mp
    (Matrix.eq_zero_of_mulVec_eq_zero (det_richardsonVandermonde_ne_zero hr) hsub)

private lemma sum_val_fin (m : ℕ) : ∑ j : Fin m, (j : ℕ) = m * (m - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) m]
  exact Finset.sum_range_id m

/-- **Exact leading error-coefficient identity**: for $m \ge 1$ and injective $k \mapsto r^k$ on
`Fin m`,
$\sum_{k = 0}^{m - 1} \alpha_k (r^k)^m = (-1)^{m - 1} r^{m(m - 1)/2}$. -/
theorem sum_richardsonWeight_mul_pow_self {r : 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hr : Function.Injective (fun k : Fin m ↦ r ^ (k : ℕ))) :
    ∑ k : Fin m, richardsonWeight r m k * (r ^ (k : ℕ)) ^ m =
      (-1 : 𝕜) ^ (m - 1) * r ^ (m * (m - 1) / 2) := by
  let Q : 𝕜[X] := ∏ j : Fin m, (X - C (r ^ (j : ℕ)))
  let P : 𝕜[X] := X ^ m - Q
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
  have hQ_natDeg : Q.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hQ_deg : Q.degree = m := by
    rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_natDeg]
  have hP_deg : P.degree < m := by
    have hXm_deg : ((X : 𝕜[X]) ^ m).degree = m := by rw [degree_X_pow]
    have hlc : ((X : 𝕜[X]) ^ m).leadingCoeff = Q.leadingCoeff := by
      rw [hQ_monic.leadingCoeff, (Polynomial.monic_X_pow m).leadingCoeff]
    have hlt := Polynomial.degree_sub_lt_left (by rw [hXm_deg, hQ_deg])
      (Polynomial.monic_X_pow m).ne_zero hlc
    rwa [hXm_deg] at hlt
  have hP_eval_node : ∀ k : Fin m, P.eval (r ^ (k : ℕ)) = (r ^ (k : ℕ)) ^ m := by
    intro k
    have hQ0 : Q.eval (r ^ (k : ℕ)) = 0 := by
      rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ k)]
      simp
    simp [P, eval_sub, eval_pow, eval_X, hQ0]
  have hP_eval_zero : P.eval 0 = (-1 : 𝕜) ^ (m - 1) * r ^ (m * (m - 1) / 2) := by
    have hQ0 : Q.eval 0 = (-1 : 𝕜) ^ m * r ^ (m * (m - 1) / 2) := by
      rw [eval_prod]
      have hfac : ∀ j : Fin m, (X - C (r ^ (j : ℕ))).eval 0 = (-1 : 𝕜) * r ^ (j : ℕ) := by
        intro j
        simp [eval_sub, eval_X, eval_C]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_pow_eq_pow_sum, sum_val_fin]
    have hsign : -((-1 : 𝕜) ^ m) = (-1 : 𝕜) ^ (m - 1) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
      simp [pow_succ']
    have hpow0 : (0 : 𝕜) ^ m = 0 := zero_pow (Nat.ne_of_gt hm)
    simp only [P, eval_sub, eval_pow, eval_X, hpow0, zero_sub, hQ0, ← neg_mul, hsign]
  have h := sum_richardsonWeight_mul_eval_eq_eval_zero hr hP_deg
  simp_rw [hP_eval_node] at h
  rw [h, hP_eval_zero]

end VandermondeSystem

/-! ### Richardson Extrapolation Operator and Neville--Richardson Recursion -/

section ExtrapolationOperator

/-- The $m$-point geometric-ratio Richardson extrapolation combination of a step-size family
$h \mapsto N(h)$ with step ratio $r$:
$\sum_{k=0}^{m-1} \alpha_k N(r^k h)$. -/
@[expose]
def richardsonCombine (r : ℝ) (m : ℕ) (N : ℝ → ℝ) (h : ℝ) : ℝ :=
  ∑ k : Fin m, richardsonWeight r m k * N (r ^ (k : ℕ) * h)

/-- Definitional equation for `richardsonCombine`. -/
theorem richardsonCombine_def (r : ℝ) (m : ℕ) (N : ℝ → ℝ) (h : ℝ) :
    richardsonCombine r m N h = ∑ k : Fin m, richardsonWeight r m k * N (r ^ (k : ℕ) * h) := rfl

/-- The $m$-point dyadic ($r = 1/2$) Richardson extrapolation combination. -/
@[expose]
def dyadicRichardson (m : ℕ) (N : ℝ → ℝ) (h : ℝ) : ℝ :=
  richardsonCombine (1 / 2) m N h

/-- Definitional equation for `dyadicRichardson`. -/
theorem dyadicRichardson_def (m : ℕ) (N : ℝ → ℝ) (h : ℝ) :
    dyadicRichardson m N h = richardsonCombine (1 / 2) m N h := rfl

/-- Zero-point Richardson combination vanishes. -/
@[simp, grind =]
theorem richardsonCombine_zero (r : ℝ) (N : ℝ → ℝ) (h : ℝ) :
    richardsonCombine r 0 N h = 0 := by
  simp [richardsonCombine_def]

/-- Single-point Richardson combination evaluates $N$ at $h$. -/
@[simp, grind =]
theorem richardsonCombine_one (r : ℝ) (N : ℝ → ℝ) (h : ℝ) :
    richardsonCombine r 1 N h = N h := by
  simp [richardsonCombine_def]

/-- Zero-point dyadic Richardson combination vanishes. -/
@[simp, grind =]
theorem dyadicRichardson_zero (N : ℝ → ℝ) (h : ℝ) : dyadicRichardson 0 N h = 0 :=
  richardsonCombine_zero (1 / 2) N h

/-- Single-point dyadic Richardson combination evaluates $N$ at $h$. -/
@[simp, grind =]
theorem dyadicRichardson_one (N : ℝ → ℝ) (h : ℝ) : dyadicRichardson 1 N h = N h :=
  richardsonCombine_one (1 / 2) N h

/-- Additivity of `richardsonCombine` in the approximation family. -/
theorem richardsonCombine_add (r : ℝ) (m : ℕ) (N₁ N₂ : ℝ → ℝ) (h : ℝ) :
    richardsonCombine r m (fun t ↦ N₁ t + N₂ t) h =
      richardsonCombine r m N₁ h + richardsonCombine r m N₂ h := by
  simp only [richardsonCombine_def, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `richardsonCombine` in the approximation family. -/
theorem richardsonCombine_sub (r : ℝ) (m : ℕ) (N₁ N₂ : ℝ → ℝ) (h : ℝ) :
    richardsonCombine r m (fun t ↦ N₁ t - N₂ t) h =
      richardsonCombine r m N₁ h - richardsonCombine r m N₂ h := by
  simp only [richardsonCombine_def, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `richardsonCombine`. -/
theorem richardsonCombine_smul (r : ℝ) (m : ℕ) (c : ℝ) (N : ℝ → ℝ) (h : ℝ) :
    richardsonCombine r m (fun t ↦ c * N t) h = c * richardsonCombine r m N h := by
  simp only [richardsonCombine_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Pointwise congruence for `richardsonCombine` on the evaluated step sizes $r^k h$. -/
theorem richardsonCombine_congr {r : ℝ} {m : ℕ} {N₁ N₂ : ℝ → ℝ} {h : ℝ}
    (hN : ∀ k : Fin m, N₁ (r ^ (k : ℕ) * h) = N₂ (r ^ (k : ℕ) * h)) :
    richardsonCombine r m N₁ h = richardsonCombine r m N₂ h := by
  simp only [richardsonCombine_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hN k]

/-- Constant preservation for `richardsonCombine` when $m \ge 1$, $0 < r$, and $r \neq 1$. -/
theorem richardsonCombine_const {r : ℝ} {m : ℕ} (hm : 1 ≤ m) (hr0 : 0 < r) (hr1 : r ≠ 1)
    (c h : ℝ) : richardsonCombine r m (fun _ ↦ c) h = c := by
  rw [richardsonCombine_def, ← Finset.sum_mul,
    sum_richardsonWeight_eq_one hm (injective_pow_fin_of_pos_of_ne_one hr0 hr1 m), one_mul]

/-- Exact cancellation of monomials $t \mapsto t^j$ for $1 \le j < m$. -/
theorem richardsonCombine_pow_lt {r : ℝ} {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m)
    (hr0 : 0 < r) (hr1 : r ≠ 1) (h : ℝ) :
    richardsonCombine r m (fun t ↦ t ^ j) h = 0 := by
  have hr := injective_pow_fin_of_pos_of_ne_one hr0 hr1 m
  rw [richardsonCombine_def]
  have hrewrite : ∑ k : Fin m, richardsonWeight r m k * (r ^ (k : ℕ) * h) ^ j =
      (∑ k : Fin m, richardsonWeight r m k * (r ^ (k : ℕ)) ^ j) * h ^ j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, mul_assoc]
  rw [hrewrite, sum_richardsonWeight_mul_pow_eq_zero hj1 hjm hr, zero_mul]

/-- **Sharpness witness on $N(t) = t^m$**: the $m$-point Richardson combination does not cancel
the $m$-th power and yields the exact leading error term
$(-1)^{m-1} r^{m(m-1)/2} h^m$. -/
theorem richardsonCombine_pow_self {r : ℝ} {m : ℕ} (hm : 1 ≤ m) (hr0 : 0 < r) (hr1 : r ≠ 1)
    (h : ℝ) :
    richardsonCombine r m (fun t ↦ t ^ m) h =
      (-1 : ℝ) ^ (m - 1) * r ^ (m * (m - 1) / 2) * h ^ m := by
  have hr := injective_pow_fin_of_pos_of_ne_one hr0 hr1 m
  rw [richardsonCombine_def]
  have hrewrite : ∑ k : Fin m, richardsonWeight r m k * (r ^ (k : ℕ) * h) ^ m =
      (∑ k : Fin m, richardsonWeight r m k * (r ^ (k : ℕ)) ^ m) * h ^ m := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, mul_assoc]
  rw [hrewrite, sum_richardsonWeight_mul_pow_self hm hr]

/-- **Polynomial exactness**: for $m \ge 1$, $0 < r$, and $r \neq 1$, the $m$-point Richardson
combination recovers the constant term $M$ exactly on every polynomial
$t \mapsto M + \sum_{j = 1}^{m - 1} K_j t^j$ of degree at most $m - 1$. -/
theorem richardsonCombine_poly_eq {r : ℝ} {m : ℕ} (hm : 1 ≤ m) (hr0 : 0 < r) (hr1 : r ≠ 1)
    (M : ℝ) (K : ℕ → ℝ) (h : ℝ) :
    richardsonCombine r m (fun t ↦ M + ∑ j ∈ Finset.Icc 1 (m - 1), K j * t ^ j) h = M := by
  rw [richardsonCombine_add, richardsonCombine_const hm hr0 hr1]
  have hsum : richardsonCombine r m (fun t ↦ ∑ j ∈ Finset.Icc 1 (m - 1), K j * t ^ j) h = 0 := by
    rw [richardsonCombine_def]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j < m := Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 (Nat.sub_lt hm zero_lt_one)
    have hrew : ∑ k : Fin m, richardsonWeight r m k * (K j * (r ^ (k : ℕ) * h) ^ j) =
        K j * richardsonCombine r m (fun t ↦ t ^ j) h := by
      rw [richardsonCombine_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew, richardsonCombine_pow_lt hj1 hjm hr0 hr1, mul_zero]
  rw [hsum, add_zero]

private lemma one_sub_pow_ne_zero_of_pos_of_ne_one {r : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hr0 : 0 < r) (hr1 : r ≠ 1) : (1 : ℝ) - r ^ m ≠ 0 := by
  intro heq
  have hpow : r ^ m = 1 := sub_eq_zero.mp heq |>.symm
  have h0 : r ^ m = r ^ 0 := by simpa using hpow
  exact Nat.ne_of_gt hm (pow_right_injective₀ hr0 hr1 h0)

private lemma richardsonWeight_succ_zero {r : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hr0 : 0 < r) (hr1 : r ≠ 1) :
    richardsonWeight r (m + 1) 0 =
      -(r ^ m * richardsonWeight r m ⟨0, hm⟩) / (1 - r ^ m) := by
  have hsub_ne : (1 : ℝ) - r ^ m ≠ 0 := one_sub_pow_ne_zero_of_pos_of_ne_one hm hr0 hr1
  rw [richardsonWeight_def, richardsonWeight_def]
  have herase : (Finset.univ : Finset (Fin (m + 1))).erase 0 =
      insert (Fin.last m) ((Finset.univ.erase ⟨0, hm⟩).image Fin.castSucc) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hx
      revert hx
      refine Fin.lastCases (fun _ ↦ Or.inl rfl) (fun y hy' ↦ Or.inr ⟨y, fun hy ↦ hy' ?_, rfl⟩) x
      exact Fin.ext (by simpa using congrArg Fin.val hy)
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · intro h
        exact Nat.ne_of_gt hm (by simpa using congrArg Fin.val h)
      · intro h
        exact hy (Fin.ext (by simpa using congrArg Fin.val h))
  have hnotmem : Fin.last m ∉ (Finset.univ.erase (⟨0, hm⟩ : Fin m)).image Fin.castSucc := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro y _ hy
    exact Nat.ne_of_lt y.isLt (by simpa using congrArg Fin.val hy)
  rw [herase, Finset.prod_insert hnotmem,
    Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
  simp only [Fin.val_last, Fin.val_zero, pow_zero, Fin.val_castSucc]
  have hlast : r ^ m / (r ^ m - 1) = -(r ^ m) / (1 - r ^ m) := by
    field_simp [hsub_ne, show r ^ m - 1 ≠ 0 from fun h ↦ hsub_ne (by linarith)]
    ring
  rw [hlast]
  ring

private lemma richardsonWeight_succ_last {r : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hr0 : 0 < r) (hr1 : r ≠ 1) :
    richardsonWeight r (m + 1) (Fin.last m) =
      richardsonWeight r m ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ / (1 - r ^ m) := by
  have hsub_ne : (1 : ℝ) - r ^ m ≠ 0 := one_sub_pow_ne_zero_of_pos_of_ne_one hm hr0 hr1
  have hr_pos_ne : r ≠ 0 := hr0.ne'
  set lastM : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  rw [richardsonWeight_def, richardsonWeight_def]
  have herase : (Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m) =
      insert 0 ((Finset.univ.erase lastM).image Fin.succ) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hx
      revert hx
      refine Fin.cases (fun _ ↦ Or.inl rfl) (fun y hy' ↦ Or.inr ⟨y, fun hy ↦ hy' ?_, rfl⟩) x
      apply Fin.ext
      have hval := congrArg Fin.val hy
      have hml : (lastM : ℕ) = m - 1 := rfl
      rw [Fin.val_succ, Fin.val_last]
      rw [hml] at hval
      omega
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · intro h
        exact Nat.ne_of_gt hm (by simpa using (congrArg Fin.val h).symm)
      · intro h
        apply hy
        apply Fin.ext
        have hval := congrArg Fin.val h
        have hml : (lastM : ℕ) = m - 1 := rfl
        rw [Fin.val_succ, Fin.val_last] at hval
        rw [hml]
        omega
  have hnotmem : (0 : Fin (m + 1)) ∉ (Finset.univ.erase lastM).image Fin.succ := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro y _ hy
    exact Fin.succ_ne_zero y hy
  rw [herase, Finset.prod_insert hnotmem,
    Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)]
  have hprod :
      ∏ y ∈ Finset.univ.erase lastM,
        r ^ ((Fin.succ y : Fin (m + 1)) : ℕ) /
          (r ^ ((Fin.succ y : Fin (m + 1)) : ℕ) - r ^ ((Fin.last m : Fin (m + 1)) : ℕ)) =
      ∏ y ∈ Finset.univ.erase lastM,
        r ^ (y : ℕ) / (r ^ (y : ℕ) - r ^ (lastM : ℕ)) := by
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    have hm_eq : ((Fin.last m : Fin (m + 1)) : ℕ) = (lastM : ℕ) + 1 := by
      have hml : (lastM : ℕ) = m - 1 := rfl
      rw [Fin.val_last, hml]
      omega
    rw [Fin.val_succ, hm_eq, pow_succ, pow_succ, ← sub_mul, mul_div_mul_right _ _ hr_pos_ne]
  rw [hprod]
  simp only [Fin.val_zero, pow_zero, Fin.val_last]
  ring

private lemma richardsonWeight_succ_interior {r : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hr0 : 0 < r) (hr1 : r ≠ 1) {k : Fin (m + 1)} (hk0 : k ≠ 0) (hkl : k ≠ Fin.last m) :
    richardsonWeight r (m + 1) k =
      (richardsonWeight r m ⟨k.val - 1, by omega⟩ -
        r ^ m * richardsonWeight r m ⟨k.val, by
          have := k.isLt
          have : k.val ≠ m := fun h ↦ hkl (Fin.ext h)
          omega⟩) / (1 - r ^ m) := by
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
  have hk_lt : k.val < m := by
    have hlt := k.isLt
    have hne : k.val ≠ m := fun h ↦ hkl (Fin.ext h)
    omega
  set k₁ : Fin m := ⟨k.val - 1, by omega⟩
  set k₂ : Fin m := ⟨k.val, hk_lt⟩
  have hk_succ : k = Fin.succ k₁ := Fin.ext (by simp [k₁]; omega)
  have hk_cast : k = Fin.castSucc k₂ := Fin.ext (by simp [k₂])
  have hsub_ne : (1 : ℝ) - r ^ m ≠ 0 := one_sub_pow_ne_zero_of_pos_of_ne_one hm hr0 hr1
  have h1_sub_rk : (1 : ℝ) - r ^ k.val ≠ 0 := by
    intro h
    have hpow : r ^ k.val = r ^ 0 := by simpa using (sub_eq_zero.mp h).symm
    exact Nat.ne_of_gt hk_pos (pow_right_injective₀ hr0 hr1 hpow)
  have hrm_sub_rk : r ^ m - r ^ k.val ≠ 0 := by
    intro h
    exact Nat.ne_of_gt hk_lt (pow_right_injective₀ hr0 hr1 (sub_eq_zero.mp h))
  have hrel2 : richardsonWeight r (m + 1) k =
      (r ^ m / (r ^ m - r ^ k.val)) * richardsonWeight r m k₂ := by
    rw [richardsonWeight_def, richardsonWeight_def]
    have herase : (Finset.univ : Finset (Fin (m + 1))).erase k =
        insert (Fin.last m) ((Finset.univ.erase k₂).image Fin.castSucc) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hx
        revert hx
        refine Fin.lastCases (fun _ ↦ Or.inl rfl) (fun y hy' ↦ Or.inr ⟨y, fun hy ↦ hy' ?_, rfl⟩) x
        rw [hk_cast, hy]
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact hkl.symm
        · intro hx
          apply hy
          rw [hk_cast] at hx
          exact Fin.castSucc_inj.mp hx
    have hnotmem : Fin.last m ∉ (Finset.univ.erase k₂).image Fin.castSucc := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro y _ hy
      exact Nat.ne_of_lt y.isLt (congrArg Fin.val hy)
    rw [herase, Finset.prod_insert hnotmem,
      Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
    simp only [Fin.val_last, Fin.val_castSucc, k₂]
  have hrel1 : richardsonWeight r (m + 1) k =
      (1 / (1 - r ^ k.val)) * richardsonWeight r m k₁ := by
    rw [richardsonWeight_def, richardsonWeight_def]
    have herase : (Finset.univ : Finset (Fin (m + 1))).erase k =
        insert 0 ((Finset.univ.erase k₁).image Fin.succ) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hx
        revert hx
        refine Fin.cases (fun _ ↦ Or.inl rfl) (fun y hy' ↦ Or.inr ⟨y, fun hy ↦ hy' ?_, rfl⟩) x
        rw [hk_succ, hy]
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact hk0.symm
        · intro hx
          apply hy
          rw [hk_succ] at hx
          exact Fin.succ_inj.mp hx
    have hnotmem : (0 : Fin (m + 1)) ∉ (Finset.univ.erase k₁).image Fin.succ := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro y _ hy
      exact Fin.succ_ne_zero y hy
    rw [herase, Finset.prod_insert hnotmem,
      Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)]
    have hprod :
        ∏ y ∈ Finset.univ.erase k₁,
          r ^ ((Fin.succ y : Fin (m + 1)) : ℕ) /
            (r ^ ((Fin.succ y : Fin (m + 1)) : ℕ) - r ^ (k : ℕ)) =
        ∏ y ∈ Finset.univ.erase k₁,
          r ^ (y : ℕ) / (r ^ (y : ℕ) - r ^ (k₁ : ℕ)) := by
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      have hk_eq : (k : ℕ) = (k₁ : ℕ) + 1 := by simp [k₁]; omega
      rw [Fin.val_succ, hk_eq, pow_succ, pow_succ, ← sub_mul,
        mul_div_mul_right _ _ hr0.ne']
    rw [hprod]
    simp only [Fin.val_zero, pow_zero]
  have hw1 : richardsonWeight r m k₁ = (1 - r ^ k.val) * richardsonWeight r (m + 1) k := by
    rw [hrel1]
    field_simp [h1_sub_rk]
  have hw2 : r ^ m * richardsonWeight r m k₂ =
      (r ^ m - r ^ k.val) * richardsonWeight r (m + 1) k := by
    rw [hrel2]
    field_simp [hrm_sub_rk]
  rw [hw1, hw2]
  field_simp [hsub_ne]
  ring

/-- **Neville--Richardson recursion**: for $m \ge 1$, $0 < r$, and $r \neq 1$, the $(m + 1)$-point
Richardson extrapolation equals
$(\mathrm{richardsonCombine}(r, m, N, r h) - r^m \mathrm{richardsonCombine}(r, m, N, h)) /
(1 - r^m)$. -/
theorem richardsonCombine_succ {r : ℝ} {m : ℕ} (hm : 1 ≤ m) (hr0 : 0 < r) (hr1 : r ≠ 1)
    (N : ℝ → ℝ) (h : ℝ) :
    richardsonCombine r (m + 1) N h =
      (richardsonCombine r m N (r * h) - r ^ m * richardsonCombine r m N h) / (1 - r ^ m) := by
  have hsub_ne : (1 : ℝ) - r ^ m ≠ 0 := one_sub_pow_ne_zero_of_pos_of_ne_one hm hr0 hr1
  rw [eq_div_iff hsub_ne]
  have hshift : richardsonCombine r m N (r * h) =
      ∑ k : Fin m, richardsonWeight r m k * N (r ^ ((k : ℕ) + 1) * h) := by
    rw [richardsonCombine_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ, mul_assoc]
  rw [richardsonCombine_def, hshift, richardsonCombine_def, Finset.mul_sum, Finset.sum_mul]
  have hA : ∑ k : Fin (m + 1),
      richardsonWeight r (m + 1) k * N (r ^ (k : ℕ) * h) * (1 - r ^ m) =
      ∑ k : Fin (m + 1),
        (if hk0 : k = 0 then -(r ^ m * richardsonWeight r m ⟨0, hm⟩)
         else if hkl : k = Fin.last m then
           richardsonWeight r m ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
         else richardsonWeight r m ⟨k.val - 1, by have := k.isLt; omega⟩ -
           r ^ m * richardsonWeight r m ⟨k.val, by
            have := k.isLt
            have : k.val ≠ m := fun h ↦ hkl (Fin.ext h)
            omega⟩) * N (r ^ (k : ℕ) * h) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk0 : k = 0
    · subst hk0
      simp only [dite_true, richardsonWeight_succ_zero hm hr0 hr1]
      field_simp [hsub_ne]
    · by_cases hkl : k = Fin.last m
      · subst hkl
        simp only [hk0, dite_false, dite_true, richardsonWeight_succ_last hm hr0 hr1]
        field_simp [hsub_ne]
      · simp only [hk0, hkl, dite_false, richardsonWeight_succ_interior hm hr0 hr1 hk0 hkl]
        field_simp [hsub_ne]
  have hS1 : ∑ k : Fin m, richardsonWeight r m k * N (r ^ ((k : ℕ) + 1) * h) =
      ∑ k : Fin (m + 1),
        (if hk : k = 0 then (0 : ℝ) else richardsonWeight r m ⟨k.val - 1, by
          have := k.isLt
          have : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)
          omega⟩) * N (r ^ (k : ℕ) * h) := by
    rw [Fin.sum_univ_succ]
    simp only [dite_true, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : k.succ ≠ 0 := Fin.succ_ne_zero k
    simp [hne]
  have hS2 : ∑ k : Fin m, r ^ m * (richardsonWeight r m k * N (r ^ (k : ℕ) * h)) =
      ∑ k : Fin (m + 1),
        (if hk : k = Fin.last m then (0 : ℝ) else
          r ^ m * richardsonWeight r m ⟨k.val, by
            have := k.isLt
            have : k.val ≠ m := fun h0 ↦ hk (Fin.ext h0)
            omega⟩) * N (r ^ (k : ℕ) * h) := by
    rw [Fin.sum_univ_castSucc]
    simp only [dite_true, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : k.castSucc ≠ Fin.last m := Fin.castSucc_ne_last k
    simp only [hne, dite_false, Fin.val_castSucc, Fin.eta]
    ring
  rw [hA, hS1, hS2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk0 : k = 0
  · subst hk0
    have hne : (0 : Fin (m + 1)) ≠ Fin.last m := fun h ↦
      Nat.ne_of_gt hm (congrArg Fin.val h).symm
    simp only [dite_true, hne, dite_false, Fin.val_zero, zero_mul, zero_sub]
    ring
  · by_cases hkl : k = Fin.last m
    · subst hkl
      simp only [hk0, dite_false, dite_true, zero_mul, sub_zero, Fin.val_last]
    · simp only [hk0, hkl, dite_false]
      ring

/-- **Dyadic Neville--Richardson recursion**: for $m \ge 1$,
$\mathrm{dyadicRichardson}(m + 1, N, h) =
(2^m \mathrm{dyadicRichardson}(m, N, h/2) - \mathrm{dyadicRichardson}(m, N, h)) / (2^m - 1)$. -/
theorem dyadicRichardson_succ {m : ℕ} (hm : 1 ≤ m) (N : ℝ → ℝ) (h : ℝ) :
    dyadicRichardson (m + 1) N h =
      ((2 : ℝ) ^ m * dyadicRichardson m N (h / 2) - dyadicRichardson m N h) /
        ((2 : ℝ) ^ m - 1) := by
  rw [dyadicRichardson_def, dyadicRichardson_def, dyadicRichardson_def,
    richardsonCombine_succ hm (by norm_num) (by norm_num)]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m_sub : (2 : ℝ) ^ m - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hm)
    linarith
  have h1_sub : (1 : ℝ) - (1 / 2 : ℝ) ^ m ≠ 0 :=
    one_sub_pow_ne_zero_of_pos_of_ne_one hm (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) * h = h / 2 by ring, one_div_pow]
  field_simp [h2pos.ne', h2m_sub, h1_sub]

end ExtrapolationOperator

/-! ### Exact Error Cancellation, Quantitative Bounds, and Asymptotics -/

section ErrorAnalysis

/-- **Exact error cancellation identity**: if $N$ admits an expansion
$N(t) = M + \sum_{j = 1}^{m - 1} K_j t^j + K_m t^m + R(t)$ at the nodes $t = r^k h$
($k = 0, \dots, m - 1$), then
$\mathrm{richardsonCombine}(r, m, N, h) - M =
(-1)^{m-1} r^{m(m-1)/2} K_m h^m + \sum_{k=0}^{m-1} \alpha_k R(r^k h)$. -/
theorem richardsonCombine_sub_eq {r : ℝ} {m : ℕ} (hm : 1 ≤ m) (hr0 : 0 < r) (hr1 : r ≠ 1)
    {N R : ℝ → ℝ} {M : ℝ} {K : ℕ → ℝ} {h : ℝ}
    (hexp : ∀ k : Fin m,
      N (r ^ (k : ℕ) * h) =
        M + (∑ j ∈ Finset.Icc 1 (m - 1), K j * (r ^ (k : ℕ) * h) ^ j) +
          K m * (r ^ (k : ℕ) * h) ^ m + R (r ^ (k : ℕ) * h)) :
    richardsonCombine r m N h - M =
      (-1 : ℝ) ^ (m - 1) * r ^ (m * (m - 1) / 2) * K m * h ^ m +
        ∑ k : Fin m, richardsonWeight r m k * R (r ^ (k : ℕ) * h) := by
  have hcongr := richardsonCombine_congr (r := r) (m := m) (h := h)
    (N₁ := N)
    (N₂ := fun t ↦ M + (∑ j ∈ Finset.Icc 1 (m - 1), K j * t ^ j) + K m * t ^ m + R t)
    hexp
  rw [hcongr, richardsonCombine_add, richardsonCombine_add,
    richardsonCombine_poly_eq hm hr0 hr1, richardsonCombine_smul,
    richardsonCombine_pow_self hm hr0 hr1, richardsonCombine_def]
  ring

/-- **Quantitative $O(|h|^m)$ remainder bound**: if
$|N(t) - (M + \sum_{j=1}^{m-1} K_j t^j)| \le C |t|^m$ holds at every node $t = r^k h$, then
$|\mathrm{richardsonCombine}(r, m, N, h) - M| \le
(\sum_{k=0}^{m-1} |\alpha_k| r^{km}) C |h|^m$. -/
theorem abs_richardsonCombine_sub_le {r : ℝ} {m : ℕ} (hm : 1 ≤ m) (hr0 : 0 < r) (hr1 : r ≠ 1)
    {N : ℝ → ℝ} {M C : ℝ} {K : ℕ → ℝ} {h : ℝ}
    (hbound : ∀ k : Fin m,
      |N (r ^ (k : ℕ) * h) - (M + ∑ j ∈ Finset.Icc 1 (m - 1), K j * (r ^ (k : ℕ) * h) ^ j)| ≤
        C * |r ^ (k : ℕ) * h| ^ m) :
    |richardsonCombine r m N h - M| ≤
      (∑ k : Fin m, |richardsonWeight r m k| * (r ^ (k : ℕ)) ^ m) * C * |h| ^ m := by
  let R : ℝ → ℝ := fun t ↦ N t - (M + ∑ j ∈ Finset.Icc 1 (m - 1), K j * t ^ j)
  let K' : ℕ → ℝ := fun j ↦ if j = m then 0 else K j
  have hexp : ∀ k : Fin m,
      N (r ^ (k : ℕ) * h) =
        M + (∑ j ∈ Finset.Icc 1 (m - 1), K' j * (r ^ (k : ℕ) * h) ^ j) +
          K' m * (r ^ (k : ℕ) * h) ^ m + R (r ^ (k : ℕ) * h) := by
    intro k
    have hIcc : ∑ j ∈ Finset.Icc 1 (m - 1), K' j * (r ^ (k : ℕ) * h) ^ j =
        ∑ j ∈ Finset.Icc 1 (m - 1), K j * (r ^ (k : ℕ) * h) ^ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ m := by
        have hle := (Finset.mem_Icc.mp hj).2
        omega
      simp [K', hne]
    simp only [K', ite_true, zero_mul, add_zero, hIcc, R]
    ring
  have hsub := richardsonCombine_sub_eq hm hr0 hr1 hexp
  simp only [K', ite_true, mul_zero, zero_mul, zero_add] at hsub
  rw [hsub]
  calc
    |∑ k : Fin m, richardsonWeight r m k * R (r ^ (k : ℕ) * h)|
      ≤ ∑ k : Fin m, |richardsonWeight r m k * R (r ^ (k : ℕ) * h)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin m, |richardsonWeight r m k| * (C * |r ^ (k : ℕ) * h| ^ m) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hbound k) (abs_nonneg _)
    _ = (∑ k : Fin m, |richardsonWeight r m k| * (r ^ (k : ℕ)) ^ m) * C * |h| ^ m := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, abs_of_pos (pow_pos hr0 _), mul_pow]
        ring

private lemma richardsonCombine_isBigO_aux {r : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hr0 : 0 < r) (hr1 : r ≠ 1) {N : ℝ → ℝ} {M : ℝ} {K : ℕ → ℝ} {l : Filter ℝ}
    (hl : ∀ k : Fin m, Tendsto (fun h : ℝ ↦ r ^ (k : ℕ) * h) l l)
    (hO : (fun h ↦ N h - (M + ∑ j ∈ Finset.Icc 1 (m - 1), K j * h ^ j)) =O[l]
      (fun h ↦ h ^ m)) :
    (fun h ↦ richardsonCombine r m N h - M) =O[l] (fun h ↦ h ^ m) := by
  let R : ℝ → ℝ := fun t ↦ N t - (M + ∑ j ∈ Finset.Icc 1 (m - 1), K j * t ^ j)
  let K' : ℕ → ℝ := fun j ↦ if j = m then 0 else K j
  have hterm : ∀ k : Fin m,
      (fun h ↦ richardsonWeight r m k * R (r ^ (k : ℕ) * h)) =O[l] (fun h ↦ h ^ m) := by
    intro k
    have hcomp : (fun h ↦ R (r ^ (k : ℕ) * h)) =O[l] (fun h ↦ (r ^ (k : ℕ) * h) ^ m) :=
      hO.comp_tendsto (hl k)
    have hpow : (fun h : ℝ ↦ (r ^ (k : ℕ) * h) ^ m) =O[l] (fun h ↦ h ^ m) := by
      have heq : (fun h : ℝ ↦ (r ^ (k : ℕ) * h) ^ m) =
          fun h ↦ (r ^ (k : ℕ)) ^ m * h ^ m := by
        ext h; rw [mul_pow]
      rw [heq]
      exact (isBigO_refl (fun h : ℝ ↦ h ^ m) l).const_mul_left ((r ^ (k : ℕ)) ^ m)
    exact (hcomp.trans hpow).const_mul_left (richardsonWeight r m k)
  have hsum : (fun h ↦ ∑ k ∈ (Finset.univ : Finset (Fin m)),
      richardsonWeight r m k * R (r ^ (k : ℕ) * h)) =O[l] (fun h ↦ h ^ m) := by
    exact Asymptotics.IsBigO.fun_sum (s := (Finset.univ : Finset (Fin m)))
      (A := fun k h ↦ richardsonWeight r m k * R (r ^ (k : ℕ) * h)) (g := fun h ↦ h ^ m)
      (fun k _ ↦ hterm k)
  refine hsum.congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  have hexp : ∀ k : Fin m,
      N (r ^ (k : ℕ) * h) =
        M + (∑ j ∈ Finset.Icc 1 (m - 1), K' j * (r ^ (k : ℕ) * h) ^ j) +
          K' m * (r ^ (k : ℕ) * h) ^ m + R (r ^ (k : ℕ) * h) := by
    intro k
    have hIcc : ∑ j ∈ Finset.Icc 1 (m - 1), K' j * (r ^ (k : ℕ) * h) ^ j =
        ∑ j ∈ Finset.Icc 1 (m - 1), K j * (r ^ (k : ℕ) * h) ^ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ m := by
        have hle := (Finset.mem_Icc.mp hj).2
        omega
      simp [K', hne]
    simp only [K', ite_true, zero_mul, add_zero, hIcc, R]
    ring
  have hsub := richardsonCombine_sub_eq hm hr0 hr1 hexp
  simp only [K', ite_true, mul_zero, zero_mul, zero_add] at hsub
  simpa using hsub.symm

private lemma tendsto_const_mul_nhdsNE_zero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun h : ℝ ↦ c * h) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [mul_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (f := fun h : ℝ ↦ c * h)
        ((continuous_const.mul continuous_id).tendsto 0))
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_ne_zero hc hh

private lemma tendsto_const_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun h : ℝ ↦ c * h) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [mul_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (f := fun h : ℝ ↦ c * h)
        ((continuous_const.mul continuous_id).tendsto 0))
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_pos hc hh

/-- **Asymptotic $O(h^m)$ error bound on punctured neighborhoods of $0$**: if
$N(h) - (M + \sum_{j=1}^{m-1} K_j h^j) = O(h^m)$ as $h \to 0$ ($h \neq 0$), then
$\mathrm{richardsonCombine}(r, m, N, h) - M = O(h^m)$ as $h \to 0$ ($h \neq 0$). -/
theorem richardsonCombine_isBigO {r : ℝ} {m : ℕ} (hm : 1 ≤ m) (hr0 : 0 < r) (hr1 : r ≠ 1)
    {N : ℝ → ℝ} {M : ℝ} {K : ℕ → ℝ}
    (hO : (fun h ↦ N h - (M + ∑ j ∈ Finset.Icc 1 (m - 1), K j * h ^ j)) =O[𝓝[≠] 0]
      (fun h ↦ h ^ m)) :
    (fun h ↦ richardsonCombine r m N h - M) =O[𝓝[≠] 0] (fun h ↦ h ^ m) :=
  richardsonCombine_isBigO_aux hm hr0 hr1
    (fun _ ↦ tendsto_const_mul_nhdsNE_zero (pow_pos hr0 _).ne') hO

/-- **Asymptotic $O(h^m)$ error bound on right neighborhoods of $0$**: if
$N(h) - (M + \sum_{j=1}^{m-1} K_j h^j) = O(h^m)$ as $h \to 0^+$, then
$\mathrm{richardsonCombine}(r, m, N, h) - M = O(h^m)$ as $h \to 0^+$. -/
theorem richardsonCombine_isBigO_nhdsGT {r : ℝ} {m : ℕ} (hm : 1 ≤ m) (hr0 : 0 < r) (hr1 : r ≠ 1)
    {N : ℝ → ℝ} {M : ℝ} {K : ℕ → ℝ}
    (hO : (fun h ↦ N h - (M + ∑ j ∈ Finset.Icc 1 (m - 1), K j * h ^ j)) =O[𝓝[>] 0]
      (fun h ↦ h ^ m)) :
    (fun h ↦ richardsonCombine r m N h - M) =O[𝓝[>] 0] (fun h ↦ h ^ m) :=
  richardsonCombine_isBigO_aux hm hr0 hr1
    (fun _ ↦ tendsto_const_mul_nhdsGT_zero (pow_pos hr0 _)) hO

/-- **Exact embedded error-estimator identity**: if
$N(t) = M + \sum_{j=1}^m K_j t^j + R(t)$ at $t = r^k h$ for $k = 0, \dots, m$, then the
difference between the $m$-point and $(m + 1)$-point Richardson extrapolations equals
$(-1)^{m-1} r^{m(m-1)/2} K_m h^m$ plus the difference of the weighted remainders. -/
theorem richardsonCombine_sub_succ_eq {r : ℝ} {m : ℕ} (hm : 1 ≤ m) (hr0 : 0 < r) (hr1 : r ≠ 1)
    {N R : ℝ → ℝ} {M : ℝ} {K : ℕ → ℝ} {h : ℝ}
    (hexp : ∀ k : Fin (m + 1),
      N (r ^ (k : ℕ) * h) =
        M + (∑ j ∈ Finset.Icc 1 m, K j * (r ^ (k : ℕ) * h) ^ j) + R (r ^ (k : ℕ) * h)) :
    richardsonCombine r m N h - richardsonCombine r (m + 1) N h =
      (-1 : ℝ) ^ (m - 1) * r ^ (m * (m - 1) / 2) * K m * h ^ m +
        (∑ k : Fin m, richardsonWeight r m k * R (r ^ (k : ℕ) * h)) -
        ∑ k : Fin (m + 1), richardsonWeight r (m + 1) k * R (r ^ (k : ℕ) * h) := by
  have hsplit : ∀ t : ℝ, ∑ j ∈ Finset.Icc 1 m, K j * t ^ j =
      (∑ j ∈ Finset.Icc 1 (m - 1), K j * t ^ j) + K m * t ^ m := by
    intro t
    have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m ∉ Finset.Icc 1 (m - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]
      intro _; omega
    rw [hIcc, Finset.sum_insert hnot, add_comm]
  have hm_eq := richardsonCombine_sub_eq hm hr0 hr1 (N := N) (R := R) (M := M) (K := K) (h := h)
    fun k ↦ by
      have hk := hexp k.castSucc
      simp only [Fin.val_castSucc] at hk
      rw [hk, hsplit]
      ring
  have hm1_eq := richardsonCombine_sub_eq (Nat.le_succ_of_le hm) hr0 hr1
    (N := N) (R := R) (M := M) (K := fun j ↦ if j = m + 1 then 0 else K j) (h := h) fun k ↦ by
      have hk := hexp k
      have hIcc : ∑ j ∈ Finset.Icc 1 (m + 1 - 1),
          (if j = m + 1 then 0 else K j) * (r ^ (k : ℕ) * h) ^ j =
          ∑ j ∈ Finset.Icc 1 m, K j * (r ^ (k : ℕ) * h) ^ j := by
        simp only [Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ m + 1 := by
          have := (Finset.mem_Icc.mp hj).2
          omega
        simp [hne]
      simp only [ite_true, zero_mul, add_zero, hIcc]
      exact hk
  simp only [ite_true, mul_zero, zero_mul, zero_add] at hm1_eq
  linarith

/-- **Asymptotic embedded error-estimator bound**: if
$N(h) - (M + \sum_{j=1}^m K_j h^j) = O(h^{m+1})$ as $h \to 0^+$, then
$\mathrm{richardsonCombine}(r, m, N, h) - \mathrm{richardsonCombine}(r, m + 1, N, h) -
(-1)^{m-1} r^{m(m-1)/2} K_m h^m = O(h^{m+1})$ as $h \to 0^+$. -/
theorem richardsonCombine_sub_succ_isBigO {r : ℝ} {m : ℕ} (hm : 1 ≤ m) (hr0 : 0 < r) (hr1 : r ≠ 1)
    {N : ℝ → ℝ} {M : ℝ} {K : ℕ → ℝ}
    (hO : (fun h ↦ N h - (M + ∑ j ∈ Finset.Icc 1 m, K j * h ^ j)) =O[𝓝[>] 0]
      (fun h ↦ h ^ (m + 1))) :
    (fun h ↦ richardsonCombine r m N h - richardsonCombine r (m + 1) N h -
        (-1 : ℝ) ^ (m - 1) * r ^ (m * (m - 1) / 2) * K m * h ^ m) =O[𝓝[>] 0]
      (fun h ↦ h ^ (m + 1)) := by
  let R : ℝ → ℝ := fun t ↦ N t - (M + ∑ j ∈ Finset.Icc 1 m, K j * t ^ j)
  have hterm : ∀ {n : ℕ} (k : Fin n),
      (fun h ↦ richardsonWeight r n k * R (r ^ (k : ℕ) * h)) =O[𝓝[>] 0]
        (fun h ↦ h ^ (m + 1)) := by
    intro n k
    have hcomp : (fun h ↦ R (r ^ (k : ℕ) * h)) =O[𝓝[>] 0] (fun h ↦ (r ^ (k : ℕ) * h) ^ (m + 1)) :=
      hO.comp_tendsto (tendsto_const_mul_nhdsGT_zero (pow_pos hr0 _))
    have hpow : (fun h : ℝ ↦ (r ^ (k : ℕ) * h) ^ (m + 1)) =O[𝓝[>] 0] (fun h ↦ h ^ (m + 1)) := by
      have heq : (fun h : ℝ ↦ (r ^ (k : ℕ) * h) ^ (m + 1)) =
          fun h ↦ (r ^ (k : ℕ)) ^ (m + 1) * h ^ (m + 1) := by
        ext h; rw [mul_pow]
      rw [heq]
      exact (isBigO_refl (fun h : ℝ ↦ h ^ (m + 1)) (𝓝[>] 0)).const_mul_left _
    exact (hcomp.trans hpow).const_mul_left (richardsonWeight r n k)
  have hsum1 : (fun h ↦ ∑ k ∈ (Finset.univ : Finset (Fin m)),
      richardsonWeight r m k * R (r ^ (k : ℕ) * h)) =O[𝓝[>] 0] (fun h ↦ h ^ (m + 1)) :=
    Asymptotics.IsBigO.fun_sum (s := (Finset.univ : Finset (Fin m)))
      (A := fun k h ↦ richardsonWeight r m k * R (r ^ (k : ℕ) * h)) (g := fun h ↦ h ^ (m + 1))
      (fun k _ ↦ hterm k)
  have hsum2 : (fun h ↦ ∑ k ∈ (Finset.univ : Finset (Fin (m + 1))),
      richardsonWeight r (m + 1) k * R (r ^ (k : ℕ) * h)) =O[𝓝[>] 0] (fun h ↦ h ^ (m + 1)) :=
    Asymptotics.IsBigO.fun_sum (s := (Finset.univ : Finset (Fin (m + 1))))
      (A := fun k h ↦ richardsonWeight r (m + 1) k * R (r ^ (k : ℕ) * h))
      (g := fun h ↦ h ^ (m + 1)) (fun k _ ↦ hterm k)
  have hdiff := hsum1.sub hsum2
  refine hdiff.congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  have hexp : ∀ k : Fin (m + 1),
      N (r ^ (k : ℕ) * h) =
        M + (∑ j ∈ Finset.Icc 1 m, K j * (r ^ (k : ℕ) * h) ^ j) + R (r ^ (k : ℕ) * h) := by
    intro k; simp only [R]; ring
  linarith [richardsonCombine_sub_succ_eq hm hr0 hr1 hexp]

/-- **Asymptotic exactness of the embedded error estimator**: if
$N(h) - (M + \sum_{j=1}^m K_j h^j) = O(h^{m+1})$ as $h \to 0^+$, then
$(\mathrm{richardsonCombine}(r, m, N, h) - \mathrm{richardsonCombine}(r, m + 1, N, h)) / h^m \to
(-1)^{m-1} r^{m(m-1)/2} K_m$ as $h \to 0^+$. -/
theorem tendsto_richardsonCombine_sub_succ_div {r : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hr0 : 0 < r) (hr1 : r ≠ 1) {N : ℝ → ℝ} {M : ℝ} {K : ℕ → ℝ}
    (hO : (fun h ↦ N h - (M + ∑ j ∈ Finset.Icc 1 m, K j * h ^ j)) =O[𝓝[>] 0]
      (fun h ↦ h ^ (m + 1))) :
    Tendsto
      (fun h ↦ (richardsonCombine r m N h - richardsonCombine r (m + 1) N h) / h ^ m)
      (𝓝[>] 0)
      (𝓝 ((-1 : ℝ) ^ (m - 1) * r ^ (m * (m - 1) / 2) * K m)) := by
  set L : ℝ := (-1 : ℝ) ^ (m - 1) * r ^ (m * (m - 1) / 2) * K m
  have hsubO := richardsonCombine_sub_succ_isBigO hm hr0 hr1 hO
  have hdivO : (fun h ↦ (richardsonCombine r m N h - richardsonCombine r (m + 1) N h) / h ^ m - L)
      =O[𝓝[>] 0] (fun h : ℝ ↦ h) := by
    obtain ⟨C, hC⟩ := hsubO.bound
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC, self_mem_nhdsWithin] with h hCh hpos
    have hpow_pos : 0 < h ^ m := pow_pos hpos m
    have heq : (richardsonCombine r m N h - richardsonCombine r (m + 1) N h) / h ^ m - L =
        (richardsonCombine r m N h - richardsonCombine r (m + 1) N h - L * h ^ m) / h ^ m := by
      field_simp [hpow_pos.ne']
    rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos hpow_pos, div_le_iff₀ hpow_pos]
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hCh
    calc
      |richardsonCombine r m N h - richardsonCombine r (m + 1) N h - L * h ^ m|
        ≤ C * |h ^ (m + 1)| := hCh
      _ = C * ‖h‖ * h ^ m := by
        rw [Real.norm_eq_abs, pow_succ', abs_mul, abs_of_pos hpow_pos]
        ring
  have hzero : Tendsto
      (fun h ↦ (richardsonCombine r m N h - richardsonCombine r (m + 1) N h) / h ^ m - L)
      (𝓝[>] 0) (𝓝 0) :=
    hdivO.trans_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ)))
  simpa using hzero.add_const L

end ErrorAnalysis

/-! ### Explicit Dyadic Richardson Weight Tables ($m = 2, 3, 4, 5, 6$) -/

section DyadicTables

private lemma dyadicRichardsonWeight_eq_prod_filter (m : ℕ) (k : Fin m) :
    dyadicRichardsonWeight m k =
      ∏ j : Fin m, if j = k then (1 : ℝ) else
        (1 / 2 : ℝ) ^ (j : ℕ) / ((1 / 2 : ℝ) ^ (j : ℕ) - (1 / 2 : ℝ) ^ (k : ℕ)) := by
  rw [dyadicRichardsonWeight_def, richardsonWeight_def]
  symm
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin m)) _ (Finset.mem_univ k),
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, one_mul]
  exact Finset.prod_congr rfl fun j hj ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1

/-- Explicit dyadic Richardson weights for $m = 2$: $[-1, 2]$. -/
theorem dyadicRichardsonWeight_two :
    dyadicRichardsonWeight 2 = ![-1, 2] := by
  ext k
  fin_cases k <;>
    simp [dyadicRichardsonWeight_eq_prod_filter, Fin.prod_univ_two] <;>
    norm_num

/-- Explicit dyadic Richardson weights for $m = 3$: $[1/3, -2, 8/3]$. -/
theorem dyadicRichardsonWeight_three :
    dyadicRichardsonWeight 3 = ![1 / 3, -2, 8 / 3] := by
  ext k
  fin_cases k <;>
    simp [dyadicRichardsonWeight_eq_prod_filter, Fin.prod_univ_three] <;>
    norm_num

/-- Explicit dyadic Richardson weights for $m = 4$: $[-1/21, 2/3, -8/3, 64/21]$. -/
theorem dyadicRichardsonWeight_four :
    dyadicRichardsonWeight 4 = ![-(1 / 21), 2 / 3, -(8 / 3), 64 / 21] := by
  ext k
  fin_cases k <;>
    simp [dyadicRichardsonWeight_eq_prod_filter, Fin.prod_univ_four] <;>
    norm_num

/-- Explicit dyadic Richardson weights for $m = 5$: $[1/315, -2/21, 8/9, -64/21, 1024/315]$. -/
theorem dyadicRichardsonWeight_five :
    dyadicRichardsonWeight 5 = ![1 / 315, -(2 / 21), 8 / 9, -(64 / 21), 1024 / 315] := by
  ext k
  fin_cases k <;>
    simp [dyadicRichardsonWeight_eq_prod_filter, Fin.prod_univ_five] <;>
    norm_num

/-- Explicit dyadic Richardson weights for $m = 6$:
$[-1/9765, 2/315, -8/63, 64/63, -1024/315, 32768/9765]$. -/
theorem dyadicRichardsonWeight_six :
    dyadicRichardsonWeight 6 =
      ![-(1 / 9765), 2 / 315, -(8 / 63), 64 / 63, -(1024 / 315), 32768 / 9765] := by
  ext k
  fin_cases k <;>
    simp [dyadicRichardsonWeight_eq_prod_filter, Fin.prod_univ_six] <;>
    norm_num

/-- Explicit $2$-point dyadic Richardson extrapolation formula:
$-N(h) + 2 N(h/2)$. -/
theorem dyadicRichardson_two (N : ℝ → ℝ) (h : ℝ) :
    dyadicRichardson 2 N h = -N h + 2 * N (h / 2) := by
  rw [dyadicRichardson_def, richardsonCombine_def]
  simp_rw [← dyadicRichardsonWeight_def, dyadicRichardsonWeight_two]
  rw [Fin.sum_univ_two]
  norm_num [div_eq_mul_inv, mul_comm]

/-- Explicit $3$-point dyadic Richardson extrapolation formula:
$\frac{1}{3} N(h) - 2 N(h/2) + \frac{8}{3} N(h/4)$. -/
theorem dyadicRichardson_three (N : ℝ → ℝ) (h : ℝ) :
    dyadicRichardson 3 N h =
      (1 / 3 : ℝ) * N h - 2 * N (h / 2) + (8 / 3 : ℝ) * N (h / 4) := by
  rw [dyadicRichardson_def, richardsonCombine_def]
  simp_rw [← dyadicRichardsonWeight_def, dyadicRichardsonWeight_three]
  rw [Fin.sum_univ_three]
  norm_num [show (1 / 2 : ℝ) * h = h / 2 by ring, show (1 / 4 : ℝ) * h = h / 4 by ring]
  ring

/-- Explicit $4$-point dyadic Richardson extrapolation formula:
$-\frac{1}{21} N(h) + \frac{2}{3} N(h/2) - \frac{8}{3} N(h/4) + \frac{64}{21} N(h/8)$. -/
theorem dyadicRichardson_four (N : ℝ → ℝ) (h : ℝ) :
    dyadicRichardson 4 N h =
      -(1 / 21 : ℝ) * N h + (2 / 3 : ℝ) * N (h / 2) - (8 / 3 : ℝ) * N (h / 4) +
        (64 / 21 : ℝ) * N (h / 8) := by
  rw [dyadicRichardson_def, richardsonCombine_def]
  simp_rw [← dyadicRichardsonWeight_def, dyadicRichardsonWeight_four]
  rw [Fin.sum_univ_four]
  norm_num [show (1 / 2 : ℝ) * h = h / 2 by ring, show (1 / 4 : ℝ) * h = h / 4 by ring,
    show (1 / 8 : ℝ) * h = h / 8 by ring]
  ring

/-- Explicit $5$-point dyadic Richardson extrapolation formula:
$\frac{1}{315} N(h) - \frac{2}{21} N(h/2) + \frac{8}{9} N(h/4) -
\frac{64}{21} N(h/8) + \frac{1024}{315} N(h/16)$. -/
theorem dyadicRichardson_five (N : ℝ → ℝ) (h : ℝ) :
    dyadicRichardson 5 N h =
      (1 / 315 : ℝ) * N h - (2 / 21 : ℝ) * N (h / 2) + (8 / 9 : ℝ) * N (h / 4) -
        (64 / 21 : ℝ) * N (h / 8) + (1024 / 315 : ℝ) * N (h / 16) := by
  rw [dyadicRichardson_def, richardsonCombine_def]
  simp_rw [← dyadicRichardsonWeight_def, dyadicRichardsonWeight_five]
  rw [Fin.sum_univ_five]
  norm_num [show (1 / 2 : ℝ) * h = h / 2 by ring, show (1 / 4 : ℝ) * h = h / 4 by ring,
    show (1 / 8 : ℝ) * h = h / 8 by ring, show (1 / 16 : ℝ) * h = h / 16 by ring]
  ring

/-- Explicit $6$-point dyadic Richardson extrapolation formula:
$-\frac{1}{9765} N(h) + \frac{2}{315} N(h/2) - \frac{8}{63} N(h/4) +
\frac{64}{63} N(h/8) - \frac{1024}{315} N(h/16) + \frac{32768}{9765} N(h/32)$. -/
theorem dyadicRichardson_six (N : ℝ → ℝ) (h : ℝ) :
    dyadicRichardson 6 N h =
      -(1 / 9765 : ℝ) * N h + (2 / 315 : ℝ) * N (h / 2) - (8 / 63 : ℝ) * N (h / 4) +
        (64 / 63 : ℝ) * N (h / 8) - (1024 / 315 : ℝ) * N (h / 16) +
        (32768 / 9765 : ℝ) * N (h / 32) := by
  rw [dyadicRichardson_def, richardsonCombine_def]
  simp_rw [← dyadicRichardsonWeight_def, dyadicRichardsonWeight_six]
  rw [Fin.sum_univ_six]
  norm_num [show (1 / 2 : ℝ) * h = h / 2 by ring, show (1 / 4 : ℝ) * h = h / 4 by ring,
    show (1 / 8 : ℝ) * h = h / 8 by ring, show (1 / 16 : ℝ) * h = h / 16 by ring,
    show (1 / 32 : ℝ) * h = h / 32 by ring]
  ring

/-- Exact leading error coefficient for $m = 2$ dyadic Richardson extrapolation: $-1/2$. -/
theorem sum_dyadicRichardsonWeight_pow_two :
    ∑ k : Fin 2, dyadicRichardsonWeight 2 k * ((1 / 2 : ℝ) ^ (k : ℕ)) ^ 2 = -(1 / 2) := by
  simp_rw [dyadicRichardsonWeight_def]
  rw [sum_richardsonWeight_mul_pow_self (by norm_num)
    (injective_pow_fin_of_pos_of_ne_one (by norm_num) (by norm_num) 2)]
  norm_num

/-- Exact leading error coefficient for $m = 3$ dyadic Richardson extrapolation: $1/8$. -/
theorem sum_dyadicRichardsonWeight_pow_three :
    ∑ k : Fin 3, dyadicRichardsonWeight 3 k * ((1 / 2 : ℝ) ^ (k : ℕ)) ^ 3 = 1 / 8 := by
  simp_rw [dyadicRichardsonWeight_def]
  rw [sum_richardsonWeight_mul_pow_self (by norm_num)
    (injective_pow_fin_of_pos_of_ne_one (by norm_num) (by norm_num) 3)]
  norm_num

/-- Exact leading error coefficient for $m = 4$ dyadic Richardson extrapolation: $-1/64$. -/
theorem sum_dyadicRichardsonWeight_pow_four :
    ∑ k : Fin 4, dyadicRichardsonWeight 4 k * ((1 / 2 : ℝ) ^ (k : ℕ)) ^ 4 = -(1 / 64) := by
  simp_rw [dyadicRichardsonWeight_def]
  rw [sum_richardsonWeight_mul_pow_self (by norm_num)
    (injective_pow_fin_of_pos_of_ne_one (by norm_num) (by norm_num) 4)]
  norm_num

/-- Exact leading error coefficient for $m = 5$ dyadic Richardson extrapolation: $1/1024$. -/
theorem sum_dyadicRichardsonWeight_pow_five :
    ∑ k : Fin 5, dyadicRichardsonWeight 5 k * ((1 / 2 : ℝ) ^ (k : ℕ)) ^ 5 = 1 / 1024 := by
  simp_rw [dyadicRichardsonWeight_def]
  rw [sum_richardsonWeight_mul_pow_self (by norm_num)
    (injective_pow_fin_of_pos_of_ne_one (by norm_num) (by norm_num) 5)]
  norm_num

/-- Exact leading error coefficient for $m = 6$ dyadic Richardson extrapolation: $-1/32768$. -/
theorem sum_dyadicRichardsonWeight_pow_six :
    ∑ k : Fin 6, dyadicRichardsonWeight 6 k * ((1 / 2 : ℝ) ^ (k : ℕ)) ^ 6 = -(1 / 32768) := by
  simp_rw [dyadicRichardsonWeight_def]
  rw [sum_richardsonWeight_mul_pow_self (by norm_num)
    (injective_pow_fin_of_pos_of_ne_one (by norm_num) (by norm_num) 6)]
  norm_num

end DyadicTables

end NumericalAnalysis
