module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros

/-!
# Ultraspherical (Gegenbauer) Polynomials, Zeros, and Differential Equations

Defines the ultraspherical / Gegenbauer polynomials `Polynomial.ultrasphericalPoly K lam n` in
`K[X]` over any characteristic-zero field `K` via the symmetric Jacobi normalization
`P_n^{(λ - 1/2, λ - 1/2)}`, which remains non-degenerate for all `λ > -1/2` (including `λ = 0`),
establishes their algebraic identities, second- and third-order ultraspherical differential
equations, and root-derivative formulas, and develops the ordered-zero API `gegenbauerZero`,
`gegenbauerSmallestZero`, `gegenbauerLargestZero` with symmetry and magnitude bounds.

## Main declarations

* `Polynomial.ultrasphericalPoly`, `Polynomial.ultrasphericalPoly_def`,
  `Polynomial.ultrasphericalPoly_zero`, `Polynomial.ultrasphericalPoly_one`,
  `Polynomial.ultrasphericalPoly_two`, `Polynomial.map_ultrasphericalPoly`,
  `Polynomial.ultrasphericalPoly_comp_neg_X`, `Polynomial.ultrasphericalPoly_eval_neg`,
  `Polynomial.eval_one_ultrasphericalPoly`, `Polynomial.eval_neg_one_ultrasphericalPoly`,
  `Polynomial.degree_ultrasphericalPoly_le`, `Polynomial.natDegree_ultrasphericalPoly_le`,
  `Polynomial.coeff_ultrasphericalPoly_self`, `Polynomial.eval_zero_ultrasphericalPoly_of_odd`,
  `Polynomial.natDegree_ultrasphericalPoly`, `Polynomial.ultrasphericalPoly_ne_zero`,
  `Polynomial.eval_one_ultrasphericalPoly_pos`.
* `Polynomial.gegenbauerZero`, `Polynomial.gegenbauerZero_def`,
  `Polynomial.gegenbauerSmallestZero`, `Polynomial.gegenbauerSmallestZero_def`,
  `Polynomial.gegenbauerLargestZero`, `Polynomial.gegenbauerLargestZero_def`,
  `Polynomial.card_roots_ultrasphericalPoly`, `Polynomial.card_roots_toFinset_ultrasphericalPoly`,
  `Polynomial.splits_ultrasphericalPoly`, `Polynomial.nodup_roots_ultrasphericalPoly`,
  `Polynomial.separable_ultrasphericalPoly`, `Polynomial.mem_Ioo_of_mem_roots_ultrasphericalPoly`,
  `Polynomial.strictMono_gegenbauerZero`, `Polynomial.gegenbauerZero_mem_roots`,
  `Polynomial.eval_gegenbauerZero`, `Polynomial.gegenbauerZero_mem_Ioo`,
  `Polynomial.mem_roots_ultrasphericalPoly_iff_exists_gegenbauerZero`,
  `Polynomial.gegenbauerZero_eq_neg_gegenbauerZero_rev`,
  `Polynomial.gegenbauerSmallestZero_eq_neg_gegenbauerLargestZero`,
  `Polynomial.gegenbauerSmallestZero_eq_gegenbauerZero`,
  `Polynomial.gegenbauerLargestZero_eq_gegenbauerZero`,
  `Polynomial.gegenbauerSmallestZero_mem_Ioo`, `Polynomial.gegenbauerLargestZero_mem_Ioo`,
  `Polynomial.gegenbauerSmallestZero_le_gegenbauerZero`,
  `Polynomial.gegenbauerZero_le_gegenbauerLargestZero`,
  `Polynomial.eval_gegenbauerSmallestZero`, `Polynomial.eval_gegenbauerLargestZero`,
  `Polynomial.gegenbauerLargestZero_one`, `Polynomial.gegenbauerSmallestZero_one`,
  `Polynomial.gegenbauerLargestZero_pos`, `Polynomial.gegenbauerLargestZero_mem_Ioo_zero_one`,
  `Polynomial.one_sub_gegenbauerLargestZero_sq_pos`,
  `Polynomial.one_sub_gegenbauerLargestZero_sq_lt_two_mul`,
  `Polynomial.gegenbauerZero_sq_le_gegenbauerLargestZero_sq`,
  `Polynomial.gegenbauerZero_sq_lt_gegenbauerLargestZero_sq_of_ne`,
  `Polynomial.gegenbauerReciprocalZero_eq`, `Polynomial.gegenbauerReciprocalZero_rev_eq`.
* `Polynomial.derivative_ultrasphericalPoly_succ`, `Polynomial.ultrasphericalPoly_ode`,
  `Polynomial.ultrasphericalPoly_ode_third`,
  `Polynomial.eval_derivative_ultrasphericalPoly_of_isRoot`,
  `Polynomial.eval_derivative_three_ultrasphericalPoly_of_isRoot`,
  `Polynomial.eval_derivative_two_ultrasphericalPoly_ne_zero_of_isRoot`.
* `Polynomial.ultraspherical_witness_legendre`, `Polynomial.ultraspherical_witness_sharpness`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

section Algebraic

variable (K : Type*) [Field K] [CharZero K]

/-- The `n`-th ultraspherical (Gegenbauer) polynomial in the symmetric Jacobi normalization
`P_n^{(λ - 1/2, λ - 1/2)}(X) ∈ K[X]` over a characteristic-zero field `K`. -/
noncomputable def ultrasphericalPoly (lam : K) (n : ℕ) : K[X] :=
  jacobiPoly K (lam - 2⁻¹) (lam - 2⁻¹) n

/-- Definitional expansion of `Polynomial.ultrasphericalPoly`. -/
theorem ultrasphericalPoly_def (lam : K) (n : ℕ) :
    ultrasphericalPoly K lam n = jacobiPoly K (lam - 2⁻¹) (lam - 2⁻¹) n :=
  rfl

@[simp]
theorem ultrasphericalPoly_zero (lam : K) : ultrasphericalPoly K lam 0 = 1 := by
  simp [ultrasphericalPoly_def]

/-- Degree-one ultraspherical polynomial `P_1^{(λ - 1/2, λ - 1/2)}(X) = (λ + 1/2) * X`. -/
theorem ultrasphericalPoly_one (lam : K) :
    ultrasphericalPoly K lam 1 = C (lam + 2⁻¹) * X := by
  rw [ultrasphericalPoly_def, jacobiPoly_one]
  have h2 : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  have hc1 : (lam - (2 : K)⁻¹) + (lam - 2⁻¹) + 2 = 2 * lam + 1 := by linear_combination -h2
  have hc2 : (lam - (2 : K)⁻¹) - (lam - 2⁻¹) = 0 := sub_self _
  rw [hc1, hc2, zero_div, map_zero, add_zero]
  congr 2
  rw [div_eq_mul_inv]
  linear_combination lam * h2

private lemma ring_choose_two {r : K} : Ring.choose r 2 = r * (r - 1) / 2 := by
  have h := Ring.choose_smul_choose r (show 1 ≤ 2 by omega)
  simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right,
    show (2 : ℕ) - 1 = 1 by rfl, Nat.cast_ofNat] at h
  exact eq_div_of_mul_eq two_ne_zero (by linear_combination h)

/-- Degree-two ultraspherical polynomial
`P_2^{(λ - 1/2, λ - 1/2)}(X) = ((λ + 1)(λ + 3/2) / 2) * X^2 - (λ + 3/2) / 4`. -/
theorem ultrasphericalPoly_two (lam : K) :
    ultrasphericalPoly K lam 2 =
      C ((lam + 1) * (lam + 3 / 2) / 2) * X ^ 2 - C ((lam + 3 / 2) / 4) := by
  rw [ultrasphericalPoly_def, jacobiPoly_eq_sum_sub_one, sum_range_succ, sum_range_succ,
    range_one, sum_singleton]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, mul_one, add_zero, Ring.choose_zero_right, Ring.choose_one_right,
    one_mul, show (2 : ℕ) - 1 = 1 by rfl, ring_choose_two]
  set a : K := lam - 2⁻¹
  have ha : 2 * a + 1 = 2 * lam := by
    have h2 : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
    dsimp only [a]; linear_combination -h2
  have hlin (c0 c1 c2 : K) :
      C c0 + C c1 * (C (2 : K)⁻¹ * (X - 1)) + C c2 * (C (2 : K)⁻¹ * (X - 1)) ^ 2 =
        C (c2 * (2⁻¹ * 2⁻¹)) * X ^ 2 + C (c1 * 2⁻¹ - c2 * (2 * (2⁻¹ * 2⁻¹))) * X +
          C (c0 - c1 * 2⁻¹ + c2 * (2⁻¹ * 2⁻¹)) := by
    simp only [map_add, map_sub, map_mul, map_ofNat]; ring
  rw [hlin]
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have h4ne : (4 : K) ≠ 0 := by norm_num
  have hc0 : (a + 2) * (a + 2 - 1) / 2 - (a + 2) * (2 + a + a + 1) * 2⁻¹ +
      (2 + a + a + 2) * (2 + a + a + 2 - 1) / 2 * (2⁻¹ * 2⁻¹ : K) = -((lam + 3 / 2) / 4) := by
    rw [← one_div]; field_simp [h2ne, h4ne]; linear_combination -2 * ha
  have hc1 : (a + 2) * (2 + a + a + 1) * 2⁻¹ -
      (2 + a + a + 2) * (2 + a + a + 2 - 1) / 2 * (2 * (2⁻¹ * 2⁻¹ : K)) = 0 := by
    rw [← one_div]; field_simp [h2ne]; ring
  have hc2 : (2 + a + a + 2) * (2 + a + a + 2 - 1) / 2 * (2⁻¹ * 2⁻¹ : K) =
      (lam + 1) * (lam + 3 / 2) / 2 := by
    rw [← one_div]; field_simp [h2ne]; linear_combination (3 * a + 2 * lam + 9 / 2) * ha
  rw [hc0, hc1, hc2, map_zero, zero_mul, add_zero, map_neg]; ring

/-- Parity symmetry `P_n^{(λ - 1/2, λ - 1/2)}(-X) = (-1)^n P_n^{(λ - 1/2, λ - 1/2)}(X)`. -/
theorem ultrasphericalPoly_comp_neg_X (lam : K) (n : ℕ) :
    (ultrasphericalPoly K lam n).comp (-X) = C ((-1 : K) ^ n) * ultrasphericalPoly K lam n :=
  jacobiPoly_comp_neg_X K (lam - 2⁻¹) (lam - 2⁻¹) n

/-- Pointwise parity symmetry
`P_n^{(λ - 1/2, λ - 1/2)}(-x) = (-1)^n P_n^{(λ - 1/2, λ - 1/2)}(x)`. -/
theorem ultrasphericalPoly_eval_neg (lam : K) (n : ℕ) (x : K) :
    (ultrasphericalPoly K lam n).eval (-x) =
      (-1 : K) ^ n * (ultrasphericalPoly K lam n).eval x :=
  jacobiPoly_eval_neg K (lam - 2⁻¹) (lam - 2⁻¹) n x

@[simp]
theorem eval_one_ultrasphericalPoly (lam : K) (n : ℕ) :
    (ultrasphericalPoly K lam n).eval 1 = Ring.choose (lam - 2⁻¹ + n) n :=
  eval_one_jacobiPoly K (lam - 2⁻¹) (lam - 2⁻¹) n

@[simp]
theorem eval_neg_one_ultrasphericalPoly (lam : K) (n : ℕ) :
    (ultrasphericalPoly K lam n).eval (-1) = (-1 : K) ^ n * Ring.choose (lam - 2⁻¹ + n) n :=
  eval_neg_one_jacobiPoly K (lam - 2⁻¹) (lam - 2⁻¹) n

/-- Degree bound `degree (ultrasphericalPoly K lam n) ≤ n`. -/
theorem degree_ultrasphericalPoly_le (lam : K) (n : ℕ) :
    (ultrasphericalPoly K lam n).degree ≤ (n : WithBot ℕ) :=
  degree_jacobiPoly_le K (lam - 2⁻¹) (lam - 2⁻¹) n

/-- Natural degree bound `natDegree (ultrasphericalPoly K lam n) ≤ n`. -/
theorem natDegree_ultrasphericalPoly_le (lam : K) (n : ℕ) :
    (ultrasphericalPoly K lam n).natDegree ≤ n :=
  natDegree_jacobiPoly_le K (lam - 2⁻¹) (lam - 2⁻¹) n

/-- Coefficient of `X^n` in `ultrasphericalPoly K lam n`. -/
theorem coeff_ultrasphericalPoly_self (lam : K) (n : ℕ) :
    (ultrasphericalPoly K lam n).coeff n = Ring.choose (2 * lam - 1 + 2 * n) n / 2 ^ n := by
  rw [ultrasphericalPoly_def, coeff_jacobiPoly_self]
  have h2 : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  congr 2; linear_combination -h2

/-- Odd-degree ultraspherical polynomials vanish at `0`. -/
theorem eval_zero_ultrasphericalPoly_of_odd (lam : K) {n : ℕ} (hn : Odd n) :
    (ultrasphericalPoly K lam n).eval 0 = 0 := by
  have h := ultrasphericalPoly_eval_neg K lam n 0
  rw [neg_zero, hn.neg_one_pow, neg_one_mul] at h
  have h2 : (2 : K) * (ultrasphericalPoly K lam n).eval 0 = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

end Algebraic

/-- Functoriality of `ultrasphericalPoly` under ring homomorphisms between characteristic-zero
fields. -/
@[simp]
theorem map_ultrasphericalPoly {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (lam : K) (n : ℕ) :
    (ultrasphericalPoly K lam n).map f = ultrasphericalPoly L (f lam) n := by
  rw [ultrasphericalPoly_def, ultrasphericalPoly_def, map_jacobiPoly, map_sub, map_inv₀, map_ofNat]

section RealProperties

private lemma sub_half_gt_neg_one {lam : ℝ} (hlam : -1 / 2 < lam) : -1 < lam - 2⁻¹ := by
  norm_num at hlam ⊢; linarith

/-- Exact natural degree `natDegree (ultrasphericalPoly ℝ lam n) = n` for `-1 / 2 < lam`. -/
theorem natDegree_ultrasphericalPoly {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) :
    (ultrasphericalPoly ℝ lam n).natDegree = n :=
  natDegree_jacobiPoly_of_gt_neg_one (sub_half_gt_neg_one hlam) (sub_half_gt_neg_one hlam) n

/-- Nonvanishing of `ultrasphericalPoly ℝ lam n` for `-1 / 2 < lam`. -/
theorem ultrasphericalPoly_ne_zero {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) :
    ultrasphericalPoly ℝ lam n ≠ 0 :=
  jacobiPoly_ne_zero_of_gt_neg_one (sub_half_gt_neg_one hlam) _ n

/-- Endpoint positivity `0 < (ultrasphericalPoly ℝ lam n).eval 1` for `-1 / 2 < lam`. -/
theorem eval_one_ultrasphericalPoly_pos {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) :
    0 < (ultrasphericalPoly ℝ lam n).eval 1 :=
  eval_one_jacobiPoly_pos (sub_half_gt_neg_one hlam) _ n

end RealProperties

section Zeros

/-- The `k`-th smallest zero `x_{k, n}(λ)` of `ultrasphericalPoly ℝ lam n` (`k : Fin n`). -/
noncomputable def gegenbauerZero (lam : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  jacobiZero (lam - 1 / 2) (lam - 1 / 2) n k

/-- Definitional expansion of `Polynomial.gegenbauerZero`. -/
theorem gegenbauerZero_def (lam : ℝ) (n : ℕ) (k : Fin n) :
    gegenbauerZero lam n k = jacobiZero (lam - 1 / 2) (lam - 1 / 2) n k := rfl

/-- The smallest zero of `ultrasphericalPoly ℝ lam n` for `0 < n`, defaulting to `0` at `n = 0`. -/
noncomputable def gegenbauerSmallestZero (lam : ℝ) (n : ℕ) : ℝ :=
  jacobiSmallestZero (lam - 1 / 2) (lam - 1 / 2) n

/-- Definitional expansion of `Polynomial.gegenbauerSmallestZero`. -/
theorem gegenbauerSmallestZero_def (lam : ℝ) (n : ℕ) :
    gegenbauerSmallestZero lam n = jacobiSmallestZero (lam - 1 / 2) (lam - 1 / 2) n := rfl

/-- The largest zero of `ultrasphericalPoly ℝ lam n` for `0 < n`, defaulting to `0` at `n = 0`. -/
noncomputable def gegenbauerLargestZero (lam : ℝ) (n : ℕ) : ℝ :=
  jacobiLargestZero (lam - 1 / 2) (lam - 1 / 2) n

/-- Definitional expansion of `Polynomial.gegenbauerLargestZero`. -/
theorem gegenbauerLargestZero_def (lam : ℝ) (n : ℕ) :
    gegenbauerLargestZero lam n = jacobiLargestZero (lam - 1 / 2) (lam - 1 / 2) n := rfl

private lemma ultrasphericalPoly_eq_jacobiPoly_div (lam : ℝ) (n : ℕ) :
    ultrasphericalPoly ℝ lam n = jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n := by
  rw [ultrasphericalPoly_def, one_div]

/-- Exact root multiplicity count: `(ultrasphericalPoly ℝ lam n).roots.card = n` for
`-1 / 2 < lam`. -/
theorem card_roots_ultrasphericalPoly {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) :
    (ultrasphericalPoly ℝ lam n).roots.card = n :=
  card_roots_jacobiPoly (sub_half_gt_neg_one hlam) (sub_half_gt_neg_one hlam) n

/-- Exact distinct root count: `(ultrasphericalPoly ℝ lam n).roots.toFinset.card = n` for
`-1 / 2 < lam`. -/
theorem card_roots_toFinset_ultrasphericalPoly {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) :
    (ultrasphericalPoly ℝ lam n).roots.toFinset.card = n :=
  card_roots_toFinset_jacobiPoly (sub_half_gt_neg_one hlam) (sub_half_gt_neg_one hlam) n

/-- Every ultraspherical polynomial `ultrasphericalPoly ℝ lam n` (`-1 / 2 < lam`) splits over
`ℝ`. -/
theorem splits_ultrasphericalPoly {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) :
    (ultrasphericalPoly ℝ lam n).Splits :=
  splits_jacobiPoly (sub_half_gt_neg_one hlam) (sub_half_gt_neg_one hlam) n

/-- All real roots of `ultrasphericalPoly ℝ lam n` (`-1 / 2 < lam`) are simple. -/
theorem nodup_roots_ultrasphericalPoly {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) :
    (ultrasphericalPoly ℝ lam n).roots.Nodup :=
  nodup_roots_jacobiPoly (sub_half_gt_neg_one hlam) (sub_half_gt_neg_one hlam) n

/-- Every ultraspherical polynomial `ultrasphericalPoly ℝ lam n` (`-1 / 2 < lam`) is separable. -/
theorem separable_ultrasphericalPoly {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) :
    (ultrasphericalPoly ℝ lam n).Separable :=
  separable_jacobiPoly (sub_half_gt_neg_one hlam) (sub_half_gt_neg_one hlam) n

/-- Every root of `ultrasphericalPoly ℝ lam n` (`-1 / 2 < lam`) lies strictly inside `(-1, 1)`. -/
theorem mem_Ioo_of_mem_roots_ultrasphericalPoly {lam : ℝ} (hlam : -1 / 2 < lam) {n : ℕ} {r : ℝ}
    (hr : r ∈ (ultrasphericalPoly ℝ lam n).roots) : r ∈ Set.Ioo (-1 : ℝ) 1 :=
  mem_Ioo_of_mem_roots_jacobiPoly (sub_half_gt_neg_one hlam) (sub_half_gt_neg_one hlam) hr

/-- The zeros `gegenbauerZero lam n` are strictly increasing in `k : Fin n` for
`-1 / 2 < lam`. -/
theorem strictMono_gegenbauerZero {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) :
    StrictMono (gegenbauerZero lam n) :=
  strictMono_jacobiZero (by linarith) (by linarith) n

/-- Every `gegenbauerZero lam n k` lies in `(ultrasphericalPoly ℝ lam n).roots` for
`-1 / 2 < lam`. -/
theorem gegenbauerZero_mem_roots {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) (k : Fin n) :
    gegenbauerZero lam n k ∈ (ultrasphericalPoly ℝ lam n).roots := by
  rw [ultrasphericalPoly_eq_jacobiPoly_div, gegenbauerZero_def]
  exact jacobiZero_mem_roots (by linarith) (by linarith) n k

/-- Every `gegenbauerZero lam n k` is a root of `ultrasphericalPoly ℝ lam n` for
`-1 / 2 < lam`. -/
@[simp]
theorem eval_gegenbauerZero {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) (k : Fin n) :
    (ultrasphericalPoly ℝ lam n).eval (gegenbauerZero lam n k) = 0 := by
  rw [ultrasphericalPoly_eq_jacobiPoly_div, gegenbauerZero_def]
  exact eval_jacobiZero (by linarith) (by linarith) n k

/-- Every `gegenbauerZero lam n k` lies in `(-1, 1)` for `-1 / 2 < lam`. -/
theorem gegenbauerZero_mem_Ioo {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) (k : Fin n) :
    gegenbauerZero lam n k ∈ Set.Ioo (-1 : ℝ) 1 :=
  jacobiZero_mem_Ioo (by linarith) (by linarith) n k

/-- Membership in `(ultrasphericalPoly ℝ lam n).roots` is equivalent to being
`gegenbauerZero lam n k` for some `k : Fin n`. -/
theorem mem_roots_ultrasphericalPoly_iff_exists_gegenbauerZero {lam : ℝ} (hlam : -1 / 2 < lam)
    {n : ℕ} {x : ℝ} :
    x ∈ (ultrasphericalPoly ℝ lam n).roots ↔ ∃ k : Fin n, gegenbauerZero lam n k = x := by
  rw [ultrasphericalPoly_eq_jacobiPoly_div]
  exact mem_roots_jacobiPoly_iff_exists_jacobiZero (by linarith) (by linarith)

/-- Reflection symmetry of ordered Gegenbauer zeros:
`gegenbauerZero lam n k = -gegenbauerZero lam n k.rev`. -/
theorem gegenbauerZero_eq_neg_gegenbauerZero_rev {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ)
    (k : Fin n) :
    gegenbauerZero lam n k = -gegenbauerZero lam n k.rev :=
  jacobiZero_eq_neg_jacobiZero_rev (by linarith) (by linarith) n k

/-- Reflection symmetry between extreme Gegenbauer zeros:
`gegenbauerSmallestZero lam n = -gegenbauerLargestZero lam n`. -/
theorem gegenbauerSmallestZero_eq_neg_gegenbauerLargestZero {lam : ℝ} (hlam : -1 / 2 < lam)
    (n : ℕ) :
    gegenbauerSmallestZero lam n = -gegenbauerLargestZero lam n :=
  jacobiSmallestZero_eq_neg_jacobiLargestZero (by linarith) (by linarith) n

/-- Identification of `gegenbauerSmallestZero` with `gegenbauerZero lam n ⟨0, hn⟩` for
`0 < n`. -/
theorem gegenbauerSmallestZero_eq_gegenbauerZero (lam : ℝ) {n : ℕ} (hn : 0 < n) :
    gegenbauerSmallestZero lam n = gegenbauerZero lam n ⟨0, hn⟩ := by
  simp only [gegenbauerSmallestZero_def, jacobiSmallestZero_def, hn, ↓reduceDIte,
    gegenbauerZero_def]

/-- Identification of `gegenbauerLargestZero` with `gegenbauerZero lam n ⟨n - 1, ...⟩` for
`0 < n`. -/
theorem gegenbauerLargestZero_eq_gegenbauerZero (lam : ℝ) {n : ℕ} (hn : 0 < n) :
    gegenbauerLargestZero lam n =
      gegenbauerZero lam n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
  simp only [gegenbauerLargestZero_def, jacobiLargestZero_def, hn, ↓reduceDIte,
    gegenbauerZero_def]

/-- The smallest zero `gegenbauerSmallestZero lam n` lies in `(-1, 1)` for `-1 / 2 < lam`,
`0 < n`. -/
theorem gegenbauerSmallestZero_mem_Ioo {lam : ℝ} (hlam : -1 / 2 < lam) {n : ℕ} (hn : 0 < n) :
    gegenbauerSmallestZero lam n ∈ Set.Ioo (-1 : ℝ) 1 :=
  jacobiSmallestZero_mem_Ioo (by linarith) (by linarith) hn

/-- The largest zero `gegenbauerLargestZero lam n` lies in `(-1, 1)` for `-1 / 2 < lam`,
`0 < n`. -/
theorem gegenbauerLargestZero_mem_Ioo {lam : ℝ} (hlam : -1 / 2 < lam) {n : ℕ} (hn : 0 < n) :
    gegenbauerLargestZero lam n ∈ Set.Ioo (-1 : ℝ) 1 :=
  jacobiLargestZero_mem_Ioo (by linarith) (by linarith) hn

/-- Lower extremity: `gegenbauerSmallestZero lam n ≤ gegenbauerZero lam n k`. -/
theorem gegenbauerSmallestZero_le_gegenbauerZero {lam : ℝ} (hlam : -1 / 2 < lam) {n : ℕ}
    (k : Fin n) :
    gegenbauerSmallestZero lam n ≤ gegenbauerZero lam n k :=
  jacobiSmallestZero_le_jacobiZero (by linarith) (by linarith) k

/-- Upper extremity: `gegenbauerZero lam n k ≤ gegenbauerLargestZero lam n`. -/
theorem gegenbauerZero_le_gegenbauerLargestZero {lam : ℝ} (hlam : -1 / 2 < lam) {n : ℕ}
    (k : Fin n) :
    gegenbauerZero lam n k ≤ gegenbauerLargestZero lam n :=
  jacobiZero_le_jacobiLargestZero (by linarith) (by linarith) k

/-- `gegenbauerSmallestZero lam n` is a root of `ultrasphericalPoly ℝ lam n` for `0 < n`. -/
@[simp]
theorem eval_gegenbauerSmallestZero {lam : ℝ} (hlam : -1 / 2 < lam) {n : ℕ} (hn : 0 < n) :
    (ultrasphericalPoly ℝ lam n).eval (gegenbauerSmallestZero lam n) = 0 := by
  rw [ultrasphericalPoly_eq_jacobiPoly_div, gegenbauerSmallestZero_def]
  exact eval_jacobiSmallestZero (by linarith) (by linarith) hn

/-- `gegenbauerLargestZero lam n` is a root of `ultrasphericalPoly ℝ lam n` for `0 < n`. -/
@[simp]
theorem eval_gegenbauerLargestZero {lam : ℝ} (hlam : -1 / 2 < lam) {n : ℕ} (hn : 0 < n) :
    (ultrasphericalPoly ℝ lam n).eval (gegenbauerLargestZero lam n) = 0 := by
  rw [ultrasphericalPoly_eq_jacobiPoly_div, gegenbauerLargestZero_def]
  exact eval_jacobiLargestZero (by linarith) (by linarith) hn

/-- Explicit degree-one largest zero `gegenbauerLargestZero lam 1 = 0`. -/
theorem gegenbauerLargestZero_one {lam : ℝ} (hlam : -1 / 2 < lam) :
    gegenbauerLargestZero lam 1 = 0 := by
  rw [gegenbauerLargestZero_def, jacobiLargestZero_one (by linarith) (by linarith), sub_self,
    zero_div]

/-- Explicit degree-one smallest zero `gegenbauerSmallestZero lam 1 = 0`. -/
theorem gegenbauerSmallestZero_one {lam : ℝ} (hlam : -1 / 2 < lam) :
    gegenbauerSmallestZero lam 1 = 0 := by
  rw [gegenbauerSmallestZero_eq_neg_gegenbauerLargestZero hlam 1,
    gegenbauerLargestZero_one hlam, neg_zero]

/-- Strict positivity `0 < gegenbauerLargestZero lam n` for `2 ≤ n` and `-1 / 2 < lam`. -/
theorem gegenbauerLargestZero_pos {lam : ℝ} (hlam : -1 / 2 < lam) {n : ℕ} (hn : 2 ≤ n) :
    0 < gegenbauerLargestZero lam n := by
  have hn0 : 0 < n := by omega
  have hlt : (⟨0, hn0⟩ : Fin n) < ⟨n - 1, Nat.sub_lt hn0 Nat.zero_lt_one⟩ := by
    change 0 < n - 1; omega
  have hstrict := strictMono_gegenbauerZero hlam n hlt
  rw [← gegenbauerSmallestZero_eq_gegenbauerZero lam hn0,
    ← gegenbauerLargestZero_eq_gegenbauerZero lam hn0,
    gegenbauerSmallestZero_eq_neg_gegenbauerLargestZero hlam n] at hstrict
  linarith

/-- For `2 ≤ n` and `-1 / 2 < lam`, `gegenbauerLargestZero lam n` lies in `(0, 1)`. -/
theorem gegenbauerLargestZero_mem_Ioo_zero_one {lam : ℝ} (hlam : -1 / 2 < lam) {n : ℕ}
    (hn : 2 ≤ n) :
    gegenbauerLargestZero lam n ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨gegenbauerLargestZero_pos hlam hn, (gegenbauerLargestZero_mem_Ioo hlam (by omega)).2⟩

/-- Strict positivity `0 < 1 - (gegenbauerLargestZero lam n) ^ 2` for `1 ≤ n` and
`-1 / 2 < lam`. -/
theorem one_sub_gegenbauerLargestZero_sq_pos {lam : ℝ} (hlam : -1 / 2 < lam) {n : ℕ}
    (hn : 1 ≤ n) :
    0 < 1 - (gegenbauerLargestZero lam n) ^ 2 := by
  have hx := gegenbauerLargestZero_mem_Ioo hlam hn; nlinarith [hx.1, hx.2]

/-- Comparison `1 - x_{n-1}(λ)^2 < 2 * (1 - x_{n-1}(λ))` for `1 ≤ n` and `-1 / 2 < lam`. -/
theorem one_sub_gegenbauerLargestZero_sq_lt_two_mul {lam : ℝ} (hlam : -1 / 2 < lam) {n : ℕ}
    (hn : 1 ≤ n) :
    1 - (gegenbauerLargestZero lam n) ^ 2 < 2 * (1 - gegenbauerLargestZero lam n) := by
  have hx := gegenbauerLargestZero_mem_Ioo hlam hn; nlinarith [hx.1, hx.2]

/-- Every Gegenbauer zero has square at most `(gegenbauerLargestZero lam n) ^ 2`. -/
theorem gegenbauerZero_sq_le_gegenbauerLargestZero_sq {lam : ℝ} (hlam : -1 / 2 < lam)
    {n : ℕ} (k : Fin n) :
    (gegenbauerZero lam n k) ^ 2 ≤ (gegenbauerLargestZero lam n) ^ 2 := by
  have hmin := gegenbauerSmallestZero_le_gegenbauerZero hlam k
  have hmax := gegenbauerZero_le_gegenbauerLargestZero hlam k
  rw [gegenbauerSmallestZero_eq_neg_gegenbauerLargestZero hlam n] at hmin
  nlinarith

/-- Every interior Gegenbauer zero (`0 < k.1` and `k.1 < n - 1`) has square strictly less than
`(gegenbauerLargestZero lam n) ^ 2`. -/
theorem gegenbauerZero_sq_lt_gegenbauerLargestZero_sq_of_ne {lam : ℝ} (hlam : -1 / 2 < lam)
    {n : ℕ} (k : Fin n) (hk0 : 0 < k.val) (hk1 : k.val < n - 1) :
    (gegenbauerZero lam n k) ^ 2 < (gegenbauerLargestZero lam n) ^ 2 := by
  have hn : 0 < n := Fin.pos k
  have hlt_min : gegenbauerSmallestZero lam n < gegenbauerZero lam n k := by
    rw [gegenbauerSmallestZero_eq_gegenbauerZero lam hn]
    exact strictMono_gegenbauerZero hlam n (show (⟨0, hn⟩ : Fin n) < k from hk0)
  have hlt_max : gegenbauerZero lam n k < gegenbauerLargestZero lam n := by
    rw [gegenbauerLargestZero_eq_gegenbauerZero lam hn]
    exact strictMono_gegenbauerZero hlam n
      (show k < ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ from hk1)
  rw [gegenbauerSmallestZero_eq_neg_gegenbauerLargestZero hlam n] at hlt_min
  nlinarith

/-- Reciprocal Jacobi zero at `(lam - 1/2, lam - 1/2)` in terms of `gegenbauerZero`. -/
theorem gegenbauerReciprocalZero_eq (lam : ℝ) (n : ℕ) (k : Fin n) :
    jacobiReciprocalZero (lam - 1 / 2) (lam - 1 / 2) n k = 2 / (1 - gegenbauerZero lam n k) :=
  jacobiReciprocalZero_def (lam - 1 / 2) (lam - 1 / 2) n k

/-- Reflected reciprocal Jacobi zero at `(lam - 1/2, lam - 1/2)` for `-1 / 2 < lam`:
`jacobiReciprocalZero (lam - 1/2) (lam - 1/2) n k.rev = 2 / (1 + gegenbauerZero lam n k)`. -/
theorem gegenbauerReciprocalZero_rev_eq {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) (k : Fin n) :
    jacobiReciprocalZero (lam - 1 / 2) (lam - 1 / 2) n k.rev =
      2 / (1 + gegenbauerZero lam n k) := by
  rw [jacobiReciprocalZero_def, ← gegenbauerZero_def,
    gegenbauerZero_eq_neg_gegenbauerZero_rev hlam n k.rev, Fin.rev_rev, sub_neg_eq_add]

end Zeros

section DifferentialEquations

/-- Derivative-shift identity for ultraspherical polynomials over any characteristic-zero field:
`(P_{n+1}^{(λ - 1/2, λ - 1/2)})' = ((n + 2λ + 1) / 2) * P_n^{(λ + 1/2, λ + 1/2)}`. -/
theorem derivative_ultrasphericalPoly_succ (K : Type*) [Field K] [CharZero K] (lam : K)
    (n : ℕ) :
    (ultrasphericalPoly K lam (n + 1)).derivative =
      C (((n : K) + 2 * lam + 1) / 2) * ultrasphericalPoly K (lam + 1) n := by
  rw [ultrasphericalPoly_def, ultrasphericalPoly_def, derivative_jacobiPoly_succ]
  have h2 : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  have hc1 : (n : K) + (lam - 2⁻¹) + (lam - 2⁻¹) + 2 = (n : K) + 2 * lam + 1 := by
    linear_combination -h2
  rw [hc1, show lam - (2 : K)⁻¹ + 1 = lam + 1 - 2⁻¹ by ring]

/-- **Ultraspherical second-order differential equation** over any field `K` of characteristic
zero: `(1 - X^2) P'' - (2λ + 1) X P' + n(n + 2λ) P = 0`. -/
theorem ultrasphericalPoly_ode (K : Type*) [Field K] [CharZero K] (lam : K) (n : ℕ) :
    (1 - X ^ 2) * (ultrasphericalPoly K lam n).derivative.derivative -
      C (2 * lam + 1) * X * (ultrasphericalPoly K lam n).derivative +
      C ((n : K) * ((n : K) + 2 * lam)) * ultrasphericalPoly K lam n = 0 := by
  have hode := jacobiPoly_ode K (lam - 2⁻¹) (lam - 2⁻¹) n
  have h2 : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  have hc1 : (lam - (2 : K)⁻¹) - (lam - 2⁻¹) = 0 := sub_self _
  have hc2 : (lam - (2 : K)⁻¹) + (lam - 2⁻¹) + 2 = 2 * lam + 1 := by linear_combination -h2
  have hc3 : (n : K) + (lam - 2⁻¹) + (lam - 2⁻¹) + 1 = (n : K) + 2 * lam := by
    linear_combination -h2
  rw [← ultrasphericalPoly_def, hc1, hc2, hc3, map_zero, zero_sub] at hode
  linear_combination hode

/-- **Ultraspherical third-order differential equation** obtained by differentiating the
ultraspherical ODE: `(1 - X^2) P''' - (2λ + 3) X P'' + (n - 1)(n + 2λ + 1) P' = 0`. -/
theorem ultrasphericalPoly_ode_third (K : Type*) [Field K] [CharZero K] (lam : K) (n : ℕ) :
    (1 - X ^ 2) * (ultrasphericalPoly K lam n).derivative.derivative.derivative -
      C (2 * lam + 3) * X * (ultrasphericalPoly K lam n).derivative.derivative +
      C (((n : K) - 1) * ((n : K) + 2 * lam + 1)) *
        (ultrasphericalPoly K lam n).derivative = 0 := by
  have h := congrArg Polynomial.derivative (ultrasphericalPoly_ode K lam n)
  rw [derivative_add, derivative_sub, derivative_mul, derivative_mul, derivative_sub,
    derivative_one, derivative_X_pow, derivative_C_mul, derivative_C_mul, derivative_X,
    derivative_zero] at h
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one, mul_one, zero_sub] at h
  have hcomb : C (2 * lam + 3 : K) = C 2 + C (2 * lam + 1) := by
    rw [← map_add]; congr 1; ring
  have heig : C (((n : K) - 1) * ((n : K) + 2 * lam + 1)) =
      C ((n : K) * ((n : K) + 2 * lam)) - C (2 * lam + 1) := by
    rw [← map_sub]; congr 1; ring
  rw [hcomb, heig]
  linear_combination h

/-- First derivative at a nonzero root of `ultrasphericalPoly ℝ lam n` (`-1 / 2 < lam`):
`P'(x₀) = ((1 - x₀^2) / ((2λ + 1) x₀)) * P''(x₀)`. -/
theorem eval_derivative_ultrasphericalPoly_of_isRoot {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ)
    {x₀ : ℝ} (hroot : (ultrasphericalPoly ℝ lam n).eval x₀ = 0) (hx0 : x₀ ≠ 0) :
    (ultrasphericalPoly ℝ lam n).derivative.eval x₀ =
      (1 - x₀ ^ 2) / ((2 * lam + 1) * x₀) *
        (ultrasphericalPoly ℝ lam n).derivative.derivative.eval x₀ := by
  have hode := congrArg (eval x₀) (ultrasphericalPoly_ode ℝ lam n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero,
    hroot, mul_zero, add_zero] at hode
  have hlam_ne : 2 * lam + 1 ≠ 0 := by linarith
  field_simp [hlam_ne, hx0]; linarith

/-- Third derivative at a nonzero root of `ultrasphericalPoly ℝ lam n` (`-1 / 2 < lam`):
`P'''(x₀) = ((2λ + 3) x₀ / (1 - x₀^2) - (n - 1)(n + 2λ + 1) / ((2λ + 1) x₀)) * P''(x₀)`. -/
theorem eval_derivative_three_ultrasphericalPoly_of_isRoot {lam : ℝ} (hlam : -1 / 2 < lam)
    (n : ℕ) {x₀ : ℝ} (hroot : (ultrasphericalPoly ℝ lam n).eval x₀ = 0) (hx0 : x₀ ≠ 0) :
    (ultrasphericalPoly ℝ lam n).derivative.derivative.derivative.eval x₀ =
      ((2 * lam + 3) * x₀ / (1 - x₀ ^ 2) -
        ((n : ℝ) - 1) * ((n : ℝ) + 2 * lam + 1) / ((2 * lam + 1) * x₀)) *
        (ultrasphericalPoly ℝ lam n).derivative.derivative.eval x₀ := by
  have hmem : x₀ ∈ (ultrasphericalPoly ℝ lam n).roots :=
    (mem_roots (ultrasphericalPoly_ne_zero hlam n)).mpr hroot
  have hxIoo := mem_Ioo_of_mem_roots_ultrasphericalPoly hlam hmem
  have h1x2 : 1 - x₀ ^ 2 ≠ 0 := by nlinarith [hxIoo.1, hxIoo.2]
  have hlam_ne : 2 * lam + 1 ≠ 0 := by linarith
  have hode3 := congrArg (eval x₀) (ultrasphericalPoly_ode_third ℝ lam n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero] at hode3
  rw [eval_derivative_ultrasphericalPoly_of_isRoot hlam n hroot hx0] at hode3
  field_simp [h1x2, hlam_ne, hx0] at hode3 ⊢
  linear_combination hode3

/-- Nonvanishing of the second derivative `P''(x₀) ≠ 0` at any nonzero root `x₀` of
`ultrasphericalPoly ℝ lam n` (`-1 / 2 < lam`). -/
theorem eval_derivative_two_ultrasphericalPoly_ne_zero_of_isRoot {lam : ℝ} (hlam : -1 / 2 < lam)
    (n : ℕ) {x₀ : ℝ} (hroot : (ultrasphericalPoly ℝ lam n).eval x₀ = 0) (hx0 : x₀ ≠ 0) :
    (ultrasphericalPoly ℝ lam n).derivative.derivative.eval x₀ ≠ 0 := by
  have hsep : (ultrasphericalPoly ℝ lam n).Separable := separable_ultrasphericalPoly hlam n
  have hderiv_ne : (ultrasphericalPoly ℝ lam n).derivative.eval x₀ ≠ 0 :=
    hsep.eval₂_derivative_ne_zero (RingHom.id ℝ) (by simpa using hroot)
  intro h2
  apply hderiv_ne
  rw [eval_derivative_ultrasphericalPoly_of_isRoot hlam n hroot hx0, h2, mul_zero]

end DifferentialEquations

section Witnesses

/-- Non-vacuity witness at the Legendre specialization `λ = 1 / 2`:
`P_1^{(0, 0)}(X) = X` with unique zero `0`, and `P_2^{(0, 0)}(X) = (3/2) X^2 - 1/2` with
positive largest zero satisfying `(x_{1,2}(1/2))^2 = 1/3`. -/
theorem ultraspherical_witness_legendre :
    ultrasphericalPoly ℝ (1 / 2) 1 = X ∧
      gegenbauerLargestZero (1 / 2) 1 = 0 ∧
      ultrasphericalPoly ℝ (1 / 2) 2 = C (3 / 2) * X ^ 2 - C (1 / 2) ∧
      0 < gegenbauerLargestZero (1 / 2) 2 ∧
      (gegenbauerLargestZero (1 / 2) 2) ^ 2 = 1 / 3 := by
  have h1 : ultrasphericalPoly ℝ (1 / 2) 1 = X := by rw [ultrasphericalPoly_one]; norm_num
  have hz1 : gegenbauerLargestZero (1 / 2) 1 = 0 := gegenbauerLargestZero_one (by norm_num)
  have h2 : ultrasphericalPoly ℝ (1 / 2) 2 = C (3 / 2) * X ^ 2 - C (1 / 2) := by
    rw [ultrasphericalPoly_two]; norm_num
  have hpos : 0 < gegenbauerLargestZero (1 / 2) 2 :=
    gegenbauerLargestZero_pos (by norm_num) (by decide : 2 ≤ 2)
  have hev := eval_gegenbauerLargestZero (lam := 1 / 2) (by norm_num) (by decide : 0 < 2)
  rw [h2, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_C] at hev
  exact ⟨h1, hz1, h2, hpos, by linarith⟩

/-- Boundary sharpness witness at `λ = -1 / 2`: `ultrasphericalPoly ℝ (-1 / 2) 1 = 0`,
showing that the parameter guard `-1 / 2 < lam` in `natDegree_ultrasphericalPoly` and
`ultrasphericalPoly_ne_zero` is sharp. -/
theorem ultraspherical_witness_sharpness : ultrasphericalPoly ℝ (-(1 / 2)) 1 = 0 := by
  rw [ultrasphericalPoly_one]; norm_num

end Witnesses

end Polynomial
