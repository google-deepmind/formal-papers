module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stroud Conical-Product Quadrature on Simplices and Triangular Prisms

Constructs and verifies Stroud conical-product Gaussian quadrature rules on the unit reference
triangle, unit reference tetrahedron, and unit reference triangular prism on top of
`PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature`.

## Main declarations

* Unit-interval Jacobi quadrature with weight `(1 - s) ^ k`:
  `Quadrature.unitJacobiNode`, `Quadrature.unitJacobiWeight`,
  `Quadrature.strictMono_unitJacobiNode`, `Quadrature.unitJacobiNode_mem_Ioo`,
  `Quadrature.unitJacobiWeight_pos`, `Quadrature.integral_one_sub_pow_mul_eq_sum_unitJacobi`,
  `Quadrature.sum_unitJacobiWeight`, `Quadrature.unitJacobiNode_one`,
  `Quadrature.unitJacobiWeight_one`.
* Reference triangle: `Quadrature.triangleStroudNode`, `Quadrature.triangleStroudWeight`,
  `Quadrature.triangleStroudQuad`, `Quadrature.triangleIntegral`,
  `Quadrature.triangleStroudNode_mem_interior`, `Quadrature.triangleStroudWeight_pos`,
  `Quadrature.sum_triangleStroudWeight`, `Quadrature.card_triangleStroudIndex`,
  `Quadrature.card_image_triangleStroudNode`,
  `Quadrature.triangleIntegral_mvPolynomial_eq_stroudQuad`.
* Reference tetrahedron: `Quadrature.tetraStroudNode`, `Quadrature.tetraStroudWeight`,
  `Quadrature.tetraStroudQuad`, `Quadrature.tetraIntegral`,
  `Quadrature.tetraStroudNode_mem_interior`, `Quadrature.tetraStroudWeight_pos`,
  `Quadrature.sum_tetraStroudWeight`, `Quadrature.card_tetraStroudIndex`,
  `Quadrature.card_image_tetraStroudNode`, `Quadrature.card_tetraStroudIndex_max`,
  `Quadrature.card_image_tetraStroudNode_max`,
  `Quadrature.tetraIntegral_mvPolynomial_eq_stroudQuad`,
  `Quadrature.tetraIntegral_mvPolynomial_eq_stroudQuad_max`.
* Reference triangular prism: `Quadrature.prismStroudNode`, `Quadrature.prismStroudWeight`,
  `Quadrature.prismStroudQuad`, `Quadrature.prismIntegral`,
  `Quadrature.prismStroudNode_mem_interior`, `Quadrature.prismStroudWeight_pos`,
  `Quadrature.sum_prismStroudWeight`, `Quadrature.card_prismStroudIndex`,
  `Quadrature.card_image_prismStroudNode`,
  `Quadrature.prismIntegral_mvPolynomial_eq_stroudQuad`,
  `Quadrature.prismIntegral_mvPolynomial_eq_stroudQuad_of_totalDegree_lt`,
  `Quadrature.prismIntegral_mvPolynomial_eq_stroudQuad_max`,
  `Quadrature.prismIntegral_mvPolynomial_eq_stroudQuad_max_aniso`,
  `Quadrature.prismIntegral_mvPolynomial_eq_stroudQuad_max_plus_two`.
* Low-order non-vacuity witnesses (`m = 1` and `m = 2`):
  `Quadrature.triangleStroudNode_one_eq`, `Quadrature.tetraStroudNode_one_eq`,
  `Quadrature.prismStroudNode_one_eq`, `Quadrature.triangleStroudQuad_one_linear`,
  `Quadrature.triangleIntegral_linear`, `Quadrature.triangleStroudQuad_two_mul`,
  `Quadrature.tetraStroudQuad_two_mul`, `Quadrature.prismStroudQuad_two_aniso`.

## References

* Ge Yan, Sharanjeet Kaur, Jeffery W. Banks, Jason E. Hicken, *Entropy-stable discontinuous
  Galerkin difference methods for hyperbolic conservation laws*, arXiv:2103.03826 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Polynomial

namespace Quadrature

/-! ### Private integration and multivariate polynomial helpers -/

private lemma neg_one_lt_natCast (k : ℕ) : (-1 : ℝ) < (k : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma vec2_zero (x y : ℝ) : ![x, y] 0 = x := rfl

private lemma vec2_one (x y : ℝ) : ![x, y] 1 = y := rfl

private lemma vec3_zero (x y z : ℝ) : ![x, y, z] 0 = x := rfl

private lemma vec3_one (x y z : ℝ) : ![x, y, z] 1 = y := rfl

private lemma vec3_two (x y z : ℝ) : ![x, y, z] 2 = z := rfl

private lemma integral_one_sub_pow_unit (k : ℕ) :
    ∫ s in (0 : ℝ)..1, (1 - s) ^ k = 1 / ((k : ℝ) + 1) := by
  have h := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ k) (1 : ℝ)
    (a := (0 : ℝ)) (b := 1)
  norm_num at h; rw [h, one_div]

private lemma integral_one_sub_pow_sub_unit (a b : ℕ) :
    ∫ s in (0 : ℝ)..1, ((1 - s) ^ a - (1 - s) ^ b) =
      1 / ((a : ℝ) + 1) - 1 / ((b : ℝ) + 1) := by
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) ^ a).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) ^ b).intervalIntegrable _ _),
    integral_one_sub_pow_unit a, integral_one_sub_pow_unit b]

private lemma integral_pow_zero_right (r : ℝ) (n : ℕ) :
    ∫ t in (0 : ℝ)..r, t ^ n = r ^ (n + 1) / ((n : ℝ) + 1) := by
  rw [integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]

private lemma integral_sum_mul_of_cont {ι : Type*} (s : Finset ι) (a b : ℝ) (c : ι → ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, ∑ i ∈ s, c i * f i x = ∑ i ∈ s, c i * ∫ x in a..b, f i x := by
  rw [intervalIntegral.integral_finsetSum fun i hi ↦
    ((hf i hi).const_mul (c i)).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _

private lemma integral_pow_mul_sub_pow (r : ℝ) (b c : ℕ) :
    ∫ y in (0 : ℝ)..r, y ^ b * (r - y) ^ c =
      r ^ (b + c + 1) * ∫ v in (0 : ℝ)..1, v ^ b * (1 - v) ^ c := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hcomp := intervalIntegral.integral_comp_mul_left
      (fun y : ℝ ↦ y ^ b * (r - y) ^ c) hr (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hfun : (fun v : ℝ ↦ (r * v) ^ b * (r - r * v) ^ c) =
        fun v ↦ r ^ (b + c) * (v ^ b * (1 - v) ^ c) := by
      ext v; rw [mul_pow, show r - r * v = r * (1 - v) by ring, mul_pow, pow_add]; ring
    rw [hfun, intervalIntegral.integral_const_mul] at hcomp
    have hmul := congrArg (r * ·) hcomp.symm
    rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul, ← mul_assoc, ← pow_succ'] at hmul
    exact hmul

private lemma natDegree_X_pow_mul_one_sub_X_pow_le (a b : ℕ) :
    (Polynomial.X ^ a * (1 - Polynomial.X : ℝ[X]) ^ b).natDegree ≤ a + b := by
  have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have h2 : ((1 - Polynomial.X : ℝ[X]) ^ b).natDegree ≤ b :=
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left b h1)
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (Polynomial.natDegree_X_pow_le a) h2)

private lemma eval_mvPoly_fin2 (P : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x P = ∑ d ∈ P.support, P.coeff d * (x 0 ^ d 0 * x 1 ^ d 1) := by
  rw [MvPolynomial.eval_eq']; exact Finset.sum_congr rfl fun d _ ↦ by rw [Fin.prod_univ_two]

private lemma eval_mvPoly_fin3 (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x P = ∑ d ∈ P.support, P.coeff d * (x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2) := by
  rw [MvPolynomial.eval_eq']; exact Finset.sum_congr rfl fun d _ ↦ by rw [Fin.prod_univ_three]

private lemma sum_weighted_finsetSum {ι κ : Type*} [Fintype ι] (s : Finset κ) (w : ι → ℝ)
    (c : κ → ℝ) (g : κ → ι → ℝ) :
    ∑ p : ι, w p * (∑ d ∈ s, c d * g d p) = ∑ d ∈ s, c d * (∑ p : ι, w p * g d p) := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_le_totalDegree_fin2 {P : MvPolynomial (Fin 2) ℝ} {d : Fin 2 →₀ ℕ}
    (hd : d ∈ P.support) : d 0 + d 1 ≤ P.totalDegree := by
  have hsum : d.sum (fun _ e ↦ e) = d 0 + d 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  rw [← hsum]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e) hd

private lemma sum_le_totalDegree_fin3 {P : MvPolynomial (Fin 3) ℝ} {d : Fin 3 →₀ ℕ}
    (hd : d ∈ P.support) : d 0 + d 1 + d 2 ≤ P.totalDegree := by
  have hsum : d.sum (fun _ e ↦ e) = d 0 + d 1 + d 2 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
  rw [← hsum]; exact Finset.le_sup (f := fun s : Fin 3 →₀ ℕ ↦ s.sum fun _ e ↦ e) hd

/-! ### Unit-Interval Jacobi Quadrature with Weight `(1 - s) ^ k` -/

/-- The `i`-th node of the `m`-point Gauss–Jacobi quadrature on `[0, 1]` with weight
`(1 - s) ^ k`, mapped from `Polynomial.jacobiZero k 0 m i` by `s = (1 + t) / 2`. -/
noncomputable def unitJacobiNode (k m : ℕ) (i : Fin m) : ℝ :=
  (1 + Polynomial.jacobiZero (k : ℝ) 0 m i) / 2

theorem unitJacobiNode_def (k m : ℕ) (i : Fin m) :
    unitJacobiNode k m i = (1 + Polynomial.jacobiZero (k : ℝ) 0 m i) / 2 := rfl

/-- The `i`-th weight of the `m`-point Gauss–Jacobi quadrature on `[0, 1]` with weight
`(1 - s) ^ k`, scaled from `Polynomial.gaussJacobiWeight k 0 m i` by `2 ^ (-(k + 1))`. -/
noncomputable def unitJacobiWeight (k m : ℕ) (i : Fin m) : ℝ :=
  Polynomial.gaussJacobiWeight (k : ℝ) 0 m i / 2 ^ (k + 1)

theorem unitJacobiWeight_def (k m : ℕ) (i : Fin m) :
    unitJacobiWeight k m i = Polynomial.gaussJacobiWeight (k : ℝ) 0 m i / 2 ^ (k + 1) := rfl

/-- The unit-interval Jacobi nodes `unitJacobiNode k m` are strictly increasing. -/
theorem strictMono_unitJacobiNode (k m : ℕ) : StrictMono (unitJacobiNode k m) := fun _ _ hij ↦ by
  have h := Polynomial.strictMono_jacobiZero (α := (k : ℝ)) (β := 0)
    (neg_one_lt_natCast k) (by norm_num) m hij
  rw [unitJacobiNode_def, unitJacobiNode_def]; linarith

/-- The unit-interval Jacobi nodes `unitJacobiNode k m` are pairwise distinct. -/
theorem injective_unitJacobiNode (k m : ℕ) : Function.Injective (unitJacobiNode k m) :=
  (strictMono_unitJacobiNode k m).injective

/-- Every unit-interval Jacobi node lies in the open unit interval `(0, 1)`. -/
theorem unitJacobiNode_mem_Ioo (k m : ℕ) (i : Fin m) :
    unitJacobiNode k m i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmem := Polynomial.jacobiZero_mem_Ioo (α := (k : ℝ)) (β := 0)
    (neg_one_lt_natCast k) (by norm_num) m i
  rw [unitJacobiNode_def]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Strict positivity of every unit-interval Jacobi node. -/
theorem unitJacobiNode_pos (k m : ℕ) (i : Fin m) : 0 < unitJacobiNode k m i :=
  (unitJacobiNode_mem_Ioo k m i).1

/-- Every unit-interval Jacobi node is strictly less than `1`. -/
theorem unitJacobiNode_lt_one (k m : ℕ) (i : Fin m) : unitJacobiNode k m i < 1 :=
  (unitJacobiNode_mem_Ioo k m i).2

/-- Strict positivity of every unit-interval Jacobi quadrature weight. -/
theorem unitJacobiWeight_pos (k m : ℕ) (i : Fin m) : 0 < unitJacobiWeight k m i :=
  div_pos (Polynomial.gaussJacobiWeight_pos (α := (k : ℝ)) (β := 0)
    (neg_one_lt_natCast k) (by norm_num) m i) (pow_pos two_pos _)

/-- **Unit-interval Gauss–Jacobi exactness**: for every `k m : ℕ` and every polynomial `p : ℝ[X]`
with `p.natDegree < 2 * m`, the `(1 - s) ^ k`-weighted integral of `p` on `[0, 1]` equals the
`m`-point unit-interval Jacobi quadrature sum. -/
theorem integral_one_sub_pow_mul_eq_sum_unitJacobi {k m : ℕ} {p : ℝ[X]} (hp : p.natDegree < 2 * m) :
    ∫ s in (0 : ℝ)..1, (1 - s) ^ k * p.eval s =
      ∑ i : Fin m, unitJacobiWeight k m i * p.eval (unitJacobiNode k m i) := by
  let L : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ)
  let q : ℝ[X] := p.comp L
  have hL_eval : ∀ t : ℝ, L.eval t = (1 + t) / 2 := fun t ↦ by
    simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hL_deg : L.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hq_deg : q.natDegree < 2 * m :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left p.natDegree hL_deg)).trans_lt
      (by simpa using hp)
  have hquad := Polynomial.integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight_of_natDegree_lt
    (α := (k : ℝ)) (β := 0) (neg_one_lt_natCast k) (by norm_num) hq_deg
  have hcomp := intervalIntegral.integral_comp_mul_add
    (fun s : ℝ ↦ (1 - s) ^ k * p.eval s) (c := (1 / 2 : ℝ)) (by norm_num) (1 / 2 : ℝ)
    (a := (-1 : ℝ)) (b := 1)
  norm_num at hcomp
  have hint_eq : ∫ t in (-1 : ℝ)..1, Polynomial.jacobiWeight (k : ℝ) 0 t * q.eval t =
      (2 : ℝ) ^ (k + 1) * ∫ s in (0 : ℝ)..1, (1 - s) ^ k * p.eval s := by
    have hfun : (fun t : ℝ ↦ Polynomial.jacobiWeight (k : ℝ) 0 t * q.eval t) =
        fun t ↦ (2 : ℝ) ^ k *
          ((1 - ((1 / 2 : ℝ) * t + 1 / 2)) ^ k * p.eval ((1 / 2 : ℝ) * t + 1 / 2)) := by
      ext t
      rw [Polynomial.jacobiWeight_def, Real.rpow_natCast, Real.rpow_zero, mul_one,
        Polynomial.eval_comp, hL_eval t]
      have harg : (1 + t) / 2 = (1 / 2 : ℝ) * t + 1 / 2 := by ring
      have hsub : (1 - t) ^ k = (2 : ℝ) ^ k * (1 - ((1 / 2 : ℝ) * t + 1 / 2)) ^ k := by
        rw [← mul_pow]; congr 1; ring
      rw [harg, hsub, mul_assoc]
    rw [hfun, intervalIntegral.integral_const_mul, hcomp, pow_succ, mul_assoc]
  rw [hint_eq] at hquad
  have hdiv : ∫ s in (0 : ℝ)..1, (1 - s) ^ k * p.eval s =
      (∑ i : Fin m, Polynomial.gaussJacobiWeight (k : ℝ) 0 m i *
        q.eval (Polynomial.jacobiZero (k : ℝ) 0 m i)) / (2 : ℝ) ^ (k + 1) :=
    eq_div_of_mul_eq (pow_ne_zero _ two_ne_zero) (by linarith)
  rw [hdiv, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_comp, hL_eval, ← unitJacobiNode_def, unitJacobiWeight_def,
    div_mul_eq_mul_div]

/-- The `m` unit-interval Jacobi weights for `(1 - s) ^ k` sum to `1 / (k + 1)` whenever `0 < m`. -/
theorem sum_unitJacobiWeight (k : ℕ) {m : ℕ} (hm : 0 < m) :
    ∑ i : Fin m, unitJacobiWeight k m i = 1 / ((k : ℝ) + 1) := by
  have hquad := integral_one_sub_pow_mul_eq_sum_unitJacobi (k := k) (p := (1 : ℝ[X]))
    (by simp; omega)
  simpa [integral_one_sub_pow_unit] using hquad.symm

/-- The unique `1`-point unit-interval Jacobi node for weight `(1 - s) ^ k` is `1 / (k + 2)`. -/
theorem unitJacobiNode_one (k : ℕ) : unitJacobiNode k 1 0 = 1 / ((k : ℝ) + 2) := by
  have hz : Polynomial.jacobiZero (k : ℝ) 0 1 0 = -(k : ℝ) / ((k : ℝ) + 2) := by
    have h := Polynomial.jacobiLargestZero_one (α := (k : ℝ)) (β := 0)
      (neg_one_lt_natCast k) (by norm_num)
    simp only [Polynomial.jacobiLargestZero_def, Nat.zero_lt_one, ↓reduceDIte, zero_sub,
      add_zero] at h
    simpa using h
  rw [unitJacobiNode_def, hz]; field_simp [(by positivity : (k : ℝ) + 2 ≠ 0)]; ring

/-- The unique `1`-point unit-interval Jacobi weight for weight `(1 - s) ^ k` is `1 / (k + 1)`. -/
theorem unitJacobiWeight_one (k : ℕ) : unitJacobiWeight k 1 0 = 1 / ((k : ℝ) + 1) := by
  simpa [Fin.sum_univ_one] using sum_unitJacobiWeight k Nat.zero_lt_one

/-! ### Stroud Conical-Product Quadrature on the Reference Triangle -/

/-- The `p`-th Stroud conical-product node on the reference triangle
`{(x, y) | 0 ≤ x, 0 ≤ y, x + y ≤ 1}` via the Duffy map `(u, v) ↦ (u, (1 - u) v)`. -/
noncomputable def triangleStroudNode (m : ℕ) (p : Fin m × Fin m) : Fin 2 → ℝ :=
  ![unitJacobiNode 1 m p.1, (1 - unitJacobiNode 1 m p.1) * unitJacobiNode 0 m p.2]

theorem triangleStroudNode_def (m : ℕ) (p : Fin m × Fin m) :
    triangleStroudNode m p =
      ![unitJacobiNode 1 m p.1, (1 - unitJacobiNode 1 m p.1) * unitJacobiNode 0 m p.2] := rfl

@[simp, grind =] theorem triangleStroudNode_zero (m : ℕ) (p : Fin m × Fin m) :
    triangleStroudNode m p 0 = unitJacobiNode 1 m p.1 := rfl

@[simp, grind =] theorem triangleStroudNode_one (m : ℕ) (p : Fin m × Fin m) :
    triangleStroudNode m p 1 = (1 - unitJacobiNode 1 m p.1) * unitJacobiNode 0 m p.2 := rfl

/-- The `p`-th Stroud conical-product quadrature weight on the reference triangle. -/
noncomputable def triangleStroudWeight (m : ℕ) (p : Fin m × Fin m) : ℝ :=
  unitJacobiWeight 1 m p.1 * unitJacobiWeight 0 m p.2

theorem triangleStroudWeight_def (m : ℕ) (p : Fin m × Fin m) :
    triangleStroudWeight m p = unitJacobiWeight 1 m p.1 * unitJacobiWeight 0 m p.2 := rfl

/-- The `m ^ 2`-point Stroud conical-product quadrature functional on the reference triangle. -/
noncomputable def triangleStroudQuad (m : ℕ) (f : (Fin 2 → ℝ) → ℝ) : ℝ :=
  ∑ p : Fin m × Fin m, triangleStroudWeight m p * f (triangleStroudNode m p)

theorem triangleStroudQuad_def (m : ℕ) (f : (Fin 2 → ℝ) → ℝ) :
    triangleStroudQuad m f =
      ∑ p : Fin m × Fin m, triangleStroudWeight m p * f (triangleStroudNode m p) := rfl

/-- Exact iterated integral over the unit reference triangle. -/
noncomputable def triangleIntegral (f : (Fin 2 → ℝ) → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), f ![x, y]

theorem triangleIntegral_def (f : (Fin 2 → ℝ) → ℝ) :
    triangleIntegral f = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), f ![x, y] := rfl

/-- Every Stroud node on the reference triangle lies strictly in its open interior
`0 < x`, `0 < y`, `x + y < 1`. -/
theorem triangleStroudNode_mem_interior (m : ℕ) (p : Fin m × Fin m) :
    0 < triangleStroudNode m p 0 ∧ 0 < triangleStroudNode m p 1 ∧
      triangleStroudNode m p 0 + triangleStroudNode m p 1 < 1 := by
  have hu := unitJacobiNode_mem_Ioo 1 m p.1
  have hv := unitJacobiNode_mem_Ioo 0 m p.2
  have h1u : 0 < 1 - unitJacobiNode 1 m p.1 := sub_pos.mpr hu.2
  have hprod : 0 < (1 - unitJacobiNode 1 m p.1) * (1 - unitJacobiNode 0 m p.2) :=
    mul_pos h1u (sub_pos.mpr hv.2)
  refine ⟨hu.1, mul_pos h1u hv.1, ?_⟩
  simp only [triangleStroudNode_zero, triangleStroudNode_one]; linarith

/-- The Stroud triangle quadrature nodes are pairwise distinct. -/
theorem triangleStroudNode_injective (m : ℕ) : Function.Injective (triangleStroudNode m) := by
  intro p q hpq
  have hp1 : p.1 = q.1 := injective_unitJacobiNode 1 m (congrFun hpq 0)
  have h1 : (1 - unitJacobiNode 1 m p.1) * unitJacobiNode 0 m p.2 =
      (1 - unitJacobiNode 1 m q.1) * unitJacobiNode 0 m q.2 := congrFun hpq 1
  rw [hp1] at h1
  have hne : 1 - unitJacobiNode 1 m q.1 ≠ 0 := (sub_pos.mpr (unitJacobiNode_lt_one 1 m q.1)).ne'
  exact Prod.ext hp1 (injective_unitJacobiNode 0 m (mul_left_cancel₀ hne h1))

/-- Strict positivity of every Stroud quadrature weight on the reference triangle. -/
theorem triangleStroudWeight_pos (m : ℕ) (p : Fin m × Fin m) : 0 < triangleStroudWeight m p :=
  mul_pos (unitJacobiWeight_pos 1 m p.1) (unitJacobiWeight_pos 0 m p.2)

/-- The Stroud triangle quadrature weights sum to the exact area `1 / 2` whenever `0 < m`. -/
theorem sum_triangleStroudWeight {m : ℕ} (hm : 0 < m) :
    ∑ p : Fin m × Fin m, triangleStroudWeight m p = 1 / 2 := by
  simp only [triangleStroudWeight_def]
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum,
    sum_unitJacobiWeight 1 hm, sum_unitJacobiWeight 0 hm]
  norm_num

/-- Cardinality of the Stroud triangle quadrature index set `Fin m × Fin m`. -/
theorem card_triangleStroudIndex (m : ℕ) : Fintype.card (Fin m × Fin m) = m ^ 2 := by simp [sq]

/-- The `m`-point-per-axis Stroud triangle rule has `m ^ 2` distinct nodes. -/
theorem card_image_triangleStroudNode (m : ℕ) :
    (Finset.univ.image (triangleStroudNode m)).card = m ^ 2 := by
  rw [Finset.card_image_of_injective _ (triangleStroudNode_injective m), Finset.card_univ,
    card_triangleStroudIndex]

@[simp] theorem triangleStroudQuad_zero (m : ℕ) : triangleStroudQuad m (fun _ ↦ 0) = 0 := by
  simp [triangleStroudQuad_def]

/-- Additivity of `triangleStroudQuad`. -/
theorem triangleStroudQuad_add (m : ℕ) (f g : (Fin 2 → ℝ) → ℝ) :
    triangleStroudQuad m (fun x ↦ f x + g x) =
      triangleStroudQuad m f + triangleStroudQuad m g := by
  simp only [triangleStroudQuad_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `triangleStroudQuad`. -/
theorem triangleStroudQuad_smul (m : ℕ) (c : ℝ) (f : (Fin 2 → ℝ) → ℝ) :
    triangleStroudQuad m (fun x ↦ c * f x) = c * triangleStroudQuad m f := by
  simp only [triangleStroudQuad_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Constant integration by `triangleStroudQuad` for `0 < m`. -/
theorem triangleStroudQuad_const {m : ℕ} (hm : 0 < m) (c : ℝ) :
    triangleStroudQuad m (fun _ ↦ c) = c / 2 := by
  rw [triangleStroudQuad_def, ← Finset.sum_mul, sum_triangleStroudWeight hm]; ring

/-- Nonnegativity of `triangleStroudQuad` on nonnegative functions on the triangle interior. -/
theorem triangleStroudQuad_nonneg (m : ℕ) {f : (Fin 2 → ℝ) → ℝ}
    (hf : ∀ x : Fin 2 → ℝ, 0 < x 0 → 0 < x 1 → x 0 + x 1 < 1 → 0 ≤ f x) :
    0 ≤ triangleStroudQuad m f :=
  Finset.sum_nonneg fun p _ ↦ by
    obtain ⟨h0, h1, hsum⟩ := triangleStroudNode_mem_interior m p
    exact mul_nonneg (triangleStroudWeight_pos m p).le (hf _ h0 h1 hsum)

/-- Exactness of `triangleStroudQuad m` on every monomial `x 0 ^ a * x 1 ^ b` with
`a + b < 2 * m`. -/
theorem triangleIntegral_monomial_eq_stroudQuad {m a b : ℕ} (hab : a + b < 2 * m) :
    triangleIntegral (fun x ↦ x 0 ^ a * x 1 ^ b) =
      triangleStroudQuad m (fun x ↦ x 0 ^ a * x 1 ^ b) := by
  have hLHS : triangleIntegral (fun x ↦ x 0 ^ a * x 1 ^ b) =
      (∫ u in (0 : ℝ)..1, (1 - u) ^ 1 * (u ^ a * (1 - u) ^ b)) * (1 / ((b : ℝ) + 1)) := by
    rw [triangleIntegral_def]
    have hinner : ∀ x : ℝ, ∫ y in (0 : ℝ)..(1 - x), x ^ a * y ^ b =
        (1 - x) ^ 1 * (x ^ a * (1 - x) ^ b) * (1 / ((b : ℝ) + 1)) := fun x ↦ by
      rw [intervalIntegral.integral_const_mul, integral_pow_zero_right, pow_one, pow_succ']; ring
    simp_rw [vec2_zero, vec2_one, hinner, intervalIntegral.integral_mul_const]
  have hRHS : triangleStroudQuad m (fun x ↦ x 0 ^ a * x 1 ^ b) =
      (∑ i : Fin m, unitJacobiWeight 1 m i *
        (unitJacobiNode 1 m i ^ a * (1 - unitJacobiNode 1 m i) ^ b)) *
      (∑ j : Fin m, unitJacobiWeight 0 m j * unitJacobiNode 0 m j ^ b) := by
    rw [triangleStroudQuad_def, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [triangleStroudWeight_def, triangleStroudNode_zero, triangleStroudNode_one, mul_pow]
    ring
  have h1 := integral_one_sub_pow_mul_eq_sum_unitJacobi (k := 1) (m := m)
    (p := Polynomial.X ^ a * (1 - Polynomial.X : ℝ[X]) ^ b)
    ((natDegree_X_pow_mul_one_sub_X_pow_le a b).trans_lt hab)
  have h2 := integral_one_sub_pow_mul_eq_sum_unitJacobi (k := 0) (m := m)
    (p := (Polynomial.X ^ b : ℝ[X])) ((Polynomial.natDegree_X_pow_le b).trans_lt (by omega))
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, pow_zero, one_mul] at h1 h2
  have hb_int : ∫ s in (0 : ℝ)..1, s ^ b = 1 / ((b : ℝ) + 1) := by rw [integral_pow]; simp
  rw [hLHS, hRHS, ← h1, ← h2, hb_int]

/-- **Stroud triangle polynomial exactness**: for every `m : ℕ` and every bivariate polynomial
`P : MvPolynomial (Fin 2) ℝ` with `P.totalDegree < 2 * m`, `triangleStroudQuad m` integrates `P`
exactly over the reference triangle. -/
theorem triangleIntegral_mvPolynomial_eq_stroudQuad {m : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree < 2 * m) :
    triangleIntegral (fun x ↦ MvPolynomial.eval x P) =
      triangleStroudQuad m (fun x ↦ MvPolynomial.eval x P) := by
  have hLHS : triangleIntegral (fun x ↦ MvPolynomial.eval x P) =
      ∑ d ∈ P.support, P.coeff d * triangleIntegral (fun x ↦ x 0 ^ d 0 * x 1 ^ d 1) := by
    rw [triangleIntegral_def]
    have hinner : ∀ x : ℝ, ∫ y in (0 : ℝ)..(1 - x), MvPolynomial.eval ![x, y] P =
        ∑ d ∈ P.support, P.coeff d * ∫ y in (0 : ℝ)..(1 - x), x ^ d 0 * y ^ d 1 := fun x ↦ by
      simp_rw [eval_mvPoly_fin2, vec2_zero, vec2_one]
      exact integral_sum_mul_of_cont P.support 0 (1 - x) P.coeff
        (fun d y ↦ x ^ d 0 * y ^ d 1) (fun _ _ ↦ by fun_prop)
    simp_rw [hinner]
    rw [integral_sum_mul_of_cont P.support 0 1 P.coeff
      (fun d x ↦ ∫ y in (0 : ℝ)..(1 - x), x ^ d 0 * y ^ d 1) (fun d _ ↦ by
        simp_rw [intervalIntegral.integral_const_mul, integral_pow_zero_right]; fun_prop)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [triangleIntegral_def]; simp_rw [vec2_zero, vec2_one]
  have hRHS : triangleStroudQuad m (fun x ↦ MvPolynomial.eval x P) =
      ∑ d ∈ P.support, P.coeff d * triangleStroudQuad m (fun x ↦ x 0 ^ d 0 * x 1 ^ d 1) := by
    simp only [triangleStroudQuad_def, eval_mvPoly_fin2]
    exact sum_weighted_finsetSum P.support (triangleStroudWeight m) P.coeff
      (fun d p ↦ triangleStroudNode m p 0 ^ d 0 * triangleStroudNode m p 1 ^ d 1)
  rw [hLHS, hRHS]
  exact Finset.sum_congr rfl fun d hd ↦ by
    rw [triangleIntegral_monomial_eq_stroudQuad ((sum_le_totalDegree_fin2 hd).trans_lt hP)]

/-! ### Stroud Conical-Product Quadrature on the Reference Tetrahedron -/

/-- The `p`-th Stroud conical-product node on the reference tetrahedron
`{(x, y, z) | 0 ≤ x, 0 ≤ y, 0 ≤ z, x + y + z ≤ 1}` via
`(u, v, w) ↦ (u, (1 - u) v, (1 - u) (1 - v) w)`. -/
noncomputable def tetraStroudNode (m : ℕ) (p : Fin m × Fin m × Fin m) : Fin 3 → ℝ :=
  ![unitJacobiNode 2 m p.1,
    (1 - unitJacobiNode 2 m p.1) * unitJacobiNode 1 m p.2.1,
    (1 - unitJacobiNode 2 m p.1) * (1 - unitJacobiNode 1 m p.2.1) * unitJacobiNode 0 m p.2.2]

theorem tetraStroudNode_def (m : ℕ) (p : Fin m × Fin m × Fin m) :
    tetraStroudNode m p =
      ![unitJacobiNode 2 m p.1,
        (1 - unitJacobiNode 2 m p.1) * unitJacobiNode 1 m p.2.1,
        (1 - unitJacobiNode 2 m p.1) * (1 - unitJacobiNode 1 m p.2.1) *
          unitJacobiNode 0 m p.2.2] := rfl

@[simp, grind =] theorem tetraStroudNode_zero (m : ℕ) (p : Fin m × Fin m × Fin m) :
    tetraStroudNode m p 0 = unitJacobiNode 2 m p.1 := rfl

@[simp, grind =] theorem tetraStroudNode_one (m : ℕ) (p : Fin m × Fin m × Fin m) :
    tetraStroudNode m p 1 = (1 - unitJacobiNode 2 m p.1) * unitJacobiNode 1 m p.2.1 := rfl

@[simp, grind =] theorem tetraStroudNode_two (m : ℕ) (p : Fin m × Fin m × Fin m) :
    tetraStroudNode m p 2 =
      (1 - unitJacobiNode 2 m p.1) * (1 - unitJacobiNode 1 m p.2.1) *
        unitJacobiNode 0 m p.2.2 := rfl

/-- The `p`-th Stroud conical-product quadrature weight on the reference tetrahedron. -/
noncomputable def tetraStroudWeight (m : ℕ) (p : Fin m × Fin m × Fin m) : ℝ :=
  unitJacobiWeight 2 m p.1 * unitJacobiWeight 1 m p.2.1 * unitJacobiWeight 0 m p.2.2

theorem tetraStroudWeight_def (m : ℕ) (p : Fin m × Fin m × Fin m) :
    tetraStroudWeight m p =
      unitJacobiWeight 2 m p.1 * unitJacobiWeight 1 m p.2.1 * unitJacobiWeight 0 m p.2.2 := rfl

/-- The `m ^ 3`-point Stroud conical-product quadrature functional on the reference tetrahedron. -/
noncomputable def tetraStroudQuad (m : ℕ) (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∑ p : Fin m × Fin m × Fin m, tetraStroudWeight m p * f (tetraStroudNode m p)

theorem tetraStroudQuad_def (m : ℕ) (f : (Fin 3 → ℝ) → ℝ) :
    tetraStroudQuad m f =
      ∑ p : Fin m × Fin m × Fin m, tetraStroudWeight m p * f (tetraStroudNode m p) := rfl

/-- Exact iterated integral over the unit reference tetrahedron. -/
noncomputable def tetraIntegral (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(1 - x - y), f ![x, y, z]

theorem tetraIntegral_def (f : (Fin 3 → ℝ) → ℝ) :
    tetraIntegral f =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(1 - x - y), f ![x, y, z] := rfl

/-- Every Stroud node on the reference tetrahedron lies strictly in its open interior
`0 < x`, `0 < y`, `0 < z`, `x + y + z < 1`. -/
theorem tetraStroudNode_mem_interior (m : ℕ) (p : Fin m × Fin m × Fin m) :
    0 < tetraStroudNode m p 0 ∧ 0 < tetraStroudNode m p 1 ∧ 0 < tetraStroudNode m p 2 ∧
      tetraStroudNode m p 0 + tetraStroudNode m p 1 + tetraStroudNode m p 2 < 1 := by
  have hu := unitJacobiNode_mem_Ioo 2 m p.1
  have hv := unitJacobiNode_mem_Ioo 1 m p.2.1
  have hw := unitJacobiNode_mem_Ioo 0 m p.2.2
  have h1u : 0 < 1 - unitJacobiNode 2 m p.1 := sub_pos.mpr hu.2
  have h1v : 0 < 1 - unitJacobiNode 1 m p.2.1 := sub_pos.mpr hv.2
  have hprod : 0 < (1 - unitJacobiNode 2 m p.1) * (1 - unitJacobiNode 1 m p.2.1) *
      (1 - unitJacobiNode 0 m p.2.2) :=
    mul_pos (mul_pos h1u h1v) (sub_pos.mpr hw.2)
  refine ⟨hu.1, mul_pos h1u hv.1, mul_pos (mul_pos h1u h1v) hw.1, ?_⟩
  simp only [tetraStroudNode_zero, tetraStroudNode_one, tetraStroudNode_two]; linarith

/-- The Stroud tetrahedron quadrature nodes are pairwise distinct. -/
theorem tetraStroudNode_injective (m : ℕ) : Function.Injective (tetraStroudNode m) := by
  intro p q hpq
  have hp1 : p.1 = q.1 := injective_unitJacobiNode 2 m (congrFun hpq 0)
  have h1 : (1 - unitJacobiNode 2 m p.1) * unitJacobiNode 1 m p.2.1 =
      (1 - unitJacobiNode 2 m q.1) * unitJacobiNode 1 m q.2.1 := congrFun hpq 1
  rw [hp1] at h1
  have hne1 : 1 - unitJacobiNode 2 m q.1 ≠ 0 := (sub_pos.mpr (unitJacobiNode_lt_one 2 m q.1)).ne'
  have hp21 : p.2.1 = q.2.1 := injective_unitJacobiNode 1 m (mul_left_cancel₀ hne1 h1)
  have h2 : (1 - unitJacobiNode 2 m p.1) * (1 - unitJacobiNode 1 m p.2.1) *
        unitJacobiNode 0 m p.2.2 =
      (1 - unitJacobiNode 2 m q.1) * (1 - unitJacobiNode 1 m q.2.1) *
        unitJacobiNode 0 m q.2.2 := congrFun hpq 2
  rw [hp1, hp21] at h2
  have hne2 : (1 - unitJacobiNode 2 m q.1) * (1 - unitJacobiNode 1 m q.2.1) ≠ 0 :=
    mul_ne_zero hne1 (sub_pos.mpr (unitJacobiNode_lt_one 1 m q.2.1)).ne'
  exact Prod.ext hp1 (Prod.ext hp21 (injective_unitJacobiNode 0 m (mul_left_cancel₀ hne2 h2)))

/-- Strict positivity of every Stroud quadrature weight on the reference tetrahedron. -/
theorem tetraStroudWeight_pos (m : ℕ) (p : Fin m × Fin m × Fin m) : 0 < tetraStroudWeight m p :=
  mul_pos (mul_pos (unitJacobiWeight_pos 2 m p.1) (unitJacobiWeight_pos 1 m p.2.1))
    (unitJacobiWeight_pos 0 m p.2.2)

/-- The Stroud tetrahedron quadrature weights sum to the exact volume `1 / 6` whenever `0 < m`. -/
theorem sum_tetraStroudWeight {m : ℕ} (hm : 0 < m) :
    ∑ p : Fin m × Fin m × Fin m, tetraStroudWeight m p = 1 / 6 := by
  simp only [tetraStroudWeight_def]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.sum_mul,
    sum_unitJacobiWeight 2 hm, sum_unitJacobiWeight 1 hm, sum_unitJacobiWeight 0 hm]
  norm_num

/-- Cardinality of the Stroud tetrahedron quadrature index set `Fin m × Fin m × Fin m`. -/
theorem card_tetraStroudIndex (m : ℕ) : Fintype.card (Fin m × Fin m × Fin m) = m ^ 3 := by
  simp [pow_succ, mul_assoc]

/-- The `m`-point-per-axis Stroud tetrahedron rule has `m ^ 3` distinct nodes. -/
theorem card_image_tetraStroudNode (m : ℕ) :
    (Finset.univ.image (tetraStroudNode m)).card = m ^ 3 := by
  rw [Finset.card_image_of_injective _ (tetraStroudNode_injective m), Finset.card_univ,
    card_tetraStroudIndex]

/-- Cardinality of the `max 2 (N + 1)`-per-axis Stroud tetrahedron index set. -/
theorem card_tetraStroudIndex_max (N : ℕ) :
    Fintype.card (Fin (max 2 (N + 1)) × Fin (max 2 (N + 1)) × Fin (max 2 (N + 1))) =
      max 8 ((N + 1) ^ 3) := by
  rw [card_tetraStroudIndex]
  rcases le_total 2 (N + 1) with h | h
  · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_left h 3)]
  · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_left h 3)]

/-- The `max 2 (N + 1)`-per-axis Stroud tetrahedron rule has `max 8 ((N + 1) ^ 3)` distinct
nodes. -/
theorem card_image_tetraStroudNode_max (N : ℕ) :
    (Finset.univ.image (tetraStroudNode (max 2 (N + 1)))).card = max 8 ((N + 1) ^ 3) := by
  rw [Finset.card_image_of_injective _ (tetraStroudNode_injective _), Finset.card_univ,
    card_tetraStroudIndex_max]

@[simp] theorem tetraStroudQuad_zero (m : ℕ) : tetraStroudQuad m (fun _ ↦ 0) = 0 := by
  simp [tetraStroudQuad_def]

/-- Additivity of `tetraStroudQuad`. -/
theorem tetraStroudQuad_add (m : ℕ) (f g : (Fin 3 → ℝ) → ℝ) :
    tetraStroudQuad m (fun x ↦ f x + g x) = tetraStroudQuad m f + tetraStroudQuad m g := by
  simp only [tetraStroudQuad_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `tetraStroudQuad`. -/
theorem tetraStroudQuad_smul (m : ℕ) (c : ℝ) (f : (Fin 3 → ℝ) → ℝ) :
    tetraStroudQuad m (fun x ↦ c * f x) = c * tetraStroudQuad m f := by
  simp only [tetraStroudQuad_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Constant integration by `tetraStroudQuad` for `0 < m`. -/
theorem tetraStroudQuad_const {m : ℕ} (hm : 0 < m) (c : ℝ) :
    tetraStroudQuad m (fun _ ↦ c) = c / 6 := by
  rw [tetraStroudQuad_def, ← Finset.sum_mul, sum_tetraStroudWeight hm]; ring

/-- Nonnegativity of `tetraStroudQuad` on nonnegative functions on the tetrahedron interior. -/
theorem tetraStroudQuad_nonneg (m : ℕ) {f : (Fin 3 → ℝ) → ℝ}
    (hf : ∀ x : Fin 3 → ℝ, 0 < x 0 → 0 < x 1 → 0 < x 2 → x 0 + x 1 + x 2 < 1 → 0 ≤ f x) :
    0 ≤ tetraStroudQuad m f :=
  Finset.sum_nonneg fun p _ ↦ by
    obtain ⟨h0, h1, h2, hsum⟩ := tetraStroudNode_mem_interior m p
    exact mul_nonneg (tetraStroudWeight_pos m p).le (hf _ h0 h1 h2 hsum)

/-- Exactness of `tetraStroudQuad m` on every monomial `x 0 ^ a * x 1 ^ b * x 2 ^ c` with
`a + b + c < 2 * m`. -/
theorem tetraIntegral_monomial_eq_stroudQuad {m a b c : ℕ} (habc : a + b + c < 2 * m) :
    tetraIntegral (fun x ↦ x 0 ^ a * x 1 ^ b * x 2 ^ c) =
      tetraStroudQuad m (fun x ↦ x 0 ^ a * x 1 ^ b * x 2 ^ c) := by
  have hLHS : tetraIntegral (fun x ↦ x 0 ^ a * x 1 ^ b * x 2 ^ c) =
      (∫ u in (0 : ℝ)..1, (1 - u) ^ 2 * (u ^ a * (1 - u) ^ (b + c))) *
      (∫ v in (0 : ℝ)..1, (1 - v) ^ 1 * (v ^ b * (1 - v) ^ c)) *
      (1 / ((c : ℝ) + 1)) := by
    rw [tetraIntegral_def]
    have hz : ∀ x y : ℝ, ∫ z in (0 : ℝ)..(1 - x - y), x ^ a * y ^ b * z ^ c =
        (x ^ a / ((c : ℝ) + 1)) * (y ^ b * ((1 - x) - y) ^ (c + 1)) := fun x y ↦ by
      rw [intervalIntegral.integral_const_mul, integral_pow_zero_right]; ring
    have hy : ∀ x : ℝ, ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(1 - x - y),
        x ^ a * y ^ b * z ^ c =
        ((1 - x) ^ 2 * (x ^ a * (1 - x) ^ (b + c))) *
          ((∫ v in (0 : ℝ)..1, (1 - v) ^ 1 * (v ^ b * (1 - v) ^ c)) *
            (1 / ((c : ℝ) + 1))) := fun x ↦ by
      simp_rw [hz, intervalIntegral.integral_const_mul, integral_pow_mul_sub_pow (1 - x) b (c + 1)]
      have hV : (fun v : ℝ ↦ v ^ b * (1 - v) ^ (c + 1)) =
          fun v ↦ (1 - v) ^ 1 * (v ^ b * (1 - v) ^ c) := by ext v; rw [pow_one, pow_succ']; ring
      have hpow : (1 - x) ^ (b + (c + 1) + 1) = (1 - x) ^ 2 * (1 - x) ^ (b + c) := by
        rw [← pow_add]; congr 1; omega
      rw [hV, hpow]; ring
    simp_rw [vec3_zero, vec3_one, vec3_two, hy, intervalIntegral.integral_mul_const]; ring
  have hRHS : tetraStroudQuad m (fun x ↦ x 0 ^ a * x 1 ^ b * x 2 ^ c) =
      (∑ i : Fin m, unitJacobiWeight 2 m i *
        (unitJacobiNode 2 m i ^ a * (1 - unitJacobiNode 2 m i) ^ (b + c))) *
      (∑ j : Fin m, unitJacobiWeight 1 m j *
        (unitJacobiNode 1 m j ^ b * (1 - unitJacobiNode 1 m j) ^ c)) *
      (∑ l : Fin m, unitJacobiWeight 0 m l * unitJacobiNode 0 m l ^ c) := by
    rw [tetraStroudQuad_def, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [tetraStroudWeight_def, tetraStroudNode_zero, tetraStroudNode_one,
      tetraStroudNode_two, mul_pow, pow_add]; ring
  have h1 := integral_one_sub_pow_mul_eq_sum_unitJacobi (k := 2) (m := m)
    (p := Polynomial.X ^ a * (1 - Polynomial.X : ℝ[X]) ^ (b + c))
    ((natDegree_X_pow_mul_one_sub_X_pow_le a (b + c)).trans_lt (by omega))
  have h2 := integral_one_sub_pow_mul_eq_sum_unitJacobi (k := 1) (m := m)
    (p := Polynomial.X ^ b * (1 - Polynomial.X : ℝ[X]) ^ c)
    ((natDegree_X_pow_mul_one_sub_X_pow_le b c).trans_lt (by omega))
  have h3 := integral_one_sub_pow_mul_eq_sum_unitJacobi (k := 0) (m := m)
    (p := (Polynomial.X ^ c : ℝ[X])) ((Polynomial.natDegree_X_pow_le c).trans_lt (by omega))
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, pow_zero, one_mul] at h1 h2 h3
  have hc_int : ∫ s in (0 : ℝ)..1, s ^ c = 1 / ((c : ℝ) + 1) := by rw [integral_pow]; simp
  rw [hLHS, hRHS, ← h1, ← h2, ← h3, hc_int]

/-- **Stroud tetrahedron polynomial exactness**: for every `m : ℕ` and every trivariate polynomial
`P : MvPolynomial (Fin 3) ℝ` with `P.totalDegree < 2 * m`, `tetraStroudQuad m` integrates `P`
exactly over the reference tetrahedron. -/
theorem tetraIntegral_mvPolynomial_eq_stroudQuad {m : ℕ} {P : MvPolynomial (Fin 3) ℝ}
    (hP : P.totalDegree < 2 * m) :
    tetraIntegral (fun x ↦ MvPolynomial.eval x P) =
      tetraStroudQuad m (fun x ↦ MvPolynomial.eval x P) := by
  have hLHS : tetraIntegral (fun x ↦ MvPolynomial.eval x P) =
      ∑ d ∈ P.support, P.coeff d *
        tetraIntegral (fun x ↦ x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2) := by
    rw [tetraIntegral_def]
    have hz : ∀ x y : ℝ, ∫ z in (0 : ℝ)..(1 - x - y), MvPolynomial.eval ![x, y, z] P =
        ∑ d ∈ P.support, P.coeff d *
          ∫ z in (0 : ℝ)..(1 - x - y), x ^ d 0 * y ^ d 1 * z ^ d 2 := fun x y ↦ by
      simp_rw [eval_mvPoly_fin3, vec3_zero, vec3_one, vec3_two]
      exact integral_sum_mul_of_cont P.support 0 (1 - x - y) P.coeff
        (fun d z ↦ x ^ d 0 * y ^ d 1 * z ^ d 2) (fun _ _ ↦ by fun_prop)
    have hy : ∀ x : ℝ, ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(1 - x - y),
        MvPolynomial.eval ![x, y, z] P =
        ∑ d ∈ P.support, P.coeff d * ∫ y in (0 : ℝ)..(1 - x),
          ∫ z in (0 : ℝ)..(1 - x - y), x ^ d 0 * y ^ d 1 * z ^ d 2 := fun x ↦ by
      simp_rw [hz]
      exact integral_sum_mul_of_cont P.support 0 (1 - x) P.coeff
        (fun d y ↦ ∫ z in (0 : ℝ)..(1 - x - y), x ^ d 0 * y ^ d 1 * z ^ d 2) (fun d _ ↦ by
          simp_rw [intervalIntegral.integral_const_mul, integral_pow_zero_right]; fun_prop)
    simp_rw [hy]
    rw [integral_sum_mul_of_cont P.support 0 1 P.coeff
      (fun d x ↦ ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(1 - x - y), x ^ d 0 * y ^ d 1 * z ^ d 2)
      (fun d _ ↦ by
        have hzin : ∀ x y : ℝ, ∫ z in (0 : ℝ)..(1 - x - y), x ^ d 0 * y ^ d 1 * z ^ d 2 =
            (x ^ d 0 / ((d 2 : ℝ) + 1)) * (y ^ d 1 * ((1 - x) - y) ^ (d 2 + 1)) := fun x y ↦ by
          rw [intervalIntegral.integral_const_mul, integral_pow_zero_right]; ring
        simp_rw [hzin, intervalIntegral.integral_const_mul,
          integral_pow_mul_sub_pow (1 - _) (d 1) (d 2 + 1)]
        fun_prop)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [tetraIntegral_def]; simp_rw [vec3_zero, vec3_one, vec3_two]
  have hRHS : tetraStroudQuad m (fun x ↦ MvPolynomial.eval x P) =
      ∑ d ∈ P.support, P.coeff d *
        tetraStroudQuad m (fun x ↦ x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2) := by
    simp only [tetraStroudQuad_def, eval_mvPoly_fin3]
    exact sum_weighted_finsetSum P.support (tetraStroudWeight m) P.coeff
      (fun d p ↦ tetraStroudNode m p 0 ^ d 0 * tetraStroudNode m p 1 ^ d 1 *
        tetraStroudNode m p 2 ^ d 2)
  rw [hLHS, hRHS]
  exact Finset.sum_congr rfl fun d hd ↦ by
    rw [tetraIntegral_monomial_eq_stroudQuad ((sum_le_totalDegree_fin3 hd).trans_lt hP)]

/-- Order-`N` corollary: with `m = max 2 (N + 1)` nodes per axis (`max 8 ((N + 1) ^ 3)` total
nodes), `tetraStroudQuad` is exact on all trivariate polynomials of total degree `≤ 2 * N + 1`. -/
theorem tetraIntegral_mvPolynomial_eq_stroudQuad_max {N : ℕ} {P : MvPolynomial (Fin 3) ℝ}
    (hP : P.totalDegree ≤ 2 * N + 1) :
    tetraIntegral (fun x ↦ MvPolynomial.eval x P) =
      tetraStroudQuad (max 2 (N + 1)) (fun x ↦ MvPolynomial.eval x P) :=
  tetraIntegral_mvPolynomial_eq_stroudQuad (by omega)

/-! ### Tensor-Product Stroud Quadrature on the Reference Triangular Prism -/

/-- The `p`-th tensor-product Stroud node on the reference triangular prism `T̂ × [0, 1]`,
combining a reference-triangle Stroud node `(ζ₁, ζ₂)` with a `[0, 1]` Gauss–Legendre node `τ`. -/
noncomputable def prismStroudNode (ms mt : ℕ) (p : (Fin ms × Fin ms) × Fin mt) : Fin 3 → ℝ :=
  ![triangleStroudNode ms p.1 0, triangleStroudNode ms p.1 1, unitJacobiNode 0 mt p.2]

theorem prismStroudNode_def (ms mt : ℕ) (p : (Fin ms × Fin ms) × Fin mt) :
    prismStroudNode ms mt p =
      ![triangleStroudNode ms p.1 0, triangleStroudNode ms p.1 1, unitJacobiNode 0 mt p.2] := rfl

@[simp, grind =] theorem prismStroudNode_zero (ms mt : ℕ) (p : (Fin ms × Fin ms) × Fin mt) :
    prismStroudNode ms mt p 0 = triangleStroudNode ms p.1 0 := rfl

@[simp, grind =] theorem prismStroudNode_one (ms mt : ℕ) (p : (Fin ms × Fin ms) × Fin mt) :
    prismStroudNode ms mt p 1 = triangleStroudNode ms p.1 1 := rfl

@[simp, grind =] theorem prismStroudNode_two (ms mt : ℕ) (p : (Fin ms × Fin ms) × Fin mt) :
    prismStroudNode ms mt p 2 = unitJacobiNode 0 mt p.2 := rfl

/-- The `p`-th tensor-product Stroud quadrature weight on the reference triangular prism. -/
noncomputable def prismStroudWeight (ms mt : ℕ) (p : (Fin ms × Fin ms) × Fin mt) : ℝ :=
  triangleStroudWeight ms p.1 * unitJacobiWeight 0 mt p.2

theorem prismStroudWeight_def (ms mt : ℕ) (p : (Fin ms × Fin ms) × Fin mt) :
    prismStroudWeight ms mt p = triangleStroudWeight ms p.1 * unitJacobiWeight 0 mt p.2 := rfl

/-- The `(ms ^ 2 * mt)`-point tensor-product Stroud quadrature functional on `T̂ × [0, 1]`. -/
noncomputable def prismStroudQuad (ms mt : ℕ) (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∑ p : (Fin ms × Fin ms) × Fin mt, prismStroudWeight ms mt p * f (prismStroudNode ms mt p)

theorem prismStroudQuad_def (ms mt : ℕ) (f : (Fin 3 → ℝ) → ℝ) :
    prismStroudQuad ms mt f =
      ∑ p : (Fin ms × Fin ms) × Fin mt,
        prismStroudWeight ms mt p * f (prismStroudNode ms mt p) := rfl

/-- Exact iterated integral over the unit reference triangular prism `T̂ × [0, 1]`. -/
noncomputable def prismIntegral (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, ∫ ζ₁ in (0 : ℝ)..1, ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁), f ![ζ₁, ζ₂, τ]

theorem prismIntegral_def (f : (Fin 3 → ℝ) → ℝ) :
    prismIntegral f =
      ∫ τ in (0 : ℝ)..1, ∫ ζ₁ in (0 : ℝ)..1, ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁), f ![ζ₁, ζ₂, τ] := rfl

/-- Every tensor-product Stroud node on the reference triangular prism lies strictly in the open
interior of `T̂ × (0, 1)`. -/
theorem prismStroudNode_mem_interior (ms mt : ℕ) (p : (Fin ms × Fin ms) × Fin mt) :
    0 < prismStroudNode ms mt p 0 ∧ 0 < prismStroudNode ms mt p 1 ∧
      prismStroudNode ms mt p 0 + prismStroudNode ms mt p 1 < 1 ∧
      0 < prismStroudNode ms mt p 2 ∧ prismStroudNode ms mt p 2 < 1 := by
  obtain ⟨h0, h1, hsum⟩ := triangleStroudNode_mem_interior ms p.1
  obtain ⟨h20, h21⟩ := unitJacobiNode_mem_Ioo 0 mt p.2
  exact ⟨h0, h1, hsum, h20, h21⟩

/-- The tensor-product Stroud triangular-prism quadrature nodes are pairwise distinct. -/
theorem prismStroudNode_injective (ms mt : ℕ) : Function.Injective (prismStroudNode ms mt) := by
  intro p q hpq
  have hs : triangleStroudNode ms p.1 = triangleStroudNode ms q.1 := by
    ext i; fin_cases i
    · exact congrFun hpq 0
    · exact congrFun hpq 1
  exact Prod.ext (triangleStroudNode_injective ms hs)
    (injective_unitJacobiNode 0 mt (congrFun hpq 2))

/-- Strict positivity of every tensor-product Stroud quadrature weight on the triangular prism. -/
theorem prismStroudWeight_pos (ms mt : ℕ) (p : (Fin ms × Fin ms) × Fin mt) :
    0 < prismStroudWeight ms mt p :=
  mul_pos (triangleStroudWeight_pos ms p.1) (unitJacobiWeight_pos 0 mt p.2)

/-- The tensor-product Stroud prism weights sum to the exact volume `1 / 2` whenever `0 < ms`
and `0 < mt`. -/
theorem sum_prismStroudWeight {ms mt : ℕ} (hms : 0 < ms) (hmt : 0 < mt) :
    ∑ p : (Fin ms × Fin ms) × Fin mt, prismStroudWeight ms mt p = 1 / 2 := by
  simp only [prismStroudWeight_def]
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum,
    sum_triangleStroudWeight hms, sum_unitJacobiWeight 0 hmt]
  norm_num

/-- Cardinality of the tensor-product Stroud prism index set `(Fin ms × Fin ms) × Fin mt`. -/
theorem card_prismStroudIndex (ms mt : ℕ) :
    Fintype.card ((Fin ms × Fin ms) × Fin mt) = ms ^ 2 * mt := by simp [sq]

/-- The `(ms, mt)` tensor-product Stroud prism rule has `ms ^ 2 * mt` distinct nodes. -/
theorem card_image_prismStroudNode (ms mt : ℕ) :
    (Finset.univ.image (prismStroudNode ms mt)).card = ms ^ 2 * mt := by
  rw [Finset.card_image_of_injective _ (prismStroudNode_injective ms mt), Finset.card_univ,
    card_prismStroudIndex]

@[simp] theorem prismStroudQuad_zero (ms mt : ℕ) : prismStroudQuad ms mt (fun _ ↦ 0) = 0 := by
  simp [prismStroudQuad_def]

/-- Additivity of `prismStroudQuad`. -/
theorem prismStroudQuad_add (ms mt : ℕ) (f g : (Fin 3 → ℝ) → ℝ) :
    prismStroudQuad ms mt (fun x ↦ f x + g x) =
      prismStroudQuad ms mt f + prismStroudQuad ms mt g := by
  simp only [prismStroudQuad_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `prismStroudQuad`. -/
theorem prismStroudQuad_smul (ms mt : ℕ) (c : ℝ) (f : (Fin 3 → ℝ) → ℝ) :
    prismStroudQuad ms mt (fun x ↦ c * f x) = c * prismStroudQuad ms mt f := by
  simp only [prismStroudQuad_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Constant integration by `prismStroudQuad` for `0 < ms` and `0 < mt`. -/
theorem prismStroudQuad_const {ms mt : ℕ} (hms : 0 < ms) (hmt : 0 < mt) (c : ℝ) :
    prismStroudQuad ms mt (fun _ ↦ c) = c / 2 := by
  rw [prismStroudQuad_def, ← Finset.sum_mul, sum_prismStroudWeight hms hmt]; ring

/-- Nonnegativity of `prismStroudQuad` on nonnegative functions on the prism interior. -/
theorem prismStroudQuad_nonneg (ms mt : ℕ) {f : (Fin 3 → ℝ) → ℝ}
    (hf : ∀ x : Fin 3 → ℝ, 0 < x 0 → 0 < x 1 → x 0 + x 1 < 1 → 0 < x 2 → x 2 < 1 → 0 ≤ f x) :
    0 ≤ prismStroudQuad ms mt f :=
  Finset.sum_nonneg fun p _ ↦ by
    obtain ⟨h0, h1, hsum, h20, h21⟩ := prismStroudNode_mem_interior ms mt p
    exact mul_nonneg (prismStroudWeight_pos ms mt p).le (hf _ h0 h1 hsum h20 h21)

/-- Exactness of `prismStroudQuad ms mt` on every monomial `x 0 ^ a * x 1 ^ b * x 2 ^ c` with
spatial degree `a + b < 2 * ms` and temporal degree `c < 2 * mt`. -/
theorem prismIntegral_monomial_eq_stroudQuad {ms mt a b c : ℕ} (hab : a + b < 2 * ms)
    (hc : c < 2 * mt) :
    prismIntegral (fun x ↦ x 0 ^ a * x 1 ^ b * x 2 ^ c) =
      prismStroudQuad ms mt (fun x ↦ x 0 ^ a * x 1 ^ b * x 2 ^ c) := by
  have hLHS : prismIntegral (fun x ↦ x 0 ^ a * x 1 ^ b * x 2 ^ c) =
      triangleIntegral (fun ζ ↦ ζ 0 ^ a * ζ 1 ^ b) * ∫ τ in (0 : ℝ)..1, τ ^ c := by
    rw [prismIntegral_def, triangleIntegral_def]
    simp_rw [vec3_zero, vec3_one, vec3_two, vec2_zero, vec2_one,
      intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_const_mul]
  have hRHS : prismStroudQuad ms mt (fun x ↦ x 0 ^ a * x 1 ^ b * x 2 ^ c) =
      triangleStroudQuad ms (fun ζ ↦ ζ 0 ^ a * ζ 1 ^ b) *
        ∑ l : Fin mt, unitJacobiWeight 0 mt l * unitJacobiNode 0 mt l ^ c := by
    rw [prismStroudQuad_def, triangleStroudQuad_def, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [prismStroudWeight_def, prismStroudNode_zero, prismStroudNode_one,
      prismStroudNode_two]; ring
  have ht := integral_one_sub_pow_mul_eq_sum_unitJacobi (k := 0) (m := mt)
    (p := (Polynomial.X ^ c : ℝ[X])) ((Polynomial.natDegree_X_pow_le c).trans_lt hc)
  simp only [pow_zero, one_mul, Polynomial.eval_pow, Polynomial.eval_X] at ht
  rw [hLHS, hRHS, triangleIntegral_monomial_eq_stroudQuad hab, ← ht]

/-- **Anisotropic Stroud triangular-prism polynomial exactness**: for every `ms mt : ℕ` and every
trivariate polynomial `P : MvPolynomial (Fin 3) ℝ` whose monomials all satisfy
`d 0 + d 1 < 2 * ms` and `d 2 < 2 * mt`, `prismStroudQuad ms mt` integrates `P` exactly over
`T̂ × [0, 1]`. -/
theorem prismIntegral_mvPolynomial_eq_stroudQuad {ms mt : ℕ} {P : MvPolynomial (Fin 3) ℝ}
    (hP : ∀ d ∈ P.support, d 0 + d 1 < 2 * ms ∧ d 2 < 2 * mt) :
    prismIntegral (fun x ↦ MvPolynomial.eval x P) =
      prismStroudQuad ms mt (fun x ↦ MvPolynomial.eval x P) := by
  have hLHS : prismIntegral (fun x ↦ MvPolynomial.eval x P) =
      ∑ d ∈ P.support, P.coeff d *
        prismIntegral (fun x ↦ x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2) := by
    rw [prismIntegral_def]
    have hζ₂ : ∀ τ ζ₁ : ℝ, ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁), MvPolynomial.eval ![ζ₁, ζ₂, τ] P =
        ∑ d ∈ P.support, P.coeff d *
          ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁), ζ₁ ^ d 0 * ζ₂ ^ d 1 * τ ^ d 2 := fun τ ζ₁ ↦ by
      simp_rw [eval_mvPoly_fin3, vec3_zero, vec3_one, vec3_two]
      exact integral_sum_mul_of_cont P.support 0 (1 - ζ₁) P.coeff
        (fun d ζ₂ ↦ ζ₁ ^ d 0 * ζ₂ ^ d 1 * τ ^ d 2) (fun _ _ ↦ by fun_prop)
    have hζ₁ : ∀ τ : ℝ, ∫ ζ₁ in (0 : ℝ)..1, ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁),
        MvPolynomial.eval ![ζ₁, ζ₂, τ] P =
        ∑ d ∈ P.support, P.coeff d * ∫ ζ₁ in (0 : ℝ)..1,
          ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁), ζ₁ ^ d 0 * ζ₂ ^ d 1 * τ ^ d 2 := fun τ ↦ by
      simp_rw [hζ₂]
      exact integral_sum_mul_of_cont P.support 0 1 P.coeff
        (fun d ζ₁ ↦ ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁), ζ₁ ^ d 0 * ζ₂ ^ d 1 * τ ^ d 2) (fun d _ ↦ by
          have hrew : ∀ ζ₁ : ℝ, (fun ζ₂ : ℝ ↦ ζ₁ ^ d 0 * ζ₂ ^ d 1 * τ ^ d 2) =
              fun ζ₂ ↦ (ζ₁ ^ d 0 * τ ^ d 2) * ζ₂ ^ d 1 := fun _ ↦ by ext _; ring
          simp_rw [hrew, intervalIntegral.integral_const_mul, integral_pow_zero_right]; fun_prop)
    simp_rw [hζ₁]
    rw [integral_sum_mul_of_cont P.support 0 1 P.coeff
      (fun d τ ↦ ∫ ζ₁ in (0 : ℝ)..1, ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁), ζ₁ ^ d 0 * ζ₂ ^ d 1 * τ ^ d 2)
      (fun d _ ↦ by
        simp_rw [intervalIntegral.integral_mul_const]; fun_prop)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [prismIntegral_def]; simp_rw [vec3_zero, vec3_one, vec3_two]
  have hRHS : prismStroudQuad ms mt (fun x ↦ MvPolynomial.eval x P) =
      ∑ d ∈ P.support, P.coeff d *
        prismStroudQuad ms mt (fun x ↦ x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2) := by
    simp only [prismStroudQuad_def, eval_mvPoly_fin3]
    exact sum_weighted_finsetSum P.support (prismStroudWeight ms mt) P.coeff
      (fun d p ↦ prismStroudNode ms mt p 0 ^ d 0 * prismStroudNode ms mt p 1 ^ d 1 *
        prismStroudNode ms mt p 2 ^ d 2)
  rw [hLHS, hRHS]
  exact Finset.sum_congr rfl fun d hd ↦ by
    obtain ⟨hs, ht⟩ := hP d hd
    rw [prismIntegral_monomial_eq_stroudQuad hs ht]

/-- **Isotropic corollary**: `prismStroudQuad ms mt` integrates every trivariate polynomial of
total degree `< 2 * min ms mt` exactly over `T̂ × [0, 1]`. -/
theorem prismIntegral_mvPolynomial_eq_stroudQuad_of_totalDegree_lt {ms mt : ℕ}
    {P : MvPolynomial (Fin 3) ℝ} (hP : P.totalDegree < 2 * min ms mt) :
    prismIntegral (fun x ↦ MvPolynomial.eval x P) =
      prismStroudQuad ms mt (fun x ↦ MvPolynomial.eval x P) :=
  prismIntegral_mvPolynomial_eq_stroudQuad fun _ hd ↦ by
    have hle := sum_le_totalDegree_fin3 hd; omega

/-- Order-`N` symmetric prism corollary: `ms = mt = max 2 (N + 1)` integrates every polynomial of
spatial degree `≤ 2 * N + 1` and temporal degree `≤ 2 * N + 1` exactly. -/
theorem prismIntegral_mvPolynomial_eq_stroudQuad_max {N : ℕ} {P : MvPolynomial (Fin 3) ℝ}
    (hP : ∀ d ∈ P.support, d 0 + d 1 ≤ 2 * N + 1 ∧ d 2 ≤ 2 * N + 1) :
    prismIntegral (fun x ↦ MvPolynomial.eval x P) =
      prismStroudQuad (max 2 (N + 1)) (max 2 (N + 1)) (fun x ↦ MvPolynomial.eval x P) :=
  prismIntegral_mvPolynomial_eq_stroudQuad fun d hd ↦ by obtain ⟨hs, ht⟩ := hP d hd; omega

/-- Order-`N` anisotropic prism corollary: `ms = max 2 (N + 1)` and `mt = max 2 (N + 2)` integrates
every polynomial of spatial degree `≤ 2 * N + 1` and temporal degree `≤ 2 * N + 3` (covering
degree `2 * N + 2` lateral bilinear-prism integrands) exactly. -/
theorem prismIntegral_mvPolynomial_eq_stroudQuad_max_aniso {N : ℕ} {P : MvPolynomial (Fin 3) ℝ}
    (hP : ∀ d ∈ P.support, d 0 + d 1 ≤ 2 * N + 1 ∧ d 2 ≤ 2 * N + 3) :
    prismIntegral (fun x ↦ MvPolynomial.eval x P) =
      prismStroudQuad (max 2 (N + 1)) (max 2 (N + 2)) (fun x ↦ MvPolynomial.eval x P) :=
  prismIntegral_mvPolynomial_eq_stroudQuad fun d hd ↦ by obtain ⟨hs, ht⟩ := hP d hd; omega

/-- Order-`N` boosted symmetric prism corollary: `ms = mt = max 2 (N + 2)` integrates every
polynomial of spatial degree `≤ 2 * N + 3` and temporal degree `≤ 2 * N + 3` exactly. -/
theorem prismIntegral_mvPolynomial_eq_stroudQuad_max_plus_two {N : ℕ} {P : MvPolynomial (Fin 3) ℝ}
    (hP : ∀ d ∈ P.support, d 0 + d 1 ≤ 2 * N + 3 ∧ d 2 ≤ 2 * N + 3) :
    prismIntegral (fun x ↦ MvPolynomial.eval x P) =
      prismStroudQuad (max 2 (N + 2)) (max 2 (N + 2)) (fun x ↦ MvPolynomial.eval x P) :=
  prismIntegral_mvPolynomial_eq_stroudQuad fun d hd ↦ by obtain ⟨hs, ht⟩ := hP d hd; omega

/-! ### Non-Vacuity and Low-Order Witnesses (`m = 1` and `m = 2`) -/

/-- At `m = 1`, the unique Stroud node on the reference triangle is the barycenter `(1/3, 1/3)`. -/
theorem triangleStroudNode_one_eq : triangleStroudNode 1 (0, 0) = ![(1 / 3 : ℝ), 1 / 3] := by
  ext i; fin_cases i <;>
    simp [triangleStroudNode_zero, triangleStroudNode_one, unitJacobiNode_one] <;> norm_num

/-- At `m = 1`, the unique Stroud weight on the reference triangle is `1 / 2`. -/
theorem triangleStroudWeight_one_eq : triangleStroudWeight 1 (0, 0) = 1 / 2 := by
  simp [triangleStroudWeight_def, unitJacobiWeight_one]; norm_num

/-- At `m = 1`, the unique Stroud node on the reference tetrahedron is `(1/4, 1/4, 1/4)`. -/
theorem tetraStroudNode_one_eq : tetraStroudNode 1 (0, 0, 0) = ![(1 / 4 : ℝ), 1 / 4, 1 / 4] := by
  ext i; fin_cases i <;>
    simp [tetraStroudNode_zero, tetraStroudNode_one, tetraStroudNode_two, unitJacobiNode_one] <;>
    norm_num

/-- At `m = 1`, the unique Stroud weight on the reference tetrahedron is `1 / 6`. -/
theorem tetraStroudWeight_one_eq : tetraStroudWeight 1 (0, 0, 0) = 1 / 6 := by
  simp [tetraStroudWeight_def, unitJacobiWeight_one]; norm_num

/-- At `ms = mt = 1`, the unique Stroud node on the reference prism is `(1/3, 1/3, 1/2)`. -/
theorem prismStroudNode_one_eq :
    prismStroudNode 1 1 ((0, 0), 0) = ![(1 / 3 : ℝ), 1 / 3, 1 / 2] := by
  ext i; fin_cases i <;>
    simp [prismStroudNode_zero, prismStroudNode_one, prismStroudNode_two,
      triangleStroudNode_zero, triangleStroudNode_one, unitJacobiNode_one] <;> norm_num

/-- At `ms = mt = 1`, the unique Stroud weight on the reference triangular prism is `1 / 2`. -/
theorem prismStroudWeight_one_eq : prismStroudWeight 1 1 ((0, 0), 0) = 1 / 2 := by
  simp [prismStroudWeight_def, triangleStroudWeight_one_eq, unitJacobiWeight_one]

/-- Explicit `m = 1` linear witness: `triangleStroudQuad 1 (fun x ↦ x 0 + 2 * x 1) = 1 / 2`. -/
theorem triangleStroudQuad_one_linear :
    triangleStroudQuad 1 (fun x ↦ x 0 + 2 * x 1) = 1 / 2 := by
  rw [triangleStroudQuad_def, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one,
    triangleStroudWeight_one_eq, triangleStroudNode_one_eq]; norm_num

/-- Exact value `triangleIntegral (fun x ↦ x 0 + 2 * x 1) = 1 / 2`, matching `m = 1` Stroud
quadrature. -/
theorem triangleIntegral_linear : triangleIntegral (fun x ↦ x 0 + 2 * x 1) = 1 / 2 := by
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1
  have hdeg : P.totalDegree < 2 * 1 := by
    have h1 : (MvPolynomial.C (2 : ℝ) * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤
        1 := (MvPolynomial.totalDegree_mul _ _).trans (by
      simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    have hle : P.totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp [MvPolynomial.totalDegree_X]) h1)
    omega
  have hfun : (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x P) = fun x ↦ x 0 + 2 * x 1 := by
    ext x; simp [P]
  have hquad := triangleIntegral_mvPolynomial_eq_stroudQuad hdeg
  rwa [hfun, triangleStroudQuad_one_linear] at hquad

/-- Exact value of the quadratic monomial integral `∫_{T̂} x y = 1 / 24`. -/
theorem triangleIntegral_mul : triangleIntegral (fun x ↦ x 0 * x 1) = 1 / 24 := by
  rw [triangleIntegral_def]
  have hinner : ∀ x : ℝ, ∫ y in (0 : ℝ)..(1 - x), x * y =
      (1 / 2 : ℝ) * ((1 - x) ^ 2 - (1 - x) ^ 3) := fun x ↦ by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  simp_rw [vec2_zero, vec2_one, hinner, intervalIntegral.integral_const_mul]
  rw [integral_one_sub_pow_sub_unit 2 3]; norm_num

/-- Explicit `m = 2` triangle witness: `triangleStroudQuad 2 (fun x ↦ x 0 * x 1) = 1 / 24`. -/
theorem triangleStroudQuad_two_mul : triangleStroudQuad 2 (fun x ↦ x 0 * x 1) = 1 / 24 := by
  have h := triangleIntegral_monomial_eq_stroudQuad (m := 2) (a := 1) (b := 1) (by omega)
  simp only [pow_one] at h; rw [← h, triangleIntegral_mul]

/-- Exact value of the cubic monomial integral `∫_{K̂} x y z = 1 / 720`. -/
theorem tetraIntegral_mul : tetraIntegral (fun x ↦ x 0 * x 1 * x 2) = 1 / 720 := by
  rw [tetraIntegral_def]
  have hz : ∀ x y : ℝ, ∫ z in (0 : ℝ)..(1 - x - y), x * y * z =
      (x / 2) * (y ^ 1 * ((1 - x) - y) ^ 2) := fun x y ↦ by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hv : ∫ v in (0 : ℝ)..1, v ^ 1 * (1 - v) ^ 2 = 1 / 12 := by
    have hfun : (fun v : ℝ ↦ v ^ 1 * (1 - v) ^ 2) = fun v ↦ (1 - v) ^ 2 - (1 - v) ^ 3 := by
      ext v; ring
    rw [hfun, integral_one_sub_pow_sub_unit 2 3]; norm_num
  have hy : ∀ x : ℝ, ∫ y in (0 : ℝ)..(1 - x), ∫ z in (0 : ℝ)..(1 - x - y), x * y * z =
      (1 / 24 : ℝ) * ((1 - x) ^ 4 - (1 - x) ^ 5) := fun x ↦ by
    simp_rw [hz, intervalIntegral.integral_const_mul, integral_pow_mul_sub_pow (1 - x) 1 2, hv]
    ring
  simp_rw [vec3_zero, vec3_one, vec3_two, hy, intervalIntegral.integral_const_mul]
  rw [integral_one_sub_pow_sub_unit 4 5]; norm_num

/-- Explicit `m = 2` cubic tetrahedron witness:
`tetraStroudQuad 2 (fun x ↦ x 0 * x 1 * x 2) = 1 / 720`. -/
theorem tetraStroudQuad_two_mul : tetraStroudQuad 2 (fun x ↦ x 0 * x 1 * x 2) = 1 / 720 := by
  have h := tetraIntegral_monomial_eq_stroudQuad (m := 2) (a := 1) (b := 1) (c := 1) (by omega)
  simp only [pow_one] at h; rw [← h, tetraIntegral_mul]

/-- Exact value of the degree-5 anisotropic monomial integral
`∫_{T̂ × [0, 1]} ζ₁ ζ₂ τ³ = 1 / 96`. -/
theorem prismIntegral_aniso : prismIntegral (fun x ↦ x 0 * x 1 * x 2 ^ 3) = 1 / 96 := by
  rw [prismIntegral_def]
  simp_rw [vec3_zero, vec3_one, vec3_two, intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_const_mul]
  have htri : ∫ ζ₁ in (0 : ℝ)..1, ∫ ζ₂ in (0 : ℝ)..(1 - ζ₁), ζ₁ * ζ₂ = 1 / 24 := by
    simpa [triangleIntegral_def] using triangleIntegral_mul
  rw [htri, integral_pow]; norm_num

/-- Explicit `ms = mt = 2` anisotropic prism witness (`2 < 4` spatial, `3 < 4` temporal):
`prismStroudQuad 2 2 (fun x ↦ x 0 * x 1 * x 2 ^ 3) = 1 / 96`. -/
theorem prismStroudQuad_two_aniso :
    prismStroudQuad 2 2 (fun x ↦ x 0 * x 1 * x 2 ^ 3) = 1 / 96 := by
  have h := prismIntegral_monomial_eq_stroudQuad (ms := 2) (mt := 2) (a := 1) (b := 1) (c := 3)
    (by omega) (by omega)
  simp only [pow_one] at h; rw [← h, prismIntegral_aniso]

end Quadrature
