/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Complex.Module
public import PaperLib.Algebra.Polynomial.CubicRoot

import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# Real Cubic Polynomials: Factorization, Root Multiplicities, and Sign Criteria

This module develops real-cubic root existence, complex-conjugate versus split-real factorization,
discriminant-sign root cardinality classifications, critical-point interleaving, positive-root sign
criteria, and repeated-root factorizations on `PaperLib.Algebra.Polynomial.CubicRoot` and
`PaperLib.Algebra.Polynomial.QuadCubicClosed`. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* **Existence and complex–real factorization**: `Polynomial.cubicRootSet_real_nonempty`,
  `Polynomial.cubicDisc_eq_of_conj_roots`, `Polynomial.cubicPoly_factorization_dichotomy`.
* **Root cardinality classification by discriminant sign**:
  `Polynomial.ncard_cubicRootSet_real_eq_three_iff`,
  `Polynomial.ncard_cubicRootSet_real_eq_two_iff`,
  `Polynomial.ncard_cubicRootSet_real_eq_one_iff`,
  `Polynomial.existsUnique_mem_cubicRootSet_of_cubicDisc_neg`.
* **Ordered roots and critical-point separation**:
  `Polynomial.exists_ordered_roots_of_cubicDisc_pos`,
  `Polynomial.b_sq_sub_three_mul_pos_of_cubicDisc_pos`,
  `Polynomial.critical_points_sep_of_ordered_roots`,
  `Polynomial.exists_ordered_roots_and_critical_points_of_cubicDisc_pos`.
* **Positivity criteria and repeated-root factorizations**:
  `Polynomial.exists_pos_mem_cubicRootSet_of_pos_of_neg`,
  `Polynomial.pos_of_mem_cubicRootSet_of_cubicDisc_neg`,
  `Polynomial.pos_of_mem_cubicRootSet_of_alternating`,
  `Polynomial.cubicPoly_eq_double_root_of_cubicDisc_eq_zero`,
  `Polynomial.double_root_simple_pos_of_pos_of_neg`,
  `Polynomial.cubicPoly_eq_triple_root_of_eq_zero`.
* **Concrete multiplicity and sign witnesses**: `Polynomial.real_cubic_witness_three_roots`,
  `Polynomial.real_cubic_witness_neg_disc`, `Polynomial.real_cubic_witness_double_root`,
  `Polynomial.real_cubic_witness_triple_root`, `Polynomial.real_cubic_witness_pos_root`.

## References

* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics **211**, Springer, New York, 2002,
  `doi:10.1007/978-1-4613-0041-0`.
* M. Marden, *Geometry of Polynomials*, Mathematical Surveys **3**, American Mathematical Society,
  Providence, RI, 1949, `doi:10.1090/surv/003`.
* S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, Algorithms and
  Computation in Mathematics **10**, Springer, Berlin, 2003, `doi:10.1007/978-3-662-05355-3`.
* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **36**, Springer, Berlin, 1998, `doi:10.1007/978-3-662-03718-8`.
* Théophile Dolmaire, Eleni Hübner-Rosenau, *One-dimensional inelastic collapse of four
  particles: asymmetric collision sequences and spherical billiard reduction*, arXiv:2411.10324
  (2024) (source licensed under CC BY 4.0).

## Tags

polynomial, real cubic, cubic discriminant, root multiplicity, critical points
-/

public section

namespace Polynomial

section RealCubicFactorization

private lemma C_mul_prod_X_sub_C_eq_cubicPoly {R : Type*} [CommRing R] (a r₁ r₂ r₃ : R) :
    C a * (X - C r₁) * (X - C r₂) * (X - C r₃) =
      cubicPoly a (-a * (r₁ + r₂ + r₃)) (a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃))
        (-a * (r₁ * r₂ * r₃)) := by
  rw [cubicPoly_def]
  simp only [map_neg, map_mul, map_add]
  ring

private lemma cubicPoly_eq_C_mul_prod_X_sub_C_iff {R : Type*} [CommRing R]
    (a b c d r₁ r₂ r₃ : R) :
    cubicPoly a b c d = C a * (X - C r₁) * (X - C r₂) * (X - C r₃) ↔
      b = -a * (r₁ + r₂ + r₃) ∧ c = a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) ∧
        d = -a * (r₁ * r₂ * r₃) := by
  rw [C_mul_prod_X_sub_C_eq_cubicPoly, cubicPoly_eq_iff]
  simp

private lemma cubicRootSet_eq_triple_of_factor {F : Type*} [Field F] {a : F} (ha : a ≠ 0)
    {b c d r₁ r₂ r₃ : F}
    (hfac : cubicPoly a b c d = C a * (X - C r₁) * (X - C r₂) * (X - C r₃)) :
    cubicRootSet a b c d = {r₁, r₂, r₃} := by
  ext y
  rw [mem_cubicRootSet_iff, ← evalCubic_apply, ← eval_cubicPoly, hfac]
  simp [mul_eq_zero, sub_eq_zero, ha, or_assoc]

private lemma cubicDisc_of_factor {R : Type*} [CommRing R] {a b c d r₁ r₂ r₃ : R}
    (hfac : cubicPoly a b c d = C a * (X - C r₁) * (X - C r₂) * (X - C r₃)) :
    cubicDisc a b c d = (a ^ 2 * (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
  obtain ⟨hb, hc, hd⟩ := (cubicPoly_eq_C_mul_prod_X_sub_C_iff a b c d r₁ r₂ r₃).mp hfac
  rw [hb, hc, hd, cubicDisc_C_mul_prod_X_sub_C]

private lemma two_mul_b_sq_sub_three_mul_ac_of_factor {R : Type*} [CommRing R]
    {a b c d r₁ r₂ r₃ : R}
    (hfac : cubicPoly a b c d = C a * (X - C r₁) * (X - C r₂) * (X - C r₃)) :
    2 * (b ^ 2 - 3 * a * c) = a ^ 2 * ((r₁ - r₂) ^ 2 + (r₁ - r₃) ^ 2 + (r₂ - r₃) ^ 2) := by
  obtain ⟨hb, hc, _⟩ := (cubicPoly_eq_C_mul_prod_X_sub_C_iff a b c d r₁ r₂ r₃).mp hfac
  rw [hb, hc]
  ring

/-- Every degree-$3$ real polynomial $a y^3 + b y^2 + c y + d$ ($a \neq 0$) admits at least one
real root. -/
theorem cubicRootSet_real_nonempty {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    (cubicRootSet a b c d).Nonempty := by
  have hodd : Odd (cubicPoly a b c d).natDegree := by
    rw [natDegree_cubicPoly_of_ne_zero ha b c d]
    exact ⟨1, rfl⟩
  obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hodd
  exact ⟨r, by rw [mem_cubicRootSet_iff, ← evalCubic_apply, ← eval_cubicPoly]; exact hr⟩

/-- If `cubicPoly a b c d` factors over $\mathbb{C}$ as $a (X - r_1)(X - z)(X - \bar{z})$, then
`cubicDisc a b c d = -4 * a ^ 4 * z.im ^ 2 * ((r₁ - z.re) ^ 2 + z.im ^ 2) ^ 2`. -/
theorem cubicDisc_eq_of_conj_roots {a b c d r₁ : ℝ} {z : ℂ}
    (hmap : (cubicPoly a b c d).map (algebraMap ℝ ℂ) =
      C (a : ℂ) * (X - C (r₁ : ℂ)) * (X - C z) * (X - C (starRingEnd ℂ z))) :
    cubicDisc a b c d = -4 * a ^ 4 * z.im ^ 2 * ((r₁ - z.re) ^ 2 + z.im ^ 2) ^ 2 := by
  rw [map_cubicPoly] at hmap
  simp only [Complex.coe_algebraMap] at hmap
  have hdiscC := cubicDisc_of_factor hmap
  have hcast : ((cubicDisc a b c d : ℝ) : ℂ) = cubicDisc (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) := by
    simpa only [Complex.coe_algebraMap] using map_cubicDisc (algebraMap ℝ ℂ) a b c d
  have hquad : ((r₁ : ℂ) - z) * ((r₁ : ℂ) - starRingEnd ℂ z) =
      (((r₁ - z.re) ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
    rw [show ((r₁ : ℂ) - z) * ((r₁ : ℂ) - starRingEnd ℂ z) = (r₁ : ℂ) ^ 2 -
        (r₁ : ℂ) * (z + starRingEnd ℂ z) + z * starRingEnd ℂ z by ring,
      Complex.add_conj, Complex.mul_conj, Complex.normSq_apply]
    push_cast
    ring
  rw [← hcast] at hdiscC
  apply Complex.ofReal_injective
  rw [hdiscC, show ((a : ℂ) ^ 2 * ((r₁ : ℂ) - z) * ((r₁ : ℂ) - starRingEnd ℂ z) *
      (z - starRingEnd ℂ z)) ^ 2 = ((a : ℂ) ^ 2 *
        (((r₁ : ℂ) - z) * ((r₁ : ℂ) - starRingEnd ℂ z)) * (z - starRingEnd ℂ z)) ^ 2 by ring,
    hquad, Complex.sub_conj, mul_pow, mul_pow, mul_pow, Complex.I_sq]
  push_cast
  ring

/-- **Real cubic factorization dichotomy**: for $a \neq 0$, either `cubicPoly a b c d` splits over
$\mathbb{R}$ as $a (X - r_1)(X - r_2)(X - r_3)$ with root set $\{r_1, r_2, r_3\}$, or it factors
over $\mathbb{C}$ into one real root $r_1$ and a non-real conjugate pair $(z, \bar{z})$ with
`cubicRootSet a b c d = {r₁}` and negative discriminant. -/
theorem cubicPoly_factorization_dichotomy {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    (∃ r₁ r₂ r₃ : ℝ, cubicPoly a b c d = C a * (X - C r₁) * (X - C r₂) * (X - C r₃) ∧
      cubicRootSet a b c d = {r₁, r₂, r₃}) ∨
    (∃ (r₁ : ℝ) (z : ℂ), z.im ≠ 0 ∧ (cubicPoly a b c d).map (algebraMap ℝ ℂ) =
        C (a : ℂ) * (X - C (r₁ : ℂ)) * (X - C z) * (X - C (starRingEnd ℂ z)) ∧
      cubicRootSet a b c d = {r₁} ∧
      cubicDisc a b c d = -4 * a ^ 4 * z.im ^ 2 * ((r₁ - z.re) ^ 2 + z.im ^ 2) ^ 2 ∧
      cubicDisc a b c d < 0) := by
  -- Step 1: Extract a real root `r₁` and deflate to a quadratic cofactor `quadPoly a b' c'`.
  obtain ⟨r₁, hr₁⟩ := cubicRootSet_real_nonempty ha b c d
  rw [mem_cubicRootSet_iff] at hr₁
  set b' : ℝ := a * r₁ + b
  set c' : ℝ := a * r₁ ^ 2 + b * r₁ + c
  have hfac_lin : cubicPoly a b c d = (X - C r₁) * quadPoly a b' c' := by
    rw [cubicPoly_def, quadPoly_def, show C d = C (-r₁ * c') by congr 1; linear_combination hr₁]
    simp only [b', c', map_add, map_mul, map_neg, map_pow]
    ring
  -- Step 2: Split on the sign of the quadratic discriminant `b' ^ 2 - 4 * a * c'`.
  by_cases hΔ₂ : 0 ≤ b' ^ 2 - 4 * a * c'
  · left
    set s : ℝ := Real.sqrt (b' ^ 2 - 4 * a * c')
    have hs : s ^ 2 = b' ^ 2 - 4 * a * c' := Real.sq_sqrt hΔ₂
    set r₂ : ℝ := (-b' + s) / (2 * a)
    set r₃ : ℝ := (-b' - s) / (2 * a)
    have hq : quadPoly a b' c' = C a * (X - C r₂) * (X - C r₃) := by
      have h1 : -a * (r₂ + r₃) = b' := by
        simp only [r₂, r₃]
        field_simp [ha]
        ring
      have h2 : a * (r₂ * r₃) = c' := by
        simp only [r₂, r₃]
        field_simp [ha]
        linear_combination -hs
      rw [quadPoly_def, ← h1, ← h2]
      simp only [map_neg, map_mul, map_add]
      ring
    have hfac : cubicPoly a b c d = C a * (X - C r₁) * (X - C r₂) * (X - C r₃) := by
      rw [hfac_lin, hq]
      ring
    exact ⟨r₁, r₂, r₃, hfac, cubicRootSet_eq_triple_of_factor ha hfac⟩
  · right
    push Not at hΔ₂
    set t : ℝ := Real.sqrt (4 * a * c' - b' ^ 2)
    have ht_pos : 0 < 4 * a * c' - b' ^ 2 := by linarith
    have ht_sq : t ^ 2 = 4 * a * c' - b' ^ 2 := Real.sq_sqrt ht_pos.le
    set z : ℂ := ⟨-b' / (2 * a), t / (2 * a)⟩
    have hzim : z.im ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr ht_pos).ne' (mul_ne_zero two_ne_zero ha)
    have hq_map : (quadPoly a b' c').map (algebraMap ℝ ℂ) =
        C (a : ℂ) * (X - C z) * (X - C (starRingEnd ℂ z)) := by
      have h1 : -(a : ℂ) * (z + starRingEnd ℂ z) = (b' : ℂ) := by
        rw [Complex.add_conj]
        simp only [z]
        push_cast
        field_simp [ha]
      have h2 : (a : ℂ) * (z * starRingEnd ℂ z) = (c' : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_apply, ← Complex.ofReal_mul]
        congr 1
        simp only [z]
        field_simp [ha]
        linear_combination ht_sq
      rw [map_quadPoly, quadPoly_def]
      simp only [Complex.coe_algebraMap]
      rw [← h1, ← h2]
      simp only [map_neg, map_mul, map_add]
      ring
    have hmap : (cubicPoly a b c d).map (algebraMap ℝ ℂ) =
        C (a : ℂ) * (X - C (r₁ : ℂ)) * (X - C z) * (X - C (starRingEnd ℂ z)) := by
      rw [hfac_lin, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, Complex.coe_algebraMap,
        hq_map]
      ring
    have hset : cubicRootSet a b c d = {r₁} := by
      ext y
      rw [mem_cubicRootSet_iff, ← evalCubic_apply, ← eval_cubicPoly, hfac_lin, eval_mul,
        eval_sub, eval_X, eval_C, eval_quadPoly, evalQuad_apply, mul_eq_zero, sub_eq_zero]
      have hq_ne : a * y ^ 2 + b' * y + c' ≠ 0 := fun hy ↦ by
        have hcomp : a ^ 2 * (y - z.re) ^ 2 + a ^ 2 * z.im ^ 2 = 0 := by
          simp only [z]
          field_simp [ha]
          linear_combination 4 * a * hy + ht_sq
        have hpos : 0 < a ^ 2 * (y - z.re) ^ 2 + a ^ 2 * z.im ^ 2 := by positivity
        linarith
      simp [hq_ne]
    have hdisc := cubicDisc_eq_of_conj_roots hmap
    refine ⟨r₁, z, hzim, hmap, hset, hdisc, ?_⟩
    have hpos_disc : 0 < 4 * a ^ 4 * z.im ^ 2 * ((r₁ - z.re) ^ 2 + z.im ^ 2) ^ 2 := by positivity
    linarith

end RealCubicFactorization

section RealCubicCardinality

private lemma cubic_triple_root_real_iff {a : ℝ} (ha : a ≠ 0) {b c d r₁ r₂ r₃ : ℝ}
    (hfac : cubicPoly a b c d = C a * (X - C r₁) * (X - C r₂) * (X - C r₃)) :
    (r₁ = r₂ ∧ r₂ = r₃) ↔ b ^ 2 - 3 * a * c = 0 ∧ b * c - 9 * a * d = 0 := by
  obtain ⟨hb, hc, hd⟩ := (cubicPoly_eq_C_mul_prod_X_sub_C_iff a b c d r₁ r₂ r₃).mp hfac
  refine ⟨fun ⟨h12, h23⟩ ↦ ?_, fun ⟨hbc, _⟩ ↦ ?_⟩
  · subst h12 h23
    rw [hb, hc, hd]
    constructor <;> ring
  · have hsum : a ^ 2 * ((r₁ - r₂) ^ 2 + (r₁ - r₃) ^ 2 + (r₂ - r₃) ^ 2) = 0 := by
      rw [← two_mul_b_sq_sub_three_mul_ac_of_factor hfac, hbc, mul_zero]
    have hsq_sum : (r₁ - r₂) ^ 2 + (r₁ - r₃) ^ 2 + (r₂ - r₃) ^ 2 = 0 :=
      (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero 2 ha)
    exact ⟨sub_eq_zero.mp (by nlinarith [hsq_sum, sq_nonneg (r₁ - r₃), sq_nonneg (r₂ - r₃)]),
      sub_eq_zero.mp (by nlinarith [hsq_sum, sq_nonneg (r₁ - r₂), sq_nonneg (r₁ - r₃)])⟩

private lemma ncard_triple_eq_three_iff {α : Type*} (x y z : α) :
    ({x, y, z} : Set α).ncard = 3 ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨fun h ↦ ?_, fun ⟨hxy, hxz, hyz⟩ ↦ Set.ncard_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩⟩
  have hne2 (u v : α) (heq : ({x, y, z} : Set α) = {u, v}) : False := by
    have hle : ({x, y, z} : Set α).ncard ≤ 2 :=
      heq ▸ (Set.ncard_insert_le u {v}).trans (by simp)
    omega
  by_cases hxy : x = y
  · subst hxy
    exact (hne2 x z (by ext; simp)).elim
  by_cases hxz : x = z
  · subst hxz
    exact (hne2 x y (by ext; simp [or_comm])).elim
  by_cases hyz : y = z
  · subst hyz
    exact (hne2 x y (by ext; simp)).elim
  exact ⟨hxy, hxz, hyz⟩

private lemma ncard_triple_eq_one_iff {α : Type*} (x y z : α) :
    ({x, y, z} : Set α).ncard = 1 ↔ x = y ∧ y = z := by
  rw [Set.ncard_eq_one]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨hxy, hyz⟩ ↦ ⟨z, by subst hxy hyz; simp⟩⟩
  simp only [Set.ext_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  exact ⟨((hw x).mp (.inl rfl)).trans ((hw y).mp (.inr (.inl rfl))).symm,
    ((hw y).mp (.inr (.inl rfl))).trans ((hw z).mp (.inr (.inr rfl))).symm⟩

private lemma ncard_triple_eq_two_iff {α : Type*} (x y z : α) :
    ({x, y, z} : Set α).ncard = 2 ↔ ¬ (x = y ∧ y = z) ∧ ¬ (x ≠ y ∧ x ≠ z ∧ y ≠ z) := by
  refine ⟨fun h ↦ ⟨fun h1 ↦ ?_, fun h3 ↦ ?_⟩, fun ⟨hnot1, hnot3⟩ ↦ ?_⟩
  · have hcard1 := (ncard_triple_eq_one_iff x y z).mpr h1
    omega
  · have hcard3 := (ncard_triple_eq_three_iff x y z).mpr h3
    omega
  · by_cases hxy : x = y
    · subst hxy
      rw [show ({x, x, z} : Set α) = {x, z} by ext; simp,
        Set.ncard_pair fun h ↦ hnot1 ⟨rfl, h⟩]
    · by_cases hxz : x = z
      · subst hxz
        rw [show ({x, y, x} : Set α) = {x, y} by ext; simp [or_comm], Set.ncard_pair hxy]
      · have hyz : y = z := by
          by_contra hyz
          exact hnot3 ⟨hxy, hxz, hyz⟩
        subst hyz
        rw [show ({x, y, y} : Set α) = {x, y} by ext; simp, Set.ncard_pair hxy]

/-- A real cubic ($a \neq 0$) has exactly three distinct real roots if and only if
`0 < cubicDisc a b c d`. -/
theorem ncard_cubicRootSet_real_eq_three_iff {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    (cubicRootSet a b c d).ncard = 3 ↔ 0 < cubicDisc a b c d := by
  rcases cubicPoly_factorization_dichotomy ha b c d with
    ⟨r₁, r₂, r₃, hfac, hset⟩ | ⟨_, _, _, _, hset, _, hneg⟩
  · rw [hset, ncard_triple_eq_three_iff, cubicDisc_of_factor hfac]
    have hsq : ∀ t : ℝ, 0 < t ^ 2 ↔ t ≠ 0 :=
      fun t ↦ ⟨fun ht h0 ↦ by simp [h0] at ht, sq_pos_of_ne_zero⟩
    rw [hsq]
    simp [ha, sub_ne_zero, and_assoc]
  · rw [hset, Set.ncard_singleton]
    exact iff_of_false (by decide) hneg.not_gt

/-- A real cubic ($a \neq 0$) has exactly two distinct real roots if and only if
`cubicDisc a b c d = 0` and `b ^ 2 - 3 * a * c ≠ 0`. -/
theorem ncard_cubicRootSet_real_eq_two_iff {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    (cubicRootSet a b c d).ncard = 2 ↔ cubicDisc a b c d = 0 ∧ b ^ 2 - 3 * a * c ≠ 0 := by
  rcases cubicPoly_factorization_dichotomy ha b c d with
    ⟨r₁, r₂, r₃, hfac, hset⟩ | ⟨_, _, _, _, hset, _, hneg⟩
  · rw [hset, ncard_triple_eq_two_iff, cubic_triple_root_real_iff ha hfac]
    have hne : (r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃) ↔ cubicDisc a b c d ≠ 0 := by
      rw [cubicDisc_of_factor hfac]
      simp [ha, sub_ne_zero, and_assoc]
    rw [hne, not_not]
    refine ⟨fun ⟨hnot, hd⟩ ↦ ⟨hd, fun hb ↦ hnot ⟨hb, ?_⟩⟩,
      fun ⟨hd, hb⟩ ↦ ⟨fun ⟨h, _⟩ ↦ hb h, hd⟩⟩
    have hsyz := depressed_cubic_syzygy (F := ℝ) (by norm_num) a b c d
    have hP : a * c - b ^ 2 / 3 = 0 := by linear_combination -hb / 3
    rw [hP, hd] at hsyz
    have hQ : a ^ 2 * d - a * b * c / 3 + 2 * b ^ 3 / 27 = 0 := by
      nlinarith [hsyz, sq_nonneg (a ^ 2 * d - a * b * c / 3 + 2 * b ^ 3 / 27)]
    exact (mul_eq_zero.mp (by linear_combination 2 * b * hb - 27 * hQ :
      (3 * a) * (b * c - 9 * a * d) = 0)).resolve_left (mul_ne_zero (by norm_num) ha)
  · rw [hset, Set.ncard_singleton]
    exact iff_of_false (by decide) fun ⟨h0, _⟩ ↦ hneg.ne h0

/-- A real cubic ($a \neq 0$) has exactly one real root if and only if either
`cubicDisc a b c d < 0` or `b ^ 2 - 3 * a * c = 0 ∧ b * c - 9 * a * d = 0`. -/
theorem ncard_cubicRootSet_real_eq_one_iff {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    (cubicRootSet a b c d).ncard = 1 ↔
      cubicDisc a b c d < 0 ∨ (b ^ 2 - 3 * a * c = 0 ∧ b * c - 9 * a * d = 0) := by
  rcases cubicPoly_factorization_dichotomy ha b c d with
    ⟨r₁, r₂, r₃, hfac, hset⟩ | ⟨_, _, _, _, hset, _, hneg⟩
  · rw [hset, ncard_triple_eq_one_iff, cubic_triple_root_real_iff ha hfac, cubicDisc_of_factor hfac]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hlt ↦ absurd hlt (sq_nonneg _).not_gt) id⟩
  · rw [hset, Set.ncard_singleton]
    exact iff_of_true rfl (Or.inl hneg)

/-- A real cubic ($a \neq 0$) with `cubicDisc a b c d < 0` has a unique real root. -/
theorem existsUnique_mem_cubicRootSet_of_cubicDisc_neg {a : ℝ} (ha : a ≠ 0) {b c d : ℝ}
    (hΔ : cubicDisc a b c d < 0) : ∃! r : ℝ, r ∈ cubicRootSet a b c d := by
  obtain ⟨r, hr⟩ :=
    Set.ncard_eq_one.mp ((ncard_cubicRootSet_real_eq_one_iff ha b c d).mpr (.inl hΔ))
  exact ⟨r, by rw [hr]; rfl, fun y hy ↦ by rw [hr] at hy; exact Set.mem_singleton_iff.mp hy⟩

end RealCubicCardinality

section OrderedRootsAndCriticalPoints

private lemma sort_three_ne {u₁ u₂ u₃ : ℝ} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ ({u₁, u₂, u₃} : Set ℝ) = {r₁, r₂, r₃} ∧
      (X - C u₁) * (X - C u₂) * (X - C u₃) = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  have hs (x y z : ℝ) : ({u₁, u₂, u₃} : Set ℝ) = {x, y, z} ↔
      ∀ t : ℝ, (t = u₁ ∨ t = u₂ ∨ t = u₃) ↔ (t = x ∨ t = y ∨ t = z) := by
    simp only [Set.ext_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases lt_or_gt_of_ne h12 with h12 | h12 <;> rcases lt_or_gt_of_ne h13 with h13 | h13 <;>
    rcases lt_or_gt_of_ne h23 with h23 | h23
  · exact ⟨u₁, u₂, u₃, h12, h23, rfl, rfl⟩
  · exact ⟨u₁, u₃, u₂, h13, h23, (hs u₁ u₃ u₂).mpr fun t ↦ by tauto, by ring⟩
  · exfalso; linarith
  · exact ⟨u₃, u₁, u₂, h13, h12, (hs u₃ u₁ u₂).mpr fun t ↦ by tauto, by ring⟩
  · exact ⟨u₂, u₁, u₃, h12, h13, (hs u₂ u₁ u₃).mpr fun t ↦ by tauto, by ring⟩
  · exfalso; linarith
  · exact ⟨u₂, u₃, u₁, h23, h13, (hs u₂ u₃ u₁).mpr fun t ↦ by tauto, by ring⟩
  · exact ⟨u₃, u₂, u₁, h23, h12, (hs u₃ u₂ u₁).mpr fun t ↦ by tauto, by ring⟩

/-- When `a ≠ 0` and `0 < cubicDisc a b c d`, the real cubic admits three strictly ordered real
roots $r_1 < r_2 < r_3$ with `cubicRootSet a b c d = {r₁, r₂, r₃}` and split linear
factorization `C a * (X - C r₁) * (X - C r₂) * (X - C r₃)`. -/
theorem exists_ordered_roots_of_cubicDisc_pos {a : ℝ} (ha : a ≠ 0) {b c d : ℝ}
    (hΔ : 0 < cubicDisc a b c d) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ cubicRootSet a b c d = {r₁, r₂, r₃} ∧
      cubicPoly a b c d = C a * (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  rcases cubicPoly_factorization_dichotomy ha b c d with
    ⟨u₁, u₂, u₃, hfac, hset⟩ | ⟨_, _, _, _, _, _, hneg⟩
  · obtain ⟨h12, h13, h23⟩ := (ncard_triple_eq_three_iff u₁ u₂ u₃).mp
      (hset ▸ (ncard_cubicRootSet_real_eq_three_iff ha b c d).mpr hΔ)
    obtain ⟨r₁, r₂, r₃, hr12, hr23, hset', hpoly'⟩ := sort_three_ne h12 h13 h23
    refine ⟨r₁, r₂, r₃, hr12, hr23, hset.trans hset', ?_⟩
    calc cubicPoly a b c d = C a * ((X - C u₁) * (X - C u₂) * (X - C u₃)) := by rw [hfac]; ring
      _ = C a * (X - C r₁) * (X - C r₂) * (X - C r₃) := by rw [hpoly']; ring
  · exact absurd hΔ hneg.not_gt

/-- When `a ≠ 0` and `0 < cubicDisc a b c d`, the quadratic invariant $b^2 - 3 a c$ is strictly
positive. -/
theorem b_sq_sub_three_mul_pos_of_cubicDisc_pos {a : ℝ} (ha : a ≠ 0) {b c d : ℝ}
    (hΔ : 0 < cubicDisc a b c d) : 0 < b ^ 2 - 3 * a * c := by
  have hsyz := depressed_cubic_syzygy (F := ℝ) (by norm_num) a b c d
  have hpos : 0 < a ^ 2 * cubicDisc a b c d := mul_pos (sq_pos_of_ne_zero ha) hΔ
  have hcube : (a * c - b ^ 2 / 3) ^ 3 < 0 := by
    nlinarith [hsyz, hpos, sq_nonneg (a ^ 2 * d - a * b * c / 3 + 2 * b ^ 3 / 27)]
  have hlt : a * c - b ^ 2 / 3 < 0 := by nlinarith [hcube, sq_nonneg (a * c - b ^ 2 / 3)]
  linarith

private lemma cubicPoly_eq_factor_of_three_roots {a b c d r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂)
    (h23 : r₂ < r₃) (hroots : cubicRootSet a b c d = {r₁, r₂, r₃}) :
    cubicPoly a b c d = C a * (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  set q : ℝ[X] := cubicPoly a b c d - C a * (X - C r₁) * (X - C r₂) * (X - C r₃)
  have hprod := C_mul_prod_X_sub_C_eq_cubicPoly a r₁ r₂ r₃
  have hq_deg : q.natDegree ≤ 2 := natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    rcases eq_or_ne n 3 with rfl | hne3
    · simp [q, hprod]
    · simp [q, hprod, coeff_cubicPoly_of_gt _ _ _ _ (by omega : 3 < n)]
  by_contra hne
  have hq0 : q ≠ 0 := sub_ne_zero.mpr hne
  have hmem : ∀ r ∈ ({r₁, r₂, r₃} : Finset ℝ), r ∈ q.roots.toFinset := fun r hr ↦ by
    have hr_root : r ∈ cubicRootSet a b c d := by rw [hroots]; simpa using hr
    rw [mem_cubicRootSet_iff, ← evalCubic_apply, ← eval_cubicPoly] at hr_root
    have hprod0 : (C a * (X - C r₁) * (X - C r₂) * (X - C r₃)).eval r = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> simp
    rw [Multiset.mem_toFinset, mem_roots hq0, IsRoot.def]
    simp [q, hr_root, hprod0]
  have h3 : ({r₁, r₂, r₃} : Finset ℝ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12.ne, (h12.trans h23).ne]),
      Finset.card_pair h23.ne]
  exact absurd ((h3.symm.trans_le (Finset.card_le_card hmem)).trans
    ((Multiset.toFinset_card_le q.roots).trans ((card_roots' q).trans hq_deg))) (by decide)

/-- **Critical-point separation**: for $0 < a$ and ordered real roots $r_1 < r_2 < r_3$ of
`cubicPoly a b c d`, we have $0 < b^2 - 3 a c$, the two critical points
$x_{\pm} = (-b \pm \sqrt{b^2 - 3 a c}) / (3 a)$ strictly interleave the roots as
$r_1 < x_- < r_2 < x_+ < r_3$, and the cubic attains a positive local maximum at $x_-$ and a
negative local minimum at $x_+$. -/
theorem critical_points_sep_of_ordered_roots {a b c d r₁ r₂ r₃ : ℝ} (ha : 0 < a) (h12 : r₁ < r₂)
    (h23 : r₂ < r₃) (hroots : cubicRootSet a b c d = {r₁, r₂, r₃}) :
    0 < b ^ 2 - 3 * a * c ∧ r₁ < (-b - Real.sqrt (b ^ 2 - 3 * a * c)) / (3 * a) ∧
    (-b - Real.sqrt (b ^ 2 - 3 * a * c)) / (3 * a) < r₂ ∧
    r₂ < (-b + Real.sqrt (b ^ 2 - 3 * a * c)) / (3 * a) ∧
    (-b + Real.sqrt (b ^ 2 - 3 * a * c)) / (3 * a) < r₃ ∧
    0 < evalCubic a b c d ((-b - Real.sqrt (b ^ 2 - 3 * a * c)) / (3 * a)) ∧
    evalCubic a b c d ((-b + Real.sqrt (b ^ 2 - 3 * a * c)) / (3 * a)) < 0 := by
  -- Step 1: Recover the linear factorization and prove `0 < b ^ 2 - 3 * a * c`.
  have hfac := cubicPoly_eq_factor_of_three_roots h12 h23 hroots
  obtain ⟨hb, hc, _⟩ := (cubicPoly_eq_C_mul_prod_X_sub_C_iff a b c d r₁ r₂ r₃).mp hfac
  have hdisc_pos : 0 < b ^ 2 - 3 * a * c := by
    have htwo : 0 < 2 * (b ^ 2 - 3 * a * c) := by
      rw [two_mul_b_sq_sub_three_mul_ac_of_factor hfac]
      exact mul_pos (sq_pos_of_ne_zero ha.ne') (by nlinarith [h12, h23])
    linarith
  set s : ℝ := Real.sqrt (b ^ 2 - 3 * a * c)
  have hs_sq : s ^ 2 = b ^ 2 - 3 * a * c := Real.sq_sqrt hdisc_pos.le
  set x₁ : ℝ := (-b - s) / (3 * a)
  set x₂ : ℝ := (-b + s) / (3 * a)
  -- Step 2: Evaluate the derivative quadratic `3 * a * (y - x₁) * (y - x₂)` at `r₁, r₂, r₃`.
  have hderiv (y : ℝ) : 3 * a * (y - x₁) * (y - x₂) =
      a * ((y - r₁) * (y - r₂) + (y - r₁) * (y - r₃) + (y - r₂) * (y - r₃)) := by
    rw [show 3 * a * (y - x₁) * (y - x₂) = 3 * a * y ^ 2 + 2 * b * y + c by
      simp only [x₁, x₂]
      field_simp [ha.ne']
      linear_combination -hs_sq, hb, hc]
    ring
  have hd_r1 : 0 < 3 * a * (r₁ - x₁) * (r₁ - x₂) := by
    rw [hderiv r₁]
    nlinarith [ha, mul_pos_of_neg_of_neg (sub_neg.mpr h12) (sub_neg.mpr (h12.trans h23))]
  have hd_r2 : 3 * a * (r₂ - x₁) * (r₂ - x₂) < 0 := by
    rw [hderiv r₂]
    nlinarith [ha, mul_neg_of_pos_of_neg (sub_pos.mpr h12) (sub_neg.mpr h23)]
  have hd_r3 : 0 < 3 * a * (r₃ - x₁) * (r₃ - x₂) := by
    rw [hderiv r₃]
    nlinarith [ha, mul_pos (sub_pos.mpr (h12.trans h23)) (sub_pos.mpr h23)]
  -- Step 3: Deduce the strict interleaving `r₁ < x₁ < r₂ < x₂ < r₃` and extrema signs.
  have hx12 : x₁ < x₂ :=
    div_lt_div_of_pos_right (by linarith [Real.sqrt_pos.mpr hdisc_pos]) (by linarith)
  have h3a : 0 < 3 * a := by linarith
  have hmid : x₁ < r₂ ∧ r₂ < x₂ := by
    by_contra! h
    rcases lt_or_ge x₁ r₂ with hlt | hle
    · have hnonneg := mul_nonneg (mul_pos h3a (sub_pos.mpr hlt)).le (sub_nonneg.mpr (h hlt))
      linarith
    · have hnonneg := mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos h3a.le (sub_nonpos.mpr hle))
        (sub_neg.mpr (hle.trans_lt hx12)).le
      linarith
  have hr1_x1 : r₁ < x₁ := by
    by_contra! hle
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h3a.le (sub_nonneg.mpr hle))
      (sub_neg.mpr (h12.trans hmid.2)).le
    linarith
  have hx2_r3 : x₂ < r₃ := by
    by_contra! hle
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos
      (mul_pos h3a (sub_pos.mpr (hmid.1.trans h23))).le (sub_nonpos.mpr hle)
    linarith
  have heval (y : ℝ) : evalCubic a b c d y = a * (y - r₁) * (y - r₂) * (y - r₃) := by
    rw [← eval_cubicPoly, hfac]
    simp
  refine ⟨hdisc_pos, hr1_x1, hmid.1, hmid.2, hx2_r3, ?_, ?_⟩
  · rw [heval x₁, mul_assoc (a * (x₁ - r₁))]
    exact mul_pos (mul_pos ha (sub_pos.mpr hr1_x1))
      (mul_pos_of_neg_of_neg (sub_neg.mpr hmid.1) (sub_neg.mpr (hmid.1.trans h23)))
  · rw [heval x₂]
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos ha (sub_pos.mpr (h12.trans hmid.2))) (sub_pos.mpr hmid.2))
      (sub_neg.mpr hx2_r3)

/-- Combined ordered three-root extraction and critical-point separation for $0 < a$ and
$0 < \Delta_3(a, b, c, d)$. -/
theorem exists_ordered_roots_and_critical_points_of_cubicDisc_pos {a b c d : ℝ} (ha : 0 < a)
    (hΔ : 0 < cubicDisc a b c d) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ cubicRootSet a b c d = {r₁, r₂, r₃} ∧
      cubicPoly a b c d = C a * (X - C r₁) * (X - C r₂) * (X - C r₃) ∧ 0 < b ^ 2 - 3 * a * c ∧
      r₁ < (-b - Real.sqrt (b ^ 2 - 3 * a * c)) / (3 * a) ∧
      (-b - Real.sqrt (b ^ 2 - 3 * a * c)) / (3 * a) < r₂ ∧
      r₂ < (-b + Real.sqrt (b ^ 2 - 3 * a * c)) / (3 * a) ∧
      (-b + Real.sqrt (b ^ 2 - 3 * a * c)) / (3 * a) < r₃ ∧
      0 < evalCubic a b c d ((-b - Real.sqrt (b ^ 2 - 3 * a * c)) / (3 * a)) ∧
      evalCubic a b c d ((-b + Real.sqrt (b ^ 2 - 3 * a * c)) / (3 * a)) < 0 := by
  obtain ⟨r₁, r₂, r₃, h12, h23, hset, hfac⟩ := exists_ordered_roots_of_cubicDisc_pos ha.ne' hΔ
  exact ⟨r₁, r₂, r₃, h12, h23, hset, hfac, critical_points_sep_of_ordered_roots ha h12 h23 hset⟩

end OrderedRootsAndCriticalPoints

section RealCubicSignAndDoubleRoot

/-- If $0 < a$ and $d < 0$, then `cubicPoly a b c d` admits at least one strictly positive real
root. -/
theorem exists_pos_mem_cubicRootSet_of_pos_of_neg {a b c d : ℝ} (ha : 0 < a) (hd : d < 0) :
    ∃ r ∈ cubicRootSet a b c d, 0 < r := by
  rcases cubicPoly_factorization_dichotomy ha.ne' b c d with
    ⟨r₁, r₂, r₃, hfac, hset⟩ | ⟨r₁, z, _, hmap, hset, _, _⟩
  · obtain ⟨_, _, hd_eq⟩ := (cubicPoly_eq_C_mul_prod_X_sub_C_iff a b c d r₁ r₂ r₃).mp hfac
    have hm (r : ℝ) (hr : r = r₁ ∨ r = r₂ ∨ r = r₃) : r ∈ cubicRootSet a b c d := by
      rw [hset]
      rcases hr with rfl | rfl | rfl <;> simp
    by_contra! hle
    have hnonneg : 0 ≤ -a * (r₁ * r₂ * r₃) := mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr ha.le)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos
        (hle r₁ (hm r₁ (.inl rfl))) (hle r₂ (hm r₂ (.inr (.inl rfl)))))
        (hle r₃ (hm r₃ (.inr (.inr rfl)))))
    linarith
  · rw [map_cubicPoly] at hmap
    simp only [Complex.coe_algebraMap] at hmap
    obtain ⟨_, _, hdC⟩ := (cubicPoly_eq_C_mul_prod_X_sub_C_iff (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ)
      (r₁ : ℂ) z (starRingEnd ℂ z)).mp hmap
    have hd_eq : d = -a * (r₁ * (z.re ^ 2 + z.im ^ 2)) := by
      apply Complex.ofReal_injective
      rw [hdC, mul_assoc (r₁ : ℂ), Complex.mul_conj, Complex.normSq_apply]
      push_cast
      ring
    have hnorm : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
    by_contra! hle
    have hnonneg : 0 ≤ -a * (r₁ * (z.re ^ 2 + z.im ^ 2)) :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha.le)
        (mul_nonpos_of_nonpos_of_nonneg (hle r₁ (by rw [hset]; rfl)) hnorm.le)
    linarith

/-- If $0 < a$, $d < 0$, and `cubicDisc a b c d < 0`, then every real root of `cubicPoly a b c d`
is strictly positive. -/
theorem pos_of_mem_cubicRootSet_of_cubicDisc_neg {a b c d r : ℝ} (ha : 0 < a) (hd : d < 0)
    (hΔ : cubicDisc a b c d < 0) (hr : r ∈ cubicRootSet a b c d) : 0 < r := by
  obtain ⟨r₀, hr₀, hpos⟩ := exists_pos_mem_cubicRootSet_of_pos_of_neg ha hd
  obtain ⟨u, _, hu⟩ := existsUnique_mem_cubicRootSet_of_cubicDisc_neg ha.ne' hΔ
  rwa [hu r hr, ← hu r₀ hr₀]

/-- If $0 < a$, $b \le 0$, $0 \le c$, and $d < 0$, then every real root of `cubicPoly a b c d` is
strictly positive. -/
theorem pos_of_mem_cubicRootSet_of_alternating {a b c d r : ℝ} (ha : 0 < a) (hb : b ≤ 0)
    (hc : 0 ≤ c) (hd : d < 0) (hr : r ∈ cubicRootSet a b c d) : 0 < r := by
  rw [mem_cubicRootSet_iff] at hr
  by_contra! hle
  have h1 : a * r ^ 3 ≤ 0 := by
    rw [show r ^ 3 = r ^ 2 * r by ring, ← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha.le (sq_nonneg r)) hle
  have h2 : b * r ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg r)
  have h3 : c * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hle
  linarith

/-- **Explicit double-root factorization**: over any field $F$ with $2 \neq 0$, if $a \neq 0$,
`cubicDisc a b c d = 0`, and $b^2 - 3 a c \neq 0$, then `cubicPoly a b c d` factors as
$a (X - r_{\mathrm{dbl}})^2 (X - r_{\mathrm{sgl}})$ with distinct roots and
`cubicRootSet a b c d = {r_dbl, r_sgl}`. -/
theorem cubicPoly_eq_double_root_of_cubicDisc_eq_zero {F : Type*} [Field F] [NeZero (2 : F)]
    {a : F} (ha : a ≠ 0) {b c d : F} (hΔ : cubicDisc a b c d = 0)
    (hbc : b ^ 2 - 3 * a * c ≠ 0) :
    cubicPoly a b c d =
      C a * (X - C ((9 * a * d - b * c) / (2 * (b ^ 2 - 3 * a * c)))) ^ 2 *
        (X - C (-b / a - 2 * ((9 * a * d - b * c) / (2 * (b ^ 2 - 3 * a * c))))) ∧
    (9 * a * d - b * c) / (2 * (b ^ 2 - 3 * a * c)) ≠
      -b / a - 2 * ((9 * a * d - b * c) / (2 * (b ^ 2 - 3 * a * c))) ∧
    cubicRootSet a b c d =
      {(9 * a * d - b * c) / (2 * (b ^ 2 - 3 * a * c)),
       -b / a - 2 * ((9 * a * d - b * c) / (2 * (b ^ 2 - 3 * a * c)))} := by
  set r_dbl : F := (9 * a * d - b * c) / (2 * (b ^ 2 - 3 * a * c))
  set r_sgl : F := -b / a - 2 * r_dbl
  have hden : 2 * (b ^ 2 - 3 * a * c) ≠ 0 := mul_ne_zero (NeZero.ne 2) hbc
  -- Step 1: Verify `r_dbl` is a simultaneous root of the cubic and its formal derivative.
  have hder : 3 * a * r_dbl ^ 2 + 2 * b * r_dbl + c = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hden)
    rw [mul_zero]
    calc (2 * (b ^ 2 - 3 * a * c)) ^ 2 * (3 * a * r_dbl ^ 2 + 2 * b * r_dbl + c)
        = -9 * a * cubicDisc a b c d := by
          simp only [r_dbl]
          field_simp [hden]
          rw [cubicDisc_def]
          ring
      _ = 0 := by rw [hΔ, mul_zero]
  have heval : a * r_dbl ^ 3 + b * r_dbl ^ 2 + c * r_dbl + d = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hden)
    rw [mul_zero]
    calc (2 * (b ^ 2 - 3 * a * c)) ^ 3 * (a * r_dbl ^ 3 + b * r_dbl ^ 2 + c * r_dbl + d)
        = (-2 * b ^ 3 + 9 * a * b * c - 27 * a ^ 2 * d) * cubicDisc a b c d := by
          simp only [r_dbl]
          field_simp [hden]
          rw [cubicDisc_def]
          ring
      _ = 0 := by rw [hΔ, mul_zero]
  -- Step 2: Match Vieta coefficients and prove `r_dbl ≠ r_sgl`.
  have hfac3 : cubicPoly a b c d = C a * (X - C r_dbl) * (X - C r_dbl) * (X - C r_sgl) := by
    rw [cubicPoly_eq_C_mul_prod_X_sub_C_iff]
    have hrs : a * r_sgl = -b - 2 * a * r_dbl := by
      simp only [r_sgl]
      field_simp [ha]
    exact ⟨by simp only [r_sgl]; field_simp [ha]; ring,
      by linear_combination hder - 2 * r_dbl * hrs,
      by linear_combination heval - r_dbl * hder + r_dbl ^ 2 * hrs⟩
  have hne : r_dbl ≠ r_sgl := fun heq ↦ by
    obtain ⟨hb, hc, _⟩ := (cubicPoly_eq_C_mul_prod_X_sub_C_iff a b c d r_dbl r_dbl r_sgl).mp hfac3
    apply hbc
    rw [hb, hc, heq]
    ring
  exact ⟨by rw [hfac3, sq]; ring, hne, by rw [cubicRootSet_eq_triple_of_factor ha hfac3]; ext; simp⟩

/-- When $0 < a$, $d < 0$, `cubicDisc a b c d = 0`, and $b^2 - 3 a c \neq 0$, the simple root
$r_{\mathrm{sgl}} = -b / a - 2 (9 a d - b c) / (2 (b^2 - 3 a c))$ is strictly positive. -/
theorem double_root_simple_pos_of_pos_of_neg {a b c d : ℝ} (ha : 0 < a) (hd : d < 0)
    (hΔ : cubicDisc a b c d = 0) (hbc : b ^ 2 - 3 * a * c ≠ 0) :
    0 < -b / a - 2 * ((9 * a * d - b * c) / (2 * (b ^ 2 - 3 * a * c))) := by
  obtain ⟨hfac, _, _⟩ := cubicPoly_eq_double_root_of_cubicDisc_eq_zero ha.ne' hΔ hbc
  set r_dbl : ℝ := (9 * a * d - b * c) / (2 * (b ^ 2 - 3 * a * c))
  set r_sgl : ℝ := -b / a - 2 * r_dbl
  obtain ⟨_, _, hd_eq⟩ := (cubicPoly_eq_C_mul_prod_X_sub_C_iff a b c d r_dbl r_dbl r_sgl).mp
    (by rw [hfac, sq]; ring)
  by_contra! hle
  have hnonneg : 0 ≤ -a * (r_dbl * r_dbl * r_sgl) := mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr ha.le) (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg r_dbl) hle)
  linarith

/-- **Triple-root factorization**: over any field $F$ with $3 \neq 0$, if $a \neq 0$,
$b^2 - 3 a c = 0$, and $b c - 9 a d = 0$, then `cubicPoly a b c d = C a * (X - C (-b / (3 * a))) ^
3` and `cubicRootSet a b c d = {-b / (3 * a)}`. -/
theorem cubicPoly_eq_triple_root_of_eq_zero {F : Type*} [Field F] [NeZero (3 : F)]
    {a : F} (ha : a ≠ 0) {b c d : F} (hbc : b ^ 2 - 3 * a * c = 0)
    (hbd : b * c - 9 * a * d = 0) :
    cubicPoly a b c d = C a * (X - C (-b / (3 * a))) ^ 3 ∧
    cubicRootSet a b c d = {-b / (3 * a)} := by
  have h3 : (3 : F) ≠ 0 := NeZero.ne 3
  have h3a : 3 * a ≠ 0 := mul_ne_zero h3 ha
  set r : F := -b / (3 * a)
  have hfac3 : cubicPoly a b c d = C a * (X - C r) * (X - C r) * (X - C r) := by
    have hb2 : b ^ 2 = 3 * a * c := sub_eq_zero.mp hbc
    have hd_eq : 27 * a ^ 2 * d = b ^ 3 := by
      calc 27 * a ^ 2 * d = 3 * a * (9 * a * d) := by ring
        _ = 3 * a * (b * c) := by rw [← sub_eq_zero.mp hbd]
        _ = b * (3 * a * c) := by ring
        _ = b ^ 3 := by rw [← hb2]; ring
    rw [cubicPoly_eq_C_mul_prod_X_sub_C_iff]
    refine ⟨by simp only [r]; field_simp [h3a]; ring,
      mul_left_cancel₀ h3a (by simp only [r]; field_simp [h3a]; linear_combination -3 * hb2),
      mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 h3) h3a)
        (by simp only [r]; field_simp [h3a]; linear_combination hd_eq)⟩
  exact ⟨by rw [hfac3, pow_succ, sq]; ring,
    by rw [cubicRootSet_eq_triple_of_factor ha hfac3]; ext y; simp⟩

end RealCubicSignAndDoubleRoot

section RealCubicWitnesses

/-- Concrete witness for three distinct real roots: $X^3 - X$ has discriminant $4 > 0$ and root
set $\{-1, 0, 1\}$ of cardinality $3$. -/
theorem real_cubic_witness_three_roots :
    cubicPoly (1 : ℝ) 0 (-1) 0 = X ^ 3 - X ∧ cubicDisc (1 : ℝ) 0 (-1) 0 = 4 ∧
    0 < cubicDisc (1 : ℝ) 0 (-1) 0 ∧ (cubicRootSet (1 : ℝ) 0 (-1) 0).ncard = 3 ∧
    cubicRootSet (1 : ℝ) 0 (-1) 0 = {-1, 0, 1} := by
  have hd : cubicDisc (1 : ℝ) 0 (-1) 0 = 4 := by rw [cubicDisc_def]; norm_num
  refine ⟨by rw [cubicPoly_def]; simp; ring, hd, by linarith,
    (ncard_cubicRootSet_real_eq_three_iff one_ne_zero 0 (-1) 0).mpr (by linarith), ?_⟩
  ext y
  rw [mem_cubicRootSet_iff, show (1 : ℝ) * y ^ 3 + 0 * y ^ 2 + -1 * y + 0 =
    y * (y + 1) * (y - 1) by ring]
  simp [mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero, or_comm, or_left_comm, or_assoc]

/-- Concrete witness for negative discriminant: $X^3 + X$ has discriminant $-4 < 0$ and unique real
root $\{0\}$ of cardinality $1$. -/
theorem real_cubic_witness_neg_disc :
    cubicPoly (1 : ℝ) 0 1 0 = X ^ 3 + X ∧ cubicDisc (1 : ℝ) 0 1 0 = -4 ∧
    cubicDisc (1 : ℝ) 0 1 0 < 0 ∧ (cubicRootSet (1 : ℝ) 0 1 0).ncard = 1 ∧
    cubicRootSet (1 : ℝ) 0 1 0 = {0} := by
  have hd : cubicDisc (1 : ℝ) 0 1 0 = -4 := by rw [cubicDisc_def]; norm_num
  refine ⟨by rw [cubicPoly_def]; simp, hd, by linarith,
    (ncard_cubicRootSet_real_eq_one_iff one_ne_zero 0 1 0).mpr (.inl (by linarith)), ?_⟩
  ext y
  rw [mem_cubicRootSet_iff, Set.mem_singleton_iff, show (1 : ℝ) * y ^ 3 + 0 * y ^ 2 +
    1 * y + 0 = y * (y ^ 2 + 1) by ring, mul_eq_zero]
  have hpos : 0 < y ^ 2 + 1 := by positivity
  simp [hpos.ne']

/-- Concrete witness for a double root and simple root: $X^3 - X^2$ has discriminant $0$,
$b^2 - 3 a c = 1 \neq 0$, and root set $\{0, 1\}$ of cardinality $2$. -/
theorem real_cubic_witness_double_root :
    cubicPoly (1 : ℝ) (-1) 0 0 = X ^ 3 - X ^ 2 ∧ cubicDisc (1 : ℝ) (-1) 0 0 = 0 ∧
    (-1 : ℝ) ^ 2 - 3 * 1 * 0 = 1 ∧ (cubicRootSet (1 : ℝ) (-1) 0 0).ncard = 2 ∧
    cubicRootSet (1 : ℝ) (-1) 0 0 = {0, 1} := by
  have hd : cubicDisc (1 : ℝ) (-1) 0 0 = 0 := by rw [cubicDisc_def]; norm_num
  have hbc : (-1 : ℝ) ^ 2 - 3 * 1 * 0 = 1 := by norm_num
  refine ⟨by rw [cubicPoly_def]; simp; ring, hd, hbc,
    (ncard_cubicRootSet_real_eq_two_iff one_ne_zero (-1) 0 0).mpr ⟨hd, by norm_num [hbc]⟩, ?_⟩
  ext y
  rw [mem_cubicRootSet_iff, show (1 : ℝ) * y ^ 3 + -1 * y ^ 2 + 0 * y + 0 =
    y ^ 2 * (y - 1) by ring]
  simp [mul_eq_zero, sub_eq_zero]

/-- Concrete witness for a triple root: $X^3$ has discriminant $0$, $b^2 - 3 a c = 0$, and root
set $\{0\}$ of cardinality $1$. -/
theorem real_cubic_witness_triple_root :
    cubicPoly (1 : ℝ) 0 0 0 = X ^ 3 ∧ cubicDisc (1 : ℝ) 0 0 0 = 0 ∧
    (0 : ℝ) ^ 2 - 3 * 1 * 0 = 0 ∧ (cubicRootSet (1 : ℝ) 0 0 0).ncard = 1 ∧
    cubicRootSet (1 : ℝ) 0 0 0 = {0} := by
  have hd : cubicDisc (1 : ℝ) 0 0 0 = 0 := by rw [cubicDisc_def]; norm_num
  have hbc : (0 : ℝ) ^ 2 - 3 * 1 * 0 = 0 := by norm_num
  refine ⟨by rw [cubicPoly_def]; simp, hd, hbc,
    (ncard_cubicRootSet_real_eq_one_iff one_ne_zero 0 0 0).mpr (.inr ⟨hbc, by norm_num⟩), ?_⟩
  ext y
  rw [mem_cubicRootSet_iff]
  simp

/-- Concrete witness for a unique strictly positive real root: $X^3 + X - 2$ has $a = 1 > 0$,
$d = -2 < 0$, discriminant $-112 < 0$, and unique root $1 > 0$. -/
theorem real_cubic_witness_pos_root :
    cubicPoly (1 : ℝ) 0 1 (-2) = X ^ 3 + X - C 2 ∧ cubicDisc (1 : ℝ) 0 1 (-2) = -112 ∧
    cubicDisc (1 : ℝ) 0 1 (-2) < 0 ∧ (cubicRootSet (1 : ℝ) 0 1 (-2)).ncard = 1 ∧
    cubicRootSet (1 : ℝ) 0 1 (-2) = {1} ∧ ∀ r ∈ cubicRootSet (1 : ℝ) 0 1 (-2), 0 < r := by
  have hd : cubicDisc (1 : ℝ) 0 1 (-2) = -112 := by rw [cubicDisc_def]; norm_num
  have hneg : cubicDisc (1 : ℝ) 0 1 (-2) < 0 := by linarith
  refine ⟨by rw [cubicPoly_def]; simp; ring, hd, hneg,
    (ncard_cubicRootSet_real_eq_one_iff one_ne_zero 0 1 (-2)).mpr (.inl hneg), ?_,
    fun r hr ↦ pos_of_mem_cubicRootSet_of_cubicDisc_neg one_pos (by norm_num) hneg hr⟩
  ext y
  rw [mem_cubicRootSet_iff, Set.mem_singleton_iff, show (1 : ℝ) * y ^ 3 + 0 * y ^ 2 +
    1 * y + -2 = (y - 1) * ((y + 1 / 2) ^ 2 + 7 / 4) by ring, mul_eq_zero, sub_eq_zero]
  have hpos : 0 < (y + 1 / 2) ^ 2 + 7 / 4 := by positivity
  exact ⟨fun h ↦ h.resolve_right hpos.ne', fun hy ↦ Or.inl hy⟩

end RealCubicWitnesses

end Polynomial
