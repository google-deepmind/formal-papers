module

public import PaperLib.NumberTheory.QSeries.JacobiThetaZ

import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Borwein Cubic Theta Series and Cubic Decomposition

This module defines the Borwein cubic theta series $a(q)$ and $c_0(q) = q^{-1/3} c(q)$ together
with the three $z \bmod 3$ components $S_0(z, q), S_1(z, q), S_2(z, q)$ of $\Theta(z, q)^3$, and
proves their elementary series identities over arbitrary commutative rings:

1. **Borwein's cubic theta decomposition (`PowerSeries.thetaZ_cube_eq`)**:
   $\Theta(z, q)^3 = a(q) S_0(z, q) + c_0(q)\bigl(S_1(z, q) + S_2(z, q)\bigr)$.
2. **$3$-dissection and parity of $a(q)$**:
   $a(q) = a(q^3) + 2 q\,c_0(q^3)$ (`PowerSeries.borweinCubicA_three_dissect`), $2 \mid [q^n]a(q)$
   for $n \ge 1$ (`PowerSeries.even_coeff_borweinCubicA`), and $a(q) = 1$ in
   $(\mathbb{Z}/2\mathbb{Z})[\![q]\!]$ (`PowerSeries.borweinCubicA_zmod_two`).

## Main declarations

* `PowerSeries.cubicLatticePoints`, `PowerSeries.cubicLatticePoints_def`,
  `PowerSeries.mem_cubicLatticePoints`: finite set of hexagonal ($A_2$) lattice representations
  $j^2 + j k + k^2 = n$.
* `PowerSeries.borweinCubicA`, `PowerSeries.borweinCubicA_def`,
  `PowerSeries.coeff_borweinCubicA`, `PowerSeries.coeff_borweinCubicA_eq_card`,
  `PowerSeries.constantCoeff_borweinCubicA`, `PowerSeries.map_borweinCubicA`,
  `PowerSeries.isUnit_borweinCubicA`, `PowerSeries.hasSum_borweinCubicA`,
  `PowerSeries.borweinCubicA_eq_tsum`, `PowerSeries.borweinCubicA_low_coeffs`.
* `PowerSeries.borweinCubicCZero`, `PowerSeries.borweinCubicS0`,
  `PowerSeries.borweinCubicS1`, `PowerSeries.borweinCubicS2`.
* `PowerSeries.coeffZ_borweinCubicS0`, `PowerSeries.coeffZ_borweinCubicS1`,
  `PowerSeries.coeffZ_borweinCubicS2`.
* `PowerSeries.borweinCubicA_three_dissect`, `PowerSeries.even_coeff_borweinCubicA`,
  `PowerSeries.borweinCubicA_zmod_two`.
* `PowerSeries.thetaZ_cube_eq`.

## References

* Manjil P. Saikia, *Generalized Frobenius Partitions Modulo Powers of $2$*, arXiv:2609.11813
  (2026) (source licensed under CC0 1.0).
-/

public section

namespace PowerSeries

open scoped PowerSeries.WithPiTopology

section Definitions

private lemma two_dvd_int_mul_succ_b (r : ℤ) : 2 ∣ r * (r + 1) := by
  rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma int_tri_nonneg_b (r : ℤ) : 0 ≤ r * (r + 1) / 2 := by
  rcases le_or_gt 0 r with hr | hr
  · exact Int.ediv_nonneg (by positivity) (by omega)
  · exact Int.ediv_nonneg (by nlinarith) (by omega)

private lemma mem_Icc_of_tri_le_b {r : ℤ} {n : ℕ} (h : r * (r + 1) / 2 ≤ (n : ℤ)) :
    r ∈ Finset.Icc (-(n : ℤ) - 1) n := by
  have h2 := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b r)
  have hmul : r * (r + 1) ≤ 2 * (n : ℤ) := by linarith
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  rw [Finset.mem_Icc]
  constructor <;> by_contra hlt <;> nlinarith

private lemma hexQuad_coord_bound {n : ℕ} {x : ℤ} (h : 3 * x ^ 2 ≤ 4 * (n : ℤ)) :
    -(2 * (n : ℤ)) ≤ x ∧ x ≤ 2 * (n : ℤ) := by
  constructor <;> by_contra hlt <;> push Not at hlt
  · have hle : x ≤ -(2 * (n : ℤ)) - 1 := by omega
    have hsq : (2 * (n : ℤ) + 1) ^ 2 ≤ x ^ 2 := by nlinarith
    nlinarith
  · have hge : 2 * (n : ℤ) + 1 ≤ x := by omega
    have hsq : (2 * (n : ℤ) + 1) ^ 2 ≤ x ^ 2 := by nlinarith
    nlinarith

private lemma borwein_shifted_bound {m k : ℤ} {n : ℕ}
    (h : m ^ 2 + m * k + k ^ 2 + m + k ≤ (n : ℤ)) :
    m ∈ Finset.Icc (-2 * (n : ℤ) - 1) (2 * n + 1) ∧
      k ∈ Finset.Icc (-2 * (n : ℤ) - 1) (2 * n + 1) := by
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have hid : (m + k + 1) ^ 2 + m ^ 2 + k ^ 2 ≤ 2 * (n : ℤ) + 1 := by linarith
  have hm_sq : m ^ 2 ≤ (2 * (n : ℤ) + 1) ^ 2 := by nlinarith
  have hk_sq : k ^ 2 ≤ (2 * (n : ℤ) + 1) ^ 2 := by nlinarith
  rw [Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private lemma borwein_quad_nonneg (m k : ℤ) : 0 ≤ m ^ 2 + m * k + k ^ 2 := by
  have h : 0 ≤ (2 * m + k) ^ 2 + 3 * k ^ 2 := by positivity
  linarith

private lemma borwein_shifted_nonneg (m k : ℤ) : 0 ≤ m ^ 2 + m * k + k ^ 2 + m + k := by
  have h : 1 ≤ (m + k + 1) ^ 2 + m ^ 2 + k ^ 2 := by
    by_cases hm : m = 0 <;> by_cases hk : k = 0
    · subst hm hk; decide
    · have : k ≤ -1 ∨ 1 ≤ k := by omega
      rcases this with hk' | hk' <;> nlinarith
    · have : m ≤ -1 ∨ 1 ≤ m := by omega
      rcases this with hm' | hm' <;> nlinarith
    · have : m ≤ -1 ∨ 1 ≤ m := by omega
      rcases this with hm' | hm' <;> nlinarith
  linarith

private lemma two_dvd_s1 (k : ℤ) : 2 ∣ (3 * k + 2) * (k + 1) := by
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨(3 * j + 1) * (2 * j + 1), by ring⟩
  · exact ⟨(6 * j + 5) * (j + 1), by ring⟩

private lemma two_dvd_s2 (k : ℤ) : 2 ∣ (3 * k + 4) * (k + 1) := by
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨(3 * j + 2) * (2 * j + 1), by ring⟩
  · exact ⟨(6 * j + 7) * (j + 1), by ring⟩

private lemma mem_Icc_of_s1_le {k : ℤ} {n : ℕ} (h : (3 * k + 2) * (k + 1) / 2 ≤ (n : ℤ)) :
    k ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1) := by
  have h2 := Int.mul_ediv_cancel' (two_dvd_s1 k)
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  rw [Finset.mem_Icc]
  constructor <;> by_contra hlt <;> nlinarith

private lemma mem_Icc_of_s2_le {k : ℤ} {n : ℕ} (h : (3 * k + 4) * (k + 1) / 2 ≤ (n : ℤ)) :
    k ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1) := by
  have h2 := Int.mul_ediv_cancel' (two_dvd_s2 k)
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  rw [Finset.mem_Icc]
  constructor <;> by_contra hlt <;> nlinarith

private lemma int_s1_nonneg (k : ℤ) : 0 ≤ (3 * k + 2) * (k + 1) / 2 := by
  rcases le_or_gt 0 k with hk | hk
  · exact Int.ediv_nonneg (by positivity) (by omega)
  · exact Int.ediv_nonneg (by nlinarith) (by omega)

private lemma int_s2_nonneg (k : ℤ) : 0 ≤ (3 * k + 4) * (k + 1) / 2 := by
  rcases le_or_gt 0 k with hk | hk
  · exact Int.ediv_nonneg (by positivity) (by omega)
  · have hk2 : k = -1 ∨ k ≤ -2 := by omega
    rcases hk2 with rfl | hk2
    · decide
    · exact Int.ediv_nonneg (by nlinarith) (by omega)

private lemma laurent_coeff_finset_sum_b {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → LaurentPolynomial R) (m : ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      add_apply, ih]

/-- The finite set of integer lattice points $(j, k) \in \mathbb{Z}^2$ satisfying
$j^2 + j k + k^2 = n$. -/
@[expose] def cubicLatticePoints (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) ×ˢ
    Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))).filter
      fun p ↦ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = (n : ℤ)

/-- Explicit unfolding of `PowerSeries.cubicLatticePoints`. -/
theorem cubicLatticePoints_def (n : ℕ) :
    cubicLatticePoints n =
      (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) ×ˢ
        Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))).filter
          fun p ↦ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = (n : ℤ) := rfl

/-- Membership characterization for `PowerSeries.cubicLatticePoints`. -/
@[simp, grind =]
theorem mem_cubicLatticePoints {n : ℕ} {p : ℤ × ℤ} :
    p ∈ cubicLatticePoints n ↔ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = (n : ℤ) := by
  rw [cubicLatticePoints_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · refine hexQuad_coord_bound ?_
    have h4 : 4 * (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) = (2 * p.2 + p.1) ^ 2 + 3 * p.1 ^ 2 := by ring
    nlinarith [sq_nonneg (2 * p.2 + p.1)]
  · refine hexQuad_coord_bound ?_
    have h4 : 4 * (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) = (2 * p.1 + p.2) ^ 2 + 3 * p.2 ^ 2 := by ring
    nlinarith [sq_nonneg (2 * p.1 + p.2)]

private lemma cubicLatticePoints_zero_card : (cubicLatticePoints 0).card = 1 := by decide

private lemma cubicLatticePoints_one_card : (cubicLatticePoints 1).card = 6 := by decide

private lemma cubicLatticePoints_two_card : (cubicLatticePoints 2).card = 0 := by decide

private lemma cubicLatticePoints_three_card : (cubicLatticePoints 3).card = 6 := by decide

private lemma cubicLatticePoints_four_card : (cubicLatticePoints 4).card = 6 := by decide

/-- Borwein's cubic theta function $a(q) = \sum_{m, n \in \mathbb{Z}} q^{m^2 + m n + n^2}$. -/
@[expose] noncomputable def borweinCubicA (R : Type*) [Semiring R] : R⟦X⟧ :=
  mk fun n ↦
    ∑ m ∈ Finset.Icc (-2 * (n : ℤ)) (2 * n),
      ∑ k ∈ Finset.Icc (-2 * (n : ℤ)) (2 * n),
        if m ^ 2 + m * k + k ^ 2 = (n : ℤ) then 1 else 0

lemma borweinCubicA_def (R : Type*) [Semiring R] :
    borweinCubicA R = mk fun n ↦
      ∑ m ∈ Finset.Icc (-2 * (n : ℤ)) (2 * n),
        ∑ k ∈ Finset.Icc (-2 * (n : ℤ)) (2 * n),
          if m ^ 2 + m * k + k ^ 2 = (n : ℤ) then 1 else 0 := rfl

@[simp, grind =] lemma coeff_borweinCubicA (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (borweinCubicA R) =
      ∑ m ∈ Finset.Icc (-2 * (n : ℤ)) (2 * n),
        ∑ k ∈ Finset.Icc (-2 * (n : ℤ)) (2 * n),
          if m ^ 2 + m * k + k ^ 2 = (n : ℤ) then 1 else 0 := coeff_mk n _

/-- The $n$-th coefficient of `borweinCubicA R` equals the number of hexagonal lattice points
$(j, k) \in \mathbb{Z}^2$ with $j^2 + j k + k^2 = n$, cast to `R`. -/
lemma coeff_borweinCubicA_eq_card (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (borweinCubicA R) = ((cubicLatticePoints n).card : R) := by
  symm
  rw [cubicLatticePoints_def, Finset.card_filter, Nat.cast_sum, Finset.sum_product,
    coeff_borweinCubicA, show -(2 * (n : ℤ)) = -2 * (n : ℤ) by ring]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

@[simp, grind =] lemma constantCoeff_borweinCubicA (R : Type*) [Semiring R] :
    constantCoeff (borweinCubicA R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_borweinCubicA_eq_card,
    cubicLatticePoints_zero_card, Nat.cast_one]

lemma map_borweinCubicA {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map φ (borweinCubicA R) = borweinCubicA S := by
  ext n
  rw [coeff_map, coeff_borweinCubicA_eq_card, coeff_borweinCubicA_eq_card, map_natCast]

/-- `borweinCubicA R` is a unit in `R⟦X⟧` over any commutative ring `R`. -/
theorem isUnit_borweinCubicA (R : Type*) [CommRing R] : IsUnit (borweinCubicA R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_borweinCubicA]
  exact isUnit_one

/-- Unconditional bilateral lattice sum for `borweinCubicA R` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_borweinCubicA (R : Type*) [Semiring R] [TopologicalSpace R] :
    HasSum (fun p : ℤ × ℤ ↦ (X : R⟦X⟧) ^ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).natAbs)
      (borweinCubicA R) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  have hsum : ∑ p ∈ cubicLatticePoints n,
      coeff n ((X : R⟦X⟧) ^ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).natAbs) =
      coeff n (borweinCubicA R) := by
    rw [coeff_borweinCubicA_eq_card]
    calc
      ∑ p ∈ cubicLatticePoints n,
          coeff n ((X : R⟦X⟧) ^ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).natAbs)
        = ∑ _p ∈ cubicLatticePoints n, (1 : R) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [mem_cubicLatticePoints] at hp
          rw [hp, Int.natAbs_natCast, coeff_X_pow_self]
      _ = ((cubicLatticePoints n).card : R) := by simp
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun p hp ↦ ?_
  rw [coeff_X_pow]
  have hne : n ≠ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).natAbs := by
    intro heq
    apply hp
    rw [mem_cubicLatticePoints]
    have hnn := borwein_quad_nonneg p.1 p.2
    have hcast : ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).natAbs : ℤ) =
        p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := Int.natAbs_of_nonneg hnn
    omega
  simp [hne]

/-- `tsum` representation of `borweinCubicA R` in `PowerSeries.WithPiTopology`. -/
theorem borweinCubicA_eq_tsum (R : Type*) [Semiring R] [TopologicalSpace R] [T2Space R] :
    borweinCubicA R =
      ∑' p : ℤ × ℤ, (X : R⟦X⟧) ^ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).natAbs :=
  (hasSum_borweinCubicA R).tsum_eq.symm

/-- Initial coefficients of `borweinCubicA R`: $[X^0, \dots, X^4]\,a(X) = (1, 6, 0, 6, 6)$. -/
theorem borweinCubicA_low_coeffs (R : Type*) [Semiring R] :
    coeff 0 (borweinCubicA R) = 1 ∧ coeff 1 (borweinCubicA R) = 6 ∧
      coeff 2 (borweinCubicA R) = 0 ∧ coeff 3 (borweinCubicA R) = 6 ∧
      coeff 4 (borweinCubicA R) = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_borweinCubicA_eq_card, cubicLatticePoints_zero_card]; norm_num
  · rw [coeff_borweinCubicA_eq_card, cubicLatticePoints_one_card]; norm_num
  · rw [coeff_borweinCubicA_eq_card, cubicLatticePoints_two_card]; norm_num
  · rw [coeff_borweinCubicA_eq_card, cubicLatticePoints_three_card]; norm_num
  · rw [coeff_borweinCubicA_eq_card, cubicLatticePoints_four_card]; norm_num

/-- Normalized Borwein cubic theta series
$c_0(q) = \sum_{m, n \in \mathbb{Z}} q^{m^2 + m n + n^2 + m + n} = q^{-1/3} c(q)$. -/
@[expose] noncomputable def borweinCubicCZero (R : Type*) [Semiring R] : R⟦X⟧ :=
  mk fun n ↦
    ∑ m ∈ Finset.Icc (-2 * (n : ℤ) - 1) (2 * n + 1),
      ∑ k ∈ Finset.Icc (-2 * (n : ℤ) - 1) (2 * n + 1),
        if m ^ 2 + m * k + k ^ 2 + m + k = (n : ℤ) then 1 else 0

lemma borweinCubicCZero_def (R : Type*) [Semiring R] :
    borweinCubicCZero R = mk fun n ↦
      ∑ m ∈ Finset.Icc (-2 * (n : ℤ) - 1) (2 * n + 1),
        ∑ k ∈ Finset.Icc (-2 * (n : ℤ) - 1) (2 * n + 1),
          if m ^ 2 + m * k + k ^ 2 + m + k = (n : ℤ) then 1 else 0 := rfl

@[simp, grind =] lemma coeff_borweinCubicCZero (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (borweinCubicCZero R) =
      ∑ m ∈ Finset.Icc (-2 * (n : ℤ) - 1) (2 * n + 1),
        ∑ k ∈ Finset.Icc (-2 * (n : ℤ) - 1) (2 * n + 1),
          if m ^ 2 + m * k + k ^ 2 + m + k = (n : ℤ) then 1 else 0 := coeff_mk n _

@[simp, grind =] lemma constantCoeff_borweinCubicCZero (R : Type*) [Semiring R] :
    constantCoeff (borweinCubicCZero R) = 3 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_borweinCubicCZero]
  have h : (∑ m ∈ Finset.Icc (-2 * ((0 : ℕ) : ℤ) - 1) (2 * (0 : ℕ) + 1),
      ∑ k ∈ Finset.Icc (-2 * ((0 : ℕ) : ℤ) - 1) (2 * (0 : ℕ) + 1),
        if m ^ 2 + m * k + k ^ 2 + m + k = ((0 : ℕ) : ℤ) then (1 : ℕ) else 0) = 3 := by
    decide
  simpa using congrArg (Nat.cast : ℕ → R) h

lemma map_borweinCubicCZero {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map φ (borweinCubicCZero R) = borweinCubicCZero S := by
  ext n; simp only [coeff_map, coeff_borweinCubicCZero, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- Component $S_0(z, q) = \Theta(z^3, q^3) = \sum_{k \in \mathbb{Z}} z^{3k} q^{3k(k+1)/2}$. -/
@[expose] noncomputable def borweinCubicS0 (R : Type*) [CommRing R] :
    (LaurentPolynomial R)⟦X⟧ :=
  map (laurentMulPow R 3) (expand 3 (NeZero.ne 3) (thetaZ R))

lemma borweinCubicS0_def (R : Type*) [CommRing R] :
    borweinCubicS0 R = map (laurentMulPow R 3) (expand 3 (NeZero.ne 3) (thetaZ R)) := rfl

/-- Component $S_1(z, q) = \sum_{k \in \mathbb{Z}} z^{3k+1} q^{(3k+2)(k+1)/2}$. -/
@[expose] noncomputable def borweinCubicS1 (R : Type*) [Semiring R] : (LaurentPolynomial R)⟦X⟧ :=
  mk fun n ↦
    ∑ k ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
      if (3 * k + 2) * (k + 1) / 2 = (n : ℤ) then LaurentPolynomial.T (3 * k + 1) else 0

lemma borweinCubicS1_def (R : Type*) [Semiring R] :
    borweinCubicS1 R = mk fun n ↦
      ∑ k ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
        if (3 * k + 2) * (k + 1) / 2 = (n : ℤ) then LaurentPolynomial.T (3 * k + 1) else 0 := rfl

/-- Component $S_2(z, q) = \sum_{k \in \mathbb{Z}} z^{3k+2} q^{(3k+4)(k+1)/2}$. -/
@[expose] noncomputable def borweinCubicS2 (R : Type*) [Semiring R] : (LaurentPolynomial R)⟦X⟧ :=
  mk fun n ↦
    ∑ k ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
      if (3 * k + 4) * (k + 1) / 2 = (n : ℤ) then LaurentPolynomial.T (3 * k + 2) else 0

lemma borweinCubicS2_def (R : Type*) [Semiring R] :
    borweinCubicS2 R = mk fun n ↦
      ∑ k ∈ Finset.Icc (-(n : ℤ) - 2) (n + 1),
        if (3 * k + 4) * (k + 1) / 2 = (n : ℤ) then LaurentPolynomial.T (3 * k + 2) else 0 := rfl

lemma coeff_coeff_borweinCubicS0 {R : Type*} [CommRing R] (n : ℕ) (r : ℤ) :
    (coeff n (borweinCubicS0 R)).coeff r =
      if 3 ∣ (n : ℤ) ∧ 3 ∣ r ∧ (r / 3) * (r / 3 + 1) / 2 = (n : ℤ) / 3 then 1 else 0 := by
  rw [borweinCubicS0_def, coeff_map]
  by_cases hn : 3 ∣ n
  · obtain ⟨q, rfl⟩ := hn
    rw [coeff_expand_mul]
    have hq_dvd : (3 : ℤ) ∣ (3 * q : ℕ) := ⟨q, by push_cast; ring⟩
    by_cases hr : 3 ∣ r
    · obtain ⟨k, rfl⟩ := hr
      have hk_dvd : (3 : ℤ) ∣ 3 * k := ⟨k, rfl⟩
      have hk3 : 3 * k / 3 = k := by omega
      have hq3 : ((3 * q : ℕ) : ℤ) / 3 = q := by omega
      have hcs :
          (laurentMulPow R 3 (coeff q (thetaZ R))).coeff (3 * k) =
            (coeff q (thetaZ R)).coeff k := by
        rw [thetaZ_def, coeff_mk, map_sum, laurent_coeff_finset_sum_b,
          laurent_coeff_finset_sum_b]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · rw [laurentMulPow_T, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
          have hiff : 3 * k = j * 3 ↔ k = j := by omega
          rw [if_congr hiff rfl rfl]
        · simp
      rw [hcs, coeff_coeff_thetaZ]
      simp only [hq_dvd, hk_dvd, hk3, hq3, true_and]
    · have hzero : (laurentMulPow R 3 (coeff q (thetaZ R))).coeff r = 0 := by
        rw [thetaZ_def, coeff_mk, map_sum, laurent_coeff_finset_sum_b]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs
        · rw [laurentMulPow_T, LaurentPolynomial.T_apply]
          simp [show r ≠ j * 3 from fun h ↦ hr ⟨j, by omega⟩]
        · rfl
      rw [hzero]; split_ifs with h
      · exact False.elim (hr h.2.1)
      · rfl
  · rw [coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hn, map_zero,
      AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
    split_ifs with h
    · exact False.elim (hn (Int.natCast_dvd_natCast.mp h.1))
    · rfl

lemma coeff_coeff_borweinCubicS1 {R : Type*} [Semiring R] (n : ℕ) (r : ℤ) :
    (coeff n (borweinCubicS1 R)).coeff r =
      if r % 3 = 1 ∧ (3 * ((r - 1) / 3) + 2) * ((r - 1) / 3 + 1) / 2 = (n : ℤ) then 1 else 0 := by
  rw [borweinCubicS1_def, coeff_mk, laurent_coeff_finset_sum_b]
  by_cases hr : r % 3 = 1 ∧ (3 * ((r - 1) / 3) + 2) * ((r - 1) / 3 + 1) / 2 = (n : ℤ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]; set k : ℤ := (r - 1) / 3
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr.2), LaurentPolynomial.T_apply,
        ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    · intro j _ hjk; split_ifs
      · rw [LaurentPolynomial.T_apply]; simp [show r ≠ 3 * j + 1 by omega]
      · rfl
    · intro hkmem; exact False.elim (hkmem (mem_Icc_of_s1_le (le_of_eq hr.2)))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hj
    · rw [LaurentPolynomial.T_apply]; split_ifs with heq
      · exact False.elim (hr ⟨by omega,
          show (3 * ((r - 1) / 3) + 2) * ((r - 1) / 3 + 1) / 2 = (n : ℤ) by
            rw [show (r - 1) / 3 = j by omega]; exact hj⟩)
      · rfl
    · rfl

lemma coeff_coeff_borweinCubicS2 {R : Type*} [Semiring R] (n : ℕ) (r : ℤ) :
    (coeff n (borweinCubicS2 R)).coeff r =
      if r % 3 = 2 ∧ (3 * ((r - 2) / 3) + 4) * ((r - 2) / 3 + 1) / 2 = (n : ℤ) then 1 else 0 := by
  rw [borweinCubicS2_def, coeff_mk, laurent_coeff_finset_sum_b]
  by_cases hr : r % 3 = 2 ∧ (3 * ((r - 2) / 3) + 4) * ((r - 2) / 3 + 1) / 2 = (n : ℤ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]; set k : ℤ := (r - 2) / 3
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr.2), LaurentPolynomial.T_apply,
        ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    · intro j _ hjk; split_ifs
      · rw [LaurentPolynomial.T_apply]; simp [show r ≠ 3 * j + 2 by omega]
      · rfl
    · intro hkmem; exact False.elim (hkmem (mem_Icc_of_s2_le (le_of_eq hr.2)))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hj
    · rw [LaurentPolynomial.T_apply]; split_ifs with heq
      · exact False.elim (hr ⟨by omega,
          show (3 * ((r - 2) / 3) + 4) * ((r - 2) / 3 + 1) / 2 = (n : ℤ) by
            rw [show (r - 2) / 3 = j by omega]; exact hj⟩)
      · rfl
    · rfl

lemma coeffZ_borweinCubicS0 {R : Type*} [CommRing R] (k : ℤ) :
    laurentCoeffZ (3 * k) (borweinCubicS0 R) = X ^ (3 * (k * (k + 1) / 2).toNat) := by
  ext n; rw [coeff_coeffZ, coeff_coeff_borweinCubicS0, coeff_X_pow]
  have hk0 := int_tri_nonneg_b k
  have hk_dvd : (3 : ℤ) ∣ 3 * k := ⟨k, rfl⟩
  have hk3 : 3 * k / 3 = k := by omega
  set t : ℤ := k * (k + 1) / 2
  have ht0 : 0 ≤ t := hk0
  have hiff : (3 ∣ (n : ℤ) ∧ 3 ∣ 3 * k ∧ (3 * k / 3) * (3 * k / 3 + 1) / 2 = (n : ℤ) / 3) ↔
      3 * t.toNat = n := by
    rw [hk3]; change (3 ∣ (n : ℤ) ∧ 3 ∣ 3 * k ∧ t = (n : ℤ) / 3) ↔ 3 * t.toNat = n
    omega
  rw [if_congr hiff rfl rfl]
  split_ifs with h1 h2 h2 <;> [rfl; exact False.elim (h2 h1.symm);
    exact False.elim (h1 h2.symm); rfl]

lemma coeffZ_borweinCubicS1 {R : Type*} [Semiring R] (k : ℤ) :
    laurentCoeffZ (3 * k + 1) (borweinCubicS1 R) = X ^ ((3 * k + 2) * (k + 1) / 2).toNat := by
  ext n; rw [coeff_coeffZ, coeff_coeff_borweinCubicS1, coeff_X_pow]
  have hk0 := int_s1_nonneg k
  have hiff : ((3 * k + 1) % 3 = 1 ∧
      (3 * ((3 * k + 1 - 1) / 3) + 2) * ((3 * k + 1 - 1) / 3 + 1) / 2 = (n : ℤ)) ↔
      ((3 * k + 2) * (k + 1) / 2).toNat = n := by
    have hm : (3 * k + 1) % 3 = 1 := by omega
    have hq : (3 * k + 1 - 1) / 3 = k := by omega
    rw [hm, hq]; simp only [true_and]; omega
  rw [if_congr hiff rfl rfl]
  split_ifs with h1 h2 h2 <;> [rfl; exact False.elim (h2 h1.symm);
    exact False.elim (h1 h2.symm); rfl]

lemma coeffZ_borweinCubicS2 {R : Type*} [Semiring R] (k : ℤ) :
    laurentCoeffZ (3 * k + 2) (borweinCubicS2 R) = X ^ ((3 * k + 4) * (k + 1) / 2).toNat := by
  ext n; rw [coeff_coeffZ, coeff_coeff_borweinCubicS2, coeff_X_pow]
  have hk0 := int_s2_nonneg k
  have hiff : ((3 * k + 2) % 3 = 2 ∧
      (3 * ((3 * k + 2 - 2) / 3) + 4) * ((3 * k + 2 - 2) / 3 + 1) / 2 = (n : ℤ)) ↔
      ((3 * k + 4) * (k + 1) / 2).toNat = n := by
    have hm : (3 * k + 2) % 3 = 2 := by omega
    have hq : (3 * k + 2 - 2) / 3 = k := by omega
    rw [hm, hq]; simp only [true_and]; omega
  rw [if_congr hiff rfl rfl]
  split_ifs with h1 h2 h2 <;> [rfl; exact False.elim (h2 h1.symm);
    exact False.elim (h1 h2.symm); rfl]

lemma coeffZ_borweinCubicS0_of_not_dvd {R : Type*} [CommRing R] {r : ℤ} (hr : ¬ 3 ∣ r) :
    laurentCoeffZ r (borweinCubicS0 R) = 0 := by
  apply coeffZ_eq_zero_of_forall; intro n
  rw [coeff_coeff_borweinCubicS0]; split_ifs with h
  · exact False.elim (hr h.2.1)
  · rfl

lemma coeffZ_borweinCubicS1_of_mod_ne {R : Type*} [Semiring R] {r : ℤ} (hr : r % 3 ≠ 1) :
    laurentCoeffZ r (borweinCubicS1 R) = 0 := by
  apply coeffZ_eq_zero_of_forall; intro n
  rw [coeff_coeff_borweinCubicS1]; split_ifs with h
  · exact False.elim (hr h.1)
  · rfl

lemma coeffZ_borweinCubicS2_of_mod_ne {R : Type*} [Semiring R] {r : ℤ} (hr : r % 3 ≠ 2) :
    laurentCoeffZ r (borweinCubicS2 R) = 0 := by
  apply coeffZ_eq_zero_of_forall; intro n
  rw [coeff_coeff_borweinCubicS2]; split_ifs with h
  · exact False.elim (hr h.1)
  · rfl

lemma coeff_borweinCubicS0_mod_three {R : Type*} [CommRing R] (n : ℕ) (r : ℤ)
    (hr : (coeff n (borweinCubicS0 R)).coeff r ≠ 0) : r % 3 = 0 := by
  rw [coeff_coeff_borweinCubicS0] at hr; split_ifs at hr with h
  · exact Int.emod_eq_zero_of_dvd h.2.1
  · exact False.elim (hr rfl)

lemma coeff_borweinCubicS1_mod_three {R : Type*} [Semiring R] (n : ℕ) (r : ℤ)
    (hr : (coeff n (borweinCubicS1 R)).coeff r ≠ 0) : r % 3 = 1 := by
  rw [coeff_coeff_borweinCubicS1] at hr; split_ifs at hr with h
  · exact h.1
  · exact False.elim (hr rfl)

lemma coeff_borweinCubicS2_mod_three {R : Type*} [Semiring R] (n : ℕ) (r : ℤ)
    (hr : (coeff n (borweinCubicS2 R)).coeff r ≠ 0) : r % 3 = 2 := by
  rw [coeff_coeff_borweinCubicS2] at hr; split_ifs at hr with h
  · exact h.1
  · exact False.elim (hr rfl)

@[simp] lemma constantTermZ_borweinCubicS0 {R : Type*} [CommRing R] :
    constantTermZ (borweinCubicS0 R) = 1 := by
  change laurentCoeffZ 0 (borweinCubicS0 R) = 1
  simpa using coeffZ_borweinCubicS0 (R := R) 0

@[simp] lemma constantTermZ_borweinCubicS1 {R : Type*} [Semiring R] :
    constantTermZ (borweinCubicS1 R) = 0 :=
  coeffZ_borweinCubicS1_of_mod_ne (by decide)

@[simp] lemma constantTermZ_borweinCubicS2 {R : Type*} [Semiring R] :
    constantTermZ (borweinCubicS2 R) = 0 :=
  coeffZ_borweinCubicS2_of_mod_ne (by decide)

lemma map_borweinCubicS0 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map (AddMonoidAlgebra.mapRingHom ℤ φ) (borweinCubicS0 R) = borweinCubicS0 S := by
  ext n r; rw [coeff_map, AddMonoidAlgebra.coeff_mapRingHom]
  change φ ((coeff n (borweinCubicS0 R)).coeff r) = (coeff n (borweinCubicS0 S)).coeff r
  simp only [coeff_coeff_borweinCubicS0]; split_ifs <;> simp

lemma map_borweinCubicS1 {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map (AddMonoidAlgebra.mapRingHom ℤ φ) (borweinCubicS1 R) = borweinCubicS1 S := by
  ext n r; rw [coeff_map, AddMonoidAlgebra.coeff_mapRingHom]
  change φ ((coeff n (borweinCubicS1 R)).coeff r) = (coeff n (borweinCubicS1 S)).coeff r
  simp only [coeff_coeff_borweinCubicS1]; split_ifs <;> simp

lemma map_borweinCubicS2 {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map (AddMonoidAlgebra.mapRingHom ℤ φ) (borweinCubicS2 R) = borweinCubicS2 S := by
  ext n r; rw [coeff_map, AddMonoidAlgebra.coeff_mapRingHom]
  change φ ((coeff n (borweinCubicS2 R)).coeff r) = (coeff n (borweinCubicS2 S)).coeff r
  simp only [coeff_coeff_borweinCubicS2]; split_ifs <;> simp

end Definitions

/-! ### Three-Dissection and Parity of $a(q)$ -/

section ThreeDissectionAndParity

private def borweinCZeroSet (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-2 * (n : ℤ) - 1) (2 * n + 1) ×ˢ
    Finset.Icc (-2 * (n : ℤ) - 1) (2 * n + 1)).filter
    fun p ↦ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 + p.1 + p.2 = (n : ℤ)

private lemma coeff_borweinCubicCZero_eq_card (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (borweinCubicCZero R) = ((borweinCZeroSet n).card : R) := by
  symm
  rw [borweinCZeroSet, Finset.card_filter, Nat.cast_sum, Finset.sum_product,
    coeff_borweinCubicCZero]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma borwein_quad_emod_three (m k : ℤ) :
    (m ^ 2 + m * k + k ^ 2) % 3 = (m - k) ^ 2 % 3 := by
  rw [show m ^ 2 + m * k + k ^ 2 = (m - k) ^ 2 + 3 * (m * k) by ring,
    Int.add_mul_emod_self_left]

private lemma sq_emod_three_ne_two (x : ℤ) : x ^ 2 % 3 ≠ 2 := by
  set q : ℤ := x / 3
  have hx : x = 3 * q + x % 3 := by omega
  have hr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hr with h | h | h
  · have hexp : x ^ 2 = 3 * (3 * q ^ 2) := by rw [hx, h]; ring
    omega
  · have hexp : x ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by rw [hx, h]; ring
    omega
  · have hexp : x ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by rw [hx, h]; ring
    omega

private lemma emod_three_eq_zero_of_sq_emod_three {x : ℤ} (h : x ^ 2 % 3 = 0) :
    x % 3 = 0 := by
  set q : ℤ := x / 3
  have hx : x = 3 * q + x % 3 := by omega
  have hr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hr with hr0 | hr1 | hr2
  · exact hr0
  · have hexp : x ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by rw [hx, hr1]; ring
    omega
  · have hexp : x ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by rw [hx, hr2]; ring
    omega

private lemma emod_three_ne_zero_of_sq_emod_three_eq_one {x : ℤ} (h : x ^ 2 % 3 = 1) :
    x % 3 = 1 ∨ x % 3 = 2 := by
  have hr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hr with hr0 | hr1 | hr2
  · exfalso
    have hx : x = 3 * (x / 3) := by omega
    rw [hx, show (3 * (x / 3)) ^ 2 = 3 * (3 * (x / 3) ^ 2) by ring, Int.mul_emod_right] at h
    omega
  · exact Or.inl hr1
  · exact Or.inr hr2

/-- **$3$-dissection of Borwein's cubic theta function $a(q)$**:
$a(q) = a(q^3) + 2 q\,c_0(q^3)$. -/
theorem borweinCubicA_three_dissect (R : Type*) [CommRing R] :
    borweinCubicA R =
      expand 3 (NeZero.ne 3) (borweinCubicA R) +
        2 • (X * expand 3 (NeZero.ne 3) (borweinCubicCZero R)) := by
  ext n
  rw [map_add, two_nsmul, map_add (coeff n), coeff_borweinCubicA_eq_card]
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hn0 | hn1 | hn2
  · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q := ⟨n / 3, by omega⟩
    have hX : coeff (3 * q) (X * expand 3 (NeZero.ne 3) (borweinCubicCZero R)) = 0 := by
      rcases q with _ | q'
      · rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
      · rw [show 3 * (q' + 1) = (3 * q' + 2) + 1 by omega, coeff_succ_X_mul]
        exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ (by omega)
    rw [coeff_expand_mul, coeff_borweinCubicA_eq_card, hX, add_zero, add_zero]
    congr 1
    refine Finset.card_nbij' (fun p ↦ ((p.1 + 2 * p.2) / 3, (p.1 - p.2) / 3))
      (fun uv ↦ (uv.1 + 2 * uv.2, uv.1 - uv.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, mem_cubicLatticePoints] at hp ⊢
      have hsq : (p.1 - p.2) ^ 2 % 3 = 0 := by
        rw [← borwein_quad_emod_three, hp]; omega
      have hrem : (p.1 - p.2) % 3 = 0 := emod_three_eq_zero_of_sq_emod_three hsq
      have hrem2 : (p.1 + 2 * p.2) % 3 = 0 := by omega
      set u : ℤ := (p.1 + 2 * p.2) / 3
      set v : ℤ := (p.1 - p.2) / 3
      have hp1 : p.1 = u + 2 * v := by omega
      have hp2 : p.2 = u - v := by omega
      have h3 : 3 * (u ^ 2 + u * v + v ^ 2) = p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by
        rw [hp1, hp2]; ring
      change u ^ 2 + u * v + v ^ 2 = (q : ℤ)
      omega
    · intro uv huv
      rw [Finset.mem_coe, mem_cubicLatticePoints] at huv ⊢
      dsimp only
      push_cast; nlinarith
    · intro p hp
      rw [Finset.mem_coe, mem_cubicLatticePoints] at hp
      have hsq : (p.1 - p.2) ^ 2 % 3 = 0 := by
        rw [← borwein_quad_emod_three, hp]; omega
      have hrem : (p.1 - p.2) % 3 = 0 := emod_three_eq_zero_of_sq_emod_three hsq
      ext <;> dsimp only <;> omega
    · intro uv _; ext <;> dsimp only <;> omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 1 := ⟨n / 3, by omega⟩
    have hA : coeff (3 * q + 1) (expand 3 (NeZero.ne 3) (borweinCubicA R)) = 0 :=
      coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ (by omega)
    have hX : coeff (3 * q + 1) (X * expand 3 (NeZero.ne 3) (borweinCubicCZero R)) =
        coeff q (borweinCubicCZero R) := by
      rw [coeff_succ_X_mul, coeff_expand_mul]
    rw [hA, zero_add, hX, coeff_borweinCubicCZero_eq_card]
    have hsplit : (cubicLatticePoints (3 * q + 1)).card =
        ((cubicLatticePoints (3 * q + 1)).filter fun p ↦ (p.1 - p.2) % 3 = 1).card +
          ((cubicLatticePoints (3 * q + 1)).filter fun p ↦ ¬ (p.1 - p.2) % 3 = 1).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hc1 : ((cubicLatticePoints (3 * q + 1)).filter fun p ↦ (p.1 - p.2) % 3 = 1).card =
        (borweinCZeroSet q).card := by
      refine Finset.card_nbij' (fun p ↦ ((p.1 + 2 * p.2 - 1) / 3, (p.1 - p.2 - 1) / 3))
        (fun uv ↦ (1 + uv.1 + 2 * uv.2, uv.1 - uv.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter, mem_cubicLatticePoints] at hp
        rw [Finset.mem_coe, borweinCZeroSet, Finset.mem_filter, Finset.mem_product]
        obtain ⟨hq, hrem⟩ := hp
        set u : ℤ := (p.1 + 2 * p.2 - 1) / 3
        set v : ℤ := (p.1 - p.2 - 1) / 3
        have hp1 : p.1 = 1 + u + 2 * v := by omega
        have hp2 : p.2 = u - v := by omega
        have huv : u ^ 2 + u * v + v ^ 2 + u + v = (q : ℤ) := by
          have h3 : 3 * (u ^ 2 + u * v + v ^ 2 + u + v) + 1 =
              p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by rw [hp1, hp2]; ring
          omega
        have hb := borwein_shifted_bound (le_of_eq huv)
        exact ⟨⟨hb.1, hb.2⟩, huv⟩
      · intro uv huv
        rw [Finset.mem_coe, borweinCZeroSet, Finset.mem_filter] at huv
        rw [Finset.mem_coe, Finset.mem_filter, mem_cubicLatticePoints]
        obtain ⟨_, hq⟩ := huv
        dsimp only
        exact ⟨by push_cast; nlinarith, by omega⟩
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter] at hp
        ext <;> dsimp only <;> omega
      · intro uv _; ext <;> dsimp only <;> omega
    have hc2 : ((cubicLatticePoints (3 * q + 1)).filter fun p ↦ ¬ (p.1 - p.2) % 3 = 1).card =
        ((cubicLatticePoints (3 * q + 1)).filter fun p ↦ (p.1 - p.2) % 3 = 1).card := by
      refine Finset.card_nbij' (fun p ↦ (-p.1, -p.2)) (fun p ↦ (-p.1, -p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter, mem_cubicLatticePoints] at hp ⊢
        obtain ⟨hq, hne⟩ := hp
        have hsq : (p.1 - p.2) ^ 2 % 3 = 1 := by
          rw [← borwein_quad_emod_three, hq]; omega
        rcases emod_three_ne_zero_of_sq_emod_three_eq_one hsq with h1 | h2
        · exact False.elim (hne h1)
        · dsimp only
          exact ⟨by nlinarith, by omega⟩
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter, mem_cubicLatticePoints] at hp ⊢
        obtain ⟨hq, h1⟩ := hp
        dsimp only
        exact ⟨by nlinarith, by omega⟩
      · intro p _; ext <;> simp
      · intro p _; ext <;> simp
    rw [hsplit, hc2, hc1, Nat.cast_add]
  · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 2 := ⟨n / 3, by omega⟩
    have hA : coeff (3 * q + 2) (expand 3 (NeZero.ne 3) (borweinCubicA R)) = 0 :=
      coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ (by omega)
    have hX : coeff (3 * q + 2) (X * expand 3 (NeZero.ne 3) (borweinCubicCZero R)) = 0 := by
      rw [show 3 * q + 2 = (3 * q + 1) + 1 by omega, coeff_succ_X_mul]
      exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ (by omega)
    have hempty : cubicLatticePoints (3 * q + 2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [mem_cubicLatticePoints] at hp
      have hsq : (p.1 - p.2) ^ 2 % 3 = 2 := by
        rw [← borwein_quad_emod_three, hp]; omega
      exact sq_emod_three_ne_two _ hsq
    rw [hempty, Finset.card_empty, Nat.cast_zero, hA, hX, add_zero, add_zero]

/-- For every $n \ge 1$, the coefficient $[q^n]a(q)$ in $\mathbb{Z}$ is even. -/
theorem even_coeff_borweinCubicA {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℤ) ∣ coeff n (borweinCubicA ℤ) := by
  rw [coeff_borweinCubicA_eq_card]
  have hsplit : (cubicLatticePoints n).card =
      ((cubicLatticePoints n).filter fun p ↦ 0 < p.1 ∨ (p.1 = 0 ∧ 0 < p.2)).card +
        ((cubicLatticePoints n).filter fun p ↦ ¬ (0 < p.1 ∨ (p.1 = 0 ∧ 0 < p.2))).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have heq : ((cubicLatticePoints n).filter fun p ↦ ¬ (0 < p.1 ∨ (p.1 = 0 ∧ 0 < p.2))).card =
      ((cubicLatticePoints n).filter fun p ↦ 0 < p.1 ∨ (p.1 = 0 ∧ 0 < p.2)).card := by
    refine Finset.card_nbij' (fun p ↦ (-p.1, -p.2)) (fun p ↦ (-p.1, -p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, mem_cubicLatticePoints] at hp ⊢
      obtain ⟨hq, hnot⟩ := hp
      have hnz : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
        by_contra h0; push Not at h0
        rw [h0.1, h0.2] at hq; simp at hq; omega
      dsimp only
      exact ⟨by nlinarith, by omega⟩
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, mem_cubicLatticePoints] at hp ⊢
      obtain ⟨hq, hpos⟩ := hp
      dsimp only
      exact ⟨by nlinarith, by omega⟩
    · intro p _; ext <;> simp
    · intro p _; ext <;> simp
  rw [hsplit, heq, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
  exact dvd_mul_right 2 _

/-- In $(\mathbb{Z}/2\mathbb{Z})[\![q]\!]$, Borwein's cubic theta function collapses to $1$. -/
@[simp] theorem borweinCubicA_zmod_two : borweinCubicA (ZMod 2) = 1 := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_borweinCubicA, map_one]
  · obtain ⟨k, hk⟩ := even_coeff_borweinCubicA (Nat.succ_pos n)
    rw [← map_borweinCubicA (Int.castRingHom (ZMod 2)), coeff_map, eq_intCast, hk,
      Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul,
      coeff_one, ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero n))]

end ThreeDissectionAndParity

/-! ### Borwein's Cubic Decomposition $\Theta^3 = a S_0 + c_0 (S_1 + S_2)$ -/

section CubicDecomposition

private lemma coeff_coeff_thetaZ_sq_b {R : Type*} [Semiring R] (n : ℕ) (r : ℤ) :
    (coeff n (thetaZ R ^ 2)).coeff r =
      ∑ a ∈ Finset.Icc (-(n : ℤ) - 1) n, ∑ b ∈ Finset.Icc (-(n : ℤ) - 1) n,
        if a + b = r ∧ a * (a + 1) / 2 + b * (b + 1) / 2 = (n : ℤ) then 1 else 0 := by
  rw [sq, coeff_mul, laurent_coeff_finset_sum_b]
  have hwiden : ∀ x ∈ Finset.antidiagonal n,
      ((coeff x.1 (thetaZ R)) * (coeff x.2 (thetaZ R))).coeff r =
        ∑ a ∈ Finset.Icc (-(n : ℤ) - 1) n, ∑ b ∈ Finset.Icc (-(n : ℤ) - 1) n,
          if a + b = r ∧ a * (a + 1) / 2 = (x.1 : ℤ) ∧ b * (b + 1) / 2 = (x.2 : ℤ)
          then (1 : R) else 0 := by
    intro x hx
    have hx1 : x.1 ≤ n := (Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_right x.1 x.2)
    have hx2 : x.2 ≤ n := (Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_left x.2 x.1)
    rw [thetaZ_def, coeff_mk, coeff_mk, Finset.sum_mul, laurent_coeff_finset_sum_b]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
        Finset.Icc (-(x.1 : ℤ) - 1) x.1 ⊆ Finset.Icc (-(n : ℤ) - 1) n)]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, laurent_coeff_finset_sum_b]
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
          Finset.Icc (-(x.2 : ℤ) - 1) x.2 ⊆ Finset.Icc (-(n : ℤ) - 1) n)]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases ha : a * (a + 1) / 2 = (x.1 : ℤ) <;>
          by_cases hb : b * (b + 1) / 2 = (x.2 : ℤ)
        · simp only [ha, hb, ↓reduceIte, and_true]
          rw [← LaurentPolynomial.T_add, LaurentPolynomial.T_apply, if_congr eq_comm rfl rfl]
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
      · intro b _ hb; split_ifs with hb_eq
        · exact False.elim (hb (mem_Icc_of_tri_le_b (le_of_eq hb_eq.2.2)))
        · rfl
    · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with ha_eq
      · exact False.elim (ha (mem_Icc_of_tri_le_b (le_of_eq ha_eq.2.1)))
      · rfl
  rw [Finset.sum_congr rfl hwiden, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hsum : a + b = r ∧ a * (a + 1) / 2 + b * (b + 1) / 2 = (n : ℤ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hsum)]
    have ha0 := int_tri_nonneg_b a; have hb0 := int_tri_nonneg_b b
    set u : ℕ := (a * (a + 1) / 2).toNat
    set v : ℕ := (b * (b + 1) / 2).toNat
    have huv : (u, v) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (by omega)
    rw [Finset.sum_eq_single (u, v)]
    · dsimp only
      have hc : a + b = r ∧ a * (a + 1) / 2 = (u : ℤ) ∧ b * (b + 1) / 2 = (v : ℤ) :=
        ⟨hsum.1, by omega, by omega⟩
      exact ite_eq_left_of_eq_true _ _ (eq_true hc)
    · intro x _ hx; split_ifs with h1
      · exfalso; apply hx; ext <;> omega
      · rfl
    · intro hmem; exact False.elim (hmem huv)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hsum)]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    split_ifs with h1
    · exfalso; apply hsum
      have hxn := Finset.mem_antidiagonal.mp hx
      exact ⟨h1.1, by omega⟩
    · rfl

private def thetaCubeSet (n : ℕ) (r : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ) - 1) n ×ˢ
    (Finset.Icc (-(n : ℤ) - 1) n ×ˢ Finset.Icc (-(n : ℤ) - 1) n)).filter
    fun p ↦ p.1 + p.2.1 + p.2.2 = r ∧
      p.1 * (p.1 + 1) / 2 + p.2.1 * (p.2.1 + 1) / 2 + p.2.2 * (p.2.2 + 1) / 2 = (n : ℤ)

private lemma coeff_coeff_thetaZ_cube_eq_card {R : Type*} [Semiring R] (n : ℕ) (r : ℤ) :
    (coeff n (thetaZ R ^ 3)).coeff r = ((thetaCubeSet n r).card : R) := by
  rw [pow_succ, coeff_mul, laurent_coeff_finset_sum_b]
  have hwiden : ∀ x ∈ Finset.antidiagonal n,
      (coeff x.1 (thetaZ R ^ 2) * coeff x.2 (thetaZ R)).coeff r =
        ∑ a ∈ Finset.Icc (-(n : ℤ) - 1) n, ∑ b ∈ Finset.Icc (-(n : ℤ) - 1) n,
          ∑ c ∈ Finset.Icc (-(n : ℤ) - 1) n,
            if a + b + c = r ∧ a * (a + 1) / 2 + b * (b + 1) / 2 = (x.1 : ℤ) ∧
                c * (c + 1) / 2 = (x.2 : ℤ)
            then (1 : R) else 0 := by
    intro x hx
    have hx1 : x.1 ≤ n := (Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_right x.1 x.2)
    have hx2 : x.2 ≤ n := (Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_left x.2 x.1)
    have htheta : coeff x.2 (thetaZ R) =
        ∑ r ∈ Finset.Icc (-(x.2 : ℤ) - 1) x.2,
          if r * (r + 1) / 2 = (x.2 : ℤ) then LaurentPolynomial.T r else 0 := by
      rw [thetaZ_def, coeff_mk]
    rw [htheta, Finset.mul_sum, laurent_coeff_finset_sum_b]
    have hswap : (∑ a ∈ Finset.Icc (-(n : ℤ) - 1) n, ∑ b ∈ Finset.Icc (-(n : ℤ) - 1) n,
          ∑ c ∈ Finset.Icc (-(n : ℤ) - 1) n,
            if a + b + c = r ∧ a * (a + 1) / 2 + b * (b + 1) / 2 = (x.1 : ℤ) ∧
                c * (c + 1) / 2 = (x.2 : ℤ) then (1 : R) else 0) =
          ∑ c ∈ Finset.Icc (-(n : ℤ) - 1) n,
            ∑ a ∈ Finset.Icc (-(n : ℤ) - 1) n, ∑ b ∈ Finset.Icc (-(n : ℤ) - 1) n,
              if a + b + c = r ∧ a * (a + 1) / 2 + b * (b + 1) / 2 = (x.1 : ℤ) ∧
                  c * (c + 1) / 2 = (x.2 : ℤ) then (1 : R) else 0 := by
      calc _ = ∑ a ∈ Finset.Icc (-(n : ℤ) - 1) n, ∑ c ∈ Finset.Icc (-(n : ℤ) - 1) n,
            ∑ b ∈ Finset.Icc (-(n : ℤ) - 1) n, _ :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
        Finset.Icc (-(x.2 : ℤ) - 1) x.2 ⊆ Finset.Icc (-(n : ℤ) - 1) n)]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : c * (c + 1) / 2 = (x.2 : ℤ)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), LaurentPolynomial.coeff_mul_T,
          coeff_coeff_thetaZ_sq_b]
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
            Finset.Icc (-(x.1 : ℤ) - 1) x.1 ⊆ Finset.Icc (-(n : ℤ) - 1) n)]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
              Finset.Icc (-(x.1 : ℤ) - 1) x.1 ⊆ Finset.Icc (-(n : ℤ) - 1) n)]
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hiff : (a + b = r - c ∧ a * (a + 1) / 2 + b * (b + 1) / 2 = (x.1 : ℤ)) ↔
                (a + b + c = r ∧ a * (a + 1) / 2 + b * (b + 1) / 2 = (x.1 : ℤ) ∧
                  c * (c + 1) / 2 = (x.2 : ℤ)) := by
              simp [hc]; omega
            rw [if_congr hiff rfl rfl]
          · intro b _ hb; split_ifs with h1
            · exfalso; apply hb; exact mem_Icc_of_tri_le_b (by have := int_tri_nonneg_b a; omega)
            · rfl
        · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ ?_
          split_ifs with h1
          · exfalso; apply ha; exact mem_Icc_of_tri_le_b (by have := int_tri_nonneg_b b; omega)
          · rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), mul_zero,
          AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
        symm; refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨_, _, h⟩; exact hc h))]
    · intro c _ hc; refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with h1
      · exact False.elim (hc (mem_Icc_of_tri_le_b (le_of_eq h1.2.2)))
      · rfl
  rw [Finset.sum_congr rfl hwiden]
  have hsum : (∑ x ∈ Finset.antidiagonal n,
      ∑ a ∈ Finset.Icc (-(n : ℤ) - 1) n, ∑ b ∈ Finset.Icc (-(n : ℤ) - 1) n,
        ∑ c ∈ Finset.Icc (-(n : ℤ) - 1) n,
          if a + b + c = r ∧ a * (a + 1) / 2 + b * (b + 1) / 2 = (x.1 : ℤ) ∧
              c * (c + 1) / 2 = (x.2 : ℤ) then (1 : R) else 0) =
      ∑ a ∈ Finset.Icc (-(n : ℤ) - 1) n, ∑ b ∈ Finset.Icc (-(n : ℤ) - 1) n,
        ∑ c ∈ Finset.Icc (-(n : ℤ) - 1) n,
          if a + b + c = r ∧
              a * (a + 1) / 2 + b * (b + 1) / 2 + c * (c + 1) / 2 = (n : ℤ)
          then (1 : R) else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hcond : a + b + c = r ∧
        a * (a + 1) / 2 + b * (b + 1) / 2 + c * (c + 1) / 2 = (n : ℤ)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      have h0a := int_tri_nonneg_b a; have h0b := int_tri_nonneg_b b
      have h0c := int_tri_nonneg_b c
      set u : ℕ := (a * (a + 1) / 2 + b * (b + 1) / 2).toNat
      set v : ℕ := (c * (c + 1) / 2).toNat
      have huv : (u, v) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (by omega)
      rw [Finset.sum_eq_single (u, v)]
      · dsimp only
        have hc : a + b + c = r ∧ a * (a + 1) / 2 + b * (b + 1) / 2 = (u : ℤ) ∧
            c * (c + 1) / 2 = (v : ℤ) := ⟨hcond.1, by omega, by omega⟩
        exact ite_eq_left_of_eq_true _ _ (eq_true hc)
      · intro x _ hx; split_ifs with h1
        · exfalso; apply hx; ext <;> omega
        · rfl
      · intro hmem; exact False.elim (hmem huv)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      split_ifs with h1
      · exfalso; apply hcond
        have hxn := Finset.mem_antidiagonal.mp hx
        exact ⟨h1.1, by omega⟩
      · rfl
  rw [hsum]; symm
  rw [thetaCubeSet, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_product]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- **Borwein's cubic theta decomposition**:
$\Theta(z, q)^3 = a(q) S_0(z, q) + c_0(q)\bigl(S_1(z, q) + S_2(z, q)\bigr)$. -/
theorem thetaZ_cube_eq (R : Type*) [CommRing R] :
    thetaZ R ^ 3 =
      map LaurentPolynomial.C (borweinCubicA R) * borweinCubicS0 R +
        map LaurentPolynomial.C (borweinCubicCZero R) *
          (borweinCubicS1 R + borweinCubicS2 R) := by
  ext n r
  rw [← coeff_coeffZ, ← coeff_coeffZ, coeffZ_add, coeffZ_map_C_mul, mul_add, coeffZ_add,
    coeffZ_map_C_mul, coeffZ_map_C_mul, coeff_coeffZ, coeff_coeff_thetaZ_cube_eq_card]
  have hr_mod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hr_mod with hr0 | hr1 | hr2
  · obtain ⟨k, rfl⟩ : ∃ k, r = 3 * k := ⟨r / 3, by omega⟩
    rw [coeffZ_borweinCubicS0, coeffZ_borweinCubicS1_of_mod_ne (by omega),
      coeffZ_borweinCubicS2_of_mod_ne (by omega)]
    simp only [mul_zero, add_zero, coeff_mul_X_pow']
    set t : ℕ := 3 * (k * (k + 1) / 2).toNat
    have ht : (t : ℤ) = 3 * (k * (k + 1) / 2) := by
      have hk0 := int_tri_nonneg_b k; omega
    split_ifs with hle
    · rw [coeff_borweinCubicA_eq_card]; congr 1
      refine Finset.card_nbij' (fun p ↦ (p.1 - k, p.2.1 - k))
        (fun mj ↦ (k + mj.1, k + mj.2, k - mj.1 - mj.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, thetaCubeSet, Finset.mem_filter] at hp
        rw [Finset.mem_coe, mem_cubicLatticePoints]
        obtain ⟨_, hsum, htri⟩ := hp
        set m : ℤ := p.1 - k; set j : ℤ := p.2.1 - k
        have hpa : p.1 = k + m := by omega
        have hpb : p.2.1 = k + j := by omega
        have hpc : p.2.2 = k - m - j := by omega
        have h2a := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.1)
        have h2b := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.2.1)
        have h2c := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.2.2)
        have h2k := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b k)
        have hid : 2 * (p.1 * (p.1 + 1) / 2 + p.2.1 * (p.2.1 + 1) / 2 +
            p.2.2 * (p.2.2 + 1) / 2) =
            3 * (k * (k + 1)) + 2 * (m ^ 2 + m * j + j ^ 2) := by
          rw [mul_add, mul_add, h2a, h2b, h2c, hpa, hpb, hpc]; ring
        change m ^ 2 + m * j + j ^ 2 = ((n - t : ℕ) : ℤ)
        omega
      · intro mj hmj
        rw [Finset.mem_coe, mem_cubicLatticePoints] at hmj
        rw [Finset.mem_coe, thetaCubeSet, Finset.mem_filter, Finset.mem_product,
          Finset.mem_product]
        have h2a := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b (k + mj.1))
        have h2b := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b (k + mj.2))
        have h2c := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b (k - mj.1 - mj.2))
        have h2k := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b k)
        have hid : (k + mj.1) * (k + mj.1 + 1) / 2 + (k + mj.2) * (k + mj.2 + 1) / 2 +
            (k - mj.1 - mj.2) * (k - mj.1 - mj.2 + 1) / 2 = (n : ℤ) := by
          have hid2 : (k + mj.1) * (k + mj.1 + 1) + (k + mj.2) * (k + mj.2 + 1) +
              (k - mj.1 - mj.2) * (k - mj.1 - mj.2 + 1) =
              3 * (k * (k + 1)) + 2 * (mj.1 ^ 2 + mj.1 * mj.2 + mj.2 ^ 2) := by ring
          omega
        have h0a := int_tri_nonneg_b (k + mj.1)
        have h0b := int_tri_nonneg_b (k + mj.2)
        have h0c := int_tri_nonneg_b (k - mj.1 - mj.2)
        dsimp only
        exact ⟨⟨mem_Icc_of_tri_le_b (by omega), mem_Icc_of_tri_le_b (by omega),
          mem_Icc_of_tri_le_b (by omega)⟩, by omega, hid⟩
      · intro p hp
        rw [Finset.mem_coe, thetaCubeSet, Finset.mem_filter] at hp
        ext <;> dsimp only <;> omega
      · intro mj _; ext <;> dsimp only <;> omega
    · have hempty : thetaCubeSet n (3 * k) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        rw [thetaCubeSet, Finset.mem_filter] at hp
        obtain ⟨_, hsum, htri⟩ := hp
        set m : ℤ := p.1 - k; set j : ℤ := p.2.1 - k
        have hpa : p.1 = k + m := by omega
        have hpb : p.2.1 = k + j := by omega
        have hpc : p.2.2 = k - m - j := by omega
        have h2a := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.1)
        have h2b := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.2.1)
        have h2c := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.2.2)
        have h2k := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b k)
        have hid : 2 * (p.1 * (p.1 + 1) / 2 + p.2.1 * (p.2.1 + 1) / 2 +
            p.2.2 * (p.2.2 + 1) / 2) =
            3 * (k * (k + 1)) + 2 * (m ^ 2 + m * j + j ^ 2) := by
          rw [mul_add, mul_add, h2a, h2b, h2c, hpa, hpb, hpc]; ring
        have hnn := borwein_quad_nonneg m j
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, r = 3 * k + 1 := ⟨r / 3, by omega⟩
    rw [coeffZ_borweinCubicS0_of_not_dvd (by omega), coeffZ_borweinCubicS1,
      coeffZ_borweinCubicS2_of_mod_ne (by omega)]
    simp only [mul_zero, zero_add, add_zero, coeff_mul_X_pow']
    set t : ℕ := ((3 * k + 2) * (k + 1) / 2).toNat
    have ht : (t : ℤ) = (3 * k + 2) * (k + 1) / 2 := by
      have hk0 := int_s1_nonneg k; omega
    split_ifs with hle
    · rw [coeff_borweinCubicCZero_eq_card]; congr 1
      refine Finset.card_nbij' (fun p ↦ (k - p.1, k - p.2.1))
        (fun uv ↦ (k - uv.1, k - uv.2, k + 1 + uv.1 + uv.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, thetaCubeSet, Finset.mem_filter] at hp
        rw [Finset.mem_coe, borweinCZeroSet, Finset.mem_filter, Finset.mem_product]
        obtain ⟨_, hsum, htri⟩ := hp
        set u : ℤ := k - p.1; set v : ℤ := k - p.2.1
        have hpa : p.1 = k - u := by omega
        have hpb : p.2.1 = k - v := by omega
        have hpc : p.2.2 = k + 1 + u + v := by omega
        have h2a := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.1)
        have h2b := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.2.1)
        have h2c := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.2.2)
        have h2k := Int.mul_ediv_cancel' (two_dvd_s1 k)
        have hid : 2 * (p.1 * (p.1 + 1) / 2 + p.2.1 * (p.2.1 + 1) / 2 +
            p.2.2 * (p.2.2 + 1) / 2) =
            (3 * k + 2) * (k + 1) + 2 * (u ^ 2 + u * v + v ^ 2 + u + v) := by
          rw [mul_add, mul_add, h2a, h2b, h2c, hpa, hpb, hpc]; ring
        have hq : u ^ 2 + u * v + v ^ 2 + u + v = ((n - t : ℕ) : ℤ) := by omega
        have hb := borwein_shifted_bound (le_of_eq hq)
        exact ⟨⟨hb.1, hb.2⟩, hq⟩
      · intro uv huv
        rw [Finset.mem_coe, borweinCZeroSet, Finset.mem_filter] at huv
        rw [Finset.mem_coe, thetaCubeSet, Finset.mem_filter, Finset.mem_product,
          Finset.mem_product]
        obtain ⟨_, hq⟩ := huv
        have h2a := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b (k - uv.1))
        have h2b := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b (k - uv.2))
        have h2c := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b (k + 1 + uv.1 + uv.2))
        have h2k := Int.mul_ediv_cancel' (two_dvd_s1 k)
        have hid : (k - uv.1) * (k - uv.1 + 1) / 2 + (k - uv.2) * (k - uv.2 + 1) / 2 +
            (k + 1 + uv.1 + uv.2) * (k + 1 + uv.1 + uv.2 + 1) / 2 = (n : ℤ) := by
          have hid2 : (k - uv.1) * (k - uv.1 + 1) + (k - uv.2) * (k - uv.2 + 1) +
              (k + 1 + uv.1 + uv.2) * (k + 1 + uv.1 + uv.2 + 1) =
              (3 * k + 2) * (k + 1) +
                2 * (uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2 + uv.1 + uv.2) := by ring
          omega
        have h0a := int_tri_nonneg_b (k - uv.1)
        have h0b := int_tri_nonneg_b (k - uv.2)
        have h0c := int_tri_nonneg_b (k + 1 + uv.1 + uv.2)
        dsimp only
        exact ⟨⟨mem_Icc_of_tri_le_b (by omega), mem_Icc_of_tri_le_b (by omega),
          mem_Icc_of_tri_le_b (by omega)⟩, by omega, hid⟩
      · intro p hp
        rw [Finset.mem_coe, thetaCubeSet, Finset.mem_filter] at hp
        ext <;> dsimp only <;> omega
      · intro uv _; ext <;> dsimp only <;> omega
    · have hempty : thetaCubeSet n (3 * k + 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        rw [thetaCubeSet, Finset.mem_filter] at hp
        obtain ⟨_, hsum, htri⟩ := hp
        set u : ℤ := k - p.1; set v : ℤ := k - p.2.1
        have hpa : p.1 = k - u := by omega
        have hpb : p.2.1 = k - v := by omega
        have hpc : p.2.2 = k + 1 + u + v := by omega
        have h2a := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.1)
        have h2b := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.2.1)
        have h2c := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.2.2)
        have h2k := Int.mul_ediv_cancel' (two_dvd_s1 k)
        have hid : 2 * (p.1 * (p.1 + 1) / 2 + p.2.1 * (p.2.1 + 1) / 2 +
            p.2.2 * (p.2.2 + 1) / 2) =
            (3 * k + 2) * (k + 1) + 2 * (u ^ 2 + u * v + v ^ 2 + u + v) := by
          rw [mul_add, mul_add, h2a, h2b, h2c, hpa, hpb, hpc]; ring
        have hnn := borwein_shifted_nonneg u v
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, r = 3 * k + 2 := ⟨r / 3, by omega⟩
    rw [coeffZ_borweinCubicS0_of_not_dvd (by omega),
      coeffZ_borweinCubicS1_of_mod_ne (by omega), coeffZ_borweinCubicS2]
    simp only [mul_zero, zero_add, coeff_mul_X_pow']
    set t : ℕ := ((3 * k + 4) * (k + 1) / 2).toNat
    have ht : (t : ℤ) = (3 * k + 4) * (k + 1) / 2 := by
      have hk0 := int_s2_nonneg k; omega
    split_ifs with hle
    · rw [coeff_borweinCubicCZero_eq_card]; congr 1
      refine Finset.card_nbij' (fun p ↦ (p.1 - k - 1, p.2.1 - k - 1))
        (fun uv ↦ (k + 1 + uv.1, k + 1 + uv.2, k - uv.1 - uv.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, thetaCubeSet, Finset.mem_filter] at hp
        rw [Finset.mem_coe, borweinCZeroSet, Finset.mem_filter, Finset.mem_product]
        obtain ⟨_, hsum, htri⟩ := hp
        set u : ℤ := p.1 - k - 1; set v : ℤ := p.2.1 - k - 1
        have hpa : p.1 = k + 1 + u := by omega
        have hpb : p.2.1 = k + 1 + v := by omega
        have hpc : p.2.2 = k - u - v := by omega
        have h2a := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.1)
        have h2b := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.2.1)
        have h2c := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.2.2)
        have h2k := Int.mul_ediv_cancel' (two_dvd_s2 k)
        have hid : 2 * (p.1 * (p.1 + 1) / 2 + p.2.1 * (p.2.1 + 1) / 2 +
            p.2.2 * (p.2.2 + 1) / 2) =
            (3 * k + 4) * (k + 1) + 2 * (u ^ 2 + u * v + v ^ 2 + u + v) := by
          rw [mul_add, mul_add, h2a, h2b, h2c, hpa, hpb, hpc]; ring
        have hq : u ^ 2 + u * v + v ^ 2 + u + v = ((n - t : ℕ) : ℤ) := by omega
        have hb := borwein_shifted_bound (le_of_eq hq)
        exact ⟨⟨hb.1, hb.2⟩, hq⟩
      · intro uv huv
        rw [Finset.mem_coe, borweinCZeroSet, Finset.mem_filter] at huv
        rw [Finset.mem_coe, thetaCubeSet, Finset.mem_filter, Finset.mem_product,
          Finset.mem_product]
        obtain ⟨_, hq⟩ := huv
        have h2a := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b (k + 1 + uv.1))
        have h2b := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b (k + 1 + uv.2))
        have h2c := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b (k - uv.1 - uv.2))
        have h2k := Int.mul_ediv_cancel' (two_dvd_s2 k)
        have hid : (k + 1 + uv.1) * (k + 1 + uv.1 + 1) / 2 +
            (k + 1 + uv.2) * (k + 1 + uv.2 + 1) / 2 +
            (k - uv.1 - uv.2) * (k - uv.1 - uv.2 + 1) / 2 = (n : ℤ) := by
          have hid2 : (k + 1 + uv.1) * (k + 1 + uv.1 + 1) +
              (k + 1 + uv.2) * (k + 1 + uv.2 + 1) +
              (k - uv.1 - uv.2) * (k - uv.1 - uv.2 + 1) =
              (3 * k + 4) * (k + 1) +
                2 * (uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2 + uv.1 + uv.2) := by ring
          omega
        have h0a := int_tri_nonneg_b (k + 1 + uv.1)
        have h0b := int_tri_nonneg_b (k + 1 + uv.2)
        have h0c := int_tri_nonneg_b (k - uv.1 - uv.2)
        dsimp only
        exact ⟨⟨mem_Icc_of_tri_le_b (by omega), mem_Icc_of_tri_le_b (by omega),
          mem_Icc_of_tri_le_b (by omega)⟩, by omega, hid⟩
      · intro p hp
        rw [Finset.mem_coe, thetaCubeSet, Finset.mem_filter] at hp
        ext <;> dsimp only <;> omega
      · intro uv _; ext <;> dsimp only <;> omega
    · have hempty : thetaCubeSet n (3 * k + 2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        rw [thetaCubeSet, Finset.mem_filter] at hp
        obtain ⟨_, hsum, htri⟩ := hp
        set u : ℤ := p.1 - k - 1; set v : ℤ := p.2.1 - k - 1
        have hpa : p.1 = k + 1 + u := by omega
        have hpb : p.2.1 = k + 1 + v := by omega
        have hpc : p.2.2 = k - u - v := by omega
        have h2a := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.1)
        have h2b := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.2.1)
        have h2c := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_b p.2.2)
        have h2k := Int.mul_ediv_cancel' (two_dvd_s2 k)
        have hid : 2 * (p.1 * (p.1 + 1) / 2 + p.2.1 * (p.2.1 + 1) / 2 +
            p.2.2 * (p.2.2 + 1) / 2) =
            (3 * k + 4) * (k + 1) + 2 * (u ^ 2 + u * v + v ^ 2 + u + v) := by
          rw [mul_add, mul_add, h2a, h2b, h2c, hpa, hpb, hpc]; ring
        have hnn := borwein_shifted_nonneg u v
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]

end CubicDecomposition

end PowerSeries
