module

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
import PaperLib.Analysis.QCalculus.ClassicalBaileyPairs
import TauCeti.RingTheory.MvPowerSeries.Inverse

/-!
# The Formal Rogers--Ramanujan $q$-Series Identities

This module establishes the modulo-$5$ Jacobi triple product numerators, infinite-product
splittings, and the formal first and second Rogers--Ramanujan identities in `R⟦X⟧` over any
Hausdorff topological commutative ring `R`:

1. **Modulo-$5$ Jacobi triple product numerators and infinite-product splittings**
   (`PowerSeries`): single-factor $(1 - X)$ shifts, modulo-$5$ Euler product decomposition,
   convergence and factorization of residue-restricted products over $j \in \mathbb{N}$, and the
   bilateral modulo-$5$ Jacobi triple product numerator identities.
2. **Formal first and second Rogers--Ramanujan $q$-series identities** (`PowerSeries`):
   convergence, numerator-product, shifted $j \ge 2$ numerator-product, and reciprocal-product
   identities in `R⟦X⟧`, proved algebraically via one weak Bailey step on Euler's ($a = 1$) and
   Slater's ($a = q$) pentagonal Bailey pairs over `FractionRing (ℤ⟦X⟧)` and scalar extension along
   `ℤ →+* R`.

## Main declarations

* `Int.five_mul_sub_one_div_two_nonneg`, `Int.five_mul_add_three_div_two_nonneg`.
* `PowerSeries.hasProd_one_sub_X_pow_add_two`, `PowerSeries.multipliable_one_sub_X_pow_add_two`,
  `PowerSeries.one_sub_X_mul_tprod_one_sub_X_pow_add_two`,
  `PowerSeries.one_sub_X_mul_tprod_one_sub_X_pow_five_mul_add_six`,
  `PowerSeries.tprod_one_sub_X_pow_succ_eq_mod_five`,
  `PowerSeries.hasProd_ite_mod_five_first`, `PowerSeries.tprod_ite_mod_five_first`,
  `PowerSeries.hasProd_ite_mod_five_second`, `PowerSeries.tprod_ite_mod_five_second`.
* `PowerSeries.hasSum_jacobi_mod_five_first`, `PowerSeries.tprod_mod_five_first_eq_tsum`,
  `PowerSeries.hasSum_jacobi_mod_five_second`, `PowerSeries.tprod_mod_five_second_eq_tsum`.
* `PowerSeries.summable_rogersRamanujan_first`, `PowerSeries.summable_rogersRamanujan_second`,
  `PowerSeries.isUnit_tprod_arith`,
  `PowerSeries.rogersRamanujan_first_mul_tprod`,
  `PowerSeries.rogersRamanujan_first_mul_mod_five_eq_one`,
  `PowerSeries.hasSum_rogersRamanujan_first_invOfUnit`,
  `PowerSeries.rogersRamanujan_second_mul_tprod`,
  `PowerSeries.rogersRamanujan_second_mul_tprod_add_two`,
  `PowerSeries.rogersRamanujan_second_mul_mod_five_eq_one`,
  `PowerSeries.hasSum_rogersRamanujan_second_invOfUnit`.

## References

* Zahraa Mohsen, Hussein Mourtada, *Neighborly partitions and the numerators of Rogers-Ramanujan
  identities*, arXiv:2201.02481 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Int

/-- For every integer `k`, the first modulo-`5` theta exponent `k * (5 * k - 1) / 2` is
nonnegative. -/
theorem five_mul_sub_one_div_two_nonneg (k : ℤ) : 0 ≤ k * (5 * k - 1) / 2 := by
  rcases le_or_gt 0 k with hk | hk
  · rcases eq_or_lt_of_le hk with rfl | hpos
    · simp
    · exact Int.ediv_nonneg (by nlinarith) (by decide)
  · exact Int.ediv_nonneg (by nlinarith) (by decide)

/-- For every integer `k`, the second modulo-`5` theta exponent `k * (5 * k + 3) / 2` is
nonnegative. -/
theorem five_mul_add_three_div_two_nonneg (k : ℤ) : 0 ≤ k * (5 * k + 3) / 2 := by
  rcases le_or_gt 0 k with hk | hk <;> exact Int.ediv_nonneg (by nlinarith) (by decide)

end Int

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Part 1: Modulo-`5` Product Splittings and Jacobi Triple Product Numerators -/

section ModFiveProducts

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_tri_pred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact two_mul_tri m

private lemma two_mul_div_two {x : ℕ} (hx : 2 ∣ x) : 2 * (x / 2) = x :=
  Nat.mul_div_cancel' hx

private lemma two_mul_pent_sub (r : ℕ) : 2 * (r * (3 * r - 1) / 2) = r * (3 * r - 1) := by
  rcases r with _ | m
  · rfl
  · refine two_mul_div_two ⟨(m + 1) * m + (m + 1) * (m + 2) / 2, ?_⟩
    have h := two_mul_tri (m + 1)
    rw [show m + 1 + 1 = m + 2 from rfl] at h
    have hsub : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
    rw [hsub]; linarith

private lemma two_mul_pent_add (r : ℕ) : 2 * (r * (3 * r + 1) / 2) = r * (3 * r + 1) := by
  refine two_mul_div_two ⟨r * r + r * (r + 1) / 2, ?_⟩
  have h := two_mul_tri r; linarith

private lemma two_mul_five_sub_one (r : ℕ) : 2 * (r * (5 * r - 1) / 2) = r * (5 * r - 1) := by
  rcases r with _ | m
  · rfl
  · refine two_mul_div_two ⟨(m + 1) * (2 * m + 1) + (m + 1) * (m + 2) / 2, ?_⟩
    have h := two_mul_tri (m + 1)
    rw [show m + 1 + 1 = m + 2 from rfl] at h
    have hsub : 5 * (m + 1) - 1 = 5 * m + 4 := by omega
    rw [hsub]; linarith

private lemma two_mul_five_add_one (r : ℕ) : 2 * (r * (5 * r + 1) / 2) = r * (5 * r + 1) := by
  refine two_mul_div_two ⟨2 * r * r + r * (r + 1) / 2, ?_⟩
  have h := two_mul_tri r; linarith

private lemma two_mul_five_add_three (r : ℕ) : 2 * (r * (5 * r + 3) / 2) = r * (5 * r + 3) := by
  refine two_mul_div_two ⟨2 * r * r + r + r * (r + 1) / 2, ?_⟩
  have h := two_mul_tri r; linarith

private lemma two_mul_succ_five_add_two (r : ℕ) :
    2 * ((r + 1) * (5 * r + 2) / 2) = (r + 1) * (5 * r + 2) := by
  refine two_mul_div_two ⟨(r + 1) * (2 * r) + (r + 1) * (r + 2) / 2, ?_⟩
  have h := two_mul_tri (r + 1)
  rw [show r + 1 + 1 = r + 2 from rfl] at h; linarith

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : X ^ (n + 1) ∣ f - g) : coeff n f = coeff n g := by
  have h0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h0

private lemma cc_prod_sub (R : Type*) [CommRing R] (m : ℕ) :
    constantCoeff (∏ j ∈ Finset.range m, (1 - (X : R⟦X⟧) ^ (j + 1))) = 1 := by
  rw [map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp

private lemma dvd_one_sub_X_pow_arith {R : Type*} [CommRing R] {c : ℕ} (hc : c ≠ 0) (b : ℕ) :
    ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ (c * i + b)) - 1 := fun d ↦
  ⟨d + 1, fun i hi ↦ by
    have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))⟩

private lemma X_pow_dvd_tprod_sub_prod_range {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {g : ℕ → R⟦X⟧} (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1) (d N : ℕ)
    (hN : ∀ i, N ≤ i → X ^ (d + 1) ∣ g i - 1) :
    X ^ (d + 1) ∣ (∏' i : ℕ, g i) - ∏ i ∈ Finset.range N, g i := by
  choose B hB using hg
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (B n)) fun n i hi ↦
    hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, hp.tprod_eq, coeff_mk, sub_eq_zero]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_left (B k) N))
    fun i hi ↦ hB k i (Nat.le_of_not_lt
      (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))).symm.trans
    (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_right (B k) N))
      fun i hi ↦ (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ (Nat.le_of_lt_succ hk))).trans
        (hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))))

private lemma mul_tprod_succ {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {g : ℕ → R⟦X⟧} (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1) :
    g 0 * (∏' n : ℕ, g (n + 1)) = ∏' n : ℕ, g n := by
  choose B hB using hg; ext d
  have h1 := X_pow_dvd_tprod_sub_prod_range
    (fun e ↦ ⟨B e, fun n hn ↦ hB e (n + 1) (by omega)⟩) d (B d)
    fun n hn ↦ hB d (n + 1) (by omega)
  have h2 := X_pow_dvd_tprod_sub_prod_range (fun e ↦ ⟨B e, hB e⟩) d (B d + 1)
    fun n hn ↦ hB d n (by omega)
  rw [coeff_eq_of_X_pow_dvd_sub (by rw [← mul_sub]; exact dvd_mul_of_dvd_right h1 _),
    coeff_eq_of_X_pow_dvd_sub h2, Finset.prod_range_succ' g (B d), mul_comm]

/-- Coefficientwise convergence of the shifted Euler product `∏' j : ℕ, (1 - X ^ (j + 2))` to
`(1 - X)⁻¹ * pentagonalSeries R` in `R⟦X⟧`. -/
theorem hasProd_one_sub_X_pow_add_two {R : Type*} [CommRing R] [TopologicalSpace R] :
    HasProd (fun j : ℕ ↦ (1 - (X : R⟦X⟧) ^ (j + 2)))
      (invOfUnit (1 - (X : R⟦X⟧)) 1 * pentagonalSeries R) := by
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun j : ℕ ↦ (1 - (X : R⟦X⟧) ^ (j + 2))) (fun d ↦ Finset.range d) fun d j hj ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧)
        (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hj); omega))
  have hcc : constantCoeff (1 - (X : R⟦X⟧)) = 1 := by simp
  have hu : IsUnit (1 - (X : R⟦X⟧)) := isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)
  suffices hlim : (mk fun d ↦ coeff d (∏ j ∈ Finset.range d, (1 - (X : R⟦X⟧) ^ (j + 2)))) =
      invOfUnit (1 - (X : R⟦X⟧)) 1 * pentagonalSeries R by rwa [hlim] at hp
  refine hu.mul_left_cancel ?_
  rw [← mul_assoc, mul_invOfUnit _ 1 hcc, one_mul]
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  ext d
  have hpen : coeff d (pentagonalSeries R) =
      coeff d (∏ j ∈ Finset.range (d + 1), (1 - (X : R⟦X⟧) ^ (j + 1))) := by
    rw [← WithPiTopology.tprod_one_sub_X_pow R]
    exact coeff_eq_of_X_pow_dvd_sub (X_pow_dvd_tprod_sub_prod_range
      (by simpa only [one_mul] using dvd_one_sub_X_pow_arith (R := R) one_ne_zero 1) d (d + 1)
      fun i hi ↦ by rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega)))
  have htail : X ^ (d + 1) ∣
      (mk fun e ↦ coeff e (∏ j ∈ Finset.range e, (1 - (X : R⟦X⟧) ^ (j + 2)))) -
        ∏ j ∈ Finset.range d, (1 - (X : R⟦X⟧) ^ (j + 2)) := by
    rw [X_pow_dvd_iff]; intro e he; rw [map_sub, coeff_mk, sub_eq_zero]
    exact (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (Nat.le_of_lt_succ he)) fun j hj ↦ by
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))).symm
  rw [coeff_eq_of_X_pow_dvd_sub (by rw [← mul_sub]; exact dvd_mul_of_dvd_right htail _),
    hpen, Finset.prod_range_succ' (fun j : ℕ ↦ 1 - (X : R⟦X⟧) ^ (j + 1)) d, pow_one, mul_comm]

/-- Multipliability of `j ↦ 1 - X ^ (j + 2)` in `R⟦X⟧`. -/
theorem multipliable_one_sub_X_pow_add_two {R : Type*} [CommRing R] [TopologicalSpace R] :
    Multipliable fun j : ℕ ↦ (1 - (X : R⟦X⟧) ^ (j + 2)) :=
  (hasProd_one_sub_X_pow_add_two (R := R)).multipliable

/-- Single-factor shift `(1 - X) * ∏' j : ℕ, (1 - X ^ (j + 2)) = ∏' j : ℕ, (1 - X ^ (j + 1))`
in `R⟦X⟧`. -/
theorem one_sub_X_mul_tprod_one_sub_X_pow_add_two {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (1 - (X : R⟦X⟧)) * (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + 2))) =
      ∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + 1)) := by
  simpa only [zero_add, pow_one] using mul_tprod_succ (R := R)
    (g := fun j : ℕ ↦ 1 - (X : R⟦X⟧) ^ (j + 1))
    (by simpa only [one_mul] using dvd_one_sub_X_pow_arith (R := R) one_ne_zero 1)

/-- Single-factor shift
`(1 - X) * ∏' n : ℕ, (1 - X ^ (5 * n + 6)) = ∏' n : ℕ, (1 - X ^ (5 * n + 1))` in `R⟦X⟧`. -/
theorem one_sub_X_mul_tprod_one_sub_X_pow_five_mul_add_six {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (1 - (X : R⟦X⟧)) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 6))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 1)) := by
  have h := mul_tprod_succ (R := R) (g := fun n : ℕ ↦ 1 - (X : R⟦X⟧) ^ (5 * n + 1))
    (dvd_one_sub_X_pow_arith (NeZero.ne 5) 1)
  have ht : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * (n + 1) + 1))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 6)) :=
    tprod_congr fun n ↦ by rw [show 5 * (n + 1) + 1 = 5 * n + 6 by omega]
  simpa only [mul_zero, zero_add, pow_one, ht] using h

/-- Complete residue-class factorization of `∏' j : ℕ, (1 - X ^ (j + 1))` modulo `5` in `R⟦X⟧`. -/
theorem tprod_one_sub_X_pow_succ_eq_mod_five {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    ∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + 1)) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 1))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 4))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5))) := by
  have h := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 5)
    (g := fun j : ℕ ↦ 1 - (X : R⟦X⟧) ^ (j + 1))
    (by simpa only [one_mul] using dvd_one_sub_X_pow_arith (R := R) one_ne_zero 1)
  rw [h, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one]

private lemma dvd_ite_one_sub_X_pow {R : Type*} [CommRing R] (P : ℕ → Prop) [DecidablePred P] :
    ∀ d, ∃ B, ∀ j, B ≤ j → X ^ (d + 1) ∣ (if P j then 1 - (X : R⟦X⟧) ^ j else 1) - 1 := fun d ↦
  ⟨d + 1, fun j hj ↦ by
    split_ifs
    · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) hj)
    · simp⟩

/-- Factorization of the unified modulo-`5` infinite product for the first Rogers--Ramanujan
identity (`j ≥ 1` and `j % 5 ∈ {0, 2, 3}`). -/
theorem tprod_ite_mod_five_first {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∏' j : ℕ, if 1 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 2 ∨ j % 5 = 3)
        then 1 - (X : R⟦X⟧) ^ j else 1) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5))) := by
  let g : ℕ → R⟦X⟧ := fun j ↦
    if 1 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 2 ∨ j % 5 = 3) then 1 - (X : R⟦X⟧) ^ j else 1
  have hg := dvd_ite_one_sub_X_pow (R := R) (fun j ↦ 1 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 2 ∨ j % 5 = 3))
  change ∏' j : ℕ, g j = _
  rw [tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 5) hg, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  have hr0 : (∏' n : ℕ, g (5 * n + 0)) = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5)) := by
    have hsh := mul_tprod_succ (R := R) (g := fun n : ℕ ↦ g (5 * n))
      (fun d ↦ by obtain ⟨B, hB⟩ := hg d; exact ⟨B, fun n hn ↦ hB (5 * n) (by omega)⟩)
    have hg0 : g (5 * 0) = 1 := by simp [g]
    simp only [add_zero]; rw [← hsh, hg0, one_mul]
    refine tprod_congr fun n ↦ ?_
    have hcond : 1 ≤ 5 * (n + 1) ∧
        ((5 * (n + 1)) % 5 = 0 ∨ (5 * (n + 1)) % 5 = 2 ∨ (5 * (n + 1)) % 5 = 3) :=
      ⟨by omega, Or.inl (by omega)⟩
    rw [show g (5 * (n + 1)) = 1 - (X : R⟦X⟧) ^ (5 * (n + 1)) from
      ite_eq_left_iff.mpr fun h ↦ absurd hcond h, show 5 * (n + 1) = 5 * n + 5 by omega]
  have hr1 : (∏' n : ℕ, g (5 * n + 1)) = 1 := by
    have h : ∀ n : ℕ, g (5 * n + 1) = 1 := fun n ↦ by simp [g]
    simp [h]
  have hr2 : (∏' n : ℕ, g (5 * n + 2)) = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2)) :=
    tprod_congr fun n ↦ by
      have hc : 1 ≤ 5 * n + 2 ∧
          ((5 * n + 2) % 5 = 0 ∨ (5 * n + 2) % 5 = 2 ∨ (5 * n + 2) % 5 = 3) :=
        ⟨by omega, Or.inr (Or.inl (by omega))⟩
      simp [g, hc]
  have hr3 : (∏' n : ℕ, g (5 * n + 3)) = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3)) :=
    tprod_congr fun n ↦ by
      have hc : 1 ≤ 5 * n + 3 ∧
          ((5 * n + 3) % 5 = 0 ∨ (5 * n + 3) % 5 = 2 ∨ (5 * n + 3) % 5 = 3) :=
        ⟨by omega, Or.inr (Or.inr (by omega))⟩
      simp [g, hc]
  have hr4 : (∏' n : ℕ, g (5 * n + 4)) = 1 := by
    have h : ∀ n : ℕ, g (5 * n + 4) = 1 := fun n ↦ by simp [g]
    simp [h]
  rw [hr0, hr1, hr2, hr3, hr4]; ring

/-- Convergence (`HasProd`) and factorization of the unified modulo-`5` product for the first
Rogers--Ramanujan identity. -/
theorem hasProd_ite_mod_five_first {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    HasProd
      (fun j : ℕ ↦ if 1 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 2 ∨ j % 5 = 3)
        then 1 - (X : R⟦X⟧) ^ j else 1)
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5)))) := by
  have hm : Multipliable (fun j : ℕ ↦ if 1 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 2 ∨ j % 5 = 3)
      then 1 - (X : R⟦X⟧) ^ j else 1) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun d j hj ↦ by
      have hle := Nat.le_of_not_lt (Finset.mem_range.not.mp hj)
      split_ifs
      · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) hle)
      · simp).multipliable
  exact tprod_ite_mod_five_first (R := R) ▸ hm.hasProd

/-- Factorization of the unified modulo-`5` infinite product for the second Rogers--Ramanujan
identity (`j ≥ 2` and `j % 5 ∈ {0, 1, 4}`). -/
theorem tprod_ite_mod_five_second {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∏' j : ℕ, if 2 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 4)
        then 1 - (X : R⟦X⟧) ^ j else 1) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 6))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 4))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5))) := by
  let g : ℕ → R⟦X⟧ := fun j ↦
    if 2 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 4) then 1 - (X : R⟦X⟧) ^ j else 1
  have hg := dvd_ite_one_sub_X_pow (R := R) (fun j ↦ 2 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 4))
  change ∏' j : ℕ, g j = _
  rw [tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 5) hg, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  have hr0 : (∏' n : ℕ, g (5 * n + 0)) = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5)) := by
    have hsh := mul_tprod_succ (R := R) (g := fun n : ℕ ↦ g (5 * n))
      (fun d ↦ by obtain ⟨B, hB⟩ := hg d; exact ⟨B, fun n hn ↦ hB (5 * n) (by omega)⟩)
    have hg0 : g (5 * 0) = 1 := by simp [g]
    simp only [add_zero]; rw [← hsh, hg0, one_mul]
    refine tprod_congr fun n ↦ ?_
    have hcond : 2 ≤ 5 * (n + 1) ∧
        ((5 * (n + 1)) % 5 = 0 ∨ (5 * (n + 1)) % 5 = 1 ∨ (5 * (n + 1)) % 5 = 4) :=
      ⟨by omega, Or.inl (by omega)⟩
    rw [show g (5 * (n + 1)) = 1 - (X : R⟦X⟧) ^ (5 * (n + 1)) from
      ite_eq_left_iff.mpr fun h ↦ absurd hcond h, show 5 * (n + 1) = 5 * n + 5 by omega]
  have hr1 : (∏' n : ℕ, g (5 * n + 1)) = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 6)) := by
    have hsh := mul_tprod_succ (R := R) (g := fun n : ℕ ↦ g (5 * n + 1))
      (fun d ↦ by obtain ⟨B, hB⟩ := hg d; exact ⟨B, fun n hn ↦ hB (5 * n + 1) (by omega)⟩)
    have hg0 : g (5 * 0 + 1) = 1 := by simp [g]
    rw [← hsh, hg0, one_mul]
    refine tprod_congr fun n ↦ ?_
    have hcond : 2 ≤ 5 * (n + 1) + 1 ∧
        ((5 * (n + 1) + 1) % 5 = 0 ∨ (5 * (n + 1) + 1) % 5 = 1 ∨ (5 * (n + 1) + 1) % 5 = 4) :=
      ⟨by omega, Or.inr (Or.inl (by omega))⟩
    rw [show g (5 * (n + 1) + 1) = 1 - (X : R⟦X⟧) ^ (5 * (n + 1) + 1) from
      ite_eq_left_iff.mpr fun h ↦ absurd hcond h, show 5 * (n + 1) + 1 = 5 * n + 6 by omega]
  have hr2 : (∏' n : ℕ, g (5 * n + 2)) = 1 := by
    have h : ∀ n : ℕ, g (5 * n + 2) = 1 := fun n ↦ by simp [g]
    simp [h]
  have hr3 : (∏' n : ℕ, g (5 * n + 3)) = 1 := by
    have h : ∀ n : ℕ, g (5 * n + 3) = 1 := fun n ↦ by simp [g]
    simp [h]
  have hr4 : (∏' n : ℕ, g (5 * n + 4)) = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 4)) :=
    tprod_congr fun n ↦ by
      have hc : 2 ≤ 5 * n + 4 ∧
          ((5 * n + 4) % 5 = 0 ∨ (5 * n + 4) % 5 = 1 ∨ (5 * n + 4) % 5 = 4) :=
        ⟨by omega, Or.inr (Or.inr (by omega))⟩
      simp [g, hc]
  rw [hr0, hr1, hr2, hr3, hr4]; ring

/-- Convergence (`HasProd`) and factorization of the unified modulo-`5` product for the second
Rogers--Ramanujan identity. -/
theorem hasProd_ite_mod_five_second {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    HasProd
      (fun j : ℕ ↦ if 2 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 4)
        then 1 - (X : R⟦X⟧) ^ j else 1)
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 6))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 4))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5)))) := by
  have hm : Multipliable (fun j : ℕ ↦ if 2 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 4)
      then 1 - (X : R⟦X⟧) ^ j else 1) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun d j hj ↦ by
      have hle := Nat.le_of_not_lt (Finset.mem_range.not.mp hj)
      split_ifs
      · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) hle)
      · simp).multipliable
  exact tprod_ite_mod_five_second (R := R) ▸ hm.hasProd

private lemma jacobiTerm_mod_five_first {R : Type*} [CommRing R] (k : ℤ) :
    jacobiTerm (-(X : R⟦X⟧) ^ 2) (-(X : R⟦X⟧) ^ 3) k =
      (Int.negOnePow k : R⟦X⟧) * (X : R⟦X⟧) ^ (k * (5 * k - 1) / 2).toNat := by
  rw [jacobiTerm_neg_neg, Int.coe_negOnePow]; congr 1
  cases k with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add]; congr 1
    have h1 := two_mul_tri m; have h2 := two_mul_tri_pred m
    have he : 2 * (2 * (m * (m + 1) / 2) + 3 * (m * (m - 1) / 2)) = m * (5 * m - 1) := by
      rcases m with _ | m'
      · rfl
      · simp only [Nat.add_sub_cancel] at h2 ⊢
        have hsub : 5 * (m' + 1) - 1 = 5 * m' + 4 := by omega
        rw [hsub]; linarith
    have heZ : (m : ℤ) * (5 * (m : ℤ) - 1) =
        (2 : ℤ) * ((2 * (m * (m + 1) / 2) + 3 * (m * (m - 1) / 2) : ℕ) : ℤ) := by
      rcases m with _ | m'
      · simp
      · have hsub : 5 * (m' + 1) - 1 = 5 * m' + 4 := by omega
        have he' : (((m' + 1) * (5 * m' + 4) : ℕ) : ℤ) =
            (2 : ℤ) * ((2 * ((m' + 1) * (m' + 2) / 2) + 3 * ((m' + 1) * m' / 2) : ℕ) : ℤ) := by
          exact_mod_cast (by rw [← hsub]; exact he.symm)
        have hl : ((m' + 1 : ℕ) : ℤ) * (5 * ((m' + 1 : ℕ) : ℤ) - 1) =
            (((m' + 1) * (5 * m' + 4) : ℕ) : ℤ) := by push_cast; ring
        rw [hl, he', Nat.add_sub_cancel]
    rw [heZ, Int.mul_ediv_cancel_left _ (by decide), Int.toNat_natCast]
  | negSucc m =>
    simp only [jacobiTerm_negSucc, ← pow_mul, ← pow_add]; congr 1
    have h1 := two_mul_tri m; have h2 := two_mul_tri (m + 1)
    rw [show m + 1 + 1 = m + 2 from rfl] at h2
    have he : 2 * (2 * (m * (m + 1) / 2) + 3 * ((m + 1) * (m + 2) / 2)) =
        (m + 1) * (5 * m + 6) := by linarith
    have heZ : Int.negSucc m * (5 * Int.negSucc m - 1) =
        (2 : ℤ) * ((2 * (m * (m + 1) / 2) + 3 * ((m + 1) * (m + 2) / 2) : ℕ) : ℤ) := by
      have he' : (((m + 1) * (5 * m + 6) : ℕ) : ℤ) =
          (2 : ℤ) * ((2 * (m * (m + 1) / 2) + 3 * ((m + 1) * (m + 2) / 2) : ℕ) : ℤ) := by
        exact_mod_cast he.symm
      rw [← he', Int.negSucc_eq]; push_cast; ring
    rw [heZ, Int.mul_ediv_cancel_left _ (by decide), Int.toNat_natCast]

private lemma jacobiTerm_mod_five_second {R : Type*} [CommRing R] (k : ℤ) :
    jacobiTerm (-(X : R⟦X⟧) ^ 4) (-(X : R⟦X⟧)) k =
      (Int.negOnePow k : R⟦X⟧) * (X : R⟦X⟧) ^ (k * (5 * k + 3) / 2).toNat := by
  rw [jacobiTerm_neg_neg, Int.coe_negOnePow]; congr 1
  cases k with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add]; congr 1
    have h1 := two_mul_tri m; have h2 := two_mul_tri_pred m
    have he : 2 * (4 * (m * (m + 1) / 2) + m * (m - 1) / 2) = m * (5 * m + 3) := by
      rcases m with _ | m'
      · rfl
      · simp only [Nat.add_sub_cancel] at h2 ⊢; linarith
    have heZ : (m : ℤ) * (5 * (m : ℤ) + 3) =
        (2 : ℤ) * ((4 * (m * (m + 1) / 2) + m * (m - 1) / 2 : ℕ) : ℤ) := by
      have he' : ((m * (5 * m + 3) : ℕ) : ℤ) =
          (2 : ℤ) * ((4 * (m * (m + 1) / 2) + m * (m - 1) / 2 : ℕ) : ℤ) := by
        exact_mod_cast he.symm
      rw [← he']; push_cast; ring
    rw [heZ, Int.mul_ediv_cancel_left _ (by decide), Int.toNat_natCast]
  | negSucc m =>
    simp only [jacobiTerm_negSucc, ← pow_mul, ← pow_add]; congr 1
    have h1 := two_mul_tri m; have h2 := two_mul_tri (m + 1)
    rw [show m + 1 + 1 = m + 2 from rfl] at h2
    have he : 2 * (4 * (m * (m + 1) / 2) + (m + 1) * (m + 2) / 2) =
        (m + 1) * (5 * m + 2) := by linarith
    have heZ : Int.negSucc m * (5 * Int.negSucc m + 3) =
        (2 : ℤ) * ((4 * (m * (m + 1) / 2) + (m + 1) * (m + 2) / 2 : ℕ) : ℤ) := by
      have he' : (((m + 1) * (5 * m + 2) : ℕ) : ℤ) =
          (2 : ℤ) * ((4 * (m * (m + 1) / 2) + (m + 1) * (m + 2) / 2 : ℕ) : ℤ) := by
        exact_mod_cast he.symm
      rw [← he', Int.negSucc_eq]; push_cast; ring
    rw [heZ, Int.mul_ediv_cancel_left _ (by decide), Int.toNat_natCast]

/-- **First Rogers--Ramanujan modulo-`5` Jacobi triple product numerator identity** in `R⟦X⟧`. -/
theorem tprod_mod_five_first_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5))) =
      ∑' k : ℤ, (Int.negOnePow k : R⟦X⟧) * (X : R⟦X⟧) ^ (k * (5 * k - 1) / 2).toNat := by
  have h := jacobi_triple_product (a := -(X : R⟦X⟧) ^ 2) (b := -(X : R⟦X⟧) ^ 3) (by simp) (by simp)
  rw [show (-(X : R⟦X⟧) ^ 2) * (-(X : R⟦X⟧) ^ 3) = (X : R⟦X⟧) ^ 5 by ring] at h
  have hp0 : (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 5) ^ (n + 1))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5)) :=
    tprod_congr fun n ↦ by rw [← pow_mul, mul_add 5 n 1, mul_one]
  have hp1 : (∏' n : ℕ, (1 + (-(X : R⟦X⟧) ^ 2) * ((X : R⟦X⟧) ^ 5) ^ n)) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2)) :=
    tprod_congr fun n ↦ by rw [← pow_mul, neg_mul, ← pow_add, add_comm 2, ← sub_eq_add_neg]
  have hp2 : (∏' n : ℕ, (1 + (-(X : R⟦X⟧) ^ 3) * ((X : R⟦X⟧) ^ 5) ^ n)) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3)) :=
    tprod_congr fun n ↦ by rw [← pow_mul, neg_mul, ← pow_add, add_comm 3, ← sub_eq_add_neg]
  rw [hp0, hp1, hp2, tsum_congr jacobiTerm_mod_five_first] at h
  linear_combination h

/-- `HasSum` companion for the first modulo-`5` Jacobi triple product numerator identity. -/
theorem hasSum_jacobi_mod_five_first {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    HasSum (fun k : ℤ ↦ (Int.negOnePow k : R⟦X⟧) * (X : R⟦X⟧) ^ (k * (5 * k - 1) / 2).toNat)
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5)))) :=
  tprod_mod_five_first_eq_tsum (R := R) ▸
    ((summable_jacobiTerm (a := -(X : R⟦X⟧) ^ 2) (b := -(X : R⟦X⟧) ^ 3)
      (by simp) (by simp)).congr jacobiTerm_mod_five_first).hasSum

/-- **Second Rogers--Ramanujan modulo-`5` Jacobi triple product numerator identity** in `R⟦X⟧`. -/
theorem tprod_mod_five_second_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 4))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5))) =
      ∑' k : ℤ, (Int.negOnePow k : R⟦X⟧) * (X : R⟦X⟧) ^ (k * (5 * k + 3) / 2).toNat := by
  have h := jacobi_triple_product (a := -(X : R⟦X⟧) ^ 4) (b := -(X : R⟦X⟧)) (by simp) (by simp)
  rw [show (-(X : R⟦X⟧) ^ 4) * (-(X : R⟦X⟧)) = (X : R⟦X⟧) ^ 5 by ring] at h
  have hp0 : (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 5) ^ (n + 1))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5)) :=
    tprod_congr fun n ↦ by rw [← pow_mul, mul_add 5 n 1, mul_one]
  have hp1 : (∏' n : ℕ, (1 + (-(X : R⟦X⟧) ^ 4) * ((X : R⟦X⟧) ^ 5) ^ n)) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 4)) :=
    tprod_congr fun n ↦ by rw [← pow_mul, neg_mul, ← pow_add, add_comm 4, ← sub_eq_add_neg]
  have hp2 : (∏' n : ℕ, (1 + (-(X : R⟦X⟧)) * ((X : R⟦X⟧) ^ 5) ^ n)) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 1)) :=
    tprod_congr fun n ↦ by rw [← pow_mul, neg_mul, ← pow_succ', ← sub_eq_add_neg]
  rw [hp0, hp1, hp2, tsum_congr jacobiTerm_mod_five_second] at h
  linear_combination h

/-- `HasSum` companion for the second modulo-`5` Jacobi triple product numerator identity. -/
theorem hasSum_jacobi_mod_five_second {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    HasSum (fun k : ℤ ↦ (Int.negOnePow k : R⟦X⟧) * (X : R⟦X⟧) ^ (k * (5 * k + 3) / 2).toNat)
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 4))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5)))) :=
  tprod_mod_five_second_eq_tsum (R := R) ▸
    ((summable_jacobiTerm (a := -(X : R⟦X⟧) ^ 4) (b := -(X : R⟦X⟧))
      (by simp) (by simp)).congr jacobiTerm_mod_five_second).hasSum

end ModFiveProducts

/-! ### Part 2: Formal Rogers--Ramanujan $q$-Series Identities -/

section FormalRogersRamanujan

private lemma summable_pow_mul_invOfUnit {R : Type*} [CommRing R] [TopologicalSpace R]
    (e : ℕ → ℕ) (he : ∀ d k, d + 1 ≤ k → d + 1 ≤ e k) :
    Summable fun k : ℕ ↦
      (X : R⟦X⟧) ^ e k *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1 := by
  refine ⟨mk fun d ↦ coeff d (∑ k ∈ Finset.range (d + 1),
    (X : R⟦X⟧) ^ e k * invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1), ?_⟩
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [coeff_mk, map_sum]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hle := he d k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))
  exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) hle) _)
    d (Nat.lt_succ_self d)

/-- Summability of the first Rogers--Ramanujan series
`k ↦ X ^ (k ^ 2) * ((1 - X) ⋯ (1 - X ^ k))⁻¹` in `R⟦X⟧`. -/
theorem summable_rogersRamanujan_first {R : Type*} [CommRing R] [TopologicalSpace R] :
    Summable fun k : ℕ ↦
      (X : R⟦X⟧) ^ (k ^ 2) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1 :=
  summable_pow_mul_invOfUnit (· ^ 2) fun _ _ h ↦ by nlinarith

/-- Summability of the second Rogers--Ramanujan series
`k ↦ X ^ (k ^ 2 + k) * ((1 - X) ⋯ (1 - X ^ k))⁻¹` in `R⟦X⟧`. -/
theorem summable_rogersRamanujan_second {R : Type*} [CommRing R] [TopologicalSpace R] :
    Summable fun k : ℕ ↦
      (X : R⟦X⟧) ^ (k ^ 2 + k) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1 :=
  summable_pow_mul_invOfUnit (fun k ↦ k ^ 2 + k) fun _ _ h ↦ by nlinarith

private lemma dvd_qPochhammer_sub_one_int (a : ℤ⟦X⟧) (m : ℕ) :
    a ∣ QAnalogue.qPochhammer a (X : ℤ⟦X⟧) m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [QAnalogue.qPochhammer_succ_right,
      show QAnalogue.qPochhammer a (X : ℤ⟦X⟧) m * (1 - a * X ^ m) - 1 =
        (QAnalogue.qPochhammer a (X : ℤ⟦X⟧) m - 1) -
          a * (QAnalogue.qPochhammer a (X : ℤ⟦X⟧) m * X ^ m) by ring]
    exact dvd_sub ih (dvd_mul_right a _)

private lemma X_pow_dvd_pentagonalSeries_sub_prod (d M : ℕ) (hdM : d ≤ M) :
    (X : ℤ⟦X⟧) ^ (d + 1) ∣
      pentagonalSeries ℤ - ∏ j ∈ Finset.range M, (1 - (X : ℤ⟦X⟧) ^ (j + 1)) := by
  rw [← WithPiTopology.tprod_one_sub_X_pow ℤ]
  exact X_pow_dvd_tprod_sub_prod_range
    (by simpa only [one_mul] using dvd_one_sub_X_pow_arith (R := ℤ) one_ne_zero 1) d M
    fun i hi ↦ by rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))

private lemma map_frac_prod_eq_tauCeti_qPochhammer (m : ℕ) :
    algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧))
        (∏ j ∈ Finset.range m, (1 - (X : ℤ⟦X⟧) ^ (j + 1))) =
      TauCeti.qPochhammer (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X)
        (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) m := by
  rw [TauCeti.qPochhammer_def, map_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [map_sub, map_one, map_pow, pow_succ']

private lemma map_frac_qAnalogue_qPochhammer (a : ℤ⟦X⟧) (m : ℕ) :
    algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) (QAnalogue.qPochhammer a X m) =
      TauCeti.qPochhammer (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) a)
        (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) m := by
  rw [QAnalogue.qPochhammer_def, TauCeti.qPochhammer_def, map_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [map_sub, map_one, map_mul, map_pow]

private lemma tauCeti_qPochhammer_frac_ne_zero (m : ℕ) :
    TauCeti.qPochhammer (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X)
      (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) m ≠ 0 := by
  rw [← map_frac_prod_eq_tauCeti_qPochhammer]
  have hu : IsUnit (∏ j ∈ Finset.range m, (1 - (X : ℤ⟦X⟧) ^ (j + 1))) :=
    isUnit_iff_constantCoeff.mpr (cc_prod_sub ℤ m ▸ isUnit_one)
  exact (map_ne_zero_iff _ (IsFractionRing.injective (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)))).mpr hu.ne_zero

private lemma map_frac_invOfUnit_prod (m : ℕ) :
    algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧))
        (invOfUnit (∏ j ∈ Finset.range m, (1 - (X : ℤ⟦X⟧) ^ (j + 1))) 1) =
      (TauCeti.qPochhammer (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X)
        (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) m)⁻¹ := by
  have hmap := congrArg (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)))
    (mul_invOfUnit (∏ j ∈ Finset.range m, (1 - (X : ℤ⟦X⟧) ^ (j + 1))) 1 (cc_prod_sub ℤ m))
  rw [map_mul, map_one, map_frac_prod_eq_tauCeti_qPochhammer] at hmap
  exact mul_eq_one_iff_inv_eq₀ (tauCeti_qPochhammer_frac_ne_zero m) |>.mp hmap |>.symm

private lemma tauCeti_qPochhammer_div_eq_shift {a b c : ℕ} (hab : a ≤ b) (hc : c = b - a) :
    algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧))
        (QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (a + 1)) X c) =
      TauCeti.qPochhammer (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X)
        (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) b /
      TauCeti.qPochhammer (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X)
        (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) a := by
  subst hc
  set q := algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X
  have hadd : TauCeti.qPochhammer q q b =
      TauCeti.qPochhammer q q a * TauCeti.qPochhammer (q * q ^ a) q (b - a) := by
    conv_lhs => rw [show b = a + (b - a) by omega, TauCeti.qPochhammer_add]
  rw [hadd, mul_div_cancel_left₀ _ (tauCeti_qPochhammer_frac_ne_zero a),
    map_frac_qAnalogue_qPochhammer, map_pow, pow_succ']

private lemma bailey_first_int (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1),
        (X : ℤ⟦X⟧) ^ (k ^ 2) *
          invOfUnit (∏ j ∈ Finset.range k, (1 - (X : ℤ⟦X⟧) ^ (j + 1))) 1 *
          QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (N - k + 1)) X k *
          (∏ j ∈ Finset.range (2 * N), (1 - (X : ℤ⟦X⟧) ^ (j + 1)))) =
      ∑ r ∈ Finset.range (N + 1),
        (if r = 0 then (1 : ℤ⟦X⟧)
          else (-1 : ℤ⟦X⟧) ^ r * ((X : ℤ⟦X⟧) ^ (r * (5 * r - 1) / 2) +
            (X : ℤ⟦X⟧) ^ (r * (5 * r + 1) / 2))) *
          QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (N - r + 1)) X r *
          QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (N + r + 1)) X (N - r) := by
  have hq := tauCeti_qPochhammer_frac_ne_zero
  have ha1 : ∀ m : ℕ, TauCeti.qPochhammer
      (1 * algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X)
      (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) m ≠ 0 := fun m ↦ by simpa using hq m
  have hmul := congrArg (fun x : FractionRing (ℤ⟦X⟧) ↦ x *
    (TauCeti.qPochhammer (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X)
        (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) N *
      TauCeti.qPochhammer (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X)
        (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) (2 * N)))
    (QCalculus.isBaileyPair_iff _ _ _ _ |>.mp
      ((QCalculus.isBaileyPair_eulerPentagonal hq).weakBaileyStep hq ha1) N)
  refine IsFractionRing.injective (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) ?_
  rw [map_sum, map_sum]
  refine Eq.trans ?_ (Eq.trans hmul ?_)
  · rw [QCalculus.weakBaileyStepBeta_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [QCalculus.eulerPentagonalBeta_def, one_pow, one_mul, map_mul, map_mul, map_mul, map_pow,
      map_frac_invOfUnit_prod, map_frac_prod_eq_tauCeti_qPochhammer,
      tauCeti_qPochhammer_div_eq_shift (Nat.sub_le N k) (by omega)]
    field_simp [hq (N - k)]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [QCalculus.weakBaileyStepAlpha_def, one_pow, one_mul, one_mul, map_mul, map_mul,
      tauCeti_qPochhammer_div_eq_shift (Nat.sub_le N r) (by omega),
      tauCeti_qPochhammer_div_eq_shift (by omega : N + r ≤ 2 * N) (by omega)]
    have hα : algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧))
        (if r = 0 then (1 : ℤ⟦X⟧)
          else (-1 : ℤ⟦X⟧) ^ r * ((X : ℤ⟦X⟧) ^ (r * (5 * r - 1) / 2) +
            (X : ℤ⟦X⟧) ^ (r * (5 * r + 1) / 2))) =
        (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) ^ (r ^ 2) *
          QCalculus.eulerPentagonalAlpha (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) r := by
      cases r with
      | zero => simp
      | succ m =>
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m),
          QCalculus.eulerPentagonalAlpha_succ]
        simp only [map_mul, map_add, map_pow, map_neg, map_one]
        have hd3 := two_mul_pent_sub (m + 1)
        have hd5 := two_mul_five_sub_one (m + 1)
        have hd5' := two_mul_five_add_one (m + 1)
        have hsub3 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
        have hsub5 : 5 * (m + 1) - 1 = 5 * m + 4 := by omega
        have he1 : (m + 1) ^ 2 + (m + 1) * (3 * (m + 1) - 1) / 2 =
            (m + 1) * (5 * (m + 1) - 1) / 2 := by
          have : 2 * ((m + 1) ^ 2 + (m + 1) * (3 * (m + 1) - 1) / 2) =
              2 * ((m + 1) * (5 * (m + 1) - 1) / 2) := by
            rw [mul_add, hd3, hd5, hsub3, hsub5]; ring
          omega
        have he2 : (m + 1) * (5 * (m + 1) - 1) / 2 + (m + 1) =
            (m + 1) * (5 * (m + 1) + 1) / 2 := by
          have : 2 * ((m + 1) * (5 * (m + 1) - 1) / 2 + (m + 1)) =
              2 * ((m + 1) * (5 * (m + 1) + 1) / 2) := by
            rw [mul_add, hd5, hd5', hsub5]; ring
          omega
        rw [← he2, ← he1, pow_add _ ((m + 1) ^ 2 + _), pow_add _ ((m + 1) ^ 2)]; ring
    rw [hα]; field_simp [hq (N + r), hq (N - r)]

private lemma bailey_second_int (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1),
        (X : ℤ⟦X⟧) ^ (k ^ 2 + k) *
          invOfUnit (∏ j ∈ Finset.range k, (1 - (X : ℤ⟦X⟧) ^ (j + 1))) 1 *
          QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (N - k + 1)) X k *
          (∏ j ∈ Finset.range (2 * N + 1), (1 - (X : ℤ⟦X⟧) ^ (j + 1)))) =
      ∑ r ∈ Finset.range (N + 1),
        ((-1 : ℤ⟦X⟧) ^ r * (X : ℤ⟦X⟧) ^ (r * (5 * r + 3) / 2) +
          (-1 : ℤ⟦X⟧) ^ (r + 1) * (X : ℤ⟦X⟧) ^ ((r + 1) * (5 * r + 2) / 2)) *
          QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (N - r + 1)) X r *
          QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (N + r + 2)) X (N - r) := by
  have hq := tauCeti_qPochhammer_frac_ne_zero
  have haq : ∀ m : ℕ, TauCeti.qPochhammer
      (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) (X : ℤ⟦X⟧) *
        algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) (X : ℤ⟦X⟧))
      (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) (X : ℤ⟦X⟧)) m ≠ 0 := fun m ↦
    right_ne_zero_of_mul (TauCeti.qPochhammer_succ'
      (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) (X : ℤ⟦X⟧))
      (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) (X : ℤ⟦X⟧)) m ▸ hq (m + 1))
  have h1q : 1 - algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) (X : ℤ⟦X⟧) ≠ 0 := by simpa using hq 1
  have hmul := congrArg (fun x : FractionRing (ℤ⟦X⟧) ↦ x *
    (TauCeti.qPochhammer (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X)
        (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) N *
      TauCeti.qPochhammer (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X)
        (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) (2 * N + 1)))
    (QCalculus.isBaileyPair_iff _ _ _ _ |>.mp
      ((QCalculus.isBaileyPair_slaterPentagonal hq).weakBaileyStep hq haq) N)
  refine IsFractionRing.injective (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) ?_
  rw [map_sum, map_sum]
  refine Eq.trans ?_ (Eq.trans hmul ?_)
  · rw [QCalculus.weakBaileyStepBeta_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [QCalculus.slaterPentagonalBeta_def, ← pow_add, add_comm k (k ^ 2), map_mul, map_mul,
      map_mul, map_pow, map_frac_invOfUnit_prod, map_frac_prod_eq_tauCeti_qPochhammer,
      tauCeti_qPochhammer_div_eq_shift (Nat.sub_le N k) (by omega)]
    field_simp [hq (N - k)]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [QCalculus.weakBaileyStepAlpha_def, QCalculus.slaterPentagonalAlpha_def, map_mul, map_mul,
      tauCeti_qPochhammer_div_eq_shift (Nat.sub_le N r) (by omega),
      tauCeti_qPochhammer_div_eq_shift (by omega : N + r + 1 ≤ 2 * N + 1) (by omega)]
    have hden : (1 - algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) *
        TauCeti.qPochhammer (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X *
            algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X)
          (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) (N + r) =
        TauCeti.qPochhammer (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X)
          (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) (N + r + 1) :=
      (TauCeti.qPochhammer_succ' _ _ (N + r)).symm
    have hα : algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧))
        ((-1 : ℤ⟦X⟧) ^ r * (X : ℤ⟦X⟧) ^ (r * (5 * r + 3) / 2) +
          (-1 : ℤ⟦X⟧) ^ (r + 1) * (X : ℤ⟦X⟧) ^ ((r + 1) * (5 * r + 2) / 2)) =
        (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) ^ r *
          (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) ^ (r ^ 2) *
          ((-1 : FractionRing (ℤ⟦X⟧)) ^ r *
            (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) ^ (r * (3 * r + 1) / 2) *
            (1 - (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) ^ (2 * r + 1))) := by
      simp only [map_add, map_mul, map_pow, map_neg, map_one]
      have hd3 := two_mul_pent_add r
      have hd5 := two_mul_five_add_three r
      have hd5' := two_mul_succ_five_add_two r
      have he1 : r + r ^ 2 + r * (3 * r + 1) / 2 = r * (5 * r + 3) / 2 := by nlinarith
      have he2 : r * (5 * r + 3) / 2 + (2 * r + 1) = (r + 1) * (5 * r + 2) / 2 := by nlinarith
      rw [← he2, ← he1, pow_add _ (r + r ^ 2 + _), pow_add _ (r + r ^ 2), pow_add _ r,
        pow_succ (-1 : FractionRing (ℤ⟦X⟧)) r]
      ring
    rw [hα, ← hden]
    have hsq : algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X *
        algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X =
        (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) ^ 2 := (sq _).symm
    have haq' : TauCeti.qPochhammer ((algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) ^ 2)
        (algebraMap (ℤ⟦X⟧) (FractionRing (ℤ⟦X⟧)) X) (N + r) ≠ 0 := by
      simpa only [← hsq] using haq (N + r)
    rw [hsq]
    field_simp [h1q, haq', hq (N - r)]

private lemma X_pow_dvd_bailey_lhs (e : ℕ → ℕ) (he : ∀ d k, d + 1 ≤ k → d + 1 ≤ e k)
    (d M : ℕ) (hdM : d ≤ M) :
    let P : ℕ → ℤ⟦X⟧ := fun k ↦ ∏ j ∈ Finset.range k, (1 - (X : ℤ⟦X⟧) ^ (j + 1))
    (X : ℤ⟦X⟧) ^ (d + 1) ∣
      (∑' k : ℕ, (X : ℤ⟦X⟧) ^ e k * invOfUnit (P k) 1) * pentagonalSeries ℤ -
        ∑ k ∈ Finset.range (2 * d + 2 + 1), (X : ℤ⟦X⟧) ^ e k * invOfUnit (P k) 1 *
          QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (2 * d + 2 - k + 1)) X k * P M := by
  dsimp only
  set N := 2 * d + 2
  set P : ℕ → ℤ⟦X⟧ := fun k ↦ ∏ j ∈ Finset.range k, (1 - (X : ℤ⟦X⟧) ^ (j + 1))
  set S : ℤ⟦X⟧ := ∑' k : ℕ, (X : ℤ⟦X⟧) ^ e k * invOfUnit (P k) 1
  have hS : (X : ℤ⟦X⟧) ^ (d + 1) ∣
      S - ∑ k ∈ Finset.range (d + 1), (X : ℤ⟦X⟧) ^ e k * invOfUnit (P k) 1 := by
    rw [X_pow_dvd_iff]; intro m hm; rw [map_sub, sub_eq_zero, map_sum]
    refine ((WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp
      (summable_pow_mul_invOfUnit (R := ℤ) e he).hasSum m).unique
      (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_)
    have hle := he d k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))
    exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (pow_dvd_pow (X : ℤ⟦X⟧) hle) _) m (by omega)
  have h1 : (X : ℤ⟦X⟧) ^ (d + 1) ∣
      S * pentagonalSeries ℤ -
        (∑ k ∈ Finset.range (d + 1), (X : ℤ⟦X⟧) ^ e k * invOfUnit (P k) 1) * P M := by
    rw [show S * pentagonalSeries ℤ -
        (∑ k ∈ Finset.range (d + 1), (X : ℤ⟦X⟧) ^ e k * invOfUnit (P k) 1) * P M =
      S * (pentagonalSeries ℤ - P M) +
        (S - ∑ k ∈ Finset.range (d + 1), (X : ℤ⟦X⟧) ^ e k * invOfUnit (P k) 1) * P M by ring]
    exact dvd_add (dvd_mul_of_dvd_right (X_pow_dvd_pentagonalSeries_sub_prod d M hdM) _)
      (dvd_mul_of_dvd_left hS _)
  have h2 : (X : ℤ⟦X⟧) ^ (d + 1) ∣
      (∑ k ∈ Finset.range (d + 1), (X : ℤ⟦X⟧) ^ e k * invOfUnit (P k) 1) * P M -
        ∑ k ∈ Finset.range (N + 1), (X : ℤ⟦X⟧) ^ e k * invOfUnit (P k) 1 *
          QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (N - k + 1)) X k * P M := by
    rw [← Finset.sum_sdiff (Finset.range_mono (by omega : d + 1 ≤ N + 1)), Finset.sum_mul,
      show (∑ i ∈ Finset.range (d + 1), (X : ℤ⟦X⟧) ^ e i * invOfUnit (P i) 1 * P M) -
        ((∑ x ∈ Finset.range (N + 1) \ Finset.range (d + 1),
            (X : ℤ⟦X⟧) ^ e x * invOfUnit (P x) 1 *
              QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (N - x + 1)) X x * P M) +
          ∑ x ∈ Finset.range (d + 1),
            (X : ℤ⟦X⟧) ^ e x * invOfUnit (P x) 1 *
              QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (N - x + 1)) X x * P M) =
        ((∑ i ∈ Finset.range (d + 1), (X : ℤ⟦X⟧) ^ e i * invOfUnit (P i) 1 * P M) -
          ∑ x ∈ Finset.range (d + 1),
            (X : ℤ⟦X⟧) ^ e x * invOfUnit (P x) 1 *
              QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (N - x + 1)) X x * P M) -
          ∑ x ∈ Finset.range (N + 1) \ Finset.range (d + 1),
            (X : ℤ⟦X⟧) ^ e x * invOfUnit (P x) 1 *
              QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (N - x + 1)) X x * P M by ring,
      ← Finset.sum_sub_distrib]
    refine dvd_sub (Finset.dvd_sum fun k hk ↦ ?_) (Finset.dvd_sum fun k hk ↦ ?_)
    · have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show (X : ℤ⟦X⟧) ^ e k * invOfUnit (P k) 1 * P M -
          (X : ℤ⟦X⟧) ^ e k * invOfUnit (P k) 1 *
            QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (N - k + 1)) X k * P M =
        -((QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (N - k + 1)) X k - 1) *
          ((X : ℤ⟦X⟧) ^ e k * invOfUnit (P k) 1 * P M)) by ring]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left ((pow_dvd_pow (X : ℤ⟦X⟧) (by omega)).trans
        (dvd_qPochhammer_sub_one_int _ k)) _)
    · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (pow_dvd_pow (X : ℤ⟦X⟧) (he d k (by omega))) _) _) _
  simpa only [sub_add_sub_cancel] using dvd_add h1 h2

private lemma X_pow_dvd_bailey_rhs (d c : ℕ) (A : ℕ → ℤ⟦X⟧)
    (hA : ∀ r, d + 1 ≤ r → (X : ℤ⟦X⟧) ^ (d + 1) ∣ A r) :
    (X : ℤ⟦X⟧) ^ (d + 1) ∣
      (∑ r ∈ Finset.range (2 * d + 2 + 1),
        A r * QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (2 * d + 2 - r + 1)) X r *
          QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (2 * d + 2 + r + c + 1)) X (2 * d + 2 - r)) -
      ∑ r ∈ Finset.range (d + 1), A r := by
  set N := 2 * d + 2
  rw [← Finset.sum_sdiff (Finset.range_mono (by omega : d + 1 ≤ N + 1)), add_sub_assoc,
    ← Finset.sum_sub_distrib]
  refine dvd_add (Finset.dvd_sum fun r hr ↦ ?_) (Finset.dvd_sum fun r hr ↦ ?_)
  · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hr
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hA r (by omega)) _) _
  · have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    set U := QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (N - r + 1)) X r
    set V := QAnalogue.qPochhammer ((X : ℤ⟦X⟧) ^ (N + r + c + 1)) X (N - r)
    rw [show A r * U * V - A r = A r * ((U - 1) * V + (V - 1)) by ring]
    exact dvd_mul_of_dvd_right (dvd_add
      (dvd_mul_of_dvd_left ((pow_dvd_pow (X : ℤ⟦X⟧) (by omega)).trans
        (dvd_qPochhammer_sub_one_int _ r)) _)
      ((pow_dvd_pow (X : ℤ⟦X⟧) (by omega)).trans (dvd_qPochhammer_sub_one_int _ (N - r)))) _

private lemma sum_Icc_mod_five_first (d : ℕ) :
    (∑ k ∈ Finset.Icc (-(d : ℤ)) d,
        (Int.negOnePow k : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ (k * (5 * k - 1) / 2).toNat) =
      ∑ r ∈ Finset.range (d + 1),
        (if r = 0 then (1 : ℤ⟦X⟧)
          else (-1 : ℤ⟦X⟧) ^ r * ((X : ℤ⟦X⟧) ^ (r * (5 * r - 1) / 2) +
            (X : ℤ⟦X⟧) ^ (r * (5 * r + 1) / 2))) := by
  induction d with
  | zero => simp [Finset.Icc_self]
  | succ m ih =>
    have hIcc : Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ) =
        insert ((m + 1 : ℕ) : ℤ)
          (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) m)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem1 : ((m + 1 : ℕ) : ℤ) ∉
        insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) m) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmem2 : -((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) m := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_range_succ, ih,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
    have hsub : 5 * (m + 1) - 1 = 5 * m + 4 := by omega
    have hp1 : (((m + 1 : ℕ) : ℤ) * (5 * ((m + 1 : ℕ) : ℤ) - 1) / 2).toNat =
        (m + 1) * (5 * (m + 1) - 1) / 2 := by
      have h : ((m + 1 : ℕ) : ℤ) * (5 * ((m + 1 : ℕ) : ℤ) - 1) =
          (((m + 1) * (5 * (m + 1) - 1) : ℕ) : ℤ) := by rw [hsub]; push_cast; ring
      rw [h]; exact_mod_cast Int.toNat_natCast _
    have hp2 : ((-((m + 1 : ℕ) : ℤ)) * (5 * (-((m + 1 : ℕ) : ℤ)) - 1) / 2).toNat =
        (m + 1) * (5 * (m + 1) + 1) / 2 := by
      have h : (-((m + 1 : ℕ) : ℤ)) * (5 * (-((m + 1 : ℕ) : ℤ)) - 1) =
          (((m + 1) * (5 * (m + 1) + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [h]; exact_mod_cast Int.toNat_natCast _
    rw [Int.coe_negOnePow, Int.coe_negOnePow, Int.natAbs_neg, Int.natAbs_natCast, hp1, hp2]
    ring

private lemma sum_Icc_mod_five_second (d : ℕ) :
    (∑ k ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) d,
        (Int.negOnePow k : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ (k * (5 * k + 3) / 2).toNat) =
      ∑ r ∈ Finset.range (d + 1),
        ((-1 : ℤ⟦X⟧) ^ r * (X : ℤ⟦X⟧) ^ (r * (5 * r + 3) / 2) +
          (-1 : ℤ⟦X⟧) ^ (r + 1) * (X : ℤ⟦X⟧) ^ ((r + 1) * (5 * r + 2) / 2)) := by
  induction d with
  | zero =>
    have hIcc : Finset.Icc (-((0 + 1 : ℕ) : ℤ)) (0 : ℕ) = {-1, 0} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_pair (by decide), Finset.range_one, Finset.sum_singleton]
    simp; ring
  | succ m ih =>
    have hIcc : Finset.Icc (-((m + 1 + 1 : ℕ) : ℤ)) (m + 1 : ℕ) =
        insert ((m + 1 : ℕ) : ℤ)
          (insert (-((m + 1 + 1 : ℕ) : ℤ)) (Finset.Icc (-((m + 1 : ℕ) : ℤ)) m)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem1 : ((m + 1 : ℕ) : ℤ) ∉
        insert (-((m + 1 + 1 : ℕ) : ℤ)) (Finset.Icc (-((m + 1 : ℕ) : ℤ)) m) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmem2 : -((m + 1 + 1 : ℕ) : ℤ) ∉ Finset.Icc (-((m + 1 : ℕ) : ℤ)) m := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_range_succ, ih]
    have hp1 : (((m + 1 : ℕ) : ℤ) * (5 * ((m + 1 : ℕ) : ℤ) + 3) / 2).toNat =
        (m + 1) * (5 * (m + 1) + 3) / 2 := by
      have h : ((m + 1 : ℕ) : ℤ) * (5 * ((m + 1 : ℕ) : ℤ) + 3) =
          (((m + 1) * (5 * (m + 1) + 3) : ℕ) : ℤ) := by push_cast; ring
      rw [h]; exact_mod_cast Int.toNat_natCast _
    have hp2 : ((-((m + 1 + 1 : ℕ) : ℤ)) * (5 * (-((m + 1 + 1 : ℕ) : ℤ)) + 3) / 2).toNat =
        (m + 1 + 1) * (5 * (m + 1) + 2) / 2 := by
      have h : (-((m + 1 + 1 : ℕ) : ℤ)) * (5 * (-((m + 1 + 1 : ℕ) : ℤ)) + 3) =
          (((m + 1 + 1) * (5 * (m + 1) + 2) : ℕ) : ℤ) := by push_cast; ring
      rw [h]; exact_mod_cast Int.toNat_natCast _
    rw [Int.coe_negOnePow, Int.coe_negOnePow, Int.natAbs_neg, Int.natAbs_natCast,
      Int.natAbs_natCast, hp1, hp2]
    ring

private lemma rogersRamanujan_first_int :
    (∑' k : ℕ, (X : ℤ⟦X⟧) ^ (k ^ 2) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : ℤ⟦X⟧) ^ (j + 1))) 1) *
      (∏' j : ℕ, (1 - (X : ℤ⟦X⟧) ^ (j + 1))) =
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2))) *
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3))) *
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 5))) := by
  rw [tprod_mod_five_first_eq_tsum, WithPiTopology.tprod_one_sub_X_pow ℤ]
  ext d
  have hLHS := coeff_eq_of_X_pow_dvd_sub <|
    X_pow_dvd_bailey_lhs (· ^ 2) (fun _ _ h ↦ by nlinarith) d (2 * (2 * d + 2)) (by omega)
  have hRHS := coeff_eq_of_X_pow_dvd_sub <| X_pow_dvd_bailey_rhs d 0
    (fun r ↦ if r = 0 then (1 : ℤ⟦X⟧)
      else (-1 : ℤ⟦X⟧) ^ r * ((X : ℤ⟦X⟧) ^ (r * (5 * r - 1) / 2) +
        (X : ℤ⟦X⟧) ^ (r * (5 * r + 1) / 2)))
    (fun r hr ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
      have hd5 := two_mul_five_sub_one (m + 1)
      have hd5' := two_mul_five_add_one (m + 1)
      have hsub : 5 * (m + 1) - 1 = 5 * m + 4 := by omega
      rw [hsub] at hd5
      have hle1 : d + 1 ≤ (m + 1) * (5 * (m + 1) - 1) / 2 := by rw [hsub]; nlinarith
      have hle2 : d + 1 ≤ (m + 1) * (5 * (m + 1) + 1) / 2 := by nlinarith
      exact dvd_mul_of_dvd_right (dvd_add
        (pow_dvd_pow (X : ℤ⟦X⟧) hle1) (pow_dvd_pow (X : ℤ⟦X⟧) hle2)) _)
  simp only [add_zero] at hRHS
  rw [hLHS, bailey_first_int (2 * d + 2), hRHS, ← sum_Icc_mod_five_first d]
  rw [← tsum_congr jacobiTerm_mod_five_first, coeff_tsum_jacobiTerm (by simp) (by simp)]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ (jacobiTerm_mod_five_first k).symm

private lemma rogersRamanujan_second_int :
    (∑' k : ℕ, (X : ℤ⟦X⟧) ^ (k ^ 2 + k) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : ℤ⟦X⟧) ^ (j + 1))) 1) *
      (∏' j : ℕ, (1 - (X : ℤ⟦X⟧) ^ (j + 1))) =
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 1))) *
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 4))) *
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 5))) := by
  rw [tprod_mod_five_second_eq_tsum, WithPiTopology.tprod_one_sub_X_pow ℤ]
  ext d
  have hLHS := coeff_eq_of_X_pow_dvd_sub <|
    X_pow_dvd_bailey_lhs (fun k ↦ k ^ 2 + k) (fun _ _ h ↦ by nlinarith) d
      (2 * (2 * d + 2) + 1) (by omega)
  have hRHS := coeff_eq_of_X_pow_dvd_sub <| X_pow_dvd_bailey_rhs d 1
    (fun r ↦ (-1 : ℤ⟦X⟧) ^ r * (X : ℤ⟦X⟧) ^ (r * (5 * r + 3) / 2) +
      (-1 : ℤ⟦X⟧) ^ (r + 1) * (X : ℤ⟦X⟧) ^ ((r + 1) * (5 * r + 2) / 2))
    (fun r hr ↦ by
      have hd5 := two_mul_five_add_three r
      have hd5' := two_mul_succ_five_add_two r
      exact dvd_add
        (dvd_mul_of_dvd_right (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)) _)
        (dvd_mul_of_dvd_right (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)) _))
  rw [hLHS, bailey_second_int (2 * d + 2), hRHS, ← sum_Icc_mod_five_second d]
  rw [← tsum_congr jacobiTerm_mod_five_second,
    coeff_tsum_jacobiTerm (a := -(X : ℤ⟦X⟧) ^ 4) (b := -(X : ℤ⟦X⟧)) (by simp) (by simp) d]
  have hextra : Finset.Icc (-((d + 1 : ℕ) : ℤ)) d =
      insert (-((d + 1 : ℕ) : ℤ)) (Finset.Icc (-(d : ℤ)) d) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem : -((d + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(d : ℤ)) d := by simp only [Finset.mem_Icc]; omega
  rw [hextra, Finset.sum_insert hmem, map_add]
  have hexp_gt : d < ((-((d + 1 : ℕ) : ℤ)) * (5 * (-((d + 1 : ℕ) : ℤ)) + 3) / 2).toNat := by
    have h : (-((d + 1 : ℕ) : ℤ)) * (5 * (-((d + 1 : ℕ) : ℤ)) + 3) =
        (((d + 1) * (5 * d + 2) : ℕ) : ℤ) := by push_cast; ring
    rw [h]; have hd2 := two_mul_succ_five_add_two d
    have ht : ((((d + 1) * (5 * d + 2) : ℕ) : ℤ) / 2).toNat = (d + 1) * (5 * d + 2) / 2 := by
      exact_mod_cast Int.toNat_natCast _
    rw [ht]; nlinarith
  have hzero : coeff d ((Int.negOnePow (-((d + 1 : ℕ) : ℤ)) : ℤ⟦X⟧) *
      (X : ℤ⟦X⟧) ^ ((-((d + 1 : ℕ) : ℤ)) * (5 * (-((d + 1 : ℕ) : ℤ)) + 3) / 2).toNat) = 0 :=
    X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (pow_dvd_pow (X : ℤ⟦X⟧) hexp_gt) _) d
      (Nat.lt_succ_self d)
  rw [hzero, zero_add]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ (jacobiTerm_mod_five_second k).symm

private lemma map_intCast_continuous {R : Type*} [Ring R] [TopologicalSpace R] :
    Continuous (map (Int.castRingHom R) : ℤ⟦X⟧ → R⟦X⟧) :=
  WithPiTopology.continuous_map continuous_of_discreteTopology

private lemma map_intCast_tprod_arith {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {c : ℕ} (hc : c ≠ 0) (b : ℕ) :
    map (Int.castRingHom R) (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (c * n + b))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (c * n + b)) := by
  have hm : Multipliable fun n : ℕ ↦ (1 - (X : ℤ⟦X⟧) ^ (c * n + b)) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun d i hi ↦ by
      have hle := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
      have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))).multipliable
  have hp := hm.hasProd.map (map (Int.castRingHom R)).toMonoidHom map_intCast_continuous
  refine hp.tprod_eq.symm.trans (tprod_congr fun n ↦ ?_)
  change map (Int.castRingHom R) (1 - (X : ℤ⟦X⟧) ^ (c * n + b)) = _; simp

/-- For `c ≠ 0` and `0 < b`, the arithmetic-progression infinite product
`∏' n : ℕ, (1 - X ^ (c * n + b))` is a unit in `R⟦X⟧`. -/
lemma isUnit_tprod_arith {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {c : ℕ} (hc : c ≠ 0) {b : ℕ} (hb : 0 < b) :
    IsUnit (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (c * n + b))) := by
  have heq : (fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (c * n + b))) =
      fun n : ℕ ↦ 1 - (X : R⟦X⟧) ^ b * ((X : R⟦X⟧) ^ c) ^ n :=
    funext fun n ↦ by rw [← pow_mul, ← pow_add, add_comm]
  rw [heq]
  exact isUnit_tprod_one_sub_mul_pow
    (by rw [map_pow, constantCoeff_X, zero_pow hb.ne'])
    (by rw [map_pow, constantCoeff_X, zero_pow hc])

private lemma constantCoeff_tprod_arith {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {c : ℕ} (hc : c ≠ 0) {b : ℕ} (hb : 0 < b) :
    constantCoeff (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (c * n + b))) = 1 := by
  have heq : (fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (c * n + b))) =
      fun n : ℕ ↦ 1 - (X : R⟦X⟧) ^ b * ((X : R⟦X⟧) ^ c) ^ n :=
    funext fun n ↦ by rw [← pow_mul, ← pow_add, add_comm]
  rw [heq, constantCoeff_tprod_one_sub_mul_pow _
    (by rw [map_pow, constantCoeff_X, zero_pow hc]),
    map_pow, constantCoeff_X, zero_pow hb.ne', sub_zero]

/-- **First Rogers--Ramanujan identity (numerator form)** in `R⟦X⟧`. -/
theorem rogersRamanujan_first_mul_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1) *
      (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + 1))) =
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5))) := by
  have h := congrArg (map (Int.castRingHom R)) rogersRamanujan_first_int
  have hsum : map (Int.castRingHom R)
      (∑' k : ℕ, (X : ℤ⟦X⟧) ^ (k ^ 2) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : ℤ⟦X⟧) ^ (j + 1))) 1) =
      ∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1 := by
    have hs := (summable_rogersRamanujan_first (R := ℤ)).hasSum.map
      (map (Int.castRingHom R)).toAddMonoidHom map_intCast_continuous
    refine hs.tsum_eq.symm.trans (tsum_congr fun k ↦ ?_)
    change map (Int.castRingHom R) ((X : ℤ⟦X⟧) ^ (k ^ 2) * _) = _
    rw [map_mul, map_pow, map_X, map_invOfUnit_ringHom, map_one, map_prod]
    simp
  have hp1 : map (Int.castRingHom R) (∏' j : ℕ, (1 - (X : ℤ⟦X⟧) ^ (j + 1))) =
      ∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + 1)) := by
    simpa only [one_mul] using map_intCast_tprod_arith (R := R) one_ne_zero 1
  rw [map_mul, map_mul, map_mul, hsum, hp1,
    map_intCast_tprod_arith (NeZero.ne 5) 2,
    map_intCast_tprod_arith (NeZero.ne 5) 3,
    map_intCast_tprod_arith (NeZero.ne 5) 5] at h
  exact h

/-- **First Rogers--Ramanujan identity (reciprocal-product form)** in `R⟦X⟧`. -/
theorem rogersRamanujan_first_mul_mod_five_eq_one {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1) *
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 4)))) = 1 := by
  set P2 : R⟦X⟧ := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))
  set P3 : R⟦X⟧ := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3))
  set P5 : R⟦X⟧ := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5))
  have hu : IsUnit (P2 * P3 * P5) :=
    ((isUnit_tprod_arith (NeZero.ne 5) (by decide)).mul
      (isUnit_tprod_arith (NeZero.ne 5) (by decide))).mul
      (isUnit_tprod_arith (NeZero.ne 5) (by decide))
  refine hu.mul_right_cancel ?_
  have hnum := rogersRamanujan_first_mul_tprod (R := R)
  rw [tprod_one_sub_X_pow_succ_eq_mod_five] at hnum
  calc _ = (∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2) *
          invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1) *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 1))) * P2 * P3 *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 4))) * P5) := by ring
    _ = 1 * (P2 * P3 * P5) := by rw [hnum, one_mul]

/-- `HasSum` companion for the first Rogers--Ramanujan series in `R⟦X⟧`. -/
theorem hasSum_rogersRamanujan_first_invOfUnit {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    HasSum
      (fun k : ℕ ↦ (X : R⟦X⟧) ^ (k ^ 2) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1)
      (invOfUnit ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 4)))) 1) := by
  set U : R⟦X⟧ := (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 1))) *
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 4)))
  have hcc : constantCoeff U = 1 := by
    dsimp only [U]
    rw [map_mul, constantCoeff_tprod_arith (NeZero.ne 5) (by decide),
      constantCoeff_tprod_arith (NeZero.ne 5) (by decide), mul_one]
  have hu : IsUnit U := isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)
  have heq : (∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2) *
      invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1) = invOfUnit U 1 :=
    hu.mul_right_cancel (by rw [rogersRamanujan_first_mul_mod_five_eq_one, invOfUnit_mul _ 1 hcc])
  exact heq ▸ (summable_rogersRamanujan_first (R := R)).hasSum

/-- **Second Rogers--Ramanujan identity (full denominator form)** in `R⟦X⟧`. -/
theorem rogersRamanujan_second_mul_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2 + k) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1) *
      (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + 1))) =
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 1))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 4))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5))) := by
  have h := congrArg (map (Int.castRingHom R)) rogersRamanujan_second_int
  have hsum : map (Int.castRingHom R)
      (∑' k : ℕ, (X : ℤ⟦X⟧) ^ (k ^ 2 + k) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : ℤ⟦X⟧) ^ (j + 1))) 1) =
      ∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2 + k) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1 := by
    have hs := (summable_rogersRamanujan_second (R := ℤ)).hasSum.map
      (map (Int.castRingHom R)).toAddMonoidHom map_intCast_continuous
    refine hs.tsum_eq.symm.trans (tsum_congr fun k ↦ ?_)
    change map (Int.castRingHom R) ((X : ℤ⟦X⟧) ^ (k ^ 2 + k) * _) = _
    rw [map_mul, map_pow, map_X, map_invOfUnit_ringHom, map_one, map_prod]
    simp
  have hp1 : map (Int.castRingHom R) (∏' j : ℕ, (1 - (X : ℤ⟦X⟧) ^ (j + 1))) =
      ∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + 1)) := by
    simpa only [one_mul] using map_intCast_tprod_arith (R := R) one_ne_zero 1
  rw [map_mul, map_mul, map_mul, hsum, hp1,
    map_intCast_tprod_arith (NeZero.ne 5) 1,
    map_intCast_tprod_arith (NeZero.ne 5) 4,
    map_intCast_tprod_arith (NeZero.ne 5) 5] at h
  exact h

/-- **Second Rogers--Ramanujan identity (shifted $j \ge 2$ numerator-product form)** in `R⟦X⟧`. -/
theorem rogersRamanujan_second_mul_tprod_add_two {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2 + k) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1) *
      (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + 2))) =
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 6))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 4))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5))) := by
  have hu : IsUnit (1 - (X : R⟦X⟧)) := isUnit_iff_constantCoeff.mpr (by simp)
  refine hu.mul_left_cancel ?_
  have hfull := rogersRamanujan_second_mul_tprod (R := R)
  rw [← one_sub_X_mul_tprod_one_sub_X_pow_add_two,
    ← one_sub_X_mul_tprod_one_sub_X_pow_five_mul_add_six] at hfull
  linear_combination hfull

/-- **Second Rogers--Ramanujan identity (reciprocal-product form)** in `R⟦X⟧`. -/
theorem rogersRamanujan_second_mul_mod_five_eq_one {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2 + k) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1) *
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3)))) = 1 := by
  set P1 : R⟦X⟧ := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 1))
  set P4 : R⟦X⟧ := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 4))
  set P5 : R⟦X⟧ := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5))
  have hu : IsUnit (P1 * P4 * P5) :=
    ((isUnit_tprod_arith (NeZero.ne 5) (by decide)).mul
      (isUnit_tprod_arith (NeZero.ne 5) (by decide))).mul
      (isUnit_tprod_arith (NeZero.ne 5) (by decide))
  refine hu.mul_right_cancel ?_
  have hnum := rogersRamanujan_second_mul_tprod (R := R)
  rw [tprod_one_sub_X_pow_succ_eq_mod_five] at hnum
  calc _ = (∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2 + k) *
          invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1) *
        (P1 * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3))) * P4 * P5) := by ring
    _ = 1 * (P1 * P4 * P5) := by rw [hnum, one_mul]

/-- `HasSum` companion for the second Rogers--Ramanujan series in `R⟦X⟧`. -/
theorem hasSum_rogersRamanujan_second_invOfUnit {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    HasSum
      (fun k : ℕ ↦ (X : R⟦X⟧) ^ (k ^ 2 + k) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1)
      (invOfUnit ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3)))) 1) := by
  set U : R⟦X⟧ := (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))) *
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3)))
  have hcc : constantCoeff U = 1 := by
    dsimp only [U]
    rw [map_mul, constantCoeff_tprod_arith (NeZero.ne 5) (by decide),
      constantCoeff_tprod_arith (NeZero.ne 5) (by decide), mul_one]
  have hu : IsUnit U := isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)
  have heq : (∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2 + k) *
      invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1) = invOfUnit U 1 :=
    hu.mul_right_cancel (by rw [rogersRamanujan_second_mul_mod_five_eq_one, invOfUnit_mul _ 1 hcc])
  exact heq ▸ (summable_rogersRamanujan_second (R := R)).hasSum

end FormalRogersRamanujan

end PowerSeries
