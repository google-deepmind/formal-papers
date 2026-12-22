module

public import PaperLib.NumberTheory.Diophantine.LinearSystem

import Mathlib.Data.Int.Interval

/-!
# Non-Negative Linear Diophantine Systems, Hilbert Bases, and Minimal Divisor Tuples

This module develops reusable arithmetic and order-theoretic infrastructure for non-negative
integer solutions of linear Diophantine equations and systems, multiplicative four-variable
factorizations, minimal positive divisor tuples for monomial divisibility, and power-divisor sets.

## Main declarations

- `Nat.mul_eq_mul_iff_exists_mul`, `Int.mul_eq_mul_iff_exists_mul`,
  `Int.mul_sub_mul_eq_zero_iff_exists_four`: four-variable multiplicative factorization.
- `Nat.mul_eq_mul_iff_exists_div_gcd`, `Int.IsNonnegTwoVarLinearSol`,
  `Int.not_exists_isNonnegTwoVarLinearSol_of_not_gcd_dvd`,
  `Int.exists_isNonnegTwoVarLinearSol_iff_of_pos`, `Int.exists_isNonnegTwoVarLinearSol_iff`,
  `Int.IsMinNonnegTwoVarLinearSol`, `Int.existsUnique_isMinNonnegTwoVarLinearSol`,
  `Int.isNonnegTwoVarLinearSol_iff_exists_add_of_isMin`: two-variable non-negative linear
  equations `n * x = m * y + b`, sharp existence criteria, and minimal-sum parametrization.
- `Set.finite_minimal_fin_nat`: Dickson finiteness of minimal elements in `Fin n → ℕ`.
- `Matrix.IsNonnegHomogSystemSol`, `Matrix.IsNonnegInhomogSystemSol`,
  `Matrix.minimalNonnegHomogSols`, `Matrix.isNonnegHomogSystemSol_iff_exists_sum_minimal`,
  `Matrix.minimalNonnegInhomogSols`, `Matrix.isNonnegInhomogSystemSol_iff_exists_add_homog`:
  Elliott–Lambert Hilbert basis generation and inhomogeneous decomposition for matrix systems.
- `Int.IsNonnegHomogSol`, `Int.IsNonnegInhomogSol`, `Int.minimalNonnegHomogSols`,
  `Int.isNonnegHomogSol_iff_exists_sum_minimal`, `Int.minimalNonnegInhomogSols`,
  `Int.isNonnegInhomogSol_iff_exists_add_homog`,
  `Int.exists_isNonnegInhomogSol_iff_tupleGcd_dvd`: single-equation Hilbert basis, inhomogeneous
  decomposition, and sign-indefinite non-negative Bézout solvability.
- `Nat.IsPosDivisorTuple`, `Nat.TupleDvd`, `Nat.IsMinimalPosDivisorTuple`,
  `Nat.IsMinimalPosDivisorTuple.eq_one_of_exp_eq_zero`,
  `Nat.IsMinimalPosDivisorTuple.prod_pow_le_natAbs_pow_one_add_sup`,
  `Nat.finite_isMinimalPosDivisorTuple`, `Nat.minimalPosDivisorTuples`,
  `Nat.isPosDivisorTuple_iff_exists_minimal`, `Nat.isPosDivisorTuple_iff_exists_minimal_mul`,
  `Nat.card_minimalPosDivisorTuples_fin_one`, `Nat.minimalPosDivisorTuples_fin_one_eq_empty`:
  minimal positive divisor tuples for monomial divisibility `q ∣ ∏ i, (U i : ℤ) ^ e i`.
- `Int.powerDivisors`, `Int.one_mem_powerDivisors`, `Int.neg_one_mem_powerDivisors`,
  `Int.finite_powerDivisors`: $k$-th power divisor sets over `ℤ`.
-/

public section

private lemma exists_minimal_of_le {n : ℕ} {R : (Fin n → ℕ) → (Fin n → ℕ) → Prop}
    {S : Set (Fin n → ℕ)} (hrefl : ∀ x, R x x) (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (hle : ∀ {a b}, b ∈ S → R a b → a ≤ b) {x : Fin n → ℕ} (hx : x ∈ S) :
    ∃ y ∈ S, (∀ z ∈ S, R z y → z = y) ∧ R y x := by
  suffices ∀ s : ℕ, ∀ w ∈ S, ∑ i, w i = s → ∃ y ∈ S, (∀ z ∈ S, R z y → z = y) ∧ R y w from
    this (∑ i, x i) x hx rfl
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro w hw hsum
    by_cases hmin : ∀ z ∈ S, R z w → z = w
    · exact ⟨w, hw, hmin, hrefl w⟩
    · push Not at hmin
      obtain ⟨z, hz, hzw, hne⟩ := hmin
      have hle_zw : z ≤ w := hle hw hzw
      have hlt : ∑ i, z i < s := hsum ▸ Finset.sum_lt_sum (fun j _ ↦ hle_zw j) <| by
        by_contra h; push Not at h
        exact hne (funext fun i ↦ le_antisymm (hle_zw i) (h i (Finset.mem_univ i)))
      obtain ⟨y, hy, hymin, hyz⟩ := ih (∑ i, z i) hlt z hz rfl
      exact ⟨y, hy, hymin, htrans hyz hzw⟩

/-! ### Four-variable multiplicative factorization -/

namespace Nat

/-- Four-variable multiplicative factorization over `ℕ`: `x * y = z * t` holds if and only if
there exist `u, v, w, r : ℕ` with `x = u * v`, `y = w * r`, `z = u * w`, and `t = v * r`. -/
theorem mul_eq_mul_iff_exists_mul {x y z t : ℕ} :
    x * y = z * t ↔ ∃ u v w r : ℕ, x = u * v ∧ y = w * r ∧ z = u * w ∧ t = v * r := by
  refine ⟨fun h ↦ ?_, by rintro ⟨u, v, w, r, rfl, rfl, rfl, rfl⟩; ring⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [zero_mul, eq_comm, mul_eq_zero] at h
    rcases h with rfl | rfl
    · exact ⟨0, t, y, 1, by ring, by ring, by ring, by ring⟩
    · exact ⟨z, 0, 1, y, by ring, by ring, by ring, by ring⟩
  · let u := Nat.gcd x z
    have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left z (Nat.pos_of_ne_zero hx)
    have hx_eq : x = u * (x / u) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x z)).symm
    have hz_eq : z = u * (z / u) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x z)).symm
    have hv_pos : 0 < x / u := Nat.pos_of_ne_zero fun hv0 ↦ hx (by simpa [hv0] using hx_eq)
    have hvy_wt : (x / u) * y = (z / u) * t := Nat.eq_of_mul_eq_mul_left hu_pos <| by
      calc u * ((x / u) * y) = x * y := by rw [← mul_assoc, ← hx_eq]
        _ = z * t := h
        _ = u * ((z / u) * t) := by rw [← mul_assoc, ← hz_eq]
    have hv_dvd_t : (x / u) ∣ t :=
      (Nat.coprime_div_gcd_div_gcd hu_pos).dvd_of_dvd_mul_left ⟨y, hvy_wt.symm⟩
    have ht_eq : t = (x / u) * (t / (x / u)) := (Nat.mul_div_cancel' hv_dvd_t).symm
    have hy_eq : y = (z / u) * (t / (x / u)) :=
      Nat.eq_of_mul_eq_mul_left hv_pos <| by rw [hvy_wt]; nth_rw 1 [ht_eq]; ring
    exact ⟨u, x / u, z / u, t / (x / u), hx_eq, hy_eq, hz_eq, ht_eq⟩

/-- Homogeneous two-variable linear equation over `ℕ`: when `n ≠ 0 ∨ m ≠ 0`, `n * x = m * y` holds
if and only if `x = (m / Nat.gcd n m) * u` and `y = (n / Nat.gcd n m) * u` for some `u : ℕ`. -/
theorem mul_eq_mul_iff_exists_div_gcd {n m x y : ℕ} (hn : n ≠ 0 ∨ m ≠ 0) :
    n * x = m * y ↔ ∃ u : ℕ, x = (m / Nat.gcd n m) * u ∧ y = (n / Nat.gcd n m) * u := by
  let d := Nat.gcd n m
  have hd_pos : 0 < d := hn.elim (fun h ↦ Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero h))
    (fun h ↦ Nat.gcd_pos_of_pos_right n (Nat.pos_of_ne_zero h))
  have hn_eq : n = d * (n / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)).symm
  have hm_eq : m = d * (m / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)).symm
  have hcop : Nat.Coprime (n / d) (m / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  constructor
  · intro h
    have h' : (n / d) * x = (m / d) * y := Nat.eq_of_mul_eq_mul_left hd_pos <| by
      calc d * ((n / d) * x) = n * x := by rw [← mul_assoc, ← hn_eq]
        _ = m * y := h
        _ = d * ((m / d) * y) := by rw [← mul_assoc, ← hm_eq]
    rcases eq_or_ne (n / d) 0 with hn0 | hn'
    · have hm1 : m / d = 1 := by simpa [hn0] using hcop
      have hy0 : y = 0 := by simpa [hn0, hm1] using h'.symm
      exact ⟨x, by rw [hm1, one_mul], by rw [hn0, hy0, zero_mul]⟩
    · have hdvd_y : (n / d) ∣ y := hcop.dvd_of_dvd_mul_left ⟨x, h'.symm⟩
      have hy_eq : y = (n / d) * (y / (n / d)) := (Nat.mul_div_cancel' hdvd_y).symm
      have hx_eq : x = (m / d) * (y / (n / d)) :=
        Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn') <| by rw [h']; nth_rw 1 [hy_eq]; ring
      exact ⟨y / (n / d), hx_eq, hy_eq⟩
  · rintro ⟨u, rfl, rfl⟩
    calc n * (m / d * u) = d * (n / d) * (m / d * u) := by rw [← hn_eq]
      _ = d * (m / d) * (n / d * u) := by ring
      _ = m * (n / d * u) := by rw [← hm_eq]

end Nat

namespace Int

/-- Four-variable multiplicative factorization over `ℤ`: `x * y = z * t` holds if and only if
there exist `u, v, w, r : ℤ` with `x = u * v`, `y = w * r`, `z = u * w`, and `t = v * r`. -/
theorem mul_eq_mul_iff_exists_mul {x y z t : ℤ} :
    x * y = z * t ↔ ∃ u v w r : ℤ, x = u * v ∧ y = w * r ∧ z = u * w ∧ t = v * r := by
  refine ⟨fun h ↦ ?_, by rintro ⟨u, v, w, r, rfl, rfl, rfl, rfl⟩; ring⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [zero_mul, eq_comm, mul_eq_zero] at h
    rcases h with rfl | rfl
    · exact ⟨0, t, y, 1, by ring, by ring, by ring, by ring⟩
    · exact ⟨z, 0, 1, y, by ring, by ring, by ring, by ring⟩
  · rcases eq_or_ne y 0 with rfl | hy
    · simp only [mul_zero, eq_comm, mul_eq_zero] at h
      rcases h with rfl | rfl
      · exact ⟨x, 1, 0, t, by ring, by ring, by ring, by ring⟩
      · exact ⟨1, x, z, 0, by ring, by ring, by ring, by ring⟩
    · have hz : z ≠ 0 := left_ne_zero_of_mul (h ▸ mul_ne_zero hx hy)
      obtain ⟨u, v, w, r, hxu, hyw, hzu, htv⟩ := Nat.mul_eq_mul_iff_exists_mul.mp <|
        (Int.natAbs_mul x y).symm.trans (h ▸ Int.natAbs_mul z t)
      have hsign : x.sign * y.sign = z.sign * t.sign := by rw [← Int.sign_mul, h, Int.sign_mul]
      have hz_sq : z.sign * z.sign = 1 := (lt_or_gt_of_ne hz).elim
        (fun hlt ↦ by rw [Int.sign_eq_neg_one_of_neg hlt]; decide)
        (fun hgt ↦ by rw [Int.sign_eq_one_of_pos hgt]; decide)
      refine ⟨u, x.sign * v, z.sign * w, z.sign * y.sign * r, ?_, ?_, ?_, ?_⟩
      · calc x = x.sign * x.natAbs := (Int.sign_mul_natAbs x).symm
          _ = u * (x.sign * v) := by rw [hxu, Nat.cast_mul]; ring
      · calc y = z.sign * z.sign * (y.sign * y.natAbs) := by
                rw [hz_sq, one_mul, Int.sign_mul_natAbs]
          _ = z.sign * w * (z.sign * y.sign * r) := by rw [hyw, Nat.cast_mul]; ring
      · calc z = z.sign * z.natAbs := (Int.sign_mul_natAbs z).symm
          _ = u * (z.sign * w) := by rw [hzu, Nat.cast_mul]; ring
      · calc t = z.sign * z.sign * (t.sign * t.natAbs) := by
                rw [hz_sq, one_mul, Int.sign_mul_natAbs]
          _ = (z.sign * t.sign) * z.sign * t.natAbs := by ring
          _ = (x.sign * y.sign) * z.sign * ((v : ℤ) * r) := by rw [← hsign, htv, Nat.cast_mul]
          _ = x.sign * v * (z.sign * y.sign * r) := by ring

/-- Four-variable bilinear zero-locus factorization over `ℤ`: `x * y - z * t = 0` holds if and
only if there exist `u, v, w, r : ℤ` with `x = u * v`, `y = w * r`, `z = u * w`, and
`t = v * r`. -/
theorem mul_sub_mul_eq_zero_iff_exists_four {x y z t : ℤ} :
    x * y - z * t = 0 ↔ ∃ u v w r : ℤ, x = u * v ∧ y = w * r ∧ z = u * w ∧ t = v * r := by
  rw [sub_eq_zero, mul_eq_mul_iff_exists_mul]

/-! ### Two-variable non-negative linear Diophantine equations -/

section TwoVarLinear

/-- Predicate asserting that `x, y : ℕ` satisfy `(n : ℤ) * x = (m : ℤ) * y + b`. -/
def IsNonnegTwoVarLinearSol (n m : ℕ) (b : ℤ) (x y : ℕ) : Prop :=
  (n : ℤ) * (x : ℤ) = (m : ℤ) * (y : ℤ) + b

@[simp, grind =]
theorem isNonnegTwoVarLinearSol_iff {n m : ℕ} {b : ℤ} {x y : ℕ} :
    IsNonnegTwoVarLinearSol n m b x y ↔ (n : ℤ) * (x : ℤ) = (m : ℤ) * (y : ℤ) + b :=
  Iff.rfl

/-- If `(Nat.gcd n m : ℤ)` does not divide `b`, then `n * x = m * y + b` has no solution in
`ℕ × ℕ`. -/
theorem not_exists_isNonnegTwoVarLinearSol_of_not_gcd_dvd {n m : ℕ} {b : ℤ}
    (h : ¬ ((Nat.gcd n m : ℤ) ∣ b)) :
    ¬ ∃ x y : ℕ, IsNonnegTwoVarLinearSol n m b x y := by
  rintro ⟨x, y, hsol⟩
  rw [isNonnegTwoVarLinearSol_iff] at hsol
  have hb : b = (n : ℤ) * (x : ℤ) - (m : ℤ) * (y : ℤ) := by linarith
  exact h <| hb ▸ dvd_sub
    (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left n m)))
    (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right n m)))

/-- When `0 < n` and `0 < m`, `n * x = m * y + b` has a non-negative solution `x, y : ℕ` if and
only if `(Nat.gcd n m : ℤ) ∣ b`. -/
theorem exists_isNonnegTwoVarLinearSol_iff_of_pos {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (b : ℤ) :
    (∃ x y : ℕ, IsNonnegTwoVarLinearSol n m b x y) ↔ (Nat.gcd n m : ℤ) ∣ b := by
  refine ⟨fun h ↦ by_contra fun hnd ↦ not_exists_isNonnegTwoVarLinearSol_of_not_gcd_dvd hnd h,
    ?_⟩
  rintro ⟨q, rfl⟩
  let x₁ : ℤ := q * Nat.gcdA n m
  let y₁ : ℤ := -q * Nat.gcdB n m
  have hxy₁ : (n : ℤ) * x₁ = (m : ℤ) * y₁ + (Nat.gcd n m : ℤ) * q := by
    dsimp only [x₁, y₁]; rw [Nat.gcd_eq_gcd_ab n m]; ring
  let k : ℕ := x₁.natAbs + y₁.natAbs
  have hx_le : -(x₁.natAbs : ℤ) ≤ x₁ := neg_le_of_abs_le (by simp)
  have hy_le : -(y₁.natAbs : ℤ) ≤ y₁ := neg_le_of_abs_le (by simp)
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hkx : (x₁.natAbs : ℤ) ≤ k := by simp [k]
  have hky : (y₁.natAbs : ℤ) ≤ k := by simp [k]
  refine ⟨(x₁ + (m : ℤ) * k).toNat, (y₁ + (n : ℤ) * k).toNat, ?_⟩
  rw [isNonnegTwoVarLinearSol_iff, Int.toNat_of_nonneg (by nlinarith),
    Int.toNat_of_nonneg (by nlinarith)]
  linarith

/-- Sharp existence characterization for `n * x = m * y + b` over `ℕ` when `n ≠ 0 ∨ m ≠ 0`: a
non-negative solution exists if and only if `(Nat.gcd n m : ℤ) ∣ b`, `n = 0 → b ≤ 0`, and
`m = 0 → 0 ≤ b`. -/
theorem exists_isNonnegTwoVarLinearSol_iff {n m : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0) (b : ℤ) :
    (∃ x y : ℕ, IsNonnegTwoVarLinearSol n m b x y) ↔
      (Nat.gcd n m : ℤ) ∣ b ∧ (n = 0 → b ≤ 0) ∧ (m = 0 → 0 ≤ b) := by
  constructor
  · rintro ⟨x, y, hsol⟩
    have hdvd : (Nat.gcd n m : ℤ) ∣ b := by_contra fun hnd ↦
      not_exists_isNonnegTwoVarLinearSol_of_not_gcd_dvd hnd ⟨x, y, hsol⟩
    rw [isNonnegTwoVarLinearSol_iff] at hsol
    refine ⟨hdvd, fun hn0 ↦ ?_, fun hm0 ↦ ?_⟩
    · subst hn0; simp only [Nat.cast_zero, zero_mul] at hsol
      have : (0 : ℤ) ≤ (m : ℤ) * y := by positivity
      linarith
    · subst hm0; simp only [Nat.cast_zero, zero_mul, zero_add] at hsol
      have : (0 : ℤ) ≤ (n : ℤ) * x := by positivity
      linarith
  · rintro ⟨hdvd, hn0, hm0⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hm_pos : (0 : ℤ) < m := by
        exact_mod_cast Nat.pos_of_ne_zero (hnm.resolve_left (by simp))
      rw [Nat.gcd_zero_left] at hdvd
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨0, (-q).toNat, ?_⟩
      rw [isNonnegTwoVarLinearSol_iff, Int.toNat_of_nonneg (by nlinarith [hn0 rfl]), hq]; ring
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hn_pos' : (0 : ℤ) < n := by exact_mod_cast hn_pos
        rw [Nat.gcd_zero_right] at hdvd
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨q.toNat, 0, ?_⟩
        rw [isNonnegTwoVarLinearSol_iff, Int.toNat_of_nonneg (by nlinarith [hm0 rfl]), hq]; ring
      · exact (exists_isNonnegTwoVarLinearSol_iff_of_pos hn_pos hm_pos b).mpr hdvd

/-- Predicate asserting that `(x₀, y₀) : ℕ × ℕ` solves `n * x = m * y + b` and minimizes `x + y`
among all non-negative integer solutions. -/
def IsMinNonnegTwoVarLinearSol (n m : ℕ) (b : ℤ) (x₀ y₀ : ℕ) : Prop :=
  IsNonnegTwoVarLinearSol n m b x₀ y₀ ∧
    ∀ x y : ℕ, IsNonnegTwoVarLinearSol n m b x y → x₀ + y₀ ≤ x + y

@[simp, grind =]
theorem isMinNonnegTwoVarLinearSol_iff {n m : ℕ} {b : ℤ} {x₀ y₀ : ℕ} :
    IsMinNonnegTwoVarLinearSol n m b x₀ y₀ ↔
      IsNonnegTwoVarLinearSol n m b x₀ y₀ ∧
        ∀ x y : ℕ, IsNonnegTwoVarLinearSol n m b x y → x₀ + y₀ ≤ x + y :=
  Iff.rfl

private lemma le_of_mul_sub_eq_mul_sub {n m x₀ y₀ x y : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0)
    (hsum : x₀ + y₀ ≤ x + y) (hdiff : (n : ℤ) * ((x : ℤ) - x₀) = (m : ℤ) * ((y : ℤ) - y₀)) :
    x₀ ≤ x := by
  by_contra hlt; push Not at hlt
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero, zero_mul] at hdiff
    have hm_pos : (0 : ℤ) < m := by
      exact_mod_cast Nat.pos_of_ne_zero (hnm.resolve_left (by simp))
    have : (y : ℤ) - y₀ = 0 := mul_left_cancel₀ (ne_of_gt hm_pos) (by linarith)
    omega
  · have hn_pos' : (0 : ℤ) < n := by exact_mod_cast hn_pos
    have : (m : ℤ) * ((y : ℤ) - y₀) < 0 := by nlinarith
    have : (y : ℤ) - y₀ < 0 := by nlinarith
    omega

private lemma isMinNonnegTwoVarLinearSol_le {n m : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0) {b : ℤ}
    {x₀ y₀ x y : ℕ} (hmin : IsMinNonnegTwoVarLinearSol n m b x₀ y₀)
    (hsol : IsNonnegTwoVarLinearSol n m b x y) :
    x₀ ≤ x ∧ y₀ ≤ y := by
  have hsum := hmin.2 x y hsol
  have h0 := hmin.1
  rw [isNonnegTwoVarLinearSol_iff] at h0 hsol
  have hdiff : (n : ℤ) * ((x : ℤ) - x₀) = (m : ℤ) * ((y : ℤ) - y₀) := by linarith
  exact ⟨le_of_mul_sub_eq_mul_sub hnm hsum hdiff,
    le_of_mul_sub_eq_mul_sub hnm.symm (by omega) hdiff.symm⟩

/-- Whenever `n ≠ 0 ∨ m ≠ 0` and `n * x = m * y + b` admits a non-negative solution, there exists
a unique pair `(x₀, y₀) : ℕ × ℕ` satisfying `Int.IsMinNonnegTwoVarLinearSol n m b x₀ y₀`. -/
theorem existsUnique_isMinNonnegTwoVarLinearSol {n m : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0) {b : ℤ}
    (hex : ∃ x y : ℕ, IsNonnegTwoVarLinearSol n m b x y) :
    ∃! p : ℕ × ℕ, IsMinNonnegTwoVarLinearSol n m b p.1 p.2 := by
  classical
  have hex_sum : ∃ s : ℕ, ∃ p : ℕ × ℕ, IsNonnegTwoVarLinearSol n m b p.1 p.2 ∧ p.1 + p.2 = s :=
    let ⟨x, y, hxy⟩ := hex; ⟨x + y, (x, y), hxy, rfl⟩
  obtain ⟨p₀, hp₀, hsum₀⟩ := Nat.find_spec hex_sum
  have hmin : IsMinNonnegTwoVarLinearSol n m b p₀.1 p₀.2 :=
    ⟨hp₀, fun x y hxy ↦ hsum₀ ▸ Nat.find_min' hex_sum ⟨(x, y), hxy, rfl⟩⟩
  refine ⟨p₀, hmin, fun p₁ hp₁ ↦ ?_⟩
  have h1 := isMinNonnegTwoVarLinearSol_le hnm hmin hp₁.1
  have h2 := isMinNonnegTwoVarLinearSol_le hnm hp₁ hmin.1
  exact Prod.ext (le_antisymm h2.1 h1.1) (le_antisymm h2.2 h1.2)

/-- Complete parametrization of non-negative solutions to `n * x = m * y + b` (`n ≠ 0 ∨ m ≠ 0`) from
the minimal-sum solution `(x₀, y₀)`: `(x, y)` is a solution if and only if
`x = x₀ + (m / Nat.gcd n m) * u` and `y = y₀ + (n / Nat.gcd n m) * u` for some `u : ℕ`. -/
theorem isNonnegTwoVarLinearSol_iff_exists_add_of_isMin {n m : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0) {b : ℤ}
    {x₀ y₀ : ℕ} (hmin : IsMinNonnegTwoVarLinearSol n m b x₀ y₀) (x y : ℕ) :
    IsNonnegTwoVarLinearSol n m b x y ↔
      ∃ u : ℕ, x = x₀ + (m / Nat.gcd n m) * u ∧ y = y₀ + (n / Nat.gcd n m) * u := by
  constructor
  · intro hxy
    have ⟨hx_ge, hy_ge⟩ := isMinNonnegTwoVarLinearSol_le hnm hmin hxy
    have hhom_int : (n : ℤ) * ((x - x₀ : ℕ) : ℤ) = (m : ℤ) * ((y - y₀ : ℕ) : ℤ) := by
      have h0 := hmin.1; rw [isNonnegTwoVarLinearSol_iff] at h0 hxy
      rw [Nat.cast_sub hx_ge, Nat.cast_sub hy_ge]; linarith
    obtain ⟨u, hux, huy⟩ := (Nat.mul_eq_mul_iff_exists_div_gcd hnm).mp (by exact_mod_cast hhom_int)
    exact ⟨u, by omega, by omega⟩
  · rintro ⟨u, rfl, rfl⟩
    have hhom_int : (n : ℤ) * (((m / Nat.gcd n m) * u : ℕ) : ℤ) =
        (m : ℤ) * (((n / Nat.gcd n m) * u : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_eq_mul_iff_exists_div_gcd hnm).mpr ⟨u, rfl, rfl⟩
    have h0 := hmin.1; rw [isNonnegTwoVarLinearSol_iff] at h0 ⊢
    push_cast at hhom_int ⊢; linarith

/-- Positive witness: `(1, 1)` is the minimal-sum non-negative solution to `3 * x = 2 * y + 1`. -/
theorem isMinNonnegTwoVarLinearSol_three_two_one : IsMinNonnegTwoVarLinearSol 3 2 1 1 1 :=
  ⟨by rw [isNonnegTwoVarLinearSol_iff]; norm_num,
    fun x y hxy ↦ by rw [isNonnegTwoVarLinearSol_iff] at hxy; omega⟩

/-- Negative witness for minimality: `(3, 4)` solves `3 * x = 2 * y + 1` but is not minimal. -/
theorem not_isMinNonnegTwoVarLinearSol_three_two_one_three_four :
    IsNonnegTwoVarLinearSol 3 2 1 3 4 ∧ ¬ IsMinNonnegTwoVarLinearSol 3 2 1 3 4 :=
  ⟨by rw [isNonnegTwoVarLinearSol_iff]; norm_num,
    fun hmin ↦ by have := hmin.2 1 1 isMinNonnegTwoVarLinearSol_three_two_one.1; omega⟩

/-- Sharpness witness: for `(n, m, b) = (1, 0, -1)`, `(Nat.gcd 1 0 : ℤ) ∣ (-1 : ℤ)` holds yet
`1 * x = 0 * y + (-1)` has no non-negative solution in `ℕ × ℕ`. -/
theorem not_exists_isNonnegTwoVarLinearSol_one_zero_neg_one :
    ((Nat.gcd 1 0 : ℤ) ∣ (-1 : ℤ)) ∧ ¬ ∃ x y : ℕ, IsNonnegTwoVarLinearSol 1 0 (-1) x y :=
  ⟨by norm_num, fun ⟨_, _, hxy⟩ ↦ by rw [isNonnegTwoVarLinearSol_iff] at hxy; omega⟩

end TwoVarLinear

end Int

/-! ### Dickson finiteness and Elliott–Lambert Hilbert bases on `Fin n → ℕ` -/

namespace Set

/-- **Dickson's lemma for minimal elements in `Fin n → ℕ`.** For any subset `S : Set (Fin n → ℕ)`,
the set of coordinatewise-minimal elements `{x ∈ S | ∀ y ∈ S, y ≤ x → y = x}` is finite. -/
theorem finite_minimal_fin_nat {n : ℕ} (S : Set (Fin n → ℕ)) :
    {x ∈ S | ∀ y ∈ S, y ≤ x → y = x}.Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain fun _ hx _ hy hne hle ↦ hne (hy.2 _ hx.1 hle)

end Set

namespace Matrix

section NonnegLinearSystems

variable {m n : ℕ}

/-- Predicate asserting that `x : Fin n → ℕ` solves `∀ j, ∑ i, A j i * (x i : ℤ) = 0`. -/
def IsNonnegHomogSystemSol (A : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℕ) : Prop :=
  ∀ j, ∑ i, A j i * (x i : ℤ) = 0

@[simp, grind =]
theorem isNonnegHomogSystemSol_iff {A : Matrix (Fin m) (Fin n) ℤ} {x : Fin n → ℕ} :
    A.IsNonnegHomogSystemSol x ↔ ∀ j, ∑ i, A j i * (x i : ℤ) = 0 := Iff.rfl

/-- Predicate asserting that `x : Fin n → ℕ` solves `∀ j, ∑ i, A j i * (x i : ℤ) = b j`. -/
def IsNonnegInhomogSystemSol (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (x : Fin n → ℕ) :
    Prop :=
  ∀ j, ∑ i, A j i * (x i : ℤ) = b j

@[simp, grind =]
theorem isNonnegInhomogSystemSol_iff {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {x : Fin n → ℕ} :
    A.IsNonnegInhomogSystemSol b x ↔ ∀ j, ∑ i, A j i * (x i : ℤ) = b j := Iff.rfl

private lemma sum_sub_of_le {A : Matrix (Fin m) (Fin n) ℤ} {x y : Fin n → ℕ} (hle : y ≤ x)
    (j : Fin m) :
    ∑ i, A j i * (((x - y) i : ℕ) : ℤ) + ∑ i, A j i * (y i : ℤ) = ∑ i, A j i * (x i : ℤ) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← mul_add, Pi.sub_apply, Nat.cast_sub (hle i), sub_add_cancel]

/-- The finite Hilbert basis of nonzero coordinatewise-minimal solutions to the homogeneous
non-negative integer matrix system `A *ᵥ x = 0`. -/
noncomputable def minimalNonnegHomogSols (A : Matrix (Fin m) (Fin n) ℤ) : Finset (Fin n → ℕ) :=
  (Set.finite_minimal_fin_nat {x : Fin n → ℕ | x ≠ 0 ∧ A.IsNonnegHomogSystemSol x}).toFinset

@[simp, grind =]
theorem mem_minimalNonnegHomogSols_iff {A : Matrix (Fin m) (Fin n) ℤ} {v : Fin n → ℕ} :
    v ∈ A.minimalNonnegHomogSols ↔
      (v ≠ 0 ∧ A.IsNonnegHomogSystemSol v) ∧
        ∀ w : Fin n → ℕ, (w ≠ 0 ∧ A.IsNonnegHomogSystemSol w) → w ≤ v → w = v :=
  Set.Finite.mem_toFinset _

/-- **Elliott–Lambert Hilbert basis theorem for homogeneous systems.** A tuple `x : Fin n → ℕ`
solves `A *ᵥ x = 0` if and only if `x` is a non-negative integer linear combination of the finite
Hilbert basis `A.minimalNonnegHomogSols`. -/
theorem isNonnegHomogSystemSol_iff_exists_sum_minimal (A : Matrix (Fin m) (Fin n) ℤ)
    (x : Fin n → ℕ) :
    A.IsNonnegHomogSystemSol x ↔
      ∃ c : (Fin n → ℕ) → ℕ, x = ∑ v ∈ A.minimalNonnegHomogSols, c v • v := by
  classical
  constructor
  · suffices ∀ s : ℕ, ∀ w : Fin n → ℕ, ∑ i, w i = s → A.IsNonnegHomogSystemSol w →
        ∃ c : (Fin n → ℕ) → ℕ, w = ∑ v ∈ A.minimalNonnegHomogSols, c v • v from
      fun hx ↦ this (∑ i, x i) x rfl hx
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro w hsum hw
      by_cases hw0 : w = 0
      · subst hw0; exact ⟨0, by simp⟩
      · obtain ⟨v, hv, hvmin, hvw⟩ := exists_minimal_of_le (R := (· ≤ ·))
          (S := {y | y ≠ 0 ∧ A.IsNonnegHomogSystemSol y}) (fun _ ↦ le_rfl)
          (fun h1 h2 ↦ h1.trans h2) (fun _ h ↦ h) ⟨hw0, hw⟩
        have hv_mem : v ∈ A.minimalNonnegHomogSols :=
          mem_minimalNonnegHomogSols_iff.mpr ⟨hv, hvmin⟩
        have hv_pos : 0 < ∑ i, v i := Nat.pos_of_ne_zero fun h0 ↦
          hv.1 (funext fun i ↦ Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i))
        have hsum_add : ∑ i, (w - v) i + ∑ i, v i = ∑ i, w i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hvw i)
        have hw'_sol : A.IsNonnegHomogSystemSol (w - v) := fun j ↦ by
          have := sum_sub_of_le (A := A) hvw j; rw [hw j, hv.2 j, add_zero] at this; exact this
        obtain ⟨c', hc'⟩ := ih (∑ i, (w - v) i) (by omega) (w - v) rfl hw'_sol
        refine ⟨Function.update c' v (c' v + 1), ?_⟩
        rw [← Finset.add_sum_erase _ _ hv_mem, Function.update_self, add_smul, one_smul,
          Finset.sum_congr rfl fun u hu ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]]
        have hadd : (w - v) + v = w := funext fun i ↦ Nat.sub_add_cancel (hvw i)
        rw [← hadd, hc', ← Finset.add_sum_erase _ _ hv_mem]; abel
  · rintro ⟨c, rfl⟩ j
    have hswap : ∑ i, A j i * (((∑ v ∈ A.minimalNonnegHomogSols, c v • v) i : ℕ) : ℤ) =
        ∑ v ∈ A.minimalNonnegHomogSols, (c v : ℤ) * ∑ i, A j i * (v i : ℤ) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sum, Nat.cast_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hswap]
    exact Finset.sum_eq_zero fun v hv ↦ by
      rw [(mem_minimalNonnegHomogSols_iff.mp hv).1.2 j, mul_zero]

/-- The finite set of coordinatewise-minimal non-negative integer solutions to the inhomogeneous
matrix system `A *ᵥ x = b`. -/
noncomputable def minimalNonnegInhomogSols (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    Finset (Fin n → ℕ) :=
  (Set.finite_minimal_fin_nat {x : Fin n → ℕ | A.IsNonnegInhomogSystemSol b x}).toFinset

@[simp, grind =]
theorem mem_minimalNonnegInhomogSols_iff {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {x₀ : Fin n → ℕ} :
    x₀ ∈ A.minimalNonnegInhomogSols b ↔
      A.IsNonnegInhomogSystemSol b x₀ ∧
        ∀ y : Fin n → ℕ, A.IsNonnegInhomogSystemSol b y → y ≤ x₀ → y = x₀ :=
  Set.Finite.mem_toFinset _

/-- **Minimal-plus-homogeneous decomposition for inhomogeneous systems.** A tuple `x : Fin n → ℕ`
solves `A *ᵥ x = b` if and only if `x = x₀ + h` for some minimal solution
`x₀ ∈ A.minimalNonnegInhomogSols b` and homogeneous solution `h`. -/
theorem isNonnegInhomogSystemSol_iff_exists_add_homog (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (x : Fin n → ℕ) :
    A.IsNonnegInhomogSystemSol b x ↔
      ∃ x₀ ∈ A.minimalNonnegInhomogSols b,
        ∃ h : Fin n → ℕ, A.IsNonnegHomogSystemSol h ∧ x = x₀ + h := by
  constructor
  · intro hx
    obtain ⟨x₀, hx₀, hmin, hle⟩ := exists_minimal_of_le (R := (· ≤ ·))
      (S := {y | A.IsNonnegInhomogSystemSol b y}) (fun _ ↦ le_rfl)
      (fun h1 h2 ↦ h1.trans h2) (fun _ h ↦ h) hx
    refine ⟨x₀, mem_minimalNonnegInhomogSols_iff.mpr ⟨hx₀, hmin⟩, x - x₀, fun j ↦ ?_,
      funext fun i ↦ (Nat.add_sub_of_le (hle i)).symm⟩
    have := sum_sub_of_le (A := A) hle j; rw [hx₀ j, hx j] at this; linarith
  · rintro ⟨x₀, hx₀, h, hh, rfl⟩ j
    have hx₀_sol := (mem_minimalNonnegInhomogSols_iff.mp hx₀).1
    simp only [Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib, hx₀_sol j, hh j,
      add_zero]

/-- Positive and negative witnesses for `Matrix.IsNonnegHomogSystemSol` and
`Matrix.IsNonnegInhomogSystemSol` on `Fin 2 → ℕ`. -/
theorem exists_fin_two_nonnegSystemSol_witnesses :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (x : Fin 2 → ℕ), x ≠ 0 ∧ A.IsNonnegHomogSystemSol x) ∧
      (∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (x : Fin 2 → ℕ), ¬ A.IsNonnegHomogSystemSol x) ∧
      (∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (b : Fin 2 → ℤ) (x : Fin 2 → ℕ),
        A.IsNonnegInhomogSystemSol b x) ∧
      (∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (b : Fin 2 → ℤ) (x : Fin 2 → ℕ),
        ¬ A.IsNonnegInhomogSystemSol b x) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ i ↦ if i = 0 then 2 else -3
  refine ⟨⟨A, ![3, 2], fun h ↦ by simpa using congrFun h 0,
    fun j ↦ by fin_cases j <;> simp [A, Fin.sum_univ_two]⟩,
    ⟨A, ![1, 1], fun h ↦ by have h0 := h 0; simp [A, Fin.sum_univ_two] at h0⟩,
    ⟨A, ![1, 1], ![2, 1], fun j ↦ by fin_cases j <;> simp [A, Fin.sum_univ_two]⟩,
    ⟨A, ![1, 1], ![0, 0], fun h ↦ by have h0 := h 0; simp [A, Fin.sum_univ_two] at h0⟩⟩

end NonnegLinearSystems

end Matrix

namespace Int

section SingleNonnegLinear

variable {n : ℕ}

/-- Predicate asserting that `x : Fin n → ℕ` solves `∑ i, a i * (x i : ℤ) = 0`. -/
def IsNonnegHomogSol (a : Fin n → ℤ) (x : Fin n → ℕ) : Prop := ∑ i, a i * (x i : ℤ) = 0

@[simp, grind =]
theorem isNonnegHomogSol_iff {a : Fin n → ℤ} {x : Fin n → ℕ} :
    IsNonnegHomogSol a x ↔ ∑ i, a i * (x i : ℤ) = 0 := Iff.rfl

/-- Predicate asserting that `x : Fin n → ℕ` solves `∑ i, a i * (x i : ℤ) = b`. -/
def IsNonnegInhomogSol (a : Fin n → ℤ) (b : ℤ) (x : Fin n → ℕ) : Prop := ∑ i, a i * (x i : ℤ) = b

@[simp, grind =]
theorem isNonnegInhomogSol_iff {a : Fin n → ℤ} {b : ℤ} {x : Fin n → ℕ} :
    IsNonnegInhomogSol a b x ↔ ∑ i, a i * (x i : ℤ) = b := Iff.rfl

private lemma isNonnegHomogSol_iff_matrix (a : Fin n → ℤ) (x : Fin n → ℕ) :
    IsNonnegHomogSol a x ↔ (Matrix.of fun (_ : Fin 1) ↦ a).IsNonnegHomogSystemSol x := by
  simp [Matrix.IsNonnegHomogSystemSol, IsNonnegHomogSol]

private lemma isNonnegInhomogSol_iff_matrix (a : Fin n → ℤ) (b : ℤ) (x : Fin n → ℕ) :
    IsNonnegInhomogSol a b x ↔
      (Matrix.of fun (_ : Fin 1) ↦ a).IsNonnegInhomogSystemSol (fun _ ↦ b) x := by
  simp [Matrix.IsNonnegInhomogSystemSol, IsNonnegInhomogSol]

/-- The finite Hilbert basis of nonzero coordinatewise-minimal solutions to
`∑ i, a i * (x i : ℤ) = 0`. -/
noncomputable def minimalNonnegHomogSols (a : Fin n → ℤ) : Finset (Fin n → ℕ) :=
  (Matrix.of fun (_ : Fin 1) ↦ a).minimalNonnegHomogSols

@[simp, grind =]
theorem mem_minimalNonnegHomogSols_iff {a : Fin n → ℤ} {v : Fin n → ℕ} :
    v ∈ minimalNonnegHomogSols a ↔
      (v ≠ 0 ∧ IsNonnegHomogSol a v) ∧
        ∀ w : Fin n → ℕ, (w ≠ 0 ∧ IsNonnegHomogSol a w) → w ≤ v → w = v := by
  simp only [minimalNonnegHomogSols, Matrix.mem_minimalNonnegHomogSols_iff,
    isNonnegHomogSol_iff_matrix]

/-- **Elliott–Lambert Hilbert basis theorem for a single homogeneous equation.** A tuple
`x : Fin n → ℕ` satisfies `∑ i, a i * (x i : ℤ) = 0` if and only if `x` is a non-negative integer
linear combination of `Int.minimalNonnegHomogSols a`. -/
theorem isNonnegHomogSol_iff_exists_sum_minimal (a : Fin n → ℤ) (x : Fin n → ℕ) :
    IsNonnegHomogSol a x ↔
      ∃ c : (Fin n → ℕ) → ℕ, x = ∑ v ∈ minimalNonnegHomogSols a, c v • v := by
  rw [isNonnegHomogSol_iff_matrix, minimalNonnegHomogSols]
  exact Matrix.isNonnegHomogSystemSol_iff_exists_sum_minimal _ x

/-- The finite set of coordinatewise-minimal non-negative solutions to
`∑ i, a i * (x i : ℤ) = b`. -/
noncomputable def minimalNonnegInhomogSols (a : Fin n → ℤ) (b : ℤ) : Finset (Fin n → ℕ) :=
  (Matrix.of fun (_ : Fin 1) ↦ a).minimalNonnegInhomogSols (fun _ ↦ b)

@[simp, grind =]
theorem mem_minimalNonnegInhomogSols_iff {a : Fin n → ℤ} {b : ℤ} {x₀ : Fin n → ℕ} :
    x₀ ∈ minimalNonnegInhomogSols a b ↔
      IsNonnegInhomogSol a b x₀ ∧
        ∀ y : Fin n → ℕ, IsNonnegInhomogSol a b y → y ≤ x₀ → y = x₀ := by
  simp only [minimalNonnegInhomogSols, Matrix.mem_minimalNonnegInhomogSols_iff,
    isNonnegInhomogSol_iff_matrix]

/-- **Minimal-plus-homogeneous decomposition for a single inhomogeneous equation.** A tuple
`x : Fin n → ℕ` satisfies `∑ i, a i * (x i : ℤ) = b` if and only if `x = x₀ + h` for some
minimal solution `x₀ ∈ Int.minimalNonnegInhomogSols a b` and homogeneous solution `h`. -/
theorem isNonnegInhomogSol_iff_exists_add_homog (a : Fin n → ℤ) (b : ℤ) (x : Fin n → ℕ) :
    IsNonnegInhomogSol a b x ↔
      ∃ x₀ ∈ minimalNonnegInhomogSols a b,
        ∃ h : Fin n → ℕ, IsNonnegHomogSol a h ∧ x = x₀ + h := by
  rw [isNonnegInhomogSol_iff_matrix, minimalNonnegInhomogSols,
    Matrix.isNonnegInhomogSystemSol_iff_exists_add_homog]
  simp only [isNonnegHomogSol_iff_matrix]

/-- **Sign-indefinite non-negative Bézout solvability.** If `a : Fin n → ℤ` has both a strictly
positive entry and a strictly negative entry, then `∑ i, a i * (x i : ℤ) = b` has a non-negative
integer solution `x : Fin n → ℕ` if and only if `(Int.tupleGcd a : ℤ) ∣ b`. -/
theorem exists_isNonnegInhomogSol_iff_tupleGcd_dvd {a : Fin n → ℤ}
    (hpos : ∃ i : Fin n, 0 < a i) (hneg : ∃ j : Fin n, a j < 0) (b : ℤ) :
    (∃ x : Fin n → ℕ, IsNonnegInhomogSol a b x) ↔ (Int.tupleGcd a : ℤ) ∣ b := by
  constructor
  · rintro ⟨x, hx⟩
    rw [isNonnegInhomogSol_iff] at hx
    exact hx ▸ Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (Int.tupleGcd_dvd a i)
  · intro hdvd
    obtain ⟨z, hz⟩ := Matrix.isRowLinearSolvable_iff.mp
      ((Matrix.isRowLinearSolvable_int_iff_tupleGcd_dvd a b).mpr hdvd)
    obtain ⟨i₀, hi₀⟩ := hpos; obtain ⟨j₀, hj₀⟩ := hneg
    let P : ℤ := ∑ k : Fin n, if 0 < a k then a k else 0
    let N : ℤ := ∑ k : Fin n, if a k < 0 then -a k else 0
    have hP_pos : 0 < P := lt_of_lt_of_le hi₀ <| by
      simpa [hi₀] using Finset.single_le_sum (f := fun k ↦ if 0 < a k then a k else 0)
        (fun k _ ↦ by split_ifs <;> omega) (Finset.mem_univ i₀)
    have hN_pos : 0 < N := lt_of_lt_of_le (neg_pos.mpr hj₀) <| by
      simpa [hj₀] using Finset.single_le_sum (f := fun k ↦ if a k < 0 then -a k else 0)
        (fun k _ ↦ by split_ifs <;> omega) (Finset.mem_univ j₀)
    let h : Fin n → ℤ := fun k ↦ if 0 < a k then N else if a k < 0 then P else 1
    have hh_ge : ∀ k, 1 ≤ h k := fun k ↦ by dsimp only [h]; split_ifs <;> omega
    have hh_sum : ∑ k : Fin n, a k * h k = 0 := by
      have hsplit (k : Fin n) : a k * h k =
          (if 0 < a k then a k else 0) * N - (if a k < 0 then -a k else 0) * P := by
        dsimp only [h]
        by_cases h1 : 0 < a k
        · simp [h1, show ¬ a k < 0 by omega]
        · by_cases h2 : a k < 0
          · simp [h1, h2]
          · simp [show a k = 0 by omega]
      calc ∑ k : Fin n, a k * h k
          = (∑ k : Fin n, (if 0 < a k then a k else 0) * N) -
              (∑ k : Fin n, (if a k < 0 then -a k else 0) * P) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ hsplit k
        _ = P * N - N * P := by rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ = 0 := by ring
    let M : ℤ := ∑ k : Fin n, ((z k).natAbs : ℤ)
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _
    have hx_nonneg (k : Fin n) : 0 ≤ z k + M * h k := by
      have hzk : ((z k).natAbs : ℤ) ≤ M := Finset.single_le_sum
        (f := fun j : Fin n ↦ ((z j).natAbs : ℤ)) (fun j _ ↦ Nat.cast_nonneg _) (Finset.mem_univ k)
      have hneg_abs : -((z k).natAbs : ℤ) ≤ z k := neg_le_of_abs_le (by simp)
      nlinarith [hh_ge k]
    refine ⟨fun k ↦ (z k + M * h k).toNat, ?_⟩
    rw [isNonnegInhomogSol_iff]
    have hdot : ∑ k : Fin n, a k * z k = b := hz
    calc ∑ k : Fin n, a k * ((z k + M * h k).toNat : ℤ)
        = (∑ k : Fin n, a k * z k) + M * (∑ k : Fin n, a k * h k) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Int.toNat_of_nonneg (hx_nonneg k)]; ring
      _ = b := by rw [hdot, hh_sum, mul_zero, add_zero]

/-- Positive and negative witnesses for `Int.IsNonnegHomogSol` and `Int.IsNonnegInhomogSol` on
`Fin 2 → ℕ`. -/
theorem exists_fin_two_nonnegSol_witnesses :
    (∃ (a : Fin 2 → ℤ) (x : Fin 2 → ℕ), x ≠ 0 ∧ IsNonnegHomogSol a x) ∧
      (∃ (a : Fin 2 → ℤ) (x : Fin 2 → ℕ), ¬ IsNonnegHomogSol a x) ∧
      (∃ (a : Fin 2 → ℤ) (b : ℤ) (x : Fin 2 → ℕ), IsNonnegInhomogSol a b x) ∧
      (∃ (a : Fin 2 → ℤ) (b : ℤ) (x : Fin 2 → ℕ), ¬ IsNonnegInhomogSol a b x) :=
  ⟨⟨![2, -3], ![3, 2], fun h ↦ by simpa using congrFun h 0,
    by simp [IsNonnegHomogSol, Fin.sum_univ_two]⟩,
    ⟨![2, -3], ![1, 1], by simp [IsNonnegHomogSol, Fin.sum_univ_two]⟩,
    ⟨![2, -3], 1, ![2, 1], by simp [IsNonnegInhomogSol, Fin.sum_univ_two]⟩,
    ⟨![2, -3], 1, ![0, 0], by simp [IsNonnegInhomogSol, Fin.sum_univ_two]⟩⟩

end SingleNonnegLinear

end Int

/-! ### Minimal positive divisor tuples for monomial divisibility -/

namespace Nat

section MinimalPosDivisorTuples

variable {n : ℕ}

/-- Predicate asserting that `U : Fin n → ℕ` is positive and `q ∣ ∏ i, (U i : ℤ) ^ e i`. -/
def IsPosDivisorTuple (e : Fin n → ℕ) (q : ℤ) (U : Fin n → ℕ) : Prop :=
  (∀ i, 0 < U i) ∧ q ∣ ∏ i, (U i : ℤ) ^ e i

@[simp, grind =]
theorem isPosDivisorTuple_iff {e : Fin n → ℕ} {q : ℤ} {U : Fin n → ℕ} :
    IsPosDivisorTuple e q U ↔ (∀ i, 0 < U i) ∧ q ∣ ∏ i, (U i : ℤ) ^ e i := Iff.rfl

private lemma isPosDivisorTuple_iff_natAbs_dvd {e : Fin n → ℕ} {q : ℤ} {U : Fin n → ℕ} :
    IsPosDivisorTuple e q U ↔ (∀ i, 0 < U i) ∧ q.natAbs ∣ ∏ i, U i ^ e i := by
  rw [isPosDivisorTuple_iff]
  refine and_congr_right fun _ ↦ ?_
  have hcast : ((∏ i, U i ^ e i : ℕ) : ℤ) = ∏ i, (U i : ℤ) ^ e i := by push_cast; rfl
  rw [← hcast, ← Int.ofNat_dvd_right]

/-- Componentwise divisibility on `Fin n → ℕ`: `V i ∣ U i` for every index `i : Fin n`. -/
def TupleDvd (V U : Fin n → ℕ) : Prop := ∀ i, V i ∣ U i

@[simp, grind =]
theorem tupleDvd_iff {V U : Fin n → ℕ} : TupleDvd V U ↔ ∀ i, V i ∣ U i := Iff.rfl

/-- Reflexivity of `Nat.TupleDvd`. -/
theorem TupleDvd.refl (U : Fin n → ℕ) : TupleDvd U U := fun _ ↦ dvd_rfl

/-- Transitivity of `Nat.TupleDvd`. -/
theorem TupleDvd.trans {a b c : Fin n → ℕ} (hab : TupleDvd a b) (hbc : TupleDvd b c) :
    TupleDvd a c := fun i ↦ dvd_trans (hab i) (hbc i)

/-- Predicate asserting that `U` is a componentwise-minimal positive divisor tuple for `(e, q)`. -/
def IsMinimalPosDivisorTuple (e : Fin n → ℕ) (q : ℤ) (U : Fin n → ℕ) : Prop :=
  IsPosDivisorTuple e q U ∧ ∀ V, IsPosDivisorTuple e q V → TupleDvd V U → V = U

@[simp, grind =]
theorem isMinimalPosDivisorTuple_iff {e : Fin n → ℕ} {q : ℤ} {U : Fin n → ℕ} :
    IsMinimalPosDivisorTuple e q U ↔
      IsPosDivisorTuple e q U ∧ ∀ V, IsPosDivisorTuple e q V → TupleDvd V U → V = U := Iff.rfl

/-- Every coordinate with exponent `e i = 0` in a minimal positive divisor tuple equals `1`. -/
theorem IsMinimalPosDivisorTuple.eq_one_of_exp_eq_zero {e : Fin n → ℕ} {q : ℤ} {U : Fin n → ℕ}
    (hU : IsMinimalPosDivisorTuple e q U) {i : Fin n} (hei : e i = 0) : U i = 1 := by
  let V : Fin n → ℕ := fun j ↦ if j = i then 1 else U j
  have hV_pow : (∏ j, (V j : ℤ) ^ e j) = ∏ j, (U j : ℤ) ^ e j :=
    Finset.prod_congr rfl fun j _ ↦ by
      dsimp only [V]; split_ifs with hji; · subst hji; simp [hei]
      · rfl
  have hVU : V = U := hU.2 V
    ⟨fun j ↦ by dsimp only [V]; split_ifs; exacts [Nat.zero_lt_one, hU.1.1 j],
      hV_pow.symm ▸ hU.1.2⟩
    (fun j ↦ by dsimp only [V]; split_ifs; exacts [one_dvd _, dvd_rfl])
  simpa [V] using (congrFun hVU i).symm

private lemma gcd_pow_dvd_pow_gcd (a k m : ℕ) : (a ^ m).gcd k ∣ (a.gcd k) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact dvd_trans (Nat.gcd_mul_left_dvd_mul_gcd k (a ^ m) a) (Nat.mul_dvd_mul ih dvd_rfl)

private lemma gcd_prod_dvd_prod_gcd {ι : Type*} (s : Finset ι) (f : ι → ℕ) (k : ℕ) :
    (∏ i ∈ s, f i).gcd k ∣ ∏ i ∈ s, (f i).gcd k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact dvd_trans (Nat.gcd_mul_left_dvd_mul_gcd k (f j) (∏ i ∈ s, f i))
      (Nat.mul_dvd_mul dvd_rfl ih)

/-- Every coordinate `U i` of a minimal positive divisor tuple for `(e, q)` divides `q.natAbs`. -/
theorem IsMinimalPosDivisorTuple.dvd_natAbs {e : Fin n → ℕ} {q : ℤ} {U : Fin n → ℕ}
    (hU : IsMinimalPosDivisorTuple e q U) (i : Fin n) :
    U i ∣ q.natAbs := by
  let V : Fin n → ℕ := fun j ↦ (U j).gcd q.natAbs
  have hV_dvd_q : q.natAbs ∣ ∏ j, V j ^ e j := by
    rw [← Nat.gcd_eq_right (isPosDivisorTuple_iff_natAbs_dvd.mp hU.1).2]
    exact dvd_trans (gcd_prod_dvd_prod_gcd Finset.univ (fun j ↦ U j ^ e j) q.natAbs) <|
      Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ gcd_pow_dvd_pow_gcd (U j) q.natAbs (e j)
  have hVU : V = U := hU.2 V (isPosDivisorTuple_iff_natAbs_dvd.mpr
    ⟨fun j ↦ Nat.gcd_pos_of_pos_left q.natAbs (hU.1.1 j), hV_dvd_q⟩)
    (fun j ↦ Nat.gcd_dvd_left (U j) q.natAbs)
  rw [← congrFun hVU i]; exact Nat.gcd_dvd_right (U i) q.natAbs

/-- Sharp divisibility bound for minimal positive divisor tuples: for `q ≠ 0`, `∏ i, U i ^ e i`
divides `q.natAbs ^ (1 + Finset.univ.sup e)`. -/
theorem IsMinimalPosDivisorTuple.prod_pow_dvd_natAbs_pow_one_add_sup {e : Fin n → ℕ} {q : ℤ}
    (hq : q ≠ 0) {U : Fin n → ℕ} (hU : IsMinimalPosDivisorTuple e q U) :
    (∏ i, U i ^ e i) ∣ q.natAbs ^ (1 + Finset.univ.sup e) := by
  have hq_ne : q.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq
  have hpow_ne (i : Fin n) : U i ^ e i ≠ 0 := pow_ne_zero (e i) (Nat.ne_of_gt (hU.1.1 i))
  have hprod_ne : (∏ i, U i ^ e i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hpow_ne i
  have hfac_prod (r : ℕ) :
      (∏ k, U k ^ e k).factorization r = ∑ k, e k * (U k).factorization r := by
    rw [Nat.factorization_prod (fun k _ ↦ hpow_ne k), FunLike.coe_sum, Finset.sum_apply]
    simp only [Nat.factorization_pow, smul_apply, smul_eq_mul]
  rw [← Nat.factorization_le_iff_dvd hprod_ne (pow_ne_zero _ hq_ne), Finsupp.le_def]
  intro p
  rw [hfac_prod p, Nat.factorization_pow, smul_apply, smul_eq_mul]
  by_contra hlt; push Not at hlt
  obtain ⟨i, hi⟩ : ∃ i, 0 < e i * (U i).factorization p := by
    by_contra h0; push Not at h0
    have : ∑ i, e i * (U i).factorization p = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (h0 i)
    omega
  have hp_pos : (U i).factorization p ≠ 0 := fun h0 ↦ by simp [h0] at hi
  have hp_dvd : p ∣ U i := Nat.dvd_of_factorization_pos hp_pos
  have hp_prime : p.Prime :=
    by_contra fun hnp ↦ hp_pos (Nat.factorization_eq_zero_of_not_prime (U i) hnp)
  have hsub : q.natAbs.factorization p + e i ≤ ∑ k, e k * (U k).factorization p := by
    rcases eq_or_ne (q.natAbs.factorization p) 0 with hq0 | hq0
    · have := Nat.le_mul_of_pos_right (e i) (Nat.pos_of_ne_zero hp_pos)
      have := Finset.single_le_sum (f := fun k ↦ e k * (U k).factorization p)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    · have : e i ≤ Finset.univ.sup e * q.natAbs.factorization p :=
        (mul_one _).symm.trans_le <|
          Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ i)) (Nat.pos_of_ne_zero hq0)
      have : (1 + Finset.univ.sup e) * q.natAbs.factorization p =
          q.natAbs.factorization p + Finset.univ.sup e * q.natAbs.factorization p := by ring
      omega
  let V : Fin n → ℕ := fun k ↦ if k = i then U i / p else U k
  have hV_pos (k : Fin n) : 0 < V k := by
    dsimp only [V]; split_ifs
    · exact Nat.div_pos (Nat.le_of_dvd (hU.1.1 i) hp_dvd) hp_prime.pos
    · exact hU.1.1 k
  have hprod_V : (∏ k, V k ^ e k) * p ^ e i = ∏ k, U k ^ e k := by
    have her : ∏ k ∈ Finset.univ.erase i, V k ^ e k = ∏ k ∈ Finset.univ.erase i, U k ^ e k :=
      Finset.prod_congr rfl fun k hk ↦ by simp [V, (Finset.mem_erase.mp hk).1]
    have hVi : V i ^ e i * p ^ e i = U i ^ e i := by
      simp only [V, ↓reduceIte, ← mul_pow, Nat.div_mul_cancel hp_dvd]
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ U k ^ e k) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ V k ^ e k) (Finset.mem_univ i), her, ← hVi]
    ring
  have hq_dvd_V : q.natAbs ∣ ∏ k, V k ^ e k := by
    have hV_ne : (∏ k, V k ^ e k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero (e k) (Nat.ne_of_gt (hV_pos k))
    rw [← Nat.factorization_le_iff_dvd hq_ne hV_ne, Finsupp.le_def]
    intro r
    have hfac := congrArg (fun m : ℕ ↦ m.factorization r) hprod_V
    rw [Nat.factorization_mul hV_ne (pow_ne_zero _ hp_prime.ne_zero), Nat.factorization_pow,
      add_apply, smul_apply, smul_eq_mul, hfac_prod r] at hfac
    by_cases hrp : r = p
    · subst hrp; rw [hp_prime.factorization_self, mul_one] at hfac; omega
    · rw [hp_prime.factorization, Finsupp.single_eq_of_ne hrp, mul_zero, add_zero] at hfac
      have hq_le := (Nat.factorization_le_iff_dvd hq_ne hprod_ne).mpr
        (isPosDivisorTuple_iff_natAbs_dvd.mp hU.1).2 r
      rw [hfac_prod r] at hq_le; omega
  have hVU := hU.2 V (isPosDivisorTuple_iff_natAbs_dvd.mpr ⟨hV_pos, hq_dvd_V⟩) fun k ↦ by
    dsimp only [V]; split_ifs with hki; · subst hki; exact Nat.div_dvd_of_dvd hp_dvd
    · exact dvd_rfl
  have : U i / p = U i := by simpa [V] using congrFun hVU i
  have := Nat.div_lt_self (hU.1.1 i) hp_prime.one_lt
  omega

/-- Sharp numerical bound for minimal positive divisor tuples: for `q ≠ 0`,
`∏ i, U i ^ e i ≤ q.natAbs ^ (1 + Finset.univ.sup e)`. -/
theorem IsMinimalPosDivisorTuple.prod_pow_le_natAbs_pow_one_add_sup {e : Fin n → ℕ} {q : ℤ}
    (hq : q ≠ 0) {U : Fin n → ℕ} (hU : IsMinimalPosDivisorTuple e q U) :
    ∏ i, U i ^ e i ≤ q.natAbs ^ (1 + Finset.univ.sup e) :=
  Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hq)))
    (hU.prod_pow_dvd_natAbs_pow_one_add_sup hq)

/-- The set of minimal positive divisor tuples for `(e, q)` (`q ≠ 0`) is finite. -/
theorem finite_isMinimalPosDivisorTuple (e : Fin n → ℕ) {q : ℤ} (hq : q ≠ 0) :
    {U : Fin n → ℕ | IsMinimalPosDivisorTuple e q U}.Finite := by
  classical
  refine (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 q.natAbs).finite_toSet.subset
    fun U hU ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  have hq_pos : 0 < q.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hq)
  exact fun i ↦ Finset.mem_Icc.mpr ⟨hU.1.1 i, Nat.le_of_dvd hq_pos (hU.dvd_natAbs i)⟩

/-- The finite set (`Finset`) of all minimal positive divisor tuples for `(e, q)` when `q ≠ 0`. -/
noncomputable def minimalPosDivisorTuples (e : Fin n → ℕ) (q : ℤ) (hq : q ≠ 0) :
    Finset (Fin n → ℕ) :=
  (finite_isMinimalPosDivisorTuple e hq).toFinset

@[simp, grind =]
theorem mem_minimalPosDivisorTuples_iff {e : Fin n → ℕ} {q : ℤ} (hq : q ≠ 0) {U : Fin n → ℕ} :
    U ∈ minimalPosDivisorTuples e q hq ↔ IsMinimalPosDivisorTuple e q U :=
  Set.Finite.mem_toFinset (finite_isMinimalPosDivisorTuple e hq)

private lemma exists_mem_minimalPosDivisorTuples_dvd {e : Fin n → ℕ} {q : ℤ} (hq : q ≠ 0)
    {U : Fin n → ℕ} (hU : IsPosDivisorTuple e q U) :
    ∃ d ∈ minimalPosDivisorTuples e q hq, TupleDvd d U := by
  obtain ⟨d, hd, hdmin, hdU⟩ := exists_minimal_of_le (R := TupleDvd)
    (S := {W | IsPosDivisorTuple e q W}) TupleDvd.refl (fun h1 h2 ↦ h1.trans h2)
    (fun hW hVW i ↦ Nat.le_of_dvd (hW.1 i) (hVW i)) hU
  exact ⟨d, (mem_minimalPosDivisorTuples_iff hq).mpr ⟨hd, hdmin⟩, hdU⟩

/-- Characterization of positive divisor tuples via componentwise divisibility by a minimal
positive divisor tuple. -/
theorem isPosDivisorTuple_iff_exists_minimal {e : Fin n → ℕ} {q : ℤ} (hq : q ≠ 0) {U : Fin n → ℕ} :
    IsPosDivisorTuple e q U ↔
      (∀ i, 0 < U i) ∧ ∃ d ∈ minimalPosDivisorTuples e q hq, TupleDvd d U :=
  ⟨fun hU ↦ ⟨hU.1, exists_mem_minimalPosDivisorTuples_dvd hq hU⟩, fun ⟨hU_pos, _, hd, hdU⟩ ↦
    ⟨hU_pos, dvd_trans ((mem_minimalPosDivisorTuples_iff hq).mp hd).1.2 <|
      Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦
        pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr (hdU i)) (e i)⟩⟩

/-- Multiplier characterization of positive divisor tuples: `U` is a positive divisor tuple for
`(e, q)` (`q ≠ 0`) if and only if `U i = d i * u i` for some `d ∈ minimalPosDivisorTuples e q hq`
and strictly positive multipliers `u : Fin n → ℕ`. -/
theorem isPosDivisorTuple_iff_exists_minimal_mul {e : Fin n → ℕ} {q : ℤ} (hq : q ≠ 0)
    {U : Fin n → ℕ} :
    IsPosDivisorTuple e q U ↔
      ∃ d ∈ minimalPosDivisorTuples e q hq, ∃ u : Fin n → ℕ,
        (∀ i, 0 < u i) ∧ ∀ i, U i = d i * u i := by
  rw [isPosDivisorTuple_iff_exists_minimal hq]
  refine ⟨fun ⟨hU_pos, d, hd, hdU⟩ ↦ ⟨d, hd, fun i ↦ U i / d i, fun i ↦ Nat.div_pos
    (Nat.le_of_dvd (hU_pos i) (hdU i)) (((mem_minimalPosDivisorTuples_iff hq).mp hd).1.1 i),
    fun i ↦ (Nat.mul_div_cancel' (hdU i)).symm⟩, fun ⟨d, hd, u, hu_pos, hU_eq⟩ ↦
    ⟨fun i ↦ hU_eq i ▸ Nat.mul_pos (((mem_minimalPosDivisorTuples_iff hq).mp hd).1.1 i) (hu_pos i),
      d, hd, fun i ↦ ⟨u i, hU_eq i⟩⟩⟩

/-- In dimension `1`, when `q ≠ 0` and `0 < e 0 ∨ q.natAbs = 1`, there is a unique minimal
positive divisor tuple (`card = 1`). -/
theorem card_minimalPosDivisorTuples_fin_one {e : Fin 1 → ℕ} {q : ℤ} (hq : q ≠ 0)
    (heq : 0 < e 0 ∨ q.natAbs = 1) : (minimalPosDivisorTuples e q hq).card = 1 := by
  have hU_sol : IsPosDivisorTuple e q (fun _ ↦ q.natAbs) := by
    rw [isPosDivisorTuple_iff_natAbs_dvd, Fin.prod_univ_one]
    refine ⟨fun _ ↦ Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hq),
      heq.elim (fun h ↦ dvd_pow_self q.natAbs (Nat.ne_of_gt h)) fun h ↦ ?_⟩
    rw [h]; exact one_dvd _
  obtain ⟨d, hd, _⟩ := exists_mem_minimalPosDivisorTuples_dvd hq hU_sol
  rw [Finset.card_eq_one]
  refine ⟨d, Finset.eq_singleton_iff_unique_mem.mpr ⟨hd, fun d' hd' ↦ ?_⟩⟩
  have hd_min := (mem_minimalPosDivisorTuples_iff hq).mp hd
  have hd'_min := (mem_minimalPosDivisorTuples_iff hq).mp hd'
  let g : Fin 1 → ℕ := fun i ↦ (d' i).gcd (d i)
  have hg_sol : IsPosDivisorTuple e q g := by
    rw [isPosDivisorTuple_iff_natAbs_dvd, Fin.prod_univ_one]
    refine ⟨fun i ↦ Nat.gcd_pos_of_pos_left (d i) (hd'_min.1.1 i), ?_⟩
    have h1 : q.natAbs ∣ d' 0 ^ e 0 := by
      simpa [Fin.prod_univ_one] using (isPosDivisorTuple_iff_natAbs_dvd.mp hd'_min.1).2
    have h2 : q.natAbs ∣ d 0 ^ e 0 := by
      simpa [Fin.prod_univ_one] using (isPosDivisorTuple_iff_natAbs_dvd.mp hd_min.1).2
    simpa [g, Nat.pow_gcd_pow] using Nat.dvd_gcd h1 h2
  exact (hd'_min.2 g hg_sol fun i ↦ Nat.gcd_dvd_left _ _).symm.trans
    (hd_min.2 g hg_sol fun i ↦ Nat.gcd_dvd_right _ _)

/-- Sharpness boundary in dimension `1`: when `e 0 = 0` and `1 < q.natAbs`, no positive divisor
tuple exists, so `Nat.minimalPosDivisorTuples e q hq = ∅`. -/
theorem minimalPosDivisorTuples_fin_one_eq_empty {e : Fin 1 → ℕ} {q : ℤ} (hq : q ≠ 0)
    (he : e 0 = 0) (hq1 : 1 < q.natAbs) : minimalPosDivisorTuples e q hq = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun U hU ↦ ?_
  have hd := (isPosDivisorTuple_iff_natAbs_dvd.mp ((mem_minimalPosDivisorTuples_iff hq).mp hU).1).2
  rw [Fin.prod_univ_one, he, pow_zero] at hd
  have := Nat.le_of_dvd Nat.zero_lt_one hd
  omega

/-- Positive and negative witnesses for `Nat.TupleDvd`, `Nat.IsPosDivisorTuple`, and
`Nat.IsMinimalPosDivisorTuple` on `Fin 2 → ℕ`. -/
theorem exists_fin_two_posDivisorTuple_witnesses :
    (∃ V U : Fin 2 → ℕ, TupleDvd V U) ∧ (∃ V U : Fin 2 → ℕ, ¬ TupleDvd V U) ∧
      (∃ (e : Fin 2 → ℕ) (q : ℤ) (U : Fin 2 → ℕ), IsMinimalPosDivisorTuple e q U) ∧
      (∃ (e : Fin 2 → ℕ) (q : ℤ) (U : Fin 2 → ℕ), ¬ IsPosDivisorTuple e q U) := by
  refine ⟨⟨![1, 2], ![2, 4], fun i ↦ by fin_cases i <;> decide⟩,
    ⟨![2, 2], ![1, 2], fun h ↦ by have h0 := h 0; revert h0; decide⟩,
    ⟨![1, 1], 2, ![2, 1], ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩, ?_⟩,
    ⟨![1, 1], 2, ![1, 1], by simp [IsPosDivisorTuple, Fin.prod_univ_two]⟩⟩
  intro V hV hdvd
  have h10 := hV.1 0; have h11 := hV.1 1
  have hle0 : V 0 ≤ 2 := Nat.le_of_dvd (by decide) (hdvd 0)
  have hV1 : V 1 = 1 := le_antisymm (Nat.le_of_dvd (by decide) (hdvd 1)) h11
  have hV0_ne1 : V 0 ≠ 1 := fun h0 ↦ by have hd := hV.2; simp [Fin.prod_univ_two, h0, hV1] at hd
  ext i; fin_cases i; · change V 0 = 2; omega
  · exact hV1

end MinimalPosDivisorTuples

end Nat

/-! ### General power-divisor sets over `ℤ` -/

namespace Int

section PowerDivisors

/-- The $k$-th power divisor set `{d : ℤ | d ≠ 0 ∧ d ^ k ∣ m}`. -/
def powerDivisors (k : ℕ) (m : ℤ) : Set ℤ := {d : ℤ | d ≠ 0 ∧ d ^ k ∣ m}

@[simp, grind =]
theorem mem_powerDivisors_iff {k : ℕ} {m d : ℤ} :
    d ∈ powerDivisors k m ↔ d ≠ 0 ∧ d ^ k ∣ m := Iff.rfl

/-- `1` belongs to `Int.powerDivisors k m` for all `k : ℕ` and `m : ℤ`. -/
theorem one_mem_powerDivisors (k : ℕ) (m : ℤ) : (1 : ℤ) ∈ powerDivisors k m :=
  ⟨one_ne_zero, by simp⟩

/-- `-1` belongs to `Int.powerDivisors k m` for all `k : ℕ` and `m : ℤ`. -/
theorem neg_one_mem_powerDivisors (k : ℕ) (m : ℤ) : (-1 : ℤ) ∈ powerDivisors k m := by
  refine ⟨by decide, ?_⟩
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [pow_mul, neg_one_sq, one_pow]; exact one_dvd m
  · rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; exact ⟨-m, by ring⟩

/-- `0` never belongs to `Int.powerDivisors k m`. -/
theorem zero_notMem_powerDivisors (k : ℕ) (m : ℤ) : (0 : ℤ) ∉ powerDivisors k m := fun h ↦ h.1 rfl

/-- For `0 < k` and `m ≠ 0`, the power-divisor set `Int.powerDivisors k m` is finite. -/
theorem finite_powerDivisors {k : ℕ} (hk : 0 < k) {m : ℤ} (hm : m ≠ 0) :
    (powerDivisors k m).Finite := by
  refine (Set.finite_Icc (-(m.natAbs : ℤ)) (m.natAbs : ℤ)).subset fun d hd ↦ ?_
  have hle : d.natAbs ≤ m.natAbs := Nat.le_of_dvd
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm))
    (Int.natAbs_dvd_natAbs.mpr (dvd_trans (dvd_pow_self d (Nat.ne_of_gt hk)) hd.2))
  exact abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hle)

end PowerDivisors

end Int
