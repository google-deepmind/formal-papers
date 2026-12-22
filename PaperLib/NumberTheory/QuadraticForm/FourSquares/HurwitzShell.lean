module

public import PaperLib.NumberTheory.QuadraticForm.MaximalQuaternionOrder.Hurwitz
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Prime and Composite Norm Shells in the Hurwitz Maximal Quaternion Order

This module develops right Bézout greatest common divisors and exact prime and composite norm-shell
cardinality formulas in the Hurwitz maximal quaternion order `HurwitzQuaternion` under standard Lean
axioms:

1. **Hurwitz divisibility, right GCDs, and prime right-factor orbits**:
   `HurwitzQuaternion.CoordDvd`, right Bézout GCDs `HurwitzQuaternion.exists_right_gcd_bezout`,
   left `normShell 1`-orbit characterization
   `HurwitzQuaternion.exists_normShell_orbit_of_prime_dvd_normSq`, and the `24`-element prime
   right-factor count `HurwitzQuaternion.card_normShell_filter_coordDvd_mul_star`.
2. **Prime Hurwitz norm shells**: `(normShell 2).card = 24` (`HurwitzQuaternion.card_normShell_two`)
   and `(normShell p).card = 24 * (p + 1)` for every odd prime `p`
   (`HurwitzQuaternion.card_normShell_of_odd_prime`), proved via the `ZMod p` splitting
   `ℍ[ZMod p] ≃ M₂(ZMod p)`.
3. **Composite Hurwitz norm shells**: fiber counting over `(w, π) ↦ (w * π, π)` yields
   `(normShell (2 * m)).card = (normShell m).card` for all `m : ℕ`,
   `(normShell m).card = 24 * ArithmeticFunction.sigma 1 m` for odd `m`, and
   `(normShell n).card = 24 * ∑ d ∈ n.divisors with Odd d, d` for all `0 < n`.

## Main declarations

* `HurwitzQuaternion.CoordDvd`, `HurwitzQuaternion.coordDvd_def`, `HurwitzQuaternion.coordDvd_iff`,
  `HurwitzQuaternion.coordDvd_iff_exists_mul`, `HurwitzQuaternion.exists_right_gcd_bezout`:
  coordinatewise divisibility and right Bézout GCDs in `HurwitzQuaternion`.
* `HurwitzQuaternion.exists_normShell_orbit_of_prime_dvd_normSq`,
  `HurwitzQuaternion.card_normShell_filter_coordDvd_mul_star`: left unit-orbit characterization and
  exact `24`-element count of prime right factors.
* `HurwitzQuaternion.card_normShell_two`, `HurwitzQuaternion.card_normShell_of_odd_prime`,
  `HurwitzQuaternion.card_normShell_two_mul`, `HurwitzQuaternion.card_normShell_two_pow_mul`,
  `HurwitzQuaternion.card_normShell_of_odd`, `HurwitzQuaternion.sum_odd_divisors_two_pow_mul`,
  `HurwitzQuaternion.card_normShell_eq_twenty_four_mul_sum_odd_divisors`: prime and composite
  Hurwitz norm-shell cardinality formulas.

## References

* Mircea Merca, *The two-block odd partition function*, arXiv:2609.33770 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Quaternion

namespace HurwitzQuaternion

/-! ### Coordinate divisibility, right GCDs, and prime right-factor orbits -/

/-- Coordinatewise integer divisibility `m ∣ x` in `HurwitzQuaternion`. -/
def CoordDvd (m : ℤ) (x : HurwitzQuaternion) : Prop :=
  m ∣ x.a ∧ m ∣ x.b ∧ m ∣ x.c ∧ m ∣ x.d

/-- Defining formula for `HurwitzQuaternion.CoordDvd`. -/
theorem coordDvd_def (m : ℤ) (x : HurwitzQuaternion) :
    CoordDvd m x = (m ∣ x.a ∧ m ∣ x.b ∧ m ∣ x.c ∧ m ∣ x.d) := rfl

/-- Unfolding characterization of `HurwitzQuaternion.CoordDvd`. -/
@[simp, grind =] theorem coordDvd_iff {m : ℤ} {x : HurwitzQuaternion} :
    CoordDvd m x ↔ m ∣ x.a ∧ m ∣ x.b ∧ m ∣ x.c ∧ m ∣ x.d := Iff.rfl

/-- Decidability of `HurwitzQuaternion.CoordDvd`. -/
instance instDecidablePredCoordDvd (m : ℤ) : DecidablePred (CoordDvd m) :=
  fun x ↦ inferInstanceAs (Decidable (m ∣ x.a ∧ m ∣ x.b ∧ m ∣ x.c ∧ m ∣ x.d))

private lemma intCast_mul_comm (m : ℤ) (x : HurwitzQuaternion) :
    (m : HurwitzQuaternion) * x = x * (m : HurwitzQuaternion) := by
  ext <;> simp [mul_comm]

private lemma star_intCast (m : ℤ) : star (m : HurwitzQuaternion) = m := by
  ext <;> simp

private lemma intCast_ne_zero {m : ℤ} (hm : m ≠ 0) : (m : HurwitzQuaternion) ≠ 0 :=
  fun h ↦ hm (by simpa using congrArg a h)

private lemma mul_left_cancel_hurwitz {a x y : HurwitzQuaternion} (ha : a ≠ 0)
    (h : a * x = a * y) : x = y := by
  apply toRatQuaternion_injective
  have ha' : toRatQuaternion a ≠ 0 := fun h0 ↦ ha (toRatQuaternion_injective (by simpa using h0))
  have h' : toRatQuaternion a * toRatQuaternion x = toRatQuaternion a * toRatQuaternion y := by
    rw [← map_mul, ← map_mul, h]
  exact mul_left_cancel₀ ha' h'

private lemma mul_right_cancel_hurwitz {a x y : HurwitzQuaternion} (ha : a ≠ 0)
    (h : x * a = y * a) : x = y := by
  apply toRatQuaternion_injective
  have ha' : toRatQuaternion a ≠ 0 := fun h0 ↦ ha (toRatQuaternion_injective (by simpa using h0))
  have h' : toRatQuaternion x * toRatQuaternion a = toRatQuaternion y * toRatQuaternion a := by
    rw [← map_mul, ← map_mul, h]
  exact mul_right_cancel₀ ha' h'

/-- `CoordDvd m x` holds if and only if `x = (m : HurwitzQuaternion) * q` for some `q`. -/
theorem coordDvd_iff_exists_mul {m : ℤ} {x : HurwitzQuaternion} :
    CoordDvd m x ↔ ∃ q : HurwitzQuaternion, x = (m : HurwitzQuaternion) * q := by
  refine ⟨fun ⟨⟨qa, ha⟩, ⟨qb, hb⟩, ⟨qc, hc⟩, ⟨qd, hd⟩⟩ ↦
    ⟨⟨qa, qb, qc, qd⟩, by ext <;> simp [ha, hb, hc, hd]⟩, ?_⟩
  rintro ⟨q, rfl⟩
  exact ⟨⟨q.a, by simp⟩, ⟨q.b, by simp⟩, ⟨q.c, by simp⟩, ⟨q.d, by simp⟩⟩

/-- Coordinatewise divisibility is closed under right multiplication. -/
theorem CoordDvd.mul_right {m : ℤ} {x : HurwitzQuaternion} (hx : CoordDvd m x)
    (y : HurwitzQuaternion) : CoordDvd m (x * y) := by
  obtain ⟨q, rfl⟩ := coordDvd_iff_exists_mul.mp hx
  exact coordDvd_iff_exists_mul.mpr ⟨q * y, by rw [mul_assoc]⟩

/-- Coordinatewise divisibility is closed under left multiplication. -/
theorem CoordDvd.mul_left {m : ℤ} {y : HurwitzQuaternion} (hy : CoordDvd m y)
    (x : HurwitzQuaternion) : CoordDvd m (x * y) := by
  obtain ⟨q, rfl⟩ := coordDvd_iff_exists_mul.mp hy
  exact coordDvd_iff_exists_mul.mpr ⟨x * q, by rw [← mul_assoc, ← intCast_mul_comm, mul_assoc]⟩

/-- Coordinatewise divisibility is closed under addition. -/
theorem CoordDvd.add {m : ℤ} {x y : HurwitzQuaternion}
    (hx : CoordDvd m x) (hy : CoordDvd m y) : CoordDvd m (x + y) :=
  ⟨dvd_add hx.1 hy.1, dvd_add hx.2.1 hy.2.1, dvd_add hx.2.2.1 hy.2.2.1,
    dvd_add hx.2.2.2 hy.2.2.2⟩

/-- Coordinatewise divisibility is closed under conjugation `star`. -/
theorem CoordDvd.star {m : ℤ} {x : HurwitzQuaternion} (hx : CoordDvd m x) :
    CoordDvd m (star x) :=
  ⟨dvd_add hx.1 hx.2.2.2, hx.2.1.neg_right, hx.2.2.1.neg_right, hx.2.2.2.neg_right⟩

private lemma exists_right_gcd_aux :
    ∀ n : ℕ, ∀ x y : HurwitzQuaternion, y.normSq.natAbs = n →
      ∃ d u v : HurwitzQuaternion, u * x + v * y = d ∧
        (∃ x', x = x' * d) ∧ ∃ y', y = y' * d := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hn
    by_cases hy : y = 0
    · subst hy; exact ⟨x, 1, 0, by simp, ⟨1, by simp⟩, ⟨0, by simp⟩⟩
    · obtain ⟨q, hq⟩ := exists_normSq_sub_mul_lt x hy; set r := x - q * y
      have hr_nn := normSq_nonneg r; have hy_nn := normSq_nonneg y
      obtain ⟨d, u, v, hbez, ⟨y', hy'⟩, ⟨r', hr'⟩⟩ := ih r.normSq.natAbs (by omega) y r rfl
      refine ⟨d, v, u - v * q, ?_, ⟨q * y' + r', ?_⟩, ⟨y', hy'⟩⟩
      · rw [sub_mul, mul_assoc, ← hbez]; ext <;> simp [r] <;> ring
      · have hxr : x = q * y + r := by simp [r]
        rw [hxr, hy', hr', add_mul, mul_assoc]

/-- Right greatest common divisor with left Bézout identity in `HurwitzQuaternion`. -/
theorem exists_right_gcd_bezout (x y : HurwitzQuaternion) :
    ∃ d u v : HurwitzQuaternion, u * x + v * y = d ∧
      (∃ x', x = x' * d) ∧ ∃ y', y = y' * d :=
  exists_right_gcd_aux y.normSq.natAbs x y rfl

/-- Left `normShell 1`-orbit characterization of prime right factors: for any prime `p` and
`v : HurwitzQuaternion` with `(p : ℤ) ∣ v.normSq` and `¬ CoordDvd p v`, there exists
`π₀ ∈ normShell p` with `CoordDvd p (v * star π₀)` such that `π ∈ normShell p` satisfies
`CoordDvd p (v * star π)` if and only if `π = u * π₀` for some `u ∈ normShell 1`. -/
theorem exists_normShell_orbit_of_prime_dvd_normSq {p : ℕ} (hp : p.Prime)
    {v : HurwitzQuaternion} (hdvd : (p : ℤ) ∣ v.normSq) (hndvd : ¬ CoordDvd p v) :
    ∃ π₀ ∈ normShell p, CoordDvd p (v * star π₀) ∧
      ∀ π : HurwitzQuaternion,
        (π ∈ normShell p ∧ CoordDvd p (v * star π)) ↔ ∃ u ∈ normShell 1, π = u * π₀ := by
  obtain ⟨π₀, u₀, w₀, hbez, ⟨v', hv'⟩, ⟨p', hp'⟩⟩ :=
    exists_right_gcd_bezout v ((p : ℤ) : HurwitzQuaternion)
  have hnorm_p' : p'.normSq * π₀.normSq = (p : ℤ) ^ 2 := by
    have h := congrArg normSq hp'; rw [normSq_intCast, normSq_mul] at h; exact h.symm
  have hπ₀_pos : 0 < π₀.normSq := by
    by_contra hle
    have h0 : π₀ = 0 := normSq_eq_zero_iff.mp (by have := normSq_nonneg π₀; omega)
    rw [h0, mul_zero] at hp'
    have ha0 := congrArg a hp'; rw [a_intCast, a_zero] at ha0
    exact hp.ne_zero (Int.ofNat.inj ha0)
  have hπ₀_nat : π₀.normSq.toNat ∣ p ^ 2 := by
    refine ⟨p'.normSq.toNat, ?_⟩; have hp'_nn := normSq_nonneg p'
    zify; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hp'_nn]; linarith
  have hπ₀_eq_p : π₀.normSq = p := by
    rcases (Nat.dvd_prime_pow hp).mp hπ₀_nat with ⟨k, hk_le, hk_eq⟩
    have hk_int : π₀.normSq = (p : ℤ) ^ k := by
      have := Int.toNat_of_nonneg (le_of_lt hπ₀_pos)
      rw [hk_eq] at this; exact_mod_cast this.symm
    interval_cases k
    · exfalso; simp only [pow_zero] at hk_int
      have hcov : CoordDvd p (v * star v) := by
        rw [mul_star_self]; obtain ⟨m, hm⟩ := hdvd
        exact coordDvd_iff_exists_mul.mpr ⟨m, by ext <;> simp [hm]⟩
      have hbez_v : u₀ * (v * star v) + w₀ * (((p : ℤ) : HurwitzQuaternion) * star v) =
          π₀ * star v := by rw [← mul_assoc, ← mul_assoc, ← add_mul, hbez]
      have hdvd_rhs : CoordDvd p (π₀ * star v) := by
        rw [← hbez_v]
        exact (hcov.mul_left u₀).add
          ((coordDvd_iff_exists_mul.mpr ⟨1, by simp⟩).mul_right (star v) |>.mul_left w₀)
      have hdvd_star : CoordDvd p (star v) := by
        have h1 : star π₀ * (π₀ * star v) = star v := by
          rw [← mul_assoc, star_mul_self, hk_int, Int.cast_one, one_mul]
        rw [← h1]; exact hdvd_rhs.mul_left (star π₀)
      exact hndvd (by simpa using hdvd_star.star)
    · simpa using hk_int
    · exfalso
      have hp'_one : p'.normSq = 1 := by nlinarith
      have hπ₀_dvd : CoordDvd p π₀ := coordDvd_iff_exists_mul.mpr ⟨star p', by
        calc π₀ = (star p' * p') * π₀ := by rw [star_mul_self, hp'_one, Int.cast_one, one_mul]
          _ = star p' * (p' * π₀) := mul_assoc _ _ _
          _ = ((p : ℤ) : HurwitzQuaternion) * star p' := by rw [← hp', intCast_mul_comm]⟩
      rw [hv'] at hndvd; exact hndvd (hπ₀_dvd.mul_left v')
  have hmem_π₀ : π₀ ∈ normShell p := mem_normShell_iff.mpr hπ₀_eq_p
  have hdvd_π₀ : CoordDvd p (v * star π₀) := coordDvd_iff_exists_mul.mpr
    ⟨v', by rw [hv', mul_assoc, mul_star_self, hπ₀_eq_p, intCast_mul_comm]⟩
  refine ⟨π₀, hmem_π₀, hdvd_π₀, fun π ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hπ_mem, hπ_dvd⟩
    have hπ_norm : π.normSq = p := mem_normShell_iff.mp hπ_mem
    have hp_dvd_prod : CoordDvd p (π₀ * star π) := by
      have hprod : π₀ * star π =
          u₀ * (v * star π) + ((p : ℤ) : HurwitzQuaternion) * (w₀ * star π) := by
        rw [← hbez, add_mul, mul_assoc, ← intCast_mul_comm (p : ℤ) w₀, mul_assoc]
      rw [hprod]
      exact (hπ_dvd.mul_left u₀).add (coordDvd_iff_exists_mul.mpr ⟨w₀ * star π, rfl⟩)
    obtain ⟨u', hu'⟩ := coordDvd_iff_exists_mul.mp hp_dvd_prod
    have hu'_norm : u'.normSq = 1 := by
      have h := congrArg normSq hu'
      rw [normSq_mul, normSq_star, normSq_mul, normSq_intCast, hπ₀_eq_p, hπ_norm] at h
      have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos; nlinarith
    refine ⟨star u', mem_normShell_iff.mpr (by rw [normSq_star, hu'_norm]; rfl), ?_⟩
    have hmul : ((p : ℤ) : HurwitzQuaternion) * π =
        ((p : ℤ) : HurwitzQuaternion) * (star u' * π₀) := by
      calc ((p : ℤ) : HurwitzQuaternion) * π
          = π * (star π₀ * π₀) := by rw [star_mul_self, hπ₀_eq_p, intCast_mul_comm]
        _ = star (π₀ * star π) * π₀ := by simp [mul_assoc]
        _ = star (((p : ℤ) : HurwitzQuaternion) * u') * π₀ := by rw [hu']
        _ = ((p : ℤ) : HurwitzQuaternion) * (star u' * π₀) := by
              rw [star_mul, star_intCast, ← mul_assoc, intCast_mul_comm (p : ℤ) (star u'),
                mul_assoc]
    exact mul_left_cancel_hurwitz (intCast_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero)) hmul
  · rintro ⟨u, hu_mem, rfl⟩
    have hu_norm : u.normSq = 1 := mem_normShell_iff.mp hu_mem
    refine ⟨mem_normShell_iff.mpr
      (by rw [normSq_mul, hu_norm, one_mul, mem_normShell_iff.mp hmem_π₀]), ?_⟩
    rw [star_mul, ← mul_assoc]; exact hdvd_π₀.mul_right (star u)

/-- For every prime `p` and `v : HurwitzQuaternion` with `(p : ℤ) ∣ v.normSq` and
`¬ CoordDvd p v`, there are exactly `24` elements `π ∈ normShell p` satisfying
`CoordDvd p (v * star π)`. -/
theorem card_normShell_filter_coordDvd_mul_star {p : ℕ} (hp : p.Prime)
    {v : HurwitzQuaternion} (hdvd : (p : ℤ) ∣ v.normSq) (hndvd : ¬ CoordDvd p v) :
    ((normShell p).filter fun π ↦ CoordDvd p (v * star π)).card = 24 := by
  obtain ⟨π₀, hπ₀_mem, _, horbit⟩ := exists_normShell_orbit_of_prime_dvd_normSq hp hdvd hndvd
  have hπ₀_ne : π₀ ≠ 0 := normSq_pos_iff.mp (by
    rw [mem_normShell_iff.mp hπ₀_mem]; exact Int.natCast_pos.mpr hp.pos)
  have heq : ((normShell p).filter fun π ↦ CoordDvd p (v * star π)) =
      (normShell 1).image (fun u ↦ u * π₀) := by
    ext π; simp only [Finset.mem_filter, Finset.mem_image, horbit]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h.symm⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ mul_right_cancel_hurwitz hπ₀_ne h),
    card_normShell_one]

/-! ### Prime norm-shell cardinalities in `HurwitzQuaternion` -/

private def twoBox : Finset ℤ := {-2, -1, 0, 1, 2}

private lemma mem_twoBox_of_sq_bounds {a d : ℤ} (hd : d ^ 2 ≤ 8) (ha : (2 * a + d) ^ 2 ≤ 8) :
    a ∈ twoBox := by
  have hd2 : -2 ≤ d ∧ d ≤ 2 := by
    by_contra hbad
    have h3 : 3 ≤ d ∨ d ≤ -3 := by omega
    rcases h3 with h | h <;> nlinarith
  have ha2 : -2 ≤ 2 * a + d ∧ 2 * a + d ≤ 2 := by
    by_contra hbad
    have h3 : 3 ≤ 2 * a + d ∨ 2 * a + d ≤ -3 := by omega
    rcases h3 with h | h <;> nlinarith
  simp only [twoBox, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The norm-`2` shell `normShell 2` in `HurwitzQuaternion` has cardinality `24`. -/
@[simp, grind =] theorem card_normShell_two : (normShell 2).card = 24 := by
  have heq : normShell 2 =
      (((twoBox ×ˢ twoBox) ×ˢ (twoBox ×ˢ twoBox)).map equivProd.symm.toEmbedding).filter
        (fun x ↦ x.normSq = 2) := by
    ext x; rw [mem_normShell_iff, Finset.mem_filter]
    refine ⟨fun h2 ↦ ⟨?_, h2⟩, fun ⟨_, h2⟩ ↦ h2⟩
    rw [Finset.mem_map]; refine ⟨((x.a, x.b), (x.c, x.d)), ?_, rfl⟩
    have h4 : (2 * x.a + x.d) ^ 2 + (2 * x.b + x.d) ^ 2 + (2 * x.c + x.d) ^ 2 + x.d ^ 2 = 8 := by
      have h := (four_mul_normSq x).symm; rw [h2] at h; simpa using h
    have nna := sq_nonneg (2 * x.a + x.d); have nnb := sq_nonneg (2 * x.b + x.d)
    have nnc := sq_nonneg (2 * x.c + x.d); have nnd := sq_nonneg x.d
    have hd : x.d ^ 2 ≤ 8 := by omega
    have ha : x.a ∈ twoBox := mem_twoBox_of_sq_bounds hd (by omega)
    have hb : x.b ∈ twoBox := mem_twoBox_of_sq_bounds hd (by omega)
    have hc : x.c ∈ twoBox := mem_twoBox_of_sq_bounds hd (by omega)
    have hdmem : x.d ∈ twoBox := by
      have hd2 : -2 ≤ x.d ∧ x.d ≤ 2 := by
        by_contra hbad
        have h3 : 3 ≤ x.d ∨ x.d ≤ -3 := by omega
        rcases h3 with h | h <;> nlinarith
      simp only [twoBox, Finset.mem_insert, Finset.mem_singleton]; omega
    exact Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨ha, hb⟩, Finset.mem_product.mpr ⟨hc, hdmem⟩⟩
  rw [heq]; decide

section OddPrimeShell

private instance instDecidableEqQuaternionZMod {p : ℕ} [Fact p.Prime] : DecidableEq ℍ[ZMod p] :=
  Equiv.decidableEq (QuaternionAlgebra.equivTuple (-1) 0 (-1))

private instance instFintypeQuaternionZMod {p : ℕ} [Fact p.Prime] : Fintype ℍ[ZMod p] :=
  Fintype.ofEquiv _ (QuaternionAlgebra.equivTuple (-1) 0 (-1)).symm

private lemma zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h; have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one)

private abbrev Mat2 (p : ℕ) := (ZMod p × ZMod p) × (ZMod p × ZMod p)

private def matMul {p : ℕ} (A B : Mat2 p) : Mat2 p :=
  ((A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2),
   (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2))

private def matDet {p : ℕ} (A : Mat2 p) : ZMod p := A.1.1 * A.2.2 - A.1.2 * A.2.1

private def matAdj {p : ℕ} (A : Mat2 p) : Mat2 p := ((A.2.2, -A.1.2), (-A.2.1, A.1.1))

private def quatToMat2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s t : ZMod p}
    (hst : s ^ 2 + t ^ 2 = -1) : ℍ[ZMod p] ≃ Mat2 p where
  toFun q :=
    ((q.re + s * q.imI + t * q.imJ, t * q.imI - s * q.imJ + q.imK),
     (t * q.imI - s * q.imJ - q.imK, q.re - s * q.imI - t * q.imJ))
  invFun M :=
    let u := (M.1.1 - M.2.2) / 2
    let v := (M.1.2 + M.2.1) / 2
    ⟨(M.1.1 + M.2.2) / 2, -(s * u + t * v), -(t * u - s * v), (M.1.2 - M.2.1) / 2⟩
  left_inv q := by
    have h2 := zmod_two_ne_zero hp2
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> dsimp <;> field_simp
    · ring
    · linear_combination -2 * q.imI * hst
    · linear_combination -2 * q.imJ * hst
    · ring
  right_inv M := by
    have h2 := zmod_two_ne_zero hp2
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp <;> field_simp
    · linear_combination -(M.1.1 - M.2.2) * hst
    · linear_combination -(M.1.2 + M.2.1) * hst
    · linear_combination -(M.1.2 + M.2.1) * hst
    · linear_combination (M.1.1 - M.2.2) * hst

private lemma quatToMat2_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s t : ZMod p}
    (hst : s ^ 2 + t ^ 2 = -1) : quatToMat2 hp2 hst 0 = ((0, 0), (0, 0)) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [quatToMat2]

private lemma quatToMat2_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s t : ZMod p}
    (hst : s ^ 2 + t ^ 2 = -1) (x y : ℍ[ZMod p]) :
    quatToMat2 hp2 hst (x * y) = matMul (quatToMat2 hp2 hst x) (quatToMat2 hp2 hst y) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [quatToMat2, matMul, Equiv.coe_fn_mk, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  · linear_combination -(x.imI * y.imI + x.imJ * y.imJ) * hst
  · linear_combination (x.imI * y.imJ - x.imJ * y.imI) * hst
  · linear_combination -(x.imI * y.imJ - x.imJ * y.imI) * hst
  · linear_combination -(x.imI * y.imI + x.imJ * y.imJ) * hst

private lemma quatToMat2_star {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s t : ZMod p}
    (hst : s ^ 2 + t ^ 2 = -1) (x : ℍ[ZMod p]) :
    quatToMat2 hp2 hst (star x) = matAdj (quatToMat2 hp2 hst x) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [quatToMat2, matAdj, Equiv.coe_fn_mk, QuaternionAlgebra.re_star,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star] <;> ring

private def normSqZMod {p : ℕ} (q : ℍ[ZMod p]) : ZMod p :=
  q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2

private lemma matDet_quatToMat2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s t : ZMod p}
    (hst : s ^ 2 + t ^ 2 = -1) (x : ℍ[ZMod p]) :
    matDet (quatToMat2 hp2 hst x) = normSqZMod x := by
  simp only [quatToMat2, matDet, normSqZMod, Equiv.coe_fn_mk]
  linear_combination -(x.imI ^ 2 + x.imJ ^ 2) * hst

private lemma card_mul_eq_zmod {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = c).card =
      if c = 0 then 2 * p - 1 else p - 1 := by
  have hpart := (Finset.card_filter_add_card_filter_not
    (s := (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = c))
    (p := fun x : ZMod p × ZMod p ↦ x.1 = 0)).symm
  simp only [Finset.filter_filter] at hpart; rw [hpart]
  split_ifs with hc
  · subst hc
    have h0 : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = 0 ∧ x.1 = 0).card = p := by
      have heq : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = 0 ∧ x.1 = 0) =
          Finset.univ.image (fun y : ZMod p ↦ (0, y)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨_, hx⟩ ↦ ⟨y, hx.symm, rfl⟩,
          fun ⟨_, hx, _⟩ ↦ ⟨by rw [← hx, zero_mul], hx.symm⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_univ, ZMod.card]
    have h1 : (Finset.univ.filter fun x : ZMod p × ZMod p ↦
        x.1 * x.2 = 0 ∧ ¬ x.1 = 0).card = p - 1 := by
      have heq : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = 0 ∧ ¬ x.1 = 0) =
          (Finset.univ.erase (0 : ZMod p)).image (fun x : ZMod p ↦ (x, 0)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_erase, Prod.mk.injEq, mul_eq_zero]
        exact ⟨fun ⟨hxy, hx⟩ ↦ ⟨x, ⟨hx, trivial⟩, rfl, (hxy.resolve_left hx).symm⟩,
          fun ⟨a, ⟨ha, _⟩, hx, hy⟩ ↦ ⟨Or.inr hy.symm, hx ▸ ha⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [h0, h1]; have := (Fact.out : p.Prime).pos; omega
  · have h0 : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = c ∧ x.1 = 0) = ∅ := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]; rintro hxy rfl; rw [zero_mul] at hxy; exact hc hxy.symm
    have h1 : (Finset.univ.filter fun x : ZMod p × ZMod p ↦
        x.1 * x.2 = c ∧ ¬ x.1 = 0).card = p - 1 := by
      have heq : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 * x.2 = c ∧ ¬ x.1 = 0) =
          (Finset.univ.erase (0 : ZMod p)).image (fun x : ZMod p ↦ (x, x⁻¹ * c)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_erase, Prod.mk.injEq]
        exact ⟨fun ⟨hxy, hx⟩ ↦ ⟨x, ⟨hx, trivial⟩, rfl, by rw [← hxy, inv_mul_cancel_left₀ hx]⟩,
          fun ⟨a, ⟨ha, _⟩, hx, hy⟩ ↦ ⟨by rw [← hx, ← hy, mul_inv_cancel_left₀ ha], hx ▸ ha⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [h0, Finset.card_empty, zero_add, h1]

private lemma card_matDet_eq_zero {p : ℕ} [Fact p.Prime] :
    (Finset.univ.filter fun A : Mat2 p ↦ A ≠ ((0, 0), (0, 0)) ∧ matDet A = 0).card =
      (p + 1) * (p ^ 2 - 1) := by
  let swap : Mat2 p ≃ Mat2 p :=
    { toFun u := ((u.1.1, u.2.2), (u.1.2, u.2.1))
      invFun v := ((v.1.1, v.2.1), (v.2.2, v.1.2))
      left_inv _ := rfl
      right_inv _ := rfl }
  have hall : (Finset.univ.filter fun A : Mat2 p ↦ matDet A = 0).card = p ^ 3 + p ^ 2 - p := by
    have hswap : (Finset.univ.filter fun A : Mat2 p ↦ matDet A = 0).card =
        (Finset.univ.filter fun v : Mat2 p ↦ v.1.1 * v.1.2 = v.2.1 * v.2.2).card :=
      Finset.card_bij (fun u _ ↦ swap u)
        (fun u hu ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, swap,
          matDet, Equiv.coe_fn_mk, sub_eq_zero] using hu)
        (fun _ _ _ _ h ↦ swap.injective h)
        (fun v hv ↦ ⟨swap.symm v, by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, swap, matDet,
            Equiv.coe_fn_symm_mk, sub_eq_zero] using hv, swap.apply_symm_apply v⟩)
    rw [hswap]
    have hprod : (Finset.univ.filter fun v : Mat2 p ↦ v.1.1 * v.1.2 = v.2.1 * v.2.2) =
        Finset.univ.biUnion (fun x₂ : ZMod p × ZMod p ↦
          (Finset.univ.filter fun x₁ : ZMod p × ZMod p ↦ x₁.1 * x₁.2 = x₂.1 * x₂.2).image
            (fun x₁ ↦ (x₁, x₂))) := by
      ext ⟨x₁, x₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨x₂, ⟨x₁, h, rfl, rfl⟩⟩, fun ⟨_, ⟨_, h, rfl, rfl⟩⟩ ↦ h⟩
    rw [hprod, Finset.card_biUnion]
    · have hsum : (∑ x₂ : ZMod p × ZMod p,
          ((Finset.univ.filter fun x₁ : ZMod p × ZMod p ↦ x₁.1 * x₁.2 = x₂.1 * x₂.2).image
            (fun x₁ ↦ (x₁, x₂))).card) =
          ∑ x₂ : ZMod p × ZMod p, if x₂.1 * x₂.2 = 0 then 2 * p - 1 else p - 1 := by
        refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), card_mul_eq_zmod]
      rw [hsum, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have h0 := card_mul_eq_zmod (p := p) 0; simp only [↓reduceIte] at h0
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hcompl : (Finset.univ.filter fun x : ZMod p × ZMod p ↦ ¬ x.1 * x.2 = 0).card =
          (p - 1) * (p - 1) := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (ZMod p × ZMod p))) (p := fun x ↦ x.1 * x.2 = 0)
        rw [h0, Finset.card_univ, Fintype.card_prod, ZMod.card] at htot
        have hsq : (p - 1) * (p - 1) + (2 * p - 1) = p * p := by
          zify [show 1 ≤ p by omega, show 1 ≤ 2 * p by omega]; ring
        omega
      rw [h0, hcompl]
      zify [show 1 ≤ p by omega, show 1 ≤ 2 * p by omega, show p ≤ p ^ 3 + p ^ 2 by nlinarith]
      ring
    · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨_, _, heq⟩
      exact hab (Prod.mk.inj heq).2.symm
  have herase : (Finset.univ.filter fun A : Mat2 p ↦ A ≠ ((0, 0), (0, 0)) ∧ matDet A = 0) =
      (Finset.univ.filter fun A : Mat2 p ↦ matDet A = 0).erase ((0, 0), (0, 0)) := by ext A; simp
  have hmem0 : (((0 : ZMod p), (0 : ZMod p)), ((0 : ZMod p), (0 : ZMod p))) ∈
      Finset.univ.filter (fun A : Mat2 p ↦ matDet A = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [matDet]⟩
  rw [herase, Finset.card_erase_of_mem hmem0, hall]
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hsub1 : 1 ≤ p ^ 2 := by nlinarith
  have hsub3 : p + 1 ≤ p ^ 3 + p ^ 2 := by nlinarith
  zify [hsub1, show p ≤ p ^ 3 + p ^ 2 by omega, show 1 ≤ p ^ 3 + p ^ 2 - p by omega]; ring

private lemma card_row_mul_zero_of_ne {p : ℕ} [Fact p.Prime] (a b c d : ZMod p)
    (hne : a ≠ 0 ∨ b ≠ 0) (hdet : a * d - b * c = 0) :
    (Finset.univ.filter fun r : ZMod p × ZMod p ↦
      r.1 * a + r.2 * c = 0 ∧ r.1 * b + r.2 * d = 0).card = p := by
  rcases hne with ha | hb
  · have heq : (Finset.univ.filter fun r : ZMod p × ZMod p ↦
        r.1 * a + r.2 * c = 0 ∧ r.1 * b + r.2 * d = 0) =
        Finset.univ.image (fun y : ZMod p ↦ (-y * c / a, y)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      refine ⟨fun ⟨h1, _⟩ ↦ ⟨y, by field_simp; linear_combination -h1, rfl⟩, ?_⟩
      rintro ⟨y', rfl, rfl⟩
      exact ⟨by field_simp; ring, by field_simp; linear_combination y' * hdet⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_univ, ZMod.card]
  · have heq : (Finset.univ.filter fun r : ZMod p × ZMod p ↦
        r.1 * a + r.2 * c = 0 ∧ r.1 * b + r.2 * d = 0) =
        Finset.univ.image (fun y : ZMod p ↦ (-y * d / b, y)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      refine ⟨fun ⟨_, h2⟩ ↦ ⟨y, by field_simp; linear_combination -h2, rfl⟩, ?_⟩
      rintro ⟨y', rfl, rfl⟩
      exact ⟨by field_simp; linear_combination -y' * hdet, by field_simp; ring⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_univ, ZMod.card]

private lemma card_row_mul_zero {p : ℕ} [Fact p.Prime] {B : Mat2 p}
    (hB : B ≠ ((0, 0), (0, 0))) (hdet : matDet B = 0) :
    (Finset.univ.filter fun r : ZMod p × ZMod p ↦
      r.1 * B.1.1 + r.2 * B.2.1 = 0 ∧ r.1 * B.1.2 + r.2 * B.2.2 = 0).card = p := by
  have hentry : (B.1.1 ≠ 0 ∨ B.1.2 ≠ 0) ∨ (B.2.1 ≠ 0 ∨ B.2.2 ≠ 0) := by
    by_contra hall; push Not at hall
    exact hB (Prod.ext (Prod.ext hall.1.1 hall.1.2) (Prod.ext hall.2.1 hall.2.2))
  simp only [matDet] at hdet
  rcases hentry with htop | hbot
  · exact card_row_mul_zero_of_ne B.1.1 B.1.2 B.2.1 B.2.2 htop hdet
  · have hswap : (Finset.univ.filter fun r : ZMod p × ZMod p ↦
        r.1 * B.1.1 + r.2 * B.2.1 = 0 ∧ r.1 * B.1.2 + r.2 * B.2.2 = 0) =
        (Finset.univ.filter fun r : ZMod p × ZMod p ↦
          r.1 * B.2.1 + r.2 * B.1.1 = 0 ∧ r.1 * B.2.2 + r.2 * B.1.2 = 0).image
          (fun r ↦ (r.2, r.1)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ ↦
        ⟨(y, x), ⟨by linear_combination h1, by linear_combination h2⟩, rfl, rfl⟩,
        fun ⟨⟨a, b⟩, ⟨h1, h2⟩, hx, hy⟩ ↦
          ⟨by rw [← hx, ← hy]; linear_combination h1, by rw [← hx, ← hy]; linear_combination h2⟩⟩
    rw [hswap, Finset.card_image_of_injective _ (fun _ _ h ↦ Prod.ext (Prod.mk.inj h).2
      (Prod.mk.inj h).1)]
    exact card_row_mul_zero_of_ne B.2.1 B.2.2 B.1.1 B.1.2 hbot (by linear_combination -hdet)

private lemma card_matMul_eq_zero {p : ℕ} [Fact p.Prime] {B : Mat2 p}
    (hB : B ≠ ((0, 0), (0, 0))) (hdet : matDet B = 0) :
    (Finset.univ.filter fun A : Mat2 p ↦
      A ≠ ((0, 0), (0, 0)) ∧ matMul A B = ((0, 0), (0, 0))).card = p ^ 2 - 1 := by
  let R := Finset.univ.filter fun r : ZMod p × ZMod p ↦
    r.1 * B.1.1 + r.2 * B.2.1 = 0 ∧ r.1 * B.1.2 + r.2 * B.2.2 = 0
  have hprod : (Finset.univ.filter fun A : Mat2 p ↦ matMul A B = ((0, 0), (0, 0))) = R ×ˢ R := by
    ext ⟨r₁, r₂⟩; simp [R, matMul, Prod.ext_iff, and_assoc]
  have herase : (Finset.univ.filter fun A : Mat2 p ↦
      A ≠ ((0, 0), (0, 0)) ∧ matMul A B = ((0, 0), (0, 0))) =
      (R ×ˢ R).erase ((0, 0), (0, 0)) := by ext A; simp [← hprod]
  have h0 : (((0 : ZMod p), (0 : ZMod p)), ((0 : ZMod p), (0 : ZMod p))) ∈ R ×ˢ R := by simp [R]
  rw [herase, Finset.card_erase_of_mem h0, Finset.card_product, card_row_mul_zero hB hdet, sq]

private def modPRingHom {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    HurwitzQuaternion →+* ℍ[ZMod p] where
  toFun x := ⟨x.a + x.d / 2, x.b + x.d / 2, x.c + x.d / 2, x.d / 2⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    have h2 := zmod_two_ne_zero hp2
    ext <;> simp <;> field_simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by
    have h2 := zmod_two_ne_zero hp2
    ext <;> simp <;> field_simp <;> ring

private lemma modPRingHom_star {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : HurwitzQuaternion) :
    modPRingHom hp2 (star x) = star (modPRingHom hp2 x) := by
  have h2 := zmod_two_ne_zero hp2
  ext <;> simp [modPRingHom] <;> field_simp <;> ring

private lemma modPRingHom_eq_zero_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : HurwitzQuaternion) : modPRingHom hp2 x = 0 ↔ CoordDvd p x := by
  have h2 := zmod_two_ne_zero hp2
  rw [QuaternionAlgebra.ext_iff]
  simp only [modPRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero,
    QuaternionAlgebra.imK_zero, CoordDvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨ha, hb, hc, hd⟩
    have hd0 : (x.d : ZMod p) = 0 := (div_eq_zero_iff.mp hd).resolve_right h2
    rw [hd0, zero_div, add_zero] at ha hb hc
    exact ⟨ha, hb, hc, hd0⟩
  · rintro ⟨ha, hb, hc, hd⟩
    simp [ha, hb, hc, hd]

private lemma normSqZMod_modPRingHom {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : HurwitzQuaternion) : normSqZMod (modPRingHom hp2 x) = (x.normSq : ZMod p) := by
  have h2 := zmod_two_ne_zero hp2
  simp only [normSqZMod, modPRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    normSq_def]
  push_cast; field_simp; ring

private def zmodLift (p : ℕ) (q : ℍ[ZMod p]) : HurwitzQuaternion :=
  ⟨(q.re - q.imK).val, (q.imI - q.imK).val, (q.imJ - q.imK).val, (2 * q.imK).val⟩

private lemma modPRingHom_zmodLift {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (q : ℍ[ZMod p]) :
    modPRingHom hp2 (zmodLift p q) = q := by
  have h2 := zmod_two_ne_zero hp2
  ext <;> simp [modPRingHom, zmodLift] <;> field_simp <;> ring

/-- For every odd prime `p`, the prime Hurwitz norm shell has cardinality `24 * (p + 1)`. -/
theorem card_normShell_of_odd_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (normShell p).card = 24 * (p + 1) := by
  have hp2 : p ≠ 2 := fun h ↦ by subst h; exact absurd hodd (by decide)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, t, hst⟩ := ZMod.sq_add_sq p (-1)
  let φ := quatToMat2 hp2 hst
  let V : Finset ℍ[ZMod p] := Finset.univ.filter fun q ↦ q ≠ 0 ∧ normSqZMod q = 0
  have hφ0 : ∀ q, q = 0 ↔ φ q = ((0, 0), (0, 0)) := fun q ↦
    ⟨fun h ↦ h ▸ quatToMat2_zero hp2 hst,
     fun h ↦ φ.injective (h.trans (quatToMat2_zero hp2 hst).symm)⟩
  have hV_card : V.card = (p + 1) * (p ^ 2 - 1) := by
    rw [← card_matDet_eq_zero (p := p)]
    exact Finset.card_bij (fun q _ ↦ φ q)
      (fun q hq ↦ by
        obtain ⟨_, hq0, hqn⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hφ0 q).not.mp hq0,
          (matDet_quatToMat2 hp2 hst q).trans hqn⟩)
      (fun _ _ _ _ h ↦ φ.injective h)
      (fun A hA ↦ ⟨φ.symm A, by
        obtain ⟨_, hA0, hAd⟩ := Finset.mem_filter.mp hA
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [ne_eq, hφ0, φ.apply_symm_apply]; exact hA0
        · rw [← matDet_quatToMat2 hp2 hst, φ.apply_symm_apply]; exact hAd,
        φ.apply_symm_apply A⟩)
  have hdouble :
      (∑ q ∈ V, ((normShell p).filter fun π ↦ q * star (modPRingHom hp2 π) = 0).card) =
      ∑ π ∈ normShell p, (V.filter fun q ↦ q * star (modPRingHom hp2 π) = 0).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hlhs :
      (∑ q ∈ V, ((normShell p).filter fun π ↦ q * star (modPRingHom hp2 π) = 0).card) =
      V.card * 24 := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨_, hq0, hqnorm⟩ := Finset.mem_filter.mp hq
    set v := zmodLift p q
    have hv_mod : modPRingHom hp2 v = q := modPRingHom_zmodLift hp2 q
    have hv_ndvd : ¬ CoordDvd p v := by rw [← modPRingHom_eq_zero_iff hp2, hv_mod]; exact hq0
    have hv_dvd : (p : ℤ) ∣ v.normSq := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← normSqZMod_modPRingHom hp2, hv_mod, hqnorm]
    have hfilt : ((normShell p).filter fun π ↦ q * star (modPRingHom hp2 π) = 0) =
        (normShell p).filter (fun π ↦ CoordDvd p (v * star π)) := by
      ext π
      simp only [Finset.mem_filter, ← modPRingHom_eq_zero_iff hp2, map_mul,
        modPRingHom_star, hv_mod]
    rw [hfilt, card_normShell_filter_coordDvd_mul_star hp hv_dvd hv_ndvd]
  have hrhs :
      (∑ π ∈ normShell p, (V.filter fun q ↦ q * star (modPRingHom hp2 π) = 0).card) =
      (normShell p).card * (p ^ 2 - 1) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    have hπ_norm : π.normSq = p := mem_normShell_iff.mp hπ
    set x := modPRingHom hp2 π
    have hx_ne : x ≠ 0 := by
      intro hx0
      obtain ⟨u, rfl⟩ := coordDvd_iff_exists_mul.mp ((modPRingHom_eq_zero_iff hp2 π).mp hx0)
      rw [normSq_mul, normSq_intCast] at hπ_norm
      have hp_ge2 := hp.two_le; have hu_nn := normSq_nonneg u
      by_cases hu0 : u.normSq = 0
      · rw [hu0, mul_zero] at hπ_norm; omega
      · have hu1 : 1 ≤ u.normSq := by omega
        nlinarith
    have hstar_ne : star x ≠ 0 := star_ne_zero.mpr hx_ne
    have hB_ne : φ (star x) ≠ ((0, 0), (0, 0)) := (hφ0 (star x)).not.mp hstar_ne
    have hB_det : matDet (φ (star x)) = 0 := by
      rw [quatToMat2_star hp2 hst]
      have h := normSqZMod_modPRingHom hp2 π
      rw [hπ_norm] at h
      have hx_det : matDet (φ x) = 0 := by rw [matDet_quatToMat2 hp2 hst, h]; simp
      simp only [matDet, matAdj] at hx_det ⊢; linear_combination hx_det
    rw [← card_matMul_eq_zero hB_ne hB_det]
    refine Finset.card_bij (fun q _ ↦ φ q)
      (fun q hq ↦ ?_) (fun _ _ _ _ h ↦ φ.injective h)
      (fun A hA ↦ ⟨φ.symm A, ?_, φ.apply_symm_apply A⟩)
    · obtain ⟨hqV, hqx⟩ := Finset.mem_filter.mp hq
      have hq0 := (Finset.mem_filter.mp hqV).2.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hφ0 q).not.mp hq0, ?_⟩
      rw [← quatToMat2_mul hp2 hst, hqx]; exact quatToMat2_zero hp2 hst
    · obtain ⟨_, hA0, hAB⟩ := Finset.mem_filter.mp hA
      have hq0 : φ.symm A ≠ 0 := by rw [ne_eq, hφ0, φ.apply_symm_apply]; exact hA0
      have hqx : φ.symm A * star x = 0 := by
        rw [hφ0, quatToMat2_mul hp2 hst, φ.apply_symm_apply]; exact hAB
      have hqn : normSqZMod (φ.symm A) = 0 := by
        rw [← matDet_quatToMat2 hp2 hst, φ.apply_symm_apply]
        by_contra hdetA
        have hinv : matMul (matAdj A) (matMul A (φ (star x))) = ((0, 0), (0, 0)) := by
          rw [hAB]; simp [matMul]
        have h1 : matDet A * (φ (star x)).1.1 = 0 := by
          have := congrArg (fun M : Mat2 p ↦ M.1.1) hinv
          dsimp [matMul, matAdj, matDet] at this ⊢; linear_combination this
        have h2 : matDet A * (φ (star x)).1.2 = 0 := by
          have := congrArg (fun M : Mat2 p ↦ M.1.2) hinv
          dsimp [matMul, matAdj, matDet] at this ⊢; linear_combination this
        have h3 : matDet A * (φ (star x)).2.1 = 0 := by
          have := congrArg (fun M : Mat2 p ↦ M.2.1) hinv
          dsimp [matMul, matAdj, matDet] at this ⊢; linear_combination this
        have h4 : matDet A * (φ (star x)).2.2 = 0 := by
          have := congrArg (fun M : Mat2 p ↦ M.2.2) hinv
          dsimp [matMul, matAdj, matDet] at this ⊢; linear_combination this
        exact hB_ne (Prod.ext
          (Prod.ext ((mul_eq_zero.mp h1).resolve_left hdetA)
            ((mul_eq_zero.mp h2).resolve_left hdetA))
          (Prod.ext ((mul_eq_zero.mp h3).resolve_left hdetA)
            ((mul_eq_zero.mp h4).resolve_left hdetA)))
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq0, hqn⟩, hqx⟩
  rw [hlhs, hrhs, hV_card] at hdouble
  have hp_ge2 : 2 ≤ p := hp.two_le
  have h4le : 4 ≤ p ^ 2 := by nlinarith
  have hpos : 0 < p ^ 2 - 1 := by omega
  exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)

end OddPrimeShell

/-! ### Composite Hurwitz norm-shell formulas -/

private def divBy (m : ℤ) (x : HurwitzQuaternion) : HurwitzQuaternion :=
  ⟨x.a / m, x.b / m, x.c / m, x.d / m⟩

private lemma intCast_mul_divBy {m : ℤ} {x : HurwitzQuaternion} (hx : CoordDvd m x) :
    (m : HurwitzQuaternion) * divBy m x = x := by
  ext <;> simp [divBy, Int.mul_ediv_cancel' hx.1, Int.mul_ediv_cancel' hx.2.1,
    Int.mul_ediv_cancel' hx.2.2.1, Int.mul_ediv_cancel' hx.2.2.2]

private lemma divBy_intCast_mul {m : ℤ} (hm : m ≠ 0) (q : HurwitzQuaternion) :
    divBy m ((m : HurwitzQuaternion) * q) = q := by
  ext <;> simp [divBy, Int.mul_ediv_cancel_left _ hm]

private lemma coordDvd_normShell_iff' {p m : ℕ} (hp : p.Prime)
    {v : HurwitzQuaternion} (hv : v ∈ normShell (p * m)) :
    CoordDvd p v ↔ ∃ u ∈ normShell (m / p), p ∣ m ∧ v = (p : ℤ) * u := by
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  constructor
  · intro hdv
    obtain ⟨u, rfl⟩ := coordDvd_iff_exists_mul.mp hdv
    have hn : (p : ℤ) ^ 2 * u.normSq = (p : ℤ) * (m : ℤ) := by
      have h := mem_normShell_iff.mp hv
      rw [normSq_mul, normSq_intCast, Nat.cast_mul] at h; exact h
    have hu_norm : (p : ℤ) * u.normSq = (m : ℤ) := by
      have hsub : (p : ℤ) * ((p : ℤ) * u.normSq - (m : ℤ)) = 0 := by linear_combination hn
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hp0)
    have hpm : p ∣ m := Int.natCast_dvd_natCast.mp ⟨u.normSq, hu_norm.symm⟩
    have hmul : (p : ℤ) * (m / p : ℕ) = (m : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hpm
    refine ⟨u, mem_normShell_iff.mpr (mul_left_cancel₀ hp0 (hu_norm.trans hmul.symm)), hpm, rfl⟩
  · rintro ⟨u, _, _, rfl⟩
    exact coordDvd_iff_exists_mul.mpr ⟨u, rfl⟩

private lemma card_fiber_div_sum {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ v ∈ normShell (p * m), ((normShell p).filter fun π ↦ CoordDvd p (v * star π)).card =
      (normShell m).card * (normShell p).card := by
  let S : Finset (HurwitzQuaternion × HurwitzQuaternion) :=
    (normShell (p * m) ×ˢ normShell p).filter fun vp ↦ CoordDvd p (vp.1 * star vp.2)
  have h1 : S.card = ∑ v ∈ normShell (p * m),
      ((normShell p).filter fun π ↦ CoordDvd p (v * star π)).card := by
    have hpart : S = (normShell (p * m)).biUnion fun v ↦
        ((normShell p).filter fun π ↦ CoordDvd p (v * star π)).image fun π ↦ (v, π) := by
      ext ⟨v, π⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hv, hπ⟩, hd⟩
        exact ⟨v, hv, π, ⟨hπ, hd⟩, rfl, rfl⟩
      · rintro ⟨v', hv', π', ⟨hπ', hd'⟩, rfl, rfl⟩
        exact ⟨⟨hv', hπ'⟩, hd'⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      exact Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have h2 : S.card = (normShell m ×ˢ normShell p).card := by
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    refine Finset.card_nbij' (fun vp ↦ (divBy p (vp.1 * star vp.2), vp.2))
      (fun wp ↦ (wp.1 * wp.2, wp.2)) ?_ ?_ ?_ ?_
    · intro ⟨v, π⟩ hvp
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hvp ⊢
      rcases hvp with ⟨⟨hv, hπ⟩, hd⟩
      refine ⟨mem_normShell_iff.mpr ?_, hπ⟩
      have hmul := intCast_mul_divBy hd
      have hnorm := congrArg normSq hmul
      rw [normSq_mul, normSq_mul, normSq_star, normSq_intCast, mem_normShell_iff.mp hv,
        mem_normShell_iff.mp hπ] at hnorm
      have hsub : (p : ℤ) ^ 2 * (m : ℤ) = (p : ℤ) ^ 2 * (divBy p (v * star π)).normSq := by
        push_cast at hnorm ⊢; linarith
      have hp2 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hp0
      exact (mul_left_cancel₀ hp2 hsub).symm
    · intro ⟨w, π⟩ hwp
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hwp ⊢
      rcases hwp with ⟨hw, hπ⟩
      refine ⟨⟨mem_normShell_iff.mpr ?_, hπ⟩, ?_⟩
      · rw [normSq_mul, mem_normShell_iff.mp hw, mem_normShell_iff.mp hπ]; push_cast; ring
      · rw [mul_assoc, mul_star_self, mem_normShell_iff.mp hπ, ← intCast_mul_comm]
        exact coordDvd_iff_exists_mul.mpr ⟨w, rfl⟩
    · intro ⟨v, π⟩ hvp
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hvp
      rcases hvp with ⟨⟨_, hπ⟩, hd⟩
      refine Prod.ext ?_ rfl
      dsimp only
      apply mul_right_cancel_hurwitz (intCast_ne_zero hp0)
      calc (divBy p (v * star π) * π) * ((p : ℤ) : HurwitzQuaternion)
          = divBy p (v * star π) * (((p : ℤ) : HurwitzQuaternion) * π) := by
              rw [mul_assoc, intCast_mul_comm]
        _ = (((p : ℤ) : HurwitzQuaternion) * divBy p (v * star π)) * π := by
              rw [← mul_assoc, intCast_mul_comm, mul_assoc]
        _ = (v * star π) * π := by rw [intCast_mul_divBy hd]
        _ = v * (star π * π) := mul_assoc _ _ _
        _ = v * ((p : ℤ) : HurwitzQuaternion) := by
              rw [star_mul_self, mem_normShell_iff.mp hπ]
    · intro ⟨w, π⟩ hwp
      simp only [Finset.mem_coe, Finset.mem_product] at hwp
      refine Prod.ext ?_ rfl
      dsimp only
      rw [mul_assoc, mul_star_self, mem_normShell_iff.mp hwp.2, ← intCast_mul_comm,
        divBy_intCast_mul hp0]
  rw [← h1, h2, Finset.card_product]

private lemma card_normShell_filter_coordDvd_eq {p m : ℕ} (hp : p.Prime) :
    ((normShell (p * m)).filter fun v ↦ CoordDvd p v).card =
      if p ∣ m then (normShell (m / p)).card else 0 := by
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  split_ifs with hpm
  · refine Finset.card_bij (fun v _ ↦ divBy p v) ?_ ?_ ?_
    · intro v hv
      obtain ⟨hv_mem, hdv⟩ := Finset.mem_filter.mp hv
      obtain ⟨u, hu, _, hveq⟩ := (coordDvd_normShell_iff' hp hv_mem).mp hdv
      rwa [hveq, divBy_intCast_mul hp0]
    · intro v₁ hv₁ v₂ hv₂ heq
      obtain ⟨_, hd₁⟩ := Finset.mem_filter.mp hv₁
      obtain ⟨_, hd₂⟩ := Finset.mem_filter.mp hv₂
      rw [← intCast_mul_divBy hd₁, ← intCast_mul_divBy hd₂, heq]
    · intro u hu
      refine ⟨(p : ℤ) * u, Finset.mem_filter.mpr ⟨mem_normShell_iff.mpr ?_,
        coordDvd_iff_exists_mul.mpr ⟨u, rfl⟩⟩, divBy_intCast_mul hp0 u⟩
      rw [normSq_mul, normSq_intCast, mem_normShell_iff.mp hu]
      have hmulZ : (p : ℤ) * (m / p : ℕ) = (m : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hpm
      calc (p : ℤ) ^ 2 * (m / p : ℕ)
          = (p : ℤ) * ((p : ℤ) * (m / p : ℕ)) := by ring
        _ = (p : ℤ) * (m : ℤ) := by rw [hmulZ]
        _ = ((p * m : ℕ) : ℤ) := by push_cast; ring
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv hd
    obtain ⟨_, _, hpm', _⟩ := (coordDvd_normShell_iff' hp hv).mp hd
    exact hpm hpm'

private lemma sum_fiber_split {p m : ℕ} (hp : p.Prime) :
    ∑ v ∈ normShell (p * m), ((normShell p).filter fun π ↦ CoordDvd p (v * star π)).card =
      24 * ((normShell (p * m)).card -
        if p ∣ m then (normShell (m / p)).card else 0) +
      (normShell p).card * (if p ∣ m then (normShell (m / p)).card else 0) := by
  have hpart := Finset.sum_filter_add_sum_filter_not (normShell (p * m))
    (fun v ↦ CoordDvd p v)
    (fun v ↦ ((normShell p).filter fun π ↦ CoordDvd p (v * star π)).card)
  rw [← hpart]
  have h1 : ∑ v ∈ (normShell (p * m)).filter (fun v ↦ CoordDvd p v),
      ((normShell p).filter fun π ↦ CoordDvd p (v * star π)).card =
      (normShell p).card * (if p ∣ m then (normShell (m / p)).card else 0) := by
    trans ∑ _ ∈ (normShell (p * m)).filter (fun v ↦ CoordDvd p v), (normShell p).card
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      obtain ⟨_, hdv⟩ := Finset.mem_filter.mp hv
      rw [Finset.filter_eq_self.mpr fun π _ ↦ hdv.mul_right (star π)]
    · rw [Finset.sum_const, smul_eq_mul, card_normShell_filter_coordDvd_eq hp, mul_comm]
  have h2 : ∑ v ∈ (normShell (p * m)).filter (fun v ↦ ¬ CoordDvd p v),
      ((normShell p).filter fun π ↦ CoordDvd p (v * star π)).card =
      24 * ((normShell (p * m)).card -
        if p ∣ m then (normShell (m / p)).card else 0) := by
    have hcard_not : ((normShell (p * m)).filter (fun v ↦ ¬ CoordDvd p v)).card =
        (normShell (p * m)).card - if p ∣ m then (normShell (m / p)).card else 0 := by
      have hc := Finset.card_filter_add_card_filter_not
        (s := normShell (p * m)) (fun v ↦ CoordDvd p v)
      rw [card_normShell_filter_coordDvd_eq hp] at hc; omega
    trans ∑ _ ∈ (normShell (p * m)).filter (fun v ↦ ¬ CoordDvd p v), 24
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      obtain ⟨hv_mem, hndv⟩ := Finset.mem_filter.mp hv
      have hdvd : (p : ℤ) ∣ v.normSq := by
        rw [mem_normShell_iff.mp hv_mem]; exact ⟨m, by push_cast; rfl⟩
      exact card_normShell_filter_coordDvd_mul_star hp hdvd hndv
    · rw [Finset.sum_const, smul_eq_mul, hcard_not, mul_comm]
  rw [h1, h2, add_comm]

/-- Doubling a norm in `HurwitzQuaternion` preserves norm-shell cardinality:
`(normShell (2 * m)).card = (normShell m).card` for all `m : ℕ`. -/
theorem card_normShell_two_mul (m : ℕ) :
    (normShell (2 * m)).card = (normShell m).card := by
  have hsum := card_fiber_div_sum Nat.prime_two m
  rw [sum_fiber_split Nat.prime_two, card_normShell_two] at hsum
  have hle : (if 2 ∣ m then (normShell (m / 2)).card else 0) ≤ (normShell (2 * m)).card := by
    rw [← card_normShell_filter_coordDvd_eq Nat.prime_two]
    exact Finset.card_filter_le _ _
  by_cases h2m : 2 ∣ m <;> simp only [h2m, ↓reduceIte] at hsum hle <;> omega

/-- For every odd natural number `m`, `(normShell m).card = 24 * ArithmeticFunction.sigma 1 m`. -/
theorem card_normShell_of_odd {m : ℕ} (hm : Odd m) :
    (normShell m).card = 24 * ArithmeticFunction.sigma 1 m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm.pos) with rfl | hm2
    · simp
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hodd_p : Odd p := hm.of_dvd_nat (Nat.minFac_dvd m)
      have hm0 : m ≠ 0 := by omega
      set k := m.factorization p
      set r := ordCompl[p] m
      have hdecomp : m = p ^ k * r := (Nat.ordProj_mul_ordCompl_eq_self m p).symm
      have hk : 0 < k := hp.factorization_pos_of_dvd hm0 (Nat.minFac_dvd m)
      have hndvd : ¬ p ∣ r := Nat.not_dvd_ordCompl hp hm0
      have hr_pos : 0 < r := Nat.ordCompl_pos p hm0
      have hcop : (p ^ k).Coprime r := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      have hodd_r : Odd r := hm.of_dvd_nat ⟨p ^ k, by rw [hdecomp, mul_comm]⟩
      have hr_lt : r < m := by
        rw [hdecomp]; exact lt_mul_of_one_lt_left hr_pos (Nat.one_lt_pow hk.ne' hp.one_lt)
      have hsigma : ArithmeticFunction.sigma 1 m =
          ArithmeticFunction.sigma 1 (p ^ k) * ArithmeticFunction.sigma 1 r := by
        rw [hdecomp]; exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
      have hmain : (normShell (p ^ k * r)).card =
          ArithmeticFunction.sigma 1 (p ^ k) * (normShell r).card := by
        clear ih hsigma
        induction k using Nat.strong_induction_on with
        | ind j ihj =>
          rcases j with _ | _ | j
          · simp
          · have hsum := card_fiber_div_sum hp r
            rw [sum_fiber_split hp, card_normShell_of_odd_prime hp hodd_p] at hsum
            simp only [hndvd, ↓reduceIte, tsub_zero, mul_zero, add_zero] at hsum
            have hmul : (24 * (normShell (p * r)).card : ℤ) =
                24 * ((p + 1) * (normShell r).card) := by
              have hsumZ : (24 * (normShell (p * r)).card : ℤ) =
                  (normShell r).card * (24 * (p + 1)) := by exact_mod_cast hsum
              linarith
            have hcard : (normShell (p * r)).card = (p + 1) * (normShell r).card := by
              exact_mod_cast mul_left_cancel₀ (by decide : (24 : ℤ) ≠ 0) hmul
            rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, pow_one, hcard]
            simp [Finset.sum_range_succ, add_comm]
          · have hsum := card_fiber_div_sum hp (p ^ (j + 1) * r)
            rw [sum_fiber_split hp, card_normShell_of_odd_prime hp hodd_p] at hsum
            have hdvd' : p ∣ p ^ (j + 1) * r :=
              dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) r
            have hdiv' : (p ^ (j + 1) * r) / p = p ^ j * r := by
              rw [pow_succ', mul_assoc, Nat.mul_div_right _ hp.pos]
            have hle : (if p ∣ p ^ (j + 1) * r then
                  (normShell ((p ^ (j + 1) * r) / p)).card else 0) ≤
                (normShell (p * (p ^ (j + 1) * r))).card := by
              rw [← card_normShell_filter_coordDvd_eq hp]
              exact Finset.card_filter_le _ _
            simp only [hdvd', ↓reduceIte, hdiv'] at hsum hle
            have hrec : (normShell (p ^ (j + 2) * r)).card + p * (normShell (p ^ j * r)).card =
                (p + 1) * (normShell (p ^ (j + 1) * r)).card := by
              rw [show p ^ (j + 2) * r = p * (p ^ (j + 1) * r) by ring]
              zify [hle] at hsum
              have h24 : (24 : ℤ) * ((normShell (p * (p ^ (j + 1) * r))).card +
                    p * (normShell (p ^ j * r)).card) =
                  24 * ((p + 1) * (normShell (p ^ (j + 1) * r)).card) := by linarith
              exact_mod_cast mul_left_cancel₀ (by decide : (24 : ℤ) ≠ 0) h24
            rw [ihj (j + 1) (by omega), ihj j (by omega),
              ArithmeticFunction.sigma_one_apply_prime_pow hp,
              ArithmeticFunction.sigma_one_apply_prime_pow hp] at hrec
            rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
            have hsum_rec : (∑ i ∈ Finset.range (j + 2 + 1), p ^ i) * (normShell r).card +
                p * ((∑ i ∈ Finset.range (j + 1), p ^ i) * (normShell r).card) =
                (p + 1) * ((∑ i ∈ Finset.range (j + 1 + 1), p ^ i) * (normShell r).card) := by
              rw [Finset.sum_range_succ _ (j + 1 + 1), Finset.sum_range_succ _ (j + 1)]
              ring
            exact Nat.add_right_cancel (hrec.trans hsum_rec.symm)
      rw [hsigma, hdecomp, hmain, ih r hr_lt hodd_r]
      ring

/-- Multiplying a norm by `2 ^ t` preserves Hurwitz norm-shell cardinality. -/
theorem card_normShell_two_pow_mul (t m : ℕ) :
    (normShell (2 ^ t * m)).card = (normShell m).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, card_normShell_two_mul (2 ^ t * m), ih]

/-- For odd `m`, summing odd divisors of `2 ^ t * m` yields `ArithmeticFunction.sigma 1 m`. -/
theorem sum_odd_divisors_two_pow_mul {t m : ℕ} (hm : Odd m) :
    ∑ d ∈ (2 ^ t * m).divisors with Odd d, d = ArithmeticFunction.sigma 1 m := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hdiv : (2 ^ t * m).divisors.filter Odd = m.divisors := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, mul_eq_zero, pow_eq_zero_iff',
      OfNat.ofNat_ne_zero, false_and, false_or]
    constructor
    · rintro ⟨⟨hd, _⟩, hodd⟩
      have hcop : Nat.Coprime d (2 ^ t) := by
        refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_).symm.pow_right t
        intro h2; obtain ⟨k, rfl⟩ := hodd; omega
      exact ⟨(Nat.Coprime.dvd_of_dvd_mul_left hcop hd), hm0⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨dvd_mul_of_dvd_right hd (2 ^ t), hm0⟩, hm.of_dvd_nat hd⟩
  rw [hdiv, ArithmeticFunction.sigma_one_apply]

/-- For every positive natural number `n`,
`(normShell n).card = 24 * ∑ d ∈ n.divisors with Odd d, d`. -/
theorem card_normShell_eq_twenty_four_mul_sum_odd_divisors {n : ℕ} (hn : 0 < n) :
    (normShell n).card = 24 * ∑ d ∈ n.divisors with Odd d, d := by
  set t := n.factorization 2
  set m := ordCompl[2] n
  have hdecomp : n = 2 ^ t * m := (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
  have hodd_m : Odd m := by
    rw [Nat.odd_iff]
    have hnd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
    omega
  rw [hdecomp, card_normShell_two_pow_mul t m, card_normShell_of_odd hodd_m,
    sum_odd_divisors_two_pow_mul hodd_m]

end HurwitzQuaternion
