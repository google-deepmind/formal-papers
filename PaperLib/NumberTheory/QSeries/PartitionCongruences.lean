module

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import PaperLib.NumberTheory.QSeries.ThetaDissection

import PaperLib.NumberTheory.QSeries.CongruenceDissection
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic

/-!
# Ramanujan's Partition Congruences Modulo $5$ and $7$

Formal $q$-series theory for Ramanujan's classical partition congruences modulo $5$ and $7$ over
arbitrary commutative rings and finite prime fields, building on Euler's pentagonal reciprocity
(`Nat.Partition.partitionSeries_mul_pentagonalSeries`), prime-power Frobenius congruences
(`PowerSeries.expand_pentagonalSeries_pow_mul_prime`), and Jacobi's cube identity
(`PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries` and `PowerSeries.jacobiCubeSeries`).

## Main declarations

* `PowerSeries.map_jacobiCubeSeries`: functoriality of `PowerSeries.jacobiCubeSeries` under
  ring homomorphisms.
* `PowerSeries.pentagonalSeries_pow_four_eq_mul_jacobiCubeSeries`,
  `PowerSeries.pentagonalSeries_pow_six_eq_jacobiCubeSeries_sq`: algebraic factorizations of
  $(X; X)_\infty^4$ and $(X; X)_\infty^6$ via Jacobi's cube identity.
* `PowerSeries.five_dvd_coeff_pentagonalSeries_pow_four`,
  `PowerSeries.coeff_pentagonalSeries_pow_four_mod_five`,
  `PowerSeries.dissect_five_four_pentagonalSeries_pow_four`: modulo-$5$ vanishing of
  $[X^{5n + 4}] (X; X)_\infty^4$.
* `PowerSeries.forty_nine_dvd_coeff_pentagonalSeries_pow_six`,
  `PowerSeries.seven_dvd_coeff_pentagonalSeries_pow_six`,
  `PowerSeries.coeff_pentagonalSeries_pow_six_mod_seven`,
  `PowerSeries.dissect_seven_five_pentagonalSeries_pow_six`: modulo-$49$ and modulo-$7$
  vanishing of $[X^{7n + 5}] (X; X)_\infty^6$.
* `Nat.Partition.partitionSeries_eq_pentagonalSeries_pow_sub_one_mul_expand`,
  `Nat.Partition.dissect_partitionSeries_of_charP`: characteristic-$p$ Frobenius reduction of
  `Nat.Partition.partitionSeries` and its $(p, r)$-dissections.
* `Nat.Partition.ramanujan_mod_five_seven_sharpness`: sharpness witness $p(4) = 5$ and
  $p(5) = 7$.

## References

* James A. Sellers, *Elementary Proofs and Generalizations of Recent Congruences of Thejitha and
  Fathima*, arXiv:2510.01572 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PowerSeries

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

/-- Ring homomorphisms preserve `PowerSeries.jacobiCubeSeries`. -/
lemma map_jacobiCubeSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (jacobiCubeSeries R) = jacobiCubeSeries S := by
  ext n
  rw [coeff_map, coeff_jacobiCubeSeries, coeff_jacobiCubeSeries]
  dsimp only
  split_ifs <;> simp [map_ofNat]

/-- Factorization $(X; X)_\infty^4 = (X; X)_\infty J(X)$ over any commutative ring `R`, where
`J(X) = jacobiCubeSeries R` is Jacobi's cube series. -/
theorem pentagonalSeries_pow_four_eq_mul_jacobiCubeSeries (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 4 = pentagonalSeries R * jacobiCubeSeries R := by
  rw [show (4 : ℕ) = 1 + 3 from rfl, pow_add, pow_one,
    pentagonalSeries_cube_eq_jacobiCubeSeries]

/-- Factorization $(X; X)_\infty^6 = J(X)^2$ over any commutative ring `R`, where
`J(X) = jacobiCubeSeries R` is Jacobi's cube series. -/
theorem pentagonalSeries_pow_six_eq_jacobiCubeSeries_sq (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 6 = jacobiCubeSeries R ^ 2 := by
  rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, pentagonalSeries_cube_eq_jacobiCubeSeries]

private lemma five_dvd_odd_of_pentagonal_add_tri {j : ℤ} {k n : ℕ}
    (hjk : pentagonal j + k * (k + 1) / 2 = 5 * n + 4) :
    (5 : ℤ) ∣ 2 * (k : ℤ) + 1 := by
  have hp : 2 * (pentagonal j : ℤ) = j * (3 * j - 1) := two_mul_natCast_pentagonal j
  have ht : 2 * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    exact_mod_cast two_mul_tri k
  have hsum : (pentagonal j : ℤ) + ((k * (k + 1) / 2 : ℕ) : ℤ) = 5 * (n : ℤ) + 4 := by
    exact_mod_cast hjk
  have hsq : (6 * j - 1) ^ 2 + 3 * (2 * (k : ℤ) + 1) ^ 2 = 5 * (24 * (n : ℤ) + 20) := by
    linear_combination 24 * hsum - 12 * hp - 12 * ht
  have hcast := congrArg (Int.cast : ℤ → ZMod 5) hsq
  have h5 : ((5 : ℤ) : ZMod 5) = 0 := by decide
  rw [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat, Int.cast_mul,
    h5, zero_mul] at hcast
  have hmod : ∀ x y : ZMod 5, x ^ 2 + 3 * y ^ 2 = 0 → y = 0 := by decide
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * (k : ℤ) + 1) 5).mp (hmod _ _ hcast)

private lemma seven_dvd_odd_of_tri_add_tri {u v n : ℕ}
    (huv : u * (u + 1) / 2 + v * (v + 1) / 2 = 7 * n + 5) :
    (7 : ℤ) ∣ 2 * (u : ℤ) + 1 ∧ (7 : ℤ) ∣ 2 * (v : ℤ) + 1 := by
  have hu : 2 * ((u * (u + 1) / 2 : ℕ) : ℤ) = (u : ℤ) * ((u : ℤ) + 1) := by
    exact_mod_cast two_mul_tri u
  have hv : 2 * ((v * (v + 1) / 2 : ℕ) : ℤ) = (v : ℤ) * ((v : ℤ) + 1) := by
    exact_mod_cast two_mul_tri v
  have hsum : ((u * (u + 1) / 2 : ℕ) : ℤ) + ((v * (v + 1) / 2 : ℕ) : ℤ) = 7 * (n : ℤ) + 5 := by
    exact_mod_cast huv
  have hsq : (2 * (u : ℤ) + 1) ^ 2 + (2 * (v : ℤ) + 1) ^ 2 = 7 * (8 * (n : ℤ) + 6) := by
    linear_combination 8 * hsum - 4 * hu - 4 * hv
  have hcast := congrArg (Int.cast : ℤ → ZMod 7) hsq
  have h7 : ((7 : ℤ) : ZMod 7) = 0 := by decide
  rw [Int.cast_add, Int.cast_pow, Int.cast_pow, Int.cast_mul, h7, zero_mul] at hcast
  have hmod : ∀ x y : ZMod 7, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨hux, hvy⟩ := hmod _ _ hcast
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hux,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hvy⟩

/-- For every `n : ℕ`, `5` divides the integer coefficient
`[X^(5 * n + 4)] (pentagonalSeries ℤ ^ 4)`. -/
theorem five_dvd_coeff_pentagonalSeries_pow_four (n : ℕ) :
    (5 : ℤ) ∣ coeff (5 * n + 4) (pentagonalSeries ℤ ^ 4) := by
  rw [pentagonalSeries_pow_four_eq_mul_jacobiCubeSeries, coeff_mul]
  refine Finset.dvd_sum fun ab hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  by_cases ha : ab.1 ∈ Set.range pentagonal
  · obtain ⟨j, hj⟩ := ha
    by_cases hb : ∃ k : ℕ, k * (k + 1) / 2 = ab.2
    · obtain ⟨k, hk⟩ := hb
      rw [← hk, coeff_jacobiCubeSeries_tri]
      have hdvd : (5 : ℤ) ∣ 2 * (k : ℤ) + 1 :=
        five_dvd_odd_of_pentagonal_add_tri (j := j) (k := k) (n := n) (by omega)
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdvd _) _
    · push Not at hb
      rw [coeff_jacobiCubeSeries_eq_zero ℤ hb, mul_zero]
      exact dvd_zero _
  · rw [coeff_pentagonalSeries_eq_zero ℤ ha, zero_mul]
    exact dvd_zero _

/-- Modulo-$5$ dissection vanishing of $(X; X)_\infty^4$: for every `n : ℕ`, the coefficient of
$X^{5n + 4}$ in `pentagonalSeries (ZMod 5) ^ 4` vanishes. -/
theorem coeff_pentagonalSeries_pow_four_mod_five (n : ℕ) :
    coeff (5 * n + 4) (pentagonalSeries (ZMod 5) ^ 4) = 0 := by
  let φ : ℤ →+* ZMod 5 := Int.castRingHom (ZMod 5)
  have hmap : map φ (pentagonalSeries ℤ ^ 4) = pentagonalSeries (ZMod 5) ^ 4 := by
    rw [map_pow, map_pentagonalSeries φ]
  rw [← hmap, coeff_map]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr
    (five_dvd_coeff_pentagonalSeries_pow_four n)

/-- The `(5, 4)`-dissection of `pentagonalSeries (ZMod 5) ^ 4` is identically zero. -/
theorem dissect_five_four_pentagonalSeries_pow_four :
    dissect 5 4 (pentagonalSeries (ZMod 5) ^ 4) = 0 := by
  ext n
  rw [coeff_dissect, map_zero]
  exact coeff_pentagonalSeries_pow_four_mod_five n

/-- For every `n : ℕ`, `49` divides the integer coefficient
`[X^(7 * n + 5)] (pentagonalSeries ℤ ^ 6)`. -/
theorem forty_nine_dvd_coeff_pentagonalSeries_pow_six (n : ℕ) :
    (49 : ℤ) ∣ coeff (7 * n + 5) (pentagonalSeries ℤ ^ 6) := by
  rw [pentagonalSeries_pow_six_eq_jacobiCubeSeries_sq, sq, coeff_mul]
  refine Finset.dvd_sum fun ab hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  by_cases ha : ∃ u : ℕ, u * (u + 1) / 2 = ab.1
  · obtain ⟨u, hu⟩ := ha
    by_cases hb : ∃ v : ℕ, v * (v + 1) / 2 = ab.2
    · obtain ⟨v, hv⟩ := hb
      rw [← hu, ← hv, coeff_jacobiCubeSeries_tri, coeff_jacobiCubeSeries_tri]
      obtain ⟨h7u, h7v⟩ := seven_dvd_odd_of_tri_add_tri (u := u) (v := v) (n := n) (by omega)
      have h49 : (49 : ℤ) ∣ (2 * (u : ℤ) + 1) * (2 * (v : ℤ) + 1) := by
        simpa only [show (7 : ℤ) * 7 = 49 by norm_num] using mul_dvd_mul h7u h7v
      rw [show ((-1 : ℤ) ^ u * (2 * (u : ℤ) + 1)) * ((-1 : ℤ) ^ v * (2 * (v : ℤ) + 1)) =
        ((-1 : ℤ) ^ u * (-1 : ℤ) ^ v) * ((2 * (u : ℤ) + 1) * (2 * (v : ℤ) + 1)) by ring]
      exact dvd_mul_of_dvd_right h49 _
    · push Not at hb
      rw [coeff_jacobiCubeSeries_eq_zero ℤ hb, mul_zero]
      exact dvd_zero _
  · push Not at ha
    rw [coeff_jacobiCubeSeries_eq_zero ℤ ha, zero_mul]
    exact dvd_zero _

/-- For every `n : ℕ`, `7` divides the integer coefficient
`[X^(7 * n + 5)] (pentagonalSeries ℤ ^ 6)`. -/
theorem seven_dvd_coeff_pentagonalSeries_pow_six (n : ℕ) :
    (7 : ℤ) ∣ coeff (7 * n + 5) (pentagonalSeries ℤ ^ 6) :=
  (show (7 : ℤ) ∣ 49 by decide).trans (forty_nine_dvd_coeff_pentagonalSeries_pow_six n)

/-- Modulo-$7$ dissection vanishing of $(X; X)_\infty^6$: for every `n : ℕ`, the coefficient of
$X^{7n + 5}$ in `pentagonalSeries (ZMod 7) ^ 6` vanishes. -/
theorem coeff_pentagonalSeries_pow_six_mod_seven (n : ℕ) :
    coeff (7 * n + 5) (pentagonalSeries (ZMod 7) ^ 6) = 0 := by
  let φ : ℤ →+* ZMod 7 := Int.castRingHom (ZMod 7)
  have hmap : map φ (pentagonalSeries ℤ ^ 6) = pentagonalSeries (ZMod 7) ^ 6 := by
    rw [map_pow, map_pentagonalSeries φ]
  rw [← hmap, coeff_map]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr
    (seven_dvd_coeff_pentagonalSeries_pow_six n)

/-- The `(7, 5)`-dissection of `pentagonalSeries (ZMod 7) ^ 6` is identically zero. -/
theorem dissect_seven_five_pentagonalSeries_pow_six :
    dissect 7 5 (pentagonalSeries (ZMod 7) ^ 6) = 0 := by
  ext n
  rw [coeff_dissect, map_zero]
  exact coeff_pentagonalSeries_pow_six_mod_seven n

end PowerSeries

namespace Nat.Partition

/-- Over any commutative ring `R` of prime characteristic `p`, Euler's partition generating series
factors as `partitionSeries R = pentagonalSeries R ^ (p - 1) * expand p _ (partitionSeries R)`.
-/
theorem partitionSeries_eq_pentagonalSeries_pow_sub_one_mul_expand
    (R : Type*) [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime) :
    partitionSeries R =
      PowerSeries.pentagonalSeries R ^ (p - 1) *
        PowerSeries.expand p hp.ne_zero (partitionSeries R) := by
  have hP : PowerSeries.pentagonalSeries R ^ p =
      PowerSeries.expand p hp.ne_zero (PowerSeries.pentagonalSeries R) := by
    have hdvd := PowerSeries.C_prime_pow_dvd_pentagonalSeries_pow R hp (k := 1) le_rfl one_ne_zero
    simp only [pow_one, Nat.sub_self, pow_zero, CharP.cast_eq_zero, map_zero, zero_dvd_iff,
      sub_eq_zero, PowerSeries.expand_one, AlgHom.id_apply, mul_one] at hdvd
    exact hdvd
  have hexp_inv :
      PowerSeries.expand p hp.ne_zero (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand p hp.ne_zero (partitionSeries R) = 1 := by
    rw [← map_mul, pentagonalSeries_mul_partitionSeries, map_one]
  have hPp : PowerSeries.pentagonalSeries R ^ p =
      PowerSeries.pentagonalSeries R * PowerSeries.pentagonalSeries R ^ (p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp.pos, _root_.pow_succ']
  have hmul :
      PowerSeries.pentagonalSeries R * partitionSeries R =
        PowerSeries.pentagonalSeries R *
          (PowerSeries.pentagonalSeries R ^ (p - 1) *
            PowerSeries.expand p hp.ne_zero (partitionSeries R)) := by
    rw [pentagonalSeries_mul_partitionSeries, ← mul_assoc, ← hPp, hP, hexp_inv]
  exact (PowerSeries.isUnit_pentagonalSeries R).mul_left_cancel hmul

/-- Over any commutative ring `R` of prime characteristic `p`, extracting the `(p, r)`-dissection
(`r < p`) of `partitionSeries R` reduces to multiplying `partitionSeries R` by the
`(p, r)`-dissection of `pentagonalSeries R ^ (p - 1)`. -/
theorem dissect_partitionSeries_of_charP
    (R : Type*) [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime) {r : ℕ} (hr : r < p) :
    PowerSeries.dissect p r (partitionSeries R) =
      PowerSeries.dissect p r (PowerSeries.pentagonalSeries R ^ (p - 1)) * partitionSeries R := by
  conv_lhs => rw [partitionSeries_eq_pentagonalSeries_pow_sub_one_mul_expand R hp]
  exact PowerSeries.dissect_mul_expand hp.ne_zero hr _ _

private lemma pentagonal_one' : pentagonal 1 = 1 := by
  have := two_mul_natCast_pentagonal 1; omega

private lemma pentagonal_neg_one' : pentagonal (-1) = 2 := by
  have := two_mul_natCast_pentagonal (-1); omega

private lemma pentagonal_two' : pentagonal 2 = 5 := by
  have := two_mul_natCast_pentagonal 2; omega

private lemma filter_pentagonal_le_five {n : ℕ} (hn : n ≤ 5) (hs : Finset ℤ)
    (hspec : ∀ k : ℤ, k ∈ hs ↔ (k = -1 ∨ k = 1 ∨ k = 2) ∧ pentagonal k ≤ n) :
    (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) = hs := by
  ext k
  rw [hspec, Finset.mem_filter, Finset.mem_Icc]
  have hp := two_mul_natCast_pentagonal k
  constructor
  · rintro ⟨_, hne, hle⟩
    have h2 : k * (3 * k - 1) ≤ 10 := by zify at hle hn; linarith
    have hk_range : -1 ≤ k ∧ k ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    exact ⟨by omega, hle⟩
  · rintro ⟨hmem, hle⟩
    refine ⟨⟨?_, ?_⟩, ?_, hle⟩ <;> rcases hmem with rfl | rfl | rfl <;> omega

private lemma card_partition_rec_step {n : ℕ} (hn : 1 ≤ n) (hn5 : n ≤ 5) (hs : Finset ℤ)
    (hspec : ∀ k : ℤ, k ∈ hs ↔ (k = -1 ∨ k = 1 ∨ k = 2) ∧ pentagonal k ≤ n) :
    (Fintype.card (Nat.Partition n) : ℤ) =
      ∑ k ∈ hs, Int.negOnePow (k - 1) * (Fintype.card (Nat.Partition (n - pentagonal k)) : ℤ) :=
  filter_pentagonal_le_five hn5 hs hspec ▸ card_partition_eq_sum_pentagonal hn

private lemma card_partition_rec_two_to_four {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    (Fintype.card (Nat.Partition n) : ℤ) =
      (Fintype.card (Nat.Partition (n - 1)) : ℤ) +
        (Fintype.card (Nat.Partition (n - 2)) : ℤ) := by
  have hm2 : (Int.negOnePow (-2 : ℤ) : ℤ) = 1 := by
    rw [Int.negOnePow_neg]; decide
  have hr := card_partition_rec_step (n := n) (by omega) (by omega) {1, -1} fun k ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by rw [pentagonal_one']; omega⟩
      · exact ⟨Or.inl rfl, by rw [pentagonal_neg_one']; omega⟩
    · rintro ⟨rfl | rfl | rfl, hle⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
      · rw [pentagonal_two'] at hle; omega
  rw [Finset.sum_pair (by decide : (1 : ℤ) ≠ -1), pentagonal_one', pentagonal_neg_one',
    sub_self, show (-1 : ℤ) - 1 = -2 by rfl, hm2] at hr
  simp only [Int.negOnePow_zero, Units.val_one, one_mul] at hr
  exact hr

/-- Non-vacuity and sharpness witness for Ramanujan's congruences modulo $5$ and $7$:
$p(4) = 5$ and $p(5) = 7$, showing that `5` and `7` are the exact prime divisors of all
$p(5n + 4)$ and $p(7n + 5)$ respectively. -/
theorem ramanujan_mod_five_seven_sharpness :
    Fintype.card (Nat.Partition 4) = 5 ∧ Fintype.card (Nat.Partition 5) = 7 := by
  have h0 : (Fintype.card (Nat.Partition 0) : ℤ) = 1 := by
    rw [Fintype.card_unique]; rfl
  have hm2 : (Int.negOnePow (-2 : ℤ) : ℤ) = 1 := by
    rw [Int.negOnePow_neg]; decide
  have h1 : (Fintype.card (Nat.Partition 1) : ℤ) = 1 := by
    have hr := card_partition_rec_step (n := 1) le_rfl (by omega) {1} fun k ↦ by
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by rw [pentagonal_one']⟩
      · rintro ⟨rfl | rfl | rfl, hle⟩
        · rw [pentagonal_neg_one'] at hle; omega
        · rfl
        · rw [pentagonal_two'] at hle; omega
    rw [Finset.sum_singleton, pentagonal_one', sub_self, Nat.sub_self] at hr
    simp only [Int.negOnePow_zero, Units.val_one, one_mul] at hr
    exact hr.trans h0
  have h2 : (Fintype.card (Nat.Partition 2) : ℤ) = 2 := by
    have hr := card_partition_rec_two_to_four (n := 2) (by decide) (by decide)
    norm_num only [h1, h0] at hr; exact hr
  have h3 : (Fintype.card (Nat.Partition 3) : ℤ) = 3 := by
    have hr := card_partition_rec_two_to_four (n := 3) (by decide) (by decide)
    norm_num only [h2, h1] at hr; exact hr
  have h4 : (Fintype.card (Nat.Partition 4) : ℤ) = 5 := by
    have hr := card_partition_rec_two_to_four (n := 4) (by decide) (by decide)
    norm_num only [h3, h2] at hr; exact hr
  have h5 : (Fintype.card (Nat.Partition 5) : ℤ) = 7 := by
    have hr := card_partition_rec_step (n := 5) (by decide) (by omega) {1, -1, 2} fun k ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by rw [pentagonal_one']; omega⟩
        · exact ⟨Or.inl rfl, by rw [pentagonal_neg_one']; omega⟩
        · exact ⟨Or.inr (Or.inr rfl), by rw [pentagonal_two']⟩
      · rintro ⟨rfl | rfl | rfl, _⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide : (-1 : ℤ) ≠ 2),
      pentagonal_one', pentagonal_neg_one', pentagonal_two', sub_self,
      show (-1 : ℤ) - 1 = -2 by rfl, hm2, show (2 : ℤ) - 1 = 1 by rfl] at hr
    simp only [Int.negOnePow_zero, Units.val_one, one_mul, Int.negOnePow_one, Units.val_neg,
      Nat.reduceSub, Nat.sub_self] at hr
    omega
  exact ⟨by omega, by omega⟩

end Nat.Partition
