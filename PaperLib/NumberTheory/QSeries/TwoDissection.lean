module

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Data.ZMod.Basic

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Theta-Function and Euler-Product $2$-Dissections and Prime-Power Congruences

Formal $q$-series $2$-dissections and prime-power Frobenius congruences built on
`PaperLib.NumberTheory.QSeries.RamanujanTheta` over arbitrary commutative rings and over
$\mathbb{Z} / p^j \mathbb{Z}$ and $\mathbb{Z}$.

## Main declarations

* `PowerSeries.map_pentagonalSeries`, `PowerSeries.map_ramanujanPhi`,
  `PowerSeries.map_ramanujanPsi`, `PowerSeries.map_ringInverse_of_isUnit`,
  `PowerSeries.expand_ringInverse_of_isUnit`, `PowerSeries.rescale_ringInverse_of_isUnit`.
* `PowerSeries.rescale_neg_one_pentagonalSeries_mul`,
  `PowerSeries.rescale_neg_one_ramanujanPhi_mul`, `PowerSeries.rescale_neg_one_ramanujanPsi_mul`,
  `PowerSeries.rescale_neg_one_ramanujanPhi_eq_expand_four_sub`.
* `PowerSeries.ramanujanPhi_sq_eq_expand_two_add`, `PowerSeries.ramanujanPsi_mul_expand_three_eq`,
  `PowerSeries.rescale_neg_one_ramanujanPsi_mul_expand_three_eq`.
* `PowerSeries.inv_pentagonalSeries_pow_four_two_dissection`,
  `PowerSeries.dissect_two_zero_inv_pentagonalSeries_pow_four`,
  `PowerSeries.dissect_two_one_inv_pentagonalSeries_pow_four`,
  `PowerSeries.pentagonalSeries_sq_two_dissection`,
  `PowerSeries.dissect_two_zero_pentagonalSeries_sq`,
  `PowerSeries.dissect_two_one_pentagonalSeries_sq`,
  `PowerSeries.pentagonalSeries_mul_expand_three_two_dissection`,
  `PowerSeries.dissect_two_zero_pentagonalSeries_mul_expand_three`,
  `PowerSeries.dissect_two_one_pentagonalSeries_mul_expand_three`,
  `PowerSeries.inv_pentagonalSeries_mul_expand_three_two_dissection`,
  `PowerSeries.dissect_two_zero_inv_pentagonalSeries_mul_expand_three`,
  `PowerSeries.dissect_two_one_inv_pentagonalSeries_mul_expand_three`.
* `PowerSeries.pow_prime_pow_sub_dvd_of_dvd`, `PowerSeries.pentagonalSeries_pow_prime_zmod`,
  `PowerSeries.expand_pentagonalSeries_pow_prime_pow_zmod`,
  `PowerSeries.ringInverse_expand_pentagonalSeries_pow_prime_pow_zmod`,
  `PowerSeries.coeff_expand_pentagonalSeries_pow_prime_pow_modEq`,
  `PowerSeries.expand_pentagonalSeries_sq_zmod2`,
  `PowerSeries.ringInverse_expand_pentagonalSeries_sq_zmod2`,
  `PowerSeries.expand_pentagonalSeries_pow_four_zmod4`,
  `PowerSeries.ringInverse_expand_pentagonalSeries_pow_four_zmod4`,
  `PowerSeries.expand_pentagonalSeries_pow_eight_zmod8`,
  `PowerSeries.ringInverse_expand_pentagonalSeries_pow_eight_zmod8`,
  `PowerSeries.two_nsmul_eq_of_map_zmod2_zmod4`,
  `PowerSeries.four_nsmul_eq_of_map_zmod2_zmod8`,
  `PowerSeries.two_nsmul_eq_of_map_zmod4_zmod8`,
  `PowerSeries.pentagonalSeries_pow_four_ne_expand_four_zmod4`.

## References

* James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2--Regular
  Partitions with Designated Summands*, arXiv:2306.15130 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace PowerSeries

open scoped PowerSeries.WithPiTopology

/-! ### Part 1: Coefficient-Map, Expansion, and `Ring.inverse` Helpers -/

section Helpers

/-- Coefficientwise homomorphism `PowerSeries.map φ` preserves `ramanujanPhi`. -/
@[simp]
theorem map_ramanujanPhi {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map φ (ramanujanPhi R) = ramanujanPhi S := by
  ext n; rw [coeff_map, coeff_ramanujanPhi, coeff_ramanujanPhi]
  split_ifs <;> simp only [map_one, map_zero, ← one_add_one_eq_two, map_add]

/-- Coefficientwise homomorphism `PowerSeries.map φ` preserves `ramanujanPsi`. -/
@[simp]
theorem map_ramanujanPsi {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map φ (ramanujanPsi R) = ramanujanPsi S := by
  ext n; rw [coeff_map, coeff_ramanujanPsi, coeff_ramanujanPsi]; dsimp only
  split_ifs <;> simp

/-- Coefficientwise homomorphism `PowerSeries.map φ` preserves `pentagonalSeries`. -/
@[simp]
theorem map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h; simp
  · rw [coeff_pentagonalSeries_eq_zero R h, coeff_pentagonalSeries_eq_zero S h, map_zero]

/-- Coefficientwise homomorphism `PowerSeries.map φ` commutes with `Ring.inverse` on units in
`R⟦X⟧`. -/
theorem map_ringInverse_of_isUnit {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {f : R⟦X⟧} (hf : IsUnit f) :
    map φ (Ring.inverse f) = Ring.inverse (map φ f) :=
  hf.map_ringInverse (map φ)

/-- Power-series rescaling `PowerSeries.rescale a` commutes with `Ring.inverse` on units in
`R⟦X⟧`. -/
theorem rescale_ringInverse_of_isUnit {R : Type*} [CommSemiring R] (a : R)
    {f : R⟦X⟧} (hf : IsUnit f) :
    rescale a (Ring.inverse f) = Ring.inverse (rescale a f) :=
  hf.map_ringInverse (rescale a)

/-- Power-series expansion `PowerSeries.expand m hm` commutes with `Ring.inverse` on units in
`R⟦X⟧`. -/
theorem expand_ringInverse_of_isUnit {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0)
    {f : R⟦X⟧} (hf : IsUnit f) :
    expand m hm (Ring.inverse f) = Ring.inverse (expand m hm f) :=
  hf.map_ringInverse (expand m hm)

end Helpers

/-! ### Part 2: Rescaled Euler and Ramanujan Theta Identities -/

section RescaledIdentities
variable {R : Type*} [CommRing R]

/-- Negating the variable in Euler's pentagonal product identity gives
`E(-X) * E(X) * E(X^4) = E(X^2)^3`. -/
theorem rescale_neg_one_pentagonalSeries_mul :
    rescale (-1) (pentagonalSeries R) * pentagonalSeries R *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  set O_add := ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))
  set O_sub := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set E4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  have h1 : rescale (-1) (pentagonalSeries R) = O_add * E2 :=
    (tprod_one_add_odd_mul_expand_two (R := R)).symm
  have h2 : pentagonalSeries R = O_sub * E2 := (tprod_one_sub_odd_mul_expand_two (R := R)).symm
  have h3 : O_add * O_sub * E4 = E2 := by
    rw [tprod_one_add_odd_mul_tprod_one_sub_odd, tprod_one_sub_four_add_two_mul_expand_four]
  calc rescale (-1) (pentagonalSeries R) * pentagonalSeries R * E4
      = (O_add * O_sub * E4) * E2 ^ 2 := by rw [h1, h2]; ring
    _ = E2 ^ 3 := by rw [h3]; ring

/-- Product relation $\varphi(-X) E(X^2) = E(X)^2$ over any commutative ring `R`. -/
theorem rescale_neg_one_ramanujanPhi_mul :
    rescale (-1) (ramanujanPhi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      pentagonalSeries R ^ 2 := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [rescale_neg_one_ramanujanPhi_eq_tprod]
  calc ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R)
      = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 := by ring
    _ = pentagonalSeries R ^ 2 := by rw [tprod_one_sub_odd_mul_expand_two]

/-- Product relation $\psi(-X) E(X^2) = E(X) E(X^4)$ over any commutative ring `R`. -/
theorem rescale_neg_one_ramanujanPsi_mul :
    rescale (-1) (ramanujanPsi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
  have hpsi := congrArg (rescale (-1)) (pentagonalSeries_mul_ramanujanPsi (R := R))
  rw [map_mul, map_pow, rescale_expand 2 (NeZero.ne 2) (-1) (pentagonalSeries R),
    neg_one_sq, rescale_one, RingHom.id_apply] at hpsi
  refine (isUnit_rescale_pentagonalSeries R (-1)).mul_left_cancel ?_
  calc rescale (-1) (pentagonalSeries R) *
        (rescale (-1) (ramanujanPsi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R))
      = (rescale (-1) (pentagonalSeries R) * rescale (-1) (ramanujanPsi R)) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) := by ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 := by rw [hpsi]; ring
    _ = rescale (-1) (pentagonalSeries R) *
          (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by
        rw [← rescale_neg_one_pentagonalSeries_mul]; ring

/-- $2$-dissection of $\varphi(-X)$: $\varphi(-X) = \varphi(X^4) - 2 X \psi(X^8)$. -/
theorem rescale_neg_one_ramanujanPhi_eq_expand_four_sub :
    rescale (-1) (ramanujanPhi R) =
      expand 4 (NeZero.ne 4) (ramanujanPhi R) -
        (2 : ℕ) • (X * expand 8 (NeZero.ne 8) (ramanujanPsi R)) := by
  have h := congrArg (rescale (-1)) (ramanujanPhi_eq_expand_four_add (R := R))
  rw [map_add, map_nsmul, map_mul, rescale_neg_one_X,
    rescale_expand 4 (NeZero.ne 4) (-1) (ramanujanPhi R),
    rescale_expand 8 (NeZero.ne 8) (-1) (ramanujanPsi R),
    show (-1 : R) ^ 4 = 1 by norm_num, show (-1 : R) ^ 8 = 1 by norm_num,
    rescale_one, RingHom.id_apply, RingHom.id_apply, neg_mul, smul_neg, ← sub_eq_add_neg] at h
  exact h

end RescaledIdentities

/-! ### Part 3: Theta-Function $2$-Dissections -/

section ThetaTwoDissections

private lemma int_mul_succ_nonneg (k : ℤ) : 0 ≤ k * (k + 1) := by
  rcases le_or_gt 0 k with hk | hk
  · positivity
  · exact mul_nonneg_of_nonpos_of_nonpos hk.le (by omega)

private lemma int_two_mul_tri (k : ℤ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring,
      Int.mul_ediv_cancel_left _ (by norm_num)]
  · rw [show (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) by ring,
      Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma int_tri_nonneg (k : ℤ) : 0 ≤ k * (k + 1) / 2 := by
  have := int_two_mul_tri k; have := int_mul_succ_nonneg k; omega

private lemma int_two_mul_coeff_tri (c k : ℤ) :
    2 * (c * (k * (k + 1) / 2)) = c * k * (k + 1) := by
  calc 2 * (c * (k * (k + 1) / 2)) = c * (2 * (k * (k + 1) / 2)) := by ring
    _ = c * k * (k + 1) := by rw [int_two_mul_tri]; ring

private lemma coeff_mul_eq_card {F G : ℤ⟦X⟧} {S₁ S₂ : Finset ℤ} {w₁ w₂ : ℤ → ℤ}
    {c₁ c₂ : ℤ} {N : ℕ} (hw₁ : ∀ k ∈ S₁, 0 ≤ w₁ k) (hw₂ : ∀ k ∈ S₂, 0 ≤ w₂ k)
    (hF : ∀ a ≤ N, c₁ * coeff a F = ((S₁.filter fun k ↦ w₁ k = (a : ℤ)).card : ℤ))
    (hG : ∀ b ≤ N, c₂ * coeff b G = ((S₂.filter fun k ↦ w₂ k = (b : ℤ)).card : ℤ)) :
    (c₁ * c₂) * coeff N (F * G) =
      (((S₁ ×ˢ S₂).filter fun p ↦ w₁ p.1 + w₂ p.2 = (N : ℤ)).card : ℤ) := by
  classical
  rw [coeff_mul, Finset.mul_sum]
  have hterm : ∑ p ∈ Finset.antidiagonal N, c₁ * c₂ * (coeff p.1 F * coeff p.2 G) =
      ∑ p ∈ Finset.antidiagonal N,
        ((((S₁ ×ˢ S₂).filter fun q ↦ w₁ q.1 + w₂ q.2 = (N : ℤ)).filter
          fun q ↦ ((w₁ q.1).toNat, (w₂ q.2).toNat) = p).card : ℤ) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    rw [show c₁ * c₂ * (coeff p.1 F * coeff p.2 G) = (c₁ * coeff p.1 F) * (c₂ * coeff p.2 G) by
        ring,
      hF p.1 (by omega), hG p.2 (by omega), ← Nat.cast_mul, ← Finset.card_product]
    congr 1; apply congrArg Finset.card; ext ⟨u, v⟩
    simp only [Finset.mem_product, Finset.mem_filter, Prod.ext_iff]
    refine ⟨fun ⟨⟨hu, hwu⟩, ⟨hv, hwv⟩⟩ ↦ ⟨⟨⟨hu, hv⟩, by rw [hwu, hwv, ← hp', Nat.cast_add]⟩,
      by rw [hwu]; exact Int.toNat_natCast _, by rw [hwv]; exact Int.toNat_natCast _⟩, ?_⟩
    rintro ⟨⟨⟨hu, hv⟩, _⟩, h1, h2⟩; have := hw₁ u hu; have := hw₂ v hv
    exact ⟨⟨hu, by omega⟩, ⟨hv, by omega⟩⟩
  rw [hterm, ← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise (t := Finset.antidiagonal N)
    (f := fun q : ℤ × ℤ ↦ ((w₁ q.1).toNat, (w₂ q.2).toNat))]
  intro ⟨u, v⟩ hq; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
  rw [Finset.mem_coe, Finset.mem_antidiagonal]; have := hw₁ u hq.1.1; have := hw₂ v hq.1.2
  dsimp only; omega

private lemma card_mul_sq_eq {B : ℤ} {c : ℕ} (hc : c ≠ 0) {n : ℕ} (hB : (n : ℤ) ≤ B) :
    coeff n (expand c hc (ramanujanPhi ℤ)) =
      (((Finset.Icc (-B) B).filter fun k : ℤ ↦ (c : ℤ) * k ^ 2 = (n : ℤ)).card : ℤ) := by
  by_cases hd : c ∣ n
  · obtain ⟨q, rfl⟩ := hd; rw [coeff_expand_mul]
    have hqB : (q : ℤ) ≤ B :=
      (Int.ofNat_le.mpr (Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hc))).trans hB
    have heq : (Finset.Icc (-B) B).filter (fun k : ℤ ↦ (c : ℤ) * k ^ 2 = ((c * q : ℕ) : ℤ)) =
        (Finset.Icc (-B) B).filter (fun k : ℤ ↦ k ^ 2 = (q : ℤ)) := by
      ext k; simp only [Finset.mem_filter, Nat.cast_mul]
      exact and_congr_right fun _ ↦
        ⟨fun h ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr hc) h, fun h ↦ by rw [h]⟩
    rw [heq]; symm; by_cases hq0 : q = 0
    · subst hq0
      have hset : (Finset.Icc (-B) B).filter (fun k : ℤ ↦ k ^ 2 = ((0 : ℕ) : ℤ)) = {0} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, Nat.cast_zero,
          sq_eq_zero_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩
      rw [hset]; simp
    · by_cases hsq : IsSquare q
      · obtain ⟨m, rfl⟩ := hsq; have hm0 : m ≠ 0 := fun h ↦ hq0 (by simp [h])
        have hmle : (m : ℤ) ≤ B := (Int.ofNat_le.mpr (Nat.le_mul_self m)).trans hqB
        have hset : (Finset.Icc (-B) B).filter (fun k : ℤ ↦ k ^ 2 = ((m * m : ℕ) : ℤ)) =
            {(m : ℤ), -(m : ℤ)} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨fun ⟨_, hk⟩ ↦ ?_, fun hk ↦ ?_⟩
          · rcases mul_eq_zero.mp (by push_cast at hk; linarith : (k - m) * (k + m) = 0) with
              h1 | h2 <;> [left; right] <;> omega
          · rcases hk with rfl | rfl <;> exact ⟨⟨by omega, by omega⟩, by push_cast; ring⟩
        rw [hset, Finset.card_pair (by omega : (m : ℤ) ≠ -(m : ℤ)), ← sq,
          coeff_ramanujanPhi_sq ℤ hm0]; norm_num
      · have hset : (Finset.Icc (-B) B).filter (fun k : ℤ ↦ k ^ 2 = (q : ℤ)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro k _ hk
          exact hsq ⟨k.natAbs, Int.ofNat.inj (by simpa [Int.natAbs_sq, ← sq] using hk.symm)⟩
        rw [hset, coeff_ramanujanPhi_eq_zero ℤ hsq]; simp
  · rw [coeff_expand_of_not_dvd c hc _ hd]
    have hset : (Finset.Icc (-B) B).filter (fun k : ℤ ↦ (c : ℤ) * k ^ 2 = (n : ℤ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro k _ hk
      exact hd (Int.natCast_dvd_natCast.mp ⟨k ^ 2, hk.symm⟩)
    rw [hset]; simp

private lemma card_mul_tri_eq {B : ℤ} {c : ℕ} (hc : c ≠ 0) {n : ℕ} (hB : (n : ℤ) ≤ B) :
    2 * coeff n (expand c hc (ramanujanPsi ℤ)) =
      (((Finset.Icc (-B - 1) B).filter
        fun k : ℤ ↦ (c : ℤ) * (k * (k + 1) / 2) = (n : ℤ)).card : ℤ) := by
  by_cases hd : c ∣ n
  · obtain ⟨q, rfl⟩ := hd; rw [coeff_expand_mul]
    have hqB : (q : ℤ) ≤ B :=
      (Int.ofNat_le.mpr (Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hc))).trans hB
    have heq : (Finset.Icc (-B - 1) B).filter
          (fun k : ℤ ↦ (c : ℤ) * (k * (k + 1) / 2) = ((c * q : ℕ) : ℤ)) =
        (Finset.Icc (-B - 1) B).filter (fun k : ℤ ↦ k * (k + 1) / 2 = (q : ℤ)) := by
      ext k; simp only [Finset.mem_filter, Nat.cast_mul]
      exact and_congr_right fun _ ↦
        ⟨fun h ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr hc) h, fun h ↦ by rw [h]⟩
    rw [heq]; symm; set m := (Nat.sqrt (8 * q + 1) - 1) / 2
    by_cases hm : m * (m + 1) / 2 = q
    · have hcoeff : coeff q (ramanujanPsi ℤ) = 1 := by
        rw [coeff_ramanujanPsi]; dsimp only
        simp only [show ((Nat.sqrt (8 * q + 1) - 1) / 2) *
            (((Nat.sqrt (8 * q + 1) - 1) / 2) + 1) / 2 = q from hm, ↓reduceIte]
      rw [hcoeff, mul_one]
      have h2m : m * (m + 1) = 2 * q := by
        have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m)); omega
      have hmle : (m : ℤ) ≤ B := by
        have htri : m ≤ m * (m + 1) / 2 := by
          have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
          rcases m with _ | m' <;> [simp; nlinarith]
        exact (Int.ofNat_le.mpr (htri.trans hm.le)).trans hqB
      have hset : (Finset.Icc (-B - 1) B).filter (fun k : ℤ ↦ k * (k + 1) / 2 = (q : ℤ)) =
          {(m : ℤ), -(m : ℤ) - 1} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton]
        have h2mz : (m : ℤ) * ((m : ℤ) + 1) = 2 * (q : ℤ) := by exact_mod_cast h2m
        refine ⟨fun ⟨_, hk⟩ ↦ ?_, fun hk ↦ ?_⟩
        · have hk2 : k * (k + 1) = 2 * (q : ℤ) := by have := int_two_mul_tri k; omega
          rcases mul_eq_zero.mp (by linarith : (k - m) * (k + m + 1) = 0) with h1 | h2 <;>
            [left; right] <;> omega
        · rcases hk with rfl | rfl
          · exact ⟨⟨by omega, hmle⟩, by omega⟩
          · have : (-(m : ℤ) - 1) * (-(m : ℤ) - 1 + 1) = (m : ℤ) * ((m : ℤ) + 1) := by ring
            exact ⟨⟨by omega, by omega⟩, by omega⟩
      rw [hset, Finset.card_pair (by omega : (m : ℤ) ≠ -(m : ℤ) - 1)]; norm_num
    · have hno : ∀ k : ℕ, k * (k + 1) / 2 ≠ q := fun k hk ↦ by
        have he : 8 * (k * (k + 1) / 2) + 1 = (2 * k + 1) * (2 * k + 1) := by
          have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k)); linarith
        exact hm ((show m = k by dsimp only [m]; rw [← hk, he, Nat.sqrt_eq]; omega) ▸ hk)
      rw [coeff_ramanujanPsi_eq_zero ℤ hno, mul_zero]
      have hset : (Finset.Icc (-B - 1) B).filter (fun k : ℤ ↦ k * (k + 1) / 2 = (q : ℤ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro k _ hk
        have hk2 : k * (k + 1) = 2 * (q : ℤ) := by have := int_two_mul_tri k; omega
        rcases le_or_gt 0 k with hk0 | hk0
        · have : k.toNat * (k.toNat + 1) = 2 * q := by zify; rw [Int.toNat_of_nonneg hk0]; exact hk2
          exact hno k.toNat (by omega)
        · have : (-k - 1).toNat * ((-k - 1).toNat + 1) = 2 * q := by
            zify; rw [Int.toNat_of_nonneg (by omega)]
            linarith [show (-k - 1) * (-k - 1 + 1) = k * (k + 1) by ring]
          exact hno (-k - 1).toNat (by omega)
      rw [hset]; simp
  · rw [coeff_expand_of_not_dvd c hc _ hd]
    have hset : (Finset.Icc (-B - 1) B).filter
        (fun k : ℤ ↦ (c : ℤ) * (k * (k + 1) / 2) = (n : ℤ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro k _ hk
      have := int_tri_nonneg k; exact hd (Int.natCast_dvd_natCast.mp ⟨k * (k + 1) / 2, hk.symm⟩)
    rw [hset]; simp

private lemma int_abs_le_of_sq_le {N : ℕ} {x : ℤ} (hx : x ^ 2 ≤ (N : ℤ)) :
    -(N : ℤ) ≤ x ∧ x ≤ (N : ℤ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · have : x = 0 := sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg x)); subst this; simp
  · have hN1 : (1 : ℤ) ≤ N := by omega
    exact ⟨by nlinarith, by nlinarith⟩

private lemma int_bounds_of_tri_le {N : ℕ} {x : ℤ} (hx : x * (x + 1) ≤ (N : ℤ)) :
    -(N : ℤ) - 1 ≤ x ∧ x ≤ (N : ℤ) := by
  rcases le_or_gt 0 x with _ | _ <;> exact ⟨by nlinarith, by nlinarith⟩

private lemma ramanujanPhi_sq_eq_expand_two_add_int :
    ramanujanPhi ℤ ^ 2 =
      expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) ^ 2 +
        (4 : ℕ) • (X * expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) ^ 2) := by
  ext N; rw [map_add, map_nsmul, sq, sq, sq]
  set box := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  set boxTri := Finset.Icc (-(N : ℤ) - 1) N ×ˢ Finset.Icc (-(N : ℤ) - 1) N
  have hL : coeff N (ramanujanPhi ℤ * ramanujanPhi ℤ) =
      ((box.filter fun p ↦ p.1 ^ 2 + p.2 ^ 2 = (N : ℤ)).card : ℤ) := by
    have h1 : ∀ a ≤ N, (1 : ℤ) * coeff a (ramanujanPhi ℤ) =
        (((Finset.Icc (-(N : ℤ)) N).filter fun k : ℤ ↦ k ^ 2 = (a : ℤ)).card : ℤ) := fun a ha ↦ by
      rw [one_mul, ← expand_one_apply (ramanujanPhi ℤ)]
      simpa using card_mul_sq_eq (c := 1) one_ne_zero (Int.ofNat_le.mpr ha)
    simpa using coeff_mul_eq_card (F := ramanujanPhi ℤ) (G := ramanujanPhi ℤ)
      (S₁ := Finset.Icc (-(N : ℤ)) N) (S₂ := Finset.Icc (-(N : ℤ)) N)
      (w₁ := fun k ↦ k ^ 2) (w₂ := fun k ↦ k ^ 2) (c₁ := 1) (c₂ := 1) (N := N)
      (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ sq_nonneg _) h1 h1
  have hR1 : coeff N (expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) *
        expand 2 (NeZero.ne 2) (ramanujanPhi ℤ)) =
      ((box.filter fun p ↦ 2 * p.1 ^ 2 + 2 * p.2 ^ 2 = (N : ℤ)).card : ℤ) := by
    have h2 : ∀ a ≤ N, (1 : ℤ) * coeff a (expand 2 (NeZero.ne 2) (ramanujanPhi ℤ)) =
        (((Finset.Icc (-(N : ℤ)) N).filter fun k : ℤ ↦ 2 * k ^ 2 = (a : ℤ)).card : ℤ) :=
      fun a ha ↦ by rw [one_mul]; simpa using card_mul_sq_eq (NeZero.ne 2) (Int.ofNat_le.mpr ha)
    simpa using coeff_mul_eq_card (F := expand 2 (NeZero.ne 2) (ramanujanPhi ℤ))
      (G := expand 2 (NeZero.ne 2) (ramanujanPhi ℤ))
      (S₁ := Finset.Icc (-(N : ℤ)) N) (S₂ := Finset.Icc (-(N : ℤ)) N)
      (w₁ := fun k ↦ 2 * k ^ 2) (w₂ := fun k ↦ 2 * k ^ 2) (c₁ := 1) (c₂ := 1) (N := N)
      (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity) h2 h2
  have hR2 : ((4 : ℕ) • coeff N (X * (expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) *
        expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)))) =
      ((boxTri.filter fun p ↦ 2 * p.1 * (p.1 + 1) + 2 * p.2 * (p.2 + 1) + 1 = (N : ℤ)).card :
        ℤ) := by
    rcases N with _ | M
    · have hempty : boxTri.filter (fun p ↦ 2 * p.1 * (p.1 + 1) + 2 * p.2 * (p.2 + 1) + 1 =
          ((0 : ℕ) : ℤ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p _; simp only [Nat.cast_zero]
        have := int_mul_succ_nonneg p.1; have := int_mul_succ_nonneg p.2
        rw [mul_assoc 2 p.1, mul_assoc 2 p.2]; linarith
      rw [hempty]; simp
    · rw [← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul, nsmul_eq_mul,
        show ((4 : ℕ) : ℤ) = 2 * 2 by norm_num]
      have hM := coeff_mul_eq_card (F := expand 4 (NeZero.ne 4) (ramanujanPsi ℤ))
        (G := expand 4 (NeZero.ne 4) (ramanujanPsi ℤ))
        (S₁ := Finset.Icc (-((M + 1 : ℕ) : ℤ) - 1) (M + 1))
        (S₂ := Finset.Icc (-((M + 1 : ℕ) : ℤ) - 1) (M + 1))
        (w₁ := fun k ↦ 4 * (k * (k + 1) / 2)) (w₂ := fun k ↦ 4 * (k * (k + 1) / 2))
        (c₁ := 2) (c₂ := 2) (N := M)
        (fun _ _ ↦ mul_nonneg (by positivity) (int_tri_nonneg _))
        (fun _ _ ↦ mul_nonneg (by positivity) (int_tri_nonneg _))
        (fun a ha ↦ card_mul_tri_eq (NeZero.ne 4) (by omega))
        (fun b hb ↦ card_mul_tri_eq (NeZero.ne 4) (by omega))
      rw [hM]; congr 1; apply congrArg Finset.card; ext ⟨a, b⟩
      simp only [Finset.mem_filter, boxTri, Nat.cast_add, Nat.cast_one]
      refine and_congr_right fun _ ↦ ?_
      have h1 := int_two_mul_coeff_tri 2 a; have h2 := int_two_mul_coeff_tri 2 b
      constructor <;> intro h <;> linarith
  set S := box.filter fun p ↦ p.1 ^ 2 + p.2 ^ 2 = (N : ℤ)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (p := fun p : ℤ × ℤ ↦ Even (p.1 - p.2))
  have hEven : (S.filter fun p ↦ Even (p.1 - p.2)).card =
      (box.filter fun p ↦ 2 * p.1 ^ 2 + 2 * p.2 ^ 2 = (N : ℤ)).card := by
    symm; refine Finset.card_nbij' (fun q ↦ (q.1 + q.2, q.1 - q.2))
      (fun p ↦ ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_coe, Finset.mem_filter, S] at hq ⊢
      have hsq : (q.1 + q.2) ^ 2 + (q.1 - q.2) ^ 2 = (N : ℤ) := by linarith
      have hb1 := int_abs_le_of_sq_le (N := N) (by nlinarith [sq_nonneg (q.1 - q.2)])
      have hb2 := int_abs_le_of_sq_le (N := N) (by nlinarith [sq_nonneg (q.1 + q.2)])
      exact ⟨⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hb2, Finset.mem_Icc.mpr hb1⟩, hsq⟩,
        ⟨q.2, by ring⟩⟩
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, S] at hp
      obtain ⟨r, hr⟩ := hp.2; set u := (p.1 + p.2) / 2; set v := (p.1 - p.2) / 2
      have hsub := hp.1.2; rw [show p.1 = u + v by omega, show p.2 = u - v by omega] at hsub
      have hb1 := int_abs_le_of_sq_le (N := N) (by nlinarith [sq_nonneg v])
      have hb2 := int_abs_le_of_sq_le (N := N) (by nlinarith [sq_nonneg u])
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hb2, Finset.mem_Icc.mpr hb1⟩, by linarith⟩
    · intro q _; dsimp only; exact Prod.ext (by omega) (by omega)
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨r, hr⟩ := hp.2; dsimp only; exact Prod.ext (by omega) (by omega)
  have hOdd : (S.filter fun p ↦ ¬ Even (p.1 - p.2)).card =
      (boxTri.filter fun p ↦ 2 * p.1 * (p.1 + 1) + 2 * p.2 * (p.2 + 1) + 1 = (N : ℤ)).card := by
    symm; refine Finset.card_nbij' (fun q ↦ (q.1 + q.2 + 1, q.1 - q.2))
      (fun p ↦ ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_coe, Finset.mem_filter, S] at hq ⊢
      have hsq : (q.1 + q.2 + 1) ^ 2 + (q.1 - q.2) ^ 2 = (N : ℤ) := by linarith
      have hb1 := int_abs_le_of_sq_le (N := N) (by nlinarith [sq_nonneg (q.1 - q.2)])
      have hb2 := int_abs_le_of_sq_le (N := N) (by nlinarith [sq_nonneg (q.1 + q.2 + 1)])
      refine ⟨⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hb2, Finset.mem_Icc.mpr hb1⟩, hsq⟩,
        fun ⟨r, hr⟩ ↦ by omega⟩
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, S] at hp
      rw [Int.not_even_iff_odd] at hp; obtain ⟨r, hr⟩ := hp.2
      set a := (p.1 + p.2 - 1) / 2; set b := (p.1 - p.2 - 1) / 2
      have hsub := hp.1.2; rw [show p.1 = a + b + 1 by omega, show p.2 = a - b by omega] at hsub
      have hsq : 2 * (a * (a + 1)) + 2 * (b * (b + 1)) + 1 = (N : ℤ) := by linarith
      have := int_mul_succ_nonneg a; have := int_mul_succ_nonneg b
      have hb1 := int_bounds_of_tri_le (N := N) (x := a) (by linarith)
      have hb2 := int_bounds_of_tri_le (N := N) (x := b) (by linarith)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr hb1, Finset.mem_Icc.mpr hb2⟩, by linarith⟩
    · intro q _; dsimp only; exact Prod.ext (by omega) (by omega)
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter] at hp
      rw [Int.not_even_iff_odd] at hp; obtain ⟨r, hr⟩ := hp.2
      dsimp only; exact Prod.ext (by omega) (by omega)
  rw [hL, hR1, hR2]; exact_mod_cast (by linarith : S.card = _ + _)

private def psiBox (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(2 * (N : ℤ) + 2) - 1) (2 * N + 2) ×ˢ
    Finset.Icc (-(2 * (N : ℤ) + 2) - 1) (2 * N + 2)

private lemma psi_three_cards (N : ℕ) :
    4 * coeff N (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) =
        (((psiBox N).filter fun p ↦ p.1 * (p.1 + 1) + 3 * p.2 * (p.2 + 1) = 2 * (N : ℤ)).card :
          ℤ) ∧
      2 * coeff N (expand 6 (NeZero.ne 6) (ramanujanPhi ℤ) *
          expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)) =
        (((psiBox N).filter fun p ↦ 4 * p.2 * (p.2 + 1) + 12 * p.1 ^ 2 = 2 * (N : ℤ)).card :
          ℤ) ∧
      2 * coeff N (X * (expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) *
          expand 12 (NeZero.ne 12) (ramanujanPsi ℤ))) =
        (((psiBox N).filter fun p ↦
          4 * p.1 ^ 2 + 12 * p.2 * (p.2 + 1) + 2 = 2 * (N : ℤ)).card : ℤ) := by
  set B : ℤ := 2 * N + 2
  have hPhiBox : ∀ (c : ℕ) (hc : c ≠ 0) (a : ℕ), (a : ℤ) ≤ B →
      coeff a (expand c hc (ramanujanPhi ℤ)) =
        (((Finset.Icc (-B - 1) B).filter fun k : ℤ ↦ (c : ℤ) * k ^ 2 = (a : ℤ)).card : ℤ) :=
    fun c hc a ha ↦ by
      rw [card_mul_sq_eq hc ha]; congr 1; apply congrArg Finset.card; ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast Nat.pos_of_ne_zero hc
      exact ⟨fun h ↦ ⟨⟨by omega, h.1.2⟩, h.2⟩, fun h ↦ ⟨⟨by nlinarith, h.1.2⟩, h.2⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · have hM := coeff_mul_eq_card
      (F := ramanujanPsi ℤ) (G := expand 3 (NeZero.ne 3) (ramanujanPsi ℤ))
      (S₁ := Finset.Icc (-B - 1) B) (S₂ := Finset.Icc (-B - 1) B)
      (w₁ := fun k ↦ k * (k + 1) / 2) (w₂ := fun k ↦ 3 * (k * (k + 1) / 2))
      (c₁ := 2) (c₂ := 2) (N := N)
      (fun _ _ ↦ int_tri_nonneg _) (fun _ _ ↦ mul_nonneg (by positivity) (int_tri_nonneg _))
      (fun a ha ↦ by
        rw [← expand_one_apply (ramanujanPsi ℤ)]
        simpa using card_mul_tri_eq (c := 1) one_ne_zero (by omega))
      (fun b hb ↦ card_mul_tri_eq (NeZero.ne 3) (by omega))
    rw [show (4 : ℤ) = 2 * 2 by norm_num, hM]; congr 1; apply congrArg Finset.card; ext ⟨m, n⟩
    simp only [Finset.mem_filter, psiBox]; refine and_congr_right fun _ ↦ ?_
    have h1 := int_two_mul_tri m; have h2 := int_two_mul_coeff_tri 3 n
    constructor <;> intro h <;> linarith
  · have hM := coeff_mul_eq_card
      (F := expand 6 (NeZero.ne 6) (ramanujanPhi ℤ))
      (G := expand 4 (NeZero.ne 4) (ramanujanPsi ℤ))
      (S₁ := Finset.Icc (-B - 1) B) (S₂ := Finset.Icc (-B - 1) B)
      (w₁ := fun k ↦ 6 * k ^ 2) (w₂ := fun k ↦ 4 * (k * (k + 1) / 2))
      (c₁ := 1) (c₂ := 2) (N := N)
      (fun _ _ ↦ by positivity) (fun _ _ ↦ mul_nonneg (by positivity) (int_tri_nonneg _))
      (fun a ha ↦ by rw [one_mul]; simpa using hPhiBox 6 (NeZero.ne 6) a (by omega))
      (fun b hb ↦ card_mul_tri_eq (NeZero.ne 4) (by omega))
    rw [show (2 : ℤ) = 1 * 2 by norm_num, hM]; congr 1; apply congrArg Finset.card; ext ⟨k, j⟩
    simp only [Finset.mem_filter, psiBox]; refine and_congr_right fun _ ↦ ?_
    have h2 := int_two_mul_coeff_tri 4 j; constructor <;> intro h <;> linarith
  · rcases N with _ | M
    · have hempty : (psiBox 0).filter (fun p ↦ 4 * p.1 ^ 2 + 12 * p.2 * (p.2 + 1) + 2 =
          2 * ((0 : ℕ) : ℤ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p _; simp only [Nat.cast_zero, mul_zero]
        have h2 := int_mul_succ_nonneg p.2; rw [mul_assoc 12 p.2]; nlinarith [sq_nonneg p.1]
      rw [hempty]; simp
    · rw [← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul]
      have hM := coeff_mul_eq_card
        (F := expand 2 (NeZero.ne 2) (ramanujanPhi ℤ))
        (G := expand 12 (NeZero.ne 12) (ramanujanPsi ℤ))
        (S₁ := Finset.Icc (-B - 1) B) (S₂ := Finset.Icc (-B - 1) B)
        (w₁ := fun k ↦ 2 * k ^ 2) (w₂ := fun k ↦ 12 * (k * (k + 1) / 2))
        (c₁ := 1) (c₂ := 2) (N := M)
        (fun _ _ ↦ by positivity) (fun _ _ ↦ mul_nonneg (by positivity) (int_tri_nonneg _))
        (fun a ha ↦ by rw [one_mul]; simpa using hPhiBox 2 (NeZero.ne 2) a (by omega))
        (fun b hb ↦ card_mul_tri_eq (NeZero.ne 12) (by omega))
      rw [show (2 : ℤ) = 1 * 2 by norm_num, hM]; congr 1; apply congrArg Finset.card; ext ⟨j, k⟩
      simp only [Finset.mem_filter, psiBox]; refine and_congr_right fun _ ↦ ?_
      have h2 := int_two_mul_coeff_tri 12 k; push_cast; constructor <;> intro h <;> linarith

private lemma ramanujanPsi_mul_expand_three_eq_int :
    ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ) =
      expand 6 (NeZero.ne 6) (ramanujanPhi ℤ) * expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) +
        X * expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) *
          expand 12 (NeZero.ne 12) (ramanujanPsi ℤ) := by
  ext N; rw [map_add, mul_assoc (X : ℤ⟦X⟧)]
  obtain ⟨hL, hR1, hR2⟩ := psi_three_cards N
  set box := psiBox N
  set S := box.filter fun p ↦ p.1 * (p.1 + 1) + 3 * p.2 * (p.2 + 1) = 2 * (N : ℤ)
  have hTriMem : ∀ x : ℤ, x * (x + 1) ≤ 2 * (N : ℤ) →
      x ∈ Finset.Icc (-(2 * (N : ℤ) + 2) - 1) (2 * N + 2) :=
    fun x hx ↦ Finset.mem_Icc.mpr (by have := int_bounds_of_tri_le (N := 2 * N) hx; omega)
  have hSqMem : ∀ x : ℤ, x ^ 2 ≤ 2 * (N : ℤ) →
      x ∈ Finset.Icc (-(2 * (N : ℤ) + 2) - 1) (2 * N + 2) :=
    fun x hx ↦ Finset.mem_Icc.mpr (by have := int_abs_le_of_sq_le (N := 2 * N) hx; omega)
  have hS_inv : (S.filter fun p ↦ ¬ Even (p.1 - p.2)).card =
      (S.filter fun p ↦ Even (p.1 - p.2)).card := by
    have hstep : ∀ p : ℤ × ℤ, p ∈ S → (p.1, -p.2 - 1) ∈ S := fun p hp ↦ by
      simp only [Finset.mem_filter, S, box, psiBox] at hp ⊢
      have := int_mul_succ_nonneg p.1; have := int_mul_succ_nonneg (-p.2 - 1)
      have heq : p.1 * (p.1 + 1) + 3 * (-p.2 - 1) * (-p.2 - 1 + 1) = 2 * (N : ℤ) := by
        linarith [hp.2, show (-p.2 - 1) * (-p.2 - 1 + 1) = p.2 * (p.2 + 1) by ring]
      have hle : (-p.2 - 1) * (-p.2 - 1 + 1) ≤ 2 * (N : ℤ) := by
        rw [mul_assoc 3] at heq; linarith
      exact ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp.1).1, hTriMem _ hle⟩, heq⟩
    refine Finset.card_nbij' (fun p ↦ (p.1, -p.2 - 1)) (fun p ↦ (p.1, -p.2 - 1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      rw [Int.not_even_iff_odd] at hp; obtain ⟨r, hr⟩ := hp.2
      exact ⟨hstep p hp.1, ⟨r + p.2 + 1, by linarith⟩⟩
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      obtain ⟨r, hr⟩ := hp.2; exact ⟨hstep p hp.1, fun ⟨s, hs⟩ ↦ by omega⟩
    · intro p _; dsimp only; exact Prod.ext rfl (by omega)
    · intro p _; dsimp only; exact Prod.ext rfl (by omega)
  set S_even := S.filter fun p ↦ Even (p.1 - p.2)
  have hS_total := Finset.card_filter_add_card_filter_not (s := S)
    (p := fun p : ℤ × ℤ ↦ Even (p.1 - p.2))
  have hS_even_split := Finset.card_filter_add_card_filter_not (s := S_even)
    (p := fun p : ℤ × ℤ ↦ (4 : ℤ) ∣ p.1 - p.2)
  have hA1 : (S_even.filter fun p ↦ (4 : ℤ) ∣ p.1 - p.2).card =
      (box.filter fun q ↦ 4 * q.2 * (q.2 + 1) + 12 * q.1 ^ 2 = 2 * (N : ℤ)).card := by
    symm; refine Finset.card_nbij' (fun q ↦ (q.2 + 3 * q.1, q.2 - q.1))
      (fun p ↦ ((p.1 - p.2) / 4, p.2 + (p.1 - p.2) / 4)) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_coe, Finset.mem_filter, S_even, S, box, psiBox] at hq ⊢
      have heq : (q.2 + 3 * q.1) * (q.2 + 3 * q.1 + 1) + 3 * (q.2 - q.1) * (q.2 - q.1 + 1) =
          2 * (N : ℤ) := by linarith [hq.2]
      have := int_mul_succ_nonneg (q.2 + 3 * q.1); have := int_mul_succ_nonneg (q.2 - q.1)
      have heq' : (q.2 + 3 * q.1) * (q.2 + 3 * q.1 + 1) + 3 * ((q.2 - q.1) * (q.2 - q.1 + 1)) =
          2 * (N : ℤ) := by rw [← mul_assoc 3]; exact heq
      exact ⟨⟨⟨Finset.mem_product.mpr ⟨hTriMem _ (by linarith), hTriMem _ (by linarith)⟩, heq⟩,
        ⟨2 * q.1, by ring⟩⟩, ⟨q.1, by ring⟩⟩
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, S_even, S, box, psiBox] at hp ⊢
      obtain ⟨k, hk⟩ := hp.2; set j := p.2 + k; have hk_eq : (p.1 - p.2) / 4 = k := by omega
      have hsub := hp.1.1.2; rw [show p.1 = j + 3 * k by omega, show p.2 = j - k by omega] at hsub
      have heq : 4 * j * (j + 1) + 12 * k ^ 2 = 2 * (N : ℤ) := by linarith
      have := int_mul_succ_nonneg j
      have hjle : j * (j + 1) ≤ 2 * (N : ℤ) := by
        rw [mul_assoc 4 j (j + 1)] at heq; nlinarith [sq_nonneg k]
      rw [hk_eq]
      exact ⟨Finset.mem_product.mpr ⟨hSqMem k (by nlinarith), hTriMem j hjle⟩,
        by simpa [j] using heq⟩
    · intro q _; dsimp only; exact Prod.ext (by omega) (by omega)
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, S_even] at hp
      obtain ⟨k, hk⟩ := hp.2; dsimp only; exact Prod.ext (by omega) (by omega)
  have hA2 : (S_even.filter fun p ↦ ¬ (4 : ℤ) ∣ p.1 - p.2).card =
      (box.filter fun q ↦ 4 * q.1 ^ 2 + 12 * q.2 * (q.2 + 1) + 2 = 2 * (N : ℤ)).card := by
    symm; refine Finset.card_nbij' (fun q ↦ (q.1 + 3 * q.2 + 1, q.1 - q.2 - 1))
      (fun p ↦ (p.2 + (p.1 - p.2 - 2) / 4 + 1, (p.1 - p.2 - 2) / 4)) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_coe, Finset.mem_filter, S_even, S, box, psiBox] at hq ⊢
      have heq : (q.1 + 3 * q.2 + 1) * (q.1 + 3 * q.2 + 1 + 1) +
          3 * (q.1 - q.2 - 1) * (q.1 - q.2 - 1 + 1) = 2 * (N : ℤ) := by linarith [hq.2]
      have := int_mul_succ_nonneg (q.1 + 3 * q.2 + 1); have := int_mul_succ_nonneg (q.1 - q.2 - 1)
      have heq' : (q.1 + 3 * q.2 + 1) * (q.1 + 3 * q.2 + 1 + 1) +
          3 * ((q.1 - q.2 - 1) * (q.1 - q.2 - 1 + 1)) = 2 * (N : ℤ) := by
        rw [← mul_assoc 3]; exact heq
      refine ⟨⟨⟨Finset.mem_product.mpr ⟨hTriMem _ (by linarith), hTriMem _ (by linarith)⟩, heq⟩,
        ⟨2 * q.2 + 1, by ring⟩⟩, fun ⟨r, hr⟩ ↦ by omega⟩
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, S_even, S, box, psiBox] at hp ⊢
      obtain ⟨t, ht⟩ := hp.1.2; have hnd := hp.2
      set k := (p.1 - p.2 - 2) / 4; have hk : p.1 - p.2 = 4 * k + 2 := by omega
      set j := p.2 + k + 1; have hsub := hp.1.1.2
      rw [show p.1 = j + 3 * k + 1 by omega, show p.2 = j - k - 1 by omega] at hsub
      have heq : 4 * j ^ 2 + 12 * k * (k + 1) + 2 = 2 * (N : ℤ) := by linarith
      have := int_mul_succ_nonneg k
      have hkle : k * (k + 1) ≤ 2 * (N : ℤ) := by
        rw [mul_assoc 12 k (k + 1)] at heq; nlinarith [sq_nonneg j]
      exact ⟨Finset.mem_product.mpr ⟨hSqMem j (by nlinarith), hTriMem k hkle⟩,
        by simpa [j, k] using heq⟩
    · intro q _; dsimp only; exact Prod.ext (by omega) (by omega)
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, S_even] at hp
      obtain ⟨t, ht⟩ := hp.1.2; have hnd := hp.2; dsimp only; exact Prod.ext (by omega) (by omega)
  have hS_eq : (S.card : ℤ) = 2 * ((S_even.filter fun p ↦ (4 : ℤ) ∣ p.1 - p.2).card : ℤ) +
      2 * ((S_even.filter fun p ↦ ¬ (4 : ℤ) ∣ p.1 - p.2).card : ℤ) := by
    have hnat : S.card = 2 * (S_even.filter fun p ↦ (4 : ℤ) ∣ p.1 - p.2).card +
        2 * (S_even.filter fun p ↦ ¬ (4 : ℤ) ∣ p.1 - p.2).card := by
      change S_even.card + (S.filter fun p ↦ ¬ Even (p.1 - p.2)).card = S.card at hS_total
      linarith [hS_total, hS_inv, hS_even_split]
    exact_mod_cast hnat
  rw [hA1, hA2, ← hR1, ← hR2, ← hL] at hS_eq; omega

/-- $2$-dissection of $\varphi(X)^2$:
$\varphi(X)^2 = \varphi(X^2)^2 + 4 X \psi(X^4)^2$ over any commutative ring `R`. -/
theorem ramanujanPhi_sq_eq_expand_two_add {R : Type*} [CommRing R] :
    ramanujanPhi R ^ 2 =
      expand 2 (NeZero.ne 2) (ramanujanPhi R) ^ 2 +
        (4 : ℕ) • (X * expand 4 (NeZero.ne 4) (ramanujanPsi R) ^ 2) := by
  have h := congrArg (map (Int.castRingHom R)) ramanujanPhi_sq_eq_expand_two_add_int
  rw [map_add, map_pow, map_pow, map_nsmul, map_mul, map_pow, map_X, map_expand, map_expand,
    map_ramanujanPhi, map_ramanujanPsi] at h
  exact h

/-- $2$-dissection of $\psi(X) \psi(X^3)$:
$\psi(X) \psi(X^3) = \varphi(X^6) \psi(X^4) + X \varphi(X^2) \psi(X^{12})$
over any commutative ring `R`. -/
theorem ramanujanPsi_mul_expand_three_eq {R : Type*} [CommRing R] :
    ramanujanPsi R * expand 3 (NeZero.ne 3) (ramanujanPsi R) =
      expand 6 (NeZero.ne 6) (ramanujanPhi R) * expand 4 (NeZero.ne 4) (ramanujanPsi R) +
        X * expand 2 (NeZero.ne 2) (ramanujanPhi R) *
          expand 12 (NeZero.ne 12) (ramanujanPsi R) := by
  have h := congrArg (map (Int.castRingHom R)) ramanujanPsi_mul_expand_three_eq_int
  rw [map_mul, map_add, map_mul, map_mul, map_mul, map_X, map_expand, map_expand, map_expand,
    map_expand, map_expand, map_ramanujanPhi, map_ramanujanPsi] at h
  exact h

/-- Rescaled $2$-dissection of $\psi(-X) \psi(-X^3)$:
$\psi(-X) \psi(-X^3) = \varphi(X^6) \psi(X^4) - X \varphi(X^2) \psi(X^{12})$
over any commutative ring `R`. -/
theorem rescale_neg_one_ramanujanPsi_mul_expand_three_eq {R : Type*} [CommRing R] :
    rescale (-1) (ramanujanPsi R) * expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPsi R)) =
      expand 6 (NeZero.ne 6) (ramanujanPhi R) * expand 4 (NeZero.ne 4) (ramanujanPsi R) -
        X * expand 2 (NeZero.ne 2) (ramanujanPhi R) *
          expand 12 (NeZero.ne 12) (ramanujanPsi R) := by
  have h := congrArg (rescale (-1)) (ramanujanPsi_mul_expand_three_eq (R := R))
  simp only [map_mul, map_add, rescale_neg_one_X,
    rescale_expand 3 (NeZero.ne 3) (-1) (ramanujanPsi R),
    rescale_expand 6 (NeZero.ne 6) (-1) (ramanujanPhi R),
    rescale_expand 4 (NeZero.ne 4) (-1) (ramanujanPsi R),
    rescale_expand 2 (NeZero.ne 2) (-1) (ramanujanPhi R),
    rescale_expand 12 (NeZero.ne 12) (-1) (ramanujanPsi R),
    show (-1 : R) ^ 3 = -1 by norm_num, show (-1 : R) ^ 6 = 1 by norm_num,
    show (-1 : R) ^ 4 = 1 by norm_num, show (-1 : R) ^ 2 = 1 by norm_num,
    show (-1 : R) ^ 12 = 1 by norm_num, rescale_one, RingHom.id_apply, neg_mul,
    ← sub_eq_add_neg] at h
  exact h

end ThetaTwoDissections

/-! ### Part 4: Euler-Product $2$-Dissections -/

section EulerTwoDissections
variable {R : Type*} [CommRing R]

private lemma isUnit_expand_pow {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    IsUnit (expand m hm (pentagonalSeries R) ^ k) :=
  (isUnit_expand_pentagonalSeries R hm).pow k

private lemma expand_expand_comm {m n k : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0)
    (h : m * n = k) (f : R⟦X⟧) :
    expand m hm (expand n hn f) = expand k hk f := by
  subst h; exact (expand_mul m hm n hn f).symm

private lemma phi_mul_pent_expand {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (h2 : 2 * m = k)
    {l : ℕ} (hl : l ≠ 0) (h4 : 4 * m = l) :
    expand m hm (ramanujanPhi R) * expand m hm (pentagonalSeries R) ^ 2 *
        expand l hl (pentagonalSeries R) ^ 2 =
      expand k hk (pentagonalSeries R) ^ 5 := by
  have h := congrArg (expand m hm)
    (ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R))
  rw [map_mul, map_mul, map_pow, map_pow, map_pow,
    expand_expand_comm hm (NeZero.ne 4) hl (by omega),
    expand_expand_comm hm (NeZero.ne 2) hk (by omega)] at h
  exact h

private lemma pent_mul_psi_expand {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (h2 : 2 * m = k) :
    expand m hm (pentagonalSeries R) * expand m hm (ramanujanPsi R) =
      expand k hk (pentagonalSeries R) ^ 2 := by
  have h := congrArg (expand m hm) (pentagonalSeries_mul_ramanujanPsi (R := R))
  rw [map_mul, map_pow, expand_expand_comm hm (NeZero.ne 2) hk (by omega)] at h
  exact h

private lemma eq_sub_ringInverse_of_mul {a d₁ d₂ n₁ n₂ : R⟦X⟧}
    (hd₁ : IsUnit d₁) (hd₂ : IsUnit d₂) (h : d₁ * d₂ * a = n₁ * d₂ - n₂ * d₁) :
    a = n₁ * Ring.inverse d₁ - n₂ * Ring.inverse d₂ := by
  refine (hd₁.mul hd₂).mul_left_cancel ?_
  rw [h, mul_sub, show d₁ * d₂ * (n₁ * Ring.inverse d₁) = n₁ * d₂ * (d₁ * Ring.inverse d₁) by ring,
    show d₁ * d₂ * (n₂ * Ring.inverse d₂) = n₂ * d₁ * (d₂ * Ring.inverse d₂) by ring,
    Ring.mul_inverse_cancel _ hd₁, Ring.mul_inverse_cancel _ hd₂, mul_one, mul_one]

private lemma ringInverse_eq_add_of_mul {u d₁ d₂ n₁ n₂ : R⟦X⟧}
    (hu : IsUnit u) (hd₁ : IsUnit d₁) (hd₂ : IsUnit d₂)
    (h : d₁ * d₂ = u * (n₁ * d₂ + n₂ * d₁)) :
    Ring.inverse u = n₁ * Ring.inverse d₁ + n₂ * Ring.inverse d₂ := by
  refine ((hu.mul hd₁).mul hd₂).mul_left_cancel ?_
  rw [show u * d₁ * d₂ * Ring.inverse u = d₁ * d₂ * (u * Ring.inverse u) by ring,
    Ring.mul_inverse_cancel _ hu, mul_one, h, mul_add, mul_add,
    show u * d₁ * d₂ * (n₁ * Ring.inverse d₁) = u * (n₁ * d₂) * (d₁ * Ring.inverse d₁) by ring,
    show u * d₁ * d₂ * (n₂ * Ring.inverse d₂) = u * (n₂ * d₁) * (d₂ * Ring.inverse d₂) by ring,
    Ring.mul_inverse_cancel _ hd₁, Ring.mul_inverse_cancel _ hd₂, mul_one, mul_one]

/-- $2$-dissection of $E(X)^{-4}$ over any commutative ring `R`. -/
theorem inv_pentagonalSeries_pow_four_two_dissection :
    Ring.inverse (pentagonalSeries R ^ 4) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 14 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 14 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4) +
        (4 : ℕ) • (X * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 10))) := by
  set f1 := pentagonalSeries R; set f2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set f4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  set f8 := expand 8 (NeZero.ne 8) (pentagonalSeries R)
  have hphi2 : expand 2 (NeZero.ne 2) (ramanujanPhi R) * f2 ^ 2 * f8 ^ 2 = f4 ^ 5 :=
    phi_mul_pent_expand (NeZero.ne 2) (NeZero.ne 4) rfl (NeZero.ne 8) rfl
  have hpsi4 : f4 * expand 4 (NeZero.ne 4) (ramanujanPsi R) = f8 ^ 2 :=
    pent_mul_psi_expand (NeZero.ne 4) (NeZero.ne 8) rfl
  have hpoly : f2 ^ 14 * f8 ^ 4 =
      f1 ^ 4 * (f4 ^ 14 + (4 : ℕ) • (X * f4 ^ 2 * f2 ^ 4 * f8 ^ 8)) := by
    have hdis := congrArg (· * (f1 ^ 4 * f4 ^ 4 * f2 ^ 4 * f8 ^ 4))
      (ramanujanPhi_sq_eq_expand_two_add (R := R))
    calc f2 ^ 14 * f8 ^ 4
        = (ramanujanPhi R * f1 ^ 2 * f4 ^ 2) ^ 2 * (f2 ^ 4 * f8 ^ 4) := by
            rw [ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq]; ring
      _ = ramanujanPhi R ^ 2 * (f1 ^ 4 * f4 ^ 4 * f2 ^ 4 * f8 ^ 4) := by ring
      _ = (expand 2 (NeZero.ne 2) (ramanujanPhi R) ^ 2 +
            (4 : ℕ) • (X * expand 4 (NeZero.ne 4) (ramanujanPsi R) ^ 2)) *
            (f1 ^ 4 * f4 ^ 4 * f2 ^ 4 * f8 ^ 4) := by rw [← hdis]
      _ = (expand 2 (NeZero.ne 2) (ramanujanPhi R) * f2 ^ 2 * f8 ^ 2) ^ 2 * (f1 ^ 4 * f4 ^ 4) +
            (4 : ℕ) • (X * (f4 * expand 4 (NeZero.ne 4) (ramanujanPsi R)) ^ 2 *
              (f1 ^ 4 * f4 ^ 2 * f2 ^ 4 * f8 ^ 4)) := by rw [add_mul, smul_mul_assoc]; ring
      _ = f1 ^ 4 * (f4 ^ 14 + (4 : ℕ) • (X * f4 ^ 2 * f2 ^ 4 * f8 ^ 8)) := by
            rw [hphi2, hpsi4, mul_add, mul_smul_comm]; ring
  rw [show (4 : ℕ) • (X * (f4 ^ 2 * f8 ^ 4 * Ring.inverse (f2 ^ 10))) =
    ((4 : ℕ) • (X * (f4 ^ 2 * f8 ^ 4))) * Ring.inverse (f2 ^ 10) by
    rw [← mul_assoc X, smul_mul_assoc]]
  refine ringInverse_eq_add_of_mul ((isUnit_pentagonalSeries R).pow 4)
    ((isUnit_expand_pow (NeZero.ne 2) 14).mul (isUnit_expand_pow (NeZero.ne 8) 4))
    (isUnit_expand_pow (NeZero.ne 2) 10) ?_
  calc (f2 ^ 14 * f8 ^ 4) * f2 ^ 10
      = f1 ^ 4 * (f4 ^ 14 + (4 : ℕ) • (X * f4 ^ 2 * f2 ^ 4 * f8 ^ 8)) * f2 ^ 10 := by rw [← hpoly]
    _ = f1 ^ 4 * (f4 ^ 14 * f2 ^ 10 + (4 : ℕ) • (X * (f4 ^ 2 * f8 ^ 4)) * (f2 ^ 14 * f8 ^ 4)) :=
        by simp only [nsmul_eq_mul]; ring

private lemma inv_pentagonalSeries_pow_four_eq_expand_two :
    Ring.inverse (pentagonalSeries R ^ 4) =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 14 *
        Ring.inverse (pentagonalSeries R ^ 14 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4)) +
      X * expand 2 (NeZero.ne 2) ((4 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
        Ring.inverse (pentagonalSeries R ^ 10))) := by
  have hd : IsUnit (pentagonalSeries R ^ 14 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4) :=
    ((isUnit_pentagonalSeries R).pow 14).mul (isUnit_expand_pow (NeZero.ne 4) 4)
  rw [inv_pentagonalSeries_pow_four_two_dissection]
  simp only [map_mul, map_pow, map_nsmul, expand_ringInverse_of_isUnit (NeZero.ne 2) hd,
    expand_ringInverse_of_isUnit (NeZero.ne 2) ((isUnit_pentagonalSeries R).pow 10),
    expand_expand_comm (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
    expand_expand_comm (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl, mul_smul_comm]

/-- Even $2$-dissection component of $E(X)^{-4}$. -/
theorem dissect_two_zero_inv_pentagonalSeries_pow_four :
    dissect 2 0 (Ring.inverse (pentagonalSeries R ^ 4)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 14 *
        Ring.inverse (pentagonalSeries R ^ 14 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4) :=
  dissect_two_zero_of_eq inv_pentagonalSeries_pow_four_eq_expand_two

/-- Odd $2$-dissection component of $E(X)^{-4}$. -/
theorem dissect_two_one_inv_pentagonalSeries_pow_four :
    dissect 2 1 (Ring.inverse (pentagonalSeries R ^ 4)) =
      (4 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
        Ring.inverse (pentagonalSeries R ^ 10)) :=
  dissect_two_one_of_eq inv_pentagonalSeries_pow_four_eq_expand_two

/-- $2$-dissection of $E(X)^2$ over any commutative ring `R`. -/
theorem pentagonalSeries_sq_two_dissection :
    pentagonalSeries R ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2) -
        (2 : ℕ) • (X * (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R)))) := by
  set f1 := pentagonalSeries R; set f2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set f4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  set f8 := expand 8 (NeZero.ne 8) (pentagonalSeries R)
  set f16 := expand 16 (NeZero.ne 16) (pentagonalSeries R)
  have hphi4 : expand 4 (NeZero.ne 4) (ramanujanPhi R) * f4 ^ 2 * f16 ^ 2 = f8 ^ 5 :=
    phi_mul_pent_expand (NeZero.ne 4) (NeZero.ne 8) rfl (NeZero.ne 16) rfl
  have hpsi8 : f8 * expand 8 (NeZero.ne 8) (ramanujanPsi R) = f16 ^ 2 :=
    pent_mul_psi_expand (NeZero.ne 8) (NeZero.ne 16) rfl
  rw [show (2 : ℕ) • (X * (f2 * f16 ^ 2 * Ring.inverse f8)) =
    ((2 : ℕ) • (X * (f2 * f16 ^ 2))) * Ring.inverse f8 by rw [← mul_assoc X, smul_mul_assoc]]
  refine eq_sub_ringInverse_of_mul ((isUnit_expand_pow (NeZero.ne 4) 2).mul
    (isUnit_expand_pow (NeZero.ne 16) 2)) (isUnit_expand_pentagonalSeries R (NeZero.ne 8)) ?_
  have h1 := congrArg (· * f2) (rescale_neg_one_ramanujanPhi_eq_expand_four_sub (R := R))
  rw [rescale_neg_one_ramanujanPhi_mul] at h1
  have h2 := congrArg (· * (f4 ^ 2 * f16 ^ 2 * f8)) h1
  calc (f4 ^ 2 * f16 ^ 2) * f8 * f1 ^ 2
      = f1 ^ 2 * (f4 ^ 2 * f16 ^ 2 * f8) := by ring
    _ = (expand 4 (NeZero.ne 4) (ramanujanPhi R) -
          (2 : ℕ) • (X * expand 8 (NeZero.ne 8) (ramanujanPsi R))) * f2 *
          (f4 ^ 2 * f16 ^ 2 * f8) := by rw [← h2]
    _ = f2 * f8 * (expand 4 (NeZero.ne 4) (ramanujanPhi R) * f4 ^ 2 * f16 ^ 2) -
          (2 : ℕ) • (X * f2 * f4 ^ 2 * f16 ^ 2 *
            (f8 * expand 8 (NeZero.ne 8) (ramanujanPsi R))) := by
          rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc]; ring
    _ = (f2 * f8 ^ 5) * f8 - (2 : ℕ) • (X * (f2 * f16 ^ 2)) * (f4 ^ 2 * f16 ^ 2) := by
          rw [hphi4, hpsi8, smul_mul_assoc]; ring

private lemma pentagonalSeries_sq_eq_expand_two :
    pentagonalSeries R ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2)) +
      X * expand 2 (NeZero.ne 2) (-((2 : ℕ) • (pentagonalSeries R *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R))))) := by
  have hd1 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2) :=
    (isUnit_expand_pow (NeZero.ne 2) 2).mul (isUnit_expand_pow (NeZero.ne 8) 2)
  rw [pentagonalSeries_sq_two_dissection, sub_eq_add_neg]
  simp only [map_mul, map_pow, map_neg, map_nsmul, expand_ringInverse_of_isUnit (NeZero.ne 2) hd1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) (isUnit_expand_pentagonalSeries R (NeZero.ne 4)),
    expand_expand_comm (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
    expand_expand_comm (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl,
    expand_expand_comm (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl, mul_neg, mul_smul_comm]

/-- Even $2$-dissection component of $E(X)^2$. -/
theorem dissect_two_zero_pentagonalSeries_sq :
    dissect 2 0 (pentagonalSeries R ^ 2) =
      pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2) :=
  dissect_two_zero_of_eq pentagonalSeries_sq_eq_expand_two

/-- Odd $2$-dissection component of $E(X)^2$. -/
theorem dissect_two_one_pentagonalSeries_sq :
    dissect 2 1 (pentagonalSeries R ^ 2) =
      -((2 : ℕ) • (pentagonalSeries R * expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)))) :=
  dissect_two_one_of_eq pentagonalSeries_sq_eq_expand_two

/-- $2$-dissection of $E(X) E(X^3)$ over any commutative ring `R`. -/
theorem pentagonalSeries_mul_expand_three_two_dissection :
    pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2) -
        X * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2)) := by
  set f1 := pentagonalSeries R; set f2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set f3 := expand 3 (NeZero.ne 3) (pentagonalSeries R)
  set f4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  set f6 := expand 6 (NeZero.ne 6) (pentagonalSeries R)
  set f8 := expand 8 (NeZero.ne 8) (pentagonalSeries R)
  set f12 := expand 12 (NeZero.ne 12) (pentagonalSeries R)
  set f24 := expand 24 (NeZero.ne 24) (pentagonalSeries R)
  have hpsi_neg3 : expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPsi R)) * f6 = f3 * f12 := by
    have h := congrArg (expand 3 (NeZero.ne 3)) (rescale_neg_one_ramanujanPsi_mul (R := R))
    rw [map_mul, map_mul, expand_expand_comm (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
      expand_expand_comm (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl] at h
    exact h
  have hphi6 : expand 6 (NeZero.ne 6) (ramanujanPhi R) * f6 ^ 2 * f24 ^ 2 = f12 ^ 5 :=
    phi_mul_pent_expand (NeZero.ne 6) (NeZero.ne 12) rfl (NeZero.ne 24) rfl
  have hpsi4 : f4 * expand 4 (NeZero.ne 4) (ramanujanPsi R) = f8 ^ 2 :=
    pent_mul_psi_expand (NeZero.ne 4) (NeZero.ne 8) rfl
  have hphi2 : expand 2 (NeZero.ne 2) (ramanujanPhi R) * f2 ^ 2 * f8 ^ 2 = f4 ^ 5 :=
    phi_mul_pent_expand (NeZero.ne 2) (NeZero.ne 4) rfl (NeZero.ne 8) rfl
  have hpsi12 : f12 * expand 12 (NeZero.ne 12) (ramanujanPsi R) = f24 ^ 2 :=
    pent_mul_psi_expand (NeZero.ne 12) (NeZero.ne 24) rfl
  rw [← mul_assoc (X : R⟦X⟧)]
  refine eq_sub_ringInverse_of_mul
    (((isUnit_expand_pow (NeZero.ne 4) 2).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 6))).mul
      (isUnit_expand_pow (NeZero.ne 24) 2))
    (((isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul (isUnit_expand_pow (NeZero.ne 8) 2)).mul
      (isUnit_expand_pow (NeZero.ne 12) 2)) ?_
  have hdis := congrArg (· * (f2 ^ 2 * f4 * f6 ^ 2 * f8 ^ 2 * f12 * f24 ^ 2))
    (rescale_neg_one_ramanujanPsi_mul_expand_three_eq (R := R))
  calc (f4 ^ 2 * f6 * f24 ^ 2) * (f2 * f8 ^ 2 * f12 ^ 2) * (f1 * f3)
      = (f1 * f4) * (f3 * f12) * (f4 * f6 * f24 ^ 2 * f2 * f8 ^ 2 * f12) := by ring
    _ = (rescale (-1) (ramanujanPsi R) * f2) *
          (expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPsi R)) * f6) *
          (f4 * f6 * f24 ^ 2 * f2 * f8 ^ 2 * f12) := by
          rw [rescale_neg_one_ramanujanPsi_mul, hpsi_neg3]
    _ = (rescale (-1) (ramanujanPsi R) *
          expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPsi R))) *
          (f2 ^ 2 * f4 * f6 ^ 2 * f8 ^ 2 * f12 * f24 ^ 2) := by ring
    _ = (expand 6 (NeZero.ne 6) (ramanujanPhi R) * expand 4 (NeZero.ne 4) (ramanujanPsi R) -
          X * expand 2 (NeZero.ne 2) (ramanujanPhi R) *
            expand 12 (NeZero.ne 12) (ramanujanPsi R)) *
          (f2 ^ 2 * f4 * f6 ^ 2 * f8 ^ 2 * f12 * f24 ^ 2) := by rw [← hdis]
    _ = (expand 6 (NeZero.ne 6) (ramanujanPhi R) * f6 ^ 2 * f24 ^ 2) *
          (f4 * expand 4 (NeZero.ne 4) (ramanujanPsi R)) * (f2 ^ 2 * f8 ^ 2 * f12) -
          X * (expand 2 (NeZero.ne 2) (ramanujanPhi R) * f2 ^ 2 * f8 ^ 2) *
            (f12 * expand 12 (NeZero.ne 12) (ramanujanPsi R)) * (f4 * f6 ^ 2 * f24 ^ 2) := by
          rw [sub_mul]; ring
    _ = (f2 * f8 ^ 2 * f12 ^ 4) * (f2 * f8 ^ 2 * f12 ^ 2) -
          (X * (f4 ^ 4 * f6 * f24 ^ 2)) * (f4 ^ 2 * f6 * f24 ^ 2) := by
          rw [hphi6, hpsi4, hphi2, hpsi12]; ring

private lemma pentagonalSeries_mul_expand_three_eq_expand_two :
    pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2)) +
      X * expand 2 (NeZero.ne 2) (-(expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2))) := by
  have hd1 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) *
      expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) :=
    ((isUnit_expand_pow (NeZero.ne 2) 2).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 3))).mul
      (isUnit_expand_pow (NeZero.ne 12) 2)
  have hd2 : IsUnit (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2) :=
    ((isUnit_pentagonalSeries R).mul (isUnit_expand_pow (NeZero.ne 4) 2)).mul
      (isUnit_expand_pow (NeZero.ne 6) 2)
  rw [pentagonalSeries_mul_expand_three_two_dissection, sub_eq_add_neg]
  simp only [map_mul, map_pow, map_neg, expand_ringInverse_of_isUnit (NeZero.ne 2) hd1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) hd2,
    expand_expand_comm (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
    expand_expand_comm (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
    expand_expand_comm (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl,
    expand_expand_comm (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl,
    expand_expand_comm (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl, mul_neg]

/-- Even $2$-dissection component of $E(X) E(X^3)$. -/
theorem dissect_two_zero_pentagonalSeries_mul_expand_three :
    dissect 2 0 (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) =
      pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) :=
  dissect_two_zero_of_eq pentagonalSeries_mul_expand_three_eq_expand_two

/-- Odd $2$-dissection component of $E(X) E(X^3)$. -/
theorem dissect_two_one_pentagonalSeries_mul_expand_three :
    dissect 2 1 (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) =
      -(expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2)) :=
  dissect_two_one_of_eq pentagonalSeries_mul_expand_three_eq_expand_two

/-- $2$-dissection of $(E(X) E(X^3))^{-1}$ over any commutative ring `R`. -/
theorem inv_pentagonalSeries_mul_expand_three_two_dissection :
    Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 5 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
            expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2) +
        X * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
          expand 24 (NeZero.ne 24) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R))) := by
  set f1 := pentagonalSeries R; set f2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set f3 := expand 3 (NeZero.ne 3) (pentagonalSeries R)
  set f4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  set f6 := expand 6 (NeZero.ne 6) (pentagonalSeries R)
  set f8 := expand 8 (NeZero.ne 8) (pentagonalSeries R)
  set f12 := expand 12 (NeZero.ne 12) (pentagonalSeries R)
  set f24 := expand 24 (NeZero.ne 24) (pentagonalSeries R)
  have hpsi3 : f3 * expand 3 (NeZero.ne 3) (ramanujanPsi R) = f6 ^ 2 :=
    pent_mul_psi_expand (NeZero.ne 3) (NeZero.ne 6) rfl
  have hphi6 : expand 6 (NeZero.ne 6) (ramanujanPhi R) * f6 ^ 2 * f24 ^ 2 = f12 ^ 5 :=
    phi_mul_pent_expand (NeZero.ne 6) (NeZero.ne 12) rfl (NeZero.ne 24) rfl
  have hpsi4 : f4 * expand 4 (NeZero.ne 4) (ramanujanPsi R) = f8 ^ 2 :=
    pent_mul_psi_expand (NeZero.ne 4) (NeZero.ne 8) rfl
  have hphi2 : expand 2 (NeZero.ne 2) (ramanujanPhi R) * f2 ^ 2 * f8 ^ 2 = f4 ^ 5 :=
    phi_mul_pent_expand (NeZero.ne 2) (NeZero.ne 4) rfl (NeZero.ne 8) rfl
  have hpsi12 : f12 * expand 12 (NeZero.ne 12) (ramanujanPsi R) = f24 ^ 2 :=
    pent_mul_psi_expand (NeZero.ne 12) (NeZero.ne 24) rfl
  rw [← mul_assoc (X : R⟦X⟧)]
  refine ringInverse_eq_add_of_mul
    ((isUnit_pentagonalSeries R).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 3)))
    ((((isUnit_expand_pow (NeZero.ne 2) 2).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 4))).mul
      (isUnit_expand_pow (NeZero.ne 6) 4)).mul (isUnit_expand_pow (NeZero.ne 24) 2))
    ((((isUnit_expand_pow (NeZero.ne 2) 4).mul (isUnit_expand_pow (NeZero.ne 6) 2)).mul
      (isUnit_expand_pow (NeZero.ne 8) 2)).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 12))) ?_
  have hdis := congrArg (· * (f1 * f3 * f2 ^ 4 * f4 * f6 ^ 4 * f8 ^ 2 * f12 * f24 ^ 2))
    (ramanujanPsi_mul_expand_three_eq (R := R))
  calc (f2 ^ 2 * f4 * f6 ^ 4 * f24 ^ 2) * (f2 ^ 4 * f6 ^ 2 * f8 ^ 2 * f12)
      = (f1 * ramanujanPsi R) * (f3 * expand 3 (NeZero.ne 3) (ramanujanPsi R)) *
          (f2 ^ 4 * f4 * f6 ^ 4 * f8 ^ 2 * f12 * f24 ^ 2) := by
          rw [pentagonalSeries_mul_ramanujanPsi, hpsi3]; ring
    _ = (ramanujanPsi R * expand 3 (NeZero.ne 3) (ramanujanPsi R)) *
          (f1 * f3 * f2 ^ 4 * f4 * f6 ^ 4 * f8 ^ 2 * f12 * f24 ^ 2) := by ring
    _ = (expand 6 (NeZero.ne 6) (ramanujanPhi R) * expand 4 (NeZero.ne 4) (ramanujanPsi R) +
          X * expand 2 (NeZero.ne 2) (ramanujanPhi R) *
            expand 12 (NeZero.ne 12) (ramanujanPsi R)) *
          (f1 * f3 * f2 ^ 4 * f4 * f6 ^ 4 * f8 ^ 2 * f12 * f24 ^ 2) := by rw [← hdis]
    _ = (f1 * f3) * ((expand 6 (NeZero.ne 6) (ramanujanPhi R) * f6 ^ 2 * f24 ^ 2) *
          (f4 * expand 4 (NeZero.ne 4) (ramanujanPsi R)) * (f2 ^ 4 * f6 ^ 2 * f8 ^ 2 * f12) +
          X * (expand 2 (NeZero.ne 2) (ramanujanPhi R) * f2 ^ 2 * f8 ^ 2) *
            (f12 * expand 12 (NeZero.ne 12) (ramanujanPsi R)) *
            (f2 ^ 2 * f4 * f6 ^ 4 * f24 ^ 2)) := by rw [add_mul]; ring
    _ = (f1 * f3) * ((f8 ^ 2 * f12 ^ 5) * (f2 ^ 4 * f6 ^ 2 * f8 ^ 2 * f12) +
          (X * (f4 ^ 5 * f24 ^ 2)) * (f2 ^ 2 * f4 * f6 ^ 4 * f24 ^ 2)) := by
          rw [hphi6, hpsi4, hphi2, hpsi12]; ring

private lemma inv_pentagonalSeries_mul_expand_three_eq_expand_two :
    Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) =
      expand 2 (NeZero.ne 2) (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 5 *
        Ring.inverse (pentagonalSeries R ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2)) +
      X * expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R ^ 4 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R))) := by
  have hd1 : IsUnit (pentagonalSeries R ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
      expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) :=
    ((((isUnit_pentagonalSeries R).pow 2).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 2))).mul
      (isUnit_expand_pow (NeZero.ne 3) 4)).mul (isUnit_expand_pow (NeZero.ne 12) 2)
  have hd2 : IsUnit (pentagonalSeries R ^ 4 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
      expand 6 (NeZero.ne 6) (pentagonalSeries R)) :=
    ((((isUnit_pentagonalSeries R).pow 4).mul (isUnit_expand_pow (NeZero.ne 3) 2)).mul
      (isUnit_expand_pow (NeZero.ne 4) 2)).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 6))
  rw [inv_pentagonalSeries_mul_expand_three_two_dissection]
  simp only [map_mul, map_pow, expand_ringInverse_of_isUnit (NeZero.ne 2) hd1,
    expand_ringInverse_of_isUnit (NeZero.ne 2) hd2,
    expand_expand_comm (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
    expand_expand_comm (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
    expand_expand_comm (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl,
    expand_expand_comm (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl,
    expand_expand_comm (NeZero.ne 2) (NeZero.ne 12) (NeZero.ne 24) rfl]

/-- Even $2$-dissection component of $(E(X) E(X^3))^{-1}$. -/
theorem dissect_two_zero_inv_pentagonalSeries_mul_expand_three :
    dissect 2 0 (Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R))) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 5 *
        Ring.inverse (pentagonalSeries R ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2) :=
  dissect_two_zero_of_eq inv_pentagonalSeries_mul_expand_three_eq_expand_two

/-- Odd $2$-dissection component of $(E(X) E(X^3))^{-1}$. -/
theorem dissect_two_one_inv_pentagonalSeries_mul_expand_three :
    dissect 2 1 (Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R))) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R ^ 4 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R)) :=
  dissect_two_one_of_eq inv_pentagonalSeries_mul_expand_three_eq_expand_two

end EulerTwoDissections

/-! ### Part 5: Prime-Power Frobenius Congruences -/

section PrimePowerCongruences

/-- Prime-power lifting lemma in any commutative ring `A`: if `p` is prime and `(p : A) ∣ a - b`,
then `(p ^ j : A) ∣ a ^ p ^ (j - 1) - b ^ p ^ (j - 1)` for all `j ≥ 1`. -/
theorem pow_prime_pow_sub_dvd_of_dvd {A : Type*} [CommRing A] {p j : ℕ} (hp : p.Prime)
    (hj : 1 ≤ j) {a b : A} (h : (p : A) ∣ a - b) :
    (p ^ j : A) ∣ a ^ p ^ (j - 1) - b ^ p ^ (j - 1) := by
  induction j, hj using Nat.le_induction with
  | base => simpa using h
  | succ k hk ih =>
    set x : A := a ^ p ^ (k - 1) - b ^ p ^ (k - 1); set y : A := b ^ p ^ (k - 1)
    obtain ⟨c, hc⟩ := ih
    have h1 : (p ^ (k + 1) : A) ∣ x ^ p := by
      have hkp : k + 1 ≤ k * p := by nlinarith [hp.two_le]
      rw [hc, mul_pow, ← pow_mul]; exact dvd_mul_of_dvd_left (pow_dvd_pow (p : A) hkp) _
    have h2 : (p ^ (k + 1) : A) ∣ (p : A) * x := by
      rw [hc, ← mul_assoc, ← pow_succ']; exact dvd_mul_right _ _
    have hd := hp.dvd_add_pow_sub_pow_of_dvd x y h1 h2
    rw [show x + y = a ^ p ^ (k - 1) by simp [x, y], ← pow_mul, ← pow_mul,
      ← pow_succ, Nat.sub_add_cancel hk] at hd
    rw [Nat.add_sub_cancel]; exact hd

/-- Frobenius identity `pentagonalSeries (ZMod p) ^ p = expand p _ (pentagonalSeries (ZMod p))` for
every prime `p`. -/
theorem pentagonalSeries_pow_prime_zmod {p : ℕ} (hp : p.Prime) :
    pentagonalSeries (ZMod p) ^ p = expand p hp.ne_zero (pentagonalSeries (ZMod p)) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  rw [← map_frobenius_expand p hp.ne_zero (f := pentagonalSeries (ZMod p)),
    ZMod.frobenius_zmod, map_id]
  rfl

/-- Prime-power Frobenius congruence in `(ZMod (p ^ j))⟦X⟧` for any prime `p`, `j ≥ 1`,
`m ≠ 0`, and `k : ℕ`:
`expand m _ (pentagonalSeries (ZMod (p ^ j))) ^ (p ^ j * k) =
  expand (p * m) _ (pentagonalSeries (ZMod (p ^ j))) ^ (p ^ (j - 1) * k)`. -/
theorem expand_pentagonalSeries_pow_prime_pow_zmod {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 1 ≤ j)
    {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    expand m hm (pentagonalSeries (ZMod (p ^ j))) ^ (p ^ j * k) =
      expand (p * m) (mul_ne_zero hp.ne_zero hm) (pentagonalSeries (ZMod (p ^ j))) ^
        (p ^ (j - 1) * k) := by
  have hj0 : j ≠ 0 := by omega
  have hneInst : NeZero (p ^ j) := ⟨pow_ne_zero j hp.ne_zero⟩
  set f := pentagonalSeries (ZMod (p ^ j)); set g := expand m hm f
  set φ : ZMod (p ^ j) →+* ZMod p := ZMod.castHom (dvd_pow_self p hj0) (ZMod p)
  have hcomm : expand p hp.ne_zero g = expand (p * m) (mul_ne_zero hp.ne_zero hm) f :=
    expand_expand_comm hp.ne_zero hm (mul_ne_zero hp.ne_zero hm) rfl f
  have hmap : map φ (g ^ p - expand p hp.ne_zero g) = 0 := by
    have hL : map φ (g ^ p) =
        expand (p * m) (mul_ne_zero hp.ne_zero hm) (pentagonalSeries (ZMod p)) := by
      rw [map_pow, map_expand, map_pentagonalSeries, ← map_pow, pentagonalSeries_pow_prime_zmod hp,
        expand_expand_comm hm hp.ne_zero (mul_ne_zero hp.ne_zero hm) (mul_comm m p)]
    have hR : map φ (expand p hp.ne_zero g) =
        expand (p * m) (mul_ne_zero hp.ne_zero hm) (pentagonalSeries (ZMod p)) := by
      rw [map_expand, map_expand, map_pentagonalSeries,
        expand_expand_comm hp.ne_zero hm (mul_ne_zero hp.ne_zero hm) rfl]
    rw [map_sub, hL, hR, sub_self]
  have hdvd_p : (p : (ZMod (p ^ j))⟦X⟧) ∣ g ^ p - expand p hp.ne_zero g := by
    set H := g ^ p - expand p hp.ne_zero g
    refine ⟨mk fun n ↦ ((coeff n H).val / p : ZMod (p ^ j)), ?_⟩
    ext n; rw [show (p : (ZMod (p ^ j))⟦X⟧) = C (p : ZMod (p ^ j)) by simp, coeff_C_mul, coeff_mk]
    have hcoeff0 : φ (coeff n H) = 0 := by rw [← coeff_map, hmap, map_zero]
    have hdvd_val : p ∣ (coeff n H).val := by
      rw [← ZMod.natCast_eq_zero_iff, ← map_natCast φ, ZMod.natCast_zmod_val]; exact hcoeff0
    calc coeff n H
        = ((coeff n H).val : ZMod (p ^ j)) := (ZMod.natCast_zmod_val _).symm
      _ = ((p * ((coeff n H).val / p) : ℕ) : ZMod (p ^ j)) := by rw [Nat.mul_div_cancel' hdvd_val]
      _ = (p : ZMod (p ^ j)) * (((coeff n H).val / p : ℕ) : ZMod (p ^ j)) := by push_cast; rfl
  have hdvd_pj := pow_prime_pow_sub_dvd_of_dvd hp hj hdvd_p
  have hzero_pj : ((p ^ j : ℕ) : (ZMod (p ^ j))⟦X⟧) = 0 := by
    rw [← map_natCast C, ZMod.natCast_self, map_zero]
  push_cast at hdvd_pj hzero_pj
  rw [hzero_pj, zero_dvd_iff, sub_eq_zero] at hdvd_pj
  have hbase : g ^ p ^ j = expand (p * m) (mul_ne_zero hp.ne_zero hm) f ^ p ^ (j - 1) := by
    rw [← hcomm]; simpa only [← pow_mul, ← pow_succ', Nat.sub_add_cancel hj] using hdvd_pj
  have hpow := congrArg (· ^ k) hbase
  simpa only [← pow_mul] using hpow

/-- Unit-inverse prime-power Frobenius congruence in `(ZMod (p ^ j))⟦X⟧`. -/
theorem ringInverse_expand_pentagonalSeries_pow_prime_pow_zmod {p : ℕ} (hp : p.Prime)
    {j : ℕ} (hj : 1 ≤ j) {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    Ring.inverse (expand m hm (pentagonalSeries (ZMod (p ^ j)))) ^ (p ^ j * k) =
      Ring.inverse (expand (p * m) (mul_ne_zero hp.ne_zero hm)
        (pentagonalSeries (ZMod (p ^ j)))) ^ (p ^ (j - 1) * k) := by
  rw [Ring.inverse_pow, Ring.inverse_pow, expand_pentagonalSeries_pow_prime_pow_zmod hp hj hm k]

/-- Coefficientwise integer congruence for powers of `expand m (pentagonalSeries ℤ)` modulo
`p ^ j`. -/
theorem coeff_expand_pentagonalSeries_pow_prime_pow_modEq {p : ℕ} (hp : p.Prime)
    {j : ℕ} (hj : 1 ≤ j) {m : ℕ} (hm : m ≠ 0) (k n : ℕ) :
    coeff n (expand m hm (pentagonalSeries ℤ) ^ (p ^ j * k)) ≡
      coeff n (expand (p * m) (mul_ne_zero hp.ne_zero hm) (pentagonalSeries ℤ) ^
        (p ^ (j - 1) * k)) [ZMOD ↑(p ^ j)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have h := congrArg (coeff n) (expand_pentagonalSeries_pow_prime_pow_zmod hp hj hm k)
  simpa only [← Int.coe_castRingHom, ← coeff_map, map_pow, map_expand, map_pentagonalSeries]
    using h

/-- Frobenius squaring identity in `(ZMod 2)⟦X⟧`. -/
theorem expand_pentagonalSeries_sq_zmod2 {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    expand m hm (pentagonalSeries (ZMod 2)) ^ (2 * k) =
      expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm) (pentagonalSeries (ZMod 2)) ^ k := by
  simpa using expand_pentagonalSeries_pow_prime_pow_zmod Nat.prime_two (le_refl 1) hm k

/-- Unit-inverse Frobenius squaring identity in `(ZMod 2)⟦X⟧`. -/
theorem ringInverse_expand_pentagonalSeries_sq_zmod2 {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    Ring.inverse (expand m hm (pentagonalSeries (ZMod 2))) ^ (2 * k) =
      Ring.inverse (expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm)
        (pentagonalSeries (ZMod 2))) ^ k := by
  simpa using ringInverse_expand_pentagonalSeries_pow_prime_pow_zmod Nat.prime_two (le_refl 1) hm k

/-- Frobenius $4$th-power identity in `(ZMod 4)⟦X⟧`. -/
theorem expand_pentagonalSeries_pow_four_zmod4 {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    expand m hm (pentagonalSeries (ZMod 4)) ^ (4 * k) =
      expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm) (pentagonalSeries (ZMod 4)) ^ (2 * k) := by
  simpa using expand_pentagonalSeries_pow_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 2) hm k

/-- Unit-inverse Frobenius $4$th-power identity in `(ZMod 4)⟦X⟧`. -/
theorem ringInverse_expand_pentagonalSeries_pow_four_zmod4 {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    Ring.inverse (expand m hm (pentagonalSeries (ZMod 4))) ^ (4 * k) =
      Ring.inverse (expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm)
        (pentagonalSeries (ZMod 4))) ^ (2 * k) := by
  simpa using
    ringInverse_expand_pentagonalSeries_pow_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 2) hm k

/-- Frobenius $8$th-power identity in `(ZMod 8)⟦X⟧`. -/
theorem expand_pentagonalSeries_pow_eight_zmod8 {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    expand m hm (pentagonalSeries (ZMod 8)) ^ (8 * k) =
      expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm) (pentagonalSeries (ZMod 8)) ^ (4 * k) := by
  simpa using expand_pentagonalSeries_pow_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 3) hm k

/-- Unit-inverse Frobenius $8$th-power identity in `(ZMod 8)⟦X⟧`. -/
theorem ringInverse_expand_pentagonalSeries_pow_eight_zmod8 {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    Ring.inverse (expand m hm (pentagonalSeries (ZMod 8))) ^ (8 * k) =
      Ring.inverse (expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm)
        (pentagonalSeries (ZMod 8))) ^ (4 * k) := by
  simpa using
    ringInverse_expand_pentagonalSeries_pow_prime_pow_zmod Nat.prime_two (by decide : 1 ≤ 3) hm k

private lemma nsmul_eq_of_map_zmod {d m : ℕ} [NeZero m] (hd : d ∣ m)
    {f g : (ZMod m)⟦X⟧}
    (h : map (ZMod.castHom hd (ZMod d)) f = map (ZMod.castHom hd (ZMod d)) g) :
    (m / d) • f = (m / d) • g := by
  ext n; rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  have hn := congrArg (coeff n) h
  rw [coeff_map, coeff_map, ← ZMod.natCast_zmod_val (coeff n f),
    ← ZMod.natCast_zmod_val (coeff n g), map_natCast, map_natCast,
    ZMod.natCast_eq_natCast_iff] at hn
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp hn.symm
  have hdiff : ((m / d : ℕ) : ZMod m) * ((coeff n f).val - (coeff n g).val) = 0 := by
    have hmul : ((m / d : ℕ) : ℤ) * ((coeff n f).val - (coeff n g).val) = (m : ℤ) * t := by
      rw [ht, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hd]
    have hcast := congrArg (Int.cast : ℤ → ZMod m) hmul
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, ZMod.natCast_self, zero_mul] at hcast
    exact hcast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_sub, sub_eq_zero] at hdiff
  exact hdiff

/-- Scalar-lift from `ZMod 2` to `ZMod 4`: equal reductions modulo `2` yield equal `2 • ·` in
`(ZMod 4)⟦X⟧`. -/
theorem two_nsmul_eq_of_map_zmod2_zmod4 {f g : (ZMod 4)⟦X⟧}
    (h : map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) f =
      map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) g) :
    (2 : ℕ) • f = (2 : ℕ) • g :=
  nsmul_eq_of_map_zmod (by decide : 2 ∣ 4) h

/-- Scalar-lift from `ZMod 2` to `ZMod 8`: equal reductions modulo `2` yield equal `4 • ·` in
`(ZMod 8)⟦X⟧`. -/
theorem four_nsmul_eq_of_map_zmod2_zmod8 {f g : (ZMod 8)⟦X⟧}
    (h : map (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) f =
      map (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) g) :
    (4 : ℕ) • f = (4 : ℕ) • g :=
  nsmul_eq_of_map_zmod (by decide : 2 ∣ 8) h

/-- Scalar-lift from `ZMod 4` to `ZMod 8`: equal reductions modulo `4` yield equal `2 • ·` in
`(ZMod 8)⟦X⟧`. -/
theorem two_nsmul_eq_of_map_zmod4_zmod8 {f g : (ZMod 8)⟦X⟧}
    (h : map (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)) f =
      map (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)) g) :
    (2 : ℕ) • f = (2 : ℕ) • g :=
  nsmul_eq_of_map_zmod (by decide : 4 ∣ 8) h

/-- Sharpness counterexample: the Frobenius congruence `P ^ 4 = expand 4 P` fails in
`(ZMod 4)⟦X⟧` (here at coefficient `X ^ 2`). -/
theorem pentagonalSeries_pow_four_ne_expand_four_zmod4 :
    pentagonalSeries (ZMod 4) ^ 4 ≠ expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) := by
  intro heq; have hc := congrArg (coeff 2) heq
  have hr : coeff 2 (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4))) = 0 :=
    coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide)
  set P := pentagonalSeries (ZMod 4)
  have hp0 : coeff 0 P = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_pentagonalSeries (ZMod 4)
  have hp1 : coeff 1 P = -1 := by
    rw [show (1 : ℕ) = pentagonal 1 by simp [pentagonal_def], coeff_pentagonalSeries_pentagonal]
    rfl
  have hp2 : coeff 2 P = -1 := by
    rw [show (2 : ℕ) = pentagonal (-1) by simp [pentagonal_def], coeff_pentagonalSeries_pentagonal]
    rfl
  have h2_0 : coeff 0 (P ^ 2) = 1 := by simp [sq, coeff_mul, hp0]
  have h2_1 : coeff 1 (P ^ 2) = -2 := by
    rw [sq, coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl,
      Finset.sum_pair (by decide), hp0, hp1]; ring
  have h2_2 : coeff 2 (P ^ 2) = -1 := by
    rw [sq, coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from rfl,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), hp0, hp1, hp2]; ring
  have hl : coeff 2 (P ^ 4) = 2 := by
    rw [show P ^ 4 = P ^ 2 * P ^ 2 by ring, coeff_mul,
      show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from rfl,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), h2_0, h2_1, h2_2]
    decide
  rw [hl, hr] at hc; exact absurd hc (by decide)

end PrimePowerCongruences

end PowerSeries
