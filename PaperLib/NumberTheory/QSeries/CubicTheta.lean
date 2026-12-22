module

public import PaperLib.NumberTheory.QSeries.QuintupleProduct
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

/-!
# Sextic Pentagonal Series, Lemke Oliver Identities, and $3$-Dissection of $\varphi$

Building on Watson's quintuple product identity
(`PaperLib.NumberTheory.QSeries.QuintupleProduct`) and Ramanujan's theta series
(`PaperLib.NumberTheory.QSeries.RamanujanTheta`), this module develops three interconnected
families of characteristic-free formal $q$-series identities over arbitrary commutative rings:

1. **Euler-type $(6k + 1)$ pentagonal identity** (`PowerSeries.sexticPentagonalSeries`,
   `PowerSeries.expand_two_pentagonalSeries_pow_five_eq_mul_sexticPentagonalSeries`,
   `PowerSeries.ramanujanPhi_mul_pentagonalSeries_sq_eq_sexticPentagonalSeries`,
   `PowerSeries.expand_two_pentagonalSeries_pow_five_eq`), proved by dividing Watson's quintuple
   product over `(LaurentPolynomial ℤ)⟦X⟧` at $q = X^2$ by $1 - T^{-1}$ and evaluating at $T = 1$.
2. **Auxiliary theta series $X(q) = \sum_{k \in \mathbb{Z}} q^{3k^2 + 2k}$ and Lemke Oliver's
   eta-quotient identities** (`PowerSeries.xThetaSeries`, `PowerSeries.loPsiOddSeries`,
   `PowerSeries.loLegendreThreeSeries`,
   `PowerSeries.pentagonalSeries_mul_expand_four_pentagonalSeries_eq`,
   `PowerSeries.pentagonalSeries_sq_mul_expand_four_sq_eq_expand_two_mul`,
   `PowerSeries.expand_three_pentagonalSeries_sq_mul_expand_twelve_sq_eq`).
3. **Eta-product of $X(q)$ and $3$-dissection of $\varphi(X)$**
   (`PowerSeries.xThetaSeries_mul_pentagonalSeries_eta`,
   `PowerSeries.ramanujanPhi_eq_expand_nine_add`, `PowerSeries.dissect_three_zero_ramanujanPhi`,
   `PowerSeries.dissect_three_one_ramanujanPhi`, `PowerSeries.dissect_three_two_ramanujanPhi`),
   together with concrete low-degree coefficient witnesses.

## Main declarations

* `PowerSeries.sexticPentagonalSeries`,
  `PowerSeries.expand_two_pentagonalSeries_pow_five_eq_mul_sexticPentagonalSeries`,
  `PowerSeries.ramanujanPhi_mul_pentagonalSeries_sq_eq_sexticPentagonalSeries`,
  `PowerSeries.expand_two_pentagonalSeries_pow_five_eq`.
* `PowerSeries.xThetaSeries`, `PowerSeries.loPsiOddSeries`, `PowerSeries.loLegendreThreeSeries`,
  `PowerSeries.pentagonalSeries_mul_expand_four_pentagonalSeries_eq`,
  `PowerSeries.pentagonalSeries_sq_mul_expand_four_sq_eq_expand_two_mul`,
  `PowerSeries.pentagonalSeries_sq_mul_expand_four_sq_eq_expand_two_mul_tsum`,
  `PowerSeries.expand_three_pentagonalSeries_sq_mul_expand_twelve_sq_eq_mul`,
  `PowerSeries.expand_three_pentagonalSeries_sq_mul_expand_twelve_sq_eq`.
* `PowerSeries.xThetaSeries_mul_pentagonalSeries_eta`,
  `PowerSeries.ramanujanPhi_eq_expand_nine_add`,
  `PowerSeries.dissect_three_zero_ramanujanPhi`, `PowerSeries.dissect_three_one_ramanujanPhi`,
  `PowerSeries.dissect_three_two_ramanujanPhi`.
* `PowerSeries.xThetaSeries_low_coeffs`, `PowerSeries.sexticPentagonalSeries_low_coeffs`,
  `PowerSeries.loPsiOddSeries_low_coeffs`, `PowerSeries.loLegendreThreeSeries_low_coeffs`.

## References

* James A. Sellers, Roberto Tauraso, *Arithmetic properties of MacMahon-type sums of divisors*,
  arXiv:2411.11404 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Shared Series & Homomorphism Helpers -/

section SharedHelpers

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : X ^ (n + 1) ∣ f - g) : coeff n f = coeff n g := by
  have h0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n); rwa [map_sub, sub_eq_zero] at h0

private lemma expand_expand_eq {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f : R⟦X⟧) : expand p hp (expand q hq f) = expand (p * q) (mul_ne_zero hp hq) f := by
  ext n; by_cases h : p * q ∣ n
  · obtain ⟨k, rfl⟩ := h; rw [coeff_expand_mul, mul_assoc, coeff_expand_mul, coeff_expand_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ h]; by_cases hp' : p ∣ n
    · obtain ⟨r, rfl⟩ := hp'; rw [coeff_expand_mul]
      exact coeff_expand_of_not_dvd q hq f fun ⟨k, hk⟩ ↦ h ⟨k, by rw [hk, mul_assoc]⟩
    · exact coeff_expand_of_not_dvd p hp _ hp'

private lemma map_expand_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {p : ℕ} (hp : p ≠ 0) (f : R⟦X⟧) : map φ (expand p hp f) = expand p hp (map φ f) := by
  ext n; rw [coeff_map]
  by_cases h : p ∣ n
  · obtain ⟨k, rfl⟩ := h; rw [coeff_expand_mul, coeff_expand_mul, coeff_map]
  · rw [coeff_expand_of_not_dvd p hp f h, map_zero, coeff_expand_of_not_dvd p hp (map φ f) h]

private lemma map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

private lemma map_ramanujanPhi {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map φ (ramanujanPhi R) = ramanujanPhi S := by
  ext n; rw [coeff_map, coeff_ramanujanPhi, coeff_ramanujanPhi]
  split_ifs with h1 h2
  · exact map_one φ
  · exact map_ofNat φ 2
  · exact map_zero φ

private lemma hasSum_of_injective_coeff {R ι : Type*} [Semiring R] [TopologicalSpace R]
    {f : R⟦X⟧} {e : ι → ℕ} (he : Function.Injective e)
    (h0 : ∀ n, n ∉ Set.range e → coeff n f = 0) :
    HasSum (fun k ↦ C (coeff (e k) f) * (X : R⟦X⟧) ^ e k) f := by
  change HasSum ((fun n ↦ C (coeff n f) * (X : R⟦X⟧) ^ n) ∘ e) f
  rw [he.hasSum_iff fun n hn ↦ by simp [h0 n hn]]
  simpa [monomial_eq_C_mul_X_pow] using f.hasSum_of_monomials_self

private lemma isSquare_nat_iff_sqrt_sq (n : ℕ) : IsSquare n ↔ Nat.sqrt n ^ 2 = n :=
  ⟨fun ⟨m, hm⟩ ↦ by rw [hm, Nat.sqrt_eq, sq], fun h ↦ ⟨Nat.sqrt n, by rw [← sq]; exact h.symm⟩⟩

private lemma natAbs_sq_cast (x : ℤ) : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by
  rw [Nat.cast_pow, Int.natAbs_sq]

end SharedHelpers

/-! ### Part 1: Euler-Type $(6k + 1)$ Pentagonal Identity -/

section SexticPentagonal

private lemma natAbs_pentagonal_neg (k : ℤ) :
    (k * (3 * k + 1) / 2).natAbs = pentagonal (-k) := by
  have h2 := two_mul_natCast_pentagonal_neg k
  rw [show k * (3 * k + 1) / 2 = (pentagonal (-k) : ℤ) by
    rw [← h2, Int.mul_ediv_cancel_left _ (by decide)], Int.natAbs_natCast]

private lemma natAbs_three_sq_add_eq (k : ℤ) :
    (3 * k ^ 2 + k).natAbs = 2 * pentagonal (-k) := by
  have hp := two_mul_natCast_pentagonal_neg k
  rw [show 3 * k ^ 2 + k = ((2 * pentagonal (-k) : ℕ) : ℤ) by push_cast; linarith,
    Int.natAbs_natCast]

private lemma three_sq_add_injective : Function.Injective fun k : ℤ ↦ (3 * k ^ 2 + k).natAbs := by
  intro a b h; dsimp only at h
  rw [natAbs_three_sq_add_eq, natAbs_three_sq_add_eq] at h
  exact neg_injective (pentagonal_injective (Nat.eq_of_mul_eq_mul_left two_pos h))

private lemma sqrt_twelve_mul_three_sq_add (k : ℤ) :
    Nat.sqrt (12 * (3 * k ^ 2 + k).natAbs + 1) = (6 * k + 1).natAbs := by
  have heq : 12 * (3 * k ^ 2 + k).natAbs + 1 = (6 * k + 1).natAbs * (6 * k + 1).natAbs := by
    have hp := two_mul_natCast_pentagonal_neg k
    have hcast : ((12 * (3 * k ^ 2 + k).natAbs + 1 : ℕ) : ℤ) =
        (((6 * k + 1).natAbs * (6 * k + 1).natAbs : ℕ) : ℤ) := by
      rw [natAbs_three_sq_add_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_mul, Int.natAbs_mul_self]; ring_nf at hp ⊢; linarith
    exact_mod_cast hcast
  rw [heq, Nat.sqrt_eq]

/-- Bilateral $(6k + 1)$-weighted pentagonal series $\sum_{k \in \mathbb{Z}} (6k + 1) X^{3k^2 + k}$
in `R⟦X⟧`. -/
noncomputable def sexticPentagonalSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk fun n ↦
    let s := Nat.sqrt (12 * n + 1)
    if s ^ 2 = 12 * n + 1 then if s % 6 = 1 then (s : R) else -(s : R) else 0

lemma sexticPentagonalSeries_def (R : Type*) [CommRing R] :
    sexticPentagonalSeries R = mk fun n ↦
      let s := Nat.sqrt (12 * n + 1)
      if s ^ 2 = 12 * n + 1 then if s % 6 = 1 then (s : R) else -(s : R) else 0 := rfl

lemma coeff_sexticPentagonalSeries (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (sexticPentagonalSeries R) =
      let s := Nat.sqrt (12 * n + 1)
      if s ^ 2 = 12 * n + 1 then if s % 6 = 1 then (s : R) else -(s : R) else 0 := coeff_mk n _

@[simp, grind =] lemma coeff_sexticPentagonalSeries_exp (R : Type*) [CommRing R] (k : ℤ) :
    coeff (3 * k ^ 2 + k).natAbs (sexticPentagonalSeries R) = ((6 * k + 1 : ℤ) : R) := by
  rw [coeff_sexticPentagonalSeries]; dsimp only; rw [sqrt_twelve_mul_three_sq_add]
  have hsq : (6 * k + 1).natAbs ^ 2 = 12 * (3 * k ^ 2 + k).natAbs + 1 := by
    have hp := two_mul_natCast_pentagonal_neg k
    have : (((6 * k + 1).natAbs ^ 2 : ℕ) : ℤ) =
        ((12 * (3 * k ^ 2 + k).natAbs + 1 : ℕ) : ℤ) := by
      rw [natAbs_sq_cast, natAbs_three_sq_add_eq]; push_cast; linarith
    exact_mod_cast this
  rw [hsq]; simp only [↓reduceIte]
  rcases le_or_gt 0 k with hk | hk
  · have hs : ((6 * k + 1).natAbs : ℤ) = 6 * k + 1 := Int.natAbs_of_nonneg (by omega)
    rw [ite_eq_left (by omega : (6 * k + 1).natAbs % 6 = 1), ← Int.cast_natCast (R := R), hs]
  · have hs : ((6 * k + 1).natAbs : ℤ) = -(6 * k + 1) := Int.ofNat_natAbs_of_nonpos (by omega)
    rw [ite_eq_right (by omega : (6 * k + 1).natAbs % 6 ≠ 1), ← Int.cast_natCast (R := R), hs,
      Int.cast_neg, neg_neg]

@[simp, grind =] lemma constantCoeff_sexticPentagonalSeries (R : Type*) [CommRing R] :
    constantCoeff (sexticPentagonalSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simpa using coeff_sexticPentagonalSeries_exp R 0

lemma coeff_sexticPentagonalSeries_eq_zero (R : Type*) [CommRing R] {n : ℕ}
    (hn : n ∉ Set.range fun k : ℤ ↦ (3 * k ^ 2 + k).natAbs) :
    coeff n (sexticPentagonalSeries R) = 0 := by
  rw [coeff_sexticPentagonalSeries]; dsimp only
  by_cases hsq : Nat.sqrt (12 * n + 1) ^ 2 = 12 * n + 1
  · exfalso; apply hn; set s := Nat.sqrt (12 * n + 1)
    have hmod6 : s % 6 = 1 ∨ s % 6 = 5 := by
      have : (s % 6) ^ 2 % 6 = 1 := by
        have := congrArg (· % 6) hsq; rw [Nat.pow_mod] at this; omega
      have hlt : s % 6 < 6 := Nat.mod_lt s (by decide)
      interval_cases s % 6 <;> simp_all
    have hsqZ : (s : ℤ) ^ 2 = 12 * (n : ℤ) + 1 := by exact_mod_cast hsq
    rcases hmod6 with h1 | h5
    · refine ⟨(s / 6 : ℕ), ?_⟩; dsimp only
      have hs : (s : ℤ) = 6 * (s / 6 : ℕ) + 1 := by omega
      have hnZ : 3 * ((s / 6 : ℕ) : ℤ) ^ 2 + (s / 6 : ℕ) = n := by nlinarith
      rw [hnZ, Int.natAbs_natCast]
    · refine ⟨-((s / 6 : ℕ) : ℤ) - 1, ?_⟩; dsimp only
      have hs : (s : ℤ) = 6 * (s / 6 : ℕ) + 5 := by omega
      set k : ℤ := -((s / 6 : ℕ) : ℤ) - 1
      have hnZ : 3 * k ^ 2 + k = n := by dsimp only [k]; nlinarith
      rw [hnZ, Int.natAbs_natCast]
  · rw [ite_eq_right (fun h ↦ absurd h hsq)]

lemma map_sexticPentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (sexticPentagonalSeries R) = sexticPentagonalSeries S := by
  ext n; rw [coeff_map, coeff_sexticPentagonalSeries, coeff_sexticPentagonalSeries]
  dsimp only; split_ifs <;> simp

/-- `sexticPentagonalSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_sexticPentagonalSeries (R : Type*) [CommRing R] :
    IsUnit (sexticPentagonalSeries R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_sexticPentagonalSeries]; exact isUnit_one

/-- Bilateral series expansion of `sexticPentagonalSeries R` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_sexticPentagonalSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℤ ↦ C ((6 * k + 1 : ℤ) : R) * (X : R⟦X⟧) ^ (3 * k ^ 2 + k).natAbs)
      (sexticPentagonalSeries R) := by
  simpa using hasSum_of_injective_coeff (f := sexticPentagonalSeries R) three_sq_add_injective
    fun n hn ↦ coeff_sexticPentagonalSeries_eq_zero R hn

/-- `tsum` representation of `sexticPentagonalSeries R` in `PowerSeries.WithPiTopology`. -/
theorem sexticPentagonalSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    sexticPentagonalSeries R =
      ∑' k : ℤ, C ((6 * k + 1 : ℤ) : R) * (X : R⟦X⟧) ^ (3 * k ^ 2 + k).natAbs :=
  (hasSum_sexticPentagonalSeries R).tsum_eq.symm

private lemma tprod_eq_zero_mul_shift {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {g : ℕ → R⟦X⟧} (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1) :
    (∏' n : ℕ, g n) = g 0 * ∏' n : ℕ, g (n + 1) := by
  choose B hB using hg
  have hp0 := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (B d + 1))
    fun d i hi ↦ hB d i (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega)
  have hp1 := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (g := fun n ↦ g (n + 1))
    (fun d ↦ Finset.range (B d)) fun d i hi ↦
      hB d (i + 1) (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega)
  ext d; rw [hp0.tprod_eq, coeff_mk, Finset.prod_range_succ', mul_comm _ (g 0)]
  have hdvd : X ^ (d + 1) ∣ (∏' n, g (n + 1)) - ∏ i ∈ Finset.range (B d), g (i + 1) := by
    rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, hp1.tprod_eq, coeff_mk, sub_eq_zero]
    refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (le_max_left (B k) (B d))) fun i hi ↦ hB k (i + 1)
        (by have := Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2; omega)).symm.trans
      (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
        (Finset.range_mono (le_max_right (B k) (B d))) fun i hi ↦
          (pow_dvd_pow (X : R⟦X⟧) (by omega : k + 1 ≤ d + 1)).trans (hB d (i + 1)
            (by have := Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2; omega)))
  exact (coeff_eq_of_X_pow_dvd_sub (by
    rw [show g 0 * (∏' n, g (n + 1)) - g 0 * ∏ i ∈ Finset.range (B d), g (i + 1) =
      g 0 * ((∏' n, g (n + 1)) - ∏ i ∈ Finset.range (B d), g (i + 1)) by ring]
    exact dvd_mul_of_dvd_right hdvd _)).symm

private noncomputable def laurentGeom (k : ℤ) : LaurentPolynomial ℤ :=
  if 0 ≤ k then ∑ j ∈ Finset.range (6 * k.toNat + 1), LaurentPolynomial.T (3 * k - j)
  else -∑ j ∈ Finset.range (-6 * k - 1).toNat, LaurentPolynomial.T (-3 * k - 1 - j)

private lemma one_sub_T_inv_mul_sum_range (A : ℤ) (M : ℕ) :
    (1 - LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) *
        (∑ j ∈ Finset.range M, LaurentPolynomial.T (A - j)) =
      LaurentPolynomial.T A - LaurentPolynomial.T (A - M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← LaurentPolynomial.T_add]
    rw [show (-1 : ℤ) + (A - M) = A - ↑(M + 1) by push_cast; ring]; ring

private lemma one_sub_T_inv_mul_laurentGeom (k : ℤ) :
    (1 - LaurentPolynomial.T (-1)) * laurentGeom k =
      LaurentPolynomial.T (3 * k) - LaurentPolynomial.T (-3 * k - 1) := by
  dsimp only [laurentGeom]; split_ifs with hk
  · rw [one_sub_T_inv_mul_sum_range]; congr 1; congr 1; omega
  · rw [mul_neg, one_sub_T_inv_mul_sum_range]
    rw [show -3 * k - 1 - ((-6 * k - 1).toNat : ℤ) = 3 * k by omega]; ring

private lemma eval_one_laurentGeom (k : ℤ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (laurentGeom k) = 6 * k + 1 := by
  dsimp only [laurentGeom]; split_ifs with hk
  · simp only [map_sum, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]; omega
  · simp only [map_neg, map_sum, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; omega

private lemma one_sub_T_inv_mul_eq_zero {p : LaurentPolynomial ℤ}
    (h : (1 - LaurentPolynomial.T (-1)) * p = 0) : p = 0 := by
  obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_pow p
  have h1 : (LaurentPolynomial.T 1 - 1) * (p * LaurentPolynomial.T n) = 0 := by
    have ht : (LaurentPolynomial.T 1 - 1) * p = 0 := by
      calc (LaurentPolynomial.T 1 - 1) * p
          = (LaurentPolynomial.T 1 * (1 - LaurentPolynomial.T (-1))) * p := by
            rw [mul_sub, mul_one, ← LaurentPolynomial.T_add, add_neg_cancel,
              LaurentPolynomial.T_zero]
        _ = LaurentPolynomial.T 1 * ((1 - LaurentPolynomial.T (-1)) * p) := by ring
        _ = 0 := by rw [h, mul_zero]
    rw [← mul_assoc, ht, zero_mul]
  rw [← hq, ← Polynomial.toLaurent_X, ← Polynomial.toLaurent_one, ← map_sub, ← map_mul,
    Polynomial.toLaurent_eq_zero] at h1
  have hX1 : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := by
    intro hc; have := congrArg (Polynomial.eval 0) hc; simp at this
  have hq0 : q = 0 := (mul_eq_zero.mp h1).resolve_left hX1
  rw [hq0, map_zero] at hq
  calc p = (p * LaurentPolynomial.T n) * LaurentPolynomial.T (-(n : ℤ)) := by
        rw [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
    _ = 0 := by rw [← hq, zero_mul]

private lemma expand_two_pentagonalSeries_pow_five_int :
    expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 5 =
      expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2 * sexticPentagonalSeries ℤ := by
  let L := LaurentPolynomial ℤ
  let : TopologicalSpace L := ⊥; have : DiscreteTopology L := ⟨rfl⟩
  let : TopologicalSpace ℤ := ⊥; have : DiscreteTopology ℤ := ⟨rfl⟩
  set q : L⟦X⟧ := X ^ 2
  have hq : constantCoeff q = 0 := by simp [q]
  have hqpi := quintupleProduct_laurent ℤ hq
  have hp_shift := tprod_eq_zero_mul_shift
    (g := fun n : ℕ ↦ 1 - C (LaurentPolynomial.T (-1) : L) * q ^ n) fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]; dsimp only [q]; rw [← pow_mul]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : L⟦X⟧) (by omega)) _)⟩
  rw [pow_zero, mul_one] at hp_shift
  set F : L⟦X⟧ := (∏' n : ℕ, (1 - q ^ (n + 1))) *
    (∏' n : ℕ, (1 - C (LaurentPolynomial.T 1) * q ^ (n + 1))) *
    (∏' n : ℕ, (1 - C (LaurentPolynomial.T (-1)) * q ^ (n + 1))) *
    (∏' n : ℕ, (1 - C (LaurentPolynomial.T 2) * q ^ (2 * n + 1))) *
    (∏' n : ℕ, (1 - C (LaurentPolynomial.T (-2)) * q ^ (2 * n + 1)))
  have hLHS : (∏' n : ℕ, (1 - q ^ (n + 1))) *
      (∏' n : ℕ, (1 - C (LaurentPolynomial.T 1) * q ^ (n + 1))) *
      (∏' n : ℕ, (1 - C (LaurentPolynomial.T (-1)) * q ^ n)) *
      (∏' n : ℕ, (1 - C (LaurentPolynomial.T 2) * q ^ (2 * n + 1))) *
      (∏' n : ℕ, (1 - C (LaurentPolynomial.T (-2)) * q ^ (2 * n + 1))) =
      C (1 - LaurentPolynomial.T (-1)) * F := by
    rw [hp_shift, map_sub, map_one]; dsimp only [F]; ring
  classical
  set G : L⟦X⟧ := mk fun n ↦
    if h : ∃ k : ℤ, (3 * k ^ 2 + k).natAbs = n then laurentGeom h.choose else 0
  have hG_hasSum : HasSum (fun k : ℤ ↦ C (laurentGeom k) * (X : L⟦X⟧) ^ (3 * k ^ 2 + k).natAbs)
      G := by
    refine (hasSum_of_injective_coeff (f := G) three_sq_add_injective fun n hn ↦ ?_).congr_fun
      fun k ↦ ?_
    · dsimp only [G]; rw [coeff_mk, dite_eq_right (fun h ↦ hn (by simpa using h))]
    · congr 2; dsimp only [G]; rw [coeff_mk, dite_eq_left ⟨k, rfl⟩]
      exact congrArg laurentGeom
        (three_sq_add_injective (Exists.choose_spec (⟨k, rfl⟩ : ∃ m : ℤ,
          (fun t : ℤ ↦ (3 * t ^ 2 + t).natAbs) m = (3 * k ^ 2 + k).natAbs))).symm
  have hcont_mul : Continuous (fun s : L⟦X⟧ ↦ C (1 - LaurentPolynomial.T (-1)) * s) :=
    continuous_const.mul continuous_id
  have hRHS : (∑' k : ℤ, C (LaurentPolynomial.T (3 * k) - LaurentPolynomial.T (-3 * k - 1)) *
      q ^ (k * (3 * k + 1) / 2).natAbs) = C (1 - LaurentPolynomial.T (-1)) * G := by
    have hcongr : (fun k : ℤ ↦
        C (LaurentPolynomial.T (3 * k) - LaurentPolynomial.T (-3 * k - 1)) *
          q ^ (k * (3 * k + 1) / 2).natAbs) =
        fun k : ℤ ↦ C (1 - LaurentPolynomial.T (-1)) *
          (C (laurentGeom k) * (X : L⟦X⟧) ^ (3 * k ^ 2 + k).natAbs) := by
      funext k
      rw [← one_sub_T_inv_mul_laurentGeom, map_mul, mul_assoc, natAbs_pentagonal_neg,
        natAbs_three_sq_add_eq]; dsimp only [q]; rw [← pow_mul]
    rw [hcongr]
    exact (hG_hasSum.map
      (AddMonoidHom.mk ⟨fun s ↦ C (1 - LaurentPolynomial.T (-1)) * s, mul_zero _⟩ (mul_add _))
      hcont_mul).tsum_eq
  rw [hLHS, hRHS] at hqpi
  have hFG : F = G := by
    ext1 d; have hc := congrArg (coeff d) hqpi
    rw [coeff_C_mul, coeff_C_mul, ← sub_eq_zero, ← mul_sub] at hc
    exact sub_eq_zero.mp (one_sub_T_inv_mul_eq_zero hc)
  let ev1 : L →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
  have hcont_ev : Continuous (map ev1 : L⟦X⟧ → ℤ⟦X⟧) := by
    refine continuous_pi fun i ↦ ?_
    exact (continuous_bot : Continuous ev1).comp (continuous_apply i)
  have mtp : ∀ {g : ℕ → L⟦X⟧}, Multipliable g → map ev1 (∏' n, g n) = ∏' n, map ev1 (g n) :=
    fun hg ↦ (hg.hasProd.map (map ev1).toMonoidHom hcont_ev).tprod_eq.symm
  have hq4 : constantCoeff (q ^ 2) = 0 := by simp [q]
  have hm1 : ∀ m : ℤ, Multipliable fun n : ℕ ↦ 1 - C (LaurentPolynomial.T m : L) * q ^ (n + 1) :=
    fun m ↦ by
      simpa only [pow_succ', mul_assoc] using
        multipliable_one_sub_mul_pow (C (LaurentPolynomial.T m : L) * q) hq
  have hm2 : ∀ m : ℤ,
      Multipliable fun n : ℕ ↦ 1 - C (LaurentPolynomial.T m : L) * q ^ (2 * n + 1) :=
    fun m ↦ by
      have hc : (fun n : ℕ ↦ 1 - C (LaurentPolynomial.T m : L) * q ^ (2 * n + 1)) =
          fun n : ℕ ↦ 1 - (C (LaurentPolynomial.T m : L) * q) * (q ^ 2) ^ n := by
        funext n
        rw [← pow_mul, ← pow_mul, show 2 * (2 * n + 1) = 2 + 4 * n by omega, pow_add, mul_assoc]
        ring
      rw [hc]; exact multipliable_one_sub_mul_pow _ hq4
  have hev_T : ∀ m : ℤ, ev1 (LaurentPolynomial.T m) = 1 := fun m ↦ by
    dsimp only [ev1]; rw [LaurentPolynomial.eval₂_T, one_zpow, Units.val_one]
  have hev_p1 : ∀ m : ℤ,
      map ev1 (∏' n : ℕ, (1 - C (LaurentPolynomial.T m : L) * q ^ (n + 1))) =
        expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) := fun m ↦ by
    rw [mtp (hm1 m), expand_pentagonalSeries_eq_tprod]
    exact tprod_congr fun n ↦ by
      dsimp only [q]; rw [map_sub, map_one, map_mul, map_C, hev_T, map_one, one_mul, map_pow,
        map_pow, map_X, ← pow_mul]
  have hev_p0 : map ev1 (∏' n : ℕ, (1 - q ^ (n + 1))) =
      expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) := by
    rw [mtp (multipliable_one_sub_pow_succ hq), expand_pentagonalSeries_eq_tprod]
    exact tprod_congr fun n ↦ by
      dsimp only [q]; rw [map_sub, map_one, map_pow, map_pow, map_X, ← pow_mul]
  have hev_p2 : ∀ m : ℤ,
      map ev1 (∏' n : ℕ, (1 - C (LaurentPolynomial.T m : L) * q ^ (2 * n + 1))) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (4 * n + 2)) := fun m ↦ by
    rw [mtp (hm2 m)]
    exact tprod_congr fun n ↦ by
      dsimp only [q]; rw [map_sub, map_one, map_mul, map_C, hev_T, map_one, one_mul, map_pow,
        map_pow, map_X, ← pow_mul, show 2 * (2 * n + 1) = 4 * n + 2 by omega]
  have hevF : map ev1 F = expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3 *
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (4 * n + 2))) ^ 2 := by
    dsimp only [F]
    rw [map_mul, map_mul, map_mul, map_mul, hev_p0, hev_p1, hev_p1, hev_p2, hev_p2]; ring
  have hevG : map ev1 G = sexticPentagonalSeries ℤ := by
    ext n; rw [coeff_map]; dsimp only [G]; rw [coeff_mk]
    by_cases hn : n ∈ Set.range fun k : ℤ ↦ (3 * k ^ 2 + k).natAbs
    · obtain ⟨k, rfl⟩ := hn
      rw [dite_eq_left ⟨k, rfl⟩, coeff_sexticPentagonalSeries_exp, Int.cast_id]
      have hk : (⟨k, rfl⟩ : ∃ m : ℤ, (3 * m ^ 2 + m).natAbs = (3 * k ^ 2 + k).natAbs).choose = k :=
        three_sq_add_injective
          (Exists.choose_spec (⟨k, rfl⟩ : ∃ m : ℤ,
            (fun t : ℤ ↦ (3 * t ^ 2 + t).natAbs) m = (3 * k ^ 2 + k).natAbs))
      rw [hk]; exact eval_one_laurentGeom k
    · rw [dite_eq_right (fun h ↦ hn (by simpa using h)), map_zero,
        coeff_sexticPentagonalSeries_eq_zero ℤ hn]
  have hevFG := congrArg (map ev1) hFG
  rw [hevF, hevG] at hevFG
  calc expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 5
      = expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3 *
          ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (4 * n + 2))) *
            expand 4 (NeZero.ne 4) (pentagonalSeries ℤ)) ^ 2 := by
        rw [tprod_one_sub_four_add_two_mul_expand_four]; ring
    _ = expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2 *
          (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3 *
            (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (4 * n + 2))) ^ 2) := by ring
    _ = expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2 * sexticPentagonalSeries ℤ := by
        rw [hevFG]

/-- Characteristic-free Euler-type $(6k + 1)$ pentagonal identity:
$E(X^2)^5 = E(X^4)^2 \sum_{k \in \mathbb{Z}} (6k + 1) X^{3k^2 + k}$ in `R⟦X⟧`. -/
theorem expand_two_pentagonalSeries_pow_five_eq_mul_sexticPentagonalSeries
    (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 * sexticPentagonalSeries R := by
  have h := congrArg (map (Int.castRingHom R)) expand_two_pentagonalSeries_pow_five_int
  rwa [map_pow, map_expand_eq, map_pentagonalSeries, map_mul, map_pow, map_expand_eq,
    map_pentagonalSeries, map_sexticPentagonalSeries] at h

/-- Theta-pentagonal identity $\varphi(X) E(X)^2 = \sum_{k \in \mathbb{Z}} (6k + 1) X^{3k^2 + k}$
in `R⟦X⟧`. -/
theorem ramanujanPhi_mul_pentagonalSeries_sq_eq_sexticPentagonalSeries
    (R : Type*) [CommRing R] :
    ramanujanPhi R * pentagonalSeries R ^ 2 = sexticPentagonalSeries R := by
  refine ((isUnit_expand_pentagonalSeries R (NeZero.ne 4)).pow 2).mul_left_cancel ?_
  rw [← expand_two_pentagonalSeries_pow_five_eq_mul_sexticPentagonalSeries R,
    ← ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R)]
  ring

/-- **Euler-type $(6k + 1)$ pentagonal identity (`tsum` form)**: over any Hausdorff topological
commutative ring `R`, $E(X^2)^5 = E(X^4)^2 \sum'_{k \in \mathbb{Z}} (6k + 1) X^{3k^2 + k}$. -/
theorem expand_two_pentagonalSeries_pow_five_eq (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        ∑' k : ℤ, C ((6 * k + 1 : ℤ) : R) * (X : R⟦X⟧) ^ (3 * k ^ 2 + k).natAbs := by
  rw [← sexticPentagonalSeries_eq_tsum,
    expand_two_pentagonalSeries_pow_five_eq_mul_sexticPentagonalSeries]

end SexticPentagonal

/-! ### Part 2: `xThetaSeries` and Lemke Oliver's Eta-Quotient Identities -/

section XThetaAndLO

private lemma three_sq_add_two_nonneg (k : ℤ) : 0 ≤ 3 * k ^ 2 + 2 * k := by
  rcases le_or_gt 0 k with hk | hk <;> nlinarith

private lemma natCast_xExp (k : ℤ) : ((3 * k ^ 2 + 2 * k).natAbs : ℤ) = 3 * k ^ 2 + 2 * k :=
  Int.ofNat_natAbs_of_nonneg (three_sq_add_two_nonneg k)

private lemma xExp_injective : Function.Injective fun k : ℤ ↦ (3 * k ^ 2 + 2 * k).natAbs := by
  intro a b h; dsimp only at h
  have hZ : 3 * a ^ 2 + 2 * a = 3 * b ^ 2 + 2 * b := by
    have ha := natCast_xExp a; have hb := natCast_xExp b; omega
  have hfac : (a - b) * (3 * (a + b) + 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hab | h3 <;> omega

private lemma three_mul_xExp_add_one (k : ℤ) :
    3 * (3 * k ^ 2 + 2 * k).natAbs + 1 = (3 * k + 1).natAbs ^ 2 := by
  have hZ : ((3 * (3 * k ^ 2 + 2 * k).natAbs + 1 : ℕ) : ℤ) =
      (((3 * k + 1).natAbs ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, natCast_xExp, natAbs_sq_cast]
    ring
  exact_mod_cast hZ

private lemma sqrt_three_mul_xExp_add_one (k : ℤ) :
    Nat.sqrt (3 * (3 * k ^ 2 + 2 * k).natAbs + 1) = (3 * k + 1).natAbs := by
  rw [three_mul_xExp_add_one, sq, Nat.sqrt_eq]

private lemma sqrt_sq_eq_three_mul_add_one_iff (n : ℕ) :
    Nat.sqrt (3 * n + 1) ^ 2 = 3 * n + 1 ↔
      n ∈ Set.range fun k : ℤ ↦ (3 * k ^ 2 + 2 * k).natAbs := by
  constructor
  · intro hsq; set s := Nat.sqrt (3 * n + 1)
    have hsqZ : (s : ℤ) ^ 2 = 3 * (n : ℤ) + 1 := by exact_mod_cast hsq
    have hmod3 : s % 3 = 1 ∨ s % 3 = 2 := by
      have : (s % 3) ^ 2 % 3 = 1 := by
        have := congrArg (· % 3) hsq; rw [Nat.pow_mod] at this; omega
      have hlt : s % 3 < 3 := Nat.mod_lt s (by decide)
      interval_cases s % 3 <;> simp_all
    rcases hmod3 with h1 | h2
    · refine ⟨(s / 3 : ℕ), ?_⟩; dsimp only
      have hs : (s : ℤ) = 3 * (s / 3 : ℕ) + 1 := by omega
      have hnZ : 3 * ((s / 3 : ℕ) : ℤ) ^ 2 + 2 * (s / 3 : ℕ) = n := by nlinarith
      rw [hnZ, Int.natAbs_natCast]
    · refine ⟨-((s / 3 : ℕ) : ℤ) - 1, ?_⟩; dsimp only
      have hs : (s : ℤ) = 3 * (s / 3 : ℕ) + 2 := by omega
      set k : ℤ := -((s / 3 : ℕ) : ℤ) - 1
      have hnZ : 3 * k ^ 2 + 2 * k = n := by dsimp only [k]; nlinarith
      rw [hnZ, Int.natAbs_natCast]
  · rintro ⟨k, rfl⟩; rw [sqrt_three_mul_xExp_add_one, ← three_mul_xExp_add_one]

/-- Auxiliary theta series $X(q) = \sum_{k \in \mathbb{Z}} q^{3k^2 + 2k}$ in `R⟦X⟧` over any
semiring `R`. -/
noncomputable def xThetaSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  mk fun n ↦ if Nat.sqrt (3 * n + 1) ^ 2 = 3 * n + 1 then 1 else 0

lemma xThetaSeries_def (R : Type*) [Semiring R] :
    xThetaSeries R = mk fun n ↦ if Nat.sqrt (3 * n + 1) ^ 2 = 3 * n + 1 then 1 else 0 := rfl

lemma coeff_xThetaSeries (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (xThetaSeries R) =
      if Nat.sqrt (3 * n + 1) ^ 2 = 3 * n + 1 then 1 else 0 := coeff_mk n _

@[simp, grind =] lemma coeff_xThetaSeries_exp (R : Type*) [Semiring R] (k : ℤ) :
    coeff (3 * k ^ 2 + 2 * k).natAbs (xThetaSeries R) = 1 := by
  rw [coeff_xThetaSeries, ite_eq_left ((sqrt_sq_eq_three_mul_add_one_iff _).mpr ⟨k, rfl⟩)]

@[simp, grind =] lemma constantCoeff_xThetaSeries (R : Type*) [Semiring R] :
    constantCoeff (xThetaSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simpa using coeff_xThetaSeries_exp R 0

lemma coeff_xThetaSeries_eq_zero (R : Type*) [Semiring R] {n : ℕ}
    (hn : n ∉ Set.range fun k : ℤ ↦ (3 * k ^ 2 + 2 * k).natAbs) :
    coeff n (xThetaSeries R) = 0 := by
  rw [coeff_xThetaSeries, ite_eq_right (mt (sqrt_sq_eq_three_mul_add_one_iff n).mp hn)]

lemma map_xThetaSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map φ (xThetaSeries R) = xThetaSeries S := by
  ext n; rw [coeff_map, coeff_xThetaSeries, coeff_xThetaSeries]; split_ifs <;> simp

/-- `xThetaSeries R` is a unit in `R⟦X⟧` over any commutative ring `R`. -/
theorem isUnit_xThetaSeries (R : Type*) [CommRing R] : IsUnit (xThetaSeries R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_xThetaSeries]; exact isUnit_one

/-- Bilateral series expansion of `xThetaSeries R` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_xThetaSeries (R : Type*) [Semiring R] [TopologicalSpace R] :
    HasSum (fun k : ℤ ↦ (X : R⟦X⟧) ^ (3 * k ^ 2 + 2 * k).natAbs) (xThetaSeries R) := by
  simpa using hasSum_of_injective_coeff (f := xThetaSeries R) xExp_injective
    fun n hn ↦ coeff_xThetaSeries_eq_zero R hn

/-- `tsum` representation of `xThetaSeries R` in `PowerSeries.WithPiTopology`. -/
theorem xThetaSeries_eq_tsum (R : Type*) [Semiring R] [TopologicalSpace R] [T2Space R] :
    xThetaSeries R = ∑' k : ℤ, (X : R⟦X⟧) ^ (3 * k ^ 2 + 2 * k).natAbs :=
  (hasSum_xThetaSeries R).tsum_eq.symm

/-- Lemke Oliver's $(3k + 1)$-weighted theta series
$\sum_{k \in \mathbb{Z}} (3k + 1) X^{3k^2 + 2k}$ in `R⟦X⟧`. -/
noncomputable def loPsiOddSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk fun n ↦
    let s := Nat.sqrt (3 * n + 1)
    if s ^ 2 = 3 * n + 1 then if s % 3 = 1 then (s : R) else -(s : R) else 0

lemma loPsiOddSeries_def (R : Type*) [CommRing R] :
    loPsiOddSeries R = mk fun n ↦
      let s := Nat.sqrt (3 * n + 1)
      if s ^ 2 = 3 * n + 1 then if s % 3 = 1 then (s : R) else -(s : R) else 0 := rfl

lemma coeff_loPsiOddSeries (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (loPsiOddSeries R) =
      let s := Nat.sqrt (3 * n + 1)
      if s ^ 2 = 3 * n + 1 then if s % 3 = 1 then (s : R) else -(s : R) else 0 := coeff_mk n _

@[simp, grind =] lemma coeff_loPsiOddSeries_exp (R : Type*) [CommRing R] (k : ℤ) :
    coeff (3 * k ^ 2 + 2 * k).natAbs (loPsiOddSeries R) = ((3 * k + 1 : ℤ) : R) := by
  rw [coeff_loPsiOddSeries]; dsimp only
  rw [sqrt_three_mul_xExp_add_one, ← three_mul_xExp_add_one]; simp only [↓reduceIte]
  rcases le_or_gt 0 k with hk | hk
  · have hs : ((3 * k + 1).natAbs : ℤ) = 3 * k + 1 := Int.natAbs_of_nonneg (by omega)
    rw [ite_eq_left (by omega : (3 * k + 1).natAbs % 3 = 1), ← Int.cast_natCast (R := R), hs]
  · have hs : ((3 * k + 1).natAbs : ℤ) = -(3 * k + 1) := Int.ofNat_natAbs_of_nonpos (by omega)
    rw [ite_eq_right (by omega : (3 * k + 1).natAbs % 3 ≠ 1), ← Int.cast_natCast (R := R), hs,
      Int.cast_neg, neg_neg]

@[simp, grind =] lemma constantCoeff_loPsiOddSeries (R : Type*) [CommRing R] :
    constantCoeff (loPsiOddSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simpa using coeff_loPsiOddSeries_exp R 0

lemma coeff_loPsiOddSeries_eq_zero (R : Type*) [CommRing R] {n : ℕ}
    (hn : n ∉ Set.range fun k : ℤ ↦ (3 * k ^ 2 + 2 * k).natAbs) :
    coeff n (loPsiOddSeries R) = 0 := by
  rw [loPsiOddSeries_def, coeff_mk]; dsimp only
  rw [ite_eq_right (mt (sqrt_sq_eq_three_mul_add_one_iff n).mp hn)]

lemma map_loPsiOddSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (loPsiOddSeries R) = loPsiOddSeries S := by
  ext n; rw [coeff_map, coeff_loPsiOddSeries, coeff_loPsiOddSeries]; dsimp only; split_ifs <;> simp

/-- `loPsiOddSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_loPsiOddSeries (R : Type*) [CommRing R] : IsUnit (loPsiOddSeries R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_loPsiOddSeries]; exact isUnit_one

/-- Bilateral series expansion of `loPsiOddSeries R` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_loPsiOddSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℤ ↦ C ((3 * k + 1 : ℤ) : R) * (X : R⟦X⟧) ^ (3 * k ^ 2 + 2 * k).natAbs)
      (loPsiOddSeries R) := by
  simpa using hasSum_of_injective_coeff (f := loPsiOddSeries R) xExp_injective
    fun n hn ↦ coeff_loPsiOddSeries_eq_zero R hn

/-- `tsum` representation of `loPsiOddSeries R` in `PowerSeries.WithPiTopology`. -/
theorem loPsiOddSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    loPsiOddSeries R =
      ∑' k : ℤ, C ((3 * k + 1 : ℤ) : R) * (X : R⟦X⟧) ^ (3 * k ^ 2 + 2 * k).natAbs :=
  (hasSum_loPsiOddSeries R).tsum_eq.symm

/-- Lemke Oliver's Legendre-symbol series
$\sum_{j = 1}^{\infty} \left(\frac{j}{3}\right) j X^{j^2 - 1}
= \sum_{k = 0}^{\infty} \left(\frac{k + 1}{3}\right) (k + 1) X^{k(k + 2)}$ in `R⟦X⟧`. -/
noncomputable def loLegendreThreeSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk fun n ↦
    let j := Nat.sqrt (n + 1)
    if j ^ 2 = n + 1 then ((legendreSym 3 j * j : ℤ) : R) else 0

lemma loLegendreThreeSeries_def (R : Type*) [CommRing R] :
    loLegendreThreeSeries R = mk fun n ↦
      let j := Nat.sqrt (n + 1)
      if j ^ 2 = n + 1 then ((legendreSym 3 j * j : ℤ) : R) else 0 := rfl

lemma coeff_loLegendreThreeSeries (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (loLegendreThreeSeries R) =
      let j := Nat.sqrt (n + 1)
      if j ^ 2 = n + 1 then ((legendreSym 3 j * j : ℤ) : R) else 0 := coeff_mk n _

@[simp, grind =] lemma coeff_loLegendreThreeSeries_mul_add_two (R : Type*) [CommRing R] (k : ℕ) :
    coeff (k * (k + 2)) (loLegendreThreeSeries R) =
      ((legendreSym 3 (k + 1) * (k + 1) : ℤ) : R) := by
  rw [coeff_loLegendreThreeSeries]; dsimp only
  have hsq : k * (k + 2) + 1 = (k + 1) * (k + 1) := by ring
  rw [hsq, Nat.sqrt_eq, sq]; simp

lemma coeff_loLegendreThreeSeries_sq_sub_one (R : Type*) [CommRing R] {j : ℕ} (hj : 1 ≤ j) :
    coeff (j ^ 2 - 1) (loLegendreThreeSeries R) = ((legendreSym 3 j * j : ℤ) : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hsq : (1 + k) ^ 2 - 1 = k * (k + 2) := by
    have : (1 + k) ^ 2 = k * (k + 2) + 1 := by ring
    omega
  rw [hsq, add_comm 1 k]
  exact coeff_loLegendreThreeSeries_mul_add_two R k

@[simp, grind =] lemma constantCoeff_loLegendreThreeSeries (R : Type*) [CommRing R] :
    constantCoeff (loLegendreThreeSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simpa using coeff_loLegendreThreeSeries_mul_add_two R 0

lemma coeff_loLegendreThreeSeries_eq_zero (R : Type*) [CommRing R] {n : ℕ}
    (hn : n ∉ Set.range fun k : ℕ ↦ k * (k + 2)) :
    coeff n (loLegendreThreeSeries R) = 0 := by
  rw [coeff_loLegendreThreeSeries]; dsimp only; split_ifs with hsq
  · exfalso; apply hn; set j := Nat.sqrt (n + 1)
    have hj1 : 1 ≤ j := by
      by_contra hlt; have hj0 : j = 0 := by omega
      rw [hj0] at hsq; omega
    refine ⟨j - 1, ?_⟩; dsimp only
    have hmul : (j - 1) * (j - 1 + 2) + 1 = j ^ 2 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj1
      rw [hm, add_comm 1 m, Nat.add_sub_cancel]; ring
    omega
  · rfl

lemma map_loLegendreThreeSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (loLegendreThreeSeries R) = loLegendreThreeSeries S := by
  ext n; rw [coeff_map, coeff_loLegendreThreeSeries, coeff_loLegendreThreeSeries]
  dsimp only; split_ifs <;> simp

private lemma mul_add_two_injective : Function.Injective fun k : ℕ ↦ k * (k + 2) :=
  (strictMono_nat_of_lt_succ fun k ↦ by nlinarith).injective

/-- Series expansion of `loLegendreThreeSeries R` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_loLegendreThreeSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦
        C ((legendreSym 3 (k + 1) * (k + 1) : ℤ) : R) * (X : R⟦X⟧) ^ (k * (k + 2)))
      (loLegendreThreeSeries R) := by
  simpa using hasSum_of_injective_coeff (f := loLegendreThreeSeries R) mul_add_two_injective
    fun n hn ↦ coeff_loLegendreThreeSeries_eq_zero R hn

/-- `tsum` representation of `loLegendreThreeSeries R` in `PowerSeries.WithPiTopology`. -/
theorem loLegendreThreeSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    loLegendreThreeSeries R =
      ∑' k : ℕ, C ((legendreSym 3 (k + 1) * (k + 1) : ℤ) : R) * (X : R⟦X⟧) ^ (k * (k + 2)) :=
  (hasSum_loLegendreThreeSeries R).tsum_eq.symm

/-- Identification `loLegendreThreeSeries R = expand 3 (loPsiOddSeries R)` in `R⟦X⟧`. -/
theorem loLegendreThreeSeries_eq_expand_three_loPsiOddSeries (R : Type*) [CommRing R] :
    loLegendreThreeSeries R = expand 3 (NeZero.ne 3) (loPsiOddSeries R) := by
  ext n; rw [coeff_loLegendreThreeSeries]; dsimp only
  set j := Nat.sqrt (n + 1)
  by_cases hd : 3 ∣ n
  · obtain ⟨q, rfl⟩ := hd; rw [coeff_expand_mul, coeff_loPsiOddSeries]; dsimp only
    split_ifs with hsq hmod
    · have hleg : legendreSym 3 (j : ℤ) = 1 := by
        rw [legendreSym.mod 3 (j : ℤ),
          show ((j : ℤ) % ((3 : ℕ) : ℤ)) = 1 by exact_mod_cast hmod]; decide
      rw [hleg, one_mul, Int.cast_natCast]
    · have hmod2 : j % 3 = 2 := by
        have : (j % 3) ^ 2 % 3 = 1 := by
          have := congrArg (· % 3) hsq; rw [Nat.pow_mod] at this; omega
        have hlt : j % 3 < 3 := Nat.mod_lt j (by decide)
        interval_cases j % 3 <;> simp_all
      have hleg : legendreSym 3 (j : ℤ) = -1 := by
        rw [legendreSym.mod 3 (j : ℤ),
          show ((j : ℤ) % ((3 : ℕ) : ℤ)) = 2 by exact_mod_cast hmod2]; decide
      rw [hleg, neg_one_mul, Int.cast_neg, Int.cast_natCast]
    · rfl
  · rw [coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hd]; split_ifs with hsq
    · have hmod3 : (j % 3) ^ 2 % 3 = (n + 1) % 3 := by
        have := congrArg (· % 3) hsq; rwa [Nat.pow_mod] at this
      have hj0 : j % 3 = 0 := by
        have hlt : j % 3 < 3 := Nat.mod_lt j (by decide)
        have hnd : n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hnd with h1 | h2 <;> interval_cases j % 3 <;> omega
      have hleg : legendreSym 3 (j : ℤ) = 0 := by
        rw [legendreSym.mod 3 (j : ℤ),
          show ((j : ℤ) % ((3 : ℕ) : ℤ)) = 0 by exact_mod_cast hj0]; decide
      rw [hleg, zero_mul, Int.cast_zero]
    · rfl

private lemma rescale_neg_one_expand_even {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0)
    (he : Even m) (f : R⟦X⟧) : rescale (-1) (expand m hm f) = expand m hm f := by
  ext n; rw [coeff_rescale]
  by_cases hd : m ∣ n
  · obtain ⟨k, rfl⟩ := hd; obtain ⟨r, rfl⟩ := he
    rw [(show Even ((r + r) * k) from ⟨r * k, by ring⟩).neg_one_pow, one_mul]
  · rw [coeff_expand_of_not_dvd m hm f hd, mul_zero]

private lemma rescale_neg_one_pentagonalSeries_mul_pentagonalSeries_mul_expand_four
    (R : Type*) [CommRing R] :
    rescale (-1) (pentagonalSeries R) * pentagonalSeries R *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set E4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  have hP := tprod_one_sub_odd_mul_expand_two (R := R)
  have hN := tprod_one_add_odd_mul_expand_two (R := R)
  calc rescale (-1) (pentagonalSeries R) * pentagonalSeries R * E4
      = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) * E2) *
          ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * E2) * E4 := by rw [hN, hP]
    _ = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * E4) * E2 ^ 2 := by ring
    _ = E2 ^ 3 := by
        rw [tprod_one_add_odd_mul_tprod_one_sub_odd,
          tprod_one_sub_four_add_two_mul_expand_four]; ring

/-- **Lemke Oliver's first eta-quotient identity**:
$E(X) E(X^4) = E(X^2) \psi(-X)$ in `R⟦X⟧`. -/
theorem pentagonalSeries_mul_expand_four_pentagonalSeries_eq (R : Type*) [CommRing R] :
    pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) * rescale (-1) (ramanujanPsi R) := by
  have hgauss := congrArg (rescale (-1 : R)) (pentagonalSeries_mul_ramanujanPsi (R := R))
  rw [map_mul, map_pow, rescale_neg_one_expand_even (NeZero.ne 2) ⟨1, rfl⟩] at hgauss
  refine ((isUnit_expand_pentagonalSeries R (NeZero.ne 2)).pow 2).mul_left_cancel ?_
  calc expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R))
      = (rescale (-1) (pentagonalSeries R) * rescale (-1) (ramanujanPsi R)) *
          (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by rw [hgauss]
    _ = (rescale (-1) (pentagonalSeries R) * pentagonalSeries R *
          expand 4 (NeZero.ne 4) (pentagonalSeries R)) * rescale (-1) (ramanujanPsi R) := by ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          (expand 2 (NeZero.ne 2) (pentagonalSeries R) * rescale (-1) (ramanujanPsi R)) := by
        rw [rescale_neg_one_pentagonalSeries_mul_pentagonalSeries_mul_expand_four]; ring

private lemma loPsiOddSeries_four_dissect_rec (R : Type*) [CommRing R] :
    loPsiOddSeries R = expand 4 (NeZero.ne 4) (sexticPentagonalSeries R) -
      (2 : ℕ) • (X * expand 4 (NeZero.ne 4) (loPsiOddSeries R)) := by
  ext n; rw [map_sub, map_nsmul, ← pow_one (X : R⟦X⟧), coeff_X_pow_mul']
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · obtain ⟨q, rfl⟩ : 4 ∣ n := Nat.dvd_of_mod_eq_zero h0
    have hrhs0 : (if 1 ≤ 4 * q then coeff (4 * q - 1) (expand 4 (NeZero.ne 4) (loPsiOddSeries R))
        else 0) = 0 := by
      split_ifs with hle
      · exact coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega)
      · rfl
    rw [hrhs0, smul_zero, sub_zero, coeff_expand_mul, coeff_loPsiOddSeries,
      coeff_sexticPentagonalSeries]; dsimp only
    rw [show 3 * (4 * q) + 1 = 12 * q + 1 by omega]
    set s := Nat.sqrt (12 * q + 1)
    split_ifs with hsq hm1 hm2 hm3
    · rfl
    · exfalso; apply hm2
      have : s % 2 = 1 := by
        have := congrArg (· % 2) hsq; rw [Nat.pow_mod] at this
        have hlt : s % 2 < 2 := Nat.mod_lt s (by decide)
        interval_cases s % 2 <;> omega
      omega
    · exfalso; apply hm1; omega
    · rfl
    · rfl
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
    rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), zero_sub]
    simp only [show 1 ≤ 4 * q + 1 by omega, ↓reduceIte, show 4 * q + 1 - 1 = 4 * q by omega,
      coeff_expand_mul, coeff_loPsiOddSeries]
    rw [show 3 * (4 * q + 1) + 1 = 4 * (3 * q + 1) by omega]
    set s := Nat.sqrt (4 * (3 * q + 1))
    set t := Nat.sqrt (3 * q + 1)
    by_cases ht : t ^ 2 = 3 * q + 1
    · have hs : s = 2 * t := by
        have h4 : 4 * (3 * q + 1) = (2 * t) * (2 * t) := by nlinarith
        dsimp only [s]; rw [h4, Nat.sqrt_eq]
      rw [hs, ite_eq_left (by nlinarith : (2 * t) ^ 2 = 4 * (3 * q + 1)), ite_eq_left ht]
      have ht_mod : t % 3 = 1 ∨ t % 3 = 2 := by
        have : (t % 3) ^ 2 % 3 = 1 := by
          have := congrArg (· % 3) ht; rw [Nat.pow_mod] at this; omega
        have hlt : t % 3 < 3 := Nat.mod_lt t (by decide)
        interval_cases t % 3 <;> simp_all
      rcases ht_mod with hm1 | hm2
      · rw [ite_eq_right (by omega : (2 * t) % 3 ≠ 1), ite_eq_left hm1, two_smul, Nat.cast_mul,
          Nat.cast_ofNat]; ring
      · rw [ite_eq_left (by omega : (2 * t) % 3 = 1), ite_eq_right (by omega : t % 3 ≠ 1),
          two_smul, Nat.cast_mul, Nat.cast_ofNat]; ring
    · have hns : s ^ 2 ≠ 4 * (3 * q + 1) := fun hsq ↦ ht <| by
        have hs_mod : s % 2 = 0 := by
          have : (s % 2) ^ 2 % 2 = 0 := by
            have := congrArg (· % 2) hsq; rw [Nat.pow_mod] at this; omega
          have hlt : s % 2 < 2 := Nat.mod_lt s (by decide)
          interval_cases s % 2 <;> omega
        obtain ⟨u, hu⟩ : 2 ∣ s := Nat.dvd_of_mod_eq_zero hs_mod
        have hu_sq : 3 * q + 1 = u * u := by nlinarith
        have htu : t = u := by dsimp only [t]; rw [hu_sq, Nat.sqrt_eq]
        nlinarith
      rw [ite_eq_right hns, ite_eq_right ht, smul_zero, neg_zero]
  · rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), zero_sub,
      ite_eq_left (by omega : 1 ≤ n), coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega),
      smul_zero, neg_zero, coeff_loPsiOddSeries]
    exact ite_eq_right fun hsq ↦ by
      have hm4 : (Nat.sqrt (3 * n + 1) % 4) ^ 2 % 4 = 3 := by
        have := congrArg (· % 4) hsq; rw [Nat.pow_mod] at this; omega
      have hlt : Nat.sqrt (3 * n + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases Nat.sqrt (3 * n + 1) % 4 <;> omega
  · rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), zero_sub,
      ite_eq_left (by omega : 1 ≤ n), coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega),
      smul_zero, neg_zero, coeff_loPsiOddSeries]
    exact ite_eq_right fun hsq ↦ by
      have hm4 : (Nat.sqrt (3 * n + 1) % 4) ^ 2 % 4 = 2 := by
        have := congrArg (· % 4) hsq; rw [Nat.pow_mod] at this; omega
      have hlt : Nat.sqrt (3 * n + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases Nat.sqrt (3 * n + 1) % 4 <;> omega

private lemma eq_zero_of_eq_neg_two_X_mul_expand_four {R : Type*} [CommRing R] {D : R⟦X⟧}
    (hD : D = -((2 : ℕ) • (X * expand 4 (NeZero.ne 4) D))) : D = 0 := by
  ext n; rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [hD, map_neg, map_nsmul, ← pow_one (X : R⟦X⟧), coeff_X_pow_mul']
    rcases n with _ | m
    · simp
    · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hd : 4 ∣ m
      · obtain ⟨q, rfl⟩ := hd; rw [coeff_expand_mul, ih q (by omega), smul_zero, neg_zero]
      · rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) D hd, smul_zero, neg_zero]

/-- **Lemke Oliver's second eta-quotient identity**:
$E(X)^2 E(X^4)^2 = E(X^2) \sum_{k \in \mathbb{Z}} (3k + 1) X^{3k^2 + 2k}$ in `R⟦X⟧`. -/
theorem pentagonalSeries_sq_mul_expand_four_sq_eq_expand_two_mul
    (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) * loPsiOddSeries R := by
  set E1 := pentagonalSeries R
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set E4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  set EN1 := rescale (-1) (pentagonalSeries R)
  set A : R⟦X⟧ := E2 * rescale (-1) (ramanujanPsi R) ^ 2
  have hsq1 : E1 ^ 2 * E4 ^ 2 = E2 * A := by
    have h1 := pentagonalSeries_mul_expand_four_pentagonalSeries_eq R
    calc E1 ^ 2 * E4 ^ 2 = (E1 * E4) ^ 2 := by ring
      _ = (E2 * rescale (-1) (ramanujanPsi R)) ^ 2 := by rw [h1]
      _ = E2 * A := by dsimp only [A]; ring
  rw [hsq1]; congr 1
  have hgauss_neg : EN1 * rescale (-1) (ramanujanPsi R) = E2 ^ 2 := by
    have h := congrArg (rescale (-1 : R)) (pentagonalSeries_mul_ramanujanPsi (R := R))
    rwa [map_mul, map_pow, rescale_neg_one_expand_even (NeZero.ne 2) ⟨1, rfl⟩] at h
  have hphi_neg : rescale (-1) (ramanujanPhi R) * E4 ^ 2 = A := by
    refine ((isUnit_rescale_pentagonalSeries R (-1)).pow 2).mul_left_cancel ?_
    have h5 := congrArg (rescale (-1 : R))
      (ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R))
    rw [map_mul, map_mul, map_pow, map_pow, map_pow,
      rescale_neg_one_expand_even (NeZero.ne 4) ⟨2, rfl⟩,
      rescale_neg_one_expand_even (NeZero.ne 2) ⟨1, rfl⟩] at h5
    calc EN1 ^ 2 * (rescale (-1) (ramanujanPhi R) * E4 ^ 2)
        = rescale (-1) (ramanujanPhi R) * EN1 ^ 2 * E4 ^ 2 := by ring
      _ = E2 * (E2 ^ 2) ^ 2 := by rw [h5]; ring
      _ = EN1 ^ 2 * A := by rw [← hgauss_neg]; dsimp only [A]; ring
  have hpsi2 : expand 2 (NeZero.ne 2) (ramanujanPsi R) * E1 ^ 2 = A := by
    refine (((isUnit_rescale_pentagonalSeries R (-1)).pow 2).mul
      ((isUnit_expand_pentagonalSeries R (NeZero.ne 4)).pow 2)).mul_left_cancel ?_
    have hg2 := congrArg (expand 2 (NeZero.ne 2)) (pentagonalSeries_mul_ramanujanPsi (R := R))
    rw [map_mul, map_pow, expand_expand_eq] at hg2
    calc (EN1 ^ 2 * E4 ^ 2) * (expand 2 (NeZero.ne 2) (ramanujanPsi R) * E1 ^ 2)
        = (EN1 * E1 * E4) ^ 2 * expand 2 (NeZero.ne 2) (ramanujanPsi R) := by ring
      _ = E2 ^ 5 * (E2 * expand 2 (NeZero.ne 2) (ramanujanPsi R)) := by
          rw [rescale_neg_one_pentagonalSeries_mul_pentagonalSeries_mul_expand_four]; ring
      _ = E2 * (E2 ^ 2) ^ 2 * E4 ^ 2 := by rw [hg2]; ring
      _ = (EN1 ^ 2 * E4 ^ 2) * A := by rw [← hgauss_neg]; dsimp only [A]; ring
  have hpsi8 : expand 8 (NeZero.ne 8) (ramanujanPsi R) * E4 ^ 2 = expand 4 (NeZero.ne 4) A := by
    have h := congrArg (expand 4 (NeZero.ne 4)) hpsi2
    rwa [map_mul, map_pow, expand_expand_eq] at h
  have hA_rec : A = expand 4 (NeZero.ne 4) (sexticPentagonalSeries R) -
      (2 : ℕ) • (X * expand 4 (NeZero.ne 4) A) := by
    have hphi_dis := congrArg (rescale (-1 : R)) (ramanujanPhi_eq_expand_four_add (R := R))
    rw [map_add, rescale_neg_one_expand_even (NeZero.ne 4) ⟨2, rfl⟩, map_nsmul, map_mul,
      rescale_X, map_neg, map_one, neg_one_mul,
      rescale_neg_one_expand_even (NeZero.ne 8) ⟨4, rfl⟩, neg_mul, smul_neg, ← sub_eq_add_neg]
      at hphi_dis
    have hS6_4 := congrArg (expand 4 (NeZero.ne 4))
      (ramanujanPhi_mul_pentagonalSeries_sq_eq_sexticPentagonalSeries R)
    rw [map_mul, map_pow] at hS6_4
    calc A = rescale (-1) (ramanujanPhi R) * E4 ^ 2 := hphi_neg.symm
      _ = expand 4 (NeZero.ne 4) (ramanujanPhi R) * E4 ^ 2 -
            (2 : ℕ) • (X * (expand 8 (NeZero.ne 8) (ramanujanPsi R) * E4 ^ 2)) := by
          rw [hphi_dis, sub_mul, smul_mul_assoc, mul_assoc]
      _ = expand 4 (NeZero.ne 4) (sexticPentagonalSeries R) -
            (2 : ℕ) • (X * expand 4 (NeZero.ne 4) A) := by
          rw [← hS6_4, hpsi8]
  have hD : A - loPsiOddSeries R =
      -((2 : ℕ) • (X * expand 4 (NeZero.ne 4) (A - loPsiOddSeries R))) := by
    conv_lhs => rw [hA_rec, loPsiOddSeries_four_dissect_rec R]
    rw [map_sub, mul_sub, smul_sub]; ext n; simp only [map_sub, map_neg]; ring
  exact sub_eq_zero.mp (eq_zero_of_eq_neg_two_X_mul_expand_four hD)

/-- `tsum` form of `PowerSeries.pentagonalSeries_sq_mul_expand_four_sq_eq_expand_two_mul`. -/
theorem pentagonalSeries_sq_mul_expand_four_sq_eq_expand_two_mul_tsum
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        ∑' k : ℤ, C ((3 * k + 1 : ℤ) : R) * (X : R⟦X⟧) ^ (3 * k ^ 2 + 2 * k).natAbs := by
  rw [← loPsiOddSeries_eq_tsum, pentagonalSeries_sq_mul_expand_four_sq_eq_expand_two_mul]

/-- Characteristic-free Legendre-symbol eta-quotient identity:
$E(X^3)^2 E(X^{12})^2 = E(X^6) \sum_{j = 1}^{\infty} \left(\frac{j}{3}\right) j X^{j^2 - 1}$. -/
theorem expand_three_pentagonalSeries_sq_mul_expand_twelve_sq_eq_mul
    (R : Type*) [CommRing R] :
    expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) * loLegendreThreeSeries R := by
  have h := congrArg (expand 3 (NeZero.ne 3))
    (pentagonalSeries_sq_mul_expand_four_sq_eq_expand_two_mul R)
  rw [map_mul, map_pow, map_pow, expand_expand_eq, map_mul, expand_expand_eq,
    ← loLegendreThreeSeries_eq_expand_three_loPsiOddSeries] at h
  exact h

/-- **Lemke Oliver's Legendre-symbol eta-quotient identity (`tsum` form)**: over any Hausdorff
topological commutative ring `R`,
$E(X^3)^2 E(X^{12})^2 = E(X^6) \sum'_{k = 0}^{\infty} \left(\frac{k+1}{3}\right)(k+1) X^{k(k+2)}$.
-/
theorem expand_three_pentagonalSeries_sq_mul_expand_twelve_sq_eq
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        ∑' k : ℕ, C ((legendreSym 3 (k + 1) * (k + 1) : ℤ) : R) * (X : R⟦X⟧) ^ (k * (k + 2)) := by
  rw [← loLegendreThreeSeries_eq_tsum,
    expand_three_pentagonalSeries_sq_mul_expand_twelve_sq_eq_mul]

end XThetaAndLO

/-! ### Part 3: Eta-Product of `xThetaSeries`, $3$-Dissection of $\varphi$, and $\varphi^4$ -/

section EtaAndPhiFour

/-- **Eta-product identity for $X(q)$**: over any commutative ring `R`,
$X(X) E(X) E(X^4) E(X^6) = E(X^2)^2 E(X^3) E(X^{12})$ in `R⟦X⟧`. -/
theorem xThetaSeries_mul_pentagonalSeries_eta (R : Type*) [CommRing R] :
    xThetaSeries R * pentagonalSeries R *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hx_tprod : xThetaSeries R =
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (6 * n + 5))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (6 * n + 1))) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
    have hquad := tsum_pow_quadratic_eq_tprod (R := R) (l := 2) (s := 1) two_pos one_pos
    have hL : (∑' g : ℤ, (X : R⟦X⟧) ^ Int.toNat ((1 : ℕ) * g ^ 2 + (2 : ℕ) * g * (g + 1))) =
        xThetaSeries R := by
      rw [xThetaSeries_eq_tsum]; refine tsum_congr fun g ↦ ?_; congr 1
      have hZ : ((1 : ℕ) : ℤ) * g ^ 2 + ((2 : ℕ) : ℤ) * g * (g + 1) =
          ((3 * g ^ 2 + 2 * g).natAbs : ℤ) := by
        rw [natCast_xExp g]; push_cast; ring
      rw [hZ, Int.toNat_natCast]
    rw [hL] at hquad; rw [hquad]; congr 2
    · exact tprod_congr fun n ↦ by congr 2; omega
    · exact tprod_congr fun n ↦ by congr 2; omega
  have hsplit := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3)
    (g := fun m : ℕ ↦ 1 + (X : R⟦X⟧) ^ (2 * m + 1)) fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [add_sub_cancel_left]; exact pow_dvd_pow (X : R⟦X⟧) (by omega)⟩
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsplit
  have hodd_eta : (∏' m : ℕ, (1 + (X : R⟦X⟧) ^ (2 * m + 1))) *
      pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := by
    have hP := (tprod_one_sub_odd_mul_expand_two (R := R)).symm
    calc (∏' m : ℕ, (1 + (X : R⟦X⟧) ^ (2 * m + 1))) *
            pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R)
        = ((∏' m : ℕ, (1 + (X : R⟦X⟧) ^ (2 * m + 1))) *
            (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
            expand 4 (NeZero.ne 4) (pentagonalSeries R)) *
            expand 2 (NeZero.ne 2) (pentagonalSeries R) := by nth_rw 1 [hP]; ring
      _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := by
          rw [tprod_one_add_odd_mul_tprod_one_sub_odd,
            tprod_one_sub_four_add_two_mul_expand_four, sq]
  have hodd_eta3 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (6 * n + 3))) *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) *
      expand 12 (NeZero.ne 12) (pentagonalSeries R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by
    have hm : Multipliable fun m : ℕ ↦ 1 + (X : R⟦X⟧) ^ (2 * m + 1) := by
      have hc : (fun m : ℕ ↦ 1 + (X : R⟦X⟧) ^ (2 * m + 1)) =
          fun m : ℕ ↦ 1 + (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 2) ^ m := by
        funext m; rw [← pow_mul, ← pow_succ', add_comm 1]
      rw [hc]; exact multipliable_one_add_mul_pow X (by simp)
    have h3 := congrArg (expand 3 (NeZero.ne 3)) hodd_eta
    rw [map_mul, map_mul, expand_expand_eq, map_pow, expand_expand_eq, expand_tprod hm] at h3
    rw [← h3]; congr 3; funext n
    rw [map_add, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega
  set W : R⟦X⟧ := ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (6 * n + 3))
  have hW_unit : IsUnit W := by
    have hW_eq : W = ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ 3 * ((X : R⟦X⟧) ^ 6) ^ n) :=
      tprod_congr fun n ↦ by rw [← pow_mul, ← pow_add, add_comm 3]
    rw [hW_eq]; exact isUnit_tprod_one_add_mul_pow (by simp) (by simp)
  refine hW_unit.mul_left_cancel ?_
  have hs0 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (3 * n + 0) + 1))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (6 * n + 1)) := tprod_congr fun n ↦ by congr 2; omega
  have hs1 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (3 * n + 1) + 1))) = W :=
    tprod_congr fun n ↦ by congr 2; omega
  have hs2 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (3 * n + 2) + 1))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (6 * n + 5)) := tprod_congr fun n ↦ by congr 2; omega
  rw [hs0, hs1, hs2] at hsplit
  calc W * (xThetaSeries R * pentagonalSeries R *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R))
      = (((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (6 * n + 1))) * W *
          (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (6 * n + 5)))) *
          pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R)) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by rw [hx_tprod]; ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          (W * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R)) := by
        rw [← hsplit, hodd_eta, ← hodd_eta3]
    _ = W * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R)) := by ring

/-- **$3$-dissection of Ramanujan's $\varphi(X)$**: over any commutative ring `R`,
$\varphi(X) = \varphi(X^9) + 2 X \, X(X^3)$ in `R⟦X⟧`. -/
theorem ramanujanPhi_eq_expand_nine_add (R : Type*) [CommRing R] :
    ramanujanPhi R = expand 9 (NeZero.ne 9) (ramanujanPhi R) +
      (2 : ℕ) • (X * expand 3 (NeZero.ne 3) (xThetaSeries R)) := by
  ext n; rw [map_add, map_nsmul, ← pow_one (X : R⟦X⟧), coeff_X_pow_mul']
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hsq : IsSquare n
    · obtain ⟨m, rfl⟩ := hsq
      have hm0 : m ≠ 0 := fun h ↦ hn0 (by simp [h])
      rw [← sq, coeff_ramanujanPhi_sq R hm0]
      by_cases hm3 : 3 ∣ m
      · obtain ⟨k, rfl⟩ := hm3
        have hk0 : k ≠ 0 := fun h ↦ hm0 (by simp [h])
        have hkpos : 1 ≤ 9 * k ^ 2 := by
          have : 1 ≤ k := Nat.pos_of_ne_zero hk0
          nlinarith
        rw [show (3 * k) ^ 2 = 9 * k ^ 2 by ring, coeff_expand_mul, coeff_ramanujanPhi_sq R hk0,
          ite_eq_left hkpos, coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ (by omega),
          smul_zero, add_zero]
      · have hm_sq : (m ^ 2) % 3 = 1 := by
          have hrem : m % 3 = 1 ∨ m % 3 = 2 := by omega
          rcases hrem with h1 | h2 <;> [rw [Nat.pow_mod, h1]; rw [Nat.pow_mod, h2]]
        obtain ⟨q, hq⟩ : 3 ∣ m ^ 2 - 1 := by omega
        have hn9 : ¬ (9 ∣ m ^ 2) := fun ⟨t, ht⟩ ↦ hm3 (by
          have : 3 ∣ m * m := ⟨3 * t, by linarith⟩
          exact (Nat.prime_three.dvd_mul.mp this).elim id id)
        have hmpos : 1 ≤ m ^ 2 := by
          have : 1 ≤ m := Nat.pos_of_ne_zero hm0
          nlinarith
        have h3q : 3 * q + 1 = m * m := by
          have : m ^ 2 = m * m := sq m
          omega
        rw [coeff_expand_of_not_dvd 9 (NeZero.ne 9) _ hn9, zero_add, ite_eq_left hmpos, hq,
          coeff_expand_mul, coeff_xThetaSeries, h3q, Nat.sqrt_eq,
          ite_eq_left (sq m), two_smul, one_add_one_eq_two]
    · rw [coeff_ramanujanPhi_eq_zero R hsq]
      have h1 : coeff n (expand 9 (NeZero.ne 9) (ramanujanPhi R)) = 0 := by
        by_cases hd : 9 ∣ n
        · obtain ⟨q, rfl⟩ := hd; rw [coeff_expand_mul]
          exact coeff_ramanujanPhi_eq_zero R fun ⟨a, ha⟩ ↦ hsq ⟨3 * a, by linarith⟩
        · exact coeff_expand_of_not_dvd 9 (NeZero.ne 9) _ hd
      have h2 : (if 1 ≤ n then coeff (n - 1) (expand 3 (NeZero.ne 3) (xThetaSeries R)) else 0) =
          0 := by
        split_ifs with hle
        · by_cases hd : 3 ∣ n - 1
          · obtain ⟨q, hq⟩ := hd; rw [hq, coeff_expand_mul, coeff_xThetaSeries,
              show 3 * q + 1 = n by omega]
            exact ite_eq_right fun hs ↦ hsq ((isSquare_nat_iff_sqrt_sq n).mpr hs)
          · exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hd
        · rfl
      rw [h1, h2, smul_zero, add_zero]

/-- Residue-`0` component of the $3$-dissection of $\varphi(X)$:
`dissect 3 0 (ramanujanPhi R) = expand 3 (ramanujanPhi R)`. -/
theorem dissect_three_zero_ramanujanPhi (R : Type*) [CommRing R] :
    dissect 3 0 (ramanujanPhi R) = expand 3 (NeZero.ne 3) (ramanujanPhi R) := by
  conv_lhs => rw [ramanujanPhi_eq_expand_nine_add R]
  rw [show expand 9 (NeZero.ne 9) (ramanujanPhi R) =
      expand 3 (NeZero.ne 3) (expand 3 (NeZero.ne 3) (ramanujanPhi R)) by rw [expand_expand_eq],
    dissect_add, dissect_expand_zero, show (2 : ℕ) • (X * expand 3 (NeZero.ne 3) (xThetaSeries R)) =
      C (2 : R) * (X * expand 3 (NeZero.ne 3) (xThetaSeries R)) by
      rw [two_smul, show (2 : R) = 1 + 1 from one_add_one_eq_two.symm, map_add, map_one]; ring,
    dissect_C_mul, dissect_mul_expand (NeZero.ne 3) (by decide)]
  have hx0 : dissect 3 0 (X : R⟦X⟧) = 0 := by
    ext n; rw [coeff_dissect, add_zero, map_zero, coeff_X]; split_ifs <;> first | rfl | omega
  rw [hx0, zero_mul, mul_zero, add_zero]

/-- Residue-`1` component of the $3$-dissection of $\varphi(X)$:
`dissect 3 1 (ramanujanPhi R) = 2 • xThetaSeries R`. -/
theorem dissect_three_one_ramanujanPhi (R : Type*) [CommRing R] :
    dissect 3 1 (ramanujanPhi R) = (2 : ℕ) • xThetaSeries R := by
  conv_lhs => rw [ramanujanPhi_eq_expand_nine_add R]
  rw [show expand 9 (NeZero.ne 9) (ramanujanPhi R) =
      expand 3 (NeZero.ne 3) (expand 3 (NeZero.ne 3) (ramanujanPhi R)) by rw [expand_expand_eq],
    dissect_add, dissect_expand_of_pos_of_lt (NeZero.ne 3) one_pos (by decide), zero_add,
    show (2 : ℕ) • (X * expand 3 (NeZero.ne 3) (xThetaSeries R)) =
      C (2 : R) * (X * expand 3 (NeZero.ne 3) (xThetaSeries R)) by
      rw [two_smul, show (2 : R) = 1 + 1 from one_add_one_eq_two.symm, map_add, map_one]; ring,
    dissect_C_mul, dissect_mul_expand (NeZero.ne 3) (by decide)]
  have hx1 : dissect 3 1 (X : R⟦X⟧) = 1 := by
    ext n; rw [coeff_dissect, coeff_X, coeff_one]; split_ifs <;> first | rfl | omega
  rw [hx1, one_mul, two_smul, show (2 : R) = 1 + 1 from one_add_one_eq_two.symm, map_add, map_one]
  ring

/-- Residue-`2` component of the $3$-dissection of $\varphi(X)$:
`dissect 3 2 (ramanujanPhi R) = 0`. -/
theorem dissect_three_two_ramanujanPhi (R : Type*) [CommRing R] :
    dissect 3 2 (ramanujanPhi R) = 0 := by
  conv_lhs => rw [ramanujanPhi_eq_expand_nine_add R]
  rw [show expand 9 (NeZero.ne 9) (ramanujanPhi R) =
      expand 3 (NeZero.ne 3) (expand 3 (NeZero.ne 3) (ramanujanPhi R)) by rw [expand_expand_eq],
    dissect_add, dissect_expand_of_pos_of_lt (NeZero.ne 3) two_pos (by decide), zero_add,
    show (2 : ℕ) • (X * expand 3 (NeZero.ne 3) (xThetaSeries R)) =
      C (2 : R) * (X * expand 3 (NeZero.ne 3) (xThetaSeries R)) by
      rw [two_smul, show (2 : R) = 1 + 1 from one_add_one_eq_two.symm, map_add, map_one]; ring,
    dissect_C_mul, dissect_mul_expand (NeZero.ne 3) (by decide)]
  have hx2 : dissect 3 2 (X : R⟦X⟧) = 0 := by
    ext n; rw [coeff_dissect, map_zero, coeff_X]; split_ifs <;> first | rfl | omega
  rw [hx2, zero_mul, mul_zero]

end EtaAndPhiFour

/-! ### Part 4: Concrete Low-Degree Coefficient Witnesses -/

section LowCoeffWitnesses

/-- Non-vacuity witness: the first six coefficients of `xThetaSeries R` are `1, 1, 0, 0, 0, 1`. -/
theorem xThetaSeries_low_coeffs (R : Type*) [Semiring R] :
    coeff 0 (xThetaSeries R) = 1 ∧ coeff 1 (xThetaSeries R) = 1 ∧
      coeff 2 (xThetaSeries R) = 0 ∧ coeff 3 (xThetaSeries R) = 0 ∧
      coeff 4 (xThetaSeries R) = 0 ∧ coeff 5 (xThetaSeries R) = 1 := by
  refine ⟨by simp, by simpa using coeff_xThetaSeries_exp R (-1),
    coeff_xThetaSeries_eq_zero R fun ⟨k, hk⟩ ↦ ?_,
    coeff_xThetaSeries_eq_zero R fun ⟨k, hk⟩ ↦ ?_,
    coeff_xThetaSeries_eq_zero R fun ⟨k, hk⟩ ↦ ?_,
    by simpa using coeff_xThetaSeries_exp R 1⟩
  all_goals
    dsimp only at hk; have hZ := natCast_xExp k; rw [hk] at hZ; push_cast at hZ
    rcases le_or_gt k (-2) with h | h
    · nlinarith
    · rcases le_or_gt 2 k with h2 | h2
      · nlinarith
      · have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
        rcases hk_cases with rfl | rfl | rfl <;> norm_num at hZ

/-- Non-vacuity witness: the first five coefficients of `sexticPentagonalSeries R` are
`1, 0, -5, 0, 7`. -/
theorem sexticPentagonalSeries_low_coeffs (R : Type*) [CommRing R] :
    coeff 0 (sexticPentagonalSeries R) = 1 ∧ coeff 1 (sexticPentagonalSeries R) = 0 ∧
      coeff 2 (sexticPentagonalSeries R) = -5 ∧ coeff 3 (sexticPentagonalSeries R) = 0 ∧
      coeff 4 (sexticPentagonalSeries R) = 7 := by
  refine ⟨by simp, coeff_sexticPentagonalSeries_eq_zero R fun ⟨k, hk⟩ ↦ ?_,
    by simpa using coeff_sexticPentagonalSeries_exp R (-1),
    coeff_sexticPentagonalSeries_eq_zero R fun ⟨k, hk⟩ ↦ ?_,
    by simpa using coeff_sexticPentagonalSeries_exp R 1⟩
  all_goals
    dsimp only at hk; have hp := two_mul_natCast_pentagonal_neg k
    have hZ : ((3 * k ^ 2 + k).natAbs : ℤ) = 3 * k ^ 2 + k := by
      rw [natAbs_three_sq_add_eq]; push_cast; linarith
    rw [hk] at hZ; push_cast at hZ
    rcases le_or_gt k (-2) with h | h
    · nlinarith
    · rcases le_or_gt 2 k with h2 | h2
      · nlinarith
      · have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
        rcases hk_cases with rfl | rfl | rfl <;> norm_num at hZ

/-- Non-vacuity witness: the first six coefficients of `loPsiOddSeries R` are
`1, -2, 0, 0, 0, 4`. -/
theorem loPsiOddSeries_low_coeffs (R : Type*) [CommRing R] :
    coeff 0 (loPsiOddSeries R) = 1 ∧ coeff 1 (loPsiOddSeries R) = -2 ∧
      coeff 2 (loPsiOddSeries R) = 0 ∧ coeff 3 (loPsiOddSeries R) = 0 ∧
      coeff 4 (loPsiOddSeries R) = 0 ∧ coeff 5 (loPsiOddSeries R) = 4 := by
  refine ⟨by simp, by simpa using coeff_loPsiOddSeries_exp R (-1),
    coeff_loPsiOddSeries_eq_zero R fun ⟨k, hk⟩ ↦ ?_,
    coeff_loPsiOddSeries_eq_zero R fun ⟨k, hk⟩ ↦ ?_,
    coeff_loPsiOddSeries_eq_zero R fun ⟨k, hk⟩ ↦ ?_,
    by simpa using coeff_loPsiOddSeries_exp R 1⟩
  all_goals
    dsimp only at hk; have hZ := natCast_xExp k; rw [hk] at hZ; push_cast at hZ
    rcases le_or_gt k (-2) with h | h
    · nlinarith
    · rcases le_or_gt 2 k with h2 | h2
      · nlinarith
      · have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
        rcases hk_cases with rfl | rfl | rfl <;> norm_num at hZ

/-- Non-vacuity witness: key low-degree coefficients of `loLegendreThreeSeries R` at
$k(k + 2) \in \{0, 3, 8, 15\}$ are `1, -2, 0, 4`. -/
theorem loLegendreThreeSeries_low_coeffs (R : Type*) [CommRing R] :
    coeff 0 (loLegendreThreeSeries R) = 1 ∧ coeff 3 (loLegendreThreeSeries R) = -2 ∧
      coeff 8 (loLegendreThreeSeries R) = 0 ∧ coeff 15 (loLegendreThreeSeries R) = 4 := by
  have h1 := coeff_loLegendreThreeSeries_mul_add_two R 1
  have h2 := coeff_loLegendreThreeSeries_mul_add_two R 2
  have h3 := coeff_loLegendreThreeSeries_mul_add_two R 3
  have l2 : legendreSym 3 2 = -1 := by decide
  have l3 : legendreSym 3 3 = 0 := by decide
  have l4 : legendreSym 3 4 = 1 := by decide
  refine ⟨by simp, by simpa [l2] using h1,
    by simpa [l3] using h2, by simpa [l4] using h3⟩

end LowCoeffWitnesses

end PowerSeries
