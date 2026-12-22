module

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Data.ZMod.Basic

import PaperLib.RingTheory.PowerSeries.FrobeniusVerschiebung
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Prime-Power Congruences and $2$- and $3$-Dissections of Pentagonal Products

Reusable congruence and dissection machinery for Euler's pentagonal series
`PowerSeries.pentagonalSeries R` (`f_k := (X^k; X^k)_\infty`) over arbitrary commutative rings
`R` and modular quotient rings `(ZMod d)⟦X⟧`:

1. **Freshman's Dream lifting and prime-power binomial truncation**:
   for any prime `p`, `k ≥ 1`, and `m ≠ 0`,
   `C ((p ^ k : ℕ) : R) ∣ (f_m) ^ (p ^ k) - (f_{p * m}) ^ (p ^ (k - 1))`,
   yielding exact equalities `(expand m hm (pentagonalSeries (ZMod d))) ^ (p ^ k) = ...` whenever
   `d ∣ p ^ k`, together with prime-power divisibility `p ^ (m + d) ∣ M.choose r * p ^ r` and
   truncated binomial expansion `(x - (p : ℕ) • y) ^ M` modulo `p ^ (m + d)`.
2. **Exact $2$-dissection of $f_1^2$**:
   the denominator-free and `Ring.inverse` forms of
   $f_1^2 = f_2 f_8^5 f_4^{-2} f_{16}^{-2} - 2 X f_2 f_{16}^2 f_8^{-1}$.
3. **Exact $3$-dissection of $f_1^2 / f_2$**:
   identifying $f_1^2 / f_2 = \varphi(-X)$ with $d(X^3) - 2 X g(X^3)$, where
   $d(X) = f_3^2 / f_6$ and $g(X) = f_1 f_6^2 / (f_2 f_3)$.

## Main declarations

- `PowerSeries.C_dvd_iff_forall_coeff_dvd`, `PowerSeries.pow_prime_sub_pow_prime_of_dvd`,
  `PowerSeries.C_prime_pow_dvd_pow_sub_expand_pow`,
  `PowerSeries.C_prime_pow_dvd_pentagonalSeries_pow`,
  `PowerSeries.expand_pentagonalSeries_pow_eq_zmod`,
  `Nat.prime_pow_dvd_choose_mul_pow`, `PowerSeries.sub_nsmul_pow_eq_sum_range_of_dvd`.
- `PowerSeries.pentagonalSeries_sq_eq_rescale_neg_one_ramanujanPhi_mul`,
  `PowerSeries.pentagonalSeries_sq_mul_expand_four_eight_sixteen`,
  `PowerSeries.pentagonalSeries_sq_eq_dissect_two`.
- `PowerSeries.gDissectSeries`, `PowerSeries.gDissectSeries_mul_expand`,
  `PowerSeries.pentagonalSeries_sq_mul_inverse_eq_dissect_three`.

## References

* G. Kavya Keerthana, S. Ananya, Ranganatha D, *Congruences modulo powers of 2 and 3 for
  overpartition $k$-tuples*, arXiv:2509.17705 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-- Prime-power divisibility bound for binomial coefficients: if `p` is prime, `p ^ m ∣ M`,
`1 ≤ r`, and `d + r.factorization p ≤ r`, then `p ^ (m + d) ∣ M.choose r * p ^ r`. -/
theorem prime_pow_dvd_choose_mul_pow {p : ℕ} (hp : p.Prime) {m M d r : ℕ}
    (hm : p ^ m ∣ M) (hr : 1 ≤ r) (hd : d + r.factorization p ≤ r) :
    p ^ (m + d) ∣ M.choose r * p ^ r := by
  rcases eq_or_ne M 0 with rfl | hM0
  · rw [Nat.choose_eq_zero_of_lt hr, zero_mul]
    exact dvd_zero _
  · set v := r.factorization p
    have hr0 : r ≠ 0 := by omega
    have hmul : r * M.choose r = M * (M - 1).choose (r - 1) := by
      have hm1 : M - 1 + 1 = M := Nat.sub_add_cancel (Nat.pos_of_ne_zero hM0)
      have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
      have h := Nat.add_one_mul_choose_eq (M - 1) (r - 1)
      rw [hm1, hr1] at h
      simpa [mul_comm] using h.symm
    have hpm_rm : p ^ m ∣ r * M.choose r := hmul ▸ dvd_mul_of_dvd_left hm _
    have hord : p ^ v * (ordCompl[p] r) = r := Nat.ordProj_mul_ordCompl_eq_self r p
    have hcop : Nat.Coprime (p ^ m) (ordCompl[p] r) :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hr0)).pow_left m
    have hpm_vc : p ^ m ∣ p ^ v * M.choose r := by
      nth_rw 1 [← hord] at hpm_rm
      rw [mul_comm (p ^ v), mul_assoc] at hpm_rm
      exact hcop.dvd_of_dvd_mul_left hpm_rm
    have hdv1 : p ^ (v + (m + d)) ∣ p ^ (m + r) :=
      Nat.pow_dvd_pow p (by omega)
    have hdv2 : p ^ (m + r) ∣ p ^ v * (M.choose r * p ^ r) := by
      rw [pow_add, ← mul_assoc (p ^ v)]
      exact mul_dvd_mul_right hpm_vc (p ^ r)
    rw [pow_add] at hdv1
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos v)).mp (hdv1.trans hdv2)

/-- Specialization of `Nat.prime_pow_dvd_choose_mul_pow` at `p = 2, d = 1` for `1 ≤ r`. -/
theorem two_pow_dvd_choose_mul_pow_of_ge_one {m M r : ℕ} (hm : 2 ^ m ∣ M) (hr : 1 ≤ r) :
    2 ^ (m + 1) ∣ M.choose r * 2 ^ r := by
  refine prime_pow_dvd_choose_mul_pow Nat.prime_two hm hr ?_
  have hpow : r.factorization 2 < 2 ^ r.factorization 2 := Nat.lt_pow_self Nat.one_lt_two
  have hdvd : 2 ^ r.factorization 2 ≤ r :=
    Nat.le_of_dvd (by omega) (Nat.ordProj_dvd r 2)
  omega

/-- Specialization of `Nat.prime_pow_dvd_choose_mul_pow` at `p = 2, d = 2` for `3 ≤ r`. -/
theorem two_pow_dvd_choose_mul_pow_of_ge_three {m M r : ℕ} (hm : 2 ^ m ∣ M) (hr : 3 ≤ r) :
    2 ^ (m + 2) ∣ M.choose r * 2 ^ r := by
  refine prime_pow_dvd_choose_mul_pow Nat.prime_two hm (by omega) ?_
  set v := r.factorization 2
  have hdvd : 2 ^ v ≤ r := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd r 2)
  rcases Nat.lt_or_ge v 2 with hv | hv
  · omega
  · have h2v : ∀ w : ℕ, 2 ≤ w → w + 2 ≤ 2 ^ w := fun w hw ↦ by
      induction w with
      | zero => omega
      | succ k ih =>
        rcases eq_or_ne k 1 with rfl | hk1
        · decide
        · have hk2 : 2 ≤ k := by omega
          have := ih hk2
          rw [pow_succ]; omega
    have := h2v v hv
    omega

/-- Specialization of `Nat.prime_pow_dvd_choose_mul_pow` at `p = 2, d = 4` for `5 ≤ r`. -/
theorem two_pow_dvd_choose_mul_pow_of_ge_five {m M r : ℕ} (hm : 2 ^ m ∣ M) (hr : 5 ≤ r) :
    2 ^ (m + 4) ∣ M.choose r * 2 ^ r := by
  refine prime_pow_dvd_choose_mul_pow Nat.prime_two hm (by omega) ?_
  set v := r.factorization 2
  have hord : 2 ^ v ∣ r := Nat.ordProj_dvd r 2
  have hdvd : 2 ^ v ≤ r := Nat.le_of_dvd (by omega) hord
  rcases Nat.lt_or_ge v 3 with hv | hv
  · interval_cases v
    · omega
    · omega
    · obtain ⟨q, hq⟩ := hord
      have hq2 : 2 ≤ q := by nlinarith
      omega
  · have h2v : ∀ w : ℕ, 3 ≤ w → w + 4 ≤ 2 ^ w := fun w hw ↦ by
      induction w with
      | zero => omega
      | succ k ih =>
        rcases eq_or_ne k 2 with rfl | hk2
        · decide
        · have hk3 : 3 ≤ k := by omega
          have := ih hk3
          rw [pow_succ]; omega
    have := h2v v hv
    omega

/-- Specialization of `Nat.prime_pow_dvd_choose_mul_pow` at `p = 3, d = 2` for `2 ≤ r`. -/
theorem three_pow_dvd_choose_mul_pow_of_ge_two {m M r : ℕ} (hm : 3 ^ m ∣ M) (hr : 2 ≤ r) :
    3 ^ (m + 2) ∣ M.choose r * 3 ^ r := by
  refine prime_pow_dvd_choose_mul_pow Nat.prime_three hm (by omega) ?_
  set v := r.factorization 3
  have hdvd : 3 ^ v ≤ r := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd r 3)
  rcases Nat.lt_or_ge v 1 with hv | hv
  · omega
  · have h3v : ∀ w : ℕ, 1 ≤ w → w + 2 ≤ 3 ^ w := fun w hw ↦ by
      induction w with
      | zero => omega
      | succ k ih =>
        rcases eq_or_ne k 0 with rfl | hk0
        · decide
        · have hk1 : 1 ≤ k := by omega
          have := ih hk1
          rw [pow_succ]; omega
    have := h3v v hv
    omega

end Nat

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Part 1: Freshman's Dream Lifting and Truncated Binomial Expansion -/

section FreshmanDream

private lemma map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

/-- A formal power series `f : R⟦X⟧` is divisible by `C a` if and only if `a` divides every
coefficient of `f`. -/
theorem C_dvd_iff_forall_coeff_dvd {R : Type*} [CommRing R] (a : R) (f : R⟦X⟧) :
    C a ∣ f ↔ ∀ n : ℕ, a ∣ f.coeff n := by
  refine ⟨fun ⟨g, hg⟩ n ↦ ⟨g.coeff n, by rw [hg, coeff_C_mul]⟩, fun h ↦ ?_⟩
  classical
  refine ⟨mk fun n ↦ Classical.choose (h n), ?_⟩
  ext n; rw [coeff_C_mul, coeff_mk, ← Classical.choose_spec (h n)]

private lemma prime_dvd_choose_of_pos_of_lt {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ p.choose k := by
  have h1 : k * p.choose k = p * (p - 1).choose (k - 1) := by
    have h := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
    rw [Nat.sub_add_cancel hp.pos, Nat.sub_add_cancel hk0] at h
    simpa [mul_comm] using h.symm
  have hdvd : p ∣ k * p.choose k := ⟨(p - 1).choose (k - 1), h1⟩
  have hnot : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hk0 hkp
  exact (hp.dvd_mul.mp hdvd).resolve_left hnot

/-- Hensel/Freshman lifting in any commutative ring `S`: if `p` is prime, `1 ≤ k`, and
`((p ^ k : ℕ) : S) ∣ a - b`, then `((p ^ (k + 1) : ℕ) : S) ∣ a ^ p - b ^ p`. -/
theorem pow_prime_sub_pow_prime_of_dvd {S : Type*} [CommRing S] {p : ℕ} (hp : p.Prime)
    {k : ℕ} (hk : 1 ≤ k) {a b : S} (h : ((p ^ k : ℕ) : S) ∣ a - b) :
    ((p ^ (k + 1) : ℕ) : S) ∣ a ^ p - b ^ p := by
  obtain ⟨c, hc⟩ := h
  have ha : a = ((p ^ k : ℕ) : S) * c + b := by linear_combination hc
  rw [ha, add_pow, Finset.sum_range_succ', Nat.sub_zero, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, one_mul, mul_one, add_sub_cancel_right]
  refine Finset.dvd_sum fun r hr ↦ ?_
  have hrp : r < p := Finset.mem_range.mp hr
  rcases eq_or_ne (r + 1) p with hr1 | hr1
  · rw [hr1, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one, mul_pow,
      ← Nat.cast_pow, ← pow_mul]
    have hle : k + 1 ≤ k * p := by nlinarith [hp.two_le]
    exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast (Nat.pow_dvd_pow p hle)) _
  · have hlt : r + 1 < p := lt_of_le_of_ne hrp hr1
    have hchoose : ((p : ℕ) : S) ∣ ((p.choose (r + 1) : ℕ) : S) :=
      Nat.cast_dvd_cast (prime_dvd_choose_of_pos_of_lt hp (Nat.succ_pos r) hlt)
    have hpow : ((p ^ k : ℕ) : S) ∣ (((p ^ k : ℕ) : S) * c) ^ (r + 1) := by
      rw [mul_pow]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero r)) _
    rw [pow_succ', Nat.cast_mul]
    calc ((p : ℕ) : S) * ((p ^ k : ℕ) : S)
        ∣ ((p.choose (r + 1) : ℕ) : S) * (((p ^ k : ℕ) : S) * c) ^ (r + 1) :=
          mul_dvd_mul hchoose hpow
      _ ∣ (((p ^ k : ℕ) : S) * c) ^ (r + 1) * b ^ (p - (r + 1)) *
            ((p.choose (r + 1) : ℕ) : S) := by
          rw [mul_comm (((p.choose (r + 1) : ℕ) : S)), mul_right_comm]
          exact dvd_mul_right _ _

private lemma C_prime_dvd_pow_sub_expand {p : ℕ} (hp : p.Prime) (f : ℤ⟦X⟧) :
    C (p : ℤ) ∣ f ^ p - expand p hp.ne_zero f := by
  rw [C_dvd_iff_forall_coeff_dvd]; intro n
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hmap : map φ (f ^ p - expand p hp.ne_zero f) = 0 := by
    rw [map_sub, map_pow, map_expand]
    have hfr : (map φ f) ^ p = frobeniusHom (ZMod p) p (map φ f) :=
      (frobeniusHom_eq_pow (map φ f)).symm
    have hfid : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
      ext x; simp
    rw [hfr, frobeniusHom_def, hfid, PowerSeries.map_id]
    change (expand p hp.ne_zero (map φ f)) - expand p hp.ne_zero (map φ f) = 0
    exact sub_self _
  have h0 : coeff n (map φ (f ^ p - expand p hp.ne_zero f)) = 0 := by rw [hmap, map_zero]
  rw [coeff_map] at h0
  exact h0

/-- **Binomial Freshman's Dream congruence (`(\ref{B1})` over `ℤ`)**: for any prime `p`, `k ≥ 1`,
and `f : ℤ⟦X⟧`, `C ((p ^ k : ℕ) : ℤ) ∣ f ^ (p ^ k) - expand p hp.ne_zero f ^ (p ^ (k - 1))`. -/
theorem C_prime_pow_dvd_pow_sub_expand_pow {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k)
    (f : ℤ⟦X⟧) :
    C ((p ^ k : ℕ) : ℤ) ∣ f ^ (p ^ k) - expand p hp.ne_zero f ^ (p ^ (k - 1)) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa using C_prime_dvd_pow_sub_expand hp f
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hsub := ih hm1
      have hcast : ∀ t : ℕ, ((t : ℕ) : ℤ⟦X⟧) = C (t : ℤ) := fun t ↦ by simp
      rw [← hcast (p ^ m)] at hsub
      have hpow := pow_prime_sub_pow_prime_of_dvd hp hm1 hsub
      rw [hcast (p ^ (m + 1))] at hpow
      rwa [← pow_mul, ← pow_mul, ← pow_succ, ← pow_succ, Nat.sub_add_cancel hm1] at hpow

/-- **Binomial Freshman's Dream congruence for Euler's pentagonal series over any commutative
ring `R`**: `C ((p ^ k : ℕ) : R) ∣ (f_m) ^ (p ^ k) - (f_{p*m}) ^ (p ^ (k - 1))`. -/
theorem C_prime_pow_dvd_pentagonalSeries_pow (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime)
    {k m : ℕ} (hk : 1 ≤ k) (hm : m ≠ 0) :
    C ((p ^ k : ℕ) : R) ∣
      expand m hm (pentagonalSeries R) ^ (p ^ k) -
        expand (p * m) (mul_ne_zero hp.ne_zero hm) (pentagonalSeries R) ^ (p ^ (k - 1)) := by
  have hZ := C_prime_pow_dvd_pow_sub_expand_pow hp hk (expand m hm (pentagonalSeries ℤ))
  have hmap := map_dvd (map (Int.castRingHom R)).toMonoidHom hZ
  change map (Int.castRingHom R) (C ((p ^ k : ℕ) : ℤ)) ∣
      map (Int.castRingHom R)
        (expand m hm (pentagonalSeries ℤ) ^ (p ^ k) -
          expand p hp.ne_zero (expand m hm (pentagonalSeries ℤ)) ^ (p ^ (k - 1))) at hmap
  simp_rw [map_C, eq_intCast, Int.cast_natCast, map_sub, map_pow, map_expand,
    map_pentagonalSeries, ← expand_mul] at hmap
  exact hmap

/-- Equality in `(ZMod d)⟦X⟧` whenever `d ∣ p ^ k`:
`expand m hm (pentagonalSeries (ZMod d)) ^ (p ^ k) =
  expand (p * m) _ (pentagonalSeries (ZMod d)) ^ (p ^ (k - 1))`. -/
theorem expand_pentagonalSeries_pow_eq_zmod {d p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hm : m ≠ 0) (hd : d ∣ p ^ k) :
    expand m hm (pentagonalSeries (ZMod d)) ^ (p ^ k) =
      expand (p * m) (mul_ne_zero hp.ne_zero hm) (pentagonalSeries (ZMod d)) ^ (p ^ (k - 1)) := by
  have h := C_prime_pow_dvd_pentagonalSeries_pow (ZMod d) hp hk hm
  rw [(ZMod.natCast_eq_zero_iff (p ^ k) d).mpr hd, map_zero, zero_dvd_iff, sub_eq_zero] at h
  exact h

/-- Truncated binomial expansion `(x - (p : ℕ) • y) ^ M` when `((p ^ (m + d) : ℕ) : R) = 0`,
`p ^ m ∣ M`, and `d + r.factorization p ≤ r` for all `r ≥ L` (with `1 ≤ L`). -/
theorem sub_nsmul_pow_eq_sum_range_of_dvd {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    {m M d L : ℕ} (hM : p ^ m ∣ M) (hL1 : 1 ≤ L) (hL : ∀ r, L ≤ r → d + r.factorization p ≤ r)
    (hchar : ((p ^ (m + d) : ℕ) : R) = 0) (x y : R⟦X⟧) :
    (x - (p : ℕ) • y) ^ M =
      ∑ r ∈ Finset.range L,
        ((-1 : R) ^ r * ((M.choose r * p ^ r : ℕ) : R)) • (x ^ (M - r) * y ^ r) := by
  have hbin : (x - (p : ℕ) • y) ^ M =
      ∑ r ∈ Finset.range (M + 1),
        ((-1 : R) ^ r * ((M.choose r * p ^ r : ℕ) : R)) • (x ^ (M - r) * y ^ r) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← neg_one_smul R ((p : ℕ) • y), ← Nat.cast_smul_eq_nsmul R p y, smul_smul, smul_pow,
      mul_pow, ← Nat.cast_pow]
    simp only [Algebra.smul_def, algebraMap_eq, map_mul, map_pow, map_neg, map_one,
      Nat.cast_mul, map_natCast]
    ring
  rw [hbin]
  have hzero : ∀ r, L ≤ r →
      ((-1 : R) ^ r * ((M.choose r * p ^ r : ℕ) : R)) • (x ^ (M - r) * y ^ r) = 0 := by
    intro r hr
    rcases le_or_gt r M with hrM | hrM
    · obtain ⟨t, ht⟩ := Nat.prime_pow_dvd_choose_mul_pow hp hM (le_trans hL1 hr) (hL r hr)
      rw [ht, Nat.cast_mul, hchar, zero_mul, mul_zero, zero_smul]
    · rw [Nat.choose_eq_zero_of_lt hrM, zero_mul, Nat.cast_zero, mul_zero, zero_smul]
  have hzero_lt : ∀ r, M < r →
      ((-1 : R) ^ r * ((M.choose r * p ^ r : ℕ) : R)) • (x ^ (M - r) * y ^ r) = 0 := by
    intro r hr
    rw [Nat.choose_eq_zero_of_lt hr, zero_mul, Nat.cast_zero, mul_zero, zero_smul]
  rcases le_or_gt L (M + 1) with hLM | hLM
  · have hsplit := Finset.sum_range_add
      (fun r ↦ ((-1 : R) ^ r * ((M.choose r * p ^ r : ℕ) : R)) • (x ^ (M - r) * y ^ r))
      L (M + 1 - L)
    rw [Nat.add_sub_cancel' hLM] at hsplit
    rw [hsplit, Finset.sum_eq_zero (fun r hr ↦ hzero (L + r) (Nat.le_add_right L r)), add_zero]
  · have hsplit := Finset.sum_range_add
      (fun r ↦ ((-1 : R) ^ r * ((M.choose r * p ^ r : ℕ) : R)) • (x ^ (M - r) * y ^ r))
      (M + 1) (L - (M + 1))
    rw [Nat.add_sub_cancel' hLM.le] at hsplit
    rw [hsplit, Finset.sum_eq_zero (fun r hr ↦ hzero_lt (M + 1 + r) (by omega)), add_zero]

end FreshmanDream

/-! ### Part 2: Exact $2$-Dissection of $f_1^2$ -/

section DissectTwo

/-- Over any commutative ring `R`,
`pentagonalSeries R ^ 2 = rescale (-1) (ramanujanPhi R) * expand 2 (pentagonalSeries R)`. -/
theorem pentagonalSeries_sq_eq_rescale_neg_one_ramanujanPhi_mul (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 2 =
      rescale (-1) (ramanujanPhi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [rescale_neg_one_ramanujanPhi_eq_tprod,
    show ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
        expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 by ring,
    tprod_one_sub_odd_mul_expand_two]

/-- Denominator-free $2$-dissection identity (`(\ref{D1})`):
`f_1^2 * f_4^2 * f_8 * f_{16}^2 = f_2 * f_8^6 - 2 • (X * f_2 * f_4^2 * f_{16}^4)`. -/
theorem pentagonalSeries_sq_mul_expand_four_eight_sixteen (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) *
        expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 6 -
        (2 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 4) := by
  have hphi := congrArg (rescale (-1 : R)) (ramanujanPhi_eq_expand_four_add (R := R))
  rw [map_add, map_nsmul, map_mul, rescale_X, rescale_expand, rescale_expand] at hphi
  have h4 : (-1 : R) ^ 4 = 1 := by norm_num
  have h8 : (-1 : R) ^ 8 = 1 := by norm_num
  rw [h4, h8, rescale_one, RingHom.id_apply, RingHom.id_apply] at hphi
  have hphi' : rescale (-1) (ramanujanPhi R) =
      expand 4 (NeZero.ne 4) (ramanujanPhi R) -
        (2 : ℕ) • (X * expand 8 (NeZero.ne 8) (ramanujanPsi R)) := by
    rw [hphi, sub_eq_add_neg]; congr 1
    rw [← neg_nsmul]; congr 1
    rw [map_neg, map_one]; ring
  have hrel1 : expand 4 (NeZero.ne 4) (ramanujanPhi R) *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
      expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 := by
    have h := congrArg (expand 4 (NeZero.ne 4))
      (ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R))
    simpa only [map_mul, map_pow, ← expand_mul] using h
  have hrel2 : expand 8 (NeZero.ne 8) (pentagonalSeries R) *
      expand 8 (NeZero.ne 8) (ramanujanPsi R) =
      expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 := by
    have h := congrArg (expand 8 (NeZero.ne 8)) (pentagonalSeries_mul_ramanujanPsi (R := R))
    simpa only [map_mul, map_pow, ← expand_mul] using h
  rw [pentagonalSeries_sq_eq_rescale_neg_one_ramanujanPhi_mul, hphi']
  calc (expand 4 (NeZero.ne 4) (ramanujanPhi R) -
          (2 : ℕ) • (X * expand 8 (NeZero.ne 8) (ramanujanPsi R))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2
      = expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) *
          (expand 4 (NeZero.ne 4) (ramanujanPhi R) *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2) -
        (2 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
          (expand 8 (NeZero.ne 8) (pentagonalSeries R) *
            expand 8 (NeZero.ne 8) (ramanujanPsi R))) := by
        simp only [sub_mul, smul_mul_assoc]; ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 6 -
        (2 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 4) := by
        rw [hrel1, hrel2]; ring

/-- `Ring.inverse` $2$-dissection identity (`(\ref{D1})`):
`f_1^2 = f_2 * f_8^5 * (Ring.inverse f_4)^2 * (Ring.inverse f_{16})^2`
`- 2 • (X * f_2 * f_{16}^2 * Ring.inverse f_8)`. -/
theorem pentagonalSeries_sq_eq_dissect_two (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ 2 *
          Ring.inverse (expand 16 (NeZero.ne 16) (pentagonalSeries R)) ^ 2 -
        (2 : ℕ) • (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 8 (NeZero.ne 8) (pentagonalSeries R))) := by
  have h4 : IsUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2) :=
    (isUnit_expand_pentagonalSeries R (NeZero.ne 4)).pow 2
  have h8 : IsUnit (expand 8 (NeZero.ne 8) (pentagonalSeries R)) :=
    isUnit_expand_pentagonalSeries R (NeZero.ne 8)
  have h16 : IsUnit (expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2) :=
    (isUnit_expand_pentagonalSeries R (NeZero.ne 16)).pow 2
  refine h16.mul_right_cancel (h8.mul_right_cancel (h4.mul_right_cancel ?_))
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set E4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  set E8 := expand 8 (NeZero.ne 8) (pentagonalSeries R)
  set E16 := expand 16 (NeZero.ne 16) (pentagonalSeries R)
  have hlhs : pentagonalSeries R ^ 2 * E16 ^ 2 * E8 * E4 ^ 2 =
      pentagonalSeries R ^ 2 * E4 ^ 2 * E8 * E16 ^ 2 := by ring
  rw [hlhs, pentagonalSeries_sq_mul_expand_four_eight_sixteen]
  have hc4 : Ring.inverse E4 ^ 2 * E4 ^ 2 = 1 := by
    rw [← mul_pow, Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 4)),
      one_pow]
  have hc8 : Ring.inverse E8 * E8 = 1 := Ring.inverse_mul_cancel _ h8
  have hc16 : Ring.inverse E16 ^ 2 * E16 ^ 2 = 1 := by
    rw [← mul_pow, Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 16)),
      one_pow]
  calc E2 * E8 ^ 6 - (2 : ℕ) • (X * E2 * E4 ^ 2 * E16 ^ 4)
      = (E2 * E8 ^ 5 * (Ring.inverse E4 ^ 2 * E4 ^ 2) * (Ring.inverse E16 ^ 2 * E16 ^ 2) * E8) -
          (2 : ℕ) • (X * E2 * E16 ^ 2 * (Ring.inverse E8 * E8) * E4 ^ 2 * E16 ^ 2) := by
          rw [hc4, hc8, hc16]; ring_nf
    _ = (E2 * E8 ^ 5 * Ring.inverse E4 ^ 2 * Ring.inverse E16 ^ 2 -
          (2 : ℕ) • (X * E2 * E16 ^ 2 * Ring.inverse E8)) * E16 ^ 2 * E8 * E4 ^ 2 := by
          simp only [sub_mul, smul_mul_assoc]; ring

end DissectTwo

/-! ### Part 3: Exact $3$-Dissection of $f_1^2 / f_2$ -/

section DissectThree

/-- The auxiliary series $g(X) = f_1 f_6^2 / (f_2 f_3)$ appearing in the $3$-dissection of
$f_1^2 / f_2$. -/
noncomputable def gDissectSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
    Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
    Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R))

lemma gDissectSeries_def (R : Type*) [CommRing R] :
    gDissectSeries R =
      pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
        Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R)) := rfl

@[simp, grind =]
lemma constantCoeff_gDissectSeries (R : Type*) [CommRing R] :
    constantCoeff (gDissectSeries R) = 1 := by
  have hcc : ∀ m (hm : m ≠ 0),
      constantCoeff (Ring.inverse (expand m hm (pentagonalSeries R))) = 1 := fun m hm ↦ by
    have hmul := congrArg constantCoeff
      (Ring.mul_inverse_cancel _ (isUnit_expand_pentagonalSeries R hm))
    rw [map_mul, map_one, constantCoeff_expand, constantCoeff_pentagonalSeries, one_mul] at hmul
    exact hmul
  rw [gDissectSeries_def, map_mul, map_mul, map_mul, map_pow,
    constantCoeff_pentagonalSeries, constantCoeff_expand, constantCoeff_pentagonalSeries,
    one_pow, mul_one, hcc 2 (NeZero.ne 2), hcc 3 (NeZero.ne 3), mul_one, mul_one]

/-- Clearing denominators in `gDissectSeries`:
`gDissectSeries R * f_2 * f_3 = f_1 * f_6^2`. -/
theorem gDissectSeries_mul_expand (R : Type*) [CommRing R] :
    gDissectSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by
  have h2 := Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 2))
  have h3 := Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 3))
  rw [gDissectSeries_def]
  calc (pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R)
      = pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          (Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
            expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
          (Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
            expand 3 (NeZero.ne 3) (pentagonalSeries R)) := by ring
    _ = pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by
        rw [h2, h3, mul_one, mul_one]

private lemma gDissectSeries_eq_tsum_quadratic (R : Type*) [CommRing R] :
    gDissectSeries R =
      let : TopologicalSpace R := ⊥
      ∑' j : ℤ, (j.negOnePow : R) • (X : R⟦X⟧) ^ (3 * j ^ 2 + 2 * j).toNat := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hjtp := jacobi_triple_product (a := -(X : R⟦X⟧) ^ 5) (b := -X) (by simp) (by simp)
  have hsum : (∑' j : ℤ, jacobiTerm (-(X : R⟦X⟧) ^ 5) (-X) j) =
      ∑' j : ℤ, (j.negOnePow : R) • (X : R⟦X⟧) ^ (3 * j ^ 2 + 2 * j).toNat := by
    refine tsum_congr fun j ↦ ?_
    rw [jacobiTerm_neg_neg, Algebra.smul_def, algebraMap_eq]
    cases j with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast, jacobiTerm_natCast, ← pow_mul,
        ← pow_add, Int.coe_negOnePow]
      have htri : n * (n + 1) / 2 * 2 = n * (n + 1) :=
        Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have htri2 : n * (n - 1) / 2 * 2 = n * (n - 1) := by
        rcases n with _ | m
        · rfl
        · simpa [Nat.mul_comm] using
            Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
      have hnat : (3 * (n : ℤ) ^ 2 + 2 * n) = ((3 * n ^ 2 + 2 * n : ℕ) : ℤ) := by
        push_cast; ring
      rw [hnat, Int.toNat_natCast]
      have hexp : 5 * (n * (n + 1) / 2) + n * (n - 1) / 2 = 3 * n ^ 2 + 2 * n := by
        refine Nat.eq_of_mul_eq_mul_left two_pos ?_
        calc 2 * (5 * (n * (n + 1) / 2) + n * (n - 1) / 2)
            = 5 * (n * (n + 1) / 2 * 2) + n * (n - 1) / 2 * 2 := by ring
          _ = 5 * (n * (n + 1)) + n * (n - 1) := by rw [htri, htri2]
          _ = 2 * (3 * n ^ 2 + 2 * n) := by
              rcases n with _ | m
              · simp
              · rw [Nat.add_sub_cancel]; ring
      rw [hexp, mul_comm, map_pow, map_neg, map_one, mul_comm]
    | negSucc n =>
      simp only [Int.natAbs_negSucc, Nat.succ_eq_add_one, jacobiTerm_negSucc, ← pow_mul,
        ← pow_add, Int.coe_negOnePow]
      have htri1 : n * (n + 1) / 2 * 2 = n * (n + 1) :=
        Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have htri2 : (n + 1) * (n + 2) / 2 * 2 = (n + 1) * (n + 2) :=
        Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self (n + 1)))
      have hnat : 3 * (Int.negSucc n) ^ 2 + 2 * Int.negSucc n =
          (((3 * n ^ 2 + 4 * n + 1 : ℕ) : ℤ)) := by
        rw [Int.negSucc_eq]; push_cast; ring
      rw [hnat, Int.toNat_natCast]
      have hexp : 5 * (n * (n + 1) / 2) + (n + 1) * (n + 2) / 2 = 3 * n ^ 2 + 4 * n + 1 := by
        refine Nat.eq_of_mul_eq_mul_left two_pos ?_
        calc 2 * (5 * (n * (n + 1) / 2) + (n + 1) * (n + 2) / 2)
            = 5 * (n * (n + 1) / 2 * 2) + (n + 1) * (n + 2) / 2 * 2 := by ring
          _ = 5 * (n * (n + 1)) + (n + 1) * (n + 2) := by rw [htri1, htri2]
          _ = 2 * (3 * n ^ 2 + 4 * n + 1) := by ring
      rw [hexp, mul_comm, map_pow, map_neg, map_one, mul_comm]
  have hprod :
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * (n + 1)))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 5))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 1))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) =
        pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by
    have dvd_sub : ∀ (c b : ℕ) (_ : c ≠ 0) d, ∃ B, ∀ i, B ≤ i →
        (X : R⟦X⟧) ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ (c * i + b)) - 1 := fun c b hc d ↦
      ⟨d + 1, fun i hi ↦ by
        have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))⟩
    have hf1 : pentagonalSeries R =
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 1))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 2))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 3))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 4))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 5))) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
      have h := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 6)
        (g := fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (i + 1)) (by simpa using dvd_sub 1 1 one_ne_zero)
      rw [WithPiTopology.tprod_one_sub_X_pow, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_one] at h
      rw [expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 6), h]
      simp [show ∀ n, 6 * n + 5 + 1 = 6 * (n + 1) from fun n ↦ by omega]
    have hf2 : expand 2 (NeZero.ne 2) (pentagonalSeries R) =
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 2))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 4))) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
      have h := congrArg (expand 2 (NeZero.ne 2))
        (tprod_one_sub_mod_three_mul_expand_three (R := R))
      have hm1 : Multipliable fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (3 * n + 1)) :=
        (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
          rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) ?_)
          have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable
      have hm2 : Multipliable fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (3 * n + 2)) :=
        (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
          rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) ?_)
          have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable
      rw [map_mul, map_mul, ← expand_mul, expand_tprod hm1, expand_tprod hm2] at h
      rw [← h]; congr 2
      · congr 1; funext n; simp [map_sub, map_one, map_pow, expand_X, ← pow_mul]
        congr 2; omega
      · congr 1; funext n; simp [map_sub, map_one, map_pow, expand_X, ← pow_mul]; ring
    have hf3 : expand 3 (NeZero.ne 3) (pentagonalSeries R) =
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 3))) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
      have h := congrArg (expand 3 (NeZero.ne 3)) (tprod_one_sub_odd_mul_expand_two (R := R))
      have hm1 : Multipliable fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * n + 1)) :=
        (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
          rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) ?_)
          have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable
      rw [map_mul, ← expand_mul, expand_tprod hm1] at h
      rw [← h]; congr 1
      congr 1; funext n; simp [map_sub, map_one, map_pow, expand_X, ← pow_mul]; ring
    have hf6 : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * (n + 1)))) =
        expand 6 (NeZero.ne 6) (pentagonalSeries R) :=
      (expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 6)).symm
    conv_rhs => arg 1; rw [hf1]
    conv_lhs => rw [hf6, hf2, hf3]
    ring
  have hp0 : (∏' n : ℕ, (1 - (-(X : R⟦X⟧) ^ 5 * (-X)) ^ (n + 1))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * (n + 1))) := tprod_congr fun n ↦ by
    rw [show -(X : R⟦X⟧) ^ 5 * -X = X ^ 6 by ring, ← pow_mul]
  have hp1 : (∏' n : ℕ, (1 + (-(X : R⟦X⟧) ^ 5) * (-(X : R⟦X⟧) ^ 5 * -X) ^ n)) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 5)) := tprod_congr fun n ↦ by
    rw [show -(X : R⟦X⟧) ^ 5 * -X = X ^ 6 by ring, ← pow_mul, neg_mul, ← pow_add,
      add_comm 5, ← sub_eq_add_neg]
  have hp2 : (∏' n : ℕ, (1 + (-X : R⟦X⟧) * (-(X : R⟦X⟧) ^ 5 * -X) ^ n)) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * n + 1)) := tprod_congr fun n ↦ by
    rw [show -(X : R⟦X⟧) ^ 5 * -X = X ^ 6 by ring, ← pow_mul, neg_mul, ← pow_succ',
      ← sub_eq_add_neg]
  rw [hp0, hp1, hp2] at hjtp
  have hmul : (∑' j : ℤ, (j.negOnePow : R) • (X : R⟦X⟧) ^ (3 * j ^ 2 + 2 * j).toNat) *
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      gDissectSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) := by
    rw [← hsum, ← hjtp, gDissectSeries_mul_expand]
    simpa only [mul_assoc] using hprod
  exact ((isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_right_cancel
    ((isUnit_expand_pentagonalSeries R (NeZero.ne 3)).mul_right_cancel hmul)).symm

private lemma isSquare_three_mul_iff (n : ℕ) : IsSquare (3 * n) ↔ 3 ∣ n ∧ IsSquare (n / 3) := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨⟨k, hk⟩, ⟨b, hb⟩⟩ ↦
      ⟨3 * b, by rw [hk, Nat.mul_div_cancel_left _ (by decide)] at hb; rw [hk, hb]; ring⟩⟩
  have h3a : 3 ∣ a := Nat.prime_three.dvd_of_dvd_pow (n := 2) ⟨n, by linarith⟩
  obtain ⟨b, rfl⟩ := h3a
  have hnb : n = 3 * b ^ 2 := by nlinarith
  rw [hnb]
  exact ⟨dvd_mul_right 3 (b ^ 2), ⟨b, by rw [Nat.mul_div_cancel_left _ (by decide), sq]⟩⟩

private lemma dissect_three_zero_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R] :
    dissect 3 0 (rescale (-1) (ramanujanPhi R)) =
      expand 3 (NeZero.ne 3) (rescale (-1) (ramanujanPhi R)) := by
  ext n
  rw [coeff_dissect, add_zero, coeff_rescale, coeff_expand]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left k (by decide), coeff_rescale]
    have hpar : (-1 : R) ^ (3 * (3 * k)) = (-1 : R) ^ k := by
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · rw [(show Even (3 * (3 * (2 * m))) from ⟨9 * m, by ring⟩).neg_one_pow,
          (show Even (2 * m) from ⟨m, by ring⟩).neg_one_pow]
      · rw [(show Odd (3 * (3 * (2 * m + 1))) from ⟨9 * m + 4, by ring⟩).neg_one_pow,
          (show Odd (2 * m + 1) from ⟨m, by ring⟩).neg_one_pow]
    rw [hpar]
    congr 1
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [coeff_ramanujanPhi_zero]
    · by_cases hsq : IsSquare k
      · obtain ⟨b, rfl⟩ := hsq
        have hb0 : b ≠ 0 := fun h ↦ hk0 (by simp [h])
        have h3b0 : 3 * b ≠ 0 := by omega
        rw [← sq, coeff_ramanujanPhi_sq R hb0,
          show 3 * (3 * b ^ 2) = (3 * b) ^ 2 by ring, coeff_ramanujanPhi_sq R h3b0]
      · rw [coeff_ramanujanPhi_eq_zero R hsq, coeff_ramanujanPhi_eq_zero R]
        intro h3sq
        exact hsq (by
          have h := ((isSquare_three_mul_iff (3 * k)).mp h3sq).2
          rwa [Nat.mul_div_cancel_left _ (by decide)] at h)
  · rw [coeff_ramanujanPhi_eq_zero R, mul_zero]
    intro h3sq
    exact hdvd ((isSquare_three_mul_iff n).mp h3sq).1

private lemma dissect_three_two_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R] :
    dissect 3 2 (rescale (-1) (ramanujanPhi R)) = 0 := by
  ext n
  rw [coeff_dissect, map_zero, coeff_rescale, coeff_ramanujanPhi_eq_zero R, mul_zero]
  rintro ⟨a, ha⟩
  have hsq : a * a % 3 = (a % 3) * (a % 3) % 3 := Nat.mul_mod a a 3
  have hlt : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hmod : (3 * n + 2) % 3 = 2 := by omega
  rw [← ha, hmod] at hsq
  interval_cases a % 3 <;> omega

private lemma dissect_three_one_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R] :
    dissect 3 1 (rescale (-1) (ramanujanPhi R)) = -((2 : ℕ) • gDissectSeries R) := by
  classical
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have quad_nonneg : ∀ j : ℤ, 0 ≤ 3 * j ^ 2 + 2 * j := fun j ↦ by
    rcases le_or_gt 0 j with hj | hj
    · nlinarith
    · have hj1 : j ≤ -1 := by omega
      nlinarith
  have hcoeff : ∀ (j : ℤ) (m : ℕ),
      coeff m (((j.negOnePow : R) • (X : R⟦X⟧) ^ (3 * j ^ 2 + 2 * j).toNat)) =
        if (3 * j ^ 2 + 2 * j).toNat = m then (j.negOnePow : R) else 0 := fun j m ↦ by
    rw [Algebra.smul_def, algebraMap_eq, coeff_C_mul, coeff_X_pow]
    by_cases h : (3 * j ^ 2 + 2 * j).toNat = m
    · simp [h]
    · simp [h, ne_comm.mp h]
  have hg_eval : ∀ m : ℕ, coeff m (gDissectSeries R) =
      if h : ∃ j : ℤ, (3 * j ^ 2 + 2 * j).toNat = m then (h.choose.negOnePow : R) else 0 := by
    intro m
    rw [gDissectSeries_eq_tsum_quadratic R]
    have hsum : Summable fun j : ℤ ↦
        (j.negOnePow : R) • (X : R⟦X⟧) ^ (3 * j ^ 2 + 2 * j).toNat := by
      rw [WithPiTopology.summable_iff_summable_coeff]
      intro d
      refine summable_of_ne_finset_zero (s := Finset.Icc (-((d : ℤ) + 1)) ((d : ℤ) + 1))
          fun j hj ↦ ?_
      rw [hcoeff]
      split_ifs with h
      · exfalso
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
        have hj0 := quad_nonneg j
        have hpos : (3 * j ^ 2 + 2 * j) ≤ (d : ℤ) := by omega
        rcases hj with hlt | hgt <;> nlinarith
      · rfl
    have hc := (WithPiTopology.hasSum_iff_hasSum_coeff R).mp hsum.hasSum m
    have hts : coeff m
        (∑' j : ℤ, (j.negOnePow : R) • (X : R⟦X⟧) ^ (3 * j ^ 2 + 2 * j).toNat) =
        ∑' j : ℤ, coeff m ((j.negOnePow : R) • (X : R⟦X⟧) ^ (3 * j ^ 2 + 2 * j).toNat) :=
      hc.tsum_eq.symm
    rw [hts]
    by_cases hex : ∃ j : ℤ, (3 * j ^ 2 + 2 * j).toNat = m
    · rw [dite_eq_left hex]
      have hj_inj : ∀ j : ℤ, (3 * j ^ 2 + 2 * j).toNat = m → j = hex.choose := fun j hj ↦ by
        have h1 : 3 * j ^ 2 + 2 * j = (m : ℤ) := by have := quad_nonneg j; omega
        have h2 : 3 * hex.choose ^ 2 + 2 * hex.choose = (m : ℤ) := by
          have := quad_nonneg hex.choose; have := hex.choose_spec; omega
        have hsq : (3 * j + 1) ^ 2 = (3 * hex.choose + 1) ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> omega
      rw [tsum_eq_single hex.choose]
      · simp [hex.choose_spec]
      · intro j hj; rw [hcoeff]; split_ifs with h
        · exact absurd (hj_inj j h) hj
        · rfl
    · rw [dite_eq_right hex]
      have hfun0 : (fun j : ℤ ↦ coeff m ((j.negOnePow : R) •
          (X : R⟦X⟧) ^ (3 * j ^ 2 + 2 * j).toNat)) = fun _ ↦ 0 := funext fun j ↦ by
        rw [hcoeff]; split_ifs with h
        · exact absurd ⟨j, h⟩ hex
        · rfl
      rw [hfun0, tsum_zero]
  ext m
  rw [coeff_dissect, coeff_rescale, map_neg, map_nsmul, hg_eval m]
  by_cases hex : ∃ j : ℤ, (3 * j ^ 2 + 2 * j).toNat = m
  · rw [dite_eq_left hex]
    set j := hex.choose
    have hj_nonneg : 0 ≤ 3 * j ^ 2 + 2 * j := quad_nonneg j
    have hm_int : (m : ℤ) = 3 * j ^ 2 + 2 * j := by
      have hspec : (3 * j ^ 2 + 2 * j).toNat = m := hex.choose_spec
      rw [← hspec, Int.toNat_of_nonneg hj_nonneg]
    have hsq_int : ((3 * m + 1 : ℕ) : ℤ) = (3 * j + 1) ^ 2 := by
      push_cast; linarith
    have hsq_nat : 3 * m + 1 = (3 * j + 1).natAbs ^ 2 := by
      exact_mod_cast hsq_int.trans (Int.natAbs_sq (3 * j + 1)).symm
    have hne0 : (3 * j + 1).natAbs ≠ 0 := fun h ↦ by omega
    rw [hsq_nat, coeff_ramanujanPhi_sq R hne0]
    have hpar : (-1 : R) ^ (3 * j + 1).natAbs ^ 2 = -(j.negOnePow : R) := by
      have hz : ((-1 : ℤ) ^ (3 * j + 1).natAbs ^ 2 : ℤ) = -((j.negOnePow : ℤ)) := by
        rcases Int.even_or_odd' j with ⟨t, ht | ht⟩
        · have hodd : Odd (3 * (2 * t) + 1) := ⟨3 * t, by ring⟩
          have hsqo : Odd ((3 * (2 * t) + 1).natAbs ^ 2) := (Int.natAbs_odd.mpr hodd).pow
          rw [ht, hsqo.neg_one_pow, Int.negOnePow_two_mul, Units.val_one]
        · have heven : Even (3 * (2 * t + 1) + 1) := ⟨3 * t + 2, by ring⟩
          have hsqe : Even ((3 * (2 * t + 1) + 1).natAbs ^ 2) := by
            rw [sq]; exact (Int.natAbs_even.mpr heven).mul_right _
          rw [ht, hsqe.neg_one_pow, Int.negOnePow_add, Int.negOnePow_two_mul, Int.negOnePow_one,
            one_mul, Units.val_neg, Units.val_one, neg_neg]
      have hzR := congrArg (Int.cast (R := R)) hz
      simpa using hzR
    rw [hpar, nsmul_eq_mul, Nat.cast_ofNat]; ring
  · rw [dite_eq_right hex, nsmul_zero, neg_zero]
    rw [coeff_ramanujanPhi_eq_zero R, mul_zero]
    rintro ⟨a, ha⟩
    have ha_ne0 : a ≠ 0 := fun h ↦ by simp [h] at ha
    have hmod3 : (a * a) % 3 = 1 := by rw [← ha]; omega
    have hmod_sq : (a % 3) * (a % 3) % 3 = 1 := by
      rw [← Nat.mul_mod, hmod3]
    rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h0 | h1 | h2
    · rw [h0] at hmod_sq; norm_num at hmod_sq
    · set q := a / 3
      have hq : 3 * q + a % 3 = a := Nat.div_add_mod a 3
      refine hex ⟨(q : ℤ), ?_⟩
      have hquad : (m : ℤ) = 3 * (q : ℤ) ^ 2 + 2 * (q : ℤ) := by
        have hq' : a = 3 * q + 1 := by omega
        have : (3 * m + 1 : ℤ) = (3 * (q : ℤ) + 1) ^ 2 := by
          exact_mod_cast (by nlinarith [ha, hq'] : 3 * m + 1 = (3 * q + 1) ^ 2)
        linarith
      omega
    · set q := a / 3
      have hq : 3 * q + a % 3 = a := Nat.div_add_mod a 3
      refine hex ⟨-((q : ℤ) + 1), ?_⟩
      have hquad : (m : ℤ) = 3 * (-((q : ℤ) + 1)) ^ 2 + 2 * (-((q : ℤ) + 1)) := by
        have hq' : a = 3 * q + 2 := by omega
        have : (3 * m + 1 : ℤ) = (3 * (q : ℤ) + 2) ^ 2 := by
          exact_mod_cast (by nlinarith [ha, hq'] : 3 * m + 1 = (3 * q + 2) ^ 2)
        linarith
      omega

/-- **Exact $3$-dissection of $f_1^2 / f_2$ (`(\ref{D3})`)**:
`f_1^2 * Ring.inverse f_2 = f_9^2 * Ring.inverse f_{18} - 2 • (X * expand 3 (gDissectSeries R))`. -/
theorem pentagonalSeries_sq_mul_inverse_eq_dissect_three (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 2 * Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
      expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
          Ring.inverse (expand 18 (NeZero.ne 18) (pentagonalSeries R)) -
        (2 : ℕ) • (X * expand 3 (NeZero.ne 3) (gDissectSeries R)) := by
  have h12 : pentagonalSeries R ^ 2 * Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
      rescale (-1) (ramanujanPhi R) := by
    rw [pentagonalSeries_sq_eq_rescale_neg_one_ramanujanPhi_mul, mul_assoc,
      Ring.mul_inverse_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 2)), mul_one]
  have h9 : expand 9 (NeZero.ne 9) (rescale (-1) (ramanujanPhi R)) =
      expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
        Ring.inverse (expand 18 (NeZero.ne 18) (pentagonalSeries R)) := by
    have hunit18 : IsUnit (expand 18 (NeZero.ne 18) (pentagonalSeries R)) :=
      isUnit_expand_pentagonalSeries R (NeZero.ne 18)
    have hinv18 : expand 9 (NeZero.ne 9)
        (Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R))) =
        Ring.inverse (expand 18 (NeZero.ne 18) (pentagonalSeries R)) := by
      refine hunit18.mul_left_cancel ?_
      have h := congrArg (expand 9 (NeZero.ne 9))
        (Ring.mul_inverse_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 2)))
      rw [map_mul, map_one, ← expand_mul] at h
      rwa [Ring.mul_inverse_cancel _ hunit18]
    rw [← h12, map_mul, map_pow, hinv18]
  rw [h12]
  conv_lhs => rw [eq_sum_expand_dissect (NeZero.ne 3) (rescale (-1) (ramanujanPhi R))]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul,
    pow_one, dissect_three_zero_rescale_neg_one_ramanujanPhi,
    dissect_three_one_rescale_neg_one_ramanujanPhi,
    dissect_three_two_rescale_neg_one_ramanujanPhi,
    map_zero, mul_zero, add_zero, ← expand_mul, h9, map_neg, map_nsmul,
    mul_neg, mul_smul_comm, ← sub_eq_add_neg]

end DissectThree

end PowerSeries
