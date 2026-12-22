module

public import PaperLib.NumberTheory.Diophantine.LebesgueNagellCurve

import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Prime

/-!
# Lebesgue's Equation $x^2 + 1 = y^n$, Quartic Descent, and Lucas's Theorem

This module proves unconditional classifications and infinite-descent impossibility theorems for
classical exponential and quartic Diophantine equations over $\mathbb{Z}$:

1. **Lebesgue's equation $x^2 + 1 = y^n$** (`Int.sq_add_one_eq_pow_iff`,
   `Int.isLebesgueNagellPoint_one_iff`): for $n \ge 2$, $x^2 + 1 = y^n \iff x = 0$ and ($y = 1$ or
   $n$ even, $y = -1$), via $\mathbb{Z}[i]$ factorization and $2$-adic binomial valuations.
2. **Fermat's descent on $x^4 - 3 y^4 = z^2$** (`Int.pow_four_sub_three_mul_pow_four_ne_sq`):
   $x^4 - 3 y^4 \neq z^2$ for all $y \neq 0$, by $2$-primary and $3$-primary descent on $|y|$.
3. **Lucas's theorem on $A^4 + B^4 = C^3$** (`Int.pow_four_add_pow_four_eq_pow_three_iff`): coprime
   solutions satisfy $(A, B, C) = (0, \pm 1, 1)$ or $(\pm 1, 0, 1)$, via $\mathbb{Z}[i]$ cubes.
4. **Fermat's descent on $a^2 + b^4 = c^4$ and $4 \mid n$** (`Int.sq_add_pow_four_ne_pow_four`,
   `Int.sq_add_pow_four_ne_pow_of_four_dvd`): $a^2 + b^4 \neq c^n$ for $a, b \neq 0$, $4 \mid n$.

## Main declarations

- `Int.sq_add_one_eq_pow_iff`, `Int.isLebesgueNagellPoint_one_iff`: Lebesgue's classification for
  $x^2 + 1 = y^n$ ($n \ge 2$).
- `Int.pow_four_sub_three_mul_pow_four_ne_sq`: Fermat's theorem $x^4 - 3 y^4 \neq z^2$ ($y \neq 0$).
- `Int.pow_four_add_pow_four_eq_pow_three_iff`: Lucas's classification of coprime $A^4 + B^4 = C^3$.
- `Int.sq_add_pow_four_ne_pow_four`, `Int.sq_add_pow_four_ne_pow_of_four_dvd`: Fermat's theorem
  $a^2 + b^4 \neq c^4$ and $a^2 + b^4 \neq c^n$ ($4 \mid n$, $n \neq 0$) for $a, b \neq 0$.
- `Int.exists_sq_add_one_eq_pow_one_ne_zero`,
  `Int.exists_pow_four_sub_three_mul_zero_pow_four_eq_sq`,
  `Int.exists_pow_four_add_pow_four_eq_pow_three_not_isCoprime`,
  `Int.exists_sq_add_pow_four_eq_sq`, `Int.exists_sq_add_pow_four_eq_pow_three`: sharpness.

## References

* Katerina Santicola, *Reverse Engineered Diophantine Equations over $\mathbb{Q}$*,
  arXiv:2208.05145 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Int

/-! ### Gaussian-integer odd-power descent and $2$-adic binomial valuation helpers -/

private lemma isCoprime_of_add_mul {R : Type*} [CommRing R] {a b : R}
    (h : IsCoprime (a + b) (a * b)) : IsCoprime a b := by
  obtain ⟨r, s, hrs⟩ := h; exact ⟨r + s * b, r, by linear_combination hrs⟩

private lemma isCoprime_of_neg_right {R : Type*} [CommRing R] {a b : R}
    (h : IsCoprime a (-b)) : IsCoprime a b := by
  obtain ⟨r, s, hrs⟩ := h; exact ⟨r, -s, by linear_combination hrs⟩

private lemma gaussianInt_intCast (m : ℤ) : (m : GaussianInt) = ⟨m, 0⟩ := by ext <;> simp

private lemma gaussianInt_unit_pow_four (u : GaussianIntˣ) : (u : GaussianInt) ^ 4 = 1 := by
  have hn : Zsqrtd.norm (u : GaussianInt) = 1 ∨ Zsqrtd.norm (u : GaussianInt) = -1 :=
    Int.isUnit_iff.1 (u.isUnit.map Zsqrtd.normMonoidHom)
  have hnorm : Zsqrtd.norm (u : GaussianInt) = 1 := by
    have := GaussianInt.norm_nonneg (u : GaussianInt); omega
  rw [Zsqrtd.norm_def] at hnorm; generalize (u : GaussianInt) = w at hnorm ⊢
  obtain ⟨ur, ui⟩ := w; simp only at hnorm
  have hsq : ur ^ 2 + ui ^ 2 = 1 := by linear_combination hnorm
  rcases eq_or_ne ui 0 with rfl | hui
  · rcases sq_eq_one_iff.1 (by linear_combination hsq : ur ^ 2 = 1) with rfl | rfl <;> decide
  · have hur0 : ur = 0 := by nlinarith [sq_nonneg ur, sq_abs ui, Int.one_le_abs hui]
    subst hur0
    rcases sq_eq_one_iff.1 (by linear_combination hsq : ui ^ 2 = 1) with rfl | rfl <;> decide

private lemma exists_gaussianInt_pow_eq_of_odd (a b : ℤ) {c : ℤ} {k : ℕ} (hk : Odd k)
    (hprod : a ^ 2 + b ^ 2 = c ^ k) (hcop : IsCoprime (2 * a) (c ^ k)) :
    ∃ u v : ℤ, (⟨u, v⟩ : GaussianInt) ^ k = ⟨a, b⟩ ∧ u ^ 2 + v ^ 2 = c := by
  set α : GaussianInt := ⟨a, b⟩ with hα
  have hα_prod : α * star α = (c : GaussianInt) ^ k := by
    rw [← Int.cast_pow, ← hprod, gaussianInt_intCast]; ext <;> simp [hα] <;> ring
  have hα_sum : α + star α = ((2 * a : ℤ) : GaussianInt) := by
    rw [gaussianInt_intCast]; ext <;> simp [hα]; ring
  have hcop_α : IsCoprime α (star α) := by
    apply isCoprime_of_add_mul; rw [hα_sum, hα_prod, ← Int.cast_pow]; exact hcop.intCast
  obtain ⟨δ, ε, hε⟩ := exists_associated_pow_of_mul_eq_pow' hcop_α hα_prod
  obtain ⟨m, rfl⟩ := hk
  have hε_pow : ((ε : GaussianInt) ^ (2 * m + 1)) ^ (2 * m + 1) = (ε : GaussianInt) := by
    rw [← pow_mul, show (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 by ring,
      pow_add, pow_mul, gaussianInt_unit_pow_four ε, one_pow, one_mul, pow_one]
  set γ : GaussianInt := δ * (ε : GaussianInt) ^ (2 * m + 1)
  have hγ : γ ^ (2 * m + 1) = α := by rw [mul_pow, hε_pow, hε]
  obtain ⟨u, v⟩ := γ; refine ⟨u, v, hγ, ?_⟩
  have hnorm := congrArg Zsqrtd.normMonoidHom hγ; rw [map_pow] at hnorm
  change (Zsqrtd.norm ⟨u, v⟩) ^ (2 * m + 1) = Zsqrtd.norm α at hnorm
  rw [Zsqrtd.norm_def, Zsqrtd.norm_def] at hnorm; dsimp only [α] at hnorm
  exact (Odd.strictMono_pow ⟨m, rfl⟩).injective (by linear_combination hnorm + hprod)

private lemma dvd_im_pow_gaussianInt (u v : ℤ) :
    ∀ m : ℕ, v ∣ ((⟨u, v⟩ : GaussianInt) ^ m).im
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_left v _) ((dvd_im_pow_gaussianInt u v m).mul_right u)

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ K : ℕ, ∑ k ∈ Finset.range (2 * K), f k = ∑ j ∈ Finset.range K, (f (2 * j) + f (2 * j + 1))
  | 0 => by simp
  | K + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul f K, add_assoc]

private lemma zsqrtd_re_sum {d : ℤ} {ι : Type*} (s : Finset ι) (f : ι → Zsqrtd d) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Zsqrtd.re_add, ih, Finset.sum_insert ha]

private lemma gaussianInt_zero_im_pow_odd {v : ℤ} (hv : v ^ 2 = 1) (M : ℕ) :
    (⟨0, v⟩ : GaussianInt) ^ (2 * M + 1) = ⟨0, (-1) ^ M * v⟩ := by
  have hv_sq : (⟨0, v⟩ : GaussianInt) ^ 2 = -1 := by ext <;> simp [sq]; nlinarith
  rw [pow_succ, pow_mul, hv_sq, show (-1 : GaussianInt) = ((-1 : ℤ) : GaussianInt) by simp,
    ← Int.cast_pow, gaussianInt_intCast]; ext <;> simp

private lemma im_pow_odd_gaussianInt {u v : ℤ} (hv : v ^ 2 = 1) (M : ℕ) :
    ((⟨u, v⟩ : GaussianInt) ^ (2 * M + 1)).im =
      (-1) ^ M * v *
        ∑ k ∈ Finset.range (M + 1), (-1) ^ k * ((2 * M + 1).choose (2 * k) : ℤ) * u ^ (2 * k) := by
  set η : GaussianInt := ⟨0, v⟩
  have hη2 : η ^ 2 = -1 := by ext <;> simp [sq, η]; nlinarith
  have hmk : (⟨u, v⟩ : GaussianInt) = η * (1 - (u : GaussianInt) * η) := by
    rw [gaussianInt_intCast]; ext <;> simp [η]; linear_combination -u * hv
  rw [hmk, mul_pow, gaussianInt_zero_im_pow_odd hv M, Zsqrtd.im_mul]
  simp only [zero_mul, zero_add]; congr 1
  set z : GaussianInt := -(u : GaussianInt) * η
  have hz2 : z ^ 2 = ((-(u ^ 2) : ℤ) : GaussianInt) := by
    rw [show z ^ 2 = (u : GaussianInt) ^ 2 * η ^ 2 by ring, hη2]; push_cast; ring
  have hbin : (1 - (u : GaussianInt) * η) ^ (2 * M + 1) =
      ∑ j ∈ Finset.range (2 * (M + 1)), z ^ j * ((2 * M + 1).choose j : GaussianInt) := by
    rw [show 1 - (u : GaussianInt) * η = z + 1 by ring, add_pow]
    simp only [one_pow, mul_one, show 2 * M + 1 + 1 = 2 * (M + 1) by omega]
  rw [hbin, sum_range_two_mul, zsqrtd_re_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hzk_even : z ^ (2 * k) = ⟨(-1) ^ k * u ^ (2 * k), 0⟩ := by
    rw [pow_mul, hz2, ← Int.cast_pow, gaussianInt_intCast]; ext <;> simp [pow_mul]; ring
  have hzk_odd : z ^ (2 * k + 1) = ⟨0, -((-1) ^ k * u ^ (2 * k) * (u * v))⟩ := by
    rw [pow_succ, hzk_even]
    have hz_val : z = ⟨0, -(u * v)⟩ := by dsimp only [z]; rw [gaussianInt_intCast]; ext <;> simp [η]
    rw [hz_val]; ext <;> simp
  have hc_ev : (((2 * M + 1).choose (2 * k) : ℕ) : GaussianInt) =
      ⟨((2 * M + 1).choose (2 * k) : ℤ), 0⟩ := by rw [← Int.cast_natCast, gaussianInt_intCast]
  have hc_od : (((2 * M + 1).choose (2 * k + 1) : ℕ) : GaussianInt) =
      ⟨((2 * M + 1).choose (2 * k + 1) : ℤ), 0⟩ := by rw [← Int.cast_natCast, gaussianInt_intCast]
  rw [Zsqrtd.re_add, hzk_even, hzk_odd, hc_ev, hc_od]; simp only [Zsqrtd.re_mul]; ring

private lemma two_pow_succ_dvd_choose_two_mul_pow {p w k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k)
    (hw_pos : 0 < w) (hw_even : 2 ∣ w) :
    2 ^ ((p.choose 2 * w ^ 2).factorization 2 + 1) ∣ p.choose (2 * k) * w ^ (2 * k) := by
  obtain ⟨n₀, rfl⟩ : ∃ n₀, p = n₀ + 2 := ⟨p - 2, by omega⟩
  set a := (n₀ + 2).choose 2
  have ha_pos : 0 < a := Nat.choose_pos (by omega)
  set r_a := a.factorization 2; set e := w.factorization 2
  have hfact_eq : (a * w ^ 2).factorization 2 = r_a + 2 * e := by
    rw [Nat.factorization_mul ha_pos.ne' (pow_ne_zero 2 hw_pos.ne'), Nat.factorization_pow]
    simp [r_a, e]
  have he_pos : 1 ≤ e := by
    obtain ⟨t, ht⟩ := hw_even; dsimp only [e]
    rw [ht, Nat.factorization_mul (by decide) (by omega)]
    simp only [FunLike.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two]; omega
  have hchoose_id : k * (2 * k - 1) * (n₀ + 2).choose (2 * k) = a * n₀.choose (2 * k - 2) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 := Nat.add_one_mul_choose_eq (n₀ + 1) (2 * j + 1)
    have h2 := Nat.add_one_mul_choose_eq n₀ (2 * j)
    have h3 : (n₀ + 2) * (n₀ + 1) = a * 2 := by
      simpa [a] using Nat.add_one_mul_choose_eq (n₀ + 1) 1
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) - 2 = 2 * j by omega,
      show 2 * (j + 1) = 2 * j + 2 by omega]
    apply Nat.eq_of_mul_eq_mul_left zero_lt_two
    calc 2 * ((j + 1) * (2 * j + 1) * (n₀ + 2).choose (2 * j + 2))
      _ = ((n₀ + 2).choose (2 * j + 2) * (2 * j + 2)) * (2 * j + 1) := by ring
      _ = (n₀ + 2) * ((n₀ + 1).choose (2 * j + 1) * (2 * j + 1)) := by rw [← h1]; ring
      _ = ((n₀ + 2) * (n₀ + 1)) * n₀.choose (2 * j) := by rw [← h2]; ring
      _ = 2 * (a * n₀.choose (2 * j)) := by rw [h3]; ring
  set s := k.factorization 2; set q := ordCompl[2] k
  have hsq : 2 ^ s * q = k := Nat.ordProj_mul_ordCompl_eq_self k 2
  have hs_lt : s < k :=
    lt_of_lt_of_le s.lt_two_pow_self (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k 2))
  have hexp_le : (r_a + 2 * e + 1) + s ≤ r_a + 2 * k * e := by
    have hk_le : k ≤ (2 * k - 2) * e :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have hmul : (2 * k - 2) * e + 2 * e = 2 * k * e := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hdvd_aw : 2 ^ ((r_a + 2 * e + 1) + s) ∣ a * n₀.choose (2 * k - 2) * w ^ (2 * k) := by
    have hw_dvd : 2 ^ (2 * k * e) ∣ w ^ (2 * k) := by
      rw [mul_comm (2 * k) e, pow_mul]; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd w 2) (2 * k)
    have hprod_dvd : 2 ^ (r_a + 2 * k * e) ∣ a * w ^ (2 * k) := by
      rw [pow_add]; exact mul_dvd_mul (Nat.ordProj_dvd a 2) hw_dvd
    exact dvd_trans (Nat.pow_dvd_pow 2 hexp_le)
      (dvd_trans hprod_dvd ⟨n₀.choose (2 * k - 2), by ring⟩)
  have hdvd_mul :
      2 ^ (r_a + 2 * e + 1) ∣ (q * (2 * k - 1)) * ((n₀ + 2).choose (2 * k) * w ^ (2 * k)) := by
    apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ s)
    have hrw : 2 ^ s * ((q * (2 * k - 1)) * ((n₀ + 2).choose (2 * k) * w ^ (2 * k))) =
        a * n₀.choose (2 * k - 2) * w ^ (2 * k) := by
      calc 2 ^ s * ((q * (2 * k - 1)) * ((n₀ + 2).choose (2 * k) * w ^ (2 * k)))
        _ = ((2 ^ s * q) * (2 * k - 1) * (n₀ + 2).choose (2 * k)) * w ^ (2 * k) := by ring
        _ = (k * (2 * k - 1) * (n₀ + 2).choose (2 * k)) * w ^ (2 * k) := by rw [hsq]
        _ = a * n₀.choose (2 * k - 2) * w ^ (2 * k) := by rw [hchoose_id]
    rw [hrw, ← pow_add, add_comm s]; exact hdvd_aw
  have hcop : Nat.Coprime (2 ^ (r_a + 2 * e + 1)) (q * (2 * k - 1)) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (Nat.coprime_ordCompl Nat.prime_two (by omega))
      (by rw [Nat.coprime_two_left, Nat.odd_iff]; omega))
  rw [hfact_eq]; exact hcop.dvd_of_dvd_mul_left hdvd_mul

/-! ### Lebesgue's classification of $x^2 + 1 = y^n$ -/

private lemma sq_add_one_eq_pow_of_odd {x y : ℤ} {n : ℕ} (hn : 2 ≤ n) (hn_odd : Odd n)
    (h : x ^ 2 + 1 = y ^ n) : x = 0 ∧ y = 1 := by
  set p := n.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hp_odd : Odd p := by
    by_contra hp_not_odd; rw [Nat.not_odd_iff_even] at hp_not_odd
    rcases hp_not_odd with ⟨kp, hkp⟩; rcases hn_odd with ⟨kn, hkn⟩; dsimp only [p] at hkp
    have hmul : (kp + kp) * m = 2 * (kp * m) := by ring
    rw [hm, hkp, hmul] at hkn; omega
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; rcases hp_odd with ⟨t, ht⟩; omega
  set y' : ℤ := y ^ m
  have hyp : x ^ 2 + 1 = y' ^ p := by dsimp only [y']; rw [h, hm, mul_comm, pow_mul]
  have hy'_odd : Odd y' := by
    rw [← Int.not_even_iff_odd]; rintro ⟨k, hk⟩
    have h4_dvd : (4 : ℤ) ∣ x ^ 2 + 1 := by
      rw [hyp, hk, show k + k = 2 * k by ring, mul_pow]
      exact dvd_trans (show (4 : ℤ) ∣ (2 : ℤ) ^ p by
        simpa using pow_dvd_pow (2 : ℤ) (show 2 ≤ p by omega)) (dvd_mul_right _ _)
    rcases Int.emod_two_eq_zero_or_one x with hx2 | hx2
    · obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero hx2; obtain ⟨r, hr⟩ := h4_dvd
      have : 4 * q ^ 2 + 1 = 4 * r := by linarith
      omega
    · obtain ⟨q, hq⟩ : (2 : ℤ) ∣ x - 1 := Int.dvd_self_sub_of_emod_eq hx2
      obtain ⟨r, hr⟩ := h4_dvd; have hx_eq : x = 2 * q + 1 := by omega
      have : 4 * (q ^ 2 + q) + 2 = 4 * r := by rw [hx_eq] at hr; linarith
      omega
  have hcop_x_yp : IsCoprime x (y' ^ p) := ⟨-x, 1, by linear_combination -hyp⟩
  have hcop_2x : IsCoprime (2 * x) (y' ^ p) :=
    IsCoprime.mul_left ((Int.isCoprime_two_left.mpr hy'_odd).pow_right) hcop_x_yp
  obtain ⟨u, v, huv_pow, huv_norm⟩ :=
    exists_gaussianInt_pow_eq_of_odd x 1 hp_odd (by simpa using hyp) hcop_2x
  have hv_dvd : v ∣ 1 := by
    have him := congrArg Zsqrtd.im huv_pow
    dsimp only at him; rw [← him]; exact dvd_im_pow_gaussianInt u v p
  have hv2 : v ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hv_dvd) with rfl | rfl <;> norm_num
  have hu_even : (2 : ℤ) ∣ u := by
    rw [← even_iff_two_dvd]; by_contra hu_not_even; rw [Int.not_even_iff_odd] at hu_not_even
    rcases hu_not_even with ⟨k, rfl⟩; rcases hy'_odd with ⟨r, hr⟩
    have : 2 * r + 1 = 4 * (k ^ 2 + k) + 2 := by linarith [huv_norm, hv2]
    omega
  have hu0 : u = 0 := by
    by_contra hu_ne
    obtain ⟨M, hM⟩ := hp_odd
    have hM1 : 1 ≤ M := by omega
    have him_raw : 1 = (-1) ^ M * v *
        ∑ k ∈ Finset.range (M + 1), (-1) ^ k * (p.choose (2 * k) : ℤ) * u ^ (2 * k) := by
      have him := congrArg Zsqrtd.im huv_pow; dsimp only at him
      rw [hM, im_pow_odd_gaussianInt hv2 M, ← hM] at him; exact him.symm
    set ε : ℤ := (-1) ^ M * v
    have him_eq : 1 = ε *
        ∑ k ∈ Finset.range (M + 1), (-1) ^ k * (p.choose (2 * k) : ℤ) * u ^ (2 * k) := him_raw
    have hε2 : ε ^ 2 = 1 := by
      dsimp only [ε]; rw [mul_pow, ← pow_mul, mul_comm M 2, pow_mul, hv2]; norm_num
    have hu2_ge4 : 4 ≤ u ^ 2 := by
      obtain ⟨t, rfl⟩ := hu_even
      nlinarith [sq_abs t, Int.one_le_abs (show t ≠ 0 from fun ht ↦ hu_ne (by simp [ht]))]
    have hε_eq1 : ε = 1 := by
      have hsplit : ∑ k ∈ Finset.range (M + 1),
          (-1) ^ k * (p.choose (2 * k) : ℤ) * u ^ (2 * k) =
          1 + u ^ 2 * ∑ j ∈ Finset.range M,
            (-1) ^ (j + 1) * (p.choose (2 * (j + 1)) : ℤ) * u ^ (2 * j) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, mul_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Finset.mul_sum]
        rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]; ring
      have hmul_ε : ε = 1 + u ^ 2 * ∑ j ∈ Finset.range M,
          (-1) ^ (j + 1) * (p.choose (2 * (j + 1)) : ℤ) * u ^ (2 * j) := by
        have h1 := congrArg (ε * ·) him_eq
        rw [mul_one, ← mul_assoc, ← sq, hε2, one_mul, hsplit] at h1; exact h1
      have hdvd_ε : u ^ 2 ∣ ε - 1 := ⟨_, by linarith⟩
      rcases sq_eq_one_iff.mp hε2 with hε1 | hε_neg1
      · exact hε1
      · exfalso; rw [hε_neg1, show (-1 : ℤ) - 1 = -(2 : ℤ) by norm_num, dvd_neg] at hdvd_ε
        have := Int.le_of_dvd (by decide) hdvd_ε; omega
    rw [hε_eq1, one_mul] at him_eq
    obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at him_eq
    simp only [pow_zero, mul_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.add_assoc] at him_eq
    have hbalance : (p.choose 2 : ℤ) * u ^ 2 =
        ∑ j ∈ Finset.range K,
          (-1) ^ (j + 2) * (p.choose (2 * (j + 2)) : ℤ) * u ^ (2 * (j + 2)) := by linarith
    set w : ℕ := u.natAbs
    have hw_pos : 0 < w := Int.natAbs_pos.mpr hu_ne
    have hw_even : 2 ∣ w := by
      obtain ⟨t, ht⟩ := hu_even; refine ⟨t.natAbs, ?_⟩
      dsimp only [w]; rw [ht, Int.natAbs_mul]; rfl
    set r := (p.choose 2 * w ^ 2).factorization 2
    have hnot_dvd : ¬ 2 ^ (r + 1) ∣ p.choose 2 * w ^ 2 :=
      Nat.pow_succ_factorization_not_dvd
        (Nat.mul_ne_zero (Nat.choose_pos (by omega)).ne' (pow_ne_zero 2 hw_pos.ne')) Nat.prime_two
    have hdvd_rhs : (2 : ℤ) ^ (r + 1) ∣ (p.choose 2 : ℤ) * u ^ 2 := by
      rw [hbalance]; refine Finset.dvd_sum fun j _ ↦ ?_
      have hdN := two_pow_succ_dvd_choose_two_mul_pow (p := p) (w := w) (k := j + 2)
        (by omega) (by omega) hw_pos hw_even
      have hdZ : (2 : ℤ) ^ (r + 1) ∣
          (p.choose (2 * (j + 2)) : ℤ) * (w : ℤ) ^ (2 * (j + 2)) := by exact_mod_cast hdN
      rw [show (w : ℤ) ^ (2 * (j + 2)) = u ^ (2 * (j + 2)) by
        rw [pow_mul, pow_mul, Int.natCast_natAbs, sq_abs]] at hdZ
      rw [mul_assoc]; exact _root_.dvd_mul_of_dvd_right hdZ _
    have hdvd_nat : 2 ^ (r + 1) ∣ p.choose 2 * w ^ 2 := by
      rw [← show (w : ℤ) ^ 2 = u ^ 2 by rw [Int.natCast_natAbs, sq_abs]] at hdvd_rhs
      exact_mod_cast hdvd_rhs
    exact hnot_dvd hdvd_nat
  subst hu0
  have hx0 : x = 0 := by
    obtain ⟨M, hM⟩ := hp_odd; have hre := congrArg Zsqrtd.re huv_pow; dsimp only at hre
    rw [hM, gaussianInt_zero_im_pow_odd hv2 M] at hre; exact hre.symm
  subst hx0
  exact ⟨rfl, hn_odd.strictMono_pow.injective (by simpa using h.symm)⟩

/-- **Lebesgue's theorem on $x^2 + 1 = y^n$ (1850)**: for integers $x, y \in \mathbb{Z}$ and any
natural number $n \ge 2$, $x^2 + 1 = y^n$ holds if and only if $x = 0$ and either $y = 1$, or
$n$ is even and $y = -1$. -/
theorem sq_add_one_eq_pow_iff {x y : ℤ} {n : ℕ} (hn : 2 ≤ n) :
    x ^ 2 + 1 = y ^ n ↔ x = 0 ∧ (y = 1 ∨ Even n ∧ y = -1) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases Nat.even_or_odd n with hn_even | hn_odd
    · obtain ⟨m, rfl⟩ := hn_even
      have hfac : (y ^ m - x) * (y ^ m + x) = 1 := by
        rw [show m + m = 2 * m by omega, pow_mul'] at h; linear_combination -h
      have hx0 : x = 0 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hfac with h1 | h1
        · rw [h1, one_mul] at hfac; omega
        · rw [h1, neg_one_mul] at hfac; omega
      subst hx0
      have hy_abs : |y| = 1 :=
        (pow_left_inj₀ (abs_nonneg y) zero_le_one (by omega : m + m ≠ 0)).mp
          (by rw [← abs_pow, show y ^ (m + m) = 1 by omega, abs_one, one_pow])
      rcases abs_eq (zero_le_one' ℤ) |>.mp hy_abs with rfl | rfl
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr ⟨⟨m, rfl⟩, rfl⟩⟩
    · exact (sq_add_one_eq_pow_of_odd hn hn_odd h).imp_right Or.inl
  · rintro ⟨rfl, rfl | ⟨hn_even, rfl⟩⟩
    · norm_num
    · rw [hn_even.neg_one_pow]; norm_num

/-- **Lebesgue's classification at $D = 1$** in `Int.IsLebesgueNagellPoint` form: for $n \ge 2$,
`Int.IsLebesgueNagellPoint 1 x y n` holds if and only if $x = 0$ and either $y = 1$, or $n$ is
even and $y = -1$. -/
theorem isLebesgueNagellPoint_one_iff {x y : ℤ} {n : ℕ} (hn : 2 ≤ n) :
    IsLebesgueNagellPoint 1 x y n ↔ x = 0 ∧ (y = 1 ∨ Even n ∧ y = -1) := by
  rw [isLebesgueNagellPoint_iff, sq_add_one_eq_pow_iff hn]

/-! ### Coprime power-product helpers and Fermat's descent on $x^4 - 3 y^4 = z^2$ -/

private lemma isCoprime_three_of_not_dvd {n : ℤ} (h : ¬ (3 : ℤ) ∣ n) : IsCoprime (3 : ℤ) n :=
  (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).coprime_iff_not_dvd.mpr h

private lemma nonneg_eq_pow_of_mul_eq_pow {a b c : ℤ} {k : ℕ} (hk : k ≠ 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : IsCoprime a b) (h : a * b = c ^ k) :
    ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ a = u ^ k ∧ b = v ^ k ∧ u * v = c ∧ IsCoprime u v := by
  obtain ⟨u₀, hu₀⟩ := exists_associated_pow_of_mul_eq_pow' hab h
  obtain ⟨v₀, hv₀⟩ := exists_associated_pow_of_mul_eq_pow' hab.symm (by rwa [mul_comm])
  set u := |u₀|; set v := |v₀|
  have hu_eq : a = u ^ k := by
    have habs := congrArg (Nat.cast : ℕ → ℤ) (Int.associated_iff_natAbs.mp hu₀)
    simp only [Int.natCast_natAbs, abs_pow, abs_of_nonneg ha] at habs; exact habs.symm
  have hv_eq : b = v ^ k := by
    have habs := congrArg (Nat.cast : ℕ → ℤ) (Int.associated_iff_natAbs.mp hv₀)
    simp only [Int.natCast_natAbs, abs_pow, abs_of_nonneg hb] at habs; exact habs.symm
  have huv_eq : u * v = c :=
    (pow_left_inj₀ (mul_nonneg (abs_nonneg u₀) (abs_nonneg v₀)) hc hk).mp
      (by rw [mul_pow, ← hu_eq, ← hv_eq, h])
  have hcop_uv : IsCoprime u v := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [hu_eq, hv_eq, pow_succ, pow_succ] at hab
    obtain ⟨r, s, hrs⟩ := hab; exact ⟨r * u ^ m, s * v ^ m, by linear_combination hrs⟩
  exact ⟨u, v, abs_nonneg u₀, abs_nonneg v₀, hu_eq, hv_eq, huv_eq, hcop_uv⟩

private lemma pos_eq_pow_four_or_three_mul_pow_four {a b c : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : IsCoprime a b) (h : a * b = 3 * c ^ 4) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u * v = c ∧ IsCoprime u v ∧
      (a = u ^ 4 ∧ b = 3 * v ^ 4 ∨ a = 3 * u ^ 4 ∧ b = v ^ 4) := by
  have h3_dvd : ((3 : ℕ) : ℤ) ∣ a * b := ⟨c ^ 4, by simpa using h⟩
  rcases Int.Prime.dvd_mul' (by decide : Nat.Prime 3) h3_dvd with ⟨a', ha'⟩ | ⟨b', hb'⟩
  · simp only [Nat.cast_ofNat] at ha'; subst ha'
    obtain ⟨u, v, hu, hv, rfl, rfl, huv, hcop_uv⟩ :=
      nonneg_eq_pow_of_mul_eq_pow (k := 4) (by decide) (by omega) hb.le hc.le
        hab.of_mul_left_right (by linarith)
    exact ⟨u, v, lt_of_le_of_ne hu (fun h0 ↦ by subst h0; simp at huv; omega),
      lt_of_le_of_ne hv (fun h0 ↦ by subst h0; simp at huv; omega), huv, hcop_uv, Or.inr ⟨rfl, rfl⟩⟩
  · simp only [Nat.cast_ofNat] at hb'; subst hb'
    obtain ⟨u, v, hu, hv, rfl, rfl, huv, hcop_uv⟩ :=
      nonneg_eq_pow_of_mul_eq_pow (k := 4) (by decide) ha.le (by omega) hc.le
        hab.of_mul_right_right (by linarith)
    exact ⟨u, v, lt_of_le_of_ne hu (fun h0 ↦ by subst h0; simp at huv; omega),
      lt_of_le_of_ne hv (fun h0 ↦ by subst h0; simp at huv; omega), huv, hcop_uv, Or.inl ⟨rfl, rfl⟩⟩

private lemma not_exists_sq_eq_of_mod_four_eq_three {n : ℤ} (hn : n % 4 = 3) (s : ℤ) :
    n ≠ s ^ 2 := by
  rintro rfl; rcases Int.emod_two_eq_zero_or_one s with hs | hs
  · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hs
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · obtain ⟨k, hk⟩ : (2 : ℤ) ∣ s - 1 := Int.dvd_self_sub_of_emod_eq hs
    have hs_eq : s = 2 * k + 1 := by omega
    have : s ^ 2 = 4 * (k ^ 2 + k) + 1 := by rw [hs_eq]; ring
    omega

private lemma descend_sum_prod_twelve_pow_four {a b x m : ℤ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hx_pos : 0 < x) (hm_pos : 0 < m)
    (ha_odd : Odd a) (hx_odd : Odd x) (hab_cop : IsCoprime a b)
    (hsum : a + b = x ^ 2) (hprod : a * b = 12 * m ^ 4) :
    ∃ u v w : ℤ, 0 < v ∧ v ≤ m ∧ u ^ 4 - 3 * v ^ 4 = w ^ 2 := by
  have hcop_4a : IsCoprime (4 : ℤ) a := by
    simpa using (Int.isCoprime_two_left.mpr ha_odd).pow_left (m := 2)
  obtain ⟨b', rfl⟩ : (4 : ℤ) ∣ b :=
    hcop_4a.dvd_of_dvd_mul_left ⟨3 * m ^ 4, by linear_combination hprod⟩
  obtain ⟨p, q, hp_pos, hq_pos, hpq, hpq_cop, hpq_cases⟩ :=
    pos_eq_pow_four_or_three_mul_pow_four ha_pos (by omega) hm_pos hab_cop.of_mul_right_right
      (by linarith)
  rcases hpq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hp_odd : Odd p := by
      rw [← Int.not_even_iff_odd] at ha_odd ⊢
      exact fun hp_ev ↦ ha_odd (hp_ev.pow_of_ne_zero (by decide))
    have hp_not_dvd3 : ¬ (3 : ℤ) ∣ p := by
      rintro ⟨t, rfl⟩
      have h3a : (3 : ℤ) ∣ (3 * t) ^ 4 := ⟨27 * t ^ 4, by ring⟩
      have h3b : (3 : ℤ) ∣ 4 * (3 * q ^ 4) := ⟨4 * q ^ 4, by ring⟩
      exact absurd (Int.isUnit_iff.mp (hab_cop.isUnit_of_dvd' h3a h3b)) (by decide)
    obtain ⟨β, hβ⟩ : (2 : ℤ) ∣ x - p ^ 2 := by
      rcases hx_odd with ⟨rx, hrx⟩; rcases hp_odd with ⟨rp, hrp⟩
      exact ⟨rx - 2 * rp ^ 2 - 2 * rp, by rw [hrx, hrp]; ring⟩
    set α : ℤ := β + p ^ 2
    have hαβ_prod : α * β = 3 * q ^ 4 := by
      have : 4 * (α * β) = (x + p ^ 2) * (x - p ^ 2) := by
        rw [show x + p ^ 2 = 2 * α by dsimp only [α]; omega, hβ]; ring
      linarith [show (x + p ^ 2) * (x - p ^ 2) = x ^ 2 - p ^ 4 by ring]
    have hβ_pos : 0 < β := by
      have h12q : 0 < 12 * q ^ 4 := by positivity
      have hxp : p ^ 4 < x ^ 2 := by linarith
      have : p ^ 2 < x := by nlinarith [sq_nonneg x, sq_nonneg (p ^ 2)]
      omega
    have hαβ_cop : IsCoprime α β := by
      apply isCoprime_of_neg_right; apply isCoprime_of_add_mul
      rw [show α + -β = p ^ 2 by dsimp only [α]; ring,
        show α * -β = (-3) * q ^ 4 by linear_combination -hαβ_prod]
      exact IsCoprime.pow_left (IsCoprime.mul_right
        ((isCoprime_three_of_not_dvd hp_not_dvd3).symm.neg_right) hpq_cop.pow_right)
    obtain ⟨u, v, hu_pos, hv_pos, huv_q, _, huv_cases⟩ :=
      pos_eq_pow_four_or_three_mul_pow_four (by positivity) hβ_pos hq_pos hαβ_cop hαβ_prod
    rcases huv_cases with ⟨hα_eq, hβ_eq⟩ | ⟨hα_eq, hβ_eq⟩
    · refine ⟨u, v, p, hv_pos, ?_, by dsimp only [α] at hα_eq; linarith⟩
      calc v ≤ u * v := by nlinarith
        _ = q := huv_q
        _ ≤ p * q := by nlinarith
        _ = m := hpq
    · exfalso
      have hmod3 : ((p : ZMod 3) ^ 2 + (v : ZMod 3) ^ 4) = 0 := by
        have hcast : (((p ^ 2 + v ^ 4 : ℤ) : ZMod 3)) = (((3 * u ^ 4 : ℤ) : ZMod 3)) :=
          congrArg Int.cast (by dsimp only [α] at hα_eq; linarith)
        push_cast at hcast; simpa [show (3 : ZMod 3) = 0 from rfl] using hcast
      have hp0 : (p : ZMod 3) = 0 := by
        generalize (p : ZMod 3) = pm, (v : ZMod 3) = vm at hmod3; revert pm vm; decide
      exact hp_not_dvd3 ((ZMod.intCast_zmod_eq_zero_iff_dvd p 3).mp hp0)
  · exfalso
    set α : ℤ := x + 2 * q ^ 2; set β : ℤ := x - 2 * q ^ 2
    have hαβ_prod : α * β = 3 * p ^ 4 := by
      have : α * β = x ^ 2 - 4 * q ^ 4 := by dsimp only [α, β]; ring
      linarith
    have hβ_pos : 0 < β := by
      have h3p : 0 < 3 * p ^ 4 := by positivity
      have hxq : (2 * q ^ 2) ^ 2 < x ^ 2 := by linarith
      have : 2 * q ^ 2 < x := by nlinarith [sq_nonneg x, sq_nonneg (2 * q ^ 2)]
      dsimp only [β]; omega
    have hα_odd : Odd α := by
      rcases hx_odd with ⟨rx, hrx⟩; exact ⟨rx + q ^ 2, by dsimp only [α]; rw [hrx]; ring⟩
    have hβ_odd : Odd β := by
      rcases hx_odd with ⟨rx, hrx⟩; exact ⟨rx - q ^ 2, by dsimp only [β]; rw [hrx]; ring⟩
    have hαβ_cop : IsCoprime α β := by
      apply isCoprime_of_neg_right; apply isCoprime_of_add_mul
      rw [show α + -β = 4 * q ^ 2 by dsimp only [α, β]; ring,
        show α * -β = -(3 * p ^ 4) by linear_combination -hαβ_prod]
      obtain ⟨r, s, hrs⟩ := hab_cop.symm; exact ⟨r * q ^ 2, -s, by linear_combination hrs⟩
    obtain ⟨u, v, _, _, _, _, huv_cases⟩ :=
      pos_eq_pow_four_or_three_mul_pow_four (by dsimp only [α]; positivity) hβ_pos hp_pos
        hαβ_cop hαβ_prod
    have h4_dvd_uv : ∃ U V : ℤ, Odd U ∧ Odd V ∧ (4 : ℤ) ∣ U ^ 4 - 3 * V ^ 4 := by
      have hodd4 : ∀ w : ℤ, Odd (w ^ 4) → Odd w := fun w hw ↦ by
        rw [← Int.not_even_iff_odd] at hw ⊢; exact fun hev ↦ hw (hev.pow_of_ne_zero (by decide))
      have hodd3 : ∀ w : ℤ, Odd (3 * w ^ 4) → Odd w := fun w hw ↦ by
        rw [← Int.not_even_iff_odd] at hw ⊢
        exact fun hev ↦ hw ((hev.pow_of_ne_zero (by decide)).mul_left 3)
      rcases huv_cases with ⟨hα_eq, hβ_eq⟩ | ⟨hα_eq, hβ_eq⟩
      · exact ⟨u, v, hodd4 u (hα_eq ▸ hα_odd), hodd3 v (hβ_eq ▸ hβ_odd), q ^ 2,
          by dsimp only [α, β] at hα_eq hβ_eq; linarith⟩
      · exact ⟨v, u, hodd4 v (hβ_eq ▸ hβ_odd), hodd3 u (hα_eq ▸ hα_odd), -(q ^ 2),
          by dsimp only [α, β] at hα_eq hβ_eq; linarith⟩
    obtain ⟨U, V, ⟨rU, rfl⟩, ⟨rV, rfl⟩, k4, hk4⟩ := h4_dvd_uv
    have : (2 * rU + 1) ^ 4 - 3 * (2 * rV + 1) ^ 4 =
        4 * (4 * rU ^ 4 + 8 * rU ^ 3 + 6 * rU ^ 2 + 2 * rU -
          12 * rV ^ 4 - 24 * rV ^ 3 - 18 * rV ^ 2 - 6 * rV - 1) + 2 := by ring
    omega

/-- **Fermat descent on $x^4 - 3 y^4 = z^2$**: for all integers $x, y, z \in \mathbb{Z}$ with
$y \neq 0$, one has $x^4 - 3 y^4 \neq z^2$. -/
theorem pow_four_sub_three_mul_pow_four_ne_sq {x y z : ℤ} (hy : y ≠ 0) :
    x ^ 4 - 3 * y ^ 4 ≠ z ^ 2 := by
  suffices ∀ n : ℕ, ∀ x y z : ℤ, y.natAbs = n → y ≠ 0 → x ^ 4 - 3 * y ^ 4 ≠ z ^ 2 from
    this y.natAbs x y z rfl hy
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro x y z hyn hy0 heq
    set X := |x|; set Y := |y|; set Z := |z|
    have hY_pos : 0 < Y := abs_pos.mpr hy0
    have hYn : Y.natAbs = n := by rw [Int.natAbs_abs, hyn]
    have hXYZ : X ^ 4 - 3 * Y ^ 4 = Z ^ 2 := by
      rw [show X ^ 4 = x ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs],
        show Y ^ 4 = y ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs],
        sq_abs z, heq]
    have hX_pos : 0 < X := by
      by_contra hX0; rw [le_antisymm (not_lt.mp hX0) (abs_nonneg x)] at hXYZ
      have : 0 < Y ^ 4 := by positivity
      nlinarith [sq_nonneg Z]
    have hcop_XY : IsCoprime X Y := by
      rw [Int.isCoprime_iff_gcd_eq_one]; by_contra hne1
      obtain ⟨p, hp, hpX, hpY⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne1
      obtain ⟨X₁, hX₁⟩ := Int.natCast_dvd.mpr hpX; obtain ⟨Y₁, hY₁⟩ := Int.natCast_dvd.mpr hpY
      obtain ⟨Z₁, hZ₁⟩ : (p : ℤ) ^ 2 ∣ Z := by
        rw [← Int.pow_dvd_pow_iff two_ne_zero, ← hXYZ, hX₁, hY₁]
        exact ⟨X₁ ^ 4 - 3 * Y₁ ^ 4, by ring⟩
      have heq₁ : X₁ ^ 4 - 3 * Y₁ ^ 4 = Z₁ ^ 2 :=
        mul_left_cancel₀ (pow_ne_zero 4 (Int.natCast_ne_zero.mpr hp.ne_zero))
          (by rw [hX₁, hY₁, hZ₁] at hXYZ; linear_combination hXYZ)
      have hY₁_ne : Y₁ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hY₁; omega
      exact ih Y₁.natAbs (by rw [← hYn, hY₁, Int.natAbs_mul, Int.natAbs_natCast]; exact
        lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hY₁_ne) hp.one_lt) X₁ Y₁ Z₁ rfl hY₁_ne heq₁
    have hX_not_dvd3 : ¬ (3 : ℤ) ∣ X := by
      rintro ⟨X₀, hX₀⟩
      have h3Z2 : ((3 : ℕ) : ℤ) ∣ Z ^ 2 := ⟨27 * X₀ ^ 4 - Y ^ 4, by rw [← hXYZ, hX₀]; ring⟩
      obtain ⟨Z₀, hZ₀⟩ := Int.Prime.dvd_pow' (by decide : Nat.Prime 3) h3Z2
      simp only [Nat.cast_ofNat] at hZ₀
      have h3Y4 : ((3 : ℕ) : ℤ) ∣ Y ^ 4 := ⟨9 * X₀ ^ 4 - Z₀ ^ 2, by
        have : 3 * Y ^ 4 = 9 * (9 * X₀ ^ 4 - Z₀ ^ 2) := by
          rw [show 3 * Y ^ 4 = X ^ 4 - Z ^ 2 by linarith, hX₀, hZ₀]; ring
        simpa using (show Y ^ 4 = 3 * (9 * X₀ ^ 4 - Z₀ ^ 2) by linarith)⟩
      have h3Y : (3 : ℤ) ∣ Y := by simpa using Int.Prime.dvd_pow' (by decide : Nat.Prime 3) h3Y4
      exact absurd (Int.isUnit_iff.mp (hcop_XY.isUnit_of_dvd' ⟨X₀, hX₀⟩ h3Y)) (by decide)
    have hY_even : (2 : ℤ) ∣ Y := by
      rw [← even_iff_two_dvd]; by_contra hY_not_even; rw [Int.not_even_iff_odd] at hY_not_even
      obtain ⟨k, hk⟩ : (8 : ℤ) ∣ Y ^ 4 - 1 := by
        rw [show Y ^ 4 - 1 = (Y ^ 2 - 1) * (Y ^ 2 + 1) by ring]
        exact (Int.eight_dvd_sq_sub_one_of_odd hY_not_even).mul_right _
      have hmod8 : ((X : ZMod 8) ^ 4 - 3 - (Z : ZMod 8) ^ 2) = 0 := by
        have hcast : (((X ^ 4 - 3 - Z ^ 2 : ℤ) : ZMod 8)) = (((24 * k : ℤ) : ZMod 8)) :=
          congrArg Int.cast (by linarith : X ^ 4 - 3 - Z ^ 2 = 24 * k)
        push_cast at hcast; simpa [show (24 : ZMod 8) = 0 from rfl] using hcast
      generalize (X : ZMod 8) = xm, (Z : ZMod 8) = zm at hmod8; revert xm zm; decide
    obtain ⟨m, hm_eq⟩ := hY_even
    have hm_pos : 0 < m := by omega
    have hX_odd : Odd X := by
      rw [← Int.not_even_iff_odd]; rintro ⟨k, hk⟩
      exact absurd (Int.isUnit_iff.mp (hcop_XY.isUnit_of_dvd' ⟨k, by omega⟩ ⟨m, hm_eq⟩)) (by decide)
    have hZ_odd : Odd Z := by
      rw [← Int.not_even_iff_odd]; intro hZ_ev
      have hZ2_ev : Even (Z ^ 2) := hZ_ev.pow_of_ne_zero two_ne_zero
      rw [← hXYZ] at hZ2_ev; rcases hX_odd.pow (n := 4) with ⟨rx, hrx⟩
      have h3Y4_ev : Even (3 * Y ^ 4) := ⟨24 * m ^ 4, by rw [hm_eq]; ring⟩
      rcases h3Y4_ev with ⟨ry, hry⟩; rcases hZ2_ev with ⟨rz, hrz⟩; omega
    obtain ⟨a, ha_eq⟩ : (2 : ℤ) ∣ X ^ 2 + Z := by
      rcases hX_odd with ⟨rx, hrx⟩; rcases hZ_odd with ⟨rz, hrz⟩
      exact ⟨2 * rx ^ 2 + 2 * rx + rz + 1, by rw [hrx, hrz]; ring⟩
    set b : ℤ := X ^ 2 - a
    have hab_sum : a + b = X ^ 2 := by dsimp only [b]; ring
    have hab_prod : a * b = 12 * m ^ 4 := by
      have : 4 * (a * b) = (X ^ 2 + Z) * (X ^ 2 - Z) := by
        rw [ha_eq, show X ^ 2 - Z = 2 * b by dsimp only [b]; omega]; ring
      linarith [show (X ^ 2 + Z) * (X ^ 2 - Z) = X ^ 4 - Z ^ 2 by ring,
        show 3 * Y ^ 4 = 48 * m ^ 4 by rw [hm_eq]; ring]
    have hb_pos : 0 < b := by
      have h3Y : 0 < 3 * Y ^ 4 := by positivity
      have hZX : Z ^ 2 < (X ^ 2) ^ 2 := by linarith
      have : Z < X ^ 2 := by nlinarith [abs_nonneg z, sq_nonneg (X ^ 2)]
      dsimp only [b]; omega
    have ha_pos : 0 < a := by have := abs_nonneg z; omega
    have hab_cop : IsCoprime a b := by
      apply isCoprime_of_add_mul
      rw [hab_sum, hab_prod, show (12 : ℤ) * m ^ 4 = (2 : ℤ) ^ 2 * (3 * m ^ 4) by ring]
      exact IsCoprime.pow_left (IsCoprime.mul_right ((Int.isCoprime_two_right.mpr hX_odd).pow_right)
        (IsCoprime.mul_right (isCoprime_three_of_not_dvd hX_not_dvd3).symm
          ((hm_eq ▸ hcop_XY).of_mul_right_right.pow_right)))
    have hdesc : ∃ u v w : ℤ, 0 < v ∧ v ≤ m ∧ u ^ 4 - 3 * v ^ 4 = w ^ 2 := by
      rcases Int.even_or_odd a with ha_ev | ha_odd
      · have hb_odd : Odd b := by
          rcases ha_ev with ⟨ka, hka⟩; rw [← Int.not_even_iff_odd]; rintro ⟨kb, hkb⟩
          rcases hX_odd.pow (n := 2) with ⟨rx, hrx⟩; omega
        exact descend_sum_prod_twelve_pow_four hb_pos ha_pos hX_pos hm_pos hb_odd hX_odd
          hab_cop.symm (by rw [add_comm, hab_sum]) (by rw [mul_comm, hab_prod])
      · exact descend_sum_prod_twelve_pow_four ha_pos hb_pos hX_pos hm_pos ha_odd hX_odd
          hab_cop hab_sum hab_prod
    obtain ⟨u, v, w, hv_pos, hv_le_m, huvw⟩ := hdesc
    exact ih v.natAbs (hYn ▸ Int.natAbs_lt_natAbs_of_nonneg_of_lt hv_pos.le (by omega))
      u v w rfl hv_pos.ne' huvw

/-! ### Lucas's theorem on $A^4 + B^4 = C^3$ -/

private lemma pos_and_eq_sq_of_mul_eq_sq_of_neg_mod_four_eq_three {p q S : ℤ}
    (hS : S ≠ 0) (hpq : p * q = S ^ 2) (hcop : IsCoprime p q) (hmod : (-q) % 4 = 3) :
    0 < p ∧ 0 < q ∧ ∃ X : ℤ, 0 < X ∧ p = X ^ 2 := by
  have hS2_pos : 0 < S ^ 2 := sq_pos_of_ne_zero hS
  have hq_pos : 0 < q := by
    by_contra hle
    have hq_neg : q < 0 :=
      lt_of_le_of_ne (not_lt.mp hle) (fun hz ↦ by rw [hz, mul_zero] at hpq; omega)
    have hp_neg : p < 0 := by nlinarith
    have hcop_neg : IsCoprime (-p) (-q) := by
      obtain ⟨r, s, hrs⟩ := hcop; exact ⟨-r, -s, by linear_combination hrs⟩
    obtain ⟨_, s₀, _, _, _, hs₀, _, _⟩ :=
      nonneg_eq_pow_of_mul_eq_pow two_ne_zero (by omega) (by omega) (abs_nonneg S) hcop_neg
        (by rw [sq_abs]; linarith)
    exact not_exists_sq_eq_of_mod_four_eq_three hmod s₀ hs₀
  have hp_pos : 0 < p := (mul_pos_iff_of_pos_right hq_pos).mp (by rwa [hpq])
  obtain ⟨X, _, hX_nn, _, hp_X2, _, _, _⟩ :=
    nonneg_eq_pow_of_mul_eq_pow two_ne_zero hp_pos.le hq_pos.le (abs_nonneg S) hcop
      (by rw [sq_abs, hpq])
  exact ⟨hp_pos, hq_pos, X, lt_of_le_of_ne hX_nn (fun h0 ↦ by rw [← h0] at hp_X2; omega), hp_X2⟩

private lemma not_mul_three_mul_pow_four_sub_sq_eq_sq {w r M : ℤ}
    (hM : M ≠ 0) (hw_pos : 0 < w) (h3w : (3 : ℤ) ∣ w) (hcop : IsCoprime w r)
    (heq : w * (3 * r ^ 4 - w ^ 2) = M ^ 2) : False := by
  obtain ⟨w₁, rfl⟩ := h3w
  have hw₁_pos : 0 < w₁ := by omega
  have h3M2 : ((3 : ℕ) : ℤ) ∣ M ^ 2 := ⟨w₁ * (3 * r ^ 4 - 9 * w₁ ^ 2), by rw [← heq]; ring⟩
  obtain ⟨M₁, hM₁⟩ := Int.Prime.dvd_pow' (by decide : Nat.Prime 3) h3M2
  simp only [Nat.cast_ofNat] at hM₁; subst hM₁
  have hw₁_prod : w₁ * (r ^ 4 - 3 * w₁ ^ 2) = |M₁| ^ 2 := by
    rw [sq_abs]
    have : 9 * M₁ ^ 2 = 9 * (w₁ * (r ^ 4 - 3 * w₁ ^ 2)) := by
      rw [show 9 * M₁ ^ 2 = (3 * M₁) ^ 2 by ring, ← heq]; ring
    linarith
  have hM₁_pos : 0 < |M₁| ^ 2 := sq_pos_of_ne_zero (abs_ne_zero.mpr fun h0 ↦ hM (by simp [h0]))
  have hquad_pos : 0 < r ^ 4 - 3 * w₁ ^ 2 :=
    (mul_pos_iff_of_pos_left hw₁_pos).mp (by rwa [hw₁_prod])
  have hcop_w₁ : IsCoprime w₁ (r ^ 4 - 3 * w₁ ^ 2) := by
    obtain ⟨a, b, hab⟩ := hcop.of_mul_left_right.pow_right (n := 4)
    exact ⟨a + 3 * b * w₁, b, by linear_combination hab⟩
  obtain ⟨Y, Z, _, _, hw₁_Y2, hZ2, _, _⟩ :=
    nonneg_eq_pow_of_mul_eq_pow two_ne_zero hw₁_pos.le hquad_pos.le (abs_nonneg M₁) hcop_w₁
      hw₁_prod
  exact pow_four_sub_three_mul_pow_four_ne_sq (x := r) (y := Y) (z := Z)
    (fun h0 ↦ by rw [h0] at hw₁_Y2; omega) (by rw [← hZ2, hw₁_Y2]; ring)

private lemma not_pow_four_add_pow_four_eq_pow_three_of_odd_even {A B C : ℤ}
    (hcop : IsCoprime A B) (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hA_odd : Odd A) (hB_even : Even B) :
    A ^ 4 + B ^ 4 ≠ C ^ 3 := by
  intro h
  have hC_odd : Odd C := by
    rw [← Int.not_even_iff_odd]; intro hC_ev
    rcases hA_odd.pow (n := 4) with ⟨ra, hra⟩
    rcases hB_even.pow_of_ne_zero (by decide : 4 ≠ 0) with ⟨rb, hrb⟩
    rcases hC_ev.pow_of_ne_zero (by decide : 3 ≠ 0) with ⟨rc, hrc⟩; omega
  have hcop_2A2 : IsCoprime (2 * A ^ 2) (C ^ 3) := by
    refine IsCoprime.mul_left ((Int.isCoprime_two_left.mpr hC_odd).pow_right) ?_
    obtain ⟨r, s, hrs⟩ := hcop.pow (m := 4) (n := 4)
    exact ⟨(r - s) * A ^ 2, s, by linear_combination hrs - s * h⟩
  obtain ⟨u, v, huv_cube, _⟩ :=
    exists_gaussianInt_pow_eq_of_odd (A ^ 2) (B ^ 2) (by decide : Odd 3)
      (by linear_combination h) hcop_2A2
  have hA2_eq : A ^ 2 = u * (u ^ 2 - 3 * v ^ 2) := by
    have hre := congrArg Zsqrtd.re huv_cube
    simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at hre
    linear_combination -hre
  have hB2_eq : B ^ 2 = v * (3 * u ^ 2 - v ^ 2) := by
    have him := congrArg Zsqrtd.im huv_cube
    simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at him
    linear_combination -him
  have hcop_uv : IsCoprime u v := by
    obtain ⟨r, s, hrs⟩ := hcop.pow (m := 2) (n := 2)
    exact ⟨r * (u ^ 2 - 3 * v ^ 2), s * (3 * u ^ 2 - v ^ 2),
      by linear_combination hrs - r * hA2_eq - s * hB2_eq⟩
  have hu_odd : Odd u := by
    rw [← Int.not_even_iff_odd]; rintro ⟨k, rfl⟩; rcases hA_odd.pow (n := 2) with ⟨ra, hra⟩
    have : 2 * ra + 1 = 2 * (k * ((k + k) ^ 2 - 3 * v ^ 2)) := by linear_combination -hra + hA2_eq
    omega
  have hv_even : (2 : ℤ) ∣ v := by
    rw [← even_iff_two_dvd]; by_contra hv_not_even; rw [Int.not_even_iff_odd] at hv_not_even
    rcases hu_odd with ⟨ru, rfl⟩; rcases hv_not_even with ⟨rv, rfl⟩; rcases hB_even with ⟨rb, rfl⟩
    have : 4 * rb ^ 2 = 4 * ((2 * rv + 1) * (3 * ru ^ 2 + 3 * ru - rv ^ 2 - rv) + rv) + 2 := by
      rw [show 4 * rb ^ 2 = (rb + rb) ^ 2 by ring, hB2_eq]; ring
    omega
  have h3v2_sub_u2_mod4 : (3 * v ^ 2 - u ^ 2) % 4 = 3 := by
    obtain ⟨kv, rfl⟩ := hv_even; rcases hu_odd with ⟨ru, rfl⟩
    have : 3 * (2 * kv) ^ 2 - (2 * ru + 1) ^ 2 = 4 * (3 * kv ^ 2 - ru ^ 2 - ru - 1) + 3 := by ring
    omega
  have h3u2_sub_v2_mod4 : (3 * u ^ 2 - v ^ 2) % 4 = 3 := by
    obtain ⟨kv, rfl⟩ := hv_even; rcases hu_odd with ⟨ru, rfl⟩
    have : 3 * (2 * ru + 1) ^ 2 - (2 * kv) ^ 2 = 4 * (3 * ru ^ 2 + 3 * ru - kv ^ 2) + 3 := by ring
    omega
  by_cases h3v : (3 : ℤ) ∣ v
  · have hnot3u : ¬ (3 : ℤ) ∣ u := fun h3u ↦
      absurd (Int.isUnit_iff.mp (hcop_uv.isUnit_of_dvd' h3u h3v)) (by decide)
    have hcop_u_quad : IsCoprime u (u ^ 2 - 3 * v ^ 2) := by
      obtain ⟨r, s, hrs⟩ :=
        (isCoprime_three_of_not_dvd hnot3u).symm.mul_right (hcop_uv.pow_right (n := 2))
      exact ⟨r + s * u, -s, by linear_combination hrs⟩
    obtain ⟨_, hquad_pos, X, _, hu_X2⟩ :=
      pos_and_eq_sq_of_mul_eq_sq_of_neg_mod_four_eq_three hA0 hA2_eq.symm hcop_u_quad
        (by rwa [show -(u ^ 2 - 3 * v ^ 2) = 3 * v ^ 2 - u ^ 2 by ring])
    have hv_pos : 0 < v :=
      (mul_pos_iff_of_pos_right (show 0 < 3 * u ^ 2 - v ^ 2 by nlinarith [sq_nonneg v])).mp
        (by rw [← hB2_eq]; exact sq_pos_of_ne_zero hB0)
    have hcop_vX : IsCoprime v X := by
      rw [hu_X2] at hcop_uv; obtain ⟨a, b, hab⟩ := hcop_uv.symm
      exact ⟨a, b * X, by linear_combination hab⟩
    exact not_mul_three_mul_pow_four_sub_sq_eq_sq hB0 hv_pos h3v hcop_vX
      (by rw [hB2_eq, hu_X2]; ring)
  · have hcop_neg_v : IsCoprime (-v) (v ^ 2 - 3 * u ^ 2) := by
      obtain ⟨r, s, hrs⟩ :=
        (isCoprime_three_of_not_dvd h3v).symm.mul_right (hcop_uv.symm.pow_right (n := 2))
      exact ⟨-(r + s * v), -s, by linear_combination hrs⟩
    obtain ⟨_, hv2_pos, r, _, hv_r2⟩ :=
      pos_and_eq_sq_of_mul_eq_sq_of_neg_mod_four_eq_three hB0 (by linear_combination -hB2_eq)
        hcop_neg_v (by rwa [show -(v ^ 2 - 3 * u ^ 2) = 3 * u ^ 2 - v ^ 2 by ring])
    have h3v_pos : 0 < 3 * v ^ 2 - u ^ 2 := by nlinarith [sq_nonneg u]
    have hu_neg_pos : 0 < -u :=
      (mul_pos_iff_of_pos_right h3v_pos).mp (by
        rw [show (-u) * (3 * v ^ 2 - u ^ 2) = A ^ 2 by linear_combination -hA2_eq]
        exact sq_pos_of_ne_zero hA0)
    have h3u_neg : (3 : ℤ) ∣ -u := by
      rw [dvd_neg]; by_contra hnot3u
      have hcop_neg_u : IsCoprime (-u) (3 * v ^ 2 - u ^ 2) := by
        obtain ⟨r₀, s₀, hrs₀⟩ :=
          (isCoprime_three_of_not_dvd hnot3u).symm.mul_right (hcop_uv.pow_right (n := 2))
        exact ⟨-(r₀ + s₀ * u), s₀, by linear_combination hrs₀⟩
      obtain ⟨_, s₀, _, _, _, hs₀, _, _⟩ :=
        nonneg_eq_pow_of_mul_eq_pow two_ne_zero hu_neg_pos.le h3v_pos.le (abs_nonneg A) hcop_neg_u
          (by rw [sq_abs]; linear_combination -hA2_eq)
      exact not_exists_sq_eq_of_mod_four_eq_three h3v2_sub_u2_mod4 s₀ hs₀
    have hv_eq : v = -(r ^ 2) := by linarith
    have hcop_u_r : IsCoprime (-u) r := by
      rw [hv_eq] at hcop_uv; obtain ⟨a, b, hab⟩ := hcop_uv
      exact ⟨-a, -b * r, by linear_combination hab⟩
    exact not_mul_three_mul_pow_four_sub_sq_eq_sq hA0 hu_neg_pos h3u_neg hcop_u_r
      (by rw [← show v ^ 2 = r ^ 4 by rw [hv_eq]; ring]; linear_combination -hA2_eq)

/-- **Lucas's theorem on $A^4 + B^4 = C^3$ (1878)**: for coprime integers $A, B \in \mathbb{Z}$,
$A^4 + B^4 = C^3$ holds if and only if either $A = 0$, $B = \pm 1$, and $C = 1$, or $B = 0$,
$A = \pm 1$, and $C = 1$. -/
theorem pow_four_add_pow_four_eq_pow_three_iff {A B C : ℤ} (hcop : IsCoprime A B) :
    A ^ 4 + B ^ 4 = C ^ 3 ↔
      A = 0 ∧ (B = 1 ∨ B = -1) ∧ C = 1 ∨ B = 0 ∧ (A = 1 ∨ A = -1) ∧ C = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases eq_or_ne A 0 with rfl | hA0
    · rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop) with rfl | rfl <;>
        exact Or.inl ⟨rfl, by simp, (by decide : Odd 3).strictMono_pow.injective
          (by simpa using h.symm)⟩
    · rcases eq_or_ne B 0 with rfl | hB0
      · rcases Int.isUnit_iff.mp (isCoprime_zero_right.mp hcop) with rfl | rfl <;>
          exact Or.inr ⟨rfl, by simp, (by decide : Odd 3).strictMono_pow.injective
            (by simpa using h.symm)⟩
      · exfalso; rcases Int.even_or_odd A with hA_ev | hA_odd
        · rcases Int.even_or_odd B with hB_ev | hB_odd
          · rcases hA_ev with ⟨ka, rfl⟩; rcases hB_ev with ⟨kb, rfl⟩
            have h2a : (2 : ℤ) ∣ ka + ka := ⟨ka, by ring⟩
            have h2b : (2 : ℤ) ∣ kb + kb := ⟨kb, by ring⟩
            exact absurd (Int.isUnit_iff.mp (hcop.isUnit_of_dvd' h2a h2b)) (by decide)
          · exact not_pow_four_add_pow_four_eq_pow_three_of_odd_even hcop.symm hB0 hA0
              hB_odd hA_ev (by rw [add_comm, h])
        · rcases Int.even_or_odd B with hB_ev | hB_odd
          · exact not_pow_four_add_pow_four_eq_pow_three_of_odd_even hcop hA0 hB0 hA_odd hB_ev h
          · obtain ⟨ka, hka⟩ : (8 : ℤ) ∣ A ^ 4 - 1 := by
              rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring]
              exact (Int.eight_dvd_sq_sub_one_of_odd hA_odd).mul_right _
            obtain ⟨kb, hkb⟩ : (8 : ℤ) ∣ B ^ 4 - 1 := by
              rw [show B ^ 4 - 1 = (B ^ 2 - 1) * (B ^ 2 + 1) by ring]
              exact (Int.eight_dvd_sq_sub_one_of_odd hB_odd).mul_right _
            have hmod8 : ((C : ZMod 8) ^ 3 - 2) = 0 := by
              have hcast : (((C ^ 3 - 2 : ℤ) : ZMod 8)) = (((8 * (ka + kb) : ℤ) : ZMod 8)) :=
                congrArg Int.cast (by linarith : C ^ 3 - 2 = 8 * (ka + kb))
              push_cast at hcast; simpa [show (8 : ZMod 8) = 0 from rfl] using hcast
            generalize (C : ZMod 8) = cm at hmod8; revert cm; decide
  · rintro (⟨rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl, rfl⟩) <;> norm_num

/-! ### Fermat's descent on $a^2 + b^4 = c^4$ and $a^2 + b^4 = c^n$ ($4 \mid n$) -/

private lemma exists_sq_of_odd_even_two_mul_eq_sq {o e B : ℤ}
    (ho_pos : 0 < o) (he_pos : 0 < e) (ho_odd : o % 2 = 1) (he_ev : e % 2 = 0)
    (hB_ev : B % 2 = 0) (hoe_cop : IsCoprime o e) (hprod : 2 * o * e = B ^ 2) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x % 2 = 1 ∧ IsCoprime x (2 * y) ∧ o = x ^ 2 ∧ e = 2 * y ^ 2 := by
  obtain ⟨e₀, he₀⟩ := Int.dvd_of_emod_eq_zero he_ev
  obtain ⟨B₀, hB₀⟩ := Int.dvd_of_emod_eq_zero hB_ev
  have he₀_pos : 0 < e₀ := by omega
  have hprod_B₀ : o * e₀ = |B₀| ^ 2 := by
    rw [sq_abs]
    have : 4 * B₀ ^ 2 = 4 * (o * e₀) := by
      rw [show 4 * B₀ ^ 2 = B ^ 2 by rw [hB₀]; ring, ← hprod, he₀]; ring
    linarith
  obtain ⟨x, y, hx_nn, hy_nn, ho_x2, he₀_y2, _, hxy_cop⟩ :=
    nonneg_eq_pow_of_mul_eq_pow two_ne_zero ho_pos.le he₀_pos.le (abs_nonneg B₀)
      ((he₀ ▸ hoe_cop).of_mul_right_right) hprod_B₀
  have hx_odd : x % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one x with hx0 | hx1
    · rw [ho_x2, sq, Int.mul_emod, hx0] at ho_odd; exact absurd ho_odd (by decide)
    · exact hx1
  exact ⟨x, y, lt_of_le_of_ne hx_nn (fun h0 ↦ by rw [← h0] at ho_x2; omega),
    lt_of_le_of_ne hy_nn (fun h0 ↦ by rw [← h0] at he₀_y2; omega), hx_odd,
    IsCoprime.mul_right (Int.isCoprime_two_right.mpr (Int.odd_iff.mpr hx_odd)) hxy_cop,
    ho_x2, by rw [he₀, he₀_y2]⟩

private lemma descend_pow_four_add_four_mul_pow_four_eq_sq {x y C : ℤ}
    (hy_pos : 0 < y) (hC_pos : 0 < C) (hx_odd : x % 2 = 1)
    (hcop : IsCoprime x (2 * y)) (hxyC : (x ^ 2) ^ 2 + (2 * y ^ 2) ^ 2 = C ^ 2) :
    ∃ v u : ℤ, 0 < v ∧ 0 < u ∧ u < C ∧ x ^ 2 + v ^ 4 = u ^ 4 := by
  have hpt : PythagoreanTriple (x ^ 2) (2 * y ^ 2) C := by
    unfold PythagoreanTriple; linear_combination hxyC
  have hcop2 : Int.gcd (x ^ 2) (2 * y ^ 2) = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    simpa [mul_assoc, sq] using
      (hcop.pow_left (m := 2)).mul_right (hcop.of_mul_right_right.pow_left (m := 2))
  have hx2_odd : x ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hx_odd]; decide
  obtain ⟨p, q, hx2_pq, hy2_pq, hC_pq, hpq_cop, _, hp_nn⟩ :=
    hpt.coprime_classification' hcop2 hx2_odd hC_pos
  have hpq_eq : p * q = y ^ 2 := by linarith
  have hy2_pos : 0 < y ^ 2 := sq_pos_of_pos hy_pos
  have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (fun h0 ↦ by rw [← h0, zero_mul] at hpq_eq; omega)
  have hq_pos : 0 < q := (mul_pos_iff_of_pos_left hp_pos).mp (by rwa [hpq_eq])
  obtain ⟨u, v, hu_nn, hv_nn, hp_u2, hq_v2, _, _⟩ :=
    nonneg_eq_pow_of_mul_eq_pow two_ne_zero hp_pos.le hq_pos.le hy_pos.le
      (Int.isCoprime_iff_gcd_eq_one.mpr hpq_cop) hpq_eq
  have hu_pos : 0 < u := lt_of_le_of_ne hu_nn (fun h0 ↦ by rw [← h0] at hp_u2; omega)
  have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (fun h0 ↦ by rw [← h0] at hq_v2; omega)
  refine ⟨v, u, hv_pos, hu_pos, ?_, by rw [hx2_pq, ← show q ^ 2 = v ^ 4 by rw [hq_v2]; ring,
    show p ^ 2 = u ^ 4 by rw [hp_u2]; ring]; ring⟩
  have hu_le_p : u ≤ p := by rw [hp_u2]; nlinarith [sq_nonneg (u - 1)]
  have hp_le_p2 : p ≤ p ^ 2 := by nlinarith [sq_nonneg (p - 1)]
  linarith [sq_pos_of_pos hq_pos]

private lemma sq_add_pow_four_ne_pow_four_of_ne_zero {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 2 + b ^ 4 ≠ c ^ 4 := by
  suffices ∀ N : ℕ, ∀ a b c : ℤ, c.natAbs = N → a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ 2 + b ^ 4 ≠ c ^ 4 from
    this c.natAbs a b c rfl ha hb hc
  intro N; induction N using Nat.strongRecOn with | ind N ih =>
    intro a b c hcN ha0 hb0 hc0 heq
    set A := |a|; set B := |b|; set C := |c|
    have hA_pos : 0 < A := abs_pos.mpr ha0
    have hB_pos : 0 < B := abs_pos.mpr hb0
    have hC_pos : 0 < C := abs_pos.mpr hc0
    have hCN : C.natAbs = N := by rw [Int.natAbs_abs, hcN]
    have hABC : A ^ 2 + B ^ 4 = C ^ 4 := by
      rw [sq_abs a,
        show B ^ 4 = b ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs],
        show C ^ 4 = c ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs], heq]
    have hcop_BC : Int.gcd B C = 1 := by
      by_contra hne1
      obtain ⟨p, hp, hpB, hpC⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne1
      obtain ⟨B₁, hB₁⟩ := Int.natCast_dvd.mpr hpB; obtain ⟨C₁, hC₁⟩ := Int.natCast_dvd.mpr hpC
      obtain ⟨A₁, hA₁⟩ : (p : ℤ) ^ 2 ∣ A := by
        rw [← Int.pow_dvd_pow_iff two_ne_zero, show A ^ 2 = C ^ 4 - B ^ 4 by linarith, hB₁, hC₁]
        exact ⟨C₁ ^ 4 - B₁ ^ 4, by ring⟩
      have heq₁ : A₁ ^ 2 + B₁ ^ 4 = C₁ ^ 4 :=
        mul_left_cancel₀ (pow_ne_zero 4 (Int.natCast_ne_zero.mpr hp.ne_zero))
          (by rw [hA₁, hB₁, hC₁] at hABC; linear_combination hABC)
      have hA₁_ne : A₁ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hA₁; omega
      have hB₁_ne : B₁ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hB₁; omega
      have hC₁_ne : C₁ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hC₁; omega
      exact ih C₁.natAbs (by rw [← hCN, hC₁, Int.natAbs_mul, Int.natAbs_natCast]; exact
        lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hC₁_ne) hp.one_lt)
        A₁ B₁ C₁ rfl hA₁_ne hB₁_ne hC₁_ne heq₁
    have hcop_AB2 : Int.gcd A (B ^ 2) = 1 := by
      by_contra hne1; obtain ⟨p, hp, hpA, hpB2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne1
      have hpB : (p : ℤ) ∣ B := Int.Prime.dvd_pow' hp (Int.natCast_dvd.mpr hpB2)
      have hpC : (p : ℤ) ∣ C := Int.Prime.dvd_pow' hp (hABC ▸ dvd_add
        (_root_.dvd_pow (Int.natCast_dvd.mpr hpA) two_ne_zero) (_root_.dvd_pow hpB (by decide)))
      exact hp.ne_one (Nat.dvd_one.mp
        (hcop_BC ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hpB) (Int.natCast_dvd.mp hpC)))
    have hpt : PythagoreanTriple A (B ^ 2) (C ^ 2) := by
      unfold PythagoreanTriple; linear_combination hABC
    rcases Int.emod_two_eq_zero_or_one B with hB_ev | hB_odd
    · have hA_odd : A % 2 = 1 := by
        rcases hpt.even_odd_of_coprime hcop_AB2 with ⟨_, hB2_odd⟩ | ⟨hAo, _⟩
        · rw [sq, Int.mul_emod, hB_ev] at hB2_odd; exact absurd hB2_odd (by decide)
        · exact hAo
      obtain ⟨m, k, _, hB2_mk, hC2_mk, hmk_cop, hmk_par, hm_nn⟩ :=
        hpt.coprime_classification' hcop_AB2 hA_odd (sq_pos_of_pos hC_pos)
      have hB2_pos : 0 < B ^ 2 := sq_pos_of_pos hB_pos
      have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (fun h0 ↦ by
        rw [← h0, mul_zero, zero_mul] at hB2_mk; omega)
      have hk_pos : 0 < k := (mul_pos_iff_of_pos_left (by omega : 0 < 2 * m)).mp (by rwa [← hB2_mk])
      have hex_xy : ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ x % 2 = 1 ∧
          IsCoprime x (2 * y) ∧ (x ^ 2) ^ 2 + (2 * y ^ 2) ^ 2 = C ^ 2 := by
        rcases hmk_par with ⟨hm_ev, hk_odd⟩ | ⟨hm_odd, hk_ev⟩
        · obtain ⟨x, y, hx, hy, hxo, hcop_xy, hkx, hmy⟩ :=
            exists_sq_of_odd_even_two_mul_eq_sq hk_pos hm_pos hk_odd hm_ev hB_ev
              (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hmk_cop))
              (by linear_combination -hB2_mk)
          exact ⟨x, y, hx, hy, hxo, hcop_xy, by rw [← hkx, ← hmy]; linarith⟩
        · obtain ⟨x, y, hx, hy, hxo, hcop_xy, hmx, hky⟩ :=
            exists_sq_of_odd_even_two_mul_eq_sq hm_pos hk_pos hm_odd hk_ev hB_ev
              (Int.isCoprime_iff_gcd_eq_one.mpr hmk_cop) hB2_mk.symm
          exact ⟨x, y, hx, hy, hxo, hcop_xy, by rw [← hmx, ← hky]; linarith⟩
      obtain ⟨x, y, hx_pos, hy_pos, hx_odd, hcop_x2y, hxyC⟩ := hex_xy
      obtain ⟨v, u, hv_pos, hu_pos, hu_lt_C, hxvu⟩ :=
        descend_pow_four_add_four_mul_pow_four_eq_sq hy_pos hC_pos hx_odd hcop_x2y hxyC
      exact ih u.natAbs (hCN ▸ Int.natAbs_lt_natAbs_of_nonneg_of_lt hu_pos.le hu_lt_C)
        x v u rfl hx_pos.ne' hv_pos.ne' hu_pos.ne' hxvu
    · have hB2_odd : B ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hB_odd]; decide
      obtain ⟨m, k, hB2_mk, hA_mk, hC2_mk, _, _, hm_nn⟩ :=
        hpt.symm.coprime_classification' (by rw [Int.gcd_comm]; exact hcop_AB2)
          hB2_odd (sq_pos_of_pos hC_pos)
      have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (fun h0 ↦ by
        rw [← h0, mul_zero, zero_mul] at hA_mk; omega)
      have hk_ne : k ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hA_mk; omega
      have hdesc : (B * C) ^ 2 + k ^ 4 = m ^ 4 := by
        rw [show (B * C) ^ 2 = B ^ 2 * C ^ 2 by ring, hB2_mk, hC2_mk]; ring
      have hm_lt_C : m < C := by
        have hm2_lt_C2 : m ^ 2 < C ^ 2 := by linarith [sq_pos_of_ne_zero hk_ne]
        nlinarith
      exact ih m.natAbs (hCN ▸ Int.natAbs_lt_natAbs_of_nonneg_of_lt hm_pos.le hm_lt_C)
        (B * C) k m rfl (mul_ne_zero hB_pos.ne' hC_pos.ne') hk_ne hm_pos.ne' hdesc

/-- **Fermat's theorem on $a^2 + b^4 \neq c^4$**: for all nonzero integers $a, b \in \mathbb{Z}$
and every integer $c \in \mathbb{Z}$, one has $a^2 + b^4 \neq c^4$. -/
theorem sq_add_pow_four_ne_pow_four {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ^ 2 + b ^ 4 ≠ c ^ 4 := by
  rcases eq_or_ne c 0 with rfl | hc
  · intro h; nlinarith [sq_pos_of_ne_zero ha, sq_pos_of_ne_zero hb]
  · exact sq_add_pow_four_ne_pow_four_of_ne_zero ha hb hc

/-- **Impossibility of $a^2 + b^4 = c^n$ when $4 \mid n$**: for every nonzero multiple $n$ of $4$
and all integers $a, b, c \in \mathbb{Z}$ with $a \neq 0$ and $b \neq 0$, one has
$a^2 + b^4 \neq c^n$. -/
theorem sq_add_pow_four_ne_pow_of_four_dvd {n : ℕ} (h4 : 4 ∣ n) (hn : n ≠ 0) {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    a ^ 2 + b ^ 4 ≠ c ^ n := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_pow hn]; intro h; nlinarith [sq_pos_of_ne_zero ha, sq_pos_of_ne_zero hb]
  · obtain ⟨m, rfl⟩ := h4
    rw [mul_comm 4 m, pow_mul]
    exact sq_add_pow_four_ne_pow_four_of_ne_zero ha hb (pow_ne_zero m hc)

/-! ### Sharpness and non-vacuity counterexamples -/

/-- Sharpness of $n \ge 2$ in `Int.sq_add_one_eq_pow_iff` and `Int.isLebesgueNagellPoint_one_iff`:
$(x, y) = (1, 2)$ satisfies $1^2 + 1 = 2^1$ (`Int.IsLebesgueNagellPoint 1 1 2 1`) and $x \neq 0$. -/
theorem exists_sq_add_one_eq_pow_one_ne_zero :
    ∃ x y : ℤ, x ≠ 0 ∧ x ^ 2 + 1 = y ^ 1 ∧ IsLebesgueNagellPoint 1 x y 1 :=
  ⟨1, 2, by decide, by norm_num, by rw [isLebesgueNagellPoint_iff]; norm_num⟩

/-- Sharpness of $y \neq 0$ in `Int.pow_four_sub_three_mul_pow_four_ne_sq`: $(x, z) = (1, 1)$
satisfies $1^4 - 3 \cdot 0^4 = 1^2$ with $x \neq 0$ and $z \neq 0$. -/
theorem exists_pow_four_sub_three_mul_zero_pow_four_eq_sq :
    ∃ x z : ℤ, x ≠ 0 ∧ z ≠ 0 ∧ x ^ 4 - 3 * (0 : ℤ) ^ 4 = z ^ 2 :=
  ⟨1, 1, by decide, by decide, by norm_num⟩

/-- Sharpness of `IsCoprime A B` in `Int.pow_four_add_pow_four_eq_pow_three_iff`: $(A, B, C) =
(4, 4, 8)$ satisfies $4^4 + 4^4 = 8^3$ with $A \neq 0$, $B \neq 0$, and $\neg \mathrm{IsCoprime}\;
4\; 4$. -/
theorem exists_pow_four_add_pow_four_eq_pow_three_not_isCoprime :
    ∃ A B C : ℤ, A ≠ 0 ∧ B ≠ 0 ∧ ¬ IsCoprime A B ∧ A ^ 4 + B ^ 4 = C ^ 3 :=
  ⟨4, 4, 8, by decide, by decide,
    fun ⟨r, s, hrs⟩ ↦ (by decide : ¬ ((2 : ℤ) ∣ 1)) ⟨2 * r + 2 * s, by linear_combination -hrs⟩,
    by norm_num⟩

/-- Sharpness of the exponent $4$ in `Int.sq_add_pow_four_ne_pow_four` at $n = 2$: $(a, b, c) =
(3, 2, 5)$ satisfies $\gcd(3, 2) = 1$, $a \neq 0$, $b \neq 0$, and $3^2 + 2^4 = 5^2$. -/
theorem exists_sq_add_pow_four_eq_sq :
    ∃ a b c : ℤ, IsCoprime a b ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 + b ^ 4 = c ^ 2 :=
  ⟨3, 2, 5, ⟨1, -1, by norm_num⟩, by decide, by decide, by norm_num⟩

/-- Sharpness of the exponent $4$ in `Int.sq_add_pow_four_ne_pow_four` at $n = 3$: $(a, b, c) =
(46, 3, 13)$ satisfies $\gcd(46, 3) = 1$, $a \neq 0$, $b \neq 0$, and $46^2 + 3^4 = 13^3$. -/
theorem exists_sq_add_pow_four_eq_pow_three :
    ∃ a b c : ℤ, IsCoprime a b ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 + b ^ 4 = c ^ 3 :=
  ⟨46, 3, 13, ⟨1, -15, by norm_num⟩, by decide, by decide, by norm_num⟩

end Int
