module

public import PaperLib.NumberTheory.ModularForms.MoonshineGroup.EllipticOrbits

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors

/-!
# Classification of Low-Genus Prime-Level Moonshine Groups

Complete, (under standard Lean axioms) classification of all prime levels $p$ for which the
moonshine
group
$\Gamma_0(p)^+$ has genus $g(\Gamma_0(p)^+) \le 3$, matching the lists of Ogg ($g = 0$) and
Galbraith ($g = 1, 2, 3$).

## Main declarations

- `ModularForm.moonshineGenusZeroPrimes`, `ModularForm.moonshineGenusOnePrimes`,
  `ModularForm.moonshineGenusTwoPrimes`, `ModularForm.moonshineGenusThreePrimes`:
  exact finite sets of prime levels $p$ with $g(\Gamma_0(p)^+) = 0, 1, 2, 3$.
- `ModularForm.four_le_moonshineGenus_of_prime_gt`: $4 \le g(\Gamma_0(p)^+)$ for prime $p > 239$.
- `ModularForm.moonshineGenus_eq_zero_iff_of_prime`,
  `ModularForm.moonshineGenus_eq_one_iff_of_prime`,
  `ModularForm.moonshineGenus_eq_two_iff_of_prime`,
  `ModularForm.moonshineGenus_eq_three_iff_of_prime`,
  `ModularForm.moonshineGenus_le_three_iff_of_prime`:
  exact prime-level classifications for $g \le 3$.

## References

* Jennifer S. Balakrishnan, Netan Dogra, Jan Steffen Müller, Jan Tuitman, Jan Vonk, *Quadratic
  Chabauty for modular curves: Algorithms and examples*, arXiv:2101.01862 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace ModularForm

/-! ### Prime-level reduction of the Hurwitz class number and genus formula -/

section PrimeReduction

private def primeReducedTerm (p a u : ℕ) : ℕ :=
  if (p + u * u) % a = 0 then
    let c := (p + u * u) / a
    if a ≤ c then if 0 < u ∧ 2 * u < a ∧ a < c then 2 else 1 else 0
  else 0

private def sumRangeNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRangeNat f n + f (n + 1)

private lemma sumRangeNat_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRangeNat f n = ∑ k ∈ Finset.Icc 1 n, f k := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ n ih =>
    rw [sumRangeNat, ih, show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp),
      add_comm]

private def primeH4 (p : ℕ) : ℕ :=
  sumRangeNat (fun a ↦ primeReducedTerm p a 0 + sumRangeNat (primeReducedTerm p a) (a / 2))
    (4 * p / 3).sqrt

private lemma primeH4_eq_sum (p : ℕ) :
    primeH4 p =
      ∑ a ∈ Finset.Icc 1 (4 * p / 3).sqrt, ∑ u ∈ Finset.Icc 0 (a / 2), primeReducedTerm p a u := by
  rw [primeH4, sumRangeNat_eq]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sumRangeNat_eq, show Finset.Icc 0 (a / 2) = insert 0 (Finset.Icc 1 (a / 2)) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]

private lemma not_dvd_prime_of_lt {q p : ℕ} (hp : p.Prime) (hq1 : 1 < q) (hqp : q < p) :
    ¬ q ∣ p := fun h ↦ by rcases hp.eq_one_or_self_of_dvd q h with rfl | rfl <;> omega

private lemma fastHurwitzClassNumber_four_mul_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    fastHurwitzClassNumber (4 * p) = (primeH4 p : ℚ) := by
  rw [fastHurwitzClassNumber_def, ite_eq_right (by omega), primeH4_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hfr (b : ℕ) : fastReducedTerm (4 * p) a b =
      if (4 * p + b * b) % (4 * a) = 0 then
        let c := (4 * p + b * b) / (4 * a)
        if a ≤ c then if b = 0 ∧ a = c then 1 / 2 else if b = a ∧ a = c then 1 / 3
          else if 0 < b ∧ b < a ∧ a < c then 2 else 1 else 0
      else 0 := rfl
  have hsub : (Finset.Icc 0 (a / 2)).image (2 * ·) ⊆ Finset.Icc 0 a := fun b hb ↦ by
    rcases Finset.mem_image.mp hb with ⟨u, hu, rfl⟩; rw [Finset.mem_Icc] at hu ⊢; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega), Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hfr, primeReducedTerm]; dsimp only
    rw [show 4 * p + 2 * u * (2 * u) = 4 * (p + u * u) by ring,
      Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ (by omega : 0 < 4)]
    by_cases hmod : (p + u * u) % a = 0
    · simp only [hmod, mul_zero, ↓reduceIte]; set c := (p + u * u) / a
      have hac_mul : a * c = p + u * u := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      by_cases hac : a ≤ c
      · simp only [hac, ↓reduceIte]
        have h0 : ¬ (2 * u = 0 ∧ a = c) := fun ⟨hu0, hac_eq⟩ ↦ by
          have haa : a * a = p := by rw [← hac_eq, show u = 0 by omega] at hac_mul; omega
          rcases hp.eq_one_or_self_of_dvd a ⟨a, haa.symm⟩ with rfl | rfl <;> nlinarith
        have h3 : ¬ (2 * u = a ∧ a = c) := fun ⟨hua, hac_eq⟩ ↦
          not_dvd_prime_of_lt hp (by omega) (by omega)
            ((show Nat.Coprime 3 4 by decide).dvd_of_dvd_mul_left ⟨a * a, by nlinarith⟩)
        simp only [h0, h3, ↓reduceIte]
        by_cases hs : 0 < u ∧ 2 * u < a ∧ a < c
        · simp [hs, show 0 < 2 * u by omega]
        · simp [hs]
      · simp [hac]
    · simp [hmod, show 4 * ((p + u * u) % a) ≠ 0 by omega]
  · intro b hb hnot
    have hb1 : b = 2 * (b / 2) + 1 := by
      by_contra hne; exact hnot (Finset.mem_image.mpr ⟨b / 2,
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, by have := (Finset.mem_Icc.mp hb).2; omega⟩, by omega⟩)
    rw [hfr]
    have hmod : (4 * p + b * b) % (4 * a) ≠ 0 := fun h0 ↦ by
      have h4mod := Nat.mod_eq_zero_of_dvd (dvd_trans ⟨a, rfl⟩ (Nat.dvd_of_mod_eq_zero h0))
      have hsq : (2 * (b / 2) + 1) * (2 * (b / 2) + 1) =
          4 * ((b / 2) * (b / 2) + b / 2) + 1 := by ring
      rw [hb1, hsq] at h4mod; omega
    simp [hmod]

private lemma moonshineGenusRat_of_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    moonshineGenusRat p =
      ((p : ℚ) + 13 - 6 * (((if p % 4 = 1 then 1 else 0) + primeH4 p : ℕ) : ℚ) -
        8 * ((if p % 3 = 1 then 1 else 0 : ℕ) : ℚ)) / 24 := by
  have h2 : ¬ 2 ∣ p := not_dvd_prime_of_lt hp (by omega) (by omega)
  have h3 : ¬ 3 ∣ p := not_dvd_prime_of_lt hp (by omega) (by omega)
  have hpf : p.primeFactors = {p} := hp.primeFactors
  have hdiv : p.divisors.erase 1 = {p} := by
    rw [hp.divisors, Finset.erase_insert (by simp [hp.ne_one.symm])]
  have hg2 : gamma0Elliptic2Count p = if p % 4 = 1 then 2 else 0 := by
    change (if 4 ∣ p then 0 else
      ∏ q ∈ p.primeFactors, if q = 2 then 1 else if q % 4 = 1 then 2 else 0) = _
    rw [ite_eq_right (fun h ↦ h2 (dvd_trans (by decide : 2 ∣ 4) h)), hpf,
      Finset.prod_singleton, ite_eq_right (by omega)]
  have hg3 : gamma0Elliptic3Count p = if p % 3 = 1 then 2 else 0 := by
    change (if 9 ∣ p then 0 else
      ∏ q ∈ p.primeFactors, if q = 3 then 1 else if q % 3 = 1 then 2 else 0) = _
    rw [ite_eq_right (fun h ↦ h3 (dvd_trans (by decide : 3 ∣ 9) h)), hpf,
      Finset.prod_singleton, ite_eq_right (by omega)]
  have hsp : atkinLehnerSplittingFactor p p = 1 := by
    change ∏ q ∈ (p / p).primeFactors.erase 2, (1 + (jacobiSym (-(p : ℤ)) q : ℚ)) / 2 = 1
    rw [Nat.div_self hp.pos]; simp
  have hal : atkinLehnerElliptic2Contrib p p = (primeH4 p : ℚ) := by
    change atkinLehnerSplittingFactor p p *
      (if 2 ∣ p / p then (fastHurwitzClassNumber (4 * p) + 2 * fastHurwitzClassNumber p) /
        (2 ^ p.primeFactors.card : ℚ)
      else (if p = 3 then fastHurwitzClassNumber 12 - fastHurwitzClassNumber 3
        else fastHurwitzClassNumber (4 * p)) / (2 ^ (p.primeFactors.card - 1) : ℚ)) = _
    rw [hsp, Nat.div_self hp.pos, hpf, Finset.card_singleton,
      fastHurwitzClassNumber_four_mul_prime hp hp5]; simp [show p ≠ 3 by omega]
  have he2rat : moonshineElliptic2Rat p =
      (((if p % 4 = 1 then 1 else 0) + primeH4 p : ℕ) : ℚ) := by
    change (if 2 ∣ p then 0 else (gamma0Elliptic2Count p : ℚ) / (2 ^ p.primeFactors.card : ℚ)) +
      ∑ e ∈ p.divisors.erase 1, atkinLehnerElliptic2Contrib p e = _
    rw [ite_eq_right h2, hg2, hpf, Finset.card_singleton, hdiv, Finset.sum_singleton, hal]
    split_ifs <;> push_cast <;> ring
  have he2 : moonshineElliptic2Count p = (if p % 4 = 1 then 1 else 0) + primeH4 p := by
    change (moonshineElliptic2Rat p).num.toNat = _; rw [he2rat, Rat.num_natCast]; rfl
  have he3 : moonshineElliptic3Count p = if p % 3 = 1 then 1 else 0 := by
    change (if 3 ∣ p then 0 else gamma0Elliptic3Count p / 2 ^ p.primeFactors.card) = _
    rw [ite_eq_right h3, hg3, hpf, Finset.card_singleton]; split_ifs <;> norm_num
  have he4 : moonshineElliptic4Count p = 0 := by
    change (if 2 ∣ p then gamma0Elliptic2Count p / 2 ^ (p.primeFactors.card - 1) else 0) = 0
    exact ite_eq_right h2
  have he6 : moonshineElliptic6Count p = 0 := by
    change (if 3 ∣ p then gamma0Elliptic3Count p / 2 ^ (p.primeFactors.card - 1) else 0) = 0
    exact ite_eq_right h3
  change (1 + (1 / 6 : ℚ) * (∏ q ∈ p.primeFactors, (((q : ℚ) + 1) / 2)) -
    ((moonshineElliptic2Count p : ℚ) / 2 + 2 * (moonshineElliptic3Count p : ℚ) / 3 +
      3 * (moonshineElliptic4Count p : ℚ) / 4 + 5 * (moonshineElliptic6Count p : ℚ) / 6)) / 2 = _
  rw [hpf, Finset.prod_singleton, he2, he3, he4, he6]; push_cast; ring

private lemma moonshineGenus_eq_num (N : ℕ) :
    moonshineGenus N = (moonshineGenusRat N).num.toNat := rfl

private lemma moonshineGenus_eq_of_prime_eq {p g : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (heq : 24 * g + 6 * ((if p % 4 = 1 then 1 else 0) + primeH4 p) +
      8 * (if p % 3 = 1 then 1 else 0) = p + 13) : moonshineGenus p = g := by
  have hrat : moonshineGenusRat p = (g : ℚ) := by
    rw [moonshineGenusRat_of_prime hp hp5]
    have hQ : (24 * (g : ℚ) + 6 * (((if p % 4 = 1 then 1 else 0) + primeH4 p : ℕ) : ℚ) +
        8 * ((if p % 3 = 1 then 1 else 0 : ℕ) : ℚ)) = (p : ℚ) + 13 := by exact_mod_cast heq
    linarith
  rw [moonshineGenus_eq_num, hrat]; simp

private lemma four_le_moonshineGenus_of_prime_lt {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hlt : 6 * ((if p % 4 = 1 then 1 else 0) + primeH4 p) +
      8 * (if p % 3 = 1 then 1 else 0) + 59 < p) : 4 ≤ moonshineGenus p := by
  rw [moonshineGenus_eq_num]; set q := moonshineGenusRat p
  have hq : (3 : ℚ) < q := by
    rw [show q = _ from moonshineGenusRat_of_prime hp hp5]
    have hQ : (6 * (((if p % 4 = 1 then 1 else 0) + primeH4 p : ℕ) : ℚ) +
        8 * ((if p % 3 = 1 then 1 else 0 : ℕ) : ℚ) + 59) < (p : ℚ) := by exact_mod_cast hlt
    linarith
  have hden0 : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  have hmul : (3 : ℚ) * (q.den : ℚ) < (q.num : ℚ) := by
    simpa [Rat.mul_den_eq_num] using mul_lt_mul_of_pos_right hq hden0
  have hden1 : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.pos
  have hnumZ : (3 : ℤ) < q.num := by exact_mod_cast (by linarith : (3 : ℚ) < (q.num : ℚ))
  omega

end PrimeReduction

/-! ### Quadratic-root bound on `primeH4` and divisor-sum estimate -/
section AnalyticBound
private def sqRootsNeg (p a : ℕ) [NeZero a] : Finset (ZMod a) :=
  Finset.univ.filter fun x ↦ x ^ 2 + (p : ZMod a) = 0

private lemma sum_primeReducedTerm_le_card_sqRootsNeg {p a : ℕ} [NeZero a] (ha : 1 ≤ a) :
    ∑ u ∈ Finset.Icc 0 (a / 2), primeReducedTerm p a u ≤ (sqRootsNeg p a).card := by
  let g : ZMod a → ℕ := fun x ↦ min x.val (a - x.val)
  have hmaps : ∀ x ∈ sqRootsNeg p a, g x ∈ Finset.Icc 0 (a / 2) := fun x _ ↦
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, by dsimp only [g]; omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]; refine Finset.sum_le_sum fun u hu ↦ ?_
  have hu_le : u ≤ a / 2 := (Finset.mem_Icc.mp hu).2; have hu_lt : u < a := by omega
  rw [primeReducedTerm]; dsimp only
  by_cases hmod : (p + u * u) % a = 0
  · simp only [hmod, ↓reduceIte]
    have hroot : (u : ZMod a) ^ 2 + (p : ZMod a) = 0 := by
      have hdvd : a ∣ u * u + p := by simpa [add_comm] using Nat.dvd_of_mod_eq_zero hmod
      simpa [sq] using (ZMod.natCast_eq_zero_iff (u * u + p) a).mpr hdvd
    have hmem1 : (u : ZMod a) ∈ (sqRootsNeg p a).filter (fun x ↦ g x = u) := by
      rw [Finset.mem_filter, sqRootsNeg, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hroot⟩, by dsimp [g]; rw [ZMod.val_natCast_of_lt hu_lt]; omega⟩
    by_cases hac : a ≤ (p + u * u) / a
    · simp only [hac, ↓reduceIte]
      by_cases hs : 0 < u ∧ 2 * u < a ∧ a < (p + u * u) / a
      · simp only [hs]; have hlt2 : a - u < a := by omega
        let x₁ : ZMod a := (u : ZMod a); let x₂ : ZMod a := ((a - u : ℕ) : ZMod a)
        have hx2_eq : x₂ = -x₁ := eq_neg_of_add_eq_zero_left (by
          rw [show x₂ + x₁ = ((a - u + u : ℕ) : ZMod a) by push_cast; rfl,
            Nat.sub_add_cancel (by omega : u ≤ a), ZMod.natCast_self])
        have hmem2 : x₂ ∈ (sqRootsNeg p a).filter (fun x ↦ g x = u) := by
          rw [Finset.mem_filter, sqRootsNeg, Finset.mem_filter]
          exact ⟨⟨Finset.mem_univ _, by rw [hx2_eq, neg_sq]; exact hroot⟩,
            by dsimp [g, x₂]; rw [ZMod.val_natCast_of_lt hlt2]; omega⟩
        have hne : x₁ ≠ x₂ := fun heq ↦ by
          have hv := congrArg ZMod.val heq; dsimp [x₁, x₂] at hv
          rw [ZMod.val_natCast_of_lt hu_lt, ZMod.val_natCast_of_lt hlt2] at hv; omega
        have hsub : ({x₁, x₂} : Finset (ZMod a)) ⊆ (sqRootsNeg p a).filter (fun x ↦ g x = u) := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hmem1
          · exact Finset.mem_singleton.mp hx ▸ hmem2
        exact (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
      · simp only [hs]; exact Finset.one_le_card.mpr ⟨(u : ZMod a), hmem1⟩
    · simp [hac]
  · simp [hmod]

private lemma not_dvd_val_of_mem_sqRootsNeg {p q k : ℕ} [NeZero (q ^ k)] (hq : q.Prime)
    (hk : 1 ≤ k) (hcop : Nat.Coprime (q ^ k) p)
    (x : ZMod (q ^ k)) (hx : x ∈ sqRootsNeg p (q ^ k)) : ¬ q ∣ x.val := fun hqx ↦ by
  have hcast : ((x.val ^ 2 + p : ℕ) : ZMod (q ^ k)) = 0 := by
    simpa [ZMod.natCast_zmod_val] using (Finset.mem_filter.mp hx).2
  have hq_sum : q ∣ x.val ^ 2 + p :=
    dvd_trans (dvd_pow_self q (by omega)) ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
  have hq_p : q ∣ p := (Nat.dvd_add_right (dvd_trans hqx (dvd_pow_self _ (by decide)))).mp hq_sum
  have hq_cop : Nat.Coprime q p := hcop.coprime_dvd_left (dvd_pow_self q (by omega))
  exact hq.ne_one (Nat.dvd_one.mp (hq_cop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq_p))

private lemma zmod_eq_or_eq_add_half {k : ℕ} (hk : 3 ≤ k) (z : ZMod (2 ^ k)) (t : ℤ)
    (hcast_eq : ((z.val : ℤ) : ZMod (2 ^ k)) = (t : ZMod (2 ^ k)))
    (hdvd : ((2 ^ (k - 1) : ℕ) : ℤ) ∣ t) : z = 0 ∨ z = ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) := by
  let h : ZMod (2 ^ k) := ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k))
  have h2h : (2 : ZMod (2 ^ k)) * h = 0 := by
    dsimp [h]; have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    exact_mod_cast (by rw [hpow, ZMod.natCast_self] : ((2 * 2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) = 0)
  have h2k_dvd : ((2 ^ (k - 1) : ℕ) : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_dvd_pow 2 (by omega : k - 1 ≤ k)
  have hz_dvd : ((2 ^ (k - 1) : ℕ) : ℤ) ∣ (z.val : ℤ) := by
    simpa using dvd_sub hdvd
      (dvd_trans h2k_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast_eq))
  rcases hz_dvd with ⟨m, hm⟩
  have hcast : z = (m : ZMod (2 ^ k)) * h := by
    simpa [h, ZMod.natCast_zmod_val, mul_comm] using congrArg (Int.cast : ℤ → ZMod (2 ^ k)) hm
  rcases (show m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1 by omega) with hme | hmo
  · left; rw [hme] at hcast; push_cast at hcast
    rwa [show (2 : ZMod (2 ^ k)) * (m / 2 : ℤ) * h =
      ((m / 2 : ℤ) : ZMod (2 ^ k)) * ((2 : ZMod (2 ^ k)) * h) by ring, h2h, mul_zero] at hcast
  · right; rw [hmo] at hcast; push_cast at hcast
    rwa [show ((2 : ZMod (2 ^ k)) * (m / 2 : ℤ) + 1) * h =
      ((m / 2 : ℤ) : ZMod (2 ^ k)) * ((2 : ZMod (2 ^ k)) * h) + h by ring,
      h2h, mul_zero, zero_add] at hcast

private lemma two_pow_pred_dvd_sub_or_add {k x y : ℕ} (hk : 3 ≤ k) (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y)
    (hdvd : ((2 ^ k : ℕ) : ℤ) ∣ ((x : ℤ) - y) * ((x : ℤ) + y)) :
    ((2 ^ (k - 1) : ℕ) : ℤ) ∣ (x : ℤ) - y ∨ ((2 ^ (k - 1) : ℕ) : ℤ) ∣ (x : ℤ) + y := by
  obtain ⟨u, hu⟩ : (2 : ℤ) ∣ (x : ℤ) - y := by omega
  obtain ⟨v, hv⟩ : (2 : ℤ) ∣ (x : ℤ) + y := by omega
  have huv : u + v = (x : ℤ) := by omega
  have hdvd' : ((2 ^ (k - 2) : ℕ) : ℤ) ∣ u * v := by
    have hpow : ((2 ^ k : ℕ) : ℤ) = 4 * ((2 ^ (k - 2) : ℕ) : ℤ) := by
      exact_mod_cast (show 2 ^ k = 2 ^ 2 * 2 ^ (k - 2) by
        conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add, mul_comm])
    rw [hpow, hu, hv] at hdvd; rcases hdvd with ⟨t, ht⟩; exact ⟨t, by linarith⟩
  have hpow1 : ((2 ^ (k - 1) : ℕ) : ℤ) = 2 * ((2 ^ (k - 2) : ℕ) : ℤ) := by
    exact_mod_cast (show 2 ^ (k - 1) = 2 * 2 ^ (k - 2) by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ, mul_comm])
  have hcop_of_odd : ∀ w : ℤ, w % 2 = 1 → IsCoprime ((2 ^ (k - 2) : ℕ) : ℤ) w := fun w hw ↦ by
    simpa [Int.isCoprime_iff_nat_coprime] using
      Nat.Coprime.pow_left (k - 2) (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
  by_cases hu_odd : u % 2 = 1
  · right; rw [hpow1, hv]
    exact mul_dvd_mul_left 2 ((hcop_of_odd u hu_odd).dvd_of_dvd_mul_left hdvd')
  · left; rw [hpow1, hu]
    exact mul_dvd_mul_left 2 ((hcop_of_odd v (by omega)).dvd_of_dvd_mul_right hdvd')

private lemma card_sqRootsNeg_two_pow_le {p k : ℕ} [NeZero (2 ^ k)] (hk : 1 ≤ k)
    (hcop : Nat.Coprime (2 ^ k) p) : (sqRootsNeg p (2 ^ k)).card ≤ k + 1 := by
  by_cases hk1 : k = 1
  · subst hk1; exact (Finset.card_le_univ _).trans (by simp)
  · by_cases hk2 : k = 2
    · subst hk2
      have hsub : sqRootsNeg p (2 ^ 2) ⊆ {(1 : ZMod (2 ^ 2)), (3 : ZMod (2 ^ 2))} := fun x hx ↦ by
        have hodd := not_dvd_val_of_mem_sqRootsNeg Nat.prime_two (by decide) hcop x hx
        have hlt : x.val < 4 := x.val_lt
        rcases (show x.val = 1 ∨ x.val = 3 by omega) with hv | hv
        · simp [show x = (1 : ZMod (2 ^ 2)) by rw [← ZMod.natCast_zmod_val x, hv]; rfl]
        · simp [show x = (3 : ZMod (2 ^ 2)) by rw [← ZMod.natCast_zmod_val x, hv]; rfl]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by omega))
    · have hk3 : 3 ≤ k := by omega
      rcases (sqRootsNeg p (2 ^ k)).eq_empty_or_nonempty with hemp | ⟨y, hy⟩
      · rw [hemp]; simp
      · let h : ZMod (2 ^ k) := ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k))
        let S : Finset (ZMod (2 ^ k)) := {y, y + h, -y, -y + h}
        have hsub : sqRootsNeg p (2 ^ k) ⊆ S := fun x hx ↦ by
          have hx_odd := not_dvd_val_of_mem_sqRootsNeg Nat.prime_two hk hcop x hx
          have hy_odd := not_dvd_val_of_mem_sqRootsNeg Nat.prime_two hk hcop y hy
          have hsq : x ^ 2 = y ^ 2 := by
            linear_combination (Finset.mem_filter.mp hx).2 - (Finset.mem_filter.mp hy).2
          have hdvd : ((2 ^ k : ℕ) : ℤ) ∣ ((x.val : ℤ) - y.val) * ((x.val : ℤ) + y.val) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; linear_combination hsq
          rcases two_pow_pred_dvd_sub_or_add hk3 hx_odd hy_odd hdvd with hsub_d | hadd_d
          · rcases zmod_eq_or_eq_add_half hk3 (x - y) ((x.val : ℤ) - y.val)
                (by push_cast; simp) hsub_d with h0 | hh
            · simp [S, sub_eq_zero.mp h0]
            · simp [S, h, eq_add_of_sub_eq' hh]
          · rcases zmod_eq_or_eq_add_half hk3 (x + y) ((x.val : ℤ) + y.val)
                (by push_cast; simp) hadd_d with h0 | hh
            · simp [S, eq_neg_of_add_eq_zero_left h0]
            · simp [S, h, show x = -y + ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) by
                exact eq_add_of_sub_eq (by linear_combination hh)]
        have hScard : S.card ≤ 4 := (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
        exact (Finset.card_le_card hsub).trans (hScard.trans (by omega))

private lemma card_sqRootsNeg_prime_pow_le {p q k : ℕ} [NeZero (q ^ k)] (hq : q.Prime)
    (hk : 1 ≤ k) (hcop : Nat.Coprime (q ^ k) p) : (sqRootsNeg p (q ^ k)).card ≤ k + 1 := by
  by_cases hq2 : q = 2
  · subst hq2; exact card_sqRootsNeg_two_pow_le hk hcop
  · rcases (sqRootsNeg p (q ^ k)).eq_empty_or_nonempty with hemp | ⟨y, hy⟩
    · rw [hemp]; simp
    · have hsub : sqRootsNeg p (q ^ k) ⊆ {y, -y} := fun x hx ↦ by
        have hx_nd := not_dvd_val_of_mem_sqRootsNeg hq hk hcop x hx
        have hsq : x ^ 2 = y ^ 2 := by
          linear_combination (Finset.mem_filter.mp hx).2 - (Finset.mem_filter.mp hy).2
        have hdvd : ((q ^ k : ℕ) : ℤ) ∣ ((x.val : ℤ) - y.val) * ((x.val : ℤ) + y.val) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; linear_combination hsq
        have hcop_of_ndvd : ∀ t : ℤ, ¬ (q : ℤ) ∣ t → IsCoprime ((q ^ k : ℕ) : ℤ) t := fun t hnt ↦ by
          simpa [Int.isCoprime_iff_nat_coprime] using Nat.Coprime.pow_left k
            (hq.coprime_iff_not_dvd.mpr fun h ↦ hnt (Int.natCast_dvd.mpr h))
        by_cases hsub_q : (q : ℤ) ∣ (x.val : ℤ) - y.val
        · have hnot_add : ¬ (q : ℤ) ∣ (x.val : ℤ) + y.val := fun hadd_q ↦ by
            have h2x : (q : ℤ) ∣ 2 * (x.val : ℤ) := by
              have hsum := dvd_add hsub_q hadd_q
              rwa [show ((x.val : ℤ) - y.val) + ((x.val : ℤ) + y.val) = 2 * (x.val : ℤ) by ring]
                at hsum
            have hcop2 : Nat.Coprime q 2 := hq.coprime_iff_not_dvd.mpr fun h ↦
              hq2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hq.two_le)
            exact hx_nd
              (hcop2.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp (by simpa using h2x)))
          have hd_sub := (hcop_of_ndvd _ hnot_add).dvd_of_dvd_mul_right hdvd
          have hxy : x - y = 0 := by
            simpa [ZMod.natCast_zmod_val] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd_sub
          simp [sub_eq_zero.mp hxy]
        · have hd_add := (hcop_of_ndvd _ hsub_q).dvd_of_dvd_mul_left hdvd
          have hxy : x + y = 0 := by
            simpa [ZMod.natCast_zmod_val] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd_add
          simp [eq_neg_of_add_eq_zero_left hxy]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by omega))

private lemma card_sqRootsNeg_mul {p a b : ℕ} [NeZero a] [NeZero b] [NeZero (a * b)]
    (hcop : Nat.Coprime a b) :
    (sqRootsNeg p (a * b)).card = (sqRootsNeg p a).card * (sqRootsNeg p b).card := by
  let e : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hcop
  have himg : (sqRootsNeg p (a * b)).image e = sqRootsNeg p a ×ˢ sqRootsNeg p b := by
    ext ⟨x₁, x₂⟩; simp only [Finset.mem_image, Finset.mem_product, sqRootsNeg, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨x, hx, hEq⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨e.symm (x₁, x₂), ?_, e.apply_symm_apply _⟩⟩
    · have h0 : e (x ^ 2 + (p : ZMod (a * b))) = 0 := by rw [hx, map_zero]
      rw [map_add, map_pow, map_natCast, hEq] at h0
      exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
    · apply e.injective
      rw [map_add, map_pow, map_natCast, map_zero, e.apply_symm_apply]; exact Prod.ext h1 h2
  rw [← Finset.card_image_of_injective _ e.injective, himg, Finset.card_product]

private lemma card_sqRootsNeg_le_card_divisors {p a : ℕ} [hne : NeZero a] (ha : 1 ≤ a)
    (hcop : Nat.Coprime a p) : (sqRootsNeg p a).card ≤ a.divisors.card := by
  revert hne ha hcop
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro hne ha hcop; by_cases ha1 : a = 1
    · subst ha1; exact (Finset.card_le_univ _).trans (by simp)
    · let q := a.minFac; have hq : q.Prime := Nat.minFac_prime ha1
      let k := a.factorization q
      have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
        (by simpa using Nat.mem_primeFactors.mpr ⟨hq, Nat.minFac_dvd a, by omega⟩))
      let m := a / q ^ k; have hqk_dvd : q ^ k ∣ a := Nat.ordProj_dvd a q
      have ha_eq : q ^ k * m = a := Nat.mul_div_cancel' hqk_dvd
      have hqk_pos : 0 < q ^ k := pow_pos hq.pos k
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hqk_dvd) hqk_pos
      have hm_lt : m < a := by
        have hqk_ge : 2 ≤ q ^ k := hq.two_le.trans (by simpa using Nat.pow_le_pow_right hq.pos hk)
        nlinarith
      have hcop_qm : Nat.Coprime (q ^ k) m := (Nat.coprime_ordCompl hq (by omega)).pow_left k
      have hcop_m_p : Nat.Coprime m p :=
        hcop.coprime_dvd_left ⟨q ^ k, by rw [mul_comm]; exact ha_eq.symm⟩
      have hne_qk : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
      have hne_m : NeZero m := ⟨by omega⟩; have hne_prod : NeZero (q ^ k * m) := ⟨by positivity⟩
      have hcongr : (sqRootsNeg p a).card = (sqRootsNeg p (q ^ k * m)).card := by
        revert hne hne_prod; rw [ha_eq]; intros; rfl
      rw [hcongr, @card_sqRootsNeg_mul p (q ^ k) m hne_qk hne_m hne_prod hcop_qm,
          show a.divisors.card = (q ^ k).divisors.card * m.divisors.card by
            rw [← ha_eq]; exact hcop_qm.card_divisors_mul,
          show (q ^ k).divisors.card = k + 1 by
            rw [Nat.divisors_prime_pow hq, Finset.card_map, Finset.card_range]]
      exact Nat.mul_le_mul
        (@card_sqRootsNeg_prime_pow_le p q k hne_qk hq hk (hcop.coprime_dvd_left hqk_dvd))
        (@ih m hm_lt hne_m hm_pos hcop_m_p)

private lemma primeH4_le_divisor_sum {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    primeH4 p ≤ ∑ d ∈ Finset.Icc 1 (4 * p / 3).sqrt, (4 * p / 3).sqrt / d := by
  let A := (4 * p / 3).sqrt
  have hdiv : ∑ a ∈ Finset.Icc 1 A, a.divisors.card = ∑ d ∈ Finset.Icc 1 A, A / d := by
    have h1 : ∀ a ∈ Finset.Icc 1 A,
        a.divisors.card = ∑ d ∈ Finset.Icc 1 A, if d ∣ a then 1 else 0 := fun a ha ↦ by
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1; have haA : a ≤ A := (Finset.mem_Icc.mp ha).2
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
        (Nat.le_of_dvd (by omega) hd).trans haA⟩, hd⟩, fun ⟨_, hd⟩ ↦ ⟨hd, by omega⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1; rw [Finset.sum_boole, Nat.cast_id]
    have heq : (Finset.Icc 1 A).filter (d ∣ ·) = (Finset.Icc 1 (A / d)).image (d * ·) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      refine ⟨fun ⟨⟨ha1, _⟩, ⟨k, hk⟩⟩ ↦ ⟨k, ⟨?_, ?_⟩, hk.symm⟩, fun ⟨k, ⟨_, hkA⟩, hk⟩ ↦ ?_⟩
      · by_contra hk0; have : k = 0 := by omega
        subst this; omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      · subst hk; exact ⟨⟨by nlinarith, by
          have := (Nat.le_div_iff_mul_le (by omega)).mp hkA; linarith⟩, ⟨k, rfl⟩⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by omega) h),
      Nat.card_Icc]; simp
  rw [primeH4_eq_sum, ← hdiv]; refine Finset.sum_le_sum fun a ha ↦ ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1; have ha_le : a ≤ A := (Finset.mem_Icc.mp ha).2
  have ha_lt_p : a < p := by
    have hsq : a * a ≤ 4 * p / 3 := (Nat.mul_le_mul ha_le ha_le).trans (Nat.sqrt_le _)
    by_contra hge; have hp_le : p ≤ a := by omega
    have hpp : p * p ≤ 4 * p / 3 := (Nat.mul_le_mul hp_le hp_le).trans hsq
    have hmul : 5 * p ≤ p * p := Nat.mul_le_mul_right p hp5; omega
  have hcop : Nat.Coprime a p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) ha_lt_p)).symm
  have hne : NeZero a := ⟨by omega⟩
  exact (@sum_primeReducedTerm_le_card_sqRootsNeg p a hne ha1).trans
    (@card_sqRootsNeg_le_card_divisors p a hne ha1 hcop)

private lemma sum_div_Icc_le_of_lt_two_pow {k A : ℕ} (hA : A < 2 ^ k) :
    ∑ d ∈ Finset.Icc 1 A, A / d ≤ k * A := by
  have hpow : ∀ m : ℕ, ∑ d ∈ Finset.Ico 1 (2 ^ m), A / d ≤ m * A := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Finset.sum_Ico_consecutive _ (Nat.one_le_pow m 2 (by decide))
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))]
      have htail : ∑ d ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), A / d ≤ A :=
        (Finset.sum_le_sum fun d hd ↦ Nat.div_le_div_left (Finset.mem_Ico.mp hd).1
          (Nat.pos_of_ne_zero (by positivity))).trans
          (by rw [Finset.sum_const, Nat.card_Ico, show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by
            rw [pow_succ]; omega, smul_eq_mul]; exact Nat.mul_div_le A (2 ^ m))
      exact (Nat.add_le_add ih htail).trans_eq (by ring)
  exact (Finset.sum_le_sum_of_subset fun _ hd ↦ Finset.mem_Ico.mpr
    ⟨(Finset.mem_Icc.mp hd).1, lt_of_le_of_lt (Finset.mem_Icc.mp hd).2 hA⟩).trans (hpow k)

private lemma linear_le_three_mul_two_pow {m : ℕ} (hm : 7 ≤ m) : 24 * (m + 1) + 3 ≤ 3 * 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih => have := Nat.pow_le_pow_right (by decide : 0 < 2) hk; rw [pow_succ]; omega

private def rangeAll (P : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true | fuel + 1 => P lo && rangeAll P (lo + 1) fuel

private lemma of_rangeAll {P : ℕ → Bool} {lo fuel n : ℕ}
    (h : rangeAll P lo fuel = true) (hlo : lo ≤ n) (hhi : n < lo + fuel) : P n = true := by
  induction fuel generalizing lo with
  | zero => omega
  | succ fuel ih =>
    simp only [rangeAll, Bool.and_eq_true] at h
    exact (Nat.eq_or_lt_of_le hlo).elim (fun hEq ↦ hEq ▸ h.1) (fun _ ↦ ih h.2 (by omega) (by omega))

private lemma four_le_moonshineGenus_of_prime_ge_817 {p : ℕ} (hp : p.Prime) (hp817 : 817 ≤ p) :
    4 ≤ moonshineGenus p := by
  let A := (4 * p / 3).sqrt; have hA : 33 ≤ A := Nat.le_sqrt.mpr (by omega)
  have hsq : 3 * A ^ 2 ≤ 4 * p := by have hle : A * A ≤ 4 * p / 3 := Nat.sqrt_le _; rw [sq]; omega
  have hH : primeH4 p ≤ ∑ d ∈ Finset.Icc 1 A, A / d := primeH4_le_divisor_sum hp (by omega)
  have hbound : 24 * (∑ d ∈ Finset.Icc 1 A, A / d) + 292 < 3 * A ^ 2 := by
    by_cases h57 : A ≤ 57
    · rw [← sumRangeNat_eq (A / ·) A]
      have hok : rangeAll (fun A ↦ decide (24 * sumRangeNat (A / ·) A + 292 < 3 * A ^ 2))
          33 25 = true := by decide +kernel
      exact of_decide_eq_true (of_rangeAll hok hA (by omega))
    · by_cases h127 : A < 128
      · have := sum_div_Icc_le_of_lt_two_pow (k := 7) (A := A) (by omega); nlinarith
      · let m := Nat.log 2 A
        have hm7 : 7 ≤ m := by
          have hlog : Nat.log 2 (2 ^ 7) ≤ Nat.log 2 A := Nat.log_mono_right (by omega)
          rwa [Nat.log_pow (by decide : 1 < 2)] at hlog
        have := linear_le_three_mul_two_pow hm7; have := Nat.pow_log_le_self 2 (by omega : A ≠ 0)
        have := sum_div_Icc_le_of_lt_two_pow (Nat.lt_pow_succ_log_self (by decide) A); nlinarith
  have hmul : 24 * primeH4 p + 292 < 3 * A ^ 2 :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 24 hH) 292) hbound
  refine four_le_moonshineGenus_of_prime_lt hp (by omega) ?_
  have h1 : (if p % 4 = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h2 : (if p % 3 = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

end AnalyticBound

/-! ### Exact low-genus prime sets and prime-level classification -/
section Classification
/-- The 15 supersingular prime levels $p$ with $g(\Gamma_0(p)^+) = 0$ (Ogg's list). -/
def moonshineGenusZeroPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71}

/-- The 9 prime levels $p$ with $g(\Gamma_0(p)^+) = 1$. -/
def moonshineGenusOnePrimes : Finset ℕ := {37, 43, 53, 61, 79, 83, 89, 101, 131}

/-- The 6 prime levels $p$ with $g(\Gamma_0(p)^+) = 2$ (Galbraith's list). -/
def moonshineGenusTwoPrimes : Finset ℕ := {67, 73, 103, 107, 167, 191}

/-- The 9 prime levels $p$ with $g(\Gamma_0(p)^+) = 3$ (Galbraith's list). -/
def moonshineGenusThreePrimes : Finset ℕ := {97, 109, 113, 127, 139, 149, 151, 179, 239}

/-- Defining formula for `ModularForm.moonshineGenusZeroPrimes`. -/
lemma moonshineGenusZeroPrimes_def :
    moonshineGenusZeroPrimes = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71} := rfl

/-- Defining formula for `ModularForm.moonshineGenusOnePrimes`. -/
lemma moonshineGenusOnePrimes_def :
    moonshineGenusOnePrimes = {37, 43, 53, 61, 79, 83, 89, 101, 131} := rfl

/-- Defining formula for `ModularForm.moonshineGenusTwoPrimes`. -/
lemma moonshineGenusTwoPrimes_def :
    moonshineGenusTwoPrimes = {67, 73, 103, 107, 167, 191} := rfl

/-- Defining formula for `ModularForm.moonshineGenusThreePrimes`. -/
lemma moonshineGenusThreePrimes_def :
    moonshineGenusThreePrimes = {97, 109, 113, 127, 139, 149, 151, 179, 239} := rfl

@[simp, grind =] theorem mem_moonshineGenusZeroPrimes {p : ℕ} : p ∈ moonshineGenusZeroPrimes ↔
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨
    p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 41 ∨ p = 47 ∨ p = 59 ∨ p = 71 := by
  simp [moonshineGenusZeroPrimes_def]

@[simp, grind =] theorem mem_moonshineGenusOnePrimes {p : ℕ} : p ∈ moonshineGenusOnePrimes ↔
    p = 37 ∨ p = 43 ∨ p = 53 ∨ p = 61 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 101 ∨ p = 131 := by
  simp [moonshineGenusOnePrimes_def]

@[simp, grind =] theorem mem_moonshineGenusTwoPrimes {p : ℕ} : p ∈ moonshineGenusTwoPrimes ↔
    p = 67 ∨ p = 73 ∨ p = 103 ∨ p = 107 ∨ p = 167 ∨ p = 191 := by simp [moonshineGenusTwoPrimes_def]

@[simp, grind =] theorem mem_moonshineGenusThreePrimes {p : ℕ} : p ∈ moonshineGenusThreePrimes ↔
    p = 97 ∨ p = 109 ∨ p = 113 ∨ p = 127 ∨ p = 139 ∨ p = 149 ∨ p = 151 ∨ p = 179 ∨ p = 239 := by
  simp [moonshineGenusThreePrimes_def]

@[simp] theorem card_moonshineGenusZeroPrimes : moonshineGenusZeroPrimes.card = 15 := by decide

@[simp] theorem card_moonshineGenusOnePrimes : moonshineGenusOnePrimes.card = 9 := by decide

@[simp] theorem card_moonshineGenusTwoPrimes : moonshineGenusTwoPrimes.card = 6 := by decide

@[simp] theorem card_moonshineGenusThreePrimes : moonshineGenusThreePrimes.card = 9 := by decide

private def primeGenusCheckEq (p g : ℕ) : Bool :=
  decide (24 * g + 6 * ((if p % 4 = 1 then 1 else 0) + primeH4 p) +
    8 * (if p % 3 = 1 then 1 else 0) = p + 13)

private def primeGenusCheckGeFour (p : ℕ) : Bool :=
  decide (6 * ((if p % 4 = 1 then 1 else 0) + primeH4 p) +
    8 * (if p % 3 = 1 then 1 else 0) + 59 < p)

private def hasSmallFactor (n : ℕ) : Bool :=
  decide (n < 2) || [2, 3, 5, 7, 11, 13, 17, 19, 23].any (fun q ↦ decide (n > q ∧ n % q = 0))

private lemma not_prime_of_hasSmallFactor {n : ℕ} (h : hasSmallFactor n = true) : ¬ n.Prime := by
  intro hp; simp only [hasSmallFactor, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with h1 | ⟨q, hq_mem, hgt, hmod⟩
  · have := hp.two_le; omega
  · have hqp : q.Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem
      rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact absurd ((Nat.prime_dvd_prime_iff_eq hqp hp).mp (Nat.dvd_of_mod_eq_zero hmod)) (by omega)

private def primeRangeGeFour (L : List ℕ) (lo fuel : ℕ) : Bool :=
  rangeAll (fun n ↦ hasSmallFactor n || L.contains n) lo fuel && L.all primeGenusCheckGeFour

private lemma primeGenusCheckGeFour_of_range (L : List ℕ) (lo fuel : ℕ) {p : ℕ}
    (h : primeRangeGeFour L lo fuel = true) (hp : p.Prime) (hlo : lo ≤ p) (hhi : p < lo + fuel) :
    6 * ((if p % 4 = 1 then 1 else 0) + primeH4 p) + 8 * (if p % 3 = 1 then 1 else 0) + 59 < p := by
  simp only [primeRangeGeFour, Bool.and_eq_true] at h; have hcell := of_rangeAll h.1 hlo hhi
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcell
  exact of_decide_eq_true (List.all_eq_true.mp h.2 p
    (hcell.elim (fun hbad ↦ absurd hp (not_prime_of_hasSmallFactor hbad)) id))

private lemma moonshineGenus_eq_of_mem_list {p g : ℕ} (hp : p.Prime) {L : List ℕ}
    (hp5 : ∀ q ∈ L, 5 ≤ q) (hL : L.all (primeGenusCheckEq · g) = true) (hmem : p ∈ L) :
    moonshineGenus p = g :=
  moonshineGenus_eq_of_prime_eq hp (hp5 p hmem) (of_decide_eq_true (List.all_eq_true.mp hL p hmem))

private lemma moonshineGenus_eq_zero_of_mem {p : ℕ} (hp : p.Prime)
    (hmem : p ∈ moonshineGenusZeroPrimes) : moonshineGenus p = 0 := by
  by_cases h2 : p = 2
  · subst h2; exact moonshineSignature_two.1
  · by_cases h3 : p = 3
    · subst h3; exact moonshineSignature_three.1
    · have hsub : p ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71] : List ℕ) := by
        simp only [mem_moonshineGenusZeroPrimes] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      exact moonshineGenus_eq_of_mem_list hp
        (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega)
        (by decide +kernel) hsub

private lemma moonshineGenus_eq_one_of_mem {p : ℕ} (hp : p.Prime)
    (hmem : p ∈ moonshineGenusOnePrimes) : moonshineGenus p = 1 :=
  moonshineGenus_eq_of_mem_list hp
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega)
    (by decide +kernel : [37, 43, 53, 61, 79, 83, 89, 101, 131].all (primeGenusCheckEq · 1) = true)
    (by simpa [mem_moonshineGenusOnePrimes] using hmem)

private lemma moonshineGenus_eq_two_of_mem {p : ℕ} (hp : p.Prime)
    (hmem : p ∈ moonshineGenusTwoPrimes) : moonshineGenus p = 2 :=
  moonshineGenus_eq_of_mem_list hp
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega)
    (by decide +kernel : [67, 73, 103, 107, 167, 191].all (primeGenusCheckEq · 2) = true)
    (by simpa [mem_moonshineGenusTwoPrimes] using hmem)

private lemma moonshineGenus_eq_three_of_mem {p : ℕ} (hp : p.Prime)
    (hmem : p ∈ moonshineGenusThreePrimes) : moonshineGenus p = 3 :=
  moonshineGenus_eq_of_mem_list hp
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega)
    (by decide +kernel :
      [97, 109, 113, 127, 139, 149, 151, 179, 239].all (primeGenusCheckEq · 3) = true)
    (by simpa [mem_moonshineGenusThreePrimes] using hmem)

/-- Every prime level $p > 239$ satisfies $g(\Gamma_0(p)^+) \ge 4$. -/
theorem four_le_moonshineGenus_of_prime_gt {p : ℕ} (hp : p.Prime) (hgt : 239 < p) :
    4 ≤ moonshineGenus p := by
  by_cases h817 : 817 ≤ p
  · exact four_le_moonshineGenus_of_prime_ge_817 hp h817
  · refine four_le_moonshineGenus_of_prime_lt hp (by omega) ?_
    by_cases h450 : p < 450
    · exact primeGenusCheckGeFour_of_range [241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
        311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
        421, 431, 433, 439, 443, 449] 240 210 (by decide +kernel) hp (by omega) h450
    · by_cases h650 : p < 650
      · exact primeGenusCheckGeFour_of_range [457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
          523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631,
          641, 643, 647] 450 200 (by decide +kernel) hp (by omega) h650
      · exact primeGenusCheckGeFour_of_range [653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727,
          733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811]
          650 167 (by decide +kernel) hp (by omega) (by omega)

private lemma prime_moonshineGenus_trichotomy {p : ℕ} (hp : p.Prime) :
    (p ∈ moonshineGenusZeroPrimes ∧ moonshineGenus p = 0) ∨
    (p ∈ moonshineGenusOnePrimes ∧ moonshineGenus p = 1) ∨
    (p ∈ moonshineGenusTwoPrimes ∧ moonshineGenus p = 2) ∨
    (p ∈ moonshineGenusThreePrimes ∧ moonshineGenus p = 3) ∨ 4 ≤ moonshineGenus p := by
  by_cases h0 : p ∈ moonshineGenusZeroPrimes
  · exact Or.inl ⟨h0, moonshineGenus_eq_zero_of_mem hp h0⟩
  · by_cases h1 : p ∈ moonshineGenusOnePrimes
    · exact Or.inr (Or.inl ⟨h1, moonshineGenus_eq_one_of_mem hp h1⟩)
    · by_cases h2 : p ∈ moonshineGenusTwoPrimes
      · exact Or.inr (Or.inr (Or.inl ⟨h2, moonshineGenus_eq_two_of_mem hp h2⟩))
      · by_cases h3 : p ∈ moonshineGenusThreePrimes
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, moonshineGenus_eq_three_of_mem hp h3⟩)))
        · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
          by_cases hgt : 239 < p
          · exact four_le_moonshineGenus_of_prime_gt hp hgt
          · have hp5 : 5 ≤ p := by
              have h2ne : p ≠ 2 := fun h ↦ h0 (by simp [h])
              have h3ne : p ≠ 3 := fun h ↦ h0 (by simp [h])
              have h4ne : p ≠ 4 := fun h ↦ by subst h; exact (by decide : ¬ Nat.Prime 4) hp
              have := hp.two_le; omega
            let L0 : List ℕ :=
              [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
               89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
               179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239]
            have hcell := of_rangeAll (by decide +kernel :
              rangeAll (fun n ↦ hasSmallFactor n || L0.contains n) 5 235 = true) hp5 (by omega)
            simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcell
            have hall : p ∈ L0 :=
              hcell.elim (fun hbad ↦ absurd hp (not_prime_of_hasSmallFactor hbad)) id
            have hhi : p ∈ ([137, 157, 163, 173, 181, 193, 197, 199, 211, 223, 227, 229, 233] :
                List ℕ) := by
              simp only [mem_moonshineGenusZeroPrimes, mem_moonshineGenusOnePrimes,
                mem_moonshineGenusTwoPrimes, mem_moonshineGenusThreePrimes] at h0 h1 h2 h3
              simp only [L0, List.mem_cons, List.not_mem_nil, or_false] at hall ⊢; omega
            have hok : [137, 157, 163, 173, 181, 193, 197, 199, 211, 223, 227, 229, 233].all
                primeGenusCheckGeFour = true := by decide +kernel
            exact four_le_moonshineGenus_of_prime_lt hp hp5
              (of_decide_eq_true (List.all_eq_true.mp hok p hhi))

/-- For a prime level $p$, $g(\Gamma_0(p)^+) = 0$ iff $p$ is one of Ogg's 15 supersingular
primes `{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71}`. -/
theorem moonshineGenus_eq_zero_iff_of_prime {p : ℕ} (hp : p.Prime) :
    moonshineGenus p = 0 ↔ p ∈ moonshineGenusZeroPrimes :=
  ⟨fun hg ↦ (prime_moonshineGenus_trichotomy hp).elim And.left fun h ↦ h.elim
    (fun ⟨_, h⟩ ↦ by omega) fun h ↦ h.elim (fun ⟨_, h⟩ ↦ by omega)
      fun h ↦ h.elim (fun ⟨_, h⟩ ↦ by omega) fun h ↦ by omega, moonshineGenus_eq_zero_of_mem hp⟩

/-- For a prime level $p$, $g(\Gamma_0(p)^+) = 1$ iff
$p \in \{37, 43, 53, 61, 79, 83, 89, 101, 131\}$. -/
theorem moonshineGenus_eq_one_iff_of_prime {p : ℕ} (hp : p.Prime) :
    moonshineGenus p = 1 ↔ p ∈ moonshineGenusOnePrimes :=
  ⟨fun hg ↦ (prime_moonshineGenus_trichotomy hp).elim (fun ⟨_, h⟩ ↦ by omega) fun h ↦ h.elim
    And.left fun h ↦ h.elim (fun ⟨_, h⟩ ↦ by omega) fun h ↦ h.elim (fun ⟨_, h⟩ ↦ by omega)
      fun h ↦ by omega, moonshineGenus_eq_one_of_mem hp⟩

/-- For a prime level $p$, $g(\Gamma_0(p)^+) = 2$ iff $p \in \{67, 73, 103, 107, 167, 191\}$. -/
theorem moonshineGenus_eq_two_iff_of_prime {p : ℕ} (hp : p.Prime) :
    moonshineGenus p = 2 ↔ p ∈ moonshineGenusTwoPrimes :=
  ⟨fun hg ↦ (prime_moonshineGenus_trichotomy hp).elim (fun ⟨_, h⟩ ↦ by omega) fun h ↦ h.elim
    (fun ⟨_, h⟩ ↦ by omega) fun h ↦ h.elim And.left fun h ↦ h.elim (fun ⟨_, h⟩ ↦ by omega)
      fun h ↦ by omega, moonshineGenus_eq_two_of_mem hp⟩

/-- For a prime level $p$, $g(\Gamma_0(p)^+) = 3$ iff
$p \in \{97, 109, 113, 127, 139, 149, 151, 179, 239\}$. -/
theorem moonshineGenus_eq_three_iff_of_prime {p : ℕ} (hp : p.Prime) :
    moonshineGenus p = 3 ↔ p ∈ moonshineGenusThreePrimes :=
  ⟨fun hg ↦ (prime_moonshineGenus_trichotomy hp).elim (fun ⟨_, h⟩ ↦ by omega) fun h ↦ h.elim
    (fun ⟨_, h⟩ ↦ by omega) fun h ↦ h.elim (fun ⟨_, h⟩ ↦ by omega) fun h ↦ h.elim And.left
      fun h ↦ by omega, moonshineGenus_eq_three_of_mem hp⟩

/-- For a prime level $p$, $g(\Gamma_0(p)^+) \le 3$ iff $p$ belongs to one of the four explicit
low-genus prime sets (39 primes in total). -/
theorem moonshineGenus_le_three_iff_of_prime {p : ℕ} (hp : p.Prime) :
    moonshineGenus p ≤ 3 ↔ p ∈ moonshineGenusZeroPrimes ∪ moonshineGenusOnePrimes ∪
        moonshineGenusTwoPrimes ∪ moonshineGenusThreePrimes := by
  simp only [Finset.mem_union, ← moonshineGenus_eq_zero_iff_of_prime hp,
    ← moonshineGenus_eq_one_iff_of_prime hp, ← moonshineGenus_eq_two_iff_of_prime hp,
    ← moonshineGenus_eq_three_iff_of_prime hp]; omega

end Classification
end ModularForm
