module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lucas–Kummer Guard-Band Masking and Kronecker Multinomial Convolution
Formalizes Lucas–Kummer guard-band masking and Kronecker multinomial convolution for fixed-arity
Diophantine compression over `ℕ` (after E. E. Kummer (1852), J. Reine Angew. Math. 44, 93–146,
É. Lucas (1878), Amer. J. Math. 1, 184–240, L. Kronecker (1882), J. Reine Angew. Math. 92, 1–122,
and J. P. Jones (1982), J. Symbolic Logic 47(3), 549–571):
- `KroneckerMasking.odd_choose_iff_testBit_imp`, `KroneckerMasking.odd_choose_two_mul_sub_one_iff`,
  `KroneckerMasking.not_odd_choose_two_mul_three_sub_one`,
  `KroneckerMasking.odd_choose_two_mul_four_sub_one`, `KroneckerMasking.odd_choose_radixMask_iff`.
- `KroneckerMasking.kroneckerIndex_inj`, `KroneckerMasking.one_add_sum_pow_eq`,
  `KroneckerMasking.coeff_target_convSeries`, and
  `KroneckerMasking.exists_quot_convSeries_lt_iff_eval_eq_zero`.
- `KroneckerMasking.exists_eval_eq_zero_iff_kronecker_mask`,
  `KroneckerMasking.not_odd_choose_radixMask_zero_two`, and
  `KroneckerMasking.exists_spurious_without_radixMask_odd`.
-/

public section

namespace KroneckerMasking

/-! ### Part 1: Lucas–Kummer Mod-2 Binomial Submask Theory and Power-of-Two Characterization -/
private lemma choose_two_mul_mod_two_pair :
    ∀ m w : ℕ, ((2 * m).choose (2 * w)) % 2 = (m.choose w) % 2 ∧
      ((2 * m).choose (2 * w + 1)) % 2 = 0
  | 0, 0 => by decide
  | 0, w + 1 => by
    rw [Nat.mul_zero, Nat.choose_eq_zero_of_lt (by omega),
      Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp
  | m + 1, 0 => by
    have hmul : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [hmul, Nat.choose_zero_right, Nat.choose_zero_right, Nat.choose_one_right]
    omega
  | m + 1, w + 1 => by
    have ih_w := choose_two_mul_mod_two_pair m w
    have ih_succ := choose_two_mul_mod_two_pair m (w + 1)
    have hmul_m : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    have hmul_w : 2 * (w + 1) = 2 * w + 1 + 1 := by omega
    refine ⟨?_, ?_⟩
    · have hstep : 2 * w + 1 + 1 = (2 * w + 1) + 1 := rfl
      have hw2 : 2 * w + 1 + 1 = 2 * (w + 1) := by omega
      rw [hmul_m, hmul_w, Nat.choose_succ_succ' (2 * m + 1) (2 * w + 1),
        Nat.choose_succ_succ' (2 * m) (2 * w), hstep,
        Nat.choose_succ_succ' (2 * m) (2 * w + 1), hw2, Nat.choose_succ_succ' m w]
      omega
    · have hw_odd : 2 * (w + 1) + 1 = (2 * w + 2) + 1 := by omega
      have hw_mid : 2 * w + 2 = (2 * w + 1) + 1 := by omega
      have hw_next : 2 * w + 1 + 1 + 1 = 2 * (w + 1) + 1 := by omega
      rw [hmul_m, hw_odd, Nat.choose_succ_succ' (2 * m + 1) (2 * w + 2), hw_mid,
        Nat.choose_succ_succ' (2 * m) (2 * w + 1),
        Nat.choose_succ_succ' (2 * m) (2 * w + 1 + 1), hw_next]
      omega

/-- Halving recurrence for binomial coefficients at even top and even bottom indices modulo `2`. -/
theorem choose_two_mul_two_mul_mod_two (m w : ℕ) :
    ((2 * m).choose (2 * w)) % 2 = (m.choose w) % 2 := (choose_two_mul_mod_two_pair m w).1

/-- Binomial coefficients with even top index and odd bottom index vanish modulo `2`. -/
theorem choose_two_mul_two_mul_add_one_mod_two (m w : ℕ) :
    ((2 * m).choose (2 * w + 1)) % 2 = 0 := (choose_two_mul_mod_two_pair m w).2

/-- Halving recurrence for binomial coefficients at odd top and even bottom indices modulo `2`. -/
theorem choose_two_mul_add_one_two_mul_mod_two (m w : ℕ) :
    ((2 * m + 1).choose (2 * w)) % 2 = (m.choose w) % 2 := by
  cases w with
  | zero => simp
  | succ w' =>
    have hw : 2 * (w' + 1) = (2 * w' + 1) + 1 := by omega
    have hw2 : 2 * w' + 1 + 1 = 2 * (w' + 1) := by omega
    have h1 := choose_two_mul_two_mul_add_one_mod_two m w'
    have h2 := choose_two_mul_two_mul_mod_two m (w' + 1)
    rw [hw, Nat.choose_succ_succ' (2 * m) (2 * w' + 1), hw2]
    omega

/-- Halving recurrence for binomial coefficients at odd top and odd bottom indices modulo `2`. -/
theorem choose_two_mul_add_one_two_mul_add_one_mod_two (m w : ℕ) :
    ((2 * m + 1).choose (2 * w + 1)) % 2 = (m.choose w) % 2 := by
  have h1 := choose_two_mul_two_mul_mod_two m w
  have h2 := choose_two_mul_two_mul_add_one_mod_two m w
  rw [Nat.choose_succ_succ' (2 * m) (2 * w)]
  omega

/-- Oddness of `M.choose W` implies `W ≤ M`. -/
theorem odd_choose_le {M W : ℕ} (h : Odd (M.choose W)) : W ≤ M := by
  by_contra hlt
  rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)] at h
  exact Nat.not_odd_zero h

private lemma testBit_succ_div_two (n i : ℕ) : n.testBit (i + 1) = (n / 2).testBit i := by
  rw [← Nat.testBit_div_two_pow (n := 1) n i, pow_one]

private lemma choose_mod_two_step (M W : ℕ) :
    (M.choose W) % 2 = if M % 2 = 0 ∧ W % 2 = 1 then 0 else ((M / 2).choose (W / 2)) % 2 := by
  conv_lhs => rw [← Nat.div_add_mod M 2, ← Nat.div_add_mod W 2]
  rcases Nat.mod_two_eq_zero_or_one M with hM0 | hM1
  · rcases Nat.mod_two_eq_zero_or_one W with hW0 | hW1
    · simp [hM0, hW0, choose_two_mul_two_mul_mod_two]
    · simp [hM0, hW1, choose_two_mul_two_mul_add_one_mod_two]
  · rcases Nat.mod_two_eq_zero_or_one W with hW0 | hW1
    · simp [hM1, hW0, choose_two_mul_add_one_two_mul_mod_two]
    · simp [hM1, hW1, choose_two_mul_add_one_two_mul_add_one_mod_two]

/-- **Lucas–Kummer Bitwise Submask Theorem**: `M.choose W` is odd iff every `W`-bit is in `M`. -/
theorem odd_choose_iff_testBit_imp (M W : ℕ) :
    Odd (M.choose W) ↔ ∀ i : ℕ, W.testBit i = true → M.testBit i = true := by
  induction M using Nat.strong_induction_on generalizing W with
  | ind M ih =>
    rcases eq_or_ne M 0 with rfl | hM0
    · rcases eq_or_ne W 0 with rfl | hW0
      · simp
      · refine ⟨fun hodd ↦ ?_, fun hbits ↦ False.elim (hW0 (Nat.eq_of_testBit_eq fun i ↦ ?_))⟩
        · rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hW0)] at hodd
          exact False.elim (Nat.not_odd_zero hodd)
        · rw [Nat.zero_testBit]
          cases hWi : W.testBit i
          · rfl
          · have h0 := hbits i hWi
            rw [Nat.zero_testBit] at h0
            exact h0.symm
    · have hm_lt : M / 2 < M := Nat.div_lt_self (Nat.pos_of_ne_zero hM0) (by decide)
      have hbit_split : (∀ i : ℕ, W.testBit i = true → M.testBit i = true) ↔
          (W.testBit 0 = true → M.testBit 0 = true) ∧
            ∀ i : ℕ, (W / 2).testBit i = true → (M / 2).testBit i = true := by
        refine ⟨fun hall ↦ ⟨hall 0, fun i hwi ↦ ?_⟩, fun ⟨h0, hsucc⟩ i ↦ ?_⟩
        · rw [← testBit_succ_div_two] at hwi ⊢
          exact hall (i + 1) hwi
        · cases i with
          | zero => exact h0
          | succ i' =>
            rw [testBit_succ_div_two, testBit_succ_div_two]
            exact hsucc i'
      have hbit0 : (W.testBit 0 = true → M.testBit 0 = true) ↔ ¬ (M % 2 = 0 ∧ W % 2 = 1) := by
        rw [Nat.testBit_zero, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one M with hM_p | hM_p
        · simp [hM_p]
        · simp [hM_p]
      rw [hbit_split, hbit0, ← ih (M / 2) hm_lt (W / 2), Nat.odd_iff, Nat.odd_iff,
        choose_mod_two_step]
      by_cases hp : M % 2 = 0 ∧ W % 2 = 1
      · simp [hp]
      · simp [hp]

/-- An all-ones binary mask `2 ^ s - 1` has odd binomial coefficient with `W` iff `W < 2 ^ s`. -/
theorem odd_choose_two_pow_sub_one_iff (s W : ℕ) : Odd ((2 ^ s - 1).choose W) ↔ W < 2 ^ s := by
  refine ⟨fun hodd ↦ ?_, fun hlt ↦ (odd_choose_iff_testBit_imp _ _).mpr fun i hWi ↦ ?_⟩
  · have hle := odd_choose_le hodd
    have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega
  · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    by_contra hge
    have hpow_le : 2 ^ s ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt hpow_le)] at hWi
    exact Bool.false_ne_true hWi

private lemma exists_odd_mul_two_pow {n : ℕ} (hn : 1 ≤ n) : ∃ s q : ℕ, Odd q ∧ n = q * 2 ^ s := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
    · rcases ih (n / 2) (Nat.div_lt_self hn (by decide)) (by omega) with ⟨s, q, hq_odd, hq_eq⟩
      have hn_eq : n = 2 * (n / 2) := by omega
      refine ⟨s + 1, q, hq_odd, ?_⟩
      rw [hn_eq, hq_eq]
      ring
    · exact ⟨0, n, Nat.odd_iff.mpr hodd, by simp⟩

/-- **Kummer Power-of-Two Theorem**: for `1 ≤ U`, `(2 * U - 1).choose U` is odd iff `U = 2 ^ s`. -/
theorem odd_choose_two_mul_sub_one_iff {U : ℕ} (hU : 1 ≤ U) :
    Odd ((2 * U - 1).choose U) ↔ ∃ s : ℕ, U = 2 ^ s := by
  refine ⟨fun hodd ↦ ?_, ?_⟩
  · rw [odd_choose_iff_testBit_imp] at hodd
    rcases exists_odd_mul_two_pow hU with ⟨s, q, hq_odd, hU_eq⟩
    by_cases hq1 : q = 1
    · exact ⟨s, by rw [hU_eq, hq1, one_mul]⟩
    · exfalso
      rcases hq_odd with ⟨t, rfl⟩
      rcases exists_odd_mul_two_pow (by omega : 1 ≤ t) with ⟨e, r, hr_odd, ht_eq⟩
      set idx : ℕ := s + e + 1
      have hU_decomp : U = 2 ^ idx * r + 2 ^ s := by
        rw [hU_eq, ht_eq]
        simp only [idx, pow_add, pow_one]
        ring
      have h2s_lt : 2 ^ s < 2 ^ idx := Nat.pow_lt_pow_right (by decide) (by omega)
      have hU_bit : U.testBit idx = true := by
        rw [hU_decomp, Nat.testBit_two_pow_mul_add r h2s_lt idx]
        simp [Nat.testBit_zero, Nat.odd_iff.mp hr_odd]
      have htop_decomp : 2 * U - 1 = 2 ^ (idx + 1) * r + (2 ^ (s + 1) - 1) := by
        have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        rw [hU_decomp, pow_succ' 2 s, pow_succ' 2 idx, mul_assoc]
        omega
      have hlow_lt : 2 ^ (s + 1) - 1 < 2 ^ (idx + 1) :=
        lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos (s + 1)) (by decide))
          (Nat.pow_le_pow_right (by decide) (by omega))
      have htop_bit : (2 * U - 1).testBit idx = false := by
        rw [htop_decomp, Nat.testBit_two_pow_mul_add r hlow_lt idx]
        simp [idx, Nat.testBit_two_pow_sub_one]
      exact Bool.false_ne_true (htop_bit ▸ hodd idx hU_bit)
  · rintro ⟨s, rfl⟩
    rw [odd_choose_iff_testBit_imp]
    intro i hi
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi
    rw [← hi, ← pow_succ', Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact Nat.lt_succ_self s

/-! ### Guard-Band Radix Masking and Coordinate Unpacking -/
/-- Kronecker radix exponent `(d + 1) ^ j` attached to coordinate `j : Fin m`. -/
def kroneckerWeight {m : ℕ} (d : ℕ) (j : Fin m) : ℕ := (d + 1) ^ (j : ℕ)

/-- Unfolding simp lemma for `KroneckerMasking.kroneckerWeight`. -/
@[scoped simp] theorem kroneckerWeight_apply {m : ℕ} (d : ℕ) (j : Fin m) :
    kroneckerWeight d j = (d + 1) ^ (j : ℕ) := by rfl

/-- For `1 ≤ d`, the Kronecker weights `(d + 1) ^ j` are strictly increasing in `j`. -/
theorem strictMono_kroneckerWeight {m d : ℕ} (hd : 1 ≤ d) :
    StrictMono (kroneckerWeight (m := m) d) := fun _ _ hij ↦ Nat.pow_lt_pow_right (by omega) hij

/-- Guard-band binary radix mask `∑ j : Fin m, (U - 1) * (U ^ (d + 3)) ^ ((d + 1) ^ j)`. -/
def radixMask (d m U : ℕ) : ℕ := ∑ j : Fin m, (U - 1) * (U ^ (d + 3)) ^ kroneckerWeight d j

/-- At zero arity `m = 0`, `radixMask` vanishes. -/
@[scoped simp] theorem radixMask_zero_arity (d U : ℕ) : radixMask d 0 U = 0 := by simp [radixMask]

/-- Base-`Q` coordinate extractor at Kronecker weight `kroneckerWeight d j`. -/
def extractCoord {m : ℕ} (d Q W₀ : ℕ) (j : Fin m) : ℕ := (W₀ / Q ^ kroneckerWeight d j) % Q

private lemma sparseWeightedSum_lt_pow {B m : ℕ} (hB : 2 ≤ B) :
    ∀ (e : Fin m → ℕ), StrictMono e → ∀ {E : ℕ}, (∀ i : Fin m, e i < E) →
      ∀ {x : Fin m → ℕ}, (∀ i : Fin m, x i < B) → ∑ i : Fin m, x i * B ^ e i < B ^ E := by
  induction m with
  | zero => exact fun _ _ E _ _ _ ↦ by simpa using Nat.pow_pos (a := B) (n := E) (by omega)
  | succ k ih =>
    intro e he E hE x hx
    set last : Fin (k + 1) := Fin.last k
    rw [Fin.sum_univ_castSucc]
    have hprefix : ∑ i : Fin k, x i.castSucc * B ^ e i.castSucc < B ^ e last :=
      ih (fun i ↦ e i.castSucc) (fun _ _ hab ↦ he (Fin.castSucc_lt_castSucc_iff.mpr hab))
        (fun i ↦ he (Fin.castSucc_lt_last i)) (fun i ↦ hx i.castSucc)
    have hlast_le : x last * B ^ e last ≤ (B - 1) * B ^ e last :=
      Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hx last))
    have hstep_pow : B ^ e last + (B - 1) * B ^ e last = B ^ (e last + 1) := by
      rw [pow_succ', add_comm, ← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    have hpow_le : B ^ (e last + 1) ≤ B ^ E :=
      Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt (hE last))
    dsimp only [last] at hprefix hlast_le hstep_pow hpow_le ⊢
    omega

private lemma sparseWeightedSum_div_mod {B m : ℕ} (hB : 2 ≤ B) :
    ∀ (e : Fin m → ℕ), StrictMono e → ∀ {x : Fin m → ℕ}, (∀ i : Fin m, x i < B) →
      ∀ (j : Fin m), ((∑ i : Fin m, x i * B ^ e i) / B ^ e j) % B = x j := by
  induction m with
  | zero => exact fun _ _ _ _ j ↦ Fin.elim0 j
  | succ k ih =>
    intro e he x hx j
    rw [Fin.sum_univ_castSucc]
    set last : Fin (k + 1) := Fin.last k
    set S : ℕ := ∑ i : Fin k, x i.castSucc * B ^ e i.castSucc
    refine Fin.lastCases ?_ ?_ j
    · have hS_lt := sparseWeightedSum_lt_pow hB (fun i ↦ e i.castSucc)
        (fun _ _ hab ↦ he (Fin.castSucc_lt_castSucc_iff.mpr hab))
        (fun i ↦ he (Fin.castSucc_lt_last i)) (fun i ↦ hx i.castSucc)
      rw [Nat.add_mul_div_right S (x last) (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hS_lt,
        zero_add, Nat.mod_eq_of_lt (hx last)]
    · intro j₀
      have he_lt : e j₀.castSucc < e last := he (Fin.castSucc_lt_last j₀)
      have hpow_eq : B ^ e last = B ^ (e j₀.castSucc + 1) * B ^ (e last - (e j₀.castSucc + 1)) := by
        rw [← pow_add]
        congr 1
        omega
      have hterm : x last * B ^ e last =
          (x last * B ^ (e last - (e j₀.castSucc + 1)) * B) * B ^ e j₀.castSucc := by
        rw [hpow_eq, pow_succ]
        ring
      rw [hterm, Nat.add_mul_div_right S _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_right]
      exact ih (fun i ↦ e i.castSucc) (fun _ _ hab ↦ he (Fin.castSucc_lt_castSucc_iff.mpr hab))
        (fun i ↦ hx i.castSucc) j₀

/-- `extractCoord` recovers each `x j < Q` from its Kronecker-weighted sum for `1 ≤ d`, `2 ≤ Q`. -/
theorem extractCoord_packedSum {m d Q : ℕ} (hd : 1 ≤ d) (hQ : 2 ≤ Q)
    {x : Fin m → ℕ} (hx : ∀ j : Fin m, x j < Q) (j : Fin m) :
    extractCoord d Q (∑ i : Fin m, x i * Q ^ kroneckerWeight d i) j = x j :=
  sparseWeightedSum_div_mod hQ (kroneckerWeight d) (strictMono_kroneckerWeight hd) hx j

/-- **Packed Coordinate Uniqueness**: bounded assignments `< U` with equal base-`Q` sums agree. -/
theorem packedSum_inj {m d U Q : ℕ} (hd : 1 ≤ d) (hU : 2 ≤ U) (hUQ : U ≤ Q)
    {x y : Fin m → ℕ} (hx : ∀ j : Fin m, x j < U) (hy : ∀ j : Fin m, y j < U)
    (hsum : ∑ j : Fin m, x j * Q ^ kroneckerWeight d j =
      ∑ j : Fin m, y j * Q ^ kroneckerWeight d j) : x = y := by
  have hQ : 2 ≤ Q := le_trans hU hUQ
  funext j
  rw [← extractCoord_packedSum hd hQ (fun i ↦ lt_of_lt_of_le (hx i) hUQ) j, hsum,
    extractCoord_packedSum hd hQ (fun i ↦ lt_of_lt_of_le (hy i) hUQ) j]

private lemma odd_choose_block_split {L H s B W₀ : ℕ} (hL : L < 2 ^ B) (hH_eq : H = 2 ^ s - 1) :
    Odd ((L + H * 2 ^ B).choose W₀) ↔ Odd (L.choose (W₀ % 2 ^ B)) ∧ W₀ / 2 ^ B < 2 ^ s := by
  have hcomm : L + H * 2 ^ B = 2 ^ B * H + L := by ring
  rw [hcomm, odd_choose_iff_testBit_imp, odd_choose_iff_testBit_imp,
    ← odd_choose_two_pow_sub_one_iff, odd_choose_iff_testBit_imp, ← hH_eq]
  refine ⟨fun hall ↦ ⟨fun i hi ↦ ?_, fun r hr ↦ ?_⟩, fun ⟨hlow, hhigh⟩ i hi ↦ ?_⟩
  · rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
    have hM := hall i hi.2
    rw [Nat.testBit_two_pow_mul_add H hL i] at hM
    simpa [hi.1] using hM
  · rw [Nat.testBit_div_two_pow] at hr
    have hM := hall (r + B) hr
    have hnot : ¬ r + B < B := by omega
    rw [Nat.testBit_two_pow_mul_add H hL (r + B)] at hM
    simpa [hnot] using hM
  · rw [Nat.testBit_two_pow_mul_add H hL i]
    split_ifs with hiB
    · refine hlow i ?_
      rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hiB, hi⟩
    · refine hhigh (i - B) ?_
      rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel (Nat.le_of_not_lt hiB)]
      exact hi

private lemma maskBlockSum_lt_two_pow (s : ℕ) {m : ℕ} :
    ∀ (b : Fin m → ℕ), (∀ i j : Fin m, i < j → b i + s ≤ b j) →
      ∀ {E : ℕ}, (∀ i : Fin m, b i + s ≤ E) → ∑ i : Fin m, (2 ^ s - 1) * 2 ^ b i < 2 ^ E := by
  induction m with
  | zero => exact fun _ _ _ _ ↦ by simp
  | succ k ih =>
    intro b hgap E hE
    set last : Fin (k + 1) := Fin.last k
    rw [Fin.sum_univ_castSucc]
    have hprefix : ∑ i : Fin k, (2 ^ s - 1) * 2 ^ b i.castSucc < 2 ^ b last :=
      ih (fun i ↦ b i.castSucc)
        (fun i j hij ↦ hgap i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
        (fun i ↦ hgap i.castSucc last (Fin.castSucc_lt_last i))
    have hstep : 2 ^ b last + (2 ^ s - 1) * 2 ^ b last = 2 ^ (b last + s) := by
      rw [add_comm (b last), pow_add, add_comm, ← Nat.add_one_mul,
        Nat.sub_add_cancel Nat.one_le_two_pow]
    have hpow_le : 2 ^ (b last + s) ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (hE last)
    dsimp only [last] at hprefix hstep hpow_le ⊢
    omega

private lemma odd_choose_maskBlockSum_iff (s : ℕ) {m : ℕ} :
    ∀ (b : Fin m → ℕ), (∀ i j : Fin m, i < j → b i + s ≤ b j) → ∀ (W₀ : ℕ),
      Odd ((∑ j : Fin m, (2 ^ s - 1) * 2 ^ b j).choose W₀) ↔
        ∃ x : Fin m → ℕ, (∀ j : Fin m, x j < 2 ^ s) ∧ W₀ = ∑ j : Fin m, x j * 2 ^ b j := by
  induction m with
  | zero =>
    intro _ _ W₀
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    refine ⟨fun hodd ↦ ⟨Fin.elim0, fun j ↦ Fin.elim0 j, ?_⟩, ?_⟩
    · have hle := odd_choose_le hodd
      omega
    · rintro ⟨_, _, rfl⟩
      simp
  | succ k ih =>
    intro b hgap W₀
    rw [Fin.sum_univ_castSucc]
    set last : Fin (k + 1) := Fin.last k
    have hL_lt := maskBlockSum_lt_two_pow s (fun i ↦ b i.castSucc)
      (fun i j hij ↦ hgap i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
      (fun i ↦ hgap i.castSucc last (Fin.castSucc_lt_last i))
    rw [odd_choose_block_split hL_lt rfl, ih (fun i ↦ b i.castSucc)
      (fun i j hij ↦ hgap i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
      (W₀ % 2 ^ b last)]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x', hx'_lt, hx'_eq⟩, hdiv_lt⟩
      refine ⟨Fin.snoc x' (W₀ / 2 ^ b last),
        fun j ↦ Fin.lastCases (by simpa using hdiv_lt) (fun i ↦ by simpa using hx'_lt i) j, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, ← hx'_eq]
      conv_lhs => rw [← Nat.div_add_mod W₀ (2 ^ b last)]
      ring
    · rintro ⟨x, hx_lt, rfl⟩
      have hsub_lt : ∑ i : Fin k, x i.castSucc * 2 ^ b i.castSucc < 2 ^ b last := by
        refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ ?_) hL_lt
        exact Nat.le_sub_one_of_lt (hx_lt i.castSucc)
      rw [Fin.sum_univ_castSucc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos (b last)), Nat.div_eq_of_lt hsub_lt, zero_add]
      exact ⟨⟨fun i ↦ x i.castSucc, fun i ↦ hx_lt i.castSucc, rfl⟩, hx_lt last⟩

/-- **Guard-Band Radix Unpacking**: `radixMask` oddness unpacks coordinates `x j < 2 ^ s`. -/
theorem odd_choose_radixMask_iff {m d s W₀ : ℕ} (hd : 1 ≤ d) :
    Odd ((radixMask d m (2 ^ s)).choose W₀) ↔ ∃ x : Fin m → ℕ, (∀ j : Fin m, x j < 2 ^ s) ∧
        W₀ = ∑ j : Fin m, x j * ((2 ^ s) ^ (d + 3)) ^ kroneckerWeight d j := by
  set b : Fin m → ℕ := fun j ↦ s * (d + 3) * kroneckerWeight d j
  have hb_pow : ∀ j : Fin m, ((2 ^ s) ^ (d + 3)) ^ kroneckerWeight d j = 2 ^ b j := fun j ↦ by
    simp only [b, ← pow_mul]
  have hmask_eq : radixMask d m (2 ^ s) = ∑ j : Fin m, (2 ^ s - 1) * 2 ^ b j := by
    simp only [radixMask, hb_pow]
  have hgap : ∀ i j : Fin m, i < j → b i + s ≤ b j := fun i j hij ↦ by
    have hw_le := Nat.succ_le_of_lt (strictMono_kroneckerWeight hd hij)
    have hs_le : s ≤ s * (d + 3) := by simpa using Nat.mul_le_mul_left s (by omega : 1 ≤ d + 3)
    calc
      b i + s ≤ s * (d + 3) * kroneckerWeight d i + s * (d + 3) := Nat.add_le_add_left hs_le _
      _ = s * (d + 3) * (kroneckerWeight d i + 1) := by ring
      _ ≤ s * (d + 3) * kroneckerWeight d j := Nat.mul_le_mul_left _ hw_le
  rw [hmask_eq, odd_choose_maskBlockSum_iff s b hgap W₀]
  simp only [hb_pow]

/-! ### Part 2: Kronecker Multinomial Convolution and Middle-Coefficient Extraction -/
/-- Target exponent `(d + 1) ^ m` of Kronecker substitution in arity `m` and degree bound `d`. -/
def kroneckerTarget (d m : ℕ) : ℕ := (d + 1) ^ m

/-- At arity `0`, `kroneckerTarget d 0 = 1`. -/
@[scoped simp] theorem kroneckerTarget_zero_right (d : ℕ) : kroneckerTarget d 0 = 1 := by
  simp [kroneckerTarget]

/-- `kroneckerTarget d m = (d + 1) ^ m` is strictly positive for all `d, m : ℕ`. -/
theorem kroneckerTarget_pos (d m : ℕ) : 0 < kroneckerTarget d m := Nat.pow_pos (Nat.succ_pos d)

/-- Base-`(d + 1)` Kronecker index `∑ j : Fin m, μ j * (d + 1) ^ j` of a multi-index `μ`. -/
def kroneckerIndex {m : ℕ} (d : ℕ) (μ : Fin m → ℕ) : ℕ := ∑ j : Fin m, μ j * kroneckerWeight d j

/-- The zero multi-index has Kronecker index `0`. -/
@[scoped simp] theorem kroneckerIndex_zero {m : ℕ} (d : ℕ) :
    kroneckerIndex d (0 : Fin m → ℕ) = 0 := by simp [kroneckerIndex]

/-- Every multi-index `μ ≤ d` has Kronecker index strictly below `(d + 1) ^ m`. -/
theorem kroneckerIndex_lt_target {m d : ℕ} {μ : Fin m → ℕ} (hμ : ∀ j : Fin m, μ j ≤ d) :
    kroneckerIndex d μ < kroneckerTarget d m := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hμ0 : μ = 0 := funext fun j ↦ Nat.le_zero.mp (hμ j)
    rw [hμ0, kroneckerIndex_zero]
    exact kroneckerTarget_pos 0 m
  · exact sparseWeightedSum_lt_pow (by omega : 2 ≤ d + 1) (fun j : Fin m ↦ (j : ℕ))
      (fun _ _ hij ↦ hij) (fun j ↦ j.isLt) (fun j ↦ Nat.lt_succ_of_le (hμ j))

/-- **Injectivity of Kronecker Substitution**: bounded multi-indices with equal index coincide. -/
theorem kroneckerIndex_inj {m d : ℕ} {μ₁ μ₂ : Fin m → ℕ}
    (h₁ : ∀ j : Fin m, μ₁ j ≤ d) (h₂ : ∀ j : Fin m, μ₂ j ≤ d)
    (heq : kroneckerIndex d μ₁ = kroneckerIndex d μ₂) : μ₁ = μ₂ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact funext fun j ↦ (Nat.le_zero.mp (h₁ j)).trans (Nat.le_zero.mp (h₂ j)).symm
  · funext j
    have hd2 : 2 ≤ d + 1 := by omega
    have hm_mono : StrictMono (fun i : Fin m ↦ (i : ℕ)) := fun _ _ hij ↦ hij
    rw [← sparseWeightedSum_div_mod hd2 _ hm_mono (fun i ↦ Nat.lt_succ_of_le (h₁ i)) j,
      ← sparseWeightedSum_div_mod hd2 _ hm_mono (fun i ↦ Nat.lt_succ_of_le (h₂ i)) j]
    exact congrArg (fun S ↦ (S / (d + 1) ^ (j : ℕ)) % (d + 1)) heq

/-- Factorial denominator `(d - ∑ j, μ j)! * ∏ j, (μ j)!` clearing multinomial denominators. -/
def multinomCofactor {m : ℕ} (d : ℕ) (μ : Fin m → ℕ) : ℕ :=
  (d - ∑ j : Fin m, μ j).factorial * ∏ j : Fin m, (μ j).factorial

/-- Multinomial coefficient `d! / ((d - ∑ j, μ j)! * ∏ j, (μ j)!)` for `(1 + ∑ j, y j) ^ d`. -/
def multinomWeight {m : ℕ} (d : ℕ) (μ : Fin m → ℕ) : ℕ :=
  d.factorial / ((d - ∑ j : Fin m, μ j).factorial * ∏ j : Fin m, (μ j).factorial)

/-- At `μ = 0`, `multinomCofactor d 0 = d!`. -/
@[scoped simp] theorem multinomCofactor_zero {m : ℕ} (d : ℕ) :
    multinomCofactor d (0 : Fin m → ℕ) = d.factorial := by simp [multinomCofactor]

/-- At `μ = 0`, `multinomWeight d 0 = 1`. -/
@[scoped simp]
theorem multinomWeight_zero {m : ℕ} (d : ℕ) : multinomWeight d (0 : Fin m → ℕ) = 1 := by
  simp [multinomWeight, Nat.div_self (Nat.factorial_pos d)]

private lemma multinomCofactor_pos {m : ℕ} (d : ℕ) (μ : Fin m → ℕ) : 0 < multinomCofactor d μ :=
  Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun j _ ↦ Nat.factorial_pos (μ j))

private lemma multinomCofactor_dvd_factorial :
    ∀ {m d : ℕ} {μ : Fin m → ℕ}, (∑ j : Fin m, μ j) ≤ d → multinomCofactor d μ ∣ d.factorial
  | 0, _, _, _ => by simp [multinomCofactor]
  | k + 1, d, μ, hμ => by
    set r : ℕ := μ (Fin.last k)
    set μ' : Fin k → ℕ := fun j ↦ μ j.castSucc
    have hsum_split : (∑ j : Fin (k + 1), μ j) = (∑ j : Fin k, μ' j) + r := Fin.sum_univ_castSucc μ
    have hr_le : r ≤ d := by omega
    have hcof_eq : multinomCofactor d μ = multinomCofactor (d - r) μ' * r.factorial := by
      unfold multinomCofactor
      have hsub_eq : d - r - ∑ j : Fin k, μ' j = d - ∑ j : Fin (k + 1), μ j := by omega
      rw [hsub_eq, Fin.prod_univ_castSucc fun j ↦ (μ j).factorial]
      ring
    have hdvd1 : multinomCofactor d μ ∣ (d - r).factorial * r.factorial := by
      rw [hcof_eq]
      exact mul_dvd_mul_right (multinomCofactor_dvd_factorial (by omega)) r.factorial
    have hchoose_fac := Nat.choose_mul_factorial_mul_factorial hr_le
    exact dvd_trans hdvd1 ⟨d.choose r, by linarith⟩

/-- When `∑ j, μ j ≤ d`, `multinomWeight d μ * multinomCofactor d μ = d!`. -/
theorem multinomWeight_mul_cofactor {m d : ℕ} {μ : Fin m → ℕ} (hμ : (∑ j : Fin m, μ j) ≤ d) :
    multinomWeight d μ * multinomCofactor d μ = d.factorial :=
  Nat.div_mul_cancel (multinomCofactor_dvd_factorial hμ)

private lemma choose_mul_multinomWeight_eq_snoc {k d r : ℕ} {μ' : Fin k → ℕ}
    (hsum : (∑ j : Fin k, μ' j) + r ≤ d) :
    d.choose r * multinomWeight (d - r) μ' = multinomWeight d (Fin.snoc μ' r) := by
  have hr_le : r ≤ d := by omega
  have hsnoc_sum : (∑ j : Fin (k + 1), Fin.snoc μ' r j) = (∑ j : Fin k, μ' j) + r := by
    rw [Fin.sum_univ_castSucc]
    simp
  have hcof_snoc :
      multinomCofactor d (Fin.snoc μ' r) = multinomCofactor (d - r) μ' * r.factorial := by
    unfold multinomCofactor
    rw [hsnoc_sum, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hsub : d - ((∑ j : Fin k, μ' j) + r) = d - r - ∑ j : Fin k, μ' j := by omega
    rw [hsub]
    ring
  apply Nat.eq_of_mul_eq_mul_right (multinomCofactor_pos d _)
  rw [multinomWeight_mul_cofactor (by omega), hcof_snoc]
  calc
    d.choose r * multinomWeight (d - r) μ' * (multinomCofactor (d - r) μ' * r.factorial)
      = d.choose r * (multinomWeight (d - r) μ' * multinomCofactor (d - r) μ') * r.factorial := by
        ring
    _ = d.choose r * r.factorial * (d - r).factorial := by
        rw [multinomWeight_mul_cofactor (by omega)]
        ring
    _ = d.factorial := Nat.choose_mul_factorial_mul_factorial hr_le

private def boundedMultiIndices (m d : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (d + 1)).filter fun μ ↦ (∑ j : Fin m, μ j) ≤ d

private lemma mem_boundedMultiIndices_iff {m d : ℕ} {μ : Fin m → ℕ} :
    μ ∈ boundedMultiIndices m d ↔ (∑ j : Fin m, μ j) ≤ d := by
  simp only [boundedMultiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun hle ↦ ⟨fun j ↦ ?_, hle⟩⟩
  have hj_le := Finset.single_le_sum (f := μ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- **Inhomogeneous Multinomial Identity** for `(1 + ∑ j : Fin m, y j) ^ d` over any `CommRing`. -/
theorem one_add_sum_pow_eq {R : Type*} [CommRing R] {m : ℕ} (d : ℕ) (y : Fin m → R) :
    (1 + ∑ j : Fin m, y j) ^ d =
      ∑ μ ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.range (d + 1)).filter
          (fun μ ↦ (∑ j : Fin m, μ j) ≤ d),
        (multinomWeight d μ : R) * ∏ j : Fin m, (y j) ^ (μ j) := by
  change (1 + ∑ j : Fin m, y j) ^ d =
    ∑ μ ∈ boundedMultiIndices m d, (multinomWeight d μ : R) * ∏ j : Fin m, (y j) ^ (μ j)
  induction m generalizing d with
  | zero =>
    have hset : boundedMultiIndices 0 d = {0} := by
      ext μ
      rw [mem_boundedMultiIndices_iff, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun j ↦ Fin.elim0 j, fun h ↦ by simp [h]⟩
    rw [hset, Finset.sum_singleton, multinomWeight_zero]
    simp
  | succ k ih =>
    set last : Fin (k + 1) := Fin.last k
    set y' : Fin k → R := fun j ↦ y j.castSucc
    have hsplit : 1 + (∑ j : Fin (k + 1), y j) = (1 + ∑ j : Fin k, y' j) + y last := by
      rw [Fin.sum_univ_castSucc]
      simp only [y']
      ring
    rw [hsplit, add_pow]
    have hterm : ∀ r ∈ Finset.range (d + 1),
        (1 + ∑ j : Fin k, y' j) ^ r * y last ^ (d - r) * (d.choose r : R) =
          ∑ μ' ∈ boundedMultiIndices k r, (multinomWeight d (Fin.snoc μ' (d - r)) : R) *
              ∏ j : Fin (k + 1), y j ^ (Fin.snoc μ' (d - r) j) := by
      intro r hr
      have hr_le : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [ih r y', Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ' hμ' ↦ ?_
      have hμ'_le : (∑ j : Fin k, μ' j) ≤ r := mem_boundedMultiIndices_iff.mp hμ'
      have hsub_eq : d - (d - r) = r := by omega
      have hweight_nat := choose_mul_multinomWeight_eq_snoc (d := d) (r := d - r) (μ' := μ')
        (by omega)
      rw [hsub_eq, Nat.choose_symm hr_le] at hweight_nat
      have hweight_cast : (d.choose r : R) * (multinomWeight r μ' : R) =
          (multinomWeight d (Fin.snoc μ' (d - r)) : R) := by rw [← Nat.cast_mul, hweight_nat]
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, y']
      calc
        (multinomWeight r μ' : R) * (∏ j : Fin k, y j.castSucc ^ μ' j) *
            y last ^ (d - r) * (d.choose r : R)
          = ((d.choose r : R) * (multinomWeight r μ' : R)) *
              ((∏ j : Fin k, y j.castSucc ^ μ' j) * y last ^ (d - r)) := by ring
        _ = (multinomWeight d (Fin.snoc μ' (d - r)) : R) *
              ((∏ j : Fin k, y j.castSucc ^ μ' j) * y last ^ (d - r)) := by rw [hweight_cast]
    have hsigma := (Finset.sum_sigma (Finset.range (d + 1)) (fun r ↦ boundedMultiIndices k r)
      (fun p ↦ (multinomWeight d (Fin.snoc p.2 (d - p.1)) : R) *
        ∏ j : Fin (k + 1), y j ^ (Fin.snoc p.2 (d - p.1) j))).symm
    rw [Finset.sum_congr rfl hterm, hsigma]
    refine Finset.sum_nbij'
      (fun p : Σ r : ℕ, Fin k → ℕ ↦ Fin.snoc p.2 (d - p.1))
      (fun μ : Fin (k + 1) → ℕ ↦ ⟨d - μ last, fun j ↦ μ j.castSucc⟩) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rw [Finset.mem_sigma] at hp
      have hr_le : p.1 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp.1)
      have hμ'_le : (∑ j : Fin k, p.2 j) ≤ p.1 := mem_boundedMultiIndices_iff.mp hp.2
      rw [mem_boundedMultiIndices_iff, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
    · intro μ hμ
      have hμ_le : (∑ j : Fin (k + 1), μ j) ≤ d := mem_boundedMultiIndices_iff.mp hμ
      have hsplit_sum := Fin.sum_univ_castSucc μ
      rw [Finset.mem_sigma, Finset.mem_range, mem_boundedMultiIndices_iff]
      dsimp only [last] at hsplit_sum ⊢
      omega
    · intro p hp
      rw [Finset.mem_sigma] at hp
      have hr_le : p.1 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp.1)
      refine Sigma.ext ?_ (heq_of_eq ?_)
      · dsimp only [last]
        rw [Fin.snoc_last]
        omega
      · funext j
        dsimp only
        exact Fin.snoc_castSucc _ _ j
    · intro μ hμ
      have hμ_le : (∑ j : Fin (k + 1), μ j) ≤ d := mem_boundedMultiIndices_iff.mp hμ
      have hsplit_sum := Fin.sum_univ_castSucc μ
      funext j
      refine Fin.lastCases ?_ (fun i ↦ Fin.snoc_castSucc _ _ i) j
      dsimp only [last] at hsplit_sum ⊢
      rw [Fin.snoc_last]
      omega

/-! ### Dual Kronecker Convolution over `Polynomial ℤ` and `MvPolynomial` -/
/-- Specializes the parameter variable `Sum.inl 0` of `P` at `a : ℤ`. -/
noncomputable def substParam {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) :
    MvPolynomial (Fin m) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim (fun _ ↦ MvPolynomial.C a) MvPolynomial.X) P

/-- Evaluating `substParam P a` at `x` agrees with evaluating `P` at `Sum.elim ![a] x`. -/
@[scoped simp]
theorem eval_substParam {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) (x : Fin m → ℤ) :
    MvPolynomial.eval x (substParam P a) = MvPolynomial.eval (Sum.elim ![a] x) P := by
  unfold substParam
  change ((MvPolynomial.eval x).comp
    (MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim (fun _ ↦ MvPolynomial.C a) MvPolynomial.X))) P =
    MvPolynomial.eval (Sum.elim ![a] x) P
  congr 1
  apply MvPolynomial.ringHom_ext'
  · ext r
    simp
  · rintro (i | j)
    · rw [Fin.eq_zero i]
      simp
    · simp

private lemma substParam_eq_sum_support {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) :
    substParam P a = ∑ c ∈ P.support,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ c (Sum.inr j))
        (P.coeff c * a ^ c (Sum.inl 0)) := by
  unfold substParam
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  have hprod : (c.prod fun s e ↦
        (Sum.elim (fun _ : Fin 1 ↦ MvPolynomial.C (σ := Fin m) a) MvPolynomial.X s) ^ e) =
      MvPolynomial.C (a ^ c (Sum.inl 0)) *
        ∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) ℤ) ^ c (Sum.inr j) := by
    rw [Finsupp.prod_of_support_subset c (Finset.subset_univ c.support) _ (fun _ _ ↦ pow_zero _),
      Fintype.prod_sum_type, Fin.prod_univ_one]
    simp
  set tailFs : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ c (Sum.inr j)
  have hmon : (∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) ℤ) ^ c (Sum.inr j)) =
      MvPolynomial.monomial tailFs 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_of_support_subset tailFs (Finset.subset_univ tailFs.support) _
        (fun _ _ ↦ pow_zero _)]
    rfl
  rw [hprod, hmon, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one]

/-- Specializing the parameter variable cannot increase `MvPolynomial.totalDegree`. -/
theorem totalDegree_substParam_le {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) :
    (substParam P a).totalDegree ≤ P.totalDegree := by
  rw [substParam_eq_sum_support]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro c hc
  set tailFs : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ c (Sum.inr j)
  have hmon_le :
      (MvPolynomial.monomial tailFs (P.coeff c * a ^ c (Sum.inl 0))).totalDegree ≤
        tailFs.sum fun _ e ↦ e := MvPolynomial.totalDegree_monomial_le tailFs _
  have htail_sum : (tailFs.sum fun _ e ↦ e) = ∑ j : Fin m, c (Sum.inr j) :=
    Finsupp.equivFunOnFinite_symm_sum _
  have hc_deg := MvPolynomial.le_totalDegree hc
  have h1 := Finsupp.equivFunOnFinite_symm_sum (f := (c : Fin 1 ⊕ Fin m → ℕ))
  rw [Finsupp.equivFunOnFinite_symm_coe] at h1
  rw [h1, Fintype.sum_sum_type, Fin.sum_univ_one] at hc_deg
  omega

private lemma sum_finsupp_le_of_mem_support {m d : ℕ} {Q_mv : MvPolynomial (Fin m) ℤ}
    (hdeg : Q_mv.totalDegree ≤ d) {μ : Fin m →₀ ℕ} (hμ : μ ∈ Q_mv.support) :
    (∑ j : Fin m, μ j) ≤ d := by
  have h1 := Finsupp.equivFunOnFinite_symm_sum (f := (μ : Fin m → ℕ))
  rw [Finsupp.equivFunOnFinite_symm_coe] at h1
  exact h1 ▸ le_trans (MvPolynomial.le_totalDegree hμ) hdeg

/-- Univariate dual Kronecker kernel polynomial over `ℤ`. -/
noncomputable def dualKernelPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) :
    Polynomial ℤ :=
  ∑ μ ∈ (substParam P a).support,
    Polynomial.C ((substParam P a).coeff μ * (multinomCofactor P.totalDegree μ : ℤ)) *
      Polynomial.X ^ (kroneckerTarget P.totalDegree m - kroneckerIndex P.totalDegree μ)

/-- Formal Kronecker convolution series pairing `dualKernelPoly P a` with the `x`-radix power. -/
noncomputable def convSeries {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ)
    (x : Fin m → ℤ) : Polynomial ℤ :=
  dualKernelPoly P a *
    (1 + ∑ j : Fin m, Polynomial.C (x j) * Polynomial.X ^ kroneckerWeight P.totalDegree j) ^
      P.totalDegree

private lemma prod_C_mul_X_pow {m : ℕ} (d : ℕ) (x : Fin m → ℤ) (ν : Fin m → ℕ) :
    (∏ j : Fin m, (Polynomial.C (x j) * Polynomial.X ^ kroneckerWeight d j) ^ ν j) =
      Polynomial.C (∏ j : Fin m, x j ^ ν j) * Polynomial.X ^ kroneckerIndex d ν := by
  have h1 : (∏ j : Fin m, (Polynomial.C (x j) * Polynomial.X ^ kroneckerWeight d j) ^ ν j) =
      ∏ j : Fin m, (Polynomial.C (x j ^ ν j) * Polynomial.X ^ (ν j * kroneckerWeight d j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm (kroneckerWeight d j) (ν j)]
  rw [h1, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rfl

private lemma coeff_C_mul_X_pow_mul (a b : ℤ) (e₁ e₂ n : ℕ) :
    ((Polynomial.C a * Polynomial.X ^ e₁) * (Polynomial.C b * Polynomial.X ^ e₂)).coeff n =
      if n = e₁ + e₂ then a * b else 0 := by
  have hmul : (Polynomial.C a * Polynomial.X ^ e₁) * (Polynomial.C b * Polynomial.X ^ e₂) =
      Polynomial.C (a * b) * Polynomial.X ^ (e₁ + e₂) := by
    rw [mul_mul_mul_comm, ← Polynomial.C_mul, ← pow_add]
  rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs
  · exact mul_one _
  · exact mul_zero _

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (F : ι → Polynomial ℤ) (n : ℕ) :
    (∑ i ∈ s, F i).coeff n = ∑ i ∈ s, (F i).coeff n :=
  map_sum (Polynomial.lcoeff ℤ n) F s

/-- **Exact Middle-Coefficient Identity**: `(convSeries P a x).coeff N = d! * P(a, x)`. -/
theorem coeff_target_convSeries {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ)
    (x : Fin m → ℤ) :
    (convSeries P a x).coeff (kroneckerTarget P.totalDegree m) =
      (P.totalDegree.factorial : ℤ) * MvPolynomial.eval (Sum.elim ![a] x) P := by
  set d : ℕ := P.totalDegree
  set N : ℕ := kroneckerTarget d m
  set P_a : MvPolynomial (Fin m) ℤ := substParam P a
  have hdeg_a : P_a.totalDegree ≤ d := totalDegree_substParam_le P a
  unfold convSeries dualKernelPoly
  rw [one_add_sum_pow_eq (R := Polynomial ℤ) d
    (fun j ↦ Polynomial.C (x j) * Polynomial.X ^ kroneckerWeight d j)]
  set K_term : (Fin m →₀ ℕ) → Polynomial ℤ := fun μ ↦
    Polynomial.C (P_a.coeff μ * (multinomCofactor d μ : ℤ)) *
      Polynomial.X ^ (N - kroneckerIndex d μ)
  set T_term : (Fin m → ℕ) → Polynomial ℤ := fun ν ↦
    Polynomial.C ((multinomWeight d ν : ℤ) * ∏ j : Fin m, x j ^ ν j) *
      Polynomial.X ^ kroneckerIndex d ν
  have hrhs_poly :
      (∑ ν ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.range (d + 1)).filter
          (fun ν ↦ (∑ j : Fin m, ν j) ≤ d),
        (multinomWeight d ν : Polynomial ℤ) *
          ∏ j : Fin m, (Polynomial.C (x j) * Polynomial.X ^ kroneckerWeight d j) ^ ν j) =
        ∑ ν ∈ boundedMultiIndices m d, T_term ν := by
    change (∑ ν ∈ boundedMultiIndices m d, _) = ∑ ν ∈ boundedMultiIndices m d, T_term ν
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp only [T_term, prod_C_mul_X_pow, ← Polynomial.C_eq_natCast, ← mul_assoc,
      ← Polynomial.C_mul]
  change ((∑ μ ∈ P_a.support, K_term μ) * _).coeff N = _
  rw [hrhs_poly, Finset.sum_mul_sum, poly_coeff_sum]
  have hinner : ∀ μ ∈ P_a.support, (∑ ν ∈ boundedMultiIndices m d, K_term μ * T_term ν).coeff N =
        (d.factorial : ℤ) * (P_a.coeff μ * ∏ j : Fin m, x j ^ μ j) := by
    intro μ hμ
    rw [poly_coeff_sum]
    have hμ_sum : (∑ j : Fin m, μ j) ≤ d := sum_finsupp_le_of_mem_support hdeg_a hμ
    have hμ_mem : (μ : Fin m → ℕ) ∈ boundedMultiIndices m d :=
      mem_boundedMultiIndices_iff.mpr hμ_sum
    have hμ_coord : ∀ j : Fin m, μ j ≤ d := fun j ↦
      le_trans (Finset.single_le_sum (f := (μ : Fin m → ℕ))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) hμ_sum
    have hidx_lt : kroneckerIndex d μ < N := kroneckerIndex_lt_target hμ_coord
    rw [Finset.sum_eq_single (μ : Fin m → ℕ)]
    · simp only [K_term, T_term, coeff_C_mul_X_pow_mul]
      have hexp : N - kroneckerIndex d μ + kroneckerIndex d μ = N := by omega
      rw [hexp]
      simp only [↓reduceIte]
      have hfac : (multinomCofactor d μ : ℤ) * (multinomWeight d μ : ℤ) = (d.factorial : ℤ) := by
        rw [mul_comm, ← Nat.cast_mul, multinomWeight_mul_cofactor hμ_sum]
      calc
        P_a.coeff μ * (multinomCofactor d μ : ℤ) *
            ((multinomWeight d μ : ℤ) * ∏ j : Fin m, x j ^ μ j)
          = ((multinomCofactor d μ : ℤ) * (multinomWeight d μ : ℤ)) *
              (P_a.coeff μ * ∏ j : Fin m, x j ^ μ j) := by ring
        _ = (d.factorial : ℤ) * (P_a.coeff μ * ∏ j : Fin m, x j ^ μ j) := by rw [hfac]
    · intro ν hν hne
      have hν_sum : (∑ j : Fin m, ν j) ≤ d := mem_boundedMultiIndices_iff.mp hν
      have hν_coord : ∀ j : Fin m, ν j ≤ d := fun j ↦ le_trans (Finset.single_le_sum (f := ν)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) hν_sum
      have hexp_ne : N ≠ N - kroneckerIndex d μ + kroneckerIndex d ν := fun heq_exp ↦
        hne (kroneckerIndex_inj hν_coord hμ_coord (by omega))
      simp only [K_term, T_term, coeff_C_mul_X_pow_mul, hexp_ne, ↓reduceIte]
    · exact fun hnot ↦ False.elim (hnot hμ_mem)
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← MvPolynomial.eval_eq', eval_substParam]

private lemma dualKernelPoly_eq_sum_support_orig {m : ℕ}
    (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) :
    dualKernelPoly P a = ∑ c ∈ P.support, Polynomial.C (P.coeff c * a ^ c (Sum.inl 0) *
        (multinomCofactor P.totalDegree (fun j ↦ c (Sum.inr j)) : ℤ)) *
        Polynomial.X ^ (kroneckerTarget P.totalDegree m -
          kroneckerIndex P.totalDegree (fun j ↦ c (Sum.inr j))) := by
  set d : ℕ := P.totalDegree
  set N : ℕ := kroneckerTarget d m
  set proj : (Fin 1 ⊕ Fin m →₀ ℕ) → (Fin m →₀ ℕ) :=
    fun c ↦ Finsupp.equivFunOnFinite.symm fun j ↦ c (Sum.inr j)
  set S : Finset (Fin m →₀ ℕ) := P.support.image proj
  have hsupp_sub : (substParam P a).support ⊆ S := fun μ hμ ↦ by
    rw [MvPolynomial.mem_support_iff, substParam_eq_sum_support, MvPolynomial.coeff_sum] at hμ
    by_contra hnot
    refine hμ (Finset.sum_eq_zero fun c hc ↦ ?_)
    have hne : proj c ≠ μ := fun heq ↦ hnot (heq ▸ Finset.mem_image_of_mem proj hc)
    rw [MvPolynomial.coeff_monomial]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h.symm)
  unfold dualKernelPoly
  rw [Finset.sum_subset hsupp_sub]
  · have hcoeff_expand : ∀ μ ∈ S,
        Polynomial.C ((substParam P a).coeff μ * (multinomCofactor d μ : ℤ)) *
            Polynomial.X ^ (N - kroneckerIndex d μ) =
          ∑ c ∈ P.support with proj c = μ, Polynomial.C (P.coeff c * a ^ c (Sum.inl 0) *
              (multinomCofactor d (fun j ↦ c (Sum.inr j)) : ℤ)) *
              Polynomial.X ^ (N - kroneckerIndex d (fun j ↦ c (Sum.inr j))) := fun μ _ ↦ by
      rw [substParam_eq_sum_support, MvPolynomial.coeff_sum]
      have hfilter : (∑ c ∈ P.support,
            (MvPolynomial.monomial (proj c) (P.coeff c * a ^ c (Sum.inl 0))).coeff μ) =
          ∑ c ∈ P.support with proj c = μ, P.coeff c * a ^ c (Sum.inl 0) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun c _ ↦
          (MvPolynomial.coeff_monomial _ _ _).trans (if_congr eq_comm rfl rfl)
      rw [hfilter, Finset.sum_mul, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have heq_fun : (μ : Fin m → ℕ) = fun j ↦ c (Sum.inr j) := by
        rw [← (Finset.mem_filter.mp hc).2]
        rfl
      rw [heq_fun]
    rw [Finset.sum_congr rfl hcoeff_expand]
    exact Finset.sum_fiberwise_of_maps_to (fun _ hc ↦ Finset.mem_image_of_mem proj hc) _
  · exact fun μ _ hnot ↦ by simp [MvPolynomial.notMem_support_iff.mp hnot]

/-! ### Polynomial $\ell^1$-Norm Bounds and Middle-Digit Quotient Criterion -/
private noncomputable def polyL1Norm (f : Polynomial ℤ) : ℤ := ∑ i ∈ f.support, |f.coeff i|

private lemma polyL1Norm_nonneg (f : Polynomial ℤ) : 0 ≤ polyL1Norm f :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_coeff_le_polyL1Norm (f : Polynomial ℤ) (r : ℕ) :
    |f.coeff r| ≤ polyL1Norm f := by
  by_cases hr : r ∈ f.support
  · exact Finset.single_le_sum (f := fun i ↦ |f.coeff i|) (fun _ _ ↦ abs_nonneg _) hr
  · rw [Polynomial.notMem_support_iff.mp hr, abs_zero]
    exact polyL1Norm_nonneg f

private lemma polyL1Norm_C_mul_X_pow (c : ℤ) (k : ℕ) :
    polyL1Norm (Polynomial.C c * Polynomial.X ^ k) ≤ |c| := by
  set g : Polynomial ℤ := Polynomial.C c * Polynomial.X ^ k
  have hsub : g.support ⊆ {k} := fun i hi ↦ by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hi
    rw [Finset.mem_singleton]
    by_contra hne
    exact hi (by simp [hne])
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _) ?_
  simp [g]

private lemma polyL1Norm_one_le : polyL1Norm 1 ≤ 1 := by
  have h1 : (1 : Polynomial ℤ) = Polynomial.C 1 * Polynomial.X ^ 0 := by simp
  rw [h1]
  simpa using polyL1Norm_C_mul_X_pow 1 0

private lemma polyL1Norm_add_le (f g : Polynomial ℤ) :
    polyL1Norm (f + g) ≤ polyL1Norm f + polyL1Norm g := by
  unfold polyL1Norm
  have hf : (∑ i ∈ f.support ∪ g.support, |f.coeff i|) = ∑ i ∈ f.support, |f.coeff i| :=
    (Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
      simp [Polynomial.notMem_support_iff.mp hi]).symm
  have hg : (∑ i ∈ f.support ∪ g.support, |g.coeff i|) = ∑ i ∈ g.support, |g.coeff i| :=
    (Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by
      simp [Polynomial.notMem_support_iff.mp hi]).symm
  calc
    (∑ i ∈ (f + g).support, |(f + g).coeff i|)
      ≤ ∑ i ∈ f.support ∪ g.support, |(f + g).coeff i| :=
        Finset.sum_le_sum_of_subset_of_nonneg Polynomial.support_add (fun _ _ _ ↦ abs_nonneg _)
    _ ≤ ∑ i ∈ f.support ∪ g.support, (|f.coeff i| + |g.coeff i|) :=
        Finset.sum_le_sum fun i _ ↦ Polynomial.coeff_add f g i ▸ abs_add_le _ _
    _ = (∑ i ∈ f.support, |f.coeff i|) + ∑ i ∈ g.support, |g.coeff i| := by
        rw [Finset.sum_add_distrib, hf, hg]

private lemma polyL1Norm_sum_le {ι : Type*} (s : Finset ι) (F : ι → Polynomial ℤ) :
    polyL1Norm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, polyL1Norm (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1Norm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (polyL1Norm_add_le _ _) (add_le_add_right ih _)

private lemma polyL1Norm_mul_le (f g : Polynomial ℤ) :
    polyL1Norm (f * g) ≤ polyL1Norm f * polyL1Norm g := by
  have hfg : f * g = ∑ i ∈ f.support, ∑ j ∈ g.support,
      Polynomial.C (f.coeff i * g.coeff j) * Polynomial.X ^ (i + j) := by
    conv_lhs => rw [f.as_sum_support_C_mul_X_pow, g.as_sum_support_C_mul_X_pow]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_mul_mul_comm, ← Polynomial.C_mul, ← pow_add]
  rw [hfg]
  conv_rhs => unfold polyL1Norm
  rw [Finset.sum_mul_sum]
  refine le_trans (polyL1Norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
  refine le_trans (polyL1Norm_sum_le _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
  exact (abs_mul (f.coeff i) (g.coeff j)) ▸ polyL1Norm_C_mul_X_pow _ _

private lemma polyL1Norm_pow_le (f : Polynomial ℤ) :
    ∀ d : ℕ, polyL1Norm (f ^ d) ≤ (polyL1Norm f) ^ d
  | 0 => by simpa using polyL1Norm_one_le
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact le_trans (polyL1Norm_mul_le _ _)
      (mul_le_mul_of_nonneg_right (polyL1Norm_pow_le f k) (polyL1Norm_nonneg f))

/-- Explicit univariate bound polynomial controlling the radix threshold for `P`. -/
noncomputable def radixBoundPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    MvPolynomial (Fin 1) ℤ :=
  MvPolynomial.C
    (8 * (1 + ∑ c ∈ P.support, |P.coeff c|) * (P.totalDegree.factorial : ℤ) *
      ((m : ℤ) + 1) ^ P.totalDegree) * ((MvPolynomial.X 0) ^ 2 + 1) ^ P.totalDegree

private lemma eval_radixBoundPoly_eq {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) :
    MvPolynomial.eval ![a] (radixBoundPoly P) =
      8 * (1 + ∑ c ∈ P.support, |P.coeff c|) * (P.totalDegree.factorial : ℤ) *
        ((m : ℤ) + 1) ^ P.totalDegree * (a ^ 2 + 1) ^ P.totalDegree := by simp [radixBoundPoly]

private lemma eight_le_eval_radixBoundPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) :
    8 ≤ MvPolynomial.eval ![a] (radixBoundPoly P) := by
  rw [eval_radixBoundPoly_eq]
  have hsum_nonneg : 0 ≤ ∑ c ∈ P.support, |P.coeff c| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1 : 1 ≤ 1 + ∑ c ∈ P.support, |P.coeff c| := by linarith
  have hfac : (1 : ℤ) ≤ (P.totalDegree.factorial : ℤ) := by
    exact_mod_cast Nat.factorial_pos P.totalDegree
  have hm_pos : (1 : ℤ) ≤ ((m : ℤ) + 1) ^ P.totalDegree := one_le_pow₀ (by linarith)
  have ha_pos : (1 : ℤ) ≤ (a ^ 2 + 1) ^ P.totalDegree := one_le_pow₀ (by nlinarith [sq_nonneg a])
  calc
    (8 : ℤ) = 8 * 1 * 1 * 1 * 1 := by ring
    _ ≤ 8 * (1 + ∑ c ∈ P.support, |P.coeff c|) * (P.totalDegree.factorial : ℤ) *
          ((m : ℤ) + 1) ^ P.totalDegree * (a ^ 2 + 1) ^ P.totalDegree := by gcongr

/-- At every integer parameter `a : ℤ`, `radixBoundPoly P` evaluates to at least `2`. -/
theorem two_le_eval_radixBoundPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) :
    2 ≤ MvPolynomial.eval ![a] (radixBoundPoly P) :=
  le_trans (by decide : (2 : ℤ) ≤ 8) (eight_le_eval_radixBoundPoly P a)

private lemma polyL1Norm_convSeries_mul_eight_le {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ)
    (a : ℤ) {U : ℕ} (hU : 1 ≤ U) {x : Fin m → ℤ} (hx : ∀ j : Fin m, |x j| ≤ (U : ℤ)) :
    8 * polyL1Norm (convSeries P a x) ≤
      MvPolynomial.eval ![a] (radixBoundPoly P) * (U : ℤ) ^ P.totalDegree := by
  set d : ℕ := P.totalDegree
  have hkernel : polyL1Norm (dualKernelPoly P a) ≤
      (1 + ∑ c ∈ P.support, |P.coeff c|) * (d.factorial : ℤ) * (a ^ 2 + 1) ^ d := by
    rw [dualKernelPoly_eq_sum_support_orig]
    have hterm : ∀ c ∈ P.support,
        |P.coeff c * a ^ c (Sum.inl 0) * (multinomCofactor d (fun j ↦ c (Sum.inr j)) : ℤ)| ≤
          |P.coeff c| * ((d.factorial : ℤ) * (a ^ 2 + 1) ^ d) := fun c hc ↦ by
      rw [abs_mul, abs_mul, abs_pow]
      have hc_deg := MvPolynomial.le_totalDegree hc
      have h1 := Finsupp.equivFunOnFinite_symm_sum (f := (c : Fin 1 ⊕ Fin m → ℕ))
      rw [Finsupp.equivFunOnFinite_symm_coe] at h1
      rw [h1, Fintype.sum_sum_type, Fin.sum_univ_one] at hc_deg
      have ha_abs : |a| ≤ a ^ 2 + 1 := by
        rcases abs_cases a with ⟨habs, _⟩ | ⟨habs, _⟩
        · nlinarith [sq_nonneg (a - 1)]
        · nlinarith [sq_nonneg (a + 1)]
      have ha_pow : |a| ^ c (Sum.inl 0) ≤ (a ^ 2 + 1) ^ d :=
        le_trans (pow_le_pow_left₀ (abs_nonneg a) ha_abs _)
          (pow_le_pow_right₀ (by nlinarith [sq_nonneg a]) (by omega))
      have hcof_abs : |(multinomCofactor d (fun j ↦ c (Sum.inr j)) : ℤ)| ≤ (d.factorial : ℤ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos d)
          (multinomCofactor_dvd_factorial (by omega))
      calc
        |P.coeff c| * |a| ^ c (Sum.inl 0) * |(multinomCofactor d (fun j ↦ c (Sum.inr j)) : ℤ)|
          ≤ |P.coeff c| * (a ^ 2 + 1) ^ d * (d.factorial : ℤ) := by gcongr
        _ = |P.coeff c| * ((d.factorial : ℤ) * (a ^ 2 + 1) ^ d) := by ring
    have hsum_le : polyL1Norm (∑ c ∈ P.support, Polynomial.C (P.coeff c * a ^ c (Sum.inl 0) *
          (multinomCofactor d (fun j ↦ c (Sum.inr j)) : ℤ)) *
          Polynomial.X ^ (kroneckerTarget d m - kroneckerIndex d (fun j ↦ c (Sum.inr j)))) ≤
        (∑ c ∈ P.support, |P.coeff c|) * ((d.factorial : ℤ) * (a ^ 2 + 1) ^ d) := by
      rw [Finset.sum_mul]
      exact le_trans (polyL1Norm_sum_le _ _) (Finset.sum_le_sum fun c hc ↦
        le_trans (polyL1Norm_C_mul_X_pow _ _) (hterm c hc))
    have hpos : 0 ≤ (d.factorial : ℤ) * (a ^ 2 + 1) ^ d :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by nlinarith [sq_nonneg a]) d)
    nlinarith
  have hbase :
      polyL1Norm (1 + ∑ j : Fin m, Polynomial.C (x j) * Polynomial.X ^ kroneckerWeight d j) ≤
        ((m : ℤ) + 1) * (U : ℤ) := by
    have hU_int : (1 : ℤ) ≤ (U : ℤ) := by exact_mod_cast hU
    have hsum_x : (∑ j : Fin m, |x j|) ≤ (m : ℤ) * (U : ℤ) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun j : Fin m ↦ |x j|) (U : ℤ)
        (fun j _ ↦ hx j)
    have h1_le : polyL1Norm 1 ≤ 1 := polyL1Norm_one_le
    have hsum_poly := le_trans
      (polyL1Norm_sum_le Finset.univ fun j : Fin m ↦
        Polynomial.C (x j) * Polynomial.X ^ kroneckerWeight d j)
      (Finset.sum_le_sum fun j _ ↦ polyL1Norm_C_mul_X_pow (x j) (kroneckerWeight d j))
    have hadd := polyL1Norm_add_le 1
      (∑ j : Fin m, Polynomial.C (x j) * Polynomial.X ^ kroneckerWeight d j)
    linarith
  have hpow :
      polyL1Norm ((1 + ∑ j : Fin m, Polynomial.C (x j) * Polynomial.X ^ kroneckerWeight d j) ^ d) ≤
        ((m : ℤ) + 1) ^ d * (U : ℤ) ^ d := by
    rw [← mul_pow]
    exact le_trans (polyL1Norm_pow_le _ d) (pow_le_pow_left₀ (polyL1Norm_nonneg _) hbase d)
  have hconv := le_trans (polyL1Norm_mul_le (dualKernelPoly P a)
    ((1 + ∑ j : Fin m, Polynomial.C (x j) * Polynomial.X ^ kroneckerWeight d j) ^ d))
    (mul_le_mul hkernel hpow (polyL1Norm_nonneg _) (by positivity))
  rw [eval_radixBoundPoly_eq]
  change 8 * polyL1Norm (convSeries P a x) ≤
    8 * (1 + ∑ c ∈ P.support, |P.coeff c|) * (d.factorial : ℤ) * ((m : ℤ) + 1) ^ d *
      (a ^ 2 + 1) ^ d * (U : ℤ) ^ d
  change polyL1Norm (convSeries P a x) ≤ _ at hconv
  linarith

/-- Uniform magnitude bound on every coefficient of `convSeries P a x` when `|x j| ≤ U`. -/
theorem abs_coeff_convSeries_le {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ)
    {U : ℕ} (hU : 1 ≤ U) {x : Fin m → ℤ} (hx : ∀ j : Fin m, |x j| ≤ (U : ℤ)) (r : ℕ) :
    8 * |(convSeries P a x).coeff r| ≤
      MvPolynomial.eval ![a] (radixBoundPoly P) * (U : ℤ) ^ P.totalDegree :=
  le_trans (mul_le_mul_of_nonneg_left (abs_coeff_le_polyL1Norm _ r) (by positivity))
    (polyL1Norm_convSeries_mul_eight_le P a hU hx)

private lemma poly_eval_split_at (f : Polynomial ℤ) {N : ℕ} (hN : 1 ≤ N) (Q : ℤ) (hQ : 1 ≤ Q) :
    ∃ (Low High : ℤ), f.eval Q = Low + f.coeff N * Q ^ N + High * Q ^ (N + 1) ∧
      |Low| ≤ polyL1Norm f * Q ^ (N - 1) := by
  set s_low : Finset ℕ := f.support.filter (· < N)
  set s_ge : Finset ℕ := f.support.filter (fun r ↦ ¬ r < N)
  set s_mid : Finset ℕ := s_ge.filter (· = N)
  set s_high : Finset ℕ := s_ge.filter (fun r ↦ ¬ r = N)
  set Low : ℤ := ∑ r ∈ s_low, f.coeff r * Q ^ r
  set High : ℤ := ∑ r ∈ s_high, f.coeff r * Q ^ (r - (N + 1))
  refine ⟨Low, High, ?_, ?_⟩
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def,
      ← Finset.sum_filter_add_sum_filter_not f.support (· < N),
      ← Finset.sum_filter_add_sum_filter_not s_ge (· = N)]
    have hmid_eq : (∑ r ∈ s_mid, f.coeff r * Q ^ r) = f.coeff N * Q ^ N := by
      rw [Finset.sum_filter, Finset.sum_ite_eq' s_ge N]
      split_ifs with hN_ge
      · rfl
      · have hnot : N ∉ f.support := fun hmem ↦ hN_ge (Finset.mem_filter.mpr ⟨hmem, by omega⟩)
        rw [Polynomial.notMem_support_iff.mp hnot, zero_mul]
    have hhigh_eq : (∑ r ∈ s_high, f.coeff r * Q ^ r) = High * Q ^ (N + 1) := by
      simp only [High, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_mem := Finset.mem_filter.mp hr
      have hr_not_lt := (Finset.mem_filter.mp hr_mem.1).2
      have hr_ne := hr_mem.2
      have hQpow : Q ^ r = Q ^ (r - (N + 1)) * Q ^ (N + 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hQpow, mul_assoc]
    change Low + ((∑ r ∈ s_mid, f.coeff r * Q ^ r) + ∑ r ∈ s_high, f.coeff r * Q ^ r) = _
    rw [hmid_eq, hhigh_eq, add_assoc]
  · have hQ0 : 0 ≤ Q := by linarith
    calc
      |Low| ≤ ∑ r ∈ s_low, |f.coeff r * Q ^ r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ s_low, |f.coeff r| * Q ^ (N - 1) := Finset.sum_le_sum fun r hr ↦ by
          have hr_lt : r < N := (Finset.mem_filter.mp hr).2
          rw [abs_mul, abs_of_nonneg (pow_nonneg hQ0 r)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ (by omega)) (abs_nonneg _)
      _ ≤ ∑ r ∈ f.support, |f.coeff r| * Q ^ (N - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hQ0 _))
      _ = polyL1Norm f * Q ^ (N - 1) := (Finset.sum_mul _ _ _).symm

/-- **Middle-Digit Quotient Criterion**: small remainder at `Q = U ^ (d + 3)` iff `P(a, x) = 0`. -/
theorem exists_quot_convSeries_lt_iff_eval_eq_zero {m : ℕ}
    (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) {U : ℕ}
    (hbound : MvPolynomial.eval ![a] (radixBoundPoly P) ≤ (U : ℤ))
    {x : Fin m → ℤ} (hx : ∀ j : Fin m, |x j| ≤ (U : ℤ)) :
    (∃ H₁ : ℤ, 4 * ((convSeries P a x).eval ((U : ℤ) ^ (P.totalDegree + 3)) -
        H₁ * ((U : ℤ) ^ (P.totalDegree + 3)) ^ (kroneckerTarget P.totalDegree m + 1)) ^ 2 <
          ((U : ℤ) ^ (P.totalDegree + 3)) ^ (2 * kroneckerTarget P.totalDegree m)) ↔
      MvPolynomial.eval (Sum.elim ![a] x) P = 0 := by
  set d : ℕ := P.totalDegree
  set N : ℕ := kroneckerTarget d m
  set Q : ℤ := (U : ℤ) ^ (d + 3)
  set f : Polynomial ℤ := convSeries P a x
  set B : ℤ := polyL1Norm f
  have h8_le_U : (8 : ℤ) ≤ (U : ℤ) := le_trans (eight_le_eval_radixBoundPoly P a) hbound
  have hU_ge1 : 1 ≤ U := by exact_mod_cast le_trans (by decide : (1 : ℤ) ≤ 8) h8_le_U
  have hQ_ge8 : 8 ≤ Q := le_trans (by simpa using h8_le_U)
    (pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ d + 3))
  have hQ_nn : 0 ≤ Q := by linarith
  have h8B_le_Q : 8 * B ≤ Q := by
    calc
      8 * B ≤ MvPolynomial.eval ![a] (radixBoundPoly P) * (U : ℤ) ^ d :=
        polyL1Norm_convSeries_mul_eight_le P a hU_ge1 hx
      _ ≤ (U : ℤ) * (U : ℤ) ^ d := mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = (U : ℤ) ^ (d + 1) := by ring
      _ ≤ (U : ℤ) ^ (d + 3) := pow_le_pow_right₀ (by linarith) (by omega)
  rcases poly_eval_split_at f (kroneckerTarget_pos d m) Q (by linarith) with
    ⟨Low, High, hf_split, hLow_le⟩
  have hQN_eq : Q ^ N = Q * Q ^ (N - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (kroneckerTarget_pos d m)]
  have hQN_pos : 0 < Q ^ N := pow_pos (by linarith) N
  have hLow_window : 2 * |Low| < Q ^ N := by
    have h8Low : 8 * |Low| ≤ Q ^ N := by
      calc
        8 * |Low| ≤ (8 * B) * Q ^ (N - 1) := by linarith
        _ ≤ Q * Q ^ (N - 1) := mul_le_mul_of_nonneg_right h8B_le_Q (pow_nonneg hQ_nn _)
        _ = Q ^ N := hQN_eq.symm
    have habs_nn : 0 ≤ |Low| := abs_nonneg Low
    linarith
  have hQ2N_eq : ((U : ℤ) ^ (d + 3)) ^ (2 * N) = (Q ^ N) ^ 2 := by
    change Q ^ (2 * N) = (Q ^ N) ^ 2
    rw [mul_comm, pow_mul]
  change (∃ H₁ : ℤ, 4 * (f.eval Q - H₁ * Q ^ (N + 1)) ^ 2 < ((U : ℤ) ^ (d + 3)) ^ (2 * N)) ↔ _
  rw [hQ2N_eq]
  refine ⟨?_, fun heval0 ↦ ⟨High, ?_⟩⟩
  · rintro ⟨H₁, hineq⟩
    set K : ℤ := High - H₁
    set M_int : ℤ := f.coeff N + K * Q
    have hrem_eq : f.eval Q - H₁ * Q ^ (N + 1) = Low + M_int * Q ^ N := by
      rw [hf_split]
      simp only [M_int, K, pow_succ]
      ring
    rw [hrem_eq] at hineq
    have hM_zero : M_int = 0 := by
      by_contra hM_ne
      have hM_abs : 1 ≤ |M_int| := Int.one_le_abs hM_ne
      have hMQ_ge : Q ^ N ≤ |M_int * Q ^ N| := by
        rw [abs_mul, abs_of_pos hQN_pos]
        nlinarith
      have hsub : (Low + M_int * Q ^ N) + (-Low) = M_int * Q ^ N := by ring
      have htri := abs_add_le (Low + M_int * Q ^ N) (-Low)
      rw [hsub, abs_neg] at htri
      have hsq2 : (2 * |Low + M_int * Q ^ N|) ^ 2 = 4 * (Low + M_int * Q ^ N) ^ 2 := by
        rw [mul_pow, sq_abs]
        ring
      nlinarith
    have hK_zero : K = 0 := by
      by_contra hK_ne
      have hK_abs : 1 ≤ |K| := Int.one_le_abs hK_ne
      have hcN_eq : f.coeff N = -(K * Q) := by linarith
      have hcN_ge : Q ≤ |f.coeff N| := by
        rw [hcN_eq, abs_neg, abs_mul, abs_of_nonneg hQ_nn]
        nlinarith
      linarith [abs_coeff_le_polyL1Norm f N, polyL1Norm_nonneg f]
    have hcN_zero : f.coeff N = 0 := by nlinarith
    have htarget := coeff_target_convSeries P a x
    change f.coeff N = (d.factorial : ℤ) * MvPolynomial.eval (Sum.elim ![a] x) P at htarget
    rw [hcN_zero] at htarget
    have hfac_ne : (d.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
    exact (mul_eq_zero.mp htarget.symm).resolve_left hfac_ne
  · have htarget := coeff_target_convSeries P a x
    change f.coeff N = (d.factorial : ℤ) * MvPolynomial.eval (Sum.elim ![a] x) P at htarget
    rw [heval0, mul_zero] at htarget
    have hrem_eq : f.eval Q - High * Q ^ (N + 1) = Low := by
      rw [hf_split, htarget]
      ring
    rw [hrem_eq]
    have habs_nn : 0 ≤ 2 * |Low| := by positivity
    have hsq2 : (2 * |Low|) ^ 2 = 4 * Low ^ 2 := by
      rw [mul_pow, sq_abs]
      ring
    nlinarith

/-! ### Part 3: Headline Fixed-Arity Polynomial-Mask Reduction Theorem -/
/-- Univariate polynomial representing the guard-band binary mask `radixMask d m U` over `ℤ`. -/
noncomputable def maskTargetPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    MvPolynomial (Fin 1) ℤ :=
  ∑ j : Fin m, (MvPolynomial.X 0 - 1) *
    ((MvPolynomial.X 0) ^ (P.totalDegree + 3)) ^ kroneckerWeight P.totalDegree j

/-- For `1 ≤ U`, evaluating `maskTargetPoly P` at `![(U : ℤ)]` yields `(radixMask d m U : ℤ)`. -/
theorem eval_maskTargetPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) {U : ℕ} (hU : 1 ≤ U) :
    MvPolynomial.eval ![(U : ℤ)] (maskTargetPoly P) = (radixMask P.totalDegree m U : ℤ) := by
  unfold maskTargetPoly radixMask
  rw [map_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_mul, Int.ofNat_sub hU]
  simp

/-- Four-variable polynomial representing `(dualKernelPoly P a).eval (U ^ (d + 3))`. -/
noncomputable def kernelEvalPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    MvPolynomial (Fin 4) ℤ :=
  ∑ c ∈ P.support,
    MvPolynomial.C (P.coeff c * (multinomCofactor P.totalDegree (fun j ↦ c (Sum.inr j)) : ℤ)) *
      (MvPolynomial.X 0) ^ c (Sum.inl 0) *
      ((MvPolynomial.X 1) ^ (P.totalDegree + 3)) ^
        (kroneckerTarget P.totalDegree m - kroneckerIndex P.totalDegree (fun j ↦ c (Sum.inr j)))

/-- Four-variable convolution-remainder polynomial `K_P(a, Q) * (1 + W₀) ^ d - H₁ * Q ^ (N + 1)`. -/
noncomputable def convRemPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    MvPolynomial (Fin 4) ℤ :=
  kernelEvalPoly P * (1 + MvPolynomial.X 2) ^ P.totalDegree -
    MvPolynomial.X 3 *
      ((MvPolynomial.X 1) ^ (P.totalDegree + 3)) ^ (kroneckerTarget P.totalDegree m + 1)

/-- Evaluation identity for `convRemPoly P` at arbitrary integer arguments. -/
theorem eval_convRemPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a U_int W₀_int H₁ : ℤ) :
    MvPolynomial.eval ![a, U_int, W₀_int, H₁] (convRemPoly P) =
      (dualKernelPoly P a).eval (U_int ^ (P.totalDegree + 3)) * (1 + W₀_int) ^ P.totalDegree -
        H₁ * (U_int ^ (P.totalDegree + 3)) ^ (kroneckerTarget P.totalDegree m + 1) := by
  unfold convRemPoly kernelEvalPoly
  rw [dualKernelPoly_eq_sum_support_orig, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, map_sub, map_mul, map_pow, map_add, map_one, map_sum,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.eval_C, Polynomial.eval_X]
  have hv2 : (![a, U_int, W₀_int, H₁] : Fin 4 → ℤ) 2 = W₀_int := rfl
  have hv3 : (![a, U_int, W₀_int, H₁] : Fin 4 → ℤ) 3 = H₁ := rfl
  rw [hv2, hv3]
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- On a base-`Q` packed coordinate sum, `convRemPoly P` evaluates `convSeries P a x` modulo `Q`. -/
theorem eval_convRemPoly_packed {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ)
    (a U_int : ℤ) (x : Fin m → ℤ) (H₁ : ℤ) :
    MvPolynomial.eval
        ![a, U_int,
          ∑ j : Fin m, x j * (U_int ^ (P.totalDegree + 3)) ^ kroneckerWeight P.totalDegree j, H₁]
        (convRemPoly P) =
      (convSeries P a x).eval (U_int ^ (P.totalDegree + 3)) -
        H₁ * (U_int ^ (P.totalDegree + 3)) ^ (kroneckerTarget P.totalDegree m + 1) := by
  rw [eval_convRemPoly]
  unfold convSeries
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
    ← Polynomial.coe_evalRingHom (U_int ^ (P.totalDegree + 3)), map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- Univariate polynomial representing the middle-digit window bound `Q ^ (2 * N)`. -/
noncomputable def windowBoundPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    MvPolynomial (Fin 1) ℤ :=
  ((MvPolynomial.X 0) ^ (P.totalDegree + 3)) ^ (2 * kroneckerTarget P.totalDegree m)

/-- Evaluating `windowBoundPoly P` at `![U_int]` gives `(U_int ^ (d + 3)) ^ (2 * N)`. -/
@[scoped simp] theorem eval_windowBoundPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ)
    (U_int : ℤ) : MvPolynomial.eval ![U_int] (windowBoundPoly P) =
      (U_int ^ (P.totalDegree + 3)) ^ (2 * kroneckerTarget P.totalDegree m) := by
  simp [windowBoundPoly]

/-- **Headline Kronecker–Kummer Mask Reduction** to four unknowns `(U, W₀, M_nat, H₁)`. -/
theorem exists_eval_eq_zero_iff_kronecker_mask {m : ℕ}
    (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℕ) :
    (∃ x : Fin m → ℕ, MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (x j : ℤ))) P = 0) ↔
      ∃ (U W₀ M_nat : ℕ) (H₁ : ℤ), MvPolynomial.eval ![(a : ℤ)] (radixBoundPoly P) ≤ (U : ℤ) ∧
          Odd ((2 * U - 1).choose U) ∧
          (M_nat : ℤ) = MvPolynomial.eval ![(U : ℤ)] (maskTargetPoly P) ∧
          Odd (M_nat.choose W₀) ∧
          4 * (MvPolynomial.eval ![(a : ℤ), (U : ℤ), (W₀ : ℤ), H₁] (convRemPoly P)) ^ 2 <
            MvPolynomial.eval ![(U : ℤ)] (windowBoundPoly P) := by
  set d : ℕ := P.totalDegree
  constructor
  · rintro ⟨x, hx0⟩
    set B_nat : ℕ := (MvPolynomial.eval ![(a : ℤ)] (radixBoundPoly P)).toNat
    set s : ℕ := B_nat + (∑ j : Fin m, x j) + 1
    set U : ℕ := 2 ^ s
    have hs_lt_U : s < U := Nat.lt_two_pow_self
    have hU_ge1 : 1 ≤ U := Nat.one_le_two_pow
    have hbound : MvPolynomial.eval ![(a : ℤ)] (radixBoundPoly P) ≤ (U : ℤ) := by
      have h2 := two_le_eval_radixBoundPoly P (a : ℤ)
      have hB_eq := Int.toNat_of_nonneg (a := MvPolynomial.eval ![(a : ℤ)] (radixBoundPoly P))
        (by linarith)
      have hB_lt_int : (B_nat : ℤ) < (U : ℤ) := by exact_mod_cast (by omega : B_nat < U)
      linarith
    have hU_pow : Odd ((2 * U - 1).choose U) := (odd_choose_two_mul_sub_one_iff hU_ge1).mpr ⟨s, rfl⟩
    set M_nat : ℕ := radixMask d m U
    have hM_eq : (M_nat : ℤ) = MvPolynomial.eval ![(U : ℤ)] (maskTargetPoly P) :=
      (eval_maskTargetPoly P hU_ge1).symm
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · have hP_const : P = MvPolynomial.C (P.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
      have hc0 : P.coeff 0 = 0 := by rwa [hP_const, MvPolynomial.eval_C] at hx0
      have hx0_zero : MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun _ : Fin m ↦ (0 : ℤ))) P = 0 := by
        rw [hP_const, MvPolynomial.eval_C, hc0]
      rcases (exists_quot_convSeries_lt_iff_eval_eq_zero P (a : ℤ) hbound
        (x := fun _ ↦ 0) (fun _ ↦ by simp)).mpr hx0_zero with ⟨H₁, hH₁⟩
      refine ⟨U, 0, M_nat, H₁, hbound, hU_pow, hM_eq, by simp, ?_⟩
      have h0 : (0 : ℤ) = ∑ j : Fin m, (0 : ℤ) * ((U : ℤ) ^ (d + 3)) ^ kroneckerWeight d j := by
        simp
      simp only [Nat.cast_zero]
      rwa [h0, eval_convRemPoly_packed, eval_windowBoundPoly]
    · have hx_lt : ∀ j : Fin m, x j < 2 ^ s := fun j ↦ by
        have hj_le := Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      set W₀ : ℕ := ∑ j : Fin m, x j * ((2 ^ s) ^ (d + 3)) ^ kroneckerWeight d j
      have hx_abs : ∀ j : Fin m, |(x j : ℤ)| ≤ (U : ℤ) := fun j ↦ by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast le_of_lt (hx_lt j)
      rcases (exists_quot_convSeries_lt_iff_eval_eq_zero P (a : ℤ) hbound hx_abs).mpr hx0
        with ⟨H₁, hH₁⟩
      refine ⟨U, W₀, M_nat, H₁, hbound, hU_pow, hM_eq,
        (odd_choose_radixMask_iff hd_pos).mpr ⟨x, hx_lt, rfl⟩, ?_⟩
      have hW0_cast :
          (W₀ : ℤ) = ∑ j : Fin m, (x j : ℤ) * ((U : ℤ) ^ (d + 3)) ^ kroneckerWeight d j := by
        simp [W₀, U]
      rwa [hW0_cast, eval_convRemPoly_packed, eval_windowBoundPoly]
  · rintro ⟨U, W₀, M_nat, H₁, hbound, hU_odd, hM_eq, hMW_odd, hwin⟩
    have h8_le_U : (8 : ℤ) ≤ (U : ℤ) := le_trans (eight_le_eval_radixBoundPoly P (a : ℤ)) hbound
    have hU_ge1 : 1 ≤ U := by exact_mod_cast le_trans (by decide : (1 : ℤ) ≤ 8) h8_le_U
    rcases (odd_choose_two_mul_sub_one_iff hU_ge1).mp hU_odd with ⟨s, hU_eq⟩
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · have hconv_zero : MvPolynomial.eval ![(a : ℤ), (U : ℤ), (W₀ : ℤ), H₁] (convRemPoly P) =
          (convSeries P (a : ℤ) (fun _ ↦ 0)).eval ((U : ℤ) ^ (d + 3)) -
            H₁ * ((U : ℤ) ^ (d + 3)) ^ (kroneckerTarget d m + 1) := by
        rw [eval_convRemPoly]
        unfold convSeries
        change (dualKernelPoly P (a : ℤ)).eval ((U : ℤ) ^ (d + 3)) * (1 + (W₀ : ℤ)) ^ d - _ =
          (dualKernelPoly P (a : ℤ) *
            (1 + ∑ j : Fin m, Polynomial.C 0 * Polynomial.X ^ kroneckerWeight d j) ^ d).eval _ - _
        simp [hd0, d]
      rw [hconv_zero, eval_windowBoundPoly] at hwin
      exact ⟨fun _ ↦ 0, by simpa using (exists_quot_convSeries_lt_iff_eval_eq_zero P (a : ℤ) hbound
        (x := fun _ ↦ 0) (fun _ ↦ by positivity)).mp ⟨H₁, hwin⟩⟩
    · rw [eval_maskTargetPoly P hU_ge1] at hM_eq
      have hM_nat_eq : M_nat = radixMask d m (2 ^ s) := by
        rw [← hU_eq]
        exact_mod_cast hM_eq
      rw [hM_nat_eq] at hMW_odd
      rcases (odd_choose_radixMask_iff hd_pos).mp hMW_odd with ⟨x, hx_lt, hW0_eq⟩
      have hW0_cast :
          (W₀ : ℤ) = ∑ j : Fin m, (x j : ℤ) * ((U : ℤ) ^ (d + 3)) ^ kroneckerWeight d j := by
        simp [hW0_eq, hU_eq]
      rw [hW0_cast, eval_convRemPoly_packed, eval_windowBoundPoly] at hwin
      have hx_abs : ∀ j : Fin m, |(x j : ℤ)| ≤ (U : ℤ) := fun j ↦ by
        rw [abs_of_nonneg (Nat.cast_nonneg _), hU_eq]
        exact_mod_cast le_of_lt (hx_lt j)
      exact ⟨x, (exists_quot_convSeries_lt_iff_eval_eq_zero P (a : ℤ) hbound hx_abs).mp ⟨H₁, hwin⟩⟩

/-! ### Ground Examples and Hypothesis-Sharpness Counterexamples -/
/-- At the non-power-of-two radix `U = 3`, `(2 * 3 - 1).choose 3 = 10` is even. -/
theorem not_odd_choose_two_mul_three_sub_one : ¬ Odd ((2 * 3 - 1).choose 3) := by decide

/-- At the power-of-two radix `U = 4 = 2 ^ 2`, `(2 * 4 - 1).choose 4 = 35` is odd. -/
theorem odd_choose_two_mul_four_sub_one : Odd ((2 * 4 - 1).choose 4) := by decide

/-- Sharpness of `1 ≤ d` in `odd_choose_radixMask_iff` via degree-zero weight collision. -/
theorem not_odd_choose_radixMask_zero_two :
    ¬ Odd ((radixMask 0 2 2).choose
      (∑ j : Fin 2, (![1, 0] j) * ((2 ^ 1) ^ (0 + 3)) ^ kroneckerWeight 0 j)) := by
  have hmask : radixMask 0 2 2 = 16 := by simp [radixMask, kroneckerWeight]
  have hsum : (∑ j : Fin 2, (![1, 0] j) * ((2 ^ 1) ^ (0 + 3)) ^ kroneckerWeight 0 j) = 8 := by
    simp [Fin.sum_univ_two, kroneckerWeight]
  rw [hmask, hsum]
  decide

/-- Linear shift polynomial `x₀ + 1` in `MvPolynomial (Fin 1 ⊕ Fin 1) ℤ` with no natural roots. -/
noncomputable def succShiftPoly : MvPolynomial (Fin 1 ⊕ Fin 1) ℤ := MvPolynomial.X (Sum.inr 0) + 1

/-- For every parameter `a : ℕ`, `succShiftPoly` has no root `x : Fin 1 → ℕ`. -/
theorem not_exists_nat_root_succShiftPoly (a : ℕ) :
    ¬ ∃ x : Fin 1 → ℕ,
      MvPolynomial.eval (Sum.elim ![(a : ℤ)] (fun j ↦ (x j : ℤ))) succShiftPoly = 0 := by
  rintro ⟨x, hx⟩
  simp only [succShiftPoly, map_add, map_one, MvPolynomial.eval_X, Sum.elim_inr] at hx
  have hnn : (0 : ℤ) ≤ (x 0 : ℤ) := Nat.cast_nonneg (x 0)
  linarith

private lemma totalDegree_succShiftPoly : succShiftPoly.totalDegree = 1 := by
  unfold succShiftPoly
  have hX := MvPolynomial.totalDegree_X (R := ℤ) (Sum.inr 0 : Fin 1 ⊕ Fin 1)
  have h1 : (1 : MvPolynomial (Fin 1 ⊕ Fin 1) ℤ).totalDegree = 0 := MvPolynomial.totalDegree_one
  rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by omega), hX]

private lemma eval_dualKernelPoly_succShiftPoly (Q : ℤ) :
    (dualKernelPoly succShiftPoly 0).eval Q = Q + Q ^ 2 := by
  have hdeg : succShiftPoly.totalDegree = 1 := totalDegree_succShiftPoly
  have hsub : substParam succShiftPoly 0 = MvPolynomial.X 0 + 1 := by
    simp [substParam, succShiftPoly]
  set e1 : Fin 1 →₀ ℕ := Finsupp.single 0 1
  have he1_ne : e1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hP_sum : (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 1) ℤ) =
      MvPolynomial.monomial e1 1 + MvPolynomial.monomial 0 1 := by
    rw [MvPolynomial.X, MvPolynomial.C_1.symm]
    rfl
  have hsupp_sub :
      (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 1) ℤ).support ⊆ {e1, 0} := fun μ hμ ↦ by
    rw [hP_sum] at hμ
    rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h1 | h2
    · simp [show μ = e1 by simpa [MvPolynomial.support_monomial] using h1]
    · simp [show μ = 0 by simpa [MvPolynomial.support_monomial] using h2]
  unfold dualKernelPoly
  rw [hsub, hdeg, Finset.sum_subset hsupp_sub]
  · rw [Finset.sum_pair he1_ne]
    have hadd_coeff : ∀ (p q : MvPolynomial (Fin 1) ℤ) (μ : Fin 1 →₀ ℕ),
        (p + q).coeff μ = p.coeff μ + q.coeff μ := fun _ _ _ ↦ rfl
    have hc_e1 : (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 1) ℤ).coeff e1 = 1 := by
      rw [hP_sum, hadd_coeff, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      simp [he1_ne]
    have hc_0 : (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 1) ℤ).coeff 0 = 1 := by
      rw [hP_sum, hadd_coeff, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      simp [he1_ne.symm]
    have hidx_e1 : kroneckerIndex 1 e1 = 1 := by simp [kroneckerIndex, e1, kroneckerWeight]
    have hidx_0 : kroneckerIndex 1 (0 : Fin 1 →₀ ℕ) = 0 := by simp [kroneckerIndex]
    have hcof_e1 : multinomCofactor 1 e1 = 1 := by simp [multinomCofactor, e1]
    have hcof_0 : multinomCofactor 1 (0 : Fin 1 →₀ ℕ) = 1 := by simp [multinomCofactor]
    have hN1 : kroneckerTarget 1 1 = 2 := by simp [kroneckerTarget]
    rw [hc_e1, hc_0, hidx_e1, hidx_0, hcof_e1, hcof_0, hN1]
    simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
  · intro μ _ hnot
    rw [MvPolynomial.notMem_support_iff.mp hnot]
    simp

/-- **Sharpness of Kummer's Radix Mask**: omitting `Odd (M_nat.choose W₀)` admits `W₀ = Q^2 - Q`. -/
theorem exists_spurious_without_radixMask_odd :
    ∃ (U W₀ M_nat : ℕ) (H₁ : ℤ),
      MvPolynomial.eval ![(0 : ℤ)] (radixBoundPoly succShiftPoly) ≤ (U : ℤ) ∧
        Odd ((2 * U - 1).choose U) ∧
        (M_nat : ℤ) = MvPolynomial.eval ![(U : ℤ)] (maskTargetPoly succShiftPoly) ∧
        4 * (MvPolynomial.eval ![(0 : ℤ), (U : ℤ), (W₀ : ℤ), H₁]
          (convRemPoly succShiftPoly)) ^ 2 <
          MvPolynomial.eval ![(U : ℤ)] (windowBoundPoly succShiftPoly) := by
  set B₀ : ℕ := (MvPolynomial.eval ![(0 : ℤ)] (radixBoundPoly succShiftPoly)).toNat + 3
  set U : ℕ := 2 ^ B₀
  have hU_ge8 : 8 ≤ U := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 3 ≤ B₀)
  have hU_ge1 : 1 ≤ U := by omega
  have hbound : MvPolynomial.eval ![(0 : ℤ)] (radixBoundPoly succShiftPoly) ≤ (U : ℤ) := by
    have h2 := two_le_eval_radixBoundPoly succShiftPoly 0
    have hlt_pow : B₀ < 2 ^ B₀ := Nat.lt_two_pow_self
    have hlt_int : ((B₀ - 3 : ℕ) : ℤ) < (U : ℤ) := by exact_mod_cast (by omega : B₀ - 3 < U)
    have hb_eq : B₀ - 3 = (MvPolynomial.eval ![(0 : ℤ)] (radixBoundPoly succShiftPoly)).toNat := rfl
    rw [hb_eq, Int.toNat_of_nonneg (by linarith)] at hlt_int
    exact le_of_lt hlt_int
  set Q_nat : ℕ := U ^ 4
  have hQ_ge8_nat : 8 ≤ Q_nat :=
    le_trans hU_ge8 (by simpa using Nat.pow_le_pow_right hU_ge1 (by decide : 1 ≤ 4))
  have hQ_le_sq : Q_nat ≤ Q_nat ^ 2 := by nlinarith
  set W₀ : ℕ := Q_nat ^ 2 - Q_nat
  set Q : ℤ := (Q_nat : ℤ)
  refine ⟨U, W₀, radixMask succShiftPoly.totalDegree 1 U, Q, hbound,
    (odd_choose_two_mul_sub_one_iff hU_ge1).mpr ⟨B₀, rfl⟩,
    (eval_maskTargetPoly succShiftPoly hU_ge1).symm, ?_⟩
  have hdeg : succShiftPoly.totalDegree = 1 := totalDegree_succShiftPoly
  have hN1 : kroneckerTarget 1 1 = 2 := by simp [kroneckerTarget]
  have hQ_pow : ((U : ℤ) ^ (succShiftPoly.totalDegree + 3)) = Q := by simp [hdeg, Q, Q_nat]
  have hW0_int : 1 + (W₀ : ℤ) = Q ^ 2 - Q + 1 := by
    have hcast : (W₀ : ℤ) = Q ^ 2 - Q := by
      simp only [W₀, Q]
      rw [Int.ofNat_sub hQ_le_sq, Nat.cast_pow]
    linarith
  rw [eval_convRemPoly, eval_windowBoundPoly, hQ_pow, eval_dualKernelPoly_succShiftPoly,
    hdeg, hN1, hW0_int]
  have hrem_alg : (Q + Q ^ 2) * (Q ^ 2 - Q + 1) ^ 1 - Q * Q ^ (2 + 1) = Q := by ring
  rw [hrem_alg]
  have hQ_ge8 : (8 : ℤ) ≤ Q := by
    change (8 : ℤ) ≤ (Q_nat : ℤ)
    exact_mod_cast hQ_ge8_nat
  have hpow4 : Q ^ 2 * Q ^ 2 = Q ^ (2 * 2) := by ring
  nlinarith

end KroneckerMasking

end
