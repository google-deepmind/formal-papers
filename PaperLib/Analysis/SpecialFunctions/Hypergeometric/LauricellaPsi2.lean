module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.HumbertConfluent

import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Lauricella's Multivariate Confluent Hypergeometric Function $\Psi_2^{(n)}$

This module develops the algebraic and analytic theory of Lauricella's `n`-variable confluent
hypergeometric series $\Psi_2^{(n)}(a; c_1, \dots, c_n; z_1, \dots, z_n)$ (Srivastava–Karlsson
1985 §1.4; Mathai–Saxena–Haubold 2009 Def. A.20; Saigo–Tuan 1992):

1. **Multi-index coefficients and series definition**: `Hypergeometric.lauricellaPsi2Coeff` over
   any field `K` and real multivariate series `Hypergeometric.lauricellaPsi2`, together with
   origin evaluations (`lauricellaPsi2Coeff_zero`, `lauricellaPsi2_zero`).
2. **Low-dimensional specializations**: `n = 0` (`lauricellaPsi2_finZero`), `n = 1` at `(1; 1; x)`
   giving `Real.exp x` (`lauricellaPsi2_finOne_one_one`), and `n = 2` matching Humbert's bivariate
   confluent function `Hypergeometric.humbertPsi2` (`lauricellaPsi2_finTwo_eq_humbertPsi2`).
3. **Global absolute convergence**: norm-summability (`summable_norm_lauricellaPsi2`) and
   summability (`summable_lauricellaPsi2`) on all of `ℝ^n` whenever `c i + k ≠ 0` for all
   `i : Fin n` and `k : ℕ`, proved via the multinomial bound `(∑ i, m i)! / ∏ i, (m i)! ≤ n ^ L`
   and factorial growth of rising Pochhammer symbols.
4. **Laplace integral of a product of `₀F₁(; 1; a_l z)` functions** (Saigo–Tuan 1992):
   integrability on `(0, ∞)` (`integrableOn_exp_neg_mul_prod_hypergeometric0F1`) and evaluation
   of `∫ z in Set.Ioi 0, exp (-z) * ∏ l, (₀F₁(; 1; a_l z)).re = lauricellaPsi2 1 (fun _ ↦ 1) a`
   (`integral_Ioi_exp_neg_mul_prod_hypergeometric0F1_eq_lauricellaPsi2`).
5. **Non-vacuity and positivity witnesses**: concrete value `lauricellaPsi2 1 ![1] ![1] = exp 1`
   (`lauricellaPsi2_finOne_one_one_one`) and strict positivity of
   `lauricellaPsi2Coeff 1 (fun _ ↦ 1)` (`lauricellaPsi2Coeff_one_one_pos`). All results hold under
   standard Lean axioms.

## Main declarations

* `Hypergeometric.lauricellaPsi2Coeff`, `Hypergeometric.lauricellaPsi2Coeff_def`,
  `Hypergeometric.lauricellaPsi2Coeff_zero`.
* `Hypergeometric.lauricellaPsi2`, `Hypergeometric.lauricellaPsi2_def`,
  `Hypergeometric.lauricellaPsi2_zero`.
* `Hypergeometric.lauricellaPsi2_finZero`, `Hypergeometric.lauricellaPsi2_finOne_one_one`,
  `Hypergeometric.lauricellaPsi2_finTwo_eq_humbertPsi2`.
* `Hypergeometric.summable_norm_lauricellaPsi2`, `Hypergeometric.summable_lauricellaPsi2`.
* `Hypergeometric.integrableOn_exp_neg_mul_prod_hypergeometric0F1`,
  `Hypergeometric.integral_Ioi_exp_neg_mul_prod_hypergeometric0F1_eq_lauricellaPsi2`.
* `Hypergeometric.lauricellaPsi2_finOne_one_one_one`,
  `Hypergeometric.lauricellaPsi2Coeff_one_one_pos`.

## References

* Zheng Shi, Haichuan Ding, Shaodan Ma, Kam-Weng Tam, *Analysis of HARQ-IR over Time-Correlated
  Rayleigh Fading Channels*, arXiv:2209.14767 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Hypergeometric

open Filter Finset MeasureTheory Polynomial
open scoped Nat Topology

/-! ### 1. Multi-Index Coefficients and Series Definition -/

section Defs

/-- Multi-index coefficient `(a)_{∑ i, m i} / ((∏ i, (c i)_{m i}) * ∏ i, (m i)!)` of
Lauricella's `n`-variable confluent hypergeometric series `Ψ₂^(n)` over a field `K`. -/
def lauricellaPsi2Coeff {K : Type*} [Field K] {n : ℕ} (a : K) (c : Fin n → K)
    (m : Fin n → ℕ) : K :=
  (ascPochhammer K (∑ i, m i)).eval a /
    ((∏ i, (ascPochhammer K (m i)).eval (c i)) * ∏ i, ((m i)! : K))

/-- Definitional expansion of `Hypergeometric.lauricellaPsi2Coeff`. -/
theorem lauricellaPsi2Coeff_def {K : Type*} [Field K] {n : ℕ} (a : K) (c : Fin n → K)
    (m : Fin n → ℕ) :
    lauricellaPsi2Coeff a c m =
      (ascPochhammer K (∑ i, m i)).eval a /
        ((∏ i, (ascPochhammer K (m i)).eval (c i)) * ∏ i, ((m i)! : K)) := by
  rfl

/-- Constant-term normalization `lauricellaPsi2Coeff a c 0 = 1`. -/
@[simp, grind =]
theorem lauricellaPsi2Coeff_zero {K : Type*} [Field K] {n : ℕ} (a : K) (c : Fin n → K) :
    lauricellaPsi2Coeff a c 0 = 1 := by
  simp [lauricellaPsi2Coeff_def]

/-- Lauricella's `n`-variable confluent hypergeometric function
`Ψ₂^(n)(a; c₁, …, cₙ; z₁, …, zₙ) = ∑' m : Fin n → ℕ, lauricellaPsi2Coeff a c m * ∏ i, z i ^ m i`.
-/
def lauricellaPsi2 {n : ℕ} (a : ℝ) (c : Fin n → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑' m : Fin n → ℕ, lauricellaPsi2Coeff a c m * ∏ i, z i ^ m i

/-- Definitional expansion of `Hypergeometric.lauricellaPsi2`. -/
theorem lauricellaPsi2_def {n : ℕ} (a : ℝ) (c : Fin n → ℝ) (z : Fin n → ℝ) :
    lauricellaPsi2 a c z =
      ∑' m : Fin n → ℕ, lauricellaPsi2Coeff a c m * ∏ i, z i ^ m i := by
  rfl

/-- Origin evaluation `lauricellaPsi2 a c 0 = 1`. -/
@[simp, grind =]
theorem lauricellaPsi2_zero {n : ℕ} (a : ℝ) (c : Fin n → ℝ) :
    lauricellaPsi2 a c 0 = 1 := by
  rw [lauricellaPsi2_def, tsum_eq_single 0]
  · simp
  · intro m hm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    have h0 : ∏ j : Fin n, (0 : ℝ) ^ m j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
    simp [h0]

end Defs

/-! ### 2. Convergence Estimates and Global Summability -/

section Convergence

private lemma factorial_le_prod_factorial_mul_pow {n : ℕ} (m : Fin n → ℕ) :
    ((∑ i, m i)! : ℝ) ≤ (∏ i, ((m i)! : ℝ)) * (n : ℝ) ^ (∑ i, m i) := by
  let L : ℕ := ∑ i, m i
  have hmem : m ∈ Finset.piAntidiag Finset.univ L :=
    Finset.mem_piAntidiag.mpr ⟨rfl, fun i _ ↦ Finset.mem_univ i⟩
  have hpow :
      n ^ L =
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) L,
          Nat.multinomial (Finset.univ : Finset (Fin n)) k := by
    have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℕ)) L
    have h1 : (∑ _i : Fin n, (1 : ℕ)) ^ L = n ^ L := by simp
    rw [h1] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have hmult_le : Nat.multinomial Finset.univ m ≤ n ^ L := by
    rw [hpow]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  have hnat : L ! ≤ (∏ i, (m i)!) * n ^ L := by
    rw [← Nat.multinomial_spec Finset.univ m]
    exact Nat.mul_le_mul_left _ hmult_le
  exact_mod_cast hnat

private lemma abs_ascPochhammer_eval_le (u : ℝ) {v : ℝ} (huv : |u| ≤ v) (m : ℕ) :
    |(ascPochhammer ℝ m).eval u| ≤ (ascPochhammer ℝ m).eval v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    have hvm : 0 ≤ (ascPochhammer ℝ m).eval v := (abs_nonneg _).trans ih
    refine mul_le_mul ih ((abs_add_le u m).trans ?_) (abs_nonneg _) hvm
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    linarith

private lemma factorial_mul_ascPochhammer_natCast_add_one (N m : ℕ) :
    (N ! : ℝ) * (ascPochhammer ℝ m).eval ((N : ℝ) + 1) = ((N + m)! : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast
    ring

private lemma abs_ascPochhammer_div_factorial_le (a : ℝ) (L : ℕ) :
    |(ascPochhammer ℝ L).eval a| / (L ! : ℝ) ≤ (2 : ℝ) ^ ⌈|a|⌉₊ * (2 : ℝ) ^ L := by
  let N : ℕ := ⌈|a|⌉₊
  have hle : |a| ≤ (N : ℝ) + 1 := by
    have h := Nat.le_ceil |a|
    dsimp [N]
    linarith
  have h1 : |(ascPochhammer ℝ L).eval a| ≤ (ascPochhammer ℝ L).eval ((N : ℝ) + 1) :=
    abs_ascPochhammer_eval_le a hle L
  have hL_ne : (L ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr L.factorial_ne_zero
  have hN_ne : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hchoose : (ascPochhammer ℝ L).eval ((N : ℝ) + 1) / (L ! : ℝ) = ((N + L).choose L : ℝ) := by
    have hnat : ((N + L).choose L * L ! * N ! : ℕ) = (N + L)! := by
      simpa only [Nat.add_sub_cancel_right] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left L N)
    have hcast : (((N + L).choose L : ℝ) * (L ! : ℝ)) * (N ! : ℝ) = ((N + L)! : ℝ) := by
      exact_mod_cast hnat
    rw [div_eq_iff hL_ne]
    apply mul_right_cancel₀ hN_ne
    rw [hcast, mul_comm _ (N ! : ℝ), factorial_mul_ascPochhammer_natCast_add_one]
  have h2pow : ((N + L).choose L : ℝ) ≤ (2 : ℝ) ^ (N + L) := by
    exact_mod_cast Nat.choose_le_two_pow (N + L) L
  calc |(ascPochhammer ℝ L).eval a| / (L ! : ℝ)
      ≤ (ascPochhammer ℝ L).eval ((N : ℝ) + 1) / (L ! : ℝ) :=
        div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
    _ = ((N + L).choose L : ℝ) := hchoose
    _ ≤ (2 : ℝ) ^ (N + L) := h2pow
    _ = (2 : ℝ) ^ N * (2 : ℝ) ^ L := pow_add _ _ _

private lemma summable_of_half_step {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (K : ℕ)
    (hstep : ∀ m ≥ K, f (m + 1) ≤ (1 / 2 : ℝ) * f m) : Summable f := by
  rw [← summable_nat_add_iff K]
  have hle : ∀ j : ℕ, f (j + K) ≤ f K * (1 / 2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc f (j + 1 + K) = f ((j + K) + 1) := by rw [Nat.add_right_comm]
        _ ≤ (1 / 2 : ℝ) * f (j + K) := hstep (j + K) (Nat.le_add_left K j)
        _ ≤ (1 / 2 : ℝ) * (f K * (1 / 2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = f K * (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
  exact (summable_geometric_two.mul_left (f K)).of_nonneg_of_le (fun j ↦ hf (j + K)) hle

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K}
    (hc : ∀ k : ℕ, c + k ≠ 0) (n : ℕ) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩
  exact hc k (by linear_combination hkc)

private lemma summable_pow_div_abs_ascPochhammer_of_ne_zero {d : ℝ} (hd : ∀ k : ℕ, d + k ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun m : ℕ ↦ R ^ m / |(ascPochhammer ℝ m).eval d|) := by
  let K : ℕ := ⌈|d| + 2 * R⌉₊ + 1
  refine summable_of_half_step (fun m ↦ div_nonneg (pow_nonneg hR m) (abs_nonneg _)) K
    fun m hm ↦ ?_
  have hpoch_ne : |(ascPochhammer ℝ m).eval d| ≠ 0 :=
    abs_ne_zero.mpr (ascPochhammer_eval_ne_zero hd m)
  have hdm_ne : |d + (m : ℝ)| ≠ 0 := abs_ne_zero.mpr (hd m)
  have hKm : (⌈|d| + 2 * R⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hdm_ge : 2 * R + 1 ≤ |d + (m : ℝ)| := by
    have h1 : |d| + 2 * R ≤ (⌈|d| + 2 * R⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) ≤ |d + (m : ℝ)| + |d| := by
      calc (m : ℝ) = |(m : ℝ)| := (abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)).symm
        _ = |(d + (m : ℝ)) + (-d)| := by ring_nf
        _ ≤ |d + (m : ℝ)| + |-d| := abs_add_le _ _
        _ = |d + (m : ℝ)| + |d| := by rw [abs_neg]
    linarith
  have hdm_pos : 0 < |d + (m : ℝ)| := by linarith
  have hrat : R / |d + (m : ℝ)| ≤ 1 / 2 := by
    rw [div_le_iff₀ hdm_pos]; linarith
  calc R ^ (m + 1) / |(ascPochhammer ℝ (m + 1)).eval d|
      = (R / |d + (m : ℝ)|) * (R ^ m / |(ascPochhammer ℝ m).eval d|) := by
        rw [pow_succ, ascPochhammer_succ_eval, abs_mul]
        field_simp [hpoch_ne, hdm_ne]
    _ ≤ (1 / 2 : ℝ) * (R ^ m / |(ascPochhammer ℝ m).eval d|) :=
        mul_le_mul_of_nonneg_right hrat (div_nonneg (pow_nonneg hR m) (abs_nonneg _))

private lemma summable_pow_div_abs_ascPochhammer (d : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun m : ℕ ↦ R ^ m / |(ascPochhammer ℝ m).eval d|) := by
  by_cases hd : ∃ k : ℕ, d + k = 0
  · obtain ⟨k, hk⟩ := hd
    refine summable_of_ne_finset_zero (s := range (k + 1)) fun m hm ↦ ?_
    rw [mem_range, not_lt] at hm
    have h0 : (ascPochhammer ℝ m).eval d = 0 := by
      rw [ascPochhammer_eval_eq_zero_iff]
      exact ⟨k, hm, by linarith⟩
    simp [h0]
  · push Not at hd
    exact summable_pow_div_abs_ascPochhammer_of_ne_zero hd hR

private lemma tsum_prod_pi_fin {n : ℕ} (f : Fin n → ℕ → ℝ)
    (hf : ∀ i, Summable (fun k ↦ ‖f i k‖)) :
    Summable (fun m : Fin n → ℕ ↦ ‖∏ i : Fin n, f i (m i)‖) ∧
      (∑' m : Fin n → ℕ, ∏ i : Fin n, f i (m i)) = ∏ i : Fin n, ∑' k : ℕ, f i k := by
  induction n with
  | zero =>
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_, ?_⟩
    · exact False.elim (hm (Finset.mem_singleton.mpr (Subsingleton.elim m 0)))
    · rw [tsum_eq_single 0 (fun m hm ↦ False.elim (hm (Subsingleton.elim m 0)))]
      simp
  | succ n ih =>
    have ih' := ih (fun i : Fin n ↦ f i.succ) (fun i ↦ hf i.succ)
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
      Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)
    have hprod_eq (p : ℕ × (Fin n → ℕ)) :
        (∏ i : Fin (n + 1), f i (e p i)) = f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
      dsimp [e]
      rw [Fin.prod_univ_succ]
      rfl
    have hnorm_sum :
        Summable (fun p : ℕ × (Fin n → ℕ) ↦ ‖f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)‖) := by
      refine ((hf 0).mul_of_nonneg ih'.1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
        fun p ↦ ?_
      rw [norm_mul]
    have hsum_e : Summable (fun m : Fin (n + 1) → ℕ ↦ ‖∏ i : Fin (n + 1), f i (m i)‖) := by
      rw [← e.summable_iff]
      exact hnorm_sum.congr fun p ↦ by dsimp; rw [hprod_eq p]
    refine ⟨hsum_e, ?_⟩
    rw [← e.tsum_eq]
    have hcongr :
        (∑' p : ℕ × (Fin n → ℕ), ∏ i : Fin (n + 1), f i (e p i)) =
          ∑' p : ℕ × (Fin n → ℕ), f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) :=
      tsum_congr hprod_eq
    have hval_sum :
        Summable (fun p : ℕ × (Fin n → ℕ) ↦ f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) :=
      hnorm_sum.of_norm
    rw [hcongr,
      hval_sum.tsum_prod' (fun k ↦ hval_sum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
    simp_rw [tsum_mul_left, tsum_mul_right, ih'.2]
    rw [Fin.prod_univ_succ]

private lemma norm_lauricellaPsi2_term_le {n : ℕ} (a : ℝ) (c z : Fin n → ℝ) (m : Fin n → ℕ) :
    ‖lauricellaPsi2Coeff a c m * ∏ i, z i ^ m i‖ ≤
      (2 : ℝ) ^ ⌈|a|⌉₊ *
        ∏ i : Fin n, ((2 * (n : ℝ) * |z i|) ^ m i / |(ascPochhammer ℝ (m i)).eval (c i)|) := by
  by_cases hzero : ∃ i : Fin n, (ascPochhammer ℝ (m i)).eval (c i) = 0
  · obtain ⟨i, hi⟩ := hzero
    have hprod0 : ∏ j : Fin n, (ascPochhammer ℝ (m j)).eval (c j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hcoeff0 : lauricellaPsi2Coeff a c m = 0 := by
      rw [lauricellaPsi2Coeff_def, hprod0, zero_mul, div_zero]
    rw [hcoeff0, zero_mul, norm_zero]
    positivity
  · push Not at hzero
    let L : ℕ := ∑ i, m i
    have hL_pos : 0 < (L ! : ℝ) := Nat.cast_pos.mpr L.factorial_pos
    have hm_pos : ∀ i : Fin n, 0 < ((m i)! : ℝ) :=
      fun i ↦ Nat.cast_pos.mpr (m i).factorial_pos
    have hprod_pos : 0 < ∏ i : Fin n, ((m i)! : ℝ) :=
      Finset.prod_pos fun i _ ↦ hm_pos i
    have hfac_div : (L ! : ℝ) / ∏ i, ((m i)! : ℝ) ≤ (n : ℝ) ^ L :=
      div_le_of_le_mul₀ hprod_pos.le (by positivity)
        (by simpa [L, mul_comm] using factorial_le_prod_factorial_mul_pow m)
    have ha_div : |(ascPochhammer ℝ L).eval a| / (L ! : ℝ) ≤ (2 : ℝ) ^ ⌈|a|⌉₊ * (2 : ℝ) ^ L :=
      abs_ascPochhammer_div_factorial_le a L
    have hrew :
        ‖lauricellaPsi2Coeff a c m * ∏ i, z i ^ m i‖ =
          (|(ascPochhammer ℝ L).eval a| / (L ! : ℝ)) * ((L ! : ℝ) / ∏ i, ((m i)! : ℝ)) *
            ∏ i : Fin n, (|z i| ^ m i / |(ascPochhammer ℝ (m i)).eval (c i)|) := by
      rw [Real.norm_eq_abs, lauricellaPsi2Coeff_def, abs_mul, abs_div, abs_mul, abs_prod,
        abs_prod, abs_prod]
      simp only [abs_pow, abs_of_pos (hm_pos _), Finset.prod_div_distrib]
      have hpoch_ne : ∏ i : Fin n, |(ascPochhammer ℝ (m i)).eval (c i)| ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ abs_ne_zero.mpr (hzero i)
      change |(ascPochhammer ℝ L).eval a| /
            ((∏ i : Fin n, |(ascPochhammer ℝ (m i)).eval (c i)|) *
              ∏ i : Fin n, ((m i)! : ℝ)) *
          ∏ i : Fin n, |z i| ^ m i =
        |(ascPochhammer ℝ L).eval a| / (L ! : ℝ) * ((L ! : ℝ) / ∏ i : Fin n, ((m i)! : ℝ)) *
          ((∏ i : Fin n, |z i| ^ m i) / ∏ i : Fin n, |(ascPochhammer ℝ (m i)).eval (c i)|)
      field_simp [hL_pos.ne', hprod_pos.ne', hpoch_ne]
    rw [hrew]
    calc (|(ascPochhammer ℝ L).eval a| / (L ! : ℝ)) * ((L ! : ℝ) / ∏ i, ((m i)! : ℝ)) *
          ∏ i : Fin n, (|z i| ^ m i / |(ascPochhammer ℝ (m i)).eval (c i)|)
        ≤ ((2 : ℝ) ^ ⌈|a|⌉₊ * (2 : ℝ) ^ L) * (n : ℝ) ^ L *
            ∏ i : Fin n, (|z i| ^ m i / |(ascPochhammer ℝ (m i)).eval (c i)|) := by
          gcongr
      _ = (2 : ℝ) ^ ⌈|a|⌉₊ *
            ((∏ i : Fin n, (2 * (n : ℝ)) ^ m i) *
              ∏ i : Fin n, (|z i| ^ m i / |(ascPochhammer ℝ (m i)).eval (c i)|)) := by
          rw [Finset.prod_pow_eq_pow_sum, mul_pow]
          ring
      _ = (2 : ℝ) ^ ⌈|a|⌉₊ *
            ∏ i : Fin n,
              ((2 * (n : ℝ) * |z i|) ^ m i / |(ascPochhammer ℝ (m i)).eval (c i)|) := by
          congr 1
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [mul_pow]
          ring

/-- Global absolute convergence of Lauricella's `Ψ₂^(n)` series on `ℝ^n` whenever none of the
denominator parameters `c i` is a nonpositive integer. -/
theorem summable_norm_lauricellaPsi2 {n : ℕ} (a : ℝ) {c : Fin n → ℝ}
    (hc : ∀ i (k : ℕ), c i + k ≠ 0) (z : Fin n → ℝ) :
    Summable (fun m : Fin n → ℕ ↦ ‖lauricellaPsi2Coeff a c m * ∏ i, z i ^ m i‖) := by
  let f : Fin n → ℕ → ℝ := fun i k ↦
    (2 * (n : ℝ) * |z i|) ^ k / |(ascPochhammer ℝ k).eval (c i)|
  have hf_sum : ∀ i, Summable (fun k ↦ ‖f i k‖) := fun i ↦ by
    have h := summable_pow_div_abs_ascPochhammer_of_ne_zero (hc i)
      (by positivity : 0 ≤ 2 * (n : ℝ) * |z i|)
    refine h.congr fun k ↦ ?_
    dsimp only [f]
    rw [Real.norm_of_nonneg (by positivity)]
  have hprod_sum : Summable (fun m : Fin n → ℕ ↦ (2 : ℝ) ^ ⌈|a|⌉₊ * ∏ i, f i (m i)) := by
    have h0 := (tsum_prod_pi_fin f hf_sum).1.mul_left ((2 : ℝ) ^ ⌈|a|⌉₊)
    refine h0.congr fun m ↦ ?_
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ by dsimp [f]; positivity)]
  exact hprod_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun m ↦ norm_lauricellaPsi2_term_le a c z m

/-- Global summability of Lauricella's `Ψ₂^(n)` series on `ℝ^n` whenever none of the
denominator parameters `c i` is a nonpositive integer. -/
theorem summable_lauricellaPsi2 {n : ℕ} (a : ℝ) {c : Fin n → ℝ}
    (hc : ∀ i (k : ℕ), c i + k ≠ 0) (z : Fin n → ℝ) :
    Summable (fun m : Fin n → ℕ ↦ lauricellaPsi2Coeff a c m * ∏ i, z i ^ m i) :=
  (summable_norm_lauricellaPsi2 a hc z).of_norm

private lemma summable_lauricellaPsi2_uncond {n : ℕ} (a : ℝ) (c z : Fin n → ℝ) :
    Summable (fun m : Fin n → ℕ ↦ lauricellaPsi2Coeff a c m * ∏ i, z i ^ m i) := by
  let f : Fin n → ℕ → ℝ := fun i k ↦
    (2 * (n : ℝ) * |z i|) ^ k / |(ascPochhammer ℝ k).eval (c i)|
  have hf_sum : ∀ i, Summable (fun k ↦ ‖f i k‖) := fun i ↦ by
    have h := summable_pow_div_abs_ascPochhammer (c i) (by positivity : 0 ≤ 2 * (n : ℝ) * |z i|)
    refine h.congr fun k ↦ ?_
    dsimp only [f]
    rw [Real.norm_of_nonneg (by positivity)]
  have hprod_sum : Summable (fun m : Fin n → ℕ ↦ (2 : ℝ) ^ ⌈|a|⌉₊ * ∏ i, f i (m i)) := by
    have h0 := (tsum_prod_pi_fin f hf_sum).1.mul_left ((2 : ℝ) ^ ⌈|a|⌉₊)
    refine h0.congr fun m ↦ ?_
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ by dsimp [f]; positivity)]
  exact (hprod_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun m ↦ norm_lauricellaPsi2_term_le a c z m).of_norm

end Convergence

/-! ### 3. Low-Dimensional Specializations -/

section Specializations

/-- Zero-variable specialization: `lauricellaPsi2 a c z = 1` when `n = 0`. -/
theorem lauricellaPsi2_finZero (a : ℝ) (c z : Fin 0 → ℝ) : lauricellaPsi2 a c z = 1 := by
  rw [lauricellaPsi2_def, tsum_eq_single 0]
  · simp [lauricellaPsi2Coeff_def]
  · intro m hm
    exact False.elim (hm (Subsingleton.elim m 0))

/-- One-variable unit-parameter specialization: `lauricellaPsi2 1 ![1] ![x] = Real.exp x`. -/
theorem lauricellaPsi2_finOne_one_one (x : ℝ) : lauricellaPsi2 1 ![1] ![x] = Real.exp x := by
  rw [lauricellaPsi2_def, ← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq, Real.exp_eq_exp_ℝ,
    ← (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  simp only [lauricellaPsi2Coeff_def, Equiv.funUnique_symm_apply, Fin.sum_univ_one,
    Fin.prod_univ_one, Matrix.cons_val_zero, ascPochhammer_eval_one, uniqueElim_const]
  field_simp [hk]

/-- Two-variable specialization matching Humbert's bivariate confluent hypergeometric series:
`lauricellaPsi2 a ![c₁, c₂] ![x, y] = humbertPsi2 a c₁ c₂ x y`. -/
theorem lauricellaPsi2_finTwo_eq_humbertPsi2 (a c₁ c₂ x y : ℝ) :
    lauricellaPsi2 a ![c₁, c₂] ![x, y] = humbertPsi2 a c₁ c₂ x y := by
  rw [lauricellaPsi2_def, humbertPsi2_def, ← (finTwoArrowEquiv ℕ).symm.tsum_eq]
  have hsum :
      Summable (fun pq : ℕ × ℕ ↦
        lauricellaPsi2Coeff a ![c₁, c₂] ((finTwoArrowEquiv ℕ).symm pq) *
          ∏ i : Fin 2, ![x, y] i ^ ((finTwoArrowEquiv ℕ).symm pq i)) :=
    (finTwoArrowEquiv ℕ).symm.summable_iff.mpr
      (summable_lauricellaPsi2_uncond a ![c₁, c₂] ![x, y])
  rw [hsum.tsum_prod' (fun p ↦ hsum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
  refine tsum_congr fun p ↦ tsum_congr fun q ↦ ?_
  simp only [finTwoArrowEquiv_symm_apply, lauricellaPsi2Coeff_def, humbertPsi2Coeff_def,
    Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]

end Specializations

/-! ### 4. Laplace Integral of a Product of `₀F₁(; 1; a_l z)` Functions -/

section LaplaceIntegral

private lemma hypergeometric0F1_one_ofReal_eq_tsum (x : ℝ) :
    (Complex.hypergeometric0F1 (1 : ℂ) (x : ℂ)).re =
      ∑' k : ℕ, x ^ k / ((k ! : ℝ) * (k ! : ℝ)) := by
  have h1 : ∀ k : ℕ, (1 : ℝ) + k ≠ 0 := fun k ↦ by positivity
  simpa only [ascPochhammer_eval_one, Complex.ofReal_one] using
    (Complex.hasSum_hypergeometric0F1_ofReal h1 x).tsum_eq.symm

private lemma summable_norm_pow_div_factorial_sq (x : ℝ) :
    Summable (fun k : ℕ ↦ ‖x ^ k / ((k ! : ℝ) * (k ! : ℝ))‖) := by
  refine (Real.summable_pow_div_factorial |x|).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ ?_
  have hk_ge : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast k.factorial_pos
  have hk_pos : 0 < (k ! : ℝ) := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hk_pos]
  calc |x| ^ k / ((k ! : ℝ) * (k ! : ℝ))
      ≤ |x| ^ k / ((k ! : ℝ) * 1) := by gcongr
    _ = |x| ^ k / (k ! : ℝ) := by rw [mul_one]

private def psi2LaplaceTerm {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) (z : ℝ) : ℝ :=
  Real.exp (-z) * (∏ l : Fin n, a l ^ m l / (((m l)! : ℝ) * ((m l)! : ℝ))) * z ^ (∑ l, m l)

private lemma exp_neg_mul_prod_hypergeometric0F1_eq_tsum {n : ℕ} (a : Fin n → ℝ) (z : ℝ) :
    Real.exp (-z) *
        ∏ l : Fin n, (Complex.hypergeometric0F1 (1 : ℂ) ((a l * z : ℝ) : ℂ)).re =
      ∑' m : Fin n → ℕ, psi2LaplaceTerm a m z := by
  let f : Fin n → ℕ → ℝ := fun l k ↦ (a l * z) ^ k / ((k ! : ℝ) * (k ! : ℝ))
  have hprod_tsum :
      ∏ l : Fin n, (Complex.hypergeometric0F1 (1 : ℂ) ((a l * z : ℝ) : ℂ)).re =
        ∑' m : Fin n → ℕ, ∏ l : Fin n, f l (m l) := by
    have h := (tsum_prod_pi_fin f (fun l ↦ summable_norm_pow_div_factorial_sq (a l * z))).2
    rw [h]
    refine Finset.prod_congr rfl fun l _ ↦ hypergeometric0F1_one_ofReal_eq_tsum (a l * z)
  rw [hprod_tsum, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hterm :
      (∏ l : Fin n, f l (m l)) =
        (∏ l : Fin n, a l ^ m l / (((m l)! : ℝ) * ((m l)! : ℝ))) * z ^ (∑ l, m l) := by
    have hsplit :
        (∏ l : Fin n, f l (m l)) =
          ∏ l : Fin n, ((a l ^ m l / (((m l)! : ℝ) * ((m l)! : ℝ))) * z ^ m l) := by
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      dsimp [f]
      rw [mul_pow]
      ring
    rw [hsplit, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hterm, psi2LaplaceTerm, mul_assoc]

private lemma integrableOn_psi2LaplaceTerm {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) :
    IntegrableOn (psi2LaplaceTerm a m) (Set.Ioi 0) := by
  let L : ℕ := ∑ l, m l
  have hconv :
      IntegrableOn (fun z : ℝ ↦ Real.exp (-z) * z ^ ((L : ℝ) + 1 - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (L : ℝ) + 1)
  have hmul := hconv.const_mul (∏ l : Fin n, a l ^ m l / (((m l)! : ℝ) * ((m l)! : ℝ)))
  refine IntegrableOn.congr_fun hmul (fun z hz ↦ ?_) measurableSet_Ioi
  have hz_pos : 0 < z := hz
  have hpow : z ^ ((L : ℝ) + 1 - 1) = z ^ L := by
    rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [psi2LaplaceTerm, hpow]
  ring

private lemma integral_Ioi_psi2LaplaceTerm {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) :
    ∫ z in Set.Ioi (0 : ℝ), psi2LaplaceTerm a m z =
      lauricellaPsi2Coeff 1 (fun _ ↦ 1) m * ∏ l, a l ^ m l := by
  let L : ℕ := ∑ l, m l
  have hcongr :
      ∫ z in Set.Ioi (0 : ℝ), psi2LaplaceTerm a m z =
        ∫ z in Set.Ioi (0 : ℝ),
          (∏ l : Fin n, a l ^ m l / (((m l)! : ℝ) * ((m l)! : ℝ))) *
            (z ^ ((L : ℝ) + 1 - 1) * Real.exp (-(1 * z))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hz_pos : 0 < z := hz
    have hpow : z ^ ((L : ℝ) + 1 - 1) = z ^ L := by
      rw [add_sub_cancel_right, Real.rpow_natCast]
    rw [psi2LaplaceTerm, hpow, one_mul]
    ring
  rw [hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : (0 : ℝ) < (L : ℝ) + 1) zero_lt_one,
    Real.Gamma_nat_eq_factorial L, div_one, Real.one_rpow, one_mul]
  simp only [lauricellaPsi2Coeff_def, ascPochhammer_eval_one, Finset.prod_div_distrib]
  change ((∏ l : Fin n, a l ^ m l) / ∏ l : Fin n, ((m l)! : ℝ) * ((m l)! : ℝ)) * (L ! : ℝ) =
    (L ! : ℝ) / ((∏ l : Fin n, ((m l)! : ℝ)) * ∏ l : Fin n, ((m l)! : ℝ)) *
      ∏ l : Fin n, a l ^ m l
  rw [Finset.prod_mul_distrib]
  ring

private lemma integral_Ioi_norm_psi2LaplaceTerm {n : ℕ} (a : Fin n → ℝ) (m : Fin n → ℕ) :
    ∫ z in Set.Ioi (0 : ℝ), ‖psi2LaplaceTerm a m z‖ =
      (∏ l : Fin n, |a l| ^ m l / (((m l)! : ℝ) * ((m l)! : ℝ))) * ((∑ l, m l)! : ℝ) := by
  let L : ℕ := ∑ l, m l
  have hcongr :
      ∫ z in Set.Ioi (0 : ℝ), ‖psi2LaplaceTerm a m z‖ =
        ∫ z in Set.Ioi (0 : ℝ),
          (∏ l : Fin n, |a l| ^ m l / (((m l)! : ℝ) * ((m l)! : ℝ))) *
            (z ^ ((L : ℝ) + 1 - 1) * Real.exp (-(1 * z))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hz_pos : 0 < z := hz
    have hpow : z ^ ((L : ℝ) + 1 - 1) = z ^ L := by
      rw [add_sub_cancel_right, Real.rpow_natCast]
    rw [psi2LaplaceTerm, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos hz_pos _), abs_prod, hpow, one_mul]
    have habs : (∏ l : Fin n, |a l ^ m l / (((m l)! : ℝ) * ((m l)! : ℝ))|) =
        ∏ l : Fin n, |a l| ^ m l / (((m l)! : ℝ) * ((m l)! : ℝ)) := by
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      have hm_pos : 0 < ((m l)! : ℝ) := Nat.cast_pos.mpr (m l).factorial_pos
      rw [abs_div, abs_pow, abs_mul, abs_of_pos hm_pos]
    rw [habs]
    ring
  rw [hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : (0 : ℝ) < (L : ℝ) + 1) zero_lt_one,
    Real.Gamma_nat_eq_factorial L, div_one, Real.one_rpow, one_mul]

private lemma summable_integral_Ioi_norm_psi2LaplaceTerm {n : ℕ} (a : Fin n → ℝ) :
    Summable (fun m : Fin n → ℕ ↦ ∫ z in Set.Ioi (0 : ℝ), ‖psi2LaplaceTerm a m z‖) := by
  let f : Fin n → ℕ → ℝ := fun l k ↦ ((n : ℝ) * |a l|) ^ k / (k ! : ℝ)
  have hf_sum : ∀ l, Summable (fun k ↦ ‖f l k‖) := fun l ↦ by
    refine (Real.summable_pow_div_factorial ((n : ℝ) * |a l|)).congr fun k ↦ ?_
    dsimp only [f]
    rw [Real.norm_of_nonneg (by positivity)]
  have hprod_sum : Summable (fun m : Fin n → ℕ ↦ ∏ l : Fin n, f l (m l)) := by
    refine (tsum_prod_pi_fin f hf_sum).1.congr fun m ↦ ?_
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun l _ ↦ by dsimp [f]; positivity)]
  refine hprod_sum.of_nonneg_of_le
    (fun m ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [integral_Ioi_norm_psi2LaplaceTerm]
  let L : ℕ := ∑ l, m l
  have hm_pos : ∀ l : Fin n, 0 < ((m l)! : ℝ) := fun l ↦ Nat.cast_pos.mpr (m l).factorial_pos
  have hprod_pos : 0 < ∏ l : Fin n, ((m l)! : ℝ) := Finset.prod_pos fun l _ ↦ hm_pos l
  have hfac_div : (L ! : ℝ) / ∏ l, ((m l)! : ℝ) ≤ (n : ℝ) ^ L :=
    div_le_of_le_mul₀ hprod_pos.le (by positivity)
      (by simpa [L, mul_comm] using factorial_le_prod_factorial_mul_pow m)
  have hrew :
      (∏ l : Fin n, |a l| ^ m l / (((m l)! : ℝ) * ((m l)! : ℝ))) * (L ! : ℝ) =
        ((L ! : ℝ) / ∏ l, ((m l)! : ℝ)) * ∏ l : Fin n, (|a l| ^ m l / ((m l)! : ℝ)) := by
    simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    field_simp [hprod_pos.ne']
  rw [hrew]
  calc ((L ! : ℝ) / ∏ l, ((m l)! : ℝ)) * ∏ l : Fin n, (|a l| ^ m l / ((m l)! : ℝ))
      ≤ (n : ℝ) ^ L * ∏ l : Fin n, (|a l| ^ m l / ((m l)! : ℝ)) := by gcongr
    _ = (∏ l : Fin n, (n : ℝ) ^ m l) * ∏ l : Fin n, (|a l| ^ m l / ((m l)! : ℝ)) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ = ∏ l : Fin n, f l (m l) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        dsimp [f]
        rw [mul_pow]
        ring

/-- **Integrability of Laplace integrand of `∏ l, ₀F₁(; 1; a_l z)`** (Saigo–Tuan 1992):
for any `n : ℕ` and `a : Fin n → ℝ`, the function
`z ↦ Real.exp (-z) * ∏ l, (Complex.hypergeometric0F1 1 (a l * z)).re` is integrable on
`Set.Ioi 0`. -/
theorem integrableOn_exp_neg_mul_prod_hypergeometric0F1 {n : ℕ} (a : Fin n → ℝ) :
    IntegrableOn
      (fun z : ℝ ↦
        Real.exp (-z) *
          ∏ l : Fin n, (Complex.hypergeometric0F1 (1 : ℂ) ((a l * z : ℝ) : ℂ)).re)
      (Set.Ioi 0) := by
  have h1C : ∀ k : ℕ, (1 : ℂ) + k ≠ 0 := fun k ↦ by
    exact_mod_cast (by positivity : (1 : ℝ) + k ≠ 0)
  have h0F1_cont : Continuous (Complex.hypergeometric0F1 (1 : ℂ)) :=
    continuousOn_univ.mp (Complex.analyticOnNhd_hypergeometric0F1 h1C).continuousOn
  have hg_cont :
      Continuous fun z : ℝ ↦
        Real.exp (-z) *
          ∏ l : Fin n, (Complex.hypergeometric0F1 (1 : ℂ) ((a l * z : ℝ) : ℂ)).re := by
    refine Continuous.mul (Real.continuous_exp.comp continuous_neg) ?_
    refine continuous_finsetProd Finset.univ fun l _ ↦ ?_
    exact Complex.continuous_re.comp (h0F1_cont.comp (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)))
  have hsum_int := summable_integral_Ioi_norm_psi2LaplaceTerm a
  have hlt_top :
      (∑' m : Fin n → ℕ,
        ∫⁻ z in Set.Ioi (0 : ℝ), ‖psi2LaplaceTerm a m z‖ₑ) < ⊤ := by
    have hint_nn (m : Fin n → ℕ) :
        0 ≤ ∫ z in Set.Ioi (0 : ℝ), ‖psi2LaplaceTerm a m z‖ :=
      integral_nonneg fun z ↦ norm_nonneg (psi2LaplaceTerm a m z)
    let gNN : (Fin n → ℕ) → NNReal := fun m ↦
      ⟨∫ z in Set.Ioi (0 : ℝ), ‖psi2LaplaceTerm a m z‖, hint_nn m⟩
    have heq (m : Fin n → ℕ) :
        ∫⁻ z in Set.Ioi (0 : ℝ), ‖psi2LaplaceTerm a m z‖ₑ = (gNN m : ENNReal) := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrableOn_psi2LaplaceTerm a m)]
      exact ENNReal.ofReal_eq_coe_nnreal (hint_nn m)
    simp_rw [heq]
    exact (ENNReal.tsum_coe_ne_top_iff_summable_coe.2 hsum_int).lt_top
  refine ⟨hg_cont.aestronglyMeasurable, ?_⟩
  have hmeas_term (m : Fin n → ℕ) :
      AEMeasurable (fun z : ℝ ↦ ‖psi2LaplaceTerm a m z‖ₑ) (volume.restrict (Set.Ioi 0)) := by
    have hcont_m : Continuous (psi2LaplaceTerm a m) := by
      change Continuous fun z : ℝ ↦
        Real.exp (-z) * (∏ l : Fin n, a l ^ m l / (((m l)! : ℝ) * ((m l)! : ℝ))) *
          z ^ (∑ l, m l)
      fun_prop
    exact hcont_m.eNorm.aemeasurable
  calc ∫⁻ z in Set.Ioi (0 : ℝ),
        ‖Real.exp (-z) *
          ∏ l : Fin n, (Complex.hypergeometric0F1 (1 : ℂ) ((a l * z : ℝ) : ℂ)).re‖ₑ
      = ∫⁻ z in Set.Ioi (0 : ℝ), ‖∑' m : Fin n → ℕ, psi2LaplaceTerm a m z‖ₑ := by
        simp_rw [exp_neg_mul_prod_hypergeometric0F1_eq_tsum]
    _ ≤ ∫⁻ z in Set.Ioi (0 : ℝ), ∑' m : Fin n → ℕ, ‖psi2LaplaceTerm a m z‖ₑ :=
        lintegral_mono fun z ↦ eNorm_tsum_le_tsum_eNorm
    _ = ∑' m : Fin n → ℕ, ∫⁻ z in Set.Ioi (0 : ℝ), ‖psi2LaplaceTerm a m z‖ₑ :=
        lintegral_tsum hmeas_term
    _ < ⊤ := hlt_top

/-- **Laplace integral of a product of `₀F₁(; 1; a_l z)` functions** (Saigo–Tuan 1992):
for any `n : ℕ` and `a : Fin n → ℝ`,
`∫ z in Set.Ioi 0, Real.exp (-z) * ∏ l, (Complex.hypergeometric0F1 1 (a l * z)).re =`
`lauricellaPsi2 1 (fun _ ↦ 1) a`. -/
theorem integral_Ioi_exp_neg_mul_prod_hypergeometric0F1_eq_lauricellaPsi2 {n : ℕ}
    (a : Fin n → ℝ) :
    ∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z) *
          ∏ l : Fin n, (Complex.hypergeometric0F1 (1 : ℂ) ((a l * z : ℝ) : ℂ)).re =
      lauricellaPsi2 1 (fun _ ↦ 1) a := by
  simp_rw [exp_neg_mul_prod_hypergeometric0F1_eq_tsum]
  rw [← integral_tsum_of_summable_integral_norm
    (integrableOn_psi2LaplaceTerm a) (summable_integral_Ioi_norm_psi2LaplaceTerm a)]
  rw [lauricellaPsi2_def]
  exact tsum_congr fun m ↦ integral_Ioi_psi2LaplaceTerm a m

end LaplaceIntegral

/-! ### 5. Non-Vacuity and Positivity Witnesses -/

section Witnesses

/-- Concrete evaluation witness: `lauricellaPsi2 1 ![1] ![1] = Real.exp 1`. -/
theorem lauricellaPsi2_finOne_one_one_one :
    lauricellaPsi2 1 ![1] ![1] = Real.exp 1 :=
  lauricellaPsi2_finOne_one_one 1

/-- Strict positivity of every unit-parameter Lauricella `Ψ₂^(n)` coefficient over `ℝ`. -/
theorem lauricellaPsi2Coeff_one_one_pos {n : ℕ} (m : Fin n → ℕ) :
    0 < lauricellaPsi2Coeff (1 : ℝ) (fun _ ↦ 1) m := by
  rw [lauricellaPsi2Coeff_def]
  simp only [ascPochhammer_eval_one]
  positivity

end Witnesses

end Hypergeometric

end
