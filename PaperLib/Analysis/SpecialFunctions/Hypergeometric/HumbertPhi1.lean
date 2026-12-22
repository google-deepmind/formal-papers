module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Appell
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Humbert's Confluent Bivariate Hypergeometric Function $\Phi_1$

This module develops the formal, complex-analytic, integral, and confluent-limit theory of
Humbert's confluent bivariate hypergeometric function $\Phi_1(a, b; c; x, y)$:

1. **Definitions and formal series**: multi-index coefficients `Hypergeometric.humbertPhi1Coeff`
   over any field `K`, formal bivariate power series `Hypergeometric.humbertPhi1Series` in
   `MvPowerSeries (Fin 2) K`, complex function `Hypergeometric.humbertPhi1`, identification with
   `kampeDeFeriet ![a] ![b] ![] ![c] ![] ![]`, and coordinate-axis reductions to Gauss's `₂F₁`
   along `y = 0` and Kummer's `₁F₁` along `x = 0`.
2. **Absolute convergence and iterated expansions**: absolute summability on `‖x‖ < 1`, `y : ℂ`
   away from nonpositive integer poles of `c`, together with iterated expansions in shifted
   `Complex.kummerM` functions along `x` and shifted `ordinaryHypergeometric` functions along `y`.
3. **Euler integral and confluent limit from Appell's $F_1$**: Euler integral representation for
   `c = a + 1` with `0 < a.re`, and uniform dominated convergence proving the confluent limit
   `appellF1 a b μ c x (y / μ) → humbertPhi1 a b c x y` as `‖μ‖ → ∞`.

## Main declarations

* `Hypergeometric.humbertPhi1Coeff`, `Hypergeometric.humbertPhi1Coeff_def`,
  `Hypergeometric.humbertPhi1Coeff_zero_zero`,
  `Hypergeometric.humbertPhi1Coeff_eq_kampeDeFerietCoeff`.
* `Hypergeometric.humbertPhi1Series`, `Hypergeometric.humbertPhi1Series_def`,
  `Hypergeometric.coeff_humbertPhi1Series`,
  `Hypergeometric.humbertPhi1Series_eq_kampeDeFerietSeries`.
* `Hypergeometric.humbertPhi1`, `Hypergeometric.humbertPhi1_def`,
  `Hypergeometric.humbertPhi1_eq_kampeDeFeriet`, `Hypergeometric.humbertPhi1_zero_zero`,
  `Hypergeometric.humbertPhi1_zero_right_eq_ordinaryHypergeometric`,
  `Hypergeometric.humbertPhi1_zero_left_eq_kummerM`.
* `Hypergeometric.summable_norm_humbertPhi1`, `Hypergeometric.summable_humbertPhi1`,
  `Hypergeometric.hasSum_humbertPhi1`, `Hypergeometric.humbertPhi1_eq_tsum_prod`,
  `Hypergeometric.humbertPhi1_eq_tsum_kummerM`,
  `Hypergeometric.humbertPhi1_eq_tsum_ordinaryHypergeometric`.
* `Hypergeometric.humbertPhi1_eq_integral_succ`,
  `Hypergeometric.tendsto_appellF1_comp_div_eq_humbertPhi1`.
* `Hypergeometric.summable_humbertPhi1_witness`, `Hypergeometric.humbertPhi1_zero_left_witness`.

## References

* Khalid Ahbli, *Closed-form expressions, generating function and Mehler-Heine type formula for
  the associated Meixner polynomials and some applications*, arXiv:2103.08367 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Hypergeometric

open Complex Finset MeasureTheory Polynomial
open scoped Nat

/-! ### 1. Definitions, Formal Power Series, and Basic Reductions -/

section Definitions

/-- Coefficient `(a)_{m+n} (b)_m / ((c)_{m+n} m! n!)` of Humbert's confluent bivariate
hypergeometric series `Φ₁` over a field `K`. -/
def humbertPhi1Coeff {K : Type*} [Field K] (a b c : K) (m n : ℕ) : K :=
  ((ascPochhammer K (m + n)).eval a * (ascPochhammer K m).eval b) /
    ((ascPochhammer K (m + n)).eval c * (m ! : K) * (n ! : K))

/-- Definitional expansion of `Hypergeometric.humbertPhi1Coeff`. -/
theorem humbertPhi1Coeff_def {K : Type*} [Field K] (a b c : K) (m n : ℕ) :
    humbertPhi1Coeff a b c m n =
      ((ascPochhammer K (m + n)).eval a * (ascPochhammer K m).eval b) /
        ((ascPochhammer K (m + n)).eval c * (m ! : K) * (n ! : K)) := by
  rfl

/-- Constant-term normalization `humbertPhi1Coeff a b c 0 0 = 1`. -/
@[simp, grind =]
theorem humbertPhi1Coeff_zero_zero {K : Type*} [Field K] (a b c : K) :
    humbertPhi1Coeff a b c 0 0 = 1 := by
  simp [humbertPhi1Coeff_def]

/-- Identification of `humbertPhi1Coeff` with `kampeDeFerietCoeff ![a] ![b] ![] ![c] ![] ![]`.
-/
theorem humbertPhi1Coeff_eq_kampeDeFerietCoeff {K : Type*} [Field K] (a b c : K) (m n : ℕ) :
    humbertPhi1Coeff a b c m n =
      kampeDeFerietCoeff ![a] ![b] ![] ![c] ![] ![] m n := by
  simp [humbertPhi1Coeff_def, kampeDeFerietCoeff_def, mul_assoc]

/-- Formal bivariate power series in `MvPowerSeries (Fin 2) K` for Humbert's `Φ₁`. -/
def humbertPhi1Series {K : Type*} [Field K] (a b c : K) : MvPowerSeries (Fin 2) K :=
  fun nu ↦ humbertPhi1Coeff a b c (nu 0) (nu 1)

/-- Definitional expansion of `Hypergeometric.humbertPhi1Series`. -/
theorem humbertPhi1Series_def {K : Type*} [Field K] (a b c : K) :
    humbertPhi1Series a b c = fun nu ↦ humbertPhi1Coeff a b c (nu 0) (nu 1) := by
  rfl

/-- Coefficient extraction for `Hypergeometric.humbertPhi1Series`. -/
@[simp, grind =]
theorem coeff_humbertPhi1Series {K : Type*} [Field K] (a b c : K) (nu : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff nu (humbertPhi1Series a b c) =
      humbertPhi1Coeff a b c (nu 0) (nu 1) := by
  rfl

/-- Identification of `humbertPhi1Series` with `kampeDeFerietSeries ![a] ![b] ![] ![c] ![] ![]`.
-/
theorem humbertPhi1Series_eq_kampeDeFerietSeries {K : Type*} [Field K] (a b c : K) :
    humbertPhi1Series a b c = kampeDeFerietSeries ![a] ![b] ![] ![c] ![] ![] := by
  ext nu
  rw [coeff_humbertPhi1Series, coeff_kampeDeFerietSeries, humbertPhi1Coeff_eq_kampeDeFerietCoeff]

/-- Complex Humbert confluent bivariate hypergeometric function
`Φ₁(a, b; c; x, y) = ∑' mn : ℕ × ℕ, humbertPhi1Coeff a b c mn.1 mn.2 * x ^ mn.1 * y ^ mn.2`. -/
def humbertPhi1 (a b c x y : ℂ) : ℂ :=
  ∑' mn : ℕ × ℕ, humbertPhi1Coeff a b c mn.1 mn.2 * x ^ mn.1 * y ^ mn.2

/-- Definitional expansion of `Hypergeometric.humbertPhi1`. -/
theorem humbertPhi1_def (a b c x y : ℂ) :
    humbertPhi1 a b c x y =
      ∑' mn : ℕ × ℕ, humbertPhi1Coeff a b c mn.1 mn.2 * x ^ mn.1 * y ^ mn.2 := by
  rfl

/-- Identification of `humbertPhi1` with `kampeDeFeriet ![a] ![b] ![] ![c] ![] ![] x y`. -/
theorem humbertPhi1_eq_kampeDeFeriet (a b c x y : ℂ) :
    humbertPhi1 a b c x y = kampeDeFeriet ![a] ![b] ![] ![c] ![] ![] x y := by
  simp only [humbertPhi1_def, kampeDeFeriet_def, humbertPhi1Coeff_eq_kampeDeFerietCoeff]

/-- Origin evaluation `humbertPhi1 a b c 0 0 = 1`. -/
@[simp, grind =]
theorem humbertPhi1_zero_zero (a b c : ℂ) : humbertPhi1 a b c 0 0 = 1 := by
  rw [humbertPhi1_eq_kampeDeFeriet, kampeDeFeriet_zero_zero]

/-- Reduction of `humbertPhi1` along `y = 0` to Gauss's `ordinaryHypergeometric a b c x`. -/
theorem humbertPhi1_zero_right_eq_ordinaryHypergeometric (a b c x : ℂ) :
    humbertPhi1 a b c x 0 = ordinaryHypergeometric a b c x := by
  rw [humbertPhi1_def, ordinaryHypergeometric_eq_tsum]
  have htsum :
      ∑' mn : ℕ × ℕ, humbertPhi1Coeff a b c mn.1 mn.2 * x ^ mn.1 * (0 : ℂ) ^ mn.2 =
        ∑' m : ℕ, humbertPhi1Coeff a b c m 0 * x ^ m * (0 : ℂ) ^ 0 := by
    refine (Function.Injective.tsum_eq (g := fun m : ℕ ↦ (m, 0))
      (fun _ _ h ↦ (Prod.mk.inj h).1) ?_).symm
    rintro ⟨m, n⟩ hmn
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨m, rfl⟩
    · exact False.elim (hmn (by simp [zero_pow hn]))
  rw [htsum]
  refine tsum_congr fun m ↦ ?_
  simp only [humbertPhi1Coeff_def, smul_eq_mul, add_zero, Nat.factorial_zero, Nat.cast_one,
    mul_one, pow_zero]
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- Reduction of `humbertPhi1` along `x = 0` to Kummer's `Complex.kummerM a c y`. -/
theorem humbertPhi1_zero_left_eq_kummerM (a b c y : ℂ) :
    humbertPhi1 a b c 0 y = Complex.kummerM a c y := by
  rw [humbertPhi1_def, Complex.kummerM_def]
  have htsum :
      ∑' mn : ℕ × ℕ, humbertPhi1Coeff a b c mn.1 mn.2 * (0 : ℂ) ^ mn.1 * y ^ mn.2 =
        ∑' n : ℕ, humbertPhi1Coeff a b c 0 n * (0 : ℂ) ^ 0 * y ^ n := by
    refine (Function.Injective.tsum_eq (g := fun n : ℕ ↦ (0, n))
      (fun _ _ h ↦ (Prod.mk.inj h).2) ?_).symm
    rintro ⟨m, n⟩ hmn
    rcases eq_or_ne m 0 with rfl | hm
    · exact ⟨n, rfl⟩
    · exact False.elim (hmn (by simp [zero_pow hm]))
  rw [htsum]
  refine tsum_congr fun n ↦ ?_
  simp only [humbertPhi1Coeff_def, zero_add, ascPochhammer_zero, eval_one, mul_one,
    Nat.factorial_zero, Nat.cast_one, pow_zero]

end Definitions

/-! ### 2. Absolute Convergence and Iterated Hypergeometric Expansions -/

section Convergence

private lemma exists_le_mul_pow_of_step {f : ℕ → ℝ} {r : ℝ} (hr : 1 ≤ r)
    (hf : ∀ n, 0 ≤ f n) (K : ℕ) (hstep : ∀ N, K ≤ N → f (N + 1) ≤ r * f N) :
    ∃ C > 0, ∀ N : ℕ, f N ≤ C * r ^ N := by
  let C : ℝ := 1 + ∑ k ∈ range (K + 1), f k
  have hsum_nn : 0 ≤ ∑ k ∈ range (K + 1), f k := sum_nonneg fun k _ ↦ hf k
  refine ⟨C, by dsimp [C]; linarith, fun N ↦ ?_⟩
  induction N with
  | zero =>
    have hle : f 0 ≤ ∑ k ∈ range (K + 1), f k :=
      single_le_sum (fun k _ ↦ hf k) (mem_range.mpr (Nat.zero_lt_succ K))
    dsimp [C]; linarith [pow_zero r]
  | succ N ih =>
    by_cases hNK : N + 1 ≤ K
    · have hle : f (N + 1) ≤ ∑ k ∈ range (K + 1), f k :=
        single_le_sum (fun k _ ↦ hf k) (mem_range.mpr (Nat.lt_succ_of_le hNK))
      have hpow : (1 : ℝ) ≤ r ^ (N + 1) := one_le_pow₀ hr
      dsimp [C]; nlinarith
    · calc f (N + 1) ≤ r * f N := hstep N (by omega)
        _ ≤ r * (C * r ^ N) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = C * r ^ (N + 1) := by rw [pow_succ]; ring

private lemma exists_norm_ascPochhammer_div_factorial_le (u : ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ N : ℕ, ‖(ascPochhammer ℂ N).eval u‖ / (N ! : ℝ) ≤ C * (1 + η) ^ N := by
  let r : ℕ → ℝ := fun N ↦ ‖(ascPochhammer ℂ N).eval u‖ / (N ! : ℝ)
  obtain ⟨K, hK⟩ := exists_nat_gt (‖u‖ / η)
  refine exists_le_mul_pow_of_step (by linarith)
    (fun k ↦ div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) K fun N hKN ↦ ?_
  have hfac_pos : (0 : ℝ) < (N ! : ℝ) := Nat.cast_pos.mpr N.factorial_pos
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hrec : r (N + 1) = r N * (‖u + (N : ℂ)‖ / ((N : ℝ) + 1)) := by
    dsimp only [r]
    rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp [hfac_pos.ne', hN1_pos.ne']
  have hKN1 : (K : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : K ≤ N + 1)
  have huN : ‖u‖ ≤ η * ((N : ℝ) + 1) :=
    ((div_lt_iff₀ hη).mp hK).le.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hKN1 hη.le)
  have hstep : ‖u + (N : ℂ)‖ / ((N : ℝ) + 1) ≤ 1 + η := by
    rw [div_le_iff₀ hN1_pos]
    calc ‖u + (N : ℂ)‖ ≤ ‖u‖ + ‖(N : ℂ)‖ := norm_add_le u (N : ℂ)
      _ = ‖u‖ + (N : ℝ) := by rw [Complex.norm_natCast]
      _ ≤ η * ((N : ℝ) + 1) + ((N : ℝ) + 1) := by linarith
      _ = (1 + η) * ((N : ℝ) + 1) := by ring
  change r (N + 1) ≤ (1 + η) * r N
  rw [hrec, mul_comm]
  exact mul_le_mul_of_nonneg_right hstep
    (div_nonneg (norm_nonneg ((ascPochhammer ℂ N).eval u)) (Nat.cast_nonneg N !))

private lemma ascPochhammer_eval_ne_zero_of_add_ne_zero {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (N : ℕ) : (ascPochhammer ℂ N).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩
  exact hc k (by linear_combination hkc)

private lemma exists_factorial_div_norm_ascPochhammer_le {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ N : ℕ, (N ! : ℝ) / ‖(ascPochhammer ℂ N).eval c‖ ≤ C * (1 + η) ^ N := by
  let s : ℕ → ℝ := fun N ↦ (N ! : ℝ) / ‖(ascPochhammer ℂ N).eval c‖
  obtain ⟨K, hK⟩ := exists_nat_gt ((1 + (1 + η) * ‖c‖) / η)
  refine exists_le_mul_pow_of_step (by linarith)
    (fun k ↦ div_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) K fun N hKN ↦ ?_
  have hpoch_ne : ‖(ascPochhammer ℂ N).eval c‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (ascPochhammer_eval_ne_zero_of_add_ne_zero hc N)
  have hcn_pos : 0 < ‖c + (N : ℂ)‖ := norm_pos_iff.mpr (hc N)
  have hrec : s (N + 1) = s N * (((N : ℝ) + 1) / ‖c + (N : ℂ)‖) := by
    dsimp only [s]
    rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp [hpoch_ne, hcn_pos.ne']
  have hKN' : (K : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hKN
  have hN_mul : 1 + (1 + η) * ‖c‖ < η * (N : ℝ) := ((div_lt_iff₀ hη).mp hK).trans_le
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hKN' hη.le)
  have hrev : (N : ℝ) - ‖c‖ ≤ ‖c + (N : ℂ)‖ := by
    have htri : (N : ℝ) ≤ ‖c + (N : ℂ)‖ + ‖c‖ := by
      calc (N : ℝ) = ‖(N : ℂ)‖ := (Complex.norm_natCast N).symm
        _ = ‖(c + (N : ℂ)) + (-c)‖ := by ring_nf
        _ ≤ ‖c + (N : ℂ)‖ + ‖-c‖ := norm_add_le _ _
        _ = ‖c + (N : ℂ)‖ + ‖c‖ := by rw [norm_neg]
    linarith
  have hstep : ((N : ℝ) + 1) / ‖c + (N : ℂ)‖ ≤ 1 + η := by
    rw [div_le_iff₀ hcn_pos]
    have hlin : (N : ℝ) + 1 ≤ (1 + η) * ((N : ℝ) - ‖c‖) := by
      rw [show (1 + η) * ((N : ℝ) - ‖c‖) = (N : ℝ) + η * (N : ℝ) - (1 + η) * ‖c‖ by ring]
      linarith
    exact hlin.trans (mul_le_mul_of_nonneg_left hrev (by positivity))
  change s (N + 1) ≤ (1 + η) * s N
  rw [hrec, mul_comm]
  exact mul_le_mul_of_nonneg_right hstep
    (div_nonneg (Nat.cast_nonneg N !) (norm_nonneg ((ascPochhammer ℂ N).eval c)))

private lemma exists_eta_cube_mul_lt_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ η : ℝ, 0 < η ∧ (1 + η) ^ 3 * s < 1 := by
  let η : ℝ := (1 - s) / 8
  have hη : 0 < η := by dsimp [η]; linarith
  have hη1 : η ≤ 1 := by dsimp [η]; linarith
  have hpow : (1 + η) ^ 3 ≤ 1 + 7 * η := by
    have h2 : η ^ 2 ≤ η := by nlinarith
    have h3 : η ^ 3 ≤ η := by nlinarith
    nlinarith
  have hmul : (1 + 7 * η) * s < 1 := by
    have h1 : (1 + 7 * η) * s = 1 - (1 - s) * (1 - 7 / 8 * s) := by dsimp [η]; ring
    have h2 : 0 < (1 - s) * (1 - 7 / 8 * s) := mul_pos (by linarith) (by linarith)
    linarith
  exact ⟨η, hη, (mul_le_mul_of_nonneg_right hpow hs0).trans_lt hmul⟩

private lemma ascPochhammer_eval_add_nat_complex (m n : ℕ) (u : ℂ) :
    (ascPochhammer ℂ (m + n)).eval u =
      (ascPochhammer ℂ m).eval u * (ascPochhammer ℂ n).eval (u + m) := by
  have h1 : (X + (m : ℂ[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ ℂ) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp

/-- Norm summability of Humbert's `Φ₁` series on `‖x‖ < 1` and any `y : ℂ` away from poles
`c + n = 0`. -/
theorem summable_norm_humbertPhi1 (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {x : ℂ} (hx : ‖x‖ < 1) (y : ℂ) :
    Summable (fun mn : ℕ × ℕ ↦ ‖humbertPhi1Coeff a b c mn.1 mn.2 * x ^ mn.1 * y ^ mn.2‖) := by
  obtain ⟨η, hη, hη_lt⟩ := exists_eta_cube_mul_lt_one (norm_nonneg x) hx
  let q : ℝ := (1 + η) ^ 3 * ‖x‖
  let r : ℝ := (1 + η) ^ 2 * ‖y‖
  have hq0 : 0 ≤ q := by positivity
  have hr0 : 0 ≤ r := by positivity
  obtain ⟨C₁, _, hC₁⟩ := exists_norm_ascPochhammer_div_factorial_le a hη
  obtain ⟨C₂, _, hC₂⟩ := exists_factorial_div_norm_ascPochhammer_le hc hη
  obtain ⟨C₃, _, hC₃⟩ := exists_norm_ascPochhammer_div_factorial_le b hη
  have hprod :
      Summable (fun mn : ℕ × ℕ ↦ (C₁ * C₂ * C₃) * (q ^ mn.1 * (r ^ mn.2 / (mn.2 ! : ℝ)))) :=
    ((summable_geometric_of_lt_one hq0 hη_lt).mul_of_nonneg (Real.summable_pow_div_factorial r)
      (fun _ ↦ pow_nonneg hq0 _)
      (fun _ ↦ div_nonneg (pow_nonneg hr0 _) (Nat.cast_nonneg _))).mul_left _
  refine hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨m, n⟩ ↦ ?_
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hmn_ne : ((m + n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + n).factorial_ne_zero
  have hpc_ne : ‖(ascPochhammer ℂ (m + n)).eval c‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (ascPochhammer_eval_ne_zero_of_add_ne_zero hc (m + n))
  have hnorm_eq : ‖humbertPhi1Coeff a b c m n * x ^ m * y ^ n‖ =
      (‖(ascPochhammer ℂ (m + n)).eval a‖ / ((m + n)! : ℝ)) *
        (((m + n)! : ℝ) / ‖(ascPochhammer ℂ (m + n)).eval c‖) *
        (‖(ascPochhammer ℂ m).eval b‖ / (m ! : ℝ)) * ‖x‖ ^ m * (‖y‖ ^ n / (n ! : ℝ)) := by
    simp only [humbertPhi1Coeff_def, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    field_simp [hm_ne, hn_ne, hmn_ne, hpc_ne]
  have hraw : ‖humbertPhi1Coeff a b c m n * x ^ m * y ^ n‖ ≤
      (C₁ * (1 + η) ^ (m + n)) * (C₂ * (1 + η) ^ (m + n)) *
        (C₃ * (1 + η) ^ m) * ‖x‖ ^ m * (‖y‖ ^ n / (n ! : ℝ)) := by
    rw [hnorm_eq]
    gcongr
    · exact hC₁ (m + n)
    · exact hC₂ (m + n)
    · exact hC₃ m
  refine hraw.trans_eq ?_
  dsimp only [q, r]
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  field_simp [hn_ne]
  ring

/-- Summability of Humbert's `Φ₁` series on `‖x‖ < 1` and any `y : ℂ` away from poles `c + n = 0`.
-/
theorem summable_humbertPhi1 (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {x : ℂ} (hx : ‖x‖ < 1) (y : ℂ) :
    Summable (fun mn : ℕ × ℕ ↦ humbertPhi1Coeff a b c mn.1 mn.2 * x ^ mn.1 * y ^ mn.2) :=
  (summable_norm_humbertPhi1 a b hc hx y).of_norm

/-- `HasSum` formulation of `Hypergeometric.summable_humbertPhi1`. -/
theorem hasSum_humbertPhi1 (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {x : ℂ} (hx : ‖x‖ < 1) (y : ℂ) :
    HasSum (fun mn : ℕ × ℕ ↦ humbertPhi1Coeff a b c mn.1 mn.2 * x ^ mn.1 * y ^ mn.2)
      (humbertPhi1 a b c x y) :=
  (summable_humbertPhi1 a b hc hx y).hasSum

/-- Iterated double-sum formula for `humbertPhi1` on `‖x‖ < 1` and any `y : ℂ`. -/
theorem humbertPhi1_eq_tsum_prod (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {x : ℂ} (hx : ‖x‖ < 1) (y : ℂ) :
    humbertPhi1 a b c x y =
      ∑' m : ℕ, ∑' n : ℕ, humbertPhi1Coeff a b c m n * x ^ m * y ^ n := by
  have hs := summable_humbertPhi1 a b hc hx y
  rw [humbertPhi1_def, hs.tsum_prod' (fun m ↦ hs.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]

/-- Expansion of `humbertPhi1` in `x` with shifted Kummer `₁F₁` coefficients in `y`. -/
theorem humbertPhi1_eq_tsum_kummerM (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {x : ℂ} (hx : ‖x‖ < 1) (y : ℂ) :
    humbertPhi1 a b c x y =
      ∑' m : ℕ,
        ((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b /
          ((ascPochhammer ℂ m).eval c * (m ! : ℂ))) *
          Complex.kummerM (a + m) (c + m) y * x ^ m := by
  rw [humbertPhi1_eq_tsum_prod a b hc hx y]
  refine tsum_congr fun m ↦ ?_
  have hcm : ∀ k : ℕ, (c + m) + k ≠ 0 := fun k ↦ by
    simpa [add_assoc, Nat.cast_add] using hc (m + k)
  have hinner : ∀ n : ℕ, humbertPhi1Coeff a b c m n * x ^ m * y ^ n =
      (((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b /
          ((ascPochhammer ℂ m).eval c * (m ! : ℂ))) * x ^ m) *
        ((ascPochhammer ℂ n).eval (a + m) /
          ((ascPochhammer ℂ n).eval (c + m) * (n ! : ℂ)) * y ^ n) := by
    intro n
    have hcm_ne : (ascPochhammer ℂ m).eval c ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_add_ne_zero hc m
    have hcmn_ne : (ascPochhammer ℂ n).eval (c + m) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_add_ne_zero hcm n
    have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [humbertPhi1Coeff_def, ascPochhammer_eval_add_nat_complex m n a,
      ascPochhammer_eval_add_nat_complex m n c]
    field_simp [hcm_ne, hcmn_ne, hm_ne, hn_ne]
  simp_rw [hinner, tsum_mul_left, (Complex.hasSum_kummerM (a + m) hcm y).tsum_eq]
  ring

/-- Expansion of `humbertPhi1` in `y` with shifted Gauss `₂F₁` coefficients in `x`. -/
theorem humbertPhi1_eq_tsum_ordinaryHypergeometric (a b : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {x : ℂ} (hx : ‖x‖ < 1) (y : ℂ) :
    humbertPhi1 a b c x y =
      ∑' n : ℕ,
        ((ascPochhammer ℂ n).eval a / ((ascPochhammer ℂ n).eval c * (n ! : ℂ))) *
          ordinaryHypergeometric (a + n) b (c + n) x * y ^ n := by
  have hs := summable_humbertPhi1 a b hc hx y
  have hs' : Summable (fun nm : ℕ × ℕ ↦
      humbertPhi1Coeff a b c nm.2 nm.1 * x ^ nm.2 * y ^ nm.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs
  rw [humbertPhi1_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [hs'.tsum_prod' (fun n ↦ hs'.comp_injective (Prod.mk_right_injective n))]
  refine tsum_congr fun n ↦ ?_
  have hcn : ∀ k : ℕ, (c + n) + k ≠ 0 := fun k ↦ by
    simpa [add_assoc, Nat.cast_add] using hc (n + k)
  have hinner : ∀ m : ℕ, humbertPhi1Coeff a b c m n * x ^ m * y ^ n =
      (((ascPochhammer ℂ n).eval a / ((ascPochhammer ℂ n).eval c * (n ! : ℂ))) * y ^ n) *
        (ordinaryHypergeometricCoefficient (a + n) b (c + n) m * x ^ m) := by
    intro m
    have hcn_ne : (ascPochhammer ℂ n).eval c ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_add_ne_zero hc n
    have hcnm_ne : (ascPochhammer ℂ m).eval (c + n) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_add_ne_zero hcn m
    have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [humbertPhi1Coeff_def, add_comm m n, ascPochhammer_eval_add_nat_complex n m a,
      ascPochhammer_eval_add_nat_complex n m c, ordinaryHypergeometricCoefficient]
    field_simp [hcn_ne, hcnm_ne, hm_ne, hn_ne]
  simp_rw [hinner, tsum_mul_left, (hasSum_ordinaryHypergeometric (a + n) b (c + n) hx).tsum_eq]
  ring

end Convergence

/-! ### 3. Euler Integral Representation and Confluent Limit -/

section IntegralAndLimit

private lemma eval_ascPochhammer_succ_left_complex (k : ℕ) (a : ℂ) :
    (ascPochhammer ℂ (k + 1)).eval a = a * (ascPochhammer ℂ k).eval (a + 1) := by
  have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_div_succ_eq {a : ℂ} (ha : 0 < a.re) (k : ℕ) :
    a * (a + k)⁻¹ = (ascPochhammer ℂ k).eval a / (ascPochhammer ℂ k).eval (a + 1) := by
  have hne_ak : a + (k : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hne_a1 : (ascPochhammer ℂ k).eval (a + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_add_ne_zero (fun n h ↦ by
      have hre := congrArg Complex.re h
      simp only [add_re, one_re, natCast_re, zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]) k
  have hsucc : (ascPochhammer ℂ k).eval a * (a + k) = a * (ascPochhammer ℂ k).eval (a + 1) := by
    rw [← ascPochhammer_succ_eval, eval_ascPochhammer_succ_left_complex]
  rw [← div_eq_mul_inv, div_eq_div_iff hne_ak hne_a1]
  exact hsucc.symm

private lemma summable_norm_negBinom (b : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun m : ℕ ↦ ‖(ascPochhammer ℂ m).eval b / (m ! : ℂ) * z ^ m‖) := by
  obtain ⟨η, hη, hη_lt⟩ := exists_eta_cube_mul_lt_one (norm_nonneg z) hz
  obtain ⟨C, _, hC⟩ := exists_norm_ascPochhammer_div_factorial_le b hη
  have hq : (1 + η) * ‖z‖ < 1 :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by decide : 3 ≠ 0))
      (norm_nonneg z)).trans_lt hη_lt
  refine ((summable_geometric_of_lt_one (by positivity) hq).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  calc ‖(ascPochhammer ℂ m).eval b‖ / (m ! : ℝ) * ‖z‖ ^ m
      ≤ C * (1 + η) ^ m * ‖z‖ ^ m :=
        mul_le_mul_of_nonneg_right (hC m) (pow_nonneg (norm_nonneg z) m)
    _ = C * ((1 + η) * ‖z‖) ^ m := by rw [mul_pow]; ring

/-- **Euler integral representation** for `humbertPhi1 a b (a + 1) x y` when `0 < a.re` and
`‖x‖ < 1`. -/
theorem humbertPhi1_eq_integral_succ {a : ℂ} (ha : 0 < a.re) (b : ℂ)
    {x : ℂ} (hx : ‖x‖ < 1) (y : ℂ) :
    humbertPhi1 a b (a + 1) x y =
      a * ∫ u in (0 : ℝ)..1,
        (u : ℂ) ^ (a - 1) * Complex.exp (y * (u : ℂ)) * (1 - x * (u : ℂ)) ^ (-b) := by
  let c₁ : ℕ → ℂ := fun m ↦ (ascPochhammer ℂ m).eval b / (m ! : ℂ) * x ^ m
  let c₂ : ℕ → ℂ := fun n ↦ y ^ n / (n ! : ℂ)
  let G : ℕ × ℕ → ℝ → ℂ := fun mn u ↦ (c₁ mn.1 * c₂ mn.2) * (u : ℂ) ^ (a + mn.1 + mn.2 - 1)
  have hc₁_sum : Summable (fun m : ℕ ↦ ‖c₁ m‖) := summable_norm_negBinom b hx
  have hc₂_sum : Summable (fun n : ℕ ↦ ‖c₂ n‖) :=
    (Real.summable_pow_div_factorial ‖y‖).congr fun n ↦ by simp [c₂]
  have hc₁₂_norm : Summable (fun mn : ℕ × ℕ ↦ ‖c₁ mn.1 * c₂ mn.2‖) := by
    simpa only [norm_mul] using
      hc₁_sum.mul_of_nonneg hc₂_sum (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hG_int : ∀ mn : ℕ × ℕ, Integrable (G mn) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro ⟨m, n⟩
    have hre : -1 < (a + m + n - 1).re := by
      simp only [sub_re, add_re, natCast_re, one_re]
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_cpow' hre)).const_mul (c₁ m * c₂ n)
  have hpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (a.re - 1)) (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hG_sum : Summable (fun mn : ℕ × ℕ ↦ ∫ u in Set.Ioc (0 : ℝ) 1, ‖G mn u‖) := by
    refine (hc₁₂_norm.mul_right (∫ u in Set.Ioc (0 : ℝ) 1, u ^ (a.re - 1))).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun ⟨m, n⟩ ↦ ?_
    have hnorm_le : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        ‖G (m, n) u‖ ≤ ‖c₁ m * c₂ n‖ * u ^ (a.re - 1) := by
      intro u hu
      have hu0 : 0 < u := hu.1
      have hre : (a + (m : ℂ) + (n : ℂ) - 1).re = a.re - 1 + ((m + n : ℕ) : ℝ) := by
        simp only [sub_re, add_re, natCast_re, one_re, Nat.cast_add]; ring
      dsimp only [G]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, hre, Real.rpow_add hu0,
        Real.rpow_natCast]
      have hle : u ^ (a.re - 1) * u ^ (m + n) ≤ u ^ (a.re - 1) :=
        mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _) (pow_le_one₀ hu0.le hu.2)
      exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    calc ∫ u in Set.Ioc (0 : ℝ) 1, ‖G (m, n) u‖
        ≤ ∫ u in Set.Ioc (0 : ℝ) 1, ‖c₁ m * c₂ n‖ * u ^ (a.re - 1) :=
          setIntegral_mono_on (hG_int (m, n)).norm (hpow_int.const_mul _) measurableSet_Ioc hnorm_le
      _ = ‖c₁ m * c₂ n‖ * ∫ u in Set.Ioc (0 : ℝ) 1, u ^ (a.re - 1) := integral_const_mul _ _
  have htsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hG_sum
  have hpointwise : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (∑' mn : ℕ × ℕ, G mn u) =
        (u : ℂ) ^ (a - 1) * Complex.exp (y * (u : ℂ)) * (1 - x * (u : ℂ)) ^ (-b) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have hxu : ‖x * (u : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
      exact (mul_le_of_le_one_right (norm_nonneg x) hu1).trans_lt hx
    have h1 : HasSum (fun m : ℕ ↦ c₁ m * (u : ℂ) ^ m) ((1 - x * (u : ℂ)) ^ (-b)) :=
      (Complex.hasSum_one_sub_cpow_neg b hxu).congr_fun fun m ↦ by
        dsimp only [c₁]; rw [mul_pow]; ring
    have h2 : HasSum (fun n : ℕ ↦ c₂ n * (u : ℂ) ^ n) (Complex.exp (y * (u : ℂ))) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp (y * (u : ℂ))).congr_fun fun n ↦ by
        dsimp only [c₂]; rw [mul_pow]; ring
    have hprod_sum : Summable (fun mn : ℕ × ℕ ↦
        (c₁ mn.1 * (u : ℂ) ^ mn.1) * (c₂ mn.2 * (u : ℂ) ^ mn.2)) := by
      refine Summable.of_norm ?_
      refine hc₁₂_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨m, n⟩ ↦ ?_
      have hp1 : u ^ m ≤ 1 := pow_le_one₀ hu0.le hu1
      have hp2 : u ^ n ≤ 1 := pow_le_one₀ hu0.le hu1
      calc ‖(c₁ m * (u : ℂ) ^ m) * (c₂ n * (u : ℂ) ^ n)‖
          = (‖c₁ m‖ * ‖c₂ n‖) * (u ^ m * u ^ n) := by
            rw [norm_mul (c₁ m * (u : ℂ) ^ m), norm_mul (c₁ m), norm_mul (c₂ n),
              norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
            ring
        _ ≤ (‖c₁ m‖ * ‖c₂ n‖) * 1 :=
            mul_le_mul_of_nonneg_left
              ((mul_le_mul hp1 hp2 (pow_nonneg hu0.le n) zero_le_one).trans_eq (one_mul 1))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖c₁ m * c₂ n‖ := by rw [mul_one, ← norm_mul]
    have hmul := (h1.mul h2 hprod_sum).mul_left ((u : ℂ) ^ (a - 1))
    rw [show (u : ℂ) ^ (a - 1) * Complex.exp (y * (u : ℂ)) * (1 - x * (u : ℂ)) ^ (-b) =
        (u : ℂ) ^ (a - 1) * ((1 - x * (u : ℂ)) ^ (-b) * Complex.exp (y * (u : ℂ))) by ring]
    refine (hmul.congr_fun fun ⟨m, n⟩ ↦ ?_).tsum_eq
    have hu_ne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu0.ne'
    have hcpow : (u : ℂ) ^ (a - 1) * (u : ℂ) ^ m * (u : ℂ) ^ n =
        (u : ℂ) ^ (a + m + n - 1) := by
      rw [← cpow_natCast (u : ℂ) m, ← cpow_natCast (u : ℂ) n, ← cpow_add _ _ hu_ne,
        ← cpow_add _ _ hu_ne]
      congr 1; ring
    dsimp only [G]
    rw [← hcpow]; ring
  have hint_eq : (∫ u in Set.Ioc (0 : ℝ) 1, ∑' mn : ℕ × ℕ, G mn u) =
      ∫ u in (0 : ℝ)..1,
        (u : ℂ) ^ (a - 1) * Complex.exp (y * (u : ℂ)) * (1 - x * (u : ℂ)) ^ (-b) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc hpointwise
  rw [hint_eq] at htsum_int
  have hscaled := htsum_int.mul_left a
  rw [humbertPhi1_def]
  refine (hscaled.congr_fun fun ⟨m, n⟩ ↦ ?_).tsum_eq
  symm
  have hre : -1 < (a + m + n - 1).re := by
    simp only [sub_re, add_re, natCast_re, one_re]
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  have hamn_ne : a + (m : ℂ) + (n : ℂ) ≠ 0 := fun h ↦ by
    have hr := congrArg Complex.re h
    simp only [add_re, natCast_re, zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  have hint_mn : (∫ u in Set.Ioc (0 : ℝ) 1, G (m, n) u) =
      (c₁ m * c₂ n) * (a + (m : ℂ) + (n : ℂ))⁻¹ := by
    dsimp only [G]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_cpow (Or.inl hre)]
    rw [show (a + (m : ℂ) + (n : ℂ) - 1 + 1) = a + m + n by ring,
      ofReal_one, ofReal_zero, Complex.one_cpow, Complex.zero_cpow hamn_ne, sub_zero, one_div]
  rw [hint_mn]
  have hpoch := ascPochhammer_div_succ_eq ha (m + n)
  rw [Nat.cast_add, ← add_assoc] at hpoch
  dsimp only [c₁, c₂]
  rw [humbertPhi1Coeff_def]
  calc a * ((ascPochhammer ℂ m).eval b / (m ! : ℂ) * x ^ m * (y ^ n / (n ! : ℂ)) *
        (a + m + n)⁻¹)
      = (a * (a + m + n)⁻¹) * ((ascPochhammer ℂ m).eval b / ((m ! : ℂ) * (n ! : ℂ))) *
          x ^ m * y ^ n := by ring
    _ = ((ascPochhammer ℂ (m + n)).eval a / (ascPochhammer ℂ (m + n)).eval (a + 1)) *
          ((ascPochhammer ℂ m).eval b / ((m ! : ℂ) * (n ! : ℂ))) * x ^ m * y ^ n := by
        rw [hpoch]
    _ = ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b) /
          ((ascPochhammer ℂ (m + n)).eval (a + 1) * (m ! : ℂ) * (n ! : ℂ)) *
          x ^ m * y ^ n := by ring

private lemma pochhammer_mul_div_pow_eq_prod {μ y : ℂ} (hμ : μ ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval μ * (y / μ) ^ n =
      ∏ j ∈ range n, ((1 + (j : ℂ) / μ) * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, pow_succ, prod_range_succ, ← ih]
    field_simp [hμ]

private lemma pochhammer_mul_div_pow_div_factorial_eq_prod {μ y : ℂ} (hμ : μ ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval μ * (y / μ) ^ n / (n ! : ℂ) =
      ∏ j ∈ range n, ((1 + (j : ℂ) / μ) * y / ((j : ℂ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, pow_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add_one, prod_range_succ, ← ih]
    field_simp [hμ, Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma norm_pochhammer_mul_div_pow_div_factorial_le {μ y : ℂ}
    (hμ1 : 1 ≤ ‖μ‖) (hμy : 4 * ‖y‖ ≤ ‖μ‖) (n : ℕ) :
    let K : ℕ := Nat.ceil (4 * ‖y‖)
    let M₀ : ℝ := (1 + (K : ℝ)) * (‖y‖ + 1)
    ‖(ascPochhammer ℂ n).eval μ * (y / μ) ^ n‖ / (n ! : ℝ) ≤ (2 * M₀) ^ K * (1 / 2) ^ n := by
  intro K M₀
  have hμ0 : 0 < ‖μ‖ := lt_of_lt_of_le zero_lt_one hμ1
  have hμ_ne : μ ≠ 0 := norm_pos_iff.mp hμ0
  have hM₀1 : 1 ≤ M₀ := by
    dsimp only [M₀]
    nlinarith [Nat.cast_nonneg (α := ℝ) K, norm_nonneg y]
  have hM₀_nn : 0 ≤ M₀ := zero_le_one.trans hM₀1
  have h_eq : ‖(ascPochhammer ℂ n).eval μ * (y / μ) ^ n‖ / (n ! : ℝ) =
      ‖∏ j ∈ range n, ((1 + (j : ℂ) / μ) * y / ((j : ℂ) + 1))‖ := by
    rw [← Complex.norm_natCast n !, ← norm_div,
      pochhammer_mul_div_pow_div_factorial_eq_prod hμ_ne n]
  rw [h_eq]
  refine (Finset.norm_prod_le _ _).trans ?_
  have hlt_K : ∀ j : ℕ, j < K → ‖(1 + (j : ℂ) / μ) * y / ((j : ℂ) + 1)‖ ≤ M₀ := by
    intro j hjK
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hden : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
      rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
    have h1j : ‖1 + (j : ℂ) / μ‖ ≤ 1 + (K : ℝ) := by
      calc ‖1 + (j : ℂ) / μ‖
          ≤ ‖(1 : ℂ)‖ + ‖(j : ℂ) / μ‖ := norm_add_le _ _
        _ = 1 + (j : ℝ) / ‖μ‖ := by rw [norm_one, norm_div, Complex.norm_natCast]
        _ ≤ 1 + (j : ℝ) := by gcongr; exact div_le_self (Nat.cast_nonneg j) hμ1
        _ ≤ 1 + (K : ℝ) := by gcongr
    rw [norm_div, norm_mul, hden]
    calc ‖1 + (j : ℂ) / μ‖ * ‖y‖ / ((j : ℝ) + 1)
        ≤ ‖1 + (j : ℂ) / μ‖ * ‖y‖ :=
          div_le_self (mul_nonneg (norm_nonneg _) (norm_nonneg y))
            (by linarith [Nat.cast_nonneg (α := ℝ) j])
      _ ≤ (1 + (K : ℝ)) * (‖y‖ + 1) :=
          mul_le_mul h1j (by linarith) (norm_nonneg y) (by positivity)
  have hge_K : ∀ j : ℕ, K ≤ j → ‖(1 + (j : ℂ) / μ) * y / ((j : ℂ) + 1)‖ ≤ 1 / 2 := by
    intro j hKj
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj1_ne : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
    have h4y : 4 * ‖y‖ ≤ (j : ℝ) + 1 :=
      (Nat.le_ceil (4 * ‖y‖)).trans (by exact_mod_cast (by omega : K ≤ j + 1))
    have hsplit : (1 + (j : ℂ) / μ) * y / ((j : ℂ) + 1) =
        y / ((j : ℂ) + 1) + ((j : ℂ) / ((j : ℂ) + 1)) * (y / μ) := by
      field_simp [hj1_ne, hμ_ne]
    have hden : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
      rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
    have h1 : ‖y / ((j : ℂ) + 1)‖ ≤ 1 / 4 := by
      rw [norm_div, hden, div_le_iff₀ hj1_pos]
      linarith
    have h2 : ‖((j : ℂ) / ((j : ℂ) + 1)) * (y / μ)‖ ≤ 1 / 4 := by
      rw [norm_mul, norm_div, norm_div, Complex.norm_natCast, hden]
      have ha : (j : ℝ) / ((j : ℝ) + 1) ≤ 1 :=
        (div_le_one hj1_pos).mpr (by linarith)
      have hb : ‖y‖ / ‖μ‖ ≤ 1 / 4 := by
        rw [div_le_iff₀ hμ0]
        linarith
      exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul _)
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  by_cases hnK : n ≤ K
  · have hprod_le : ∏ j ∈ range n, ‖(1 + (j : ℂ) / μ) * y / ((j : ℂ) + 1)‖ ≤ M₀ ^ n := by
      calc ∏ j ∈ range n, ‖(1 + (j : ℂ) / μ) * y / ((j : ℂ) + 1)‖
          ≤ ∏ _j ∈ range n, M₀ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              fun j hj ↦ hlt_K j (lt_of_lt_of_le (mem_range.mp hj) hnK)
        _ = M₀ ^ n := by rw [prod_const, card_range]
    have hpow_half : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hnK
    have hM_le : M₀ ^ n ≤ M₀ ^ K := pow_le_pow_right₀ hM₀1 hnK
    calc ∏ j ∈ range n, ‖(1 + (j : ℂ) / μ) * y / ((j : ℂ) + 1)‖
        ≤ M₀ ^ K := hprod_le.trans hM_le
      _ = M₀ ^ K * ((2 : ℝ) ^ K * (1 / 2 : ℝ) ^ K) := by
          rw [← mul_pow]; norm_num
      _ ≤ M₀ ^ K * ((2 : ℝ) ^ K * (1 / 2 : ℝ) ^ n) := by
          gcongr
      _ = (2 * M₀) ^ K * (1 / 2 : ℝ) ^ n := by
          rw [mul_pow 2 M₀]; ring
  · have hKn : K ≤ n := Nat.le_of_not_le hnK
    have h1 : ∏ j ∈ range K, ‖(1 + (j : ℂ) / μ) * y / ((j : ℂ) + 1)‖ ≤ M₀ ^ K := by
      calc ∏ j ∈ range K, ‖(1 + (j : ℂ) / μ) * y / ((j : ℂ) + 1)‖
          ≤ ∏ _j ∈ range K, M₀ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ hlt_K j (mem_range.mp hj)
        _ = M₀ ^ K := by rw [prod_const, card_range]
    have h2 :
        ∏ j ∈ range (n - K),
            ‖(1 + ((K + j : ℕ) : ℂ) / μ) * y / (((K + j : ℕ) : ℂ) + 1)‖ ≤
          (1 / 2 : ℝ) ^ (n - K) := by
      calc ∏ j ∈ range (n - K),
            ‖(1 + ((K + j : ℕ) : ℂ) / μ) * y / (((K + j : ℕ) : ℂ) + 1)‖
          ≤ ∏ _j ∈ range (n - K), (1 / 2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              fun j _ ↦ hge_K (K + j) (Nat.le_add_right K j)
        _ = (1 / 2 : ℝ) ^ (n - K) := by rw [prod_const, card_range]
    have hpow : M₀ ^ K * (1 / 2 : ℝ) ^ (n - K) = (2 * M₀) ^ K * (1 / 2 : ℝ) ^ n := by
      have hn_eq : n = K + (n - K) := (Nat.add_sub_of_le hKn).symm
      conv_rhs => rw [hn_eq, pow_add, mul_pow 2 M₀]
      have h2K : (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ K = 1 := by rw [← mul_pow]; norm_num
      calc M₀ ^ K * (1 / 2 : ℝ) ^ (n - K)
          = M₀ ^ K * ((2 : ℝ) ^ K * (1 / 2 : ℝ) ^ K) * (1 / 2 : ℝ) ^ (n - K) := by
            rw [h2K, mul_one]
        _ = (2 : ℝ) ^ K * M₀ ^ K * ((1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) ^ (n - K)) := by ring
    calc ∏ j ∈ range n, ‖(1 + (j : ℂ) / μ) * y / ((j : ℂ) + 1)‖
        = (∏ j ∈ range K, ‖(1 + (j : ℂ) / μ) * y / ((j : ℂ) + 1)‖) *
            ∏ j ∈ range (n - K),
              ‖(1 + ((K + j : ℕ) : ℂ) / μ) * y / (((K + j : ℕ) : ℂ) + 1)‖ := by
          conv_lhs => rw [← Nat.add_sub_of_le hKn, prod_range_add]
      _ ≤ M₀ ^ K * (1 / 2 : ℝ) ^ (n - K) :=
          mul_le_mul h1 h2 (prod_nonneg fun _ _ ↦ norm_nonneg _) (pow_nonneg hM₀_nn K)
      _ = (2 * M₀) ^ K * (1 / 2 : ℝ) ^ n := hpow

/-- **Confluent limit from Appell's `F₁` to Humbert's `Φ₁`**: for `c + k ≠ 0` (`∀ k : ℕ`) and
`‖x‖ < 1`, `appellF1 a b μ c x (y / μ) → humbertPhi1 a b c x y` as `‖μ‖ → ∞`. -/
theorem tendsto_appellF1_comp_div_eq_humbertPhi1 (a b : ℂ) {c : ℂ}
    (hc : ∀ k : ℕ, c + k ≠ 0) {x : ℂ} (hx : ‖x‖ < 1) (y : ℂ) :
    Filter.Tendsto (fun μ : ℂ ↦ appellF1 a b μ c x (y / μ))
      (Filter.comap norm Filter.atTop) (nhds (humbertPhi1 a b c x y)) := by
  simp_rw [appellF1_eq_tsum_prod]
  rw [humbertPhi1_def]
  let s : ℝ := max ‖x‖ (1 / 2 : ℝ)
  have hs0 : 0 ≤ s := le_max_of_le_right (by norm_num)
  have hs1 : s < 1 := max_lt hx (by norm_num)
  obtain ⟨η, hη, hη_lt⟩ := exists_eta_cube_mul_lt_one hs0 hs1
  let q₁ : ℝ := (1 + η) ^ 3 * ‖x‖
  let q₂ : ℝ := (1 + η) ^ 3 * (1 / 2 : ℝ)
  have hq₁0 : 0 ≤ q₁ := by positivity
  have hq₂0 : 0 ≤ q₂ := by positivity
  have hq₁1 : q₁ < 1 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans_lt hη_lt
  have hq₂1 : q₂ < 1 :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans_lt hη_lt
  obtain ⟨C₁, _, hC₁⟩ := exists_norm_ascPochhammer_div_factorial_le a hη
  obtain ⟨C₂, _, hC₂⟩ := exists_factorial_div_norm_ascPochhammer_le hc hη
  obtain ⟨C₃, _, hC₃⟩ := exists_norm_ascPochhammer_div_factorial_le b hη
  let K : ℕ := Nat.ceil (4 * ‖y‖)
  let M₀ : ℝ := (1 + (K : ℝ)) * (‖y‖ + 1)
  let C : ℝ := C₁ * C₂ * C₃ * (2 * M₀) ^ K
  let bound : ℕ × ℕ → ℝ := fun mn ↦ C * (q₁ ^ mn.1 * q₂ ^ mn.2)
  have hbound_sum : Summable bound :=
    ((summable_geometric_of_lt_one hq₁0 hq₁1).mul_of_nonneg
      (summable_geometric_of_lt_one hq₂0 hq₂1)
      (fun _ ↦ pow_nonneg hq₁0 _) (fun _ ↦ pow_nonneg hq₂0 _)).mul_left C
  refine tendsto_tsum_of_dominated_convergence hbound_sum ?_ ?_
  · rintro ⟨m, n⟩
    have hdiv : ∀ j : ℕ, Filter.Tendsto (fun μ : ℂ ↦ (j : ℂ) / μ)
        (Filter.comap norm Filter.atTop) (nhds 0) := by
      intro j
      rw [Metric.tendsto_nhds]
      intro ε hε
      refine (Filter.tendsto_comap.eventually
        (Filter.eventually_ge_atTop (max 1 ((j : ℝ) / ε + 1)))).mono fun μ hμ ↦ ?_
      have hμ0 : 0 < ‖μ‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hμ)
      have hjμ : (j : ℝ) / ε < ‖μ‖ :=
        lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hμ)
      rw [dist_zero_right, norm_div, Complex.norm_natCast]
      exact (div_lt_iff₀ hμ0).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hjμ)
    have hprod_lim : Filter.Tendsto (fun μ : ℂ ↦ ∏ j ∈ range n, ((1 + (j : ℂ) / μ) * y))
        (Filter.comap norm Filter.atTop) (nhds (y ^ n)) := by
      induction n with
      | zero => simp
      | succ k ih =>
        simp_rw [prod_range_succ, pow_succ]
        refine ih.mul ?_
        simpa using (tendsto_const_nhds (x := (1 : ℂ)).add (hdiv k)).mul_const y
    have hpoch_lim : Filter.Tendsto (fun μ : ℂ ↦ (ascPochhammer ℂ n).eval μ * (y / μ) ^ n)
        (Filter.comap norm Filter.atTop) (nhds (y ^ n)) := by
      refine hprod_lim.congr' ?_
      refine (Filter.tendsto_comap.eventually (Filter.eventually_ge_atTop (1 : ℝ))).mono
        fun μ hμ ↦ ?_
      have hμ_ne : μ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hμ)
      exact (pochhammer_mul_div_pow_eq_prod hμ_ne n).symm
    have heq : ∀ μ : ℂ, appellF1Coeff a b μ c m n * x ^ m * (y / μ) ^ n =
        (((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b) /
            ((ascPochhammer ℂ (m + n)).eval c * (m ! : ℂ) * (n ! : ℂ)) * x ^ m) *
          ((ascPochhammer ℂ n).eval μ * (y / μ) ^ n) := fun μ ↦ by
      rw [appellF1Coeff_apply]; ring
    simp_rw [heq, humbertPhi1Coeff_def]
    simpa [mul_assoc] using
      hpoch_lim.const_mul
        (((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b) /
          ((ascPochhammer ℂ (m + n)).eval c * (m ! : ℂ) * (n ! : ℂ)) * x ^ m)
  · refine (Filter.tendsto_comap.eventually
        (Filter.eventually_ge_atTop (max 1 (4 * ‖y‖)))).mono fun μ hμ ⟨m, n⟩ ↦ ?_
    have hμ1 : 1 ≤ ‖μ‖ := le_trans (le_max_left _ _) hμ
    have hμy : 4 * ‖y‖ ≤ ‖μ‖ := le_trans (le_max_right _ _) hμ
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hmn_ne : ((m + n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + n).factorial_ne_zero
    have hpc_ne : ‖(ascPochhammer ℂ (m + n)).eval c‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (ascPochhammer_eval_ne_zero_of_add_ne_zero hc (m + n))
    have hnorm_eq : ‖appellF1Coeff a b μ c m n * x ^ m * (y / μ) ^ n‖ =
        (‖(ascPochhammer ℂ (m + n)).eval a‖ / ((m + n)! : ℝ)) *
          (((m + n)! : ℝ) / ‖(ascPochhammer ℂ (m + n)).eval c‖) *
          (‖(ascPochhammer ℂ m).eval b‖ / (m ! : ℝ)) * ‖x‖ ^ m *
          (‖(ascPochhammer ℂ n).eval μ * (y / μ) ^ n‖ / (n ! : ℝ)) := by
      simp only [appellF1Coeff_apply, norm_mul, norm_div, norm_inv, norm_pow, Complex.norm_natCast]
      field_simp [hm_ne, hn_ne, hmn_ne, hpc_ne]
    have hraw : ‖appellF1Coeff a b μ c m n * x ^ m * (y / μ) ^ n‖ ≤
        (C₁ * (1 + η) ^ (m + n)) * (C₂ * (1 + η) ^ (m + n)) *
          (C₃ * (1 + η) ^ m) * ‖x‖ ^ m * ((2 * M₀) ^ K * (1 / 2) ^ n) := by
      rw [hnorm_eq]
      gcongr
      · exact hC₁ (m + n)
      · exact hC₂ (m + n)
      · exact hC₃ m
      · exact norm_pochhammer_mul_div_pow_div_factorial_le hμ1 hμy n
    have h1n : (1 : ℝ) ≤ (1 + η) ^ n := one_le_pow₀ (by linarith)
    calc ‖appellF1Coeff a b μ c m n * x ^ m * (y / μ) ^ n‖
        ≤ (C₁ * (1 + η) ^ (m + n)) * (C₂ * (1 + η) ^ (m + n)) *
            (C₃ * (1 + η) ^ m) * ‖x‖ ^ m * ((2 * M₀) ^ K * (1 / 2) ^ n) * 1 := by
          rw [mul_one]; exact hraw
      _ ≤ (C₁ * (1 + η) ^ (m + n)) * (C₂ * (1 + η) ^ (m + n)) *
            (C₃ * (1 + η) ^ m) * ‖x‖ ^ m * ((2 * M₀) ^ K * (1 / 2) ^ n) * (1 + η) ^ n :=
          mul_le_mul_of_nonneg_left h1n (by positivity)
      _ = bound (m, n) := by
          dsimp only [bound, C, q₁, q₂]
          rw [mul_pow ((1 + η) ^ 3), mul_pow ((1 + η) ^ 3), ← pow_mul, ← pow_mul]
          ring

end IntegralAndLimit

/-! ### 4. Concrete Convergence and Axis Witnesses -/

section Witnesses

/-- Concrete convergence witness for `humbertPhi1` with large `y`: at `(a, b, c) = (1, 2, 3)` and
`(x, y) = (1 / 2, 7)`, the Humbert `Φ₁` series is summable. -/
theorem summable_humbertPhi1_witness :
    Summable (fun mn : ℕ × ℕ ↦
      humbertPhi1Coeff (1 : ℂ) 2 3 mn.1 mn.2 * (1 / 2 : ℂ) ^ mn.1 * (7 : ℂ) ^ mn.2) := by
  refine summable_humbertPhi1 1 2 (fun n h ↦ ?_) (by norm_num) 7
  have hre := congrArg Complex.re h
  simp only [add_re, re_ofNat, natCast_re, zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Concrete left-axis witness: `humbertPhi1 1 2 1 0 y = Complex.exp y`. -/
theorem humbertPhi1_zero_left_witness (y : ℂ) :
    humbertPhi1 (1 : ℂ) 2 1 0 y = Complex.exp y := by
  rw [humbertPhi1_zero_left_eq_kummerM]
  refine Complex.kummerM_self (fun n h ↦ ?_) y
  have hre := congrArg Complex.re h
  simp only [add_re, one_re, natCast_re, zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

end Witnesses

end Hypergeometric
