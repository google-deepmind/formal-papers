module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Appell
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Kampé de Fériet Link, Pfaff Transformation, and Euler Integral for Appell's `F₁`

This module extends `PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1` with:

1. **Kampé de Fériet and bivariate `MvPowerSeries` bridges**: identification of
   `Hypergeometric.appellF1Coeff` and `Hypergeometric.appellF1` with
   `kampeDeFeriet ![a] ![b₁] ![b₂] ![c] ![] ![]`, and the formal bivariate power series
   `Hypergeometric.appellF1Series` in `MvPowerSeries (Fin 2) K`.
2. **Iterated shifted-Gauss `₂F₁` expansions**: expansions of `appellF1` on the open unit
   bidisc `‖x‖ < 1`, `‖y‖ < 1` away from poles `c + n = 0` in either variable.
3. **Bivariate Pfaff transformation and complex Euler integral**: Pfaff's transformation
   `appellF1 a b₁ b₂ c x y = (1 - x) ^ (-b₁) * (1 - y) ^ (-b₂) *`
   `appellF1 (c - a) b₁ b₂ c (x / (x - 1)) (y / (y - 1))` and the complex Euler integral for
   `c = a + 1` with `0 < a.re`.

## Main declarations

* `Hypergeometric.appellF1Coeff_eq_kampeDeFerietCoeff`, `Hypergeometric.appellF1Series`,
  `Hypergeometric.appellF1Series_def`, `Hypergeometric.coeff_appellF1Series`,
  `Hypergeometric.appellF1Series_eq_kampeDeFerietSeries`,
  `Hypergeometric.appellF1_eq_kampeDeFeriet`.
* `Hypergeometric.appellF1_eq_tsum_ordinaryHypergeometric`,
  `Hypergeometric.appellF1_eq_tsum_ordinaryHypergeometric_right`.
* `Hypergeometric.appellF1_pfaff_transform`, `Hypergeometric.appellF1_eq_integral_succ`.
* `Hypergeometric.appellF1_pfaff_transform_witness`, `Hypergeometric.appellF1_integral_witness`.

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

/-! ### 1. Kampé de Fériet and Formal Series Bridges -/

section Bridges

/-- Identification of `appellF1Coeff` with `kampeDeFerietCoeff ![a] ![b₁] ![b₂] ![c] ![] ![]`. -/
theorem appellF1Coeff_eq_kampeDeFerietCoeff {K : Type*} [Field K] (a b₁ b₂ c : K) (m n : ℕ) :
    appellF1Coeff a b₁ b₂ c m n =
      kampeDeFerietCoeff ![a] ![b₁] ![b₂] ![c] ![] ![] m n := by
  simp only [appellF1Coeff_apply, kampeDeFerietCoeff_def, Fin.prod_univ_one, Fin.prod_univ_zero,
    Matrix.cons_val_zero, mul_one]
  ring

/-- Formal bivariate power series in `MvPowerSeries (Fin 2) K` for Appell's `F₁`. -/
def appellF1Series {K : Type*} [Field K] (a b₁ b₂ c : K) : MvPowerSeries (Fin 2) K :=
  fun nu ↦ appellF1Coeff a b₁ b₂ c (nu 0) (nu 1)

/-- Definitional expansion of `Hypergeometric.appellF1Series`. -/
theorem appellF1Series_def {K : Type*} [Field K] (a b₁ b₂ c : K) :
    appellF1Series a b₁ b₂ c = fun nu ↦ appellF1Coeff a b₁ b₂ c (nu 0) (nu 1) := by
  rfl

/-- Coefficient extraction for `Hypergeometric.appellF1Series`. -/
@[simp, grind =]
theorem coeff_appellF1Series {K : Type*} [Field K] (a b₁ b₂ c : K) (nu : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff nu (appellF1Series a b₁ b₂ c) =
      appellF1Coeff a b₁ b₂ c (nu 0) (nu 1) := by
  rfl

/-- Identification of `appellF1Series` with
`kampeDeFerietSeries ![a] ![b₁] ![b₂] ![c] ![] ![]`. -/
theorem appellF1Series_eq_kampeDeFerietSeries {K : Type*} [Field K] (a b₁ b₂ c : K) :
    appellF1Series a b₁ b₂ c = kampeDeFerietSeries ![a] ![b₁] ![b₂] ![c] ![] ![] := by
  ext nu
  rw [coeff_appellF1Series, coeff_kampeDeFerietSeries, appellF1Coeff_eq_kampeDeFerietCoeff]

/-- Identification of `appellF1` with `kampeDeFeriet ![a] ![b₁] ![b₂] ![c] ![] ![] x y`. -/
theorem appellF1_eq_kampeDeFeriet (a b₁ b₂ c x y : ℂ) :
    appellF1 a b₁ b₂ c x y = kampeDeFeriet ![a] ![b₁] ![b₂] ![c] ![] ![] x y := by
  simp only [appellF1_eq_tsum_prod, kampeDeFeriet_def, appellF1Coeff_eq_kampeDeFerietCoeff]

end Bridges

/-! ### 2. Private Ratio-Stabilization Helpers and Iterated Expansions -/

section Iterated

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

/-- Expansion of `appellF1` in `x` with shifted `₂F₁` coefficients in `y`. -/
theorem appellF1_eq_tsum_ordinaryHypergeometric (a b₁ b₂ : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    appellF1 a b₁ b₂ c x y =
      ∑' m : ℕ,
        ((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b₁ /
          ((ascPochhammer ℂ m).eval c * (m ! : ℂ))) *
          ordinaryHypergeometric (a + m) b₂ (c + m) y * x ^ m := by
  rw [appellF1_eq_tsum_tsum a b₁ b₂ c hx hy]
  refine tsum_congr fun m ↦ ?_
  have hinner : ∀ n : ℕ, appellF1Coeff a b₁ b₂ c m n * x ^ m * y ^ n =
      (((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b₁ /
          ((ascPochhammer ℂ m).eval c * (m ! : ℂ))) * x ^ m) *
        (ordinaryHypergeometricCoefficient (a + m) b₂ (c + m) n * y ^ n) := by
    intro n
    have hcm_ne : (ascPochhammer ℂ m).eval c ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_add_ne_zero hc m
    have hcmn_ne : (ascPochhammer ℂ n).eval (c + m) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_add_ne_zero (fun k ↦ by
        simpa [add_assoc, Nat.cast_add] using hc (m + k)) n
    have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [appellF1Coeff_apply, ordinaryHypergeometricCoefficient,
      ascPochhammer_eval_add_nat_complex m n a, ascPochhammer_eval_add_nat_complex m n c]
    field_simp [hcm_ne, hcmn_ne, hm_ne, hn_ne]
  simp_rw [hinner, tsum_mul_left, (hasSum_ordinaryHypergeometric (a + m) b₂ (c + m) hy).tsum_eq]
  ring

/-- Expansion of `appellF1` in `y` with shifted `₂F₁` coefficients in `x`. -/
theorem appellF1_eq_tsum_ordinaryHypergeometric_right (a b₁ b₂ : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    appellF1 a b₁ b₂ c x y =
      ∑' n : ℕ,
        ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b₂ /
          ((ascPochhammer ℂ n).eval c * (n ! : ℂ))) *
          ordinaryHypergeometric (a + n) b₁ (c + n) x * y ^ n := by
  rw [appellF1_symm, appellF1_eq_tsum_ordinaryHypergeometric a b₂ b₁ hc hy hx]

end Iterated

/-! ### 3. Bivariate Pfaff Transformation and Complex Euler Integral -/

section Transformations

private lemma summable_norm_pfaffMid (a b₁ b₂ : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {x y' : ℂ} (hx : ‖x‖ < 1) (hy' : ‖y'‖ < 1) :
    Summable (fun mn : ℕ × ℕ ↦
      ‖((ascPochhammer ℂ mn.1).eval a * (ascPochhammer ℂ mn.1).eval b₁ /
          ((ascPochhammer ℂ mn.1).eval c * (mn.1 ! : ℂ))) *
        (ordinaryHypergeometricCoefficient (c - a) b₂ (c + mn.1) mn.2 * y' ^ mn.2) *
        x ^ mn.1‖) := by
  let s : ℝ := max ‖x‖ ‖y'‖
  have hs0 : 0 ≤ s := le_max_of_le_left (norm_nonneg x)
  have hs1 : s < 1 := max_lt hx hy'
  obtain ⟨η, hη, hη_lt⟩ := exists_eta_cube_mul_lt_one hs0 hs1
  let q₁ : ℝ := (1 + η) ^ 3 * ‖x‖
  let q₂ : ℝ := (1 + η) ^ 3 * ‖y'‖
  have hq₁0 : 0 ≤ q₁ := by positivity
  have hq₂0 : 0 ≤ q₂ := by positivity
  have hq₁1 : q₁ < 1 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans_lt hη_lt
  have hq₂1 : q₂ < 1 :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans_lt hη_lt
  obtain ⟨C₁, _, hC₁⟩ := exists_norm_ascPochhammer_div_factorial_le a hη
  obtain ⟨C₂, _, hC₂⟩ := exists_norm_ascPochhammer_div_factorial_le b₁ hη
  obtain ⟨C₃, _, hC₃⟩ := exists_norm_ascPochhammer_div_factorial_le (c - a) hη
  obtain ⟨C₄, _, hC₄⟩ := exists_norm_ascPochhammer_div_factorial_le b₂ hη
  obtain ⟨C₅, _, hC₅⟩ := exists_factorial_div_norm_ascPochhammer_le hc hη
  have hgeom : Summable (fun mn : ℕ × ℕ ↦ (C₁ * C₂ * C₃ * C₄ * C₅) * (q₁ ^ mn.1 * q₂ ^ mn.2)) :=
    ((summable_geometric_of_lt_one hq₁0 hq₁1).mul_of_nonneg
      (summable_geometric_of_lt_one hq₂0 hq₂1)
      (fun _ ↦ pow_nonneg hq₁0 _) (fun _ ↦ pow_nonneg hq₂0 _)).mul_left _
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨m, n⟩ ↦ ?_
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hmn_pos : (0 : ℝ) < ((m + n)! : ℝ) := Nat.cast_pos.mpr (m + n).factorial_pos
  have hmn_ne : ((m + n)! : ℝ) ≠ 0 := hmn_pos.ne'
  have hcm_ne : (ascPochhammer ℂ m).eval c ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_add_ne_zero hc m
  have hcmn_ne : (ascPochhammer ℂ n).eval (c + m) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_add_ne_zero (fun k ↦ by
      simpa [add_assoc, Nat.cast_add] using hc (m + k)) n
  have hpc_ne : ‖(ascPochhammer ℂ (m + n)).eval c‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (ascPochhammer_eval_ne_zero_of_add_ne_zero hc (m + n))
  have hsplit : (ascPochhammer ℂ m).eval c * (ascPochhammer ℂ n).eval (c + m) =
      (ascPochhammer ℂ (m + n)).eval c := (ascPochhammer_eval_add_nat_complex m n c).symm
  have hfac_le : (m ! : ℝ) * (n ! : ℝ) / ((m + n)! : ℝ) ≤ 1 := by
    have hch : (1 : ℝ) ≤ ((m + n).choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right m n)
    have hnat : ((m + n).choose m : ℝ) * (m ! : ℝ) * (n ! : ℝ) = ((m + n)! : ℝ) := by
      exact_mod_cast by
        simpa only [Nat.add_sub_cancel_left] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
    rw [div_le_one hmn_pos]
    have hmn_nn : (0 : ℝ) ≤ (m ! : ℝ) * (n ! : ℝ) :=
      mul_nonneg (Nat.cast_nonneg m !) (Nat.cast_nonneg n !)
    nlinarith
  have hnorm_eq :
      ‖((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b₁ /
          ((ascPochhammer ℂ m).eval c * (m ! : ℂ))) *
        (ordinaryHypergeometricCoefficient (c - a) b₂ (c + m) n * y' ^ n) * x ^ m‖ =
      ((‖(ascPochhammer ℂ m).eval a‖ / (m ! : ℝ)) *
        (‖(ascPochhammer ℂ m).eval b₁‖ / (m ! : ℝ)) *
        (‖(ascPochhammer ℂ n).eval (c - a)‖ / (n ! : ℝ)) *
        (‖(ascPochhammer ℂ n).eval b₂‖ / (n ! : ℝ)) *
        (((m + n)! : ℝ) / ‖(ascPochhammer ℂ (m + n)).eval c‖) * ‖x‖ ^ m * ‖y'‖ ^ n) *
        ((m ! : ℝ) * (n ! : ℝ) / ((m + n)! : ℝ)) := by
    rw [ordinaryHypergeometricCoefficient]
    have hterm_eq :
        ((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b₁ /
            ((ascPochhammer ℂ m).eval c * (m ! : ℂ))) *
          ((n ! : ℂ)⁻¹ * (ascPochhammer ℂ n).eval (c - a) * (ascPochhammer ℂ n).eval b₂ *
            ((ascPochhammer ℂ n).eval (c + m))⁻¹ * y' ^ n) * x ^ m =
        ((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b₁ *
            (ascPochhammer ℂ n).eval (c - a) * (ascPochhammer ℂ n).eval b₂) /
          ((ascPochhammer ℂ (m + n)).eval c * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y' ^ n := by
      rw [← hsplit]
      field_simp [hcm_ne, hcmn_ne, Nat.cast_ne_zero.mpr m.factorial_ne_zero,
        Nat.cast_ne_zero.mpr n.factorial_ne_zero]
    rw [hterm_eq, norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    field_simp [hm_ne, hn_ne, hmn_ne, hpc_ne]
  rw [hnorm_eq]
  have hleft_nn : 0 ≤ (‖(ascPochhammer ℂ m).eval a‖ / (m ! : ℝ)) *
      (‖(ascPochhammer ℂ m).eval b₁‖ / (m ! : ℝ)) *
      (‖(ascPochhammer ℂ n).eval (c - a)‖ / (n ! : ℝ)) *
      (‖(ascPochhammer ℂ n).eval b₂‖ / (n ! : ℝ)) *
      (((m + n)! : ℝ) / ‖(ascPochhammer ℂ (m + n)).eval c‖) * ‖x‖ ^ m * ‖y'‖ ^ n := by
    positivity
  refine (mul_le_of_le_one_right hleft_nn hfac_le).trans ?_
  have hbound :
      (‖(ascPochhammer ℂ m).eval a‖ / (m ! : ℝ)) *
        (‖(ascPochhammer ℂ m).eval b₁‖ / (m ! : ℝ)) *
        (‖(ascPochhammer ℂ n).eval (c - a)‖ / (n ! : ℝ)) *
        (‖(ascPochhammer ℂ n).eval b₂‖ / (n ! : ℝ)) *
        (((m + n)! : ℝ) / ‖(ascPochhammer ℂ (m + n)).eval c‖) * ‖x‖ ^ m * ‖y'‖ ^ n ≤
      (C₁ * (1 + η) ^ m) * (C₂ * (1 + η) ^ m) * (C₃ * (1 + η) ^ n) * (C₄ * (1 + η) ^ n) *
        (C₅ * (1 + η) ^ (m + n)) * ‖x‖ ^ m * ‖y'‖ ^ n := by
    gcongr
    · exact hC₁ m
    · exact hC₂ m
    · exact hC₃ n
    · exact hC₄ n
    · exact hC₅ (m + n)
  refine hbound.trans_eq ?_
  dsimp only [q₁, q₂]
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  ring

private lemma tsum_comm_of_summable {F : ℕ → ℕ → ℂ} (hF : Summable (Function.uncurry F)) :
    (∑' m : ℕ, ∑' n : ℕ, F m n) = ∑' n : ℕ, ∑' m : ℕ, F m n := by
  have h1 := hF.tsum_prod' (fun m ↦ hF.comp_injective (Prod.mk_right_injective m))
  simp only [Function.uncurry_apply_pair] at h1
  have hF' : Summable (fun nm : ℕ × ℕ ↦ F nm.2 nm.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hF
  have h2 := hF'.tsum_prod' (fun n ↦ hF'.comp_injective (Prod.mk_right_injective n))
  rw [← h1, ← h2, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  rfl

/-- **Pfaff's bivariate transformation** for Appell's `F₁`: for `c + n ≠ 0` (`∀ n : ℕ`),
`‖x‖ < 1`, `‖y‖ < 1`, `‖x / (x - 1)‖ < 1`, `‖y / (y - 1)‖ < 1`,
`appellF1 a b₁ b₂ c x y = (1 - x) ^ (-b₁) * (1 - y) ^ (-b₂) *`
`appellF1 (c - a) b₁ b₂ c (x / (x - 1)) (y / (y - 1))`. -/
theorem appellF1_pfaff_transform (a b₁ b₂ : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (hx' : ‖x / (x - 1)‖ < 1) (hy' : ‖y / (y - 1)‖ < 1) :
    appellF1 a b₁ b₂ c x y =
      (1 - x) ^ (-b₁) * (1 - y) ^ (-b₂) *
        appellF1 (c - a) b₁ b₂ c (x / (x - 1)) (y / (y - 1)) := by
  let x' := x / (x - 1)
  let y' := y / (y - 1)
  let F : ℕ → ℕ → ℂ := fun m n ↦
    ((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b₁ /
        ((ascPochhammer ℂ m).eval c * (m ! : ℂ))) *
      (ordinaryHypergeometricCoefficient (c - a) b₂ (c + m) n * y' ^ n) * x ^ m
  have hF_sum : Summable (Function.uncurry F) :=
    (summable_norm_pfaffMid a b₁ b₂ hc hx hy').of_norm
  have hpfaff₁ : ∀ m : ℕ,
      ordinaryHypergeometric (a + m) b₂ (c + m) y =
        (1 - y) ^ (-b₂) * ordinaryHypergeometric (c - a) b₂ (c + m) y' := by
    intro m
    have hcm : ∀ n : ℕ, (c + m) + n ≠ 0 := fun n ↦ by
      simpa [add_assoc, Nat.cast_add] using hc (m + n)
    have htr := Complex.ordinaryHypergeometric_pfaff_transform_right (a + m) b₂ hcm hy hy'
    simpa [add_sub_add_right_eq_sub] using htr
  have hstep1 : appellF1 a b₁ b₂ c x y =
      (1 - y) ^ (-b₂) * ∑' m : ℕ, ∑' n : ℕ, F m n := by
    rw [appellF1_eq_tsum_ordinaryHypergeometric a b₁ b₂ hc hx hy, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [hpfaff₁ m, ← (hasSum_ordinaryHypergeometric (c - a) b₂ (c + m) hy').tsum_eq]
    have hpull : (1 - y) ^ (-b₂) *
        (((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b₁ /
            ((ascPochhammer ℂ m).eval c * (m ! : ℂ))) *
          (∑' n : ℕ, ordinaryHypergeometricCoefficient (c - a) b₂ (c + m) n * y' ^ n) *
          x ^ m) =
        (1 - y) ^ (-b₂) * ∑' n : ℕ, F m n := by
      congr 1
      rw [← tsum_mul_left, ← tsum_mul_right]
    calc ((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b₁ /
          ((ascPochhammer ℂ m).eval c * (m ! : ℂ))) *
          ((1 - y) ^ (-b₂) *
            ∑' n : ℕ, ordinaryHypergeometricCoefficient (c - a) b₂ (c + m) n * y' ^ n) *
          x ^ m
        = (1 - y) ^ (-b₂) * (((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b₁ /
            ((ascPochhammer ℂ m).eval c * (m ! : ℂ))) *
          (∑' n : ℕ, ordinaryHypergeometricCoefficient (c - a) b₂ (c + m) n * y' ^ n) *
          x ^ m) := by ring
      _ = (1 - y) ^ (-b₂) * ∑' n : ℕ, F m n := hpull
  rw [hstep1, tsum_comm_of_summable hF_sum]
  have hstep2 : (∑' n : ℕ, ∑' m : ℕ, F m n) =
      (1 - x) ^ (-b₁) * appellF1 (c - a) b₁ b₂ c x' y' := by
    rw [appellF1_eq_tsum_ordinaryHypergeometric_right (c - a) b₁ b₂ hc hx' hy', ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hcn : ∀ m : ℕ, (c + n) + m ≠ 0 := fun m ↦ by
      simpa [add_assoc, Nat.cast_add] using hc (n + m)
    have htr := Complex.ordinaryHypergeometric_pfaff_transform_right a b₁ hcn hx hx'
    have hsub : (c + (n : ℂ)) - a = (c - a) + (n : ℂ) := by ring
    rw [hsub] at htr
    have hterm : ∀ m : ℕ, F m n =
        (((ascPochhammer ℂ n).eval (c - a) * (ascPochhammer ℂ n).eval b₂ /
            ((ascPochhammer ℂ n).eval c * (n ! : ℂ))) * y' ^ n) *
          (ordinaryHypergeometricCoefficient a b₁ (c + n) m * x ^ m) := by
      intro m
      have hcm_ne : (ascPochhammer ℂ m).eval c ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_add_ne_zero hc m
      have hcn_ne : (ascPochhammer ℂ n).eval c ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_add_ne_zero hc n
      have hcmn_ne : (ascPochhammer ℂ n).eval (c + m) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_add_ne_zero (fun k ↦ by
          simpa [add_assoc, Nat.cast_add] using hc (m + k)) n
      have hcnm_ne : (ascPochhammer ℂ m).eval (c + n) ≠ 0 :=
        ascPochhammer_eval_ne_zero_of_add_ne_zero (fun k ↦ by
          simpa [add_assoc, Nat.cast_add] using hc (n + k)) m
      have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hcc : (ascPochhammer ℂ m).eval c * (ascPochhammer ℂ n).eval (c + m) =
          (ascPochhammer ℂ n).eval c * (ascPochhammer ℂ m).eval (c + n) := by
        rw [← ascPochhammer_eval_add_nat_complex m n c, add_comm m n,
          ascPochhammer_eval_add_nat_complex n m c]
      dsimp only [F]
      simp only [ordinaryHypergeometricCoefficient]
      field_simp [hcm_ne, hcn_ne, hcmn_ne, hcnm_ne, hm_ne, hn_ne]
      linear_combination
        (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b₁ *
          (ascPochhammer ℂ n).eval (c - a) * (ascPochhammer ℂ n).eval b₂ *
          x ^ m * y' ^ n * hcc.symm
    simp_rw [hterm, tsum_mul_left, (hasSum_ordinaryHypergeometric a b₁ (c + n) hx).tsum_eq, htr]
    ring
  rw [hstep2]
  ring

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

/-- **Complex Euler integral representation** for `appellF1 a b₁ b₂ (a + 1) x y` when `0 < a.re`,
`‖x‖ < 1`, and `‖y‖ < 1`. -/
theorem appellF1_eq_integral_succ {a : ℂ} (ha : 0 < a.re) (b₁ b₂ : ℂ)
    {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    appellF1 a b₁ b₂ (a + 1) x y =
      a * ∫ u in (0 : ℝ)..1,
        (u : ℂ) ^ (a - 1) * (1 - x * (u : ℂ)) ^ (-b₁) * (1 - y * (u : ℂ)) ^ (-b₂) := by
  let c₁ : ℕ → ℂ := fun m ↦ (ascPochhammer ℂ m).eval b₁ / (m ! : ℂ) * x ^ m
  let c₂ : ℕ → ℂ := fun n ↦ (ascPochhammer ℂ n).eval b₂ / (n ! : ℂ) * y ^ n
  let G : ℕ × ℕ → ℝ → ℂ := fun mn u ↦ (c₁ mn.1 * c₂ mn.2) * (u : ℂ) ^ (a + mn.1 + mn.2 - 1)
  have hc₁_sum : Summable (fun m : ℕ ↦ ‖c₁ m‖) := summable_norm_negBinom b₁ hx
  have hc₂_sum : Summable (fun n : ℕ ↦ ‖c₂ n‖) := summable_norm_negBinom b₂ hy
  have hc₁₂_norm : Summable (fun mn : ℕ × ℕ ↦ ‖c₁ mn.1 * c₂ mn.2‖) := by
    simpa only [norm_mul] using
      hc₁_sum.mul_of_nonneg hc₂_sum (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hG_int : ∀ mn : ℕ × ℕ, Integrable (G mn) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro ⟨m, n⟩
    have hre : -1 < (a + m + n - 1).re := by
      simp only [sub_re, add_re, natCast_re, one_re]
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_cpow' hre)
    exact hi.const_mul (c₁ m * c₂ n)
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
        (u : ℂ) ^ (a - 1) * (1 - x * (u : ℂ)) ^ (-b₁) * (1 - y * (u : ℂ)) ^ (-b₂) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have hxu : ‖x * (u : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
      exact (mul_le_of_le_one_right (norm_nonneg x) hu1).trans_lt hx
    have hyu : ‖y * (u : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
      exact (mul_le_of_le_one_right (norm_nonneg y) hu1).trans_lt hy
    have h1 : HasSum (fun m : ℕ ↦ c₁ m * (u : ℂ) ^ m) ((1 - x * (u : ℂ)) ^ (-b₁)) :=
      (Complex.hasSum_one_sub_cpow_neg b₁ hxu).congr_fun fun m ↦ by
        dsimp only [c₁]; rw [mul_pow]; ring
    have h2 : HasSum (fun n : ℕ ↦ c₂ n * (u : ℂ) ^ n) ((1 - y * (u : ℂ)) ^ (-b₂)) :=
      (Complex.hasSum_one_sub_cpow_neg b₂ hyu).congr_fun fun n ↦ by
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
    rw [mul_assoc]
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
        (u : ℂ) ^ (a - 1) * (1 - x * (u : ℂ)) ^ (-b₁) * (1 - y * (u : ℂ)) ^ (-b₂) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc hpointwise
  rw [hint_eq] at htsum_int
  have hscaled := htsum_int.mul_left a
  rw [appellF1_eq_tsum_prod]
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
  rw [appellF1Coeff_apply]
  calc a * ((ascPochhammer ℂ m).eval b₁ / (m ! : ℂ) * x ^ m *
        ((ascPochhammer ℂ n).eval b₂ / (n ! : ℂ) * y ^ n) * (a + m + n)⁻¹)
      = (a * (a + m + n)⁻¹) * ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ n).eval b₂ /
          ((m ! : ℂ) * (n ! : ℂ))) * x ^ m * y ^ n := by ring
    _ = ((ascPochhammer ℂ (m + n)).eval a / (ascPochhammer ℂ (m + n)).eval (a + 1)) *
          ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ n).eval b₂ /
            ((m ! : ℂ) * (n ! : ℂ))) * x ^ m * y ^ n := by rw [hpoch]
    _ = (m ! : ℂ)⁻¹ * (n ! : ℂ)⁻¹ * (ascPochhammer ℂ (m + n)).eval a *
          (ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ n).eval b₂ *
          ((ascPochhammer ℂ (m + n)).eval (a + 1))⁻¹ * x ^ m * y ^ n := by ring

end Transformations

/-! ### 4. Concrete Transformation and Integral Witnesses -/

section Witnesses

/-- Concrete bivariate Pfaff transformation witness for `appellF1`. -/
theorem appellF1_pfaff_transform_witness :
    appellF1 (1 : ℂ) 1 1 2 (1 / 3) (1 / 4) =
      (1 - (1 / 3 : ℂ)) ^ (-(1 : ℂ)) * (1 - (1 / 4 : ℂ)) ^ (-(1 : ℂ)) *
        appellF1 (2 - 1) 1 1 2 ((1 / 3 : ℂ) / (1 / 3 - 1)) ((1 / 4 : ℂ) / (1 / 4 - 1)) := by
  refine appellF1_pfaff_transform 1 1 1 (fun n h ↦ ?_) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hr := congrArg Complex.re h
  simp only [add_re, re_ofNat, natCast_re, zero_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Concrete Euler integral witness: `appellF1 1 1 1 2 (1 / 3) (1 / 3) = 3 / 2` and agrees with
the Euler integral at `a = 1`. -/
theorem appellF1_integral_witness :
    appellF1 (1 : ℂ) 1 1 2 (1 / 3) (1 / 3) =
      1 * ∫ u in (0 : ℝ)..1,
        (u : ℂ) ^ ((1 : ℂ) - 1) * (1 - (1 / 3 : ℂ) * (u : ℂ)) ^ (-(1 : ℂ)) *
          (1 - (1 / 3 : ℂ) * (u : ℂ)) ^ (-(1 : ℂ)) ∧
      appellF1 (1 : ℂ) 1 1 2 (1 / 3) (1 / 3) = (3 / 2 : ℂ) := by
  have hint := appellF1_eq_integral_succ (a := (1 : ℂ)) (by norm_num) 1 1
    (x := (1 / 3 : ℂ)) (y := (1 / 3 : ℂ)) (by norm_num) (by norm_num)
  rw [one_add_one_eq_two] at hint
  refine ⟨hint, ?_⟩
  rw [appellF1_diag (1 : ℂ) 1 1 2 (by norm_num : ‖(1 / 3 : ℂ)‖ < 1),
    show (1 : ℂ) + 1 = 2 by norm_num, ordinaryHypergeometric_eq_tsum]
  have hgeom : (∑' n : ℕ, ((1 / 3 : ℂ) ^ n)) = (1 - (1 / 3 : ℂ))⁻¹ :=
    tsum_geometric_of_norm_lt_one (by norm_num)
  have hterm : ∀ n : ℕ,
      ordinaryHypergeometricCoefficient (1 : ℂ) 2 2 n • (1 / 3 : ℂ) ^ n = (1 / 3 : ℂ) ^ n := by
    intro n
    have hc : (ascPochhammer ℂ n).eval (2 : ℂ) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_add_ne_zero (fun k h ↦ by
        have hr := congrArg Complex.re h
        simp only [add_re, re_ofNat, natCast_re, zero_re] at hr
        linarith [Nat.cast_nonneg (α := ℝ) k]) n
    have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [ordinaryHypergeometricCoefficient, smul_eq_mul, ascPochhammer_eval_one]
    field_simp [hc, hn]
  simp_rw [hterm]
  rw [hgeom]
  norm_num

end Witnesses

end Hypergeometric

end
