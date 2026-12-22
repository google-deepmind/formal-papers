/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.DegenerateExp
public import PaperLib.NumberTheory.Padics.FermionicIntegral
public import PaperLib.NumberTheory.Padics.VolkenbornIntegral
public import PaperLib.RingTheory.HabiroRing.QAnalogue

/-!
# Kim's Bosonic $p$-adic $q$-Volkenborn Integral and Carlitz $q$-Bernoulli Polynomials

For any prime $p$ and complete ultrametric extension $K / \mathbb{Q}_p$, this module develops the
$p$-adic $q$-logarithm $\log_p(q) = L_1(q - 1)$, analytic $q$-powers $q^z = \exp_p(z \log_p(q))$,
and analytic $q$-brackets $[z]_q$ on $\|1 - q\| < r_p = p^{-1/(p-1)}$, establishes T. Kim's bosonic
$q$-Volkenborn integral $I_q(f) = \int_{\mathbb{Z}_p} f(x)\,\mathrm{d}\mu_q(x)$ on
$C^1(\mathbb{Z}_p, K)$ with block convergence, dyadic root-of-unity sharpness, the $q$-shift
equation, and exponential moment series integration, and proves Kim's integral representations and
shift laws for Carlitz's $q$-Bernoulli numbers $\beta_{n, q}$ and polynomials $\beta_{n, q}(x)$.

## Main declarations
* `Padic.exp_injOn`, `Padic.qLog`, `Padic.qPow`, `Padic.qBracket`: injectivity of `Padic.exp`,
  $p$-adic $q$-logarithm, analytic $q$-powers, and analytic $q$-brackets.
* `PadicInt.qVolkenbornSum`, `PadicInt.qVolkenbornIntegral`: bosonic $q$-Volkenborn block sums,
  invariant integral, convergence, $q$-shift equation, and exponential moment series.
* `Padic.qBernoulli`, `Padic.qBernoulliPoly`: Carlitz's $q$-Bernoulli numbers and polynomials,
  Kim's $q$-Volkenborn integral formulas, shift laws, and $\mathbb{C}_3$ benchmark witness.

## References

* Dae San Kim, Taekyun Kim, *Some identities of symmetry for q-Bernoulli polynomials under
  symmetric group of degree n*, arXiv:1504.05499 (2015) (source licensed under CC BY 3.0).
-/

@[expose] public section
open Filter Topology Finset
open scoped Nat PowerSeries
/-! ### 1. $p$-adic $q$-logarithm, analytic $q$-powers, and analytic $q$-brackets -/
namespace Padic
section BasicQDefs
variable {K : Type*} [Field K] [TopologicalSpace K]
/-- The $p$-adic $q$-logarithm $\log_p(q) = L_1(q - 1)$ in a topological field `K`. -/
noncomputable def qLog (q : K) : K := degLog (1 : K) (q - 1)

/-- Definitional unfolding of `Padic.qLog`. -/
theorem qLog_def (q : K) : qLog q = degLog (1 : K) (q - 1) := rfl

/-- Specialization $\log_p(1) = 0$. -/
@[simp, grind =] theorem qLog_one : qLog (1 : K) = 0 := by
  rw [qLog_def, sub_self, degLog_zero_right]

/-- The analytic $q$-power $q^z = \exp(z \cdot \log_p(q))$ in a topological field `K`. -/
noncomputable def qPow (q z : K) : K := exp (z * qLog q)

/-- Definitional unfolding of `Padic.qPow`. -/
theorem qPow_def (q z : K) : qPow q z = exp (z * qLog q) := rfl

/-- Base-one specialization $1^z = 1$. -/
@[simp, grind =] theorem qPow_one_left (z : K) : qPow (1 : K) z = 1 := by
  rw [qPow_def, qLog_one, mul_zero, exp_zero]

/-- Zero-exponent specialization $q^0 = 1$. -/
@[simp, grind =] theorem qPow_zero_right (q : K) : qPow q 0 = 1 := by
  rw [qPow_def, zero_mul, exp_zero]

/-- Analytic $q$-bracket $[z]_q$, equal to $z$ at $q = 1$ and $(1 - q^z) / (1 - q)$ otherwise. -/
noncomputable def qBracket (q z : K) : K :=
  @ite K (q = 1) (Classical.propDecidable (q = 1)) z ((1 - qPow q z) / (1 - q))

/-- Definitional unfolding of `Padic.qBracket`. -/
theorem qBracket_def (q z : K) : qBracket q z =
    @ite K (q = 1) (Classical.propDecidable (q = 1)) z ((1 - qPow q z) / (1 - q)) := rfl

/-- For $q \neq 1$, `qBracket q z` unfolds to `(1 - qPow q z) / (1 - q)`. -/
theorem qBracket_of_ne_one {q : K} (hq1 : q ≠ 1) (z : K) :
    qBracket q z = (1 - qPow q z) / (1 - q) := by classical rw [qBracket_def, ite_eq_right hq1]

/-- Base-one specialization $[z]_1 = z$. -/
@[simp, grind =] theorem qBracket_one_left (z : K) : qBracket (1 : K) z = z := by
  classical simp [qBracket_def]

/-- Zero-argument specialization $[0]_q = 0$. -/
@[simp, grind =] theorem qBracket_zero_right (q : K) : qBracket q 0 = 0 := by
  classical rw [qBracket_def]; split_ifs <;> simp

/-- Unconditional telescoping identity `(1 - q) * [z]_q = 1 - q^z` for all `q, z : K`. -/
theorem one_sub_mul_qBracket (q z : K) : (1 - q) * qBracket q z = 1 - qPow q z := by
  classical rw [qBracket_def]; split_ifs with hq1; · subst hq1; simp
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hq1))
end BasicQDefs

private lemma norm_sub_le_max_local {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma norm_padicInt_coe_le_one {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (y : ℤ_[p]) : ‖algebraMap ℚ_[p] K (y : ℚ_[p])‖ ≤ 1 := by
  rw [norm_algebraMap', PadicInt.norm_coe]; exact PadicInt.norm_le_one y

private lemma norm_padicInt_mul_lt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {q : K} (hq : ‖1 - q‖ < expRadius p) (y : ℤ_[p]) :
    ‖algebraMap ℚ_[p] K (y : ℚ_[p])‖ * ‖1 - q‖ < expRadius p :=
  (mul_le_of_le_one_left (norm_nonneg _) (norm_padicInt_coe_le_one y)).trans_lt hq

section AnalyticQLaws
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [hK : NormedAlgebra ℚ_[p] K] [CompleteSpace K]
/-- Injectivity of `Padic.exp` on the open convergence disc `‖z‖ < expRadius p`. -/
theorem exp_injOn {z w : K} (hz : ‖z‖ < expRadius p) (hw : ‖w‖ < expRadius p)
    (heq : exp z = exp w) : z = w := by
  have hzw : ‖z - w‖ < expRadius p := (norm_sub_le_max_local z w).trans_lt (max_lt hz hw)
  have hexp : exp (z - w) = 1 := by
    rw [sub_eq_add_neg, exp_add hz (by rwa [norm_neg]), heq, exp_neg hw,
      mul_inv_cancel₀ (exp_ne_zero hw)]
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (by rw [← norm_exp_sub_one_eq hzw, hexp, sub_self, norm_zero]))

/-- Exact ultrametric isometry `‖qLog q‖ = ‖1 - q‖` on `‖1 - q‖ < expRadius p`. -/
theorem norm_qLog_eq {q : K} (hq : ‖1 - q‖ < expRadius p) : ‖qLog q‖ = ‖1 - q‖ := by
  rw [qLog_def, norm_degLog_eq (p := p) (by simpa only [one_mul, norm_sub_rev] using hq),
    norm_sub_rev]

/-- Nonvanishing of `qLog q` for `q ≠ 1` with `‖1 - q‖ < expRadius p`. -/
theorem qLog_ne_zero {q : K} (hq1 : q ≠ 1) (hq : ‖1 - q‖ < expRadius p) : qLog q ≠ 0 :=
  norm_ne_zero_iff.mp
    (by rw [norm_qLog_eq hq]; exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hq1)))

/-- Exponential-logarithm inversion `exp (qLog q) = q` for `‖1 - q‖ < expRadius p`. -/
theorem exp_qLog {q : K} (hq : ‖1 - q‖ < expRadius p) : exp (qLog q) = q := by
  have hdesc0 : ∀ k : ℕ, degenerateDescFactorial (1 : K) (1 : K) (k + 2) = 0 := fun k ↦ by
    induction k with
    | zero => simp [degenerateDescFactorial_succ]
    | succ k ih => rw [degenerateDescFactorial_succ, ih, zero_mul]
  have hdeg1 : degenerateExp (1 : K) (1 : K) (q - 1) = q := by
    rw [degenerateExp_def, tsum_eq_sum (s := {0, 1}) fun k hk ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by simp at hk; omega⟩
      rw [hdesc0 m, zero_mul], Finset.sum_pair zero_ne_one]; simp
  have hfac := degenerateExp_eq_exp_mul_degLog (p := p) (lam := (1 : K)) (x := (1 : K))
    (by simpa only [norm_one, max_self, one_mul, norm_sub_rev] using hq)
  rwa [hdeg1, one_mul, ← qLog_def, eq_comm] at hfac

/-- For `‖1 - q‖ < expRadius p` and `m : ℕ`, `exp (m * qLog q) = q ^ m`. -/
theorem exp_natCast_mul_qLog {q : K} (hq : ‖1 - q‖ < expRadius p) (m : ℕ) :
    exp ((m : K) * qLog q) = q ^ m := by
  have hlog : ‖qLog q‖ < expRadius p := (norm_qLog_eq hq).trans_lt hq; induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : ‖(m : K) * qLog q‖ < expRadius p := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one K m)).trans_lt hlog
    rw [Nat.cast_succ, add_mul, one_mul, exp_add hm_lt hlog, ih, exp_qLog hq, pow_succ]

/-- Exact ultrametric power-distance identity `‖1 - q ^ m‖ = ‖(m : K)‖ * ‖1 - q‖`. -/
theorem norm_one_sub_pow_eq {q : K} (hq : ‖1 - q‖ < expRadius p) (m : ℕ) :
    ‖1 - q ^ m‖ = ‖(m : K)‖ * ‖1 - q‖ := by
  rw [norm_sub_rev, ← exp_natCast_mul_qLog hq m, norm_exp_sub_one_eq (by
    rw [norm_mul, norm_qLog_eq hq]; exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K m)).trans_lt hq), norm_mul, norm_qLog_eq hq]

/-- The open disc `‖1 - q‖ < expRadius p` is closed under natural powers `q ^ m`. -/
theorem norm_one_sub_pow_lt_expRadius {q : K} (hq : ‖1 - q‖ < expRadius p) (m : ℕ) :
    ‖1 - q ^ m‖ < expRadius p := by
  rw [norm_one_sub_pow_eq hq]; exact (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one K m)).trans_lt hq

/-- Absence of nontrivial roots of unity inside `‖1 - q‖ < expRadius p`. -/
theorem pow_ne_one_of_norm_one_sub_lt_expRadius {q : K} (hq : ‖1 - q‖ < expRadius p)
    (hq1 : q ≠ 1) {m : ℕ} (hm : 1 ≤ m) : q ^ m ≠ 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  intro hpow; have h0 : ‖1 - q ^ m‖ = 0 := by rw [hpow, sub_self, norm_zero]
  rw [norm_one_sub_pow_eq hq] at h0
  exact mul_ne_zero (norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (by omega)))
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hq1))) h0

/-- Every positive $q$-integer `[m]_q` (`1 ≤ m`) is nonzero on `‖1 - q‖ < expRadius p`. -/
theorem qInt_ne_zero_of_norm_one_sub_lt_expRadius {q : K} (hq : ‖1 - q‖ < expRadius p)
    {m : ℕ} (hm : 1 ≤ m) : QAnalogue.qInt q m ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  rcases eq_or_ne q 1 with rfl | hq1
  · rw [QAnalogue.qInt_one_left]; exact Nat.cast_ne_zero.mpr (by omega)
  · intro h0; have hmul := QAnalogue.one_sub_mul_qInt q m; rw [h0, mul_zero] at hmul
    exact pow_ne_one_of_norm_one_sub_lt_expRadius hq hq1 hm (sub_eq_zero.mp hmul.symm).symm

/-- Logarithm power law `qLog (q ^ m) = m * qLog q` on `‖1 - q‖ < expRadius p`. -/
theorem qLog_pow {q : K} (hq : ‖1 - q‖ < expRadius p) (m : ℕ) :
    qLog (q ^ m) = (m : K) * qLog q := by
  have hqm := norm_one_sub_pow_lt_expRadius hq m
  exact exp_injOn (p := p) ((norm_qLog_eq hqm).trans_lt hqm) (by
    rw [norm_mul, norm_qLog_eq hq]; exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K m)).trans_lt hq)
    ((exp_qLog hqm).trans (exp_natCast_mul_qLog hq m).symm)

/-- Analytic first power `qPow q 1 = q` on `‖1 - q‖ < expRadius p`. -/
theorem qPow_one_right {q : K} (hq : ‖1 - q‖ < expRadius p) : qPow q 1 = q := by
  rw [qPow_def, one_mul, exp_qLog hq]

/-- Agreement of `qPow q (n : K)` with `q ^ n` on `‖1 - q‖ < expRadius p`. -/
theorem qPow_natCast {q : K} (hq : ‖1 - q‖ < expRadius p) (n : ℕ) : qPow q (n : K) = q ^ n := by
  rw [qPow_def, exp_natCast_mul_qLog hq]

/-- On `ℤ_[p] ↪ K`, `Padic.qPow` agrees with `PadicInt.padicQPow` when `‖1 - q‖ < expRadius p`. -/
theorem qPow_eq_padicQPow {q : K} (hq : ‖1 - q‖ < expRadius p) (x : ℤ_[p]) :
    qPow q (algebraMap ℚ_[p] K (x : ℚ_[p])) =
      PadicInt.padicQPow p q (by rw [norm_sub_rev]; exact hq.trans expRadius_lt_one) x := by
  have hc_lhs : Continuous (fun y : ℤ_[p] ↦ qPow q (algebraMap ℚ_[p] K (y : ℚ_[p]))) := by
    simpa only [qPow_def, zero_add] using (contDiffOne_exp_add (p := p)
      (by simpa only [norm_zero, max_eq_left zero_le_one, one_mul, norm_qLog_eq hq] using hq :
        max 1 ‖(0 : K)‖ * ‖qLog q‖ < expRadius p)).continuous
  exact congrFun (PadicInt.denseRange_natCast.equalizer hc_lhs
    (PadicInt.padicQPow p q _).continuous (funext fun n ↦ by dsimp only [Function.comp_apply]; rw [
      PadicInt.coe_natCast, map_natCast, qPow_natCast hq n, PadicInt.padicQPow_natCast])) x

/-- Addition law `qPow q (z₁ + z₂) = qPow q z₁ * qPow q z₂` inside `expRadius p`. -/
theorem qPow_add {q : K} (hq : ‖1 - q‖ < expRadius p) {z₁ z₂ : K}
    (hz₁ : ‖z₁‖ * ‖1 - q‖ < expRadius p) (hz₂ : ‖z₂‖ * ‖1 - q‖ < expRadius p) :
    qPow q (z₁ + z₂) = qPow q z₁ * qPow q z₂ := by
  rw [qPow_def, qPow_def, qPow_def, add_mul]
  exact exp_add (by rwa [norm_mul, norm_qLog_eq hq]) (by rwa [norm_mul, norm_qLog_eq hq])

/-- Natural-multiple exponent law `qPow q (l * z) = qPow q z ^ l` inside `expRadius p`. -/
theorem qPow_natCast_mul {q : K} (hq : ‖1 - q‖ < expRadius p) {z : K}
    (hz : ‖z‖ * ‖1 - q‖ < expRadius p) (l : ℕ) : qPow q ((l : K) * z) = qPow q z ^ l := by
  induction l with
  | zero => simp
  | succ l ih => rw [Nat.cast_succ, add_mul, one_mul, qPow_add hq (by
      rw [norm_mul, mul_assoc]; exact (mul_le_of_le_one_left (by positivity)
        (IsUltrametricDist.norm_natCast_le_one K l)).trans_lt hz) hz, ih, pow_succ]

/-- Unit ultrametric norm `‖qPow q z‖ = 1` inside `expRadius p`. -/
theorem norm_qPow_eq_one {q : K} (hq : ‖1 - q‖ < expRadius p) {z : K}
    (hz : ‖z‖ * ‖1 - q‖ < expRadius p) : ‖qPow q z‖ = 1 := by
  rw [qPow_def]; exact norm_exp_eq_one (by rwa [norm_mul, norm_qLog_eq hq])

/-- Unconditional base-power law `qPow (q ^ m) z = qPow q (m * z)` on `‖1 - q‖ < expRadius p`. -/
theorem qPow_pow_left {q : K} (hq : ‖1 - q‖ < expRadius p) (m : ℕ) (z : K) :
    qPow (q ^ m) z = qPow q ((m : K) * z) := by
  rw [qPow_def, qPow_def, qLog_pow hq m, mul_left_comm, mul_assoc]

/-- Analytic $q$-bracket at `1`: `qBracket q 1 = 1` for `‖1 - q‖ < expRadius p`. -/
theorem qBracket_one_right {q : K} (hq : ‖1 - q‖ < expRadius p) : qBracket q 1 = 1 := by
  rcases eq_or_ne q 1 with rfl | hq1; · simp
  rw [qBracket_of_ne_one hq1, qPow_one_right hq, div_self (sub_ne_zero.mpr (Ne.symm hq1))]

/-- Agreement of `qBracket q (n : K)` with `QAnalogue.qInt q n` on `‖1 - q‖ < expRadius p`. -/
theorem qBracket_natCast {q : K} (hq : ‖1 - q‖ < expRadius p) (n : ℕ) :
    qBracket q (n : K) = QAnalogue.qInt q n := by
  rcases eq_or_ne q 1 with rfl | hq1; · simp
  exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hq1))
    (by rw [one_sub_mul_qBracket, qPow_natCast hq n, QAnalogue.one_sub_mul_qInt])

/-- On `ℤ_[p] ↪ K`, `Padic.qBracket` agrees with `PadicInt.padicQBracket` inside `expRadius p`. -/
theorem qBracket_eq_padicQBracket {q : K} (hq : ‖1 - q‖ < expRadius p) (x : ℤ_[p]) :
    qBracket q (algebraMap ℚ_[p] K (x : ℚ_[p])) =
      PadicInt.padicQBracket p q (by rw [norm_sub_rev]; exact hq.trans expRadius_lt_one) x := by
  rcases eq_or_ne q 1 with rfl | hq1; · simp [TauCeti.padicIntAlgebraMap_apply]
  exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hq1))
    (by rw [one_sub_mul_qBracket, qPow_eq_padicQPow hq x, PadicInt.one_sub_mul_padicQBracket])

private lemma norm_exp_sub_one_sub_self_le_local {w : K} (hw : ‖w‖ < expRadius p) :
    ‖exp w - 1 - w‖ ≤ ‖w‖ * (‖w‖ / expRadius p) := by
  have hs := (summable_exp_term (p := p) hw).sum_add_tsum_nat_add 2
  rw [← exp_def, Finset.sum_range_succ, Finset.sum_range_one] at hs
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
    Nat.factorial_one, pow_one, one_mul] at hs
  rw [show exp w - 1 - w = ∑' k : ℕ, ((k + 2).factorial : K)⁻¹ * w ^ (k + 2) by
    linear_combination -hs]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg w) (div_nonneg (norm_nonneg w) expRadius_pos.le)) fun k ↦ ?_
  have hleg : ‖(((k + 2).factorial : K)⁻¹)‖ * expRadius p ^ (k + 1) ≤ 1 := by
    simpa only [show k + 2 - 1 = k + 1 by omega] using
      norm_inv_natCast_factorial_mul_expRadius_pow_sub_one_le_one (p := p) (K := K) (k := k + 2)
        (by omega)
  have hpow_le : (‖w‖ / expRadius p) ^ (k + 1) ≤ ‖w‖ / expRadius p := by
    rw [pow_succ']; exact mul_le_of_le_one_right (div_nonneg (norm_nonneg w) expRadius_pos.le)
      (pow_le_one₀ (div_nonneg (norm_nonneg w) expRadius_pos.le)
        ((div_lt_one expRadius_pos).mpr hw).le)
  rw [norm_mul, norm_pow, show ‖((k + 2).factorial : K)⁻¹‖ * ‖w‖ ^ (k + 2) =
      ‖w‖ * (‖((k + 2).factorial : K)⁻¹‖ * expRadius p ^ (k + 1)) *
        (‖w‖ / expRadius p) ^ (k + 1) by
    rw [pow_succ' ‖w‖ (k + 1), div_pow]; field_simp [(expRadius_pos (p := p)).ne']]
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg w) hleg) hpow_le
    (pow_nonneg (div_nonneg (norm_nonneg w) expRadius_pos.le) (k + 1)) (norm_nonneg w)

include hp hK in
/-- Classical limit $\lim_{q \to 1} [z]_q = z$ in any complete ultrametric extension `K / ℚ_[p]`. -/
theorem tendsto_qBracket_one (z : K) : Tendsto (fun q : K ↦ qBracket q z) (𝓝 1) (𝓝 z) := by
  have hnorm0 : Tendsto (fun q : K ↦ ‖(1 : K) - q‖) (𝓝 1) (𝓝 0) := by
    simpa using (((continuous_const (y := (1 : K))).sub continuous_id).norm.tendsto (1 : K))
  have hev : ∀ᶠ q : K in 𝓝 1, ‖(1 : K) - q‖ < expRadius p ∧ ‖z‖ * ‖(1 : K) - q‖ < expRadius p :=
    (hnorm0.eventually (gt_mem_nhds expRadius_pos)).and
      ((by simpa only [mul_zero] using hnorm0.const_mul ‖z‖ :
        Tendsto (fun q : K ↦ ‖z‖ * ‖(1 : K) - q‖) (𝓝 1) (𝓝 0)).eventually
        (gt_mem_nhds expRadius_pos))
  set C : ℝ := max (‖z‖ * (‖z‖ / expRadius p)) (‖z‖ / expRadius p)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hev.mono fun q ⟨hq, hzq⟩ ↦ ?_) (by simpa only [mul_zero] using hnorm0.const_mul C)
  rcases eq_or_ne q 1 with rfl | hq1; · simp
  have ht0 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have htn0 : ‖1 - q‖ ≠ 0 := norm_sub_rev (1 : K) q ▸ norm_ne_zero_iff.mpr ht0
  set w := z * qLog q; have hw : ‖w‖ < expRadius p := by rwa [norm_mul, norm_qLog_eq hq]
  rw [show qBracket q z - z = (exp w - 1 - w) / (q - 1) + z * (qLog q - (q - 1)) / (q - 1) by
    rw [qBracket_of_ne_one hq1, qPow_def, show 1 - q = -(q - 1) by ring]; field_simp [ht0]; ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_div, norm_sub_rev q 1]
    have h1 := div_le_div_of_nonneg_right (norm_exp_sub_one_sub_self_le_local hw)
      (norm_nonneg (1 - q))
    rw [show ‖w‖ = ‖z‖ * ‖1 - q‖ by dsimp only [w]; rw [norm_mul, norm_qLog_eq hq],
      show ‖z‖ * ‖1 - q‖ * (‖z‖ * ‖1 - q‖ / expRadius p) / ‖1 - q‖ =
        (‖z‖ * (‖z‖ / expRadius p)) * ‖1 - q‖ by field_simp [htn0]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [norm_div, norm_mul, qLog_def, norm_sub_rev q 1]
    have h2 := norm_degLog_sub_self_le (p := p) (lam := (1 : K)) (t := q - 1)
      (by simpa only [one_mul, norm_sub_rev] using hq)
    simp only [one_mul, norm_sub_rev q 1] at h2
    exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (norm_nonneg z))
      (norm_nonneg _)).trans_eq (by field_simp [htn0])).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Exact norm isometry `‖qBracket q z‖ = ‖z‖` inside `expRadius p`. -/
theorem norm_qBracket_eq {q : K} (hq : ‖1 - q‖ < expRadius p) {z : K}
    (hz : ‖z‖ * ‖1 - q‖ < expRadius p) : ‖qBracket q z‖ = ‖z‖ := by
  rcases eq_or_ne q 1 with rfl | hq1; · simp
  rw [qBracket_of_ne_one hq1, norm_div, norm_sub_rev 1, qPow_def,
    norm_exp_sub_one_eq (by rwa [norm_mul, norm_qLog_eq hq]), norm_mul, norm_qLog_eq hq,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hq1)))]

/-- Addition law `qBracket q (z₁ + z₂) = qBracket q z₁ + qPow q z₁ * qBracket q z₂`. -/
theorem qBracket_add {q : K} (hq : ‖1 - q‖ < expRadius p) {z₁ z₂ : K}
    (hz₁ : ‖z₁‖ * ‖1 - q‖ < expRadius p) (hz₂ : ‖z₂‖ * ‖1 - q‖ < expRadius p) :
    qBracket q (z₁ + z₂) = qBracket q z₁ + qPow q z₁ * qBracket q z₂ := by
  rcases eq_or_ne q 1 with rfl | hq1; · simp
  refine mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hq1)) ?_
  rw [one_sub_mul_qBracket, qPow_add hq hz₁ hz₂, mul_add, one_sub_mul_qBracket,
    ← mul_left_comm, one_sub_mul_qBracket]; ring

/-- Unconditional scale-base identity `qBracket q (m * z) = [m]_q * qBracket (q ^ m) z`. -/
theorem qBracket_natCast_mul {q : K} (hq : ‖1 - q‖ < expRadius p) (m : ℕ) (z : K) :
    qBracket q ((m : K) * z) = QAnalogue.qInt q m * qBracket (q ^ m) z := by
  rcases eq_or_ne q 1 with rfl | hq1; · simp
  exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hq1)) (by
    rw [one_sub_mul_qBracket, ← mul_assoc, QAnalogue.one_sub_mul_qInt, one_sub_mul_qBracket,
      qPow_pow_left hq m z])

/-- Strict $C^1(\mathbb{Z}_p, K)$ regularity of `y ↦ qPow q (z + c * y)` for `‖c‖ ≤ 1`. -/
theorem contDiffOne_qPow_affine {q z c : K} (hq : ‖1 - q‖ < expRadius p)
    (hz : ‖z‖ * ‖1 - q‖ < expRadius p) (hc : ‖c‖ ≤ 1) :
    PadicInt.ContDiffOne (fun y : ℤ_[p] ↦ qPow q (z + c * algebraMap ℚ_[p] K (y : ℚ_[p]))) := by
  have hz_lt : ‖z * qLog q‖ < expRadius p := by rwa [norm_mul, norm_qLog_eq hq]
  have hc_lt : ‖c * qLog q‖ < expRadius p := by
    rw [norm_mul, norm_qLog_eq hq]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hq
  rw [show (fun y : ℤ_[p] ↦ qPow q (z + c * algebraMap ℚ_[p] K (y : ℚ_[p]))) =
      fun y : ℤ_[p] ↦ exp (z * qLog q) * exp ((0 + algebraMap ℚ_[p] K (y : ℚ_[p])) * (c * qLog q))
      by ext y; rw [qPow_def, zero_add, ← exp_add hz_lt (by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _)
            (norm_padicInt_coe_le_one y)).trans_lt hc_lt)]; congr 1; ring]
  exact (PadicInt.ContDiffOne.const _).mul (contDiffOne_exp_add (p := p)
    (by simpa only [norm_zero, max_eq_left zero_le_one, one_mul] using hc_lt))

/-- Strict $C^1(\mathbb{Z}_p, K)$ regularity of `y ↦ qBracket q (z + c * y)` for `‖c‖ ≤ 1`. -/
theorem contDiffOne_qBracket_affine {q z c : K} (hq : ‖1 - q‖ < expRadius p)
    (hz : ‖z‖ * ‖1 - q‖ < expRadius p) (hc : ‖c‖ ≤ 1) :
    PadicInt.ContDiffOne (fun y : ℤ_[p] ↦ qBracket q (z + c * algebraMap ℚ_[p] K (y : ℚ_[p]))) := by
  rcases eq_or_ne q 1 with rfl | hq1
  · rw [show (fun y : ℤ_[p] ↦ qBracket (1 : K) (z + c * algebraMap ℚ_[p] K (y : ℚ_[p]))) =
        fun y : ℤ_[p] ↦ z + (y : ℚ_[p]) • c by ext y; simp [Algebra.smul_def, mul_comm]]
    exact (PadicInt.ContDiffOne.const z).add (PadicInt.ContDiffOne.coord_smul c)
  · rw [show (fun y : ℤ_[p] ↦ qBracket q (z + c * algebraMap ℚ_[p] K (y : ℚ_[p]))) =
        fun y : ℤ_[p] ↦ (1 - q)⁻¹ * (1 - qPow q (z + c * algebraMap ℚ_[p] K (y : ℚ_[p]))) by
      ext y; rw [qBracket_of_ne_one hq1, div_eq_inv_mul]]
    exact (PadicInt.ContDiffOne.const (1 - q)⁻¹).mul
      ((PadicInt.ContDiffOne.const 1).sub (contDiffOne_qPow_affine hq hz hc))

/-- The $p$-adic derivative of `y ↦ [y]_q` at `0 : ℤ_[p]`. -/
theorem padicDeriv_qBracket_zero {q : K} (hq : ‖1 - q‖ < expRadius p) :
    PadicInt.padicDeriv (fun y : ℤ_[p] ↦ qBracket q (algebraMap ℚ_[p] K (y : ℚ_[p]))) 0 =
      @ite K (q = 1) (Classical.propDecidable (q = 1)) 1 (qLog q / (q - 1)) := by
  classical rcases eq_or_ne q 1 with rfl | hq1
  · simp only [qBracket_one_left, ↓reduceIte]
    rw [show (fun y : ℤ_[p] ↦ algebraMap ℚ_[p] K (y : ℚ_[p])) =
        fun y : ℤ_[p] ↦ (y : ℚ_[p]) • (1 : K) by ext y; simp [Algebra.smul_def],
      PadicInt.padicDeriv_coord_smul]
  · simp only [hq1, ↓reduceIte]
    have hb0 : max 1 ‖(0 : K)‖ * ‖qLog q‖ < expRadius p := by
      simpa only [norm_zero, max_eq_left zero_le_one, one_mul, norm_qLog_eq hq] using hq
    have hexp := (contDiffOne_exp_add (p := p) hb0).hasPadicDerivAt 0
    rw [padicDeriv_exp_add (p := p) hb0 0, PadicInt.hasPadicDerivAt_iff] at hexp
    simp only [zero_add, PadicInt.coe_zero, map_zero, zero_mul, exp_zero, mul_one] at hexp
    refine PadicInt.HasPadicDerivAt.padicDeriv ?_; rw [PadicInt.hasPadicDerivAt_iff, div_eq_inv_mul]
    refine (hexp.const_mul (q - 1)⁻¹).congr fun y ↦ ?_
    rw [PadicInt.coe_zero, map_zero, qBracket_zero_right, sub_zero, qBracket_of_ne_one hq1,
      qPow_def, mul_smul_comm, show 1 - q = -(q - 1) by ring]
    congr 1; field_simp [sub_ne_zero.mpr hq1]; ring
end AnalyticQLaws
end Padic

/-! ### 2. Kim's bosonic $q$-Volkenborn partial sums and invariant integral -/
namespace PadicInt
section QVolkenbornSumDef
/-- The $N$-th bosonic $q$-Volkenborn partial sum at block scale `d`. -/
noncomputable def qVolkenbornSum (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] (q : K) (d : ℕ)
    (f : ℤ_[p] → K) (N : ℕ) : K :=
  (QAnalogue.qInt q (d * p ^ N))⁻¹ * ∑ x ∈ Finset.range (d * p ^ N), f (x : ℤ_[p]) * q ^ x

/-- Definitional unfolding of `PadicInt.qVolkenbornSum`. -/
theorem qVolkenbornSum_def (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] (q : K) (d : ℕ)
    (f : ℤ_[p] → K) (N : ℕ) : qVolkenbornSum p q d f N =
      (QAnalogue.qInt q (d * p ^ N))⁻¹ * ∑ x ∈ Finset.range (d * p ^ N), f (x : ℤ_[p]) * q ^ x :=
  rfl

/-- At $q = 1$ and $d = 1$, `qVolkenbornSum` reduces to `volkenbornSum`. -/
@[simp, grind =] theorem qVolkenbornSum_one_q_one_d {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] (f : ℤ_[p] → K) (N : ℕ) :
    qVolkenbornSum p (1 : K) 1 f N = volkenbornSum f N := by
  rw [qVolkenbornSum_def, volkenbornSum_def, one_mul, QAnalogue.qInt_one_left, Algebra.smul_def,
    map_inv₀, map_pow, map_natCast, Nat.cast_pow]; simp only [one_pow, mul_one]

/-- Dyadic root-of-unity sharpness at $p = 2, q = -1 \in \mathbb{Q}_2$ for $N \ge 1$. -/
theorem qVolkenbornSum_two_neg_one_eq_zero (d : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    qVolkenbornSum 2 (-1 : ℚ_[2]) d (fun _ ↦ 1) N = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have hmul := QAnalogue.one_sub_mul_qInt (-1 : ℚ_[2]) (d * 2 ^ (k + 1))
  rw [show (1 : ℚ_[2]) - (-1) = 2 by norm_num, show d * 2 ^ (k + 1) = 2 * (d * 2 ^ k) by ring,
    pow_mul, neg_one_sq, one_pow, sub_self] at hmul
  rw [qVolkenbornSum_def, show d * 2 ^ (k + 1) = 2 * (d * 2 ^ k) by ring,
    (mul_eq_zero.mp hmul).resolve_left (by norm_num), inv_zero, zero_mul]
end QVolkenbornSumDef

section QVolkenbornIntegralBasic
/-- Kim's bosonic $p$-adic $q$-Volkenborn integral. -/
noncomputable def qVolkenbornIntegral (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (q : K) (f : ℤ_[p] → K) : K :=
  volkenbornIntegral (fun x : ℤ_[p] ↦ f x * Padic.qPow q (algebraMap ℚ_[p] K (x : ℚ_[p]))) /
    volkenbornIntegral (fun x : ℤ_[p] ↦ Padic.qPow q (algebraMap ℚ_[p] K (x : ℚ_[p])))
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
/-- Definitional unfolding of `PadicInt.qVolkenbornIntegral`. -/
theorem qVolkenbornIntegral_def (q : K) (f : ℤ_[p] → K) : qVolkenbornIntegral p q f =
    volkenbornIntegral (fun x : ℤ_[p] ↦ f x * Padic.qPow q (algebraMap ℚ_[p] K (x : ℚ_[p]))) /
      volkenbornIntegral (fun x : ℤ_[p] ↦ Padic.qPow q (algebraMap ℚ_[p] K (x : ℚ_[p]))) := rfl

/-- Pointwise congruence for `PadicInt.qVolkenbornIntegral`. -/
theorem qVolkenbornIntegral_congr {q : K} {f g : ℤ_[p] → K} (hfg : ∀ x, f x = g x) :
    qVolkenbornIntegral p q f = qVolkenbornIntegral p q g := by
  rw [qVolkenbornIntegral_def, qVolkenbornIntegral_def,
    volkenbornIntegral_congr fun x ↦ by rw [hfg x]]

/-- At $q = 1$, `qVolkenbornIntegral` reduces to `volkenbornIntegral`. -/
@[simp, grind =] theorem qVolkenbornIntegral_one_left (f : ℤ_[p] → K) :
    qVolkenbornIntegral p (1 : K) f = volkenbornIntegral f := by
  rw [qVolkenbornIntegral_def]
  simp only [Padic.qPow_one_left, mul_one, volkenbornIntegral_const, div_one]

private lemma volkenbornIntegral_const_mul (c : K) {f : ℤ_[p] → K} (hf : VolkenbornIntegrable f) :
    volkenbornIntegral (fun x ↦ c * f x) = c * volkenbornIntegral f := by
  simpa using ((ContinuousLinearMap.mulLeftRight ℚ_[p] K c 1).map_volkenbornIntegral hf).symm

private lemma norm_apply_le_max {f : ℤ_[p] → K} (hf : ContDiffOne f) (z : ℤ_[p]) :
    ‖f z‖ ≤ max 1 ‖hf.toContinuousMap‖ := by
  rw [← congrFun hf.coe_toContinuousMap z]
  exact (hf.toContinuousMap.norm_coe_le_norm z).trans (le_max_right _ _)

private lemma norm_pow_div_factorial_le_expRadius (t : K) (m : ℕ) :
    ‖t ^ m / (m.factorial : K)‖ ≤ (‖t‖ / Padic.expRadius p) ^ m := by
  rw [norm_div, norm_pow, div_eq_mul_inv, div_pow, ← norm_inv,
    show ‖t‖ ^ m * ‖((m.factorial : K)⁻¹)‖ =
      (‖t‖ ^ m / Padic.expRadius p ^ m) * (‖((m.factorial : K)⁻¹)‖ * Padic.expRadius p ^ m) by
      field_simp [(Padic.expRadius_pos (p := p)).ne']]
  exact mul_le_of_le_one_right (div_nonneg (by positivity) (pow_nonneg Padic.expRadius_pos.le _))
    (Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) m)

private lemma norm_quotient_le_of_offDiag {f : ℤ_[p] → K} (hf : ContDiffOne f) {C : ℝ}
    (hC0 : 0 ≤ C) (h : ∀ x y : ℤ_[p], x ≠ y → ‖hf.quotient (x, y)‖ ≤ C) : ‖hf.quotient‖ ≤ C := by
  refine (ContinuousMap.norm_le _ hC0).mpr fun ⟨x, y⟩ ↦ ?_
  by_cases hxy : x = y
  · subst hxy; have : (𝓝[≠] x).NeBot := nhdsWithin_compl_singleton_neBot x
    have hconv : Tendsto (fun z : ℤ_[p] ↦ ‖hf.quotient (z, x)‖) (𝓝[≠] x)
        (𝓝 ‖hf.quotient (x, x)‖) := ((hf.quotient.continuous.tendsto (x, x)).comp
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds tendsto_const_nhds)).norm
    exact le_of_tendsto hconv (eventually_mem_nhdsWithin.mono fun z hz ↦ h z x hz)
  · exact h x y hxy
end QVolkenbornIntegralBasic

section QVolkenbornIntegralAnalytic
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

private lemma contDiffOne_qPow_coe {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) :
    ContDiffOne (fun x : ℤ_[p] ↦ Padic.qPow q (algebraMap ℚ_[p] K (x : ℚ_[p]))) := by
  simpa only [zero_add, one_mul] using Padic.contDiffOne_qPow_affine (p := p) (z := 0) (c := 1) hq
    (by simp [Padic.expRadius_pos]) (by simp)

private lemma volkenbornIntegrable_mul_qPow {q : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    {f : ℤ_[p] → K} (hf : ContDiffOne f) :
    VolkenbornIntegrable (fun x : ℤ_[p] ↦ f x * Padic.qPow q (algebraMap ℚ_[p] K (x : ℚ_[p]))) :=
  (hf.mul (contDiffOne_qPow_coe hq)).volkenbornIntegrable

private lemma padicDeriv_qPow_coe_zero {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) :
    padicDeriv (fun x : ℤ_[p] ↦ Padic.qPow q (algebraMap ℚ_[p] K (x : ℚ_[p]))) 0 =
      Padic.qLog q := by
  simpa only [Padic.qPow_def, zero_add, PadicInt.coe_zero, map_zero, zero_mul, Padic.exp_zero,
    mul_one] using Padic.padicDeriv_exp_add (p := p)
      (by simpa only [norm_zero, max_eq_left zero_le_one, one_mul, Padic.norm_qLog_eq hq] using hq :
        max 1 ‖(0 : K)‖ * ‖Padic.qLog q‖ < Padic.expRadius p) 0

private lemma qPow_coe_add_one {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) (x : ℤ_[p]) :
    Padic.qPow q (algebraMap ℚ_[p] K ((x + 1 : ℤ_[p]) : ℚ_[p])) =
      q * Padic.qPow q (algebraMap ℚ_[p] K (x : ℚ_[p])) := by
  rw [PadicInt.coe_add, PadicInt.coe_one, map_add, map_one, add_comm,
    Padic.qPow_add hq (by simpa only [norm_one, one_mul] using hq)
      (Padic.norm_padicInt_mul_lt hq x), Padic.qPow_one_right hq]

/-- Closed-form Volkenborn integral of `x ↦ qPow q x` on `ℤ_[p]` for `‖1 - q‖ < expRadius p`. -/
theorem volkenbornIntegral_qPow_eq {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) :
    volkenbornIntegral (fun x : ℤ_[p] ↦ Padic.qPow q (algebraMap ℚ_[p] K (x : ℚ_[p]))) =
      @ite K (q = 1) (Classical.propDecidable (q = 1)) 1 (Padic.qLog q / (q - 1)) := by
  classical rcases eq_or_ne q 1 with rfl | hq1; · simp
  simp only [hq1, ↓reduceIte]; have hcq := contDiffOne_qPow_coe hq
  have hshift := hcq.volkenbornIntegral_shift_sub
  rw [funext (qPow_coe_add_one hq), volkenbornIntegral_const_mul q hcq.volkenbornIntegrable,
    padicDeriv_qPow_coe_zero hq] at hshift
  rw [eq_div_iff (sub_ne_zero.mpr hq1)]; linear_combination hshift

/-- Exact unit ultrametric norm `‖∫ q^x dx‖ = 1` on `‖1 - q‖ < expRadius p`. -/
theorem norm_volkenbornIntegral_qPow_eq_one {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) :
    ‖volkenbornIntegral (fun x : ℤ_[p] ↦ Padic.qPow q (algebraMap ℚ_[p] K (x : ℚ_[p])))‖ = 1 := by
  classical rw [volkenbornIntegral_qPow_eq hq]; split_ifs with hq1; · exact norm_one
  rw [norm_div, Padic.norm_qLog_eq hq, norm_sub_rev q 1,
    div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hq1)))]

/-- Nonvanishing `∫ q^x dx ≠ 0` on `‖1 - q‖ < expRadius p`. -/
theorem volkenbornIntegral_qPow_ne_zero {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) :
    volkenbornIntegral (fun x : ℤ_[p] ↦ Padic.qPow q (algebraMap ℚ_[p] K (x : ℚ_[p]))) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_volkenbornIntegral_qPow_eq_one hq]; exact one_ne_zero)

/-- Normalization `qVolkenbornIntegral p q (fun _ ↦ c) = c` on `‖1 - q‖ < expRadius p`. -/
theorem qVolkenbornIntegral_const {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) (c : K) :
    qVolkenbornIntegral p q (fun _ ↦ c) = c := by
  rw [qVolkenbornIntegral_def,
    volkenbornIntegral_const_mul c (contDiffOne_qPow_coe hq).volkenbornIntegrable,
    mul_div_cancel_right₀ _ (volkenbornIntegral_qPow_ne_zero hq)]

/-- Additivity of `PadicInt.qVolkenbornIntegral` on `C^1(ℤ_[p], K)` for `‖1 - q‖ < expRadius p`. -/
theorem qVolkenbornIntegral_add {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) {f g : ℤ_[p] → K}
    (hf : ContDiffOne f) (hg : ContDiffOne g) :
    qVolkenbornIntegral p q (fun x ↦ f x + g x) =
      qVolkenbornIntegral p q f + qVolkenbornIntegral p q g := by
  rw [qVolkenbornIntegral_def, qVolkenbornIntegral_def, qVolkenbornIntegral_def, ← add_div]; congr 1
  rw [volkenbornIntegral_congr fun _ ↦ add_mul _ _ _,
    volkenbornIntegral_add (volkenbornIntegrable_mul_qPow hq hf)
      (volkenbornIntegrable_mul_qPow hq hg)]

/-- Scalar homogeneity `I_q(c * f) = c * I_q(f)` on `C^1(ℤ_[p], K)` for `‖1 - q‖ < expRadius p`. -/
theorem qVolkenbornIntegral_const_mul {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) (c : K)
    {f : ℤ_[p] → K} (hf : ContDiffOne f) :
    qVolkenbornIntegral p q (fun x ↦ c * f x) = c * qVolkenbornIntegral p q f := by
  rw [qVolkenbornIntegral_def, qVolkenbornIntegral_def, mul_div_assoc']; congr 1
  simpa only [mul_assoc] using volkenbornIntegral_const_mul c (volkenbornIntegrable_mul_qPow hq hf)

/-- Finite-sum linearity of `PadicInt.qVolkenbornIntegral` on `C^1(ℤ_[p], K)` families. -/
theorem qVolkenbornIntegral_finset_sum {ι : Type*} (s : Finset ι) {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) {f : ι → ℤ_[p] → K} (hf : ∀ i ∈ s, ContDiffOne (f i)) :
    qVolkenbornIntegral p q (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, qVolkenbornIntegral p q (f i) := by
  simp only [qVolkenbornIntegral_def, ← Finset.sum_div]; congr 1
  rw [volkenbornIntegral_congr fun x ↦ Finset.sum_mul _ _ _]
  exact volkenbornIntegral_sum s fun i hi ↦ volkenbornIntegrable_mul_qPow hq (hf i hi)

/-- Block convergence `qVolkenbornSum p q d f N → qVolkenbornIntegral p q f` for `1 ≤ d`. -/
theorem ContDiffOne.tendsto_qVolkenbornSum {f : ℤ_[p] → K} (hf : ContDiffOne f) {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (qVolkenbornSum p q d f) atTop (𝓝 (qVolkenbornIntegral p q f)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hd0 : 0 < d := by omega
  have hcq := contDiffOne_qPow_coe hq
  refine (((hf.mul hcq).tendsto_volkenbornSum_mul hd0).div
    (hcq.tendsto_volkenbornSum_mul hd0) (volkenbornIntegral_qPow_ne_zero hq)).congr fun N ↦ ?_
  have hdN_ne : ((d * p ^ N : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (pow_ne_zero N hp.out.ne_zero))
  simp only [Pi.div_apply, Pi.mul_apply, Algebra.smul_def, map_inv₀, map_natCast,
    PadicInt.coe_natCast, Padic.qPow_natCast hq]
  rw [qVolkenbornSum_def, QAnalogue.qInt_def, mul_div_mul_left _ _ (inv_ne_zero hdN_ne),
    div_eq_inv_mul]

/-- Kim's bosonic $q$-shift equation for `f ∈ C^1(ℤ_[p], K)` and `q ≠ 1` inside `expRadius p`. -/
theorem ContDiffOne.qVolkenbornIntegral_shift {f : ℤ_[p] → K} (hf : ContDiffOne f) {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) (hq1 : q ≠ 1) :
    q * qVolkenbornIntegral p q (fun x ↦ f (x + 1)) - qVolkenbornIntegral p q f =
      (q - 1) * f 0 + ((q - 1) / Padic.qLog q) * padicDeriv f 0 := by
  let g : ℤ_[p] → K := fun x ↦ Padic.qPow q (algebraMap ℚ_[p] K (x : ℚ_[p]))
  have hcq : ContDiffOne g := contDiffOne_qPow_coe hq
  have hprod : ContDiffOne (fun x ↦ f x * g x) := hf.mul hcq
  have hshift := hprod.volkenbornIntegral_shift_sub
  have hd0 := ((hf.hasPadicDerivAt 0).mul (hcq.hasPadicDerivAt 0)).padicDeriv
  change padicDeriv (fun x ↦ f x * g x) 0 = _ at hd0
  rw [show g 0 = 1 by simp [g], mul_one, show padicDeriv g 0 = Padic.qLog q from
    padicDeriv_qPow_coe_zero hq] at hd0
  rw [show (fun x : ℤ_[p] ↦ f (x + 1) * g (x + 1)) = fun x ↦ q * (f (x + 1) * g x) by
    ext x; dsimp only [g]; rw [qPow_coe_add_one hq x]; ring,
    volkenbornIntegral_const_mul q (volkenbornIntegrable_mul_qPow hq (hf.comp_add_right 1)),
    hd0] at hshift
  have hden := volkenbornIntegral_qPow_eq (p := p) hq; simp only [hq1, ↓reduceIte] at hden
  rw [qVolkenbornIntegral_def, qVolkenbornIntegral_def, mul_div_assoc', ← sub_div]
  dsimp only [g] at hshift; rw [hshift, hden]
  field_simp [Padic.qLog_ne_zero hq1 hq, sub_ne_zero.mpr hq1]; ring

private lemma contDiffOne_pow_mul_qPow {f : ℤ_[p] → K} (hf : ContDiffOne f) {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) (m : ℕ) :
    ContDiffOne (fun y : ℤ_[p] ↦ f y ^ m * Padic.qPow q (algebraMap ℚ_[p] K (y : ℚ_[p]))) :=
  (hf.pow m).mul (contDiffOne_qPow_coe hq)

private lemma norm_pow_mul_qPow_quotient_le {f : ℤ_[p] → K} (hf : ContDiffOne f) {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) (m : ℕ) :
    ‖(contDiffOne_pow_mul_qPow hf hq m).quotient‖ ≤
      max ‖hf.quotient‖ 1 * (max 1 ‖hf.toContinuousMap‖) ^ m := by
  set M := max 1 ‖hf.toContinuousMap‖; have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM1; have hc := contDiffOne_pow_mul_qPow hf hq m
  let g : ℤ_[p] → K := fun z ↦ Padic.qPow q (algebraMap ℚ_[p] K (z : ℚ_[p]))
  refine norm_quotient_le_of_offDiag hc
    (mul_nonneg (le_max_of_le_right zero_le_one) (pow_nonneg hM0 m)) fun x y hxy ↦ ?_
  have hpow_sub : ‖f x ^ m - f y ^ m‖ ≤ ‖hf.quotient‖ * M ^ m * ‖x - y‖ := by
    rw [← geom_sum₂_mul (f x) (f y) m, hf.sub_eq_smul_quotient x y, Algebra.smul_def,
      norm_mul, norm_mul, norm_algebraMap', PadicInt.norm_coe]
    have hsum : ‖∑ i ∈ Finset.range m, f x ^ i * f y ^ (m - 1 - i)‖ ≤ M ^ m :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hM0 m) fun i hi ↦ by
        rw [norm_mul, norm_pow, norm_pow]
        exact ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_max hf x) i)
          (pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_max hf y) _) (by positivity)
          (pow_nonneg hM0 i)).trans_eq (by rw [← pow_add])).trans
          (pow_le_pow_right₀ hM1 (by have := Finset.mem_range.mp hi; omega))
    exact (mul_le_mul hsum (mul_le_mul_of_nonneg_left (hf.quotient.norm_coe_le_norm (x, y))
      (norm_nonneg _)) (by positivity) (pow_nonneg hM0 m)).trans_eq (by ring)
  have hy_lt := Padic.norm_padicInt_mul_lt hq y
  have hxy_lt := Padic.norm_padicInt_mul_lt hq (x - y)
  have hq_sub : ‖g x - g y‖ ≤ ‖x - y‖ := by
    rw [show g x - g y = g y * (g (x - y) - 1) by
      dsimp only [g]; rw [mul_sub, mul_one, ← Padic.qPow_add hq hy_lt hxy_lt]
      congr 2; rw [PadicInt.coe_sub, map_sub]; ring]
    dsimp only [g]; rw [norm_mul, Padic.norm_qPow_eq_one hq hy_lt, one_mul, Padic.qPow_def,
      Padic.norm_exp_sub_one_eq (by rwa [norm_mul, Padic.norm_qLog_eq hq]), norm_mul,
      norm_algebraMap', PadicInt.norm_coe, Padic.norm_qLog_eq hq]
    exact mul_le_of_le_one_right (norm_nonneg _) (hq.le.trans Padic.expRadius_lt_one.le)
  rw [hc.quotient_of_ne hxy, Algebra.smul_def, map_inv₀, norm_mul, norm_inv, norm_algebraMap',
    PadicInt.norm_coe, inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)),
    show f x ^ m * g x - f y ^ m * g y = (f x ^ m - f y ^ m) * g x + f y ^ m * (g x - g y) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, show ‖g x‖ = 1 from Padic.norm_qPow_eq_one hq (Padic.norm_padicInt_mul_lt hq x),
      mul_one]
    exact (hpow_sub.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ‖hf.quotient‖ 1) (pow_nonneg hM0 m))
      (norm_nonneg _))).trans_eq (mul_comm _ _)
  · rw [norm_mul, norm_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_max hf y) m) hq_sub
      (norm_nonneg _) (pow_nonneg hM0 m)).trans ((mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (pow_nonneg hM0 m) (le_max_right ‖hf.quotient‖ 1))
        (norm_nonneg _)).trans_eq (mul_comm _ _))

private lemma exp_mul_qPow_tsum_aux {f : ℤ_[p] → K} (hf : ContDiffOne f) {q t : K}
    (hq : ‖1 - q‖ < Padic.expRadius p)
    (ht : max 1 ‖hf.toContinuousMap‖ * ‖t‖ < Padic.expRadius p) :
    ContDiffOne
        (fun y : ℤ_[p] ↦ Padic.exp (f y * t) * Padic.qPow q (algebraMap ℚ_[p] K (y : ℚ_[p]))) ∧
      Summable (fun m : ℕ ↦ volkenbornIntegral
        (fun y : ℤ_[p] ↦ f y ^ m * (t ^ m / (m.factorial : K)) *
          Padic.qPow q (algebraMap ℚ_[p] K (y : ℚ_[p])))) ∧
      volkenbornIntegral
          (fun y : ℤ_[p] ↦ Padic.exp (f y * t) * Padic.qPow q (algebraMap ℚ_[p] K (y : ℚ_[p]))) =
        ∑' m : ℕ, volkenbornIntegral
          (fun y : ℤ_[p] ↦ f y ^ m * (t ^ m / (m.factorial : K)) *
            Padic.qPow q (algebraMap ℚ_[p] K (y : ℚ_[p]))) := by
  set M := max 1 ‖hf.toContinuousMap‖; set ρ := M * ‖t‖ / Padic.expRadius p
  have hM0 : 0 ≤ M := le_max_of_le_left zero_le_one
  have hρ_lim : Tendsto (fun m : ℕ ↦ ρ ^ m) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (mul_nonneg hM0 (norm_nonneg t)) Padic.expRadius_pos.le)
    ((div_lt_one Padic.expRadius_pos).mpr ht)
  let v : ℕ → ℤ_[p] → K := fun m y ↦
    f y ^ m * (t ^ m / (m.factorial : K)) * Padic.qPow q (algebraMap ℚ_[p] K (y : ℚ_[p]))
  let Φv : ℕ → C(ℤ_[p] × ℤ_[p], K) :=
    fun m ↦ (t ^ m / (m.factorial : K)) • (contDiffOne_pow_mul_qPow hf hq m).quotient
  have hΦv : ∀ m x y, x ≠ y → Φv m (x, y) = ((x - y : ℤ_[p]) : ℚ_[p])⁻¹ • (v m x - v m y) :=
    fun m x y hxy ↦ by
      dsimp only [v, Φv]; rw [smul_apply,
        (contDiffOne_pow_mul_qPow hf hq m).quotient_of_ne hxy, smul_eq_mul, mul_smul_comm]
      congr 1; ring
  have hv0 : Tendsto (fun m : ℕ ↦ ‖v m 0‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ by
      dsimp only [v]; rw [PadicInt.coe_zero, map_zero, Padic.qPow_zero_right, mul_one, norm_mul,
        norm_pow]
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_max hf 0) m)
        (norm_pow_div_factorial_le_expRadius t m) (norm_nonneg _)
        (pow_nonneg hM0 m)).trans_eq (by rw [← mul_pow]; congr 1; ring)) hρ_lim
  have hΦv0 : Tendsto (fun m : ℕ ↦ ‖Φv m‖) atTop (𝓝 0) :=
    squeeze_zero (g := fun m ↦ max ‖hf.quotient‖ 1 * ρ ^ m) (fun _ ↦ norm_nonneg _) (fun m ↦ by
      dsimp only [Φv]; rw [norm_smul]
      exact (mul_le_mul (norm_pow_div_factorial_le_expRadius t m)
        (norm_pow_mul_qPow_quotient_le hf hq m) (norm_nonneg _)
        (pow_nonneg (div_nonneg (norm_nonneg t) Padic.expRadius_pos.le) m)).trans_eq (by
          rw [show (‖t‖ / Padic.expRadius p) ^ m * (max ‖hf.quotient‖ 1 * M ^ m) =
            max ‖hf.quotient‖ 1 * ((‖t‖ / Padic.expRadius p) ^ m * M ^ m) by ring, ← mul_pow]
          congr 1; dsimp only [ρ]; congr 1; ring))
      (by simpa only [mul_zero] using hρ_lim.const_mul (max ‖hf.quotient‖ 1))
  obtain ⟨_, hc1_v, hsumm_Iv, htsum_Iv, _⟩ := volkenbornIntegral_tsum_of_contDiffOne hΦv hv0 hΦv0
  have hsum_v : (fun y : ℤ_[p] ↦ Padic.exp (f y * t) *
      Padic.qPow q (algebraMap ℚ_[p] K (y : ℚ_[p]))) = fun y ↦ ∑' m, v m y := by
    ext y; rw [Padic.exp_def, ← tsum_mul_right]
    exact tsum_congr fun m ↦ by dsimp only [v]; rw [mul_pow, div_eq_mul_inv]; ring
  exact ⟨hsum_v ▸ hc1_v, hsumm_Iv, hsum_v ▸ htsum_Iv⟩

/-- Boundedness of `∑ I_q(f^m) X^m / m!` at radius `r` when
`max 1 ‖hf.toContinuousMap‖ * r ≤ expRadius p`. -/
theorem ContDiffOne.isBoundedPadic_qVolkenbornIntegral_pow {f : ℤ_[p] → K} (hf : ContDiffOne f)
    {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : max 1 ‖hf.toContinuousMap‖ * r ≤ Padic.expRadius p) :
    PowerSeries.IsBoundedPadic r
      (PowerSeries.mk fun m : ℕ ↦
        qVolkenbornIntegral p q (fun y ↦ f y ^ m) * (m.factorial : K)⁻¹) := by
  set M := max 1 ‖hf.toContinuousMap‖; set C := max 1 ((p : ℝ) * max ‖hf.quotient‖ 1)
  have hM0 : 0 ≤ M := le_max_of_le_left zero_le_one
  have hC0 : 0 ≤ C := le_max_of_le_left zero_le_one
  let g : ℤ_[p] → K := fun y ↦ Padic.qPow q (algebraMap ℚ_[p] K (y : ℚ_[p]))
  rw [PowerSeries.isBoundedPadic_def]; refine ⟨C, hC0, fun m ↦ ?_⟩
  rw [PowerSeries.coeff_mk, norm_mul, qVolkenbornIntegral_def, norm_div,
    norm_volkenbornIntegral_qPow_eq_one hq, div_one]
  have hint_le : ‖volkenbornIntegral (fun y : ℤ_[p] ↦ f y ^ m * g y)‖ ≤ C * M ^ m := by
    refine (contDiffOne_pow_mul_qPow hf hq m).norm_volkenbornIntegral_le.trans ?_
    rw [PadicInt.coe_zero, map_zero, Padic.qPow_zero_right, mul_one, norm_pow]
    exact max_le ((pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_max hf 0) m).trans
      (le_mul_of_one_le_left (pow_nonneg hM0 m) (le_max_left _ _)))
      ((mul_le_mul_of_nonneg_left (norm_pow_mul_qPow_quotient_le hf hq m) (by positivity)).trans
        (by rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hM0 m)))
  calc ‖volkenbornIntegral (fun y : ℤ_[p] ↦ f y ^ m * g y)‖ * ‖(m.factorial : K)⁻¹‖ * r ^ m
    _ ≤ C * M ^ m * ‖(m.factorial : K)⁻¹‖ * r ^ m := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hint_le (norm_nonneg _)) (pow_nonneg hr0 m)
    _ = C * (‖(m.factorial : K)⁻¹‖ * (M * r) ^ m) := by rw [mul_pow]; ring
    _ ≤ C * (‖(m.factorial : K)⁻¹‖ * Padic.expRadius p ^ m) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hM0 hr0) hr m) (norm_nonneg _)) hC0
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left
      (Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) m) hC0
    _ = C := mul_one C

/-- Termwise exponential series integration `I_q(exp (f(·) * t)) = ∑' m, I_q(f^m) * (t^m / m!)`. -/
theorem ContDiffOne.qVolkenbornIntegral_exp_mul_eq_tsum {f : ℤ_[p] → K} (hf : ContDiffOne f)
    {q t : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    (ht : max 1 ‖hf.toContinuousMap‖ * ‖t‖ < Padic.expRadius p) :
    ContDiffOne (fun y : ℤ_[p] ↦ Padic.exp (f y * t)) ∧
      Summable (fun m : ℕ ↦
        qVolkenbornIntegral p q (fun y ↦ f y ^ m) * (t ^ m / (m.factorial : K))) ∧
      qVolkenbornIntegral p q (fun y ↦ Padic.exp (f y * t)) =
        ∑' m : ℕ, qVolkenbornIntegral p q (fun y ↦ f y ^ m) * (t ^ m / (m.factorial : K)) := by
  have hc1_1 := (exp_mul_qPow_tsum_aux hf
    (show ‖(1 : K) - 1‖ < Padic.expRadius p by simpa using Padic.expRadius_pos) ht).1
  simp only [Padic.qPow_one_left, mul_one] at hc1_1
  obtain ⟨_, hsumm_Iv, htsum_Iv⟩ := exp_mul_qPow_tsum_aux hf hq ht
  let g : ℤ_[p] → K := fun y ↦ Padic.qPow q (algebraMap ℚ_[p] K (y : ℚ_[p]))
  set D := volkenbornIntegral g
  have hterm : ∀ m : ℕ,
      volkenbornIntegral (fun y : ℤ_[p] ↦ f y ^ m * (t ^ m / (m.factorial : K)) * g y) * D⁻¹ =
      qVolkenbornIntegral p q (fun y ↦ f y ^ m) * (t ^ m / (m.factorial : K)) := fun m ↦ by
    have hpow_m : ContDiffOne (fun y : ℤ_[p] ↦ f y ^ m) := hf.pow m
    rw [volkenbornIntegral_congr fun y ↦ show f y ^ m * (t ^ m / (m.factorial : K)) * g y =
        (t ^ m / (m.factorial : K)) * (f y ^ m * g y) by ring,
      volkenbornIntegral_const_mul _ (volkenbornIntegrable_mul_qPow hq hpow_m),
      qVolkenbornIntegral_def, div_eq_mul_inv]; ring
  refine ⟨hc1_1, (hsumm_Iv.mul_right D⁻¹).congr hterm, ?_⟩
  rw [qVolkenbornIntegral_def, htsum_Iv, div_eq_mul_inv, ← tsum_mul_right]; exact tsum_congr hterm
end QVolkenbornIntegralAnalytic
end PadicInt

/-! ### 3. Carlitz $q$-Bernoulli numbers, polynomials, and $q$-Volkenborn integrals -/
namespace Padic
section QBernoulliDefs
variable {K : Type*} [Field K] [Algebra ℚ K]
/-- Carlitz's $q$-Bernoulli numbers $\beta_{n, q}$ in a $\mathbb{Q}$-algebra field `K`. -/
noncomputable def qBernoulli (q : K) : ℕ → K
  | 0 => 1
  | n + 1 => @ite K (q = 1) (Classical.propDecidable (q = 1))
      (algebraMap ℚ K (_root_.bernoulli (n + 1)))
      (((if n + 1 = 1 then (1 : K) else 0) - q * ∑ i : Fin (n + 1),
        have : i.val < n + 1 := i.isLt
        ((n + 1).choose i.val : K) * q ^ i.val * qBernoulli q i.val) / (q ^ (n + 2) - 1))
termination_by m => m

/-- Recursive unfolding of `Padic.qBernoulli` over `Finset.range`. -/
theorem qBernoulli_def (q : K) (n : ℕ) : qBernoulli q n =
    match n with
    | 0 => 1
    | k + 1 => @ite K (q = 1) (Classical.propDecidable (q = 1))
        (algebraMap ℚ K (_root_.bernoulli (k + 1)))
        (((if k + 1 = 1 then (1 : K) else 0) -
          q * ∑ i ∈ Finset.range (k + 1), ((k + 1).choose i : K) * q ^ i * qBernoulli q i) /
          (q ^ (k + 2) - 1)) := by
  cases n with | zero => rw [qBernoulli] | succ k =>
    rw [qBernoulli]; dsimp only; rw [← Fin.sum_univ_eq_sum_range]

/-- Zeroth Carlitz $q$-Bernoulli number $\beta_{0, q} = 1$. -/
@[simp, grind =] theorem qBernoulli_zero (q : K) : qBernoulli q 0 = 1 := by rw [qBernoulli]

/-- Specialization $\beta_{n, 1} = B_n$ at $q = 1$. -/
@[simp, grind =] theorem qBernoulli_one_left (n : ℕ) :
    qBernoulli (1 : K) n = algebraMap ℚ K (_root_.bernoulli n) := by
  classical cases n with
  | zero => rw [qBernoulli_zero, _root_.bernoulli_zero, map_one] | succ k => simp [qBernoulli_def]

/-- First Carlitz $q$-Bernoulli number $\beta_{1, q} = -(1 + q)^{-1}$ when `1 + q ≠ 0`. -/
theorem qBernoulli_one_right {q : K} (hq : 1 + q ≠ 0) : qBernoulli q 1 = -(1 + q)⁻¹ := by
  classical have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  rcases eq_or_ne q 1 with rfl | hq1
  · rw [qBernoulli_one_left, _root_.bernoulli_one]
    simp only [map_neg]; norm_num
  · rw [show (1 : ℕ) = 0 + 1 from rfl, qBernoulli_def]; dsimp only
    simp only [hq1, Nat.zero_add, ↓reduceIte, Finset.sum_range_one, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, mul_one, qBernoulli_zero]
    rw [show q ^ 2 - 1 = (q - 1) * (1 + q) by ring]; field_simp [hq, sub_ne_zero.mpr hq1]; ring

/-- Carlitz's umbral recurrence for `1 ≤ n` and `q = 1 ∨ q ^ (n + 1) ≠ 1`. -/
theorem qBernoulli_umbral {q : K} {n : ℕ} (hn : 1 ≤ n) (hq : q = 1 ∨ q ^ (n + 1) ≠ 1) :
    q * (∑ i ∈ Finset.range (n + 1), (n.choose i : K) * q ^ i * qBernoulli q i) -
      qBernoulli q n = if n = 1 then 1 else 0 := by
  classical rcases eq_or_ne q 1 with rfl | hq1
  · simp only [one_mul, one_pow, mul_one, qBernoulli_one_left]
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, add_sub_cancel_right]
    simpa only [map_sum, map_mul, map_natCast, apply_ite (algebraMap ℚ K), map_one, map_zero]
      using congrArg (algebraMap ℚ K) (_root_.sum_bernoulli n)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hqk : q ^ (k + 2) - 1 ≠ 0 := sub_ne_zero.mpr (hq.resolve_left hq1)
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, mul_add, ← mul_assoc,
      ← pow_succ', qBernoulli_def]; dsimp only; simp only [hq1, ↓reduceIte]; field_simp [hqk]; ring

/-- Uniqueness of Carlitz's $q$-Bernoulli numbers away from roots of unity. -/
theorem qBernoulli_unique {q : K} (hq : ∀ k : ℕ, 1 ≤ k → q ^ (k + 1) ≠ 1) {b : ℕ → K}
    (hb0 : b 0 = 1) (humb : ∀ k : ℕ, 1 ≤ k →
      q * (∑ i ∈ Finset.range (k + 1), (k.choose i : K) * q ^ i * b i) - b k =
        if k = 1 then 1 else 0) (n : ℕ) : b n = qBernoulli q n := by
  refine Nat.strong_induction_on n fun k ih ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0; · simp [hb0]
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have h1 := humb k hk; have h2 := qBernoulli_umbral (K := K) hk (Or.inr (hq k hk))
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at h1 h2
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi)]] at h1
  have hdiff : (q ^ (k + 1) - 1) * (b k - qBernoulli q k) = 0 := by
    have hp1 : q * (q ^ k * b k) = q ^ (k + 1) * b k := by rw [← mul_assoc, ← pow_succ']
    have hp2 : q * (q ^ k * qBernoulli q k) = q ^ (k + 1) * qBernoulli q k := by
      rw [← mul_assoc, ← pow_succ']
    linear_combination h1 - h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hq k hk)))
end QBernoulliDefs
section QBernoulliPolyDefs
variable {K : Type*} [Field K] [TopologicalSpace K] [Algebra ℚ K]
/-- Carlitz's $q$-Bernoulli polynomial $\beta_{n, q}(x)$. -/
noncomputable def qBernoulliPoly (q : K) (n : ℕ) (x : K) : K :=
  ∑ l ∈ Finset.range (n + 1),
    (n.choose l : K) * qPow q x ^ l * qBracket q x ^ (n - l) * qBernoulli q l

/-- Definitional unfolding of `Padic.qBernoulliPoly`. -/
theorem qBernoulliPoly_def (q : K) (n : ℕ) (x : K) : qBernoulliPoly q n x =
    ∑ l ∈ Finset.range (n + 1),
      (n.choose l : K) * qPow q x ^ l * qBracket q x ^ (n - l) * qBernoulli q l := rfl

/-- Degree-zero Carlitz $q$-Bernoulli polynomial $\beta_{0, q}(x) = 1$. -/
@[simp, grind =] theorem qBernoulliPoly_zero_deg (q : K) (x : K) : qBernoulliPoly q 0 x = 1 := by
  simp [qBernoulliPoly_def]

/-- Evaluation at zero $\beta_{n, q}(0) = \beta_{n, q}$. -/
@[simp, grind =] theorem qBernoulliPoly_zero_arg (q : K) (n : ℕ) :
    qBernoulliPoly q n 0 = qBernoulli q n := by
  rw [qBernoulliPoly_def, Finset.sum_eq_single n]; · simp
  · intro l hl _; rw [qBracket_zero_right, zero_pow (Nat.sub_ne_zero_of_lt (by
      have := Finset.mem_range.mp hl; omega)), mul_zero, zero_mul]
  · simp

/-- At $q = 1$, `qBernoulliPoly` agrees with the classical Bernoulli polynomial $B_n(x)$. -/
@[simp, grind =] theorem qBernoulliPoly_one_q (n : ℕ) (x : K) :
    qBernoulliPoly (1 : K) n x = Polynomial.aeval x (Polynomial.bernoulli n) := by
  rw [qBernoulliPoly_def, Polynomial.bernoulli_def, map_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  simp only [qPow_one_left, one_pow, mul_one, qBracket_one_left, qBernoulli_one_left,
    Nat.add_sub_cancel, Polynomial.aeval_monomial, map_mul, map_natCast,
    Nat.sub_sub_self hl_le, Nat.choose_symm hl_le]; ring

/-- Degree-one Carlitz $q$-Bernoulli polynomial $\beta_{1, q}(x) = [x]_q - q^x / (1 + q)$. -/
theorem qBernoulliPoly_one_deg {q : K} (hq : 1 + q ≠ 0) (x : K) :
    qBernoulliPoly q 1 x = qBracket q x - qPow q x / (1 + q) := by
  rw [qBernoulliPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, pow_one,
    qBernoulli_zero, one_mul, Nat.choose_self, Nat.sub_self, qBernoulli_one_right hq]
  rw [div_eq_mul_inv]; ring
end QBernoulliPolyDefs

section QBernoulliPolyAnalytic
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [Algebra ℚ K]
/-- Power-scaling expansion $\beta_{n, q}(x) = \sum_{l=0}^n \binom{n}{l} q^{l x} [x]_q^{n-l}
\beta_{l, q}$ inside `expRadius p`. -/
theorem qBernoulliPoly_eq_sum_qPow_mul {q : K} (hq : ‖1 - q‖ < expRadius p) {x : K}
    (hx : ‖x‖ * ‖1 - q‖ < expRadius p) (n : ℕ) : qBernoulliPoly q n x =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : K) * qPow q ((l : K) * x) * qBracket q x ^ (n - l) * qBernoulli q l := by
  rw [qBernoulliPoly_def]; exact Finset.sum_congr rfl fun l _ ↦ by rw [qPow_natCast_mul hq hx l]
end QBernoulliPolyAnalytic
end Padic

namespace PadicInt
section QBracketShiftDiff
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
private lemma contDiffOne_qBracket_coe {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) :
    ContDiffOne (fun x : ℤ_[p] ↦ Padic.qBracket q (algebraMap ℚ_[p] K (x : ℚ_[p]))) := by
  simpa only [zero_add, one_mul] using Padic.contDiffOne_qBracket_affine (p := p) (z := 0) (c := 1)
    hq (by simp [Padic.expRadius_pos]) (by simp)

private lemma qVolkenbornIntegral_sum_pow {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) (n : ℕ)
    (c : ℕ → K) {B : ℤ_[p] → K} (hB : ContDiffOne B) :
    qVolkenbornIntegral p q (fun y ↦ ∑ l ∈ Finset.range (n + 1), c l * B y ^ l) =
      ∑ l ∈ Finset.range (n + 1), c l * qVolkenbornIntegral p q (fun y ↦ B y ^ l) := by
  have hc1 : ∀ l : ℕ, ContDiffOne (fun y : ℤ_[p] ↦ c l * B y ^ l) :=
    fun l ↦ (ContDiffOne.const (c l)).mul (hB.pow l)
  rw [qVolkenbornIntegral_finset_sum (Finset.range (n + 1)) hq
    (f := fun l y ↦ c l * B y ^ l) (fun l _ ↦ hc1 l)]
  exact Finset.sum_congr rfl fun l _ ↦ by
    have hpl : ContDiffOne (fun y : ℤ_[p] ↦ B y ^ l) := hB.pow l
    exact qVolkenbornIntegral_const_mul hq (c l) hpl

/-- Shift difference `q * I_q([· + 1]_q^n) - I_q([·]_q^n)` for `‖1 - q‖ < expRadius p`. -/
theorem qVolkenbornIntegral_qBracket_add_one_pow_sub {q : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    (n : ℕ) : q * qVolkenbornIntegral p q
        (fun x ↦ Padic.qBracket q (algebraMap ℚ_[p] K ((x + 1 : ℤ_[p]) : ℚ_[p])) ^ n) -
      qVolkenbornIntegral p q
        (fun x ↦ Padic.qBracket q (algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n) =
      if n = 0 then q - 1 else if n = 1 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [pow_zero, ↓reduceIte, qVolkenbornIntegral_const hq (1 : K), mul_one]
  · simp only [hn0, ↓reduceIte]
    let B : ℤ_[p] → K := fun x ↦ Padic.qBracket q (algebraMap ℚ_[p] K (x : ℚ_[p]))
    have hB : ContDiffOne B := contDiffOne_qBracket_coe hq; have hB0 : B 0 = 0 := by simp [B]
    have hdB0 := Padic.padicDeriv_qBracket_zero (p := p) hq; change padicDeriv B 0 = _ at hdB0
    have hdBn : padicDeriv (fun x ↦ B x ^ n) 0 = if n = 1 then padicDeriv B 0 else 0 := by
      rcases eq_or_ne n 1 with rfl | hn1; · simp
      simp only [hn1, ↓reduceIte]; obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
      have hd := ((hB.hasPadicDerivAt 0).mul ((hB.pow (j + 1)).hasPadicDerivAt 0)).padicDeriv
      change padicDeriv (fun x ↦ B x * B x ^ (j + 1)) 0 = _ at hd
      rw [show (fun x : ℤ_[p] ↦ B x ^ (j + 2)) = fun x ↦ B x * B x ^ (j + 1) from
        funext fun x ↦ pow_succ' (B x) (j + 1), hd, Pi.pow_apply, hB0, zero_pow (by omega),
        mul_zero, zero_mul, add_zero]
    rcases eq_or_ne q 1 with rfl | hq1
    · simp only [↓reduceIte] at hdB0; have hsh := (hB.pow n).volkenbornIntegral_shift_sub
      change volkenbornIntegral (fun x ↦ B (x + 1) ^ n) -
        volkenbornIntegral (fun x ↦ B x ^ n) = padicDeriv (fun x ↦ B x ^ n) 0 at hsh
      rw [one_mul, qVolkenbornIntegral_one_left, qVolkenbornIntegral_one_left, hsh, hdBn, hdB0]
    · simp only [hq1, ↓reduceIte] at hdB0
      have hsh := (hB.pow n).qVolkenbornIntegral_shift hq hq1
      change q * qVolkenbornIntegral p q (fun x ↦ B (x + 1) ^ n) -
        qVolkenbornIntegral p q (fun x ↦ B x ^ n) =
        (q - 1) * B 0 ^ n + (q - 1) / Padic.qLog q * padicDeriv (fun x ↦ B x ^ n) 0 at hsh
      rw [hsh, hB0, zero_pow hn0, mul_zero, zero_add, hdBn, hdB0]; split_ifs
      · exact (div_mul_div_cancel₀ (Padic.qLog_ne_zero hq1 hq)).trans
          (div_self (sub_ne_zero.mpr hq1))
      · exact mul_zero _
end QBracketShiftDiff

section QBernoulliIntegral
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [Algebra ℚ K]
/-- Kim's integral formula $\int_{\mathbb{Z}_p} [x]_q^n\,\mathrm{d}\mu_q(x) = \beta_{n, q}$ on
`‖1 - q‖ < expRadius p`. -/
theorem qVolkenbornIntegral_qBracket_pow {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) (n : ℕ) :
    qVolkenbornIntegral p q
        (fun x : ℤ_[p] ↦ Padic.qBracket q (algebraMap ℚ_[p] K (x : ℚ_[p])) ^ n) =
      Padic.qBernoulli q n := by
  rcases eq_or_ne q 1 with rfl | hq1; · simp [volkenbornIntegral_pow]
  refine Padic.qBernoulli_unique (b := fun r ↦ qVolkenbornIntegral p q
      (fun x : ℤ_[p] ↦ Padic.qBracket q (algebraMap ℚ_[p] K (x : ℚ_[p])) ^ r))
    (fun k _ ↦ Padic.pow_ne_one_of_norm_one_sub_lt_expRadius hq hq1 (by omega))
    (by simpa only [pow_zero] using qVolkenbornIntegral_const hq (1 : K)) (fun k hk ↦ ?_) n
  let B : ℤ_[p] → K := fun x ↦ Padic.qBracket q (algebraMap ℚ_[p] K (x : ℚ_[p]))
  have hsum_int : qVolkenbornIntegral p q (fun x ↦ B (x + 1) ^ k) =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : K) * q ^ i * qVolkenbornIntegral p q (fun x ↦ B x ^ i) := by
    rw [show (fun x : ℤ_[p] ↦ B (x + 1) ^ k) =
        fun x ↦ ∑ i ∈ Finset.range (k + 1), ((k.choose i : K) * q ^ i) * B x ^ i by
      ext x; rw [show B (x + 1) = q * B x + 1 by
        dsimp only [B]; rw [PadicInt.coe_add, PadicInt.coe_one, map_add, map_one, add_comm,
          Padic.qBracket_add hq (by simpa only [norm_one, one_mul] using hq)
            (Padic.norm_padicInt_mul_lt hq x),
          Padic.qBracket_one_right hq, Padic.qPow_one_right hq, add_comm], add_pow]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [one_pow, mul_one, mul_pow]; ring,
      qVolkenbornIntegral_sum_pow hq k _ (contDiffOne_qBracket_coe hq)]
  have hsh := qVolkenbornIntegral_qBracket_add_one_pow_sub hq k
  change q * qVolkenbornIntegral p q (fun x ↦ B (x + 1) ^ k) -
    qVolkenbornIntegral p q (fun x ↦ B x ^ k) = _ at hsh
  simp only [show k ≠ 0 by omega, ↓reduceIte] at hsh; rwa [← hsum_int]

/-- Integral formula $\int_{\mathbb{Z}_p} [x + y]_q^n\,\mathrm{d}\mu_q(y) = \beta_{n, q}(x)$. -/
theorem qVolkenbornIntegral_qBracket_add_pow {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) {x : K}
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (n : ℕ) : qVolkenbornIntegral p q
      (fun y : ℤ_[p] ↦ Padic.qBracket q (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n) =
      Padic.qBernoulliPoly q n x := by
  let B : ℤ_[p] → K := fun y ↦ Padic.qBracket q (algebraMap ℚ_[p] K (y : ℚ_[p]))
  rw [show (fun y : ℤ_[p] ↦ Padic.qBracket q (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n) =
      fun y ↦ ∑ l ∈ Finset.range (n + 1),
        ((n.choose l : K) * Padic.qPow q x ^ l * Padic.qBracket q x ^ (n - l)) * B y ^ l by
    ext y; rw [Padic.qBracket_add hq hx (Padic.norm_padicInt_mul_lt hq y),
      add_comm (Padic.qBracket q x), add_pow]
    exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [B]; rw [mul_pow]; ring,
    qVolkenbornIntegral_sum_pow hq n _ (contDiffOne_qBracket_coe hq), Padic.qBernoulliPoly_def]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [qVolkenbornIntegral_qBracket_pow hq l]

/-- Symmetric form $\int_{\mathbb{Z}_p} [y + x]_q^n\,\mathrm{d}\mu_q(y) = \beta_{n, q}(x)$. -/
theorem qVolkenbornIntegral_qBracket_coe_add_pow {q : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    {x : K} (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (n : ℕ) : qVolkenbornIntegral p q
      (fun y : ℤ_[p] ↦ Padic.qBracket q (algebraMap ℚ_[p] K (y : ℚ_[p]) + x) ^ n) =
      Padic.qBernoulliPoly q n x := by
  rw [qVolkenbornIntegral_congr fun y ↦ by rw [add_comm],
    qVolkenbornIntegral_qBracket_add_pow hq hx n]
end QBernoulliIntegral
end PadicInt

namespace Padic
section QBernoulliShiftAndWitness
/-- Shift difference `q * qBernoulliPoly q n 1 - qBernoulli q n = δ_{n, 1}` for `1 ≤ n`. -/
theorem mul_qBernoulliPoly_one_sub_qBernoulli {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [Algebra ℚ K] {q : K}
    (hq : ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) :
    q * qBernoulliPoly q n 1 - qBernoulli q n = if n = 1 then 1 else 0 := by
  rw [← PadicInt.qVolkenbornIntegral_qBracket_coe_add_pow (p := p) hq
    (by simpa only [norm_one, one_mul] using hq) n,
    ← PadicInt.qVolkenbornIntegral_qBracket_pow (p := p) hq n]
  have hsh := PadicInt.qVolkenbornIntegral_qBracket_add_one_pow_sub (p := p) hq n
  simp only [show n ≠ 0 by omega, ↓reduceIte] at hsh
  rwa [← PadicInt.qVolkenbornIntegral_congr fun y ↦ by
    rw [PadicInt.coe_add, PadicInt.coe_one, map_add, map_one]] at hsh

/-- Concrete $3$-adic benchmark witness on $\mathbb{C}_3$ at $q = 4$. -/
theorem qBernoulliPoly_padicComplex_three_four :
    qBernoulliPoly (4 : ℂ_[3]) 1 1 = 1 / 5 ∧ qBernoulli (4 : ℂ_[3]) 1 = -1 / 5 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := (TauCeti.norm_natCast_eq_norm_padic (p := 3) (K := ℂ_[3])
    3).trans (by simpa using Padic.norm_p (p := 3))
  have hq4 : ‖(1 : ℂ_[3]) - 4‖ < expRadius 3 := by
    rw [show (1 : ℂ_[3]) - 4 = -(3 : ℂ_[3]) by norm_num, norm_neg, h3]
    exact inv_lt_expRadius (p := 3) (by decide)
  have h14 : (1 : ℂ_[3]) + 4 ≠ 0 := by norm_num
  refine ⟨?_, by rw [qBernoulli_one_right h14]; norm_num⟩
  rw [qBernoulliPoly_one_deg h14, qBracket_one_right (p := 3) hq4, qPow_one_right (p := 3) hq4]
  norm_num
end QBernoulliShiftAndWitness
end Padic
