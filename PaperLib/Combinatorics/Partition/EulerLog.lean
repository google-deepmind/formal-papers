module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Combinatorics.Partition.Boltzmann
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Euler Partition Generating Function: Logarithmic Series, Circle Decay, and Fourier Inversion

Establishes the elementary analytic foundation for Euler's integer-partition generating function
$P(z) = \sum_{n = 0}^\infty p(n) z^n = \exp(L_1(z))$ on the open unit disc $|z| < 1$, requiring no
modular forms or Dedekind eta function, under standard Lean axioms only.

## Main declarations

- `Nat.Partition.eulerLog`, `Nat.Partition.eulerLog_def`, `Nat.Partition.eulerEval`,
  `Nat.Partition.eulerEval_def`: the logarithmic generating series
  $L_1(z) = \sum_{m \ge 1} \frac{\sigma_1(m)}{m} z^m$ and partition generating series
  $P(z) = \sum_{n \ge 0} p(n) z^n$.
- `Nat.Partition.analyticOnNhd_eulerLog`, `Nat.Partition.im_eulerLog_ofReal`,
  `Nat.Partition.eulerEval_eq_exp`, `Nat.Partition.re_eulerEval_pos`,
  `Nat.Partition.im_eulerEval_ofReal`: analyticity on the open unit disc and the exponential
  identity $P(z) = \exp(L_1(z))$.
- `Nat.Partition.norm_eulerEval_le`: exact closed-form circle decay inequality on
  $\|P(r e^{i\theta})\|$.
- `Nat.Partition.eulerMean`, `Nat.Partition.eulerMean_def`, `Nat.Partition.eulerVar`,
  `Nat.Partition.eulerVar_def`, `Nat.Partition.deriv_eulerLog_circle_zero`,
  `Nat.Partition.iteratedDeriv_two_eulerLog_circle_zero`,
  `Nat.Partition.norm_iteratedDeriv_three_eulerLog_circle_le`,
  `Nat.Partition.norm_eulerLog_circle_sub_quad_le`: tilted cumulant series, uniform
  $O((1 - r)^{-4})$ third-derivative bound, and quadratic Taylor approximation along circles.
- `Nat.Partition.card_partition_mul_pow_eq_integral`: lattice Fourier inversion expressing
  $p(m) r^m$ as a circle integral of $P(r e^{i\theta})$.

## References

* Ljuben Mutafchiev, *Large Parts of Random Plane Partitions: a Poisson Limit Theorem*,
  arXiv:2003.11577 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Nat.Partition

/-! ### Elementary zeta(2), divisor-sum, and geometric-series helpers -/

private lemma sigma1_le_sq (n : ℕ) : ∑ d ∈ n.divisors, d ≤ n ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd ↦
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)⟩
    have hcard : n.divisors.card ≤ n := by
      simpa [Nat.card_Icc] using Finset.card_le_card hsub
    calc ∑ d ∈ n.divisors, d
        ≤ ∑ _d ∈ n.divisors, n := Finset.sum_le_sum fun d hd ↦ (Finset.mem_Icc.mp (hsub hd)).2
      _ = n.divisors.card * n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * n := Nat.mul_le_mul_right _ hcard
      _ = n ^ 2 := by ring

private lemma self_le_sigma1 {n : ℕ} (hn : n ≠ 0) : n ≤ ∑ d ∈ n.divisors, d :=
  Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl n, hn⟩)

private lemma summable_inv_nat_add_one_sq :
    Summable fun m : ℕ ↦ (((m + 1 : ℝ) ^ 2)⁻¹ : ℝ) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
    Nat.succ_injective
  exact h.congr fun m ↦ by simp [one_div]

private lemma tsum_inv_nat_add_one_sq :
    ∑' m : ℕ, (((m + 1 : ℝ) ^ 2)⁻¹ : ℝ) = Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two.tsum_eq
  rw [hasSum_zeta_two.summable.tsum_eq_zero_add] at h
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
    zero_add] at h
  rw [← h]
  refine tsum_congr fun m ↦ ?_
  simp [one_div]

private lemma one_le_radius_of_forall_lt {a : ℝ≥0∞}
    (h : ∀ r : ℝ≥0, (r : ℝ) < 1 → (r : ℝ≥0∞) ≤ a) : (1 : ℝ≥0∞) ≤ a := by
  by_contra hlt
  push Not at hlt
  have hfin : a ≠ ⊤ := hlt.ne_top
  have htr : a.toReal < 1 := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
    simpa using this
  set r : ℝ≥0 := ⟨(a.toReal + 1) / 2, by positivity⟩
  have hr_eq : (r : ℝ) = (a.toReal + 1) / 2 := rfl
  have hr1 : (r : ℝ) < 1 := by linarith
  have har : a < (r : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (by linarith [ENNReal.toReal_nonneg (a := a)])).mpr (by linarith)
  exact har.not_ge (h r hr1)

private lemma hasSum_pow_mul_of_sub {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q < 1) {f : ℕ → ℝ} {T : ℝ}
    (hf0 : f 0 = 0) (hs : Summable fun n ↦ f n * q ^ n)
    (hdiff : HasSum (fun n ↦ (f (n + 1) - f n) * q ^ (n + 1)) T) :
    HasSum (fun n ↦ f n * q ^ n) (T / (1 - q)) := by
  have h1 : HasSum (fun n ↦ f (n + 1) * q ^ (n + 1)) (∑' n, f n * q ^ n) := by
    have := hs.hasSum
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, hf0, zero_mul, sub_zero] at this
    exact this
  have h2 : HasSum (fun n ↦ f n * q ^ (n + 1)) (q * ∑' n, f n * q ^ n) :=
    (hs.hasSum.mul_left q).congr_fun fun n ↦ by rw [pow_succ]; ring
  have hsub : HasSum (fun n ↦ (f (n + 1) - f n) * q ^ (n + 1))
      ((∑' n, f n * q ^ n) - q * ∑' n, f n * q ^ n) :=
    (h1.sub h2).congr_fun fun n ↦ by ring
  have hTeq : (1 - q) * ∑' n, f n * q ^ n = T := by linarith [hsub.unique hdiff]
  rw [show T / (1 - q) = ∑' n, f n * q ^ n by
    rw [← hTeq, mul_div_cancel_left₀ _ (sub_pos.mpr hq1).ne']]
  exact hs.hasSum

private lemma summable_nat_pow_mul_geom (p : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ p * q ^ n :=
  summable_pow_mul_geometric_of_norm_lt_one p (by rwa [Real.norm_of_nonneg hq0])

private lemma hasSum_nat_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * q ^ n) (q / (1 - q) ^ 2) := by
  have h0 := (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
  have hd : HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) - (n : ℝ)) * q ^ (n + 1)) (q * (1 - q)⁻¹) :=
    h0.congr_fun fun n ↦ by push_cast; ring
  have h := hasSum_pow_mul_of_sub hq0 hq1 (f := fun n ↦ (n : ℝ)) (by simp)
    (by simpa [pow_one] using summable_nat_pow_mul_geom 1 hq0 hq1) hd
  simpa [div_eq_mul_inv, sq, mul_assoc] using h

private lemma hasSum_nat_sq_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * q ^ n) (q * (1 + q) / (1 - q) ^ 3) := by
  have h0 := (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
  have h1 := (hasSum_nat_mul_geom hq0 hq1).mul_left (2 * q)
  have hd : HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2) * q ^ (n + 1))
      (2 * q * (q / (1 - q) ^ 2) + q * (1 - q)⁻¹) :=
    (h1.add h0).congr_fun fun n ↦ by push_cast; ring
  have h := hasSum_pow_mul_of_sub hq0 hq1 (f := fun n ↦ (n : ℝ) ^ 2) (by simp)
    (summable_nat_pow_mul_geom 2 hq0 hq1) hd
  convert h using 1; field_simp [(sub_pos.mpr hq1).ne']; ring

private lemma hasSum_nat_cube_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 3 * q ^ n) (q * (1 + 4 * q + q ^ 2) / (1 - q) ^ 4) := by
  have h0 := (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
  have h1 := (hasSum_nat_mul_geom hq0 hq1).mul_left (3 * q)
  have h2 := (hasSum_nat_sq_mul_geom hq0 hq1).mul_left (3 * q)
  have hd : HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 3 - (n : ℝ) ^ 3) * q ^ (n + 1))
      (3 * q * (q * (1 + q) / (1 - q) ^ 3) + 3 * q * (q / (1 - q) ^ 2) + q * (1 - q)⁻¹) :=
    ((h2.add h1).add h0).congr_fun fun n ↦ by push_cast; ring
  have h := hasSum_pow_mul_of_sub hq0 hq1 (f := fun n ↦ (n : ℝ) ^ 3) (by simp)
    (summable_nat_pow_mul_geom 3 hq0 hq1) hd
  convert h using 1; field_simp [(sub_pos.mpr hq1).ne']; ring

private lemma tsum_succ_pow_mul_geom {p : ℕ} (hp : 0 < p) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' j : ℕ, ((j + 1 : ℝ) ^ p) * q ^ (j + 1) = ∑' n : ℕ, (n : ℝ) ^ p * q ^ n := by
  rw [(summable_nat_pow_mul_geom p hq0 hq1).tsum_eq_zero_add]
  simp [zero_pow hp.ne']

private def divisorSigmaEquiv : ℕ × ℕ ≃ Σ m : ℕ, {d : ℕ // d ∈ (m + 1).divisors} where
  toFun kj := ⟨(kj.1 + 1) * (kj.2 + 1) - 1, ⟨kj.2 + 1, by
    rw [Nat.mem_divisors]
    have hpos : 0 < (kj.1 + 1) * (kj.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    rw [Nat.sub_add_cancel hpos]
    exact ⟨dvd_mul_left _ _, hpos.ne'⟩⟩⟩
  invFun md := ((md.1 + 1) / md.2.val - 1, md.2.val - 1)
  left_inv kj := by
    have hpos : 0 < (kj.1 + 1) * (kj.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    simp only [Nat.sub_add_cancel hpos, Nat.mul_div_cancel _ (Nat.succ_pos _),
      Nat.add_sub_cancel]
  right_inv md := by
    obtain ⟨m, ⟨d, hd⟩⟩ := md
    have hd_dvd : d ∣ m + 1 := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hq_pos : 0 < (m + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hd_dvd) hd_pos
    have hmul : ((m + 1) / d) * d = m + 1 := Nat.div_mul_cancel hd_dvd
    have hfst : ((m + 1) / d - 1 + 1) * (d - 1 + 1) - 1 = m := by
      rw [Nat.sub_add_cancel hq_pos, Nat.sub_add_cancel hd_pos, hmul, Nat.add_sub_cancel]
    refine Sigma.ext hfst ?_
    exact (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hfst])).mpr
      (Nat.sub_add_cancel hd_pos)

private lemma tsum_sigma1_mul_pow (p : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' m : ℕ, ((m + 1 : ℝ) ^ p * ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ)) * r ^ (m + 1) =
      ∑' k : ℕ, ((k + 1 : ℝ) ^ p) *
        ∑' j : ℕ, ((j + 1 : ℝ) ^ (p + 1)) * (r ^ (k + 1)) ^ (j + 1) := by
  let F : (Σ m : ℕ, {d : ℕ // d ∈ (m + 1).divisors}) → ℝ :=
    fun md ↦ ((md.1 + 1 : ℝ) ^ p * (md.2.val : ℝ)) * r ^ (md.1 + 1)
  have hsum_m : ∀ m : ℕ,
      (∑' d : {d : ℕ // d ∈ (m + 1).divisors}, F ⟨m, d⟩) =
        ((m + 1 : ℝ) ^ p * ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ)) * r ^ (m + 1) := fun m ↦ by
    rw [tsum_fintype, Finset.sum_coe_sort (m + 1).divisors
      (fun d ↦ ((m + 1 : ℝ) ^ p * (d : ℝ)) * r ^ (m + 1))]
    simp only [Nat.cast_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsumm_outer : Summable fun m : ℕ ↦ ∑' d : {d : ℕ // d ∈ (m + 1).divisors}, F ⟨m, d⟩ := by
    simp_rw [hsum_m]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_nat_pow_mul_geom (p + 2) hr0 hr1).comp_injective Nat.succ_injective)
    have hle : ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) ≤ ((m + 1 : ℝ) ^ 2) := by
      exact_mod_cast sigma1_le_sq (m + 1)
    have h1 : ((m + 1 : ℝ) ^ p * ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ)) * r ^ (m + 1) ≤
        ((m + 1 : ℝ) ^ p * (m + 1 : ℝ) ^ 2) * r ^ (m + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
        (pow_nonneg hr0 _)
    simpa [pow_add] using h1
  have hsumm_sig : Summable F :=
    (summable_sigma_of_nonneg (fun _ ↦ by positivity)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, hsumm_outer⟩
  have hsumm_prod : Summable (F ∘ divisorSigmaEquiv) :=
    divisorSigmaEquiv.summable_iff.mpr hsumm_sig
  have hcomp : ∀ kj : ℕ × ℕ, F (divisorSigmaEquiv kj) =
      ((kj.1 + 1 : ℝ) ^ p) * (((kj.2 + 1 : ℝ) ^ (p + 1)) * (r ^ (kj.1 + 1)) ^ (kj.2 + 1)) := by
    intro ⟨k, j⟩
    dsimp [F, divisorSigmaEquiv]
    have hpos : 0 < (k + 1) * (j + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos j)
    have hcast : (((k + 1) * (j + 1) - 1 : ℕ) : ℝ) + 1 = ((k + 1 : ℝ) * (j + 1 : ℝ)) := by
      exact_mod_cast Nat.sub_add_cancel hpos
    rw [Nat.sub_add_cancel hpos, ← pow_mul, hcast, mul_pow, pow_succ]
    push_cast
    ring
  calc ∑' m : ℕ, ((m + 1 : ℝ) ^ p * ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ)) * r ^ (m + 1)
      = ∑' m : ℕ, ∑' d : {d : ℕ // d ∈ (m + 1).divisors}, F ⟨m, d⟩ :=
        tsum_congr fun m ↦ (hsum_m m).symm
    _ = ∑' md, F md := (hsumm_sig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)).symm
    _ = ∑' kj : ℕ × ℕ, F (divisorSigmaEquiv kj) := (divisorSigmaEquiv.tsum_eq F).symm
    _ = ∑' k : ℕ, ∑' j : ℕ, F (divisorSigmaEquiv (k, j)) :=
        hsumm_prod.tsum_prod' (fun k ↦ hsumm_prod.comp_injective (Prod.mk_right_injective k))
    _ = ∑' k : ℕ, ((k + 1 : ℝ) ^ p) *
          ∑' j : ℕ, ((j + 1 : ℝ) ^ (p + 1)) * (r ^ (k + 1)) ^ (j + 1) := by
        refine tsum_congr fun k ↦ ?_
        have hk : ∀ j : ℕ, F (divisorSigmaEquiv (k, j)) =
            ((k + 1 : ℝ) ^ p) * (((j + 1 : ℝ) ^ (p + 1)) * (r ^ (k + 1)) ^ (j + 1)) :=
          fun j ↦ hcomp (k, j)
        simp_rw [hk, tsum_mul_left]

/-! ### Euler logarithmic and partition generating series on the unit disc -/

/-- The logarithmic generating function of Euler's partition series on the open unit disc:
$L_1(z) = \sum_{m = 0}^\infty \frac{\sigma_1(m + 1)}{m + 1} z^{m + 1}$. -/
noncomputable def eulerLog (z : ℂ) : ℂ :=
  ∑' m : ℕ, (((∑ d ∈ (m + 1).divisors, d : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1)

/-- Definitional series expansion of `Nat.Partition.eulerLog`. -/
theorem eulerLog_def (z : ℂ) :
    eulerLog z =
      ∑' m : ℕ, (((∑ d ∈ (m + 1).divisors, d : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1) := by
  rfl

/-- At `0`, `Nat.Partition.eulerLog` vanishes. -/
@[simp] theorem eulerLog_zero : eulerLog 0 = 0 := by
  simp [eulerLog_def]

/-- Euler's partition generating function $P(z) = \sum_{n = 0}^\infty p(n) z^n$ on the complex
plane (convergent on the open unit disc). -/
noncomputable def eulerEval (z : ℂ) : ℂ :=
  ∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℂ) * z ^ n

/-- Definitional series expansion of `Nat.Partition.eulerEval`. -/
theorem eulerEval_def (z : ℂ) :
    eulerEval z = ∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℂ) * z ^ n := by
  rfl

/-- At `0`, `Nat.Partition.eulerEval` evaluates to `1`. -/
@[simp] theorem eulerEval_zero : eulerEval 0 = 1 := by
  rw [eulerEval_def, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]
  simp

private noncomputable def eulerLogCoeff (n : ℕ) : ℂ :=
  if n = 0 then 0 else (((∑ d ∈ n.divisors, d : ℕ) : ℂ) / (n : ℂ))

private lemma norm_eulerLogCoeff_le (n : ℕ) : ‖eulerLogCoeff n‖ ≤ (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [eulerLogCoeff]
  · simp only [eulerLogCoeff, hn, ↓reduceIte, norm_div, Complex.norm_natCast]
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [div_le_iff₀ hnpos]
    have hle : ((∑ d ∈ n.divisors, d : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (sigma1_le_sq n)
    simpa [sq] using hle

private lemma summable_eulerLogCoeff_norm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ‖eulerLogCoeff n‖ * r ^ n := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_right (norm_eulerLogCoeff_le n) (pow_nonneg hr0 n)) ?_
  simpa [pow_one] using summable_nat_pow_mul_geom 1 hr0 hr1

private lemma hasFPowerSeriesOnBall_eulerLog :
    HasFPowerSeriesOnBall eulerLog (FormalMultilinearSeries.ofScalars ℂ eulerLogCoeff) 0 1 := by
  set p := FormalMultilinearSeries.ofScalars ℂ eulerLogCoeff
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := one_le_radius_of_forall_lt fun r hr1 ↦
    p.le_radius_of_summable (by
      simpa [p, FormalMultilinearSeries.ofScalars_norm] using
        summable_eulerLogCoeff_norm r.coe_nonneg hr1)
  have hball := (p.hasFPowerSeriesOnBall (one_pos.trans_le hrad)).mono one_pos hrad
  refine hball.congr fun z hz ↦ ?_
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff one_pos] at hz
  change FormalMultilinearSeries.ofScalarsSum eulerLogCoeff z = eulerLog z
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  have hs : Summable fun n : ℕ ↦ eulerLogCoeff n * z ^ n := by
    refine Summable.of_norm ?_
    simpa [norm_mul, norm_pow] using summable_eulerLogCoeff_norm (norm_nonneg z) hz
  rw [show (fun n : ℕ ↦ eulerLogCoeff n • z ^ n) = fun n ↦ eulerLogCoeff n * z ^ n from rfl,
    hs.tsum_eq_zero_add]
  simp [eulerLog, eulerLogCoeff]

/-- `Nat.Partition.eulerLog` is complex analytic on the open unit disc `Metric.ball 0 1`. -/
theorem analyticOnNhd_eulerLog : AnalyticOnNhd ℂ eulerLog (Metric.ball (0 : ℂ) 1) := by
  have h := hasFPowerSeriesOnBall_eulerLog.analyticOnNhd
  rwa [← ENNReal.ofReal_one, Metric.eball_ofReal] at h

private lemma summable_eulerLog_term {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun m : ℕ ↦
      (((∑ d ∈ (m + 1).divisors, d : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1) := by
  have hs := (summable_eulerLogCoeff_norm (norm_nonneg z) hz).comp_injective Nat.succ_injective
  refine Summable.of_norm (hs.congr fun m ↦ ?_)
  simp [eulerLogCoeff, norm_pow]

/-- `Nat.Partition.eulerLog` takes real values on the real interval `(-1, 1)`. -/
theorem im_eulerLog_ofReal {x : ℝ} (hx : |x| < 1) : (eulerLog x).im = 0 := by
  have hz : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  rw [eulerLog_def, Complex.im_tsum (summable_eulerLog_term hz)]
  have hzero : ∀ m : ℕ,
      ((((∑ d ∈ (m + 1).divisors, d : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) * (x : ℂ) ^ (m + 1)).im = 0 :=
    fun m ↦ by
      have hcast :
          (((∑ d ∈ (m + 1).divisors, d : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) * (x : ℂ) ^ (m + 1) =
          ((((((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
            x ^ (m + 1)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_im]
  simp_rw [hzero]
  simp

private lemma summable_eulerLog_real_term {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℕ ↦
      (((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * r ^ (m + 1) := by
  have h := (summable_eulerLogCoeff_norm hr0 hr1).comp_injective Nat.succ_injective
  refine h.congr fun m ↦ ?_
  have hnorm : ‖eulerLogCoeff (m + 1)‖ =
      ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    simp only [eulerLogCoeff, Nat.succ_ne_zero, ↓reduceIte, norm_div, Complex.norm_natCast]
  simpa only [Function.comp_apply, Nat.succ_eq_add_one] using congrArg (· * r ^ (m + 1)) hnorm

private lemma re_eulerLog_circle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (eulerLog ((r : ℂ) * Complex.exp (Complex.I * θ))).re =
      ∑' m : ℕ, (((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        r ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hz : ‖z‖ < 1 := by
    simpa [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
      Complex.norm_exp_I_mul_ofReal] using hr1
  rw [eulerLog_def, Complex.re_tsum (summable_eulerLog_term hz)]
  refine tsum_congr fun m ↦ ?_
  have hzpow : z ^ (m + 1) =
      ((r ^ (m + 1) : ℝ) : ℂ) * Complex.exp ((((m + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_natCast_mul]; push_cast; ring_nf
  have hcoef :
      (((∑ d ∈ (m + 1).divisors, d : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) * ((r ^ (m + 1) : ℝ) : ℂ) =
      ((((((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        r ^ (m + 1)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hzpow, ← mul_assoc, hcoef, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma summable_card_partition_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℝ) * r ^ n := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp [zero_pow (Finset.notMem_singleton.mp hn)]
  · set t : ℝ := -Real.log r
    have ht : 0 < t := neg_pos.mpr (Real.log_neg hrpos hr1)
    have hsig := (summable_sigma_of_nonneg (f := fun p : Σ n : ℕ, Nat.Partition n ↦
      Real.exp (-t * p.1))
        (fun _ ↦ (Real.exp_pos _).le)).mp (hasSum_boltzmannWeight_exp ht).summable
    refine hsig.2.congr fun n ↦ ?_
    rw [tsum_fintype]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    rw [show -t * (n : ℝ) = (n : ℝ) * Real.log r by simp [t]; ring, Real.exp_natCast_mul,
      Real.exp_log hrpos]

private lemma hasFPowerSeriesOnBall_eulerEval :
    HasFPowerSeriesOnBall eulerEval
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℂ))
      0 1 := by
  set c : ℕ → ℂ := fun n ↦ (Fintype.card (Nat.Partition n) : ℂ)
  set p := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := one_le_radius_of_forall_lt fun r hr1 ↦
    p.le_radius_of_summable (by
      simpa [p, c, FormalMultilinearSeries.ofScalars_norm] using
        summable_card_partition_mul_pow r.coe_nonneg hr1)
  have hball := (p.hasFPowerSeriesOnBall (one_pos.trans_le hrad)).mono one_pos hrad
  refine hball.congr fun z _ ↦ ?_
  change FormalMultilinearSeries.ofScalarsSum c z = eulerEval z
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  rfl

/-- `Nat.Partition.eulerEval` is complex analytic on the open unit disc `Metric.ball 0 1`. -/
theorem analyticOnNhd_eulerEval : AnalyticOnNhd ℂ eulerEval (Metric.ball (0 : ℂ) 1) := by
  have h := hasFPowerSeriesOnBall_eulerEval.analyticOnNhd
  rwa [← ENNReal.ofReal_one, Metric.eball_ofReal] at h

private lemma boltzmannZ_eq_exp_re_eulerLog {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    boltzmannZ (-Real.log r) = Real.exp (eulerLog r).re := by
  set t : ℝ := -Real.log r
  have hexp_k : ∀ k : ℕ, Real.exp (-t * (k + 1)) = r ^ (k + 1) := fun k ↦ by
    rw [show -t * ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) * Real.log r by simp [t]; ring,
      Real.exp_natCast_mul, Real.exp_log hr0]
  have hlog_sum : Summable fun k : ℕ ↦ Real.log (1 - r ^ (k + 1)) := by
    have hgeom : Summable fun k : ℕ ↦ r ^ (k + 1) :=
      (summable_geometric_of_lt_one hr0.le hr1).comp_injective Nat.succ_injective
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hgeom.neg
  have hprod_pos : 0 < ∏' k : ℕ, (1 - r ^ (k + 1)) := by
    rw [← Real.rexp_tsum_eq_tprod
      (fun k ↦ sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero k))) hlog_sum]
    exact Real.exp_pos _
  have hZ_eq : boltzmannZ t = Real.exp (∑' k : ℕ, -Real.log (1 - r ^ (k + 1))) := by
    rw [boltzmannZ_def]
    simp_rw [hexp_k]
    have hinv : ∏' k : ℕ, (1 - r ^ (k + 1))⁻¹ = (∏' k : ℕ, (1 - r ^ (k + 1)))⁻¹ := by
      have hm : Multipliable (fun k : ℕ ↦ (1 - r ^ (k + 1))) :=
        multipliable_one_sub_of_summable (f := fun k : ℕ ↦ r ^ (k + 1)) <|
          ((summable_geometric_of_lt_one hr0.le hr1).comp_injective Nat.succ_injective).congr
            fun k ↦ (Real.norm_of_nonneg (pow_nonneg hr0.le _)).symm
      exact (hm.hasProd.inv₀ hprod_pos.ne').tprod_eq
    rw [hinv, ← Real.rexp_tsum_eq_tprod
      (fun k ↦ sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero k))) hlog_sum,
      ← Real.exp_neg, ← tsum_neg]
  rw [hZ_eq]
  congr 1
  have hr_re : (eulerLog r).re =
      ∑' m : ℕ, (((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * r ^ (m + 1) := by
    simpa [Real.cos_zero] using re_eulerLog_circle hr0.le hr1 0
  rw [hr_re]
  let F : (Σ m : ℕ, {d : ℕ // d ∈ (m + 1).divisors}) → ℝ :=
    fun md ↦ ((md.2.val : ℝ) / ((md.1 + 1 : ℕ) : ℝ)) * r ^ (md.1 + 1)
  have hsum_m : ∀ m : ℕ,
      (∑' d : {d : ℕ // d ∈ (m + 1).divisors}, F ⟨m, d⟩) =
        (((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * r ^ (m + 1) := fun m ↦ by
    rw [tsum_fintype, Finset.sum_coe_sort (m + 1).divisors
      (fun d ↦ ((d : ℝ) / ((m + 1 : ℕ) : ℝ)) * r ^ (m + 1))]
    simp only [Nat.cast_sum, Finset.sum_div, ← Finset.sum_mul]
  have hsumm_outer : Summable fun m : ℕ ↦ ∑' d : {d : ℕ // d ∈ (m + 1).divisors}, F ⟨m, d⟩ := by
    simp_rw [hsum_m]
    exact summable_eulerLog_real_term hr0.le hr1
  have hsumm_sig : Summable F :=
    (summable_sigma_of_nonneg (fun _ ↦ by positivity)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, hsumm_outer⟩
  let e : ℕ × ℕ ≃ Σ m : ℕ, {d : ℕ // d ∈ (m + 1).divisors} :=
    (Equiv.prodComm ℕ ℕ).trans divisorSigmaEquiv
  have hsumm_prod : Summable (F ∘ e) := e.summable_iff.mpr hsumm_sig
  have hcomp : ∀ kj : ℕ × ℕ, F (e kj) = (r ^ (kj.1 + 1)) ^ (kj.2 + 1) / ((kj.2 + 1 : ℕ) : ℝ) := by
    intro ⟨k, j⟩
    dsimp [F, e, divisorSigmaEquiv]
    have hpos : 0 < (j + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos j) (Nat.succ_pos k)
    rw [Nat.sub_add_cancel hpos, ← pow_mul, mul_comm (k + 1) (j + 1)]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hk1]
  have hlog_k : ∀ k : ℕ, -Real.log (1 - r ^ (k + 1)) =
      ∑' j : ℕ, (r ^ (k + 1)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := fun k ↦ by
    have habs : |r ^ (k + 1)| < 1 := by
      rw [abs_of_nonneg (pow_nonneg hr0.le _)]
      exact pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero k)
    exact (Real.hasSum_pow_div_log_of_abs_lt_one habs).tsum_eq.symm.trans (tsum_congr fun j ↦ by
      push_cast; rfl)
  calc ∑' k : ℕ, -Real.log (1 - r ^ (k + 1))
      = ∑' k : ℕ, ∑' j : ℕ, F (e (k, j)) :=
        tsum_congr fun k ↦ by rw [hlog_k k]; exact tsum_congr fun j ↦ (hcomp (k, j)).symm
    _ = ∑' kj : ℕ × ℕ, F (e kj) :=
        (hsumm_prod.tsum_prod' (fun k ↦ hsumm_prod.comp_injective (Prod.mk_right_injective k))).symm
    _ = ∑' md, F md := e.tsum_eq F
    _ = ∑' m : ℕ, ∑' d : {d : ℕ // d ∈ (m + 1).divisors}, F ⟨m, d⟩ :=
        hsumm_sig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)
    _ = ∑' m : ℕ, (((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * r ^ (m + 1) :=
        tsum_congr hsum_m

private lemma eulerEval_ofReal_eq_boltzmannZ {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    eulerEval r = (boltzmannZ (-Real.log r) : ℂ) := by
  set t : ℝ := -Real.log r
  have ht : 0 < t := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hr_exp : ∀ n : ℕ, Real.exp (-t * n) = r ^ n := fun n ↦ by
    rw [show -t * (n : ℝ) = (n : ℝ) * Real.log r by simp [t]; ring, Real.exp_natCast_mul,
      Real.exp_log hr0]
  rw [eulerEval_def, ← tsum_card_partition_mul_exp ht]
  simp_rw [hr_exp]
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ by push_cast; rfl

/-- On the open unit disc `‖z‖ < 1`, Euler's partition generating function satisfies
$P(z) = \exp(L_1(z))$. -/
theorem eulerEval_eq_exp {z : ℂ} (hz : ‖z‖ < 1) : eulerEval z = Complex.exp (eulerLog z) := by
  have hball : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hz
  have hExpAn : AnalyticOnNhd ℂ (fun w : ℂ ↦ Complex.exp (eulerLog w)) (Metric.ball (0 : ℂ) 1) :=
    fun w hw ↦ (analyticOnNhd_eulerLog w hw).cexp
  have hreal : ∀ r : ℝ, 0 < r → r < 1 → eulerEval (r : ℂ) = Complex.exp (eulerLog (r : ℂ)) := by
    intro r hr0 hr1
    rw [eulerEval_ofReal_eq_boltzmannZ hr0 hr1, boltzmannZ_eq_exp_re_eulerLog hr0 hr1,
      Complex.ofReal_exp]
    congr 1
    exact Complex.ext rfl (by simp [im_eulerLog_ofReal (by rwa [abs_of_pos hr0])])
  have hfreq : ∃ᶠ w in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), eulerEval w = Complex.exp (eulerLog w) := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [Metric.mem_nhdsWithin_iff] at hU
    rcases hU with ⟨δ, hδ, hsub⟩
    set r : ℝ := 1 / 2 + min (δ / 2) (1 / 4)
    have hr_def : r = 1 / 2 + min (δ / 2) (1 / 4) := rfl
    have hr_gt : (1 / 2 : ℝ) < r := by
      have : 0 < min (δ / 2) (1 / 4) := lt_min (by positivity) (by norm_num)
      linarith
    have hr0 : 0 < r := by linarith
    have hr1 : r < 1 := by linarith [min_le_right (δ / 2) (1 / 4)]
    have hmem : (r : ℂ) ∈ U := hsub ⟨by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      have : min (δ / 2) (1 / 4) ≤ δ / 2 := min_le_left _ _
      linarith,
      fun heq ↦ hr_gt.ne' (Complex.ofReal_injective heq)⟩
    exact ⟨(r : ℂ), hmem, hreal r hr0 hr1⟩
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  exact analyticOnNhd_eulerEval.eqOn_of_preconnected_of_frequently_eq hExpAn
    (convex_ball (0 : ℂ) 1).isPreconnected hhalf hfreq hball

/-- On `(0, 1)`, `eulerEval r` has imaginary part zero. -/
theorem im_eulerEval_ofReal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : (eulerEval r).im = 0 := by
  rw [eulerEval_ofReal_eq_boltzmannZ hr0 hr1, Complex.ofReal_im]

/-- On `(0, 1)`, `(eulerEval r).re = Real.exp (eulerLog r).re`. -/
theorem re_eulerEval_ofReal_eq_exp {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (eulerEval r).re = Real.exp (eulerLog r).re := by
  rw [eulerEval_ofReal_eq_boltzmannZ hr0 hr1, Complex.ofReal_re,
    boltzmannZ_eq_exp_re_eulerLog hr0 hr1]

/-- On `(0, 1)`, `(eulerEval r).re` is strictly positive. -/
theorem re_eulerEval_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < (eulerEval r).re := by
  rw [re_eulerEval_ofReal_eq_exp hr0 hr1]
  exact Real.exp_pos _

/-! ### Exact closed-form circle decay bound -/

private lemma norm_one_sub_mul_cexp_sq (r θ : ℝ) :
    ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)).re = 1 - r * Real.cos θ := by
    rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re]
  have him : ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)).im = -(r * Real.sin θ) := by
    rw [Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_im, zero_sub]
  rw [hre, him]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  linear_combination r ^ 2 * hsc - 2 * r * hhalf

/-- **Exact closed-form circle decay bound for Euler's partition generating function**: for
$0 < r < 1$ and $\theta \in \mathbb{R}$,
$\|P(r e^{i\theta})\| \le \mathrm{Re}(P(r)) \exp\!\left(-\frac{2 r (1 + r) \sin^2(\theta/2)}
{(1 - r)((1 - r)^2 + 4 r \sin^2(\theta/2))}\right)$. -/
theorem norm_eulerEval_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    ‖eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
      (eulerEval r).re *
        Real.exp (-(2 * r * (1 + r) * Real.sin (θ / 2) ^ 2) /
          ((1 - r) * ((1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2))) := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hznorm : ‖z‖ = r := by
    simp [z, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_exp_I_mul_ofReal]
  have hz : ‖z‖ < 1 := by rwa [hznorm]
  rw [eulerEval_eq_exp hz, Complex.norm_exp, re_eulerEval_ofReal_eq_exp hr0 hr1, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hr_re : (eulerLog r).re =
      ∑' m : ℕ, (((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * r ^ (m + 1) := by
    simpa [Real.cos_zero] using re_eulerLog_circle hr0.le hr1 0
  have hz_re := re_eulerLog_circle hr0.le hr1 θ
  have hs_r := summable_eulerLog_real_term hr0.le hr1
  have hs_z : Summable fun m : ℕ ↦
      (((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        r ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) :=
    Summable.of_norm_bounded hs_r fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hs_g_r : Summable fun m : ℕ ↦ r ^ (m + 1) :=
    (summable_geometric_of_lt_one hr0.le hr1).comp_injective Nat.succ_injective
  have hs_g_z : Summable fun m : ℕ ↦ r ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) :=
    Summable.of_norm_bounded hs_g_r fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0.le _)]
      exact mul_le_of_le_one_right (pow_nonneg hr0.le _) (Real.abs_cos_le_one _)
  have hsub_ge :
      ∑' m : ℕ, r ^ (m + 1) * (1 - Real.cos (((m + 1 : ℕ) : ℝ) * θ)) ≤
        (eulerLog r).re - (eulerLog z).re := by
    rw [hr_re, hz_re, ← hs_r.tsum_sub hs_z]
    refine (hs_g_r.sub hs_g_z |>.congr fun m ↦ by ring).tsum_le_tsum (fun m ↦ ?_) (hs_r.sub hs_z)
    have hcos : 0 ≤ 1 - Real.cos (((m + 1 : ℕ) : ℝ) * θ) := sub_nonneg.mpr (Real.cos_le_one _)
    have hsig : (1 : ℝ) ≤ ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr (Nat.succ_pos m))]
      exact_mod_cast self_le_sigma1 (Nat.succ_ne_zero m)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsig (pow_nonneg hr0.le (m + 1))) hcos
    linarith
  have hsum_r : ∑' m : ℕ, r ^ (m + 1) = r / (1 - r) := by
    rw [show (fun m : ℕ ↦ r ^ (m + 1)) = fun m ↦ r * r ^ m from funext fun m ↦ by ring,
      tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1, div_eq_mul_inv]
  have hsum_z : ∑' m : ℕ, r ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) = (z / (1 - z)).re := by
    have hgC : HasSum (fun m : ℕ ↦ z ^ (m + 1)) (z / (1 - z)) := by
      rw [div_eq_mul_inv]
      exact ((hasSum_geometric_of_norm_lt_one hz).mul_left z).congr_fun fun m ↦ by ring
    have hre := congrArg Complex.re hgC.tsum_eq
    rw [Complex.re_tsum hgC.summable] at hre
    rw [← hre]
    refine tsum_congr fun m ↦ ?_
    have hzpow : z ^ (m + 1) =
        ((r ^ (m + 1) : ℝ) : ℂ) * Complex.exp ((((m + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) := by
      rw [mul_pow, ← Complex.exp_natCast_mul]; push_cast; ring_nf
    rw [hzpow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hre_z : (z / (1 - z)).re =
      (r * Real.cos θ - r ^ 2) / ((1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2) := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, norm_one_sub_mul_cexp_sq r θ, ← add_div]
    have hzre : z.re = r * Real.cos θ := by
      simp [z, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have hzim : z.im = r * Real.sin θ := by
      simp [z, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    have h1zre : (1 - z).re = 1 - r * Real.cos θ := by simp [hzre]
    have h1zim : (1 - z).im = -(r * Real.sin θ) := by simp [hzim]
    rw [hzre, hzim, h1zre, h1zim]
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    congr 1
    linear_combination -r ^ 2 * hsc
  have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hdiff :
      ∑' m : ℕ, r ^ (m + 1) * (1 - Real.cos (((m + 1 : ℕ) : ℝ) * θ)) =
        (2 * r * (1 + r) * Real.sin (θ / 2) ^ 2) /
          ((1 - r) * ((1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2)) := by
    rw [show (fun m : ℕ ↦ r ^ (m + 1) * (1 - Real.cos (((m + 1 : ℕ) : ℝ) * θ))) =
        fun m ↦ r ^ (m + 1) - r ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) from
        funext fun m ↦ by ring,
      hs_g_r.tsum_sub hs_g_z, hsum_r, hsum_z, hre_z, hhalf]
    have hd1 : (0 : ℝ) < 1 - r := sub_pos.mpr hr1
    have hd2 : (0 : ℝ) < (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by positivity
    field_simp [hd1.ne', hd2.ne']
    ring
  rw [neg_div]
  linarith

/-! ### Tilted cumulant series and circle derivatives of `eulerLog` -/

/-- The tilted mean $a(r) = \sum_{k \ge 1} \frac{r^k}{(1 - r^k)^2}$ of Euler's partition
generating function. -/
noncomputable def eulerMean (r : ℝ) : ℝ :=
  ∑' k : ℕ, r ^ (k + 1) / (1 - r ^ (k + 1)) ^ 2

/-- Definitional series expansion of `Nat.Partition.eulerMean`. -/
theorem eulerMean_def (r : ℝ) :
    eulerMean r = ∑' k : ℕ, r ^ (k + 1) / (1 - r ^ (k + 1)) ^ 2 := by
  rfl

/-- At `0`, `Nat.Partition.eulerMean` vanishes. -/
@[simp] theorem eulerMean_zero : eulerMean 0 = 0 := by
  simp [eulerMean_def]

/-- The tilted variance $b(r) = \sum_{k \ge 1} k \frac{r^k (1 + r^k)}{(1 - r^k)^3}$ of Euler's
partition generating function. -/
noncomputable def eulerVar (r : ℝ) : ℝ :=
  ∑' k : ℕ, (k + 1 : ℝ) * (r ^ (k + 1) * (1 + r ^ (k + 1)) / (1 - r ^ (k + 1)) ^ 3)

/-- Definitional series expansion of `Nat.Partition.eulerVar`. -/
theorem eulerVar_def (r : ℝ) :
    eulerVar r =
      ∑' k : ℕ, (k + 1 : ℝ) * (r ^ (k + 1) * (1 + r ^ (k + 1)) / (1 - r ^ (k + 1)) ^ 3) := by
  rfl

/-- At `0`, `Nat.Partition.eulerVar` vanishes. -/
@[simp] theorem eulerVar_zero : eulerVar 0 = 0 := by
  simp [eulerVar_def]

private lemma summable_descFactorial_eulerLogCoeff (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ (k.descFactorial n : ℝ) * ‖eulerLogCoeff k‖ * r ^ (k - n) := by
  have hshift : Summable fun m : ℕ ↦ ((m + n : ℝ) ^ (n + 1)) * r ^ m := by
    have h := (summable_nat_pow_mul_geom (n + 1) hr0 hr1).comp_injective (add_left_injective n)
    have hpow : Summable fun m : ℕ ↦ ((m + n : ℝ) ^ (n + 1) * r ^ (m + n)) :=
      h.congr fun m ↦ by simp only [Function.comp_apply, Nat.cast_add]
    by_cases hr : r = 0
    · subst hr
      refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
      simp [zero_pow (Finset.notMem_singleton.mp hm)]
    · refine (hpow.mul_right (r ^ n)⁻¹).congr fun m ↦ ?_
      rw [pow_add r m n, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hr), mul_one]
  rw [← summable_nat_add_iff n]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hshift
  rw [Nat.add_sub_cancel]
  have h1 : ((m + n).descFactorial n : ℝ) ≤ (m + n : ℝ) ^ n := by
    exact_mod_cast Nat.descFactorial_le_pow (m + n) n
  have h2 : ‖eulerLogCoeff (m + n)‖ ≤ (m + n : ℝ) := by
    simpa [Nat.cast_add] using norm_eulerLogCoeff_le (m + n)
  calc ((m + n).descFactorial n : ℝ) * ‖eulerLogCoeff (m + n)‖ * r ^ m
      ≤ ((m + n : ℝ) ^ n * (m + n : ℝ)) * r ^ m :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
          (pow_nonneg hr0 m)
    _ = (m + n : ℝ) ^ (n + 1) * r ^ m := by rw [pow_succ]

private lemma deriv_eulerLog_eq {z : ℂ} (hz : ‖z‖ < 1) :
    deriv eulerLog z = ∑' m : ℕ, ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℂ) * z ^ m := by
  have hzball : ‖z‖ₑ < 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hz
  have h1 := hasFPowerSeriesOnBall_eulerLog.iteratedDeriv_eq_tsum_descFactorial_mul_pow
    (y := z) hzball 1
  rw [iteratedDeriv_one] at h1
  have hs : Summable fun k : ℕ ↦ (k.descFactorial 1 : ℂ) * eulerLogCoeff k * z ^ (k - 1) := by
    refine Summable.of_norm ?_
    simpa only [norm_mul, Complex.norm_natCast, norm_pow] using
      summable_descFactorial_eulerLogCoeff 1 (norm_nonneg z) hz
  rw [← hs.sum_add_tsum_nat_add 1] at h1
  rw [h1, Finset.sum_range_one]
  simp only [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 0 < 1), Nat.cast_zero, zero_mul,
    zero_add, Nat.descFactorial_one, Nat.add_sub_cancel]
  refine tsum_congr fun m ↦ ?_
  simp only [eulerLogCoeff, Nat.succ_ne_zero, ↓reduceIte]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]

private lemma deriv_deriv_eulerLog_eq {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (deriv eulerLog) z =
      ∑' m : ℕ, (((m + 1 : ℕ) : ℂ) * ((∑ d ∈ (m + 2).divisors, d : ℕ) : ℂ)) * z ^ m := by
  have hzball : ‖z‖ₑ < 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hz
  have h2 := hasFPowerSeriesOnBall_eulerLog.iteratedDeriv_eq_tsum_descFactorial_mul_pow
    (y := z) hzball 2
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hs : Summable fun k : ℕ ↦ (k.descFactorial 2 : ℂ) * eulerLogCoeff k * z ^ (k - 2) := by
    refine Summable.of_norm ?_
    simpa only [norm_mul, Complex.norm_natCast, norm_pow] using
      summable_descFactorial_eulerLogCoeff 2 (norm_nonneg z) hz
  rw [← hs.sum_add_tsum_nat_add 2] at h2
  rw [h2, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 0 < 2),
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 1 < 2), Nat.cast_zero, zero_mul, zero_add]
  refine tsum_congr fun m ↦ ?_
  simp only [Nat.add_sub_cancel, eulerLogCoeff, Nat.succ_ne_zero, ↓reduceIte]
  rw [show (m + 2).descFactorial 2 = (m + 2) * (m + 1) by simp [Nat.descFactorial_succ, mul_comm]]
  have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
  push_cast at hm2 ⊢
  field_simp [hm2]

private lemma iteratedDeriv_three_eulerLog_eq {z : ℂ} (hz : ‖z‖ < 1) :
    iteratedDeriv 3 eulerLog z =
      ∑' m : ℕ, (((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) *
        ((∑ d ∈ (m + 3).divisors, d : ℕ) : ℂ)) * z ^ m := by
  have hzball : ‖z‖ₑ < 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hz
  have h3 := hasFPowerSeriesOnBall_eulerLog.iteratedDeriv_eq_tsum_descFactorial_mul_pow
    (y := z) hzball 3
  have hs : Summable fun k : ℕ ↦ (k.descFactorial 3 : ℂ) * eulerLogCoeff k * z ^ (k - 3) := by
    refine Summable.of_norm ?_
    simpa only [norm_mul, Complex.norm_natCast, norm_pow] using
      summable_descFactorial_eulerLogCoeff 3 (norm_nonneg z) hz
  rw [← hs.sum_add_tsum_nat_add 3] at h3
  rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 0 < 3),
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 1 < 3),
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 2 < 3), Nat.cast_zero, zero_mul, zero_add]
  refine tsum_congr fun m ↦ ?_
  simp only [Nat.add_sub_cancel, eulerLogCoeff, Nat.succ_ne_zero, ↓reduceIte]
  have hdesc : (m + 3).descFactorial 3 = (m + 3) * (m + 2) * (m + 1) := by
    simp [Nat.descFactorial_succ]; ring
  rw [hdesc]
  have hm3 : ((m + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 2))
  push_cast at hm3 ⊢
  field_simp [hm3]

private lemma eulerMean_eq_real_mul_deriv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (r : ℂ) * deriv eulerLog r = (eulerMean r : ℂ) := by
  have hrC : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hr1
  rw [deriv_eulerLog_eq hrC, ← tsum_mul_left]
  have heq : (∑' m : ℕ, (r : ℂ) * (((∑ d ∈ (m + 1).divisors, d : ℕ) : ℂ) * (r : ℂ) ^ m)) =
      ((∑' m : ℕ, ((m + 1 : ℝ) ^ 0 * ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ)) * r ^ (m + 1) : ℝ) :
        ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun m ↦ ?_
    push_cast; rw [pow_zero, one_mul, pow_succ]; ring
  rw [heq, tsum_sigma1_mul_pow 0 hr0 hr1, eulerMean_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hq0 : 0 ≤ r ^ (k + 1) := pow_nonneg hr0 _
  have hq1 : r ^ (k + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero k)
  rw [pow_zero, one_mul, zero_add, tsum_succ_pow_mul_geom one_pos hq0 hq1]
  simpa [pow_one] using (hasSum_nat_mul_geom hq0 hq1).tsum_eq

private lemma eulerVar_eq_real_derivs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (r : ℂ) * deriv eulerLog r + (r : ℂ) ^ 2 * deriv (deriv eulerLog) r = (eulerVar r : ℂ) := by
  have hrC : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hr1
  rw [deriv_eulerLog_eq hrC, deriv_deriv_eulerLog_eq hrC, ← tsum_mul_left, ← tsum_mul_left]
  have hs1 : Summable fun m : ℕ ↦ ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) * r ^ (m + 1) := by
    refine ((summable_nat_pow_mul_geom 2 hr0 hr1).comp_injective Nat.succ_injective).of_nonneg_of_le
      (fun _ ↦ by positivity) (fun m ↦ mul_le_mul_of_nonneg_right
        (by exact_mod_cast sigma1_le_sq (m + 1)) (pow_nonneg hr0 _))
  have hs2 : Summable fun m : ℕ ↦ (m : ℝ) * ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) * r ^ (m +
    1) := by
    refine ((summable_nat_pow_mul_geom 3 hr0 hr1).comp_injective Nat.succ_injective).of_nonneg_of_le
      (fun _ ↦ by positivity) (fun m ↦ ?_)
    have hsig : ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) ≤ (m + 1 : ℝ) ^ 2 := by
      exact_mod_cast sigma1_le_sq (m + 1)
    have hmul := mul_le_mul (by linarith : (m : ℝ) ≤
      (m + 1 : ℝ)) hsig (by positivity) (by positivity)
    have hcube : (m + 1 : ℝ) * (m + 1 : ℝ) ^ 2 = (m + 1 : ℝ) ^ 3 := by ring
    rw [hcube] at hmul
    simpa only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
      using mul_le_mul_of_nonneg_right hmul (pow_nonneg hr0 (m + 1))
  have h1 : (∑' m : ℕ, (r : ℂ) * (((∑ d ∈ (m + 1).divisors, d : ℕ) : ℂ) * (r : ℂ) ^ m)) =
      ((∑' m : ℕ, ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) * r ^ (m + 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun m ↦ ?_
    push_cast; rw [pow_succ]; ring
  have h2 : (∑' m : ℕ, (r : ℂ) ^ 2 *
      ((((m + 1 : ℕ) : ℂ) * ((∑ d ∈ (m + 2).divisors, d : ℕ) : ℂ)) * (r : ℂ) ^ m)) =
      ((∑' m : ℕ, (m : ℝ) * ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) * r ^ (m + 1) : ℝ) : ℂ) := by
    rw [hs2.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_mul, zero_add, Complex.ofReal_tsum]
    refine tsum_congr fun m ↦ ?_
    push_cast; rw [pow_succ, pow_succ]; ring
  rw [h1, h2, ← Complex.ofReal_add, ← hs1.tsum_add hs2]
  have hcomb : (∑' m : ℕ, (((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) * r ^ (m + 1) +
      (m : ℝ) * ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) * r ^ (m + 1))) =
      ∑' m : ℕ, ((m + 1 : ℝ) ^ 1 * ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ)) * r ^ (m + 1) :=
    tsum_congr fun m ↦ by ring
  rw [hcomb, tsum_sigma1_mul_pow 1 hr0 hr1, eulerVar_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hq0 : 0 ≤ r ^ (k + 1) := pow_nonneg hr0 _
  have hq1 : r ^ (k + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero k)
  rw [pow_one, tsum_succ_pow_mul_geom (by norm_num) hq0 hq1,
    (hasSum_nat_sq_mul_geom hq0 hq1).tsum_eq]

private lemma hasDerivAt_eulerLog_circle {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let z : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp (Complex.I * t)
    let ψ : ℝ → ℂ := fun t ↦ eulerLog (z t)
    (∀ t, HasDerivAt ψ (Complex.I * z t * deriv eulerLog (z t)) t) ∧
    (∀ t, HasDerivAt (deriv ψ)
      (-(z t * deriv eulerLog (z t)) - z t ^ 2 * deriv (deriv eulerLog) (z t)) t) ∧
    (∀ t, HasDerivAt (iteratedDeriv 2 ψ) (-Complex.I * (z t * deriv eulerLog (z t) +
      3 * z t ^ 2 * deriv (deriv eulerLog) (z t) +
      z t ^ 3 * iteratedDeriv 3 eulerLog (z t))) t) := by
  intro z ψ
  have hzC : ∀ w : ℂ, HasDerivAt (fun s : ℂ ↦ (r : ℂ) * Complex.exp (Complex.I * s))
      (Complex.I * ((r : ℂ) * Complex.exp (Complex.I * w))) w := fun w ↦ by
    simpa only [Function.comp_def, mul_one, mul_comm, mul_left_comm, mul_assoc] using
      ((Complex.hasDerivAt_exp (Complex.I * w)).comp w
        ((hasDerivAt_id' w).const_mul Complex.I)).const_mul (r : ℂ)
  have hmem : ∀ t : ℝ, z t ∈ Metric.ball (0 : ℂ) 1 := fun t ↦ by
    simpa [z, Metric.mem_ball, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_I_mul_ofReal] using hr1
  have hcomp : ∀ {g : ℂ → ℂ}, AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) →
      ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ g (z s)) (Complex.I * z t * deriv g (z t)) t :=
    fun {g} hg t ↦ (by simpa only [Function.comp_def, mul_comm] using
      (hg _ (hmem t)).differentiableAt.hasDerivAt.comp (t : ℂ) (hzC t) :
      HasDerivAt (fun w : ℂ ↦ g ((r : ℂ) * Complex.exp (Complex.I * w))) _ (t : ℂ)).comp_ofReal
  have hd1 : ∀ t, HasDerivAt ψ (Complex.I * z t * deriv eulerLog (z t)) t :=
    hcomp analyticOnNhd_eulerLog
  have hd2 : ∀ t, HasDerivAt (deriv ψ)
      (-(z t * deriv eulerLog (z t)) - z t ^ 2 * deriv (deriv eulerLog) (z t)) t := fun t ↦ by
    rw [show deriv ψ = fun s ↦ Complex.I * z s * deriv eulerLog (z s) from
      funext fun s ↦ (hd1 s).deriv]
    convert (((hzC t).comp_ofReal.const_mul Complex.I).mul
      (hcomp analyticOnNhd_eulerLog.deriv t)) using 1
    linear_combination
      -(z t * deriv eulerLog (z t) + z t ^ 2 * deriv (deriv eulerLog) (z t)) * Complex.I_sq
  have hd3 : ∀ t, HasDerivAt (iteratedDeriv 2 ψ) (-Complex.I * (z t * deriv eulerLog (z t) +
      3 * z t ^ 2 * deriv (deriv eulerLog) (z t) +
      z t ^ 3 * iteratedDeriv 3 eulerLog (z t))) t := fun t ↦ by
    rw [show iteratedDeriv 2 ψ = fun s ↦
      -(z s * deriv eulerLog (z s)) - z s ^ 2 * deriv (deriv eulerLog) (z s) from
      funext fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hd2 s).deriv]
    convert (((hzC t).comp_ofReal.mul (hcomp analyticOnNhd_eulerLog.deriv t)).neg.sub
      (((hzC t).comp_ofReal.pow 2).mul (hcomp analyticOnNhd_eulerLog.deriv.deriv t))) using 1
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Pi.pow_apply, Nat.cast_ofNat]; ring
  exact ⟨hd1, hd2, hd3⟩

/-- First angular derivative of `eulerLog (r e^{it})` at `t = 0` equals `i * eulerMean r`. -/
theorem deriv_eulerLog_circle_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    deriv (fun t : ℝ ↦ eulerLog ((r : ℂ) * Complex.exp (Complex.I * t))) 0 =
      Complex.I * (eulerMean r : ℂ) := by
  rw [((hasDerivAt_eulerLog_circle hr0 hr1).1 0).deriv]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_assoc,
    eulerMean_eq_real_mul_deriv hr0.le hr1]

/-- Second angular derivative of `eulerLog (r e^{it})` at `t = 0` equals `-eulerVar r`. -/
theorem iteratedDeriv_two_eulerLog_circle_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    iteratedDeriv 2 (fun t : ℝ ↦ eulerLog ((r : ℂ) * Complex.exp (Complex.I * t))) 0 =
      -(eulerVar r : ℂ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, ((hasDerivAt_eulerLog_circle hr0 hr1).2.1 0).deriv]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  linear_combination -(eulerVar_eq_real_derivs hr0.le hr1)

private lemma exp_neg_div_one_sub_pow_le {u : ℝ} (hu : 0 < u) {m : ℕ} (hm : 0 < m) :
    Real.exp (-u) / (1 - Real.exp (-u)) ^ m ≤ (m : ℝ) ^ m / u ^ m := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
  have h2 : u / (m : ℝ) ≤ Real.exp (u / (m : ℝ)) * (1 - Real.exp (-u)) := by
    have ha : u / (m : ℝ) + 1 ≤ Real.exp (u / (m : ℝ)) := Real.add_one_le_exp (u / (m : ℝ))
    have hb : Real.exp (u / (m : ℝ) + (-u)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [_root_.div_le_self hu.le hm1]
    rw [mul_sub, mul_one, ← Real.exp_add]
    linarith
  have hpow : (u / (m : ℝ)) ^ m ≤ (Real.exp (u / (m : ℝ)) * (1 - Real.exp (-u))) ^ m :=
    pow_le_pow_left₀ (by positivity) h2 m
  rw [div_pow, mul_pow, ← Real.exp_natCast_mul, mul_div_cancel₀ _ hmR.ne',
    div_le_iff₀ (pow_pos hmR m)] at hpow
  rw [div_le_div_iff₀ (pow_pos h1 m) (pow_pos hu m)]
  calc Real.exp (-u) * u ^ m
      ≤ Real.exp (-u) * (Real.exp u * (1 - Real.exp (-u)) ^ m * (m : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-u)).le
    _ = (m : ℝ) ^ m * (1 - Real.exp (-u)) ^ m := by
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        ring

private lemma tsum_sigma1_mul_pow_le {p : ℕ} (hp : p ≤ 2) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑' m : ℕ, ((m + 1 : ℝ) ^ p * ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ)) * r ^ (m + 1) ≤
      256 * Real.pi ^ 2 / (1 - r) ^ (p + 2) := by
  set d : ℝ := -Real.log r
  have hd0 : 0 < d := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hdr : r = Real.exp (-d) := by simp [d, Real.exp_log hr0]
  have h1r_le : 1 - r ≤ d := by
    have := Real.add_one_le_exp (-d); rw [← hdr] at this; linarith
  have hterm : ∀ k : ℕ,
      ((k + 1 : ℝ) ^ p) *
        ∑' j : ℕ, ((j + 1 : ℝ) ^ (p + 1)) * (r ^ (k + 1)) ^ (j + 1) ≤
        (1536 / d ^ (p + 2)) * ((k + 1 : ℝ) ^ 2)⁻¹ := by
    intro k
    have hq0 : 0 ≤ r ^ (k + 1) := pow_nonneg hr0.le _
    have hq1 : r ^ (k + 1) < 1 := pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero k)
    set u : ℝ := (k + 1 : ℝ) * d
    have hu0 : 0 < u := by positivity
    have hq_eq : r ^ (k + 1) = Real.exp (-u) := by
      rw [hdr, ← Real.exp_natCast_mul]; congr 1; simp only [u]; push_cast; ring
    rw [tsum_succ_pow_mul_geom (by omega) hq0 hq1]
    have hinner : ∑' n : ℕ, (n : ℝ) ^ (p + 1) * (r ^ (k + 1)) ^ n ≤ 1536 / u ^ (p + 2) := by
      interval_cases p
      · simp only [zero_add, pow_one]
        rw [(hasSum_nat_mul_geom hq0 hq1).tsum_eq, hq_eq]
        have hbase := exp_neg_div_one_sub_pow_le hu0 (m := 2) (by norm_num)
        exact hbase.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
      · rw [(hasSum_nat_sq_mul_geom hq0 hq1).tsum_eq, hq_eq]
        have hbase := exp_neg_div_one_sub_pow_le hu0 (m := 3) (by norm_num)
        have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        calc Real.exp (-u) * (1 + Real.exp (-u)) / (1 - Real.exp (-u)) ^ 3
            = (1 + Real.exp (-u)) * (Real.exp (-u) / (1 - Real.exp (-u)) ^ 3) := by ring
          _ ≤ 2 * ((3 : ℝ) ^ 3 / u ^ 3) :=
              mul_le_mul (by linarith) hbase (by positivity) (by norm_num)
          _ ≤ 1536 / u ^ 3 := by
              rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      · rw [(hasSum_nat_cube_mul_geom hq0 hq1).tsum_eq, hq_eq]
        have hbase := exp_neg_div_one_sub_pow_le hu0 (m := 4) (by norm_num)
        have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hsq : Real.exp (-u) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-u)]
        calc Real.exp (-u) * (1 + 4 * Real.exp (-u) + Real.exp (-u) ^ 2) /
              (1 - Real.exp (-u)) ^ 4
            = (1 + 4 * Real.exp (-u) + Real.exp (-u) ^ 2) *
                (Real.exp (-u) / (1 - Real.exp (-u)) ^ 4) := by ring
          _ ≤ 6 * ((4 : ℝ) ^ 4 / u ^ 4) :=
              mul_le_mul (by linarith) hbase (by positivity) (by norm_num)
          _ = 1536 / u ^ 4 := by ring
    calc ((k + 1 : ℝ) ^ p) * ∑' n : ℕ, (n : ℝ) ^ (p + 1) * (r ^ (k + 1)) ^ n
        ≤ ((k + 1 : ℝ) ^ p) * (1536 / u ^ (p + 2)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (1536 / d ^ (p + 2)) * ((k + 1 : ℝ) ^ 2)⁻¹ := by
          simp only [u, mul_pow, pow_add]
          have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hk1, hd0.ne']
  have hs_rhs : Summable fun k : ℕ ↦ (1536 / d ^ (p + 2)) * ((k + 1 : ℝ) ^ 2)⁻¹ :=
    summable_inv_nat_add_one_sq.mul_left _
  have hs_lhs : Summable fun k : ℕ ↦
      ((k + 1 : ℝ) ^ p) * ∑' j : ℕ, ((j + 1 : ℝ) ^ (p + 1)) * (r ^ (k + 1)) ^ (j + 1) :=
    hs_rhs.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity)
      (tsum_nonneg fun _ ↦ by positivity)) hterm
  rw [tsum_sigma1_mul_pow p hr0.le hr1]
  calc ∑' k : ℕ, ((k + 1 : ℝ) ^ p) *
          ∑' j : ℕ, ((j + 1 : ℝ) ^ (p + 1)) * (r ^ (k + 1)) ^ (j + 1)
      ≤ ∑' k : ℕ, (1536 / d ^ (p + 2)) * ((k + 1 : ℝ) ^ 2)⁻¹ := hs_lhs.tsum_le_tsum hterm hs_rhs
    _ = 256 * Real.pi ^ 2 / d ^ (p + 2) := by
        rw [tsum_mul_left, tsum_inv_nat_add_one_sq]; ring
    _ ≤ 256 * Real.pi ^ 2 / (1 - r) ^ (p + 2) :=
        div_le_div_of_nonneg_left (by positivity [Real.pi_pos])
          (pow_pos (sub_pos.mpr hr1) _) (pow_le_pow_left₀ (sub_pos.mpr hr1).le h1r_le _)

/-- **Uniform third-derivative bound along circles for `Nat.Partition.eulerLog`**: for
$0 < r < 1$ and $\theta \in \mathbb{R}$,
$\left\|\frac{d^3}{dt^3}\big|_{t = \theta} L_1(r e^{it})\right\| \le 1280 \pi^2 / (1 - r)^4$. -/
theorem norm_iteratedDeriv_three_eulerLog_circle_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    ‖iteratedDeriv 3 (fun t : ℝ ↦ eulerLog ((r : ℂ) * Complex.exp (Complex.I * t))) θ‖ ≤
      1280 * Real.pi ^ 2 / (1 - r) ^ 4 := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hznorm : ‖z‖ = r := by
    simp [z, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_exp_I_mul_ofReal]
  have hz : ‖z‖ < 1 := by rwa [hznorm]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1r1 : 1 - r ≤ 1 := by linarith
  have hsum_sig : ∀ p : ℕ, Summable fun m : ℕ ↦
      ((m + 1 : ℝ) ^ p * ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ)) * r ^ (m + 1) := fun p ↦ by
    refine ((summable_nat_pow_mul_geom (p + 2) hr0.le hr1).comp_injective
      Nat.succ_injective).of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    have hle : ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ) ≤ (m + 1 : ℝ) ^ 2 := by
      exact_mod_cast sigma1_le_sq (m + 1)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (pow_nonneg (by positivity : (0 : ℝ) ≤ (m + 1 : ℝ)) p))
      (pow_nonneg hr0.le (m + 1))
    simpa only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, pow_add]
      using hmul
  have hd1 : r * ‖deriv eulerLog z‖ ≤ 256 * Real.pi ^ 2 / (1 - r) ^ 2 := by
    rw [deriv_eulerLog_eq hz]
    have hs : Summable fun m : ℕ ↦ ‖((∑ d ∈ (m + 1).divisors, d : ℕ) : ℂ) * z ^ m‖ := by
      refine ((hsum_sig 0).mul_left r⁻¹).congr fun m ↦ ?_
      rw [norm_mul, Complex.norm_natCast, norm_pow, hznorm, pow_zero, one_mul, pow_succ r m]
      field_simp [hr0.ne']
    have hle := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) hr0.le
    rw [← tsum_mul_left] at hle
    have heq : (∑' m : ℕ, r * ‖((∑ d ∈ (m + 1).divisors, d : ℕ) : ℂ) * z ^ m‖) =
        ∑' m : ℕ, ((m + 1 : ℝ) ^ 0 * ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ)) * r ^ (m + 1) :=
      tsum_congr fun m ↦ by
        rw [norm_mul, Complex.norm_natCast, norm_pow, hznorm, pow_zero, one_mul, pow_succ]; ring
    rw [heq] at hle
    exact hle.trans (tsum_sigma1_mul_pow_le (p := 0) (by norm_num) hr0 hr1)
  have hd2 : r ^ 2 * ‖deriv (deriv eulerLog) z‖ ≤ 256 * Real.pi ^ 2 / (1 - r) ^ 3 := by
    rw [deriv_deriv_eulerLog_eq hz]
    have hshift : Summable fun m : ℕ ↦
        ((m + 1 : ℝ) * ((∑ d ∈ (m + 2).divisors, d : ℕ) : ℝ)) * r ^ (m + 2) := by
      refine ((hsum_sig 1).comp_injective Nat.succ_injective).of_nonneg_of_le
        (fun _ ↦ by positivity) (fun m ↦ ?_)
      simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, pow_one]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (pow_nonneg hr0.le _)
    have hs : Summable fun m : ℕ ↦
        ‖(((m + 1 : ℕ) : ℂ) * ((∑ d ∈ (m + 2).divisors, d : ℕ) : ℂ)) * z ^ m‖ := by
      refine (hshift.mul_left (r ^ 2)⁻¹).congr fun m ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow, hznorm]
      push_cast; rw [pow_add]; field_simp [hr0.ne']
    have hle := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) (sq_nonneg r)
    rw [← tsum_mul_left] at hle
    have hts : (∑' m : ℕ, r ^ 2 *
        ‖(((m + 1 : ℕ) : ℂ) * ((∑ d ∈ (m + 2).divisors, d : ℕ) : ℂ)) * z ^ m‖) ≤
        ∑' m : ℕ, ((m + 1 : ℝ) ^ 1 * ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ)) * r ^ (m + 1) := by
      have hrew : (∑' m : ℕ, r ^ 2 *
          ‖(((m + 1 : ℕ) : ℂ) * ((∑ d ∈ (m + 2).divisors, d : ℕ) : ℂ)) * z ^ m‖) =
          ∑' m : ℕ, ((m + 1 : ℝ) * ((∑ d ∈ (m + 2).divisors, d : ℕ) : ℝ)) * r ^ (m + 2) :=
        tsum_congr fun m ↦ by
          rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow, hznorm]
          push_cast; rw [pow_add]; ring
      rw [hrew, (hsum_sig 1).tsum_eq_zero_add]
      have h0 : (0 : ℝ) ≤ (((0 : ℕ) + 1 : ℝ) ^ 1 *
          ((∑ d ∈ (0 + 1).divisors, d : ℕ) : ℝ)) * r ^ (0 + 1) := by positivity
      have hstep : ∑' m : ℕ, ((m + 1 : ℝ) * ((∑ d ∈ (m + 2).divisors, d : ℕ) : ℝ)) * r ^ (m + 2) ≤
          ∑' m : ℕ, (((m + 1 : ℕ) + 1 : ℝ) ^ 1 *
            ((∑ d ∈ ((m + 1) + 1).divisors, d : ℕ) : ℝ)) * r ^ ((m + 1) + 1) :=
        hshift.tsum_le_tsum (fun m ↦ by
          simp only [Nat.cast_add, Nat.cast_one, pow_one]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (pow_nonneg hr0.le _))
          ((hsum_sig 1).comp_injective Nat.succ_injective)
      linarith
    exact (hle.trans hts).trans (tsum_sigma1_mul_pow_le (p := 1) (by norm_num) hr0 hr1)
  have hd3 : r ^ 3 * ‖iteratedDeriv 3 eulerLog z‖ ≤ 256 * Real.pi ^ 2 / (1 - r) ^ 4 := by
    rw [iteratedDeriv_three_eulerLog_eq hz]
    have hshift : Summable fun m : ℕ ↦
        ((m + 2 : ℝ) * (m + 1 : ℝ) * ((∑ d ∈ (m + 3).divisors, d : ℕ) : ℝ)) * r ^ (m + 3) := by
      refine ((hsum_sig 2).comp_injective (add_left_injective 2)).of_nonneg_of_le
        (fun _ ↦ by positivity) (fun m ↦ ?_)
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
      have hle : (m + 2 : ℝ) * (m + 1 : ℝ) ≤ ((m + 2 : ℝ) + 1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity))
        (pow_nonneg hr0.le _)
    have hs : Summable fun m : ℕ ↦
        ‖(((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) *
          ((∑ d ∈ (m + 3).divisors, d : ℕ) : ℂ)) * z ^ m‖ := by
      refine (hshift.mul_left (r ^ 3)⁻¹).congr fun m ↦ ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
        Complex.norm_natCast, norm_pow, hznorm]
      push_cast; rw [pow_add]; field_simp [hr0.ne']
    have hle := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) (pow_nonneg hr0.le 3)
    rw [← tsum_mul_left] at hle
    have hts : (∑' m : ℕ, r ^ 3 *
        ‖(((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) *
          ((∑ d ∈ (m + 3).divisors, d : ℕ) : ℂ)) * z ^ m‖) ≤
        ∑' m : ℕ, ((m + 1 : ℝ) ^ 2 * ((∑ d ∈ (m + 1).divisors, d : ℕ) : ℝ)) * r ^ (m + 1) := by
      have hrew : (∑' m : ℕ, r ^ 3 *
          ‖(((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) *
            ((∑ d ∈ (m + 3).divisors, d : ℕ) : ℂ)) * z ^ m‖) =
          ∑' m : ℕ, ((m + 2 : ℝ) * (m + 1 : ℝ) *
            ((∑ d ∈ (m + 3).divisors, d : ℕ) : ℝ)) * r ^ (m + 3) :=
        tsum_congr fun m ↦ by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
            Complex.norm_natCast, norm_pow, hznorm]
          push_cast; rw [pow_add]; ring
      rw [hrew, ← (hsum_sig 2).sum_add_tsum_nat_add 2]
      have hhead : 0 ≤ ∑ i ∈ Finset.range 2,
          ((i + 1 : ℝ) ^ 2 * ((∑ d ∈ (i + 1).divisors, d : ℕ) : ℝ)) * r ^ (i + 1) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hstep : ∑' m : ℕ, ((m + 2 : ℝ) * (m + 1 : ℝ) *
            ((∑ d ∈ (m + 3).divisors, d : ℕ) : ℝ)) * r ^ (m + 3) ≤
          ∑' m : ℕ, (((m + 2 : ℕ) + 1 : ℝ) ^ 2 *
            ((∑ d ∈ ((m + 2) + 1).divisors, d : ℕ) : ℝ)) * r ^ ((m + 2) + 1) :=
        hshift.tsum_le_tsum (fun m ↦ by
          simp only [Nat.cast_add, Nat.cast_ofNat]
          have hsq : (m + 2 : ℝ) * (m + 1 : ℝ) ≤ ((m + 2 : ℝ) + 1) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsq (by positivity)) (pow_nonneg hr0.le _))
          ((hsum_sig 2).comp_injective (add_left_injective 2))
      linarith
    exact (hle.trans hts).trans (tsum_sigma1_mul_pow_le (p := 2) le_rfl hr0 hr1)
  have h3eq := ((hasDerivAt_eulerLog_circle hr0 hr1).2.2 θ).deriv
  rw [iteratedDeriv_succ, h3eq, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have htri : ‖z * deriv eulerLog z + 3 * z ^ 2 * deriv (deriv eulerLog) z +
      z ^ 3 * iteratedDeriv 3 eulerLog z‖ ≤
      r * ‖deriv eulerLog z‖ + 3 * r ^ 2 * ‖deriv (deriv eulerLog) z‖ +
      r ^ 3 * ‖iteratedDeriv 3 eulerLog z‖ := by
    calc ‖z * deriv eulerLog z + 3 * z ^ 2 * deriv (deriv eulerLog) z +
            z ^ 3 * iteratedDeriv 3 eulerLog z‖
        ≤ ‖z * deriv eulerLog z + 3 * z ^ 2 * deriv (deriv eulerLog) z‖ +
            ‖z ^ 3 * iteratedDeriv 3 eulerLog z‖ := norm_add_le _ _
      _ ≤ ‖z * deriv eulerLog z‖ + ‖3 * z ^ 2 * deriv (deriv eulerLog) z‖ +
            ‖z ^ 3 * iteratedDeriv 3 eulerLog z‖ := by gcongr; exact norm_add_le _ _
      _ = r * ‖deriv eulerLog z‖ + 3 * r ^ 2 * ‖deriv (deriv eulerLog) z‖ +
            r ^ 3 * ‖iteratedDeriv 3 eulerLog z‖ := by
          simp only [norm_mul, norm_pow, Complex.norm_ofNat, hznorm]
  have hd1' : 256 * Real.pi ^ 2 / (1 - r) ^ 2 ≤ 256 * Real.pi ^ 2 / (1 - r) ^ 4 :=
    div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) (pow_pos h1r 4)
      (pow_le_pow_of_le_one h1r.le h1r1 (by norm_num))
  have hd2' : 256 * Real.pi ^ 2 / (1 - r) ^ 3 ≤ 256 * Real.pi ^ 2 / (1 - r) ^ 4 :=
    div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) (pow_pos h1r 4)
      (pow_le_pow_of_le_one h1r.le h1r1 (by norm_num))
  calc ‖z * deriv eulerLog z + 3 * z ^ 2 * deriv (deriv eulerLog) z +
          z ^ 3 * iteratedDeriv 3 eulerLog z‖
      ≤ r * ‖deriv eulerLog z‖ + 3 * r ^ 2 * ‖deriv (deriv eulerLog) z‖ +
          r ^ 3 * ‖iteratedDeriv 3 eulerLog z‖ := htri
    _ ≤ 256 * Real.pi ^ 2 / (1 - r) ^ 4 + 3 * (256 * Real.pi ^ 2 / (1 - r) ^ 4) +
          256 * Real.pi ^ 2 / (1 - r) ^ 4 := by
        rw [mul_assoc 3]; linarith [hd1.trans hd1', hd2.trans hd2', hd3]
    _ = 1280 * Real.pi ^ 2 / (1 - r) ^ 4 := by ring

/-- Quadratic Taylor approximation of `eulerLog (r e^{iθ})` around `θ = 0` with uniform
cubic remainder bound $1280 \pi^2 (1 - r)^{-4} |\theta|^3$. -/
theorem norm_eulerLog_circle_sub_quad_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    ‖eulerLog ((r : ℂ) * Complex.exp (Complex.I * θ)) -
      (eulerLog r + Complex.I * (θ : ℂ) * (eulerMean r : ℂ) -
        (θ : ℂ) ^ 2 * (eulerVar r : ℂ) / 2)‖ ≤
      (1280 * Real.pi ^ 2 / (1 - r) ^ 4) * |θ| ^ 3 := by
  set ψ : ℝ → ℂ := fun t ↦ eulerLog ((r : ℂ) * Complex.exp (Complex.I * t))
  obtain ⟨hd1, hd2, hd3⟩ := hasDerivAt_eulerLog_circle hr0 hr1
  set M : ℝ := 1280 * Real.pi ^ 2 / (1 - r) ^ 4
  have hM0 : 0 ≤ M := by positivity [Real.pi_pos, sub_pos.mpr hr1]
  let F : ℝ → ℂ := fun t ↦
    ψ t + ((θ : ℂ) - t) * deriv ψ t + (((θ : ℂ) - t) ^ 2 / 2) * iteratedDeriv 2 ψ t
  have hF : ∀ t, HasDerivAt F ((((θ : ℂ) - t) ^ 2 / 2) * iteratedDeriv 3 ψ t) t := fun t ↦ by
    have hsub : HasDerivAt (fun u : ℝ ↦ (θ : ℂ) - u) (-1) t := by
      simpa only [zero_sub, Complex.ofReal_one] using
        (hasDerivAt_const t (θ : ℂ)).fun_sub (hasDerivAt_id' t).ofReal_comp
    convert ((hd1 t).differentiableAt.hasDerivAt.fun_add
      (hsub.mul (hd2 t).differentiableAt.hasDerivAt)).fun_add
      (((hsub.fun_pow 2).div_const 2).mul (hd3 t).differentiableAt.hasDerivAt) using 1
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Nat.cast_ofNat]; ring
  have hmvt := (convex_Icc (min 0 θ) (max 0 θ)).norm_image_sub_le_of_norm_deriv_le
    (C := M * |θ| ^ 2) (fun t _ ↦ (hF t).differentiableAt) (fun t ht ↦ by
      rw [(hF t).deriv, norm_mul, norm_div, norm_pow, Complex.norm_ofNat, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have ht1 : |θ - t| ≤ |θ| := by
        rcases le_total 0 θ with h | h
        · simp only [min_eq_left h, max_eq_right h] at ht
          rw [abs_of_nonneg h, abs_le]; exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
        · simp only [min_eq_right h, max_eq_left h] at ht
          rw [abs_of_nonpos h, abs_le]; exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      have h3le : ‖iteratedDeriv 3 ψ t‖ ≤ M :=
        norm_iteratedDeriv_three_eulerLog_circle_le hr0 hr1 t
      have h1 := mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht1 2)
        zero_le_two) h3le (norm_nonneg _) (by positivity)
      nlinarith [sq_nonneg |θ|])
    ⟨min_le_left 0 θ, le_max_left 0 θ⟩ ⟨min_le_right 0 θ, le_max_right 0 θ⟩
  simp only [F, sub_self, Complex.ofReal_zero, sub_zero, zero_pow two_ne_zero, zero_div, zero_mul,
    add_zero, Real.norm_eq_abs] at hmvt
  rw [mul_assoc, ← pow_succ] at hmvt
  have hψ0 : ψ 0 = eulerLog r := by simp [ψ]
  have hdψ0 : deriv ψ 0 = Complex.I * (eulerMean r : ℂ) := deriv_eulerLog_circle_zero hr0 hr1
  have hd2ψ0 : iteratedDeriv 2 ψ 0 = -(eulerVar r : ℂ) :=
    iteratedDeriv_two_eulerLog_circle_zero hr0 hr1
  rw [hψ0, hdψ0, hd2ψ0] at hmvt
  convert hmvt using 2
  ring

/-! ### Lattice Fourier inversion for partition counts -/

/-- Exact circle-integral representation of `p(m) r^m` for `0 < r < 1` and `m : ℕ`. -/
theorem card_partition_mul_pow_eq_integral {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    ((Fintype.card (Nat.Partition m) : ℝ) * r ^ m : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) *
            eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ)) := by
  set t : ℝ := -Real.log r
  have ht : 0 < t := neg_pos.mpr (Real.log_neg hr0 hr1)
  let _ := isProbabilityMeasure_boltzmannMeasure ht
  have hZpos : 0 < boltzmannZ t := boltzmannZ_pos ht
  have hZC : (boltzmannZ t : ℂ) ≠ 0 := by exact_mod_cast hZpos.ne'
  have hr_exp : ∀ k : ℕ, Real.exp (-t * (k : ℝ)) = r ^ k := fun k ↦ by
    rw [show -t * (k : ℝ) = (k : ℝ) * Real.log r by simp [t]; ring, Real.exp_natCast_mul,
      Real.exp_log hr0]
  have hinv := integral_size_eq_fourier_inversion ht m
    (integrable_const (μ := boltzmannMeasure t) (1 : ℂ))
  have hlhs : ∫ _p in {p : Σ k : ℕ, Nat.Partition k | p.1 = m}, (1 : ℂ) ∂boltzmannMeasure t =
      (((Fintype.card (Nat.Partition m) : ℝ) * r ^ m : ℝ) : ℂ) / (boltzmannZ t : ℂ) := by
    rw [setIntegral_const, Complex.real_smul, mul_one, measureReal_def,
      boltzmannMeasure_size_eq ht m, hr_exp m,
      ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0.le _))
        hZpos.le)]
    push_cast; rfl
  have hinner : ∀ θ : ℝ,
      ∫ p, (1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (p.1 : ℂ)) ∂boltzmannMeasure t =
        (boltzmannZ t : ℂ)⁻¹ * eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ)) := fun θ ↦ by
    simp_rw [one_mul]
    have hnorm1 : ∀ p : Σ k : ℕ, Nat.Partition k,
        ‖Complex.exp (Complex.I * (θ : ℂ) * (p.1 : ℂ))‖ = 1 := fun p ↦ by
      rw [show Complex.I * (θ : ℂ) * (p.1 : ℂ) = ((θ * (p.1 : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [integral_countable (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by simp [hnorm1 p]))]
    have hterm : ∀ p : Σ k : ℕ, Nat.Partition k,
        (boltzmannMeasure t).real {p} • Complex.exp (Complex.I * (θ : ℂ) * (p.1 : ℂ)) =
          (boltzmannZ t : ℂ)⁻¹ * ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ p.1 := fun p ↦ by
      rw [measureReal_def, boltzmannMeasure_singleton ht p, hr_exp p.1,
        ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hr0.le _) hZpos.le),
        Complex.real_smul, mul_pow, ← Complex.exp_natCast_mul]
      push_cast
      rw [show (p.1 : ℂ) * (Complex.I * (θ : ℂ)) = Complex.I * (θ : ℂ) * (p.1 : ℂ) by ring]
      ring
    simp_rw [hterm, tsum_mul_left]
    congr 1
    have hsig : Summable fun p : Σ k : ℕ, Nat.Partition k ↦
        ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ p.1 := by
      refine Summable.of_norm ?_
      refine (hasSum_boltzmannWeight_exp ht).summable.congr fun p ↦ ?_
      rw [hr_exp p.1, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    rw [hsig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable), eulerEval_def]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_fintype]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hlhs] at hinv
  simp_rw [hinner] at hinv
  have hpull :
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) *
          ((boltzmannZ t : ℂ)⁻¹ * eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ))) =
      (boltzmannZ t : ℂ)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) *
            eulerEval ((r : ℂ) * Complex.exp (Complex.I * θ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hpull] at hinv
  have hmul := congrArg (fun x : ℂ ↦ (boltzmannZ t : ℂ) * x) hinv
  rw [mul_div_cancel₀ _ hZC, mul_left_comm, mul_inv_cancel_left₀ hZC] at hmul
  simpa [Complex.ofReal_mul, Complex.ofReal_pow] using hmul

end Nat.Partition
