module

public import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Basic
public import PaperLib.NumberTheory.Transcendental.MahlerFunction.Product
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-!
# Radial Asymptotics of Degree-One Mahler Products and Hypothesis Sharpness

This module establishes the Bell--Coons / Brent--Coons--Zudilin two-sided radial asymptotics as
$z \to 1^-$ for real degree-one Mahler infinite products `PowerSeries.evalMahlerProd q P z` when
$P \in \mathbb{R}[X]$ satisfies $P(0) = 1$ and $P(x) > 0$ on the entire closed unit interval
$[0, 1]$, together with concrete missing-digit, Cantor, and Stern diatomic examples and a sharpness
counterexample showing that interior zeros on $(0, 1)$ destroy the lower radial bound.

## Main declarations

* `PowerSeries.evalMahlerProd_pos_of_pos_on_Icc_of_le`,
  `PowerSeries.evalMahlerProd_pos_of_pos_on_Icc`: positivity of `evalMahlerProd q P z` on
  subintervals `[0, r]` (`r < 1`) and `[0, 1)` when `P` is positive on `[0, r]` or `[0, 1]`.
* `PowerSeries.exists_lipschitz_log_eval_Icc`,
  `PowerSeries.abs_log_evalMahlerProd_sub_le_of_lipschitz`,
  `PowerSeries.evalMahlerProd_bounds_of_lipschitz`,
  `PowerSeries.exists_radial_bounds_evalMahlerProd`,
  `PowerSeries.isTheta_evalMahlerProd`: explicit $q$-adic scale-splitting radial bounds
  $e^{-C} (1 - z)^{-\log_q P(1)} \le M_{q,P}(z) \le e^{C} (1 - z)^{-\log_q P(1)}$ with
  $C = L / (q - 1) + L e^{-1/q} / (1 - e^{-1/q}) + |\ln P(1)|$, and `=Θ[𝓝[<] 1]` radial growth.
* `PowerSeries.missingDigitPoly`, `PowerSeries.coeff_mahlerProd_missingDigitPoly_eq_one_iff`,
  `PowerSeries.coeff_mahlerProd_missingDigitPoly_eq_zero_of_notMem`,
  `PowerSeries.mahlerDegree_mahlerProd_missingDigitPoly`,
  `PowerSeries.mahlerEigenvalue_mahlerProd_missingDigitPoly`,
  `PowerSeries.isTheta_evalMahlerProd_missingDigitPoly`,
  `PowerSeries.isTheta_evalMahlerProd_cantorPoly`: missing-digit generating polynomials, base-`q`
  digit indicator characterization, Cantor specialization, and radial growth.
* `PowerSeries.sternMahlerPoly`, `PowerSeries.coeff_mahlerProd_sternMahlerPoly`,
  `PowerSeries.mahlerDegree_mahlerProd_sternMahlerPoly`,
  `PowerSeries.mahlerEigenvalue_mahlerProd_sternMahlerPoly`,
  `PowerSeries.isTheta_evalMahlerProd_sternMahlerPoly`: Stern's diatomic generating polynomial
  $1 + X + X^2$ at base $q = 2$, coefficient identity
  `[X^n] M_{2, 1+X+X^2} = PaperLib.Nat.fusc (n + 1)`, Mahler eigenvalue $3$, and radial
  $\Theta$-asymptotics.
* `PowerSeries.mahlerRootCounterexamplePoly`, `PowerSeries.mahlerRootCounterexampleSeq`,
  `PowerSeries.strictMono_mahlerRootCounterexampleSeq`,
  `PowerSeries.tendsto_mahlerRootCounterexampleSeq`,
  `PowerSeries.evalMahlerProd_mahlerRootCounterexampleSeq`,
  `PowerSeries.mahlerRootCounterexampleNegSeq`,
  `PowerSeries.mahlerRootCounterexampleNegSeq_mem_Ico`,
  `PowerSeries.mahlerRootCounterexampleNegSeq_lt`,
  `PowerSeries.tendsto_mahlerRootCounterexampleNegSeq`,
  `PowerSeries.evalMahlerProd_mahlerRootCounterexampleNegSeq`,
  `PowerSeries.evalMahlerProd_mahlerRootCounterexamplePoly_neg_on_Ioo`,
  `PowerSeries.no_lower_radial_bound_mahlerRootCounterexamplePoly`,
  `PowerSeries.not_isTheta_mahlerRootCounterexamplePoly`: sharpness counterexample via
  $P(X) = 1 - 5X + 6X^2 = (1 - 2X)(1 - 3X)$ at $q = 2$, with zeros $z_k = 2^{-2^{-k}}$,
  $w_k = 3^{-2^{-k}}$, and strictly negative intervals $(w_k, z_k)$.

## References

* Michael Coons, James Evans, *A sequential view of self--similar measures, or, What the ghosts
  of Mahler and Cantor can teach us about dimension*, arXiv:2011.10722 (2020) (source licensed
  under CC BY 4.0).
-/

public section

namespace PowerSeries

open Asymptotics Filter Finset
open scoped Polynomial Topology

/-! ### 1. Positivity and explicit Lipschitz radial bounds on `[0, 1)` -/

section RadialAsymptotics

/-- When `2 ≤ q`, `P.eval 0 = 1`, `r < 1`, and `P` is strictly positive on `[0, r]`,
`evalMahlerProd q P z` is strictly positive for every `z ∈ [0, r]`. -/
theorem evalMahlerProd_pos_of_pos_on_Icc_of_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : ℝ[X]}
    (hP0 : P.eval 0 = 1) {r : ℝ} (hr1 : r < 1)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) r, 0 < P.eval x) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) r) :
    0 < evalMahlerProd q P z := by
  have hz1 : z < 1 := hz.2.trans_lt hr1
  have hz_abs : |z| < 1 := by rw [abs_of_nonneg hz.1]; exact hz1
  rw [evalMahlerProd_eq_tprod hq hP0 hz_abs]
  have hpow_mem (j : ℕ) : z ^ (q ^ j) ∈ Set.Icc (0 : ℝ) r := by
    refine ⟨pow_nonneg hz.1 _, ?_⟩
    have hqpow : 1 ≤ q ^ j := Nat.one_le_pow j q (by omega)
    exact (pow_le_pow_of_le_one hz.1 hz1.le hqpow).trans (by simpa using hz.2)
  have hfac_pos (j : ℕ) : 0 < P.eval (z ^ (q ^ j)) := hpos _ (hpow_mem j)
  have hne : ∏' j : ℕ, P.eval (z ^ (q ^ j)) ≠ 0 := by
    have hsum := summable_abs_eval_mahlerProd_sub_one hq hP0 hz_abs
    have hsum_norm : Summable (fun j : ℕ ↦ ‖P.eval (z ^ (q ^ j)) - 1‖) := by
      simpa only [Real.norm_eq_abs] using hsum
    simpa only [add_sub_cancel] using
      tprod_one_add_ne_zero_of_summable (fun j ↦ by simp [(hfac_pos j).ne']) hsum_norm
  have hnn : 0 ≤ ∏' j : ℕ, P.eval (z ^ (q ^ j)) :=
    ge_of_tendsto (multipliable_eval_mahlerProd hq hP0 hz_abs).hasProd
      (Eventually.of_forall fun s ↦ Finset.prod_nonneg fun j _ ↦ (hfac_pos j).le)
  exact lt_of_le_of_ne hnn hne.symm

/-- When `2 ≤ q`, `P.eval 0 = 1`, and `P` is strictly positive on `[0, 1]`, `evalMahlerProd q P z`
is strictly positive at every `z ∈ [0, 1)`. -/
theorem evalMahlerProd_pos_of_pos_on_Icc {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : ℝ[X]}
    (hP0 : P.eval 0 = 1) (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < P.eval x)
    {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    0 < evalMahlerProd q P z :=
  evalMahlerProd_pos_of_pos_on_Icc_of_le hq hP0 hz.2
    (fun x hx ↦ hpos x ⟨hx.1, hx.2.trans hz.2.le⟩) ⟨hz.1, le_rfl⟩

private theorem abs_pow_sub_pow_le_on_Icc {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    |t ^ k - s ^ k| ≤ (k : ℝ) * |t - s| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : t ^ (k + 1) - s ^ (k + 1) = t * (t ^ k - s ^ k) + (t - s) * s ^ k := by ring
    rw [hsplit]
    have ht_abs : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    have hs_abs : |s ^ k| ≤ 1 := by
      rw [abs_pow, abs_of_nonneg hs.1]
      exact pow_le_one₀ hs.1 hs.2
    calc |t * (t ^ k - s ^ k) + (t - s) * s ^ k|
        ≤ |t * (t ^ k - s ^ k)| + |(t - s) * s ^ k| := abs_add_le _ _
      _ = |t| * |t ^ k - s ^ k| + |t - s| * |s ^ k| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ((k : ℝ) * |t - s|) + |t - s| * 1 :=
          add_le_add
            (mul_le_mul ht_abs ih (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hs_abs (abs_nonneg _))
      _ = ((k + 1 : ℕ) : ℝ) * |t - s| := by push_cast; ring

private theorem abs_log_sub_log_le_of_ge {m u v : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / m := by
  have hu0 : 0 < u := lt_of_lt_of_le hm hu
  have hv0 : 0 < v := lt_of_lt_of_le hm hv
  rw [abs_le]
  constructor
  · have h1 : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
    rw [Real.log_div hv0.ne' hu0.ne'] at h1
    have hvu : v - u ≤ |u - v| := by rw [abs_sub_comm]; exact le_abs_self _
    have h2 : v / u - 1 ≤ |u - v| / m := by
      calc v / u - 1 = (v - u) / u := div_sub_one hu0.ne'
        _ ≤ |u - v| / u := div_le_div_of_nonneg_right hvu hu0.le
        _ ≤ |u - v| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hu
    linarith
  · have h1 : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
    rw [Real.log_div hu0.ne' hv0.ne'] at h1
    have h2 : u / v - 1 ≤ |u - v| / m := by
      calc u / v - 1 = (u - v) / v := by rw [div_sub_one hv0.ne']
        _ ≤ |u - v| / v := div_le_div_of_nonneg_right (le_abs_self _) hv0.le
        _ ≤ |u - v| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hv
    linarith

/-- Any real polynomial `P : ℝ[X]` strictly positive on `[0, 1]` makes `t ↦ Real.log (P.eval t)`
globally Lipschitz on `[0, 1]`. -/
theorem exists_lipschitz_log_eval_Icc {P : ℝ[X]}
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < P.eval x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |Real.log (P.eval t) - Real.log (P.eval s)| ≤ L * |t - s| := by
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) P.continuous.continuousOn
  have hm_pos : 0 < P.eval xmin := hpos xmin hxmin_mem
  let M : ℝ := ∑ k ∈ P.support, |P.coeff k| * (k : ℝ)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨M / P.eval xmin, div_nonneg hM0 hm_pos.le, fun s hs t ht ↦ ?_⟩
  have hpoly : |P.eval t - P.eval s| ≤ M * |t - s| := by
    rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ P.support, |P.coeff k * t ^ k - P.coeff k * s ^ k|
        = ∑ k ∈ P.support, |P.coeff k| * |t ^ k - s ^ k| := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← mul_sub, abs_mul]
      _ ≤ ∑ k ∈ P.support, |P.coeff k| * ((k : ℝ) * |t - s|) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le_on_Icc hs ht k) (abs_nonneg _)
      _ = M * |t - s| := by simp only [M, Finset.sum_mul, mul_assoc]
  calc |Real.log (P.eval t) - Real.log (P.eval s)|
      ≤ |P.eval t - P.eval s| / P.eval xmin :=
        abs_log_sub_log_le_of_ge hm_pos (hxmin ht) (hxmin hs)
    _ ≤ (M * |t - s|) / P.eval xmin := div_le_div_of_nonneg_right hpoly hm_pos.le
    _ = (M / P.eval xmin) * |t - s| := by ring

private theorem log_evalMahlerProd_eq_tsum {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : ℝ[X]}
    (hP0 : P.eval 0 = 1) (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < P.eval x)
    {L : ℝ} (hLip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |Real.log (P.eval t) - Real.log (P.eval s)| ≤ L * |t - s|)
    {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦ Real.log (P.eval (z ^ (q ^ j)))) ∧
      Real.log (evalMahlerProd q P z) = ∑' j : ℕ, Real.log (P.eval (z ^ (q ^ j))) := by
  have hz_abs : |z| < 1 := by rw [abs_of_nonneg hz.1]; exact hz.2
  have hlog0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |Real.log (P.eval t)| ≤ L * t := by
    intro t ht
    have h0 := hLip 0 ⟨le_rfl, zero_le_one⟩ t ht
    simpa [hP0, abs_of_nonneg ht.1] using h0
  have hsumm_abs : Summable (fun j : ℕ ↦ |Real.log (P.eval (z ^ (q ^ j)))|) := by
    refine ((summable_geometric_of_lt_one hz.1 hz.2).mul_left L).of_nonneg_of_le
      (fun _ ↦ abs_nonneg _) fun j ↦ ?_
    have hzpow_mem : z ^ (q ^ j) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨pow_nonneg hz.1 _, pow_le_one₀ hz.1 hz.2.le⟩
    have hqpow : j ≤ q ^ j :=
      j.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq j)
    have hz_le : z ^ (q ^ j) ≤ z ^ j := pow_le_pow_of_le_one hz.1 hz.2.le hqpow
    have hL0 : 0 ≤ L := by
      have h00 := hLip 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
      have h01 : 0 ≤ L * |1 - (0 : ℝ)| := (abs_nonneg _).trans h00
      simpa using h01
    exact (hlog0 _ hzpow_mem).trans (mul_le_mul_of_nonneg_left hz_le hL0)
  have hsumm : Summable (fun j : ℕ ↦ Real.log (P.eval (z ^ (q ^ j)))) := hsumm_abs.of_abs
  have hexp_tendsto :
      Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N, P.eval (z ^ (q ^ j))) atTop
        (𝓝 (Real.exp (∑' j : ℕ, Real.log (P.eval (z ^ (q ^ j)))))) := by
    have hsum_t := (Real.continuous_exp.tendsto _).comp hsumm.hasSum.tendsto_sum_nat
    have heq :
        (fun N : ℕ ↦ Real.exp (∑ j ∈ Finset.range N, Real.log (P.eval (z ^ (q ^ j))))) =
          fun N : ℕ ↦ ∏ j ∈ Finset.range N, P.eval (z ^ (q ^ j)) := by
      ext N
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact Real.exp_log (hpos _ ⟨pow_nonneg hz.1 _, pow_le_one₀ hz.1 hz.2.le⟩)
    rwa [Function.comp_def, heq] at hsum_t
  have heval_eq :
      evalMahlerProd q P z = Real.exp (∑' j : ℕ, Real.log (P.eval (z ^ (q ^ j)))) :=
    tendsto_nhds_unique (tendsto_prod_eval_mahlerProd hq hP0 hz_abs) hexp_tendsto
  exact ⟨hsumm, by rw [heval_eq, Real.log_exp]⟩

/-- **Explicit logarithmic radial bound via $q$-adic scale splitting.** Given any Lipschitz constant
`L ≥ 0` for `t ↦ Real.log (P.eval t)` on `[0, 1]`, for every `z ∈ [0, 1)` we have
`|log (evalMahlerProd q P z) - log (1 / (1 - z) ^ log_q P(1))| ≤ C`, where
`C = L / (q - 1) + L * exp (-1 / q) / (1 - exp (-1 / q)) + |log P(1)|`. -/
theorem abs_log_evalMahlerProd_sub_le_of_lipschitz {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {P : ℝ[X]} (hP0 : P.eval 0 = 1) (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < P.eval x)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |Real.log (P.eval t) - Real.log (P.eval s)| ≤ L * |t - s|)
    {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    |Real.log (evalMahlerProd q P z) -
        Real.log (1 / (1 - z) ^ Real.logb q (P.eval 1))| ≤
      L / ((q : ℝ) - 1) + L * Real.exp (-(1 : ℝ) / q) / (1 - Real.exp (-(1 : ℝ) / q)) +
        |Real.log (P.eval 1)| := by
  obtain ⟨hsumm, hlog_eq⟩ := log_evalMahlerProd_eq_tsum hq hP0 hpos hLip hz
  have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
  have h1z_le1 : 1 - z ≤ 1 := sub_le_self 1 hz.1
  have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < q := zero_lt_one.trans hq_gt1
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq_gt1
  have hscale_nonneg : 0 ≤ -Real.log (1 - z) / Real.log q :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos h1z_pos.le h1z_le1)) hlogq_pos.le
  let K : ℕ := Nat.floor (-Real.log (1 - z) / Real.log q)
  have hK_le : (K : ℝ) ≤ -Real.log (1 - z) / Real.log q := Nat.floor_le hscale_nonneg
  have hK_lt : -Real.log (1 - z) / Real.log q < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hqK_le : (q : ℝ) ^ K * (1 - z) ≤ 1 := by
    have hlog_le : Real.log ((q : ℝ) ^ K * (1 - z)) ≤ 0 := by
      rw [Real.log_mul (pow_pos hq_pos K).ne' h1z_pos.ne', Real.log_pow]
      have h1 : (K : ℝ) * Real.log q ≤ -Real.log (1 - z) := (le_div_iff₀ hlogq_pos).mp hK_le
      linarith
    calc (q : ℝ) ^ K * (1 - z)
        = Real.exp (Real.log ((q : ℝ) ^ K * (1 - z))) :=
          (Real.exp_log (mul_pos (pow_pos hq_pos K) h1z_pos)).symm
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hlog_le
      _ = 1 := Real.exp_zero
  have hqK1_gt : 1 < (q : ℝ) ^ (K + 1) * (1 - z) := by
    have hlog_gt : 0 < Real.log ((q : ℝ) ^ (K + 1) * (1 - z)) := by
      rw [Real.log_mul (pow_pos hq_pos (K + 1)).ne' h1z_pos.ne', Real.log_pow, Nat.cast_add,
        Nat.cast_one]
      have h1 : -Real.log (1 - z) < ((K : ℝ) + 1) * Real.log q := (div_lt_iff₀ hlogq_pos).mp hK_lt
      linarith
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ < Real.exp (Real.log ((q : ℝ) ^ (K + 1) * (1 - z))) := Real.exp_lt_exp.mpr hlog_gt
      _ = (q : ℝ) ^ (K + 1) * (1 - z) := Real.exp_log (mul_pos (pow_pos hq_pos (K + 1)) h1z_pos)
  have hlog_target :
      Real.log (1 / (1 - z) ^ Real.logb q (P.eval 1)) =
        (-Real.log (1 - z) / Real.log q) * Real.log (P.eval 1) := by
    rw [one_div, ← Real.rpow_neg h1z_pos.le, Real.log_rpow h1z_pos, Real.logb]
    ring
  have hsplit := (hsumm.sum_add_tsum_nat_add K).symm
  rw [hlog_eq, hsplit, hlog_target]
  have hdecomp :
      (∑ j ∈ Finset.range K, Real.log (P.eval (z ^ (q ^ j))) +
          ∑' m : ℕ, Real.log (P.eval (z ^ (q ^ (m + K))))) -
        (-Real.log (1 - z) / Real.log q) * Real.log (P.eval 1) =
      (∑ j ∈ Finset.range K, (Real.log (P.eval (z ^ (q ^ j))) - Real.log (P.eval 1))) +
        ∑' m : ℕ, Real.log (P.eval (z ^ (q ^ (m + K)))) +
        ((K : ℝ) - (-Real.log (1 - z) / Real.log q)) * Real.log (P.eval 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hdecomp]
  have hinit_le :
      |∑ j ∈ Finset.range K, (Real.log (P.eval (z ^ (q ^ j))) - Real.log (P.eval 1))| ≤
        L / ((q : ℝ) - 1) := by
    have hterm (j : ℕ) :
        |Real.log (P.eval (z ^ (q ^ j))) - Real.log (P.eval 1)| ≤
          L * (1 - z) * (q : ℝ) ^ j := by
      have hzpow : z ^ (q ^ j) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨pow_nonneg hz.1 _, pow_le_one₀ hz.1 hz.2.le⟩
      have h1 : 1 - z ^ (q ^ j) ≤ (q ^ j : ℕ) * (1 - z) := by
        have hgeom : 1 - z ^ (q ^ j) = (1 - z) * ∑ r ∈ Finset.range (q ^ j), z ^ r :=
          (geom_sum_mul_neg z (q ^ j)).symm.trans (by ring)
        rw [hgeom]
        have hsum_le : ∑ r ∈ Finset.range (q ^ j), z ^ r ≤ ((q ^ j : ℕ) : ℝ) := by
          calc ∑ r ∈ Finset.range (q ^ j), z ^ r
              ≤ ∑ _r ∈ Finset.range (q ^ j), (1 : ℝ) :=
                Finset.sum_le_sum fun r _ ↦ pow_le_one₀ hz.1 hz.2.le
            _ = ((q ^ j : ℕ) : ℝ) := by simp
        calc (1 - z) * ∑ r ∈ Finset.range (q ^ j), z ^ r
            ≤ (1 - z) * (q ^ j : ℕ) := mul_le_mul_of_nonneg_left hsum_le h1z_pos.le
          _ = (q ^ j : ℕ) * (1 - z) := mul_comm _ _
      have hlip1 := hLip (z ^ (q ^ j)) hzpow 1 ⟨zero_le_one, le_rfl⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hzpow.2),
        abs_sub_comm (Real.log (P.eval 1))] at hlip1
      calc |Real.log (P.eval (z ^ (q ^ j))) - Real.log (P.eval 1)|
          ≤ L * (1 - z ^ (q ^ j)) := hlip1
        _ ≤ L * ((q ^ j : ℕ) * (1 - z)) := mul_le_mul_of_nonneg_left h1 hL0
        _ = L * (1 - z) * (q : ℝ) ^ j := by push_cast; ring
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := sub_pos.mpr hq_gt1
    have hsum_q : ∑ j ∈ Finset.range K, (q : ℝ) ^ j ≤ (q : ℝ) ^ K / ((q : ℝ) - 1) := by
      have hg : (∑ j ∈ Finset.range K, (q : ℝ) ^ j) * ((q : ℝ) - 1) = (q : ℝ) ^ K - 1 := by
        simpa [mul_sub, sub_mul] using
          congrArg (fun x ↦ -x) (geom_sum_mul_neg (q : ℝ) K)
      rw [le_div_iff₀ hq1_pos, hg]
      linarith
    calc |∑ j ∈ Finset.range K, (Real.log (P.eval (z ^ (q ^ j))) - Real.log (P.eval 1))|
        ≤ ∑ j ∈ Finset.range K,
            |Real.log (P.eval (z ^ (q ^ j))) - Real.log (P.eval 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range K, L * (1 - z) * (q : ℝ) ^ j := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = L * (1 - z) * ∑ j ∈ Finset.range K, (q : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ L * (1 - z) * ((q : ℝ) ^ K / ((q : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hsum_q (mul_nonneg hL0 h1z_pos.le)
      _ = L * ((q : ℝ) ^ K * (1 - z)) / ((q : ℝ) - 1) := by ring
      _ ≤ L * 1 / ((q : ℝ) - 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqK_le hL0) hq1_pos.le
      _ = L / ((q : ℝ) - 1) := by ring
  let rho : ℝ := Real.exp (-(1 : ℝ) / q)
  have hrho_pos : 0 < rho := Real.exp_pos _
  have hrho_lt1 : rho < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr (by positivity))
  have hzK_le_rho : z ^ (q ^ K) ≤ rho := by
    have hz_exp : z ≤ Real.exp (-(1 - z)) := by
      have hexp := Real.add_one_le_exp (-(1 - z))
      linarith
    have hpow : z ^ (q ^ K) ≤ (Real.exp (-(1 - z))) ^ (q ^ K) :=
      pow_le_pow_left₀ hz.1 hz_exp (q ^ K)
    rw [← Real.exp_natCast_mul] at hpow
    have hqK_gt_inv : (1 : ℝ) / q < (q : ℝ) ^ K * (1 - z) := by
      rw [div_lt_iff₀ hq_pos]
      have hmul : (q : ℝ) ^ (K + 1) * (1 - z) = (q : ℝ) ^ K * (1 - z) * q := by
        rw [pow_succ]; ring
      linarith
    have hexp_le : (q ^ K : ℕ) * (-(1 - z)) ≤ -(1 : ℝ) / q := by
      push_cast
      rw [mul_neg, neg_div]
      exact neg_le_neg hqK_gt_inv.le
    exact hpow.trans (Real.exp_le_exp.mpr hexp_le)
  have htail_le :
      |∑' m : ℕ, Real.log (P.eval (z ^ (q ^ (m + K))))| ≤
        L * rho / (1 - rho) := by
    have hsumm_tail : Summable (fun m : ℕ ↦ Real.log (P.eval (z ^ (q ^ (m + K))))) :=
      hsumm.comp_injective (add_left_injective K)
    have hsumm_norm_tail :
        Summable (fun m : ℕ ↦ ‖Real.log (P.eval (z ^ (q ^ (m + K))))‖) :=
      hsumm_tail.norm
    have hsumm_maj : Summable (fun m : ℕ ↦ (L * rho) * rho ^ m) :=
      (summable_geometric_of_lt_one hrho_pos.le hrho_lt1).mul_left (L * rho)
    have hterm_maj (m : ℕ) :
        ‖Real.log (P.eval (z ^ (q ^ (m + K))))‖ ≤ (L * rho) * rho ^ m := by
      have hm_pow : z ^ (q ^ (m + K)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨pow_nonneg hz.1 _, pow_le_one₀ hz.1 hz.2.le⟩
      have hlog0 := hLip 0 ⟨le_rfl, zero_le_one⟩ (z ^ (q ^ (m + K))) hm_pow
      rw [hP0, Real.log_one, sub_zero, sub_zero, abs_of_nonneg hm_pow.1,
        ← Real.norm_eq_abs] at hlog0
      have hzKm : z ^ (q ^ (m + K)) = (z ^ (q ^ K)) ^ (q ^ m) := by
        rw [← pow_mul, add_comm m K, pow_add]
      have hqm_ge : m + 1 ≤ q ^ m :=
        m.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq m)
      have hrho_pow : (z ^ (q ^ K)) ^ (q ^ m) ≤ rho ^ (m + 1) := by
        calc (z ^ (q ^ K)) ^ (q ^ m)
            ≤ rho ^ (q ^ m) := pow_le_pow_left₀ (pow_nonneg hz.1 _) hzK_le_rho (q ^ m)
          _ ≤ rho ^ (m + 1) := pow_le_pow_of_le_one hrho_pos.le hrho_lt1.le hqm_ge
      calc ‖Real.log (P.eval (z ^ (q ^ (m + K))))‖
          ≤ L * z ^ (q ^ (m + K)) := hlog0
        _ = L * (z ^ (q ^ K)) ^ (q ^ m) := by rw [hzKm]
        _ ≤ L * rho ^ (m + 1) := mul_le_mul_of_nonneg_left hrho_pow hL0
        _ = (L * rho) * rho ^ m := by rw [pow_succ']; ring
    refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsumm_norm_tail).trans ?_
    refine (Summable.tsum_le_tsum hterm_maj hsumm_norm_tail hsumm_maj).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hrho_pos.le hrho_lt1, ← div_eq_mul_inv]
  have hfrac_le :
      |((K : ℝ) - (-Real.log (1 - z) / Real.log q)) * Real.log (P.eval 1)| ≤
        |Real.log (P.eval 1)| := by
    rw [abs_mul]
    have hdiff : |(K : ℝ) - (-Real.log (1 - z) / Real.log q)| ≤ 1 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hK_le)]
      linarith
    simpa using mul_le_mul_of_nonneg_right hdiff (abs_nonneg (Real.log (P.eval 1)))
  calc |∑ j ∈ Finset.range K, (Real.log (P.eval (z ^ (q ^ j))) - Real.log (P.eval 1)) +
          ∑' m : ℕ, Real.log (P.eval (z ^ (q ^ (m + K)))) +
          ((K : ℝ) - (-Real.log (1 - z) / Real.log q)) * Real.log (P.eval 1)|
      ≤ |∑ j ∈ Finset.range K, (Real.log (P.eval (z ^ (q ^ j))) - Real.log (P.eval 1)) +
          ∑' m : ℕ, Real.log (P.eval (z ^ (q ^ (m + K))))| +
          |((K : ℝ) - (-Real.log (1 - z) / Real.log q)) * Real.log (P.eval 1)| :=
        abs_add_le _ _
    _ ≤ (|∑ j ∈ Finset.range K, (Real.log (P.eval (z ^ (q ^ j))) - Real.log (P.eval 1))| +
          |∑' m : ℕ, Real.log (P.eval (z ^ (q ^ (m + K))))|) +
          |((K : ℝ) - (-Real.log (1 - z) / Real.log q)) * Real.log (P.eval 1)| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (L / ((q : ℝ) - 1) + L * rho / (1 - rho)) + |Real.log (P.eval 1)| :=
        add_le_add (add_le_add hinit_le htail_le) hfrac_le

/-- **Explicit two-sided radial bounds from a Lipschitz constant.** Under `2 ≤ q`, `P.eval 0 = 1`,
strict positivity `P > 0` on `[0, 1]`, and a Lipschitz bound `L ≥ 0` for `t ↦ Real.log (P.eval t)`
on `[0, 1]`, setting `C := L / (q - 1) + L * exp (-1 / q) / (1 - exp (-1 / q)) + |log P(1)|`,
every `z ∈ [0, 1)` satisfies
`exp (-C) / (1 - z) ^ log_q P(1) ≤ evalMahlerProd q P z ≤ exp C / (1 - z) ^ log_q P(1)`. -/
theorem evalMahlerProd_bounds_of_lipschitz {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {P : ℝ[X]} (hP0 : P.eval 0 = 1) (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < P.eval x)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |Real.log (P.eval t) - Real.log (P.eval s)| ≤ L * |t - s|)
    {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    let C : ℝ := L / ((q : ℝ) - 1) +
      L * Real.exp (-(1 : ℝ) / q) / (1 - Real.exp (-(1 : ℝ) / q)) + |Real.log (P.eval 1)|
    Real.exp (-C) / (1 - z) ^ Real.logb q (P.eval 1) ≤ evalMahlerProd q P z ∧
      evalMahlerProd q P z ≤ Real.exp C / (1 - z) ^ Real.logb q (P.eval 1) := by
  dsimp only
  set C : ℝ := L / ((q : ℝ) - 1) +
    L * Real.exp (-(1 : ℝ) / q) / (1 - Real.exp (-(1 : ℝ) / q)) + |Real.log (P.eval 1)|
  have hFz_pos : 0 < evalMahlerProd q P z := evalMahlerProd_pos_of_pos_on_Icc hq hP0 hpos hz
  have hrpow_pos : 0 < 1 / (1 - z) ^ Real.logb q (P.eval 1) :=
    one_div_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) _)
  obtain ⟨hlb, hub⟩ :=
    abs_le.mp (abs_log_evalMahlerProd_sub_le_of_lipschitz hq hP0 hpos hL0 hLip hz)
  constructor
  · have hexp :
        Real.exp (-C + Real.log (1 / (1 - z) ^ Real.logb q (P.eval 1))) ≤
          Real.exp (Real.log (evalMahlerProd q P z)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add, Real.exp_log hrpow_pos, Real.exp_log hFz_pos, mul_one_div] at hexp
    exact hexp
  · have hexp :
        Real.exp (Real.log (evalMahlerProd q P z)) ≤
          Real.exp (C + Real.log (1 / (1 - z) ^ Real.logb q (P.eval 1))) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add, Real.exp_log hrpow_pos, Real.exp_log hFz_pos, mul_one_div] at hexp
    exact hexp

/-- **Two-sided radial bounds for real Mahler infinite products.** For `2 ≤ q` and `P : ℝ[X]` with
`P.eval 0 = 1` and `P(x) > 0` for all `x ∈ [0, 1]`, there exist constants `c₁, c₂ > 0` such that
`c₁ / (1 - z) ^ log_q P(1) ≤ evalMahlerProd q P z ≤ c₂ / (1 - z) ^ log_q P(1)` uniformly for all
`z ∈ [0, 1)`. -/
theorem exists_radial_bounds_evalMahlerProd {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : ℝ[X]}
    (hP0 : P.eval 0 = 1) (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < P.eval x) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ z ∈ Set.Ico (0 : ℝ) 1,
      c₁ / (1 - z) ^ Real.logb q (P.eval 1) ≤ evalMahlerProd q P z ∧
        evalMahlerProd q P z ≤ c₂ / (1 - z) ^ Real.logb q (P.eval 1) := by
  obtain ⟨L, hL0, hLip⟩ := exists_lipschitz_log_eval_Icc hpos
  let C : ℝ := L / ((q : ℝ) - 1) +
    L * Real.exp (-(1 : ℝ) / q) / (1 - Real.exp (-(1 : ℝ) / q)) + |Real.log (P.eval 1)|
  exact ⟨Real.exp (-C), Real.exp_pos _, Real.exp C, Real.exp_pos _, fun z hz ↦
    evalMahlerProd_bounds_of_lipschitz hq hP0 hpos hL0 hLip hz⟩

/-- **Bell–Coons / Brent–Coons–Zudilin radial `Θ`-asymptotics.** For `2 ≤ q` and `P : ℝ[X]` with
`P.eval 0 = 1` and `P(x) > 0` for all `x ∈ [0, 1]`,
`evalMahlerProd q P =Θ[𝓝[<] 1] (fun z ↦ 1 / (1 - z) ^ log_q P(1))`. -/
theorem isTheta_evalMahlerProd {q : ℕ} [NeZero q] (hq : 2 ≤ q) {P : ℝ[X]}
    (hP0 : P.eval 0 = 1) (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < P.eval x) :
    evalMahlerProd q P =Θ[𝓝[<] (1 : ℝ)]
      (fun z : ℝ ↦ 1 / (1 - z) ^ Real.logb q (P.eval 1)) := by
  obtain ⟨c₁, hc₁, c₂, _, hbounds⟩ := exists_radial_bounds_evalMahlerProd hq hP0 hpos
  have hmem : Set.Ico (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ico_mem_nhdsLT zero_lt_one
  refine ⟨IsBigO.of_bound c₂ ?_, IsBigO.of_bound c₁⁻¹ ?_⟩
  · filter_upwards [hmem] with z hz
    have hFz : 0 < evalMahlerProd q P z := evalMahlerProd_pos_of_pos_on_Icc hq hP0 hpos hz
    have hrz : 0 < 1 / (1 - z) ^ Real.logb q (P.eval 1) :=
      one_div_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) _)
    rw [Real.norm_of_nonneg hFz.le, Real.norm_of_nonneg hrz.le, mul_one_div]
    exact (hbounds z hz).2
  · filter_upwards [hmem] with z hz
    have hFz : 0 < evalMahlerProd q P z := evalMahlerProd_pos_of_pos_on_Icc hq hP0 hpos hz
    have hrz : 0 < 1 / (1 - z) ^ Real.logb q (P.eval 1) :=
      one_div_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) _)
    rw [Real.norm_of_nonneg hFz.le, Real.norm_of_nonneg hrz.le]
    have h1 : c₁ * (1 / (1 - z) ^ Real.logb q (P.eval 1)) ≤ evalMahlerProd q P z := by
      simpa only [mul_one_div] using (hbounds z hz).1
    calc 1 / (1 - z) ^ Real.logb q (P.eval 1)
        = c₁⁻¹ * (c₁ * (1 / (1 - z) ^ Real.logb q (P.eval 1))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]
      _ ≤ c₁⁻¹ * evalMahlerProd q P z :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₁.le)

end RadialAsymptotics

/-! ### 2. Missing-digit Cantor series and Stern's diatomic generating function -/

section CantorAndSternExamples

/-- The missing-digit polynomial `P_A(X) = ∑ a ∈ A, X ^ a : ℤ[X]` associated to a finite digit set
`A : Finset ℕ`. -/
noncomputable def missingDigitPoly (A : Finset ℕ) : ℤ[X] :=
  ∑ a ∈ A, Polynomial.X ^ a

/-- Unfolding formula for `PowerSeries.missingDigitPoly`. -/
theorem missingDigitPoly_def (A : Finset ℕ) :
    missingDigitPoly A = ∑ a ∈ A, Polynomial.X ^ a := by
  rfl

/-- Coefficients of `missingDigitPoly A`: `1` on `A` and `0` elsewhere. -/
theorem coeff_missingDigitPoly (A : Finset ℕ) (d : ℕ) :
    (missingDigitPoly A).coeff d = if d ∈ A then 1 else 0 := by
  rw [missingDigitPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  by_cases hd : d ∈ A
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    exact Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun hdx ↦ absurd (hdx ▸ hx) hd

/-- When `0 ∈ A`, `missingDigitPoly A` satisfies `(missingDigitPoly A).eval 0 = 1`. -/
@[simp, grind =]
theorem eval_zero_missingDigitPoly {A : Finset ℕ} (h0 : 0 ∈ A) :
    (missingDigitPoly A).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_missingDigitPoly]
  simp [h0]

/-- At `X = 1`, `missingDigitPoly A` evaluates to `(A.card : ℤ)`. -/
@[simp, grind =]
theorem eval_one_missingDigitPoly (A : Finset ℕ) :
    (missingDigitPoly A).eval 1 = (A.card : ℤ) := by
  rw [missingDigitPoly_def, Polynomial.eval_finsetSum]
  simp

/-- When `A ⊆ Finset.range q`, every monomial in `(missingDigitPoly A).support` has degree `< q`. -/
theorem support_missingDigitPoly_lt {q : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range q) :
    ∀ d ∈ (missingDigitPoly A).support, d < q := by
  intro d hd
  have hmem : d ∈ A := by
    by_contra hnot
    exact Polynomial.notMem_support_iff.mpr (by rw [coeff_missingDigitPoly]; simp [hnot]) hd
  exact Finset.mem_range.mp (hA hmem)

/-- When `0 ∈ A`, `(missingDigitPoly A).map (Int.castRingHom ℝ)` is at least `1` everywhere on
`[0, 1]`. -/
theorem one_le_eval_missingDigitPoly {A : Finset ℕ} (h0 : 0 ∈ A) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ ((missingDigitPoly A).map (Int.castRingHom ℝ)).eval x := by
  simp only [missingDigitPoly_def, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
  calc (1 : ℝ) = x ^ 0 := (pow_zero x).symm
    _ ≤ ∑ a ∈ A, x ^ a :=
      Finset.single_le_sum (fun a _ ↦ pow_nonneg hx.1 a) h0

private theorem mod_pow_div_mem_digits_or_zero {q : ℕ} (hq : 2 ≤ q) (n j : ℕ) :
    (n / q ^ j) % q = 0 ∨ (n / q ^ j) % q ∈ Nat.digits q n := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, Nat.div_one]
    rcases eq_or_ne n 0 with rfl | hn0
    · left; simp
    · right
      rw [Nat.digits_def' (by omega : 1 < q) (Nat.pos_of_ne_zero hn0)]
      exact List.mem_cons_self
  | succ j ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · left; simp
    · rw [Nat.digits_def' (by omega : 1 < q) (Nat.pos_of_ne_zero hn0)]
      rcases ih (n / q) with h0 | hmem
      · left
        rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at h0
      · right
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        exact List.mem_cons_of_mem _ hmem

private theorem mem_digits_iff_exists_lt_length {q : ℕ} (hq : 2 ≤ q) (n d : ℕ) :
    d ∈ Nat.digits q n ↔ ∃ j < (Nat.digits q n).length, (n / q ^ j) % q = d := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hdiv_lt : n / q < n := Nat.div_lt_self hn_pos hq
      rw [Nat.digits_def' (by omega : 1 < q) hn_pos, List.mem_cons, List.length_cons,
        ih (n / q) hdiv_lt]
      constructor
      · rintro (rfl | ⟨j, hj, hmod⟩)
        · exact ⟨0, Nat.succ_pos _, by simp⟩
        · exact ⟨j + 1, Nat.succ_lt_succ hj, by
            rwa [pow_succ', ← Nat.div_div_eq_div_mul]⟩
      · rintro ⟨_ | j, hj, hmod⟩
        · left; simpa using hmod.symm
        · right
          refine ⟨j, Nat.lt_of_succ_lt_succ hj, ?_⟩
          rwa [pow_succ', ← Nat.div_div_eq_div_mul] at hmod

/-- **Indicator characterization of `mahlerProd q (missingDigitPoly A)`.** When `2 ≤ q`,
`A ⊆ range q`, and `0 ∈ A`, the `n`-th coefficient of `mahlerProd q (missingDigitPoly A)` is `1`
if and only if every base-`q` digit of `n` lies in `A`. -/
theorem coeff_mahlerProd_missingDigitPoly_eq_one_iff {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {A : Finset ℕ} (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (n : ℕ) :
    (mahlerProd q (missingDigitPoly A)).coeff n = 1 ↔ ∀ d ∈ Nat.digits q n, d ∈ A := by
  let k : ℕ := max (n + 1) (Nat.digits q n).length
  have hk_lt : n < q ^ k := by
    calc n < n + 1 := Nat.lt_succ_self n
      _ < 2 ^ (n + 1) := (n + 1).lt_two_pow_self
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      _ ≤ q ^ k := Nat.pow_le_pow_left hq k
  rw [coeff_mahlerProd_eq_prod_div_mod hq (eval_zero_missingDigitPoly h0)
    (support_missingDigitPoly_lt hA) hk_lt]
  simp_rw [coeff_missingDigitPoly]
  have hprod_eq :
      (∏ j ∈ Finset.range k, if (n / q ^ j) % q ∈ A then (1 : ℤ) else 0) =
        if ∀ j ∈ Finset.range k, (n / q ^ j) % q ∈ A then 1 else 0 := by
    split_ifs with hall
    · exact Finset.prod_eq_one fun j hj ↦ by simp [hall j hj]
    · push Not at hall
      obtain ⟨j, hj, hnot⟩ := hall
      exact Finset.prod_eq_zero hj (by simp [hnot])
  rw [hprod_eq]
  constructor
  · intro hif d hd
    by_cases hall : ∀ j ∈ Finset.range k, (n / q ^ j) % q ∈ A
    · obtain ⟨j, hj_len, hmod⟩ := (mem_digits_iff_exists_lt_length hq n d).mp hd
      have hj_k : j ∈ Finset.range k := Finset.mem_range.mpr (hj_len.trans_le (le_max_right _ _))
      rw [← hmod]
      exact hall j hj_k
    · exfalso
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hall)] at hif
      omega
  · intro hdigits
    have hall : ∀ j ∈ Finset.range k, (n / q ^ j) % q ∈ A := by
      intro j _
      rcases mod_pow_div_mem_digits_or_zero hq n j with hzero | hmem
      · rwa [hzero]
      · exact hdigits _ hmem
    rw [ite_eq_left_iff]
    intro hnot
    exact absurd hall hnot

/-- When `2 ≤ q`, `A ⊆ range q`, and `0 ∈ A`, if `n` has a base-`q` digit outside `A`, the
`n`-th coefficient of `mahlerProd q (missingDigitPoly A)` is `0`. -/
theorem coeff_mahlerProd_missingDigitPoly_eq_zero_of_notMem {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {A : Finset ℕ} (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) {n : ℕ}
    (hnot : ¬ ∀ d ∈ Nat.digits q n, d ∈ A) :
    (mahlerProd q (missingDigitPoly A)).coeff n = 0 := by
  let k : ℕ := max (n + 1) (Nat.digits q n).length
  have hk_lt : n < q ^ k := by
    calc n < n + 1 := Nat.lt_succ_self n
      _ < 2 ^ (n + 1) := (n + 1).lt_two_pow_self
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      _ ≤ q ^ k := Nat.pow_le_pow_left hq k
  rw [coeff_mahlerProd_eq_prod_div_mod hq (eval_zero_missingDigitPoly h0)
    (support_missingDigitPoly_lt hA) hk_lt]
  simp_rw [coeff_missingDigitPoly]
  push Not at hnot
  obtain ⟨d, hd_mem, hd_not⟩ := hnot
  obtain ⟨j, hj_len, hmod⟩ := (mem_digits_iff_exists_lt_length hq n d).mp hd_mem
  have hj_k : j ∈ Finset.range k := Finset.mem_range.mpr (hj_len.trans_le (le_max_right _ _))
  have hmod_not : (n / q ^ j) % q ∉ A := by rwa [hmod]
  exact Finset.prod_eq_zero hj_k (by simp [hmod_not])

/-- For `2 ≤ q` and `0 ∈ A`, `mahlerProd q (missingDigitPoly A)` has Mahler degree `1`. -/
theorem mahlerDegree_mahlerProd_missingDigitPoly {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {A : Finset ℕ} (h0 : 0 ∈ A) :
    mahlerDegree q (mahlerProd q (missingDigitPoly A)) = 1 :=
  mahlerDegree_mahlerProd hq (eval_zero_missingDigitPoly h0)

/-- For `2 ≤ q` and `0 ∈ A`, `mahlerProd q (missingDigitPoly A)` has Mahler eigenvalue
`(A.card : ℚ)`. -/
theorem mahlerEigenvalue_mahlerProd_missingDigitPoly {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {A : Finset ℕ} (h0 : 0 ∈ A) :
    mahlerEigenvalue q (mahlerProd q (missingDigitPoly A)) = (A.card : ℚ) := by
  rw [mahlerEigenvalue_mahlerProd hq (eval_zero_missingDigitPoly h0), eval_one_missingDigitPoly]
  simp

/-- Missing-digit radial asymptotics: for `2 ≤ q` and `0 ∈ A`,
`evalMahlerProd q ((missingDigitPoly A).map (Int.castRingHom ℝ))` is
`=Θ[𝓝[<] 1] (fun z ↦ 1 / (1 - z) ^ Real.logb q A.card)`. -/
theorem isTheta_evalMahlerProd_missingDigitPoly {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {A : Finset ℕ} (h0 : 0 ∈ A) :
    evalMahlerProd q ((missingDigitPoly A).map (Int.castRingHom ℝ)) =Θ[𝓝[<] (1 : ℝ)]
      (fun z : ℝ ↦ 1 / (1 - z) ^ Real.logb q A.card) := by
  have hP0 : ((missingDigitPoly A).map (Int.castRingHom ℝ)).eval 0 = 1 := by
    simp [eval_zero_missingDigitPoly h0]
  have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 < ((missingDigitPoly A).map (Int.castRingHom ℝ)).eval x :=
    fun x hx ↦ zero_lt_one.trans_le (one_le_eval_missingDigitPoly h0 hx)
  simpa [eval_one_missingDigitPoly] using isTheta_evalMahlerProd hq hP0 hpos

/-- Cantor generating product radial asymptotics: for `P(X) = 1 + X^2` at `q = 3`,
`evalMahlerProd 3 (1 + Polynomial.X ^ 2 : ℝ[X])` is
`=Θ[𝓝[<] 1] (fun z ↦ 1 / (1 - z) ^ Real.logb 3 2)`. -/
theorem isTheta_evalMahlerProd_cantorPoly :
    evalMahlerProd 3 (1 + Polynomial.X ^ 2 : ℝ[X]) =Θ[𝓝[<] (1 : ℝ)]
      (fun z : ℝ ↦ 1 / (1 - z) ^ Real.logb 3 2) := by
  have hP0 : (1 + Polynomial.X ^ 2 : ℝ[X]).eval 0 = 1 := by simp
  have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < (1 + Polynomial.X ^ 2 : ℝ[X]).eval x := by
    intro x hx
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
    nlinarith [sq_nonneg x]
  have hraw := isTheta_evalMahlerProd (le_of_lt (by decide : 2 < 3)) hP0 hpos
  simpa [show (1 + Polynomial.X ^ 2 : ℝ[X]).eval 1 = 2 by norm_num] using hraw

/-- Stern's diatomic generating polynomial `1 + X + X ^ 2 : ℤ[X]`. -/
noncomputable def sternMahlerPoly : ℤ[X] :=
  1 + Polynomial.X + Polynomial.X ^ 2

/-- Unfolding formula for `PowerSeries.sternMahlerPoly`. -/
theorem sternMahlerPoly_def :
    sternMahlerPoly = 1 + Polynomial.X + Polynomial.X ^ 2 := by
  rfl

/-- `sternMahlerPoly` has constant term `1`. -/
@[simp, grind =]
theorem eval_zero_sternMahlerPoly : sternMahlerPoly.eval 0 = 1 := by
  simp [sternMahlerPoly_def]

/-- `sternMahlerPoly` evaluates to `3` at `1`. -/
@[simp, grind =]
theorem eval_one_sternMahlerPoly : sternMahlerPoly.eval 1 = 3 := by
  norm_num [sternMahlerPoly_def]

/-- Over `ℝ`, `sternMahlerPoly` is at least `1` everywhere on `[0, 1]`. -/
theorem one_le_eval_sternMahlerPoly {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ (sternMahlerPoly.map (Int.castRingHom ℝ)).eval x := by
  simp only [sternMahlerPoly_def, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
    Polynomial.map_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_pow]
  have hx0 : 0 ≤ x := hx.1
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  linarith

/-- **Stern's diatomic sequence generating product.** For every `n : ℕ`, the `n`-th coefficient
of `mahlerProd 2 (1 + X + X^2)` equals Stern's diatomic number `PaperLib.Nat.fusc (n + 1)`. -/
theorem coeff_mahlerProd_sternMahlerPoly (n : ℕ) :
    (mahlerProd 2 sternMahlerPoly).coeff n = (PaperLib.Nat.fusc (n + 1) : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hfe : mahlerProd 2 sternMahlerPoly =
        (sternMahlerPoly : ℤ⟦X⟧) * (mahlerProd 2 sternMahlerPoly).expand 2 (by decide) :=
      mahlerProd_eq_mul_expand (le_refl 2) eval_zero_sternMahlerPoly
    set F : ℤ⟦X⟧ := (mahlerProd 2 sternMahlerPoly).expand 2 (by decide)
    have hpoly : (sternMahlerPoly : ℤ⟦X⟧) = 1 + X + X ^ 2 := by
      simp [sternMahlerPoly_def]
    have hsplit : mahlerProd 2 sternMahlerPoly = F + X * F + X ^ 2 * F := by
      rw [hfe, hpoly]
      ring
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [coeff_zero_eq_constantCoeff, constantCoeff_mahlerProd (le_refl 2)]
    · rw [hsplit, map_add, map_add]
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm0 : m ≠ 0 := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hn_eq : n = 2 * k + 2 := by omega
        rw [hn_eq]
        have hF2 : coeff (2 * k + 2) F = (mahlerProd 2 sternMahlerPoly).coeff (k + 1) := by
          rw [show 2 * k + 2 = 2 * (k + 1) by ring]
          exact coeff_expand_mul 2 (by decide) _ (k + 1)
        have hXF : coeff (2 * k + 2) (X * F) = 0 := by
          rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, coeff_succ_X_mul]
          exact coeff_expand_of_not_dvd 2 (by decide) _ (by omega)
        have hX2F : coeff (2 * k + 2) (X ^ 2 * F) = (mahlerProd 2 sternMahlerPoly).coeff k := by
          rw [coeff_X_pow_mul]
          exact coeff_expand_mul 2 (by decide) _ k
        have hlt1 : k + 1 < n := by omega
        have hlt2 : k < n := by omega
        rw [hF2, hXF, hX2F, add_zero, ih (k + 1) hlt1, ih k hlt2]
        have hfusc :
            PaperLib.Nat.fusc (2 * k + 2 + 1) =
              PaperLib.Nat.fusc (k + 1) + PaperLib.Nat.fusc (k + 2) := by
          simpa [Nat.mul_add, Nat.add_assoc] using PaperLib.Nat.fusc_two_mul_add_one (k + 1)
        rw [hfusc, Nat.cast_add, add_comm]
      · rw [hm]
        have hF_odd : coeff (2 * m + 1) F = 0 :=
          coeff_expand_of_not_dvd 2 (by decide) _ (by omega)
        have hXF : coeff (2 * m + 1) (X * F) = (mahlerProd 2 sternMahlerPoly).coeff m := by
          rw [coeff_succ_X_mul]
          exact coeff_expand_mul 2 (by decide) _ m
        have hX2F : coeff (2 * m + 1) (X ^ 2 * F) = 0 := by
          rcases m with _ | k
          · rw [mul_zero, zero_add, sq, mul_assoc, coeff_succ_X_mul, coeff_zero_eq_constantCoeff,
              map_mul, constantCoeff_X, zero_mul]
          · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, coeff_X_pow_mul]
            exact coeff_expand_of_not_dvd 2 (by decide) _ (by omega)
        have hlt : m < n := by omega
        rw [hF_odd, hXF, hX2F, zero_add, add_zero, ih m hlt]
        have hfusc : PaperLib.Nat.fusc (2 * m + 1 + 1) = PaperLib.Nat.fusc (m + 1) := by
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
          exact PaperLib.Nat.fusc_two_mul (m + 1)
        rw [hfusc]

/-- Stern's generating function `mahlerProd 2 sternMahlerPoly` has Mahler degree `1` in base `2`. -/
theorem mahlerDegree_mahlerProd_sternMahlerPoly :
    mahlerDegree 2 (mahlerProd 2 sternMahlerPoly) = 1 :=
  mahlerDegree_mahlerProd (le_refl 2) eval_zero_sternMahlerPoly

/-- Stern's generating function `mahlerProd 2 sternMahlerPoly` has Mahler eigenvalue `3` in
base `2`. -/
theorem mahlerEigenvalue_mahlerProd_sternMahlerPoly :
    mahlerEigenvalue 2 (mahlerProd 2 sternMahlerPoly) = 3 := by
  rw [mahlerEigenvalue_mahlerProd (le_refl 2) eval_zero_sternMahlerPoly,
    eval_one_sternMahlerPoly]
  norm_num

/-- Stern's generating function exhibits radial growth `=Θ[𝓝[<] 1] (1 - z) ^ (-log_2 3)`. -/
theorem isTheta_evalMahlerProd_sternMahlerPoly :
    evalMahlerProd 2 (sternMahlerPoly.map (Int.castRingHom ℝ)) =Θ[𝓝[<] (1 : ℝ)]
      (fun z : ℝ ↦ 1 / (1 - z) ^ Real.logb 2 3) := by
  have hP0 : (sternMahlerPoly.map (Int.castRingHom ℝ)).eval 0 = 1 := by
    simp [eval_zero_sternMahlerPoly]
  have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 < (sternMahlerPoly.map (Int.castRingHom ℝ)).eval x :=
    fun x hx ↦ zero_lt_one.trans_le (one_le_eval_sternMahlerPoly hx)
  simpa [eval_one_sternMahlerPoly] using isTheta_evalMahlerProd (le_refl 2) hP0 hpos

end CantorAndSternExamples

/-! ### 3. Hypothesis-sharpness counterexample -/

section Sharpness

/-- Counterexample polynomial `P(X) = 1 - 5X + 6X^2 = (1 - 2X)(1 - 3X) ∈ ℤ[X]`, satisfying
`P(0) = 1` and `P(1) = 2 > 0` while vanishing at `1/2` and `1/3` inside `(0, 1)`. -/
noncomputable def mahlerRootCounterexamplePoly : ℤ[X] :=
  1 - 5 * Polynomial.X + 6 * Polynomial.X ^ 2

/-- Unfolding formula for `PowerSeries.mahlerRootCounterexamplePoly`. -/
theorem mahlerRootCounterexamplePoly_def :
    mahlerRootCounterexamplePoly = 1 - 5 * Polynomial.X + 6 * Polynomial.X ^ 2 := by
  rfl

/-- `mahlerRootCounterexamplePoly` has constant term `1`. -/
@[simp, grind =]
theorem eval_zero_mahlerRootCounterexamplePoly :
    mahlerRootCounterexamplePoly.eval 0 = 1 := by
  simp [mahlerRootCounterexamplePoly_def]

/-- `mahlerRootCounterexamplePoly` evaluates to `2` at `1`. -/
@[simp, grind =]
theorem eval_one_mahlerRootCounterexamplePoly :
    mahlerRootCounterexamplePoly.eval 1 = 2 := by
  norm_num [mahlerRootCounterexamplePoly_def]

/-- Over `ℝ`, `mahlerRootCounterexamplePoly` factors as `(1 - 2 * x) * (1 - 3 * x)`. -/
theorem eval_mahlerRootCounterexamplePoly_eq (x : ℝ) :
    (mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ)).eval x =
      (1 - 2 * x) * (1 - 3 * x) := by
  simp only [mahlerRootCounterexamplePoly_def, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X,
    Polynomial.map_pow, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_pow]
  ring

/-- `mahlerRootCounterexamplePoly` vanishes at `1/2` over `ℝ`. -/
theorem eval_half_mahlerRootCounterexamplePoly :
    (mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ)).eval (1 / 2 : ℝ) = 0 := by
  rw [eval_mahlerRootCounterexamplePoly_eq]
  norm_num

/-- `mahlerRootCounterexamplePoly` vanishes at `1/3` over `ℝ`. -/
theorem eval_third_mahlerRootCounterexamplePoly :
    (mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ)).eval (1 / 3 : ℝ) = 0 := by
  rw [eval_mahlerRootCounterexamplePoly_eq]
  norm_num

/-- `mahlerProd 2 mahlerRootCounterexamplePoly` has Mahler degree `1`. -/
theorem mahlerDegree_mahlerProd_mahlerRootCounterexamplePoly :
    mahlerDegree 2 (mahlerProd 2 mahlerRootCounterexamplePoly) = 1 :=
  mahlerDegree_mahlerProd (le_refl 2) eval_zero_mahlerRootCounterexamplePoly

/-- `mahlerProd 2 mahlerRootCounterexamplePoly` has Mahler eigenvalue `2`. -/
theorem mahlerEigenvalue_mahlerProd_mahlerRootCounterexamplePoly :
    mahlerEigenvalue 2 (mahlerProd 2 mahlerRootCounterexamplePoly) = 2 := by
  rw [mahlerEigenvalue_mahlerProd (le_refl 2) eval_zero_mahlerRootCounterexamplePoly,
    eval_one_mahlerRootCounterexamplePoly]
  norm_num

/-- Sequence `z_k = (1/2) ^ ((1/2) ^ k) ∈ [1/2, 1)` converging to `1⁻` along which
`evalMahlerProd 2 (mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ))` vanishes identically. -/
noncomputable def mahlerRootCounterexampleSeq (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ k)

/-- Unfolding formula for `PowerSeries.mahlerRootCounterexampleSeq`. -/
theorem mahlerRootCounterexampleSeq_def (k : ℕ) :
    mahlerRootCounterexampleSeq k = (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ k) := by
  rfl

/-- Every term `mahlerRootCounterexampleSeq k` lies in `[1 / 2, 1)`. -/
theorem mahlerRootCounterexampleSeq_mem_Ico (k : ℕ) :
    mahlerRootCounterexampleSeq k ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  rw [mahlerRootCounterexampleSeq_def]
  refine ⟨?_, Real.rpow_lt_one (by norm_num) (by norm_num) (pow_pos (by norm_num) k)⟩
  have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ k) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hpow_le

/-- Every term `mahlerRootCounterexampleSeq k` lies in `(0, 1)`. -/
theorem mahlerRootCounterexampleSeq_mem_Ioo (k : ℕ) :
    mahlerRootCounterexampleSeq k ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by linarith [(mahlerRootCounterexampleSeq_mem_Ico k).1],
    (mahlerRootCounterexampleSeq_mem_Ico k).2⟩

/-- `mahlerRootCounterexampleSeq` is strictly increasing: `z_k < z_{k+1}`. -/
theorem strictMono_mahlerRootCounterexampleSeq : StrictMono mahlerRootCounterexampleSeq := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [mahlerRootCounterexampleSeq_def, mahlerRootCounterexampleSeq_def]
  refine Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) ?_
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
  rw [pow_succ']
  linarith

/-- Raising `mahlerRootCounterexampleSeq k` to the `(2 ^ k)`-th power yields `1 / 2`. -/
@[simp, grind =]
theorem mahlerRootCounterexampleSeq_pow_two_pow (k : ℕ) :
    mahlerRootCounterexampleSeq k ^ (2 ^ k) = 1 / 2 := by
  rw [mahlerRootCounterexampleSeq_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hexp : ((1 / 2 : ℝ) ^ k) * ((2 ^ k : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  rw [hexp, Real.rpow_one]

/-- `mahlerRootCounterexampleSeq` converges to `1` from the left (`𝓝[<] 1`). -/
theorem tendsto_mahlerRootCounterexampleSeq :
    Tendsto mahlerRootCounterexampleSeq atTop (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall fun k ↦ (mahlerRootCounterexampleSeq_mem_Ioo k).2)
  have hexp0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcont : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) ^ t) :=
    Real.continuous_const_rpow (by norm_num)
  have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ k)) atTop
      (𝓝 ((1 / 2 : ℝ) ^ (0 : ℝ))) :=
    hcont.continuousAt.tendsto.comp hexp0
  rwa [Real.rpow_zero, ← funext mahlerRootCounterexampleSeq_def] at hlim

/-- `evalMahlerProd 2 (mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ))` vanishes at every
point of `mahlerRootCounterexampleSeq`. -/
@[simp, grind =]
theorem evalMahlerProd_mahlerRootCounterexampleSeq (k : ℕ) :
    evalMahlerProd 2 (mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ))
      (mahlerRootCounterexampleSeq k) = 0 := by
  have hz_mem := mahlerRootCounterexampleSeq_mem_Ioo k
  have hz_abs : |mahlerRootCounterexampleSeq k| < 1 := by
    rw [abs_of_pos hz_mem.1]; exact hz_mem.2
  have hP0 : (mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ)).eval 0 = 1 := by
    simp [eval_zero_mahlerRootCounterexamplePoly]
  rw [evalMahlerProd_eq_prod_mul (le_refl 2) hP0 hz_abs (k + 1)]
  have hprod0 :
      ∏ j ∈ Finset.range (k + 1),
        (mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ)).eval
          (mahlerRootCounterexampleSeq k ^ (2 ^ j)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self k)) ?_
    rw [mahlerRootCounterexampleSeq_pow_two_pow, eval_half_mahlerRootCounterexamplePoly]
  rw [hprod0, zero_mul]

/-- Companion sequence `w_k = (1/3) ^ ((1/2) ^ k) ∈ [1/3, 1)` giving the left endpoints of the
negative intervals `(w_k, z_k)`. -/
noncomputable def mahlerRootCounterexampleNegSeq (k : ℕ) : ℝ :=
  (1 / 3 : ℝ) ^ ((1 / 2 : ℝ) ^ k)

/-- Unfolding formula for `PowerSeries.mahlerRootCounterexampleNegSeq`. -/
theorem mahlerRootCounterexampleNegSeq_def (k : ℕ) :
    mahlerRootCounterexampleNegSeq k = (1 / 3 : ℝ) ^ ((1 / 2 : ℝ) ^ k) := by
  rfl

/-- Every term `mahlerRootCounterexampleNegSeq k` lies in `[1 / 3, 1)`. -/
theorem mahlerRootCounterexampleNegSeq_mem_Ico (k : ℕ) :
    mahlerRootCounterexampleNegSeq k ∈ Set.Ico (1 / 3 : ℝ) 1 := by
  rw [mahlerRootCounterexampleNegSeq_def]
  refine ⟨?_, Real.rpow_lt_one (by norm_num) (by norm_num) (pow_pos (by norm_num) k)⟩
  have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc (1 / 3 : ℝ) = (1 / 3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (1 / 3 : ℝ) ^ ((1 / 2 : ℝ) ^ k) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hpow_le

/-- For every `k : ℕ`, `mahlerRootCounterexampleNegSeq k < mahlerRootCounterexampleSeq k`. -/
theorem mahlerRootCounterexampleNegSeq_lt (k : ℕ) :
    mahlerRootCounterexampleNegSeq k < mahlerRootCounterexampleSeq k := by
  rw [mahlerRootCounterexampleNegSeq_def, mahlerRootCounterexampleSeq_def]
  exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (pow_pos (by norm_num) k)

/-- Raising `mahlerRootCounterexampleNegSeq k` to the `(2 ^ k)`-th power yields `1 / 3`. -/
@[simp, grind =]
theorem mahlerRootCounterexampleNegSeq_pow_two_pow (k : ℕ) :
    mahlerRootCounterexampleNegSeq k ^ (2 ^ k) = 1 / 3 := by
  rw [mahlerRootCounterexampleNegSeq_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have hexp : ((1 / 2 : ℝ) ^ k) * ((2 ^ k : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  rw [hexp, Real.rpow_one]

/-- `mahlerRootCounterexampleNegSeq` converges to `1` from the left (`𝓝[<] 1`). -/
theorem tendsto_mahlerRootCounterexampleNegSeq :
    Tendsto mahlerRootCounterexampleNegSeq atTop (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall fun k ↦ (mahlerRootCounterexampleNegSeq_mem_Ico k).2)
  have hexp0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcont : Continuous (fun t : ℝ ↦ (1 / 3 : ℝ) ^ t) :=
    Real.continuous_const_rpow (by norm_num)
  have hlim : Tendsto (fun k : ℕ ↦ (1 / 3 : ℝ) ^ ((1 / 2 : ℝ) ^ k)) atTop
      (𝓝 ((1 / 3 : ℝ) ^ (0 : ℝ))) :=
    hcont.continuousAt.tendsto.comp hexp0
  rwa [Real.rpow_zero, ← funext mahlerRootCounterexampleNegSeq_def] at hlim

/-- `evalMahlerProd 2 (mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ))` vanishes at every
point `mahlerRootCounterexampleNegSeq k`. -/
@[simp, grind =]
theorem evalMahlerProd_mahlerRootCounterexampleNegSeq (k : ℕ) :
    evalMahlerProd 2 (mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ))
      (mahlerRootCounterexampleNegSeq k) = 0 := by
  have hz_mem := mahlerRootCounterexampleNegSeq_mem_Ico k
  have hz0 : 0 < mahlerRootCounterexampleNegSeq k := by linarith [hz_mem.1]
  have hz_abs : |mahlerRootCounterexampleNegSeq k| < 1 := by
    rw [abs_of_pos hz0]; exact hz_mem.2
  have hP0 : (mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ)).eval 0 = 1 := by
    simp [eval_zero_mahlerRootCounterexamplePoly]
  rw [evalMahlerProd_eq_prod_mul (le_refl 2) hP0 hz_abs (k + 1)]
  have hprod0 :
      ∏ j ∈ Finset.range (k + 1),
        (mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ)).eval
          (mahlerRootCounterexampleNegSeq k ^ (2 ^ j)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self k)) ?_
    rw [mahlerRootCounterexampleNegSeq_pow_two_pow, eval_third_mahlerRootCounterexamplePoly]
  rw [hprod0, zero_mul]

/-- **Negative intervals `(w_k, z_k)`.** For every `k : ℕ` (in particular for all `k ≥ 1`) and
every `z ∈ (w_k, z_k)`, `evalMahlerProd 2 (mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ)) z`
is strictly negative. -/
theorem evalMahlerProd_mahlerRootCounterexamplePoly_neg_on_Ioo (k : ℕ) {z : ℝ}
    (hz : z ∈ Set.Ioo (mahlerRootCounterexampleNegSeq k) (mahlerRootCounterexampleSeq k)) :
    evalMahlerProd 2 (mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ)) z < 0 := by
  let P := mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ)
  have hP0 : P.eval 0 = 1 := by simp [P, eval_zero_mahlerRootCounterexamplePoly]
  have hw_mem := mahlerRootCounterexampleNegSeq_mem_Ico k
  have hz_mem := mahlerRootCounterexampleSeq_mem_Ioo k
  have hz0 : 0 < z := by linarith [hw_mem.1, hz.1]
  have hz1 : z < 1 := hz.2.trans hz_mem.2
  have hz_abs : |z| < 1 := by rw [abs_of_pos hz0]; exact hz1
  rw [evalMahlerProd_eq_prod_mul (le_refl 2) hP0 hz_abs (k + 1), Finset.prod_range_succ, mul_assoc]
  have hhead_pos : 0 < ∏ j ∈ Finset.range k, P.eval (z ^ (2 ^ j)) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hk_pos : 1 ≤ k := by omega
    have hw_pow : mahlerRootCounterexampleNegSeq k ^ (2 ^ (k - 1)) = (1 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [mahlerRootCounterexampleNegSeq_def, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      have hexp : ((1 / 2 : ℝ) ^ k) * ((2 ^ (k - 1) : ℕ) : ℝ) = 1 / 2 := by
        rw [show k = (k - 1) + 1 by omega, pow_succ', Nat.cast_pow, Nat.cast_ofNat]
        calc (1 / 2 : ℝ) * (1 / 2) ^ (k - 1) * (2 : ℝ) ^ (k - 1)
            = (1 / 2) * (((1 / 2 : ℝ) * 2) ^ (k - 1)) := by rw [mul_pow]; ring
          _ = 1 / 2 := by norm_num
      rw [hexp]
    have hsqrt_gt : (1 / 2 : ℝ) < (1 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]
      norm_num
    have hz_pow_gt : (1 / 2 : ℝ) < z ^ (2 ^ j) := by
      have hw0 : 0 < mahlerRootCounterexampleNegSeq k := by linarith [hw_mem.1]
      have hpow_le : 2 ^ j ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      calc (1 / 2 : ℝ) < (1 / 3 : ℝ) ^ (1 / 2 : ℝ) := hsqrt_gt
        _ = mahlerRootCounterexampleNegSeq k ^ (2 ^ (k - 1)) := hw_pow.symm
        _ < z ^ (2 ^ (k - 1)) := pow_lt_pow_left₀ hz.1 hw0.le (pow_ne_zero _ (by decide))
        _ ≤ z ^ (2 ^ j) := pow_le_pow_of_le_one hz0.le hz1.le hpow_le
    rw [show P.eval (z ^ (2 ^ j)) = (1 - 2 * z ^ (2 ^ j)) * (1 - 3 * z ^ (2 ^ j)) from
      eval_mahlerRootCounterexamplePoly_eq _]
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hmid_neg : P.eval (z ^ (2 ^ k)) < 0 := by
    have hw0 : 0 ≤ mahlerRootCounterexampleNegSeq k := by linarith [hw_mem.1]
    have hlo : 1 / 3 < z ^ (2 ^ k) := by
      rw [← mahlerRootCounterexampleNegSeq_pow_two_pow k]
      exact pow_lt_pow_left₀ hz.1 hw0 (pow_ne_zero k (by decide))
    have hhi : z ^ (2 ^ k) < 1 / 2 := by
      rw [← mahlerRootCounterexampleSeq_pow_two_pow k]
      exact pow_lt_pow_left₀ hz.2 hz0.le (pow_ne_zero k (by decide))
    rw [show P.eval (z ^ (2 ^ k)) = (1 - 2 * z ^ (2 ^ k)) * (1 - 3 * z ^ (2 ^ k)) from
      eval_mahlerRootCounterexamplePoly_eq _]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have htail_pos : 0 < evalMahlerProd 2 P (z ^ (2 ^ (k + 1))) := by
    have hle_quart : z ^ (2 ^ (k + 1)) ≤ 1 / 4 := by
      have hhi : z ^ (2 ^ k) < 1 / 2 := by
        rw [← mahlerRootCounterexampleSeq_pow_two_pow k]
        exact pow_lt_pow_left₀ hz.2 hz0.le (pow_ne_zero k (by decide))
      rw [pow_succ, pow_mul]
      have hpow0 : 0 ≤ z ^ (2 ^ k) := pow_nonneg hz0.le _
      nlinarith
    have hpos_quart : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), 0 < P.eval x := by
      intro x hx
      rw [show P.eval x = (1 - 2 * x) * (1 - 3 * x) from eval_mahlerRootCounterexamplePoly_eq _]
      exact mul_pos (by linarith [hx.2]) (by linarith [hx.2])
    exact evalMahlerProd_pos_of_pos_on_Icc_of_le (le_refl 2) hP0 (by norm_num) hpos_quart
      ⟨pow_nonneg hz0.le _, hle_quart⟩
  exact mul_neg_of_pos_of_neg hhead_pos (mul_neg_of_neg_of_pos hmid_neg htail_pos)

/-- **Failure of every positive lower radial bound on `(δ, 1)`.** For every `δ ∈ [0, 1)` and
every constant `c₁ > 0`, there exists `z ∈ (δ, 1)` such that
`evalMahlerProd 2 (mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ)) z` is strictly less
than `c₁ / (1 - z) ^ log_2 P(1)`. -/
theorem no_lower_radial_bound_mahlerRootCounterexamplePoly {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1)
    {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ z ∈ Set.Ioo δ 1,
      evalMahlerProd 2 (mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ)) z <
        c₁ / (1 - z) ^ Real.logb 2
          ((mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ)).eval 1) := by
  have hgt : ∀ᶠ k in atTop, δ < mahlerRootCounterexampleSeq k :=
    (tendsto_mahlerRootCounterexampleSeq.mono_right nhdsWithin_le_nhds).eventually
      (eventually_gt_nhds hδ.2)
  obtain ⟨k, hk⟩ := hgt.exists
  have hmem := mahlerRootCounterexampleSeq_mem_Ioo k
  refine ⟨mahlerRootCounterexampleSeq k, ⟨hk, hmem.2⟩, ?_⟩
  rw [evalMahlerProd_mahlerRootCounterexampleSeq k]
  exact div_pos hc₁ (Real.rpow_pos_of_pos (sub_pos.mpr hmem.2) _)

/-- **Sharpness of the `[0, 1]` positivity hypothesis.** Even though
`mahlerRootCounterexamplePoly.eval 0 = 1` and `mahlerRootCounterexamplePoly.eval 1 = 2 > 0`,
its Mahler infinite product at `q = 2` fails to satisfy the radial `Θ`-asymptotics along
`𝓝[<] 1` because `mahlerRootCounterexamplePoly` vanishes in `(0, 1)`. -/
theorem not_isTheta_mahlerRootCounterexamplePoly :
    ¬ (evalMahlerProd 2 (mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ)) =Θ[𝓝[<] (1 : ℝ)]
      (fun z : ℝ ↦ 1 / (1 - z) ^ Real.logb 2
        ((mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ)).eval 1))) := by
  intro hΘ
  obtain ⟨c, hc⟩ := hΘ.isBigO_symm.bound
  obtain ⟨k, hk⟩ := (tendsto_mahlerRootCounterexampleSeq.eventually hc).exists
  have hz_mem := mahlerRootCounterexampleSeq_mem_Ioo k
  rw [evalMahlerProd_mahlerRootCounterexampleSeq k, norm_zero, mul_zero] at hk
  have hpos :
      0 < 1 / (1 - mahlerRootCounterexampleSeq k) ^
        Real.logb 2 ((mahlerRootCounterexamplePoly.map (Int.castRingHom ℝ)).eval 1) :=
    one_div_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hz_mem.2) _)
  rw [Real.norm_of_nonneg hpos.le] at hk
  linarith

end Sharpness

end PowerSeries
