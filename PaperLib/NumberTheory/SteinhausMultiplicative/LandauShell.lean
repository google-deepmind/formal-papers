module

public import PaperLib.NumberTheory.SelbergDelange.SatheSelberg
public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic

import PaperLib.Analysis.CompactAbelianProjection.BesselEllOne
import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Fixed-$m$ Landau Asymptotics for $\Omega$-Shells and Steinhaus First Moments

Standard Lean axioms fixed-$m$ Landau counting asymptotic for $N_\Omega(m, x) = \{1 \le n \le
\lfloor x \rfloor
: \Omega(n) = m\}$, fixed-$m$ two-sided Steinhaus first-moment bounds via Weissler's inequality,
and the exact $m = 1$ constant $\frac{\sqrt{\pi}}{2}$ via the complex $\ell_1^n$ projection
constant:

1. **Squarefree comparison and powerful-divisor bound**: squarefree inclusion in `omegaShell m x`,
   equality at $m = 1$, and prime-square remainder bound.
2. **Landau counting asymptotic**: strong induction on $m \ge 1$ via
   `ArithmeticFunction.uniform_satheSelberg_squarefree_cardDistinctFactors` and
   `ArithmeticFunction.sum_primesLE_inv_sq_le_two`.
3. **Fixed-$m$ Steinhaus shell growth**: quantitative bounds ($c_1 < 2^{-m/2}$, $c_2 > 1$),
   explicit thresholds, and two-sided `IsBigO` via `steinhausFirstMoment_bounds_of_cardFactors_le`.
4. **Exact $m = 1$ identity and $\frac{\sqrt{\pi}}{2}$ limit**: identification with
   `NormedSpace.projectionConstant ℂ (PiLp 1 (fun _ : Fin (Nat.primeCounting ⌊x⌋₊) ↦ ℂ))` and
   limits normalized by $\sqrt{\pi(\lfloor x \rfloor)}$ and $\sqrt{x / \log x}$.
5. **Concrete witness**: `omegaShell 2 6 = {4, 6}` against
   `ArithmeticFunction.squarefreeCardDistinctFactorsCount 2 6 = 1`.

## Main declarations

- `SteinhausMultiplicative.squarefreeCardDistinctFactorsCount_le_card_omegaShell`,
  `SteinhausMultiplicative.card_omegaShell_one_eq_squarefreeCardDistinctFactorsCount`,
  `SteinhausMultiplicative.card_omegaShell_sub_squarefreeCardDistinctFactorsCount_le`
- `SteinhausMultiplicative.tendsto_card_omegaShell_div_landau`,
  `SteinhausMultiplicative.card_omegaShell_isEquivalent_landau`,
  `SteinhausMultiplicative.card_omegaShell_bounds_of_fixed_m`
- `SteinhausMultiplicative.eventually_steinhausFirstMoment_omegaShell_bounds`,
  `SteinhausMultiplicative.steinhausFirstMoment_omegaShell_fixed_m_bounds`,
  `SteinhausMultiplicative.steinhausFirstMoment_omegaShell_isBigO`,
  `SteinhausMultiplicative.landau_sqrt_isBigO_steinhausFirstMoment_omegaShell`
- `SteinhausMultiplicative.steinhausFirstMoment_omegaShell_one_eq_projectionConstant_piLp_one`,
  `SteinhausMultiplicative.tendsto_steinhausFirstMoment_omegaShell_one_div_sqrt_primeCounting`,
  `SteinhausMultiplicative.tendsto_steinhausFirstMoment_omegaShell_one_div_sqrt_div_log`
- `SteinhausMultiplicative.omegaShell_two_six`,
  `SteinhausMultiplicative.card_omegaShell_two_six`,
  `SteinhausMultiplicative.squarefreeCardDistinctFactorsCount_two_six`,
  `SteinhausMultiplicative.squarefreeCardDistinctFactorsCount_lt_card_omegaShell_two_six`

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set Topology
open scoped Real

namespace SteinhausMultiplicative

/-! ### 1. Squarefree Inclusion and Powerful-Divisor Upper Bound -/

private lemma cardFactors_eq_cardDistinctFactors_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ArithmeticFunction.cardFactors n = ArithmeticFunction.cardDistinctFactors n := by
  have hn0 : n ≠ 0 := hn.ne_zero
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    ← Nat.support_factorization, Finsupp.sum, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hle : n.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hn0).mp hn p
  omega

private lemma sqfreeFilter_subset_omegaShell (m : ℕ) (x : ℝ) :
    (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n ↦ Squarefree n ∧ ArithmeticFunction.cardDistinctFactors n = m) ⊆
      omegaShell m x := fun _ hn ↦ by
  rw [Finset.mem_filter] at hn; rw [omegaShell_def, Finset.mem_filter]
  exact ⟨hn.1, (cardFactors_eq_cardDistinctFactors_of_squarefree hn.2.1).trans hn.2.2⟩

/-- Every squarefree integer `1 ≤ n ≤ x` with `ω(n) = m` belongs to `omegaShell m x`, so
`ArithmeticFunction.squarefreeCardDistinctFactorsCount m x ≤ (omegaShell m x).card`. -/
theorem squarefreeCardDistinctFactorsCount_le_card_omegaShell (m : ℕ) (x : ℝ) :
    ArithmeticFunction.squarefreeCardDistinctFactorsCount m x ≤ (omegaShell m x).card := by
  rw [ArithmeticFunction.squarefreeCardDistinctFactorsCount_def]
  exact Finset.card_le_card (sqfreeFilter_subset_omegaShell m x)

/-- At `m = 1`, `omegaShell 1 x` consists exclusively of primes and therefore has the exact same
cardinality as `ArithmeticFunction.squarefreeCardDistinctFactorsCount 1 x`. -/
theorem card_omegaShell_one_eq_squarefreeCardDistinctFactorsCount (x : ℝ) :
    (omegaShell 1 x).card = ArithmeticFunction.squarefreeCardDistinctFactorsCount 1 x := by
  rw [card_omegaShell_one,
    ArithmeticFunction.squarefreeCardDistinctFactorsCount_one_eq_primeCounting]

/-- **Powerful-divisor upper bound:** non-squarefree elements of `omegaShell m x` are divisible by
$p^2$ for some prime $p \le \sqrt{x}$, yielding
$|N_\Omega(m, x)| - N_{\mathrm{sqf}}(m, x) \le \sum_{p \le \sqrt{x}} |N_\Omega(m - 2, x / p^2)|$. -/
theorem card_omegaShell_sub_squarefreeCardDistinctFactorsCount_le (m : ℕ) (x : ℝ) :
    (omegaShell m x).card - ArithmeticFunction.squarefreeCardDistinctFactorsCount m x ≤
      ∑ p ∈ Nat.primesLE ⌊√x⌋₊, (omegaShell (m - 2) (x / (p : ℝ) ^ 2)).card := by
  set S : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun n ↦ Squarefree n ∧ ArithmeticFunction.cardDistinctFactors n = m)
  rw [ArithmeticFunction.squarefreeCardDistinctFactorsCount_def,
    ← Finset.card_sdiff_of_subset (sqfreeFilter_subset_omegaShell m x)]
  have hcover : omegaShell m x \ S ⊆ (Nat.primesLE ⌊√x⌋₊).biUnion
      (fun p ↦ (omegaShell (m - 2) (x / (p : ℝ) ^ 2)).image (fun u ↦ p ^ 2 * u)) := by
    intro n hn
    obtain ⟨hn_om, hn_notS⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hn1, hnx, hΩn⟩ := mem_omegaShell.mp hn_om
    have hn0 : n ≠ 0 := by omega
    have hnot_sqf : ¬Squarefree n := fun hsqf ↦ hn_notS <|
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor hnx⟩, hsqf,
        (cardFactors_eq_cardDistinctFactors_of_squarefree hsqf).symm.trans hΩn⟩
    rw [Nat.squarefree_iff_factorization_le_one hn0] at hnot_sqf
    push Not at hnot_sqf
    obtain ⟨p, hp_ge2⟩ := hnot_sqf
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (n := n) <| by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    have hp2_dvd : p ^ 2 ∣ n := (hp_prime.pow_dvd_iff_le_factorization hn0).mpr hp_ge2
    set u := n / p ^ 2
    have hmul : p ^ 2 * u = n := Nat.mul_div_cancel' hp2_dvd
    have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr fun hu0 ↦ by rw [hu0, mul_zero] at hmul; omega
    have hp_le_sqrt : (p : ℝ) ≤ √x :=
      (Real.sqrt_sq (Nat.cast_nonneg p)).symm.trans_le <| Real.sqrt_le_sqrt <|
        (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hp2_dvd : (p : ℝ) ^ 2 ≤ n).trans
          hnx
    have hu_le : (u : ℝ) ≤ x / (p : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hp_prime.pos))]
      have hcast : (u : ℝ) * (p : ℝ) ^ 2 = (n : ℝ) := by exact_mod_cast (mul_comm u _ ▸ hmul)
      linarith
    have hΩu : ArithmeticFunction.cardFactors u = m - 2 := by
      have hfac := ArithmeticFunction.cardFactors_mul (pow_ne_zero 2 hp_prime.ne_zero)
        (by omega : u ≠ 0)
      rw [hmul, hΩn, ArithmeticFunction.cardFactors_apply_prime_pow hp_prime] at hfac; omega
    exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primesLE.mpr ⟨Nat.le_floor hp_le_sqrt, hp_prime⟩,
      Finset.mem_image.mpr ⟨u, mem_omegaShell.mpr ⟨hu1, hu_le, hΩu⟩, hmul⟩⟩
  exact (Finset.card_le_card hcover).trans <|
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)

/-! ### 2. Landau Counting Asymptotic for `omegaShell m x` (under standard Lean axioms) -/

private lemma exp_one_lt_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) : Real.exp 1 < Real.log x := by
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  exact (show Real.exp 1 < Real.log 16 by rw [hlog16]; linarith [Real.exp_one_lt_d9,
    Real.log_two_gt_d9]).trans_le (Real.log_le_log (by positivity) hx)

private lemma one_lt_log_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) : 1 < Real.log (Real.log x) := by
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_log_of_sixteen_le hx)

private lemma landau_main_pos (m : ℕ) {x : ℝ} (hx : 16 ≤ x) :
    0 < (x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ) := by
  have hlog : 0 < Real.log x := (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le hx)
  have hll : 0 < Real.log (Real.log x) := zero_lt_one.trans (one_lt_log_log_of_sixteen_le hx)
  have hfac : (0 : ℝ) < ((m - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

private lemma card_omegaShell_le_self (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ((omegaShell m y).card : ℝ) ≤ y := by
  have hcard : (omegaShell m y).card ≤ ⌊y⌋₊ := by
    rw [omegaShell_def]; exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hy)

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun _ hx ↦
    (le_max_left b 0).trans
      ((Real.sqrt_sq (le_max_right b 0)).symm.trans_le (Real.sqrt_le_sqrt hx))⟩

private lemma tendsto_log_div_sqrt_zero : Tendsto (fun x : ℝ ↦ Real.log x / √x) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).congr' <|
    (eventually_ge_atTop (0 : ℝ)).mono fun _ _ ↦ by dsimp only; rw [Real.sqrt_eq_rpow]

private lemma tendsto_log_div_sqrt_sqrt_zero :
    Tendsto (fun x : ℝ ↦ Real.log x / √(√x)) atTop (𝓝 0) := by
  have h := (tendsto_log_div_sqrt_zero.comp tendsto_sqrt_atTop).const_mul 2
  rw [mul_zero] at h
  exact h.congr' <| (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by
    dsimp only [Function.comp_apply]; rw [Real.log_sqrt hx]; ring

private lemma sum_Icc_inv_sub_inv {K N : ℕ} (hKN : K ≤ N) :
    ∑ k ∈ Finset.Icc K N, (((k : ℝ) - 1)⁻¹ - (k : ℝ)⁻¹) = ((K : ℝ) - 1)⁻¹ - (N : ℝ)⁻¹ := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ m _ ih => rw [Finset.sum_Icc_succ_top (by omega : K ≤ m + 1), ih]; push_cast; ring

private lemma sum_Icc_inv_sq_le {K N : ℕ} (hK : 2 ≤ K) :
    ∑ k ∈ Finset.Icc K N, ((k : ℝ) ^ 2)⁻¹ ≤ ((K : ℝ) - 1)⁻¹ := by
  rcases le_or_gt K N with hKN | hNK
  · calc ∑ k ∈ Finset.Icc K N, ((k : ℝ) ^ 2)⁻¹
        ≤ ∑ k ∈ Finset.Icc K N, (((k : ℝ) - 1)⁻¹ - (k : ℝ)⁻¹) := Finset.sum_le_sum fun k hk ↦ by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK.trans (Finset.mem_Icc.mp hk).1
          have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
          have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
          rw [inv_sub_inv hk1.ne' hk0.ne', sub_sub_cancel, one_div]
          exact inv_anti₀ (mul_pos hk1 hk0) (by nlinarith)
      _ = ((K : ℝ) - 1)⁻¹ - (N : ℝ)⁻¹ := sum_Icc_inv_sub_inv hKN
      _ ≤ ((K : ℝ) - 1)⁻¹ := by linarith [show (0 : ℝ) ≤ (N : ℝ)⁻¹ by positivity]
  · rw [Finset.Icc_eq_empty (not_le.mpr hNK), Finset.sum_empty]
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    exact inv_nonneg.mpr (by linarith)

private lemma tendsto_squarefreeCardDistinctFactorsCount_div_landau {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun x : ℝ ↦ (ArithmeticFunction.squarefreeCardDistinctFactorsCount m x : ℝ) /
      ((x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ)))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hss := ArithmeticFunction.uniform_satheSelberg_squarefree_cardDistinctFactors
    (C := 1) one_pos (ε / 2) (half_pos hε)
  have hlog3 : Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  obtain ⟨X, hX⟩ := eventually_atTop.mp <| by
    filter_upwards [hss, hlog3.eventually_ge_atTop (m : ℝ)] with x hx hmx
    exact hx m hm (by linarith)
  exact ⟨X, fun x hx ↦ by rw [Real.dist_eq]; exact (hX x hx).trans_lt (half_lt_self hε)⟩

private lemma exists_card_omegaShell_le_of_tendsto {r : ℕ}
    (hlim : Tendsto (fun y : ℝ ↦ ((omegaShell r y).card : ℝ) /
      ((y / Real.log y) * (Real.log (Real.log y)) ^ (r - 1) / ((r - 1).factorial : ℝ)))
      atTop (𝓝 1)) :
    ∃ B : ℝ, 0 < B ∧ ∀ y : ℝ, 16 ≤ y →
      ((omegaShell r y).card : ℝ) ≤ B * (y / Real.log y) * (Real.log (Real.log y)) ^ (r - 1) := by
  obtain ⟨Y, hY⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  set Y₀ := max 16 Y
  have hlogY₀_pos : 0 < Real.log Y₀ :=
    (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le (le_max_left 16 Y))
  refine ⟨max 2 (Real.log Y₀), lt_of_lt_of_le two_pos (le_max_left _ _), fun y hy ↦ ?_⟩
  have hlog_pos : 0 < Real.log y := (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le hy)
  have hll_ge1 : 1 ≤ Real.log (Real.log y) := (one_lt_log_log_of_sixteen_le hy).le
  by_cases hle : Y₀ ≤ y
  · have hdist := hY y ((le_max_right 16 Y).trans hle)
    rw [Real.dist_eq] at hdist
    have hratio : ((omegaShell r y).card : ℝ) /
        ((y / Real.log y) * (Real.log (Real.log y)) ^ (r - 1) / ((r - 1).factorial : ℝ)) ≤ 2 := by
      linarith [(abs_lt.mp hdist).2]
    have hmul := (div_le_iff₀ (landau_main_pos r hy)).mp hratio
    have hfac1 : (1 : ℝ) ≤ ((r - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r - 1)
    have hdiv_le := div_le_self (a := (y / Real.log y) * (Real.log (Real.log y)) ^ (r - 1))
      (by positivity) hfac1
    calc ((omegaShell r y).card : ℝ)
        ≤ 2 * ((y / Real.log y) * (Real.log (Real.log y)) ^ (r - 1)) :=
          hmul.trans (mul_le_mul_of_nonneg_left hdiv_le zero_le_two)
      _ ≤ max 2 (Real.log Y₀) * (y / Real.log y) * (Real.log (Real.log y)) ^ (r - 1) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hle
    calc ((omegaShell r y).card : ℝ)
        ≤ Real.log y * (y / Real.log y) := by
          rw [mul_div_cancel₀ _ hlog_pos.ne']; exact card_omegaShell_le_self r (by linarith)
      _ ≤ max 2 (Real.log Y₀) * (y / Real.log y) := mul_le_mul_of_nonneg_right
          ((Real.log_le_log (by linarith) hle.le).trans (le_max_right _ _)) (by positivity)
      _ ≤ max 2 (Real.log Y₀) * (y / Real.log y) * (Real.log (Real.log y)) ^ (r - 1) :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ hll_ge1)

private lemma powerful_small_primes_le {m : ℕ} {B : ℝ} (hB : 0 < B)
    (hrec : ∀ y : ℝ, 16 ≤ y →
      ((omegaShell (m - 2) y).card : ℝ) ≤
        B * (y / Real.log y) * (Real.log (Real.log y)) ^ (m - 3))
    {x : ℝ} (hx : 256 ≤ x) :
    ∑ p ∈ (Nat.primesLE ⌊√x⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ^ 2 ≤ √x),
        ((omegaShell (m - 2) (x / (p : ℝ) ^ 2)).card : ℝ) ≤
      4 * B * (x / Real.log x) * (Real.log (Real.log x)) ^ (m - 3) := by
  have hx_pos : 0 < x := by linarith
  have hsqrt_ge16 : 16 ≤ √x :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)).symm.trans_le
      (Real.sqrt_le_sqrt (by norm_num; linarith))
  have hlog_pos : 0 < Real.log x :=
    (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le (by linarith))
  have hll_pos : 0 < Real.log (Real.log x) :=
    zero_lt_one.trans (one_lt_log_log_of_sixteen_le (by linarith))
  set P_small : Finset ℕ := (Nat.primesLE ⌊√x⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ^ 2 ≤ √x)
  calc ∑ p ∈ P_small, ((omegaShell (m - 2) (x / (p : ℝ) ^ 2)).card : ℝ)
      ≤ ∑ p ∈ P_small,
          (2 * B * (x / Real.log x) * (Real.log (Real.log x)) ^ (m - 3)) * ((p : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rw [Finset.mem_filter] at hp
        have hp2_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp.1).two_le
          nlinarith
        have hy_ge_sqrt : √x ≤ x / (p : ℝ) ^ 2 := by
          rw [le_div_iff₀ (by linarith)]
          exact (mul_le_mul_of_nonneg_left hp.2 (Real.sqrt_nonneg x)).trans_eq
            (Real.mul_self_sqrt hx_pos.le)
        have hy_ge16 : 16 ≤ x / (p : ℝ) ^ 2 := hsqrt_ge16.trans hy_ge_sqrt
        have hlog_y_ge : Real.log x / 2 ≤ Real.log (x / (p : ℝ) ^ 2) := by
          rw [← Real.log_sqrt hx_pos.le]; exact Real.log_le_log (by linarith) hy_ge_sqrt
        have hll_y_le : Real.log (Real.log (x / (p : ℝ) ^ 2)) ≤ Real.log (Real.log x) :=
          Real.log_le_log (by linarith)
            (Real.log_le_log (by linarith) (div_le_self hx_pos.le hp2_ge1))
        have hll_y_nn : 0 ≤ Real.log (Real.log (x / (p : ℝ) ^ 2)) :=
          zero_le_one.trans (one_lt_log_log_of_sixteen_le hy_ge16).le
        calc ((omegaShell (m - 2) (x / (p : ℝ) ^ 2)).card : ℝ)
            ≤ B * ((x / (p : ℝ) ^ 2) / Real.log (x / (p : ℝ) ^ 2)) *
                (Real.log (Real.log (x / (p : ℝ) ^ 2))) ^ (m - 3) := hrec _ hy_ge16
          _ ≤ B * ((x / (p : ℝ) ^ 2) / (Real.log x / 2)) * (Real.log (Real.log x)) ^ (m - 3) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_y_ge) hB.le)
                (pow_le_pow_left₀ hll_y_nn hll_y_le _) (pow_nonneg hll_y_nn _) (by positivity)
          _ = (2 * B * (x / Real.log x) * (Real.log (Real.log x)) ^ (m - 3)) * ((p : ℝ) ^ 2)⁻¹ := by
              ring
    _ = (2 * B * (x / Real.log x) * (Real.log (Real.log x)) ^ (m - 3)) *
          ∑ p ∈ P_small, ((p : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * B * (x / Real.log x) * (Real.log (Real.log x)) ^ (m - 3)) * 2 :=
        mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
            positivity).trans (ArithmeticFunction.sum_primesLE_inv_sq_le_two ⌊√x⌋₊)) (by positivity)
    _ = 4 * B * (x / Real.log x) * (Real.log (Real.log x)) ^ (m - 3) := by ring

private lemma powerful_large_primes_le (m : ℕ) {x : ℝ} (hx : 256 ≤ x) :
    ∑ p ∈ (Nat.primesLE ⌊√x⌋₊).filter (fun p : ℕ ↦ ¬(p : ℝ) ^ 2 ≤ √x),
        ((omegaShell (m - 2) (x / (p : ℝ) ^ 2)).card : ℝ) ≤ 2 * x / √(√x) := by
  have hx_pos : 0 < x := by linarith
  have hsqrt_ge16 : 16 ≤ √x :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)).symm.trans_le
      (Real.sqrt_le_sqrt (by norm_num; linarith))
  have hqsqrt_ge4 : 4 ≤ √(√x) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm.trans_le
      (Real.sqrt_le_sqrt (by norm_num; linarith))
  set P_large : Finset ℕ := (Nat.primesLE ⌊√x⌋₊).filter (fun p : ℕ ↦ ¬(p : ℝ) ^ 2 ≤ √x)
  set K := ⌊√(√x)⌋₊ + 1
  have hK_ge2 : 2 ≤ K := by have : 4 ≤ ⌊√(√x)⌋₊ := Nat.le_floor hqsqrt_ge4; omega
  have hsub_Icc : P_large ⊆ Finset.Icc K ⌊√x⌋₊ := fun p hp ↦ by
    rw [Finset.mem_filter, Nat.mem_primesLE] at hp
    have hq_lt : √(√x) < (p : ℝ) :=
      (Real.sqrt_lt_sqrt (Real.sqrt_nonneg x) (lt_of_not_ge hp.2)).trans_eq
        (Real.sqrt_sq (Nat.cast_nonneg p))
    have hfl_lt : ⌊√(√x)⌋₊ < p := by
      exact_mod_cast (Nat.floor_le (Real.sqrt_nonneg _)).trans_lt hq_lt
    exact Finset.mem_Icc.mpr ⟨by omega, hp.1.1⟩
  have hinv_le : ((K : ℝ) - 1)⁻¹ ≤ 2 / √(√x) := by
    have hfl := Nat.sub_one_lt_floor (√(√x))
    have hKe : (K : ℝ) - 1 = (⌊√(√x)⌋₊ : ℝ) := by simp [K]
    exact (inv_anti₀ (by positivity) (by linarith : √(√x) / 2 ≤ (K : ℝ) - 1)).trans_eq (inv_div _ _)
  calc ∑ p ∈ P_large, ((omegaShell (m - 2) (x / (p : ℝ) ^ 2)).card : ℝ)
      ≤ ∑ p ∈ P_large, x * ((p : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum fun _ _ ↦
        (card_omegaShell_le_self (m - 2) (by positivity)).trans_eq (div_eq_mul_inv _ _)
    _ = x * ∑ p ∈ P_large, ((p : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ x * (2 / √(√x)) := mul_le_mul_of_nonneg_left
        (((Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity).trans
          (sum_Icc_inv_sq_le hK_ge2)).trans hinv_le) hx_pos.le
    _ = 2 * x / √(√x) := by ring

private lemma powerful_sum_bound_ge_three {m : ℕ} (hm : 3 ≤ m) {B : ℝ} (hB : 0 < B)
    (hrec : ∀ y : ℝ, 16 ≤ y →
      ((omegaShell (m - 2) y).card : ℝ) ≤
        B * (y / Real.log y) * (Real.log (Real.log y)) ^ (m - 3))
    {x : ℝ} (hx : 256 ≤ x) :
    (((omegaShell m x).card : ℝ) -
        (ArithmeticFunction.squarefreeCardDistinctFactorsCount m x : ℝ)) /
        ((x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ)) ≤
      4 * B * ((m - 1).factorial : ℝ) * ((Real.log (Real.log x)) ^ 2)⁻¹ +
        2 * ((m - 1).factorial : ℝ) * (Real.log x / √(√x)) := by
  have hx16 : 16 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le hx16)
  have hll_gt1 : 1 < Real.log (Real.log x) := one_lt_log_log_of_sixteen_le hx16
  have hll_pos : 0 < Real.log (Real.log x) := zero_lt_one.trans hll_gt1
  have hfac_pos : (0 : ℝ) < ((m - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  set L : ℝ := (x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ)
  have hdiff_le : ((omegaShell m x).card : ℝ) -
      (ArithmeticFunction.squarefreeCardDistinctFactorsCount m x : ℝ) ≤
      4 * B * (x / Real.log x) * (Real.log (Real.log x)) ^ (m - 3) + 2 * x / √(√x) := by
    have hcast : (((omegaShell m x).card -
        ArithmeticFunction.squarefreeCardDistinctFactorsCount m x : ℕ) : ℝ) ≤
        ∑ p ∈ Nat.primesLE ⌊√x⌋₊, ((omegaShell (m - 2) (x / (p : ℝ) ^ 2)).card : ℝ) := by
      exact_mod_cast card_omegaShell_sub_squarefreeCardDistinctFactorsCount_le m x
    rw [Nat.cast_sub (squarefreeCardDistinctFactorsCount_le_card_omegaShell m x),
      ← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ ↦ (p : ℝ) ^ 2 ≤ √x)] at hcast
    linarith [powerful_small_primes_le hB hrec hx, powerful_large_primes_le m hx]
  have hsmall_div : (4 * B * (x / Real.log x) * (Real.log (Real.log x)) ^ (m - 3)) / L =
      4 * B * ((m - 1).factorial : ℝ) * ((Real.log (Real.log x)) ^ 2)⁻¹ := by
    have hpow : (Real.log (Real.log x)) ^ (m - 1) =
        (Real.log (Real.log x)) ^ (m - 3) * (Real.log (Real.log x)) ^ 2 := by
      rw [← pow_add, show (m - 3) + 2 = m - 1 by omega]
    dsimp only [L]; rw [hpow]; field_simp [hx_pos.ne', hlog_pos.ne', hll_pos.ne', hfac_pos.ne']
  have hlarge_div : (2 * x / √(√x)) / L ≤ 2 * ((m - 1).factorial : ℝ) * (Real.log x / √(√x)) := by
    have hL_ge : (x / Real.log x) / ((m - 1).factorial : ℝ) ≤ L :=
      div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hll_gt1.le)) hfac_pos.le
    calc (2 * x / √(√x)) / L
        ≤ (2 * x / √(√x)) / ((x / Real.log x) / ((m - 1).factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hL_ge
      _ = 2 * ((m - 1).factorial : ℝ) * (Real.log x / √(√x)) := by
          have hqs_pos : 0 < √(√x) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos)
          field_simp [hx_pos.ne', hlog_pos.ne', hfac_pos.ne', hqs_pos.ne']
  calc (((omegaShell m x).card : ℝ) -
          (ArithmeticFunction.squarefreeCardDistinctFactorsCount m x : ℝ)) / L
      ≤ (4 * B * (x / Real.log x) * (Real.log (Real.log x)) ^ (m - 3) + 2 * x / √(√x)) / L :=
        div_le_div_of_nonneg_right hdiff_le (landau_main_pos m hx16).le
    _ = (4 * B * (x / Real.log x) * (Real.log (Real.log x)) ^ (m - 3)) / L + (2 * x / √(√x)) / L :=
        add_div _ _ _
    _ ≤ 4 * B * ((m - 1).factorial : ℝ) * ((Real.log (Real.log x)) ^ 2)⁻¹ +
          2 * ((m - 1).factorial : ℝ) * (Real.log x / √(√x)) := by linarith [hsmall_div, hlarge_div]

private lemma powerful_sum_bound_two {x : ℝ} (hx : 16 ≤ x) :
    (((omegaShell 2 x).card : ℝ) -
        (ArithmeticFunction.squarefreeCardDistinctFactorsCount 2 x : ℝ)) /
        ((x / Real.log x) * (Real.log (Real.log x)) ^ (2 - 1) / ((2 - 1).factorial : ℝ)) ≤
      Real.log x / √x := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le hx)
  have hdiff_nat :
      (omegaShell 2 x).card - ArithmeticFunction.squarefreeCardDistinctFactorsCount 2 x ≤ ⌊√x⌋₊ :=
    (card_omegaShell_sub_squarefreeCardDistinctFactorsCount_le 2 x).trans <|
      (Finset.sum_le_sum fun p _ ↦ by
        rcases le_or_gt 1 (x / (p : ℝ) ^ 2) with hy | hy
        · rw [omegaShell_zero hy, Finset.card_singleton]
        · rw [omegaShell_of_lt_one hy, Finset.card_empty]; exact zero_le_one).trans <| by
        simpa only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel] using
          Finset.card_le_card fun p hp ↦
            Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, (Nat.mem_primesLE.mp hp).1⟩
  have hnum_le : ((omegaShell 2 x).card : ℝ) -
      (ArithmeticFunction.squarefreeCardDistinctFactorsCount 2 x : ℝ) ≤ √x := by
    rw [← Nat.cast_sub (squarefreeCardDistinctFactorsCount_le_card_omegaShell 2 x)]
    exact (Nat.cast_le.mpr hdiff_nat).trans (Nat.floor_le (Real.sqrt_nonneg x))
  have hden_ge : x / Real.log x ≤
      (x / Real.log x) * (Real.log (Real.log x)) ^ (2 - 1) / ((2 - 1).factorial : ℝ) := by
    simp only [Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact le_mul_of_one_le_right (by positivity) (one_lt_log_log_of_sixteen_le hx).le
  calc (((omegaShell 2 x).card : ℝ) -
          (ArithmeticFunction.squarefreeCardDistinctFactorsCount 2 x : ℝ)) /
          ((x / Real.log x) * (Real.log (Real.log x)) ^ (2 - 1) / ((2 - 1).factorial : ℝ))
      ≤ √x / (x / Real.log x) := div_le_div₀ (Real.sqrt_nonneg x) hnum_le (by positivity) hden_ge
    _ = Real.log x / √x := by
        rw [div_div_eq_mul_div, div_eq_div_iff hx_pos.ne' (Real.sqrt_pos.mpr hx_pos).ne']
        nlinarith [Real.mul_self_sqrt hx_pos.le]

/-- **Landau's fixed-$m$ counting asymptotic:** for every fixed integer `m ≥ 1`,
$|N_\Omega(m, x)| / \bigl(\frac{x}{\log x}\frac{(\log\log x)^{m - 1}}{(m - 1)!}\bigr) \to 1$
as $x \to \infty$. -/
theorem tendsto_card_omegaShell_div_landau {m : ℕ} (hm : 1 ≤ m) :
    Tendsto
      (fun x : ℝ ↦
        ((omegaShell m x).card : ℝ) /
          ((x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ)))
      atTop (𝓝 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hsqf := tendsto_squarefreeCardDistinctFactorsCount_div_landau hm
    by_cases hm1 : m = 1
    · subst hm1; simpa only [card_omegaShell_one_eq_squarefreeCardDistinctFactorsCount] using hsqf
    · have hnn : ∀ᶠ x : ℝ in atTop,
          0 ≤ (((omegaShell m x).card : ℝ) -
              (ArithmeticFunction.squarefreeCardDistinctFactorsCount m x : ℝ)) /
              ((x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) /
                ((m - 1).factorial : ℝ)) :=
        (eventually_ge_atTop (16 : ℝ)).mono fun x hx ↦ div_nonneg (sub_nonneg.mpr <| by
          exact_mod_cast squarefreeCardDistinctFactorsCount_le_card_omegaShell m x)
          (landau_main_pos m hx).le
      have hdiff_zero : Tendsto (fun x : ℝ ↦ (((omegaShell m x).card : ℝ) -
            (ArithmeticFunction.squarefreeCardDistinctFactorsCount m x : ℝ)) /
            ((x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ)))
          atTop (𝓝 0) := by
        by_cases hm2 : m = 2
        · subst hm2
          exact squeeze_zero' hnn
            ((eventually_ge_atTop (16 : ℝ)).mono fun _ hx ↦ powerful_sum_bound_two hx)
            tendsto_log_div_sqrt_zero
        · have hm3 : 3 ≤ m := by omega
          obtain ⟨B, hB, hrec⟩ := exists_card_omegaShell_le_of_tendsto
            (ih (m - 2) (by omega) (by omega))
          have hinv_ll_sq : Tendsto (fun x : ℝ ↦ ((Real.log (Real.log x)) ^ 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
              (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
          have hbound_zero : Tendsto (fun x : ℝ ↦
              4 * B * ((m - 1).factorial : ℝ) * ((Real.log (Real.log x)) ^ 2)⁻¹ +
                2 * ((m - 1).factorial : ℝ) * (Real.log x / √(√x))) atTop (𝓝 0) := by
            simpa only [mul_zero, add_zero] using
              (hinv_ll_sq.const_mul (4 * B * ((m - 1).factorial : ℝ))).add
                (tendsto_log_div_sqrt_sqrt_zero.const_mul (2 * ((m - 1).factorial : ℝ)))
          exact squeeze_zero' hnn
            ((eventually_ge_atTop (256 : ℝ)).mono fun _ hx ↦
              powerful_sum_bound_ge_three hm3 hB hrec hx) hbound_zero
      have hadd := hsqf.add hdiff_zero; rw [add_zero] at hadd
      exact hadd.congr fun _ ↦ by rw [← add_div, add_sub_cancel]

/-- Asymptotic equivalence formulation of Landau's fixed-$m$ counting theorem for `omegaShell m x`.
-/
theorem card_omegaShell_isEquivalent_landau {m : ℕ} (hm : 1 ≤ m) :
    (fun x : ℝ ↦ ((omegaShell m x).card : ℝ)) ~[atTop]
      fun x : ℝ ↦
        (x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ) :=
  (Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_ge_atTop (16 : ℝ)).mono fun _ hx ↦ (landau_main_pos m hx).ne')).mpr
    (tendsto_card_omegaShell_div_landau hm)

/-- Explicit two-sided fixed-$m$ counting bounds for `omegaShell m x` from a threshold `x₀ ≥ 16`.
-/
theorem card_omegaShell_bounds_of_fixed_m {m : ℕ} (hm : 1 ≤ m) :
    ∃ x₀ c₁ c₂ : ℝ, 16 ≤ x₀ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x : ℝ, x₀ ≤ x →
      c₁ * ((x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ)) ≤
        ((omegaShell m x).card : ℝ) ∧
      ((omegaShell m x).card : ℝ) ≤
        c₂ * ((x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
  obtain ⟨X, hX⟩ := Metric.tendsto_atTop.mp (tendsto_card_omegaShell_div_landau hm) (1 / 2)
    (by norm_num)
  refine ⟨max 16 X, 1 / 2, 3 / 2, le_max_left _ _, by norm_num, by norm_num, fun x hx ↦ ?_⟩
  have hL_pos := landau_main_pos m ((le_max_left 16 X).trans hx)
  have hdist := hX x ((le_max_right 16 X).trans hx)
  rw [Real.dist_eq, abs_lt] at hdist
  exact ⟨(le_div_iff₀ hL_pos).mp (by linarith), (div_le_iff₀ hL_pos).mp (by linarith)⟩

/-! ### 3. Fixed-$m$ Two-Sided Steinhaus Shell Growth -/

/-- **Quantitative fixed-$m$ Steinhaus shell bounds:** for every `m ≥ 1`, every
$c_1 < 2^{-m / 2}$, and every $c_2 > 1$, `steinhausFirstMoment (omegaShell m x)` eventually lies
between $c_1$ and $c_2$ times $\sqrt{\frac{x}{\log x}\frac{(\log\log x)^{m - 1}}{(m - 1)!}}$. -/
theorem eventually_steinhausFirstMoment_omegaShell_bounds {m : ℕ} (hm : 1 ≤ m) {c₁ c₂ : ℝ}
    (hc₁ : c₁ < (2 : ℝ) ^ (-(m : ℝ) / 2)) (hc₂ : 1 < c₂) :
    ∀ᶠ x : ℝ in atTop,
      c₁ * √((x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ)) ≤
        steinhausFirstMoment (omegaShell m x) ∧
      steinhausFirstMoment (omegaShell m x) ≤
        c₂ * √((x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
  have hsqrt_lim : Tendsto (fun x : ℝ ↦ √((omegaShell m x).card : ℝ) /
      √((x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ)))
      atTop (𝓝 1) := by
    have hcomp := (Real.continuous_sqrt.tendsto 1).comp (tendsto_card_omegaShell_div_landau hm)
    rw [Real.sqrt_one] at hcomp
    exact hcomp.congr' <| (eventually_ge_atTop (16 : ℝ)).mono fun _ _ ↦
      Real.sqrt_div (Nat.cast_nonneg _) _
  have hlow_ev := by
    have hmul := hsqrt_lim.const_mul ((2 : ℝ) ^ (-(m : ℝ) / 2)); rw [mul_one] at hmul
    exact hmul.eventually (eventually_gt_nhds hc₁)
  filter_upwards [eventually_ge_atTop (16 : ℝ), hlow_ev,
    hsqrt_lim.eventually (eventually_lt_nhds hc₂)] with x hx hlo hhi
  have hsqrt_pos := Real.sqrt_pos.mpr (landau_main_pos m hx)
  have hweiss := steinhausFirstMoment_bounds_of_cardFactors_le (m := m) (J := omegaShell m x)
    (fun _ hn ↦ (mem_omegaShell.mp hn).1) (fun _ hn ↦ (mem_omegaShell.mp hn).2.2.le)
  refine ⟨?_, hweiss.2.trans ((div_le_iff₀ hsqrt_pos).mp hhi.le)⟩
  have h1 := mul_le_mul_of_nonneg_right hlo.le hsqrt_pos.le
  rw [mul_assoc, div_mul_cancel₀ _ hsqrt_pos.ne'] at h1
  exact h1.trans hweiss.1

/-- **Fixed-$m$ two-sided Steinhaus shell growth:** for every integer `m ≥ 1`, there exist
`x₀ ≥ 16` and constants `0 < c₁ ≤ c₂` such that for all `x ≥ x₀`,
$c_1 \sqrt{\frac{x}{\log x}\frac{(\log\log x)^{m - 1}}{(m - 1)!}} \le M_1(N_\Omega(m, x)) \le
c_2 \sqrt{\frac{x}{\log x}\frac{(\log\log x)^{m - 1}}{(m - 1)!}}$. -/
theorem steinhausFirstMoment_omegaShell_fixed_m_bounds {m : ℕ} (hm : 1 ≤ m) :
    ∃ x₀ c₁ c₂ : ℝ, 16 ≤ x₀ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x : ℝ, x₀ ≤ x →
      c₁ * √((x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ)) ≤
        steinhausFirstMoment (omegaShell m x) ∧
      steinhausFirstMoment (omegaShell m x) ≤
        c₂ * √((x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
  set c₁ : ℝ := (2 : ℝ) ^ (-(m : ℝ) / 2) / 2
  have hpow_pos : 0 < (2 : ℝ) ^ (-(m : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
  have hpow_le1 : (2 : ℝ) ^ (-(m : ℝ) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) zero_le_two)
  obtain ⟨X, hX⟩ := eventually_atTop.mp <| eventually_steinhausFirstMoment_omegaShell_bounds hm
    (c₁ := c₁) (c₂ := 2) (by dsimp [c₁]; linarith) one_lt_two
  exact ⟨max 16 X, c₁, 2, le_max_left _ _, by dsimp [c₁]; linarith, by dsimp [c₁]; linarith,
    fun x hx ↦ hX x ((le_max_right 16 X).trans hx)⟩

/-- Upper `IsBigO` bound for `steinhausFirstMoment (omegaShell m x)` at fixed `m ≥ 1`. -/
theorem steinhausFirstMoment_omegaShell_isBigO {m : ℕ} (hm : 1 ≤ m) :
    (fun x : ℝ ↦ steinhausFirstMoment (omegaShell m x)) =O[atTop]
      fun x : ℝ ↦
        √((x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
  obtain ⟨x₀, _, c₂, _, _, _, hbounds⟩ := steinhausFirstMoment_omegaShell_fixed_m_bounds hm
  refine Asymptotics.IsBigO.of_bound c₂ <| (eventually_ge_atTop x₀).mono fun x hx ↦ ?_
  rw [Real.norm_of_nonneg (steinhausFirstMoment_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (hbounds x hx).2

/-- Lower `IsBigO` bound showing the Landau square-root scale is dominated by
`steinhausFirstMoment (omegaShell m x)` at fixed `m ≥ 1`. -/
theorem landau_sqrt_isBigO_steinhausFirstMoment_omegaShell {m : ℕ} (hm : 1 ≤ m) :
    (fun x : ℝ ↦
        √((x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ)))
      =O[atTop]
      fun x : ℝ ↦ steinhausFirstMoment (omegaShell m x) := by
  obtain ⟨x₀, c₁, _, _, hc₁, _, hbounds⟩ := steinhausFirstMoment_omegaShell_fixed_m_bounds hm
  refine Asymptotics.IsBigO.of_bound c₁⁻¹ <| (eventually_ge_atTop x₀).mono fun x hx ↦ ?_
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (steinhausFirstMoment_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_left (hbounds x hx).1 (inv_nonneg.mpr hc₁.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul] at h1

/-! ### 4. Exact Prime-Shell Identity ($m = 1$) and $\frac{\sqrt{\pi}}{2}$ Limit -/

private lemma sum_torusAnalyticL1Sphere_one (r : ℕ) (z : Fin r → Circle) :
    ∑ α ∈ torusAnalyticL1Sphere 1 r, ∏ j : Fin r, (z j : ℂ) ^ (α j) = ∑ j : Fin r, (z j : ℂ) := by
  let e : Fin r → (Fin r → ℤ) := fun i j ↦ if j = i then 1 else 0
  symm; refine Finset.sum_bij (fun i _ ↦ e i) ?_ ?_ ?_ ?_
  · intro i _
    rw [mem_torusAnalyticL1Sphere_iff_natAbs]
    exact ⟨fun j ↦ by dsimp only [e]; split_ifs <;> norm_num, by
      rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [e, hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [e]⟩
  · intro i₁ _ i₂ _ heq
    have h1 := congrFun heq i₁; dsimp only [e] at h1; by_contra hne; simp [hne] at h1
  · intro α hα
    obtain ⟨hpos, hsum⟩ := mem_torusAnalyticL1Sphere_iff_natAbs.mp hα
    obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : Fin r, α i₀ ≠ 0 := by
      by_contra hall; push Not at hall; simp [hall] at hsum
    have hi₀_ge : 1 ≤ (α i₀).natAbs := Int.natAbs_pos.mpr hi₀_ne
    refine ⟨i₀, Finset.mem_univ i₀, funext fun j ↦ ?_⟩
    dsimp only [e]; split_ifs with hj
    · subst hj
      have := Finset.single_le_sum (f := fun k : Fin r ↦ (α k).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have := hpos j; omega
    · have : (α j).natAbs + (α i₀).natAbs ≤ ∑ k : Fin r, (α k).natAbs := by
        simpa only [Finset.sum_pair hj] using Finset.sum_le_sum_of_subset
          (f := fun k : Fin r ↦ (α k).natAbs) (Finset.subset_univ ({j, i₀} : Finset (Fin r)))
      exact (Int.natAbs_eq_zero.mp (by omega)).symm
  · intro i _; symm
    rw [Finset.prod_eq_single i (fun _ _ hji ↦ by simp [e, hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [e]

/-- **Exact finite-$x$ prime-shell identity:** for every real `x`, the Steinhaus first moment of
the prime shell `omegaShell 1 x` coincides with the complex Banach-space projection constant of
$\ell_1^{\pi(\lfloor x \rfloor)}(\mathbb{C})$. -/
theorem steinhausFirstMoment_omegaShell_one_eq_projectionConstant_piLp_one (x : ℝ) :
    steinhausFirstMoment (omegaShell 1 x) =
      (NormedSpace.projectionConstant ℂ
        (PiLp 1 (fun _ : Fin (Nat.primeCounting ⌊x⌋₊) ↦ ℂ))).toReal := by
  set r := Nat.primeCounting ⌊x⌋₊
  have hJ : ∀ n ∈ omegaShell 1 x, 1 ≤ n := fun _ hn ↦ (mem_omegaShell.mp hn).1
  have hr : ∀ n ∈ omegaShell 1 x, ∀ k ≥ r, primeExpFinsupp n k = 0 := fun _ hn _ hk ↦ by
    rw [omegaShell_def, Finset.mem_filter, Finset.mem_Icc] at hn
    exact primeExpFinsupp_eq_zero_of_le hn.1.2 hk
  rw [steinhausFirstMoment_eq_torus_integral hJ hr, image_truncExpVec_omegaShell_one x]
  have hint : (∫ z : Fin r → Circle,
        ‖∑ α ∈ torusAnalyticL1Sphere 1 r, ∏ j : Fin r, (z j : ℂ) ^ (α j)‖
          ∂TauCeti.haarProb (Fin r → Circle)) =
      ∫ z : Fin r → Circle, ‖∑ j : Fin r, (z j : ℂ)‖ ∂TauCeti.haarProb (Fin r → Circle) :=
    integral_congr_ae <| Eventually.of_forall fun z ↦ by
      dsimp only; rw [sum_torusAnalyticL1Sphere_one r z]
  rw [hint, Circle.integral_norm_sum_coe_eq_integral_besselJ_zero_pow r,
    ← PontryaginDual.toReal_projectionConstant_piLp_one_complex r]

/-- **Exact prime-shell asymptotic normalized by $\sqrt{\pi(\lfloor x \rfloor)}$:**
$M_1(N_\Omega(1, x)) / \sqrt{\pi(\lfloor x \rfloor)} \to \frac{\sqrt{\pi}}{2}$ as $x \to \infty$. -/
theorem tendsto_steinhausFirstMoment_omegaShell_one_div_sqrt_primeCounting :
    Tendsto (fun x : ℝ ↦ steinhausFirstMoment (omegaShell 1 x) / √(Nat.primeCounting ⌊x⌋₊ : ℝ))
      atTop (𝓝 (√Real.pi / 2)) := by
  have hpi : Tendsto (fun x : ℝ ↦ Nat.primeCounting ⌊x⌋₊) atTop atTop :=
    Nat.tendsto_primeCounting.comp <|
      tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ), fun _ hx ↦ Nat.le_floor hx⟩
  simpa only [Function.comp_def,
      ← steinhausFirstMoment_omegaShell_one_eq_projectionConstant_piLp_one] using
    PontryaginDual.tendsto_toReal_projectionConstant_piLp_one_complex_div_sqrt.comp hpi

/-- **Exact prime-shell asymptotic normalized by $\sqrt{x / \log x}$:**
$M_1(N_\Omega(1, x)) / \sqrt{x / \log x} \to \frac{\sqrt{\pi}}{2}$ as $x \to \infty$. -/
theorem tendsto_steinhausFirstMoment_omegaShell_one_div_sqrt_div_log :
    Tendsto (fun x : ℝ ↦ steinhausFirstMoment (omegaShell 1 x) / √(x / Real.log x))
      atTop (𝓝 (√Real.pi / 2)) := by
  have hratio : Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one <| (eventually_ge_atTop (3 : ℝ)).mono fun x hx ↦ by
      have : 0 < Real.log x := Real.log_pos (by linarith); positivity).mp
      ArithmeticFunction.primeCounting_floor_isEquivalent_div_log
  have hsqrt_ratio :
      Tendsto (fun x : ℝ ↦ √((Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hratio
  have hprod := tendsto_steinhausFirstMoment_omegaShell_one_div_sqrt_primeCounting.mul hsqrt_ratio
  rw [mul_one] at hprod
  refine hprod.congr' <| (eventually_ge_atTop (3 : ℝ)).mono fun x hx ↦ ?_
  have hpc_pos : 0 < (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    have : 1 ≤ Nat.primeCounting ⌊x⌋₊ := nthPrime_le_iff_lt_primeCounting.mp (by
      rw [nthPrime_zero]; exact Nat.le_floor (by norm_num; linarith))
    exact_mod_cast this
  rw [Real.sqrt_div (Nat.cast_nonneg _), mul_div_assoc',
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hpc_pos).ne']

/-! ### 5. Concrete Non-Vacuity Witnesses -/

/-- Concrete evaluation `omegaShell 2 6 = {4, 6}`, showing that prime squares (`4 = 2^2`) enter the
homogeneous $\Omega$-shell alongside squarefree semiprimes (`6 = 2 * 3`). -/
theorem omegaShell_two_six : omegaShell 2 6 = {4, 6} := by
  have h1 : ArithmeticFunction.cardFactors 1 = 0 := by simp
  have h2 := ArithmeticFunction.cardFactors_apply_prime Nat.prime_two
  have h3 := ArithmeticFunction.cardFactors_apply_prime Nat.prime_three
  have h4 : ArithmeticFunction.cardFactors 4 = 2 := by
    simpa only [show (4 : ℕ) = 2 ^ 2 by norm_num] using
      ArithmeticFunction.cardFactors_apply_prime_pow (k := 2) Nat.prime_two
  have h5 := ArithmeticFunction.cardFactors_apply_prime (p := 5) (by decide)
  have h6 : ArithmeticFunction.cardFactors 6 = 2 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num,
      ArithmeticFunction.cardFactors_mul (by decide) (by decide), h2, h3]
  ext n; rw [omegaShell_def, Finset.mem_filter, Finset.mem_Icc, show ⌊(6 : ℝ)⌋₊ = 6 by norm_num,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨⟨hn1, hn6⟩, hΩ⟩ ↦ by interval_cases n <;> simp_all,
    by rintro (rfl | rfl) <;> simp_all⟩

/-- Concrete non-vacuity witness: `(omegaShell 2 6).card = 2`. -/
theorem card_omegaShell_two_six : (omegaShell 2 6).card = 2 := by rw [omegaShell_two_six]; decide

/-- Concrete non-vacuity witness: `ArithmeticFunction.squarefreeCardDistinctFactorsCount 2 6 = 1`
(counting only `6`). -/
theorem squarefreeCardDistinctFactorsCount_two_six :
    ArithmeticFunction.squarefreeCardDistinctFactorsCount 2 6 = 1 := by
  have h1 : ArithmeticFunction.cardDistinctFactors 1 = 0 := by simp
  have h2 := ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_two
  have h3 := ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_three
  have h4 : ArithmeticFunction.cardDistinctFactors 4 = 1 := by
    simpa only [show (4 : ℕ) = 2 ^ 2 by norm_num] using
      ArithmeticFunction.cardDistinctFactors_apply_prime_pow (p := 2) (k := 2)
        Nat.prime_two (by decide)
  have h5 := ArithmeticFunction.cardDistinctFactors_apply_prime (p := 5) (by decide)
  have h6 : ArithmeticFunction.cardDistinctFactors 6 = 2 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num,
      ArithmeticFunction.cardDistinctFactors_mul (by decide), h2, h3]
  have hsq6 : Squarefree 6 := (Nat.squarefree_mul (m := 2) (n := 3) (by decide)).mpr
    ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  have hset : (Finset.Icc 1 6).filter
      (fun n ↦ Squarefree n ∧ ArithmeticFunction.cardDistinctFactors n = 2) = {6} := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hn1, hn6⟩, _, hω⟩ ↦ by interval_cases n <;> simp_all,
      by rintro rfl; exact ⟨⟨by decide, le_rfl⟩, hsq6, h6⟩⟩
  rw [ArithmeticFunction.squarefreeCardDistinctFactorsCount_def,
    show ⌊(6 : ℝ)⌋₊ = 6 by norm_num, hset, Finset.card_singleton]

/-- Separating witness showing that non-squarefree prime squares strictly enlarge `omegaShell 2 6`
relative to `ArithmeticFunction.squarefreeCardDistinctFactorsCount 2 6`. -/
theorem squarefreeCardDistinctFactorsCount_lt_card_omegaShell_two_six :
    ArithmeticFunction.squarefreeCardDistinctFactorsCount 2 6 < (omegaShell 2 6).card := by
  rw [squarefreeCardDistinctFactorsCount_two_six, card_omegaShell_two_six]; decide

end SteinhausMultiplicative

end

end
