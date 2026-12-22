module

public import PaperLib.Analysis.SpecialFunctions.BesselZero

import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import PaperLib.Analysis.SpecialFunctions.BesselNeumann.Bernstein
import PaperLib.Analysis.SpecialFunctions.BesselNeumann.SoninLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bessel Derivative Zeros, Sonin–Pólya Critical-Value and Turning-Point Bounds

This module develops the theory of positive zeros of the derivative `J_n'` of integer-order Bessel
functions of the first kind `Real.besselJ (n : ℝ)` and establishes sharp critical-value,
near-turning-point, and Lommel $L^2$ normalization bounds used in Neumann spectral geometry of the
unit disk:

1. **Positive zeros of `J_n'`** (`Real.besselJDerivNatZero`): strictly increasing enumeration
   `0 < j'_{n, 1} < j'_{n, 2} < ⋯` (0-indexed: `k = 0` is `j'_{n, 1}`), exhausting all positive
   roots of `deriv (Real.besselJ n)`, diverging to `∞`, satisfying `j'_{0, k} = j_{1, k + 1} > 1`,
   and `n < j'_{n, 1} < j_{n, 1}` for all `n ≥ 1`.
2. **Critical-value lower bound** (`Real.abs_besselJ_gt_inv_sqrt_pi_mul`,
   `Real.abs_besselJ_gt_inv_two_sqrt`): for any `n : ℕ` and positive root `a` of `J_n'` with
   `2 * n ≤ a`,
   $$|J_n(a)| > \frac{1}{\sqrt{\pi a}} > \frac{1}{2\sqrt{a}},$$
   proved via monotonicity of the Sonin energy `u_n^2 + (u_n')^2 / q_n` (for `n ≥ 1`) and
   `q_0 u_0^2 + (u_0')^2` (for `n = 0`) toward the exact limit `2 / π`.
3. **Global maximum and near-turning-point integral bound**
   (`Real.abs_besselJ_le_abs_besselJ_first_deriv_zero`, `Real.iSup_abs_besselJ_eq_first_deriv_zero`,
   `Real.sSup_abs_besselJ_Icc_eq_first_deriv_zero`, `Real.integral_mul_besselJ_sq_ge`): for `n ≥ 1`,
   `|J_n|` attains its global maximum on `ℝ` (and on `[0, a]` for every positive root `a` of `J_n'`)
   at the first positive critical point `j'_{n, 1}`, and Bernstein's inequality yields
   $$\int_0^a x\,J_n(x)^2\,dx \ge \frac{n}{4} \Bigl(\sup_{x \in [0, a]} |J_n(x)|\Bigr)^2.$$
4. **Lommel $L^2$ normalization identity** (`Real.integral_mul_besselJ_natCast_sq`,
   `Real.integral_mul_besselJ_sq_of_deriv_eq_zero`): exact primitive and rescaled integral
   $$\int_0^1 r\,J_n(a r)^2\,dr = \frac{1}{2}\Bigl(1 - \frac{n^2}{a^2}\Bigr) J_n(a)^2$$
   at every positive critical point `a` of `J_n'`.
5. **Non-vacuity and sharpness witnesses**: concrete active witnesses at `n = 0` and `n = 1` and
   `⨆ x : ℝ, |J_0(x)| = 1 = J_0(0)` contrasting `n = 0` with `n ≥ 1`.

## Main declarations

* `Real.besselJDerivNatZero`, `Real.besselJDerivNatZero_def`, `Real.besselJDerivNatZero_zero`,
  `Real.besselJDerivNatZero_succ`, `Real.strictMono_besselJDerivNatZero`,
  `Real.besselJDerivNatZero_pos`, `Real.deriv_besselJ_besselJDerivNatZero`,
  `Real.tendsto_besselJDerivNatZero_atTop`, `Real.besselJDerivNatZero_zero_eq_besselJNatZero`,
  `Real.one_lt_besselJDerivNatZero_zero`, `Real.natCast_lt_besselJDerivNatZero`,
  `Real.besselJDerivNatZero_zero_lt_besselJNatZero_one`,
  `Real.deriv_besselJ_natCast_eq_zero_iff_exists_besselJDerivNatZero`.
* `Real.abs_besselJ_gt_inv_sqrt_pi_mul`, `Real.abs_besselJ_gt_inv_two_sqrt`.
* `Real.abs_besselJ_le_abs_besselJ_first_deriv_zero`, `Real.iSup_abs_besselJ_eq_first_deriv_zero`,
  `Real.sSup_abs_besselJ_Icc_eq_first_deriv_zero`, `Real.integral_mul_besselJ_sq_ge`.
* `Real.integral_mul_besselJ_natCast_sq`, `Real.integral_mul_besselJ_sq_of_deriv_eq_zero`.
* `Real.iSup_abs_besselJ_zero_eq_one`, `Real.exists_besselJDerivNatZero_ge_two_mul`.

## References

* Xiang He, Renjin Jiang, Fanghua Lin, Zuoqin Wang, *New Qualitative and Quantitative Estimates
  for Neumann Eigenvalues toward Pólya's Conjecture*, arXiv:2610.19455 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology Real

namespace Real

/-! ### Isolation, existence, and enumeration of positive zeros of `J_n'` -/

private lemma continuous_deriv_besselJ_natCast (n : ℕ) : Continuous (deriv (besselJ (n : ℝ))) :=
  continuous_iff_continuousAt.mpr fun z ↦ (analyticAt_besselJ_natCast n z).deriv.continuousAt

private lemma eventually_deriv_besselJ_natCast_ne_zero (n : ℕ) (a : ℝ) :
    ∀ᶠ r in 𝓝[≠] a, deriv (besselJ (n : ℝ)) r ≠ 0 := by
  have han : AnalyticOnNhd ℝ (deriv (besselJ (n : ℝ))) univ := fun z _ ↦
    (analyticAt_besselJ_natCast n z).deriv
  refine (han a trivial).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hzero ↦ ?_
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hzero
  exact deriv_besselJ_besselJNatZero_ne_zero n le_rfl (heq (mem_univ _))

private lemma exists_deriv_besselJ_natCast_zero_gt (n : ℕ) (a : ℝ) :
    ∃ r : ℝ, a < r ∧ deriv (besselJ (n : ℝ)) r = 0 := by
  obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp (tendsto_besselJNatZero_atTop n)) (max a 0 + 1)
  have hm1 : max a 0 + 1 ≤ besselJNatZero n (m + 1) := hm (m + 1) (Nat.le_succ m)
  have hlt : besselJNatZero n (m + 1) < besselJNatZero n (m + 2) :=
    strictMono_besselJNatZero n (Nat.lt_succ_self (m + 1))
  obtain ⟨r, hr, hdr⟩ := exists_deriv_eq_zero hlt (continuous_besselJ_natCast n).continuousOn
    (by rw [besselJ_besselJNatZero n (by omega), besselJ_besselJNatZero n (by omega)])
  exact ⟨r, lt_of_le_of_lt (le_max_left a 0) (by linarith [hr.1]), hdr⟩

private lemma sInf_deriv_besselJ_natCast_gt_spec (n : ℕ) (a : ℝ) :
    a < sInf {r : ℝ | a < r ∧ deriv (besselJ (n : ℝ)) r = 0} ∧
      deriv (besselJ (n : ℝ)) (sInf {r : ℝ | a < r ∧ deriv (besselJ (n : ℝ)) r = 0}) = 0 := by
  let S : Set ℝ := {r : ℝ | a < r ∧ deriv (besselJ (n : ℝ)) r = 0}
  have hne : S.Nonempty := exists_deriv_besselJ_natCast_zero_gt n a
  have hclos : sInf S ∈ closure S := csInf_mem_closure hne ⟨a, fun _ hx ↦ hx.1.le⟩
  refine ⟨lt_of_le_of_ne (le_csInf hne fun _ hx ↦ hx.1.le) fun heq ↦ ?_,
    ((isClosed_eq (continuous_deriv_besselJ_natCast n) continuous_const).closure_subset_iff.mpr
      fun _ (hr : _ ∈ S) ↦ hr.2) hclos⟩
  rw [← heq, Metric.mem_closure_iff] at hclos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (eventually_deriv_besselJ_natCast_ne_zero n a))
  obtain ⟨y, hyS, hydist⟩ := hclos ε hε
  rw [dist_comm] at hydist
  exact hball hydist hyS.1.ne' hyS.2

/-- Increasing enumeration `j'_{n, k + 1}` (`k : ℕ`, 0-indexed) of the positive zeros of `J_n'`;
`besselJDerivNatZero n 0` is the first positive critical point `j'_{n, 1}` of `Real.besselJ n`. -/
def besselJDerivNatZero (n : ℕ) : ℕ → ℝ
  | 0 => sInf {r : ℝ | 0 < r ∧ deriv (besselJ (n : ℝ)) r = 0}
  | k + 1 => sInf {r : ℝ | besselJDerivNatZero n k < r ∧ deriv (besselJ (n : ℝ)) r = 0}

/-- Unfolding formula for `Real.besselJDerivNatZero`. -/
lemma besselJDerivNatZero_def (n k : ℕ) : besselJDerivNatZero n k = match k with
    | 0 => sInf {r : ℝ | 0 < r ∧ deriv (besselJ (n : ℝ)) r = 0}
    | m + 1 => sInf {r : ℝ | besselJDerivNatZero n m < r ∧ deriv (besselJ (n : ℝ)) r = 0} := by
  cases k <;> rfl

/-- First positive zero formula `besselJDerivNatZero n 0 = sInf {r | 0 < r ∧ J_n'(r) = 0}`. -/
@[simp, grind =]
theorem besselJDerivNatZero_zero (n : ℕ) :
    besselJDerivNatZero n 0 = sInf {r : ℝ | 0 < r ∧ deriv (besselJ (n : ℝ)) r = 0} := rfl

/-- Step recurrence
`besselJDerivNatZero n (k + 1) = sInf {r | besselJDerivNatZero n k < r ∧ J_n'(r) = 0}`. -/
@[simp, grind =]
theorem besselJDerivNatZero_succ (n k : ℕ) :
    besselJDerivNatZero n (k + 1) =
      sInf {r : ℝ | besselJDerivNatZero n k < r ∧ deriv (besselJ (n : ℝ)) r = 0} := rfl

/-- Strict monotonicity of `k ↦ Real.besselJDerivNatZero n k` for every `n : ℕ`. -/
theorem strictMono_besselJDerivNatZero (n : ℕ) : StrictMono (besselJDerivNatZero n) :=
  strictMono_nat_of_lt_succ fun k ↦
    (sInf_deriv_besselJ_natCast_gt_spec n (besselJDerivNatZero n k)).1

/-- Strict positivity `0 < Real.besselJDerivNatZero n k` for all `n, k : ℕ`. -/
theorem besselJDerivNatZero_pos (n k : ℕ) : 0 < besselJDerivNatZero n k :=
  lt_of_lt_of_le (sInf_deriv_besselJ_natCast_gt_spec n 0).1
    ((strictMono_besselJDerivNatZero n).monotone (Nat.zero_le k))

/-- Every `Real.besselJDerivNatZero n k` is a root of `deriv (Real.besselJ n)`. -/
@[simp, grind =]
theorem deriv_besselJ_besselJDerivNatZero (n k : ℕ) :
    deriv (besselJ (n : ℝ)) (besselJDerivNatZero n k) = 0 := by
  cases k with
  | zero => exact (sInf_deriv_besselJ_natCast_gt_spec n 0).2
  | succ k => exact (sInf_deriv_besselJ_natCast_gt_spec n (besselJDerivNatZero n k)).2

/-- Divergence `lim_{k → ∞} j'_{n, k + 1} = ∞` for every `n : ℕ`. -/
theorem tendsto_besselJDerivNatZero_atTop (n : ℕ) :
    Tendsto (besselJDerivNatZero n) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  suffices ∃ k : ℕ, B ≤ besselJDerivNatZero n k from
    let ⟨k, hk⟩ := this
    ⟨k, fun m hm ↦ hk.trans ((strictMono_besselJDerivNatZero n).monotone hm)⟩
  by_contra! hlt
  have hbdd : BddAbove (range (besselJDerivNatZero n)) :=
    ⟨B, forall_mem_range.mpr fun k ↦ (hlt k).le⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (eventually_deriv_besselJ_natCast_ne_zero n (⨆ k : ℕ, besselJDerivNatZero n k)))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (tendsto_atTop_ciSup (strictMono_besselJDerivNatZero n).monotone hbdd)) ε hε
  exact hball (hN N le_rfl)
    (lt_of_lt_of_le (strictMono_besselJDerivNatZero n (Nat.lt_succ_self N))
      (le_ciSup hbdd (N + 1))).ne
    (deriv_besselJ_besselJDerivNatZero n N)

/-- Characterization of all positive zeros of `J_n'`: for `r > 0`,
`deriv (Real.besselJ n) r = 0 ↔ ∃ k : ℕ, r = Real.besselJDerivNatZero n k`. -/
theorem deriv_besselJ_natCast_eq_zero_iff_exists_besselJDerivNatZero (n : ℕ) {r : ℝ}
    (hr : 0 < r) :
    deriv (besselJ (n : ℝ)) r = 0 ↔ ∃ k : ℕ, r = besselJDerivNatZero n k := by
  refine ⟨fun hfr ↦ ?_, fun ⟨k, hrk⟩ ↦ hrk ▸ deriv_besselJ_besselJDerivNatZero n k⟩
  by_contra! hnot
  have hlt_all : ∀ k : ℕ, besselJDerivNatZero n k < r := fun k ↦ by
    induction k with
    | zero =>
      exact lt_of_le_of_ne (csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hr, hfr⟩) (hnot 0).symm
    | succ k ih =>
      exact lt_of_le_of_ne
        (csInf_le ⟨besselJDerivNatZero n k, fun _ hy ↦ hy.1.le⟩ ⟨ih, hfr⟩)
        (hnot (k + 1)).symm
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_besselJDerivNatZero_atTop n)) r
  exact (hlt_all N).not_ge (hN N le_rfl)

/-- Every positive zero `a` of `J_n'` satisfies `besselJDerivNatZero n 0 ≤ a`. -/
theorem besselJDerivNatZero_zero_le_of_deriv_eq_zero (n : ℕ) {a : ℝ} (ha : 0 < a)
    (hderiv : deriv (besselJ (n : ℝ)) a = 0) :
    besselJDerivNatZero n 0 ≤ a :=
  csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨ha, hderiv⟩

/-! ### Order-0 identification and first-critical-point bounds -/

/-- At order `0`, the positive zeros of `J_0' = -J_1` coincide with the positive zeros of `J_1`:
`besselJDerivNatZero 0 k = besselJNatZero 1 (k + 1)` for every `k : ℕ`. -/
theorem besselJDerivNatZero_zero_eq_besselJNatZero (k : ℕ) :
    besselJDerivNatZero 0 k = besselJNatZero 1 (k + 1) := by
  induction k with
  | zero =>
    rw [besselJDerivNatZero_zero, besselJNatZero_succ, besselJNatZero_zero]
    congr 1; ext r
    simp only [Nat.cast_zero, Nat.cast_one, deriv_besselJ_zero_eq_neg_besselJ_one, neg_eq_zero]
  | succ k ih =>
    rw [besselJDerivNatZero_succ, besselJNatZero_succ, ih]
    congr 1; ext r
    simp only [Nat.cast_zero, Nat.cast_one, deriv_besselJ_zero_eq_neg_besselJ_one, neg_eq_zero]

/-- For order `0`, every positive zero of `J_0'` strictly exceeds `1`:
`1 < besselJDerivNatZero 0 k` for all `k : ℕ`. -/
theorem one_lt_besselJDerivNatZero_zero (k : ℕ) : 1 < besselJDerivNatZero 0 k := by
  rw [besselJDerivNatZero_zero_eq_besselJNatZero]
  have h1 := sqrt_sub_quarter_sq_add_sq_le_besselJNatZero_one (m := 1) le_rfl
  have hsq : (1 : ℝ) < √(((1 : ℕ) : ℝ) - 1 / 4) ^ 2 + 1 ^ 2 := by
    have : (1 : ℝ) < (((1 : ℕ) : ℝ) - 1 / 4) ^ 2 + 1 ^ 2 := by norm_num
    linarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ (((1 : ℕ) : ℝ) - 1 / 4))]
  have hgt : (1 : ℝ) < √((((1 : ℕ) : ℝ) - 1 / 4) ^ 2 + 1 ^ 2) := by
    rw [← sqrt_one]
    exact sqrt_lt_sqrt zero_le_one (by norm_num)
  exact lt_of_lt_of_le (hgt.trans_le h1)
    ((strictMono_besselJNatZero 1).monotone (Nat.succ_le_succ (Nat.zero_le k)))

private lemma besselJ_natCast_pos_of_lt_first_zero (n : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < besselJNatZero n 1) : 0 < besselJ (n : ℝ) r := by
  rw [besselJ_natCast_eq_pow_mul_besselJReduced]
  refine mul_pos (pow_pos (half_pos hr0) n) ?_
  by_contra! hle
  have h0 : 0 < besselJReduced n (0 ^ 2) := by
    rw [zero_pow two_ne_zero, besselJReduced_zero]
    positivity
  have hcont : ContinuousOn (fun y : ℝ ↦ besselJReduced n (y ^ 2)) (Icc 0 r) :=
    ((contDiff_besselJReduced n).continuous.comp (continuous_pow 2)).continuousOn
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hr0.le hcont ⟨hle, h0.le⟩
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · exact h0.ne' hfc
  · have hfc' : besselJReduced n (c ^ 2) = 0 := hfc
    have hzc : besselJ (n : ℝ) c = 0 := by
      rw [besselJ_natCast_eq_pow_mul_besselJReduced, hfc', mul_zero]
    have hle1 : besselJNatZero n 1 ≤ c :=
      csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hc_pos, hzc⟩
    linarith [hc.2]

private lemma deriv_besselJ_natCast_pos_of_le_natCast {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha0 : 0 < a) (han : a ≤ n) : 0 < deriv (besselJ (n : ℝ)) a := by
  have hn_lt_j1 : (n : ℝ) < besselJNatZero n 1 := by
    have h1 := sqrt_sub_quarter_sq_add_sq_le_besselJNatZero n (m := 1) le_rfl
    have hlt : (n : ℝ) < √((((1 : ℕ) : ℝ) - 1 / 4) ^ 2 + (n : ℝ) ^ 2) := by
      rw [← sqrt_sq (Nat.cast_nonneg n)]
      exact sqrt_lt_sqrt (sq_nonneg _) (by norm_num)
    exact hlt.trans_le h1
  let g : ℝ → ℝ := fun x ↦ x * deriv (besselJ (n : ℝ)) x
  let f : ℝ → ℝ := fun x ↦
    ((n : ℝ) ^ 2 - x ^ 2) * ((1 / 2 : ℝ) * (x / 2) ^ (n - 1) * besselJReduced n (x ^ 2))
  have hpow_pred : ∀ x : ℝ, (x / 2) ^ n = (x / 2) * (x / 2) ^ (n - 1) := fun x ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [pow_succ']
  have hf_eq : ∀ {x : ℝ}, 0 < x → f x = ((n : ℝ) ^ 2 - x ^ 2) / x * besselJ (n : ℝ) x :=
    fun {x} hx ↦ by
      dsimp only [f]
      rw [besselJ_natCast_eq_pow_mul_besselJReduced, hpow_pred]
      field_simp [hx.ne']
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) a, HasDerivAt g (f x) x := fun x _ ↦ by
    have hg : HasDerivAt g
        (1 * deriv (besselJ (n : ℝ)) x + x * deriv (deriv (besselJ (n : ℝ))) x) x :=
      (hasDerivAt_id' x).fun_mul
        (analyticAt_besselJ_natCast n x).deriv.differentiableAt.hasDerivAt
    refine hg.congr_deriv ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · have hd0 : deriv (besselJ (n : ℝ)) 0 = if n = 1 then 1 / 2 else 0 := by
        have hfac : besselJ (n : ℝ) = fun y ↦ (y / 2) ^ n * besselJReduced n (y ^ 2) :=
          funext (besselJ_natCast_eq_pow_mul_besselJReduced n)
        rw [hfac]
        have hp : HasDerivAt (fun y : ℝ ↦ (y / 2) ^ n)
            ((n : ℝ) * (0 / 2) ^ (n - 1) * (1 / 2)) 0 := by
          have h1 : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) 0 := by
            simpa using (hasDerivAt_id' (0 : ℝ)).div_const 2
          exact (hasDerivAt_pow n (0 / 2 : ℝ)).comp (0 : ℝ) h1
        have hr : HasDerivAt (fun y : ℝ ↦ besselJReduced n (y ^ 2))
            (deriv (besselJReduced n) (0 ^ 2) * (2 * 0)) 0 := by
          have h1 := (analyticAt_besselJReduced n (0 ^ 2)).differentiableAt.hasDerivAt
          have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * 0) 0 := by
            simpa using hasDerivAt_pow 2 (0 : ℝ)
          exact h1.comp (h := fun y : ℝ ↦ y ^ 2) (0 : ℝ) h2
        rw [(hp.fun_mul hr).deriv]
        rcases eq_or_ne n 1 with rfl | hn1
        · simp [besselJReduced_zero]
        · have hpred : n - 1 ≠ 0 := by omega
          have hne0 : n ≠ 0 := by omega
          simp [hn1, zero_pow hpred, zero_pow hne0]
      dsimp only [f]
      rcases eq_or_ne n 1 with rfl | hn1
      · rw [hd0]; simp [besselJReduced_zero]
      · have hpred : n - 1 ≠ 0 := by omega
        rw [hd0]; simp [hn1, zero_pow hpred]
    · have ho := sq_mul_deriv_deriv_besselJ_int_add (n : ℤ) x
      rw [Int.cast_natCast] at ho
      have hJ : besselJ (n : ℝ) x = (x / 2) * (x / 2) ^ (n - 1) * besselJReduced n (x ^ 2) := by
        rw [besselJ_natCast_eq_pow_mul_besselJReduced, hpow_pred]
      dsimp only [f]
      have hlin : x * (1 * deriv (besselJ (n : ℝ)) x + x * deriv (deriv (besselJ (n : ℝ))) x) =
          ((n : ℝ) ^ 2 - x ^ 2) * besselJ (n : ℝ) x := by
        linear_combination ho
      have hfx : x * (((n : ℝ) ^ 2 - x ^ 2) *
          ((1 / 2 : ℝ) * (x / 2) ^ (n - 1) * besselJReduced n (x ^ 2))) =
          ((n : ℝ) ^ 2 - x ^ 2) * besselJ (n : ℝ) x := by
        rw [hJ]; ring
      exact mul_left_cancel₀ hx0 (hlin.trans hfx.symm)
  have hf_cont : Continuous f := by
    dsimp only [f]
    exact (by fun_prop : Continuous fun x : ℝ ↦ (n : ℝ) ^ 2 - x ^ 2).mul
      ((by fun_prop : Continuous fun x : ℝ ↦ (1 / 2 : ℝ) * (x / 2) ^ (n - 1)).mul
        ((contDiff_besselJReduced n).continuous.comp (continuous_pow 2)))
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable 0 a)
  simp only [g, zero_mul, sub_zero] at hftc
  have hint_pos : 0 < ∫ x in (0 : ℝ)..a, f x := by
    refine intervalIntegral.integral_pos ha0 hf_cont.continuousOn (fun x hx ↦ ?_)
      ⟨a / 2, ⟨by linarith, by linarith⟩, ?_⟩
    · rw [hf_eq hx.1]
      have hJpos := besselJ_natCast_pos_of_lt_first_zero n hx.1
        (lt_of_le_of_lt (hx.2.trans han) hn_lt_j1)
      have hsq : 0 ≤ (n : ℝ) ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2, han]
      exact mul_nonneg (div_nonneg hsq hx.1.le) hJpos.le
    · rw [hf_eq (half_pos ha0)]
      have hJpos := besselJ_natCast_pos_of_lt_first_zero n (half_pos ha0)
        (lt_of_lt_of_le (by linarith) (han.trans hn_lt_j1.le))
      have hsq : 0 < (n : ℝ) ^ 2 - (a / 2) ^ 2 := by nlinarith [ha0, han]
      exact mul_pos (div_pos hsq (half_pos ha0)) hJpos
  rw [hftc] at hint_pos
  exact pos_of_mul_pos_right hint_pos ha0.le

/-- For every `n ≥ 1` and `k : ℕ`, every positive zero of `J_n'` strictly exceeds `n`:
`(n : ℝ) < besselJDerivNatZero n k`. -/
theorem natCast_lt_besselJDerivNatZero {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n : ℝ) < besselJDerivNatZero n k := by
  by_contra! hle
  exact (deriv_besselJ_natCast_pos_of_le_natCast hn (besselJDerivNatZero_pos n k) hle).ne'
    (deriv_besselJ_besselJDerivNatZero n k)

/-- For every `n ≥ 1`, the first positive critical point `j'_{n, 1}` strictly precedes the first
positive zero `j_{n, 1}` of `J_n`: `besselJDerivNatZero n 0 < besselJNatZero n 1`. -/
theorem besselJDerivNatZero_zero_lt_besselJNatZero_one {n : ℕ} (hn : 1 ≤ n) :
    besselJDerivNatZero n 0 < besselJNatZero n 1 := by
  have hJ0 : besselJ (n : ℝ) 0 = 0 := by
    rw [besselJ_natCast_eq_pow_mul_besselJReduced, zero_div,
      zero_pow (by omega : n ≠ 0), zero_mul]
  obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero (besselJNatZero_pos n le_rfl)
    (continuous_besselJ_natCast n).continuousOn
    (by rw [hJ0, besselJ_besselJNatZero n le_rfl])
  exact lt_of_le_of_lt (besselJDerivNatZero_zero_le_of_deriv_eq_zero n hc.1 hdc) hc.2

/-! ### Critical-value lower bound via Sonin monotonicity -/

/-- **Critical-value lower bound** (sharp `1 / √(π a)` form): for every `n : ℕ` and positive root
`a` of `J_n'` satisfying `2 * n ≤ a`, `1 / √(π * a) < |J_n(a)|`. -/
theorem abs_besselJ_gt_inv_sqrt_pi_mul {n : ℕ} {a : ℝ} (ha : 0 < a) (h2n : (2 * n : ℝ) ≤ a)
    (hderiv : deriv (besselJ (n : ℝ)) a = 0) :
    1 / √(π * a) < |besselJ (n : ℝ) a| := by
  let u : ℝ → ℝ := fun y ↦ √y * besselJ (n : ℝ) y
  let u' : ℝ → ℝ := fun y ↦ 1 / (2 * √y) * besselJ (n : ℝ) y + √y * deriv (besselJ (n : ℝ)) y
  have hu : ∀ {y : ℝ}, 0 < y → HasDerivAt u (u' y) y := fun {y} hy ↦
    (hasDerivAt_sqrt hy.ne').fun_mul
      (analyticAt_besselJ_natCast n y).differentiableAt.hasDerivAt
  have hu' : ∀ {y : ℝ}, 0 < y →
      HasDerivAt u' (-(1 - ((n : ℝ) ^ 2 - 1 / 4) / y ^ 2) * u y) y := fun {y} hy ↦ by
    have hs : √y ≠ 0 := (sqrt_pos.mpr hy).ne'
    have hd_inv : HasDerivAt (fun t : ℝ ↦ 1 / (2 * √t)) (-(1 / (4 * y * √y))) y := by
      refine ((((hasDerivAt_sqrt hy.ne').const_mul 2).inv (mul_ne_zero two_ne_zero hs)
        ).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ one_div (2 * √t))).congr_deriv ?_
      field_simp [hy.ne', hs]; rw [sq_sqrt hy.le]; ring
    refine ((hd_inv.fun_mul (analyticAt_besselJ_natCast n y).differentiableAt.hasDerivAt).fun_add
      ((hasDerivAt_sqrt hy.ne').fun_mul
        (analyticAt_besselJ_natCast n y).deriv.differentiableAt.hasDerivAt)).congr_deriv ?_
    have ho := sq_mul_deriv_deriv_besselJ_int_add (n : ℤ) y; rw [Int.cast_natCast] at ho
    dsimp only [u]; field_simp [hy.ne', hs]; rw [sq_sqrt hy.le]; linear_combination 8 * y * ho
  have hmain : 2 / π < 2 * a * besselJ (n : ℝ) a ^ 2 := by
    cases n with
    | zero =>
      have ha_gt1 : 1 < a :=
        lt_of_lt_of_le (one_lt_besselJDerivNatZero_zero 0)
          (besselJDerivNatZero_zero_le_of_deriv_eq_zero 0 ha hderiv)
      let q : ℝ → ℝ := fun y ↦ 1 + 1 / (4 * y ^ 2)
      let E : ℝ → ℝ := fun y ↦ q y * u y ^ 2 + u' y ^ 2
      have hE_deriv : ∀ y ∈ Ici a, HasDerivAt E (-(1 / (2 * y ^ 3)) * u y ^ 2) y :=
        fun y (hy : a ≤ y) ↦ by
          have hy0 : 0 < y := ha.trans_le hy
          have hq : HasDerivAt q (-(1 / (2 * y ^ 3))) y := by
            have hp : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (8 * y) y := by
              refine ((hasDerivAt_pow 2 y).const_mul 4).congr_deriv ?_; ring
            refine (((hp.inv (by positivity)).congr_of_eventuallyEq
              (Eventually.of_forall fun t ↦ one_div _)).const_add 1).congr_deriv ?_
            field_simp [hy0.ne']; ring
          have hu'_0 : HasDerivAt u' (-q y * u y) y := by
            refine (hu' hy0).congr_deriv ?_
            dsimp only [q]; push_cast; field_simp [hy0.ne']; ring
          refine ((hq.fun_mul ((hu hy0).pow 2)).fun_add (hu'_0.pow 2)).congr_deriv ?_
          dsimp only [q, Pi.pow_apply]; ring
      have hE_anti : AntitoneOn E (Ici a) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
          (fun y hy ↦ (hE_deriv y hy).continuousAt.continuousWithinAt)
          (fun y hy ↦ (hE_deriv y (interior_subset hy)).hasDerivWithinAt)
          fun y hy ↦ by
            have hy0 : 0 < y := ha.trans_le (interior_subset hy)
            have : 0 ≤ (1 / (2 * y ^ 3)) * u y ^ 2 := by positivity
            linarith
      have hE_tend : Tendsto E atTop (𝓝 (2 / π)) := by
        have hbase := tendsto_sonin_besselJ_natCast_atTop 0
        have hu_bdd : ∀ᶠ y in atTop, u y ^ 2 ≤ 2 / π + 1 := by
          filter_upwards [hbase.eventually (Iio_mem_nhds (by linarith : 2 / π < 2 / π + 1))]
            with y hy
          exact (le_add_of_nonneg_right (sq_nonneg _)).trans hy.le
        have hdiff : Tendsto (fun y : ℝ ↦ (1 / (4 * y ^ 2)) * u y ^ 2) atTop (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun y : ℝ ↦ (2 / π + 1) / (4 * y ^ 2)) ?_ ?_
          · filter_upwards [hu_bdd, eventually_gt_atTop (0 : ℝ)] with y hy hy0
            rw [norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * y ^ 2)),
              abs_of_nonneg (sq_nonneg _), one_div_mul_eq_div]
            exact div_le_div_of_nonneg_right hy (by positivity)
          · have h2 : Tendsto (fun y : ℝ ↦ 4 * y ^ 2) atTop atTop :=
              (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)
            simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h2).const_mul (2 / π + 1)
        have hadd : Tendsto (fun y : ℝ ↦ ((√y * besselJ ((0 : ℕ) : ℝ) y) ^ 2 +
            deriv (fun z ↦ √z * besselJ ((0 : ℕ) : ℝ) z) y ^ 2) +
            (1 / (4 * y ^ 2)) * u y ^ 2) atTop (𝓝 (2 / π)) := by
          simpa using hbase.add hdiff
        refine hadd.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        have hdu : deriv (fun z ↦ √z * besselJ ((0 : ℕ) : ℝ) z) y = u' y := (hu hy).deriv
        rw [hdu]; dsimp only [E, q, u]; ring
      have hEa_ge : 2 / π ≤ E a :=
        le_of_tendsto_of_tendsto hE_tend tendsto_const_nhds
          (by filter_upwards [eventually_ge_atTop a] with y hy
              exact hE_anti self_mem_Ici hy hy)
      have hEa_eq : E a = a * besselJ ((0 : ℕ) : ℝ) a ^ 2 * (1 + 1 / (2 * a ^ 2)) := by
        dsimp only [E, q, u, u']
        rw [hderiv, mul_zero, add_zero, mul_pow, mul_pow, div_pow, one_pow, mul_pow, sq_sqrt ha.le]
        field_simp [ha.ne']; ring
      have hJ_ne : besselJ ((0 : ℕ) : ℝ) a ≠ 0 := by
        intro hJ0
        rw [hJ0, zero_pow two_ne_zero, mul_zero, zero_mul] at hEa_eq
        linarith [show (0 : ℝ) < 2 / π by positivity]
      have hfactor : 1 + 1 / (2 * a ^ 2) < 2 := by
        have : 1 / (2 * a ^ 2) < 1 := by
          rw [div_lt_one (by positivity)]; nlinarith
        linarith
      have hpos : 0 < a * besselJ ((0 : ℕ) : ℝ) a ^ 2 := by positivity
      calc 2 / π ≤ E a := hEa_ge
        _ = a * besselJ ((0 : ℕ) : ℝ) a ^ 2 * (1 + 1 / (2 * a ^ 2)) := hEa_eq
        _ < a * besselJ ((0 : ℕ) : ℝ) a ^ 2 * 2 := mul_lt_mul_of_pos_left hfactor hpos
        _ = 2 * a * besselJ ((0 : ℕ) : ℝ) a ^ 2 := by ring
    | succ m =>
      set c : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 - 1 / 4
      have hc_pos : 0 < c := by
        dsimp only [c]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      let q : ℝ → ℝ := fun y ↦ 1 - c / y ^ 2
      let S : ℝ → ℝ := fun y ↦ u y ^ 2 + u' y ^ 2 / q y
      have hq_pos : ∀ {y : ℝ}, a ≤ y → 0 < q y := fun {y} hy ↦ by
        have hy0 : 0 < y := ha.trans_le hy
        have h2m : (2 * ((m + 1 : ℕ) : ℝ)) ≤ y := h2n.trans hy
        dsimp only [q, c]
        rw [sub_pos, div_lt_one (by positivity)]
        push_cast at h2m ⊢; nlinarith
      have hS_deriv : ∀ y ∈ Ici a, HasDerivAt S (-((2 * c / y ^ 3) * u' y ^ 2 / q y ^ 2)) y :=
        fun y (hy : a ≤ y) ↦ by
          have hy0 : 0 < y := ha.trans_le hy
          have hqy : 0 < q y := hq_pos hy
          have hq : HasDerivAt q (2 * c / y ^ 3) y := by
            have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
              simpa using hasDerivAt_pow 2 y
            refine (((hp.inv (by positivity)).const_mul c).const_sub 1).congr_deriv ?_
            field_simp [hy0.ne']
          have hu_sq : HasDerivAt (fun t : ℝ ↦ u t ^ 2) (2 * u y * u' y) y :=
            ((hu hy0).pow 2).congr_deriv (by ring)
          have hu'_sq : HasDerivAt (fun t : ℝ ↦ u' t ^ 2) (2 * u' y * (-q y * u y)) y := by
            refine ((hu' hy0).pow 2).congr_deriv ?_
            dsimp only [q, c]; ring
          refine (hu_sq.fun_add (hu'_sq.fun_div hq hqy.ne')).congr_deriv ?_
          field_simp [hqy.ne']; ring
      have hS_anti : AntitoneOn S (Ici a) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
          (fun y hy ↦ (hS_deriv y hy).continuousAt.continuousWithinAt)
          (fun y hy ↦ (hS_deriv y (interior_subset hy)).hasDerivWithinAt)
          fun y hy ↦ by
            have hy0 : 0 < y := ha.trans_le (interior_subset hy)
            have hqy : 0 < q y := hq_pos (interior_subset hy)
            have : 0 ≤ (2 * c / y ^ 3) * u' y ^ 2 / q y ^ 2 := by positivity
            linarith
      have hS_tend : Tendsto S atTop (𝓝 (2 / π)) := by
        refine (tendsto_soninRatio_besselJ_natCast_atTop (m + 1)).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        have hdu : deriv (fun z : ℝ ↦ √z * besselJ ((m + 1 : ℕ) : ℝ) z) y = u' y := (hu hy).deriv
        rw [hdu]
      have hSa_ge : 2 / π ≤ S a :=
        le_of_tendsto_of_tendsto hS_tend tendsto_const_nhds
          (by filter_upwards [eventually_ge_atTop a] with y hy
              exact hS_anti self_mem_Ici hy hy)
      have hqa : 0 < q a := hq_pos le_rfl
      have hSa_eq : S a = a * besselJ ((m + 1 : ℕ) : ℝ) a ^ 2 *
          (1 + 1 / (4 * (a ^ 2 - c))) := by
        have hac : a ^ 2 - c = a ^ 2 * q a := by
          dsimp only [q]; field_simp [ha.ne']
        have hac_pos : 0 < a ^ 2 - c := by rw [hac]; positivity
        dsimp only [S, u, u']
        rw [hderiv, mul_zero, add_zero, mul_pow, mul_pow, div_pow, one_pow, mul_pow, sq_sqrt ha.le,
          show q a = (a ^ 2 - c) / a ^ 2 by rw [hac]; field_simp [ha.ne']]
        field_simp [ha.ne', hac_pos.ne']; ring
      have hJ_ne : besselJ ((m + 1 : ℕ) : ℝ) a ≠ 0 := by
        intro hJ0
        rw [hJ0, zero_pow two_ne_zero, mul_zero, zero_mul] at hSa_eq
        linarith [show (0 : ℝ) < 2 / π by positivity]
      have hac_gt : 1 < 4 * (a ^ 2 - c) := by
        dsimp only [c]; push_cast at h2n ⊢; nlinarith
      have hfactor : 1 + 1 / (4 * (a ^ 2 - c)) < 2 := by
        have : 1 / (4 * (a ^ 2 - c)) < 1 := (div_lt_one (by linarith)).mpr hac_gt
        linarith
      have hpos : 0 < a * besselJ ((m + 1 : ℕ) : ℝ) a ^ 2 := by positivity
      calc 2 / π ≤ S a := hSa_ge
        _ = a * besselJ ((m + 1 : ℕ) : ℝ) a ^ 2 * (1 + 1 / (4 * (a ^ 2 - c))) := hSa_eq
        _ < a * besselJ ((m + 1 : ℕ) : ℝ) a ^ 2 * 2 := mul_lt_mul_of_pos_left hfactor hpos
        _ = 2 * a * besselJ ((m + 1 : ℕ) : ℝ) a ^ 2 := by ring
  have hsq : (1 / √(π * a)) ^ 2 < |besselJ (n : ℝ) a| ^ 2 := by
    rw [sq_abs, div_pow, one_pow, sq_sqrt (by positivity),
      div_lt_iff₀ (mul_pos pi_pos ha)]
    have hmul := mul_lt_mul_of_pos_left hmain pi_pos
    rw [mul_div_cancel₀ _ pi_ne_zero] at hmul
    linarith
  have hlt := sqrt_lt_sqrt (by positivity) hsq
  rwa [sqrt_sq (by positivity), sqrt_sq (abs_nonneg _)] at hlt

/-- **Critical-value lower bound** (`1 / (2 * √a)` form): for every `n : ℕ` and positive root `a`
of `J_n'` satisfying `2 * n ≤ a`, `1 / (2 * √a) < |J_n(a)|`. -/
theorem abs_besselJ_gt_inv_two_sqrt {n : ℕ} {a : ℝ} (ha : 0 < a) (h2n : (2 * n : ℝ) ≤ a)
    (hderiv : deriv (besselJ (n : ℝ)) a = 0) :
    1 / (2 * √a) < |besselJ (n : ℝ) a| := by
  have h1 := abs_besselJ_gt_inv_sqrt_pi_mul ha h2n hderiv
  have h2 : 1 / (2 * √a) < 1 / √(π * a) := by
    have hlt : √(π * a) < 2 * √a := by
      rw [show (2 : ℝ) * √a = √(4 * a) by rw [sqrt_mul (by norm_num), show √4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]]]
      exact sqrt_lt_sqrt (by positivity) (by nlinarith [pi_lt_four])
    exact one_div_lt_one_div_of_lt (sqrt_pos.mpr (by positivity)) hlt
  exact h2.trans h1

/-! ### Global maximum at the first critical point and near-turning-point integral bound -/

/-- For every `n ≥ 1`, `|J_n|` attains its global maximum on `ℝ` at the first positive critical
point `besselJDerivNatZero n 0`: `|J_n(x)| ≤ |J_n(j'_{n, 1})|` for all `x : ℝ`. -/
theorem abs_besselJ_le_abs_besselJ_first_deriv_zero {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |besselJ (n : ℝ) x| ≤ |besselJ (n : ℝ) (besselJDerivNatZero n 0)| := by
  set j₁ : ℝ := besselJDerivNatZero n 0
  have hj₁_pos : 0 < j₁ := besselJDerivNatZero_pos n 0
  have hj₁_gt_n : (n : ℝ) < j₁ := natCast_lt_besselJDerivNatZero hn 0
  have hj₁_lt_z1 : j₁ < besselJNatZero n 1 := besselJDerivNatZero_zero_lt_besselJNatZero_one hn
  have hj₁_deriv : deriv (besselJ (n : ℝ)) j₁ = 0 := deriv_besselJ_besselJDerivNatZero n 0
  have hnonneg : ∀ y : ℝ, 0 ≤ y → |besselJ (n : ℝ) y| ≤ |besselJ (n : ℝ) j₁| := fun y hy ↦ by
    by_cases hyj : y ≤ j₁
    · have hd_nn : ∀ t ∈ Ioo (0 : ℝ) j₁, 0 ≤ deriv (besselJ (n : ℝ)) t := fun t ht ↦ by
        by_contra! hneg
        have hpos_eps : 0 < deriv (besselJ (n : ℝ)) (min t (n : ℝ)) :=
          deriv_besselJ_natCast_pos_of_le_natCast hn
            (lt_min ht.1 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))))
            (min_le_right _ _)
        have hcont : ContinuousOn (deriv (besselJ (n : ℝ))) (Icc (min t (n : ℝ)) t) :=
          (continuous_deriv_besselJ_natCast n).continuousOn
        obtain ⟨c, hc, hdc⟩ := intermediate_value_Icc' (min_le_left t (n : ℝ)) hcont
          ⟨hneg.le, hpos_eps.le⟩
        have hc_pos : 0 < c := lt_of_lt_of_le
          (lt_min ht.1 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega)))) hc.1
        have hle := besselJDerivNatZero_zero_le_of_deriv_eq_zero n hc_pos hdc
        linarith [hc.2, ht.2]
      have hmono : MonotoneOn (besselJ (n : ℝ)) (Icc 0 j₁) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 j₁)
          (continuous_besselJ_natCast n).continuousOn
          (fun t _ ↦ (analyticAt_besselJ_natCast n t).differentiableAt.differentiableWithinAt)
          fun t ht ↦ hd_nn t (by rwa [interior_Icc] at ht)
      have hJ0 : besselJ (n : ℝ) 0 = 0 := by
        rw [besselJ_natCast_eq_pow_mul_besselJReduced, zero_div,
          zero_pow (by omega : n ≠ 0), zero_mul]
      have hJy_nn : 0 ≤ besselJ (n : ℝ) y := by
        rw [← hJ0]; exact hmono ⟨le_rfl, hj₁_pos.le⟩ ⟨hy, hyj⟩ hy
      have hJ_le : besselJ (n : ℝ) y ≤ besselJ (n : ℝ) j₁ :=
        hmono ⟨hy, hyj⟩ ⟨hj₁_pos.le, le_rfl⟩ hyj
      rw [abs_of_nonneg hJy_nn, abs_of_nonneg (hJy_nn.trans hJ_le)]
      exact hJ_le
    · push Not at hyj
      let p : ℝ → ℝ := fun t ↦ 1 - (n : ℝ) ^ 2 / t ^ 2
      let S : ℝ → ℝ := fun t ↦ besselJ (n : ℝ) t ^ 2 + deriv (besselJ (n : ℝ)) t ^ 2 / p t
      have hp_pos : ∀ {t : ℝ}, j₁ ≤ t → 0 < p t := fun {t} ht ↦ by
        have ht0 : 0 < t := hj₁_pos.trans_le ht
        dsimp only [p]; rw [sub_pos, div_lt_one (by positivity)]
        have : (n : ℝ) < t := hj₁_gt_n.trans_le ht
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hS_deriv : ∀ t ∈ Ici j₁, HasDerivAt S
          (-(2 * deriv (besselJ (n : ℝ)) t ^ 2 / (t * p t) +
            (2 * (n : ℝ) ^ 2 / t ^ 3) * deriv (besselJ (n : ℝ)) t ^ 2 / p t ^ 2)) t :=
        fun t (ht : j₁ ≤ t) ↦ by
          have ht0 : 0 < t := hj₁_pos.trans_le ht
          have hpt : 0 < p t := hp_pos ht
          have hp_d : HasDerivAt p (2 * (n : ℝ) ^ 2 / t ^ 3) t := by
            have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * t) t := by
              simpa using hasDerivAt_pow 2 t
            refine (((hsq.inv (by positivity)).const_mul ((n : ℝ) ^ 2)).const_sub 1).congr_deriv ?_
            field_simp [ht0.ne']
          have hJ_sq : HasDerivAt (fun z : ℝ ↦ besselJ (n : ℝ) z ^ 2)
              (2 * besselJ (n : ℝ) t * deriv (besselJ (n : ℝ)) t) t :=
            ((analyticAt_besselJ_natCast n t).differentiableAt.hasDerivAt.pow 2).congr_deriv
              (by ring)
          have hdJ_sq : HasDerivAt (fun z : ℝ ↦ deriv (besselJ (n : ℝ)) z ^ 2)
              (2 * deriv (besselJ (n : ℝ)) t * deriv (deriv (besselJ (n : ℝ))) t) t :=
            ((analyticAt_besselJ_natCast n t).deriv.differentiableAt.hasDerivAt.pow 2).congr_deriv
              (by ring)
          refine (hJ_sq.fun_add (hdJ_sq.fun_div hp_d hpt.ne')).congr_deriv ?_
          have ho := sq_mul_deriv_deriv_besselJ_int_add (n : ℤ) t
          rw [Int.cast_natCast] at ho
          have hJ2 : deriv (deriv (besselJ (n : ℝ))) t =
              -deriv (besselJ (n : ℝ)) t / t - p t * besselJ (n : ℝ) t := by
            dsimp only [p]; field_simp [ht0.ne']; linear_combination ho
          rw [hJ2]
          field_simp [ht0.ne', hpt.ne']; ring
      have hS_anti : AntitoneOn S (Ici j₁) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici j₁)
          (fun t ht ↦ (hS_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hS_deriv t (interior_subset ht)).hasDerivWithinAt)
          fun t ht ↦ by
            have ht0 : 0 < t := hj₁_pos.trans_le (interior_subset ht)
            have hpt : 0 < p t := hp_pos (interior_subset ht)
            have h1 : 0 ≤ 2 * deriv (besselJ (n : ℝ)) t ^ 2 / (t * p t) := by positivity
            have h2 : 0 ≤ (2 * (n : ℝ) ^ 2 / t ^ 3) * deriv (besselJ (n : ℝ)) t ^ 2 / p t ^ 2 := by
              positivity
            linarith
      have hle_sq : besselJ (n : ℝ) y ^ 2 ≤ besselJ (n : ℝ) j₁ ^ 2 := by
        have hSy : besselJ (n : ℝ) y ^ 2 ≤ S y :=
          le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (hp_pos hyj.le).le)
        have hSj₁ : S j₁ = besselJ (n : ℝ) j₁ ^ 2 := by simp [S, hj₁_deriv]
        exact (hSy.trans (hS_anti self_mem_Ici hyj.le hyj.le)).trans_eq hSj₁
      have hrt := sqrt_le_sqrt hle_sq
      rwa [sqrt_sq_eq_abs, sqrt_sq_eq_abs] at hrt
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have heven : |besselJ (n : ℝ) x| = |besselJ (n : ℝ) (-x)| := by
      have hneg := besselJ_int_neg (n : ℤ) (-x)
      rw [Int.cast_natCast, neg_neg] at hneg
      rw [hneg, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rw [heven]
    exact hnonneg (-x) (neg_nonneg.mpr hx)

/-- For every `n ≥ 1`, `⨆ x : ℝ, |J_n(x)| = J_n(j'_{n, 1})`. -/
theorem iSup_abs_besselJ_eq_first_deriv_zero {n : ℕ} (hn : 1 ≤ n) :
    (⨆ x : ℝ, |besselJ (n : ℝ) x|) = besselJ (n : ℝ) (besselJDerivNatZero n 0) := by
  have hpos : 0 < besselJ (n : ℝ) (besselJDerivNatZero n 0) :=
    besselJ_natCast_pos_of_lt_first_zero n (besselJDerivNatZero_pos n 0)
      (besselJDerivNatZero_zero_lt_besselJNatZero_one hn)
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun x ↦ ?_
    exact (abs_besselJ_le_abs_besselJ_first_deriv_zero hn x).trans_eq (abs_of_pos hpos)
  · have hbdd : BddAbove (range fun x : ℝ ↦ |besselJ (n : ℝ) x|) :=
      ⟨|besselJ (n : ℝ) (besselJDerivNatZero n 0)|,
        forall_mem_range.mpr (abs_besselJ_le_abs_besselJ_first_deriv_zero hn)⟩
    exact (abs_of_pos hpos).symm.trans_le
      (le_ciSup hbdd (besselJDerivNatZero n 0))

/-- For every `n ≥ 1` and every positive root `a` of `J_n'`,
`sSup ((fun x ↦ |J_n(x)|) '' Icc 0 a) = J_n(j'_{n, 1})`. -/
theorem sSup_abs_besselJ_Icc_eq_first_deriv_zero {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a)
    (hderiv : deriv (besselJ (n : ℝ)) a = 0) :
    sSup ((fun x : ℝ ↦ |besselJ (n : ℝ) x|) '' Icc 0 a) =
      besselJ (n : ℝ) (besselJDerivNatZero n 0) := by
  have hpos : 0 < besselJ (n : ℝ) (besselJDerivNatZero n 0) :=
    besselJ_natCast_pos_of_lt_first_zero n (besselJDerivNatZero_pos n 0)
      (besselJDerivNatZero_zero_lt_besselJNatZero_one hn)
  have hj₁_mem : besselJDerivNatZero n 0 ∈ Icc 0 a :=
    ⟨(besselJDerivNatZero_pos n 0).le, besselJDerivNatZero_zero_le_of_deriv_eq_zero n ha hderiv⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨|besselJ (n : ℝ) 0|, 0, ⟨le_rfl, ha.le⟩, rfl⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    exact (abs_besselJ_le_abs_besselJ_first_deriv_zero hn x).trans_eq (abs_of_pos hpos)
  · have hbdd : BddAbove ((fun x : ℝ ↦ |besselJ (n : ℝ) x|) '' Icc 0 a) :=
      ⟨besselJ (n : ℝ) (besselJDerivNatZero n 0), by
        rintro _ ⟨x, _, rfl⟩
        exact (abs_besselJ_le_abs_besselJ_first_deriv_zero hn x).trans_eq (abs_of_pos hpos)⟩
    exact (abs_of_pos hpos).symm.trans_le
      (le_csSup hbdd ⟨besselJDerivNatZero n 0, hj₁_mem, rfl⟩)

/-- **Near-turning-point $L^2$ lower bound**: for every `n ≥ 1` and positive root `a` of `J_n'`,
`(n / 4) * (sSup ((fun x ↦ |J_n(x)|) '' Icc 0 a))^2 ≤ ∫ x in 0..a, x * J_n(x)^2`. -/
theorem integral_mul_besselJ_sq_ge {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a)
    (hderiv : deriv (besselJ (n : ℝ)) a = 0) :
    ((n : ℝ) / 4) * (sSup ((fun x : ℝ ↦ |besselJ (n : ℝ) x|) '' Icc 0 a)) ^ 2 ≤
      ∫ x in (0 : ℝ)..a, x * (besselJ (n : ℝ) x) ^ 2 := by
  set j₁ : ℝ := besselJDerivNatZero n 0
  set M : ℝ := besselJ (n : ℝ) j₁
  rw [sSup_abs_besselJ_Icc_eq_first_deriv_zero hn ha hderiv]
  have hM_pos : 0 < M :=
    besselJ_natCast_pos_of_lt_first_zero n (besselJDerivNatZero_pos n 0)
      (besselJDerivNatZero_zero_lt_besselJNatZero_one hn)
  have hj₁_gt_n : (n : ℝ) < j₁ := natCast_lt_besselJDerivNatZero hn 0
  have hj₁_ge_one : (1 : ℝ) ≤ j₁ := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hj₁_le_a : j₁ ≤ a := besselJDerivNatZero_zero_le_of_deriv_eq_zero n ha hderiv
  have hlip : ∀ x ∈ Icc (j₁ - 1) j₁, (1 - j₁ + x) * M ≤ besselJ (n : ℝ) x := fun x hx ↦ by
    have hd_bound : ∀ t ∈ Icc x j₁, |deriv (besselJ (n : ℝ)) t| ≤ M := fun t _ ↦ by
      dsimp only [M, j₁]
      rw [← iSup_abs_besselJ_eq_first_deriv_zero hn]
      exact abs_deriv_besselJ_natCast_le_iSup n t
    have hmvt : |besselJ (n : ℝ) j₁ - besselJ (n : ℝ) x| ≤ M * (j₁ - x) := by
      rcases hx.2.eq_or_lt with rfl | hlt
      · simp
      · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope (besselJ (n : ℝ)) hlt
          (continuous_besselJ_natCast n).continuousOn
          (fun t _ ↦ (analyticAt_besselJ_natCast n t).differentiableAt.differentiableWithinAt)
        have hdiff : besselJ (n : ℝ) j₁ - besselJ (n : ℝ) x =
            deriv (besselJ (n : ℝ)) c * (j₁ - x) := by
          field_simp [(sub_pos.mpr hlt).ne'] at hce; linarith
        rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
        exact mul_le_mul_of_nonneg_right (hd_bound c (Ioo_subset_Icc_self hc))
          (sub_nonneg.mpr hx.2)
    have hsub := (abs_le.mp hmvt).2
    dsimp only [M] at hsub ⊢
    linarith
  have hcont_J : Continuous fun x : ℝ ↦ x * besselJ (n : ℝ) x ^ 2 :=
    continuous_id.mul ((continuous_besselJ_natCast n).pow 2)
  have hcont_poly : Continuous fun x : ℝ ↦ M ^ 2 * (x * (1 - j₁ + x) ^ 2) := by fun_prop
  have hsplit1 : ∫ x in (0 : ℝ)..a, x * besselJ (n : ℝ) x ^ 2 =
      (∫ x in (0 : ℝ)..(j₁ - 1), x * besselJ (n : ℝ) x ^ 2) +
      (∫ x in (j₁ - 1)..j₁, x * besselJ (n : ℝ) x ^ 2) +
      (∫ x in j₁..a, x * besselJ (n : ℝ) x ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont_J.intervalIntegrable 0 (j₁ - 1)) (hcont_J.intervalIntegrable (j₁ - 1) j₁),
      intervalIntegral.integral_add_adjacent_intervals
      (hcont_J.intervalIntegrable 0 j₁) (hcont_J.intervalIntegrable j₁ a)]
  have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..(j₁ - 1), x * besselJ (n : ℝ) x ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun x hx ↦ mul_nonneg hx.1 (sq_nonneg _)
  have hnn3 : 0 ≤ ∫ x in j₁..a, x * besselJ (n : ℝ) x ^ 2 :=
    intervalIntegral.integral_nonneg hj₁_le_a fun x hx ↦
      mul_nonneg ((besselJDerivNatZero_pos n 0).le.trans hx.1) (sq_nonneg _)
  have hmid : ∫ x in (j₁ - 1)..j₁, M ^ 2 * (x * (1 - j₁ + x) ^ 2) ≤
      ∫ x in (j₁ - 1)..j₁, x * besselJ (n : ℝ) x ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (hcont_poly.intervalIntegrable _ _) (hcont_J.intervalIntegrable _ _) fun x hx ↦ ?_
    have hx_nn : 0 ≤ x := by linarith [hx.1, hj₁_ge_one]
    have hlow_nn : 0 ≤ (1 - j₁ + x) * M := mul_nonneg (by linarith [hx.1]) hM_pos.le
    have hsq : ((1 - j₁ + x) * M) ^ 2 ≤ besselJ (n : ℝ) x ^ 2 :=
      pow_le_pow_left₀ hlow_nn (hlip x hx) 2
    have hrew : M ^ 2 * (x * (1 - j₁ + x) ^ 2) = x * ((1 - j₁ + x) * M) ^ 2 := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hsq hx_nn
  have hpoly_val : ∫ x in (j₁ - 1)..j₁, M ^ 2 * (x * (1 - j₁ + x) ^ 2) =
      (4 * j₁ - 1) / 12 * M ^ 2 := by
    let F : ℝ → ℝ := fun x ↦
      M ^ 2 * ((1 - j₁ + x) ^ 4 / 4 + (j₁ - 1) * (1 - j₁ + x) ^ 3 / 3)
    have hF_deriv : ∀ x ∈ uIcc (j₁ - 1) j₁,
        HasDerivAt F (M ^ 2 * (x * (1 - j₁ + x) ^ 2)) x := fun x _ ↦ by
      have hu : HasDerivAt (fun y : ℝ ↦ 1 - j₁ + y) 1 x := by
        simpa using (hasDerivAt_id' x).const_add (1 - j₁)
      have h1 : HasDerivAt (fun y : ℝ ↦ (1 - j₁ + y) ^ 4 / 4) ((1 - j₁ + x) ^ 3) x := by
        refine ((hu.pow 4).div_const 4).congr_deriv ?_; ring
      have h2 : HasDerivAt (fun y : ℝ ↦ (j₁ - 1) * (1 - j₁ + y) ^ 3 / 3)
          ((j₁ - 1) * (1 - j₁ + x) ^ 2) x := by
        refine (((hu.pow 3).const_mul (j₁ - 1)).div_const 3).congr_deriv ?_; ring
      refine ((h1.fun_add h2).const_mul (M ^ 2)).congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont_poly.intervalIntegrable _ _)]
    dsimp only [F]; ring
  have hfinal : ((n : ℝ) / 4) * M ^ 2 ≤ (4 * j₁ - 1) / 12 * M ^ 2 := by
    have hcoef : (n : ℝ) / 4 ≤ (4 * j₁ - 1) / 12 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg M)
  linarith

/-! ### Lommel $L^2$ normalization identity -/

/-- **Lommel integral identity** for `Real.besselJ (n : ℝ)`: for every `n : ℕ` and `a : ℝ`,
`∫ x in 0..a, x * J_n(x)^2 = (1 / 2) * (a^2 * J_n'(a)^2 + (a^2 - n^2) * J_n(a)^2)`. -/
theorem integral_mul_besselJ_natCast_sq (n : ℕ) (a : ℝ) :
    ∫ x in (0 : ℝ)..a, x * (besselJ (n : ℝ) x) ^ 2 =
      (1 / 2) * (a ^ 2 * deriv (besselJ (n : ℝ)) a ^ 2 +
        (a ^ 2 - (n : ℝ) ^ 2) * besselJ (n : ℝ) a ^ 2) := by
  let F : ℝ → ℝ := fun x ↦
    (1 / 2) * (x ^ 2 * deriv (besselJ (n : ℝ)) x ^ 2 +
      (x ^ 2 - (n : ℝ) ^ 2) * besselJ (n : ℝ) x ^ 2)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) a, HasDerivAt F (x * besselJ (n : ℝ) x ^ 2) x := fun x _ ↦ by
    have hJ := (analyticAt_besselJ_natCast n x).differentiableAt.hasDerivAt
    have hdJ := (analyticAt_besselJ_natCast n x).deriv.differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 * deriv (besselJ (n : ℝ)) y ^ 2)
        (2 * x * deriv (besselJ (n : ℝ)) x ^ 2 +
          x ^ 2 * (2 * deriv (besselJ (n : ℝ)) x * deriv (deriv (besselJ (n : ℝ))) x)) x :=
      ((hasDerivAt_pow 2 x).congr_deriv (by ring)).fun_mul
        ((hdJ.pow 2).congr_deriv (by ring))
    have h2 : HasDerivAt (fun y : ℝ ↦ (y ^ 2 - (n : ℝ) ^ 2) * besselJ (n : ℝ) y ^ 2)
        (2 * x * besselJ (n : ℝ) x ^ 2 +
          (x ^ 2 - (n : ℝ) ^ 2) * (2 * besselJ (n : ℝ) x * deriv (besselJ (n : ℝ)) x)) x :=
      (((hasDerivAt_pow 2 x).sub_const ((n : ℝ) ^ 2)).congr_deriv (by ring)).fun_mul
        ((hJ.pow 2).congr_deriv (by ring))
    refine ((h1.fun_add h2).const_mul (1 / 2)).congr_deriv ?_
    have ho := sq_mul_deriv_deriv_besselJ_int_add (n : ℤ) x
    rw [Int.cast_natCast] at ho
    linear_combination deriv (besselJ (n : ℝ)) x * ho
  have hcont : Continuous fun x : ℝ ↦ x * besselJ (n : ℝ) x ^ 2 :=
    continuous_id.mul ((continuous_besselJ_natCast n).pow 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 a)
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    cases n with
    | zero => simp
    | succ m =>
      have hJ0 : besselJ ((m + 1 : ℕ) : ℝ) 0 = 0 := by
        rw [besselJ_natCast_eq_pow_mul_besselJReduced, zero_div, zero_pow (Nat.succ_ne_zero m),
          zero_mul]
      rw [hJ0]; simp
  rw [hftc, hF0, sub_zero]

/-- **Rescaled Lommel $L^2$ normalization at a critical point**: for every `n : ℕ` and positive
root `a` of `J_n'`,
`∫ r in 0..1, r * J_n(a * r)^2 = (1 / 2) * (1 - n^2 / a^2) * J_n(a)^2`. -/
theorem integral_mul_besselJ_sq_of_deriv_eq_zero (n : ℕ) {a : ℝ} (ha : 0 < a)
    (hderiv : deriv (besselJ (n : ℝ)) a = 0) :
    ∫ r in (0 : ℝ)..1, r * (besselJ (n : ℝ) (a * r)) ^ 2 =
      (1 / 2) * (1 - (n : ℝ) ^ 2 / a ^ 2) * (besselJ (n : ℝ) a) ^ 2 := by
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun x : ℝ ↦ x * besselJ (n : ℝ) x ^ 2) (a := (0 : ℝ)) (b := 1) ha.ne'
  rw [mul_zero, mul_one, smul_eq_mul, integral_mul_besselJ_natCast_sq n a, hderiv] at hsub
  have hscale : ∫ r in (0 : ℝ)..1, (a * r) * besselJ (n : ℝ) (a * r) ^ 2 =
      a * ∫ r in (0 : ℝ)..1, r * besselJ (n : ℝ) (a * r) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ by ring
  rw [hscale] at hsub
  have h1 : ∫ r in (0 : ℝ)..1, r * besselJ (n : ℝ) (a * r) ^ 2 =
      a⁻¹ * (a⁻¹ * ((1 / 2) *
        (a ^ 2 * 0 ^ 2 + (a ^ 2 - (n : ℝ) ^ 2) * besselJ (n : ℝ) a ^ 2))) := by
    have := congrArg (a⁻¹ * ·) hsub
    rwa [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at this
  rw [h1]
  field_simp [ha.ne']
  ring

/-! ### Non-vacuity and sharpness witnesses -/

/-- Contrast witness at order `0`: `⨆ x : ℝ, |J_0(x)| = 1 = J_0(0)`, showing why
`Real.iSup_abs_besselJ_eq_first_deriv_zero` requires `1 ≤ n` (at `n = 0`, the global maximum is
attained at `0` rather than at `j'_{0, 1}`). -/
theorem iSup_abs_besselJ_zero_eq_one : (⨆ x : ℝ, |besselJ 0 x|) = 1 := by
  have hbdd : BddAbove (range fun x : ℝ ↦ |besselJ 0 x|) :=
    ⟨1, forall_mem_range.mpr fun x ↦ by simpa using abs_besselJ_int_le_one 0 x⟩
  refine le_antisymm (ciSup_le fun x ↦ by simpa using abs_besselJ_int_le_one 0 x) ?_
  have h0 : |besselJ 0 0| = 1 := by
    rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by simp, besselJ_natCast_eq_pow_mul_besselJReduced]
    simp
  exact h0.symm.trans_le (le_ciSup hbdd 0)

/-- Non-vacuity witness for `Real.abs_besselJ_gt_inv_two_sqrt` and
`Real.integral_mul_besselJ_sq_ge`: for every `n : ℕ`, there exists a positive zero `a` of `J_n'`
satisfying `2 * n ≤ a` (and in particular every `a = besselJDerivNatZero n k` is positive). -/
theorem exists_besselJDerivNatZero_ge_two_mul (n : ℕ) :
    ∃ k : ℕ, (2 * n : ℝ) ≤ besselJDerivNatZero n k := by
  obtain ⟨k, hk⟩ := (tendsto_atTop_atTop.mp (tendsto_besselJDerivNatZero_atTop n)) (2 * n : ℝ)
  exact ⟨k, hk k le_rfl⟩

end Real

end
