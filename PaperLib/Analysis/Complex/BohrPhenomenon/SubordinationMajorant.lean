module

public import PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Subordination Majorant Inequalities and Bohr Tails

This module extends the Bohr phenomenon and Lindelöf subordination theory on open disks
`Metric.ball (0 : ℂ) R` (`0 < R`) with:

1. **Shifted Bohr majorant tails** (`Complex.bohrTailSum`):
   $M_{f, N}(r) = \sum_{n=0}^\infty \|a_{n+N}(f)\|\,r^{n+N}$, together with algebraic API,
   nonnegativity, tail splitting (`Complex.bohrTailSum_succ_add`), and absolute convergence on
   `[0, R)` (`Complex.summable_bohrTailSum_of_ball`).
2. **Subordination majorant inequality** (`Complex.IsSubordinate.bohrMajorantSum_le_of_ball`,
   `Complex.IsSubordinate.bohrTailSum_one_le_of_ball`, and unit-disk specializations):
   if $h(z) = g(\omega(z))$ on $B(0, R)$ ($0 < R \le 1$) for a Schwarz map $\omega$, then
   $M_{h, N}(r) \le M_{g, N}(r)$ for $N \le 1$ and $0 \le r < R$, $r \le 1/3$, whereas sharpness
   fails for every $N \ge 2$ (`Complex.exists_isSubordinate_bohrTailSum_gt_of_two_le`).
3. **Derivative-ratio majorant inequality** (`Complex.bohrTailSum_one_le_mul_of_norm_deriv_le` and
   `Complex.bohrTailSum_one_le_mul_of_norm_deriv_le_unit`):
   if $g, h$ are holomorphic on $B(0, R)$ ($0 < R$) with $\|g'(z)\| \le k \|h'(z)\|$ ($k \ge 0$),
   then $M_{g, 1}(r) \le k\,M_{h, 1}(r)$ for $0 \le r \le R / 3$.
4. **Derivative-subordination tail inequality**
   (`Complex.IsSubordinate.bohrTailSum_one_le_of_deriv`): if $f, g$ are holomorphic on $B(0, 1)$
   with $f' \prec g'$, then $M_{f, 1}(r) \le M_{g, 1}(r)$ for $r \in [0, 1/3]$.

## Main declarations

- `Complex.bohrTailSum`, `Complex.bohrTailSum_def`, `Complex.bohrTailSum_apply`,
  `Complex.bohrTailSum_zero_eq_bohrMajorantSum`, `Complex.bohrTailSum_zero_left`,
  `Complex.bohrTailSum_nonneg`, `Complex.bohrTailSum_succ_add`,
  `Complex.summable_bohrTailSum_of_ball`.
- `Complex.IsSubordinate.bohrMajorantSum_le_of_ball`,
  `Complex.IsSubordinate.bohrTailSum_one_le_of_ball`,
  `Complex.IsSubordinate.bohrMajorantSum_le`,
  `Complex.IsSubordinate.bohrTailSum_one_le`,
  `Complex.IsSubordinate.bohrTailSum_le_of_le_one`,
  `Complex.exists_isSubordinate_bohrTailSum_gt_of_two_le`.
- `Complex.bohrTailSum_one_le_mul_of_norm_deriv_le`,
  `Complex.bohrTailSum_one_le_mul_of_norm_deriv_le_unit`.
- `Complex.IsSubordinate.bohrTailSum_one_le_of_deriv`.

## References

* Molla Basir Ahamed, Taimur Rahman, *Bohr inequality and Bohr-Rogosinski inequality for
  $K$-Quasiconformal harmonic mappings*, arXiv:2508.00012 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Complex

/-! ### Shifted Bohr majorant tails and disk rescaling -/

section BohrTailSum

/-- The shifted Bohr majorant tail $M_{f, N}(r) = \sum_{n=0}^\infty \|a_{n+N}(f)\|\,r^{n+N}$
of `f : ℂ → ℂ` starting at degree `N : ℕ`. -/
noncomputable def bohrTailSum (f : ℂ → ℂ) (N : ℕ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ‖taylorCoeffZero f (n + N)‖ * r ^ (n + N)

/-- Explicit function-level formula for `Complex.bohrTailSum`. -/
theorem bohrTailSum_def (f : ℂ → ℂ) (N : ℕ) :
    bohrTailSum f N = fun r : ℝ ↦ ∑' n : ℕ, ‖taylorCoeffZero f (n + N)‖ * r ^ (n + N) := by
  rfl

/-- Pointwise evaluation of `Complex.bohrTailSum`. -/
@[simp, grind =]
theorem bohrTailSum_apply (f : ℂ → ℂ) (N : ℕ) (r : ℝ) :
    bohrTailSum f N r = ∑' n : ℕ, ‖taylorCoeffZero f (n + N)‖ * r ^ (n + N) := by
  rfl

/-- At starting order `N = 0`, `Complex.bohrTailSum` coincides with `Complex.bohrMajorantSum`. -/
theorem bohrTailSum_zero_eq_bohrMajorantSum (f : ℂ → ℂ) (r : ℝ) :
    bohrTailSum f 0 r = bohrMajorantSum f r := by
  simp [bohrTailSum_apply, bohrMajorantSum_def]

/-- The shifted Bohr majorant tail of the zero function vanishes identically. -/
theorem bohrTailSum_zero_left (N : ℕ) (r : ℝ) : bohrTailSum 0 N r = 0 := by
  have hcoeff : ∀ k : ℕ, taylorCoeffZero (0 : ℂ → ℂ) k = 0 := fun k ↦ by
    rw [taylorCoeffZero_def]
    change iteratedDeriv k (fun _ : ℂ ↦ (0 : ℂ)) 0 / (k.factorial : ℂ) = 0
    rw [iteratedDeriv_const]
    split_ifs <;> simp
  simp [bohrTailSum_apply, hcoeff]

/-- For `1 ≤ N`, `Complex.bohrTailSum f N 0 = 0`. -/
theorem bohrTailSum_zero_right (f : ℂ → ℂ) {N : ℕ} (hN : 1 ≤ N) : bohrTailSum f N 0 = 0 := by
  rw [bohrTailSum_apply]
  have h0 (n : ℕ) : ‖taylorCoeffZero f (n + N)‖ * (0 : ℝ) ^ (n + N) = 0 := by
    rw [zero_pow (by omega : n + N ≠ 0), mul_zero]
  simp only [h0, tsum_zero]

/-- At order `N = 0` and radius `r = 0`, `Complex.bohrTailSum f 0 0 = ‖f 0‖`. -/
theorem bohrTailSum_zero_zero (f : ℂ → ℂ) : bohrTailSum f 0 0 = ‖f 0‖ := by
  rw [bohrTailSum_zero_eq_bohrMajorantSum, bohrMajorantSum_zero]

/-- Nonnegativity of `Complex.bohrTailSum f N r` for `0 ≤ r`. -/
theorem bohrTailSum_nonneg (f : ℂ → ℂ) (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ bohrTailSum f N r := by
  rw [bohrTailSum_apply]
  exact tsum_nonneg fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr (n + N))

/-- One-step tail recurrence `bohrTailSum f (N + 1) r + ‖a_N(f)‖ * r ^ N = bohrTailSum f N r`
whenever the `N`-tail series is summable. -/
theorem bohrTailSum_succ_add {f : ℂ → ℂ} {N : ℕ} {r : ℝ}
    (hs : Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + N)‖ * r ^ (n + N))) :
    bohrTailSum f (N + 1) r + ‖taylorCoeffZero f N‖ * r ^ N = bohrTailSum f N r := by
  rw [bohrTailSum_apply, bohrTailSum_apply, hs.tsum_eq_zero_add, zero_add, add_comm]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [add_assoc, add_comm 1 N]

private lemma taylorCoeffZero_comp_real_mul {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (n : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ f ((R : ℂ) * z)) n = taylorCoeffZero f n * (R : ℂ) ^ n := by
  have hmem : ∀ z ∈ Metric.ball (0 : ℂ) 1, (R : ℂ) * z ∈ Metric.ball (0 : ℂ) R := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hR
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (taylorCoeffZero f k * (R : ℂ) ^ k) * z ^ k) (f ((R : ℂ) * z)) := by
    intro z hz
    have hs := hasSum_taylorSeries_on_ball hf (hmem z hz)
    refine hs.congr_fun fun k ↦ ?_
    simp only [taylorCoeffZero_def, sub_zero, smul_eq_mul, div_eq_inv_mul, mul_pow]
    ring
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum n

/-- Absolute convergence of the `N`-th Bohr tail series on `[0, R)` for functions holomorphic on
`Metric.ball (0 : ℂ) R`. -/
theorem summable_bohrTailSum_of_ball {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + N)‖ * r ^ (n + N)) := by
  have hR : 0 < R := hr0.trans_lt hrR
  have hg : DifferentiableOn ℂ (fun z : ℂ ↦ f ((R : ℂ) * z)) (Metric.ball 0 1) := by
    refine hf.comp ((differentiableOn_id).const_mul (R : ℂ)) fun z hz ↦ ?_
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hR
  have hs1 := summable_norm_taylorCoeffZero_mul_pow hg
    ⟨div_nonneg hr0 hR.le, (div_lt_one hR).mpr hrR⟩
  have hs_full : Summable (fun k : ℕ ↦ ‖taylorCoeffZero f k‖ * r ^ k) := by
    refine hs1.congr fun k ↦ ?_
    rw [taylorCoeffZero_comp_real_mul hR hf k, norm_mul, norm_pow, norm_real,
      Real.norm_of_nonneg hR.le, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k hR.ne')]
  exact (summable_nat_add_iff N).mpr hs_full

private lemma bohrTailSum_comp_real_mul {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (N : ℕ) (r : ℝ) :
    bohrTailSum (fun z : ℂ ↦ f ((R : ℂ) * z)) N (r / R) = bohrTailSum f N r := by
  simp only [bohrTailSum_apply]
  refine tsum_congr fun n ↦ ?_
  rw [taylorCoeffZero_comp_real_mul hR hf (n + N), norm_mul, norm_pow, norm_real,
    Real.norm_of_nonneg hR.le, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero (n + N) hR.ne')]

private lemma bohrMajorantSum_eq_norm_zero_add_bohrTailSum_one {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) :
    bohrMajorantSum f r = ‖f 0‖ + bohrTailSum f 1 r := by
  have hs := summable_bohrTailSum_of_ball hf 0 hr0 hrR
  have hrec := bohrTailSum_succ_add hs
  rw [bohrTailSum_zero_eq_bohrMajorantSum, zero_add, taylorCoeffZero_zero, pow_zero, mul_one,
    add_comm] at hrec
  exact hrec.symm

end BohrTailSum

/-! ### Subordination majorant inequality for `N ≤ 1` and sharpness for `N ≥ 2` -/

section SubordinationMajorant

private lemma taylorCoeffZero_eq_zero_of_norm_le_pow {f : ℂ → ℂ} {R ρ C : ℝ} {m : ℕ} (hρ : 0 < ρ)
    (hρR : ρ ≤ R) (hC : 0 ≤ C) (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖f z‖ ≤ C * ‖z‖ ^ (m + 1)) :
    ∀ k ≤ m, taylorCoeffZero f k = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_contra hne
    have hck_pos : 0 < ‖taylorCoeffZero f k‖ := norm_pos_iff.mpr hne
    have hρ2_pos : 0 < ρ / 2 := half_pos hρ
    have hρ2_lt : ρ / 2 < R := (half_lt_self hρ).trans_le hρR
    have hs_tail : Summable (fun j : ℕ ↦ ‖taylorCoeffZero f (j + (k + 1))‖ * (ρ / 2) ^ j) := by
      have hs0 := summable_bohrTailSum_of_ball hf (k + 1) hρ2_pos.le hρ2_lt
      have hpow_ne : (ρ / 2) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hρ2_pos.ne'
      refine (hs0.mul_right ((ρ / 2) ^ (k + 1))⁻¹).congr fun j ↦ ?_
      rw [pow_add]
      field_simp [hpow_ne]
    let M : ℝ := ∑' j : ℕ, ‖taylorCoeffZero f (j + (k + 1))‖ * (ρ / 2) ^ j
    let K : ℝ := C * ρ ^ (m - k) + M + 1
    have hK_pos : 0 < K := by
      have hM_nn : 0 ≤ M :=
        tsum_nonneg fun j ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hρ2_pos.le j)
      have hC_nn : 0 ≤ C * ρ ^ (m - k) := mul_nonneg hC (pow_nonneg hρ.le (m - k))
      linarith
    let t : ℝ := min (ρ / 4) (‖taylorCoeffZero f k‖ / (2 * K))
    have ht_pos : 0 < t := lt_min (by linarith) (div_pos hck_pos (by linarith))
    have ht_lt_half : t < ρ / 2 := (min_le_left _ _).trans_lt (by linarith)
    have ht_lt_ρ : t < ρ := ht_lt_half.trans (half_lt_self hρ)
    let w : ℂ := (t : ℂ)
    have hw_mem_ρ : w ∈ Metric.ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ht_pos.le]
      exact ht_lt_ρ
    have hw_mem_R : w ∈ Metric.ball (0 : ℂ) R := ball_subset_ball hρR hw_mem_ρ
    have hw_norm : ‖w‖ = t := by rw [norm_real, Real.norm_of_nonneg ht_pos.le]
    have hsum_w : HasSum (fun n : ℕ ↦ taylorCoeffZero f n * w ^ n) (f w) :=
      (hasSum_taylorSeries_on_ball hf hw_mem_R).congr_fun fun n ↦ by
        simp only [taylorCoeffZero_def, sub_zero, smul_eq_mul, div_eq_inv_mul]
        ring
    have hrem : HasSum (fun j : ℕ ↦ taylorCoeffZero f (j + (k + 1)) * w ^ (j + (k + 1)))
        (f w - ∑ n ∈ Finset.range (k + 1), taylorCoeffZero f n * w ^ n) :=
      (hasSum_nat_add_iff' (k + 1)).mpr hsum_w
    have hpart : ∑ n ∈ Finset.range (k + 1), taylorCoeffZero f n * w ^ n =
        taylorCoeffZero f k * w ^ k := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      intro n hn
      rw [ih n (Finset.mem_range.mp hn) ((Finset.mem_range.mp hn).le.trans hk), zero_mul]
    rw [hpart] at hrem
    have hs_rem :
        Summable (fun j : ℕ ↦ ‖taylorCoeffZero f (j + (k + 1)) * w ^ (j + (k + 1))‖) := by
      refine (hs_tail.mul_left (t ^ (k + 1))).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun j ↦ ?_
      rw [norm_mul, norm_pow, hw_norm, pow_add]
      have h1 : t ^ j ≤ (ρ / 2) ^ j := pow_le_pow_left₀ ht_pos.le ht_lt_half.le j
      calc ‖taylorCoeffZero f (j + (k + 1))‖ * (t ^ j * t ^ (k + 1))
          = t ^ (k + 1) * (‖taylorCoeffZero f (j + (k + 1))‖ * t ^ j) := by ring
        _ ≤ t ^ (k + 1) * (‖taylorCoeffZero f (j + (k + 1))‖ * (ρ / 2) ^ j) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (pow_nonneg ht_pos.le _)
    have hrem_le : ‖f w - taylorCoeffZero f k * w ^ k‖ ≤ M * t ^ (k + 1) := by
      rw [← hrem.tsum_eq]
      refine (norm_tsum_le_tsum_norm hs_rem).trans ?_
      have hterm_eq : (fun j : ℕ ↦ ‖taylorCoeffZero f (j + (k + 1)) * w ^ (j + (k + 1))‖) =
          fun j : ℕ ↦ t ^ (k + 1) * (‖taylorCoeffZero f (j + (k + 1))‖ * t ^ j) := by
        ext j
        rw [norm_mul, norm_pow, hw_norm, pow_add]
        ring
      rw [hterm_eq, tsum_mul_left, mul_comm (t ^ (k + 1))]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht_pos.le (k + 1))
      refine Summable.tsum_le_tsum (fun j ↦ ?_) ?_ hs_tail
      · exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ ht_pos.le ht_lt_half.le j) (norm_nonneg _)
      · exact hs_tail.of_nonneg_of_le
          (fun j ↦ mul_nonneg (norm_nonneg _) (pow_nonneg ht_pos.le j))
          (fun j ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ ht_pos.le ht_lt_half.le j) (norm_nonneg _))
    have hfw_le : ‖f w‖ ≤ C * ρ ^ (m - k) * t ^ (k + 1) := by
      have hb := hbound w hw_mem_ρ
      rw [hw_norm] at hb
      have hexp : m + 1 = (m - k) + (k + 1) := by omega
      rw [hexp, pow_add] at hb
      have hpow_le : t ^ (m - k) ≤ ρ ^ (m - k) :=
        pow_le_pow_left₀ ht_pos.le ht_lt_ρ.le (m - k)
      calc ‖f w‖ ≤ C * (t ^ (m - k) * t ^ (k + 1)) := hb
        _ ≤ C * (ρ ^ (m - k) * t ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg ht_pos.le (k + 1))) hC
        _ = C * ρ ^ (m - k) * t ^ (k + 1) := by ring
    have hck_t : ‖taylorCoeffZero f k‖ * t ^ k ≤ (C * ρ ^ (m - k) + M) * t ^ (k + 1) := by
      have htri :
          ‖taylorCoeffZero f k * w ^ k‖ ≤ ‖f w‖ + ‖f w - taylorCoeffZero f k * w ^ k‖ := by
        simpa using norm_sub_le (f w) (f w - taylorCoeffZero f k * w ^ k)
      rw [norm_mul, norm_pow, hw_norm] at htri
      linarith
    have hck_le : ‖taylorCoeffZero f k‖ ≤ (C * ρ ^ (m - k) + M) * t := by
      rw [pow_succ', ← mul_assoc] at hck_t
      exact le_of_mul_le_mul_right hck_t (pow_pos ht_pos k)
    have ht_le_k : t ≤ ‖taylorCoeffZero f k‖ / (2 * K) := min_le_right _ _
    have hK_t : (C * ρ ^ (m - k) + M) * t < K * t :=
      mul_lt_mul_of_pos_right (by dsimp [K]; linarith) ht_pos
    have hKt_le : K * t ≤ ‖taylorCoeffZero f k‖ / 2 := by
      calc K * t ≤ K * (‖taylorCoeffZero f k‖ / (2 * K)) :=
            mul_le_mul_of_nonneg_left ht_le_k hK_pos.le
        _ = ‖taylorCoeffZero f k‖ / 2 := by field_simp [hK_pos.ne']
    linarith

private lemma taylorCoeffZero_pow_isSchwarzMap_eq {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) (n k : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ ω z ^ n) k =
      if k < n then 0 else taylorCoeffZero (dslope ω 0 ^ n) (k - n) := by
  let φ : ℂ → ℂ := dslope ω 0
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
  have hφ_pow_diff : DifferentiableOn ℂ (φ ^ n) (Metric.ball 0 1) := hφ_diff.pow n
  have hω_eq : ∀ z : ℂ, ω z = z * φ z := fun z ↦ by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
    exact h.symm
  let c : ℕ → ℂ := fun m ↦ if m < n then 0 else taylorCoeffZero (φ ^ n) (m - n)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ c m * z ^ m) (ω z ^ n) := fun z hz ↦ by
    have hbase : HasSum (fun j : ℕ ↦ taylorCoeffZero (φ ^ n) j * z ^ j) ((φ ^ n) z) :=
      hasSum_taylorCoeffZero_mul_pow hφ_pow_diff hz
    have hmul : HasSum (fun j : ℕ ↦ taylorCoeffZero (φ ^ n) j * z ^ (j + n))
        (z ^ n * (φ ^ n) z) := by
      refine (hbase.mul_left (z ^ n)).congr_fun fun j ↦ ?_
      rw [pow_add]
      ring
    have hzero : ∑ m ∈ Finset.range n, c m * z ^ m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp [c, Finset.mem_range.mp hm]
    have hfull : HasSum (fun m : ℕ ↦ c m * z ^ m) (z ^ n * (φ ^ n) z) := by
      refine (hasSum_nat_add_iff' n).mp ?_
      rw [hzero, sub_zero]
      refine hmul.congr_fun fun j ↦ ?_
      have hnot : ¬ (j + n < n) := by omega
      simp [c, hnot]
    have hpow : z ^ n * (φ ^ n) z = ω z ^ n := by
      rw [Pi.pow_apply, hω_eq z, mul_pow]
    rwa [hpow] at hfull
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum k

private lemma bohrMajorantSum_pow_isSchwarzMap_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) (n : ℕ)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    bohrMajorantSum (fun z : ℂ ↦ ω z ^ n) r ≤ r ^ n := by
  let φ : ℂ → ℂ := dslope ω 0
  have hφ_schur : IsDiskSchur φ :=
    isDiskSchur_iff.mpr
      ⟨(_root_.Complex.differentiableOn_dslope
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn,
        fun _ hz ↦ hω.norm_dslope_le_one hz⟩
  have hr1 : r < 1 := by linarith [hr.2]
  have hω_pow_diff : DifferentiableOn ℂ (fun z : ℂ ↦ ω z ^ n) (Metric.ball 0 1) :=
    hω.differentiableOn.pow n
  have hsum_lhs := summable_norm_taylorCoeffZero_mul_pow hω_pow_diff ⟨hr.1, hr1⟩
  have hzero : ∑ k ∈ Finset.range n, ‖taylorCoeffZero (fun z : ℂ ↦ ω z ^ n) k‖ * r ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [taylorCoeffZero_pow_isSchwarzMap_eq hω n k,
      ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_range.mp hk) hnot, norm_zero, zero_mul]
  have hsplit := ((hasSum_nat_add_iff' n).mpr hsum_lhs.hasSum).tsum_eq
  rw [hzero, sub_zero] at hsplit
  have heq : bohrMajorantSum (fun z : ℂ ↦ ω z ^ n) r = r ^ n * bohrMajorantSum (φ ^ n) r := by
    rw [bohrMajorantSum_def, bohrMajorantSum_def, ← hsplit, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hnot : ¬ (j + n < n) := by omega
    rw [taylorCoeffZero_pow_isSchwarzMap_eq hω n (j + n),
      ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hnot, Nat.add_sub_cancel, pow_add]
    ring
  rw [heq]
  calc r ^ n * bohrMajorantSum (φ ^ n) r ≤ r ^ n * 1 :=
        mul_le_mul_of_nonneg_left ((hφ_schur.pow n).bohrMajorantSum_le_one hr) (pow_nonneg hr.1 n)
    _ = r ^ n := mul_one _

private lemma taylorCoeffZero_comp_schwarz_eq {h g ω : ℂ → ℂ} {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R)) (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hω : IsSchwarzMap ω) (heq : ∀ z ∈ Metric.ball (0 : ℂ) R, h z = g (ω z)) {m : ℕ}
    (hm : 1 ≤ m) :
    taylorCoeffZero h m =
      ∑ n ∈ Finset.Icc 1 m, taylorCoeffZero g n * taylorCoeffZero (fun z : ℂ ↦ ω z ^ n) m := by
  let S : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.range (m + 1), taylorCoeffZero g n * ω z ^ n
  let D : ℂ → ℂ := fun z ↦ h z - S z
  have hω_diff_R : DifferentiableOn ℂ ω (Metric.ball 0 R) :=
    hω.differentiableOn.mono (ball_subset_ball hR1)
  have hS_diff : DifferentiableOn ℂ S (Metric.ball 0 R) :=
    DifferentiableOn.fun_sum fun n _ ↦ (hω_diff_R.pow n).const_mul (taylorCoeffZero g n)
  have hD_diff : DifferentiableOn ℂ D (Metric.ball 0 R) := hh.sub hS_diff
  have hR2_pos : 0 < R / 2 := half_pos hR0
  have hs_g : Summable (fun k : ℕ ↦ ‖taylorCoeffZero g (k + (m + 1))‖ * (R / 2) ^ k) := by
    have hs0 := summable_bohrTailSum_of_ball hg (m + 1) hR2_pos.le (half_lt_self hR0)
    have hpow_ne : (R / 2) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hR2_pos.ne'
    refine (hs0.mul_right ((R / 2) ^ (m + 1))⁻¹).congr fun k ↦ ?_
    rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one]
  let C : ℝ := ∑' k : ℕ, ‖taylorCoeffZero g (k + (m + 1))‖ * (R / 2) ^ k
  have hC_nn : 0 ≤ C := tsum_nonneg fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR2_pos.le k)
  have hD_bound : ∀ z ∈ Metric.ball (0 : ℂ) (R / 2), ‖D z‖ ≤ C * ‖z‖ ^ (m + 1) := by
    intro z hz
    have hzR : z ∈ Metric.ball (0 : ℂ) R := ball_subset_ball (half_le_self hR0.le) hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball hR1 hzR
    have hωz_norm : ‖ω z‖ ≤ ‖z‖ := hω.norm_le_norm hz1
    have hz_lt : ‖z‖ < R / 2 := mem_ball_zero_iff.mp hz
    have hωz_mem : ω z ∈ Metric.ball (0 : ℂ) R :=
      mem_ball_zero_iff.mpr (hωz_norm.trans_lt (hz_lt.trans (half_lt_self hR0)))
    have hsum_ω : HasSum (fun n : ℕ ↦ taylorCoeffZero g n * ω z ^ n) (g (ω z)) :=
      (hasSum_taylorSeries_on_ball hg hωz_mem).congr_fun fun n ↦ by
        simp only [taylorCoeffZero_def, sub_zero, smul_eq_mul, div_eq_inv_mul]
        ring
    have hrem :
        HasSum (fun k : ℕ ↦ taylorCoeffZero g (k + (m + 1)) * ω z ^ (k + (m + 1))) (D z) := by
      simpa [D, S, heq z hzR] using (hasSum_nat_add_iff' (m + 1)).mpr hsum_ω
    have hterm_le : ∀ k : ℕ, ‖taylorCoeffZero g (k + (m + 1)) * ω z ^ (k + (m + 1))‖ ≤
        ‖z‖ ^ (m + 1) * (‖taylorCoeffZero g (k + (m + 1))‖ * (R / 2) ^ k) := fun k ↦ by
      rw [norm_mul, norm_pow, pow_add]
      have h1 : ‖ω z‖ ^ (m + 1) ≤ ‖z‖ ^ (m + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) hωz_norm (m + 1)
      have h2 : ‖ω z‖ ^ k ≤ (R / 2) ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) (hωz_norm.trans hz_lt.le) k
      calc ‖taylorCoeffZero g (k + (m + 1))‖ * (‖ω z‖ ^ k * ‖ω z‖ ^ (m + 1))
          ≤ ‖taylorCoeffZero g (k + (m + 1))‖ * ((R / 2) ^ k * ‖z‖ ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h2 h1 (pow_nonneg (norm_nonneg _) _) (pow_nonneg hR2_pos.le k))
              (norm_nonneg _)
        _ = ‖z‖ ^ (m + 1) * (‖taylorCoeffZero g (k + (m + 1))‖ * (R / 2) ^ k) := by ring
    have hs_rem :
        Summable (fun k : ℕ ↦ ‖taylorCoeffZero g (k + (m + 1)) * ω z ^ (k + (m + 1))‖) :=
      (hs_g.mul_left (‖z‖ ^ (m + 1))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    rw [← hrem.tsum_eq]
    refine (norm_tsum_le_tsum_norm hs_rem).trans ?_
    exact (hs_rem.tsum_le_tsum hterm_le (hs_g.mul_left (‖z‖ ^ (m + 1)))).trans_eq
      (by rw [tsum_mul_left, mul_comm])
  have hDm_zero : taylorCoeffZero D m = 0 :=
    taylorCoeffZero_eq_zero_of_norm_le_pow hR2_pos (half_le_self hR0.le) hC_nn hD_diff hD_bound m
      le_rfl
  have h0_nhds : Metric.ball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self hR0)
  have hh_cd : ContDiffAt ℂ m h 0 := (hh.analyticAt h0_nhds).contDiffAt
  have hS_cd : ContDiffAt ℂ m S 0 := (hS_diff.analyticAt h0_nhds).contDiffAt
  have hterm_cd : ∀ n ∈ Finset.range (m + 1),
      ContDiffAt ℂ m (fun z : ℂ ↦ taylorCoeffZero g n * ω z ^ n) 0 := fun n _ ↦
    contDiffAt_const.mul ((hω_diff_R.pow n).analyticAt h0_nhds).contDiffAt
  have hD_sub : iteratedDeriv m D 0 = iteratedDeriv m h 0 - iteratedDeriv m S 0 :=
    iteratedDeriv_sub hh_cd hS_cd
  have hS_sum : iteratedDeriv m S 0 =
      ∑ n ∈ Finset.range (m + 1),
        taylorCoeffZero g n * iteratedDeriv m (fun z : ℂ ↦ ω z ^ n) 0 := by
    change iteratedDeriv m
      (fun z ↦ ∑ n ∈ Finset.range (m + 1), taylorCoeffZero g n * ω z ^ n) 0 = _
    rw [iteratedDeriv_fun_sum hterm_cd]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [iteratedDeriv_const_mul_field]
  rw [taylorCoeffZero_def, hD_sub, sub_div, sub_eq_zero] at hDm_zero
  rw [taylorCoeffZero_def, hDm_zero, hS_sum, Finset.sum_div]
  have hsplit : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0_const : (fun z : ℂ ↦ ω z ^ 0) = fun _ ↦ (1 : ℂ) := by ext; simp
  have h0_zero : iteratedDeriv m (fun z : ℂ ↦ ω z ^ 0) 0 = 0 := by
    rw [h0_const, iteratedDeriv_const]
    exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)
  rw [h0_zero, mul_zero, zero_div, zero_add]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_div_assoc]
  simp only [taylorCoeffZero_def]

/-- **Subordination Bohr tail inequality of order `1` on `Metric.ball (0 : ℂ) R`**: if
$0 < R \le 1$, $h$ and $g$ are holomorphic on $B(0, R)$, and $h(z) = g(\omega(z))$ on $B(0, R)$
for some Schwarz map $\omega \in \Omega$, then $M_{h, 1}(r) \le M_{g, 1}(r)$ for all $0 \le r < R$
with $r \le 1/3$. -/
theorem IsSubordinate.bohrTailSum_one_le_of_ball {h g : ℂ → ℂ} {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R)) (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hsub : ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, h z = g (ω z))
    {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (hr3 : r ≤ 1 / 3) :
    bohrTailSum h 1 r ≤ bohrTailSum g 1 r := by
  obtain ⟨ω, hω, heq⟩ := hsub
  have hs_h := summable_bohrTailSum_of_ball hh 1 hr0 hrR
  have hs_g := summable_bohrTailSum_of_ball hg 1 hr0 hrR
  rw [bohrTailSum_apply, bohrTailSum_apply]
  refine le_of_tendsto hs_h.hasSum.tendsto_sum_nat (Eventually.of_forall fun M ↦ ?_)
  let a : ℕ → ℝ := fun m ↦ ‖taylorCoeffZero h (m + 1)‖ * r ^ (m + 1)
  let b : ℕ → ℝ := fun n ↦ ‖taylorCoeffZero g (n + 1)‖
  let w : ℕ → ℕ → ℝ := fun n m ↦ ‖taylorCoeffZero (fun z ↦ ω z ^ (n + 1)) (m + 1)‖ * r ^ (m + 1)
  have ha_le : ∀ m : ℕ, a m ≤ ∑ n ∈ Finset.range (m + 1), b n * w n m := fun m ↦ by
    dsimp [a, b, w]
    rw [taylorCoeffZero_comp_schwarz_eq hR0 hR1 hh hg hω heq (Nat.le_add_left 1 m)]
    have htri : ‖∑ n ∈ Finset.Icc 1 (m + 1),
          taylorCoeffZero g n * taylorCoeffZero (fun z ↦ ω z ^ n) (m + 1)‖ ≤
        ∑ n ∈ Finset.Icc 1 (m + 1),
          ‖taylorCoeffZero g n‖ * ‖taylorCoeffZero (fun z ↦ ω z ^ n) (m + 1)‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
    have hshift : ∑ n ∈ Finset.Icc 1 (m + 1),
          ‖taylorCoeffZero g n‖ * ‖taylorCoeffZero (fun z ↦ ω z ^ n) (m + 1)‖ =
        ∑ n ∈ Finset.range (m + 1),
          b n * ‖taylorCoeffZero (fun z ↦ ω z ^ (n + 1)) (m + 1)‖ := by
      have hbij : ∑ n ∈ Finset.range (m + 1),
            b n * ‖taylorCoeffZero (fun z ↦ ω z ^ (n + 1)) (m + 1)‖ =
          ∑ n ∈ Finset.Icc 1 (m + 1),
            ‖taylorCoeffZero g n‖ * ‖taylorCoeffZero (fun z ↦ ω z ^ n) (m + 1)‖ := by
        refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_range] at hn; simp only [Finset.mem_Icc]; omega
        · intro _ _ _ _ h; omega
        · intro n hn
          simp only [Finset.mem_Icc] at hn
          exact ⟨n - 1, by simp [Finset.mem_range]; omega, by omega⟩
        · intro _ _; rfl
      exact hbij.symm
    calc ‖∑ n ∈ Finset.Icc 1 (m + 1),
          taylorCoeffZero g n * taylorCoeffZero (fun z ↦ ω z ^ n) (m + 1)‖ * r ^ (m + 1)
        ≤ (∑ n ∈ Finset.range (m + 1),
            b n * ‖taylorCoeffZero (fun z ↦ ω z ^ (n + 1)) (m + 1)‖) * r ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (htri.trans_eq hshift) (pow_nonneg hr0 (m + 1))
      _ = ∑ n ∈ Finset.range (m + 1), b n * w n m := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ ↦ by dsimp [b, w]; ring
  have hpart_le : ∑ m ∈ Finset.range M, a m ≤
      ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, b n * w n m := by
    refine Finset.sum_le_sum fun m hm ↦ (ha_le m).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ ↦
      mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _))
    intro n hn
    rw [Finset.mem_range] at hm hn ⊢
    omega
  rw [Finset.sum_comm] at hpart_le
  refine hpart_le.trans ?_
  calc ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M, b n * w n m
      = ∑ n ∈ Finset.range M, b n * ∑ m ∈ Finset.range M, w n m :=
        Finset.sum_congr rfl fun n _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ n ∈ Finset.range M, b n * r ^ (n + 1) := by
        refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hr1 : r < 1 := by linarith
        have hdiff_pow : DifferentiableOn ℂ (fun z : ℂ ↦ ω z ^ (n + 1)) (Metric.ball 0 1) :=
          hω.differentiableOn.pow (n + 1)
        have hs_w : Summable (fun m : ℕ ↦ w n m) :=
          summable_bohrTailSum_of_ball hdiff_pow 1 hr0 hr1
        have hsum_w_le : ∑' m : ℕ, w n m ≤ r ^ (n + 1) := by
          have h0 : ‖taylorCoeffZero (fun z ↦ ω z ^ (n + 1)) 0‖ * r ^ 0 = 0 := by
            rw [taylorCoeffZero_pow_isSchwarzMap_eq hω (n + 1) 0,
              ite_eq_left_iff.mpr (fun hnot ↦ absurd (Nat.succ_pos n) hnot)]
            simp
          have hmaj := bohrMajorantSum_pow_isSchwarzMap_le hω (n + 1) ⟨hr0, hr3⟩
          have hs_full := summable_bohrTailSum_of_ball hdiff_pow 0 hr0 hr1
          have hrec := bohrTailSum_succ_add hs_full
          rw [zero_add, h0, add_zero, bohrTailSum_zero_eq_bohrMajorantSum] at hrec
          have hmaj' : bohrTailSum (fun z : ℂ ↦ ω z ^ (n + 1)) 1 r ≤ r ^ (n + 1) := by rwa [hrec]
          simpa [bohrTailSum_apply, w] using hmaj'
        exact (hs_w.sum_le_tsum (Finset.range M) fun m _ ↦
          mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)).trans hsum_w_le
    _ ≤ ∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1) :=
        hs_g.sum_le_tsum (Finset.range M) fun n _ ↦
          mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)

/-- **Subordination Bohr majorant inequality on `Metric.ball (0 : ℂ) R`**: if $0 < R \le 1$,
$h$ and $g$ are holomorphic on $B(0, R)$, and $h(z) = g(\omega(z))$ on $B(0, R)$ for some Schwarz
map $\omega \in \Omega$, then $M_h(r) \le M_g(r)$ for all $0 \le r < R$ with $r \le 1/3$. -/
theorem IsSubordinate.bohrMajorantSum_le_of_ball {h g : ℂ → ℂ} {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R)) (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hsub : ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, h z = g (ω z))
    {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (hr3 : r ≤ 1 / 3) :
    bohrMajorantSum h r ≤ bohrMajorantSum g r := by
  obtain ⟨ω, hω, heq⟩ := hsub
  have h0_eq : h 0 = g 0 := by rw [heq 0 (mem_ball_self hR0), hω.map_zero]
  rw [bohrMajorantSum_eq_norm_zero_add_bohrTailSum_one hh hr0 hrR,
    bohrMajorantSum_eq_norm_zero_add_bohrTailSum_one hg hr0 hrR, h0_eq]
  exact add_le_add le_rfl
    (IsSubordinate.bohrTailSum_one_le_of_ball hR0 hR1 hh hg ⟨ω, hω, heq⟩ hr0 hrR hr3)

/-- **Subordination Bohr majorant inequality on the unit disk**: if $h, g$ are holomorphic on
`Metric.ball (0 : ℂ) 1` and `IsSubordinate h g`, then `bohrMajorantSum h r ≤ bohrMajorantSum g r`
for every `r ∈ Set.Icc (0 : ℝ) (1 / 3)`. -/
theorem IsSubordinate.bohrMajorantSum_le {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hsub : IsSubordinate h g) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    bohrMajorantSum h r ≤ bohrMajorantSum g r := by
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp hsub
  exact IsSubordinate.bohrMajorantSum_le_of_ball one_pos le_rfl hh hg
    ⟨ω, hω, fun z hz ↦ heq hz⟩ hr.1 (by linarith [hr.2]) hr.2

/-- **Subordination Bohr tail inequality of order `1` on the unit disk**: if $h, g$ are
holomorphic on `Metric.ball (0 : ℂ) 1` and `IsSubordinate h g`, then
`bohrTailSum h 1 r ≤ bohrTailSum g 1 r` for every `r ∈ Set.Icc (0 : ℝ) (1 / 3)`. -/
theorem IsSubordinate.bohrTailSum_one_le {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hsub : IsSubordinate h g) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    bohrTailSum h 1 r ≤ bohrTailSum g 1 r := by
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp hsub
  exact IsSubordinate.bohrTailSum_one_le_of_ball one_pos le_rfl hh hg
    ⟨ω, hω, fun z hz ↦ heq hz⟩ hr.1 (by linarith [hr.2]) hr.2

/-- Unified subordination Bohr tail inequality for `N ≤ 1`: if $h, g$ are holomorphic on
`Metric.ball (0 : ℂ) 1` and `IsSubordinate h g`, then `bohrTailSum h N r ≤ bohrTailSum g N r`
for every `N ≤ 1` and `r ∈ Set.Icc (0 : ℝ) (1 / 3)`. -/
theorem IsSubordinate.bohrTailSum_le_of_le_one {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hsub : IsSubordinate h g) {N : ℕ} (hN : N ≤ 1) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    bohrTailSum h N r ≤ bohrTailSum g N r := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN with rfl | rfl
  · rw [bohrTailSum_zero_eq_bohrMajorantSum, bohrTailSum_zero_eq_bohrMajorantSum]
    exact hsub.bohrMajorantSum_le hh hg hr
  · exact hsub.bohrTailSum_one_le hh hg hr

/-- **Counterexample showing failure of subordination majorant dominance for `N ≥ 2`**: for every
`2 ≤ N`, the monomial $h(z) = z^N$ is subordinate to $g(z) = z$ on `Metric.ball (0 : ℂ) 1`, yet
`bohrTailSum g N (1 / 3) < bohrTailSum h N (1 / 3)`. -/
theorem exists_isSubordinate_bohrTailSum_gt_of_two_le {N : ℕ} (hN : 2 ≤ N) :
    ∃ h g : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball 0 1) ∧
      DifferentiableOn ℂ g (Metric.ball 0 1) ∧ IsSubordinate h g ∧
      bohrTailSum g N (1 / 3) < bohrTailSum h N (1 / 3) := by
  let h : ℂ → ℂ := fun z ↦ z ^ N
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := differentiableOn_id.pow N
  have hω : IsSchwarzMap h :=
    isSchwarzMap_iff.mpr
      ⟨hh_diff, fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_pow]
        exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega),
        zero_pow (by omega)⟩
  have hsub : IsSubordinate h id := isSubordinate_iff.mpr ⟨h, hω, fun _ _ ↦ rfl⟩
  have hcoeff_id : ∀ k : ℕ, 2 ≤ k → taylorCoeffZero id k = 0 := fun k hk ↦ by
    have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun m : ℕ ↦ (if m = 1 then (1 : ℂ) else 0) * z ^ m) (id z) := fun z _ ↦ by
      simpa using hasSum_single 1 (f := fun m : ℕ ↦ (if m = 1 then (1 : ℂ) else 0) * z ^ m)
        fun m hm ↦ by simp [hm]
    rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum k]
    exact ite_eq_right_iff.mpr fun h1 ↦ absurd h1 (by omega)
  have hcoeff_h : ∀ n : ℕ, taylorCoeffZero h (n + N) = if n = 0 then 1 else 0 := fun n ↦ by
    have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun m : ℕ ↦ (if m = N then (1 : ℂ) else 0) * z ^ m) (h z) := fun z _ ↦ by
      simpa [h] using hasSum_single N (f := fun m : ℕ ↦ (if m = N then (1 : ℂ) else 0) * z ^ m)
        fun m hm ↦ by simp [hm]
    rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + N)]
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp [hn0]
  have hid_tail : bohrTailSum id N (1 / 3) = 0 := by
    rw [bohrTailSum_apply]
    have h0 (n : ℕ) : ‖taylorCoeffZero id (n + N)‖ * (1 / 3 : ℝ) ^ (n + N) = 0 := by
      rw [hcoeff_id (n + N) (by omega), norm_zero, zero_mul]
    simp only [h0, tsum_zero]
  have hh_tail : bohrTailSum h N (1 / 3) = (1 / 3 : ℝ) ^ N := by
    rw [bohrTailSum_apply, tsum_eq_single 0]
    · have h0 := hcoeff_h 0
      simp only [zero_add, ↓reduceIte] at h0
      rw [zero_add, h0, norm_one, one_mul]
    · intro n hn; simp [hcoeff_h n, hn]
  refine ⟨h, id, hh_diff, differentiableOn_id, hsub, ?_⟩
  rw [hid_tail, hh_tail]
  positivity

end SubordinationMajorant

/-! ### Derivative-ratio majorant inequality (`bohrTailSum` of order `1`) -/

section DerivativeRatioMajorant

private lemma taylorCoeffZero_deriv (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (deriv f) n = ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ]
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  push_cast
  field_simp [hfac_ne, hn1_ne]

private lemma taylorCoeffZero_mul {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hG : DifferentiableOn ℂ G (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ F z * G z) n =
      ∑ j ∈ Finset.range (n + 1), taylorCoeffZero F j * taylorCoeffZero G (n - j) := by
  have h0 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have hFc : ContDiffAt ℂ n F 0 := (hF.analyticAt h0).contDiffAt
  have hGc : ContDiffAt ℂ n G 0 := (hG.analyticAt h0).contDiffAt
  rw [taylorCoeffZero_def, iteratedDeriv_fun_mul hFc hGc, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose : (n.choose j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj_le
  have hfac_n : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_j : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hfac_nj : ((n - j).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hch_ne : (n.choose j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj_le).ne'
  simp only [taylorCoeffZero_def]
  rw [← hchoose]
  field_simp [hfac_n, hfac_j, hfac_nj, hch_ne]

private lemma exists_schur_factor_of_norm_deriv_le {h g : ℂ → ℂ} {k : ℝ} (hk_pos : 0 < k)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hne : ∃ w₀ ∈ Metric.ball (0 : ℂ) 1, deriv h w₀ ≠ 0) :
    ∃ ψ : ℂ → ℂ, IsDiskSchur ψ ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = (k : ℂ) * ψ z * deriv h z := by
  have hh'_diff : DifferentiableOn ℂ (deriv h) (Metric.ball 0 1) := hh.deriv isOpen_ball
  have hg'_diff : DifferentiableOn ℂ (deriv g) (Metric.ball 0 1) := hg.deriv isOpen_ball
  have hh'_ana : AnalyticOnNhd ℂ (deriv h) (Metric.ball 0 1) := fun z hz ↦
    hh'_diff.analyticAt (isOpen_ball.mem_nhds hz)
  have hnot_eq_zero : ¬ Set.EqOn (deriv h) 0 (Metric.ball 0 1) := by
    obtain ⟨w₀, hw₀, hw₀_ne⟩ := hne
    exact fun heq ↦ hw₀_ne (heq hw₀)
  let q : ℂ → ℂ := fun z ↦ (k : ℂ)⁻¹ * (deriv g z / deriv h z)
  let ψ : ℂ → ℂ := fun z ↦ limUnder (𝓝[≠] z) q
  have hq_norm_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv h z ≠ 0 → ‖q z‖ ≤ 1 := by
    intro z hz hdz
    dsimp [q]
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hk_pos.le, norm_div,
      inv_mul_le_iff₀ hk_pos, div_le_iff₀ (norm_pos_iff.mpr hdz)]
    simpa [mul_one] using hle z hz
  have hnhds_ne : ∀ z₀ ∈ Metric.ball (0 : ℂ) 1,
      ∀ᶠ z in 𝓝[≠] z₀, z ∈ Metric.ball (0 : ℂ) 1 ∧ deriv h z ≠ 0 := by
    intro z₀ hz₀
    have hnot_freq : ¬ ∃ᶠ z in 𝓝[≠] z₀, deriv h z = 0 := fun hfreq ↦
      hnot_eq_zero (hh'_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (Metric.isPreconnected_ball) hz₀ hfreq)
    rw [Filter.not_frequently] at hnot_freq
    have hmem : ∀ᶠ z in 𝓝[≠] z₀, z ∈ Metric.ball (0 : ℂ) 1 :=
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz₀)
    exact hmem.and hnot_freq
  have hq_diffAt : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv h z ≠ 0 → DifferentiableAt ℂ q z := by
    intro z hz hdz
    have hgz := hg'_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hhz := hh'_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    exact (hgz.div hhz hdz).const_mul (k : ℂ)⁻¹
  have hψ_eq_q : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv h z ≠ 0 → ψ z = q z := by
    intro z hz hdz
    exact ((hq_diffAt z hz hdz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) := by
    intro z₀ hz₀
    obtain ⟨δ, hδ_pos, hδ_prop⟩ :=
      Metric.eventually_nhds_iff.mp ((eventually_nhdsWithin_iff).mp (hnhds_ne z₀ hz₀))
    have hball_nhds : Metric.ball z₀ δ ∈ 𝓝 z₀ := ball_mem_nhds z₀ hδ_pos
    have hq_ball : DifferentiableOn ℂ q (Metric.ball z₀ δ \ {z₀}) := by
      intro z hz
      obtain ⟨hz_ball, hz_ne⟩ := hz
      obtain ⟨hz_mem, hdz⟩ := hδ_prop (mem_ball.mp hz_ball) hz_ne
      exact (hq_diffAt z hz_mem hdz).differentiableWithinAt
    have hbdd : BddAbove (norm ∘ q '' (Metric.ball z₀ δ \ {z₀})) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨z, ⟨hz_ball, hz_ne⟩, rfl⟩
      obtain ⟨hz_mem, hdz⟩ := hδ_prop (mem_ball.mp hz_ball) hz_ne
      exact hq_norm_le z hz_mem hdz
    have hupd := Complex.differentiableOn_update_limUnder_of_bddAbove hball_nhds hq_ball hbdd
    have heq_ball :
        Set.EqOn (Function.update q z₀ (limUnder (𝓝[≠] z₀) q)) ψ (Metric.ball z₀ δ) := by
      intro z hz
      by_cases hzz₀ : z = z₀
      · subst hzz₀; simp [ψ]
      · obtain ⟨hz_mem, hdz⟩ := hδ_prop (mem_ball.mp hz) hzz₀
        rw [Function.update_of_ne hzz₀, hψ_eq_q z hz_mem hdz]
    exact ((hupd.congr heq_ball.symm).differentiableAt hball_nhds).differentiableWithinAt
  have hψ_norm : ∀ z₀ ∈ Metric.ball (0 : ℂ) 1, ‖ψ z₀‖ ≤ 1 := by
    intro z₀ hz₀
    have hcont : ContinuousAt (fun z ↦ ‖ψ z‖) z₀ :=
      (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz₀)).continuousAt.norm
    have hlim : Tendsto (fun z ↦ ‖ψ z‖) (𝓝[≠] z₀) (𝓝 ‖ψ z₀‖) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [hnhds_ne z₀ hz₀] with z ⟨hz_mem, hdz⟩
    rw [hψ_eq_q z hz_mem hdz]
    exact hq_norm_le z hz_mem hdz
  refine ⟨ψ, isDiskSchur_iff.mpr ⟨hψ_diff, hψ_norm⟩, fun z hz ↦ ?_⟩
  by_cases hdz : deriv h z = 0
  · have hgz : deriv g z = 0 := norm_le_zero_iff.mp (by simpa [hdz] using hle z hz)
    rw [hdz, hgz, mul_zero]
  · rw [hψ_eq_q z hz hdz]
    dsimp [q]
    have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
    field_simp [hk_ne, hdz]

/-- **Derivative-ratio majorant inequality on the unit disk**: if `h, g` are holomorphic on
`Metric.ball (0 : ℂ) 1` and `‖deriv g z‖ ≤ k * ‖deriv h z‖` for all `z ∈ Metric.ball (0 : ℂ) 1`
with `0 ≤ k`, then `bohrTailSum g 1 r ≤ k * bohrTailSum h 1 r` for all `r ∈ [0, 1 / 3]`. -/
theorem bohrTailSum_one_le_mul_of_norm_deriv_le_unit {h g : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    bohrTailSum g 1 r ≤ k * bohrTailSum h 1 r := by
  by_cases hdeg : k = 0 ∨ ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv h z = 0
  · have hdg_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = 0 := fun z hz ↦ by
      refine norm_le_zero_iff.mp ?_
      rcases hdeg with rfl | hdh
      · simpa using hle z hz
      · simpa [hdh z hz] using hle z hz
    have hcoeff_g : ∀ n : ℕ, taylorCoeffZero g (n + 1) = 0 := fun n ↦ by
      have hev : deriv g =ᶠ[𝓝 (0 : ℂ)] 0 :=
        eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hdg_zero
      have h0 : taylorCoeffZero (deriv g) n = 0 := by
        rw [taylorCoeffZero_def, hev.iteratedDeriv_eq]
        change iteratedDeriv n (fun _ : ℂ ↦ (0 : ℂ)) 0 / (n.factorial : ℂ) = 0
        rw [iteratedDeriv_const]
        split_ifs <;> simp
      rw [taylorCoeffZero_deriv] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hg_tail : bohrTailSum g 1 r = 0 := by
      rw [bohrTailSum_apply]
      have h0 (n : ℕ) : ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1) = 0 := by
        rw [hcoeff_g n, norm_zero, zero_mul]
      simp only [h0, tsum_zero]
    rw [hg_tail]
    exact mul_nonneg hk (bohrTailSum_nonneg h 1 hr.1)
  · push Not at hdeg
    have hk_pos : 0 < k := lt_of_le_of_ne hk (Ne.symm hdeg.1)
    obtain ⟨ψ, hψ_schur, hfac⟩ := exists_schur_factor_of_norm_deriv_le hk_pos hh hg hle hdeg.2
    have hr1 : r < 1 := by linarith [hr.2]
    have hs_g := summable_bohrTailSum_of_ball hg 1 hr.1 hr1
    have hs_h := summable_bohrTailSum_of_ball hh 1 hr.1 hr1
    have hs_ψ := summable_norm_taylorCoeffZero_mul_pow hψ_schur.differentiableOn ⟨hr.1, hr1⟩
    let u : ℕ → ℝ := fun j ↦ ‖taylorCoeffZero ψ j‖ * r ^ j
    let v : ℕ → ℝ := fun m ↦ ‖taylorCoeffZero h (m + 1)‖ * r ^ (m + 1)
    have hcoeff_g_eq : ∀ n : ℕ, ((n + 1 : ℕ) : ℂ) * taylorCoeffZero g (n + 1) =
        (k : ℂ) * ∑ j ∈ Finset.range (n + 1), taylorCoeffZero ψ j *
          (((n - j + 1 : ℕ) : ℂ) * taylorCoeffZero h (n - j + 1)) := fun n ↦ by
      have hev : deriv g =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (k : ℂ) * (ψ z * deriv h z) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
        rw [hfac z hz, mul_assoc]
      have hid : taylorCoeffZero (deriv g) n =
          (k : ℂ) * taylorCoeffZero (fun z ↦ ψ z * deriv h z) n := by
        rw [taylorCoeffZero_def, hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field,
          mul_div_assoc, taylorCoeffZero_def]
      rw [← taylorCoeffZero_deriv, hid,
        taylorCoeffZero_mul hψ_schur.differentiableOn (hh.deriv isOpen_ball) n]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [taylorCoeffZero_deriv]
    have hterm_le : ∀ n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1) ≤
        k * ∑ j ∈ Finset.range (n + 1), u j * v (n - j) := fun n ↦ by
      have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hnorm := congrArg norm (hcoeff_g_eq n)
      rw [norm_mul, Complex.norm_natCast, norm_mul, norm_real, Real.norm_of_nonneg hk_pos.le]
        at hnorm
      have hsum_le : ‖∑ j ∈ Finset.range (n + 1), taylorCoeffZero ψ j *
            (((n - j + 1 : ℕ) : ℂ) * taylorCoeffZero h (n - j + 1))‖ ≤
          ((n + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (n + 1),
            ‖taylorCoeffZero ψ j‖ * ‖taylorCoeffZero h (n - j + 1)‖ := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have hle_n : ((n - j + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n - j + 1 ≤ n + 1)
        calc ‖taylorCoeffZero ψ j‖ * (((n - j + 1 : ℕ) : ℝ) * ‖taylorCoeffZero h (n - j + 1)‖)
            ≤ ‖taylorCoeffZero ψ j‖ * (((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero h (n - j + 1)‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_n (norm_nonneg _))
                (norm_nonneg _)
          _ = ((n + 1 : ℕ) : ℝ) * (‖taylorCoeffZero ψ j‖ * ‖taylorCoeffZero h (n - j + 1)‖) := by
              ring
      have hgn : ‖taylorCoeffZero g (n + 1)‖ ≤
          k * ∑ j ∈ Finset.range (n + 1),
            ‖taylorCoeffZero ψ j‖ * ‖taylorCoeffZero h (n - j + 1)‖ := by
        have h1 : ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero g (n + 1)‖ ≤
            ((n + 1 : ℕ) : ℝ) * (k * ∑ j ∈ Finset.range (n + 1),
              ‖taylorCoeffZero ψ j‖ * ‖taylorCoeffZero h (n - j + 1)‖) := by
          calc ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero g (n + 1)‖
              ≤ k * (((n + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (n + 1),
                  ‖taylorCoeffZero ψ j‖ * ‖taylorCoeffZero h (n - j + 1)‖) := by
                rw [hnorm]; exact mul_le_mul_of_nonneg_left hsum_le hk_pos.le
            _ = _ := by ring
        exact le_of_mul_le_mul_left h1 hn1_pos
      calc ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1)
          ≤ (k * ∑ j ∈ Finset.range (n + 1),
              ‖taylorCoeffZero ψ j‖ * ‖taylorCoeffZero h (n - j + 1)‖) * r ^ (n + 1) :=
            mul_le_mul_of_nonneg_right hgn (pow_nonneg hr.1 (n + 1))
        _ = k * ∑ j ∈ Finset.range (n + 1), u j * v (n - j) := by
            rw [mul_assoc, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hexp : j + (n - j + 1) = n + 1 := by omega
            dsimp [u, v]
            rw [← hexp, pow_add]
            ring
    rw [bohrTailSum_apply]
    refine le_of_tendsto hs_g.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
    have hsum1 : ∑ n ∈ Finset.range N, ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1) ≤
        k * ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1), u j * v (n - j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ ↦ hterm_le n
    have hsum2 : ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1), u j * v (n - j) ≤
        bohrMajorantSum ψ r * bohrTailSum h 1 r := by
      have hite : ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1), u j * v (n - j) =
          ∑ j ∈ Finset.range N, ∑ n ∈ Finset.range N,
            if j ≤ n then u j * v (n - j) else 0 := by
        trans ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range N, if j ≤ n then u j * v (n - j) else 0
        · refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [Finset.mem_range] at hn
          symm
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        · exact Finset.sum_comm
      rw [hite]
      have hinner : ∀ j ∈ Finset.range N,
          (∑ n ∈ Finset.range N, if j ≤ n then u j * v (n - j) else 0) ≤
            u j * bohrTailSum h 1 r := fun j hj ↦ by
        rw [Finset.mem_range] at hj
        have hIco : ∑ n ∈ Finset.range N, (if j ≤ n then u j * v (n - j) else 0) =
            u j * ∑ m ∈ Finset.range (N - j), v m := by
          have hset : Finset.filter (fun n ↦ j ≤ n) (Finset.range N) = Finset.Ico j N := by
            ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [← Finset.sum_filter, hset, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by rw [add_comm j m, Nat.add_sub_cancel]
        rw [hIco, bohrTailSum_apply]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 j))
        exact hs_h.sum_le_tsum (Finset.range (N - j)) fun m _ ↦
          mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 _)
      calc ∑ j ∈ Finset.range N, ∑ n ∈ Finset.range N, (if j ≤ n then u j * v (n - j) else 0)
          ≤ ∑ j ∈ Finset.range N, u j * bohrTailSum h 1 r := Finset.sum_le_sum hinner
        _ = (∑ j ∈ Finset.range N, u j) * bohrTailSum h 1 r := (Finset.sum_mul _ _ _).symm
        _ ≤ bohrMajorantSum ψ r * bohrTailSum h 1 r := by
            rw [bohrMajorantSum_def]
            refine mul_le_mul_of_nonneg_right ?_ (bohrTailSum_nonneg h 1 hr.1)
            exact hs_ψ.sum_le_tsum (Finset.range N) fun j _ ↦
              mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 j)
    calc ∑ n ∈ Finset.range N, ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1)
        ≤ k * (bohrMajorantSum ψ r * bohrTailSum h 1 r) :=
          hsum1.trans (mul_le_mul_of_nonneg_left hsum2 hk_pos.le)
      _ ≤ k * (1 * bohrTailSum h 1 r) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hψ_schur.bohrMajorantSum_le_one hr)
              (bohrTailSum_nonneg h 1 hr.1))
            hk_pos.le
      _ = k * bohrTailSum h 1 r := by rw [one_mul]

/-- **Derivative-ratio majorant inequality on `Metric.ball (0 : ℂ) R`**: if `0 < R`, `h` and `g`
are holomorphic on `Metric.ball (0 : ℂ) R`, and `‖deriv g z‖ ≤ k * ‖deriv h z‖` throughout
`Metric.ball (0 : ℂ) R` (`0 ≤ k`), then `bohrTailSum g 1 r ≤ k * bohrTailSum h 1 r` for all
`0 ≤ r ≤ R / 3`. -/
theorem bohrTailSum_one_le_mul_of_norm_deriv_le {h g : ℂ → ℂ} {R k : ℝ} (hR : 0 < R) (hk : 0 ≤ k)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hle : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ R / 3) :
    bohrTailSum g 1 r ≤ k * bohrTailSum h 1 r := by
  let h₁ : ℂ → ℂ := fun z ↦ h ((R : ℂ) * z)
  let g₁ : ℂ → ℂ := fun z ↦ g ((R : ℂ) * z)
  have hmap : Set.MapsTo (fun z : ℂ ↦ (R : ℂ) * z) (Metric.ball 0 1) (Metric.ball 0 R) := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hR
  have hh₁ : DifferentiableOn ℂ h₁ (Metric.ball 0 1) :=
    hh.comp (differentiableOn_id.const_mul (R : ℂ)) hmap
  have hg₁ : DifferentiableOn ℂ g₁ (Metric.ball 0 1) :=
    hg.comp (differentiableOn_id.const_mul (R : ℂ)) hmap
  have hderiv_scale : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (Metric.ball 0 R) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (fun w : ℂ ↦ f ((R : ℂ) * w)) z =
        (R : ℂ) * deriv f ((R : ℂ) * z) := by
    intro f hf z hz
    have hfd : HasDerivAt f (deriv f ((R : ℂ) * z)) ((R : ℂ) * z) :=
      (hf.differentiableAt (isOpen_ball.mem_nhds (hmap hz))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ (R : ℂ) * w) (R : ℂ) z := by
      simpa using (hasDerivAt_id' z).const_mul (R : ℂ)
    exact ((hfd.comp z hlin).congr_deriv (mul_comm _ _)).deriv
  have hle₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv g₁ z‖ ≤ k * ‖deriv h₁ z‖ := by
    intro z hz
    rw [hderiv_scale hg z hz, hderiv_scale hh z hz, norm_mul, norm_mul, norm_real,
      Real.norm_of_nonneg hR.le]
    calc R * ‖deriv g ((R : ℂ) * z)‖ ≤ R * (k * ‖deriv h ((R : ℂ) * z)‖) :=
          mul_le_mul_of_nonneg_left (hle ((R : ℂ) * z) (hmap hz)) hR.le
      _ = k * (R * ‖deriv h ((R : ℂ) * z)‖) := by ring
  have hr_unit : r / R ∈ Set.Icc (0 : ℝ) (1 / 3) :=
    ⟨div_nonneg hr0 hR.le, (div_le_iff₀ hR).mpr (by linarith)⟩
  have hbound := bohrTailSum_one_le_mul_of_norm_deriv_le_unit hk hh₁ hg₁ hle₁ hr_unit
  rwa [bohrTailSum_comp_real_mul hR hg 1 r, bohrTailSum_comp_real_mul hR hh 1 r] at hbound

end DerivativeRatioMajorant

/-! ### Derivative-subordination Bohr tail inequality -/

section DerivativeSubordination

private lemma hasDerivAt_bohrTailSum_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt (fun x : ℝ ↦ ∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * x ^ (n + 1))
      (bohrMajorantSum (deriv f) t) t := by
  have hu : Summable (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ * (1 / 2 : ℝ) ^ n) := by
    have hs := summable_norm_taylorCoeffZero_mul_pow (hf.deriv isOpen_ball) (r := 1 / 2)
      (by constructor <;> norm_num)
    refine hs.congr fun n ↦ ?_
    rw [taylorCoeffZero_deriv, norm_mul, Complex.norm_natCast]
  have hd : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) →
      HasDerivAt (fun x : ℝ ↦ ‖taylorCoeffZero f (n + 1)‖ * x ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ * y ^ n) y := fun n y _ ↦ by
    have hp := (hasDerivAt_pow (n + 1) y).const_mul ‖taylorCoeffZero f (n + 1)‖
    refine hp.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    ring
  have hbd : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) →
      ‖((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ * y ^ n‖ ≤
        ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ * (1 / 2 : ℝ) ^ n := fun n y hy ↦ by
    rw [norm_mul, norm_mul, norm_pow, Real.norm_natCast, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) ?_ n) (by positivity)
    exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h0_sum : Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ * (0 : ℝ) ^ (n + 1)) := by
    simp [zero_pow (Nat.succ_ne_zero _), summable_zero]
  have hts := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hd hbd
    (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) h0_sum ht
  refine hts.congr_deriv ?_
  rw [bohrMajorantSum_def]
  refine tsum_congr fun n ↦ ?_
  rw [taylorCoeffZero_deriv, norm_mul, Complex.norm_natCast]

/-- **Derivative-subordination Bohr tail inequality**: if `f, g` are holomorphic on
`Metric.ball (0 : ℂ) 1` and `IsSubordinate (deriv f) (deriv g)`, then
`bohrTailSum f 1 r ≤ bohrTailSum g 1 r` for every `r ∈ Set.Icc (0 : ℝ) (1 / 3)`. -/
theorem IsSubordinate.bohrTailSum_one_le_of_deriv {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hsub : IsSubordinate (deriv f) (deriv g)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    bohrTailSum f 1 r ≤ bohrTailSum g 1 r := by
  let F : ℝ → ℝ := fun x ↦ ∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * x ^ (n + 1)
  let G : ℝ → ℝ := fun x ↦ ∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * x ^ (n + 1)
  let D : ℝ → ℝ := fun x ↦ G x - F x
  have hIcc_sub : Set.Icc (0 : ℝ) (1 / 3) ⊆ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hD_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt D (bohrMajorantSum (deriv g) x - bohrMajorantSum (deriv f) x) x := fun x hx ↦
    (hasDerivAt_bohrTailSum_one hg (hIcc_sub hx)).sub
      (hasDerivAt_bohrTailSum_one hf (hIcc_sub hx))
  have hD_cont : ContinuousOn D (Set.Icc 0 (1 / 3)) := fun x hx ↦
    (hD_deriv x hx).continuousAt.continuousWithinAt
  have hD_diff : DifferentiableOn ℝ D (interior (Set.Icc (0 : ℝ) (1 / 3))) := fun x hx ↦
    (hD_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hD_nonneg : ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / 3)), 0 ≤ deriv D x := fun x hx ↦ by
    have hx' := interior_subset hx
    rw [(hD_deriv x hx').deriv, sub_nonneg]
    exact hsub.bohrMajorantSum_le (hf.deriv isOpen_ball) (hg.deriv isOpen_ball) hx'
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) hD_cont hD_diff hD_nonneg
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) := by constructor <;> norm_num
  have h0_le : D 0 ≤ D r := hmono h0_mem hr hr.1
  have hD0 : D 0 = 0 := by simp [D, F, G, zero_pow (Nat.succ_ne_zero _)]
  rw [hD0] at h0_le
  simpa [D, F, G, bohrTailSum_apply, sub_nonneg] using h0_le

end DerivativeSubordination

end Complex
