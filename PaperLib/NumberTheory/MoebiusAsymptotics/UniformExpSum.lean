module

public import PaperLib.NumberTheory.MoebiusAsymptotics.ExpSum

import PaperLib.NumberTheory.MoebiusAsymptotics.SiegelWalfisz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Davenport's Uniform Bound for the Möbius Exponential Sum

This module formalizes Davenport's (1937) uniform polylogarithmic cancellation bound for the
Möbius exponential sum $M(X; \alpha) = \sum_{1 \le n \le X} \mu(n)\,e(n\alpha)$ across all real
frequencies $\alpha \in \mathbb{R}$. Combining Vaughan's bilinear minor-arc estimate
`CircleMethod.norm_moebiusExpSum_le_of_rat_approx` with the Siegel–Walfisz theorem in arithmetic
progressions (`ArithmeticFunction.exists_moebius_ap_poly_bound`) and discrete Abel summation on
major arcs yields `CircleMethod.exists_norm_moebiusExpSum_poly_bound`: for every $A \in \mathbb{R}$,
there exists $C > 0$ such that $\lVert M(X; \alpha) \rVert \le C\,X / (\log X)^A$ uniformly for all
$X \ge 3$ and $\alpha \in \mathbb{R}$.

## Main declarations

- `CircleMethod.exists_norm_moebiusExpSum_poly_bound`: uniform polylogarithmic saving for
  `CircleMethod.moebiusExpSum` across all frequencies $\alpha \in \mathbb{R}$.

## Source correspondence

- Davenport (1937), *On some infinite series involving arithmetical functions*,
  Quart. J. Math. Oxford Ser. 8, 8–13.

## References

* Joel L. Schiff, *The Arithmetic Fourier Transform*, arXiv:2012.06963 (2020) (source licensed
  under CC BY 4.0).
-/

public section

open Complex Filter Finset Real
open scoped ArithmeticFunction.Moebius

private lemma abel_sum_Icc {R : Type*} [CommRing R] (a w : ℕ → R) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n * w n =
      (∑ n ∈ Finset.Icc 1 N, a n) * w N +
        ∑ n ∈ Finset.Ico 1 N, (∑ k ∈ Finset.Icc 1 n, a k) * (w n - w (n + 1)) := by
  cases N with
  | zero => simp
  | succ m =>
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos (m + 1)), ih,
        Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le m)),
        Finset.sum_Icc_succ_top (Nat.succ_pos (m + 1))]
      ring

private lemma eventually_log_rpow_le_rpow {p c : ℝ} (hc : 0 < c) :
    ∀ᶠ X in Filter.atTop, (Real.log X) ^ p ≤ X ^ c := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop p hc).bound zero_lt_one,
    Filter.eventually_gt_atTop (1 : ℝ)] with X hX hX1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hX1.le) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), one_mul] at hX
  exact hX

private lemma rat_isCoprime_num_den (r : ℚ) : IsCoprime r.num (r.den : ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced)

private lemma abs_moebius_real_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

private lemma norm_moebius_complex_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  simpa only [Complex.norm_intCast] using abs_moebius_real_le_one n

namespace CircleMethod

private lemma norm_moebiusExpSum_le_self {X : ℝ} (hX : 0 ≤ X) (α : ℝ) :
    ‖moebiusExpSum X α‖ ≤ X := by
  rw [moebiusExpSum_def]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.moebius n : ℂ) * stdExp (n * α)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖(ArithmeticFunction.moebius n : ℂ) * stdExp (n * α)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
        rw [norm_mul, norm_stdExp, mul_one]; exact norm_moebius_complex_le_one n
    _ = (⌊X⌋₊ : ℝ) := by simp
    _ ≤ X := Nat.floor_le hX

private lemma stdExp_nat_mul_rat_add {q : ℕ} (hq : 0 < q) (a : ℤ) (β : ℝ) (n : ℕ) :
    stdExp ((n : ℝ) * ((a : ℝ) / q + β)) =
      stdExp (((n % q : ℕ) : ℝ) * a / q) * stdExp ((n : ℝ) * β) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdiv : (n : ℝ) = ((n / q : ℕ) : ℝ) * (q : ℝ) + ((n % q : ℕ) : ℝ) := by
    exact_mod_cast (by linarith [Nat.div_add_mod n q] : n = n / q * q + n % q)
  have hsplit : (n : ℝ) * ((a : ℝ) / q + β) =
      (((n % q : ℕ) : ℝ) * a / q + (n : ℝ) * β) + ((((n / q : ℕ) : ℤ) * a : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_natCast]
    field_simp [hq0]
    rw [hdiv]
    ring
  rw [hsplit, stdExp_add_intCast, stdExp_add]

private lemma norm_moebiusExpSum_major_arc {X α B C_sw : ℝ} (hB : 10 ≤ B) (hC_sw : 0 < C_sw)
    (hsw : ∀ (x : ℝ), 3 ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ (2 * B + 11) →
      ∀ (a : ℕ),
        |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % q = a % q),
            (ArithmeticFunction.moebius n : ℝ)| ≤ C_sw * x / (Real.log x) ^ (3 * B + 25))
    {q : ℕ} {a : ℤ} (hq : 1 ≤ q) (hq_le : (q : ℝ) ≤ (Real.log X) ^ (2 * B + 10))
    (hX16 : 16 ≤ X) (hX_log : X ^ (1 / 4 : ℝ) ≤ Real.sqrt X / 2)
    (hlog_ge : (4 : ℝ) ^ (2 * B + 11) ≤ Real.log X)
    (hX_lpow : (Real.log X) ^ (3 * B + 10) ≤ X)
    (hβ : |α - (a : ℝ) / q| ≤ (Real.log X) ^ (2 * B + 10) / ((q : ℝ) * X)) :
    ‖moebiusExpSum X α‖ ≤
      (2 * Real.pi + C_sw * (4 : ℝ) ^ (3 * B + 25) * (1 + 2 * Real.pi)) * X /
        (Real.log X) ^ B := by
  set L : ℝ := Real.log X
  set N : ℕ := ⌊X⌋₊
  set M₀ : ℕ := ⌊Real.sqrt X⌋₊
  set β : ℝ := α - (a : ℝ) / q
  have hX_pos : 0 < X := by positivity
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hNe : NeZero q := ⟨by omega⟩
  have hL1 : 1 < L := by
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (2 * B + 11) := by
      nth_rw 1 [← Real.rpow_one (4 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hM₀_ge3 : 3 ≤ M₀ := by
    have hsq : 4 ≤ Real.sqrt X := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
    have h4 : (4 : ℕ) ≤ M₀ := Nat.le_floor hsq
    omega
  have hM₀_le_N : M₀ ≤ N :=
    Nat.floor_mono (by nlinarith [Real.sqrt_nonneg X, Real.mul_self_sqrt hX_pos.le])
  rw [moebiusExpSum_def]
  have hdecomp :
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * stdExp ((n : ℝ) * α) =
        ∑ u ∈ Finset.range q, stdExp (((u : ℕ) : ℝ) * a / q) *
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n % q = u),
            (ArithmeticFunction.moebius n : ℂ) * stdExp ((n : ℝ) * β) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range q) (g := fun n ↦ n % q)
      (fun n _ ↦ Finset.mem_range.mpr (Nat.mod_lt n hq))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [show α = (a : ℝ) / q + β by dsimp only [β]; ring,
      stdExp_nat_mul_rat_add hq a β n, (Finset.mem_filter.mp hn).2]
    ring
  rw [hdecomp]
  have hbound_u : ∀ u ∈ Finset.range q,
      ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n % q = u),
          (ArithmeticFunction.moebius n : ℂ) * stdExp ((n : ℝ) * β)‖ ≤
        2 * Real.pi * L ^ (2 * B + 10) / q +
          C_sw * (4 : ℝ) ^ (3 * B + 25) * (1 + 2 * Real.pi) * X / (q * L ^ B) := by
    intro u hu
    have hu_lt : u < q := Finset.mem_range.mp hu
    let f : ℕ → ℂ := fun n ↦ if n % q = u then (ArithmeticFunction.moebius n : ℂ) else 0
    let fR : ℕ → ℝ := fun n ↦ if n % q = u then (ArithmeticFunction.moebius n : ℝ) else 0
    let w : ℕ → ℂ := fun n ↦ stdExp ((n : ℝ) * β)
    let S : ℕ → ℂ := fun t ↦ ∑ k ∈ Finset.Icc 1 t, f k
    let SR : ℕ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 1 t, fR k
    have hS_eq : ∀ t : ℕ, S t = (SR t : ℂ) := fun t ↦ by
      simp only [S, SR, f, fR, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    have hSR_triv : ∀ t : ℕ, |SR t| ≤ t := fun t ↦
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ by
        dsimp only [fR]
        split_ifs <;> [exact abs_moebius_real_le_one k; norm_num]).trans (by simp))
    have hSR_poly : ∀ t : ℕ, M₀ ≤ t → t ≤ N →
        |SR t| ≤ C_sw * (4 : ℝ) ^ (3 * B + 25) * X / L ^ (3 * B + 25) := by
      intro t ht_lo ht_hi
      have ht_ge_half : Real.sqrt X / 2 ≤ (t : ℝ) := by
        have h1 : Real.sqrt X - 1 < M₀ := Nat.sub_one_lt_floor (Real.sqrt X)
        have hsq4 : 4 ≤ Real.sqrt X := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
          exact Real.sqrt_le_sqrt (by linarith)
        linarith [show (M₀ : ℝ) ≤ t from Nat.cast_le.mpr ht_lo]
      have hlogt_ge : L / 4 ≤ Real.log (t : ℝ) := by
        have h1 := Real.log_le_log (by positivity) (hX_log.trans ht_ge_half)
        rw [Real.log_rpow hX_pos] at h1; linarith
      have hlogt_pos : 0 < Real.log (t : ℝ) := by linarith
      have hq_t : (q : ℝ) ≤ (Real.log (t : ℝ)) ^ (2 * B + 11) := by
        have h_pow : L ^ (2 * B + 11) ≤
            (4 : ℝ) ^ (2 * B + 11) * (Real.log (t : ℝ)) ^ (2 * B + 11) := by
          rw [← Real.mul_rpow (by norm_num) hlogt_pos.le]
          exact Real.rpow_le_rpow hL_pos.le (by linarith) (by positivity)
        have hL_pow : (4 : ℝ) ^ (2 * B + 11) * L ^ (2 * B + 10) ≤ L ^ (2 * B + 11) := by
          calc (4 : ℝ) ^ (2 * B + 11) * L ^ (2 * B + 10)
              ≤ L ^ (1 : ℝ) * L ^ (2 * B + 10) := by rw [Real.rpow_one]; gcongr
            _ = L ^ (2 * B + 11) := by rw [← Real.rpow_add hL_pos]; congr 1; ring
        have h4_pos : (0 : ℝ) < (4 : ℝ) ^ (2 * B + 11) := by positivity
        nlinarith
      have hsw_t := hsw (t : ℝ) (by exact_mod_cast hM₀_ge3.trans ht_lo) q hq_t u
      rw [Nat.floor_natCast] at hsw_t
      have hSR_ap : SR t = ∑ k ∈ (Finset.Icc 1 t).filter (fun n ↦ n % q = u % q),
          (ArithmeticFunction.moebius k : ℝ) := by
        simp only [SR, fR, Nat.mod_eq_of_lt hu_lt, Finset.sum_filter]
      rw [hSR_ap]
      refine hsw_t.trans ((div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr ht_hi).trans (Nat.floor_le hX_pos.le))
          hC_sw.le) (by positivity)
        (Real.rpow_le_rpow (by positivity) hlogt_ge (by positivity))).trans_eq ?_)
      rw [Real.div_rpow hL_pos.le (by norm_num)]; field_simp
    have hfilt_eq :
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n % q = u),
            (ArithmeticFunction.moebius n : ℂ) * stdExp ((n : ℝ) * β) =
          ∑ n ∈ Finset.Icc 1 N, f n * w n := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [f, w]; split_ifs <;> simp
    rw [hfilt_eq, abel_sum_Icc f w N,
      ← Finset.sum_Ico_consecutive (fun n ↦ S n * (w n - w (n + 1))) (by omega) hM₀_le_N]
    have hw_diff : ∀ k : ℕ,
        ‖w k - w (k + 1)‖ ≤ 2 * Real.pi * L ^ (2 * B + 10) / ((q : ℝ) * X) := by
      intro k
      have h1 := norm_stdExp_sub_stdExp_le ((k : ℝ) * β) (((k + 1 : ℕ) : ℝ) * β)
      rw [show (k : ℝ) * β - ((k + 1 : ℕ) : ℝ) * β = -β by push_cast; ring, abs_neg] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hβ (by positivity)).trans_eq (by ring))
    have hbd_top : ‖S N * w N‖ ≤ C_sw * (4 : ℝ) ^ (3 * B + 25) * X / (q * L ^ B) := by
      rw [norm_mul, norm_stdExp, mul_one, hS_eq, Complex.norm_real, Real.norm_eq_abs]
      refine (hSR_poly N hM₀_le_N le_rfl).trans ?_
      rw [show L ^ (3 * B + 25) = L ^ B * L ^ (2 * B + 25) by
        rw [← Real.rpow_add hL_pos]; congr 1; ring]
      have hq_L25 : (q : ℝ) ≤ L ^ (2 * B + 25) :=
        hq_le.trans (Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith))
      calc C_sw * (4 : ℝ) ^ (3 * B + 25) * X / (L ^ B * L ^ (2 * B + 25))
          ≤ C_sw * (4 : ℝ) ^ (3 * B + 25) * X / (L ^ B * q) := by gcongr
        _ = C_sw * (4 : ℝ) ^ (3 * B + 25) * X / (q * L ^ B) := by ring
    have hbd_head : ‖∑ n ∈ Finset.Ico 1 M₀, S n * (w n - w (n + 1))‖ ≤
        2 * Real.pi * L ^ (2 * B + 10) / q := by
      calc ‖∑ n ∈ Finset.Ico 1 M₀, S n * (w n - w (n + 1))‖
          ≤ ∑ n ∈ Finset.Ico 1 M₀, ‖S n * (w n - w (n + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Ico 1 M₀,
              Real.sqrt X * (2 * Real.pi * L ^ (2 * B + 10) / ((q : ℝ) * X)) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hSn : ‖S n‖ ≤ Real.sqrt X := by
              rw [hS_eq, Complex.norm_real, Real.norm_eq_abs]
              exact (hSR_triv n).trans ((Nat.cast_le.mpr (Finset.mem_Ico.mp hn).2.le).trans
                (Nat.floor_le (Real.sqrt_nonneg X)))
            rw [norm_mul]
            exact mul_le_mul hSn (hw_diff n) (norm_nonneg _) (Real.sqrt_nonneg X)
        _ = ((M₀ - 1 : ℕ) : ℝ) *
              (Real.sqrt X * (2 * Real.pi * L ^ (2 * B + 10) / ((q : ℝ) * X))) := by
            simp [Nat.card_Ico]
        _ ≤ Real.sqrt X * (Real.sqrt X * (2 * Real.pi * L ^ (2 * B + 10) / ((q : ℝ) * X))) :=
            mul_le_mul_of_nonneg_right
              ((Nat.cast_le.mpr (Nat.sub_le M₀ 1)).trans (Nat.floor_le (Real.sqrt_nonneg X)))
              (by positivity)
        _ = 2 * Real.pi * L ^ (2 * B + 10) / q := by
            rw [← mul_assoc, Real.mul_self_sqrt hX_pos.le]; field_simp
    have hbd_tail : ‖∑ n ∈ Finset.Ico M₀ N, S n * (w n - w (n + 1))‖ ≤
        C_sw * (4 : ℝ) ^ (3 * B + 25) * (2 * Real.pi) * X / (q * L ^ B) := by
      have hcard_le : ((N - M₀ : ℕ) : ℝ) ≤ X :=
        (Nat.cast_le.mpr (Nat.sub_le N M₀)).trans (Nat.floor_le hX_pos.le)
      have hLB_le : L ^ B ≤ L ^ (B + 15) :=
        Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
      calc ‖∑ n ∈ Finset.Ico M₀ N, S n * (w n - w (n + 1))‖
          ≤ ∑ n ∈ Finset.Ico M₀ N, ‖S n * (w n - w (n + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Ico M₀ N,
              (C_sw * (4 : ℝ) ^ (3 * B + 25) * X / L ^ (3 * B + 25)) *
                (2 * Real.pi * L ^ (2 * B + 10) / ((q : ℝ) * X)) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            rcases Finset.mem_Ico.mp hn with ⟨hn_lo, hn_hi⟩
            have hSn : ‖S n‖ ≤ C_sw * (4 : ℝ) ^ (3 * B + 25) * X / L ^ (3 * B + 25) := by
              rw [hS_eq, Complex.norm_real, Real.norm_eq_abs]; exact hSR_poly n hn_lo hn_hi.le
            rw [norm_mul]
            exact mul_le_mul hSn (hw_diff n) (norm_nonneg _) (by positivity)
        _ = ((N - M₀ : ℕ) : ℝ) *
              ((C_sw * (4 : ℝ) ^ (3 * B + 25) * X / L ^ (3 * B + 25)) *
                (2 * Real.pi * L ^ (2 * B + 10) / ((q : ℝ) * X))) := by simp [Nat.card_Ico]
        _ ≤ X * ((C_sw * (4 : ℝ) ^ (3 * B + 25) * X / L ^ (3 * B + 25)) *
              (2 * Real.pi * L ^ (2 * B + 10) / ((q : ℝ) * X))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = C_sw * (4 : ℝ) ^ (3 * B + 25) * (2 * Real.pi) * X / (q * L ^ (B + 15)) := by
            rw [show L ^ (3 * B + 25) = L ^ (2 * B + 10) * L ^ (B + 15) by
              rw [← Real.rpow_add hL_pos]; congr 1; ring]
            field_simp
        _ ≤ C_sw * (4 : ℝ) ^ (3 * B + 25) * (2 * Real.pi) * X / (q * L ^ B) := by gcongr
    have htri :
        ‖S N * w N +
            (∑ n ∈ Finset.Ico 1 M₀, S n * (w n - w (n + 1)) +
              ∑ n ∈ Finset.Ico M₀ N, S n * (w n - w (n + 1)))‖ ≤
          ‖S N * w N‖ +
            (‖∑ n ∈ Finset.Ico 1 M₀, S n * (w n - w (n + 1))‖ +
              ‖∑ n ∈ Finset.Ico M₀ N, S n * (w n - w (n + 1))‖) :=
      (norm_add_le (S N * w N) _).trans
        (add_le_add le_rfl
          (norm_add_le (∑ n ∈ Finset.Ico 1 M₀, S n * (w n - w (n + 1)))
            (∑ n ∈ Finset.Ico M₀ N, S n * (w n - w (n + 1)))))
    have hring : C_sw * (4 : ℝ) ^ (3 * B + 25) * X / (q * L ^ B) +
        C_sw * (4 : ℝ) ^ (3 * B + 25) * (2 * Real.pi) * X / (q * L ^ B) =
        C_sw * (4 : ℝ) ^ (3 * B + 25) * (1 + 2 * Real.pi) * X / (q * L ^ B) := by ring
    linarith
  have hsum_q :
      ‖∑ u ∈ Finset.range q, stdExp (((u : ℕ) : ℝ) * a / q) *
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n % q = u),
            (ArithmeticFunction.moebius n : ℂ) * stdExp ((n : ℝ) * β)‖ ≤
        2 * Real.pi * L ^ (2 * B + 10) +
          C_sw * (4 : ℝ) ^ (3 * B + 25) * (1 + 2 * Real.pi) * X / L ^ B := by
    calc ‖∑ u ∈ Finset.range q, _‖
        ≤ ∑ u ∈ Finset.range q,
            ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n % q = u),
              (ArithmeticFunction.moebius n : ℂ) * stdExp ((n : ℝ) * β)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ by
            rw [norm_mul, norm_stdExp, one_mul])
      _ ≤ ∑ _u ∈ Finset.range q,
            (2 * Real.pi * L ^ (2 * B + 10) / q +
              C_sw * (4 : ℝ) ^ (3 * B + 25) * (1 + 2 * Real.pi) * X / (q * L ^ B)) :=
          Finset.sum_le_sum hbound_u
      _ = 2 * Real.pi * L ^ (2 * B + 10) +
            C_sw * (4 : ℝ) ^ (3 * B + 25) * (1 + 2 * Real.pi) * X / L ^ B := by
          simp [Finset.sum_const, nsmul_eq_mul]; field_simp
  have hL_rem : L ^ (2 * B + 10) ≤ X / L ^ B := by
    rw [le_div_iff₀ (by positivity), ← Real.rpow_add hL_pos,
      show 2 * B + 10 + B = 3 * B + 10 by ring]
    exact hX_lpow
  have h1 := mul_le_mul_of_nonneg_left hL_rem (by positivity : 0 ≤ 2 * Real.pi)
  linarith [show 2 * Real.pi * (X / L ^ B) +
      C_sw * (4 : ℝ) ^ (3 * B + 25) * (1 + 2 * Real.pi) * X / L ^ B =
      (2 * Real.pi + C_sw * (4 : ℝ) ^ (3 * B + 25) * (1 + 2 * Real.pi)) * X / L ^ B by ring]

/-- **Davenport's Uniform Möbius Exponential Sum Bound**: for every $A \in \mathbb{R}$, there
exists $C > 0$ such that for all $X \ge 3$ and all $\alpha \in \mathbb{R}$,
$\bigl|\sum_{1 \le n \le X} \mu(n)\,e(n\alpha)\bigr| \le C\,X / (\log X)^A$. -/
theorem exists_norm_moebiusExpSum_poly_bound (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X → ∀ α : ℝ,
      ‖moebiusExpSum X α‖ ≤ C * X / (Real.log X) ^ A := by
  let B : ℝ := max A 10
  have hB10 : 10 ≤ B := le_max_right A 10
  obtain ⟨C_sw, hC_sw, hsw⟩ :=
    ArithmeticFunction.exists_moebius_ap_poly_bound (2 * B + 11) (3 * B + 25) (by positivity)
  have hEv_all : ∀ᶠ X : ℝ in Filter.atTop,
      16 ≤ X ∧ (Real.log X) ^ (2 * B + 10) ≤ X ^ (1 / 2 : ℝ) ∧
      (Real.log X) ^ (B + 5) ≤ X ^ (1 / 6 : ℝ) ∧ (Real.log X) ^ (3 * B + 10) ≤ X ∧
      X ^ (1 / 4 : ℝ) ≤ Real.sqrt X / 2 ∧ (4 : ℝ) ^ (2 * B + 11) ≤ Real.log X := by
    have hEv4 : ∀ᶠ X : ℝ in Filter.atTop, X ^ (1 / 4 : ℝ) ≤ Real.sqrt X / 2 := by
      filter_upwards [Filter.eventually_ge_atTop (16 : ℝ)] with X hX
      have hX_pos : 0 < X := by positivity
      have hX14 : 2 ≤ X ^ (1 / 4 : ℝ) :=
        (show (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) by norm_num).trans_le
          (Real.rpow_le_rpow (by norm_num) hX (by norm_num))
      rw [show Real.sqrt X = X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_pos]; norm_num]
      nlinarith
    filter_upwards [Filter.eventually_ge_atTop (16 : ℝ),
      eventually_log_rpow_le_rpow (p := 2 * B + 10) (c := (1 / 2 : ℝ)) (by norm_num),
      eventually_log_rpow_le_rpow (p := B + 5) (c := (1 / 6 : ℝ)) (by norm_num),
      eventually_log_rpow_le_rpow (p := 3 * B + 10) (c := (1 : ℝ)) one_pos, hEv4,
      Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop _)] with
      X h16 h1 h2 h3 h4 h5
    exact ⟨h16, h1, h2, by simpa only [Real.rpow_one] using h3, h4, h5⟩
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hEv_all
  let C₁ : ℝ := max 6144 (2 * Real.pi + C_sw * (4 : ℝ) ^ (3 * B + 25) * (1 + 2 * Real.pi))
  let C : ℝ := max C₁ ((Real.log X₀) ^ B)
  have hX₀_ge16 : 16 ≤ X₀ := (hX₀ X₀ le_rfl).1
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) B) (le_max_right _ _)
  refine ⟨C, hC_pos, fun X hX3 α ↦ ?_⟩
  have hX_pos : 0 < X := by positivity
  have hlogX_gt1 : 1 < Real.log X := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < X)
  have hlogX_pos : 0 < Real.log X := zero_lt_one.trans hlogX_gt1
  suffices hB_bd : ‖moebiusExpSum X α‖ ≤ C * X / (Real.log X) ^ B from
    hB_bd.trans (div_le_div_of_nonneg_left (mul_nonneg hC_pos.le hX_pos.le)
      (Real.rpow_pos_of_pos hlogX_pos A)
      (Real.rpow_le_rpow_of_exponent_le hlogX_gt1.le (le_max_left A 10)))
  rcases lt_or_ge X X₀ with hX_lt | hX_ge
  · have hlog_le : (Real.log X) ^ B ≤ (Real.log X₀) ^ B :=
      Real.rpow_le_rpow hlogX_pos.le (Real.log_le_log hX_pos hX_lt.le) (by linarith)
    calc ‖moebiusExpSum X α‖ ≤ X := norm_moebiusExpSum_le_self hX_pos.le α
      _ = (Real.log X) ^ B * X / (Real.log X) ^ B := by
          have : (Real.log X) ^ B ≠ 0 := (Real.rpow_pos_of_pos hlogX_pos B).ne'
          field_simp
      _ ≤ (Real.log X₀) ^ B * X / (Real.log X) ^ B := by gcongr
      _ ≤ C * X / (Real.log X) ^ B := by gcongr; exact le_max_right _ _
  · obtain ⟨hX16, hL210, hLB5, hL310, hX_sq, hlog4⟩ := hX₀ X hX_ge
    set L : ℝ := Real.log X
    have hL210_le_X : L ^ (2 * B + 10) ≤ X :=
      hL210.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq
        (Real.rpow_one X))
    set R : ℕ := max 1 ⌊X / L ^ (2 * B + 10)⌋₊
    have hR_pos : 0 < R := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    obtain ⟨r, hr_approx, hqR⟩ := Real.exists_rat_abs_sub_le_and_den_le α hR_pos
    set q : ℕ := r.den
    set a : ℤ := r.num
    have hq_pos : 1 ≤ q := r.pos
    have hcop : IsCoprime a (q : ℤ) := rat_isCoprime_num_den r
    rw [Rat.cast_def] at hr_approx
    have hqR_r : (q : ℝ) ≤ R := by exact_mod_cast hqR
    have hR_le : (R : ℝ) ≤ X / L ^ (2 * B + 10) := by
      dsimp only [R]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le ((one_le_div (by positivity)).mpr hL210_le_X) (Nat.floor_le (by positivity))
    have happrox_L : |α - (a : ℝ) / q| ≤ L ^ (2 * B + 10) / ((q : ℝ) * X) := by
      have hfl_le_R : (⌊X / L ^ (2 * B + 10)⌋₊ : ℝ) ≤ (R : ℝ) :=
        Nat.cast_le.mpr (le_max_right _ _)
      have hR1 : X / L ^ (2 * B + 10) < (R : ℝ) + 1 := by
        linarith [Nat.lt_floor_add_one (X / L ^ (2 * B + 10))]
      calc |α - (a : ℝ) / q| ≤ 1 / (((R : ℝ) + 1) * q) := hr_approx
        _ ≤ 1 / ((X / L ^ (2 * B + 10)) * q) :=
            one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_right hR1.le (Nat.cast_nonneg q))
        _ = L ^ (2 * B + 10) / ((q : ℝ) * X) := by field_simp
    rcases lt_or_ge (L ^ (2 * B + 10)) (q : ℝ) with hq_gt | hq_le
    · have happrox_q2 : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
        refine hr_approx.trans (one_div_le_one_div_of_le (by positivity) ?_)
        rw [sq]; exact mul_le_mul_of_nonneg_right (hqR_r.trans (by linarith)) (Nat.cast_nonneg q)
      have hv := norm_moebiusExpSum_le_of_rat_approx (N := X) (by linarith) hq_pos hcop happrox_q2
      have hq_inv : (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ X / L ^ (B + 5) / X := by
        have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hlogX_pos _) hq_gt.le
          (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
        rw [← Real.rpow_mul hlogX_pos.le, show (2 * B + 10) * -(1 / 2 : ℝ) = -(B + 5) by ring,
          Real.rpow_neg hlogX_pos.le, ← one_div] at h1
        exact h1.trans_eq (by field_simp)
      have ht1 : X * (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ X / L ^ (B + 5) :=
        (mul_le_mul_of_nonneg_left hq_inv hX_pos.le).trans_eq (by field_simp)
      have ht2 : X ^ (5 / 6 : ℝ) ≤ X / L ^ (B + 5) := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact (mul_le_mul_of_nonneg_right hLB5 (by positivity)).trans_eq
          (by rw [← Real.rpow_add hX_pos]; norm_num)
      have ht3 : X ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) ≤ X / L ^ (B + 5) := by
        have hq_half : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (X / L ^ (2 * B + 10)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg q) (hqR_r.trans hR_le) (by norm_num)
        rw [Real.div_rpow hX_pos.le (Real.rpow_nonneg hlogX_pos.le _),
          ← Real.rpow_mul hlogX_pos.le,
          show (2 * B + 10) * (1 / 2 : ℝ) = B + 5 by ring] at hq_half
        calc X ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)
            ≤ X ^ (1 / 2 : ℝ) * (X ^ (1 / 2 : ℝ) / L ^ (B + 5)) :=
              mul_le_mul_of_nonneg_left hq_half (by positivity)
          _ = (X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) / L ^ (B + 5) := by ring
          _ = X / L ^ (B + 5) := by rw [← Real.rpow_add hX_pos]; norm_num
      have h1L : 1 + L ≤ 2 * L := by linarith
      have h1L4 : (1 + L) ^ 4 ≤ 16 * L ^ 4 :=
        (pow_le_pow_left₀ (by positivity) h1L 4).trans_eq (by ring)
      have hL5_eq : L ^ 4 * (X / L ^ (B + 5)) = X / L ^ (B + 1) := by
        rw [show B + 5 = (B + 1) + 4 by ring, Real.rpow_add hlogX_pos]; field_simp; norm_cast
      have hLB1_le : X / L ^ (B + 1) ≤ X / L ^ B :=
        div_le_div_of_nonneg_left hX_pos.le (by positivity)
          (Real.rpow_le_rpow_of_exponent_le hlogX_gt1.le (by linarith))
      calc ‖moebiusExpSum X α‖
          ≤ 128 * (1 + L) ^ 4 * (X * (q : ℝ) ^ (-(1 / 2 : ℝ)) + X ^ (5 / 6 : ℝ) +
              X ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := hv
        _ ≤ 128 * (16 * L ^ 4) * (3 * (X / L ^ (B + 5))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1L4 (by norm_num)) (by linarith)
              (by positivity) (by positivity)
        _ = 6144 * (L ^ 4 * (X / L ^ (B + 5))) := by ring
        _ ≤ 6144 * (X / L ^ B) := by
            rw [hL5_eq]; exact mul_le_mul_of_nonneg_left hLB1_le (by norm_num)
        _ = 6144 * X / L ^ B := by ring
        _ ≤ C * X / L ^ B := by gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
    · refine (norm_moebiusExpSum_major_arc hB10 hC_sw hsw hq_pos hq_le hX16 hX_sq hlog4
          hL310 happrox_L).trans ?_
      gcongr; exact (le_max_right _ _).trans (le_max_left _ _)

end CircleMethod
