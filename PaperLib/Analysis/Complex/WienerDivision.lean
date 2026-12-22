/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AnalyticBesov.ZeroCapacity
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction

/-!
# Analytic Wiener Space $W_+(\mathbb{D})$ and Blaschke Division

Develops the analytic Wiener algebra $W_+(\mathbb{D})$ of power series with absolutely summable
Taylor coefficients on the open unit disc `Metric.ball (0 : ℂ) 1`, its canonical embedding into
`TauCeti.HardySpace`, exact division by linear factors, Blaschke factors, and finite Blaschke
products with quantitative $\ell^1$-norm control, and the $\ell^1$--$\ell^\infty$ Parseval
pairing inequality against `TauCeti.HardySpace`.

## Main declarations

- `Complex.wienerSeries`, `Complex.wienerNorm`: power series $\sum_{k=0}^\infty a_k z^k$ and
  $\ell^1$ Wiener norm $\sum_{k=0}^\infty \|a_k\|$.
- `Complex.hasFPowerSeriesOnBall_wienerSeries`, `Complex.analyticOnNhd_wienerSeries`,
  `Complex.iteratedDeriv_wienerSeries_zero`, `Complex.wienerSeries_eqOn_ball_iff`: holomorphy on
  `Metric.ball (0 : ℂ) 1`, Taylor coefficient recovery, and uniqueness of coefficients.
- `Complex.wienerToHardySpace`, `Complex.hardyBasis_repr_wienerToHardySpace`,
  `Complex.diskFunction_wienerToHardySpace`: embedding of $\ell^1(\mathbb{N})$ into
  `TauCeti.HardySpace` compatible with `TauCeti.HardySpace.diskFunction`.
- `Complex.exists_wiener_div_sub_of_eval_zero`, `Complex.exists_wiener_div_blaschkeFactor`,
  `Complex.exists_wiener_div_finiteBlaschkeProd`: division in $W_+(\mathbb{D})$ by $(z - w)$,
  scalar Blaschke factors, and finite Blaschke products.
- `Complex.norm_inner_wienerToHardySpace_le`: $\ell^1$--$\ell^\infty$ Parseval pairing bound on
  `TauCeti.HardySpace`.

## References

* Alexander Borichev, Karine Fouchet, Rachid Zarouf, *On the Fourier coefficients of powers of a
  finite Blaschke product*, arXiv:2401.17520 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Complex

/-! ### Analytic Wiener Series and Embedding into Hardy Space -/

section WienerSpace

/-- The power series $\sum_{k=0}^\infty a_k z^k$ associated to a complex coefficient sequence. -/
def wienerSeries (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, a k * z ^ k

/-- Definitional unfolding of `Complex.wienerSeries`. -/
theorem wienerSeries_def (a : ℕ → ℂ) (z : ℂ) :
    wienerSeries a z = ∑' k : ℕ, a k * z ^ k :=
  (rfl)

/-- The $\ell^1$ Wiener norm $\sum_{k=0}^\infty \|a_k\|$ of a coefficient sequence. -/
def wienerNorm (a : ℕ → ℂ) : ℝ :=
  ∑' k : ℕ, ‖a k‖

/-- Definitional unfolding of `Complex.wienerNorm`. -/
theorem wienerNorm_def (a : ℕ → ℂ) :
    wienerNorm a = ∑' k : ℕ, ‖a k‖ :=
  (rfl)

/-- The Wiener norm is always nonnegative. -/
theorem wienerNorm_nonneg (a : ℕ → ℂ) : 0 ≤ wienerNorm a :=
  tsum_nonneg fun _ ↦ norm_nonneg _

/-- Evaluating `wienerSeries a` at `0` recovers `a 0`. -/
@[simp]
theorem wienerSeries_apply_zero (a : ℕ → ℂ) : wienerSeries a 0 = a 0 := by
  rw [wienerSeries_def, tsum_eq_single 0 fun k hk ↦ by simp [hk]]
  simp

/-- Absolute convergence of `wienerSeries a z` on the closed unit disc when `∑' k, ‖a k‖ < ∞`. -/
theorem summable_norm_wienerSeries_term {a : ℕ → ℂ} (ha : Summable fun k ↦ ‖a k‖)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable fun k : ℕ ↦ ‖a k * z ^ k‖ :=
  ha.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)

/-- Pointwise bound `‖a k‖ ≤ wienerNorm a` for an $\ell^1$ sequence. -/
theorem norm_le_wienerNorm {a : ℕ → ℂ} (ha : Summable fun k ↦ ‖a k‖) (k : ℕ) :
    ‖a k‖ ≤ wienerNorm a :=
  ha.le_tsum k fun _ _ ↦ norm_nonneg _

/-- Every $\ell^1$ coefficient sequence defines a formal power series converging on `ball 0 1`. -/
theorem hasFPowerSeriesOnBall_wienerSeries {a : ℕ → ℂ} (ha : Summable fun k ↦ ‖a k‖) :
    HasFPowerSeriesOnBall (wienerSeries a) (FormalMultilinearSeries.ofScalars ℂ a) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    have h := p.le_radius_of_bound (wienerNorm a) (r := 1) fun n ↦ by
      rw [NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm]
      exact norm_le_wienerNorm ha n
    simpa using h
  have hp := (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  have hsum : p.sum = wienerSeries a := by
    funext z
    rw [FormalMultilinearSeries.sum, wienerSeries_def]
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rwa [hsum] at hp

/-- Every $\ell^1$ power series is analytic on neighborhoods of every point in `Metric.ball 0 1`. -/
theorem analyticOnNhd_wienerSeries {a : ℕ → ℂ} (ha : Summable fun k ↦ ‖a k‖) :
    AnalyticOnNhd ℂ (wienerSeries a) (Metric.ball 0 1) := fun w hw ↦ by
  have h := (hasFPowerSeriesOnBall_wienerSeries ha).analyticAt_of_mem (y := w)
    (by simpa [← ENNReal.coe_one, Metric.eball_coe] using hw)
  simpa using h

/-- The $k$-th derivative of `wienerSeries a` at `0` is `k! * a k`. -/
theorem iteratedDeriv_wienerSeries_zero {a : ℕ → ℂ} (ha : Summable fun k ↦ ‖a k‖) (k : ℕ) :
    iteratedDeriv k (wienerSeries a) 0 = (k.factorial : ℂ) * a k := by
  have h := (hasFPowerSeriesOnBall_wienerSeries ha).factorial_smul 1 (n := k)
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, one_pow, one_mul,
    FormalMultilinearSeries.coeff_ofScalars, ← iteratedDeriv_eq_iteratedFDeriv] at h
  exact h.symm

/-- Two $\ell^1$ power series agree on `Metric.ball 0 1` if and only if their coefficients agree. -/
theorem wienerSeries_eqOn_ball_iff {a b : ℕ → ℂ} (ha : Summable fun k ↦ ‖a k‖)
    (hb : Summable fun k ↦ ‖b k‖) :
    Set.EqOn (wienerSeries a) (wienerSeries b) (Metric.ball 0 1) ↔ a = b := by
  refine ⟨fun heq ↦ funext fun k ↦ ?_, fun h _ _ ↦ by rw [h]⟩
  have hev : wienerSeries a =ᶠ[𝓝 (0 : ℂ)] wienerSeries b :=
    eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 1, isOpen_ball.mem_nhds
      (mem_ball_self zero_lt_one), fun _ hz ↦ heq hz⟩
  have hd := hev.iteratedDeriv_eq k
  rw [iteratedDeriv_wienerSeries_zero ha k, iteratedDeriv_wienerSeries_zero hb k] at hd
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) hd

private lemma memℓp_two_of_summable_norm {a : ℕ → ℂ} (ha : Summable fun k ↦ ‖a k‖) :
    Memℓp a 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine (ha.mul_left (wienerNorm a)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (norm_le_wienerNorm ha k) (norm_nonneg _)

/-- Canonical embedding of an $\ell^1(\mathbb{N})$ coefficient sequence into
`TauCeti.HardySpace`. -/
def wienerToHardySpace (a : ℕ → ℂ) (ha : Summable fun k ↦ ‖a k‖) : TauCeti.HardySpace :=
  TauCeti.hardyBasis.repr.symm ⟨a, memℓp_two_of_summable_norm ha⟩

/-- The Hardy basis coordinates of `wienerToHardySpace a ha` are the entries of `a`. -/
@[simp]
theorem hardyBasis_repr_wienerToHardySpace (a : ℕ → ℂ) (ha : Summable fun k ↦ ‖a k‖) (k : ℕ) :
    TauCeti.hardyBasis.repr (wienerToHardySpace a ha) k = a k := by
  simp [wienerToHardySpace]

/-- The holomorphic disk function of `wienerToHardySpace a ha` coincides with `wienerSeries a`. -/
@[simp]
theorem diskFunction_wienerToHardySpace (a : ℕ → ℂ) (ha : Summable fun k ↦ ‖a k‖) (z : ℂ) :
    (wienerToHardySpace a ha).diskFunction z = wienerSeries a z := by
  rw [TauCeti.HardySpace.diskFunction_def, wienerSeries_def]
  exact tsum_congr fun k ↦ by rw [← TauCeti.hardyBasis_repr, hardyBasis_repr_wienerToHardySpace]

end WienerSpace

/-! ### Wiener Division by Linear Factors and Finite Blaschke Products -/

section WienerDivision

private lemma analyticOrderAt_blaschkeFactor_self_aux {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderAt (blaschkeFactor w) w = 1 := by
  have hden : 1 - starRingEnd ℂ w * w ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw hw
  have han : AnalyticAt ℂ (blaschkeFactor w) w :=
    analyticOnNhd_blaschkeFactor w w fun h ↦ hden (by rw [h, sub_self])
  refine han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (blaschkeFactor_self w) ?_
  have hd : HasDerivAt (blaschkeFactor w) ((1 - starRingEnd ℂ w * w)⁻¹) w := by
    have hdiv := ((hasDerivAt_id w).sub_const w).div
      (by simpa using ((hasDerivAt_id w).const_mul (starRingEnd ℂ w)).const_sub 1) hden
    exact hdiv.congr_deriv (by
      dsimp only [id]
      rw [sub_self, zero_mul, sub_zero, one_mul, sq, div_mul_cancel_left₀ hden])
  rw [hd.deriv]
  exact inv_ne_zero hden

/-- **Linear division in the analytic Wiener algebra $W_+(\mathbb{D})$.** If
$a \in \ell^1(\mathbb{N})$ and $\sum_{k=0}^\infty a_k w^k = 0$ at $w \in B(0, 1)$, then there
exists $b \in \ell^1(\mathbb{N})$ with $\|b\|_1 \le \|a\|_1 / (1 - \|w\|)$ and
$\sum a_k z^k = (z - w) \sum b_k z^k$ on $B(0, 1)$. -/
theorem exists_wiener_div_sub_of_eval_zero {a : ℕ → ℂ} (ha : Summable fun k ↦ ‖a k‖)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (h0 : wienerSeries a w = 0) :
    ∃ b : ℕ → ℂ, Summable (fun k ↦ ‖b k‖) ∧ wienerNorm b ≤ wienerNorm a / (1 - ‖w‖) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, wienerSeries a z = (z - w) * wienerSeries b z := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  let b : ℕ → ℂ := fun k ↦ ∑' j : ℕ, a (k + 1 + j) * w ^ j
  have hsum_j (k : ℕ) : Summable fun j : ℕ ↦ ‖a (k + 1 + j) * w ^ j‖ := by
    have hshift : Summable fun j : ℕ ↦ ‖a (k + 1 + j)‖ := by
      simpa [add_comm] using (summable_nat_add_iff (k + 1)).mpr ha
    exact hshift.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg w) hw1.le)
  have hrow_sum (j : ℕ) : Summable fun k : ℕ ↦ ‖a (k + 1 + j)‖ * ‖w‖ ^ j := by
    simpa [add_assoc] using ((summable_nat_add_iff (1 + j)).mpr ha).mul_right (‖w‖ ^ j)
  have hrow_le (j : ℕ) : (∑' k : ℕ, ‖a (k + 1 + j)‖ * ‖w‖ ^ j) ≤ wienerNorm a * ‖w‖ ^ j := by
    rw [tsum_mul_right, wienerNorm_def]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg w) j)
    simpa [add_assoc] using ((summable_nat_add_iff (1 + j)).mpr ha).tsum_le_tsum_of_inj
      (fun k ↦ k + (1 + j)) (add_left_injective (1 + j)) (fun _ _ ↦ norm_nonneg _)
      (fun _ ↦ le_rfl) ha
  have hgeom : Summable fun j : ℕ ↦ wienerNorm a * ‖w‖ ^ j :=
    (summable_geometric_of_lt_one (norm_nonneg w) hw1).mul_left (wienerNorm a)
  have hprod_sum : Summable (fun p : ℕ × ℕ ↦ ‖a (p.1 + 1 + p.2)‖ * ‖w‖ ^ p.2) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mp <|
      (summable_prod_of_nonneg
        (fun p ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg w) p.1))).mpr
        ⟨hrow_sum, hgeom.of_nonneg_of_le
          (fun j ↦ tsum_nonneg fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg w) j))
          hrow_le⟩
  have hb_norm_le (k : ℕ) : ‖b k‖ ≤ ∑' j : ℕ, ‖a (k + 1 + j)‖ * ‖w‖ ^ j :=
    (norm_tsum_le_tsum_norm (hsum_j k)).trans_eq (tsum_congr fun j ↦ by rw [norm_mul, norm_pow])
  have hb_sum_inner : Summable fun k : ℕ ↦ ∑' j : ℕ, ‖a (k + 1 + j)‖ * ‖w‖ ^ j :=
    ((summable_prod_of_nonneg
      (fun p ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg w) p.2))).mp hprod_sum).2
  have hb_sum : Summable fun k : ℕ ↦ ‖b k‖ :=
    hb_sum_inner.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb_norm_le
  have hnorm_bound : wienerNorm b ≤ wienerNorm a / (1 - ‖w‖) :=
    calc wienerNorm b = ∑' k : ℕ, ‖b k‖ := rfl
      _ ≤ ∑' k : ℕ, ∑' j : ℕ, ‖a (k + 1 + j)‖ * ‖w‖ ^ j :=
          hb_sum.tsum_le_tsum hb_norm_le hb_sum_inner
      _ = ∑' j : ℕ, ∑' k : ℕ, ‖a (k + 1 + j)‖ * ‖w‖ ^ j := (Summable.tsum_comm hprod_sum).symm
      _ ≤ ∑' j : ℕ, wienerNorm a * ‖w‖ ^ j :=
          (hgeom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦
            mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg w) _)) hrow_le).tsum_le_tsum
            hrow_le hgeom
      _ = wienerNorm a * (1 - ‖w‖)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg w) hw1]
      _ = wienerNorm a / (1 - ‖w‖) := by rw [div_eq_mul_inv]
  have hb_rec (k : ℕ) : b k - w * b (k + 1) = a (k + 1) := by
    have hsplit := (hsum_j k).of_norm.tsum_eq_zero_add
    dsimp only [b]
    rw [hsplit, pow_zero, mul_one, add_zero, show (∑' j : ℕ, a (k + 1 + (j + 1)) * w ^ (j + 1)) =
        w * ∑' j : ℕ, a (k + 1 + 1 + j) * w ^ j by
      rw [← tsum_mul_left]
      exact tsum_congr fun j ↦ by
        rw [show k + 1 + (j + 1) = k + 1 + 1 + j by omega, pow_succ']; ring]
    ring
  have hb_zero : -(w * b 0) = a 0 := by
    have hsplit := (summable_norm_wienerSeries_term ha hw1.le).of_norm.tsum_eq_zero_add
    rw [← wienerSeries_def, h0, pow_zero, mul_one] at hsplit
    have htail : (∑' k : ℕ, a (k + 1) * w ^ (k + 1)) = w * b 0 := by
      dsimp only [b]; rw [← tsum_mul_left]
      exact tsum_congr fun j ↦ by rw [show 0 + 1 + j = j + 1 by omega, pow_succ']; ring
    rw [htail] at hsplit; linear_combination hsplit
  refine ⟨b, hb_sum, hnorm_bound, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hbz : Summable fun k : ℕ ↦ b k * z ^ k :=
    (summable_norm_wienerSeries_term hb_sum hz1).of_norm
  have hbz_mul : Summable fun k : ℕ ↦ b k * z ^ (k + 1) := by
    simpa [pow_succ', mul_left_comm, mul_assoc] using hbz.mul_left z
  have hwbz : Summable fun k : ℕ ↦ w * (b k * z ^ k) := hbz.mul_left w
  calc wienerSeries a z
      = a 0 + ∑' k : ℕ, a (k + 1) * z ^ (k + 1) := by
          rw [wienerSeries_def,
            (summable_norm_wienerSeries_term ha hz1).of_norm.tsum_eq_zero_add, pow_zero, mul_one]
    _ = -(w * b 0) + ∑' k : ℕ, (b k * z ^ (k + 1) - w * (b (k + 1) * z ^ (k + 1))) := by
          rw [hb_zero]; congr 1; exact tsum_congr fun k ↦ by rw [← hb_rec k]; ring
    _ = -(w * b 0) + ((∑' k : ℕ, b k * z ^ (k + 1)) -
          ∑' k : ℕ, w * (b (k + 1) * z ^ (k + 1))) := by
          rw [hbz_mul.tsum_sub ((summable_nat_add_iff 1).mpr hwbz)]
    _ = (∑' k : ℕ, b k * z ^ (k + 1)) - ∑' k : ℕ, w * (b k * z ^ k) := by
          rw [hwbz.tsum_eq_zero_add, pow_zero, mul_one]; ring
    _ = z * wienerSeries b z - w * wienerSeries b z := by
          rw [wienerSeries_def, ← tsum_mul_left, ← tsum_mul_left]
          congr 1; exact tsum_congr fun k ↦ by rw [pow_succ']; ring
    _ = (z - w) * wienerSeries b z := by ring

/-- **Blaschke-factor division in $W_+(\mathbb{D})$.** If $a \in \ell^1(\mathbb{N})$ and
$\sum_{k=0}^\infty a_k w^k = 0$ at $w \in B(0, 1)$, then there exists $c \in \ell^1(\mathbb{N})$
such that $\sum a_k z^k = b_w(z) \sum c_k z^k$ on $B(0, 1)$. -/
theorem exists_wiener_div_blaschkeFactor {a : ℕ → ℂ} (ha : Summable fun k ↦ ‖a k‖)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (h0 : wienerSeries a w = 0) :
    ∃ c : ℕ → ℂ, Summable (fun k ↦ ‖c k‖) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, wienerSeries a z = blaschkeFactor w z * wienerSeries c z := by
  obtain ⟨b, hb_sum, _, hb_eq⟩ := exists_wiener_div_sub_of_eval_zero ha hw h0
  let c : ℕ → ℂ := fun k ↦
    match k with
    | 0 => b 0
    | k + 1 => b (k + 1) - starRingEnd ℂ w * b k
  have hc_sum : Summable fun k ↦ ‖c k‖ := by
    rw [← summable_nat_add_iff 1]
    have hdom : Summable fun k : ℕ ↦ ‖b (k + 1)‖ + ‖w‖ * ‖b k‖ :=
      ((summable_nat_add_iff 1).mpr hb_sum).add (hb_sum.mul_left ‖w‖)
    exact hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      dsimp only [c]
      calc ‖b (k + 1) - starRingEnd ℂ w * b k‖
          ≤ ‖b (k + 1)‖ + ‖starRingEnd ℂ w * b k‖ := norm_sub_le _ _
        _ = ‖b (k + 1)‖ + ‖w‖ * ‖b k‖ := by rw [norm_mul, Complex.norm_conj]
  refine ⟨c, hc_sum, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hbz : Summable fun k : ℕ ↦ b k * z ^ k :=
    (summable_norm_wienerSeries_term hb_sum hz1).of_norm
  have hcz : Summable fun k : ℕ ↦ c k * z ^ k :=
    (summable_norm_wienerSeries_term hc_sum hz1).of_norm
  have hbz_shift : Summable fun k : ℕ ↦ b (k + 1) * z ^ (k + 1) :=
    (summable_nat_add_iff 1).mpr hbz
  have hwbz : Summable fun k : ℕ ↦ starRingEnd ℂ w * z * (b k * z ^ k) :=
    hbz.mul_left (starRingEnd ℂ w * z)
  have hc_val : wienerSeries c z = (1 - starRingEnd ℂ w * z) * wienerSeries b z := by
    calc wienerSeries c z
        = c 0 * z ^ 0 + ∑' k : ℕ, c (k + 1) * z ^ (k + 1) := hcz.tsum_eq_zero_add
      _ = b 0 * z ^ 0 +
            ∑' k : ℕ, (b (k + 1) * z ^ (k + 1) - starRingEnd ℂ w * z * (b k * z ^ k)) := by
            congr 1
            exact tsum_congr fun k ↦ by dsimp only [c]; rw [pow_succ']; ring
      _ = b 0 * z ^ 0 +
            ((∑' k : ℕ, b (k + 1) * z ^ (k + 1)) -
              ∑' k : ℕ, starRingEnd ℂ w * z * (b k * z ^ k)) := by
            rw [hbz_shift.tsum_sub hwbz]
      _ = (b 0 * z ^ 0 + ∑' k : ℕ, b (k + 1) * z ^ (k + 1)) -
            starRingEnd ℂ w * z * wienerSeries b z := by
            rw [wienerSeries_def, ← tsum_mul_left]; ring
      _ = (1 - starRingEnd ℂ w * z) * wienerSeries b z := by
            rw [← hbz.tsum_eq_zero_add, ← wienerSeries_def]; ring
  have hden : 1 - starRingEnd ℂ w * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hw
  rw [hc_val, blaschkeFactor_def, div_mul_eq_mul_div, mul_left_comm (z - w),
    mul_div_cancel_left₀ _ hden, hb_eq z hz]

/-- **Finite Blaschke division in $W_+(\mathbb{D})$.** If $a \in \ell^1(\mathbb{N})$ and
`wienerSeries a` vanishes with multiplicity on `σ : Fin q → ℂ` inside `Metric.ball 0 1`, then
there exists $g \in \ell^1(\mathbb{N})$ with
`wienerSeries a z = finiteBlaschkeProd σ z * wienerSeries g z` on `Metric.ball 0 1`. -/
theorem exists_wiener_div_finiteBlaschkeProd {q : ℕ} {σ : Fin q → ℂ}
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) {a : ℕ → ℂ} (ha : Summable fun k ↦ ‖a k‖)
    (hvan : VanishesOnFinite σ (wienerSeries a)) :
    ∃ g : ℕ → ℂ, Summable (fun k ↦ ‖g k‖) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        wienerSeries a z = finiteBlaschkeProd σ z * wienerSeries g z := by
  classical
  induction q generalizing a with
  | zero => exact ⟨a, ha, fun z _ ↦ by simp [finiteBlaschkeProd_apply]⟩
  | succ q ih =>
    let σ' : Fin q → ℂ := fun i ↦ σ i.castSucc
    let w : ℂ := σ (Fin.last q)
    have hσ' : ∀ i, σ' i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ hσ i.castSucc
    have hw : w ∈ Metric.ball (0 : ℂ) 1 := hσ (Fin.last q)
    have h0 : wienerSeries a w = 0 := by
      simpa using hvan w hw 0 (Finset.card_pos.mpr
        ⟨Fin.last q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
    obtain ⟨c, hc_sum, hc_eq⟩ := exists_wiener_div_blaschkeFactor ha hw h0
    have hc_van : VanishesOnFinite σ' (wienerSeries c) := by
      rw [vanishesOnFinite_iff_natCast_le_analyticOrderAt
        (analyticOnNhd_wienerSeries hc_sum).differentiableOn]
      intro u hu
      have hord_a := (vanishesOnFinite_iff_natCast_le_analyticOrderAt
        (analyticOnNhd_wienerSeries ha).differentiableOn).mp hvan u hu
      have hden : 1 - starRingEnd ℂ w * u ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hu hw
      have han_fac : AnalyticAt ℂ (blaschkeFactor w) u :=
        analyticOnNhd_blaschkeFactor w u fun h ↦ hden (by rw [h, sub_self])
      rw [analyticOrderAt_congr (eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball (0 : ℂ) 1, isOpen_ball.mem_nhds hu, hc_eq⟩)] at hord_a
      change _ ≤ analyticOrderAt (blaschkeFactor w * wienerSeries c) u at hord_a
      rw [analyticOrderAt_mul han_fac (analyticOnNhd_wienerSeries hc_sum u hu)] at hord_a
      have hcard_split : (Finset.univ.filter (fun i : Fin (q + 1) ↦ σ i = u)).card =
          (Finset.univ.filter (fun i : Fin q ↦ σ' i = u)).card + (if w = u then 1 else 0) := by
        simp_rw [Finset.card_filter, Fin.sum_univ_castSucc]; rfl
      by_cases hwu : w = u
      · subst hwu
        simp only [↓reduceIte] at hcard_split
        rw [hcard_split, Nat.cast_add, Nat.cast_one,
          analyticOrderAt_blaschkeFactor_self_aux hw] at hord_a
        cases h1 : analyticOrderAt (wienerSeries c) w with
        | top => simp
        | coe m => rw [h1] at hord_a; norm_cast at hord_a ⊢; omega
      · simp only [hwu, ↓reduceIte, add_zero] at hcard_split
        have hfac_zero : analyticOrderAt (blaschkeFactor w) u = 0 := by
          rw [han_fac.analyticOrderAt_eq_zero, blaschkeFactor_def, div_ne_zero_iff]
          exact ⟨sub_ne_zero.mpr (Ne.symm hwu), hden⟩
        rw [hfac_zero, zero_add] at hord_a
        exact hcard_split ▸ hord_a
    obtain ⟨g, hg_sum, hg_eq⟩ := ih hσ' hc_sum hc_van
    refine ⟨g, hg_sum, fun z hz ↦ ?_⟩
    rw [hc_eq z hz, hg_eq z hz, finiteBlaschkeProd_apply, finiteBlaschkeProd_apply,
      Fin.prod_univ_castSucc]
    ring

end WienerDivision

/-! ### Parseval $\ell^1$--$\ell^\infty$ Pairing Inequality -/

section ParsevalPairing

/-- **$\ell^1$--$\ell^\infty$ Parseval pairing inequality on `TauCeti.HardySpace`.** For every
$g \in H^2(\mathbb{T})$ and $a \in \ell^1(\mathbb{N})$,
$\|\langle g, f_a \rangle\| \le \|a\|_1 \sup_{k \in \mathbb{N}} \|\widehat{g}(k)\|$. -/
theorem norm_inner_wienerToHardySpace_le (g : TauCeti.HardySpace) {a : ℕ → ℂ}
    (ha : Summable fun k ↦ ‖a k‖) :
    ‖⟪g, wienerToHardySpace a ha⟫_ℂ‖ ≤
      wienerNorm a * (⨆ k : ℕ, ‖TauCeti.hardyBasis.repr g k‖) := by
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖TauCeti.hardyBasis.repr g k‖) := by
    refine ⟨‖g‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [TauCeti.hardyBasis_repr]
    exact g.norm_fourierCoeff_le k
  let M : ℝ := ⨆ k : ℕ, ‖TauCeti.hardyBasis.repr g k‖
  have hM_ge (k : ℕ) : ‖TauCeti.hardyBasis.repr g k‖ ≤ M :=
    le_ciSup hbdd k
  have hterm_le (k : ℕ) :
      ‖star (TauCeti.hardyBasis.repr g k) * a k‖ ≤ ‖a k‖ * M := by
    rw [norm_mul, norm_star, mul_comm]
    exact mul_le_mul_of_nonneg_left (hM_ge k) (norm_nonneg _)
  have hsum_norm : Summable fun k : ℕ ↦ ‖star (TauCeti.hardyBasis.repr g k) * a k‖ :=
    (ha.mul_right M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hinner : ⟪g, wienerToHardySpace a ha⟫_ℂ =
      ∑' k : ℕ, star (TauCeti.hardyBasis.repr g k) * a k := by
    rw [← TauCeti.hardyBasis.repr.inner_map_map, lp.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [hardyBasis_repr_wienerToHardySpace, RCLike.inner_apply, mul_comm, RCLike.star_def]
  rw [hinner]
  calc ‖∑' k : ℕ, star (TauCeti.hardyBasis.repr g k) * a k‖
      ≤ ∑' k : ℕ, ‖star (TauCeti.hardyBasis.repr g k) * a k‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, ‖a k‖ * M := hsum_norm.tsum_le_tsum hterm_le (ha.mul_right M)
    _ = wienerNorm a * M := by rw [tsum_mul_right, wienerNorm_def]

end ParsevalPairing

end Complex
