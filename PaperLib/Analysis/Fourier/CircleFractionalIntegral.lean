module

public import PaperLib.Analysis.Approximation.HaarSubspace
public import PaperLib.Analysis.Fourier.Summability.Kernels

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure

/-!
# Fractional Cosine Multipliers on `AddCircle (2 * Real.pi)`

This module establishes the fractional-integral kernel estimate and the periodic
Hardy--Littlewood--Sobolev cosine-multiplier inequality on the `2π`-periodic additive circle
`AddCircle (2 * Real.pi)` equipped with the normalized Haar probability measure
`AddCircle.haarAddCircle`:

1. **Abel-summation fractional kernel bound (`AddCircle.abs_sum_monotone_cos_le_rpow`)**:
   for antitone nonnegative `lam : ℕ → ℝ` with `lam k ≤ M * k ^ (-r)` (`0 < r < 1`) and
   `t ∈ [-π, π] \ {0}`, splitting at `K = ⌊1 / |t|⌋` and applying summation by parts against
   `AddCircle.halfDirichletSum` yields
   `|∑ k ∈ Finset.Icc 1 N, lam k * Real.cos (k * t)| ≤ C * M * |t| ^ (r - 1)`.
2. **Periodic Hardy--Littlewood--Sobolev multiplier
   (`AddCircle.eLpNorm_monotoneCosMultiplier_le`)**:
   the real cosine-multiplier operator `AddCircle.monotoneCosMultiplier` acts by convolution with
   `2 * ∑_{k=1}^N lam k * cos (k ·)` (`AddCircle.monotoneCosMultiplier_eq_integral`) and satisfies
   `‖monotoneCosMultiplier lam N f‖_{L^q} ≤ C * M * ‖f‖_{L^p}` whenever `1 < p`, `1 < q`,
   `0 < r < 1`, and `1 / q = 1 / p - r`.

All proofs use standard Lean axioms.

## References

* Alexander Kushpel, *Optimal linear approximation and isometric extensions*, arXiv:2402.05475
  (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace AddCircle

local instance instFactPosTwoPiCircleFrac : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-! ### 1. Half-Dirichlet Sums and Abel-Summation Fractional Kernel Bound -/

/-- The unnormalized half-Dirichlet sum `D_k(t) = 1 / 2 + ∑_{j = 1}^k cos (j t)` on `ℝ`. -/
def halfDirichletSum (k : ℕ) (t : ℝ) : ℝ :=
  1 / 2 + ∑ j ∈ Finset.Icc 1 k, Real.cos ((j : ℝ) * t)

/-- Function-level definitional formula for `AddCircle.halfDirichletSum`. -/
theorem halfDirichletSum_def (k : ℕ) :
    halfDirichletSum k = fun t ↦ 1 / 2 + ∑ j ∈ Finset.Icc 1 k, Real.cos ((j : ℝ) * t) := by
  ext t; rw [halfDirichletSum]

/-- At `k = 0`, `AddCircle.halfDirichletSum 0 t = 1 / 2`. -/
@[simp, grind =] theorem halfDirichletSum_zero (t : ℝ) : halfDirichletSum 0 t = 1 / 2 := by
  simp [halfDirichletSum]

/-- Recurrence relation `D_{k+1}(t) = D_k(t) + cos ((k + 1) t)`. -/
theorem halfDirichletSum_succ (k : ℕ) (t : ℝ) :
    halfDirichletSum (k + 1) t = halfDirichletSum k t + Real.cos (((k + 1 : ℕ) : ℝ) * t) := by
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  simp only [halfDirichletSum, hIcc]
  rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring

private lemma fourier_coe_re_two_pi (n : ℤ) (t : ℝ) :
    (fourier (T := 2 * Real.pi) n (t : AddCircle (2 * Real.pi))).re =
      Real.cos ((n : ℝ) * t) := by
  rw [fourier_coe_apply, show 2 * (Real.pi : ℂ) * Complex.I * n * t / ((2 * Real.pi : ℝ) : ℂ) =
      (((n : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; field_simp [Real.pi_ne_zero],
    Complex.exp_ofReal_mul_I_re]

/-- Relation between `AddCircle.halfDirichletSum` and the real part of
`AddCircle.circleDirichletKernel` of period `2 * Real.pi`. -/
theorem two_mul_halfDirichletSum_eq_re_circleDirichletKernel (k : ℕ) (t : ℝ) :
    2 * halfDirichletSum k t =
      (circleDirichletKernel (T := 2 * Real.pi) k (t : AddCircle (2 * Real.pi))).re := by
  simp only [circleDirichletKernel_def]
  induction k with
  | zero => simp [halfDirichletSum]
  | succ n ih =>
    have hset : Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) =
        insert (-((n + 1 : ℕ) : ℤ))
          (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) n)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [halfDirichletSum_succ, mul_add, ih, hset,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      Complex.add_re, Complex.add_re, fourier_coe_re_two_pi, fourier_coe_re_two_pi]
    have h1 : (((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * t) = -(((n + 1 : ℕ) : ℝ) * t) := by
      push_cast; ring
    have h2 : ((((n + 1 : ℕ) : ℤ) : ℝ) * t) = ((n + 1 : ℕ) : ℝ) * t := by push_cast; ring
    rw [h1, h2, Real.cos_neg]; ring

/-- **Trigonometric closed-form identity** `2 sin (t / 2) D_k(t) = sin ((k + 1 / 2) t)`. -/
theorem two_mul_sin_half_mul_halfDirichletSum (k : ℕ) (t : ℝ) :
    2 * Real.sin (t / 2) * halfDirichletSum k t = Real.sin (((k : ℝ) + 1 / 2) * t) := by
  have h := congrArg Complex.re (sin_mul_circleDirichletKernel_coe (T := 2 * Real.pi) k t)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← two_mul_halfDirichletSum_eq_re_circleDirichletKernel] at h
  rw [show Real.pi * t / (2 * Real.pi) = t / 2 by field_simp [Real.pi_ne_zero],
    show (2 * (k : ℝ) + 1) * Real.pi * t / (2 * Real.pi) = ((k : ℝ) + 1 / 2) * t by
      field_simp [Real.pi_ne_zero]] at h
  linarith

/-- Trivial linear bound `|D_k(t)| ≤ k + 1` for all `k : ℕ` and `t : ℝ`. -/
theorem abs_halfDirichletSum_le_add_one (k : ℕ) (t : ℝ) :
    |halfDirichletSum k t| ≤ (k : ℝ) + 1 := by
  rw [halfDirichletSum]
  calc |1 / 2 + ∑ j ∈ Finset.Icc 1 k, Real.cos ((j : ℝ) * t)|
      ≤ |1 / 2| + |∑ j ∈ Finset.Icc 1 k, Real.cos ((j : ℝ) * t)| := abs_add_le _ _
    _ ≤ 1 / 2 + ∑ j ∈ Finset.Icc 1 k, |Real.cos ((j : ℝ) * t)| := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 1 / 2 + ∑ _j ∈ Finset.Icc 1 k, (1 : ℝ) := by
        gcongr with j _; exact Real.abs_cos_le_one _
    _ ≤ (k : ℝ) + 1 := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        linarith

/-- Trivial bound `|D_k(t)| ≤ 2 * k + 1` for all `k : ℕ` and `t : ℝ`. -/
theorem abs_halfDirichletSum_le_two_mul_add_one (k : ℕ) (t : ℝ) :
    |halfDirichletSum k t| ≤ 2 * (k : ℝ) + 1 := by
  linarith [abs_halfDirichletSum_le_add_one k t, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- **Dirichlet kernel bound away from zero**: for `t ∈ [-π, π]` with `t ≠ 0`,
`|D_k(t)| ≤ π / (2 * |t|)`. -/
theorem abs_halfDirichletSum_le_pi_div_two_mul_abs (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-Real.pi) Real.pi) (ht0 : t ≠ 0) :
    |halfDirichletSum k t| ≤ Real.pi / (2 * |t|) := by
  have ht_abs_pos : 0 < |t| := abs_pos.mpr ht0
  have hhalf : |t / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [Set.mem_Icc] at ht; linarith [abs_le.mpr ht]
  have hjordan : |t| / Real.pi ≤ |Real.sin (t / 2)| := by
    have h1 := Real.mul_abs_le_abs_sin hhalf
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith [show 2 / Real.pi * (|t| / 2) = |t| / Real.pi by field_simp [Real.pi_ne_zero]]
  have hid : 2 * |Real.sin (t / 2)| * |halfDirichletSum k t| ≤ 1 := by
    have h2 : (2 : ℝ) * |Real.sin (t / 2)| * |halfDirichletSum k t| =
        |2 * Real.sin (t / 2) * halfDirichletSum k t| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h2, two_mul_sin_half_mul_halfDirichletSum]
    exact Real.abs_sin_le_one _
  have hprod : 2 * (|t| / Real.pi) * |halfDirichletSum k t| ≤ 1 :=
    (by gcongr : 2 * (|t| / Real.pi) * |halfDirichletSum k t| ≤
      2 * |Real.sin (t / 2)| * |halfDirichletSum k t|).trans hid
  rw [le_div_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hprod Real.pi_pos.le
  linarith [show 2 * (|t| / Real.pi) * |halfDirichletSum k t| * Real.pi =
      |halfDirichletSum k t| * (2 * |t|) by field_simp [Real.pi_ne_zero]]

/-- **Dirichlet kernel bound away from zero**: for `t ∈ [-π, π]` with `t ≠ 0`,
`|D_k(t)| ≤ π / |t|`. -/
theorem abs_halfDirichletSum_le_pi_div (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-Real.pi) Real.pi) (ht0 : t ≠ 0) :
    |halfDirichletSum k t| ≤ Real.pi / |t| := by
  have ht_abs_pos : 0 < |t| := abs_pos.mpr ht0
  exact (abs_halfDirichletSum_le_pi_div_two_mul_abs k ht ht0).trans (by gcongr; linarith)

/-- **Abel summation by parts** for cosine series on `Finset.Icc a b` (`1 ≤ a`, `a ≤ b`). -/
theorem sum_Icc_mul_cos_eq_abel (lam : ℕ → ℝ) (t : ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, lam k * Real.cos ((k : ℝ) * t) =
      lam b * halfDirichletSum b t - lam a * halfDirichletSum (a - 1) t +
        ∑ k ∈ Finset.Icc a (b - 1), (lam k - lam (k + 1)) * halfDirichletSum k t := by
  induction b with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hcos : Real.cos (((n + 1 : ℕ) : ℝ) * t) =
          halfDirichletSum (n + 1) t - halfDirichletSum (n + 1 - 1) t := by
        have hs := halfDirichletSum_succ (n + 1 - 1) t; rw [Nat.sub_add_cancel ha] at hs; linarith
      have hempty : Finset.Icc (n + 1) (n + 1 - 1) = ∅ :=
        Finset.Icc_eq_empty (by omega)
      rw [Finset.Icc_self, Finset.sum_singleton, hempty, Finset.sum_empty, hcos]; ring
    · have han : a ≤ n := Nat.lt_succ_iff.mp hlt
      have hIcc1 : Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc a (n + 1 - 1) = insert n (Finset.Icc a (n - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, Finset.sum_insert (by simp), ih han,
        hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        show Real.cos (((n + 1 : ℕ) : ℝ) * t) =
          halfDirichletSum (n + 1) t - halfDirichletSum n t by linarith [halfDirichletSum_succ n t]]
      ring

private lemma sum_Icc_rpow_neg_le {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-r) ≤ (N : ℝ) ^ (1 - r) / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  let gf : ℝ → ℝ := fun x ↦ x ^ (1 - r) / (1 - r)
  have hstep : ∀ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-r) ≤ gf k - gf ((k - 1 : ℕ) : ℝ) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    rcases eq_or_lt_of_le hk.1 with rfl | hk2
    · simp only [gf, Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
        Real.zero_rpow h1r.ne', zero_div, sub_zero]
      exact (le_div_iff₀ h1r).mpr (by linarith)
    · have hk1_pos : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hk1_lt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (by omega)
      have hderiv : ∀ x ∈ Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ), HasDerivAt gf (x ^ (-r)) x := by
        intro x hx; have hxpos : 0 < x := lt_of_lt_of_le hk1_pos hx.1
        convert ((hasDerivAt_id x).rpow_const (Or.inl hxpos.ne') (p := 1 - r)).div_const (1 - r)
          using 1
        · rfl
        · rw [show 1 - r - 1 = -r by ring]; simp only [id_eq]; field_simp [h1r.ne']
      obtain ⟨ξ, hξmem, hξslope⟩ := exists_hasDerivAt_eq_slope gf (fun x ↦ x ^ (-r)) hk1_lt
        (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
      rw [show (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring, div_one] at hξslope
      rw [← hξslope]
      exact Real.rpow_le_rpow_of_nonpos (lt_trans hk1_pos hξmem.1) hξmem.2.le (by linarith)
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (gf k - gf ((k - 1 : ℕ) : ℝ)) = gf n - gf 0 := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
  exact (Finset.sum_le_sum hstep).trans_eq
    ((htel N).trans (by simp [gf, Real.zero_rpow h1r.ne']))

private lemma abs_sum_monotone_cos_head_le {r M : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (hM : 0 ≤ M)
    {lam : ℕ → ℝ} (hnonneg : ∀ k, 0 ≤ lam k) (hdom : ∀ k ≥ 1, lam k ≤ M * (k : ℝ) ^ (-r))
    {L : ℕ} {t : ℝ} (ht_abs_pos : 0 < |t|) (hL : (L : ℝ) ≤ 1 / |t|) :
    |∑ k ∈ Finset.Icc 1 L, lam k * Real.cos ((k : ℝ) * t)| ≤
      (1 / (1 - r)) * M * |t| ^ (r - 1) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  have h1 : |∑ k ∈ Finset.Icc 1 L, lam k * Real.cos ((k : ℝ) * t)| ≤
      M * ∑ k ∈ Finset.Icc 1 L, (k : ℝ) ^ (-r) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hnonneg k)]
    exact (mul_le_of_le_one_right (hnonneg k) (Real.abs_cos_le_one _)).trans
      (hdom k (Finset.mem_Icc.mp hk).1)
  have hLrpow : (L : ℝ) ^ (1 - r) ≤ |t| ^ (r - 1) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg L) hL h1r.le).trans_eq (by
      rw [one_div, Real.inv_rpow ht_abs_pos.le, ← Real.rpow_neg ht_abs_pos.le]; congr 1; ring)
  calc _ ≤ M * ((L : ℝ) ^ (1 - r) / (1 - r)) :=
        h1.trans (mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le hr₀ hr₁ L) hM)
    _ = (1 / (1 - r)) * M * (L : ℝ) ^ (1 - r) := by ring
    _ ≤ (1 / (1 - r)) * M * |t| ^ (r - 1) := by gcongr

private lemma abs_sum_monotone_cos_tail_le {r M : ℝ} (hr₀ : 0 < r) (hM : 0 ≤ M)
    {lam : ℕ → ℝ} (hanti : Antitone lam) (hnonneg : ∀ k, 0 ≤ lam k)
    (hdom : ∀ k ≥ 1, lam k ≤ M * (k : ℝ) ^ (-r)) {K N : ℕ} (hKN : K < N) {t : ℝ}
    (ht : t ∈ Set.Icc (-Real.pi) Real.pi) (ht0 : t ≠ 0) (hK : 1 / |t| < (K : ℝ) + 1) :
    |∑ k ∈ Finset.Icc (K + 1) N, lam k * Real.cos ((k : ℝ) * t)| ≤
      Real.pi * M * |t| ^ (r - 1) := by
  have ht_abs_pos : 0 < |t| := abs_pos.mpr ht0
  have hK1N : K + 1 ≤ N := Nat.succ_le_of_lt hKN
  rw [sum_Icc_mul_cos_eq_abel lam t (Nat.le_add_left 1 K) hK1N]; simp only [Nat.add_sub_cancel]
  have hdiff (k : ℕ) : 0 ≤ lam k - lam (k + 1) := sub_nonneg.mpr (hanti (Nat.le_succ k))
  have htel : ∑ k ∈ Finset.Icc (K + 1) (N - 1), (lam k - lam (k + 1)) = lam (K + 1) - lam N := by
    induction N with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hK1N with h_eq | hlt
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, ← h_eq, sub_self]
      · have hIcc : Finset.Icc (K + 1) (n + 1 - 1) = insert n (Finset.Icc (K + 1) (n - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          ih (by omega) (Nat.lt_succ_iff.mp hlt)]; ring
  have hD (k : ℕ) := abs_halfDirichletSum_le_pi_div_two_mul_abs k ht ht0
  have habs_bound : |lam N * halfDirichletSum N t - lam (K + 1) * halfDirichletSum K t +
      ∑ k ∈ Finset.Icc (K + 1) (N - 1), (lam k - lam (k + 1)) * halfDirichletSum k t| ≤
      Real.pi * lam (K + 1) / |t| := by
    have htri1 := abs_add_le (lam N * halfDirichletSum N t - lam (K + 1) * halfDirichletSum K t)
      (∑ k ∈ Finset.Icc (K + 1) (N - 1), (lam k - lam (k + 1)) * halfDirichletSum k t)
    have htri2 := abs_sub (lam N * halfDirichletSum N t) (lam (K + 1) * halfDirichletSum K t)
    rw [abs_mul, abs_of_nonneg (hnonneg N), abs_mul, abs_of_nonneg (hnonneg (K + 1))] at htri2
    have h1 := mul_le_mul_of_nonneg_left (hD N) (hnonneg N)
    have h2 := mul_le_mul_of_nonneg_left (hD K) (hnonneg (K + 1))
    have h3 : |∑ k ∈ Finset.Icc (K + 1) (N - 1), (lam k - lam (k + 1)) * halfDirichletSum k t| ≤
        (∑ k ∈ Finset.Icc (K + 1) (N - 1), (lam k - lam (k + 1))) * (Real.pi / (2 * |t|)) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hdiff k)]
      exact mul_le_mul_of_nonneg_left (hD k) (hdiff k)
    linarith [show lam N * (Real.pi / (2 * |t|)) + lam (K + 1) * (Real.pi / (2 * |t|)) +
        (∑ k ∈ Finset.Icc (K + 1) (N - 1), (lam k - lam (k + 1))) * (Real.pi / (2 * |t|)) =
        Real.pi * lam (K + 1) / |t| by rw [htel]; field_simp [ht_abs_pos.ne']; ring]
  have hK1_rpow : (((K + 1 : ℕ) : ℝ)) ^ (-r) ≤ |t| ^ r := by
    have hle : 1 / |t| ≤ ((K + 1 : ℕ) : ℝ) := by push_cast; exact hK.le
    calc (((K + 1 : ℕ) : ℝ)) ^ (-r) ≤ (1 / |t|) ^ (-r) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
      _ = |t| ^ r := by
          rw [one_div, Real.inv_rpow ht_abs_pos.le, Real.rpow_neg ht_abs_pos.le, inv_inv]
  calc _ ≤ Real.pi * lam (K + 1) / |t| := habs_bound
    _ ≤ Real.pi * (M * (((K + 1 : ℕ) : ℝ)) ^ (-r)) / |t| := by
        gcongr; exact hdom (K + 1) (Nat.le_add_left 1 K)
    _ ≤ Real.pi * (M * |t| ^ r) / |t| := by gcongr
    _ = Real.pi * M * |t| ^ (r - 1) := by rw [Real.rpow_sub ht_abs_pos, Real.rpow_one]; ring

/-- **Abel-summation fractional kernel bound**: for `0 < r < 1`, there exists `C > 0`
(depending only on `r`) such that for every `M ≥ 0`, every antitone nonnegative sequence
`lam : ℕ → ℝ` satisfying `lam k ≤ M * k ^ (-r)` for `k ≥ 1`, every `N : ℕ`, and every
`t ∈ [-π, π]` with `t ≠ 0`,
`|∑ k ∈ Finset.Icc 1 N, lam k * Real.cos (k * t)| ≤ C * M * |t| ^ (r - 1)`. -/
theorem abs_sum_monotone_cos_le_rpow {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    ∃ C > 0, ∀ {M : ℝ}, 0 ≤ M → ∀ {lam : ℕ → ℝ},
      Antitone lam → (∀ k, 0 ≤ lam k) → (∀ k ≥ 1, lam k ≤ M * (k : ℝ) ^ (-r)) →
      ∀ (N : ℕ) {t : ℝ}, t ∈ Set.Icc (-Real.pi) Real.pi → t ≠ 0 →
        |∑ k ∈ Finset.Icc 1 N, lam k * Real.cos ((k : ℝ) * t)| ≤ C * M * |t| ^ (r - 1) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  refine ⟨1 / (1 - r) + Real.pi, by positivity, ?_⟩
  intro M hM lam hanti hnn hdom N t ht ht0
  have ht_abs_pos : 0 < |t| := abs_pos.mpr ht0
  set K : ℕ := Nat.floor (1 / |t|)
  have hK_le : (K : ℝ) ≤ 1 / |t| := Nat.floor_le (by positivity)
  rcases le_or_gt N K with hNK | hKN
  · exact (abs_sum_monotone_cos_head_le hr₀ hr₁ hM hnn hdom ht_abs_pos
      ((Nat.cast_le.mpr hNK).trans hK_le)).trans (by gcongr; linarith [Real.pi_pos])
  · have hsplit : ∑ k ∈ Finset.Icc 1 N, lam k * Real.cos ((k : ℝ) * t) =
        (∑ k ∈ Finset.Icc 1 K, lam k * Real.cos ((k : ℝ) * t)) +
          ∑ k ∈ Finset.Icc (K + 1) N, lam k * Real.cos ((k : ℝ) * t) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega)]
      congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hhead := abs_sum_monotone_cos_head_le hr₀ hr₁ hM hnn hdom ht_abs_pos hK_le
    have htail := abs_sum_monotone_cos_tail_le hr₀ hM hanti hnn hdom hKN ht ht0
      (Nat.lt_floor_add_one (1 / |t|))
    rw [hsplit]
    linarith [abs_add_le (∑ k ∈ Finset.Icc 1 K, lam k * Real.cos ((k : ℝ) * t))
      (∑ k ∈ Finset.Icc (K + 1) N, lam k * Real.cos ((k : ℝ) * t))]

/-- Concrete specialization of `AddCircle.abs_sum_monotone_cos_le_rpow` to `lam k = k ^ (-r)`. -/
theorem abs_sum_monotone_cos_le_rpow_rpow_seq {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    ∃ C > 0, ∀ (N : ℕ) {t : ℝ}, t ∈ Set.Icc (-Real.pi) Real.pi → t ≠ 0 →
      |∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-r) * Real.cos ((k : ℝ) * t)| ≤ C * |t| ^ (r - 1) := by
  obtain ⟨C, hC, hbound⟩ := abs_sum_monotone_cos_le_rpow hr₀ hr₁
  refine ⟨C, hC, ?_⟩
  intro N t ht ht0
  let lam : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (k : ℝ) ^ (-r)
  have hanti : Antitone lam := fun j k hjk ↦ by
    dsimp only [lam]; by_cases hj0 : j = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj0))]; by_cases hk0 : k = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk0))]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk0 h))]
        exact Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0) (by linarith)
    · have hk0 : k ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hj0 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hk0 h))]
      exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0))
        (Nat.cast_le.mpr hjk) (by linarith)
  have hnn (k : ℕ) : 0 ≤ lam k := by
    dsimp only [lam]; split_ifs
    · exact zero_le_one
    · exact Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hdom (k : ℕ) (hk : 1 ≤ k) : lam k ≤ 1 * (k : ℝ) ^ (-r) := by
    dsimp only [lam]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega), one_mul]
  have heq : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-r) * Real.cos ((k : ℝ) * t) =
      ∑ k ∈ Finset.Icc 1 N, lam k * Real.cos ((k : ℝ) * t) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      dsimp only [lam]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk0 h))]
  rw [heq]; simpa only [mul_one] using hbound zero_le_one hanti hnn hdom N ht ht0

/-! ### 2. Periodic Monotone Cosine Multiplier and Hardy--Littlewood--Sobolev Bound -/

/-- The degree-`N` **real cosine-multiplier operator** on `AddCircle (2 * Real.pi)` associated to
a real sequence `lam : ℕ → ℝ`, acting on Fourier modes `1 ≤ k ≤ N` by
`a_k cos(k x) + b_k sin(k x) ↦ lam k * (a_k cos(k x) + b_k sin(k x))`. -/
def monotoneCosMultiplier (lam : ℕ → ℝ) (N : ℕ) (f : AddCircle (2 * Real.pi) → ℝ)
    (x : AddCircle (2 * Real.pi)) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N,
    lam k * ((2 * (fourierCoeff (fun y ↦ (f y : ℂ)) (k : ℤ)).re) *
      realFourierCos (2 * Real.pi) k x +
      (-2 * (fourierCoeff (fun y ↦ (f y : ℂ)) (k : ℤ)).im) *
      realFourierSin (2 * Real.pi) k x)

/-- Function-level definitional formula for `AddCircle.monotoneCosMultiplier`. -/
theorem monotoneCosMultiplier_def (lam : ℕ → ℝ) (N : ℕ) (f : AddCircle (2 * Real.pi) → ℝ) :
    monotoneCosMultiplier lam N f = fun x ↦ ∑ k ∈ Finset.Icc 1 N,
      lam k * ((2 * (fourierCoeff (fun y ↦ (f y : ℂ)) (k : ℤ)).re) *
        realFourierCos (2 * Real.pi) k x +
        (-2 * (fourierCoeff (fun y ↦ (f y : ℂ)) (k : ℤ)).im) *
        realFourierSin (2 * Real.pi) k x) := by
  ext x; rw [monotoneCosMultiplier]

/-- Pointwise evaluation formula for `AddCircle.monotoneCosMultiplier`. -/
@[grind =] theorem monotoneCosMultiplier_apply (lam : ℕ → ℝ) (N : ℕ)
    (f : AddCircle (2 * Real.pi) → ℝ) (x : AddCircle (2 * Real.pi)) :
    monotoneCosMultiplier lam N f x = ∑ k ∈ Finset.Icc 1 N,
      lam k * ((2 * (fourierCoeff (fun y ↦ (f y : ℂ)) (k : ℤ)).re) *
        realFourierCos (2 * Real.pi) k x +
        (-2 * (fourierCoeff (fun y ↦ (f y : ℂ)) (k : ℤ)).im) *
        realFourierSin (2 * Real.pi) k x) := by
  rw [monotoneCosMultiplier]

/-- At truncation order `N = 0`, `AddCircle.monotoneCosMultiplier lam 0 f` vanishes identically. -/
@[simp, grind =] theorem monotoneCosMultiplier_zero_order (lam : ℕ → ℝ)
    (f : AddCircle (2 * Real.pi) → ℝ) :
    monotoneCosMultiplier lam 0 f = 0 := by
  ext x; simp [monotoneCosMultiplier_apply]

/-- For the zero multiplier sequence `lam = 0`, `AddCircle.monotoneCosMultiplier 0 N f` is zero. -/
@[simp, grind =] theorem monotoneCosMultiplier_zero_seq (N : ℕ)
    (f : AddCircle (2 * Real.pi) → ℝ) :
    monotoneCosMultiplier 0 N f = 0 := by
  ext x; simp [monotoneCosMultiplier_apply]

/-- On the zero function, `AddCircle.monotoneCosMultiplier lam N 0` is identically zero. -/
@[simp, grind =] theorem monotoneCosMultiplier_zero_fun (lam : ℕ → ℝ) (N : ℕ) :
    monotoneCosMultiplier lam N 0 = 0 := by
  ext x; simp [monotoneCosMultiplier_apply, fourierCoeff]

/-- On any constant function `x ↦ c`, `AddCircle.monotoneCosMultiplier lam N (fun _ ↦ c)`
vanishes identically because the multiplier omits frequency `0`. -/
theorem monotoneCosMultiplier_const (lam : ℕ → ℝ) (N : ℕ) (c : ℝ)
    (x : AddCircle (2 * Real.pi)) :
    monotoneCosMultiplier lam N (fun _ ↦ c) x = 0 := by
  rw [monotoneCosMultiplier_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
  have hfc : fourierCoeff (fun _ : AddCircle (2 * Real.pi) ↦ (c : ℂ)) (k : ℤ) = 0 := by
    have h1 : (fun _ : AddCircle (2 * Real.pi) ↦ (c : ℂ)) =
        (c : ℂ) • (fourier (T := 2 * Real.pi) 0 : AddCircle (2 * Real.pi) → ℂ) := by
      ext y; simp
    rw [h1, fourierCoeff_const_smul, fourierCoeff_fourier, Pi.single_eq_of_ne hk0, smul_zero]
  simp [hfc]

/-- Continuity of `AddCircle.monotoneCosMultiplier lam N f`. -/
@[fun_prop] theorem continuous_monotoneCosMultiplier (lam : ℕ → ℝ) (N : ℕ)
    (f : AddCircle (2 * Real.pi) → ℝ) :
    Continuous (monotoneCosMultiplier lam N f) := by
  rw [monotoneCosMultiplier_def]; fun_prop

/-- Almost-everywhere congruence for `AddCircle.monotoneCosMultiplier`. -/
theorem monotoneCosMultiplier_congr_ae (lam : ℕ → ℝ) (N : ℕ)
    {f g : AddCircle (2 * Real.pi) → ℝ} (hfg : f =ᵐ[haarAddCircle] g) :
    monotoneCosMultiplier lam N f = monotoneCosMultiplier lam N g := by
  have hc : (fun y : AddCircle (2 * Real.pi) ↦ (f y : ℂ)) =ᵐ[haarAddCircle]
      fun y ↦ (g y : ℂ) := hfg.mono fun _ h ↦ by simp [h]
  ext x; simp only [monotoneCosMultiplier_apply, congr_fun (fourierCoeff_congr_ae hc)]

private lemma fourierCoeff_realFourier_aux (m : ℕ) (hm : 1 ≤ m) (c₁ c₂ : ℂ)
    (f : AddCircle (2 * Real.pi) → ℂ)
    (hf : f = c₁ • (fourier (m : ℤ) : AddCircle (2 * Real.pi) → ℂ) +
      c₂ • (fourier (-(m : ℤ)) : AddCircle (2 * Real.pi) → ℂ)) (n : ℤ) :
    fourierCoeff f n = if n = (m : ℤ) then c₁ else if n = -(m : ℤ) then c₂ else 0 := by
  have hint (k : ℤ) : Integrable (fourier (T := 2 * Real.pi) k : AddCircle (2 * Real.pi) → ℂ)
      haarAddCircle := (fourier k).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hf, fourierCoeff_add (Integrable.smul _ (hint _)) (Integrable.smul _ (hint _)),
    Pi.add_apply, fourierCoeff_const_smul, fourierCoeff_const_smul,
    fourierCoeff_fourier, fourierCoeff_fourier]
  split_ifs with h1 h2
  · subst h1; simp [Pi.single_eq_same, Pi.single_eq_of_ne (show (m : ℤ) ≠ -(m : ℤ) by omega)]
  · subst h2; simp [Pi.single_eq_same, Pi.single_eq_of_ne h1]
  · simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]

/-- Explicit eigenfunction evaluation of `AddCircle.monotoneCosMultiplier` on the `m`-th cosine
mode `realFourierCos (2 * Real.pi) m` (`1 ≤ m ≤ N`). -/
theorem monotoneCosMultiplier_realFourierCos (lam : ℕ → ℝ) {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (x : AddCircle (2 * Real.pi)) :
    monotoneCosMultiplier lam N (realFourierCos (2 * Real.pi) m) x =
      lam m * realFourierCos (2 * Real.pi) m x := by
  have hfc := fourierCoeff_realFourier_aux m hm1 (1 / 2) (1 / 2)
    (fun y ↦ (realFourierCos (2 * Real.pi) m y : ℂ)) (by
      ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, realFourierCos_apply, fourier_neg]
      apply Complex.ext <;> simp; ring)
  rw [monotoneCosMultiplier_apply, Finset.sum_eq_single m]
  · rw [hfc (m : ℤ), ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]; norm_num
  · intro k _ hkm; rw [hfc (k : ℤ)]; split_ifs <;> [omega; omega; simp]
  · intro hm; exact False.elim (hm (Finset.mem_Icc.mpr ⟨hm1, hmN⟩))

/-- Explicit eigenfunction evaluation of `AddCircle.monotoneCosMultiplier` on the `m`-th sine
mode `realFourierSin (2 * Real.pi) m` (`1 ≤ m ≤ N`). -/
theorem monotoneCosMultiplier_realFourierSin (lam : ℕ → ℝ) {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (x : AddCircle (2 * Real.pi)) :
    monotoneCosMultiplier lam N (realFourierSin (2 * Real.pi) m) x =
      lam m * realFourierSin (2 * Real.pi) m x := by
  have hfc := fourierCoeff_realFourier_aux m hm1 (-Complex.I / 2) (Complex.I / 2)
    (fun y ↦ (realFourierSin (2 * Real.pi) m y : ℂ)) (by
      ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, realFourierSin_apply, fourier_neg]
      apply Complex.ext <;> simp <;> ring)
  rw [monotoneCosMultiplier_apply, Finset.sum_eq_single m]
  · rw [hfc (m : ℤ), ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]; norm_num
  · intro k _ hkm; rw [hfc (k : ℤ)]; split_ifs <;> [omega; omega; simp]
  · intro hm; exact False.elim (hm (Finset.mem_Icc.mpr ⟨hm1, hmN⟩))

private lemma integral_finset_sum_mem {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  suffices h : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hs, heq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    refine ⟨by convert ha'.add hs using 1; ext x; simp [Finset.sum_insert ha], ?_⟩
    simp only [Finset.sum_insert ha]; rw [integral_add ha' hs, heq]

/-- **Convolution integral representation** of `AddCircle.monotoneCosMultiplier`: for any
Haar-integrable `f : AddCircle (2 * Real.pi) → ℝ`,
`monotoneCosMultiplier lam N f x` equals
`2 * ∫ y, f y * ∑ k ∈ Finset.Icc 1 N, lam k * (fourier k (x - y)).re ∂haarAddCircle`. -/
theorem monotoneCosMultiplier_eq_integral (lam : ℕ → ℝ) (N : ℕ)
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : Integrable f haarAddCircle)
    (x : AddCircle (2 * Real.pi)) :
    monotoneCosMultiplier lam N f x =
      2 * ∫ y : AddCircle (2 * Real.pi),
        f y * (∑ k ∈ Finset.Icc 1 N, lam k * (fourier (k : ℤ) (x - y)).re) ∂haarAddCircle := by
  have hmode (k : ℕ) :
      lam k * ((2 * (fourierCoeff (fun y ↦ (f y : ℂ)) (k : ℤ)).re) *
          realFourierCos (2 * Real.pi) k x +
        (-2 * (fourierCoeff (fun y ↦ (f y : ℂ)) (k : ℤ)).im) *
          realFourierSin (2 * Real.pi) k x) =
        2 * ∫ y : AddCircle (2 * Real.pi),
          f y * (lam k * (fourier (k : ℤ) (x - y)).re) ∂haarAddCircle := by
    have h1 : (2 * (fourierCoeff (fun y ↦ (f y : ℂ)) (k : ℤ)).re) *
          realFourierCos (2 * Real.pi) k x +
        (-2 * (fourierCoeff (fun y ↦ (f y : ℂ)) (k : ℤ)).im) *
          realFourierSin (2 * Real.pi) k x =
        2 * (fourier (k : ℤ) x * fourierCoeff (fun y ↦ (f y : ℂ)) (k : ℤ)).re := by
      simp only [realFourierCos_apply, realFourierSin_apply, Complex.mul_re]; ring
    have hint : Integrable (fun y : AddCircle (2 * Real.pi) ↦
        fourier (k : ℤ) x * (fourier (-(k : ℤ)) y * (f y : ℂ))) haarAddCircle := by
      simpa [smul_eq_mul] using (hf.ofReal.fourier_smul (-(k : ℤ))).const_mul (fourier (k : ℤ) x)
    have h2 : fourier (k : ℤ) x * fourierCoeff (fun y ↦ (f y : ℂ)) (k : ℤ) =
        ∫ y : AddCircle (2 * Real.pi),
          fourier (k : ℤ) x * (fourier (-(k : ℤ)) y * (f y : ℂ)) ∂haarAddCircle := by
      simp only [fourierCoeff, smul_eq_mul, integral_const_mul]
    have hre : (∫ y : AddCircle (2 * Real.pi),
        fourier (k : ℤ) x * (fourier (-(k : ℤ)) y * (f y : ℂ)) ∂haarAddCircle).re =
        ∫ y : AddCircle (2 * Real.pi),
          (fourier (k : ℤ) x * (fourier (-(k : ℤ)) y * (f y : ℂ))).re ∂haarAddCircle :=
      (Complex.reCLM.integral_comp_comm hint).symm
    rw [h1, h2, hre, ← mul_assoc, mul_comm (lam k) 2,
      mul_assoc, ← integral_const_mul]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
    have hfxy : fourier (T := 2 * Real.pi) (k : ℤ) (x - y) =
        fourier (k : ℤ) x * fourier (-(k : ℤ)) y := by
      induction x using QuotientAddGroup.induction_on with | H a =>
      induction y using QuotientAddGroup.induction_on with | H b =>
      rw [← QuotientAddGroup.mk_sub, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
        ← Complex.exp_add]; congr 1; push_cast; ring
    rw [show fourier (k : ℤ) x * (fourier (-(k : ℤ)) y * (f y : ℂ)) =
        (f y : ℂ) * fourier (k : ℤ) (x - y) by rw [hfxy]; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  rw [monotoneCosMultiplier_apply]; simp_rw [hmode]
  rw [← Finset.mul_sum, ← integral_finset_sum_mem]
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only; rw [Finset.mul_sum]
  · intro k _
    refine (hf.norm.const_mul |lam k|).mono'
      (hf.aestronglyMeasurable.mul (by fun_prop : Continuous fun y : AddCircle (2 * Real.pi) ↦
        lam k * (fourier (k : ℤ) (x - y)).re).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
      ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))) (abs_nonneg _)

private lemma eLpNorm_haarAddCircle_eq_restrict_Ioc {p : ℝ≥0} (hp : 0 < p) (a : ℝ)
    {h : AddCircle (2 * Real.pi) → ℝ} (hh : AEStronglyMeasurable h haarAddCircle) :
    eLpNorm h p haarAddCircle =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ (1 / (p : ℝ)) *
        eLpNorm (fun u : ℝ ↦ h u) p (volume.restrict (Set.Ioc a (a + 2 * Real.pi))) := by
  have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) a
  have hh_vol : AEStronglyMeasurable h volume := by
    rw [volume_eq_smul_haarAddCircle]; exact hh.smul_measure _
  have hmap : eLpNorm h p volume =
      eLpNorm (fun u : ℝ ↦ h u) p (volume.restrict (Set.Ioc a (a + 2 * Real.pi))) := by
    rw [← hmp.map_eq, eLpNorm_map_measure (by rw [hmp.map_eq]; exact hh_vol)
      hmp.measurable.aemeasurable]; rfl
  rw [← hmap, volume_eq_smul_haarAddCircle,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' h (p : ℝ≥0∞)
      haarAddCircle,
    smul_eq_mul, show (1 / (p : ℝ≥0∞)).toReal = 1 / (p : ℝ) by
      rw [one_div, ENNReal.toReal_inv, ENNReal.coe_toReal, one_div], ← mul_assoc,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
    ENNReal.one_rpow, one_mul]

private lemma eLpNorm_indicator_three_periods {p : ℝ≥0} (hp : 0 < p)
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : AEStronglyMeasurable f haarAddCircle) :
    eLpNorm ((Set.Icc (-2 * Real.pi) (4 * Real.pi)).indicator (fun v : ℝ ↦ f v)) p volume =
      ENNReal.ofReal (6 * Real.pi) ^ (1 / (p : ℝ)) * eLpNorm f p haarAddCircle := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have hunion : Set.Ioc (-2 * Real.pi) (4 * Real.pi) =
      (Set.Ioc (-2 * Real.pi) (-2 * Real.pi + 2 * Real.pi) ∪ Set.Ioc 0 (0 + 2 * Real.pi)) ∪
        Set.Ioc (2 * Real.pi) (2 * Real.pi + 2 * Real.pi) := by
    ext v; simp only [Set.mem_Ioc, Set.mem_union]
    refine ⟨fun hv ↦ ?_, by
      rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩⟩
    by_cases hv0 : v ≤ 0
    · exact Or.inl (Or.inl ⟨hv.1, by linarith⟩)
    · by_cases hv2 : v ≤ 2 * Real.pi
      · exact Or.inl (Or.inr ⟨lt_of_not_ge hv0, by linarith⟩)
      · exact Or.inr ⟨lt_of_not_ge hv2, by linarith⟩
  have hdisj1 : Disjoint (Set.Ioc (-2 * Real.pi) (-2 * Real.pi + 2 * Real.pi))
      (Set.Ioc 0 (0 + 2 * Real.pi)) :=
    Set.disjoint_left.mpr fun v h1 h2 ↦ by simp only [Set.mem_Ioc] at h1 h2; linarith
  have hdisj2 : Disjoint (Set.Ioc (-2 * Real.pi) (-2 * Real.pi + 2 * Real.pi) ∪
      Set.Ioc 0 (0 + 2 * Real.pi)) (Set.Ioc (2 * Real.pi) (2 * Real.pi + 2 * Real.pi)) :=
    Set.disjoint_left.mpr fun v h1 h2 ↦ by
      rcases h1 with h1 | h1 <;> simp only [Set.mem_Ioc] at h1 h2 <;> linarith
  rw [hunion, Measure.restrict_union hdisj2 measurableSet_Ioc,
    Measure.restrict_union hdisj1 measurableSet_Ioc]
  have hperiod (a : ℝ) :
      eLpNorm (fun v : ℝ ↦ f v) p (volume.restrict (Set.Ioc a (a + 2 * Real.pi))) =
        ENNReal.ofReal (2 * Real.pi) ^ (1 / (p : ℝ)) * eLpNorm f p haarAddCircle := by
    rw [eLpNorm_haarAddCircle_eq_restrict_Ioc hp a hf, ← mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
      ENNReal.one_rpow, one_mul]
  have hmeas_per (a : ℝ) :
      AEStronglyMeasurable (fun v : ℝ ↦ f v) (volume.restrict (Set.Ioc a (a + 2 * Real.pi))) :=
    (by rw [volume_eq_smul_haarAddCircle]; exact hf.smul_measure _ : AEStronglyMeasurable f volume)
      |>.comp_quasiMeasurePreserving
        (AddCircle.measurePreserving_mk (2 * Real.pi) a).quasiMeasurePreserving
  have hmeas_sum := aestronglyMeasurable_add_measure_iff.mpr
    ⟨aestronglyMeasurable_add_measure_iff.mpr ⟨hmeas_per (-2 * Real.pi), hmeas_per 0⟩,
      hmeas_per (2 * Real.pi)⟩
  have hsum_pow : eLpNorm (fun v : ℝ ↦ f v) p
      ((volume.restrict (Set.Ioc (-2 * Real.pi) (-2 * Real.pi + 2 * Real.pi)) +
        volume.restrict (Set.Ioc 0 (0 + 2 * Real.pi))) +
        volume.restrict (Set.Ioc (2 * Real.pi) (2 * Real.pi + 2 * Real.pi))) ^ (p : ℝ) =
      ENNReal.ofReal (6 * Real.pi) * eLpNorm f p haarAddCircle ^ (p : ℝ) := by
    rw [eLpNorm_nnreal_pow_eq_lintegral hp.ne' hmeas_sum,
      lintegral_add_measure, lintegral_add_measure,
      ← eLpNorm_nnreal_pow_eq_lintegral hp.ne' (hmeas_per (-2 * Real.pi)),
      ← eLpNorm_nnreal_pow_eq_lintegral hp.ne' (hmeas_per 0),
      ← eLpNorm_nnreal_pow_eq_lintegral hp.ne' (hmeas_per (2 * Real.pi)),
      hperiod (-2 * Real.pi), hperiod 0, hperiod (2 * Real.pi),
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    rw [show (ENNReal.ofReal (2 * Real.pi) * eLpNorm f p haarAddCircle ^ (p : ℝ) +
        ENNReal.ofReal (2 * Real.pi) * eLpNorm f p haarAddCircle ^ (p : ℝ)) +
        ENNReal.ofReal (2 * Real.pi) * eLpNorm f p haarAddCircle ^ (p : ℝ) =
        (3 * ENNReal.ofReal (2 * Real.pi)) * eLpNorm f p haarAddCircle ^ (p : ℝ) by ring]
    congr 1; rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
  calc _ = (_ ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    _ = ENNReal.ofReal (6 * Real.pi) ^ (1 / (p : ℝ)) * eLpNorm f p haarAddCircle := by
        rw [hsum_pow, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

private lemma enorm_monotoneCosMultiplier_coe_le {C₀ M r : ℝ} (hC₀ : 0 ≤ C₀) (hM : 0 ≤ M)
    {lam : ℕ → ℝ}
    (hker : ∀ (N : ℕ) {t : ℝ}, t ∈ Set.Icc (-Real.pi) Real.pi → t ≠ 0 →
      |∑ k ∈ Finset.Icc 1 N, lam k * Real.cos ((k : ℝ) * t)| ≤ C₀ * M * |t| ^ (r - 1))
    (N : ℕ) {f : AddCircle (2 * Real.pi) → ℝ} (hf : Integrable f haarAddCircle)
    {u : ℝ} (hu : u ∈ Set.Ioc 0 (2 * Real.pi)) :
    ‖monotoneCosMultiplier lam N f (u : AddCircle (2 * Real.pi))‖ₑ ≤
      ENNReal.ofReal (C₀ * M / Real.pi) *
        TauCeti.rieszPotential volume r
          ((Set.Icc (-2 * Real.pi) (4 * Real.pi)).indicator (fun v : ℝ ↦ f v)) u := by
  let g : ℝ → ℝ := (Set.Icc (-2 * Real.pi) (4 * Real.pi)).indicator (fun v : ℝ ↦ f v)
  rw [monotoneCosMultiplier_eq_integral lam N hf, AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (u - Real.pi)
      (fun t : AddCircle (2 * Real.pi) ↦ f t * ∑ k ∈ Finset.Icc 1 N,
        lam k * (fourier (k : ℤ) ((u : AddCircle (2 * Real.pi)) - t)).re),
    ← mul_assoc, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    show (2 : ℝ) * (2 * Real.pi)⁻¹ = Real.pi⁻¹ by field_simp [Real.pi_ne_zero],
    eNorm_mul, Real.eNorm_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  have hint_le : ‖∫ v in Set.Ioc (u - Real.pi) (u - Real.pi + 2 * Real.pi),
      f v * ∑ k ∈ Finset.Icc 1 N, lam k *
        (fourier (k : ℤ) ((u : AddCircle (2 * Real.pi)) - (v : AddCircle (2 * Real.pi)))).re‖ₑ ≤
      ENNReal.ofReal (C₀ * M) * TauCeti.rieszPotential volume r g u := by
    rw [TauCeti.rieszPotential_def, Module.finrank_self, Nat.cast_one,
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans
      ((setLIntegral_mono_ae' measurableSet_Ioc ?_).trans (setLIntegral_le_lintegral _ _))
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton u)] with v hv_ne hv_mem
    have huv_ne : u - v ≠ 0 := sub_ne_zero.mpr (by simpa [eq_comm] using hv_ne)
    rw [Set.mem_Ioc] at hv_mem hu
    have hv_Icc : v ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hg_eq : g v = f v := Set.indicator_of_mem hv_Icc _
    have hcos_sum : ∑ k ∈ Finset.Icc 1 N, lam k *
        (fourier (k : ℤ) ((u : AddCircle (2 * Real.pi)) - (v : AddCircle (2 * Real.pi)))).re =
        ∑ k ∈ Finset.Icc 1 N, lam k * Real.cos ((k : ℝ) * (u - v)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← QuotientAddGroup.mk_sub _ u v, fourier_coe_re_two_pi]; push_cast; rfl
    rw [eNorm_mul, hcos_sum, ← hg_eq, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    have hmem_Icc : u - v ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
    have hk_abs := hker N hmem_Icc huv_ne
    calc ENNReal.ofReal |g v| *
          ENNReal.ofReal |∑ k ∈ Finset.Icc 1 N, lam k * Real.cos ((k : ℝ) * (u - v))|
        ≤ ENNReal.ofReal |g v| * ENNReal.ofReal (C₀ * M * |u - v| ^ (r - 1)) := by gcongr
      _ = ENNReal.ofReal (C₀ * M) *
            (ENNReal.ofReal (|u - v| ^ (r - 1)) * ENNReal.ofReal |g v|) := by
          rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ = ENNReal.ofReal (C₀ * M) * (‖u - v‖ₑ ^ (r - 1) * ENNReal.ofReal |g v|) := by
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_pos (abs_pos.mpr huv_ne)]
  calc _ ≤ ENNReal.ofReal Real.pi⁻¹ *
          (ENNReal.ofReal (C₀ * M) * TauCeti.rieszPotential volume r g u) := by gcongr
    _ = ENNReal.ofReal (C₀ * M / Real.pi) * TauCeti.rieszPotential volume r g u := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), div_eq_inv_mul]

/-- **Periodic Hardy--Littlewood--Sobolev fractional multiplier inequality**:
for `1 < p`, `1 < q`, `0 < r < 1`, and `(q : ℝ)⁻¹ = (p : ℝ)⁻¹ - r` (`p q : ℝ≥0`), there exists
`C > 0` (depending only on `p`, `q`, `r`) such that for every `M ≥ 0`, every antitone
nonnegative sequence `lam : ℕ → ℝ` with `lam k ≤ M * k ^ (-r)` for `k ≥ 1`, every `N : ℕ`,
and every `f : AddCircle (2 * Real.pi) → ℝ`, the `L^q` norm
`eLpNorm (monotoneCosMultiplier lam N f) q haarAddCircle` is at most
`ENNReal.ofReal (C * M) * eLpNorm f p haarAddCircle`. -/
theorem eLpNorm_monotoneCosMultiplier_le {p q : ℝ≥0} {r : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - r) :
    ∃ C > 0, ∀ {M : ℝ}, 0 ≤ M → ∀ {lam : ℕ → ℝ},
      Antitone lam → (∀ k, 0 ≤ lam k) → (∀ k ≥ 1, lam k ≤ M * (k : ℝ) ^ (-r)) →
      ∀ (N : ℕ) (f : AddCircle (2 * Real.pi) → ℝ),
        eLpNorm (monotoneCosMultiplier lam N f) q haarAddCircle ≤
          ENNReal.ofReal (C * M) * eLpNorm f p haarAddCircle := by
  obtain ⟨C₀, hC₀, hker⟩ := abs_sum_monotone_cos_le_rpow hr₀ hr₁
  obtain ⟨C_hls, hC_hls⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (E := ℝ) (F := ℝ)
    volume (α := r) hr₀ hp (by simpa using hpq)
  let C : ℝ := ((2 * Real.pi)⁻¹) ^ (1 / (q : ℝ)) * (C₀ / Real.pi) *
    ((C_hls : ℝ) + 1) * (6 * Real.pi) ^ (1 / (p : ℝ))
  have hC_pos : 0 < C := mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (div_pos hC₀ Real.pi_pos)) (by positivity)) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨C, hC_pos, ?_⟩
  intro M hM lam hanti hnn hdom N f
  rcases hM.eq_or_lt with rfl | hMpos
  · have hzero : monotoneCosMultiplier lam N f = 0 := by
      ext x; rw [monotoneCosMultiplier_apply]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [le_antisymm (by simpa using hdom k (Finset.mem_Icc.mp hk).1) (hnn k), zero_mul]
    rw [hzero]; simp
  by_cases hf : Integrable f haarAddCircle
  swap
  · have htop : eLpNorm f p haarAddCircle = ∞ := by
      by_contra hne
      exact hf ((memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (lt_of_le_of_ne le_top hne)).integrable
        (by exact_mod_cast hp.le))
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hC_pos hMpos)).ne']; exact le_top
  let g : ℝ → ℝ := (Set.Icc (-2 * Real.pi) (4 * Real.pi)).indicator (fun v : ℝ ↦ f v)
  have hmeas_ind : AEStronglyMeasurable
      ((Set.Ioc 0 (2 * Real.pi)).indicator (fun u : ℝ ↦ monotoneCosMultiplier lam N f u)) volume :=
    ((continuous_monotoneCosMultiplier lam N f).comp
      (AddCircle.continuous_mk' (2 * Real.pi))).aestronglyMeasurable.indicator measurableSet_Ioc
  have h1 : eLpNorm (monotoneCosMultiplier lam N f) q haarAddCircle =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ (1 / (q : ℝ)) *
        eLpNorm (fun u : ℝ ↦ monotoneCosMultiplier lam N f u) q
          (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    simpa using eLpNorm_haarAddCircle_eq_restrict_Ioc (zero_lt_one.trans hq) 0
      (continuous_monotoneCosMultiplier lam N f).aestronglyMeasurable
  have h2 : eLpNorm (fun u : ℝ ↦ monotoneCosMultiplier lam N f u) q
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))) ≤
      ENNReal.ofReal (C₀ * M / Real.pi) * eLpNorm (TauCeti.rieszPotential volume r g) q volume := by
    let c_nn : ℝ≥0 := ⟨C₀ * M / Real.pi, by positivity⟩
    have hc_eq : ENNReal.ofReal (C₀ * M / Real.pi) = (c_nn : ℝ≥0∞) :=
      ENNReal.ofReal_eq_coe_nnreal (by positivity)
    rw [← MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet]
    calc _ ≤ eLpNorm (c_nn • TauCeti.rieszPotential volume r g) q volume := by
          refine eLpNorm_mono_eNorm hmeas_ind fun u ↦ ?_
          rw [Pi.smul_apply, eNorm_eq_self, ENNReal.smul_def, smul_eq_mul, ← hc_eq]
          by_cases hu : u ∈ Set.Ioc 0 (2 * Real.pi)
          · rw [Set.indicator_of_mem hu]
            exact enorm_monotoneCosMultiplier_coe_le hC₀.le hMpos.le
              (fun n {t} ht ht0 ↦ hker hMpos.le hanti hnn hdom n ht ht0) N hf hu
          · rw [Set.indicator_of_notMem hu, eNorm_zero]; exact bot_le
      _ = ENNReal.ofReal (C₀ * M / Real.pi) *
            eLpNorm (TauCeti.rieszPotential volume r g) q volume := by
          rw [eLpNorm_const_smul_nnreal, hc_eq]; rfl
  have h3 : eLpNorm (TauCeti.rieszPotential volume r g) q volume ≤
      ENNReal.ofReal ((C_hls : ℝ) + 1) * eLpNorm g p volume := by
    refine (hC_hls g).trans ?_
    have hle : (C_hls : ℝ≥0∞) ≤ ENNReal.ofReal ((C_hls : ℝ) + 1) := by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by linarith)
    gcongr
  have h4 := eLpNorm_indicator_three_periods (zero_lt_one.trans hp) hf.aestronglyMeasurable
  calc eLpNorm (monotoneCosMultiplier lam N f) q haarAddCircle
      = (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ (1 / (q : ℝ)) *
          eLpNorm (fun u : ℝ ↦ monotoneCosMultiplier lam N f u) q
            (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := h1
    _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ ^ (1 / (q : ℝ)) *
          (ENNReal.ofReal (C₀ * M / Real.pi) *
            (ENNReal.ofReal ((C_hls : ℝ) + 1) *
              (ENNReal.ofReal (6 * Real.pi) ^ (1 / (p : ℝ)) * eLpNorm f p haarAddCircle))) := by
        rw [← h4]; gcongr; exact h2.trans (by gcongr)
    _ = ENNReal.ofReal (C * M) * eLpNorm f p haarAddCircle := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * Real.pi),
          ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
          ← mul_assoc, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp only [C]; ring

end AddCircle

end

end
