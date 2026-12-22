module

public import PaperLib.Probability.RoughPath.GaussianAreaMoments
public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
public import TauCeti.Topology.MetricSpace.Holder

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Measurable Modifications, Dyadic Rough-Path Chaining, and Existence of Gaussian Lifts

Constructs canonical measurable continuous modifications of unanchored off-diagonal areas and
establishes the Coutin–Qian / Friz–Victoir existence theorem for geometric rough path lifts of
centered $d$-dimensional Gaussian rough processes in the Hurst regime $1 / 3 < H \le 1 / 2$ under
standard Lean axioms:

1. **Measurable continuous modification and rough-path chaining**
   (`RoughPath.exists_measurable_continuous_modification_nnreal`,
   `RoughPath.isPRoughPathOn_of_holder`, `RoughPath.chaos_and_moments_of_tendsto_dyadic_L2`).
2. **Existence of Gaussian geometric rough path lifts**
   (`RoughPath.exists_isGaussianRoughPathLift`).

## References

* Zhongmin Qian, Xingcheng Xu, *Lévy Area Analysis and Parameter Estimation for fOU Processes
  via Non-Geometric Rough Path Theory*, arXiv:1803.11039 (2018) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

namespace RoughPath

/-! ### Dyadic rough-path chaining and measurable continuous modifications -/

section ModificationAndChaining

private lemma dyadic_chaining_rough_holder {d : ℕ} {T K : ℝ} {α : ℝ≥0} (hT : 0 < T)
    (hα : 0 < (α : ℝ)) (hK : 0 ≤ K) {Y : ℝ → Fin d → ℝ}
    {𝕐 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hY_cont : Continuous Y) (h𝕐_cont : Continuous 𝕐)
    (hChen : IsChenMultiplicativeOn (matrixOuterProd (Fin d))
      (fun st ↦ (chordalIncrement Y st, 𝕐 st)) univ)
    (hY_adj : ∀ m k : ℕ, k < 2 ^ m →
      ‖Y (dyadicPt 0 T m (k + 1)) - Y (dyadicPt 0 T m k)‖ ≤
        K * (T / (2 : ℝ) ^ m) ^ (α : ℝ))
    (h𝕐_adj : ∀ m k : ℕ, k < 2 ^ m →
      ‖𝕐 (dyadicPt 0 T m k, dyadicPt 0 T m (k + 1))‖ ≤
        K * (T / (2 : ℝ) ^ m) ^ (2 * (α : ℝ))) :
    (∃ C₁ : ℝ≥0, HolderOnWith C₁ α Y (Icc 0 T)) ∧
      (∃ C₂ : ℝ≥0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
        ‖𝕐 (s, t)‖ ≤ (C₂ : ℝ) * (t - s) ^ (2 * (α : ℝ))) := by
  let r₁ : ℝ := (1 / 2 : ℝ) ^ (α : ℝ); let r₂ : ℝ := (1 / 2 : ℝ) ^ (2 * (α : ℝ))
  have hr₁_lt : r₁ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hr₂_lt : r₂ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  let K' : ℝ := max K ((d : ℝ) * K ^ 2); have hK'0 : 0 ≤ K' := le_max_of_le_left hK
  have hKK' : K ≤ K' := le_max_left _ _; have hdK2 : (d : ℝ) * K ^ 2 ≤ K' := le_max_right _ _
  let A : ℝ := 1 / (1 - r₁); let B : ℝ := (1 + A) / (1 - r₂)
  have hA1 : 1 ≤ A := (one_le_div (by linarith)).mpr
    (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (α : ℝ)])
  have hB1 : 1 ≤ B := (le_div_iff₀ (by linarith)).mpr
    (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (2 * (α : ℝ))])
  have hA_rec : r₁ * (1 + A) ≤ A := by
    have : 1 + r₁ * A = A := by dsimp only [A]; field_simp [show 1 - r₁ ≠ 0 by linarith]; ring
    linarith
  have hB_rec : r₂ * (1 + B + A) ≤ B := by
    have : (1 + A) + r₂ * B = B := by
      dsimp only [B]; field_simp [show 1 - r₂ ≠ 0 by linarith]; ring
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (2 * (α : ℝ))]
  have hd0 : ∀ u : ℝ, 𝕐 (u, u) = 0 := fun u ↦ congrArg Prod.snd (hChen.diag_eq_zero (mem_univ u))
  have hpt_sc : ∀ m n k : ℕ, dyadicPt 0 T (m + n) (k * 2 ^ n) = dyadicPt 0 T m k :=
    fun m n k ↦ by rw [dyadicPt_def, dyadicPt_def, pow_add]; push_cast; field_simp
  have hstep : ∀ (e : ℝ) (m : ℕ),
      (T / (2 : ℝ) ^ (m + 1)) ^ e = (1 / 2 : ℝ) ^ e * (T / (2 : ℝ) ^ m) ^ e := fun e m ↦ by
    rw [pow_succ, show T / ((2 : ℝ) ^ m * 2) = (1 / 2 : ℝ) * (T / (2 : ℝ) ^ m) by ring,
      Real.mul_rpow (by norm_num) (by positivity)]
  have hchen_step : ∀ {u v w M₁ M₂ N₁ N₂ : ℝ},
      ‖Y v - Y u‖ ≤ M₁ → ‖𝕐 (u, v)‖ ≤ N₁ → ‖Y w - Y v‖ ≤ M₂ → ‖𝕐 (v, w)‖ ≤ N₂ →
      ‖Y w - Y u‖ ≤ M₁ + M₂ ∧ ‖𝕐 (u, w)‖ ≤ N₁ + N₂ + (d : ℝ) * M₁ * M₂ :=
    fun {u v w M₁ M₂ N₁ N₂} hY1 h𝕐1 hY2 h𝕐2 ↦ by
      refine ⟨by rw [show Y w - Y u = (Y w - Y v) + (Y v - Y u) by abel]
                 exact (norm_add_le _ _).trans (by linarith), ?_⟩
      have hc := hChen.snd_eq (mem_univ u) (mem_univ v) (mem_univ w); dsimp only at hc; rw [hc]
      have hB_le := (norm_matrixOuterProdCLM_apply_le d (Y v - Y u) (Y w - Y v)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hY1 (Nat.cast_nonneg d)) hY2
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg d) ((norm_nonneg _).trans hY1)))
      exact (norm_add_le _ _).trans
        ((add_le_add ((norm_add_le _ _).trans (add_le_add h𝕐1 h𝕐2)) hB_le).trans_eq (by ring))
  have hrec_Y2 : ∀ m : ℕ, K * (T / (2 : ℝ) ^ (m + 1)) ^ (α : ℝ) +
      A * K * (T / (2 : ℝ) ^ (m + 1)) ^ (α : ℝ) ≤ A * K * (T / (2 : ℝ) ^ m) ^ (α : ℝ) :=
    fun m ↦ by
      rw [hstep (α : ℝ) m]
      exact (show K * (r₁ * (T / (2 : ℝ) ^ m) ^ (α : ℝ)) +
          A * K * (r₁ * (T / (2 : ℝ) ^ m) ^ (α : ℝ)) =
          (r₁ * (1 + A)) * (K * (T / (2 : ℝ) ^ m) ^ (α : ℝ)) by ring).trans_le
        ((mul_le_mul_of_nonneg_right hA_rec (by positivity)).trans_eq (by ring))
  have hrec_𝕐2 : ∀ m : ℕ, K' * (T / (2 : ℝ) ^ (m + 1)) ^ (2 * (α : ℝ)) +
      B * K' * (T / (2 : ℝ) ^ (m + 1)) ^ (2 * (α : ℝ)) +
      (d : ℝ) * (K * (T / (2 : ℝ) ^ (m + 1)) ^ (α : ℝ)) *
        (A * K * (T / (2 : ℝ) ^ (m + 1)) ^ (α : ℝ)) ≤
      B * K' * (T / (2 : ℝ) ^ m) ^ (2 * (α : ℝ)) := fun m ↦ by
    have hmul_sq : ((T / (2 : ℝ) ^ (m + 1)) ^ (α : ℝ)) * ((T / (2 : ℝ) ^ (m + 1)) ^ (α : ℝ)) =
        r₂ * (T / (2 : ℝ) ^ m) ^ (2 * (α : ℝ)) := by
      rw [← Real.rpow_add (by positivity), ← two_mul, hstep (2 * (α : ℝ)) m]
    let S₂ : ℝ := (T / (2 : ℝ) ^ m) ^ (2 * (α : ℝ))
    calc _ = ((1 + B) * K' + A * ((d : ℝ) * K ^ 2)) * (r₂ * S₂) := by
          dsimp only [S₂]; rw [hstep (2 * (α : ℝ)) m, ← hmul_sq]; ring
      _ ≤ ((1 + B) * K' + A * K') * (r₂ * S₂) := mul_le_mul_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_left hdK2 (by positivity)) _) (by positivity)
      _ = (r₂ * (1 + B + A)) * (K' * S₂) := by ring
      _ ≤ B * K' * S₂ := (mul_le_mul_of_nonneg_right hB_rec (by positivity)).trans_eq (by ring)
  have hside : ∀ (dir : Bool) (n m q x : ℕ), q < 2 ^ m → x ≤ 2 ^ n →
      let a := if dir then q * 2 ^ n else (q + 1) * 2 ^ n - x
      let b := if dir then q * 2 ^ n + x else (q + 1) * 2 ^ n
      ‖Y (dyadicPt 0 T (m + n) b) - Y (dyadicPt 0 T (m + n) a)‖ ≤
        A * K * (T / (2 : ℝ) ^ m) ^ (α : ℝ) ∧
      ‖𝕐 (dyadicPt 0 T (m + n) a, dyadicPt 0 T (m + n) b)‖ ≤
        B * K' * (T / (2 : ℝ) ^ m) ^ (2 * (α : ℝ)) := by
    intro dir n; induction n with
    | zero =>
      intro m q x hq hx; simp only [Nat.add_zero, pow_zero, mul_one] at hx ⊢
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl
      · cases dir <;> simp [hd0,
          show (0 : ℝ) ≤ A * K * (T / (2 : ℝ) ^ m) ^ (α : ℝ) by positivity,
          show (0 : ℝ) ≤ B * K' * (T / (2 : ℝ) ^ m) ^ (2 * (α : ℝ)) by positivity]
      · cases dir <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.add_sub_cancel] <;>
        exact ⟨(hY_adj m q hq).trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)),
          (h𝕐_adj m q hq).trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))⟩
    | succ n ih =>
      intro m q x hq hx
      cases dir <;> simp only [↓reduceIte, Bool.false_eq_true]
      · rw [show m + (n + 1) = (m + 1) + n by omega,
          show (q + 1) * 2 ^ (n + 1) = ((2 * q + 1) + 1) * 2 ^ n by rw [pow_succ]; ring]
        rcases le_or_gt x (2 ^ n) with hle | hgt
        · obtain ⟨h1, h2⟩ := ih (m + 1) (2 * q + 1) x (by rw [pow_succ]; omega) hle
          rw [hstep (α : ℝ) m] at h1; rw [hstep (2 * (α : ℝ)) m] at h2
          exact ⟨h1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
            hr₁_lt.le) (by positivity)), h2.trans (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (by positivity) hr₂_lt.le) (by positivity))⟩
        · have hx2 : x ≤ 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two] at hx; exact hx
          have hsp : ((2 * q + 1) + 1) * 2 ^ n - x = (2 * q + 1) * 2 ^ n - (x - 2 ^ n) := by
            rw [Nat.add_one_mul]; omega
          rw [hsp]
          obtain ⟨hY1, h𝕐1⟩ := ih (m + 1) (2 * q) (x - 2 ^ n) (by rw [pow_succ]; omega)
            (by rw [pow_succ] at hx; omega)
          have hY2 : ‖Y (dyadicPt 0 T ((m + 1) + n) (((2 * q + 1) + 1) * 2 ^ n)) -
              Y (dyadicPt 0 T ((m + 1) + n) ((2 * q + 1) * 2 ^ n))‖ ≤
              K * (T / (2 : ℝ) ^ (m + 1)) ^ (α : ℝ) := by
            rw [hpt_sc, hpt_sc]; exact hY_adj (m + 1) (2 * q + 1) (by rw [pow_succ]; omega)
          have h𝕐2 : ‖𝕐 (dyadicPt 0 T ((m + 1) + n) ((2 * q + 1) * 2 ^ n),
              dyadicPt 0 T ((m + 1) + n) (((2 * q + 1) + 1) * 2 ^ n))‖ ≤
              K' * (T / (2 : ℝ) ^ (m + 1)) ^ (2 * (α : ℝ)) := by
            rw [hpt_sc, hpt_sc]
            exact (h𝕐_adj (m + 1) (2 * q + 1) (by rw [pow_succ]; omega)).trans
              (mul_le_mul_of_nonneg_right hKK' (by positivity))
          obtain ⟨hcY, hc𝕐⟩ := hchen_step hY1 h𝕐1 hY2 h𝕐2
          exact ⟨(hcY.trans_eq (by ring)).trans (hrec_Y2 m),
            (hc𝕐.trans_eq (by ring)).trans (hrec_𝕐2 m)⟩
      · rw [show m + (n + 1) = (m + 1) + n by omega,
          show q * 2 ^ (n + 1) = (2 * q) * 2 ^ n by rw [pow_succ]; ring]
        rcases le_or_gt x (2 ^ n) with hle | hgt
        · obtain ⟨h1, h2⟩ := ih (m + 1) (2 * q) x (by rw [pow_succ]; omega) hle
          rw [hstep (α : ℝ) m] at h1; rw [hstep (2 * (α : ℝ)) m] at h2
          exact ⟨h1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
            hr₁_lt.le) (by positivity)), h2.trans (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (by positivity) hr₂_lt.le) (by positivity))⟩
        · have hsp : (2 * q) * 2 ^ n + x = (2 * q + 1) * 2 ^ n + (x - 2 ^ n) := by
            rw [add_mul, one_mul]; omega
          rw [hsp]
          have hY1 : ‖Y (dyadicPt 0 T ((m + 1) + n) ((2 * q + 1) * 2 ^ n)) -
              Y (dyadicPt 0 T ((m + 1) + n) ((2 * q) * 2 ^ n))‖ ≤
              K * (T / (2 : ℝ) ^ (m + 1)) ^ (α : ℝ) := by
            rw [hpt_sc, hpt_sc]; exact hY_adj (m + 1) (2 * q) (by rw [pow_succ]; omega)
          have h𝕐1 : ‖𝕐 (dyadicPt 0 T ((m + 1) + n) ((2 * q) * 2 ^ n),
              dyadicPt 0 T ((m + 1) + n) ((2 * q + 1) * 2 ^ n))‖ ≤
              K' * (T / (2 : ℝ) ^ (m + 1)) ^ (2 * (α : ℝ)) := by
            rw [hpt_sc, hpt_sc]; exact (h𝕐_adj (m + 1) (2 * q) (by rw [pow_succ]; omega)).trans
              (mul_le_mul_of_nonneg_right hKK' (by positivity))
          obtain ⟨hY2, h𝕐2⟩ := ih (m + 1) (2 * q + 1) (x - 2 ^ n) (by rw [pow_succ]; omega)
            (by rw [pow_succ] at hx; omega)
          obtain ⟨hcY, hc𝕐⟩ := hchen_step hY1 h𝕐1 hY2 h𝕐2
          exact ⟨hcY.trans (hrec_Y2 m), hc𝕐.trans (hrec_𝕐2 m)⟩
  let C₁_real : ℝ := 3 * A * K; let C₂_real : ℝ := (3 * B + 3 * A ^ 2) * K'
  have hC₁_nn : 0 ≤ C₁_real := by positivity
  have hC₂_nn : 0 ≤ C₂_real := by positivity
  have hpair : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖Y t - Y s‖ ≤ C₁_real * (t - s) ^ (α : ℝ) ∧
        ‖𝕐 (s, t)‖ ≤ C₂_real * (t - s) ^ (2 * (α : ℝ)) := fun s hs t ht hst ↦ by
    rcases hst.eq_or_lt with rfl | hlt
    · simp [hd0, Real.zero_rpow hα.ne', Real.zero_rpow (by positivity : 2 * (α : ℝ) ≠ 0)]
    · classical
      have hpow0 : Tendsto (fun m : ℕ ↦ T / (2 : ℝ) ^ (m + 1)) atTop (𝓝 0) := by
        simpa only [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).congr fun m ↦ by rw [one_div_pow]).const_mul (T / 2)
          |>.congr fun m ↦ by rw [pow_succ]; ring
      have hex := ((tendsto_order.mp hpow0).2 (t - s) (sub_pos.mpr hlt)).exists
      let m₀ : ℕ := Nat.find hex; have hm₀_gt : T / (2 : ℝ) ^ (m₀ + 1) < t - s := Nat.find_spec hex
      have hm₀_le : t - s ≤ T / (2 : ℝ) ^ m₀ := by
        rcases Nat.eq_zero_or_pos m₀ with hm0 | hmpos
        · rw [hm0, pow_zero, div_one]; linarith [hs.1, ht.2]
        · have hmin := not_lt.mp (Nat.find_min hex (Nat.sub_lt hmpos zero_lt_one))
          rwa [show m₀ - 1 + 1 = m₀ by omega] at hmin
      let m₁ : ℕ := m₀ + 1
      let aSeq : ℕ → ℕ := fun n ↦ ⌈s * (2 : ℝ) ^ (m₁ + n) / T⌉₊
      let bSeq : ℕ → ℕ := fun n ↦ ⌊t * (2 : ℝ) ^ (m₁ + n) / T⌋₊
      have hp_tend : Tendsto (fun n : ℕ ↦ T / (2 : ℝ) ^ (m₁ + n)) atTop (𝓝 0) :=
        (hpow0.comp (tendsto_add_atTop_nat m₀)).congr fun n ↦ by
          dsimp only [Function.comp_def, m₁]; congr 2; omega
      have ha_bds : ∀ n : ℕ, s ≤ dyadicPt 0 T (m₁ + n) (aSeq n) ∧
          dyadicPt 0 T (m₁ + n) (aSeq n) ≤ s + T / (2 : ℝ) ^ (m₁ + n) := fun n ↦ by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (m₁ + n) := by positivity
        have hd0' : 0 ≤ T / (2 : ℝ) ^ (m₁ + n) := div_nonneg hT.le hpos.le
        have h2 := mul_le_mul_of_nonneg_right
          (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hs.1 hpos.le) hT.le)).le hd0'
        have hid : (s * (2 : ℝ) ^ (m₁ + n) / T + 1) * (T / (2 : ℝ) ^ (m₁ + n)) =
            s + T / (2 : ℝ) ^ (m₁ + n) := by field_simp
        have h1 : s = (s * (2 : ℝ) ^ (m₁ + n) / T) * (T / (2 : ℝ) ^ (m₁ + n)) := by field_simp
        rw [dyadicPt_def, zero_add, sub_zero]
        exact ⟨h1.trans_le (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hd0'), by linarith⟩
      have hb_bds : ∀ n : ℕ, dyadicPt 0 T (m₁ + n) (bSeq n) ≤ t ∧
          t ≤ dyadicPt 0 T (m₁ + n) (bSeq n) + T / (2 : ℝ) ^ (m₁ + n) := fun n ↦ by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (m₁ + n) := by positivity
        have hd0' : 0 ≤ T / (2 : ℝ) ^ (m₁ + n) := div_nonneg hT.le hpos.le
        have h2 := mul_le_mul_of_nonneg_right
          (Nat.lt_floor_add_one (t * (2 : ℝ) ^ (m₁ + n) / T)).le hd0'
        have hid : (t * (2 : ℝ) ^ (m₁ + n) / T) * (T / (2 : ℝ) ^ (m₁ + n)) = t := by field_simp
        rw [dyadicPt_def, zero_add, sub_zero]; refine ⟨?_, by linarith⟩
        exact (mul_le_mul_of_nonneg_right
          (Nat.floor_le (div_nonneg (mul_nonneg (hs.1.trans hst) hpos.le) hT.le)) hd0').trans_eq hid
      have ha_tend : Tendsto (fun n : ℕ ↦ dyadicPt 0 T (m₁ + n) (aSeq n)) atTop (𝓝 s) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hp_tend
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (ha_bds n).1)]
        linarith [(ha_bds n).2]
      have hb_tend : Tendsto (fun n : ℕ ↦ dyadicPt 0 T (m₁ + n) (bSeq n)) atTop (𝓝 t) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hp_tend
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hb_bds n).1)]
        linarith [(hb_bds n).2]
      have hev : ∀ᶠ n : ℕ in atTop,
          ‖Y (dyadicPt 0 T (m₁ + n) (bSeq n)) - Y (dyadicPt 0 T (m₁ + n) (aSeq n))‖ ≤
            C₁_real * (t - s) ^ (α : ℝ) ∧
          ‖𝕐 (dyadicPt 0 T (m₁ + n) (aSeq n), dyadicPt 0 T (m₁ + n) (bSeq n))‖ ≤
            C₂_real * (t - s) ^ (2 * (α : ℝ)) := by
        filter_upwards [(tendsto_order.mp (hb_tend.sub ha_tend)).1 _ hm₀_gt] with n hn_gt
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (m₁ + n) := by positivity
        have hstep_pos : 0 < T / (2 : ℝ) ^ (m₁ + n) := div_pos hT hpos
        have hb_top : bSeq n ≤ 2 ^ (m₁ + n) := Nat.floor_le_of_le (by
          calc t * (2 : ℝ) ^ (m₁ + n) / T ≤ T * (2 : ℝ) ^ (m₁ + n) / T :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hpos.le) hT.le
            _ = ((2 ^ (m₁ + n) : ℕ) : ℝ) := by field_simp; norm_cast)
        have hba_diff_gt : ((2 : ℝ) ^ n) < (bSeq n : ℝ) - (aSeq n : ℝ) := by
          have h1 : T / (2 : ℝ) ^ (m₀ + 1) = ((2 : ℝ) ^ n) * (T / (2 : ℝ) ^ (m₁ + n)) := by
            dsimp only [m₁]; simp only [pow_add, pow_succ]; field_simp
          have h2 : dyadicPt 0 T (m₁ + n) (bSeq n) - dyadicPt 0 T (m₁ + n) (aSeq n) =
              ((bSeq n : ℝ) - (aSeq n : ℝ)) * (T / (2 : ℝ) ^ (m₁ + n)) := by
            simp only [dyadicPt_def, zero_add, sub_zero]; ring
          rw [h1, h2] at hn_gt; exact (mul_lt_mul_iff_left₀ hstep_pos).mp hn_gt
        have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hab_r : (aSeq n : ℝ) ≤ (bSeq n : ℝ) := by linarith [h2n_pos, hba_diff_gt]
        have hab : aSeq n ≤ bSeq n := Nat.cast_le.mp hab_r
        have hba_ge : 2 ^ n ≤ bSeq n - aSeq n := (Nat.cast_lt.mp (show ((2 ^ n : ℕ) : ℝ) <
          ((bSeq n - aSeq n : ℕ) : ℝ) by rwa [Nat.cast_sub hab, Nat.cast_pow, Nat.cast_ofNat])).le
        have hba_le : bSeq n - aSeq n ≤ 2 * 2 ^ n := by
          have h1 := (sub_le_sub (hb_bds n).1 (ha_bds n).1).trans hm₀_le
          have h2 : T / (2 : ℝ) ^ m₀ = (2 * ((2 : ℝ) ^ n)) * (T / (2 : ℝ) ^ (m₁ + n)) := by
            dsimp only [m₁]; simp only [pow_add, pow_succ]; field_simp
          have h3 : dyadicPt 0 T (m₁ + n) (bSeq n) - dyadicPt 0 T (m₁ + n) (aSeq n) =
              ((bSeq n - aSeq n : ℕ) : ℝ) * (T / (2 : ℝ) ^ (m₁ + n)) := by
            simp only [dyadicPt_def, zero_add, sub_zero, Nat.cast_sub hab]; ring
          rw [h2, h3] at h1; exact Nat.cast_le.mp (show ((bSeq n - aSeq n : ℕ) : ℝ) ≤
            ((2 * 2 ^ n : ℕ) : ℝ) by push_cast; exact (mul_le_mul_iff_left₀ hstep_pos).mp h1)
        let q₁ : ℕ := aSeq n / 2 ^ n; let c₁ : ℕ := (q₁ + 1) * 2 ^ n
        have hc2_mul : (q₁ + 2) * 2 ^ n = c₁ + 2 ^ n := Nat.succ_mul (q₁ + 1) (2 ^ n)
        have hq₁_le : q₁ * 2 ^ n ≤ aSeq n := by
          simpa only [Nat.mul_comm] using Nat.div_mul_le_self (aSeq n) (2 ^ n)
        have ha_lt_c1 : aSeq n < c₁ := by
          simpa only [c₁, Nat.mul_comm] using Nat.lt_mul_div_succ (aSeq n) (Nat.two_pow_pos n)
        have hc₁_eq : c₁ = q₁ * 2 ^ n + 2 ^ n := by dsimp only [c₁]; rw [add_mul, one_mul]
        have hq₁_lt : q₁ < 2 ^ m₁ := by
          by_contra hge; push Not at hge
          have : 2 ^ (m₁ + n) ≤ q₁ * 2 ^ n := by
            rw [pow_add]; exact Nat.mul_le_mul_right _ hge
          have h2p : 0 < 2 ^ n := Nat.two_pow_pos n
          omega
        have hc₁_le_b : c₁ ≤ bSeq n := by rw [hc₁_eq]; omega
        obtain ⟨hR_Y, hR_𝕐⟩ :=
          hside false n m₁ q₁ (c₁ - aSeq n) hq₁_lt (by rw [hc₁_eq]; omega)
        simp only [Bool.false_eq_true, ↓reduceIte,
          show (q₁ + 1) * 2 ^ n - (c₁ - aSeq n) = aSeq n by dsimp only [c₁]; omega] at hR_Y hR_𝕐
        let S₁ : ℝ := (T / (2 : ℝ) ^ m₁) ^ (α : ℝ)
        let S₂ : ℝ := (T / (2 : ℝ) ^ m₁) ^ (2 * (α : ℝ))
        have hS_sq : S₁ * S₁ = S₂ := by
          dsimp only [S₁, S₂]; rw [← Real.rpow_add (by positivity), ← two_mul]
        have hS₁_le : S₁ ≤ (t - s) ^ (α : ℝ) := Real.rpow_le_rpow (by positivity) hm₀_gt.le hα.le
        have hS₂_le : S₂ ≤ (t - s) ^ (2 * (α : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hm₀_gt.le (by positivity)
        have hAK : 0 ≤ A * K * S₁ := by positivity
        have hBK : 0 ≤ B * K' * S₂ := by positivity
        have hA2K : 0 ≤ A ^ 2 * K' * S₂ := by positivity
        have hC₁_eq : C₁_real * S₁ = 3 * (A * K * S₁) := by dsimp only [C₁_real]; ring
        have hC₂_eq : C₂_real * S₂ = 3 * (B * K' * S₂) + 3 * (A ^ 2 * K' * S₂) := by
          dsimp only [C₂_real]; ring
        have hcross : (d : ℝ) * (A * K * S₁) * (A * K * S₁) ≤ A ^ 2 * K' * S₂ :=
          calc (d : ℝ) * (A * K * S₁) * (A * K * S₁) = ((d : ℝ) * K ^ 2) * (A ^ 2 * S₂) := by
                rw [← hS_sq]; ring
            _ ≤ K' * (A ^ 2 * S₂) := mul_le_mul_of_nonneg_right hdK2 (by positivity)
            _ = A ^ 2 * K' * S₂ := by ring
        change ‖Y _ - Y _‖ ≤ A * K * S₁ at hR_Y; change ‖𝕐 _‖ ≤ B * K' * S₂ at hR_𝕐
        rcases eq_or_lt_of_le hc₁_le_b with hbc_eq | hbc_lt
        · rw [← hbc_eq]
          exact ⟨(hR_Y.trans (by linarith)).trans (mul_le_mul_of_nonneg_left hS₁_le hC₁_nn),
            (hR_𝕐.trans (by linarith)).trans (mul_le_mul_of_nonneg_left hS₂_le hC₂_nn)⟩
        · have hq₂_lt : q₁ + 1 < 2 ^ m₁ := by
            by_contra hge; push Not at hge
            have : 2 ^ (m₁ + n) ≤ c₁ := by
              dsimp only [c₁]; rw [pow_add]; exact Nat.mul_le_mul_right _ hge
            omega
          rcases le_or_gt (bSeq n) ((q₁ + 2) * 2 ^ n) with hb_c2 | hb_gt_c2
          · obtain ⟨hL_Y, hL_𝕐⟩ := hside true n m₁ (q₁ + 1) (bSeq n - c₁) hq₂_lt
              (by dsimp only [c₁]; omega)
            simp only [↓reduceIte, show (q₁ + 1) * 2 ^ n + (bSeq n - c₁) = bSeq n by
              dsimp only [c₁]; omega] at hL_Y hL_𝕐
            change ‖Y _ - Y _‖ ≤ A * K * S₁ at hL_Y; change ‖𝕐 _‖ ≤ B * K' * S₂ at hL_𝕐
            obtain ⟨hY_tot, h𝕐_tot⟩ := hchen_step hR_Y hR_𝕐 hL_Y hL_𝕐
            exact ⟨(hY_tot.trans (by linarith)).trans (mul_le_mul_of_nonneg_left hS₁_le hC₁_nn),
              (h𝕐_tot.trans (by linarith)).trans (mul_le_mul_of_nonneg_left hS₂_le hC₂_nn)⟩
          · let c₂ : ℕ := (q₁ + 2) * 2 ^ n; have hc3_mul := Nat.succ_mul (q₁ + 2) (2 ^ n)
            have hq₃_lt : q₁ + 2 < 2 ^ m₁ := by
              by_contra hge; push Not at hge
              have : 2 ^ (m₁ + n) ≤ c₂ := by
                dsimp only [c₂]; rw [pow_add]; exact Nat.mul_le_mul_right _ hge
              omega
            obtain ⟨hM_Y, hM_𝕐⟩ := hside true n m₁ (q₁ + 1) (2 ^ n) hq₂_lt le_rfl
            simp only [↓reduceIte, show (q₁ + 1) * 2 ^ n + 2 ^ n = c₂ from hc2_mul.symm]
              at hM_Y hM_𝕐
            obtain ⟨hL_Y, hL_𝕐⟩ := hside true n m₁ (q₁ + 2) (bSeq n - c₂) hq₃_lt
              (by dsimp only [c₂]; omega)
            simp only [↓reduceIte, show (q₁ + 2) * 2 ^ n + (bSeq n - c₂) = bSeq n by
              dsimp only [c₂]; omega] at hL_Y hL_𝕐
            change ‖Y _ - Y _‖ ≤ A * K * S₁ at hM_Y hL_Y
            change ‖𝕐 _‖ ≤ B * K' * S₂ at hM_𝕐 hL_𝕐
            obtain ⟨h12_Y, h12_𝕐⟩ := hchen_step hR_Y hR_𝕐 hM_Y hM_𝕐
            obtain ⟨hY_tot, h𝕐_tot⟩ := hchen_step h12_Y h12_𝕐 hL_Y hL_𝕐
            have hcross2 : (d : ℝ) * (A * K * S₁ + A * K * S₁) * (A * K * S₁) ≤
                2 * (A ^ 2 * K' * S₂) := by linarith
            exact ⟨(hY_tot.trans (by linarith)).trans (mul_le_mul_of_nonneg_left hS₁_le hC₁_nn),
              (h𝕐_tot.trans (by linarith)).trans (mul_le_mul_of_nonneg_left hS₂_le hC₂_nn)⟩
      exact ⟨le_of_tendsto ((((hY_cont.tendsto t).comp hb_tend).sub
          ((hY_cont.tendsto s).comp ha_tend)).norm) (hev.mono fun _ h ↦ h.1),
        le_of_tendsto (((h𝕐_cont.tendsto (s, t)).comp (ha_tend.prodMk_nhds hb_tend)).norm)
          (hev.mono fun _ h ↦ h.2)⟩
  have hC₁_hold : HolderOnWith (Real.toNNReal C₁_real) α Y (Icc 0 T) :=
    HolderOnWith.of_dist_le fun s hs t ht ↦ by
      rw [Real.coe_toNNReal _ hC₁_nn]
      rcases le_total s t with hst | hts
      · rw [dist_comm s t, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst),
          dist_comm (Y s) (Y t), dist_eq_norm]; exact (hpair s hs t ht hst).1
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts), dist_eq_norm]
        exact (hpair t ht s hs hts).1
  have hC₂_hold : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖𝕐 (s, t)‖ ≤ (Real.toNNReal C₂_real : ℝ) * (t - s) ^ (2 * (α : ℝ)) :=
    fun s hs t ht hst ↦ by
      rw [Real.coe_toNNReal _ hC₂_nn]; exact (hpair s hs t ht hst).2
  exact ⟨⟨_, hC₁_hold⟩, ⟨_, hC₂_hold⟩⟩

/-- Dyadic rational-grid regularization producing a pointwise measurable and everywhere continuous
modification on `ℝ≥0` from a measurable raw process and a continuous locally Hölder modification. -/
theorem exists_measurable_continuous_modification_nnreal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {uRaw Y : ℝ≥0 → Ω → ℝ} {γ : ℝ≥0} (hγ0 : 0 < (γ : ℝ))
    (hu_meas : ∀ t : ℝ≥0, Measurable (uRaw t))
    (hY_mod : IsModification P uRaw Y) (hY_cont : ∀ ω : Ω, Continuous (Y · ω))
    (hY_hold : ∀ (ω : Ω) (T : ℝ≥0), MemHolderOn γ (Y · ω) (Icc 0 T)) :
    ∃ A : ℝ≥0 → Ω → ℝ, (∀ t : ℝ≥0, Measurable (A t)) ∧
      IsModification P uRaw A ∧ (∀ ω : Ω, Continuous (A · ω)) := by
  let D : ℕ × ℕ → ℝ≥0 := fun nk ↦ (nk.2 : ℝ≥0) / (2 : ℝ≥0) ^ nk.1
  let cellSet : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → Set Ω := fun K C a b ↦
    if D a ≤ (K : ℝ≥0) ∧ D b ≤ (K : ℝ≥0) then
      {ω : Ω | ‖uRaw (D a) ω - uRaw (D b) ω‖ ≤ (C : ℝ) * dist (D a) (D b) ^ (γ : ℝ)} else univ
  let Good : Set Ω := ⋂ K : ℕ, ⋃ C : ℕ, ⋂ a : ℕ × ℕ, ⋂ b : ℕ × ℕ, cellSet K C a b
  have hGood_meas : MeasurableSet Good :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ by
        dsimp only [cellSet]; split_ifs
        · exact measurableSet_le (measurable_norm.comp ((hu_meas (D a)).sub (hu_meas (D b))))
            measurable_const
        · exact MeasurableSet.univ
  have hGood_ae : ∀ᵐ ω ∂P, ω ∈ Good := by
    filter_upwards [ae_all_iff.mpr fun a ↦ hY_mod (D a)] with ω hω
    simp only [Good, mem_iInter, mem_iUnion]; intro K; obtain ⟨C₀, hC₀⟩ := hY_hold ω K
    refine ⟨⌈(C₀ : ℝ)⌉₊, fun a b ↦ ?_⟩; dsimp only [cellSet]; split_ifs with hK
    · change ‖uRaw (D a) ω - uRaw (D b) ω‖ ≤ (⌈(C₀ : ℝ)⌉₊ : ℝ) * _
      rw [hω a, hω b, ← dist_eq_norm]
      exact (hC₀.dist_le ⟨zero_le, hK.1⟩ ⟨zero_le, hK.2⟩).trans
        (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    · exact mem_univ ω
  let qSeq : ℝ≥0 → ℕ → ℝ≥0 := fun t n ↦ (⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hqSeq_le : ∀ (t : ℝ≥0) (n : ℕ), qSeq t n ≤ t := fun t n ↦ by
    rw [← NNReal.coe_le_coe]; dsimp only [qSeq]; push_cast
    exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
  have hqSeq_tend : ∀ t : ℝ≥0, Tendsto (qSeq t) atTop (𝓝 t) := fun t ↦
    NNReal.tendsto_coe.mp ((tendsto_floor_div_two_pow t.coe_nonneg).congr fun n ↦ by
      dsimp only [qSeq]; push_cast; rfl)
  have hcauchy : ∀ {ω : Ω}, ω ∈ Good → ∀ t : ℝ≥0, CauchySeq fun n : ℕ ↦ uRaw (qSeq t n) ω :=
    fun {ω} hω t ↦ by
      simp only [Good, mem_iInter, mem_iUnion] at hω; obtain ⟨C, hC⟩ := hω (⌈t⌉₊ + 1)
      have hbound : ∀ m n : ℕ, dist (uRaw (qSeq t m) ω) (uRaw (qSeq t n) ω) ≤
          (C : ℝ) * dist (qSeq t m) (qSeq t n) ^ (γ : ℝ) := fun m n ↦ by
        have hmK : D (m, ⌊(t : ℝ) * (2 : ℝ) ^ m⌋₊) ≤ ((⌈t⌉₊ + 1 : ℕ) : ℝ≥0) :=
          (hqSeq_le t m).trans ((Nat.le_ceil t).trans (by norm_cast; omega))
        have hnK : D (n, ⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊) ≤ ((⌈t⌉₊ + 1 : ℕ) : ℝ≥0) :=
          (hqSeq_le t n).trans ((Nat.le_ceil t).trans (by norm_cast; omega))
        have hcell := hC (m, ⌊(t : ℝ) * (2 : ℝ) ^ m⌋₊) (n, ⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊)
        dsimp only [cellSet] at hcell
        rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hmK, hnK⟩).elim] at hcell; rwa [dist_eq_norm]
      rw [Metric.cauchySeq_iff]; intro ε hε; by_cases hC0 : C = 0
      · exact ⟨0, fun m _ n _ ↦ (hbound m n).trans_lt (by simpa [hC0] using hε)⟩
      · have hCp : 0 < (C : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC0)
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hqSeq_tend t).cauchySeq _
          (Real.rpow_pos_of_pos (div_pos hε hCp) (1 / (γ : ℝ)))
        refine ⟨N, fun m hm n hn ↦ (hbound m n).trans_lt ?_⟩
        exact (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow dist_nonneg (hN m hm n hn) hγ0)
          hCp).trans_eq (by rw [← Real.rpow_mul (div_nonneg hε.le hCp.le),
            one_div_mul_cancel hγ0.ne', Real.rpow_one, mul_div_cancel₀ _ hCp.ne'])
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦
    let _ := Classical.propDecidable (ω ∈ Good)
    if ω ∈ Good then limUnder atTop (fun n : ℕ ↦ uRaw (qSeq t n) ω) else 0
  have hA_tend : ∀ (t : ℝ≥0) (ω : Ω), Tendsto (fun n : ℕ ↦
      let _ := Classical.propDecidable (ω ∈ Good)
      if ω ∈ Good then uRaw (qSeq t n) ω else 0) atTop (𝓝 (A t ω)) := fun t ω ↦ by
    classical dsimp only [A]; by_cases hω : ω ∈ Good
    · simp only [hω, ↓reduceIte]
      exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy hω t))
    · simp [hω]
  have hA_meas : ∀ t : ℝ≥0, Measurable (A t) := fun t ↦ by
    classical
    exact measurable_of_tendsto_metrizable
      (fun n ↦ Measurable.piecewise hGood_meas (hu_meas (qSeq t n)) measurable_const)
      (tendsto_pi_nhds.mpr (hA_tend t))
  refine ⟨A, hA_meas,
    isModification_iff.mpr fun t ↦ by
      classical
      filter_upwards [hGood_ae, ae_all_iff.mpr fun a ↦ hY_mod (D a), hY_mod t] with
        ω hω hDeq hYt
      dsimp only [A]; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hω).elim]
      exact (((((hY_cont ω).tendsto t).comp (hqSeq_tend t)).congr
        fun n ↦ (hDeq (n, ⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊)).symm).limUnder_eq.trans hYt.symm).symm,
    fun ω ↦ by
      classical by_cases hω : ω ∈ Good
      · refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
        let K : ℕ := ⌈t₀⌉₊ + 1
        have hω' := hω; simp only [Good, mem_iInter, mem_iUnion] at hω'; obtain ⟨C, hC⟩ := hω' K
        have hon : ContinuousOn (A · ω) (Icc (0 : ℝ≥0) (K : ℝ≥0)) :=
          (HolderOnWith.of_dist_le (C := (C : ℝ≥0)) fun s hs t ht ↦ by
            have hstep : ∀ n : ℕ, ‖uRaw (qSeq s n) ω - uRaw (qSeq t n) ω‖ ≤
                (C : ℝ) * dist (qSeq s n) (qSeq t n) ^ (γ : ℝ) := fun n ↦ by
              have hcell := hC (n, ⌊(s : ℝ) * (2 : ℝ) ^ n⌋₊) (n, ⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊)
              dsimp only [cellSet] at hcell
              rwa [ite_eq_left_iff.mpr fun hnot ↦ (hnot
                ⟨(hqSeq_le s n).trans hs.2, (hqSeq_le t n).trans ht.2⟩).elim] at hcell
            have hts : Tendsto (fun n : ℕ ↦ uRaw (qSeq s n) ω) atTop (𝓝 (A s ω)) := by
              simpa [A, hω] using hA_tend s ω
            have htt : Tendsto (fun n : ℕ ↦ uRaw (qSeq t n) ω) atTop (𝓝 (A t ω)) := by
              simpa [A, hω] using hA_tend t ω
            simpa only [dist_eq_norm, NNReal.coe_natCast] using le_of_tendsto_of_tendsto
              (hts.sub htt).norm ((((hqSeq_tend s).dist (hqSeq_tend t)).rpow_const
              (Or.inr hγ0.le)).const_mul _) (Eventually.of_forall hstep)).continuousOn
            (NNReal.coe_pos.mp hγ0)
        exact hon.continuousAt (mem_of_superset (Iio_mem_nhds ((Nat.le_ceil t₀).trans_lt
          (by norm_cast; omega))) fun _ hs ↦ ⟨zero_le, hs.le⟩)
      · rw [show (A · ω) = fun _ ↦ 0 by ext t; simp [A, hω]]; exact continuous_const⟩

private lemma abs_integral_le_eLpNorm_two_toReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → ℝ} (hh : MemLp h 2 P) :
    |∫ ω, h ω ∂P| ≤ (eLpNorm h 2 P).toReal := by
  have hvar := variance_nonneg h P; rw [variance_eq_sub hh] at hvar
  have hsq : (∫ ω, h ω ∂P) ^ 2 ≤ (eLpNorm h 2 P).toReal ^ 2 := by
    rw [eLpNorm_two_toReal_sq hh]; exact sub_nonneg.mp hvar
  exact (sq_le_sq₀ (abs_nonneg _) ENNReal.toReal_nonneg).mp ((sq_abs _).trans_le hsq)

private def tuple4 (a b c e : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨_ + 3, _⟩ => e

/-- Transfers $L^2(P)$ convergence of anchored dyadic Stratonovich approximants of an
`IsGaussianRoughProcess` to second inhomogeneous Wiener chaos membership, first-moment evaluation,
and unanchored off-diagonal second-moment convergence. -/
theorem chaos_and_moments_of_tendsto_dyadic_L2 {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} {X : ℝ → Ω → Fin d → ℝ} {𝕏 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hX : IsGaussianRoughProcess d H X P)
    (hdiag : ∀ (ω : Ω) (s t : ℝ) (i : Fin d),
      𝕏 (s, t) ω i i = (1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2)
    (htend : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ i j : Fin d,
      Tendsto (fun N ↦ eLpNorm (fun ω ↦ dyadicAnchoredStratMatrix d (X · ω) s t N i j -
        𝕏 (s, t) ω i j) 2 P) atTop (𝓝 0)) :
    (∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ i j : Fin d, InWienerChaos P 2 (fun ω ↦ 𝕏 (s, t) ω i j)) ∧
    (∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ i j : Fin d, ∫ ω, 𝕏 (s, t) ω i j ∂P =
      if i = j then (1 / 2 : ℝ) * ∫ ω, (X t ω i - X s ω i) ^ 2 ∂P else 0) ∧
    (∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ {i j : Fin d}, i ≠ j →
      Tendsto (fun N ↦ dyadicTwoDimFullTrapSum (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω i * X uv.2 ω i ∂P)
        (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω j * X uv.2 ω j ∂P) s t N) atTop
        (𝓝 (∫ ω, (X s ω i * (X t ω j - X s ω j) + 𝕏 (s, t) ω i j) ^ 2 ∂P))) := by
  have := hX.isProbabilityMeasure
  have hW := isGaussianProcess_coord hX.isGaussianProcess
  have hchaos : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ i j : Fin d,
      InWienerChaos P 2 (fun ω ↦ 𝕏 (s, t) ω i j) := fun {s t} hs hst i j ↦
    (InProcessWienerChaos.of_tendsto_eLpNorm_two
      (Eventually.of_forall fun N ↦ inProcessWienerChaos_dyadicAnchoredStratMatrix
        hX.isGaussianProcess s t N i j) (htend hs hst i j)).inWienerChaos
  refine ⟨hchaos, fun {s t} hs hst i j ↦ ?_, fun {s t} hs hst {i j} hij ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hdiag]; exact integral_const_mul _ _
    · simp only [hij, ↓reduceIte]
      have hstrat_int : ∀ N : ℕ, ∫ ω, dyadicAnchoredStratMatrix d (X · ω) s t N i j ∂P = 0 :=
        fun N ↦ by
          simp only [dyadicAnchoredStratMatrix_apply, div_eq_inv_mul]
          have hint : ∀ k ∈ Finset.range (2 ^ N), Integrable (fun ω ↦
              ((2 : ℝ)⁻¹ * ((X (dyadicPt s t N k) ω i - X s ω i) +
                (X (dyadicPt s t N (k + 1)) ω i - X s ω i))) *
                (X (dyadicPt s t N (k + 1)) ω j - X (dyadicPt s t N k) ω j)) P := fun k _ ↦
            ((((((hW.hasGaussianLaw_eval (dyadicPt s t N k, i)).memLp_two.sub
                (hW.hasGaussianLaw_eval (s, i)).memLp_two).add
                ((hW.hasGaussianLaw_eval (dyadicPt s t N (k + 1), i)).memLp_two.sub
                  (hW.hasGaussianLaw_eval (s, i)).memLp_two)).const_mul _)).integrable_mul
              ((hW.hasGaussianLaw_eval (dyadicPt s t N (k + 1), j)).memLp_two.sub
                (hW.hasGaussianLaw_eval (dyadicPt s t N k, j)).memLp_two))
          rw [integral_finsetSum _ hint]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          let u : Fin 3 → ℝ := ![s, dyadicPt s t N k, dyadicPt s t N (k + 1)]
          let v : Fin 2 → ℝ := ![dyadicPt s t N k, dyadicPt s t N (k + 1)]
          let f : (Fin 3 → ℝ) → ℝ := fun x ↦ (2 : ℝ)⁻¹ * ((x 1 - x 0) + (x 2 - x 0))
          let g : (Fin 2 → ℝ) → ℝ := fun y ↦ y 1 - y 0
          rw [show (fun ω ↦ ((2 : ℝ)⁻¹ * ((X (dyadicPt s t N k) ω i - X s ω i) +
                (X (dyadicPt s t N (k + 1)) ω i - X s ω i))) *
                (X (dyadicPt s t N (k + 1)) ω j - X (dyadicPt s t N k) ω j)) =
              fun ω ↦ f (fun a ↦ X (u a) ω i) * g (fun b ↦ X (v b) ω j) by
              ext ω; simp [f, g, u, v],
            integral_mul_coord_poly_eq hX.isGaussianProcess hX.measurable_eval hX.integral_eval
              hX.integral_mul_offDiag hij u v (by fun_prop) (by fun_prop)]
          have hg0 : ∫ ω, g (fun b ↦ X (v b) ω j) ∂P = 0 := by
            dsimp only [g, v, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [integral_sub (hW.hasGaussianLaw_eval (dyadicPt s t N (k + 1), j)).integrable
              (hW.hasGaussianLaw_eval (dyadicPt s t N k, j)).integrable,
              hX.integral_eval, hX.integral_eval, sub_self]
          rw [hg0, mul_zero]
      have hX_mem : MemLp (fun ω ↦ 𝕏 (s, t) ω i j) 2 P := (hchaos hs hst i j).2.1
      have hdiff0 : Tendsto (fun N : ℕ ↦
          |∫ ω, (dyadicAnchoredStratMatrix d (X · ω) s t N i j - 𝕏 (s, t) ω i j) ∂P|)
          atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ abs_nonneg _) (fun N ↦ abs_integral_le_eLpNorm_two_toReal
          ((inProcessWienerChaos_dyadicAnchoredStratMatrix
            hX.isGaussianProcess s t N i j).2.1.sub hX_mem))
          ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (htend hs hst i j))
      have hsub0 : Tendsto (fun _ : ℕ ↦ ∫ ω, 𝕏 (s, t) ω i j ∂P) atTop (𝓝 0) := by
        refine (tendsto_zero_iff_norm_tendsto_zero.mpr (hdiff0.congr fun N ↦ by
          have hmN := (inProcessWienerChaos_dyadicAnchoredStratMatrix
            hX.isGaussianProcess s t N i j).2.1.integrable one_le_two
          rw [integral_sub hmN (hX_mem.integrable one_le_two), hstrat_int N, zero_sub, abs_neg,
            ← Real.norm_eq_abs]))
      exact tendsto_nhds_unique (f := fun _ : ℕ ↦ ∫ ω, 𝕏 (s, t) ω i j ∂P)
        tendsto_const_nhds hsub0
  · let base : Ω → ℝ := fun ω ↦ X s ω i * (X t ω j - X s ω j)
    let Z : Ω → ℝ := fun ω ↦ base ω + 𝕏 (s, t) ω i j
    let Z_N : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.range (2 ^ N),
      ((X (dyadicPt s t N k) ω i + X (dyadicPt s t N (k + 1)) ω i) / 2) *
        (X (dyadicPt s t N (k + 1)) ω j - X (dyadicPt s t N k) ω j)
    have hZN_eq : ∀ (N : ℕ) (ω : Ω),
        Z_N N ω = base ω + dyadicAnchoredStratMatrix d (X · ω) s t N i j := fun N ω ↦ by
      dsimp only [Z_N, base, dyadicAnchoredStratMatrix_apply]
      have htel : X s ω i * (X t ω j - X s ω j) = ∑ k ∈ Finset.range (2 ^ N),
          X s ω i * (X (dyadicPt s t N (k + 1)) ω j - X (dyadicPt s t N k) ω j) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ X (dyadicPt s t N k) ω j),
          dyadicPt_two_pow, dyadicPt_zero]
      rw [htel, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hbase_ch : InProcessWienerChaos (fun ti : ℝ × Fin d ↦ fun ω ↦ X ti.1 ω ti.2) P 2 base :=
      ((InProcessWienerChaos.mul_eval hW (s, i) (t, j)).sub
        (InProcessWienerChaos.mul_eval hW (s, i) (s, j))).congr_ae
        (.of_forall fun ω ↦ by simp only [base, Pi.sub_apply]; ring)
    have hZ_mem : MemLp Z 2 P := hbase_ch.2.1.add (hchaos hs hst i j).2.1
    have hZN_mem : ∀ N : ℕ, MemLp (Z_N N) 2 P := fun N ↦
      ((hbase_ch.add (inProcessWienerChaos_dyadicAnchoredStratMatrix
        hX.isGaussianProcess s t N i j)).congr_ae
        (.of_forall fun ω ↦ by simp only [Pi.add_apply, hZN_eq N ω])).2.1
    have hZ_conv : Tendsto (fun N ↦ eLpNorm (Z_N N - Z) 2 P) atTop (𝓝 0) :=
      (htend hs hst i j).congr fun N ↦ eLpNorm_congr_ae (.of_forall fun ω ↦ by
        simp only [Pi.sub_apply, hZN_eq N ω, Z]; ring)
    have hsq_tend : Tendsto (fun N ↦ ∫ ω, (Z_N N ω) ^ 2 ∂P) atTop (𝓝 (∫ ω, (Z ω) ^ 2 ∂P)) := by
      have hnorm_tend : Tendsto (fun N ↦ (eLpNorm (Z_N N) 2 P).toReal) atTop
          (𝓝 (eLpNorm Z 2 P).toReal) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
          ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hZ_conv)
        rw [Real.norm_eq_abs, ← Lp.norm_toLp (Z_N N) (hZN_mem N), ← Lp.norm_toLp Z hZ_mem]
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [← dist_eq_norm, dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae
          ((Lp.coeFn_sub _ _).trans ((hZN_mem N).coeFn_toLp.sub hZ_mem.coeFn_toLp))]
        exact le_rfl
      simpa only [eLpNorm_two_toReal_sq (hZN_mem _), eLpNorm_two_toReal_sq hZ_mem] using
        hnorm_tend.pow 2
    refine hsq_tend.congr fun N ↦ ?_
    rw [integral_congr_ae (.of_forall fun ω ↦
      sq_dyadicTrapPathSum_eq_dyadicTwoDimFullTrapSum (fun u ↦ X u ω i) (fun u ↦ X u ω j) s t N)]
    simp_rw [dyadicTwoDimFullTrapSum_def]
    have hint_ij : ∀ a b : ℕ, Integrable (fun ω ↦
        ((1 / 4 : ℝ) * (X (dyadicPt s t N a) ω i * X (dyadicPt s t N b) ω i +
          X (dyadicPt s t N (a + 1)) ω i * X (dyadicPt s t N b) ω i +
          X (dyadicPt s t N a) ω i * X (dyadicPt s t N (b + 1)) ω i +
          X (dyadicPt s t N (a + 1)) ω i * X (dyadicPt s t N (b + 1)) ω i)) *
        rectIncrement (fun xy : ℝ × ℝ ↦ X xy.1 ω j * X xy.2 ω j)
          (dyadicPt s t N a, dyadicPt s t N (a + 1))
          (dyadicPt s t N b, dyadicPt s t N (b + 1))) P := fun a b ↦ by
      have hm (k : Fin d) (u v : ℝ) : MemLp (fun ω ↦ X u ω k * X v ω k) 2 P :=
        (InProcessWienerChaos.mul_eval hW (u, k) (v, k)).2.1
      let a0 := dyadicPt s t N a; let a1 := dyadicPt s t N (a + 1)
      let b0 := dyadicPt s t N b; let b1 := dyadicPt s t N (b + 1)
      have h1 : MemLp (fun ω ↦ (1 / 4 : ℝ) * (X a0 ω i * X b0 ω i + X a1 ω i * X b0 ω i +
          X a0 ω i * X b1 ω i + X a1 ω i * X b1 ω i)) 2 P :=
        ((((hm i a0 b0).add (hm i a1 b0)).add (hm i a0 b1)).add (hm i a1 b1)).const_mul _
      have h2 : MemLp (fun ω ↦ rectIncrement (fun xy : ℝ × ℝ ↦ X xy.1 ω j * X xy.2 ω j)
          (a0, a1) (b0, b1)) 2 P :=
        ((((hm j a1 b1).sub (hm j a0 b1)).sub (hm j a1 b0)).add (hm j a0 b0)).ae_eq
          (.of_forall fun ω ↦ by simp only [rectIncrement_apply, Pi.add_apply, Pi.sub_apply])
      exact h1.integrable_mul h2
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_ij a b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ hint_ij a b]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    let u := tuple4 (dyadicPt s t N a) (dyadicPt s t N (a + 1))
      (dyadicPt s t N b) (dyadicPt s t N (b + 1))
    let f : (Fin 4 → ℝ) → ℝ := fun x ↦ (1 / 4 : ℝ) * (x ⟨0, by decide⟩ * x ⟨2, by decide⟩ +
      x ⟨1, by decide⟩ * x ⟨2, by decide⟩ + x ⟨0, by decide⟩ * x ⟨3, by decide⟩ +
      x ⟨1, by decide⟩ * x ⟨3, by decide⟩)
    let g : (Fin 4 → ℝ) → ℝ := fun y ↦ y ⟨1, by decide⟩ * y ⟨3, by decide⟩ -
      y ⟨0, by decide⟩ * y ⟨3, by decide⟩ - y ⟨1, by decide⟩ * y ⟨2, by decide⟩ +
      y ⟨0, by decide⟩ * y ⟨2, by decide⟩
    have hrew : (fun ω ↦ ((1 / 4 : ℝ) * (X (dyadicPt s t N a) ω i * X (dyadicPt s t N b) ω i +
          X (dyadicPt s t N (a + 1)) ω i * X (dyadicPt s t N b) ω i +
          X (dyadicPt s t N a) ω i * X (dyadicPt s t N (b + 1)) ω i +
          X (dyadicPt s t N (a + 1)) ω i * X (dyadicPt s t N (b + 1)) ω i)) *
        rectIncrement (fun xy : ℝ × ℝ ↦ X xy.1 ω j * X xy.2 ω j)
          (dyadicPt s t N a, dyadicPt s t N (a + 1))
          (dyadicPt s t N b, dyadicPt s t N (b + 1))) =
        fun ω ↦ f (fun p ↦ X (u p) ω i) * g (fun q ↦ X (u q) ω j) := rfl
    rw [hrew, integral_mul_coord_poly_eq hX.isGaussianProcess hX.measurable_eval hX.integral_eval
      hX.integral_mul_offDiag hij u u (by fun_prop) (by fun_prop)]
    have hm : ∀ (k : Fin d) (p q : ℝ), Integrable (fun ω ↦ X p ω k * X q ω k) P := fun k p q ↦
      (hW.hasGaussianLaw_eval (p, k)).memLp_two.integrable_mul
        (hW.hasGaussianLaw_eval (q, k)).memLp_two
    congr 1
    · change ∫ ω, (1 / 4 : ℝ) * (X (dyadicPt s t N a) ω i * X (dyadicPt s t N b) ω i +
        X (dyadicPt s t N (a + 1)) ω i * X (dyadicPt s t N b) ω i +
        X (dyadicPt s t N a) ω i * X (dyadicPt s t N (b + 1)) ω i +
        X (dyadicPt s t N (a + 1)) ω i * X (dyadicPt s t N (b + 1)) ω i) ∂P = _
      rw [integral_const_mul, integral_add _ (hm i _ _), integral_add _ (hm i _ _),
        integral_add (hm i _ _) (hm i _ _)]
      · exact (hm i _ _).add (hm i _ _)
      · exact ((hm i _ _).add (hm i _ _)).add (hm i _ _)
    · change ∫ ω, (X (dyadicPt s t N (a + 1)) ω j * X (dyadicPt s t N (b + 1)) ω j -
        X (dyadicPt s t N a) ω j * X (dyadicPt s t N (b + 1)) ω j -
        X (dyadicPt s t N (a + 1)) ω j * X (dyadicPt s t N b) ω j +
        X (dyadicPt s t N a) ω j * X (dyadicPt s t N b) ω j) ∂P = _
      rw [rectIncrement_apply, integral_add _ (hm j _ _), integral_sub _ (hm j _ _),
        integral_sub (hm j _ _) (hm j _ _)]
      · exact (hm j _ _).sub (hm j _ _)
      · exact ((hm j _ _).sub (hm j _ _)).sub (hm j _ _)

/-- Upgrades continuous $(\gamma, 2\gamma)$-Hölder Chen paths on $[0, T]$ with $1 / p \le \gamma$
and $1 / H < p < 3$ ($1 / 3 < H \le 1 / 2$) into `IsPRoughPathOn (matrixOuterProdCLM d) p`. -/
theorem isPRoughPathOn_of_holder {d : ℕ} {H T p : ℝ} (hH : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    (hT : 0 ≤ T) (hp1 : 1 / H < p) (hp3 : p < 3)
    {Y : ℝ → Fin d → ℝ} {𝕐 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hChen : IsChenMultiplicativeOn (matrixOuterProd (Fin d))
      (fun st ↦ (chordalIncrement Y st, 𝕐 st)) univ)
    (hY_cont : Continuous Y) (h𝕐_cont : Continuous 𝕐)
    {γ : ℝ≥0} {C₁ C₂ : ℝ≥0} (hγ : 1 / p ≤ (γ : ℝ))
    (hC₁ : HolderOnWith C₁ γ Y (Icc 0 T))
    (hC₂ : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖𝕐 (s, t)‖ ≤ (C₂ : ℝ) * (t - s) ^ (2 * (γ : ℝ))) :
    IsPRoughPathOn (matrixOuterProdCLM d) p Y 𝕐 0 T := by
  have hH0 : 0 < H := by linarith
  have hp2 : 2 ≤ p := ((le_div_iff₀ hH0).mpr (by linarith)).trans hp1.le
  have hp0 : 0 < p := by positivity
  let D₁ : ℝ := (C₁ : ℝ) * (T + 1) ^ ((γ : ℝ) - 1 / p)
  let D₂ : ℝ := (C₂ : ℝ) * (T + 1) ^ (2 * ((γ : ℝ) - 1 / p))
  refine isPRoughPathOn_iff.mpr ⟨hp2, hp3, ?_, hY_cont.continuousOn, h𝕐_cont.continuousOn, ?_, ?_⟩
  · refine isChenMultiplicativeOn_iff.mpr fun s u t _ _ _ ↦ Prod.ext ?_ ?_
    · simp only [chenMul, chordalIncrement_apply]; abel
    · have hc := hChen.snd_eq (mem_univ s) (mem_univ u) (mem_univ t); dsimp only at hc
      change 𝕐 (s, t) = 𝕐 (s, u) + 𝕐 (u, t) +
        matrixOuterProd (Fin d) (chordalIncrement Y (s, u)) (chordalIncrement Y (u, t))
      exact hc
  · refine (hasFinitePVariationOn_iff_exists_control hp0).mpr
      ⟨timeControl, D₁, isControlOn_timeControl _, by positivity, fun s t hs ht hst ↦ ?_⟩
    rw [timeControl_of_le hst, ← dist_eq_norm, dist_comm]
    have hdt : dist s t = t - s := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    calc dist (Y s) (Y t) ≤ (C₁ : ℝ) * (t - s) ^ (γ : ℝ) := by rw [← hdt]; exact hC₁.dist_le hs ht
      _ = (C₁ : ℝ) * ((t - s) ^ ((γ : ℝ) - 1 / p) * (t - s) ^ (1 / p)) := by
          rw [← Real.rpow_add' (sub_nonneg.mpr hst) (by positivity), sub_add_cancel]
      _ ≤ D₁ * (t - s) ^ (1 / p) := by
          dsimp only [D₁]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (sub_nonneg.mpr hst) (by linarith [hs.1, ht.2]) (by linarith))
            (by positivity)) C₁.coe_nonneg
  · refine (hasFiniteTwoParamPVar_and_twoParamPVar_le_of_control (C := D₂) (half_pos hp0)
      (by positivity) (isControlOn_timeControl _) fun u v hu hv huv ↦ ?_).1
    rw [timeControl_of_le huv, show 1 / (p / 2) = 2 * (1 / p) by ring]
    calc ‖𝕐 (u, v)‖ ≤ (C₂ : ℝ) * (v - u) ^ (2 * (γ : ℝ)) := hC₂ u hu v hv huv
      _ = (C₂ : ℝ) * ((v - u) ^ (2 * ((γ : ℝ) - 1 / p)) * (v - u) ^ (2 * (1 / p))) := by
          rw [← Real.rpow_add' (sub_nonneg.mpr huv) (by positivity),
            show 2 * ((γ : ℝ) - 1 / p) + 2 * (1 / p) = 2 * (γ : ℝ) by ring]
      _ ≤ D₂ * (v - u) ^ (2 * (1 / p)) := by
          dsimp only [D₂]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (sub_nonneg.mpr huv) (by linarith [hu.1, hv.2]) (by linarith))
            (by positivity)) C₂.coe_nonneg

end ModificationAndChaining

/-! ### Existence of the canonical Gaussian geometric rough path lift -/

section GaussianLiftExistence

private lemma exists_measurable_unanchored_process {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hX : IsGaussianRoughProcess d H X P)
    (limLp : ℝ → ℝ → Fin d → Fin d → Lp ℝ 2 P)
    (hstrat_conv_on : ∀ T : ℝ, 0 ≤ T → ∃ B_lim B_tail : ℝ, 0 ≤ B_lim ∧ 0 ≤ B_tail ∧
      ∀ {s t : ℝ}, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t → ∀ {i j : Fin d}, i ≠ j →
        Tendsto (fun N : ℕ ↦
          (inProcessWienerChaos_dyadicAnchoredStratMatrix
            hX.isGaussianProcess s t N i j).2.1.toLp _) atTop (𝓝 (limLp s t i j)) ∧
        ‖limLp s t i j‖ ≤ B_lim * (t - s) ^ (2 * H) ∧
        ∀ N : ℕ, dist ((inProcessWienerChaos_dyadicAnchoredStratMatrix
            hX.isGaussianProcess s t N i j).2.1.toLp _) (limLp s t i j) ≤
          B_tail * (t - s) ^ (2 * H) * ((2 : ℝ) ^ (-((4 * H - 1) / 2))) ^ N)
    {i j : Fin d} (hij : i ≠ j) :
    let hW := isGaussianProcess_coord hX.isGaussianProcess
    let ULp : ℝ → ℝ → Lp ℝ 2 P := fun s t ↦
      (((InProcessWienerChaos.mul_eval hW (s, i) (t, j)).sub
        (InProcessWienerChaos.mul_eval hW (s, i) (s, j))).2.1.toLp _) + limLp s t i j
    ∃ A_ij : ℝ≥0 → Ω → ℝ, (∀ t : ℝ≥0, Measurable (A_ij t)) ∧
      (∀ t : ℝ≥0, A_ij t =ᵐ[P] ULp 0 (t : ℝ)) ∧ (∀ ω : Ω, Continuous (A_ij · ω)) := by
  intro hW ULp
  have := hX.isProbabilityMeasure
  have hH3 := hX.one_third_lt
  have hH0 : 0 < H := by linarith
  have hH1 := hX.le_one_half
  have hULp_chasles : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ULp 0 t = ULp 0 s + ULp s t :=
    fun {s t} hs hst ↦ offDiag_unanchored_L2_chasles hX limLp hstrat_conv_on hs hst hij
  let uRaw : ℝ≥0 → Ω → ℝ := fun t ↦
    (Lp.aestronglyMeasurable (ULp 0 (t : ℝ))).mk (ULp 0 (t : ℝ))
  have hu_meas : ∀ t : ℝ≥0, Measurable (uRaw t) := fun t ↦
    (Lp.aestronglyMeasurable (ULp 0 (t : ℝ))).measurable_mk
  have hu_ae : ∀ t : ℝ≥0, uRaw t =ᵐ[P] ULp 0 (t : ℝ) := fun t ↦
    (Lp.aestronglyMeasurable (ULp 0 (t : ℝ))).ae_eq_mk.symm
  have hkolm : ∀ K : ℕ, 1 ≤ K → ∃ M_K : ℝ≥0,
      IsAEKolmogorovProcess (fun t : Icc (0 : ℝ≥0) K ↦ uRaw t) P (4 / H) 4 M_K := fun K _ ↦ by
    obtain ⟨C, hC0, hinc, _⟩ := hX.local_var_bound (K : ℝ) (by positivity)
    obtain ⟨B_lim, _, hBlim0, _, hconv⟩ := hstrat_conv_on (K : ℝ) (by positivity)
    obtain ⟨M_i, hMi0, hMi⟩ :=
      integral_coord_sq_le_of_var_le hX.isGaussianProcess hH0 hC0 (by positivity) i (hinc i)
    let B_u : ℝ := Real.sqrt (M_i * C) + B_lim * (K : ℝ) ^ H
    have hBu0 : 0 ≤ B_u := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hBlim0 (by positivity))
    have h4H : 0 ≤ 4 / H - 1 := sub_nonneg.mpr ((one_le_div hH0).mpr (by linarith))
    let M_K : ℝ := (3 * (4 / H - 1) * B_u) ^ (4 / H)
    have hMK0 : 0 ≤ M_K := Real.rpow_nonneg (mul_nonneg (mul_nonneg (by positivity) h4H) hBu0) _
    refine ⟨M_K.toNNReal, fun t ↦ uRaw t, IsKolmogorovProcess.mk_of_secondCountableTopology
      (fun t ↦ hu_meas t) (fun s t ↦ ?_) (by positivity) (by norm_num),
      fun _ ↦ EventuallyEq.rfl⟩
    have hU_sq : ∀ {a b : ℝ≥0}, a ≤ b → a ≤ (K : ℝ≥0) → b ≤ (K : ℝ≥0) →
        ∫ ω, ((ULp 0 (b : ℝ) - ULp 0 (a : ℝ) : Lp ℝ 2 P)) ω ^ 2 ∂P ≤
          (B_u * ((b : ℝ) - (a : ℝ)) ^ H) ^ 2 := fun {a b} hab haK hbK ↦ by
      have hab_r : (a : ℝ) ≤ (b : ℝ) := hab
      have hch := hULp_chasles a.coe_nonneg hab_r
      have hdiff_eq : (ULp 0 (b : ℝ) - ULp 0 (a : ℝ) : Lp ℝ 2 P) = ULp (a : ℝ) (b : ℝ) := by
        rw [hch]; abel
      rw [hdiff_eq]
      obtain ⟨_, hlim_bd, _⟩ := hconv ⟨a.coe_nonneg, haK⟩ ⟨b.coe_nonneg, hbK⟩ hab_r hij
      have hbase_mem : MemLp (fun ω ↦ X (a : ℝ) ω i * (X (b : ℝ) ω j - X (a : ℝ) ω j)) 2 P :=
        (((InProcessWienerChaos.mul_eval hW ((a : ℝ), i) ((b : ℝ), j)).sub
          (InProcessWienerChaos.mul_eval hW ((a : ℝ), i) ((a : ℝ), j))).congr_ae
          (.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring)).2.1
      have hbase_norm : ‖hbase_mem.toLp _‖ ≤ Real.sqrt (M_i * C) * ((b : ℝ) - (a : ℝ)) ^ H := by
        refine (dist_zero_right _).symm.trans_le (dist_toLp_two_le_of_integral_sq_le
          hbase_mem MemLp.zero (by positivity) ?_)
        simp only [Pi.zero_apply, sub_zero]
        let f : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2
        let g : (Fin 2 → ℝ) → ℝ := fun y ↦ (y 1 - y 0) ^ 2
        have hfac : ∀ ω : Ω, (X (a : ℝ) ω i * (X (b : ℝ) ω j - X (a : ℝ) ω j)) ^ 2 =
            f (fun r ↦ X (![(a : ℝ)] r) ω i) * g (fun r ↦ X (![(a : ℝ), (b : ℝ)] r) ω j) :=
          fun ω ↦ by simp [f, g]; ring
        simp_rw [hfac]
        rw [integral_mul_coord_poly_eq hX.isGaussianProcess hX.measurable_eval hX.integral_eval
          hX.integral_mul_offDiag hij ![(a : ℝ)] ![(a : ℝ), (b : ℝ)] (by fun_prop) (by fun_prop)]
        simp only [f, g, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc (∫ ω, (X (a : ℝ) ω i) ^ 2 ∂P) * ∫ ω, (X (b : ℝ) ω j - X (a : ℝ) ω j) ^ 2 ∂P
            ≤ M_i * (C * ((b : ℝ) - (a : ℝ)) ^ (2 * H)) :=
              mul_le_mul (hMi _ ⟨a.coe_nonneg, haK⟩)
                (hinc j _ ⟨a.coe_nonneg, haK⟩ _ ⟨b.coe_nonneg, hbK⟩ hab_r)
                (integral_nonneg fun _ ↦ sq_nonneg _) hMi0
          _ = (Real.sqrt (M_i * C) * ((b : ℝ) - (a : ℝ)) ^ H) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity),
                ← Real.rpow_natCast (((b : ℝ) - (a : ℝ)) ^ H) 2, Nat.cast_ofNat,
                ← Real.rpow_mul (sub_nonneg.mpr hab_r), show H * 2 = 2 * H by ring]; ring
      have htot_norm : ‖ULp (a : ℝ) (b : ℝ)‖ ≤ B_u * ((b : ℝ) - (a : ℝ)) ^ H := by
        have hsub_K : ((b : ℝ) - (a : ℝ)) ^ H ≤ (K : ℝ) ^ H :=
          Real.rpow_le_rpow (sub_nonneg.mpr hab_r)
            (by have : (b : ℝ) ≤ K := hbK; linarith [a.coe_nonneg]) hH0.le
        have h2H : ((b : ℝ) - (a : ℝ)) ^ (2 * H) =
            ((b : ℝ) - (a : ℝ)) ^ H * ((b : ℝ) - (a : ℝ)) ^ H := by
          rw [← Real.rpow_add' (sub_nonneg.mpr hab_r) (by positivity), ← two_mul]
        have hbase_eq : (((InProcessWienerChaos.mul_eval hW ((a : ℝ), i) ((b : ℝ), j)).sub
            (InProcessWienerChaos.mul_eval hW ((a : ℝ), i) ((a : ℝ), j))).2.1.toLp _) =
            hbase_mem.toLp _ :=
          Lp.ext ((MemLp.coeFn_toLp _).trans
            ((EventuallyEq.of_eq (funext fun ω ↦ by simp only [Pi.sub_apply]; ring)).trans
              hbase_mem.coeFn_toLp.symm))
        calc ‖ULp (a : ℝ) (b : ℝ)‖
            = ‖hbase_mem.toLp _ + limLp (a : ℝ) (b : ℝ) i j‖ := by
                dsimp only [ULp]; rw [hbase_eq]
          _ ≤ ‖hbase_mem.toLp _‖ + ‖limLp (a : ℝ) (b : ℝ) i j‖ := norm_add_le _ _
          _ ≤ Real.sqrt (M_i * C) * ((b : ℝ) - (a : ℝ)) ^ H +
                B_lim * ((b : ℝ) - (a : ℝ)) ^ (2 * H) := add_le_add hbase_norm hlim_bd
          _ ≤ (Real.sqrt (M_i * C) + B_lim * (K : ℝ) ^ H) * ((b : ℝ) - (a : ℝ)) ^ H := by
              rw [h2H]
              nlinarith [Real.rpow_nonneg (sub_nonneg.mpr hab_r) H,
                mul_le_mul_of_nonneg_left hsub_K hBlim0]
      have hsq := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr htot_norm
      rwa [Lp.norm_def, eLpNorm_two_toReal_sq (Lp.memLp _)] at hsq
    have hU_chaos : ∀ {a b : ℝ≥0}, a ≤ b →
        InWienerChaos P 2 (fun ω ↦ ((ULp 0 (b : ℝ) - ULp 0 (a : ℝ) : Lp ℝ 2 P)) ω) :=
      fun {a b} hab ↦ by
        have hab_r : (a : ℝ) ≤ (b : ℝ) := hab
        have hch := hULp_chasles a.coe_nonneg hab_r
        have hdiff_eq : (ULp 0 (b : ℝ) - ULp 0 (a : ℝ) : Lp ℝ 2 P) = ULp (a : ℝ) (b : ℝ) := by
          rw [hch]; abel
        rw [hdiff_eq]
        obtain ⟨_, _, _, _, hconv_b⟩ := hstrat_conv_on (b : ℝ) b.coe_nonneg
        obtain ⟨htend_b, _, _⟩ := hconv_b ⟨a.coe_nonneg, hab_r⟩ ⟨b.coe_nonneg, le_rfl⟩ hab_r hij
        have htend_norm : Tendsto (fun N : ℕ ↦
            eLpNorm (fun ω ↦ dyadicAnchoredStratMatrix d (X · ω) (a : ℝ) (b : ℝ) N i j -
              limLp (a : ℝ) (b : ℝ) i j ω) 2 P) atTop (𝓝 0) := by
          have h0 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal
              ‖(inProcessWienerChaos_dyadicAnchoredStratMatrix
                hX.isGaussianProcess (a : ℝ) (b : ℝ) N i j).2.1.toLp _ -
                limLp (a : ℝ) (b : ℝ) i j‖) atTop (𝓝 0) := by
            have h0' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (tendsto_iff_norm_sub_tendsto_zero.mp htend_b)
            rw [ENNReal.ofReal_zero] at h0'
            exact h0'.congr fun _ ↦ rfl
          refine h0.congr fun N ↦ ?_
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
          exact eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
            (((inProcessWienerChaos_dyadicAnchoredStratMatrix
              hX.isGaussianProcess (a : ℝ) (b : ℝ) N i j).2.1.coeFn_toLp).sub EventuallyEq.rfl))
        have hlim_chaos : InProcessWienerChaos (fun ti : ℝ × Fin d ↦ fun ω ↦ X ti.1 ω ti.2) P 2
            (fun ω ↦ (limLp (a : ℝ) (b : ℝ) i j) ω) :=
          InProcessWienerChaos.of_tendsto_eLpNorm_two
            (Eventually.of_forall fun N ↦ inProcessWienerChaos_dyadicAnchoredStratMatrix
              hX.isGaussianProcess (a : ℝ) (b : ℝ) N i j) htend_norm
        let m_ab := ((InProcessWienerChaos.mul_eval hW ((a : ℝ), i) ((b : ℝ), j)).sub
          (InProcessWienerChaos.mul_eval hW ((a : ℝ), i) ((a : ℝ), j))).2.1
        have hbase_chaos : InProcessWienerChaos (fun ti : ℝ × Fin d ↦ fun ω ↦ X ti.1 ω ti.2) P 2
            (fun ω ↦ X (a : ℝ) ω i * (X (b : ℝ) ω j - X (a : ℝ) ω j)) :=
          ((InProcessWienerChaos.mul_eval hW ((a : ℝ), i) ((b : ℝ), j)).sub
            (InProcessWienerChaos.mul_eval hW ((a : ℝ), i) ((a : ℝ), j))).congr_ae
            (.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring)
        have hsum_ae : (fun ω ↦ X (a : ℝ) ω i * (X (b : ℝ) ω j - X (a : ℝ) ω j) +
            limLp (a : ℝ) (b : ℝ) i j ω) =ᵐ[P] fun ω ↦ ULp (a : ℝ) (b : ℝ) ω := by
          filter_upwards [Lp.coeFn_add (m_ab.toLp _) (limLp (a : ℝ) (b : ℝ) i j),
            m_ab.coeFn_toLp] with ω hadd hbase
          rw [hadd, Pi.add_apply, hbase]; simp only [Pi.sub_apply]; ring
        exact (hbase_chaos.add hlim_chaos).congr_ae hsum_ae |>.inWienerChaos
    have hae_sub_ord : ∀ {x y : ℝ≥0}, x ≤ y → (fun ω ↦ uRaw y ω - uRaw x ω) =ᵐ[P]
        fun ω ↦ ((ULp 0 (y : ℝ) - ULp 0 (x : ℝ) : Lp ℝ 2 P)) ω := fun {x y} _ ↦ by
      filter_upwards [hu_ae y, hu_ae x, Lp.coeFn_sub (ULp 0 (y : ℝ))
        (ULp 0 (x : ℝ))] with ω hy hx hsub
      rw [hy, hx, hsub, Pi.sub_apply]
    have hpair_bd : ∀ (a b : Icc (0 : ℝ≥0) K),
        ∫ ω, |uRaw a.val ω - uRaw b.val ω| ^ (4 / H) ∂P ≤ M_K * dist a b ^ (4 : ℝ) := fun a b ↦ by
      have hstep_ord : ∀ (x y : Icc (0 : ℝ≥0) K), x.val ≤ y.val →
          ∫ ω, |uRaw y.val ω - uRaw x.val ω| ^ (4 / H) ∂P ≤ M_K * dist x y ^ (4 : ℝ) :=
        fun x y hxy ↦ by
          have hxy_r : (x.val : ℝ) ≤ (y.val : ℝ) := NNReal.coe_le_coe.mpr hxy
          have hsq_eq : ∫ ω, (uRaw y.val ω - uRaw x.val ω) ^ 2 ∂P ≤
              (B_u * ((y.val : ℝ) - (x.val : ℝ)) ^ H) ^ 2 := by
            rw [integral_congr_ae ((hae_sub_ord hxy).mono fun ω hω ↦ congrArg (· ^ 2) hω)]
            exact hU_sq hxy x.property.2 y.property.2
          have hhyp := integral_abs_rpow_le_of_chaos_sq (q := 4 / H)
            ((hU_chaos hxy).congr_ae (hae_sub_ord hxy).symm)
            ((le_div_iff₀ hH0).mpr (by linarith)) (mul_nonneg hBu0 (by positivity)) hsq_eq
          have hdist_eq : dist x y = (y.val : ℝ) - (x.val : ℝ) := by
            rw [Subtype.dist_eq, NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy_r)]
          exact hhyp.trans_eq (by
            have h3 : (((2 : ℕ) : ℝ) + 1) * (4 / H - 1) ^ ((2 : ℕ) / 2 : ℝ) =
                3 * (4 / H - 1) := by norm_num
            rw [h3, show 3 * (4 / H - 1) * (B_u * ((y.val : ℝ) - (x.val : ℝ)) ^ H) =
              (3 * (4 / H - 1) * B_u) * ((y.val : ℝ) - (x.val : ℝ)) ^ H by ring,
              Real.mul_rpow (mul_nonneg (mul_nonneg (by norm_num) h4H) hBu0)
                (Real.rpow_nonneg (sub_nonneg.mpr hxy_r) H),
              ← Real.rpow_mul (sub_nonneg.mpr hxy_r), show H * (4 / H) = 4 by field_simp [hH0.ne'],
              hdist_eq])
      rcases le_total a.val b.val with hab | hba
      · rw [integral_congr_ae (.of_forall fun ω ↦ by rw [abs_sub_comm])]
        exact hstep_ord a b hab
      · rw [dist_comm]; exact hstep_ord b a hba
    have hint_K : ∀ (a b : Icc (0 : ℝ≥0) K),
        Integrable (fun ω ↦ |uRaw a.val ω - uRaw b.val ω| ^ (4 / H)) P := fun a b ↦ by
      rcases le_total a.val b.val with hab | hba
      · exact (((hU_chaos hab).congr_ae (hae_sub_ord hab).symm).integrable_abs_rpow
          (by positivity : (0 : ℝ) ≤ 4 / H)).congr
          (.of_forall fun ω ↦ by dsimp only; rw [abs_sub_comm])
      · exact ((hU_chaos hba).congr_ae (hae_sub_ord hba).symm).integrable_abs_rpow
          (by positivity : (0 : ℝ) ≤ 4 / H)
    calc ∫⁻ ω, edist (uRaw s.val ω) (uRaw t.val ω) ^ (4 / H) ∂P
        = ∫⁻ ω, ENNReal.ofReal (|uRaw s.val ω - uRaw t.val ω| ^ (4 / H)) ∂P :=
          lintegral_congr fun ω ↦ by
            rw [edist_dist, Real.dist_eq,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
      _ = ENNReal.ofReal (∫ ω, |uRaw s.val ω - uRaw t.val ω| ^ (4 / H) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal (hint_K s t)
            (.of_forall fun _ ↦ by positivity)).symm
      _ ≤ ENNReal.ofReal (M_K * dist s t ^ (4 : ℝ)) := ENNReal.ofReal_le_ofReal (hpair_bd s t)
      _ = (M_K.toNNReal : ℝ≥0∞) * edist s t ^ (4 : ℝ) := by
          rw [ENNReal.ofReal_mul hMK0,
            ← ENNReal.ofReal_rpow_of_nonneg (dist_nonneg (x := s) (y := t)) (by positivity),
            ← edist_dist]; rfl
  obtain ⟨Y_ij, hY_mod, hY_cont, hY_hold, _, _⟩ :=
    exists_locallyHolder_modification_nnreal (by norm_num : (1 : ℝ) < 4) hkolm
  let γ₀ : ℝ≥0 := ⟨H / 4, by positivity⟩
  have hγ₀_val : (γ₀ : ℝ) = H / 4 := rfl
  have hγ₀_pos : 0 < (γ₀ : ℝ) := by rw [hγ₀_val]; positivity
  have hγ₀_lt : (γ₀ : ℝ) < (4 - 1) / (4 / H) := by
    rw [hγ₀_val, show ((4 - 1) / (4 / H) : ℝ) = 3 * H / 4 by field_simp [hH0.ne']; norm_num]
    linarith
  obtain ⟨A_ij, hA_meas, hA_mod, hA_cont⟩ := exists_measurable_continuous_modification_nnreal
    hγ₀_pos hu_meas hY_mod hY_cont fun ω T ↦ hY_hold ω γ₀ hγ₀_pos hγ₀_lt T
  exact ⟨A_ij, hA_meas, fun t ↦ (hA_mod t).symm.trans (hu_ae t), hA_cont⟩

private lemma gaussianLift_holder_on_Icc {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {X : ℝ → Ω → Fin d → ℝ} {𝕏 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hX : IsGaussianRoughProcess d H X P) (limLp : ℝ → ℝ → Fin d → Fin d → Lp ℝ 2 P)
    (hstrat_conv_on : ∀ T : ℝ, 0 ≤ T → ∃ B_lim B_tail : ℝ, 0 ≤ B_lim ∧ 0 ≤ B_tail ∧
      ∀ {s t : ℝ}, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t → ∀ {i j : Fin d}, i ≠ j →
        Tendsto (fun N : ℕ ↦
          (inProcessWienerChaos_dyadicAnchoredStratMatrix
            hX.isGaussianProcess s t N i j).2.1.toLp _) atTop (𝓝 (limLp s t i j)) ∧
        ‖limLp s t i j‖ ≤ B_lim * (t - s) ^ (2 * H) ∧
        ∀ N : ℕ, dist ((inProcessWienerChaos_dyadicAnchoredStratMatrix
            hX.isGaussianProcess s t N i j).2.1.toLp _) (limLp s t i j) ≤
          B_tail * (t - s) ^ (2 * H) * ((2 : ℝ) ^ (-((4 * H - 1) / 2))) ^ N)
    (h𝕏_meas : ∀ st : ℝ × ℝ, Measurable (𝕏 st))
    (h𝕏_chen : ∀ ω : Ω, IsChenMultiplicativeOn (matrixOuterProd (Fin d))
      (fun st ↦ (chordalIncrement (X · ω) st, 𝕏 st ω)) univ)
    (h𝕏_diag : ∀ (ω : Ω) (s t : ℝ) (i : Fin d),
      𝕏 (s, t) ω i i = (1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2)
    (h𝕏_cont : ∀ ω : Ω, Continuous fun st : ℝ × ℝ ↦ 𝕏 st ω)
    (h𝕏_ae_lim : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ {i j : Fin d}, i ≠ j →
      (fun ω ↦ 𝕏 (s, t) ω i j) =ᵐ[P] limLp s t i j)
    (h𝕏_chaos : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ i j : Fin d,
      InWienerChaos P 2 (fun ω ↦ 𝕏 (s, t) ω i j))
    (T : ℝ) (hT : 0 ≤ T) (α : ℝ≥0) (hα0 : 0 < (α : ℝ)) (hαH : (α : ℝ) < H) :
    ∀ᵐ ω ∂P, (∃ C₁ : ℝ≥0, HolderOnWith C₁ α (X · ω) (Icc 0 T)) ∧
      (∃ C₂ : ℝ≥0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
        ‖𝕏 (s, t) ω‖ ≤ (C₂ : ℝ) * (t - s) ^ (2 * (α : ℝ))) := by
  have := hX.isProbabilityMeasure
  have hH3 := hX.one_third_lt
  have hH0 : 0 < H := by linarith
  have hW := isGaussianProcess_coord hX.isGaussianProcess
  rcases hT.eq_or_lt with rfl | hT_pos
  · refine Eventually.of_forall fun ω ↦ ⟨⟨0, HolderOnWith.of_dist_le fun s hs t ht ↦ ?_⟩,
      ⟨0, fun s hs t ht _ ↦ ?_⟩⟩
    · simp [le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1]
    · have hd0 : 𝕏 (0, 0) ω = 0 := congrArg Prod.snd ((h𝕏_chen ω).diag_eq_zero (mem_univ 0))
      simp [le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1, hd0]
  · obtain ⟨C, hC0, hinc, _⟩ := hX.local_var_bound T hT_pos
    obtain ⟨B_lim, _, _, _, hconv⟩ := hstrat_conv_on T hT_pos.le
    have h𝕏_sq_bd : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ {s t : ℝ}, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t →
        ∀ i j : Fin d, ∫ ω, (𝕏 (s, t) ω i j) ^ 2 ∂P ≤ M₂ * (t - s) ^ (4 * H) := by
      refine ⟨max (64 * C ^ 2) (2 * C ^ 2 + 2 * B_lim ^ 2), by positivity,
        fun {s t} hs ht hst i j ↦ ?_⟩
      by_cases hij : i = j
      · subst hij; simp_rw [h𝕏_diag]
        have hsub_ch := ((InProcessWienerChaos.eval hW (t, i)).sub
          (InProcessWienerChaos.eval hW (s, i))).inWienerChaos
        have hsq4 : ∫ ω, (X t ω i - X s ω i) ^ 2 ∂P ≤ (Real.sqrt C * (t - s) ^ H) ^ 2 :=
          (hinc i s hs t ht hst).trans_eq (by
            rw [mul_pow, Real.sq_sqrt hC0, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (sub_nonneg.mpr hst), Nat.cast_ofNat, mul_comm H 2])
        have h4 := integral_abs_rpow_le_of_chaos_sq hsub_ch (by norm_num : (2 : ℝ) ≤ 4)
          (by positivity) hsq4
        have h4' : ∫ ω, (X t ω i - X s ω i) ^ 4 ∂P ≤ 256 * C ^ 2 * (t - s) ^ (4 * H) := by
          have heq4 : (fun ω ↦ (X t ω i - X s ω i) ^ 4) =
              fun ω ↦ |X t ω i - X s ω i| ^ (4 : ℝ) := funext fun ω ↦ by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              ← Even.pow_abs (by decide : Even 4)]
          have h3le : (((1 : ℕ) : ℝ) + 1) * (4 - 1) ^ ((1 : ℕ) / 2 : ℝ) ≤ 4 := by
            norm_num only; rw [← Real.sqrt_eq_rpow]
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          rw [heq4]
          calc ∫ ω, |X t ω i - X s ω i| ^ (4 : ℝ) ∂P
              ≤ (4 * (Real.sqrt C * (t - s) ^ H)) ^ (4 : ℝ) :=
                h4.trans (Real.rpow_le_rpow (by positivity)
                  (mul_le_mul_of_nonneg_right h3le (by positivity)) (by norm_num))
            _ = 256 * C ^ 2 * (t - s) ^ (4 * H) := by
                have h4e (x : ℝ) : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by
                  rw [← Real.rpow_natCast x 4, Nat.cast_ofNat]
                rw [h4e (4 * _), mul_pow, mul_pow,
                  show (Real.sqrt C) ^ 4 = ((Real.sqrt C) ^ 2) ^ 2 by ring,
                  Real.sq_sqrt hC0, ← Real.rpow_natCast ((t - s) ^ H) 4, Nat.cast_ofNat,
                  ← Real.rpow_mul (sub_nonneg.mpr hst), show H * 4 = 4 * H by ring]
                norm_num; ring
        calc ∫ ω, ((1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2) ^ 2 ∂P
            = (1 / 4 : ℝ) * ∫ ω, (X t ω i - X s ω i) ^ 4 ∂P := by
              rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun ω ↦ by ring)
          _ ≤ (64 * C ^ 2) * (t - s) ^ (4 * H) := by linarith
          _ ≤ max (64 * C ^ 2) (2 * C ^ 2 + 2 * B_lim ^ 2) * (t - s) ^ (4 * H) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · obtain ⟨_, hlim_bd, _⟩ := hconv hs ht hst hij
        have hlim_sq : ∫ ω, (𝕏 (s, t) ω i j) ^ 2 ∂P ≤ B_lim ^ 2 * (t - s) ^ (4 * H) := by
          have hsq := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hlim_bd
          rw [Lp.norm_def, eLpNorm_two_toReal_sq (Lp.memLp _)] at hsq
          rw [integral_congr_ae ((h𝕏_ae_lim hs.1 hst hij).mono fun _ hω ↦ congrArg (· ^ 2) hω)]
          exact hsq.trans_eq (by
            rw [mul_pow, ← Real.rpow_natCast ((t - s) ^ (2 * H)) 2, Nat.cast_ofNat,
              ← Real.rpow_mul (sub_nonneg.mpr hst), show 2 * H * 2 = 4 * H by ring])
        exact hlim_sq.trans (mul_le_mul_of_nonneg_right
          (le_max_of_le_right (by linarith [sq_nonneg C, sq_nonneg B_lim])) (by positivity))
    obtain ⟨M₂, hM₂0, hM₂⟩ := h𝕏_sq_bd
    let q : ℕ := max 2 ⌈2 / (H - (α : ℝ))⌉₊
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_max_left 2 _
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hq_gap : 2 ≤ (q : ℝ) * (H - (α : ℝ)) :=
      (div_le_iff₀ (sub_pos.mpr hαH)).mp
        ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _))
    let r₁ : ℝ := (1 / 2 : ℝ) ^ ((q : ℝ) * (H - (α : ℝ)) - 1)
    let r₂ : ℝ := (1 / 2 : ℝ) ^ (2 * (q : ℝ) * (H - (α : ℝ)) - 1)
    have hr₁_lt : r₁ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
    have hr₂_lt : r₂ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
    let D_X : ℕ → ℕ → Fin d → Ω → ℝ := fun m k i ω ↦
      (|X (dyadicPt 0 T m (k + 1)) ω i - X (dyadicPt 0 T m k) ω i| /
        (T / (2 : ℝ) ^ m) ^ (α : ℝ)) ^ (q : ℝ)
    let D_𝕏 : ℕ → ℕ → Fin d → Fin d → Ω → ℝ := fun m k i j ω ↦
      (|𝕏 (dyadicPt 0 T m k, dyadicPt 0 T m (k + 1)) ω i j| /
        (T / (2 : ℝ) ^ m) ^ (2 * (α : ℝ))) ^ (q : ℝ)
    have hstep_nn : ∀ m : ℕ, 0 ≤ T / (2 : ℝ) ^ m := fun m ↦ div_nonneg hT_pos.le (by positivity)
    have hstep_pos : ∀ m : ℕ, 0 < T / (2 : ℝ) ^ m := fun m ↦ div_pos hT_pos (by positivity)
    have hD_X_int : ∀ m k i, Integrable (D_X m k i) P := fun m k i ↦ by
      have hch := ((InProcessWienerChaos.eval hW (dyadicPt 0 T m (k + 1), i)).sub
        (InProcessWienerChaos.eval hW (dyadicPt 0 T m k, i))).inWienerChaos
      refine ((hch.integrable_abs_rpow hq_pos.le).div_const
        (((T / (2 : ℝ) ^ m) ^ (α : ℝ)) ^ (q : ℝ))).congr (.of_forall fun ω ↦ ?_)
      dsimp only [D_X, Pi.sub_apply]
      exact (Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg (hstep_nn m) _) (q : ℝ)).symm
    have hD_𝕏_int : ∀ m k i j, k < 2 ^ m → Integrable (D_𝕏 m k i j) P := fun m k i j hk ↦ by
      have hch := h𝕏_chaos (dyadicPt_mem_Icc hT_pos.le m (Nat.le_of_lt hk)).1
        (monotone_dyadicPt hT_pos.le m (Nat.le_succ k)) i j
      refine ((hch.integrable_abs_rpow hq_pos.le).div_const
        (((T / (2 : ℝ) ^ m) ^ (2 * (α : ℝ))) ^ (q : ℝ))).congr (.of_forall fun ω ↦ ?_)
      dsimp only [D_𝕏]; rw [Nat.succ_eq_add_one]
      exact (Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg (hstep_nn m) _) (q : ℝ)).symm
    let C_X_q : ℝ := (3 * ((q : ℝ) - 1) * Real.sqrt C * T ^ (H - (α : ℝ))) ^ (q : ℝ)
    let C_𝕏_q : ℝ := (3 * ((q : ℝ) - 1) * Real.sqrt M₂ * T ^ (2 * (H - (α : ℝ)))) ^ (q : ℝ)
    have hq1_nn : 0 ≤ (q : ℝ) - 1 := by linarith
    have hCX_nn : 0 ≤ C_X_q := Real.rpow_nonneg (by positivity) _
    have hC𝕏_nn : 0 ≤ C_𝕏_q := Real.rpow_nonneg (by positivity) _
    have hD_X_bd : ∀ m k i, k < 2 ^ m → ∫ ω, D_X m k i ω ∂P ≤
        C_X_q * ((1 / 2 : ℝ) ^ ((q : ℝ) * (H - (α : ℝ)))) ^ m := fun m k i hk ↦ by
      have hstep : dyadicPt 0 T m (k + 1) - dyadicPt 0 T m k = T / (2 : ℝ) ^ m := by
        rw [dyadicPt_succ_sub, sub_zero]
      have hch := ((InProcessWienerChaos.eval hW (dyadicPt 0 T m (k + 1), i)).sub
        (InProcessWienerChaos.eval hW (dyadicPt 0 T m k, i))).inWienerChaos
      have hsq_le : ∫ ω, (X (dyadicPt 0 T m (k + 1)) ω i - X (dyadicPt 0 T m k) ω i) ^ 2 ∂P ≤
          (Real.sqrt C * (T / (2 : ℝ) ^ m) ^ H) ^ 2 := by
        rw [← hstep]
        exact (hinc i _ (dyadicPt_mem_Icc hT_pos.le m hk.le)
          _ (dyadicPt_mem_Icc hT_pos.le m (Nat.succ_le_of_lt hk))
          (monotone_dyadicPt hT_pos.le m (Nat.le_succ k))).trans_eq (by
            rw [mul_pow, Real.sq_sqrt hC0, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (sub_nonneg.mpr (monotone_dyadicPt hT_pos.le m (Nat.le_succ k))),
              Nat.cast_ofNat, mul_comm H 2])
      have h3 : (((1 : ℕ) : ℝ) + 1) * ((q : ℝ) - 1) ^ ((1 : ℕ) / 2 : ℝ) ≤ 3 * ((q : ℝ) - 1) := by
        have h1le : 1 ≤ (q : ℝ) - 1 := by linarith
        calc (((1 : ℕ) : ℝ) + 1) * ((q : ℝ) - 1) ^ ((1 : ℕ) / 2 : ℝ)
            ≤ 3 * ((q : ℝ) - 1) ^ (1 : ℝ) :=
              mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le h1le (by norm_num))
                (by positivity) (by norm_num)
          _ = 3 * ((q : ℝ) - 1) := by rw [Real.rpow_one]
      have hbase_nn : 0 ≤ Real.sqrt C * (T / (2 : ℝ) ^ m) ^ H :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (hstep_nn m) _)
      have hnum : ∫ ω, |X (dyadicPt 0 T m (k + 1)) ω i - X (dyadicPt 0 T m k) ω i| ^ (q : ℝ) ∂P ≤
          (3 * ((q : ℝ) - 1) * Real.sqrt C * (T / (2 : ℝ) ^ m) ^ H) ^ (q : ℝ) :=
        (integral_abs_rpow_le_of_chaos_sq hch hq_ge2 hbase_nn hsq_le).trans
          (Real.rpow_le_rpow (mul_nonneg (by positivity) hbase_nn)
            ((mul_le_mul_of_nonneg_right h3 hbase_nn).trans_eq (by ring)) hq_pos.le)
      dsimp only [D_X]
      simp_rw [Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg (hstep_nn m) _), integral_div]
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (hstep_pos m) _) _)]
      refine hnum.trans_eq ?_
      dsimp only [C_X_q]
      have hhalf_eq : ((1 / 2 : ℝ) ^ ((q : ℝ) * (H - (α : ℝ)))) ^ m =
          (((1 / 2 : ℝ) ^ m) ^ (H - (α : ℝ))) ^ (q : ℝ) := by
        rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast _ m, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hhalf_eq, ← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      have hpow : (T / (2 : ℝ) ^ m) ^ H =
          T ^ (H - (α : ℝ)) * ((1 / 2 : ℝ) ^ m) ^ (H - (α : ℝ)) * (T / (2 : ℝ) ^ m) ^ (α : ℝ) := by
        rw [← Real.mul_rpow hT_pos.le (by positivity),
          show T * (1 / 2 : ℝ) ^ m = T / (2 : ℝ) ^ m by simp [div_eq_mul_inv],
          ← Real.rpow_add (hstep_pos m), sub_add_cancel]
      rw [hpow]; ring
    have hD_𝕏_bd : ∀ m k i j, k < 2 ^ m → ∫ ω, D_𝕏 m k i j ω ∂P ≤
        C_𝕏_q * ((1 / 2 : ℝ) ^ (2 * (q : ℝ) * (H - (α : ℝ)))) ^ m := fun m k i j hk ↦ by
      have hstep : dyadicPt 0 T m (k + 1) - dyadicPt 0 T m k = T / (2 : ℝ) ^ m := by
        rw [dyadicPt_succ_sub, sub_zero]
      have hch := h𝕏_chaos (dyadicPt_mem_Icc hT_pos.le m hk.le).1
        (monotone_dyadicPt hT_pos.le m (Nat.le_succ k)) i j
      have hsq_le : ∫ ω, (𝕏 (dyadicPt 0 T m k, dyadicPt 0 T m (k + 1)) ω i j) ^ 2 ∂P ≤
          (Real.sqrt M₂ * (T / (2 : ℝ) ^ m) ^ (2 * H)) ^ 2 := by
        rw [← hstep]
        exact (hM₂ (dyadicPt_mem_Icc hT_pos.le m hk.le)
          (dyadicPt_mem_Icc hT_pos.le m (Nat.succ_le_of_lt hk))
          (monotone_dyadicPt hT_pos.le m (Nat.le_succ k)) i j).trans_eq (by
            rw [mul_pow, Real.sq_sqrt hM₂0, ← Real.rpow_natCast (_ ^ (2 * H)) 2, Nat.cast_ofNat,
              ← Real.rpow_mul (sub_nonneg.mpr (monotone_dyadicPt hT_pos.le m (Nat.le_succ k))),
              show 2 * H * 2 = 4 * H by ring])
      have hbase_nn : 0 ≤ Real.sqrt M₂ * (T / (2 : ℝ) ^ m) ^ (2 * H) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (hstep_nn m) _)
      have hnum : ∫ ω, |𝕏 (dyadicPt 0 T m k, dyadicPt 0 T m (k + 1)) ω i j| ^ (q : ℝ) ∂P ≤
          (3 * ((q : ℝ) - 1) * Real.sqrt M₂ * (T / (2 : ℝ) ^ m) ^ (2 * H)) ^ (q : ℝ) :=
        (integral_abs_rpow_le_of_chaos_sq hch hq_ge2 hbase_nn hsq_le).trans_eq (by
          have h3 : (((2 : ℕ) : ℝ) + 1) * ((q : ℝ) - 1) ^ ((2 : ℕ) / 2 : ℝ) =
              3 * ((q : ℝ) - 1) := by norm_num
          rw [h3]; congr 1; ring)
      dsimp only [D_𝕏]
      simp_rw [Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg (hstep_nn m) _), integral_div]
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (hstep_pos m) _) _)]
      refine hnum.trans_eq ?_
      dsimp only [C_𝕏_q]
      have hhalf_eq : ((1 / 2 : ℝ) ^ (2 * (q : ℝ) * (H - (α : ℝ)))) ^ m =
          (((1 / 2 : ℝ) ^ m) ^ (2 * (H - (α : ℝ)))) ^ (q : ℝ) := by
        rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast _ m, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hhalf_eq, ← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      have hpow : (T / (2 : ℝ) ^ m) ^ (2 * H) = T ^ (2 * (H - (α : ℝ))) *
          ((1 / 2 : ℝ) ^ m) ^ (2 * (H - (α : ℝ))) * (T / (2 : ℝ) ^ m) ^ (2 * (α : ℝ)) := by
        rw [← Real.mul_rpow hT_pos.le (by positivity),
          show T * (1 / 2 : ℝ) ^ m = T / (2 : ℝ) ^ m by simp [div_eq_mul_inv],
          ← Real.rpow_add (hstep_pos m), show 2 * (H - (α : ℝ)) + 2 * (α : ℝ) = 2 * H by ring]
      rw [hpow]; ring
    let Φ : ℕ → Ω → ℝ≥0∞ := fun m ω ↦
      ENNReal.ofReal (∑ k ∈ Finset.range (2 ^ m),
        ((∑ i : Fin d, D_X m k i ω) + ∑ i : Fin d, ∑ j : Fin d, D_𝕏 m k i j ω))
    have hΦ_meas : ∀ m : ℕ, Measurable (Φ m) := fun m ↦ ENNReal.measurable_ofReal.comp <|
      Finset.measurable_sum _ fun k _ ↦ (Finset.measurable_sum _ fun i _ ↦
        ((((measurable_pi_apply i).comp (hX.measurable_eval _)).sub
          ((measurable_pi_apply i).comp (hX.measurable_eval _))).norm.div_const _).pow_const
            _).add (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (h𝕏_meas _))).norm.div_const _).pow_const _)
    have hΦ_lint : ∀ m : ℕ, ∫⁻ ω, Φ m ω ∂P ≤
        ENNReal.ofReal ((d : ℝ) * C_X_q * r₁ ^ m + (d : ℝ) ^ 2 * C_𝕏_q * r₂ ^ m) := fun m ↦ by
      have hint_k : ∀ k ∈ Finset.range (2 ^ m), Integrable (fun ω ↦
          (∑ i : Fin d, D_X m k i ω) + ∑ i : Fin d, ∑ j : Fin d, D_𝕏 m k i j ω) P :=
        fun k hk ↦ (integrable_finsetSum _ fun i _ ↦ hD_X_int m k i).add
          (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
            hD_𝕏_int m k i j (Finset.mem_range.mp hk))
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ hint_k) (.of_forall fun ω ↦
        Finset.sum_nonneg fun _ _ ↦ by positivity), integral_finsetSum _ hint_k]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∑ k ∈ Finset.range (2 ^ m), ∫ ω,
            ((∑ i : Fin d, D_X m k i ω) + ∑ i : Fin d, ∑ j : Fin d, D_𝕏 m k i j ω) ∂P
          ≤ ∑ _k ∈ Finset.range (2 ^ m),
              ((d : ℝ) * (C_X_q * ((1 / 2 : ℝ) ^ ((q : ℝ) * (H - (α : ℝ)))) ^ m) +
                (d : ℝ) ^ 2 * (C_𝕏_q * ((1 / 2 : ℝ) ^ (2 * (q : ℝ) * (H - (α : ℝ)))) ^ m)) :=
            Finset.sum_le_sum fun k hk ↦ by
              have hk' := Finset.mem_range.mp hk
              rw [integral_add (integrable_finsetSum _ fun i _ ↦ hD_X_int m k i)
                (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
                  hD_𝕏_int m k i j hk'), integral_finsetSum _ fun i _ ↦ hD_X_int m k i,
                integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
                  hD_𝕏_int m k i j hk']
              refine add_le_add ((Finset.sum_le_sum fun i _ ↦ hD_X_bd m k i hk').trans_eq
                (by simp)) ?_
              calc ∑ i : Fin d, ∫ ω, ∑ j : Fin d, D_𝕏 m k i j ω ∂P
                  = ∑ i : Fin d, ∑ j : Fin d, ∫ ω, D_𝕏 m k i j ω ∂P :=
                    Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦
                      hD_𝕏_int m k i j hk'
                _ ≤ ∑ _i : Fin d, ∑ _j : Fin d,
                      C_𝕏_q * ((1 / 2 : ℝ) ^ (2 * (q : ℝ) * (H - (α : ℝ)))) ^ m :=
                    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hD_𝕏_bd m k i j hk'
                _ = _ := by simp [Finset.sum_const]; ring
        _ = (d : ℝ) * C_X_q * r₁ ^ m + (d : ℝ) ^ 2 * C_𝕏_q * r₂ ^ m := by
            have h2m (e : ℝ) : (2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ (e + 1)) ^ m = ((1 / 2 : ℝ) ^ e) ^ m :=
              by rw [← mul_pow, Real.rpow_add (by norm_num), Real.rpow_one]; congr 1; ring
            have h1 := h2m ((q : ℝ) * (H - (α : ℝ)) - 1); rw [sub_add_cancel] at h1
            have h2 := h2m (2 * (q : ℝ) * (H - (α : ℝ)) - 1); rw [sub_add_cancel] at h2
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
              Nat.cast_ofNat]
            have ha : (2 : ℝ) ^ m * ((d : ℝ) * (C_X_q * ((1 / 2 : ℝ) ^ ((q : ℝ) *
                (H - (α : ℝ)))) ^ m)) = (d : ℝ) * C_X_q * r₁ ^ m := by
              rw [mul_left_comm ((2 : ℝ) ^ m), mul_left_comm ((2 : ℝ) ^ m), h1]; dsimp [r₁]; ring
            have hb : (2 : ℝ) ^ m * ((d : ℝ) ^ 2 * (C_𝕏_q * ((1 / 2 : ℝ) ^ (2 * (q : ℝ) *
                (H - (α : ℝ)))) ^ m)) = (d : ℝ) ^ 2 * C_𝕏_q * r₂ ^ m := by
              rw [mul_left_comm ((2 : ℝ) ^ m), mul_left_comm ((2 : ℝ) ^ m), h2]; dsimp [r₂]; ring
            rw [mul_add, ha, hb]
    have hsum_top : ∫⁻ ω, ∑' m : ℕ, Φ m ω ∂P < ⊤ := by
      rw [lintegral_tsum fun m ↦ (hΦ_meas m).aemeasurable]
      have hsum_r : Summable fun m : ℕ ↦
          (d : ℝ) * C_X_q * r₁ ^ m + (d : ℝ) ^ 2 * C_𝕏_q * r₂ ^ m :=
        ((summable_geometric_of_lt_one (by positivity) hr₁_lt).mul_left _).add
          ((summable_geometric_of_lt_one (by positivity) hr₂_lt).mul_left _)
      refine (tsum_le_tsum hΦ_lint).trans_lt ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum_r]
      exact ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top (Measurable.tsum hΦ_meas) hsum_top.ne] with ω hω_fin
    let R_ω : ℝ := (∑' m : ℕ, Φ m ω).toReal
    have hR_nn : 0 ≤ R_ω := ENNReal.toReal_nonneg
    let K_ω : ℝ := max (R_ω ^ (1 / (q : ℝ))) ((d : ℝ) * R_ω ^ (1 / (q : ℝ)))
    have hKω_nn : 0 ≤ K_ω := le_max_of_le_left (Real.rpow_nonneg hR_nn _)
    have hr_of_le : ∀ {x : ℝ}, 0 ≤ x → ENNReal.ofReal x ≤ ∑' n : ℕ, Φ n ω → x ≤ R_ω :=
      fun hx hle ↦ (ENNReal.toReal_ofReal hx).symm.trans_le (ENNReal.toReal_mono hω_fin.ne hle)
    have hq_pow : ∀ {x : ℝ}, 0 ≤ x → x ≤ R_ω → x ^ (1 / (q : ℝ)) ≤ R_ω ^ (1 / (q : ℝ)) :=
      fun hx hle ↦ Real.rpow_le_rpow hx hle (by positivity)
    have hΦ_term : ∀ m k : ℕ, k < 2 ^ m →
        (∑ i' : Fin d, D_X m k i' ω) + ∑ i' : Fin d, ∑ j' : Fin d, D_𝕏 m k i' j' ω ≤ R_ω :=
      fun m k hk ↦ hr_of_le (by positivity) <| (ENNReal.ofReal_le_ofReal (Finset.single_le_sum
        (f := fun k' ↦ (∑ i' : Fin d, D_X m k' i' ω) +
          ∑ i' : Fin d, ∑ j' : Fin d, D_𝕏 m k' i' j' ω)
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hk))).trans (le_tsum (Φ · ω) m)
    have hdx : ∀ m k : ℕ, k < 2 ^ m →
        ‖X (dyadicPt 0 T m (k + 1)) ω - X (dyadicPt 0 T m k) ω‖ ≤
          K_ω * (T / (2 : ℝ) ^ m) ^ (α : ℝ) := fun m k hk ↦ by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      have hpow_le := hq_pow (by positivity) <| (Finset.single_le_sum (f := fun i' ↦ D_X m k i' ω)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans
        ((le_add_of_nonneg_right (by positivity)).trans (hΦ_term m k hk))
      dsimp only [D_X] at hpow_le
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hpow_le
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact ((div_le_iff₀ (by positivity)).mp hpow_le).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hd𝕏 : ∀ m k : ℕ, k < 2 ^ m →
        ‖𝕏 (dyadicPt 0 T m k, dyadicPt 0 T m (k + 1)) ω‖ ≤
          K_ω * (T / (2 : ℝ) ^ m) ^ (2 * (α : ℝ)) := fun m k hk ↦ by
      have hent_le : ∀ i j : Fin d, |𝕏 (dyadicPt 0 T m k, dyadicPt 0 T m (k + 1)) ω i j| ≤
          R_ω ^ (1 / (q : ℝ)) * (T / (2 : ℝ) ^ m) ^ (2 * (α : ℝ)) := fun i j ↦ by
        have hpow_le := hq_pow (by positivity) <|
          (Finset.single_le_sum (f := fun j' ↦ D_𝕏 m k i j' ω)
            (fun _ _ ↦ by positivity) (Finset.mem_univ j)).trans
            ((Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin d, D_𝕏 m k i' j' ω)
              (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans
              ((le_add_of_nonneg_left (by positivity)).trans (hΦ_term m k hk)))
        dsimp only [D_𝕏] at hpow_le
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne',
          Real.rpow_one] at hpow_le
        exact (div_le_iff₀ (by positivity)).mp hpow_le
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      have hsum0 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d,
          ‖𝕏 (dyadicPt 0 T m k, dyadicPt 0 T m (k + 1)) ω i j‖ ^ (2 : ℝ) := by positivity
      rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum0,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
      calc ∑ i : Fin d, ∑ j : Fin d,
            ‖𝕏 (dyadicPt 0 T m k, dyadicPt 0 T m (k + 1)) ω i j‖ ^ (2 : ℝ)
          ≤ ∑ _i : Fin d, ∑ _j : Fin d,
              (R_ω ^ (1 / (q : ℝ)) * (T / (2 : ℝ) ^ m) ^ (2 * (α : ℝ))) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [Real.rpow_two, Real.norm_eq_abs]
              exact sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr (hent_le i j)
        _ = ((d : ℝ) * R_ω ^ (1 / (q : ℝ)) * (T / (2 : ℝ) ^ m) ^ (2 * (α : ℝ))) ^ 2 := by
            simp [Finset.sum_const]; ring
        _ ≤ (K_ω * (T / (2 : ℝ) ^ m) ^ (2 * (α : ℝ))) ^ 2 :=
            sq_le_sq₀ (by positivity) (by positivity) |>.mpr
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    exact dyadic_chaining_rough_holder (Y := (X · ω)) (𝕐 := (𝕏 · ω)) (K := K_ω)
      hT_pos hα0 hKω_nn (hX.continuous_paths ω) (h𝕏_cont ω) (h𝕏_chen ω) hdx hd𝕏

/-- **Coutin–Qian / Friz–Victoir existence of the Gaussian geometric rough path lift**: every
centered $d$-dimensional Gaussian process $X$ on $\mathbb{R}$ in the rough Hurst regime
$1 / 3 < H \le 1 / 2$ with orthogonal coordinates, local $2H$-Hölder increment variances, and
finite two-dimensional $1 / (2H)$-variation admits a canonical step-two geometric rough path lift
$\mathbb{X}$ on $[0, \infty)$ under standard Lean axioms. -/
theorem exists_isGaussianRoughPathLift {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hX : IsGaussianRoughProcess d H X P) :
    ∃ 𝕏 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ, IsGaussianRoughPathLift d H X 𝕏 P := by
  classical
  have := hX.isProbabilityMeasure
  have hH3 := hX.one_third_lt
  have hH0 : 0 < H := by linarith
  have hH1 := hX.le_one_half
  have hW := isGaussianProcess_coord hX.isGaussianProcess
  let StratLp : ℝ → ℝ → Fin d → Fin d → ℕ → Lp ℝ 2 P := fun s t i j N ↦
    (inProcessWienerChaos_dyadicAnchoredStratMatrix hX.isGaussianProcess s t N i j).2.1.toLp _
  obtain ⟨limLp, hstrat_conv_on⟩ := offDiag_dyadicStrat_L2_convergence hX
  let ULp : ℝ → ℝ → Fin d → Fin d → Lp ℝ 2 P := fun s t i j ↦
    (((InProcessWienerChaos.mul_eval hW (s, i) (t, j)).sub
      (InProcessWienerChaos.mul_eval hW (s, i) (s, j))).2.1.toLp _) + limLp s t i j
  have hULp_chasles : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ {i j : Fin d}, i ≠ j →
      ULp 0 t i j = ULp 0 s i j + ULp s t i j :=
    offDiag_unanchored_L2_chasles hX limLp hstrat_conv_on
  choose A_raw hA_meas hA_ae hA_cont using fun (p : {p : Fin d × Fin d // p.1 ≠ p.2}) ↦
    exists_measurable_unanchored_process hX limLp hstrat_conv_on p.property
  let A : Fin d → Fin d → ℝ → Ω → ℝ := fun i j t ω ↦
    if hij : i ≠ j then A_raw ⟨(i, j), hij⟩ t.toNNReal ω else 0
  have hA_eq : ∀ {p q : Fin d} (hpq : p ≠ q) (t : ℝ) (ω : Ω),
      A p q t ω = A_raw ⟨(p, q), hpq⟩ t.toNNReal ω := fun hpq _ _ ↦ by
    dsimp only [A]; split_ifs; rfl
  let 𝕏 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ := fun st ω ↦ Matrix.of fun i j ↦
    if i = j then (1 / 2 : ℝ) * (X st.2 ω i - X st.1 ω i) ^ 2
    else if i.val < j.val then
      A i j st.2 ω - A i j st.1 ω - X st.1 ω i * (X st.2 ω j - X st.1 ω j)
    else (X st.2 ω i - X st.1 ω i) * (X st.2 ω j - X st.1 ω j) -
      (A j i st.2 ω - A j i st.1 ω - X st.1 ω j * (X st.2 ω i - X st.1 ω i))
  have hA_meas' : ∀ p q : Fin d, ∀ t : ℝ, Measurable (fun ω ↦ A p q t ω) := fun p q t ↦ by
    dsimp only [A]; split_ifs
    · exact hA_meas _ _
    · exact measurable_const
  have h𝕏_meas : ∀ st : ℝ × ℝ, Measurable (𝕏 st) := fun st ↦
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
      have hm : ∀ t k, Measurable (fun ω ↦ X t ω k) :=
        fun t k ↦ (measurable_pi_apply k).comp (hX.measurable_eval t)
      dsimp only [𝕏, Matrix.of_apply]; split_ifs
      · exact ((hm st.2 i).sub (hm st.1 i)).pow_const 2 |>.const_mul _
      · exact ((hA_meas' i j st.2).sub (hA_meas' i j st.1)).sub
          ((hm st.1 i).mul ((hm st.2 j).sub (hm st.1 j)))
      · exact (((hm st.2 i).sub (hm st.1 i)).mul ((hm st.2 j).sub (hm st.1 j))).sub
          (((hA_meas' j i st.2).sub (hA_meas' j i st.1)).sub
            ((hm st.1 j).mul ((hm st.2 i).sub (hm st.1 i))))
  have h𝕏_chen : ∀ ω : Ω, IsChenMultiplicativeOn (matrixOuterProd (Fin d))
      (fun st ↦ (chordalIncrement (X · ω) st, 𝕏 st ω)) univ := fun ω ↦
    isChenMultiplicativeOn_iff.mpr fun s u t _ _ _ ↦ Prod.ext
      (by simp only [fst_chenMul, chordalIncrement_apply]; abel) <| by
      ext i j; simp only [snd_chenMul, 𝕏, Matrix.of_apply, Matrix.add_apply,
        matrixOuterProd_apply, chordalIncrement_apply, Pi.sub_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · by_cases hlt : i.val < j.val
        · simp only [hij, hlt, ↓reduceIte]; ring
        · have : j.val < i.val := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hij))
          simp only [hij, hlt, ↓reduceIte]; ring
  have h𝕏_geom : ∀ (ω : Ω) (s t : ℝ),
      𝕏 (s, t) ω + (𝕏 (s, t) ω)ᵀ = matrixOuterProd (Fin d) (X t ω - X s ω) (X t ω - X s ω) :=
    fun ω s t ↦ by
      ext i j; simp only [𝕏, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
        matrixOuterProd_apply, Pi.sub_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · have hji : j ≠ i := Ne.symm hij
        by_cases hlt : i.val < j.val
        · have hnot : ¬ j.val < i.val := not_lt.mpr hlt.le
          simp only [hij, hji, hlt, hnot, ↓reduceIte]; ring
        · have hgt : j.val < i.val := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hji)
          simp only [hij, hji, hlt, hgt, ↓reduceIte]; ring
  have h𝕏_diag : ∀ (ω : Ω) (s t : ℝ) (i : Fin d),
      𝕏 (s, t) ω i i = (1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2 := fun ω s t i ↦ by simp [𝕏]
  have h𝕏_cont : ∀ ω : Ω, Continuous fun st : ℝ × ℝ ↦ 𝕏 st ω := fun ω ↦
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      dsimp only [𝕏, Matrix.of_apply]
      have hXc : ∀ k : Fin d, Continuous (fun t : ℝ ↦ X t ω k) := fun k ↦
        (continuous_apply k).comp (hX.continuous_paths ω)
      have hAc : ∀ (p q : Fin d) (hpq : p ≠ q), Continuous (fun t : ℝ ↦ A p q t ω) :=
        fun p q hpq ↦ by
          rw [show (fun t : ℝ ↦ A p q t ω) = fun t ↦ A_raw ⟨(p, q), hpq⟩ t.toNNReal ω from
            funext fun t ↦ hA_eq hpq t ω]
          exact (hA_cont ⟨(p, q), hpq⟩ ω).comp continuous_real_toNNReal
      split_ifs with hij hlt
      · exact (((hXc i).comp continuous_snd).sub ((hXc i).comp continuous_fst)).pow 2
          |>.const_mul _
      · exact (((hAc i j hij).comp continuous_snd).sub ((hAc i j hij).comp continuous_fst)).sub
          (((hXc i).comp continuous_fst).mul (((hXc j).comp continuous_snd).sub
            ((hXc j).comp continuous_fst)))
      · have hji : j ≠ i := Ne.symm hij
        exact ((((hXc i).comp continuous_snd).sub ((hXc i).comp continuous_fst)).mul
            (((hXc j).comp continuous_snd).sub ((hXc j).comp continuous_fst))).sub
          ((((hAc j i hji).comp continuous_snd).sub ((hAc j i hji).comp continuous_fst)).sub
            (((hXc j).comp continuous_fst).mul (((hXc i).comp continuous_snd).sub
              ((hXc i).comp continuous_fst))))
  have hA_ae' : ∀ {p q : Fin d} (hpq : p ≠ q) {r : ℝ}, 0 ≤ r →
      (fun ω ↦ A p q r ω) =ᵐ[P] fun ω ↦ X 0 ω p * (X r ω q - X 0 ω q) + limLp 0 r p q ω := by
    intro p q hpq r hr
    let m_r := ((InProcessWienerChaos.mul_eval hW ((0 : ℝ), p) (r, q)).sub
      (InProcessWienerChaos.mul_eval hW ((0 : ℝ), p) ((0 : ℝ), q))).2.1
    have hA' := hA_ae ⟨(p, q), hpq⟩ r.toNNReal
    rw [Real.coe_toNNReal r hr] at hA'
    filter_upwards [hA', Lp.coeFn_add (m_r.toLp _) (limLp (0 : ℝ) r p q), m_r.coeFn_toLp] with
        ω h1 h2 h3
    rw [hA_eq hpq r ω, h1, h2, Pi.add_apply, h3]; dsimp only [m_r, Pi.sub_apply]; ring
  have hULp_eq : ∀ {s t : ℝ} {p q : Fin d}, (fun ω ↦ (ULp s t p q) ω) =ᵐ[P]
      fun ω ↦ X s ω p * (X t ω q - X s ω q) + limLp s t p q ω := fun {s t p q} ↦ by
    let m_st := ((InProcessWienerChaos.mul_eval hW (s, p) (t, q)).sub
      (InProcessWienerChaos.mul_eval hW (s, p) (s, q))).2.1
    filter_upwards [Lp.coeFn_add (m_st.toLp _) (limLp s t p q), m_st.coeFn_toLp] with ω h1 h2
    rw [h1, Pi.add_apply, h2]; simp only [Pi.sub_apply]; ring
  have h𝕏_ae_lim : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ {i j : Fin d}, i ≠ j →
      (fun ω ↦ 𝕏 (s, t) ω i j) =ᵐ[P] limLp s t i j := fun {s t} hs hst {i j} hij ↦ by
    by_cases hlt : i.val < j.val
    · filter_upwards [hA_ae' hij (hs.trans hst), hA_ae' hij hs,
        hULp_eq (s := 0) (t := t) (p := i) (q := j), hULp_eq (s := 0) (t := s) (p := i) (q := j),
        hULp_eq (s := s) (t := t) (p := i) (q := j),
        Lp.coeFn_add (ULp 0 s i j) (ULp s t i j)] with ω hAt hAs hUt hUs hUst hadd
      have heq : (ULp 0 t i j) ω = (ULp 0 s i j) ω + (ULp s t i j) ω := by
        rw [hULp_chasles hs hst hij, hadd, Pi.add_apply]
      rw [hUt, hUs, hUst] at heq
      simp only [𝕏, Matrix.of_apply, hij, hlt, ↓reduceIte, hAt, hAs]; linarith
    · have hji : j ≠ i := Ne.symm hij
      let prodMem := ((InProcessWienerChaos.mul_eval hW (t, i) (t, j)).sub
        (InProcessWienerChaos.mul_eval hW (s, i) (t, j)) |>.sub
        (InProcessWienerChaos.mul_eval hW (t, i) (s, j)) |>.add
        (InProcessWienerChaos.mul_eval hW (s, i) (s, j))).2.1
      have hsum_lim : limLp s t i j + limLp s t j i = prodMem.toLp _ := by
        obtain ⟨_, _, _, _, hconv⟩ := hstrat_conv_on t (hs.trans hst)
        obtain ⟨ht_ij, _, _⟩ := hconv ⟨hs, hst⟩ ⟨hs.trans hst, le_rfl⟩ hst hij
        obtain ⟨ht_ji, _, _⟩ := hconv ⟨hs, hst⟩ ⟨hs.trans hst, le_rfl⟩ hst hji
        refine tendsto_nhds_unique (ht_ij.add ht_ji) (tendsto_const_nhds.congr fun N ↦ Lp.ext ?_)
        filter_upwards [Lp.coeFn_add (StratLp s t i j N) (StratLp s t j i N),
          (inProcessWienerChaos_dyadicAnchoredStratMatrix
            hX.isGaussianProcess s t N i j).2.1.coeFn_toLp,
          (inProcessWienerChaos_dyadicAnchoredStratMatrix
            hX.isGaussianProcess s t N j i).2.1.coeFn_toLp, prodMem.coeFn_toLp] with ω h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, h3, h4]
        have hadd :=
          congrFun (congrFun (dyadicAnchoredStratMatrix_add_transpose d (X · ω) s t N) i) j
        simp only [Matrix.add_apply, Matrix.transpose_apply, matrixOuterProd_apply, Pi.sub_apply]
          at hadd
        dsimp only [Pi.add_apply, Pi.sub_apply] at h4 ⊢; linarith
      filter_upwards [hA_ae' hji (hs.trans hst), hA_ae' hji hs,
        hULp_eq (s := 0) (t := t) (p := j) (q := i), hULp_eq (s := 0) (t := s) (p := j) (q := i),
        hULp_eq (s := s) (t := t) (p := j) (q := i), Lp.coeFn_add (ULp 0 s j i) (ULp s t j i),
        Lp.coeFn_add (limLp s t i j) (limLp s t j i), prodMem.coeFn_toLp] with
          ω hAt hAs hUt hUs hUst haddU haddL hprod
      have heqU : (ULp 0 t j i) ω = (ULp 0 s j i) ω + (ULp s t j i) ω := by
        rw [hULp_chasles hs hst hji, haddU, Pi.add_apply]
      have heqL : (limLp s t i j) ω + (limLp s t j i) ω =
          (X t ω i - X s ω i) * (X t ω j - X s ω j) := by
        rw [← Pi.add_apply, ← haddL, hsum_lim, hprod]; simp only [Pi.add_apply, Pi.sub_apply]; ring
      rw [hUt, hUs, hUst] at heqU
      simp only [𝕏, Matrix.of_apply, hij, hlt, ↓reduceIte, hAt, hAs]; linarith
  have h𝕏_L2 : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ i j : Fin d,
      Tendsto (fun N ↦ eLpNorm (fun ω ↦ dyadicAnchoredStratMatrix d (X · ω) s t N i j -
        𝕏 (s, t) ω i j) 2 P) atTop (𝓝 0) := fun {s t} hs hst i j ↦ by
    by_cases hij : i = j
    · subst hij; simp_rw [dyadicAnchoredStratMatrix_diag, h𝕏_diag]; simp
    · obtain ⟨_, _, _, _, hconv⟩ := hstrat_conv_on t (hs.trans hst)
      obtain ⟨htend, _, _⟩ := hconv ⟨hs, hst⟩ ⟨hs.trans hst, le_rfl⟩ hst hij
      have hnorm0 : Tendsto (fun N ↦ ENNReal.ofReal ‖StratLp s t i j N - limLp s t i j‖)
          atTop (𝓝 0) := by
        have h0' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_iff_norm_sub_tendsto_zero.mp htend)
        rw [ENNReal.ofReal_zero] at h0'; exact h0'.congr fun _ ↦ rfl
      refine hnorm0.congr fun N ↦ ?_
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact eLpNorm_congr_ae ((Lp.coeFn_sub (StratLp s t i j N) (limLp s t i j)).trans
        (((inProcessWienerChaos_dyadicAnchoredStratMatrix
          hX.isGaussianProcess s t N i j).2.1.coeFn_toLp).sub (h𝕏_ae_lim hs hst hij).symm))
  obtain ⟨h𝕏_chaos, h𝕏_int, h𝕏_unanch⟩ :=
    chaos_and_moments_of_tendsto_dyadic_L2 hX h𝕏_diag h𝕏_L2
  have h𝕏_hold : ∀ T : ℝ, 0 ≤ T → ∀ α : ℝ≥0, 0 < (α : ℝ) → (α : ℝ) < H →
      ∀ᵐ ω ∂P, (∃ C₁ : ℝ≥0, HolderOnWith C₁ α (X · ω) (Icc 0 T)) ∧
        (∃ C₂ : ℝ≥0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
          ‖𝕏 (s, t) ω‖ ≤ (C₂ : ℝ) * (t - s) ^ (2 * (α : ℝ))) := fun T hT α hα0 hαH ↦
    gaussianLift_holder_on_Icc hX limLp hstrat_conv_on h𝕏_meas h𝕏_chen h𝕏_diag h𝕏_cont
      h𝕏_ae_lim h𝕏_chaos T hT α hα0 hαH
  have h𝕏_rp : ∀ (T p : ℝ), 0 ≤ T → 1 / H < p → p < 3 →
      ∀ᵐ ω ∂P, IsPRoughPathOn (matrixOuterProdCLM d) p (X · ω) (𝕏 · ω) 0 T := by
    intro T p hT hp1 hp3
    have hp0 : 0 < p := (div_pos one_pos hH0).trans hp1
    have hα_lt : 1 / p < H := (div_lt_iff₀ hp0).mpr (mul_comm p H ▸ (div_lt_iff₀ hH0).mp hp1)
    let γ : ℝ≥0 := ⟨(1 / p + H) / 2, by positivity⟩; have hγ_val : (γ : ℝ) = (1 / p + H) / 2 := rfl
    filter_upwards [h𝕏_hold T hT γ (by rw [hγ_val]; positivity) (by rw [hγ_val]; linarith)] with
      ω ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩
    exact isPRoughPathOn_of_holder hH3 hH1 hT hp1 hp3 (h𝕏_chen ω) (hX.continuous_paths ω)
      (h𝕏_cont ω) (by rw [hγ_val]; linarith) hC₁ hC₂
  exact ⟨𝕏, h𝕏_meas, h𝕏_chen, h𝕏_geom, h𝕏_diag, h𝕏_cont, h𝕏_hold, h𝕏_rp, h𝕏_L2,
    h𝕏_chaos, h𝕏_int, h𝕏_unanch⟩

end GaussianLiftExistence

end RoughPath
