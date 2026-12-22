/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.BidiscCarlesonBox

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Polar Whitney Decompositions and Bidisc Carleson Measure Embeddings

Proves Hastings's two-dimensional Carleson measure embedding theorem on the Hilbert weighted
Bergman space $A^2_a(\mathbb{D}^2)$ ($a > -1$): any positive Borel measure $\mu$ concentrated on
the open unit bidisc $\mathbb{D}^2$ whose mass on every product Carleson box
$S(\zeta, \delta)$ ($\zeta \in \mathbb{T}^2$, $\delta \in (0, 2)^2$) is bounded by
$C V_a(S(\zeta, \delta))$ embeds $A^2_a(\mathbb{D}^2)$ continuously into $L^2(\mu)$, with
embedding constant $K C$ where $K > 0$ depends only on $a$.

## Main declarations

* `Complex.lintegral_weightedBidiscMeasure_norm_sq`:
  exact `L²` Lebesgue integral identity
  $\int_{\mathbb{C}^2} |f(z)|^2\,\mathrm{d}V_a(z) = \|f\|_{A^2_a(\mathbb{D}^2)}^2$.
* `Complex.lintegral_bidisc_le_of_carleson`:
  two-dimensional Carleson measure embedding theorem for $A^2_a(\mathbb{D}^2)$ ($a > -1$) via
  product polar Whitney decompositions and bounded-overlap subharmonic mean-value estimates.

## References

* Athanasios Beslikas, *Composition Operators and Rational Inner Functions II: Boundedness
  between two different Bergman Spaces*, arXiv:2509.04366 (2025) (source licensed under CC0
  1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

/-- Module-local witness `Fact (1 ≤ (2 : ℝ))` supplying the normed-space structure on
`BidiscWeightedBergmanSpace 2 α`. -/
local instance instFactOneLeTwoRealBidiscCarleson : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩

/-! ### Polar Whitney Decomposition and Bidisc Carleson Measure Embedding -/

section CarlesonEmbedding

private def unitAngle (z : ℂ) : ℝ :=
  if Complex.arg z = Real.pi then 0 else (Complex.arg z + Real.pi) / (2 * Real.pi)

private lemma measurable_unitAngle : Measurable unitAngle := by
  have hset : MeasurableSet {z : ℂ | Complex.arg z = Real.pi} :=
    (measurableSet_singleton Real.pi).preimage Complex.measurable_arg
  exact Measurable.ite hset measurable_const
    ((Complex.measurable_arg.add_const Real.pi).div_const (2 * Real.pi))

private lemma unitAngle_mem_Ico (z : ℂ) : unitAngle z ∈ Ico (0 : ℝ) 1 := by
  dsimp only [unitAngle]
  split_ifs with h
  · exact ⟨le_rfl, zero_lt_one⟩
  · have hpi := Real.pi_pos
    have hlo := Complex.neg_pi_lt_arg z
    have hhi := lt_of_le_of_ne (Complex.arg_le_pi z) h
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_lt_one (by positivity)).mpr (by linarith)⟩

private lemma eq_norm_mul_exp_unitAngle (z : ℂ) :
    z = (‖z‖ : ℂ) *
      Complex.exp (((2 * Real.pi * unitAngle z - Real.pi : ℝ) : ℂ) * Complex.I) := by
  have harg : Complex.exp (((2 * Real.pi * unitAngle z - Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
    dsimp only [unitAngle]
    split_ifs with h
    · rw [h]
      simp only [mul_zero, zero_sub, Complex.ofReal_neg, neg_mul]
      rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have heq : 2 * Real.pi * ((Complex.arg z + Real.pi) / (2 * Real.pi)) - Real.pi =
          Complex.arg z := by field_simp [hpi]; ring
      rw [heq]
  rw [harg, Complex.norm_mul_exp_arg_mul_I]

private lemma norm_exp_I_sub_exp_I (α β : ℝ) :
    ‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I)‖ =
      2 * |Real.sin ((α - β) / 2)| := by
  have h1 : Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I) =
      Complex.exp (((α + β) / 2 : ℝ) * Complex.I) *
        (Complex.exp (((α - β) / 2 : ℝ) * Complex.I) -
          Complex.exp (-(((α - β) / 2 : ℝ) * Complex.I))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> push_cast <;> ring
  have h2 : Complex.exp (((α - β) / 2 : ℝ) * Complex.I) -
      Complex.exp (-(((α - β) / 2 : ℝ) * Complex.I)) =
      ((2 * Real.sin ((α - β) / 2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, show -((((α - β) / 2 : ℝ) : ℂ) * Complex.I) =
        (((-((α - β) / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [h1, h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private def whitneyCell (n k : ℕ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 |
    (1 / 2 : ℝ) ^ (n + 1) < 1 - ‖z‖ ∧ 1 - ‖z‖ ≤ (1 / 2 : ℝ) ^ n ∧
    (k : ℝ) * (1 / 2 : ℝ) ^ n ≤ unitAngle z ∧ unitAngle z < ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ n}

private lemma measurableSet_whitneyCell (n k : ℕ) : MeasurableSet (whitneyCell n k) := by
  have heq : whitneyCell n k =
      ball (0 : ℂ) 1 ∩
        ((fun z : ℂ ↦ 1 - ‖z‖) ⁻¹' Ioc ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ n)) ∩
        (unitAngle ⁻¹' Ico ((k : ℝ) * (1 / 2 : ℝ) ^ n) (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ n)) := by
    ext z; simp [whitneyCell, and_assoc]
  rw [heq]
  exact (isOpen_ball.measurableSet.inter
    (measurableSet_Ioc.preimage (continuous_const.sub continuous_norm).measurable)).inter
    (measurableSet_Ico.preimage measurable_unitAngle)

private lemma pairwiseDisjoint_whitneyCell :
    Pairwise (Function.onFun Disjoint fun p : ℕ × ℕ ↦ whitneyCell p.1 p.2) := by
  intro p q hpq
  rw [Function.onFun, Set.disjoint_left]
  intro z hzp hzq
  apply hpq
  have hn : p.1 = q.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (1 / 2 : ℝ) ^ q.1 ≤ (1 / 2 : ℝ) ^ (p.1 + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [hzp.2.1, hzq.2.2.1]
    · have hle : (1 / 2 : ℝ) ^ p.1 ≤ (1 / 2 : ℝ) ^ (q.1 + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [hzq.2.1, hzp.2.2.1]
  have hk : p.2 = q.2 := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ p.1 := by positivity
    have h1 : (p.2 : ℝ) * (1 / 2 : ℝ) ^ p.1 < ((q.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ p.1 := by
      have := hzq.2.2.2.2; rw [← hn] at this; linarith [hzp.2.2.2.1]
    have h2 : (q.2 : ℝ) * (1 / 2 : ℝ) ^ p.1 < ((p.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ p.1 := by
      have := hzq.2.2.2.1; rw [← hn] at this; linarith [hzp.2.2.2.2]
    have h1' : (p.2 : ℝ) < (q.2 : ℝ) + 1 := lt_of_mul_lt_mul_right h1 hpos.le
    have h2' : (q.2 : ℝ) < (p.2 : ℝ) + 1 := lt_of_mul_lt_mul_right h2 hpos.le
    have h1n : p.2 < q.2 + 1 := by exact_mod_cast h1'
    have h2n : q.2 < p.2 + 1 := by exact_mod_cast h2'
    omega
  exact Prod.ext hn hk

private lemma iUnion_whitneyCell :
    (⋃ p : ℕ × ℕ, whitneyCell p.1 p.2) = ball (0 : ℂ) 1 := by
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨p, hp⟩; exact hp.1
  · intro hz
    classical
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) < 1 - ‖z‖ := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hz1) (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨n, by rw [pow_succ]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity]⟩
    let n : ℕ := Nat.find hex
    have hn_lo : (1 / 2 : ℝ) ^ (n + 1) < 1 - ‖z‖ := Nat.find_spec hex
    have hn_hi : 1 - ‖z‖ ≤ (1 / 2 : ℝ) ^ n := by
      cases hN : n with
      | zero => simp [norm_nonneg z]
      | succ m => exact not_lt.mp (Nat.find_min hex (by omega : m < n))
    let k : ℕ := Nat.floor ((2 : ℝ) ^ n * unitAngle z)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hnn : 0 ≤ (2 : ℝ) ^ n * unitAngle z := mul_nonneg h2pos.le (unitAngle_mem_Ico z).1
    have hinv : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
    have hk_lo : (k : ℝ) * (1 / 2 : ℝ) ^ n ≤ unitAngle z := by
      rw [hinv, mul_inv_le_iff₀ h2pos]; linarith [Nat.floor_le hnn]
    have hk_hi : unitAngle z < ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ n := by
      rw [hinv, lt_mul_inv_iff₀ h2pos]
      linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ n * unitAngle z)]
    exact ⟨(n, k), hz, hn_lo, hn_hi, hk_lo, hk_hi⟩

private lemma whitneyCell_subset_diskCarlesonBall (n k : ℕ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ δ ∈ Ioo (0 : ℝ) 2,
      δ ≤ 16 * (1 / 2 : ℝ) ^ n ∧ whitneyCell n k ⊆ diskCarlesonBall ζ δ := by
  by_cases hn4 : n < 4
  · refine ⟨1, norm_one, 31 / 16, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · have hpow : (1 / 8 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
        have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (show n ≤ 3 by omega)
        norm_num at h; exact h
      linarith
    · intro z hz
      rw [mem_diskCarlesonBall_iff]
      have hpow : (1 / 16 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
        have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (show n + 1 ≤ 4 by omega)
        norm_num at h; exact h
      have hzn : ‖z‖ < 15 / 16 := by linarith [hz.2.1]
      have hsub : ‖z - 1‖ ≤ ‖z‖ + 1 := by
        simpa [norm_one] using norm_sub_le z 1
      exact ⟨mem_ball_zero_iff.mp hz.1, by linarith⟩
  · push Not at hn4
    let θ₀ : ℝ := 2 * Real.pi * ((k : ℝ) * (1 / 2 : ℝ) ^ n) - Real.pi
    let ζ : ℂ := Complex.exp ((θ₀ : ℂ) * Complex.I)
    let δ : ℝ := 10 * (1 / 2 : ℝ) ^ n
    have hpow4 : (1 / 2 : ℝ) ^ n ≤ 1 / 16 := by
      have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) hn4
      norm_num at h; exact h
    refine ⟨ζ, Complex.norm_exp_ofReal_mul_I θ₀, δ, ⟨by positivity, by linarith⟩,
      by linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity], ?_⟩
    intro z hz
    rw [mem_diskCarlesonBall_iff]
    refine ⟨mem_ball_zero_iff.mp hz.1, ?_⟩
    let θ : ℝ := 2 * Real.pi * unitAngle z - Real.pi
    have hz_eq : z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := eq_norm_mul_exp_unitAngle z
    have hsplit : z - ζ =
        (((‖z‖ - 1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((θ₀ : ℂ) * Complex.I)) := by
      conv_lhs => rw [hz_eq]
      dsimp only [ζ]; push_cast; ring
    have htri : ‖z - ζ‖ ≤
        ‖((‖z‖ - 1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ +
          ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((θ₀ : ℂ) * Complex.I)‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have hterm1 : ‖((‖z‖ - 1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 - ‖z‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith [mem_ball_zero_iff.mp hz.1])]
      ring
    have hterm2 : ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((θ₀ : ℂ) * Complex.I)‖ ≤
        |θ - θ₀| := by
      rw [norm_exp_I_sub_exp_I]
      have hsin := Real.abs_sin_le_abs (x := (θ - θ₀) / 2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
      linarith
    have hdiff : |θ - θ₀| < 2 * Real.pi * (1 / 2 : ℝ) ^ n := by
      have heq : θ - θ₀ = 2 * Real.pi * (unitAngle z - (k : ℝ) * (1 / 2 : ℝ) ^ n) := by
        dsimp only [θ, θ₀]; ring
      rw [heq, abs_mul, abs_of_pos Real.two_pi_pos,
        abs_of_nonneg (by linarith [hz.2.2.2.1])]
      have hlt : unitAngle z - (k : ℝ) * (1 / 2 : ℝ) ^ n < (1 / 2 : ℝ) ^ n := by
        linarith [hz.2.2.2.2]
      exact mul_lt_mul_of_pos_left hlt Real.two_pi_pos
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    nlinarith [hz.2.2.1]

private def enlargedCell (n k : ℕ) : Set ℂ :=
  ⋃ z ∈ whitneyCell n k, ball z ((1 / 2 : ℝ) ^ (n + 2))

private lemma isOpen_enlargedCell (n k : ℕ) : IsOpen (enlargedCell n k) :=
  isOpen_biUnion fun _ _ ↦ isOpen_ball

private lemma measurableSet_enlargedCell (n k : ℕ) : MeasurableSet (enlargedCell n k) :=
  (isOpen_enlargedCell n k).measurableSet

private lemma ball_whitney_props {n k : ℕ} {z w : ℂ} (hz : z ∈ whitneyCell n k)
    (hw : w ∈ ball z ((1 / 2 : ℝ) ^ (n + 2))) :
    (1 / 2 : ℝ) ^ (n + 2) < 1 - ‖w‖ ∧ 1 - ‖w‖ < 5 * (1 / 2 : ℝ) ^ (n + 2) ∧
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n < 1 - ‖w‖ ^ 2 ∧
      1 - ‖w‖ ^ 2 < (5 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
  have hwz : ‖w - z‖ < (1 / 2 : ℝ) ^ (n + 2) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hpow1 : (1 / 2 : ℝ) ^ (n + 1) = 2 * (1 / 2 : ℝ) ^ (n + 2) := by
    rw [pow_succ]; ring
  have hpow0 : (1 / 2 : ℝ) ^ n = 4 * (1 / 2 : ℝ) ^ (n + 2) := by
    rw [pow_succ, pow_succ]; ring
  have hlo : (1 / 2 : ℝ) ^ (n + 2) < 1 - ‖w‖ := by
    have h1 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (w - z) z
    linarith [hz.2.1]
  have hhi : 1 - ‖w‖ < 5 * (1 / 2 : ℝ) ^ (n + 2) := by
    have h1 : ‖z‖ ≤ ‖w - z‖ + ‖w‖ := by
      simpa [sub_add_cancel, norm_sub_rev] using norm_add_le (z - w) w
    linarith [hz.2.2.1]
  have hwn : ‖w‖ < 1 := by linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) by positivity]
  have hsq_lo : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n < 1 - ‖w‖ ^ 2 := by
    have h1 : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n + 2) := by linarith
    rw [h1]
    nlinarith [norm_nonneg w]
  have hsq_hi : 1 - ‖w‖ ^ 2 < (5 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    have h1 : (5 / 2 : ℝ) * (1 / 2 : ℝ) ^ n = 10 * (1 / 2 : ℝ) ^ (n + 2) := by linarith
    rw [h1]
    nlinarith [norm_nonneg w]
  exact ⟨hlo, hhi, hsq_lo, hsq_hi⟩

private lemma enlargedCell_subset_ball (n k : ℕ) : enlargedCell n k ⊆ ball (0 : ℂ) 1 := by
  intro w hw
  obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.mp hw
  have hlo := (ball_whitney_props hz hwz).1
  rw [mem_ball_zero_iff]
  linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) by positivity]

private lemma sin_pi_abs_lower {Δ : ℝ} (hΔlo : -1 < Δ) (hΔhi : Δ < 1) {ε : ℝ}
    (hsin : 2 * |Real.sin (Real.pi * Δ)| < ε) :
    |Δ| < ε ∨ |Δ - 1| < ε ∨ |Δ + 1| < ε := by
  have hpi := Real.pi_pos
  have hsin_abs_le : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → 2 * x ≤ Real.sin (Real.pi * x) :=
    fun x hx0 hx1 ↦ by
      have h := Real.mul_le_sin (mul_nonneg hpi.le hx0) (by nlinarith)
      have heq : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp [hpi.ne']
      rwa [heq] at h
  by_cases hmid : |Δ| ≤ 1 / 2
  · left
    have hle := hsin_abs_le |Δ| (abs_nonneg Δ) hmid
    have hsin_eq : Real.sin (Real.pi * |Δ|) = |Real.sin (Real.pi * Δ)| := by
      rcases le_or_gt 0 Δ with h | h
      · rw [abs_of_nonneg h,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi.le h)
            (by nlinarith [hmid]))]
      · rw [abs_of_neg h, mul_neg, Real.sin_neg, abs_of_nonpos]
        have hpos := Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg hpi.le (by linarith : 0 ≤ -Δ))
          (by rw [abs_of_neg h] at hmid; nlinarith)
        rw [mul_neg, Real.sin_neg] at hpos; linarith
    linarith [abs_nonneg Δ]
  · push Not at hmid
    rcases lt_or_gt_of_ne (show Δ ≠ 0 by intro h0; rw [h0, abs_zero] at hmid; norm_num at hmid)
      with hneg | hpos
    · right; right
      have h1 : 0 < 1 + Δ := by linarith
      have h2 : 1 + Δ ≤ 1 / 2 := by rw [abs_of_neg hneg] at hmid; linarith
      have hle := hsin_abs_le (1 + Δ) h1.le h2
      have hsin_eq : Real.sin (Real.pi * (1 + Δ)) = |Real.sin (Real.pi * Δ)| := by
        have hadd : Real.sin (Real.pi * (1 + Δ)) = -Real.sin (Real.pi * Δ) := by
          simp [mul_add, Real.sin_add]
        have hnn : 0 ≤ -Real.sin (Real.pi * Δ) := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi.le (by linarith : 0 ≤ -Δ))
            (by nlinarith)
          rw [mul_neg, Real.sin_neg] at this; exact this
        rw [hadd, abs_of_nonpos (by linarith)]
      rw [add_comm Δ 1, abs_of_pos h1]; linarith
    · right; left
      have h1 : 0 < 1 - Δ := by linarith
      have h2 : 1 - Δ ≤ 1 / 2 := by rw [abs_of_pos hpos] at hmid; linarith
      have hle := hsin_abs_le (1 - Δ) h1.le h2
      have hsin_eq : Real.sin (Real.pi * (1 - Δ)) = |Real.sin (Real.pi * Δ)| := by
        rw [show Real.pi * (1 - Δ) = Real.pi - Real.pi * Δ by ring, Real.sin_pi_sub,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi.le hpos.le)
            (by nlinarith))]
      rw [abs_sub_comm, abs_of_pos h1]; linarith

private lemma exists_finset_enlargedCell_card_le (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ S : Finset (ℕ × ℕ), S.card ≤ 15 ∧ ∀ p : ℕ × ℕ, w ∈ enlargedCell p.1 p.2 → p ∈ S := by
  classical
  have hw_cov : w ∈ ⋃ p : ℕ × ℕ, whitneyCell p.1 p.2 := iUnion_whitneyCell.symm ▸ hw
  obtain ⟨⟨m, _⟩, hm_cell⟩ := mem_iUnion.mp hw_cov
  let nSet : Finset ℕ := Finset.Icc (m - 1) (m + 1)
  have hnSet_card : nSet.card ≤ 3 := by
    dsimp only [nSet]; rw [Nat.card_Icc]; omega
  let kSet : ℕ → Finset ℕ := fun n ↦
    if n ≤ 2 then Finset.range 4
    else
      let kw := Nat.floor ((2 : ℝ) ^ n * unitAngle w)
      insert 0 (insert (2 ^ n - 1) (Finset.Icc (kw - 1) (kw + 1)))
  have hkSet_card : ∀ n : ℕ, (kSet n).card ≤ 5 := fun n ↦ by
    dsimp only [kSet]
    split_ifs
    · simp
    · let kw := Nat.floor ((2 : ℝ) ^ n * unitAngle w)
      calc (insert 0 (insert (2 ^ n - 1) (Finset.Icc (kw - 1) (kw + 1)))).card
          ≤ (insert (2 ^ n - 1) (Finset.Icc (kw - 1) (kw + 1))).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ((Finset.Icc (kw - 1) (kw + 1)).card + 1) + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ ≤ 5 := by rw [Nat.card_Icc]; omega
  let S : Finset (ℕ × ℕ) := nSet.biUnion fun n ↦ (kSet n).image fun k ↦ (n, k)
  refine ⟨S, ?_, ?_⟩
  · calc S.card ≤ ∑ n ∈ nSet, ((kSet n).image fun k ↦ (n, k)).card := Finset.card_biUnion_le
      _ ≤ ∑ n ∈ nSet, (kSet n).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ _n ∈ nSet, 5 := Finset.sum_le_sum fun n _ ↦ hkSet_card n
      _ = nSet.card * 5 := by simp
      _ ≤ 3 * 5 := Nat.mul_le_mul_right 5 hnSet_card
  · rintro ⟨n, k⟩ hw_en
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.mp hw_en
    have hprops := ball_whitney_props hz hwz
    have hn_mem : n ∈ nSet := by
      dsimp only [nSet]
      rw [Finset.mem_Icc]
      have hlt_pow : ∀ a b : ℕ, (1 / 2 : ℝ) ^ a < (1 / 2 : ℝ) ^ b → b < a := fun a b h ↦ by
        by_contra hge
        push Not at hge
        have hle : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ a :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
        linarith
      have h1 : m < n + 2 := hlt_pow (n + 2) m (hprops.1.trans_le hm_cell.2.2.1)
      have h2 : n + 2 < m + 4 := by
        apply hlt_pow (m + 4) (n + 2)
        have hstep : (1 / 2 : ℝ) ^ (m + 1) < 8 * (1 / 2 : ℝ) ^ (n + 2) := by
          linarith [hm_cell.2.1, hprops.2.1, show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) by positivity]
        have heq : (1 / 2 : ℝ) ^ (m + 4) = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by
          rw [pow_add]; ring_nf
        linarith
      omega
    have hk_mem : k ∈ kSet n := by
      dsimp only [kSet]
      split_ifs with hn2
      · rw [Finset.mem_range]
        have hk_lt : (k : ℝ) * (1 / 2 : ℝ) ^ n < 1 :=
          hz.2.2.2.1.trans_lt (unitAngle_mem_Ico z).2
        have h2n : (2 : ℝ) ^ n ≤ 4 := by
          have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn2
          norm_num at h; exact h
        have hinv : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
        rw [hinv, mul_inv_lt_iff₀ (by positivity), one_mul] at hk_lt
        have hk_r : (k : ℝ) < 4 := hk_lt.trans_le h2n
        exact_mod_cast hk_r
      · push Not at hn2
        have hpow3 : (1 / 2 : ℝ) ^ n ≤ 1 / 8 := by
          have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1) (show 3 ≤ n by omega)
          norm_num at h; exact h
        have hzn_ge : (7 / 8 : ℝ) ≤ ‖z‖ := by linarith [hz.2.2.1]
        have hzn_pos : 0 < ‖z‖ := by linarith
        have hwz_lt : ‖w - z‖ < (1 / 2 : ℝ) ^ (n + 2) := by
          simpa [Metric.mem_ball, dist_eq_norm] using hwz
        have hwn_pos : 0 < ‖w‖ := by
          have hpow5 : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 32 := by
            rw [pow_succ, pow_succ]; linarith
          have h1 : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
          rw [norm_sub_rev] at h1
          linarith
        let θz : ℝ := 2 * Real.pi * unitAngle z - Real.pi
        let θw : ℝ := 2 * Real.pi * unitAngle w - Real.pi
        let uz : ℂ := Complex.exp ((θz : ℂ) * Complex.I)
        let uw : ℂ := Complex.exp ((θw : ℂ) * Complex.I)
        have huz : uz = z / (‖z‖ : ℂ) := by
          have h := eq_norm_mul_exp_unitAngle z
          have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzn_pos.ne'
          field_simp [hne]; rw [mul_comm]; exact h.symm
        have huw : uw = w / (‖w‖ : ℂ) := by
          have h := eq_norm_mul_exp_unitAngle w
          have hne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwn_pos.ne'
          field_simp [hne]; rw [mul_comm]; exact h.symm
        have hdiff_u : uz - uw =
            (z - w) / (‖z‖ : ℂ) +
              (w / (‖w‖ : ℂ)) * ((((‖w‖ - ‖z‖ : ℝ) : ℂ)) / (‖z‖ : ℂ)) := by
          rw [huz, huw]
          have hne_z : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzn_pos.ne'
          have hne_w : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwn_pos.ne'
          field_simp [hne_z, hne_w]; push_cast; ring
        have hnorm_u : ‖uz - uw‖ < (1 / 2 : ℝ) ^ n := by
          have h1 : ‖uz - uw‖ ≤ ‖(z - w) / (‖z‖ : ℂ)‖ +
              ‖(w / (‖w‖ : ℂ)) * ((((‖w‖ - ‖z‖ : ℝ) : ℂ)) / (‖z‖ : ℂ))‖ := by
            rw [hdiff_u]; exact norm_add_le _ _
          have h2 : ‖(z - w) / (‖z‖ : ℂ)‖ = ‖w - z‖ / ‖z‖ := by
            rw [norm_div, Complex.norm_of_nonneg hzn_pos.le, norm_sub_rev]
          have h3 : ‖(w / (‖w‖ : ℂ)) * ((((‖w‖ - ‖z‖ : ℝ) : ℂ)) / (‖z‖ : ℂ))‖ =
              |‖w‖ - ‖z‖| / ‖z‖ := by
            rw [norm_mul, norm_div, Complex.norm_of_nonneg hwn_pos.le, div_self hwn_pos.ne',
              one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_of_nonneg hzn_pos.le]
          have h4 : |‖w‖ - ‖z‖| ≤ ‖w - z‖ := abs_norm_sub_norm_le w z
          have h5 : 2 * ‖w - z‖ / ‖z‖ ≤ 4 * ‖w - z‖ := by
            rw [div_le_iff₀ hzn_pos]; nlinarith [norm_nonneg (w - z)]
          have hpow_eq : 4 * (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ n := by
            rw [pow_succ, pow_succ]; ring
          have hle_sum : ‖uz - uw‖ ≤ 2 * ‖w - z‖ / ‖z‖ := by
            rw [h2, h3] at h1
            have hdiv : |‖w‖ - ‖z‖| / ‖z‖ ≤ ‖w - z‖ / ‖z‖ :=
              div_le_div_of_nonneg_right h4 hzn_pos.le
            calc ‖uz - uw‖ ≤ ‖w - z‖ / ‖z‖ + ‖w - z‖ / ‖z‖ :=
                  h1.trans (add_le_add_right hdiv _)
              _ = 2 * ‖w - z‖ / ‖z‖ := by ring
          linarith
        have hsin :
            2 * |Real.sin (Real.pi * (unitAngle z - unitAngle w))| < (1 / 2 : ℝ) ^ n := by
          have heq : (θz - θw) / 2 = Real.pi * (unitAngle z - unitAngle w) := by
            dsimp only [θz, θw]; ring
          rw [← heq, ← norm_exp_I_sub_exp_I]
          exact hnorm_u
        have hΔlo : -1 < unitAngle z - unitAngle w := by
          linarith [(unitAngle_mem_Ico z).1, (unitAngle_mem_Ico w).2]
        have hΔhi : unitAngle z - unitAngle w < 1 := by
          linarith [(unitAngle_mem_Ico z).2, (unitAngle_mem_Ico w).1]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hinv : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
        have hmul_inv : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
          rw [hinv, mul_inv_cancel₀ h2pos.ne']
        have hk_lt_2n : k < 2 ^ n := by
          have h1 : (k : ℝ) * (1 / 2 : ℝ) ^ n < 1 :=
            hz.2.2.2.1.trans_lt (unitAngle_mem_Ico z).2
          rw [hinv, mul_inv_lt_iff₀ h2pos, one_mul] at h1
          exact_mod_cast h1
        rcases sin_pi_abs_lower hΔlo hΔhi hsin with hmid | hhi | hlo
        · apply Finset.mem_insert_of_mem
          apply Finset.mem_insert_of_mem
          rw [Finset.mem_Icc]
          have hkw_nn : 0 ≤ (2 : ℝ) ^ n * unitAngle w :=
            mul_nonneg h2pos.le (unitAngle_mem_Ico w).1
          let kw := Nat.floor ((2 : ℝ) ^ n * unitAngle w)
          have hkw_lo : (kw : ℝ) ≤ (2 : ℝ) ^ n * unitAngle w := Nat.floor_le hkw_nn
          have hkw_hi : (2 : ℝ) ^ n * unitAngle w < (kw : ℝ) + 1 := Nat.lt_floor_add_one _
          have hk_lo' : (k : ℝ) ≤ (2 : ℝ) ^ n * unitAngle z := by
            have h : (k : ℝ) * (1 / 2 : ℝ) ^ n ≤ unitAngle z := hz.2.2.2.1
            rwa [hinv, mul_inv_le_iff₀ h2pos, mul_comm] at h
          have hk_hi' : (2 : ℝ) ^ n * unitAngle z < (k : ℝ) + 1 := by
            have h : unitAngle z < ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ n := hz.2.2.2.2
            rwa [hinv, lt_mul_inv_iff₀ h2pos, mul_comm] at h
          have habs_2n : |(2 : ℝ) ^ n * unitAngle z - (2 : ℝ) ^ n * unitAngle w| < 1 := by
            have h1 := mul_lt_mul_of_pos_left hmid h2pos
            rw [hmul_inv, ← abs_of_pos h2pos, ← abs_mul, mul_sub] at h1
            exact h1
          rw [abs_lt] at habs_2n
          have hupper : k < kw + 2 := by
            have : (k : ℝ) < (kw : ℝ) + 2 := by linarith
            exact_mod_cast this
          have hlower : kw < k + 2 := by
            have : (kw : ℝ) < (k : ℝ) + 2 := by linarith
            exact_mod_cast this
          omega
        · have h1 : 1 - (1 / 2 : ℝ) ^ n < unitAngle z - unitAngle w := by
            linarith [(abs_lt.mp hhi).1]
          have h2 : 1 - (1 / 2 : ℝ) ^ n < unitAngle z := by
            linarith [(unitAngle_mem_Ico w).1]
          have h3 : (2 : ℝ) ^ n - 1 < (k : ℝ) + 1 := by
            have hz_hi : unitAngle z < ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ n := hz.2.2.2.2
            have hlt := mul_lt_mul_of_pos_left (h2.trans hz_hi) h2pos
            have hrhs : (2 : ℝ) ^ n * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ n) = (k : ℝ) + 1 := by
              calc (2 : ℝ) ^ n * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ n)
                  = ((k : ℝ) + 1) * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by ring
                _ = (k : ℝ) + 1 := by rw [hmul_inv, mul_one]
            have hlhs : (2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ n) = (2 : ℝ) ^ n - 1 := by
              rw [mul_sub, mul_one, hmul_inv]
            rwa [hlhs, hrhs] at hlt
          have h4 : 2 ^ n < k + 2 := by
            have : ((2 ^ n : ℕ) : ℝ) < ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
            exact_mod_cast this
          have hk_eq : k = 2 ^ n - 1 := by omega
          rw [hk_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · have h1 : unitAngle z - unitAngle w < -1 + (1 / 2 : ℝ) ^ n := by
            linarith [(abs_lt.mp hlo).2]
          have h2 : unitAngle z < (1 / 2 : ℝ) ^ n := by
            linarith [(unitAngle_mem_Ico w).2]
          have hz_lo : (k : ℝ) * (1 / 2 : ℝ) ^ n ≤ unitAngle z := hz.2.2.2.1
          have h3 : (k : ℝ) * (1 / 2 : ℝ) ^ n < 1 * (1 / 2 : ℝ) ^ n := by
            simpa only [one_mul] using hz_lo.trans_lt h2
          have h4 : (k : ℝ) < 1 :=
            lt_of_mul_lt_mul_right h3 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)
          have h5 : k < 1 := by exact_mod_cast h4
          have hk_eq : k = 0 := by omega
          rw [hk_eq]
          exact Finset.mem_insert_self _ _
    exact Finset.mem_biUnion.mpr ⟨n, hn_mem, Finset.mem_image.mpr ⟨k, hk_mem, rfl⟩⟩

private lemma integrableOn_weighted_norm_sq {a : ℝ} (f : BidiscWeightedBergmanSpace 2 a) :
    IntegrableOn
      (fun w : ℂ × ℂ ↦ ‖f w‖ ^ (2 : ℝ) * ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a))
      bidisc volume := by
  have hi := f.integrable_norm_rpow
  rw [weightedBidiscMeasure_def] at hi
  have hmeas_w : Measurable
      (fun w : ℂ × ℂ ↦ ENNReal.ofReal ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a)) :=
    (((continuous_const.sub (continuous_norm.comp continuous_fst |>.pow 2)).measurable.pow_const
      a).mul ((continuous_const.sub
        (continuous_norm.comp continuous_snd |>.pow 2)).measurable.pow_const a)).ennreal_ofReal
  have hi2 : Integrable
      (fun w : ℂ × ℂ ↦ ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a) • (‖f w‖ ^ (2 : ℝ)))
      bidiscAreaMeasure := by
    have h := (integrable_withDensity_iff_integrable_smul₀' hmeas_w.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hi
    refine h.congr (ae_mem_bidisc_bidiscAreaMeasure.mono fun w hw ↦ ?_)
    rw [mem_bidisc_iff] at hw
    have hp1 : 0 ≤ (1 - ‖w.1‖ ^ 2) ^ a := Real.rpow_nonneg (by nlinarith [norm_nonneg w.1]) _
    have hp2 : 0 ≤ (1 - ‖w.2‖ ^ 2) ^ a := Real.rpow_nonneg (by nlinarith [norm_nonneg w.2]) _
    simp [ENNReal.toReal_ofReal (mul_nonneg hp1 hp2)]
  rw [bidiscAreaMeasure_eq_smul_volume] at hi2
  have hne : ENNReal.ofReal (Real.pi⁻¹ * Real.pi⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hi3 := (integrable_smul_measure hne ENNReal.ofReal_ne_top).mp hi2
  exact hi3.congr (Eventually.of_forall fun w ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

private lemma measurable_bergman_norm_sq {a : ℝ} (f : BidiscWeightedBergmanSpace 2 a) :
    Measurable (fun w : ℂ × ℂ ↦ ENNReal.ofReal (‖f w‖ ^ 2)) := by
  classical
  have hf_eq : (f : ℂ × ℂ → ℂ) = bidisc.indicator f := by
    funext w
    by_cases hw : w ∈ bidisc
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw, f.eq_zero_of_notMem hw]
  have hf_meas : Measurable (f : ℂ × ℂ → ℂ) := by
    rw [hf_eq]
    have hm := f.continuousOn.measurable_piecewise (g := 0) continuousOn_const measurableSet_bidisc
    rwa [piecewise_eq_indicator] at hm
  exact ((hf_meas.norm).pow_const 2).ennreal_ofReal

private lemma lintegral_weightedBidiscMeasure_eq_setLIntegral {a : ℝ}
    (f : BidiscWeightedBergmanSpace 2 a) {E : Set (ℂ × ℂ)} (hE : MeasurableSet E)
    (hE_sub : E ⊆ bidisc) :
    ∫⁻ w in E, ENNReal.ofReal (‖f w‖ ^ 2) ∂weightedBidiscMeasure a =
      ENNReal.ofReal (Real.pi⁻¹ * Real.pi⁻¹) *
        ∫⁻ w in E,
          ENNReal.ofReal (‖f w‖ ^ 2 * ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a)) := by
  have hmeas_w : Measurable
      (fun w : ℂ × ℂ ↦ ENNReal.ofReal ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a)) :=
    (((continuous_const.sub (continuous_norm.comp continuous_fst |>.pow 2)).measurable.pow_const
      a).mul ((continuous_const.sub
        (continuous_norm.comp continuous_snd |>.pow 2)).measurable.pow_const a)).ennreal_ofReal
  rw [weightedBidiscMeasure_def, ← lintegral_indicator hE,
    lintegral_withDensity_eq_lintegral_mul _ hmeas_w
      ((measurable_bergman_norm_sq f).indicator hE),
    bidiscAreaMeasure_eq_smul_volume, lintegral_smul_measure, smul_eq_mul]
  congr 1
  have hind : (fun x : ℂ × ℂ ↦
      ENNReal.ofReal ((1 - ‖x.1‖ ^ 2) ^ a * (1 - ‖x.2‖ ^ 2) ^ a)) *
        E.indicator (fun w ↦ ENNReal.ofReal (‖f w‖ ^ 2)) =
      E.indicator (fun w ↦
        ENNReal.ofReal ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a) *
          ENNReal.ofReal (‖f w‖ ^ 2)) := by
    funext x
    by_cases hx : x ∈ E <;> simp [hx]
  rw [hind, setLIntegral_indicator hE, inter_eq_left.mpr hE_sub]
  refine setLIntegral_congr_fun hE fun w hw ↦ ?_
  have hwB := mem_bidisc_iff.mp (hE_sub hw)
  have hp1 : 0 ≤ (1 - ‖w.1‖ ^ 2) ^ a := Real.rpow_nonneg (by nlinarith [norm_nonneg w.1]) a
  have hp2 : 0 ≤ (1 - ‖w.2‖ ^ 2) ^ a := Real.rpow_nonneg (by nlinarith [norm_nonneg w.2]) a
  rw [mul_comm, ← ENNReal.ofReal_mul (sq_nonneg ‖f w‖)]

/-- Exact Lebesgue `L²` integral identity for `f : BidiscWeightedBergmanSpace 2 a` with respect to
`Complex.weightedBidiscMeasure a`. -/
theorem lintegral_weightedBidiscMeasure_norm_sq (a : ℝ) (f : BidiscWeightedBergmanSpace 2 a) :
    ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂weightedBidiscMeasure a = ENNReal.ofReal (‖f‖ ^ 2) := by
  have h1 := f.norm_rpow_eq_integral
  have h2 : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ (2 : ℕ) := fun x ↦ Real.rpow_two x
  simp only [h2] at h1
  rw [h1, ofReal_integral_eq_lintegral_ofReal
    (f.integrable_norm_rpow.congr (Eventually.of_forall fun _ ↦ h2 _))
    (Eventually.of_forall fun _ ↦ sq_nonneg _)]

/-- **Bidisc Carleson measure embedding theorem** (Hastings 1975): if a measure `μ` concentrated on
`Complex.bidisc` satisfies the Carleson box condition
`μ (bidiscCarlesonBox ζ δ) ≤ C * weightedBidiscMeasure a (bidiscCarlesonBox ζ δ)` for all
`ζ ∈ distinguishedBoundary` and `δ₁, δ₂ ∈ (0, 2)` (with `a > -1`, `C > 0`), then there exists a
constant `K > 0` depending only on `a` such that
`∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ ≤ ENNReal.ofReal (K * C * ‖f‖ ^ 2)` for every
`f : BidiscWeightedBergmanSpace 2 a`. -/
theorem lintegral_bidisc_le_of_carleson (a : ℝ) [Fact (-1 < a)] {μ : Measure (ℂ × ℂ)}
    (hμ_supp : ∀ᵐ z ∂μ, z ∈ bidisc) {C : ℝ} (hC : 0 < C)
    (hcarl : ∀ ζ ∈ distinguishedBoundary, ∀ δ : ℝ × ℝ,
      δ.1 ∈ Ioo (0 : ℝ) 2 → δ.2 ∈ Ioo (0 : ℝ) 2 →
        μ (bidiscCarlesonBox ζ δ) ≤
          ENNReal.ofReal C * weightedBidiscMeasure a (bidiscCarlesonBox ζ δ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : BidiscWeightedBergmanSpace 2 a,
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ ≤ ENNReal.ofReal (K * C * ‖f‖ ^ 2) := by
  have ha2 : 0 < a + 2 := by linarith [(Fact.out : -1 < a)]
  obtain ⟨_, c₂, _, hc₂, hbox_bounds⟩ := weightedBidiscMeasure_bidiscCarlesonBox_bounds a
  let ma : ℝ := min ((1 / 4 : ℝ) ^ a) ((5 / 2 : ℝ) ^ a)
  have hma_pos : 0 < ma :=
    lt_min (Real.rpow_pos_of_pos (by norm_num) a) (Real.rpow_pos_of_pos (by norm_num) a)
  let C₀ : ℝ := 256 * (ma ^ 2)⁻¹ * c₂ * (16 : ℝ) ^ (2 * (a + 2))
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨225 * C₀, by positivity, fun f ↦ ?_⟩
  let prodCell : (ℕ × ℕ) × (ℕ × ℕ) → Set (ℂ × ℂ) :=
    fun α ↦ whitneyCell α.1.1 α.1.2 ×ˢ whitneyCell α.2.1 α.2.2
  let enlargedProd : (ℕ × ℕ) × (ℕ × ℕ) → Set (ℂ × ℂ) :=
    fun α ↦ enlargedCell α.1.1 α.1.2 ×ˢ enlargedCell α.2.1 α.2.2
  have hprod_meas : ∀ α, MeasurableSet (prodCell α) := fun α ↦
    (measurableSet_whitneyCell α.1.1 α.1.2).prod (measurableSet_whitneyCell α.2.1 α.2.2)
  have hen_meas : ∀ α, MeasurableSet (enlargedProd α) := fun α ↦
    (measurableSet_enlargedCell α.1.1 α.1.2).prod (measurableSet_enlargedCell α.2.1 α.2.2)
  have hen_sub : ∀ α, enlargedProd α ⊆ bidisc := fun α ↦ by
    rw [bidisc_def]
    exact Set.prod_mono (enlargedCell_subset_ball α.1.1 α.1.2)
      (enlargedCell_subset_ball α.2.1 α.2.2)
  have hprod_disj : Pairwise (Function.onFun Disjoint prodCell) := by
    intro α β hαβ
    rw [Function.onFun, Set.disjoint_left]
    intro z hzα hzβ
    apply hαβ
    have h1 : α.1 = β.1 := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwiseDisjoint_whitneyCell hne) hzα.1 hzβ.1
    have h2 : α.2 = β.2 := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwiseDisjoint_whitneyCell hne) hzα.2 hzβ.2
    exact Prod.ext h1 h2
  have hprod_cov : (⋃ α, prodCell α) = bidisc := by
    ext z
    simp only [mem_iUnion, prodCell, mem_prod, bidisc_def]
    constructor
    · rintro ⟨α, h1, h2⟩; exact ⟨h1.1, h2.1⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨p₁, hp₁⟩ := mem_iUnion.mp (iUnion_whitneyCell.symm ▸ h1)
      obtain ⟨p₂, hp₂⟩ := mem_iUnion.mp (iUnion_whitneyCell.symm ▸ h2)
      exact ⟨(p₁, p₂), hp₁, hp₂⟩
  have hint_w : IntegrableOn
      (fun w : ℂ × ℂ ↦ ‖f w‖ ^ (2 : ℝ) * ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a))
      bidisc volume := integrableOn_weighted_norm_sq f
  have hcell_bound : ∀ α : (ℕ × ℕ) × (ℕ × ℕ),
      ∫⁻ z in prodCell α, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ ≤
        ENNReal.ofReal (C₀ * C) *
          ∫⁻ w in enlargedProd α, ENNReal.ofReal (‖f w‖ ^ 2) ∂weightedBidiscMeasure a := fun α ↦ by
    set n₁ := α.1.1
    set k₁ := α.1.2
    set n₂ := α.2.1
    set k₂ := α.2.2
    set r₁ : ℝ := (1 / 2 : ℝ) ^ (n₁ + 2)
    set r₂ : ℝ := (1 / 2 : ℝ) ^ (n₂ + 2)
    have hr₁ : 0 < r₁ := by positivity
    have hr₂ : 0 < r₂ := by positivity
    have h2n₁ : (0 : ℝ) < (1 / 2 : ℝ) ^ n₁ := by positivity
    have h2n₂ : (0 : ℝ) < (1 / 2 : ℝ) ^ n₂ := by positivity
    obtain ⟨ζ₁, hζ₁, δ₁, hδ₁, hδ₁_le, hsub₁⟩ := whitneyCell_subset_diskCarlesonBall n₁ k₁
    obtain ⟨ζ₂, hζ₂, δ₂, hδ₂, hδ₂_le, hsub₂⟩ := whitneyCell_subset_diskCarlesonBall n₂ k₂
    have hμ_cell : μ (prodCell α) ≤
        ENNReal.ofReal
          (C * c₂ * (16 : ℝ) ^ (2 * (a + 2)) *
            (((1 / 2 : ℝ) ^ n₁) ^ (a + 2) * ((1 / 2 : ℝ) ^ n₂) ^ (a + 2))) := by
      have hsub_box : prodCell α ⊆ bidiscCarlesonBox (ζ₁, ζ₂) (δ₁, δ₂) := by
        rw [bidiscCarlesonBox_def]
        exact Set.prod_mono hsub₁ hsub₂
      have hζ_mem : (ζ₁, ζ₂) ∈ distinguishedBoundary := by
        rw [mem_distinguishedBoundary_iff]; exact ⟨hζ₁, hζ₂⟩
      have hbox_hi := (hbox_bounds (ζ₁, ζ₂) hζ_mem (δ₁, δ₂) hδ₁ hδ₂).2
      have hδ1_pow : δ₁ ^ (a + 2) ≤ (16 : ℝ) ^ (a + 2) * ((1 / 2 : ℝ) ^ n₁) ^ (a + 2) := by
        rw [← Real.mul_rpow (by norm_num) h2n₁.le]
        exact Real.rpow_le_rpow hδ₁.1.le hδ₁_le ha2.le
      have hδ2_pow : δ₂ ^ (a + 2) ≤ (16 : ℝ) ^ (a + 2) * ((1 / 2 : ℝ) ^ n₂) ^ (a + 2) := by
        rw [← Real.mul_rpow (by norm_num) h2n₂.le]
        exact Real.rpow_le_rpow hδ₂.1.le hδ₂_le ha2.le
      have h16sq : (16 : ℝ) ^ (a + 2) * (16 : ℝ) ^ (a + 2) = (16 : ℝ) ^ (2 * (a + 2)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      calc μ (prodCell α)
          ≤ μ (bidiscCarlesonBox (ζ₁, ζ₂) (δ₁, δ₂)) := measure_mono hsub_box
        _ ≤ ENNReal.ofReal C * weightedBidiscMeasure a (bidiscCarlesonBox (ζ₁, ζ₂) (δ₁, δ₂)) :=
            hcarl (ζ₁, ζ₂) hζ_mem (δ₁, δ₂) hδ₁ hδ₂
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal (c₂ * (δ₁ ^ (a + 2) * δ₂ ^ (a + 2))) :=
            mul_le_mul_of_nonneg_left hbox_hi zero_le
        _ = ENNReal.ofReal (C * c₂ * (δ₁ ^ (a + 2) * δ₂ ^ (a + 2))) := by
            rw [← ENNReal.ofReal_mul hC.le]; congr 1; ring
        _ ≤ ENNReal.ofReal (C * c₂ * (16 : ℝ) ^ (2 * (a + 2)) *
              (((1 / 2 : ℝ) ^ n₁) ^ (a + 2) * ((1 / 2 : ℝ) ^ n₂) ^ (a + 2))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hprod_le : δ₁ ^ (a + 2) * δ₂ ^ (a + 2) ≤
                (16 : ℝ) ^ (2 * (a + 2)) *
                  (((1 / 2 : ℝ) ^ n₁) ^ (a + 2) * ((1 / 2 : ℝ) ^ n₂) ^ (a + 2)) := by
              have h := mul_le_mul hδ1_pow hδ2_pow (Real.rpow_nonneg hδ₂.1.le _) (by positivity)
              calc δ₁ ^ (a + 2) * δ₂ ^ (a + 2)
                  ≤ (16 : ℝ) ^ (a + 2) * ((1 / 2 : ℝ) ^ n₁) ^ (a + 2) *
                      ((16 : ℝ) ^ (a + 2) * ((1 / 2 : ℝ) ^ n₂) ^ (a + 2)) := h
                _ = ((16 : ℝ) ^ (a + 2) * (16 : ℝ) ^ (a + 2)) *
                      (((1 / 2 : ℝ) ^ n₁) ^ (a + 2) * ((1 / 2 : ℝ) ^ n₂) ^ (a + 2)) := by ring
                _ = (16 : ℝ) ^ (2 * (a + 2)) *
                      (((1 / 2 : ℝ) ^ n₁) ^ (a + 2) * ((1 / 2 : ℝ) ^ n₂) ^ (a + 2)) := by
                    rw [h16sq]
            rw [mul_assoc (C * c₂)]
            exact mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hC.le hc₂.le)
    let Mscale : ℝ :=
      256 * (ma ^ 2)⁻¹ * (((1 / 2 : ℝ) ^ n₁) ^ (a + 2) * ((1 / 2 : ℝ) ^ n₂) ^ (a + 2))⁻¹
    have hMscale_nn : 0 ≤ Mscale := by positivity
    have hpt : ∀ z ∈ prodCell α,
        ENNReal.ofReal (‖f z‖ ^ 2) ≤
          ENNReal.ofReal Mscale *
            ∫⁻ w in enlargedProd α, ENNReal.ofReal (‖f w‖ ^ 2) ∂weightedBidiscMeasure a := by
      intro z hz
      have hball_sub_en : ball z.1 r₁ ×ˢ ball z.2 r₂ ⊆ enlargedProd α :=
        Set.prod_mono (subset_biUnion_of_mem (u := fun x ↦ ball x r₁) hz.1)
          (subset_biUnion_of_mem (u := fun x ↦ ball x r₂) hz.2)
      have hball_sub_B : ball z.1 r₁ ×ˢ ball z.2 r₂ ⊆ bidisc :=
        hball_sub_en.trans (hen_sub α)
      have hwt_lb : ∀ w ∈ ball z.1 r₁ ×ˢ ball z.2 r₂,
          ma ^ 2 * (((1 / 2 : ℝ) ^ n₁) ^ a * ((1 / 2 : ℝ) ^ n₂) ^ a) ≤
            (1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a := fun w hw ↦ by
        have hp1 := ball_whitney_props hz.1 hw.1
        have hp2 := ball_whitney_props hz.2 hw.2
        have h1 : ma * ((1 / 2 : ℝ) ^ n₁) ^ a ≤ (1 - ‖w.1‖ ^ 2) ^ a := by
          by_cases ha : 0 ≤ a
          · calc ma * ((1 / 2 : ℝ) ^ n₁) ^ a
                ≤ (1 / 4 : ℝ) ^ a * ((1 / 2 : ℝ) ^ n₁) ^ a :=
                  mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg h2n₁.le a)
              _ = ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n₁) ^ a := by
                  rw [← Real.mul_rpow (by norm_num) h2n₁.le]
              _ ≤ (1 - ‖w.1‖ ^ 2) ^ a := Real.rpow_le_rpow (by positivity) hp1.2.2.1.le ha
          · push Not at ha
            calc ma * ((1 / 2 : ℝ) ^ n₁) ^ a
                ≤ (5 / 2 : ℝ) ^ a * ((1 / 2 : ℝ) ^ n₁) ^ a :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg h2n₁.le a)
              _ = ((5 / 2 : ℝ) * (1 / 2 : ℝ) ^ n₁) ^ a := by
                  rw [← Real.mul_rpow (by norm_num) h2n₁.le]
              _ ≤ (1 - ‖w.1‖ ^ 2) ^ a :=
                  Real.rpow_le_rpow_of_nonpos (by linarith [hp1.2.2.1,
                    show (0 : ℝ) < (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n₁ by positivity])
                    hp1.2.2.2.le ha.le
        have h2 : ma * ((1 / 2 : ℝ) ^ n₂) ^ a ≤ (1 - ‖w.2‖ ^ 2) ^ a := by
          by_cases ha : 0 ≤ a
          · calc ma * ((1 / 2 : ℝ) ^ n₂) ^ a
                ≤ (1 / 4 : ℝ) ^ a * ((1 / 2 : ℝ) ^ n₂) ^ a :=
                  mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg h2n₂.le a)
              _ = ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n₂) ^ a := by
                  rw [← Real.mul_rpow (by norm_num) h2n₂.le]
              _ ≤ (1 - ‖w.2‖ ^ 2) ^ a := Real.rpow_le_rpow (by positivity) hp2.2.2.1.le ha
          · push Not at ha
            calc ma * ((1 / 2 : ℝ) ^ n₂) ^ a
                ≤ (5 / 2 : ℝ) ^ a * ((1 / 2 : ℝ) ^ n₂) ^ a :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg h2n₂.le a)
              _ = ((5 / 2 : ℝ) * (1 / 2 : ℝ) ^ n₂) ^ a := by
                  rw [← Real.mul_rpow (by norm_num) h2n₂.le]
              _ ≤ (1 - ‖w.2‖ ^ 2) ^ a :=
                  Real.rpow_le_rpow_of_nonpos (by linarith [hp2.2.2.1,
                    show (0 : ℝ) < (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n₂ by positivity])
                    hp2.2.2.2.le ha.le
        have hm := mul_le_mul h1 h2
          (mul_nonneg hma_pos.le (Real.rpow_nonneg h2n₂.le a))
          (Real.rpow_nonneg (by linarith [hp1.2.2.1,
            show (0 : ℝ) < (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n₁ by positivity]) a)
        calc ma ^ 2 * (((1 / 2 : ℝ) ^ n₁) ^ a * ((1 / 2 : ℝ) ^ n₂) ^ a)
            = (ma * ((1 / 2 : ℝ) ^ n₁) ^ a) * (ma * ((1 / 2 : ℝ) ^ n₂) ^ a) := by ring
          _ ≤ (1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a := hm
      let wlo : ℝ := ma ^ 2 * (((1 / 2 : ℝ) ^ n₁) ^ a * ((1 / 2 : ℝ) ^ n₂) ^ a)
      have hwlo_pos : 0 < wlo := by positivity
      have hpt_w : ∀ w ∈ ball z.1 r₁ ×ˢ ball z.2 r₂,
          ‖f w‖ ^ (2 : ℝ) ≤
            wlo⁻¹ * (‖f w‖ ^ (2 : ℝ) * ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a)) := by
        intro w hw
        have h1 := mul_le_mul_of_nonneg_left (hwt_lb w hw)
          (Real.rpow_nonneg (norm_nonneg (f w)) (2 : ℝ))
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hwlo_pos).le
        have h3 : wlo⁻¹ * (‖f w‖ ^ (2 : ℝ) * wlo) = ‖f w‖ ^ (2 : ℝ) := by
          rw [mul_left_comm, inv_mul_cancel₀ hwlo_pos.ne', mul_one]
        rwa [h3] at h2
      have hint_ball : IntegrableOn (fun w : ℂ × ℂ ↦ ‖f w‖ ^ (2 : ℝ))
          (ball z.1 r₁ ×ˢ ball z.2 r₂) volume := by
        refine Integrable.mono' ((hint_w.mono_set hball_sub_B).const_mul wlo⁻¹) ?_ ?_
        · exact ContinuousOn.aestronglyMeasurable
            ((f.continuousOn.mono hball_sub_B).norm.rpow_const fun _ _ ↦ Or.inr (by norm_num))
            (isOpen_ball.prod isOpen_ball).measurableSet
        · filter_upwards [ae_restrict_mem (isOpen_ball.prod isOpen_ball).measurableSet] with w hw
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact hpt_w w hw
      have hmvp := norm_rpow_le_bidisc_average_of_differentiableOn (by norm_num : (1 : ℝ) ≤ 2)
        hr₁ hr₂ (f.differentiableOn.mono hball_sub_B) hint_ball
      have hpow_nat : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ (2 : ℕ) := fun x ↦ Real.rpow_two x
      have hint_le : ∫ w in ball z.1 r₁ ×ˢ ball z.2 r₂, ‖f w‖ ^ (2 : ℝ) ≤
          wlo⁻¹ * ∫ w in enlargedProd α,
            ‖f w‖ ^ (2 : ℝ) * ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a) := by
        have h1 : ∫ w in ball z.1 r₁ ×ˢ ball z.2 r₂, ‖f w‖ ^ (2 : ℝ) ≤
            wlo⁻¹ * ∫ w in ball z.1 r₁ ×ˢ ball z.2 r₂,
              ‖f w‖ ^ (2 : ℝ) * ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a) := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on hint_ball ((hint_w.mono_set hball_sub_B).const_mul wlo⁻¹)
            (isOpen_ball.prod isOpen_ball).measurableSet hpt_w
        have h2 : ∫ w in ball z.1 r₁ ×ˢ ball z.2 r₂,
              ‖f w‖ ^ (2 : ℝ) * ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a) ≤
            ∫ w in enlargedProd α,
              ‖f w‖ ^ (2 : ℝ) * ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a) := by
          refine setIntegral_mono_set (hint_w.mono_set (hen_sub α)) ?_
            (ae_of_all _ fun _ hx ↦ hball_sub_en hx)
          filter_upwards [ae_restrict_mem (hen_meas α)] with w hw
          have hwB := mem_bidisc_iff.mp (hen_sub α hw)
          exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (mul_nonneg (Real.rpow_nonneg (by nlinarith [norm_nonneg w.1]) _)
              (Real.rpow_nonneg (by nlinarith [norm_nonneg w.2]) _))
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hwlo_pos).le)
      have hcoeff_eq :
          (Real.pi * r₁ ^ 2 * (Real.pi * r₂ ^ 2))⁻¹ * wlo⁻¹ =
            Mscale * (Real.pi⁻¹ * Real.pi⁻¹) := by
        have hr1sq : r₁ ^ 2 = (1 / 16 : ℝ) * ((1 / 2 : ℝ) ^ n₁) ^ 2 := by
          dsimp only [r₁]; rw [pow_succ, pow_succ]; ring
        have hr2sq : r₂ ^ 2 = (1 / 16 : ℝ) * ((1 / 2 : ℝ) ^ n₂) ^ 2 := by
          dsimp only [r₂]; rw [pow_succ, pow_succ]; ring
        have hadd1 : ((1 / 2 : ℝ) ^ n₁) ^ 2 * ((1 / 2 : ℝ) ^ n₁) ^ a =
            ((1 / 2 : ℝ) ^ n₁) ^ (a + 2) := by
          rw [Real.rpow_add h2n₁, Real.rpow_two, mul_comm]
        have hadd2 : ((1 / 2 : ℝ) ^ n₂) ^ 2 * ((1 / 2 : ℝ) ^ n₂) ^ a =
            ((1 / 2 : ℝ) ^ n₂) ^ (a + 2) := by
          rw [Real.rpow_add h2n₂, Real.rpow_two, mul_comm]
        dsimp only [Mscale, wlo]
        rw [hr1sq, hr2sq]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hma : ma ≠ 0 := hma_pos.ne'
        have h1ane : ((1 / 2 : ℝ) ^ n₁) ^ a ≠ 0 := (Real.rpow_pos_of_pos h2n₁ _).ne'
        have h2ane : ((1 / 2 : ℝ) ^ n₂) ^ a ≠ 0 := (Real.rpow_pos_of_pos h2n₂ _).ne'
        rw [← hadd1, ← hadd2]
        field_simp [hpi, hma, h1ane, h2ane, h2n₁.ne', h2n₂.ne']
        ring
      have hreal_bound : ‖f z‖ ^ 2 ≤
          Mscale * ((Real.pi⁻¹ * Real.pi⁻¹) *
            ∫ w in enlargedProd α,
              ‖f w‖ ^ 2 * ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a)) := by
        have h1 : ‖f z‖ ^ (2 : ℝ) ≤
            (Real.pi * r₁ ^ 2 * (Real.pi * r₂ ^ 2))⁻¹ *
              (wlo⁻¹ * ∫ w in enlargedProd α,
                ‖f w‖ ^ (2 : ℝ) * ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a)) :=
          hmvp.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))
        rw [← mul_assoc, hcoeff_eq, mul_assoc] at h1
        simpa only [hpow_nat] using h1
      have hint_en_eq :
          ENNReal.ofReal
            (∫ w in enlargedProd α,
              ‖f w‖ ^ 2 * ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a)) =
          ∫⁻ w in enlargedProd α,
            ENNReal.ofReal (‖f w‖ ^ 2 * ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a)) := by
        refine ofReal_integral_eq_lintegral_ofReal ?_ ?_
        · exact (hint_w.mono_set (hen_sub α)).congr
            (Eventually.of_forall fun w ↦ by simp only [hpow_nat])
        · filter_upwards [ae_restrict_mem (hen_meas α)] with w hw
          have hwB := mem_bidisc_iff.mp (hen_sub α hw)
          exact mul_nonneg (sq_nonneg _)
            (mul_nonneg (Real.rpow_nonneg (by nlinarith [norm_nonneg w.1]) _)
              (Real.rpow_nonneg (by nlinarith [norm_nonneg w.2]) _))
      calc ENNReal.ofReal (‖f z‖ ^ 2)
          ≤ ENNReal.ofReal (Mscale * ((Real.pi⁻¹ * Real.pi⁻¹) *
              ∫ w in enlargedProd α,
                ‖f w‖ ^ 2 * ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a))) :=
            ENNReal.ofReal_le_ofReal hreal_bound
        _ = ENNReal.ofReal Mscale *
              (ENNReal.ofReal (Real.pi⁻¹ * Real.pi⁻¹) *
                ∫⁻ w in enlargedProd α,
                  ENNReal.ofReal
                    (‖f w‖ ^ 2 * ((1 - ‖w.1‖ ^ 2) ^ a * (1 - ‖w.2‖ ^ 2) ^ a))) := by
            rw [ENNReal.ofReal_mul hMscale_nn,
              ENNReal.ofReal_mul (mul_nonneg (inv_pos.mpr Real.pi_pos).le
                (inv_pos.mpr Real.pi_pos).le),
              hint_en_eq]
        _ = ENNReal.ofReal Mscale *
              ∫⁻ w in enlargedProd α, ENNReal.ofReal (‖f w‖ ^ 2) ∂weightedBidiscMeasure a := by
            rw [lintegral_weightedBidiscMeasure_eq_setLIntegral f (hen_meas α) (hen_sub α)]
    have hprod_cancel :
        ENNReal.ofReal Mscale *
            ENNReal.ofReal
              (C * c₂ * (16 : ℝ) ^ (2 * (a + 2)) *
                (((1 / 2 : ℝ) ^ n₁) ^ (a + 2) * ((1 / 2 : ℝ) ^ n₂) ^ (a + 2))) =
          ENNReal.ofReal (C₀ * C) := by
      rw [← ENNReal.ofReal_mul hMscale_nn]
      congr 1
      dsimp only [Mscale, C₀]
      have hne : ((1 / 2 : ℝ) ^ n₁) ^ (a + 2) * ((1 / 2 : ℝ) ^ n₂) ^ (a + 2) ≠ 0 :=
        (mul_pos (Real.rpow_pos_of_pos h2n₁ _) (Real.rpow_pos_of_pos h2n₂ _)).ne'
      field_simp [hne]
    calc ∫⁻ z in prodCell α, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ
        ≤ ∫⁻ _ in prodCell α,
            (ENNReal.ofReal Mscale *
              ∫⁻ w in enlargedProd α, ENNReal.ofReal (‖f w‖ ^ 2) ∂weightedBidiscMeasure a) ∂μ :=
          setLIntegral_mono' (hprod_meas α) hpt
      _ = (ENNReal.ofReal Mscale *
            ∫⁻ w in enlargedProd α, ENNReal.ofReal (‖f w‖ ^ 2) ∂weightedBidiscMeasure a) *
            μ (prodCell α) := setLIntegral_const _ _
      _ = (ENNReal.ofReal Mscale * μ (prodCell α)) *
            ∫⁻ w in enlargedProd α, ENNReal.ofReal (‖f w‖ ^ 2) ∂weightedBidiscMeasure a := by
          ring
      _ ≤ (ENNReal.ofReal Mscale *
            ENNReal.ofReal
              (C * c₂ * (16 : ℝ) ^ (2 * (a + 2)) *
                (((1 / 2 : ℝ) ^ n₁) ^ (a + 2) * ((1 / 2 : ℝ) ^ n₂) ^ (a + 2)))) *
            ∫⁻ w in enlargedProd α, ENNReal.ofReal (‖f w‖ ^ 2) ∂weightedBidiscMeasure a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_cell zero_le) zero_le
      _ = ENNReal.ofReal (C₀ * C) *
            ∫⁻ w in enlargedProd α, ENNReal.ofReal (‖f w‖ ^ 2) ∂weightedBidiscMeasure a := by
          rw [hprod_cancel]
  have hoverlap :
      ∑' α : (ℕ × ℕ) × (ℕ × ℕ),
        ∫⁻ w in enlargedProd α, ENNReal.ofReal (‖f w‖ ^ 2) ∂weightedBidiscMeasure a ≤
      225 * ∫⁻ w, ENNReal.ofReal (‖f w‖ ^ 2) ∂weightedBidiscMeasure a := by
    have htsum_eq :
        ∑' α : (ℕ × ℕ) × (ℕ × ℕ),
          ∫⁻ w in enlargedProd α, ENNReal.ofReal (‖f w‖ ^ 2) ∂weightedBidiscMeasure a =
        ∫⁻ w, ∑' α : (ℕ × ℕ) × (ℕ × ℕ),
          (enlargedProd α).indicator (fun w ↦ ENNReal.ofReal (‖f w‖ ^ 2)) w
          ∂weightedBidiscMeasure a := by
      simp_rw [← lintegral_indicator (hen_meas _)]
      exact (lintegral_tsum fun α ↦
        ((measurable_bergman_norm_sq f).indicator (hen_meas α)).aemeasurable).symm
    rw [htsum_eq, ← lintegral_const_mul _ (measurable_bergman_norm_sq f)]
    refine lintegral_mono_ae ((ae_mem_bidisc_weightedBidiscMeasure a).mono fun w hw ↦ ?_)
    rw [mem_bidisc_iff] at hw
    obtain ⟨S₁, hS₁_card, hS₁_mem⟩ :=
      exists_finset_enlargedCell_card_le w.1 (mem_ball_zero_iff.mpr hw.1)
    obtain ⟨S₂, hS₂_card, hS₂_mem⟩ :=
      exists_finset_enlargedCell_card_le w.2 (mem_ball_zero_iff.mpr hw.2)
    let S : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := S₁ ×ˢ S₂
    have hS_sum :
        ∑' α : (ℕ × ℕ) × (ℕ × ℕ),
          (enlargedProd α).indicator (fun w ↦ ENNReal.ofReal (‖f w‖ ^ 2)) w =
        ∑ α ∈ S, (enlargedProd α).indicator (fun w ↦ ENNReal.ofReal (‖f w‖ ^ 2)) w := by
      refine tsum_eq_sum fun α hα ↦ ?_
      have hnot : w ∉ enlargedProd α := fun hwα ↦
        hα (Finset.mem_product.mpr ⟨hS₁_mem α.1 hwα.1, hS₂_mem α.2 hwα.2⟩)
      exact indicator_of_notMem hnot _
    rw [hS_sum]
    calc ∑ α ∈ S, (enlargedProd α).indicator (fun w ↦ ENNReal.ofReal (‖f w‖ ^ 2)) w
        ≤ ∑ _α ∈ S, ENNReal.ofReal (‖f w‖ ^ 2) :=
          Finset.sum_le_sum fun α _ ↦ indicator_le_self _ _ _
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (‖f w‖ ^ 2) := by simp
      _ ≤ 225 * ENNReal.ofReal (‖f w‖ ^ 2) := by
          gcongr
          have hcard : S.card ≤ 225 := by
            dsimp only [S]
            rw [Finset.card_product]
            exact (Nat.mul_le_mul hS₁_card hS₂_card).trans (by norm_num)
          exact_mod_cast hcard
  calc ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ
      = ∫⁻ z in bidisc, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ := by
        rw [Measure.restrict_eq_self_of_ae_mem hμ_supp]
    _ = ∫⁻ z in ⋃ α, prodCell α, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ := by rw [hprod_cov]
    _ = ∑' α, ∫⁻ z in prodCell α, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ :=
        lintegral_iUnion hprod_meas hprod_disj _
    _ ≤ ∑' α, ENNReal.ofReal (C₀ * C) *
          ∫⁻ w in enlargedProd α, ENNReal.ofReal (‖f w‖ ^ 2) ∂weightedBidiscMeasure a :=
        tsum_le_tsum hcell_bound
    _ = ENNReal.ofReal (C₀ * C) *
          ∑' α, ∫⁻ w in enlargedProd α, ENNReal.ofReal (‖f w‖ ^ 2) ∂weightedBidiscMeasure a :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (C₀ * C) *
          (225 * ∫⁻ w, ENNReal.ofReal (‖f w‖ ^ 2) ∂weightedBidiscMeasure a) :=
        mul_le_mul_of_nonneg_left hoverlap zero_le
    _ = ENNReal.ofReal (225 * C₀ * C * ‖f‖ ^ 2) := by
        rw [lintegral_weightedBidiscMeasure_norm_sq a f,
          show (225 : ℝ≥0∞) = ENNReal.ofReal 225 by norm_num,
          ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hC₀_pos.le hC.le),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end CarlesonEmbedding

end Complex
