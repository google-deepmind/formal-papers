module

public import PaperLib.Analysis.Complex.BekolleBonami.Geometry
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Isometry
public import TauCeti.Analysis.Complex.Poisson.Integral

import PaperLib.Analysis.HarmonicAnalysis.CarlesonMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.AddCircle
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# Carleson Sequences and Poisson $L^2$ Embedding

Discrete Carleson measure theory and quantitative $L^2$ Poisson trace embedding on `ball (0 : ℂ) 1`.

## Main declarations

* `Complex.IsCarlesonSeqWith`, `Complex.IsCarlesonSeq`, `Complex.carlesonCountingMeasure`,
  `Complex.isCarlesonSeqWith_iff_summable_tsum_le`: `ℝ≥0∞`-guarded pseudo-hyperbolic series
  Carleson predicates (with real `Summable`/`tsum` form) and weighted Dirac measure
  $\mu_Z = \sum_n (1 - |z_n|^2)\delta_{z_n}$.
* `Complex.IsCarlesonSeqWith.carlesonCountingMeasure_carlesonSquare_le`,
  `Complex.isCarlesonSeqWith_of_carlesonSquare_bound`,
  `Complex.isCarlesonSeq_iff_carlesonSquare_bound`,
  `Complex.IsCarlesonSeqWith.finite_mem_carlesonTopHalf`,
  `Complex.IsCarlesonSeqWith.card_mem_carlesonTopHalf_le`,
  `Complex.IsCarlesonSeqWith.moebius`, `Complex.IsCarlesonSeqWith.unitDiscMoebius`:
  Carleson square equivalence, finite multiplicity on `1 / 2`-top halves, and Möbius invariance.
* `Complex.planarPoissonIntegral_rescale`,
  `Complex.tsum_planarPoissonIntegral_sq_le_of_carlesonSquare_bound`,
  `Complex.IsCarlesonSeqWith.tsum_planarPoissonIntegral_sq_le`,
  `Complex.IsCarlesonSeqWith.tsum_planarPoissonIntegral_rescale_sq_le`:
  quantitative Carleson $L^2$ Poisson trace embedding and rescaled-disc corollary.
* `Complex.not_isCarlesonSeq_const_zero`: negative non-vacuity witness.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Carleson Sequences, Counting Measure, and Carleson Square Equivalence -/

section CarlesonSequences

/-- A sequence `z : ℕ → ℂ` in `Metric.ball (0 : ℂ) 1` satisfies the *Carleson condition with
constant `M`* (`0 ≤ M`) if `∑' n, ENNReal.ofReal (1 - ρ(w, z_n)^2) ≤ ENNReal.ofReal M` for every
`w ∈ Metric.ball (0 : ℂ) 1`. -/
def IsCarlesonSeqWith (M : ℝ) (z : ℕ → ℂ) : Prop :=
  0 ≤ M ∧ (∀ n : ℕ, z n ∈ ball (0 : ℂ) 1) ∧
    ∀ w ∈ ball (0 : ℂ) 1,
      (∑' n : ℕ, ENNReal.ofReal (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2)) ≤
        ENNReal.ofReal M

lemma isCarlesonSeqWith_def (M : ℝ) (z : ℕ → ℂ) :
    IsCarlesonSeqWith M z = (0 ≤ M ∧ (∀ n : ℕ, z n ∈ ball (0 : ℂ) 1) ∧
      ∀ w ∈ ball (0 : ℂ) 1,
        (∑' n : ℕ, ENNReal.ofReal (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2)) ≤
          ENNReal.ofReal M) := rfl

@[simp, grind =]
lemma isCarlesonSeqWith_iff {M : ℝ} {z : ℕ → ℂ} :
    IsCarlesonSeqWith M z ↔ 0 ≤ M ∧ (∀ n : ℕ, z n ∈ ball (0 : ℂ) 1) ∧
      ∀ w ∈ ball (0 : ℂ) 1,
        (∑' n : ℕ, ENNReal.ofReal (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2)) ≤
          ENNReal.ofReal M := Iff.rfl

/-- A sequence `z : ℕ → ℂ` in `Metric.ball (0 : ℂ) 1` is a *Carleson sequence* if it satisfies
`IsCarlesonSeqWith M z` for some finite constant `M : ℝ`. -/
def IsCarlesonSeq (z : ℕ → ℂ) : Prop := ∃ M : ℝ, IsCarlesonSeqWith M z

lemma isCarlesonSeq_def (z : ℕ → ℂ) : IsCarlesonSeq z = ∃ M : ℝ, IsCarlesonSeqWith M z := rfl

@[simp, grind =]
lemma isCarlesonSeq_iff {z : ℕ → ℂ} : IsCarlesonSeq z ↔ ∃ M : ℝ, IsCarlesonSeqWith M z := Iff.rfl

/-- Monotonicity of `IsCarlesonSeqWith` in the constant `M₁ ≤ M₂`. -/
lemma IsCarlesonSeqWith.mono {M₁ M₂ : ℝ} {z : ℕ → ℂ} (hz : IsCarlesonSeqWith M₁ z)
    (hM : M₁ ≤ M₂) : IsCarlesonSeqWith M₂ z :=
  ⟨hz.1.trans hM, hz.2.1, fun w hw ↦ (hz.2.2 w hw).trans (ENNReal.ofReal_le_ofReal hM)⟩

/-- Every sequence satisfying `IsCarlesonSeqWith M z` satisfies `IsCarlesonSeq z`. -/
lemma IsCarlesonSeqWith.isCarlesonSeq {M : ℝ} {z : ℕ → ℂ} (hz : IsCarlesonSeqWith M z) :
    IsCarlesonSeq z := ⟨M, hz⟩

private lemma one_sub_pseudoHyperbolicExpr_sq_nonneg {w u : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hu : u ∈ ball (0 : ℂ) 1) :
    0 ≤ 1 - TauCeti.pseudoHyperbolicExpr w u ^ 2 :=
  sub_nonneg.mpr <| sq_le_one_iff₀ (TauCeti.pseudoHyperbolicExpr_nonneg w u) |>.mpr
    (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hw hu).le

/-- Real `Summable` and `tsum` characterization of `IsCarlesonSeqWith`. -/
theorem isCarlesonSeqWith_iff_summable_tsum_le {M : ℝ} {z : ℕ → ℂ} :
    IsCarlesonSeqWith M z ↔ 0 ≤ M ∧ (∀ n : ℕ, z n ∈ ball (0 : ℂ) 1) ∧
      ∀ w ∈ ball (0 : ℂ) 1,
        Summable (fun n : ℕ ↦ 1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2) ∧
          (∑' n : ℕ, (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2)) ≤ M := by
  refine ⟨fun ⟨hM, hz, hts⟩ ↦ ⟨hM, hz, fun w hw ↦ ?_⟩, fun ⟨hM, hz, hts⟩ ↦ ⟨hM, hz, fun w hw ↦ ?_⟩⟩
  · have hnn := fun n ↦ one_sub_pseudoHyperbolicExpr_sq_nonneg hw (hz n)
    have hsum : Summable (fun n ↦ 1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2) :=
      summable_of_sum_le hnn (c := M) fun s ↦ (ENNReal.ofReal_le_ofReal_iff hM).mp <| by
        rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hnn n]
        exact (_root_.sum_le_tsum s).trans (hts w hw)
    exact ⟨hsum, (ENNReal.ofReal_le_ofReal_iff hM).mp <|
      (ENNReal.ofReal_tsum_of_nonneg hnn hsum) ▸ hts w hw⟩
  · obtain ⟨hsum, hle⟩ := hts w hw
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ one_sub_pseudoHyperbolicExpr_sq_nonneg hw (hz n)) hsum).symm ▸
        ENNReal.ofReal_le_ofReal hle

/-- If `IsCarlesonSeqWith M z`, then `fun n ↦ 1 - ‖z n‖ ^ 2` is summable with real `tsum ≤ M`. -/
lemma IsCarlesonSeqWith.summable_one_sub_norm_sq {M : ℝ} {z : ℕ → ℂ}
    (hz : IsCarlesonSeqWith M z) :
    Summable (fun n : ℕ ↦ 1 - ‖z n‖ ^ 2) ∧ (∑' n : ℕ, (1 - ‖z n‖ ^ 2)) ≤ M := by
  simpa using (isCarlesonSeqWith_iff_summable_tsum_le.mp hz).2.2 0 (mem_ball_self one_pos)

/-- Every Carleson sequence is a Blaschke sequence (`∑' n, (1 - ‖z n‖) < ∞`). -/
theorem IsCarlesonSeq.isBlaschkeSeq {z : ℕ → ℂ} (hz : IsCarlesonSeq z) : IsBlaschkeSeq z := by
  obtain ⟨M, hM⟩ := hz
  refine ⟨hM.2.1, hM.summable_one_sub_norm_sq.1.of_nonneg_of_le
    (fun n ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hM.2.1 n)).le) fun n ↦ ?_⟩
  nlinarith [norm_nonneg (z n), (mem_ball_zero_iff.mp (hM.2.1 n)).le]

/-- Möbius invariance of `IsCarlesonSeqWith` in scalar form on `Metric.ball (0 : ℂ) 1`. -/
theorem IsCarlesonSeqWith.moebius {M : ℝ} {z : ℕ → ℂ} (hz : IsCarlesonSeqWith M z)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    IsCarlesonSeqWith M (fun n : ℕ ↦ (z n - a) / (1 - starRingEnd ℂ a * z n)) := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hneg_lt : ‖-a‖ < 1 := by simpa using ha_lt
  refine ⟨hz.1, fun n ↦ TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt (hz.2.1 n),
    fun w hw ↦ ?_⟩
  let w₀ : ℂ := (w - (-a)) / (1 - starRingEnd ℂ (-a) * w)
  have hw₀ := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg_lt hw
  have hw_eq : (w₀ - a) / (1 - starRingEnd ℂ a * w₀) = w := by
    simpa [w₀] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_lt hw
  have hterm : ∀ n, TauCeti.pseudoHyperbolicExpr w ((z n - a) / (1 - starRingEnd ℂ a * z n)) =
      TauCeti.pseudoHyperbolicExpr w₀ (z n) := fun n ↦ by
    rw [← hw_eq]
    exact TauCeti.pseudoHyperbolicExpr_unitDiscMoebiusFormula_of_norm_lt_one ha_lt hw₀ (hz.2.1 n)
  simpa [hterm] using hz.2.2 w₀ hw₀

/-- Möbius invariance of `IsCarlesonSeqWith` for bundled `Complex.UnitDisc` points. -/
theorem IsCarlesonSeqWith.unitDiscMoebius {M : ℝ} {z : ℕ → Complex.UnitDisc}
    (hz : IsCarlesonSeqWith M (fun n : ℕ ↦ (z n : ℂ))) (w : Complex.UnitDisc) :
    IsCarlesonSeqWith M (fun n : ℕ ↦ ((TauCeti.unitDiscMoebius w (z n) : Complex.UnitDisc) : ℂ)) :=
  by simp only [TauCeti.coe_unitDiscMoebius]; exact hz.moebius w.property

/-- Negative non-vacuity witness: the constant zero sequence is not a Carleson sequence. -/
theorem not_isCarlesonSeq_const_zero : ¬ IsCarlesonSeq (fun _ : ℕ ↦ (0 : ℂ)) :=
  fun h ↦ not_isBlaschkeSeq_const_zero h.isBlaschkeSeq

/-- The Carleson weighted counting measure $\mu_Z = \sum_{n \in \mathbb{N}} (1 - \|z_n\|^2)
\delta_{z_n}$ on `ℂ`. -/
noncomputable def carlesonCountingMeasure (z : ℕ → ℂ) : Measure ℂ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (1 - ‖z n‖ ^ 2) • Measure.dirac (z n)

lemma carlesonCountingMeasure_def (z : ℕ → ℂ) :
    carlesonCountingMeasure z =
      Measure.sum fun n : ℕ ↦ ENNReal.ofReal (1 - ‖z n‖ ^ 2) • Measure.dirac (z n) := rfl

@[simp, grind =]
lemma carlesonCountingMeasure_apply (z : ℕ → ℂ) {s : Set ℂ} (hs : MeasurableSet s) :
    carlesonCountingMeasure z s =
      ∑' n : ℕ, s.indicator (fun w : ℂ ↦ ENNReal.ofReal (1 - ‖w‖ ^ 2)) (z n) := by
  rw [carlesonCountingMeasure_def, Measure.sum_apply _ hs]; refine tsum_congr fun n ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' (z n) hs]; by_cases h : z n ∈ s <;> simp [h]

private lemma norm_mul_argProj (z : ℂ) : (‖z‖ : ℂ) * argProj z = z := by
  by_cases hz : z = 0; · simp [hz]
  rw [argProj_of_ne_zero hz,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

private lemma exp_two_pi_I_mul_sub_int (u : ℂ) (m : ℤ) :
    Complex.exp (2 * Real.pi * I * ((argTurn u - m : ℝ) : ℂ)) = argProj u := by
  rw [← exp_two_pi_I_mul_argTurn u,
    show 2 * (Real.pi : ℂ) * I * ((argTurn u - m : ℝ) : ℂ) =
      2 * Real.pi * I * (argTurn u : ℂ) + ((-m : ℤ) : ℂ) * (2 * Real.pi * I) by
      push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_one_sub_conj_mul_of_norm_eq_one {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) (z : ℂ) :
    ‖1 - starRingEnd ℂ ζ₀ * z‖ = ‖ζ₀ - z‖ := by
  rw [← one_mul ‖1 - starRingEnd ℂ ζ₀ * z‖, ← hζ₀, ← norm_mul, mul_sub, mul_one, ← mul_assoc,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ₀]; simp

private lemma norm_sq_exp_mul_I_sub_ofReal_mul (x y r : ℝ) :
    ‖Complex.exp ((x : ℂ) * I) - (r : ℂ) * Complex.exp ((y : ℂ) * I)‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin ((x - y) / 2) ^ 2 := by
  have hfac : Complex.exp ((x : ℂ) * I) - (r : ℂ) * Complex.exp ((y : ℂ) * I) =
      Complex.exp ((y : ℂ) * I) * (Complex.exp (((x - y : ℝ) : ℂ) * I) - (r : ℂ)) := by
    rw [mul_sub, ← Complex.exp_add, mul_comm (Complex.exp _) (r : ℂ)]; congr 2; push_cast; ring
  rw [hfac, norm_mul, norm_exp_ofReal_mul_I, one_mul, ← Complex.normSq_eq_norm_sq,
    Complex.exp_ofReal_mul_I,
    show (Real.cos (x - y) : ℂ) + (Real.sin (x - y) : ℂ) * I - (r : ℂ) =
      ((Real.cos (x - y) - r : ℝ) : ℂ) + (Real.sin (x - y) : ℂ) * I by push_cast; ring,
    Complex.normSq_add_mul_I]
  have hc2 : Real.cos (x - y) = 1 - 2 * Real.sin ((x - y) / 2) ^ 2 := by
    rw [show x - y = 2 * ((x - y) / 2) by ring, Real.cos_two_mul', Real.cos_sq']; ring_nf
  linear_combination Real.cos_sq_add_sin_sq (x - y) + (-2 * r) * hc2

private lemma norm_exp_two_pi_I_sub_le (s t : ℝ) :
    ‖Complex.exp (2 * Real.pi * I * (s : ℂ)) - Complex.exp (2 * Real.pi * I * (t : ℂ))‖ ≤
      2 * Real.pi * |s - t| := by
  rw [show 2 * (Real.pi : ℂ) * I * (s : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * I by push_cast; ring,
    show 2 * (Real.pi : ℂ) * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
    ← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  have hsq := norm_sq_exp_mul_I_sub_ofReal_mul (2 * Real.pi * s) (2 * Real.pi * t) 1
  simp only [Complex.ofReal_one, one_mul, sub_self, zero_pow (ne_of_gt two_pos), zero_add,
    mul_one] at hsq
  rw [hsq, show (2 * Real.pi * s - 2 * Real.pi * t) / 2 = Real.pi * (s - t) by ring]
  have hsin_sq : Real.sin (Real.pi * (s - t)) ^ 2 ≤ (Real.pi * |s - t|) ^ 2 := by
    rw [← sq_abs, show Real.pi * |s - t| = |Real.pi * (s - t)| by
      rw [abs_mul, abs_of_pos Real.pi_pos]]
    exact sq_le_sq.mpr (by simpa using (Real.abs_sin_le_abs : |Real.sin (Real.pi * (s - t))| ≤ _))
  nlinarith

private lemma norm_sq_exp_two_pi_I_sub_ge {s s₀ r : ℝ} (hr : 0 ≤ r) (hs : |s - s₀| ≤ 1 / 2) :
    (1 - r) ^ 2 + 16 * r * (s - s₀) ^ 2 ≤
      ‖Complex.exp (2 * Real.pi * I * (s : ℂ)) -
        (r : ℂ) * Complex.exp (2 * Real.pi * I * (s₀ : ℂ))‖ ^ 2 := by
  rw [show 2 * (Real.pi : ℂ) * I * (s : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * I by push_cast; ring,
    show 2 * (Real.pi : ℂ) * I * (s₀ : ℂ) = ((2 * Real.pi * s₀ : ℝ) : ℂ) * I by push_cast; ring,
    norm_sq_exp_mul_I_sub_ofReal_mul,
    show (2 * Real.pi * s - 2 * Real.pi * s₀) / 2 = Real.pi * (s - s₀) by ring]
  have harg_le : Real.pi * |s - s₀| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * |s - s₀|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (abs_nonneg _))
      (by linarith [Real.pi_pos, harg_le])
  have habs : |Real.sin (Real.pi * (s - s₀))| = Real.sin (Real.pi * |s - s₀|) := by
    rcases le_total 0 (s - s₀) with h | h
    · rw [abs_of_nonneg h] at hsin_nn ⊢; exact abs_of_nonneg hsin_nn
    · rw [abs_of_nonpos h, mul_neg, Real.sin_neg] at hsin_nn ⊢
      rw [← abs_neg, abs_of_nonneg hsin_nn]
  have hjordan : 2 * |s - s₀| ≤ |Real.sin (Real.pi * (s - s₀))| := by
    rw [habs, show 2 * |s - s₀| = 2 / Real.pi * (Real.pi * |s - s₀|) by
      field_simp [Real.pi_ne_zero]]
    exact Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg _)) harg_le
  have hsin_sq : 4 * (s - s₀) ^ 2 ≤ Real.sin (Real.pi * (s - s₀)) ^ 2 := by
    have hsq := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hjordan
    nlinarith [sq_abs (s - s₀), sq_abs (Real.sin (Real.pi * (s - s₀)))]
  nlinarith

private lemma exists_two_pow_mul_gt_one {t : ℝ} (ht : 0 < t) : ∃ k : ℕ, 1 < (2 : ℝ) ^ k * t := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (2⁻¹ : ℝ) < 1)
  have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul := mul_lt_mul_of_pos_left hk hp; rw [inv_pow, mul_inv_cancel₀ hp.ne'] at hmul
  exact ⟨k, hmul⟩

/-- Forward quantitative Carleson square bound: if `IsCarlesonSeqWith M z`, then
`carlesonCountingMeasure z (carlesonSquare a len) ≤ ENNReal.ofReal (36 * M * len)` for all
`0 < len ≤ 1`. -/
theorem IsCarlesonSeqWith.carlesonCountingMeasure_carlesonSquare_le {M : ℝ} {z : ℕ → ℂ}
    (hz : IsCarlesonSeqWith M z) (a : ℝ) {len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1) :
    carlesonCountingMeasure z (carlesonSquare a len) ≤ ENNReal.ofReal (36 * M * len) := by
  obtain ⟨hM, hzb, hts⟩ := hz
  rw [carlesonCountingMeasure_apply z measurableSet_carlesonSquare]
  by_cases hhalf : 1 / 2 ≤ len
  · refine (_root_.tsum_le_tsum fun n ↦ ?_).trans
      ((hts 0 (mem_ball_self one_pos)).trans (ENNReal.ofReal_le_ofReal (by nlinarith)))
    by_cases hmem : z n ∈ carlesonSquare a len <;> simp [hmem]
  · push Not at hhalf
    let c : ℝ := a + len / 2; let ζ₀ : ℂ := Complex.exp (2 * Real.pi * I * (c : ℂ))
    let w : ℂ := ((1 - len : ℝ) : ℂ) * ζ₀
    have hζ₀ : ‖ζ₀‖ = 1 := by
      dsimp [ζ₀]; rw [show (2 : ℂ) * Real.pi * I * (c : ℂ) = ((2 * Real.pi * c : ℝ) : ℂ) * I by
        push_cast; ring, norm_exp_ofReal_mul_I]
    have hw_norm : ‖w‖ = 1 - len := by
      dsimp [w]; rw [norm_mul, Complex.norm_of_nonneg (by linarith), hζ₀, mul_one]
    have hw_ball : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hw_norm]; linarith
    have hpt : ∀ n : ℕ,
        (carlesonSquare a len).indicator (fun u : ℂ ↦ ENNReal.ofReal (1 - ‖u‖ ^ 2)) (z n) ≤
          ENNReal.ofReal (36 * len) *
            ENNReal.ofReal (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2) := fun n ↦ by
      by_cases hmem : z n ∈ carlesonSquare a len
      · rw [indicator_of_mem hmem, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        obtain ⟨hub, ⟨t, ⟨ht1, ht2⟩, harg⟩, _⟩ := hmem
        have hu_lt : ‖z n‖ < 1 := mem_ball_zero_iff.mp hub
        let ζ : ℂ := Complex.exp (2 * Real.pi * I * (t : ℂ))
        have hu_eq : z n = (‖z n‖ : ℂ) * ζ := by dsimp [ζ]; rw [← harg, norm_mul_argProj]
        have hden_le : ‖1 - starRingEnd ℂ w * z n‖ ≤ 6 * len := by
          have hdecomp : 1 - starRingEnd ℂ w * z n = ((1 - (1 - len) * ‖z n‖ : ℝ) : ℂ) +
              (((1 - len) * ‖z n‖ : ℝ) : ℂ) * (1 - starRingEnd ℂ ζ₀ * ζ) := by
            dsimp [w]; nth_rw 1 [hu_eq]; rw [map_mul, Complex.conj_ofReal]; push_cast; ring
          have h1 : ‖((1 - (1 - len) * ‖z n‖ : ℝ) : ℂ)‖ ≤ 2 * len := by
            rw [Complex.norm_of_nonneg (by nlinarith [norm_nonneg (z n)])]; nlinarith
          have h2 : ‖(((1 - len) * ‖z n‖ : ℝ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_of_nonneg (by positivity)]; nlinarith [norm_nonneg (z n)]
          have h3 : ‖1 - starRingEnd ℂ ζ₀ * ζ‖ ≤ Real.pi * len := by
            rw [norm_one_sub_conj_mul_of_norm_eq_one hζ₀]
            have : |c - t| ≤ len / 2 := abs_le.mpr ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
            exact (norm_exp_two_pi_I_sub_le c t).trans (by nlinarith [Real.pi_pos])
          refine (hdecomp ▸ (norm_add_le _ _).trans (by rw [norm_mul])).trans ?_
          nlinarith [add_le_add h1 (mul_le_mul h2 h3 (norm_nonneg _) zero_le_one), Real.pi_le_four]
        have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hu_lt.le
          (mem_ball_zero_iff.mp hw_ball)
        rw [TauCeti.pseudoHyperbolicExpr_comm,
          TauCeti.one_sub_pseudoHyperbolicExpr_sq hu_lt (mem_ball_zero_iff.mp hw_ball), hw_norm,
          ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hden_pos)]
        have hden_sq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hden_le
        have hu_def : 0 ≤ 1 - ‖z n‖ ^ 2 :=
          sub_nonneg.mpr (sq_le_one_iff₀ (norm_nonneg _) |>.mpr hu_lt.le)
        nlinarith [mul_le_mul_of_nonneg_left hden_sq hu_def,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith :
            len ≤ 1 - (1 - len) ^ 2) hu_def) (by positivity : (0 : ℝ) ≤ 36)]
      · simp [hmem]
    refine (_root_.tsum_le_tsum hpt).trans ?_; rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right (hts w hw_ball) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

private lemma norm_one_sub_conj_mul_ge_of_notMem_carlesonSquare {w u : ℂ} {L : ℝ}
    (hw1 : 1 / 2 ≤ ‖w‖) (hw2 : ‖w‖ < 1) (hub : u ∈ ball (0 : ℂ) 1) (hL0 : 0 < L)
    (hnot : u ∉ carlesonSquare (argTurn w - L / 2) L) :
    L / 2 ≤ ‖1 - starRingEnd ℂ w * u‖ := by
  have hL_lt : L < 1 := by
    by_contra hge; push Not at hge; refine hnot ?_
    have hsub : carlesonSquare (argTurn w - L / 2) 1 ⊆ carlesonSquare (argTurn w - L / 2) L :=
      fun v ⟨hvb, ⟨t, ⟨ht1, ht2⟩, hvt⟩, hvr⟩ ↦
        ⟨hvb, ⟨t, ⟨ht1, ht2.trans_le (by linarith)⟩, hvt⟩, hvr.trans hge⟩
    rw [carlesonSquare_len_one] at hsub; exact hsub hub
  have hrev : 1 - ‖w‖ * ‖u‖ ≤ ‖1 - starRingEnd ℂ w * u‖ := by
    simpa [norm_mul, norm_conj] using norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ w * u)
  by_cases hrad : L < 1 - ‖u‖; · nlinarith [norm_nonneg w, norm_nonneg u]
  push Not at hrad
  by_cases hu_half : ‖u‖ < 1 / 2; · nlinarith [norm_nonneg w, norm_nonneg u]
  push Not at hu_half
  let m : ℤ := round (argTurn u - argTurn w); let t' : ℝ := argTurn u - m
  have ht'_le : |t' - argTurn w| ≤ 1 / 2 := by
    rw [show t' - argTurn w = argTurn u - argTurn w - m by dsimp [t']; ring]
    exact abs_sub_round (argTurn u - argTurn w)
  have hexp_t' := exp_two_pi_I_mul_sub_int u m
  have ht'_ge : L / 2 ≤ |t' - argTurn w| := by
    by_contra hlt; obtain ⟨hl, hr⟩ := abs_lt.mp (not_le.mp hlt)
    exact hnot ⟨hub, ⟨t', ⟨by linarith, by linarith⟩, hexp_t'.symm⟩, hrad⟩
  let ζ₀ : ℂ := Complex.exp (2 * Real.pi * I * (argTurn w : ℂ))
  let ζ : ℂ := Complex.exp (2 * Real.pi * I * (t' : ℂ))
  have hζ₀ : ‖ζ₀‖ = 1 := by dsimp [ζ₀]; rw [exp_two_pi_I_mul_argTurn, norm_argProj]
  have hunit : ‖1 - starRingEnd ℂ w * u‖ = ‖ζ₀ - ((‖w‖ * ‖u‖ : ℝ) : ℂ) * ζ‖ := by
    have hw_eq : w = (‖w‖ : ℂ) * ζ₀ := by
      dsimp [ζ₀]; rw [exp_two_pi_I_mul_argTurn, norm_mul_argProj]
    have hu_eq : u = (‖u‖ : ℂ) * ζ := by dsimp [ζ]; rw [hexp_t', norm_mul_argProj]
    rw [show starRingEnd ℂ w * u = starRingEnd ℂ ζ₀ * (((‖w‖ * ‖u‖ : ℝ) : ℂ) * ζ) by
      nth_rw 1 [hw_eq, hu_eq]; rw [map_mul, Complex.conj_ofReal]; push_cast; ring,
      norm_one_sub_conj_mul_of_norm_eq_one hζ₀]
  rw [hunit, ← sq_le_sq₀ (by positivity) (norm_nonneg _)]
  have hge := norm_sq_exp_two_pi_I_sub_ge (s := argTurn w) (s₀ := t')
    (r := ‖w‖ * ‖u‖) (by positivity) (by rwa [abs_sub_comm])
  have hdiff_sq := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr ht'_ge
  have hr_q : 1 / 4 ≤ ‖w‖ * ‖u‖ := by nlinarith
  dsimp only [ζ₀, ζ] at hge ⊢; nlinarith [sq_abs (t' - argTurn w), sq_nonneg (1 - ‖w‖ * ‖u‖)]

/-- Converse quantitative Carleson square bound: if
`carlesonCountingMeasure z (carlesonSquare a len) ≤ ENNReal.ofReal (C * len)` for all `0 < len ≤ 1`
(`0 ≤ C`), then `IsCarlesonSeqWith (32 * C) z`. -/
theorem isCarlesonSeqWith_of_carlesonSquare_bound {C : ℝ} {z : ℕ → ℂ} (hC : 0 ≤ C)
    (hz : ∀ n : ℕ, z n ∈ ball (0 : ℂ) 1)
    (hsq : ∀ a len : ℝ, 0 < len → len ≤ 1 →
      carlesonCountingMeasure z (carlesonSquare a len) ≤ ENNReal.ofReal (C * len)) :
    IsCarlesonSeqWith (32 * C) z := by
  refine ⟨by positivity, hz, fun w hw ↦ ?_⟩
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  by_cases hw_half : ‖w‖ < 1 / 2
  · have hpt : ∀ n : ℕ, ENNReal.ofReal (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2) ≤
        ENNReal.ofReal 4 *
          (carlesonSquare 0 1).indicator (fun u : ℂ ↦ ENNReal.ofReal (1 - ‖u‖ ^ 2)) (z n) :=
        fun n ↦ by
      rw [carlesonSquare_len_one, indicator_of_mem (hz n), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hu_lt : ‖z n‖ < 1 := mem_ball_zero_iff.mp (hz n)
      rw [TauCeti.one_sub_pseudoHyperbolicExpr_sq hw_lt hu_lt]
      have hden : 1 / 2 ≤ ‖1 - starRingEnd ℂ (z n) * w‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (z n) * w)
        rw [norm_one, norm_mul, norm_conj] at h; nlinarith [norm_nonneg (z n), norm_nonneg w]
      have hden_sq := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hden
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg ‖w‖, sq_le_one_iff₀ (norm_nonneg (z n)) |>.mpr hu_lt.le]
    refine (_root_.tsum_le_tsum hpt).trans ?_
    rw [ENNReal.tsum_mul_left, ← carlesonCountingMeasure_apply z measurableSet_carlesonSquare]
    refine (mul_le_mul_right (hsq 0 1 one_pos le_rfl) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hw_half
    let δ : ℝ := 1 - ‖w‖; have hδ0 : 0 < δ := sub_pos.mpr hw_lt
    let L : ℕ → ℝ := fun k ↦ min 1 ((2 : ℝ) ^ (k + 1) * δ)
    let S : ℕ → Set ℂ := fun k ↦ carlesonSquare (argTurn w - L k / 2) (L k)
    have hL_pos : ∀ k, 0 < L k := fun k ↦ lt_min one_pos (by positivity)
    have hL_le : ∀ k, L k ≤ 1 := fun k ↦ min_le_left _ _
    have hpt : ∀ n : ℕ, ENNReal.ofReal (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2) ≤
        ∑' k : ℕ, ENNReal.ofReal (8 / ((2 : ℝ) ^ (2 * k) * δ)) *
          (S k).indicator (fun u : ℂ ↦ ENNReal.ofReal (1 - ‖u‖ ^ 2)) (z n) := fun n ↦ by
      have hex : ∃ k : ℕ, z n ∈ S k := by
        obtain ⟨k, hk⟩ := exists_two_pow_mul_gt_one hδ0
        have h1 : 1 ≤ (2 : ℝ) ^ (k + 1) * δ := hk.le.trans <|
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) hδ0.le
        exact ⟨k, by dsimp [S, L]; rw [min_eq_left h1, carlesonSquare_len_one]; exact hz n⟩
      classical
      let k₀ : ℕ := Nat.find hex
      have hden_ge : (2 : ℝ) ^ k₀ * δ / 2 ≤ ‖1 - starRingEnd ℂ w * z n‖ := by
        rcases eq_or_ne k₀ 0 with hk0 | hkpos
        · rw [hk0, pow_zero, one_mul]
          have h := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ w * z n)
          rw [norm_one, norm_mul, norm_conj] at h
          nlinarith [norm_nonneg w, norm_nonneg (z n), (mem_ball_zero_iff.mp (hz n)).le]
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
          have hnot_m : z n ∉ S m := Nat.find_min hex (by omega)
          have hLm_lt : L m < 1 := by
            by_contra hge; refine hnot_m ?_
            dsimp [S]; rw [le_antisymm (hL_le m) (not_lt.mp hge), carlesonSquare_len_one]
            exact hz n
          have hLm_eq : L m = (2 : ℝ) ^ (m + 1) * δ :=
            min_eq_right_of_lt (lt_of_not_ge fun h1 ↦ hLm_lt.not_ge (le_min le_rfl h1))
          have hge := norm_one_sub_conj_mul_ge_of_notMem_carlesonSquare hw_half hw_lt (hz n)
            (hL_pos m) hnot_m
          rwa [hLm_eq, ← Nat.succ_eq_add_one, ← hm] at hge
      refine le_trans ?_ (_root_.le_tsum _ k₀)
      rw [indicator_of_mem (Nat.find_spec hex), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hu_lt : ‖z n‖ < 1 := mem_ball_zero_iff.mp (hz n)
      rw [TauCeti.pseudoHyperbolicExpr_comm, TauCeti.one_sub_pseudoHyperbolicExpr_sq hu_lt hw_lt]
      have hden_pos : 0 < (2 : ℝ) ^ k₀ * δ / 2 := by positivity
      have hden_sq := (sq_le_sq₀ hden_pos.le (norm_nonneg _)).mpr hden_ge
      have hu_def : 0 ≤ 1 - ‖z n‖ ^ 2 :=
        sub_nonneg.mpr (sq_le_one_iff₀ (norm_nonneg _) |>.mpr hu_lt.le)
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        (show 1 - ‖w‖ ^ 2 ≤ 2 * δ by dsimp [δ]; nlinarith [hw_lt.le]) hu_def)
        (sq_pos_of_pos hden_pos) hden_sq).trans_eq ?_
      have hp2 : ((2 : ℝ) ^ k₀) ^ 2 = (2 : ℝ) ^ (2 * k₀) := by rw [mul_comm, pow_mul]
      rw [div_pow, mul_pow, hp2]; field_simp [hδ0.ne']; ring
    calc ∑' n : ℕ, ENNReal.ofReal (1 - TauCeti.pseudoHyperbolicExpr w (z n) ^ 2)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (8 / ((2 : ℝ) ^ (2 * k) * δ)) *
            carlesonCountingMeasure z (S k) := by
        refine (_root_.tsum_le_tsum hpt).trans_eq ?_; rw [_root_.tsum_comm]
        exact tsum_congr fun k ↦ by
          rw [ENNReal.tsum_mul_left, carlesonCountingMeasure_apply z measurableSet_carlesonSquare]
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (16 * C * (1 / 2 : ℝ) ^ k) := by
        refine _root_.tsum_le_tsum fun k ↦ ?_
        refine (mul_le_mul_right ((hsq _ (L k) (hL_pos k) (hL_le k)).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_right _ _) hC))) _).trans_eq
          ?_
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [two_mul, pow_add],
          pow_succ', one_div_pow]; field_simp [hδ0.ne']; ring
      _ = ENNReal.ofReal (32 * C) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          (summable_geometric_two.mul_left (16 * C)), tsum_mul_left, tsum_geometric_two]
        congr 1; ring

/-- Qualitative equivalence between `IsCarlesonSeq z` and the Carleson square condition on
`carlesonCountingMeasure z`. -/
theorem isCarlesonSeq_iff_carlesonSquare_bound {z : ℕ → ℂ} :
    IsCarlesonSeq z ↔ (∀ n : ℕ, z n ∈ ball (0 : ℂ) 1) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a len : ℝ, 0 < len → len ≤ 1 →
        carlesonCountingMeasure z (carlesonSquare a len) ≤ ENNReal.ofReal (C * len) :=
  ⟨fun ⟨M, hM⟩ ↦ ⟨hM.2.1, 36 * M, by linarith [hM.1], fun a len h0 h1 ↦ by
      simpa [mul_assoc] using hM.carlesonCountingMeasure_carlesonSquare_le a h0 h1⟩,
    fun ⟨hz, C, hC, hsq⟩ ↦ ⟨32 * C, isCarlesonSeqWith_of_carlesonSquare_bound hC hz hsq⟩⟩

private lemma card_finset_le_of_subset_carlesonTopHalf {M : ℝ} {z : ℕ → ℂ}
    (hz : IsCarlesonSeqWith M z) (a : ℝ) {len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1)
    {F : Finset ℕ} (hF : ∀ n ∈ F, z n ∈ carlesonTopHalf (1 / 2) a len) :
    F.card ≤ ⌊72 * M⌋₊ := by
  have hM : 0 ≤ M := hz.1
  refine Nat.le_floor ?_
  have hle_enn : ENNReal.ofReal ((F.card : ℝ) * (len / 2)) ≤ ENNReal.ofReal (36 * M * len) :=
    calc ENNReal.ofReal ((F.card : ℝ) * (len / 2))
      _ = ∑ _n ∈ F, ENNReal.ofReal (len / 2) := by
        simp [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg F.card)]
      _ ≤ ∑ n ∈ F, (carlesonSquare a len).indicator
            (fun u : ℂ ↦ ENNReal.ofReal (1 - ‖u‖ ^ 2)) (z n) := Finset.sum_le_sum fun n hn ↦ by
        have htop := hF n hn; rw [indicator_of_mem (carlesonTopHalf_subset_carlesonSquare htop)]
        exact ENNReal.ofReal_le_ofReal
          (by nlinarith [htop.2.2.1, norm_nonneg (z n), (mem_ball_zero_iff.mp htop.1).le])
      _ ≤ carlesonCountingMeasure z (carlesonSquare a len) :=
        (carlesonCountingMeasure_apply z measurableSet_carlesonSquare).symm ▸ _root_.sum_le_tsum F
      _ ≤ ENNReal.ofReal (36 * M * len) :=
        hz.carlesonCountingMeasure_carlesonSquare_le a hlen0 hlen1
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  exact le_of_mul_le_mul_right (show (F.card : ℝ) * len ≤ (72 * M) * len by linarith) hlen0

/-- Every `1 / 2`-top half `carlesonTopHalf (1 / 2) a len` (`0 < len ≤ 1`) contains at most
finitely many terms of a Carleson sequence `z`. -/
theorem IsCarlesonSeqWith.finite_mem_carlesonTopHalf {M : ℝ} {z : ℕ → ℂ}
    (hz : IsCarlesonSeqWith M z) (a : ℝ) {len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1) :
    {n : ℕ | z n ∈ carlesonTopHalf (1 / 2) a len}.Finite := by
  by_contra hinf
  obtain ⟨F, hF_sub, hF_card⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (⌊72 * M⌋₊ + 1)
  have hle := card_finset_le_of_subset_carlesonTopHalf hz a hlen0 hlen1 fun n hn ↦ hF_sub hn
  omega

/-- Uniform finite-multiplicity bound on Carleson `1 / 2`-top halves:
`Nat.card {n : ℕ | z n ∈ carlesonTopHalf (1 / 2) a len} ≤ ⌊72 * M⌋₊` for all `0 < len ≤ 1`. -/
theorem IsCarlesonSeqWith.card_mem_carlesonTopHalf_le {M : ℝ} {z : ℕ → ℂ}
    (hz : IsCarlesonSeqWith M z) (a : ℝ) {len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1) :
    Nat.card {n : ℕ | z n ∈ carlesonTopHalf (1 / 2) a len} ≤ ⌊72 * M⌋₊ := by
  have hfin := hz.finite_mem_carlesonTopHalf a hlen0 hlen1
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  exact card_finset_le_of_subset_carlesonTopHalf hz a hlen0 hlen1 fun n hn ↦ hfin.mem_toFinset.mp hn

end CarlesonSequences

/-! ### 2. Carleson $L^2$ Poisson Embedding and Rescaled-Disc Corollary -/

section PoissonEmbedding

/-- Scale invariance of `TauCeti.planarPoissonIntegral` on centered discs (`0 < R`). -/
theorem planarPoissonIntegral_rescale (g : ℂ → ℝ) {R : ℝ} (hR : 0 < R) (w : ℂ) :
    TauCeti.planarPoissonIntegral (fun ζ : ℂ ↦ g ((R : ℂ) * ζ)) 0 1 (w / (R : ℂ)) =
      TauCeti.planarPoissonIntegral g 0 R w := by
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [TauCeti.planarPoissonIntegral_def, TauCeti.planarPoissonIntegral_def,
    Real.circleAverage_def, Real.circleAverage_def]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  change poissonKernel 0 (w / (R : ℂ)) (circleMap 0 1 θ) * g ((R : ℂ) * circleMap 0 1 θ) =
    poissonKernel 0 w (circleMap 0 R θ) * g (circleMap 0 R θ)
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
  have hk := TauCeti.poissonKernel_inv_mul_sub (c := 0) (a := w)
    (z := (R : ℂ) * Complex.exp ((θ : ℂ) * I)) hR0
  simp only [sub_zero, inv_mul_cancel_left₀ hR0, ← div_eq_inv_mul] at hk; rw [hk]

private noncomputable def toUnitCircle (x : UnitAddCircle) : ℂ := (AddCircle.toCircle x : ℂ)

private lemma continuous_toUnitCircle : Continuous toUnitCircle :=
  continuous_subtypeVal.comp AddCircle.continuous_toCircle

private lemma toUnitCircle_coe (s : ℝ) :
    toUnitCircle (s : UnitAddCircle) = Complex.exp (2 * Real.pi * I * (s : ℂ)) := by
  simpa [toUnitCircle, one_zsmul] using @AddCircle.fourier_coe_apply' (1 : ℝ) 1 s

private lemma toUnitCircle_coe_eq_circleMap (s : ℝ) :
    toUnitCircle (s : UnitAddCircle) = circleMap 0 1 (2 * Real.pi * s) := by
  rw [toUnitCircle_coe, circleMap, zero_add, Complex.ofReal_one, one_mul]
  congr 1; push_cast; ring

private lemma norm_toUnitCircle (x : UnitAddCircle) : ‖toUnitCircle x‖ = 1 := Circle.norm_coe _

private lemma norm_unitAddCircle_le (u : UnitAddCircle) : ‖u‖ ≤ 1 / 2 := by
  simpa using AddCircle.norm_le_half_period (p := 1) one_ne_zero (x := u)

private lemma isDoublingMeasureWith_unitAddCircle :
    IsDoublingMeasureWith 2 (volume : Measure UnitAddCircle) := fun x r _ ↦ by
  rw [AddCircle.volume_closedBall, AddCircle.volume_closedBall,
    show ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total 1 (2 * r) with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;>
    linarith [min_le_left 1 (2 * (2 * r)), min_le_right 1 (2 * (2 * r))]

private lemma volume_ball_unitAddCircle (x : UnitAddCircle) (r : ℝ) :
    volume (ball x r) = ENNReal.ofReal (min 1 (2 * r)) := by
  rw [measure_congr AddCircle.closedBall_ae_eq_ball.symm, AddCircle.volume_closedBall]

private lemma circleAverage_zero_one_eq_integral_unitAddCircle (f : ℂ → ℝ) :
    Real.circleAverage f 0 1 = ∫ x : UnitAddCircle, f (toUnitCircle x) := by
  rw [Real.circleAverage_def, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0 (fun x : UnitAddCircle ↦ f (toUnitCircle x)),
    zero_add]
  have hcomp := intervalIntegral.integral_comp_mul_left (f := fun θ : ℝ ↦ f (circleMap 0 1 θ))
    (a := 0) (b := 1) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  rw [smul_eq_mul, mul_zero, mul_one] at hcomp; rw [← hcomp]
  exact intervalIntegral.integral_congr fun s _ ↦ by simp only [toUnitCircle_coe_eq_circleMap]

private lemma integrable_unitAddCircle_of_circleIntegrable {f : ℂ → ℝ}
    (hf : CircleIntegrable f 0 1) :
    Integrable (fun x : UnitAddCircle ↦ f (toUnitCircle x)) volume := by
  have hcomp : IntervalIntegrable (fun s : ℝ ↦ f (circleMap 0 1 (2 * Real.pi * s))) volume 0 1 := by
    simpa [mul_ne_zero two_ne_zero Real.pi_ne_zero] using
      IntervalIntegrable.comp_mul_left hf (c := 2 * Real.pi)
  have hioc : IntegrableOn (fun s : ℝ ↦ f (toUnitCircle (s : UnitAddCircle))) (Ioc 0 (0 + 1))
      volume := by
    rw [zero_add, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hcomp.congr fun s _ ↦ by simp only [toUnitCircle_coe_eq_circleMap]
  rw [IntegrableOn, ← memLp_one_iff_integrable] at hioc; rw [← memLp_one_iff_integrable]
  have hmp := (measurePreserving_subtypeVal measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0))
  have heq : ((fun s : ℝ ↦ f (toUnitCircle (s : UnitAddCircle))) ∘ Subtype.val ∘
      AddCircle.equivIoc (1 : ℝ) 0) = fun x : UnitAddCircle ↦ f (toUnitCircle x) :=
    funext fun x ↦ congr_arg (fun y : UnitAddCircle ↦ f (toUnitCircle y))
      ((AddCircle.equivIoc (1 : ℝ) 0).symm_apply_apply x)
  exact heq ▸ hioc.comp_measurePreserving hmp

private lemma poissonKernel_unitAddCircle_le {y x : UnitAddCircle} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    poissonKernel 0 (((1 - t : ℝ) : ℂ) * toUnitCircle y) (toUnitCircle x) ≤
      2 * t / (t ^ 2 + dist x y ^ 2) := by
  obtain ⟨s₀, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨s₁, rfl⟩ := QuotientAddGroup.mk_surjective x
  let m : ℤ := round (s₁ - s₀); let s : ℝ := s₁ - m
  have hs_coe : (s : UnitAddCircle) = (s₁ : UnitAddCircle) :=
    QuotientAddGroup.eq.mpr ⟨m, by dsimp [s]; simp [zsmul_eq_mul]⟩
  have hdist : dist (s₁ : UnitAddCircle) (s₀ : UnitAddCircle) = |s - s₀| := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]; dsimp [s, m]; congr 1; ring
  have hs_le : |s - s₀| ≤ 1 / 2 := by rw [← hdist, dist_eq_norm]; exact norm_unitAddCircle_le _
  let w : ℂ := ((1 - t : ℝ) : ℂ) * toUnitCircle (s₀ : UnitAddCircle)
  have hw_norm : ‖w‖ = 1 - t := by
    dsimp [w]; rw [norm_mul, Complex.norm_of_nonneg (by linarith), norm_toUnitCircle, mul_one]
  have hden_ge : t ^ 2 + dist (s₁ : UnitAddCircle) (s₀ : UnitAddCircle) ^ 2 ≤
      ‖toUnitCircle (s₁ : UnitAddCircle) - w‖ ^ 2 := by
    rw [show toUnitCircle (s₁ : UnitAddCircle) = toUnitCircle (s : UnitAddCircle) by rw [hs_coe]]
    dsimp [w]; rw [toUnitCircle_coe, toUnitCircle_coe, hdist, sq_abs]
    nlinarith [norm_sq_exp_two_pi_I_sub_ge (s := s) (s₀ := s₀) (r := 1 - t) (by linarith) hs_le,
      sq_nonneg (s - s₀)]
  rw [poissonKernel_def, sub_zero, sub_zero, norm_toUnitCircle, hw_norm, one_pow]
  exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) hden_ge

private noncomputable def poissonDiskPt (p : UnitAddCircle × ℝ) : ℂ :=
  if p.2 ∈ Ioc (0 : ℝ) 1 then ((1 - p.2 : ℝ) : ℂ) * toUnitCircle p.1 else 0

private noncomputable def poissonUpperFn (g : ℂ → ℝ) (p : UnitAddCircle × ℝ) : ℝ≥0∞ :=
  if p.2 ∈ Ioc (0 : ℝ) 1 then
    ENNReal.ofReal |TauCeti.planarPoissonIntegral g 0 1 (poissonDiskPt p)|
  else 0

private noncomputable def boundaryEnorm (g : ℂ → ℝ) (x : UnitAddCircle) : ℝ≥0∞ :=
  ENNReal.ofReal |g (toUnitCircle x)|

private lemma nontangentialMaximal_poisson_le {g : ℂ → ℝ} (hg : CircleIntegrable g 0 1) :
    Measurable (poissonUpperFn g) ∧ ∀ x₀ : UnitAddCircle,
      MeasureTheory.nontangentialMaximalFunction 1 (poissonUpperFn g) x₀ ≤
        32 * TauCeti.uncenteredMaximalFunction volume (boundaryEnorm g) x₀ := by
  have hdisk_meas : Measurable poissonDiskPt :=
    Measurable.ite (measurable_snd measurableSet_Ioc)
      ((Complex.measurable_ofReal.comp (measurable_const.sub measurable_snd)).mul
        (continuous_toUnitCircle.measurable.comp measurable_fst)) measurable_const
  have hdisk_ball : ∀ p : UnitAddCircle × ℝ, poissonDiskPt p ∈ ball (0 : ℂ) 1 := fun p ↦ by
    dsimp [poissonDiskPt]; split_ifs with hp
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (by linarith [hp.2]),
        norm_toUnitCircle, mul_one]; linarith [hp.1]
    · exact mem_ball_self one_pos
  have hcont_P : ContinuousOn (TauCeti.planarPoissonIntegral g 0 1) (ball (0 : ℂ) 1) := fun w hw ↦
    (TauCeti.harmonicOnNhd_planarPoissonIntegral hg w
      (by rw [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]
          exact (mem_ball_zero_iff.mp hw).ne)).1.continuousAt.continuousWithinAt
  have hsub_meas : Measurable (fun p ↦ (⟨poissonDiskPt p, hdisk_ball p⟩ : ↥(ball (0 : ℂ) 1))) :=
    hdisk_meas.subtype_mk
  have hmeas_P : Measurable (fun p ↦ TauCeti.planarPoissonIntegral g 0 1 (poissonDiskPt p)) :=
    (continuousOn_iff_continuous_domRestrict.mp hcont_P).measurable.comp hsub_meas
  refine ⟨Measurable.ite (measurable_snd measurableSet_Ioc)
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hmeas_P)) measurable_const,
    fun x₀ ↦ MeasureTheory.nontangentialMaximalFunction_le fun p hp ↦ ?_⟩
  rcases p with ⟨y, t⟩; rw [MeasureTheory.mem_nontangentialCone_iff, one_mul, dist_comm] at hp
  obtain ⟨ht0, hxy⟩ := hp; dsimp only at ht0 hxy
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, ht1⟩
    let w : ℂ := ((1 - t : ℝ) : ℂ) * toUnitCircle y
    have hw_norm : ‖w‖ = 1 - t := by
      dsimp [w]; rw [norm_mul, Complex.norm_of_nonneg (by linarith), norm_toUnitCircle, mul_one]
    have hw_lt : ‖w‖ < 1 := by linarith
    have hG_int := (integrable_unitAddCircle_of_circleIntegrable hg).abs
    have hG_ae : AEMeasurable (boundaryEnorm g) volume := hG_int.aemeasurable.ennreal_ofReal
    rw [show ‖poissonUpperFn g (y, t)‖ₑ = ENNReal.ofReal |TauCeti.planarPoissonIntegral g 0 1 w|
      by simp [poissonUpperFn, poissonDiskPt, hmem, w]]
    have hK_nn : ∀ x : UnitAddCircle, 0 ≤ poissonKernel 0 w (toUnitCircle x) := fun x ↦
      TauCeti.poissonKernel_nonneg (by simp [norm_toUnitCircle, hw_lt.le])
    have hP_le : ENNReal.ofReal |TauCeti.planarPoissonIntegral g 0 1 w| ≤
        ∫⁻ x : UnitAddCircle,
          ENNReal.ofReal (poissonKernel 0 w (toUnitCircle x)) * boundaryEnorm g x := by
      have habs : |TauCeti.planarPoissonIntegral g 0 1 w| ≤
          ∫ x : UnitAddCircle, poissonKernel 0 w (toUnitCircle x) * |g (toUnitCircle x)| := by
        rw [TauCeti.planarPoissonIntegral_def]
        refine Real.abs_circleAverage_le_circleAverage_abs.trans ?_
        rw [circleAverage_zero_one_eq_integral_unitAddCircle]
        exact le_of_eq (integral_congr_ae (Eventually.of_forall fun x ↦ by
          simp [Pi.abs_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hK_nn x)]))
      have hK_cont : Continuous (fun x : UnitAddCircle ↦ poissonKernel 0 w (toUnitCircle x)) :=
        (TauCeti.continuousOn_poissonKernel (s := sphere 0 1)
          (by rw [mem_sphere_zero_iff_norm]; exact hw_lt.ne)).comp_continuous
          continuous_toUnitCircle fun x ↦ by rw [mem_sphere_zero_iff_norm, norm_toUnitCircle]
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
      refine (ENNReal.ofReal_le_ofReal habs).trans ?_
      rw [ofReal_integral_eq_lintegral_ofReal (hG_int.bdd_mul hK_cont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hB x (mem_univ x)))
        (Eventually.of_forall fun x ↦ mul_nonneg (hK_nn x) (abs_nonneg _))]
      exact lintegral_mono fun x ↦ by rw [ENNReal.ofReal_mul (hK_nn x), boundaryEnorm]
    refine hP_le.trans ?_
    by_cases hthalf : 1 / 2 < t
    · have hball_univ : ball y t = Set.univ :=
        eq_univ_iff_forall.mpr fun x ↦ (dist_eq_norm x y ▸ norm_unitAddCircle_le _).trans_lt hthalf
      have hK4 : ∀ x : UnitAddCircle, poissonKernel 0 w (toUnitCircle x) ≤ 4 := fun x ↦ by
        have h := re_herglotzRieszKernel_le (c := 0) (R := 1) (w := w) (z := toUnitCircle x)
          (by rw [mem_sphere_zero_iff_norm, norm_toUnitCircle]) (by rwa [mem_ball_zero_iff])
        have heq := congr_fun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := w))
          (toUnitCircle x)
        simp only [Function.comp_apply, herglotzRieszKernel_def, sub_zero] at heq h
        rw [heq]; refine h.trans ?_; rw [hw_norm, div_le_iff₀ (by linarith)]; linarith
      calc ∫⁻ x, ENNReal.ofReal (poissonKernel 0 w (toUnitCircle x)) * boundaryEnorm g x
        _ ≤ ∫⁻ x, (4 : ℝ≥0∞) * boundaryEnorm g x := lintegral_mono fun x ↦ mul_le_mul_left
            ((ENNReal.ofReal_le_ofReal (hK4 x)).trans_eq (by norm_num)) _
        _ = 4 * ⨍⁻ x in ball y t, boundaryEnorm g x ∂volume := by
          rw [lintegral_const_mul'' _ hG_ae, setLAverage_eq, hball_univ,
            Measure.restrict_univ, UnitAddCircle.measure_univ, div_one]
        _ ≤ 32 * TauCeti.uncenteredMaximalFunction volume (boundaryEnorm g) x₀ := by
          have h1 := TauCeti.setLAverage_le_uncenteredMaximalFunction volume (boundaryEnorm g) hxy
          simp only [eNorm_eq_self] at h1
          exact (mul_le_mul_right h1 4).trans (mul_le_mul_left (by norm_num : (4 : ℝ≥0∞) ≤ 32) _)
    · push Not at hthalf
      have hpt : ∀ x : UnitAddCircle,
          ENNReal.ofReal (poissonKernel 0 w (toUnitCircle x)) * boundaryEnorm g x ≤
            ∑' k : ℕ, ENNReal.ofReal (16 * (1 / 2 : ℝ) ^ k) *
              (volume (ball y ((2 : ℝ) ^ k * t)))⁻¹ *
              (ball y ((2 : ℝ) ^ k * t)).indicator (boundaryEnorm g) x := fun x ↦ by
        have hex : ∃ k : ℕ, x ∈ ball y ((2 : ℝ) ^ k * t) :=
          let ⟨k, hk⟩ := exists_two_pow_mul_gt_one ht0
          ⟨k, (dist_eq_norm x y ▸ norm_unitAddCircle_le _).trans_lt (by linarith)⟩
        classical
        let k₀ : ℕ := Nat.find hex
        have hvol_le : volume (ball y ((2 : ℝ) ^ k₀ * t)) ≤
            ENNReal.ofReal (2 * ((2 : ℝ) ^ k₀ * t)) := by
          rw [volume_ball_unitAddCircle]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
        have hK_le : poissonKernel 0 w (toUnitCircle x) ≤
            (16 * (1 / 2 : ℝ) ^ k₀) * (2 * ((2 : ℝ) ^ k₀ * t))⁻¹ := by
          refine (poissonKernel_unitAddCircle_le ht0 hthalf).trans ?_
          rcases eq_or_ne k₀ 0 with hk0 | hkpos
          · rw [hk0, pow_zero, pow_zero, mul_one, one_mul]
            exact (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht0)
              (le_add_of_nonneg_right (sq_nonneg _))).trans
              ((by field_simp [ht0.ne']; ring : 2 * t / t ^ 2 = 4 * (2 * t)⁻¹).trans_le
                (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
          · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
            have hnot_m : (2 : ℝ) ^ m * t ≤ dist x y := not_lt.mp (Nat.find_min hex (by omega))
            have hsq : ((2 : ℝ) ^ m * t) ^ 2 ≤ t ^ 2 + dist x y ^ 2 :=
              ((sq_le_sq₀ (by positivity) dist_nonneg).mpr hnot_m).trans
                (le_add_of_nonneg_left (sq_nonneg t))
            refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq).trans_eq ?_
            rw [hm, Nat.succ_eq_add_one, pow_succ', one_div_pow]; field_simp [ht0.ne']; ring
        refine le_trans ?_ (_root_.le_tsum _ k₀)
        rw [indicator_of_mem (Nat.find_spec hex)]
        refine mul_le_mul_left ((ENNReal.ofReal_le_ofReal hK_le).trans ?_) _
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
        exact mul_le_mul_right (ENNReal.inv_le_inv.mpr hvol_le) _
      calc ∫⁻ x, ENNReal.ofReal (poissonKernel 0 w (toUnitCircle x)) * boundaryEnorm g x
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (16 * (1 / 2 : ℝ) ^ k) *
              ⨍⁻ x in ball y ((2 : ℝ) ^ k * t), boundaryEnorm g x ∂volume :=
          (lintegral_mono hpt).trans_eq (by
            rw [lintegral_tsum fun k ↦ (hG_ae.indicator measurableSet_ball).const_mul _]
            exact tsum_congr fun k ↦ by
              rw [lintegral_const_mul'' _ (hG_ae.indicator measurableSet_ball),
                lintegral_indicator measurableSet_ball, setLAverage_eq, ENNReal.div_eq_inv_mul,
                mul_assoc])
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (16 * (1 / 2 : ℝ) ^ k) *
              TauCeti.uncenteredMaximalFunction volume (boundaryEnorm g) x₀ := by
          refine _root_.tsum_le_tsum fun k ↦ mul_le_mul_right ?_ _
          have hx₀_mem : x₀ ∈ ball y ((2 : ℝ) ^ k * t) :=
            hxy.trans_le (by have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); nlinarith)
          simpa only [eNorm_eq_self] using
            TauCeti.setLAverage_le_uncenteredMaximalFunction volume (boundaryEnorm g) hx₀_mem
        _ = 32 * TauCeti.uncenteredMaximalFunction volume (boundaryEnorm g) x₀ := by
          rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (summable_geometric_two.mul_left 16), tsum_mul_left, tsum_geometric_two]; norm_num
  · simp [poissonUpperFn, ht1]

private lemma weighted_tsum_planarPoissonIntegral_sq_le {C : ℝ} (hC : 0 ≤ C)
    {ζ_seq : ℕ → ℂ} (hζ : ∀ n : ℕ, ζ_seq n ∈ ball (0 : ℂ) 1) {wgt : ℕ → ℝ≥0∞}
    (hsq : ∀ a len : ℝ, 0 < len → len ≤ 1 →
      (∑' n : ℕ, (carlesonSquare a len).indicator (fun _ ↦ wgt n) (ζ_seq n)) ≤
        ENNReal.ofReal (C * len))
    {g : ℂ → ℝ} (hg : CircleIntegrable g 0 1) (hg2 : CircleIntegrable (fun ζ ↦ (g ζ) ^ 2) 0 1) :
    (∑' n : ℕ, ENNReal.ofReal ((TauCeti.planarPoissonIntegral g 0 1 (ζ_seq n)) ^ 2) * wgt n) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 25 * C * Real.circleAverage (fun ζ ↦ (g ζ) ^ 2) 0 1) := by
  let pPt : ℕ → UnitAddCircle × ℝ := fun n ↦ ((argTurn (ζ_seq n) : UnitAddCircle), 1 - ‖ζ_seq n‖)
  let ν : Measure (UnitAddCircle × ℝ) := Measure.sum fun n : ℕ ↦ wgt n • Measure.dirac (pPt n)
  have hC_coe : (C.toNNReal : ℝ≥0∞) = ENNReal.ofReal C := rfl
  have hν : MeasureTheory.IsCarlesonMeasureWith C.toNNReal volume ν := by
    refine ⟨?_, fun c r hr ↦ ?_⟩
    · rw [Measure.sum_apply _ (MeasurableSet.univ.prod measurableSet_Iic)]
      refine tsum_eq_zero_iff.mpr fun n ↦ ?_
      have hnot : pPt n ∉ Set.univ ×ˢ Iic (0 : ℝ) := fun h ↦ by
        linarith [sub_pos.mpr (mem_ball_zero_iff.mp (hζ n)), show 1 - ‖ζ_seq n‖ ≤ 0 from h.2]
      simp [Measure.dirac_apply' _ (MeasurableSet.univ.prod measurableSet_Iic), hnot]
    · rw [Measure.sum_apply _ (MeasureTheory.measurableSet_carlesonTent c r),
        volume_ball_unitAddCircle, hC_coe]
      by_cases hr_half : 1 / 2 ≤ r
      · rw [min_eq_left (by linarith), ENNReal.ofReal_one, mul_one]
        refine (_root_.tsum_le_tsum (g := fun n ↦ (carlesonSquare 0 1).indicator (fun _ ↦ wgt n)
          (ζ_seq n)) fun n ↦ ?_).trans ((hsq 0 1 one_pos le_rfl).trans_eq (by rw [mul_one]))
        dsimp only; rw [carlesonSquare_len_one, indicator_of_mem (hζ n), smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (MeasureTheory.measurableSet_carlesonTent c r)]
        by_cases hm : pPt n ∈ MeasureTheory.carlesonTent c r <;> simp [hm]
      · push Not at hr_half
        obtain ⟨c₀, rfl⟩ := QuotientAddGroup.mk_surjective c
        rw [min_eq_right (by linarith), ← ENNReal.ofReal_mul hC]
        refine (_root_.tsum_le_tsum fun n ↦ ?_).trans
          (hsq (c₀ - r) (2 * r) (by positivity) (by linarith))
        rw [smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (MeasureTheory.measurableSet_carlesonTent _ r)]
        by_cases hm : pPt n ∈ MeasureTheory.carlesonTent (c₀ : UnitAddCircle) r
        · have hsq_mem : ζ_seq n ∈ carlesonSquare (c₀ - r) (2 * r) := by
            rw [MeasureTheory.mem_carlesonTent_iff] at hm
            refine ⟨hζ n, ?_, by linarith [hm.2.2]⟩
            let k : ℤ := round (argTurn (ζ_seq n) - c₀); let t' : ℝ := argTurn (ζ_seq n) - k
            have hdist : |t' - c₀| < r := by
              have hd := hm.1
              rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] at hd
              rwa [show t' - c₀ = argTurn (ζ_seq n) - c₀ - k by dsimp [t']; ring]
            exact ⟨t', by obtain ⟨hl, hu⟩ := abs_lt.mp hdist; exact ⟨by linarith, by linarith⟩,
              (exp_two_pi_I_mul_sub_int (ζ_seq n) k).symm⟩
          simp [hm, hsq_mem]
        · simp [hm]
  obtain ⟨hu_meas, hN_le⟩ := nontangentialMaximal_poisson_le hg
  have hG_meas : AEMeasurable (fun x ↦ ‖boundaryEnorm g x‖ₑ) volume :=
    by simpa [boundaryEnorm] using
      (integrable_unitAddCircle_of_circleIntegrable hg).abs.aemeasurable.ennreal_ofReal
  have hD := isDoublingMeasureWith_unitAddCircle
  have hcarl := MeasureTheory.lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction_one
    hD hν (u := poissonUpperFn g) (by simpa using hu_meas.aemeasurable) (p := 2) two_pos
  have hM := hD.lintegral_rpow_uncenteredMaximalFunction_ennreal_le hG_meas (p := 2) one_lt_two
  rw [← TauCeti.uncenteredMaximalFunction_enorm] at hM
  have hlhs : (∑' n : ℕ, ENNReal.ofReal ((TauCeti.planarPoissonIntegral g 0 1 (ζ_seq n)) ^ 2) *
      wgt n) = ∫⁻ q, ‖poissonUpperFn g q‖ₑ ^ (2 : ℝ) ∂ν := by
    rw [lintegral_sum_measure]; refine tsum_congr fun n ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ (by simpa using hu_meas.pow_const (2 : ℝ)),
      mul_comm]; congr 1
    have ht_mem : (pPt n).2 ∈ Ioc (0 : ℝ) 1 :=
      ⟨sub_pos.mpr (mem_ball_zero_iff.mp (hζ n)), by linarith [norm_nonneg (ζ_seq n)]⟩
    have hdisk_n : poissonDiskPt (pPt n) = ζ_seq n := by
      simp only [poissonDiskPt, pPt, ht_mem, ↓reduceIte, sub_sub_cancel, toUnitCircle_coe,
        exp_two_pi_I_mul_argTurn, norm_mul_argProj]
    simp only [poissonUpperFn, ht_mem, ↓reduceIte, hdisk_n, eNorm_eq_self, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hrhs_int : ∫⁻ x : UnitAddCircle, ‖boundaryEnorm g x‖ₑ ^ (2 : ℝ) ∂volume =
      ENNReal.ofReal (Real.circleAverage (fun ζ ↦ (g ζ) ^ 2) 0 1) := by
    rw [circleAverage_zero_one_eq_integral_unitAddCircle,
      ofReal_integral_eq_lintegral_ofReal (integrable_unitAddCircle_of_circleIntegrable hg2)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun x ↦ by simp only [boundaryEnorm, eNorm_eq_self, ENNReal.rpow_two, sq,
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul_abs_self]
  rw [hlhs]
  calc ∫⁻ q, ‖poissonUpperFn g q‖ₑ ^ (2 : ℝ) ∂ν
    _ ≤ C.toNNReal * (2 : ℝ≥0∞) ^ 6 * ∫⁻ x, ((32 : ℝ≥0∞) *
          TauCeti.uncenteredMaximalFunction volume (boundaryEnorm g) x) ^ (2 : ℝ) ∂volume :=
      hcarl.trans (mul_le_mul_right (lintegral_mono fun x ↦
        ENNReal.rpow_le_rpow (hN_le x) zero_le_two) _)
    _ = C.toNNReal * (2 : ℝ≥0∞) ^ 6 * ((32 : ℝ≥0∞) ^ (2 : ℝ) *
          ∫⁻ x, TauCeti.uncenteredMaximalFunction volume (boundaryEnorm g) x ^ (2 : ℝ) ∂volume) :=
      by rw [lintegral_congr fun _ ↦ ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
        lintegral_const_mul _
          ((TauCeti.measurable_uncenteredMaximalFunction volume (boundaryEnorm g)).pow_const 2)]
    _ ≤ C.toNNReal * (2 : ℝ≥0∞) ^ 6 * ((32 : ℝ≥0∞) ^ (2 : ℝ) *
          (ENNReal.ofReal (2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1)) * (2 : ℝ≥0∞) ^ 6 *
            ∫⁻ x, ‖boundaryEnorm g x‖ₑ ^ (2 : ℝ) ∂volume)) :=
      mul_le_mul_right (mul_le_mul_right hM _) _
    _ = ENNReal.ofReal ((2 : ℝ) ^ 25 * C * Real.circleAverage (fun ζ ↦ (g ζ) ^ 2) 0 1) := by
      have havg_nn : 0 ≤ Real.circleAverage (fun ζ ↦ (g ζ) ^ 2) 0 1 :=
        Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _
      rw [hrhs_int, hC_coe, ENNReal.rpow_two,
        show (2 : ℝ) * (2 : ℝ) ^ (2 : ℝ) / (2 - 1) = 8 by norm_num,
        show (2 : ℝ≥0∞) ^ 6 = ENNReal.ofReal 64 by norm_num,
        show (32 : ℝ≥0∞) ^ 2 = ENNReal.ofReal 1024 by norm_num, ← ENNReal.ofReal_mul hC,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring

/-- Quantitative **Carleson $L^2$ Poisson trace embedding**: if
`carlesonCountingMeasure z (carlesonSquare a len) ≤ ENNReal.ofReal (C * len)` for all `0 < len ≤ 1`
(`0 ≤ C`), then `∑' n, ENNReal.ofReal ((planarPoissonIntegral g 0 1 (z n))^2 * (1 - ‖z n‖^2)) ≤
ENNReal.ofReal (2^25 * C * circleAverage (g^2) 0 1)`. -/
theorem tsum_planarPoissonIntegral_sq_le_of_carlesonSquare_bound {C : ℝ} {z : ℕ → ℂ}
    (hC : 0 ≤ C) (hz : ∀ n : ℕ, z n ∈ ball (0 : ℂ) 1)
    (hsq : ∀ a len : ℝ, 0 < len → len ≤ 1 →
      carlesonCountingMeasure z (carlesonSquare a len) ≤ ENNReal.ofReal (C * len))
    {g : ℂ → ℝ} (hg : CircleIntegrable g 0 1) (hg2 : CircleIntegrable (fun ζ ↦ (g ζ) ^ 2) 0 1) :
    (∑' n : ℕ,
      ENNReal.ofReal ((TauCeti.planarPoissonIntegral g 0 1 (z n)) ^ 2 * (1 - ‖z n‖ ^ 2))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 25 * C * Real.circleAverage (fun ζ ↦ (g ζ) ^ 2) 0 1) := by
  have h := weighted_tsum_planarPoissonIntegral_sq_le hC hz
    (wgt := fun n ↦ ENNReal.ofReal (1 - ‖z n‖ ^ 2)) (fun a len h0 h1 ↦
      (le_of_eq (tsum_congr fun n ↦ by by_cases hm : z n ∈ carlesonSquare a len <;>
        simp [hm])).trans ((carlesonCountingMeasure_apply z measurableSet_carlesonSquare).symm ▸
          hsq a len h0 h1)) hg hg2
  exact (le_of_eq (tsum_congr fun n ↦ ENNReal.ofReal_mul (sq_nonneg _))).trans h

/-- Direct `IsCarlesonSeqWith M z` form of the Carleson $L^2$ Poisson trace embedding. -/
theorem IsCarlesonSeqWith.tsum_planarPoissonIntegral_sq_le {M : ℝ} {z : ℕ → ℂ}
    (hz : IsCarlesonSeqWith M z) {g : ℂ → ℝ} (hg : CircleIntegrable g 0 1)
    (hg2 : CircleIntegrable (fun ζ ↦ (g ζ) ^ 2) 0 1) :
    (∑' n : ℕ,
      ENNReal.ofReal ((TauCeti.planarPoissonIntegral g 0 1 (z n)) ^ 2 * (1 - ‖z n‖ ^ 2))) ≤
      ENNReal.ofReal ((36 * (2 : ℝ) ^ 25) * M * Real.circleAverage (fun ζ ↦ (g ζ) ^ 2) 0 1) :=
  (tsum_planarPoissonIntegral_sq_le_of_carlesonSquare_bound (by linarith [hz.1] : 0 ≤ 36 * M)
    hz.2.1 (fun a len h0 h1 ↦ hz.carlesonCountingMeasure_carlesonSquare_le a h0 h1) hg
    hg2).trans_eq (by congr 1; ring)

/-- **Rescaled-disc Carleson $L^2$ Poisson trace inequality**: for `IsCarlesonSeqWith M z`, any
`r ∈ Set.Ioo (0 : ℝ) 1` with `R = (1 + r) / 2`, and `g : ℂ → ℝ` with `CircleIntegrable g 0 R` and
`CircleIntegrable (fun ζ ↦ (g ζ) ^ 2) 0 R`, the restricted sum over `{n : ℕ | ‖z n‖ < r}` is at
most `ENNReal.ofReal ((72 * 2^25) * M * circleAverage (g^2) 0 R)` uniformly in `r`. -/
theorem IsCarlesonSeqWith.tsum_planarPoissonIntegral_rescale_sq_le {M : ℝ} {z : ℕ → ℂ}
    (hz : IsCarlesonSeqWith M z) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {g : ℂ → ℝ}
    (hg : CircleIntegrable g 0 ((1 + r) / 2))
    (hg2 : CircleIntegrable (fun ζ ↦ (g ζ) ^ 2) 0 ((1 + r) / 2)) :
    (∑' n : ℕ, if ‖z n‖ < r then
        ENNReal.ofReal ((TauCeti.planarPoissonIntegral g 0 ((1 + r) / 2) (z n)) ^ 2 *
          (1 - ‖z n‖ ^ 2))
      else 0) ≤
      ENNReal.ofReal ((72 * (2 : ℝ) ^ 25) * M *
        Real.circleAverage (fun ζ ↦ (g ζ) ^ 2) 0 ((1 + r) / 2)) := by
  let R : ℝ := (1 + r) / 2
  have hR_half : 1 / 2 < R := by dsimp [R]; linarith [hr.1]
  have hR0 : 0 < R := by linarith
  have hR_lt : R < 1 := by dsimp [R]; linarith [hr.2]
  let ζ_seq : ℕ → ℂ := fun n ↦ if ‖z n‖ < r then z n / (R : ℂ) else 0
  let wgt : ℕ → ℝ≥0∞ := fun n ↦ if ‖z n‖ < r then ENNReal.ofReal (1 - ‖z n‖ ^ 2) else 0
  have hζ_ball : ∀ n : ℕ, ζ_seq n ∈ ball (0 : ℂ) 1 := fun n ↦ by
    dsimp [ζ_seq]; split_ifs with hlt
    · rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hR0.le, div_lt_one hR0]
      dsimp [R]; linarith [hr.2]
    · exact mem_ball_self one_pos
  let gR : ℂ → ℝ := fun ζ ↦ g ((R : ℂ) * ζ)
  have hcm : ∀ θ : ℝ, (R : ℂ) * circleMap 0 1 θ = circleMap 0 ((1 + r) / 2) θ :=
    fun θ ↦ by simp [circleMap, R]
  have hgR : CircleIntegrable gR 0 1 := hg.congr fun θ _ ↦ by dsimp [gR]; rw [hcm]
  have hgR2 : CircleIntegrable (fun ζ ↦ (gR ζ) ^ 2) 0 1 :=
    hg2.congr fun θ _ ↦ by dsimp [gR]; rw [hcm]
  have hsq : ∀ a len : ℝ, 0 < len → len ≤ 1 →
      (∑' n : ℕ, (carlesonSquare a len).indicator (fun _ ↦ wgt n) (ζ_seq n)) ≤
        ENNReal.ofReal ((72 * M) * len) := fun a len hlen0 _ ↦ by
    by_cases hsmall : len ≤ (1 - R) / R
    · suffices hzero : ∀ n : ℕ, (carlesonSquare a len).indicator (fun _ ↦ wgt n) (ζ_seq n) = 0 by
        simp [hzero]
      intro n; by_cases hlt : ‖z n‖ < r
      · suffices hnot : ζ_seq n ∉ carlesonSquare a len by simp [hnot]
        intro hm; have hrad := hm.2.2
        simp only [ζ_seq, hlt, ↓reduceIte, norm_div, Complex.norm_of_nonneg hR0.le] at hrad
        have h1 : R - ‖z n‖ ≤ 1 - R := by
          rw [show R - ‖z n‖ = R * (1 - ‖z n‖ / R) by field_simp [hR0.ne']]
          exact (mul_le_mul_of_nonneg_left (hrad.trans hsmall) hR0.le).trans_eq
            (mul_div_cancel₀ _ hR0.ne')
        dsimp [R] at h1; linarith
      · simp [wgt, hlt]
    · push Not at hsmall
      let L' : ℝ := min 1 (2 * R * len)
      calc ∑' n : ℕ, (carlesonSquare a len).indicator (fun _ ↦ wgt n) (ζ_seq n)
        _ ≤ ∑' n : ℕ, (carlesonSquare a L').indicator
              (fun u : ℂ ↦ ENNReal.ofReal (1 - ‖u‖ ^ 2)) (z n) := by
          refine _root_.tsum_le_tsum fun n ↦ ?_
          by_cases hlt : ‖z n‖ < r
          · by_cases hm : ζ_seq n ∈ carlesonSquare a len
            · have hzn_mem : z n ∈ carlesonSquare a L' := by
                by_cases hL1 : L' = 1
                · rw [hL1, carlesonSquare_len_one]; exact hz.2.1 n
                · have hL'_eq : L' = 2 * R * len :=
                    min_eq_right (lt_of_not_ge fun hge ↦ hL1 (min_eq_left hge)).le
                  obtain ⟨_, harc, hrad⟩ := hm; simp only [ζ_seq, hlt, ↓reduceIte] at harc hrad
                  have harg_eq : argProj (z n / (R : ℂ)) = argProj (z n) := by
                    by_cases hz0 : z n = 0; · simp [hz0]
                    rw [div_eq_inv_mul, ← Complex.ofReal_inv]
                    exact argProj_mul_ofReal hz0 (inv_pos.mpr hR0)
                  rw [harg_eq] at harc; rcases harc with ⟨t, ⟨ht1, ht2⟩, ht_eq⟩
                  refine ⟨hz.2.1 n, ⟨t, ⟨ht1, ht2.trans_le (by rw [hL'_eq]; nlinarith)⟩, ht_eq⟩, ?_⟩
                  rw [norm_div, Complex.norm_of_nonneg hR0.le] at hrad
                  have hRlen : 1 - R < len * R := (div_lt_iff₀ hR0).mp hsmall
                  have hsub : R - ‖z n‖ ≤ R * len := by
                    have := mul_le_mul_of_nonneg_left hrad hR0.le
                    rwa [show R * (1 - ‖z n‖ / R) = R - ‖z n‖ by field_simp [hR0.ne']] at this
                  rw [hL'_eq]; linarith
              simp [hm, hzn_mem, wgt, hlt]
            · simp [hm]
          · simp [wgt, hlt]
        _ = carlesonCountingMeasure z (carlesonSquare a L') :=
          (carlesonCountingMeasure_apply z measurableSet_carlesonSquare).symm
        _ ≤ ENNReal.ofReal (36 * M * L') :=
          hz.carlesonCountingMeasure_carlesonSquare_le a (lt_min one_pos (by positivity))
            (min_le_left _ _)
        _ ≤ ENNReal.ofReal ((72 * M) * len) := by
          have hle : L' ≤ 2 * len := (min_le_right 1 (2 * R * len)).trans (by nlinarith)
          exact ENNReal.ofReal_le_ofReal (by nlinarith [hz.1])
  have hmain := weighted_tsum_planarPoissonIntegral_sq_le (by linarith [hz.1] : 0 ≤ 72 * M)
    hζ_ball hsq hgR hgR2
  have havg : Real.circleAverage (fun ζ ↦ (gR ζ) ^ 2) 0 1 =
      Real.circleAverage (fun ζ ↦ (g ζ) ^ 2) 0 ((1 + r) / 2) := by
    rw [Real.circleAverage_def, Real.circleAverage_def]
    exact congr_arg _ (intervalIntegral.integral_congr fun θ _ ↦ by dsimp [gR]; rw [hcm])
  rw [havg] at hmain
  refine (le_of_eq (tsum_congr fun n ↦ ?_)).trans (hmain.trans_eq (by congr 1; ring))
  by_cases hlt : ‖z n‖ < r
  · simp only [hlt, ↓reduceIte, ζ_seq, wgt, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [planarPoissonIntegral_rescale g hR0 (z n)]
  · simp [hlt, wgt]

end PoissonEmbedding

end Complex
