/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Local Power-Series Solution of the Simons-Cone Barrier ODE near `c = 1`

Constructs the real-analytic (`C^∞`) power-series solution `w(c) = -7/8 + ∑ aₙ (1 - c)ⁿ` of the
Bombieri–De Giorgi–Giusti barrier ODE
`2 * c * (1 - c ^ 2) * w'(c) = (7 + 8 * w(c)) - (1 - c ^ 2) * (7 + 6 * w(c)) * (1 - w(c) ^ 2)`
around the regular singular point `c = 1` on its convergence ball `Metric.ball (1 : ℝ) (1 / 10000)`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with explicit
coefficient majorant bounds and quantitative estimates near `c = 1`.

## Main definitions
- `PaperLib.Geometry.MeanCurvatureBernstein.barrierOdeRhs`: right-hand side `F(c, w)` of the
  barrier ODE.
- `PaperLib.Geometry.MeanCurvatureBernstein.barrierSeriesW`: local real-analytic solution near
  `c = 1`.

## Main results
- `PaperLib.Geometry.MeanCurvatureBernstein.barrierSeriesW_one`: endpoint value
  `barrierSeriesW 1 = -7 / 8`.
- `PaperLib.Geometry.MeanCurvatureBernstein.barrierSeriesW_analyticOnNhd`: real-analyticity on
  `Metric.ball (1 : ℝ) (1 / 10000)`.
- `PaperLib.Geometry.MeanCurvatureBernstein.barrierSeriesW_contDiffOn`: `C^∞` smoothness on
  `Metric.ball (1 : ℝ) (1 / 10000)`.
- `PaperLib.Geometry.MeanCurvatureBernstein.barrierSeriesW_hasDerivAt`,
  `PaperLib.Geometry.MeanCurvatureBernstein.barrierSeriesW_ode`: differentiability and ODE
  satisfaction on `Metric.ball (1 : ℝ) (1 / 10000)`.
- `PaperLib.Geometry.MeanCurvatureBernstein.barrierSeriesW_bounds`: local quantitative bounds on
  a left neighborhood `[1 - r, 1]` of `c = 1`.

## References
- E. Bombieri, E. De Giorgi, and E. Giusti, *Minimal cones and the Bernstein problem*,
  Invent. Math. 7 (1969), 243–268.
- E. Giusti, *Minimal Surfaces and Functions of Bounded Variation*, Birkhäuser, 1984.
- U. Massari and M. Miranda, *Minimal Surfaces of Codimension One*, North-Holland, 1984.
-/

public section

open Filter Set Topology
open scoped ContDiff ENNReal NNReal

namespace PaperLib.Geometry.MeanCurvatureBernstein

/-- Right-hand side `F(c, w) = (7 + 8w) - (1 - c²)(7 + 6w)(1 - w²)` of the Simons-cone
barrier ODE `2 c (1 - c²) w'(c) = F(c, w)`. -/
def barrierOdeRhs (c w : ℝ) : ℝ :=
  (7 + 8 * w) - (1 - c ^ 2) * (7 + 6 * w) * (1 - w ^ 2)

@[simp, grind =] theorem barrierOdeRhs_apply (c w : ℝ) :
    barrierOdeRhs c w = (7 + 8 * w) - (1 - c ^ 2) * (7 + 6 * w) * (1 - w ^ 2) := by rfl

private def seriesGrowthConst : ℝ := 10000

private def cauchyMul (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), a i * b (n - i)

private noncomputable def seriesPolyCoeff (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (if k = 0 then (105 / 256 : ℝ) else 0) +
    (143 / 32 : ℝ) * a k +
    (35 / 4 : ℝ) * cauchyMul a a k -
    6 * cauchyMul a (cauchyMul a a) k

/-- Power-series coefficients `aₙ` of `y(x) = w(1 - x) + 7/8 = ∑ aₙ xⁿ` around `x = 0`. -/
private noncomputable def seriesCoeff : ℕ → ℝ
  | 0 => 0
  | 1 => 35 / 512
  | n + 2 =>
      let prev (j : ℕ) : ℝ := if j < n + 2 then seriesCoeff j else 0
      (6 * (n + 1 : ℝ) * seriesCoeff (n + 1) - 2 * (n : ℝ) * seriesCoeff n +
        2 * seriesPolyCoeff prev (n + 1) - seriesPolyCoeff prev n) /
        (4 * (n + 2 : ℝ) + 8)

private lemma seriesCoeff_zero : seriesCoeff 0 = 0 := by rw [seriesCoeff]

private lemma seriesCoeff_one : seriesCoeff 1 = 35 / 512 := by rw [seriesCoeff]

private lemma cauchyMul_congr {a₁ a₂ b₁ b₂ : ℕ → ℝ} {k : ℕ}
    (ha : ∀ j ≤ k, a₁ j = a₂ j) (hb : ∀ j ≤ k, b₁ j = b₂ j) :
    cauchyMul a₁ b₁ k = cauchyMul a₂ b₂ k := by
  unfold cauchyMul
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [ha i hik, hb (k - i) (Nat.sub_le k i)]

private lemma seriesPolyCoeff_congr {a₁ a₂ : ℕ → ℝ} {k : ℕ}
    (ha : ∀ j ≤ k, a₁ j = a₂ j) :
    seriesPolyCoeff a₁ k = seriesPolyCoeff a₂ k := by
  unfold seriesPolyCoeff
  have h2 : ∀ j ≤ k, cauchyMul a₁ a₁ j = cauchyMul a₂ a₂ j :=
    fun j hj ↦ cauchyMul_congr (fun i hi ↦ ha i (hi.trans hj)) (fun i hi ↦ ha i (hi.trans hj))
  rw [ha k le_rfl, h2 k le_rfl, cauchyMul_congr ha h2]

private lemma seriesCoeff_add_two (n : ℕ) :
    seriesCoeff (n + 2) =
      (6 * (n + 1 : ℝ) * seriesCoeff (n + 1) - 2 * (n : ℝ) * seriesCoeff n +
        2 * seriesPolyCoeff seriesCoeff (n + 1) - seriesPolyCoeff seriesCoeff n) /
        (4 * (n + 2 : ℝ) + 8) := by
  rw [seriesCoeff]
  dsimp only
  rw [seriesPolyCoeff_congr (a₂ := seriesCoeff) (k := n + 1)
      (fun j hj ↦ by split_ifs <;> [rfl; omega]),
    seriesPolyCoeff_congr (a₂ := seriesCoeff) (k := n)
      (fun j hj ↦ by split_ifs <;> [rfl; omega])]

private lemma sum_inv_sq_le_two (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / ((i + 1 : ℝ) ^ 2) ≤ 2 := by
  have htele (n : ℕ) :
      ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i + 1 : ℝ) ^ 2) ≤ 2 - 1 / (n + 1 : ℝ) := by
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hm2 : (0 : ℝ) < (m + 2 : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 2 : ℝ) ^ 2) ≤ 1 / (m + 1 : ℝ) - 1 / (m + 2 : ℝ) := by
        rw [div_sub_div _ _ hm.ne' hm2.ne', div_le_div_iff₀ (sq_pos_of_pos hm2) (mul_pos hm hm2)]
        nlinarith
      have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      linarith
  have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
  linarith [htele k]

private lemma sum_inv_sq_conv_le (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1),
      (1 : ℝ) / ((i + 1 : ℝ) ^ 2) * (1 / (((k - i : ℕ) : ℝ) + 1) ^ 2) ≤
        16 / ((k + 1 : ℝ) ^ 2) := by
  have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (1 : ℝ) / ((i + 1 : ℝ) ^ 2) * (1 / (((k - i : ℕ) : ℝ) + 1) ^ 2) ≤
        (4 / ((k + 1 : ℝ) ^ 2)) *
          (1 / ((i + 1 : ℝ) ^ 2) + 1 / (((k - i : ℕ) : ℝ) + 1) ^ 2) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have ha : (0 : ℝ) < (i + 1 : ℝ) := by positivity
    have hb : (0 : ℝ) < ((k - i : ℕ) : ℝ) + 1 := by positivity
    have hsum : (k + 1 : ℝ) ≤ (i + 1 : ℝ) + (((k - i : ℕ) : ℝ) + 1) := by
      have : (k - i : ℕ) + i = k := Nat.sub_add_cancel hik
      have hcast : ((k - i : ℕ) : ℝ) + (i : ℝ) = (k : ℝ) := by exact_mod_cast this
      linarith
    rcases le_or_gt (i + 1 : ℝ) (((k - i : ℕ) : ℝ) + 1) with hle | hlt
    · have hb2 : (k + 1 : ℝ) ≤ 2 * (((k - i : ℕ) : ℝ) + 1) := by linarith
      have hsq : ((k + 1 : ℝ) ^ 2) ≤ 4 * ((((k - i : ℕ) : ℝ) + 1) ^ 2) := by nlinarith
      have hinv : (1 : ℝ) / ((((k - i : ℕ) : ℝ) + 1) ^ 2) ≤ 4 / ((k + 1 : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hb) (sq_pos_of_pos hkpos)]; linarith
      have h1 : (1 : ℝ) / ((i + 1 : ℝ) ^ 2) * (1 / ((((k - i : ℕ) : ℝ) + 1) ^ 2)) ≤
          (1 : ℝ) / ((i + 1 : ℝ) ^ 2) * (4 / ((k + 1 : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      have hnonneg : (0 : ℝ) ≤ (4 / ((k + 1 : ℝ) ^ 2)) * (1 / ((((k - i : ℕ) : ℝ) + 1) ^ 2)) := by
        positivity
      linarith
    · have ha2 : (k + 1 : ℝ) ≤ 2 * (i + 1 : ℝ) := by linarith
      have hsq : ((k + 1 : ℝ) ^ 2) ≤ 4 * ((i + 1 : ℝ) ^ 2) := by nlinarith
      have hinv : (1 : ℝ) / ((i + 1 : ℝ) ^ 2) ≤ 4 / ((k + 1 : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos ha) (sq_pos_of_pos hkpos)]; linarith
      have h1 : (1 : ℝ) / ((i + 1 : ℝ) ^ 2) * (1 / ((((k - i : ℕ) : ℝ) + 1) ^ 2)) ≤
          (4 / ((k + 1 : ℝ) ^ 2)) * (1 / ((((k - i : ℕ) : ℝ) + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
      have hnonneg : (0 : ℝ) ≤ (4 / ((k + 1 : ℝ) ^ 2)) * (1 / ((i + 1 : ℝ) ^ 2)) := by
        positivity
      linarith
  have hsum_le := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_le
  have hrev : ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / ((((k - i : ℕ) : ℝ) + 1) ^ 2) =
      ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / ((i + 1 : ℝ) ^ 2) := by
    rw [← Finset.sum_range_reflect (fun i ↦ (1 : ℝ) / ((i + 1 : ℝ) ^ 2)) (k + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have : k + 1 - 1 - i = k - i := by omega
    rw [this]
  rw [hrev] at hsum_le
  have htwo := sum_inv_sq_le_two k
  have h4pos : (0 : ℝ) ≤ 4 / ((k + 1 : ℝ) ^ 2) := by positivity
  calc
    ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / ((i + 1 : ℝ) ^ 2) * (1 / (((k - i : ℕ) : ℝ) + 1) ^ 2)
      ≤ (4 / ((k + 1 : ℝ) ^ 2)) *
          (∑ i ∈ Finset.range (k + 1), (1 : ℝ) / ((i + 1 : ℝ) ^ 2) +
            ∑ i ∈ Finset.range (k + 1), (1 : ℝ) / ((i + 1 : ℝ) ^ 2)) := hsum_le
    _ ≤ (4 / ((k + 1 : ℝ) ^ 2)) * (2 + 2) := by gcongr
    _ = 16 / ((k + 1 : ℝ) ^ 2) := by ring

private lemma abs_cauchyMul_le {a b : ℕ → ℝ} {k : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ j ≤ k, |a j| ≤ A * seriesGrowthConst ^ j / ((j + 1 : ℝ) ^ 2))
    (hb : ∀ j ≤ k, |b j| ≤ B * seriesGrowthConst ^ j / ((j + 1 : ℝ) ^ 2)) :
    |cauchyMul a b k| ≤ 16 * A * B * seriesGrowthConst ^ k / ((k + 1 : ℝ) ^ 2) := by
  unfold cauchyMul
  calc
    |∑ i ∈ Finset.range (k + 1), a i * b (k - i)|
      ≤ ∑ i ∈ Finset.range (k + 1), |a i * b (k - i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1),
          (A * B * seriesGrowthConst ^ k) *
            ((1 / ((i + 1 : ℝ) ^ 2)) * (1 / (((k - i : ℕ) : ℝ) + 1) ^ 2)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul]
        have h1 := ha i hik
        have h2 := hb (k - i) (Nat.sub_le k i)
        have hpow : seriesGrowthConst ^ i * seriesGrowthConst ^ (k - i) =
            seriesGrowthConst ^ k := by
          rw [← pow_add, Nat.add_sub_of_le hik]
        have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by unfold seriesGrowthConst; positivity)
        calc
          |a i| * |b (k - i)|
            ≤ (A * seriesGrowthConst ^ i / ((i + 1 : ℝ) ^ 2)) *
                (B * seriesGrowthConst ^ (k - i) / (((k - i : ℕ) : ℝ) + 1) ^ 2) := hmul
          _ = (A * B * (seriesGrowthConst ^ i * seriesGrowthConst ^ (k - i))) *
                ((1 / ((i + 1 : ℝ) ^ 2)) * (1 / (((k - i : ℕ) : ℝ) + 1) ^ 2)) := by ring
          _ = (A * B * seriesGrowthConst ^ k) *
                ((1 / ((i + 1 : ℝ) ^ 2)) * (1 / (((k - i : ℕ) : ℝ) + 1) ^ 2)) := by rw [hpow]
    _ = (A * B * seriesGrowthConst ^ k) *
          ∑ i ∈ Finset.range (k + 1),
            (1 / ((i + 1 : ℝ) ^ 2)) * (1 / (((k - i : ℕ) : ℝ) + 1) ^ 2) := by rw [← Finset.mul_sum]
    _ ≤ (A * B * seriesGrowthConst ^ k) * (16 / ((k + 1 : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_conv_le k) (by unfold seriesGrowthConst; positivity)
    _ = 16 * A * B * seriesGrowthConst ^ k / ((k + 1 : ℝ) ^ 2) := by ring

private lemma abs_seriesPolyCoeff_le {a : ℕ → ℝ} {k : ℕ}
    (ha : ∀ j ≤ k, |a j| ≤ seriesGrowthConst ^ j / ((j + 1 : ℝ) ^ 2)) :
    |seriesPolyCoeff a k| ≤ 2000 * seriesGrowthConst ^ k / ((k + 1 : ℝ) ^ 2) := by
  have ha1 : ∀ j ≤ k, |a j| ≤ 1 * seriesGrowthConst ^ j / ((j + 1 : ℝ) ^ 2) :=
    fun j hj ↦ by simpa using ha j hj
  have h2 : ∀ j ≤ k, |cauchyMul a a j| ≤ 16 * seriesGrowthConst ^ j / ((j + 1 : ℝ) ^ 2) := by
    intro j hj
    simpa using abs_cauchyMul_le (k := j) zero_le_one zero_le_one
      (fun i hi ↦ ha1 i (hi.trans hj)) (fun i hi ↦ ha1 i (hi.trans hj))
  have h3 : |cauchyMul a (cauchyMul a a) k| ≤
      256 * seriesGrowthConst ^ k / ((k + 1 : ℝ) ^ 2) := by
    have := abs_cauchyMul_le (k := k) zero_le_one (by norm_num : (0 : ℝ) ≤ 16) ha1 h2
    linarith
  have hc0 : |(if k = 0 then (105 / 256 : ℝ) else 0)| ≤
      seriesGrowthConst ^ k / ((k + 1 : ℝ) ^ 2) := by
    split_ifs with hk
    · subst hk; norm_num [seriesGrowthConst]
    · rw [abs_zero]; unfold seriesGrowthConst; positivity
  set B := seriesGrowthConst ^ k / ((k + 1 : ℝ) ^ 2)
  have hB : 0 ≤ B := by unfold B seriesGrowthConst; positivity
  have h2k : |cauchyMul a a k| ≤ 16 * B := by simpa [B, mul_div_assoc] using h2 k le_rfl
  have h3k : |cauchyMul a (cauchyMul a a) k| ≤ 256 * B := by simpa [B, mul_div_assoc] using h3
  have hak : |a k| ≤ B := ha k le_rfl
  unfold seriesPolyCoeff
  have htri1 := abs_sub ((if k = 0 then (105 / 256 : ℝ) else 0) +
      (143 / 32 : ℝ) * a k + (35 / 4 : ℝ) * cauchyMul a a k)
      (6 * cauchyMul a (cauchyMul a a) k)
  have htri2 := abs_add_le ((if k = 0 then (105 / 256 : ℝ) else 0) + (143 / 32 : ℝ) * a k)
      ((35 / 4 : ℝ) * cauchyMul a a k)
  have htri3 := abs_add_le (if k = 0 then (105 / 256 : ℝ) else 0) ((143 / 32 : ℝ) * a k)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] at htri1
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 35 / 4)] at htri2
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 143 / 32)] at htri3
  have : 2000 * seriesGrowthConst ^ k / ((k + 1 : ℝ) ^ 2) = 2000 * B := by
    unfold B; ring
  linarith

private lemma abs_seriesCoeff_le (n : ℕ) :
    |seriesCoeff n| ≤ seriesGrowthConst ^ n / ((n + 1 : ℝ) ^ 2) := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      rw [seriesCoeff_zero, abs_zero]
      unfold seriesGrowthConst; positivity
    | 1 =>
      rw [seriesCoeff_one]
      norm_num [seriesGrowthConst]
    | k + 2 =>
      rw [seriesCoeff_add_two]
      have hden : (0 : ℝ) < 4 * (k + 2 : ℝ) + 8 := by positivity
      rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
      have ha1 : |seriesCoeff (k + 1)| ≤ seriesGrowthConst ^ (k + 1) / ((k + 2 : ℝ) ^ 2) := by
        convert ih (k + 1) (by omega) using 2; push_cast; ring
      have ha0 : |seriesCoeff k| ≤ seriesGrowthConst ^ k / ((k + 1 : ℝ) ^ 2) := ih k (by omega)
      have hb1 : |seriesPolyCoeff seriesCoeff (k + 1)| ≤
          2000 * seriesGrowthConst ^ (k + 1) / ((k + 2 : ℝ) ^ 2) := by
        convert abs_seriesPolyCoeff_le (k := k + 1) (fun j hj ↦ ih j (by omega)) using 2
        push_cast; ring
      have hb0 : |seriesPolyCoeff seriesCoeff k| ≤
          2000 * seriesGrowthConst ^ k / ((k + 1 : ℝ) ^ 2) :=
        abs_seriesPolyCoeff_le (k := k) (fun j hj ↦ ih j (by omega))
      have hC : seriesGrowthConst = 10000 := rfl
      have hCk : (0 : ℝ) < seriesGrowthConst ^ k := by rw [hC]; positivity
      have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hk2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      have hk3 : (0 : ℝ) < (k + 3 : ℝ) := by positivity
      have hinv1 : (1 : ℝ) / ((k + 2 : ℝ) ^ 2) ≤ (9 / 4 : ℝ) / ((k + 3 : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hk2) (sq_pos_of_pos hk3)]; nlinarith
      have hinv0 : (1 : ℝ) / ((k + 1 : ℝ) ^ 2) ≤ 9 / ((k + 3 : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hk1) (sq_pos_of_pos hk3)]; nlinarith
      have hCpow1 : seriesGrowthConst ^ (k + 1) = seriesGrowthConst * seriesGrowthConst ^ k :=
        pow_succ' _ _
      have hCpow2 : seriesGrowthConst ^ (k + 2) =
          seriesGrowthConst * seriesGrowthConst * seriesGrowthConst ^ k := by
        rw [pow_succ', pow_succ', mul_assoc]
      have htri : |6 * (k + 1 : ℝ) * seriesCoeff (k + 1) - 2 * (k : ℝ) * seriesCoeff k +
          2 * seriesPolyCoeff seriesCoeff (k + 1) - seriesPolyCoeff seriesCoeff k| ≤
          6 * (k + 1 : ℝ) * |seriesCoeff (k + 1)| + 2 * (k : ℝ) * |seriesCoeff k| +
          2 * |seriesPolyCoeff seriesCoeff (k + 1)| + |seriesPolyCoeff seriesCoeff k| := by
        have t1 := abs_sub (6 * (k + 1 : ℝ) * seriesCoeff (k + 1) - 2 * (k : ℝ) * seriesCoeff k +
            2 * seriesPolyCoeff seriesCoeff (k + 1)) (seriesPolyCoeff seriesCoeff k)
        have t2 := abs_add_le (6 * (k + 1 : ℝ) * seriesCoeff (k + 1) - 2 * (k : ℝ) * seriesCoeff k)
            (2 * seriesPolyCoeff seriesCoeff (k + 1))
        have t3 := abs_sub (6 * (k + 1 : ℝ) * seriesCoeff (k + 1)) (2 * (k : ℝ) * seriesCoeff k)
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6 * (k + 1 : ℝ)),
          abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))] at t3
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t2
        linarith
      have hterm1 : 6 * (k + 1 : ℝ) * |seriesCoeff (k + 1)| ≤
          6 * (k + 1 : ℝ) * ((9 / 4 : ℝ) * seriesGrowthConst ^ (k + 1) / ((k + 3 : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |seriesCoeff (k + 1)|
            ≤ seriesGrowthConst ^ (k + 1) * (1 / ((k + 2 : ℝ) ^ 2)) := by
              rw [mul_one_div]; exact ha1
          _ ≤ seriesGrowthConst ^ (k + 1) * ((9 / 4 : ℝ) / ((k + 3 : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hinv1 (by rw [hCpow1, hC]; positivity)
          _ = (9 / 4 : ℝ) * seriesGrowthConst ^ (k + 1) / ((k + 3 : ℝ) ^ 2) := by ring
      have hterm2 : 2 * (k : ℝ) * |seriesCoeff k| ≤
          2 * (k : ℝ) * (9 * seriesGrowthConst ^ k / ((k + 3 : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |seriesCoeff k|
            ≤ seriesGrowthConst ^ k * (1 / ((k + 1 : ℝ) ^ 2)) := by rw [mul_one_div]; exact ha0
          _ ≤ seriesGrowthConst ^ k * (9 / ((k + 3 : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hinv0 hCk.le
          _ = 9 * seriesGrowthConst ^ k / ((k + 3 : ℝ) ^ 2) := by ring
      have hterm3 : 2 * |seriesPolyCoeff seriesCoeff (k + 1)| ≤
          9000 * seriesGrowthConst ^ (k + 1) / ((k + 3 : ℝ) ^ 2) := by
        calc 2 * |seriesPolyCoeff seriesCoeff (k + 1)|
            ≤ 2 * (2000 * seriesGrowthConst ^ (k + 1) / ((k + 2 : ℝ) ^ 2)) := by linarith
          _ = 4000 * seriesGrowthConst ^ (k + 1) * (1 / ((k + 2 : ℝ) ^ 2)) := by ring
          _ ≤ 4000 * seriesGrowthConst ^ (k + 1) * ((9 / 4 : ℝ) / ((k + 3 : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hinv1 (by rw [hCpow1, hC]; positivity)
          _ = 9000 * seriesGrowthConst ^ (k + 1) / ((k + 3 : ℝ) ^ 2) := by ring
      have hterm4 : |seriesPolyCoeff seriesCoeff k| ≤
          18000 * seriesGrowthConst ^ k / ((k + 3 : ℝ) ^ 2) := by
        calc |seriesPolyCoeff seriesCoeff k|
            ≤ 2000 * seriesGrowthConst ^ k * (1 / ((k + 1 : ℝ) ^ 2)) := by
              rw [mul_one_div]; exact hb0
          _ ≤ 2000 * seriesGrowthConst ^ k * (9 / ((k + 3 : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hinv0 (by positivity)
          _ = 18000 * seriesGrowthConst ^ k / ((k + 3 : ℝ) ^ 2) := by ring
      have hgoal :
          6 * (k + 1 : ℝ) * ((9 / 4 : ℝ) * seriesGrowthConst ^ (k + 1) / ((k + 3 : ℝ) ^ 2)) +
          2 * (k : ℝ) * (9 * seriesGrowthConst ^ k / ((k + 3 : ℝ) ^ 2)) +
          9000 * seriesGrowthConst ^ (k + 1) / ((k + 3 : ℝ) ^ 2) +
          18000 * seriesGrowthConst ^ k / ((k + 3 : ℝ) ^ 2) ≤
          seriesGrowthConst ^ (k + 2) / ((k + 3 : ℝ) ^ 2) * (4 * (k + 2 : ℝ) + 8) := by
        have hsq : (0 : ℝ) < (k + 3 : ℝ) ^ 2 := sq_pos_of_pos hk3
        have hnum :
            6 * (k + 1 : ℝ) * ((9 / 4 : ℝ) * (10000 * seriesGrowthConst ^ k)) +
            2 * (k : ℝ) * (9 * seriesGrowthConst ^ k) +
            9000 * (10000 * seriesGrowthConst ^ k) +
            18000 * seriesGrowthConst ^ k ≤
            (10000 * 10000 * seriesGrowthConst ^ k) * (4 * (k + 2 : ℝ) + 8) := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith
        have hdiv := div_le_div_of_nonneg_right hnum hsq.le
        have hl :
            6 * (k + 1 : ℝ) * ((9 / 4 : ℝ) * seriesGrowthConst ^ (k + 1) / ((k + 3 : ℝ) ^ 2)) +
            2 * (k : ℝ) * (9 * seriesGrowthConst ^ k / ((k + 3 : ℝ) ^ 2)) +
            9000 * seriesGrowthConst ^ (k + 1) / ((k + 3 : ℝ) ^ 2) +
            18000 * seriesGrowthConst ^ k / ((k + 3 : ℝ) ^ 2) =
            (6 * (k + 1 : ℝ) * ((9 / 4 : ℝ) * (10000 * seriesGrowthConst ^ k)) +
            2 * (k : ℝ) * (9 * seriesGrowthConst ^ k) +
            9000 * (10000 * seriesGrowthConst ^ k) +
            18000 * seriesGrowthConst ^ k) / ((k + 3 : ℝ) ^ 2) := by
          rw [hCpow1, hC]; ring
        have hr :
            seriesGrowthConst ^ (k + 2) / ((k + 3 : ℝ) ^ 2) * (4 * (k + 2 : ℝ) + 8) =
            ((10000 * 10000 * seriesGrowthConst ^ k) * (4 * (k + 2 : ℝ) + 8)) /
              ((k + 3 : ℝ) ^ 2) := by
          rw [hCpow2, hC]; ring
        rw [hl, hr]; exact hdiv
      have hcast : ((k + 2 : ℕ) : ℝ) + 1 = (k + 3 : ℝ) := by push_cast; ring
      rw [hcast]
      linarith

private lemma summable_norm_mul_pow_of_bound {f : ℕ → ℝ} {A x : ℝ} (hA : 0 ≤ A)
    (hx : |x| < 1 / seriesGrowthConst)
    (hf : ∀ n, |f n| ≤ A * seriesGrowthConst ^ n / ((n + 1 : ℝ) ^ 2)) :
    Summable fun n : ℕ ↦ ‖f n * x ^ n‖ := by
  have hCpos : (0 : ℝ) < seriesGrowthConst := by unfold seriesGrowthConst; norm_num
  have hlt : seriesGrowthConst * |x| < 1 := (lt_div_iff₀' hCpos).mp hx
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) hlt).mul_left A)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hsq : (1 : ℝ) ≤ ((n + 1 : ℝ) ^ 2) := by
    have : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hle : |f n| ≤ A * seriesGrowthConst ^ n :=
    (hf n).trans (div_le_self (by positivity) hsq)
  calc |f n| * |x| ^ n
      ≤ (A * seriesGrowthConst ^ n) * |x| ^ n :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = A * (seriesGrowthConst * |x|) ^ n := by rw [mul_pow]; ring

private noncomputable def seriesY (x : ℝ) : ℝ :=
  ∑' n : ℕ, seriesCoeff n * x ^ n

/-- Local analytic power-series solution `w_ser(c) = -7/8 + ∑ aₙ (1 - c)ⁿ` of the barrier ODE
around `c = 1`. -/
noncomputable def barrierSeriesW (c : ℝ) : ℝ :=
  -(7 / 8 : ℝ) + seriesY (1 - c)

theorem barrierSeriesW_one : barrierSeriesW 1 = -(7 / 8 : ℝ) := by
  unfold barrierSeriesW seriesY
  have hzero : (∑' n : ℕ, seriesCoeff n * (1 - 1 : ℝ) ^ n) = 0 := by
    rw [sub_self, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]
    simp [seriesCoeff_zero]
  rw [hzero, add_zero]

private lemma seriesY_analyticOnNhd :
    AnalyticOnNhd ℝ seriesY (Metric.ball 0 (1 / seriesGrowthConst)) := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ seriesCoeff
  have hrad : ENNReal.ofReal (1 / seriesGrowthConst) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_lt : (r : ℝ) < 1 / seriesGrowthConst := by
      have h1 : (r : ℝ≥0∞) < ENNReal.ofReal (1 / seriesGrowthConst) := hr
      rwa [← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff (by unfold seriesGrowthConst; positivity)] at h1
    refine p.le_radius_of_summable_norm ?_
    have hsum := summable_norm_mul_pow_of_bound (f := seriesCoeff) (A := 1) (x := (r : ℝ))
      zero_le_one (by rwa [abs_of_nonneg r.coe_nonneg])
      (fun n ↦ by simpa using abs_seriesCoeff_le n)
    refine hsum.congr fun n ↦ ?_
    simp [p, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg]
  have hpos : (0 : ℝ≥0∞) < p.radius :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by unfold seriesGrowthConst; positivity)) hrad
  have hana : AnalyticOnNhd ℝ p.sum (Metric.ball 0 (1 / seriesGrowthConst)) := by
    intro x hx
    have hx' : x ∈ Metric.eball 0 p.radius := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
      have hposG : 0 < 1 / seriesGrowthConst := by unfold seriesGrowthConst; positivity
      exact ((ENNReal.ofReal_lt_ofReal_iff hposG).mpr hx).trans_le hrad
    exact (p.hasFPowerSeriesOnBall hpos).analyticOnNhd x hx'
  have heq : EqOn p.sum seriesY (Metric.ball 0 (1 / seriesGrowthConst)) := by
    intro x _
    simp only [seriesY, p, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  exact hana.congr Metric.isOpen_ball heq

/-- Real-analyticity of `barrierSeriesW` on `Metric.ball (1 : ℝ) (1 / 10000)`. -/
theorem barrierSeriesW_analyticOnNhd :
    AnalyticOnNhd ℝ barrierSeriesW (Metric.ball (1 : ℝ) (1 / 10000)) := by
  have hG : (1 / 10000 : ℝ) = 1 / seriesGrowthConst := by unfold seriesGrowthConst; norm_num
  have h1 : AnalyticOnNhd ℝ (fun c : ℝ ↦ 1 - c) (Metric.ball (1 : ℝ) (1 / 10000)) :=
    analyticOnNhd_const.sub analyticOnNhd_id
  have hmaps : MapsTo (fun c : ℝ ↦ 1 - c) (Metric.ball (1 : ℝ) (1 / 10000))
      (Metric.ball (0 : ℝ) (1 / seriesGrowthConst)) := by
    intro c hc
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, hG] at hc
    exact hc
  exact analyticOnNhd_const.add (seriesY_analyticOnNhd.comp h1 hmaps)

/-- Smoothness (`C^∞`) of `barrierSeriesW` on `Metric.ball (1 : ℝ) (1 / 10000)`. -/
theorem barrierSeriesW_contDiffOn :
    ContDiffOn ℝ ∞ barrierSeriesW (Metric.ball (1 : ℝ) (1 / 10000)) :=
  barrierSeriesW_analyticOnNhd.contDiffOn_of_completeSpace

private lemma hasDerivAt_seriesY {x : ℝ} (hx : |x| < 1 / seriesGrowthConst) :
    HasDerivAt seriesY (∑' n : ℕ, (n : ℝ) * seriesCoeff n * x ^ (n - 1)) x := by
  let R : ℝ := (|x| + 1 / seriesGrowthConst) / 2
  have hCpos : (0 : ℝ) < seriesGrowthConst := by unfold seriesGrowthConst; norm_num
  have hxR : |x| < R := by unfold R; linarith
  have hRpos : 0 < R := lt_of_le_of_lt (abs_nonneg x) hxR
  have hR_lt : R < 1 / seriesGrowthConst := by unfold R; linarith
  have hq_lt : seriesGrowthConst * R < 1 := (lt_div_iff₀' hCpos).mp hR_lt
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) * seriesGrowthConst ^ n * R ^ (n - 1)
  have hu : Summable u := by
    have hq_norm : ‖seriesGrowthConst * R‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hq_lt
    have hgeom : Summable fun n : ℕ ↦ (n : ℝ) * ((seriesGrowthConst * R) ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one (k := 1) hq_norm
    have hscaled : Summable fun n : ℕ ↦ R⁻¹ * ((n : ℝ) * (seriesGrowthConst * R) ^ n) :=
      hgeom.mul_left _
    refine Summable.of_nonneg_of_le (fun n ↦ by unfold u seriesGrowthConst; positivity)
      (fun n ↦ ?_) hscaled
    cases n with
    | zero => simp [u]
    | succ m =>
      have hpow : seriesGrowthConst ^ (m + 1) * R ^ m =
          R⁻¹ * (seriesGrowthConst * R) ^ (m + 1) := by
        rw [mul_pow, pow_succ' R m, ← mul_assoc, mul_comm R⁻¹ (seriesGrowthConst ^ (m + 1)),
          mul_assoc, ← mul_assoc R⁻¹ R (R ^ m), inv_mul_cancel₀ hRpos.ne', one_mul]
      have heq : u (m + 1) =
          R⁻¹ * (((m + 1 : ℕ) : ℝ) * (seriesGrowthConst * R) ^ (m + 1)) := by
        simp only [u, Nat.add_sub_cancel]
        rw [mul_assoc, hpow]; ring
      exact heq.le
  have hg : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R →
      HasDerivAt (fun z ↦ seriesCoeff n * z ^ n) ((n : ℝ) * seriesCoeff n * y ^ (n - 1)) y := by
    intro n y _
    simpa [mul_assoc, mul_left_comm] using (hasDerivAt_pow n y).const_mul (seriesCoeff n)
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R →
      ‖(n : ℝ) * seriesCoeff n * y ^ (n - 1)‖ ≤ u n := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_pow]
    have hsq : (1 : ℝ) ≤ ((n + 1 : ℝ) ^ 2) := by
      have : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    have h2 : |seriesCoeff n| ≤ seriesGrowthConst ^ n :=
      (abs_seriesCoeff_le n).trans (div_le_self (by unfold seriesGrowthConst; positivity) hsq)
    have h3 : |y| ^ (n - 1) ≤ R ^ (n - 1) := pow_le_pow_left₀ (abs_nonneg y) hy.le (n - 1)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)) h3
      (by positivity) (by unfold seriesGrowthConst; positivity)
  have hg0 : Summable fun n : ℕ ↦ seriesCoeff n * (0 : ℝ) ^ n :=
    (summable_norm_mul_pow_of_bound (f := seriesCoeff) (A := 1) (x := 0) zero_le_one
      (by unfold seriesGrowthConst; norm_num)
      (fun n ↦ by simpa using abs_seriesCoeff_le n)).of_norm
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hg hg' (Metric.mem_ball_self hRpos) hg0
    (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs])

private lemma seriesY_ode {x : ℝ} (hx : |x| < 1 / seriesGrowthConst) :
    (4 - 6 * x + 2 * x ^ 2) * x * deriv seriesY x + 8 * seriesY x =
      (2 * x - x ^ 2) * ((105 / 256 : ℝ) + (143 / 32 : ℝ) * seriesY x +
        (35 / 4 : ℝ) * seriesY x ^ 2 - 6 * seriesY x ^ 3) := by
  have hx1 : |x| < 1 / seriesGrowthConst := hx
  have hCpos : (0 : ℝ) < seriesGrowthConst := by unfold seriesGrowthConst; norm_num
  have hq : seriesGrowthConst * |x| < 1 := (lt_div_iff₀' hCpos).mp hx
  have ha1 : ∀ n, |seriesCoeff n| ≤ 1 * seriesGrowthConst ^ n / ((n + 1 : ℝ) ^ 2) :=
    fun n ↦ by simpa using abs_seriesCoeff_le n
  have h2b : ∀ n, |cauchyMul seriesCoeff seriesCoeff n| ≤
      16 * seriesGrowthConst ^ n / ((n + 1 : ℝ) ^ 2) := fun n ↦ by
    simpa using abs_cauchyMul_le (k := n) zero_le_one zero_le_one
      (fun j _ ↦ ha1 j) (fun j _ ↦ ha1 j)
  have h3b : ∀ n, |cauchyMul seriesCoeff (cauchyMul seriesCoeff seriesCoeff) n| ≤
      256 * seriesGrowthConst ^ n / ((n + 1 : ℝ) ^ 2) := fun n ↦ by
    have := abs_cauchyMul_le (k := n) zero_le_one (by norm_num : (0 : ℝ) ≤ 16)
      (fun j _ ↦ ha1 j) (fun j _ ↦ h2b j)
    linarith
  have hsum_y := summable_norm_mul_pow_of_bound zero_le_one hx1 ha1
  have hsum_y2 := summable_norm_mul_pow_of_bound (by norm_num) hx1 h2b
  have hsum_y3 := summable_norm_mul_pow_of_bound (by norm_num) hx1 h3b
  have hsum_b := summable_norm_mul_pow_of_bound (by norm_num) hx1
    (fun n ↦ abs_seriesPolyCoeff_le (fun j _ ↦ abs_seriesCoeff_le j))
  have hsum_ny : Summable fun n : ℕ ↦ (n : ℝ) * seriesCoeff n * x ^ n := by
    refine Summable.of_norm ?_
    have hr_norm : ‖seriesGrowthConst * |x|‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
    have hmaj : Summable fun n : ℕ ↦ (n : ℝ) * (seriesGrowthConst * |x|) ^ n := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one (k := 1) hr_norm
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_pow]
    have hsq : (1 : ℝ) ≤ ((n + 1 : ℝ) ^ 2) := by
      have : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    have hle : |seriesCoeff n| ≤ seriesGrowthConst ^ n :=
      (abs_seriesCoeff_le n).trans (div_le_self (by positivity) hsq)
    calc (n : ℝ) * |seriesCoeff n| * |x| ^ n
        ≤ (n : ℝ) * seriesGrowthConst ^ n * |x| ^ n := by gcongr
      _ = (n : ℝ) * (seriesGrowthConst * |x|) ^ n := by rw [mul_pow]; ring
  have hy2 : seriesY x ^ 2 = ∑' n : ℕ, cauchyMul seriesCoeff seriesCoeff n * x ^ n := by
    rw [sq, seriesY, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_y hsum_y]
    refine tsum_congr fun n ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ (seriesCoeff i * x ^ i) *
      (seriesCoeff j * x ^ j)) n, cauchyMul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : x ^ i * x ^ (n - i) = x ^ n := by rw [← pow_add, Nat.add_sub_of_le hik]
    calc (seriesCoeff i * x ^ i) * (seriesCoeff (n - i) * x ^ (n - i))
        = (seriesCoeff i * seriesCoeff (n - i)) * (x ^ i * x ^ (n - i)) := by ring
      _ = (seriesCoeff i * seriesCoeff (n - i)) * x ^ n := by rw [hpow]
  have hy3 : seriesY x ^ 3 =
      ∑' n : ℕ, cauchyMul seriesCoeff (cauchyMul seriesCoeff seriesCoeff) n * x ^ n := by
    rw [pow_succ', hy2, seriesY,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_y hsum_y2]
    refine tsum_congr fun n ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ (seriesCoeff i * x ^ i) *
      (cauchyMul seriesCoeff seriesCoeff j * x ^ j)) n, cauchyMul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : x ^ i * x ^ (n - i) = x ^ n := by rw [← pow_add, Nat.add_sub_of_le hik]
    calc (seriesCoeff i * x ^ i) * (cauchyMul seriesCoeff seriesCoeff (n - i) * x ^ (n - i))
        = (seriesCoeff i * cauchyMul seriesCoeff seriesCoeff (n - i)) *
            (x ^ i * x ^ (n - i)) := by ring
      _ = (seriesCoeff i * cauchyMul seriesCoeff seriesCoeff (n - i)) * x ^ n := by rw [hpow]
  have hP : (105 / 256 : ℝ) + (143 / 32 : ℝ) * seriesY x +
      (35 / 4 : ℝ) * seriesY x ^ 2 - 6 * seriesY x ^ 3 =
      ∑' n : ℕ, seriesPolyCoeff seriesCoeff n * x ^ n := by
    have hconst : (105 / 256 : ℝ) =
        ∑' n : ℕ, (if n = 0 then (105 / 256 : ℝ) else 0) * x ^ n := by
      rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]; simp
    have hs0 : Summable fun n : ℕ ↦ (if n = 0 then (105 / 256 : ℝ) else 0) * x ^ n :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp only [Finset.mem_singleton] at hn; simp [hn]
    have hs1 : Summable fun n : ℕ ↦ (143 / 32 : ℝ) * (seriesCoeff n * x ^ n) :=
      hsum_y.of_norm.mul_left _
    have hs2 : Summable fun n : ℕ ↦
        (35 / 4 : ℝ) * (cauchyMul seriesCoeff seriesCoeff n * x ^ n) :=
      hsum_y2.of_norm.mul_left _
    have hs3 : Summable fun n : ℕ ↦
        6 * (cauchyMul seriesCoeff (cauchyMul seriesCoeff seriesCoeff) n * x ^ n) :=
      hsum_y3.of_norm.mul_left _
    rw [hy2, hy3, seriesY, hconst, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_add hs2, ← ((hs0.add hs1).add hs2).tsum_sub hs3]
    refine tsum_congr fun n ↦ ?_
    unfold seriesPolyCoeff; ring
  have hxdy : x * deriv seriesY x = ∑' n : ℕ, (n : ℝ) * seriesCoeff n * x ^ n := by
    rw [(hasDerivAt_seriesY hx).deriv, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; rw [pow_succ']; ring
  have hshift1 (f : ℕ → ℝ) (hf : Summable fun n ↦ f n * x ^ n) :
      x * (∑' n, f n * x ^ n) = ∑' m, (if m = 0 then 0 else f (m - 1)) * x ^ m := by
    rw [← tsum_mul_left]
    rw [Summable.tsum_eq_zero_add (f := fun m ↦ (if m = 0 then 0 else f (m - 1)) * x ^ m)]
    · simp only [↓reduceIte, zero_mul, zero_add]
      exact tsum_congr fun n ↦ by simp [pow_succ']; ring
    · rw [← summable_nat_add_iff 1]
      exact (hf.mul_left x).congr fun n ↦ by simp [pow_succ']; ring
  have hshift2 (f : ℕ → ℝ) (hf : Summable fun n ↦ f n * x ^ n) :
      x ^ 2 * (∑' n, f n * x ^ n) = ∑' m, (if m < 2 then 0 else f (m - 2)) * x ^ m := by
    rw [← tsum_mul_left]
    have hsum2 : Summable fun m ↦ (if m < 2 then 0 else f (m - 2)) * x ^ m := by
      rw [← summable_nat_add_iff 2]
      exact (hf.mul_left (x ^ 2)).congr fun n ↦ by
        have : ¬ n + 2 < 2 := by omega
        simp [this, pow_add]; ring
    have hsum2' : Summable fun n : ℕ ↦
        (if n + 1 < 2 then 0 else f (n + 1 - 2)) * x ^ (n + 1) :=
      hsum2.comp_injective (add_left_injective 1)
    rw [hsum2.tsum_eq_zero_add, hsum2'.tsum_eq_zero_add]
    simp only [Nat.zero_lt_two, ↓reduceIte, zero_mul, zero_add, Nat.one_lt_two]
    refine tsum_congr fun n ↦ ?_
    have : ¬ n + 1 + 1 < 2 := by omega
    have hsub : n + 1 + 1 - 2 = n := by omega
    simp only [this, ↓reduceIte, hsub]
    rw [show n + 1 + 1 = n + 2 by omega, pow_add]; ring
  have hL : (4 - 6 * x + 2 * x ^ 2) * x * deriv seriesY x + 8 * seriesY x =
      4 * (x * deriv seriesY x) - 6 * (x * (x * deriv seriesY x)) +
        2 * (x ^ 2 * (x * deriv seriesY x)) + 8 * seriesY x := by ring
  have hR : (2 * x - x ^ 2) * ((105 / 256 : ℝ) + (143 / 32 : ℝ) * seriesY x +
      (35 / 4 : ℝ) * seriesY x ^ 2 - 6 * seriesY x ^ 3) =
      2 * (x * ∑' n, seriesPolyCoeff seriesCoeff n * x ^ n) -
        x ^ 2 * ∑' n, seriesPolyCoeff seriesCoeff n * x ^ n := by rw [hP]; ring
  rw [hL, hR, hxdy, seriesY,
    hshift1 (fun n ↦ (n : ℝ) * seriesCoeff n) hsum_ny,
    hshift2 (fun n ↦ (n : ℝ) * seriesCoeff n) hsum_ny,
    hshift1 (seriesPolyCoeff seriesCoeff) hsum_b.of_norm,
    hshift2 (seriesPolyCoeff seriesCoeff) hsum_b.of_norm]
  have hsL1 : Summable fun m : ℕ ↦ 4 * ((m : ℝ) * seriesCoeff m * x ^ m) := hsum_ny.mul_left 4
  have hsL2 : Summable fun m ↦
      6 * ((if m = 0 then 0 else ((m - 1 : ℕ) : ℝ) * seriesCoeff (m - 1)) * x ^ m) := by
    refine Summable.mul_left 6 ?_
    rw [← summable_nat_add_iff 1]
    exact (hsum_ny.mul_left x).congr fun n ↦ by simp [pow_succ']; ring
  have hsL3 : Summable fun m ↦
      2 * ((if m < 2 then 0 else ((m - 2 : ℕ) : ℝ) * seriesCoeff (m - 2)) * x ^ m) := by
    refine Summable.mul_left 2 ?_
    rw [← summable_nat_add_iff 2]
    exact (hsum_ny.mul_left (x ^ 2)).congr fun n ↦ by
      have : ¬ n + 2 < 2 := by omega
      simp [this, pow_add]; ring
  have hsL4 : Summable fun m ↦ 8 * (seriesCoeff m * x ^ m) := hsum_y.of_norm.mul_left 8
  have hsR1 : Summable fun m ↦
      2 * ((if m = 0 then 0 else seriesPolyCoeff seriesCoeff (m - 1)) * x ^ m) := by
    refine Summable.mul_left 2 ?_
    rw [← summable_nat_add_iff 1]
    exact (hsum_b.of_norm.mul_left x).congr fun n ↦ by simp [pow_succ']; ring
  have hsR2 : Summable fun m ↦
      (if m < 2 then 0 else seriesPolyCoeff seriesCoeff (m - 2)) * x ^ m := by
    rw [← summable_nat_add_iff 2]
    exact (hsum_b.of_norm.mul_left (x ^ 2)).congr fun n ↦ by
      have : ¬ n + 2 < 2 := by omega
      simp [this, pow_add]; ring
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← hsL1.tsum_sub hsL2, ← (hsL1.sub hsL2).tsum_add hsL3,
    ← ((hsL1.sub hsL2).add hsL3).tsum_add hsL4, ← hsR1.tsum_sub hsR2]
  refine tsum_congr fun m ↦ ?_
  match m with
  | 0 => simp [seriesCoeff_zero]
  | 1 =>
    simp [seriesCoeff_zero, seriesCoeff_one, seriesPolyCoeff, cauchyMul]
    ring
  | k + 2 =>
    have hne : k + 2 ≠ 0 := by omega
    have hlt : ¬ k + 2 < 2 := by omega
    simp only [hne, ↓reduceIte, hlt, Nat.add_sub_cancel]
    have hrec := seriesCoeff_add_two k
    have hden : (4 * (k + 2 : ℝ) + 8) ≠ 0 := by positivity
    have hmul : (4 * (k + 2 : ℝ) + 8) * seriesCoeff (k + 2) =
        6 * (k + 1 : ℝ) * seriesCoeff (k + 1) - 2 * (k : ℝ) * seriesCoeff k +
          2 * seriesPolyCoeff seriesCoeff (k + 1) - seriesPolyCoeff seriesCoeff k := by
      rw [hrec]; field_simp [hden]
    have hsub1 : k + 2 - 1 = k + 1 := by omega
    rw [hsub1]
    push_cast
    linear_combination hmul * x ^ (k + 2)

/-- Differentiability of `barrierSeriesW` on `Metric.ball (1 : ℝ) (1 / 10000)`. -/
theorem barrierSeriesW_hasDerivAt {c : ℝ} (hc : c ∈ Metric.ball (1 : ℝ) (1 / 10000)) :
    HasDerivAt barrierSeriesW (deriv barrierSeriesW c) c :=
  (barrierSeriesW_analyticOnNhd c hc).differentiableAt.hasDerivAt

/-- `barrierSeriesW` solves the barrier ODE `2 c (1 - c²) w'(c) = F(c, w(c))` on
`Metric.ball (1 : ℝ) (1 / 10000)`. -/
theorem barrierSeriesW_ode {c : ℝ} (hc : c ∈ Metric.ball (1 : ℝ) (1 / 10000)) :
    2 * c * (1 - c ^ 2) * deriv barrierSeriesW c = barrierOdeRhs c (barrierSeriesW c) := by
  have hc' : |1 - c| < 1 / seriesGrowthConst := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hc
    exact hc.trans_eq (by unfold seriesGrowthConst; norm_num)
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) c := by
    simpa using (hasDerivAt_const c (1 : ℝ)).fun_sub (hasDerivAt_id c)
  have hY : HasDerivAt seriesY (deriv seriesY (1 - c)) (1 - c) := by
    have hd := hasDerivAt_seriesY hc'
    simpa [hd.deriv] using hd
  have hW : HasDerivAt barrierSeriesW (-deriv seriesY (1 - c)) c := by
    unfold barrierSeriesW
    simpa using (hasDerivAt_const c (-(7 / 8 : ℝ))).fun_add (hY.comp c h1)
  rw [hW.deriv]
  have hode := seriesY_ode hc'
  set x := 1 - c with hx_def
  set y := seriesY x
  have hc_eq : c = 1 - x := by linarith
  rw [barrierSeriesW, barrierOdeRhs_apply]
  change 2 * c * (1 - c ^ 2) * -deriv seriesY x =
    7 + 8 * (-(7 / 8) + y) - (1 - c ^ 2) * (7 + 6 * (-(7 / 8) + y)) * (1 - (-(7 / 8) + y) ^ 2)
  rw [hc_eq]
  linear_combination -hode

/-- Local quantitative bounds for `barrierSeriesW` on a left neighborhood `[1 - r, 1]` of
`c = 1`. -/
theorem barrierSeriesW_bounds :
    ∃ r > (0 : ℝ), r < 1 / 10000 ∧
      ∀ ⦃c : ℝ⦄, 1 - r ≤ c → c ≤ 1 →
        -(7 / 8 : ℝ) ≤ barrierSeriesW c ∧
          barrierSeriesW c ≤ -(7 / 8 : ℝ) + (1 / 10 : ℝ) * (1 - c) ∧
          (c < 1 → -(7 / 8 : ℝ) < barrierSeriesW c) := by
  refine ⟨(10 : ℝ)⁻¹ ^ 10, by positivity, by norm_num, fun c hc0 hc1 ↦ ?_⟩
  set x := 1 - c
  have hx0 : 0 ≤ x := sub_nonneg.mpr hc1
  have hx1 : x ≤ (10 : ℝ)⁻¹ ^ 10 := by linarith
  have hx_lt : |x| < 1 / seriesGrowthConst := by
    rw [abs_of_nonneg hx0]
    exact hx1.trans_lt (by unfold seriesGrowthConst; norm_num)
  have hsum := (summable_norm_mul_pow_of_bound (f := seriesCoeff) (A := 1) zero_le_one hx_lt
    (fun n ↦ by simpa using abs_seriesCoeff_le n)).of_norm
  have hsplit : seriesY x =
      seriesCoeff 0 * x ^ 0 + (seriesCoeff 1 * x ^ 1 +
        ∑' n : ℕ, seriesCoeff (n + 2) * x ^ (n + 2)) := by
    have hsum1 : Summable fun n : ℕ ↦ seriesCoeff (n + 1) * x ^ (n + 1) :=
      hsum.comp_injective (add_left_injective 1)
    rw [seriesY, hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  have htail_bound : |∑' n : ℕ, seriesCoeff (n + 2) * x ^ (n + 2)| ≤
      (2 * 10 ^ 8 : ℝ) * x ^ 2 := by
    have hq : seriesGrowthConst * x ≤ (1 / 2 : ℝ) := by
      have : seriesGrowthConst * x ≤ seriesGrowthConst * (10 : ℝ)⁻¹ ^ 10 :=
        mul_le_mul_of_nonneg_left hx1 (by unfold seriesGrowthConst; positivity)
      exact this.trans (by unfold seriesGrowthConst; norm_num)
    have hq_lt : seriesGrowthConst * x < 1 := by linarith
    have hgeom : Summable fun n : ℕ ↦ (seriesGrowthConst * x) ^ 2 * (seriesGrowthConst * x) ^ n :=
      (summable_geometric_of_lt_one (by unfold seriesGrowthConst; positivity) hq_lt).mul_left _
    have hnorm : Summable fun n : ℕ ↦ ‖seriesCoeff (n + 2) * x ^ (n + 2)‖ :=
      (summable_norm_mul_pow_of_bound (f := seriesCoeff) (A := 1) zero_le_one hx_lt
        (fun n ↦ by simpa using abs_seriesCoeff_le n)).comp_injective (add_left_injective 2)
    have h1 : |∑' n : ℕ, seriesCoeff (n + 2) * x ^ (n + 2)| ≤
        ∑' n : ℕ, ‖seriesCoeff (n + 2) * x ^ (n + 2)‖ := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    have h2 : ∑' n : ℕ, ‖seriesCoeff (n + 2) * x ^ (n + 2)‖ ≤
        ∑' n : ℕ, (seriesGrowthConst * x) ^ 2 * (seriesGrowthConst * x) ^ n := by
      refine hnorm.tsum_le_tsum (fun n ↦ ?_) hgeom
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx0]
      have hsq : (1 : ℝ) ≤ (((n + 2 : ℕ) + 1 : ℝ) ^ 2) := by
        have : (1 : ℝ) ≤ ((n + 2 : ℕ) + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      have hle : |seriesCoeff (n + 2)| ≤ seriesGrowthConst ^ (n + 2) :=
        (abs_seriesCoeff_le (n + 2)).trans
          (div_le_self (by unfold seriesGrowthConst; positivity) hsq)
      calc |seriesCoeff (n + 2)| * x ^ (n + 2)
          ≤ seriesGrowthConst ^ (n + 2) * x ^ (n + 2) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (seriesGrowthConst * x) ^ (n + 2) := (mul_pow _ _ _).symm
        _ = (seriesGrowthConst * x) ^ 2 * (seriesGrowthConst * x) ^ n := by
            rw [pow_add, mul_comm]
    have h3 : ∑' n : ℕ, (seriesGrowthConst * x) ^ 2 * (seriesGrowthConst * x) ^ n =
        (seriesGrowthConst * x) ^ 2 * (1 - seriesGrowthConst * x)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by unfold seriesGrowthConst; positivity) hq_lt]
    have hinv : (1 - seriesGrowthConst * x)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h4 : (seriesGrowthConst * x) ^ 2 * (1 - seriesGrowthConst * x)⁻¹ ≤
        (2 * 10 ^ 8 : ℝ) * x ^ 2 := by
      calc (seriesGrowthConst * x) ^ 2 * (1 - seriesGrowthConst * x)⁻¹
          ≤ (seriesGrowthConst * x) ^ 2 * 2 :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (2 * 10 ^ 8 : ℝ) * x ^ 2 := by unfold seriesGrowthConst; ring
    linarith
  have hx2 : (2 * 10 ^ 8 : ℝ) * x ^ 2 ≤ (2 / 100 : ℝ) * x := by
    have : (2 * 10 ^ 8 : ℝ) * x ≤ 2 / 100 := by
      have h1 : (2 * 10 ^ 8 : ℝ) * x ≤ (2 * 10 ^ 8 : ℝ) * (10 : ℝ)⁻¹ ^ 10 :=
        mul_le_mul_of_nonneg_left hx1 (by norm_num)
      exact h1.trans (by norm_num)
    nlinarith
  rw [barrierSeriesW]
  change -(7 / 8 : ℝ) ≤ -(7 / 8 : ℝ) + seriesY x ∧
    -(7 / 8 : ℝ) + seriesY x ≤ -(7 / 8 : ℝ) + (1 / 10 : ℝ) * x ∧
    (c < 1 → -(7 / 8 : ℝ) < -(7 / 8 : ℝ) + seriesY x)
  rw [hsplit, seriesCoeff_zero, seriesCoeff_one]
  simp only [zero_mul, zero_add, pow_one]
  have ⟨hlo, hhi⟩ := abs_le.mp htail_bound
  refine ⟨by linarith, by linarith, fun hlt ↦ by linarith⟩

end PaperLib.Geometry.MeanCurvatureBernstein
