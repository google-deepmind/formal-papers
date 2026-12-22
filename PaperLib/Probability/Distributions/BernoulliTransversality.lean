/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Constructions.BinaryExpansion
public import PaperLib.Probability.Distributions.BernoulliConvolution

import PaperLib.MeasureTheory.Constructions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Transversality for Bounded Power Series and Thinned Symmetric Bernoulli Convolutions

This module develops two reusable components under standard Lean axioms for the analysis of
symmetric Bernoulli convolutions `ProbabilityTheory.bernoulliConvolution c`:

1. **Power-series transversality** via the monotone rescaling $g(x) = x^{-N} F(x)$: whenever
   $F(x) = 1 + \sum_{n=0}^\infty f_{n+1} x^{n+1}$ with $|f_n| \le 1$ satisfies the uniform
   weighted derivative inequality $x F'(x) - N F(x) \le -\eta < 0$ on $[a, b] \subset (0, 1)$,
   the Lebesgue measure of every sublevel set $\{x \in [a, b] : |F(x)| < \varepsilon\}$ is bounded
   by $2 \varepsilon / (a^N \eta)$. We instantiate this bound for unrestricted bounded coefficients
   on $[a, 16/25]$ ($N = 4$) and for modulo-$3$ thinned coefficients vanishing on residues
   $2 \pmod 3$ or $1 \pmod 3$ on $[a, 71/100]$ ($N = 6$).
2. **Thinned Bernoulli convolutions and cylinder measures**: for any binary predicate
   `P : ℕ → Bool`, we define the thinned series `ProbabilityTheory.thinnedBernoulliSeries P c` and
   its pushforward probability measure `ProbabilityTheory.thinnedBernoulliConvolution P c` under
   `MeasureTheory.cantorUniformMeasure`. We prove the convolution splitting identity
   $\nu_c = \nu_{P,c} * \nu_{\neg P, c}$, the power-subsequence identity for periodic multiples of
   $m \ge 1$, the exact product-measure formula for first-difference events on `P`-active
   coordinates, nullity of the `P`-diagonal when `P` holds infinitely often, and the exact
   factorization of differences of thinned series at their first active disagreement index.

## Main declarations

* `ProbabilityTheory.volume_sublevel_powerSeries_le`: general sublevel Lebesgue-measure bound for
  bounded-coefficient power series via $x \mapsto x^{-N} F(x)$ and the mean value theorem.
* `ProbabilityTheory.volume_sublevel_powerSeries_unthinned`,
  `ProbabilityTheory.volume_sublevel_powerSeries_mod3_ne_two`,
  `ProbabilityTheory.volume_sublevel_powerSeries_mod3_ne_one`: concrete transversality bounds on
  $[a, 16/25]$ and $[a, 71/100]$.
* `ProbabilityTheory.thinnedBernoulliSeries`, `ProbabilityTheory.thinnedBernoulliConvolution`:
  thinned signed geometric series and pushforward probability measure, with continuity,
  measurability, support bounds, and reduction to `bernoulliConvolution` when `P ≡ true`.
* `ProbabilityTheory.bernoulliConvolution_eq_map_add_thinned`: convolution splitting of
  `bernoulliConvolution c` into complementary thinned factors.
* `ProbabilityTheory.thinnedBernoulliConvolution_mod_eq_pow`: identification of the $m$-periodic
  thinned Bernoulli convolution with `bernoulliConvolution (c ^ m)`.
* `ProbabilityTheory.countTrueBefore`,
  `ProbabilityTheory.cantorUniformMeasure_prod_firstDiff_eq`,
  `ProbabilityTheory.cantorUniformMeasure_prod_eq_on_pred_eq_zero`,
  `ProbabilityTheory.thinnedBernoulliSeries_sub_eq_factor`,
  `ProbabilityTheory.abs_thinnedBernoulliDiffCoeff_le_one`: first-difference cylinder measures,
  diagonal nullity, and difference factorization for thinned Bernoulli series.

## References

* Delia Coculescu, Médéric Motte, Huyên Pham, *Opinion dynamics in communities with major
  influencers and implicit social influence via mean-field approximation*, arXiv:2306.16553
  (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Real

namespace ProbabilityTheory

/-! ### Part A: Power-series global transversality -/

section PowerSeriesTransversality

private lemma hasSum_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n) (1 / (1 - r) ^ 2) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hsum := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
    (hasSum_geometric_of_lt_one hr0 hr1)
  have hsub : 1 - r ≠ 0 := by linarith
  have hval : r / (1 - r) ^ 2 + (1 - r)⁻¹ = 1 / (1 - r) ^ 2 := by
    field_simp [hsub]
    ring
  rw [hval] at hsum
  exact hsum.congr_fun fun n ↦ by push_cast; ring

private lemma summable_coe_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n) :=
  (hasSum_succ_mul_pow hr0 hr1).summable

private lemma summable_bounded_powerSeries {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun n : ℕ ↦ f (n + 1) * x ^ (n + 1)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hx0 hx1) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx0, pow_succ]
  calc
    |f (n + 1)| * (x ^ n * x) ≤ 1 * (x ^ n * x) :=
      mul_le_mul_of_nonneg_right (hf (n + 1)) (mul_nonneg (pow_nonneg hx0 n) hx0)
    _ = x ^ n * x := one_mul _
    _ ≤ x ^ n := mul_le_of_le_one_right (pow_nonneg hx0 n) hx1.le

private lemma abs_nat_sub_le_add (m N : ℕ) : |((m : ℝ) - (N : ℝ))| ≤ (m : ℝ) + (N : ℝ) := by
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) N]

private lemma summable_weighted_bounded_powerSeries {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1)
    (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) - (N : ℝ)) * f (n + 1) * x ^ (n + 1)) := by
  have hmaj : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + (N : ℝ)) * x ^ n) := by
    simpa [add_mul] using (summable_coe_succ_mul_pow hx0 hx1).add
      ((summable_geometric_of_lt_one hx0 hx1).mul_left (N : ℝ))
  refine Summable.of_norm_bounded hmaj fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hx0, pow_succ]
  have hcoeff := abs_nat_sub_le_add (n + 1) N
  have hf1 : |f (n + 1)| ≤ 1 := hf (n + 1)
  have hxpow : x ^ n * x ≤ x ^ n := mul_le_of_le_one_right (pow_nonneg hx0 n) hx1.le
  calc
    |((n + 1 : ℕ) : ℝ) - (N : ℝ)| * |f (n + 1)| * (x ^ n * x)
        ≤ (((n + 1 : ℕ) : ℝ) + (N : ℝ)) * 1 * (x ^ n * x) := by gcongr
    _ = (((n + 1 : ℕ) : ℝ) + (N : ℝ)) * (x ^ n * x) := by ring
    _ ≤ (((n + 1 : ℕ) : ℝ) + (N : ℝ)) * x ^ n := by gcongr

private lemma hasDerivAt_powerSeries_on_Ioo {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) r) :
    HasDerivAt (fun z : ℝ ↦ 1 + ∑' n : ℕ, f (n + 1) * z ^ (n + 1))
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * f (n + 1) * x ^ n) x := by
  have htsum :
      HasDerivAt (fun z : ℝ ↦ ∑' n : ℕ, f (n + 1) * z ^ (n + 1))
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * f (n + 1) * x ^ n) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (u := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n)
      (g := fun n z ↦ f (n + 1) * z ^ (n + 1))
      (g' := fun n z ↦ ((n + 1 : ℕ) : ℝ) * f (n + 1) * z ^ n)
      (summable_coe_succ_mul_pow hr0.le hr1) isOpen_Ioo isPreconnected_Ioo
      (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) hx
      (summable_bounded_powerSeries hf hx.1.le (hx.2.trans hr1)) hx
    · convert (hasDerivAt_pow (n + 1) y).const_mul (f (n + 1)) using 1
      simp only [Nat.add_sub_cancel]
      ring
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hy.1.le]
      have hf1 : |f (n + 1)| ≤ 1 := hf (n + 1)
      have hy0 : 0 ≤ y := hy.1.le
      have hyr : y ≤ r := hy.2.le
      calc
        ((n + 1 : ℕ) : ℝ) * |f (n + 1)| * y ^ n ≤ ((n + 1 : ℕ) : ℝ) * 1 * r ^ n := by gcongr
        _ = ((n + 1 : ℕ) : ℝ) * r ^ n := by ring
  simpa using htsum.const_add (1 : ℝ)

/-- Global transversality bound for bounded-coefficient power series via the rescaled function
$x \mapsto x^{-N} F(x)$ and the mean value theorem.

If $F(x) = 1 + \sum_{n=0}^\infty f(n+1) x^{n+1}$ with $|f(n)| \le 1$ satisfies
$-N + \sum_{n=0}^\infty ((n + 1) - N) f(n + 1) x^{n + 1} \le -\eta < 0$ on $[a, b] \subset (0, 1)$,
then the Lebesgue measure of $\{x \in [a, b] : |F(x)| < \varepsilon\}$ is at most
$2 \varepsilon / (a^N \eta)$. -/
theorem volume_sublevel_powerSeries_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (N : ℕ) {η : ℝ} (hη : 0 < η) {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1)
    (hderiv : ∀ x ∈ Set.Icc a b,
      -(N : ℝ) + ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) - (N : ℝ)) * f (n + 1) * x ^ (n + 1) ≤ -η)
    {ε : ℝ} (hε : 0 < ε) :
    volume {x ∈ Set.Icc a b | |1 + ∑' n : ℕ, f (n + 1) * x ^ (n + 1)| < ε} ≤
      ENNReal.ofReal (2 * ε / (a ^ N * η)) := by
  let F : ℝ → ℝ := fun x ↦ 1 + ∑' n : ℕ, f (n + 1) * x ^ (n + 1)
  let F' : ℝ → ℝ := fun x ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * f (n + 1) * x ^ n
  let G : ℝ → ℝ := fun x ↦ (x ^ N)⁻¹ * F x
  let G' : ℝ → ℝ := fun x ↦ (x ^ (N + 1))⁻¹ * (x * F' x - (N : ℝ) * F x)
  let r : ℝ := (b + 1) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hbr : b < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hG_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt G (G' x) x := by
    intro x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    have hF : HasDerivAt F (F' x) x :=
      hasDerivAt_powerSeries_on_Ioo hf hr0 hr1 ⟨hx0, hx.2.trans_lt hbr⟩
    have hinv := (hasDerivAt_pow N x).inv (pow_ne_zero N hx0.ne')
    convert hinv.mul hF using 1
    cases N with
    | zero =>
        simp only [G', Pi.inv_apply, zero_add, pow_one, pow_zero, inv_one, Nat.cast_zero, zero_mul,
          sub_zero, neg_zero, zero_div, one_mul]
        field_simp [hx0.ne']
    | succ M =>
        simp only [G', Pi.inv_apply, Nat.add_sub_cancel]
        field_simp [hx0.ne']
        ring
  have hG'_le : ∀ x ∈ Set.Icc a b, G' x ≤ -η := by
    intro x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    have hx1 : x < 1 := hx.2.trans_lt hb
    have hsum1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * f (n + 1) * x ^ (n + 1)) := by
      refine Summable.of_norm_bounded (summable_coe_succ_mul_pow hx0.le hx1) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hx0.le, pow_succ]
      have hf1 : |f (n + 1)| ≤ 1 := hf (n + 1)
      have hxpow : x ^ n * x ≤ x ^ n := mul_le_of_le_one_right (pow_nonneg hx0.le n) hx1.le
      calc
        ((n + 1 : ℕ) : ℝ) * |f (n + 1)| * (x ^ n * x)
            ≤ ((n + 1 : ℕ) : ℝ) * 1 * (x ^ n * x) := by gcongr
        _ = ((n + 1 : ℕ) : ℝ) * (x ^ n * x) := by ring
        _ ≤ ((n + 1 : ℕ) : ℝ) * x ^ n := by gcongr
    have hsum2 : Summable (fun n : ℕ ↦ (N : ℝ) * f (n + 1) * x ^ (n + 1)) := by
      simpa [mul_assoc] using (summable_bounded_powerSeries hf hx0.le hx1).mul_left (N : ℝ)
    have hcomb : x * F' x - (N : ℝ) * F x =
        -(N : ℝ) + ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) - (N : ℝ)) * f (n + 1) * x ^ (n + 1) := by
      have hxF' : x * F' x = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * f (n + 1) * x ^ (n + 1) := by
        simp only [F', ← tsum_mul_left]
        exact tsum_congr fun n ↦ by rw [pow_succ']; ring
      have hNF : (N : ℝ) * F x = (N : ℝ) + ∑' n : ℕ, (N : ℝ) * f (n + 1) * x ^ (n + 1) := by
        simp only [F, mul_add, mul_one, ← tsum_mul_left]
        congr 1
        exact tsum_congr fun n ↦ by ring
      have hsub := hsum1.tsum_sub hsum2
      have hcongr : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) * f (n + 1) * x ^ (n + 1) -
          (N : ℝ) * f (n + 1) * x ^ (n + 1)) =
          ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) - (N : ℝ)) * f (n + 1) * x ^ (n + 1) :=
        tsum_congr fun n ↦ by ring
      linarith
    have hle_neg : x * F' x - (N : ℝ) * F x ≤ -η := hcomb ▸ hderiv x hx
    have hpow_pos : 0 < x ^ (N + 1) := pow_pos hx0 (N + 1)
    have hinv_ge : 1 ≤ (x ^ (N + 1))⁻¹ :=
      (one_le_inv₀ hpow_pos).mpr (pow_le_one₀ hx0.le hx1.le)
    have hinv_pos : 0 < (x ^ (N + 1))⁻¹ := inv_pos.mpr hpow_pos
    calc
      G' x = (x ^ (N + 1))⁻¹ * (x * F' x - (N : ℝ) * F x) := rfl
      _ ≤ (x ^ (N + 1))⁻¹ * (-η) := mul_le_mul_of_nonneg_left hle_neg hinv_pos.le
      _ ≤ 1 * (-η) := by nlinarith
      _ = -η := one_mul _
  let S : Set ℝ := {x ∈ Set.Icc a b | |F x| < ε}
  let L : ℝ := 2 * ε / (a ^ N * η)
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  change volume S ≤ ENNReal.ofReal L
  by_cases hSne : S.Nonempty
  · have hsub_Icc : S ⊆ Set.Icc a b := fun _ hx ↦ hx.1
    have hbddB : BddBelow S := bddBelow_Icc.mono hsub_Icc
    have hbddA : BddAbove S := bddAbove_Icc.mono hsub_Icc
    have hdiff_le : ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₂ - x₁ ≤ L := by
      intro x₁ hx₁ x₂ hx₂
      by_cases hlt : x₁ < x₂
      · have hIcc_sub : Set.Icc x₁ x₂ ⊆ Set.Icc a b := Set.Icc_subset_Icc hx₁.1.1 hx₂.1.2
        have hcont : ContinuousOn G (Set.Icc x₁ x₂) :=
          fun z hz ↦ (hG_deriv z (hIcc_sub hz)).continuousAt.continuousWithinAt
        have hdiff : ∀ z ∈ Set.Ioo x₁ x₂, HasDerivAt G (G' z) z :=
          fun z hz ↦ hG_deriv z (hIcc_sub ⟨hz.1.le, hz.2.le⟩)
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G G' hlt hcont hdiff
        have hGc : G' c ≤ -η := hG'_le c (hIcc_sub ⟨hc_mem.1.le, hc_mem.2.le⟩)
        have hηmul : η * (x₂ - x₁) ≤ G x₁ - G x₂ := by
          have h1 : G x₂ - G x₁ ≤ -η * (x₂ - x₁) :=
            (div_le_iff₀ (sub_pos.mpr hlt)).mp (hc_eq ▸ hGc)
          linarith
        have hGbound : ∀ x ∈ S, |G x| ≤ (a ^ N)⁻¹ * ε := by
          intro x hx
          have hx0 : 0 < x := ha.trans_le hx.1.1
          have hinv_le : (x ^ N)⁻¹ ≤ (a ^ N)⁻¹ :=
            (inv_le_inv₀ (pow_pos hx0 N) (pow_pos ha N)).mpr (pow_le_pow_left₀ ha.le hx.1.1 N)
          rw [abs_mul, abs_inv, abs_pow, abs_of_pos hx0]
          exact mul_le_mul hinv_le hx.2.le (abs_nonneg _) (inv_nonneg.mpr (pow_nonneg ha.le N))
        have hGdiff : G x₁ - G x₂ ≤ 2 * ((a ^ N)⁻¹ * ε) := by
          linarith [(abs_le.mp (hGbound x₁ hx₁)).2, (abs_le.mp (hGbound x₂ hx₂)).1]
        have hEq : 2 * ((a ^ N)⁻¹ * ε) / η = L := by
          dsimp only [L]
          field_simp [hη.ne', (pow_pos ha N).ne']
        rw [← hEq]
        exact (le_div_iff₀' hη).mpr (hηmul.trans hGdiff)
      · linarith
    have hdiam : sSup S - sInf S ≤ L := by
      have hsup : ∀ x₁ ∈ S, sSup S ≤ x₁ + L := fun x₁ hx₁ ↦
        csSup_le hSne fun x₂ hx₂ ↦ by linarith [hdiff_le x₁ hx₁ x₂ hx₂]
      have hinf : sSup S - L ≤ sInf S :=
        le_csInf hSne fun x₁ hx₁ ↦ by linarith [hsup x₁ hx₁]
      linarith
    have hS_sub : S ⊆ Set.Icc (sInf S) (sSup S) :=
      fun x hx ↦ ⟨csInf_le hbddB hx, le_csSup hbddA hx⟩
    calc
      volume S ≤ volume (Set.Icc (sInf S) (sSup S)) := measure_mono hS_sub
      _ = ENNReal.ofReal (sSup S - sInf S) := Real.volume_Icc
      _ ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal hdiam
  · rw [Set.not_nonempty_iff_eq_empty.mp hSne, measure_empty]
    exact bot_le

private lemma summable_filtered_weighted_majorant (Q : ℕ → Prop) [DecidablePred Q]
    (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable
      (fun n : ℕ ↦ if Q (n + 1) then 0 else |((n + 1 : ℕ) : ℝ) - (N : ℝ)| * x ^ (n + 1)) := by
  have hbound : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + (N : ℝ)) * x ^ n) := by
    simpa [add_mul] using (summable_coe_succ_mul_pow hx0 hx1).add
      ((summable_geometric_of_lt_one hx0 hx1).mul_left (N : ℝ))
  refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_) hbound
  split_ifs
  · positivity
  · have hcoeff := abs_nat_sub_le_add (n + 1) N
    have hxpow : x ^ (n + 1) ≤ x ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hx0 n) hx1.le
    exact mul_le_mul hcoeff hxpow (pow_nonneg hx0 _) (by positivity)

private lemma tsum_weighted_le_filtered_majorant (Q : ℕ → Prop) [DecidablePred Q]
    {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) (hzero : ∀ n, Q n → f n = 0)
    (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) - (N : ℝ)) * f (n + 1) * x ^ (n + 1) ≤
      ∑' n : ℕ, if Q (n + 1) then 0 else |((n + 1 : ℕ) : ℝ) - (N : ℝ)| * x ^ (n + 1) := by
  refine (summable_weighted_bounded_powerSeries hf N hx0 hx1).tsum_le_tsum (fun n ↦ ?_)
    (summable_filtered_weighted_majorant Q N hx0 hx1)
  split_ifs with hQ
  · rw [hzero (n + 1) hQ]; simp
  · have h1 : (((n + 1 : ℕ) : ℝ) - (N : ℝ)) * f (n + 1) ≤ |((n + 1 : ℕ) : ℝ) - (N : ℝ)| := by
      calc
        (((n + 1 : ℕ) : ℝ) - (N : ℝ)) * f (n + 1)
            ≤ |(((n + 1 : ℕ) : ℝ) - (N : ℝ)) * f (n + 1)| := le_abs_self _
        _ = |((n + 1 : ℕ) : ℝ) - (N : ℝ)| * |f (n + 1)| := abs_mul _ _
        _ ≤ |((n + 1 : ℕ) : ℝ) - (N : ℝ)| * 1 :=
          mul_le_mul_of_nonneg_left (hf (n + 1)) (abs_nonneg _)
        _ = |((n + 1 : ℕ) : ℝ) - (N : ℝ)| := mul_one _
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hx0 _)

private lemma tsum_eq_tsum_blocks_three {g : ℕ → ℝ} (hg : Summable g) :
    ∑' m : ℕ, g m = ∑' q : ℕ, (g (3 * q) + g (3 * q + 1) + g (3 * q + 2)) := by
  let e : ℕ × Fin 3 ≃ ℕ :=
    { toFun := fun p ↦ 3 * p.1 + p.2.val
      invFun := fun m ↦ (m / 3, ⟨m % 3, Nat.mod_lt m (by norm_num)⟩)
      left_inv := fun ⟨q, r⟩ ↦ by ext <;> dsimp only <;> omega
      right_inv := fun m ↦ by dsimp only; omega }
  have h1 : ∑' m : ℕ, g m = ∑' p : ℕ × Fin 3, g (e p) := (e.tsum_eq g).symm
  have hg' : Summable (fun p : ℕ × Fin 3 ↦ g (e p)) := hg.comp_injective e.injective
  rw [h1, hg'.tsum_prod]
  refine tsum_congr fun q ↦ ?_
  rw [tsum_fintype, Fin.sum_univ_three]
  simp [e, add_assoc]

/-- Concrete unthinned power-series transversality bound on `[a, 16 / 25]`: for any bounded
sequence `f : ℕ → ℝ` (`|f n| ≤ 1`) and `ε > 0`, the sublevel set of
`1 + ∑' n, f (n + 1) * x ^ (n + 1)` has Lebesgue measure at most `20 * ε / a ^ 4`. -/
theorem volume_sublevel_powerSeries_unthinned {a : ℝ} (ha : 0 < a) (hab : a ≤ 16 / 25)
    {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    volume {x ∈ Set.Icc a (16 / 25) | |1 + ∑' n : ℕ, f (n + 1) * x ^ (n + 1)| < ε} ≤
      ENNReal.ofReal (20 * ε / a ^ 4) := by
  have hmain := volume_sublevel_powerSeries_le ha hab (by norm_num : (16 / 25 : ℝ) < 1)
    4 (by norm_num : (0 : ℝ) < 1 / 10) hf (fun x hx ↦ ?_) hε
  · convert hmain using 2; ring
  · have hx0 : 0 < x := ha.trans_le hx.1
    have hxb : x ≤ 16 / 25 := hx.2
    have hx1 : x < 1 := hxb.trans_lt (by norm_num)
    let maj : ℕ → ℝ := fun n ↦ if False then 0 else |((n + 1 : ℕ) : ℝ) - 4| * x ^ (n + 1)
    have hsum_maj : Summable maj :=
      summable_filtered_weighted_majorant (fun _ ↦ False) 4 hx0.le hx1
    have hle : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) - 4) * f (n + 1) * x ^ (n + 1) ≤ ∑' n : ℕ, maj n := by
      simpa [maj] using
        tsum_weighted_le_filtered_majorant (fun _ ↦ False) hf (fun _ h ↦ h.elim) 4 hx0.le hx1
    have hsplit : ∑' n : ℕ, maj n =
        (∑ n ∈ Finset.range 4, maj n) + ∑' m : ℕ, maj (m + 4) :=
      (hsum_maj.sum_add_tsum_nat_add 4).symm
    have hfin : ∑ n ∈ Finset.range 4, maj n = 3 * x + 2 * x ^ 2 + x ^ 3 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, maj,
        ↓reduceIte]
      norm_num
    have htail : ∑' m : ℕ, maj (m + 4) = x ^ 5 / (1 - x) ^ 2 := by
      have hcongr : (fun m : ℕ ↦ maj (m + 4)) =
          fun m : ℕ ↦ x ^ 5 * (((m + 1 : ℕ) : ℝ) * x ^ m) := by
        funext m
        have hpos : (0 : ℝ) ≤ ((m + 4 + 1 : ℕ) : ℝ) - 4 := by push_cast; linarith
        simp only [maj, ↓reduceIte, abs_of_nonneg hpos]
        have hpow : x ^ (m + 4 + 1) = x ^ 5 * x ^ m := by rw [← pow_add]; congr 1; omega
        rw [hpow]; push_cast; ring
      rw [hcongr, tsum_mul_left, (hasSum_succ_mul_pow hx0.le hx1).tsum_eq]
      ring
    have hden : 1 - (16 / 25 : ℝ) ≤ 1 - x := by linarith
    have hden_pos : (0 : ℝ) < 1 - 16 / 25 := by norm_num
    have hdiv : x ^ 5 / (1 - x) ^ 2 ≤ (16 / 25 : ℝ) ^ 5 / (1 - 16 / 25) ^ 2 := by gcongr
    have hpoly : 3 * x + 2 * x ^ 2 + x ^ 3 ≤
        3 * (16 / 25 : ℝ) + 2 * (16 / 25) ^ 2 + (16 / 25) ^ 3 := by gcongr
    have hnum : -4 + (3 * (16 / 25 : ℝ) + 2 * (16 / 25) ^ 2 + (16 / 25) ^ 3) +
        (16 / 25 : ℝ) ^ 5 / (1 - 16 / 25) ^ 2 ≤ -(1 / 10 : ℝ) := by norm_num
    push_cast at hle ⊢
    linarith

/-- Concrete modulo-$3$ power-series transversality bound on `[a, 71 / 100]` when coefficients
vanish on indices `n ≡ 2 (mod 3)`: the sublevel set has Lebesgue measure at most
`20 * ε / a ^ 6`. -/
theorem volume_sublevel_powerSeries_mod3_ne_two {a : ℝ} (ha : 0 < a) (hab : a ≤ 71 / 100)
    {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) (hzero : ∀ n, n % 3 = 2 → f n = 0)
    {ε : ℝ} (hε : 0 < ε) :
    volume {x ∈ Set.Icc a (71 / 100) | |1 + ∑' n : ℕ, f (n + 1) * x ^ (n + 1)| < ε} ≤
      ENNReal.ofReal (20 * ε / a ^ 6) := by
  have hmain := volume_sublevel_powerSeries_le ha hab (by norm_num : (71 / 100 : ℝ) < 1)
    6 (by norm_num : (0 : ℝ) < 1 / 10) hf (fun x hx ↦ ?_) hε
  · convert hmain using 2; ring
  · have hx0 : 0 < x := ha.trans_le hx.1
    have hxb : x ≤ 71 / 100 := hx.2
    have hx1 : x < 1 := hxb.trans_lt (by norm_num)
    let maj : ℕ → ℝ :=
      fun n ↦ if (n + 1) % 3 = 2 then 0 else |((n + 1 : ℕ) : ℝ) - 6| * x ^ (n + 1)
    have hsum_maj : Summable maj :=
      summable_filtered_weighted_majorant (fun n ↦ n % 3 = 2) 6 hx0.le hx1
    have hle : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) - 6) * f (n + 1) * x ^ (n + 1) ≤ ∑' n : ℕ, maj n := by
      simpa [maj] using
        tsum_weighted_le_filtered_majorant (fun n ↦ n % 3 = 2) hf hzero 6 hx0.le hx1
    have hsplit : ∑' n : ℕ, maj n =
        (∑ n ∈ Finset.range 6, maj n) + ∑' m : ℕ, maj (m + 6) :=
      (hsum_maj.sum_add_tsum_nat_add 6).symm
    have hfin : ∑ n ∈ Finset.range 6, maj n = 5 * x + 3 * x ^ 3 + 2 * x ^ 4 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, maj]
      norm_num
    have htail : ∑' m : ℕ, maj (m + 6) =
        (x ^ 7 * (1 + 2 * x ^ 3) + 3 * x ^ 9) / (1 - x ^ 3) ^ 2 := by
      have hsum_tail : Summable (fun m : ℕ ↦ maj (m + 6)) :=
        hsum_maj.comp_injective (add_left_injective 6)
      rw [tsum_eq_tsum_blocks_three hsum_tail]
      have hu0 : 0 ≤ x ^ 3 := pow_nonneg hx0.le 3
      have hu1 : x ^ 3 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
      have hnorm : ‖x ^ 3‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hu0]
      have htot := (((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (3 * x ^ 7)).add
        ((hasSum_geometric_of_lt_one hu0 hu1).mul_left (x ^ 7))).add
        ((hasSum_succ_mul_pow hu0 hu1).mul_left (3 * x ^ 9))
      have hcongr : (fun q : ℕ ↦ maj (3 * q + 6) + maj (3 * q + 1 + 6) + maj (3 * q + 2 + 6)) =
          fun q : ℕ ↦ (3 * x ^ 7 * ((q : ℝ) * (x ^ 3) ^ q) + x ^ 7 * (x ^ 3) ^ q) +
            3 * x ^ 9 * (((q + 1 : ℕ) : ℝ) * (x ^ 3) ^ q) := by
        funext q
        have hm0 : ¬ (3 * q + 6 + 1) % 3 = 2 := by omega
        have hm1 : (3 * q + 1 + 6 + 1) % 3 = 2 := by omega
        have hm2 : ¬ (3 * q + 2 + 6 + 1) % 3 = 2 := by omega
        have hp0 : (0 : ℝ) ≤ ((3 * q + 6 + 1 : ℕ) : ℝ) - 6 := by push_cast; linarith
        have hp2 : (0 : ℝ) ≤ ((3 * q + 2 + 6 + 1 : ℕ) : ℝ) - 6 := by push_cast; linarith
        simp only [maj, hm0, hm1, hm2, ↓reduceIte, abs_of_nonneg hp0, abs_of_nonneg hp2, add_zero]
        have hpow0 : x ^ (3 * q + 6 + 1) = x ^ 7 * (x ^ 3) ^ q := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        have hpow2 : x ^ (3 * q + 2 + 6 + 1) = x ^ 9 * (x ^ 3) ^ q := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [hpow0, hpow2]; push_cast; ring
      rw [hcongr, htot.tsum_eq]
      have hsub : 1 - x ^ 3 ≠ 0 := by linarith
      field_simp [hsub]; ring
    have hcube : x ^ 3 ≤ (71 / 100 : ℝ) ^ 3 := by gcongr
    have hden : 1 - (71 / 100 : ℝ) ^ 3 ≤ 1 - x ^ 3 := by linarith
    have hden_pos : (0 : ℝ) < 1 - (71 / 100 : ℝ) ^ 3 := by norm_num
    have hdiv : (x ^ 7 * (1 + 2 * x ^ 3) + 3 * x ^ 9) / (1 - x ^ 3) ^ 2 ≤
        ((71 / 100 : ℝ) ^ 7 * (1 + 2 * (71 / 100) ^ 3) + 3 * (71 / 100) ^ 9) /
          (1 - (71 / 100) ^ 3) ^ 2 := by gcongr
    have hpoly : 5 * x + 3 * x ^ 3 + 2 * x ^ 4 ≤
        5 * (71 / 100 : ℝ) + 3 * (71 / 100) ^ 3 + 2 * (71 / 100) ^ 4 := by gcongr
    have hnum : -6 + (5 * (71 / 100 : ℝ) + 3 * (71 / 100) ^ 3 + 2 * (71 / 100) ^ 4) +
        ((71 / 100 : ℝ) ^ 7 * (1 + 2 * (71 / 100) ^ 3) + 3 * (71 / 100) ^ 9) /
          (1 - (71 / 100) ^ 3) ^ 2 ≤ -(1 / 10 : ℝ) := by norm_num
    push_cast at hle ⊢
    linarith

/-- Concrete modulo-$3$ power-series transversality bound on `[a, 71 / 100]` when coefficients
vanish on indices `n ≡ 1 (mod 3)`: the sublevel set has Lebesgue measure at most
`20 * ε / a ^ 6`. -/
theorem volume_sublevel_powerSeries_mod3_ne_one {a : ℝ} (ha : 0 < a) (hab : a ≤ 71 / 100)
    {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) (hzero : ∀ n, n % 3 = 1 → f n = 0)
    {ε : ℝ} (hε : 0 < ε) :
    volume {x ∈ Set.Icc a (71 / 100) | |1 + ∑' n : ℕ, f (n + 1) * x ^ (n + 1)| < ε} ≤
      ENNReal.ofReal (20 * ε / a ^ 6) := by
  have hmain := volume_sublevel_powerSeries_le ha hab (by norm_num : (71 / 100 : ℝ) < 1)
    6 (by norm_num : (0 : ℝ) < 1 / 10) hf (fun x hx ↦ ?_) hε
  · convert hmain using 2; ring
  · have hx0 : 0 < x := ha.trans_le hx.1
    have hxb : x ≤ 71 / 100 := hx.2
    have hx1 : x < 1 := hxb.trans_lt (by norm_num)
    let maj : ℕ → ℝ :=
      fun n ↦ if (n + 1) % 3 = 1 then 0 else |((n + 1 : ℕ) : ℝ) - 6| * x ^ (n + 1)
    have hsum_maj : Summable maj :=
      summable_filtered_weighted_majorant (fun n ↦ n % 3 = 1) 6 hx0.le hx1
    have hle : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) - 6) * f (n + 1) * x ^ (n + 1) ≤ ∑' n : ℕ, maj n := by
      simpa [maj] using
        tsum_weighted_le_filtered_majorant (fun n ↦ n % 3 = 1) hf hzero 6 hx0.le hx1
    have hsplit : ∑' n : ℕ, maj n =
        (∑ n ∈ Finset.range 6, maj n) + ∑' m : ℕ, maj (m + 6) :=
      (hsum_maj.sum_add_tsum_nat_add 6).symm
    have hfin : ∑ n ∈ Finset.range 6, maj n = 4 * x ^ 2 + 3 * x ^ 3 + x ^ 5 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, maj]
      norm_num
    have htail : ∑' m : ℕ, maj (m + 6) =
        (x ^ 8 * (2 + x ^ 3) + 3 * x ^ 9) / (1 - x ^ 3) ^ 2 := by
      have hsum_tail : Summable (fun m : ℕ ↦ maj (m + 6)) :=
        hsum_maj.comp_injective (add_left_injective 6)
      rw [tsum_eq_tsum_blocks_three hsum_tail]
      have hu0 : 0 ≤ x ^ 3 := pow_nonneg hx0.le 3
      have hu1 : x ^ 3 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
      have hnorm : ‖x ^ 3‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hu0]
      have htot := (((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (3 * x ^ 8)).add
        ((hasSum_geometric_of_lt_one hu0 hu1).mul_left (2 * x ^ 8))).add
        ((hasSum_succ_mul_pow hu0 hu1).mul_left (3 * x ^ 9))
      have hcongr : (fun q : ℕ ↦ maj (3 * q + 6) + maj (3 * q + 1 + 6) + maj (3 * q + 2 + 6)) =
          fun q : ℕ ↦ (3 * x ^ 8 * ((q : ℝ) * (x ^ 3) ^ q) + 2 * x ^ 8 * (x ^ 3) ^ q) +
            3 * x ^ 9 * (((q + 1 : ℕ) : ℝ) * (x ^ 3) ^ q) := by
        funext q
        have hm0 : (3 * q + 6 + 1) % 3 = 1 := by omega
        have hm1 : ¬ (3 * q + 1 + 6 + 1) % 3 = 1 := by omega
        have hm2 : ¬ (3 * q + 2 + 6 + 1) % 3 = 1 := by omega
        have hp1 : (0 : ℝ) ≤ ((3 * q + 1 + 6 + 1 : ℕ) : ℝ) - 6 := by push_cast; linarith
        have hp2 : (0 : ℝ) ≤ ((3 * q + 2 + 6 + 1 : ℕ) : ℝ) - 6 := by push_cast; linarith
        simp only [maj, hm0, hm1, hm2, ↓reduceIte, abs_of_nonneg hp1, abs_of_nonneg hp2, zero_add]
        have hpow1 : x ^ (3 * q + 1 + 6 + 1) = x ^ 8 * (x ^ 3) ^ q := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        have hpow2 : x ^ (3 * q + 2 + 6 + 1) = x ^ 9 * (x ^ 3) ^ q := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [hpow1, hpow2]; push_cast; ring
      rw [hcongr, htot.tsum_eq]
      have hsub : 1 - x ^ 3 ≠ 0 := by linarith
      field_simp [hsub]; ring
    have hcube : x ^ 3 ≤ (71 / 100 : ℝ) ^ 3 := by gcongr
    have hden : 1 - (71 / 100 : ℝ) ^ 3 ≤ 1 - x ^ 3 := by linarith
    have hden_pos : (0 : ℝ) < 1 - (71 / 100 : ℝ) ^ 3 := by norm_num
    have hdiv : (x ^ 8 * (2 + x ^ 3) + 3 * x ^ 9) / (1 - x ^ 3) ^ 2 ≤
        ((71 / 100 : ℝ) ^ 8 * (2 + (71 / 100) ^ 3) + 3 * (71 / 100) ^ 9) /
          (1 - (71 / 100) ^ 3) ^ 2 := by gcongr
    have hpoly : 4 * x ^ 2 + 3 * x ^ 3 + x ^ 5 ≤
        4 * (71 / 100 : ℝ) ^ 2 + 3 * (71 / 100) ^ 3 + (71 / 100) ^ 5 := by gcongr
    have hnum : -6 + (4 * (71 / 100 : ℝ) ^ 2 + 3 * (71 / 100) ^ 3 + (71 / 100) ^ 5) +
        ((71 / 100 : ℝ) ^ 8 * (2 + (71 / 100) ^ 3) + 3 * (71 / 100) ^ 9) /
          (1 - (71 / 100) ^ 3) ^ 2 ≤ -(1 / 10 : ℝ) := by norm_num
    push_cast at hle ⊢
    linarith

end PowerSeriesTransversality

/-! ### Part B: Thinned Bernoulli convolutions, splitting, and first-difference measures -/

section ThinnedBernoulli

private lemma summable_thinnedBernoulliTerm (P : ℕ → Bool) {c : ℝ} (hc : |c| < 1)
    (ω : ℕ → Bool) :
    Summable (fun k : ℕ ↦ if P k then c ^ (k + 1) * (if ω k then (1 : ℝ) else -1) else 0) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg c) hc).mul_left |c|) fun k ↦ ?_
  cases hP : P k
  · simp only [Bool.false_eq_true, ↓reduceIte, norm_zero]
    positivity
  · simp only [↓reduceIte]
    have hs : |if ω k then (1 : ℝ) else -1| = 1 := by cases ω k <;> norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_pow, hs, mul_one, pow_succ']

/-- Thinned random signed geometric series keeping only indices `k` with `P k = true`, when
`|c| < 1`, totalized to `0` for `1 ≤ |c|`. -/
def thinnedBernoulliSeries (P : ℕ → Bool) (c : ℝ) (ω : ℕ → Bool) : ℝ :=
  if |c| < 1 then
    ∑' k : ℕ, if P k then c ^ (k + 1) * (if ω k then (1 : ℝ) else -1) else 0
  else 0

/-- Definitional formula for `ProbabilityTheory.thinnedBernoulliSeries`. -/
theorem thinnedBernoulliSeries_def (P : ℕ → Bool) (c : ℝ) (ω : ℕ → Bool) :
    thinnedBernoulliSeries P c ω =
      if |c| < 1 then
        ∑' k : ℕ, if P k then c ^ (k + 1) * (if ω k then (1 : ℝ) else -1) else 0
      else 0 := by
  rfl

/-- Evaluation of `thinnedBernoulliSeries P c ω` in the convergent regime `|c| < 1`. -/
theorem thinnedBernoulliSeries_of_abs_lt_one (P : ℕ → Bool) {c : ℝ} (hc : |c| < 1)
    (ω : ℕ → Bool) :
    thinnedBernoulliSeries P c ω =
      ∑' k : ℕ, if P k then c ^ (k + 1) * (if ω k then (1 : ℝ) else -1) else 0 := by
  simp [thinnedBernoulliSeries, hc]

/-- Outside the open unit interval (`1 ≤ |c|`), `thinnedBernoulliSeries P c` vanishes. -/
theorem thinnedBernoulliSeries_of_one_le_abs (P : ℕ → Bool) {c : ℝ} (hc : 1 ≤ |c|)
    (ω : ℕ → Bool) :
    thinnedBernoulliSeries P c ω = 0 := by
  rw [thinnedBernoulliSeries_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hc)]

/-- When `P` holds on all indices, `thinnedBernoulliSeries` reduces to
`bernoulliConvolutionSeries`. -/
@[simp, grind =]
theorem thinnedBernoulliSeries_true (c : ℝ) (ω : ℕ → Bool) :
    thinnedBernoulliSeries (fun _ ↦ true) c ω = bernoulliConvolutionSeries c ω := by
  simp [thinnedBernoulliSeries_def, bernoulliConvolutionSeries_def]

/-- For every `P` and `c`, `thinnedBernoulliSeries P c` is continuous on `ℕ → Bool`. -/
theorem continuous_thinnedBernoulliSeries (P : ℕ → Bool) (c : ℝ) :
    Continuous (thinnedBernoulliSeries P c) := by
  by_cases hc : |c| < 1
  · have hfn : thinnedBernoulliSeries P c =
        fun ω : ℕ → Bool ↦
          ∑' k : ℕ, if P k then c ^ (k + 1) * (if ω k then (1 : ℝ) else -1) else 0 :=
      funext (thinnedBernoulliSeries_of_abs_lt_one P hc)
    rw [hfn]
    refine continuous_tsum (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (abs_nonneg c) hc).mul_left |c|) fun k ω ↦ ?_
    · cases hP : P k
      · simpa [hP] using (continuous_const : Continuous (fun _ : ℕ → Bool ↦ (0 : ℝ)))
      · have hcont : Continuous (fun ω : ℕ → Bool ↦
            c ^ (k + 1) * (if ω k then (1 : ℝ) else -1)) :=
          continuous_const.mul
            ((continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
              (continuous_apply k))
        simpa [hP] using hcont
    · cases hP : P k
      · simp only [Bool.false_eq_true, ↓reduceIte, norm_zero]
        positivity
      · simp only [↓reduceIte]
        have hs : |if ω k then (1 : ℝ) else -1| = 1 := by cases ω k <;> norm_num
        rw [Real.norm_eq_abs, abs_mul, abs_pow, hs, mul_one, pow_succ']
  · have hfn : thinnedBernoulliSeries P c = fun _ ↦ 0 :=
      funext (thinnedBernoulliSeries_of_one_le_abs P (not_lt.mp hc))
    rw [hfn]
    exact continuous_const

/-- For every `P` and `c`, `thinnedBernoulliSeries P c` is Borel measurable on `ℕ → Bool`. -/
@[fun_prop]
theorem measurable_thinnedBernoulliSeries (P : ℕ → Bool) (c : ℝ) :
    Measurable (thinnedBernoulliSeries P c) :=
  (continuous_thinnedBernoulliSeries P c).measurable

/-- Uniform geometric bound `|thinnedBernoulliSeries P c ω| ≤ |c| / (1 - |c|)` for `|c| < 1`. -/
theorem abs_thinnedBernoulliSeries_le (P : ℕ → Bool) {c : ℝ} (hc : |c| < 1) (ω : ℕ → Bool) :
    |thinnedBernoulliSeries P c ω| ≤ |c| / (1 - |c|) := by
  rw [thinnedBernoulliSeries_of_abs_lt_one P hc, ← Real.norm_eq_abs]
  have hsum := summable_thinnedBernoulliTerm P hc ω
  have hmaj : HasSum (fun k : ℕ ↦ |c| * |c| ^ k) (|c| / (1 - |c|)) := by
    simpa [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (abs_nonneg c) hc).mul_left |c|
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  refine (hsum.norm.tsum_le_tsum (fun k ↦ ?_) hmaj.summable).trans_eq hmaj.tsum_eq
  cases hP : P k
  · simp only [Bool.false_eq_true, ↓reduceIte, norm_zero]
    positivity
  · simp only [↓reduceIte]
    have hs : |if ω k then (1 : ℝ) else -1| = 1 := by cases ω k <;> norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_pow, hs, mul_one, pow_succ']

/-- The thinned symmetric Bernoulli convolution on `ℝ`, defined as the pushforward of
`MeasureTheory.cantorUniformMeasure` under `thinnedBernoulliSeries P c`. -/
def thinnedBernoulliConvolution (P : ℕ → Bool) (c : ℝ) : Measure ℝ :=
  MeasureTheory.cantorUniformMeasure.map (thinnedBernoulliSeries P c)

/-- Definitional formula for `ProbabilityTheory.thinnedBernoulliConvolution`. -/
theorem thinnedBernoulliConvolution_def (P : ℕ → Bool) (c : ℝ) :
    thinnedBernoulliConvolution P c =
      MeasureTheory.cantorUniformMeasure.map (thinnedBernoulliSeries P c) := by
  rfl

/-- For every `P` and `c`, `thinnedBernoulliConvolution P c` is a Borel probability measure. -/
instance instIsProbabilityMeasureThinnedBernoulliConvolution (P : ℕ → Bool) (c : ℝ) :
    IsProbabilityMeasure (thinnedBernoulliConvolution P c) := by
  rw [thinnedBernoulliConvolution_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_thinnedBernoulliSeries P c).aemeasurable).mpr inferInstance

/-- When `P` holds on all indices, `thinnedBernoulliConvolution` equals `bernoulliConvolution`. -/
@[simp, grind =]
theorem thinnedBernoulliConvolution_true (c : ℝ) :
    thinnedBernoulliConvolution (fun _ ↦ true) c = bernoulliConvolution c := by
  rw [thinnedBernoulliConvolution_def, bernoulliConvolution_def]
  congr 1
  funext ω
  exact thinnedBernoulliSeries_true c ω

/-- For `|c| < 1`, `thinnedBernoulliConvolution P c` is concentrated on
`[-(|c| / (1 - |c|)), |c| / (1 - |c|)]`. -/
theorem thinnedBernoulliConvolution_compl_Icc_eq_zero (P : ℕ → Bool) {c : ℝ} (hc : |c| < 1) :
    thinnedBernoulliConvolution P c (Set.Icc (-(|c| / (1 - |c|))) (|c| / (1 - |c|)))ᶜ = 0 := by
  rw [thinnedBernoulliConvolution_def,
    Measure.map_apply (measurable_thinnedBernoulliSeries P c) measurableSet_Icc.compl]
  have hempty :
      thinnedBernoulliSeries P c ⁻¹' (Set.Icc (-(|c| / (1 - |c|))) (|c| / (1 - |c|)))ᶜ = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_not]
    exact abs_le.mp (abs_thinnedBernoulliSeries_le P hc ω)
  rw [hempty, measure_empty]

private lemma cantorUniformMeasure_finset_pi_singleton (s : Finset ℕ) (b : ℕ → Bool) :
    MeasureTheory.cantorUniformMeasure ((s : Set ℕ).pi fun i ↦ {b i}) =
      (2⁻¹ : ℝ≥0∞) ^ s.card := by
  rw [MeasureTheory.cantorUniformMeasure_def,
    Measure.infinitePi_pi (fun _ : ℕ ↦ MeasureTheory.uniformBoolPMF.toMeasure)
      (fun i _ ↦ measurableSet_singleton (b i))]
  calc
    ∏ i ∈ s, MeasureTheory.uniformBoolPMF.toMeasure {b i}
        = ∏ _i ∈ s, (2⁻¹ : ℝ≥0∞) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            MeasureTheory.uniformBoolPMF_apply]
    _ = (2⁻¹ : ℝ≥0∞) ^ s.card := Finset.prod_const _

private def splitPair (P : ℕ → Bool) (p : (ℕ → Bool) × (ℕ → Bool)) : ℕ → Bool :=
  fun k ↦ if P k then p.1 k else p.2 k

private lemma measurable_splitPair (P : ℕ → Bool) : Measurable (splitPair P) := by
  refine Measurable.of_eval fun k ↦ ?_
  cases hP : P k
  · simp only [splitPair, hP, Bool.false_eq_true, ↓reduceIte]
    exact (measurable_pi_apply k).comp measurable_snd
  · simp only [splitPair, hP, ↓reduceIte]
    exact (measurable_pi_apply k).comp measurable_fst

private lemma map_splitPair_cantorUniformMeasure_prod (P : ℕ → Bool) :
    (MeasureTheory.cantorUniformMeasure.prod MeasureTheory.cantorUniformMeasure).map
      (splitPair P) = MeasureTheory.cantorUniformMeasure := by
  have : IsProbabilityMeasure
      ((MeasureTheory.cantorUniformMeasure.prod MeasureTheory.cantorUniformMeasure).map
        (splitPair P)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_splitPair P).aemeasurable).mpr inferInstance
  refine MeasureTheory.measure_ext_of_wordCylinder fun w ↦ ?_
  rw [Measure.map_apply (measurable_splitPair P) (PiNat.measurableSet_wordCylinder w),
    MeasureTheory.cantorUniformMeasure_wordCylinder]
  let s₁ : Finset ℕ := (Finset.range w.length).filter fun i ↦ P i = true
  let s₂ : Finset ℕ := (Finset.range w.length).filter fun i ↦ P i = false
  let b : ℕ → Bool := fun i ↦ if h : i < w.length then w[i]'h else false
  let A : Set (ℕ → Bool) := (s₁ : Set ℕ).pi fun i ↦ {b i}
  let B : Set (ℕ → Bool) := (s₂ : Set ℕ).pi fun i ↦ {b i}
  have hpre : splitPair P ⁻¹' PiNat.wordCylinder w = A ×ˢ B := by
    ext ⟨ω₁, ω₂⟩
    simp only [Set.mem_preimage, PiNat.mem_wordCylinder_iff, Set.mem_prod, A, B, Set.mem_pi,
      Finset.mem_coe, s₁, s₂, Finset.mem_filter, Finset.mem_range, Set.mem_singleton_iff,
      splitPair, b]
    constructor
    · intro h
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · simpa [hi.1, hi.2] using h i hi.1
      · simpa [hi.1, hi.2] using h i hi.1
    · rintro ⟨h₁, h₂⟩ i hi
      cases hPi : P i
      · simpa [hi, hPi] using h₂ i ⟨hi, hPi⟩
      · simpa [hi, hPi] using h₁ i ⟨hi, hPi⟩
  rw [hpre, Measure.prod_prod, cantorUniformMeasure_finset_pi_singleton,
    cantorUniformMeasure_finset_pi_singleton, ← pow_add]
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by
    rw [h1] at h2; exact Bool.noConfusion h2
  have hunion : s₁ ∪ s₂ = Finset.range w.length := by
    ext i
    simp only [Finset.mem_union, s₁, s₂, Finset.mem_filter, Finset.mem_range]
    cases P i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]

/-- Convolution splitting of symmetric Bernoulli convolutions: for any binary index selector `P`
and `|c| < 1`, `bernoulliConvolution c` is the additive convolution of the complementary thinned
Bernoulli convolutions for `P` and `fun k ↦ !P k`. -/
theorem bernoulliConvolution_eq_map_add_thinned (P : ℕ → Bool) {c : ℝ} (hc : |c| < 1) :
    bernoulliConvolution c =
      ((thinnedBernoulliConvolution P c).prod
        (thinnedBernoulliConvolution (fun k ↦ !P k) c)).map
        (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
  have hm1 := measurable_thinnedBernoulliSeries P c
  have hm2 := measurable_thinnedBernoulliSeries (fun k ↦ !P k) c
  rw [thinnedBernoulliConvolution_def, thinnedBernoulliConvolution_def,
    Measure.map_prod_map MeasureTheory.cantorUniformMeasure MeasureTheory.cantorUniformMeasure
      hm1 hm2,
    Measure.map_map measurable_add (hm1.prodMap hm2)]
  have hcomp :
      ((fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
          Prod.map (thinnedBernoulliSeries P c) (thinnedBernoulliSeries (fun k ↦ !P k) c)) =
        bernoulliConvolutionSeries c ∘ splitPair P := by
    funext ⟨ω₁, ω₂⟩
    simp only [Function.comp_apply, Prod.map_apply,
      thinnedBernoulliSeries_of_abs_lt_one P hc,
      thinnedBernoulliSeries_of_abs_lt_one (fun k ↦ !P k) hc,
      bernoulliConvolutionSeries_of_abs_lt_one hc]
    rw [← (summable_thinnedBernoulliTerm P hc ω₁).tsum_add
      (summable_thinnedBernoulliTerm (fun k ↦ !P k) hc ω₂)]
    exact tsum_congr fun k ↦ by cases hPk : P k <;> simp [splitPair, hPk]
  rw [hcomp, ← Measure.map_map (measurable_bernoulliConvolutionSeries c) (measurable_splitPair P),
    map_splitPair_cantorUniformMeasure_prod, bernoulliConvolution_def]

private def subseq (m : ℕ) (ω : ℕ → Bool) : ℕ → Bool :=
  fun j ↦ ω (m * j + (m - 1))

private lemma measurable_subseq (m : ℕ) : Measurable (subseq m) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (m * j + (m - 1))

private lemma injective_subseqIdx {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (fun j : ℕ ↦ m * j + (m - 1)) := by
  intro j₁ j₂ h
  dsimp only at h
  exact Nat.mul_left_cancel (by omega : 0 < m) (Nat.add_right_cancel h)

private lemma map_subseq_cantorUniformMeasure {m : ℕ} (hm : 1 ≤ m) :
    MeasureTheory.cantorUniformMeasure.map (subseq m) = MeasureTheory.cantorUniformMeasure := by
  have : IsProbabilityMeasure (MeasureTheory.cantorUniformMeasure.map (subseq m)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_subseq m).aemeasurable).mpr inferInstance
  refine MeasureTheory.measure_ext_of_wordCylinder fun w ↦ ?_
  rw [Measure.map_apply (measurable_subseq m) (PiNat.measurableSet_wordCylinder w),
    MeasureTheory.cantorUniformMeasure_wordCylinder]
  let idx : ℕ → ℕ := fun j ↦ m * j + (m - 1)
  have hidx_inj : Function.Injective idx := injective_subseqIdx hm
  have hdiv : ∀ j : ℕ, idx j / m = j := fun j ↦ by
    dsimp only [idx]
    rw [Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt (by omega : m - 1 < m), add_zero]
  let s : Finset ℕ := (Finset.range w.length).image idx
  let b : ℕ → Bool := fun i ↦ if h : i / m < w.length then w[i / m]'h else false
  have hpre : subseq m ⁻¹' PiNat.wordCylinder w = (s : Set ℕ).pi fun i ↦ {b i} := by
    ext ω
    simp only [Set.mem_preimage, PiNat.mem_wordCylinder_iff, Set.mem_pi, Finset.mem_coe, s,
      Finset.mem_image, Finset.mem_range, Set.mem_singleton_iff, subseq, b]
    constructor
    · rintro h i ⟨j, hj, rfl⟩
      simpa [hdiv j, hj] using h j hj
    · intro h j hj
      simpa [hdiv j, hj] using h (idx j) ⟨j, hj, rfl⟩
  rw [hpre, cantorUniformMeasure_finset_pi_singleton,
    Finset.card_image_of_injective _ hidx_inj, Finset.card_range]

/-- Power-subsequence identity for thinned Bernoulli convolutions: keeping only indices `k` with
`m ∣ (k + 1)` (`1 ≤ m`, `|c| < 1`) yields `bernoulliConvolution (c ^ m)`. -/
theorem thinnedBernoulliConvolution_mod_eq_pow {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : |c| < 1) :
    thinnedBernoulliConvolution (fun k ↦ decide ((k + 1) % m = 0)) c =
      bernoulliConvolution (c ^ m) := by
  have hcm : |c ^ m| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg c) hc (by omega)
  have hseries :
      thinnedBernoulliSeries (fun k ↦ decide ((k + 1) % m = 0)) c =
        bernoulliConvolutionSeries (c ^ m) ∘ subseq m := by
    funext ω
    simp only [Function.comp_apply,
      thinnedBernoulliSeries_of_abs_lt_one _ hc,
      bernoulliConvolutionSeries_of_abs_lt_one hcm]
    let idx : ℕ → ℕ := fun j ↦ m * j + (m - 1)
    have hidx_inj : Function.Injective idx := injective_subseqIdx hm
    have hsupp : Function.support (fun k : ℕ ↦
        if decide ((k + 1) % m = 0) then c ^ (k + 1) * (if ω k then (1 : ℝ) else -1) else 0) ⊆
          Set.range idx := by
      intro k hk
      by_cases hmod : (k + 1) % m = 0
      · refine ⟨(k + 1) / m - 1, ?_⟩
        dsimp only [idx]
        have hmul : m * ((k + 1) / m) = k + 1 := by
          have h := Nat.div_add_mod (k + 1) m
          omega
        have hpos : 1 ≤ (k + 1) / m := by
          rcases Nat.eq_zero_or_pos ((k + 1) / m) with h0 | hpos
          · rw [h0, mul_zero] at hmul; omega
          · exact hpos
        have hsub : m * ((k + 1) / m - 1) + m = k + 1 := by
          calc
            m * ((k + 1) / m - 1) + m = m * ((k + 1) / m - 1 + 1) := by rw [mul_add, mul_one]
            _ = m * ((k + 1) / m) := by rw [Nat.sub_add_cancel hpos]
            _ = k + 1 := hmul
        omega
      · exact absurd (by simp [hmod]) hk
    rw [← hidx_inj.tsum_eq hsupp]
    refine tsum_congr fun j ↦ ?_
    have hidx1 : idx j + 1 = m * (j + 1) := by
      dsimp only [idx]
      have h1 : m * j + (m - 1) + 1 = m * j + m := by omega
      rw [h1, mul_add, mul_one]
    have hdec : decide ((m * (j + 1)) % m = 0) = true :=
      decide_eq_true (Nat.mul_mod_right m (j + 1))
    simp only [hidx1, hdec, ↓reduceIte, pow_mul, subseq, idx]; rfl
  rw [thinnedBernoulliConvolution_def, hseries,
    ← Measure.map_map (measurable_bernoulliConvolutionSeries (c ^ m)) (measurable_subseq m),
    map_subseq_cantorUniformMeasure hm, bernoulliConvolution_def]

/-- Number of indices `j < k` at which `P j = true`. -/
def countTrueBefore (P : ℕ → Bool) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun j ↦ P j = true).card

/-- Definitional formula for `ProbabilityTheory.countTrueBefore`. -/
theorem countTrueBefore_def (P : ℕ → Bool) (k : ℕ) :
    countTrueBefore P k = ((Finset.range k).filter fun j ↦ P j = true).card := by
  rfl

private lemma measurableSet_agree_before (P : ℕ → Bool) (k : ℕ) :
    MeasurableSet
      {p : (ℕ → Bool) × (ℕ → Bool) | ∀ j < k, P j = true → p.1 j = p.2 j} := by
  have heq :
      {p : (ℕ → Bool) × (ℕ → Bool) | ∀ j < k, P j = true → p.1 j = p.2 j} =
        ⋂ j ∈ (Finset.range k).filter (fun j ↦ P j = true),
          {p : (ℕ → Bool) × (ℕ → Bool) | p.1 j = p.2 j} := by
    ext p; simp
  rw [heq]
  exact Finset.measurableSet_biInter _ fun j _ ↦
    measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)

/-- Product-measure formula for the first-difference event on `P`-active coordinates: if
`P k = true`, then the probability under `cantorUniformMeasure × cantorUniformMeasure` that two
independent binary sequences agree on all `P`-active coordinates `< k` and differ at `k` equals
`2⁻¹ ^ (countTrueBefore P k + 1)`. -/
theorem cantorUniformMeasure_prod_firstDiff_eq (P : ℕ → Bool) {k : ℕ} (hPk : P k = true) :
    (MeasureTheory.cantorUniformMeasure.prod MeasureTheory.cantorUniformMeasure)
      {p : (ℕ → Bool) × (ℕ → Bool) |
        (∀ j < k, P j = true → p.1 j = p.2 j) ∧ p.1 k ≠ p.2 k} =
      (2 : ℝ≥0∞)⁻¹ ^ (countTrueBefore P k + 1) := by
  let E : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    {p | (∀ j < k, P j = true → p.1 j = p.2 j) ∧ p.1 k ≠ p.2 k}
  have hE_eq : E = {p | ∀ j < k, P j = true → p.1 j = p.2 j} ∩ {p | p.1 k = p.2 k}ᶜ := rfl
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact (measurableSet_agree_before P k).inter
      (measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst)
        ((measurable_pi_apply k).comp measurable_snd)).compl
  rw [Measure.prod_apply hE_meas]
  let s : Finset ℕ := (Finset.range k).filter fun j ↦ P j = true
  have hk_not : k ∉ s := by simp [s]
  have hfiber : ∀ ω₁ : ℕ → Bool,
      MeasureTheory.cantorUniformMeasure (Prod.mk ω₁ ⁻¹' E) =
        (2 : ℝ≥0∞)⁻¹ ^ (countTrueBefore P k + 1) := by
    intro ω₁
    let b : ℕ → Bool := fun j ↦ if j = k then !(ω₁ k) else ω₁ j
    have hpre : Prod.mk ω₁ ⁻¹' E = ((insert k s : Finset ℕ) : Set ℕ).pi fun j ↦ {b j} := by
      ext ω₂
      simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
        Finset.mem_insert, s, Finset.mem_filter, Finset.mem_range, Set.mem_singleton_iff, b]
      constructor
      · rintro ⟨hpre, hne⟩ j (rfl | ⟨hjk, hPj⟩)
        · simp only [↓reduceIte]
          cases h1 : ω₁ j <;> cases h2 : ω₂ j <;> simp_all
        · simp only [hjk.ne, ↓reduceIte]
          exact (hpre j hjk hPj).symm
      · intro h
        refine ⟨fun j hjk hPj ↦ ?_, ?_⟩
        · have hj := h j (Or.inr ⟨hjk, hPj⟩)
          simp only [hjk.ne, ↓reduceIte] at hj
          exact hj.symm
        · have hk := h k (Or.inl rfl)
          simp only [↓reduceIte] at hk
          rw [hk]
          cases ω₁ k <;> decide
    rw [hpre, cantorUniformMeasure_finset_pi_singleton, Finset.card_insert_of_notMem hk_not]
    rfl
  simp_rw [hfiber]
  rw [lintegral_const, measure_univ, mul_one]

/-- When `P` holds at infinitely many indices, the diagonal event where two independent binary
sequences agree at all `P`-active coordinates has product measure zero. -/
theorem cantorUniformMeasure_prod_eq_on_pred_eq_zero (P : ℕ → Bool)
    (hP : ∀ N, ∃ k ≥ N, P k = true) :
    (MeasureTheory.cantorUniformMeasure.prod MeasureTheory.cantorUniformMeasure)
      {p : (ℕ → Bool) × (ℕ → Bool) | ∀ k, P k = true → p.1 k = p.2 k} = 0 := by
  let μ := MeasureTheory.cantorUniformMeasure.prod MeasureTheory.cantorUniformMeasure
  let A : Set ((ℕ → Bool) × (ℕ → Bool)) := {p | ∀ k, P k = true → p.1 k = p.2 k}
  have hprefix : ∀ k : ℕ, μ A ≤ (2 : ℝ≥0∞)⁻¹ ^ countTrueBefore P k := by
    intro k
    let Ak : Set ((ℕ → Bool) × (ℕ → Bool)) := {p | ∀ j < k, P j = true → p.1 j = p.2 j}
    have hsub : A ⊆ Ak := fun p hp j _ hPj ↦ hp j hPj
    refine (measure_mono hsub).trans_eq ?_
    rw [Measure.prod_apply (measurableSet_agree_before P k)]
    let s : Finset ℕ := (Finset.range k).filter fun j ↦ P j = true
    have hfiber : ∀ ω₁ : ℕ → Bool,
        MeasureTheory.cantorUniformMeasure (Prod.mk ω₁ ⁻¹' Ak) =
          (2 : ℝ≥0∞)⁻¹ ^ countTrueBefore P k := by
      intro ω₁
      have hpre : Prod.mk ω₁ ⁻¹' Ak = (s : Set ℕ).pi fun j ↦ {ω₁ j} := by
        ext ω₂
        simp only [Set.mem_preimage, Ak, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, s,
          Finset.mem_filter, Finset.mem_range, Set.mem_singleton_iff]
        exact ⟨fun h j ⟨hjk, hPj⟩ ↦ (h j hjk hPj).symm, fun h j hjk hPj ↦ (h j ⟨hjk, hPj⟩).symm⟩
      rw [hpre, cantorUniformMeasure_finset_pi_singleton]
      rfl
    rw [lintegral_congr hfiber, lintegral_const, measure_univ, mul_one]
  have hcount_large : ∀ n : ℕ, ∃ k : ℕ, n ≤ countTrueBefore P k := by
    intro n
    induction n with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ n ih =>
        obtain ⟨k, hk⟩ := ih
        obtain ⟨k', hk'ge, hPk'⟩ := hP k
        refine ⟨k' + 1, ?_⟩
        let s₁ := (Finset.range k).filter fun j ↦ P j = true
        let s₂ := (Finset.range (k' + 1)).filter fun j ↦ P j = true
        have hsub : insert k' s₁ ⊆ s₂ := by
          intro j hj
          simp only [Finset.mem_insert, s₁, s₂, Finset.mem_filter, Finset.mem_range] at hj ⊢
          rcases hj with rfl | ⟨hjk, hPj⟩
          · exact ⟨Nat.lt_succ_self _, hPk'⟩
          · exact ⟨by omega, hPj⟩
        have hk'_not : k' ∉ s₁ := by
          simp only [s₁, Finset.mem_filter, Finset.mem_range, not_and]
          intro hlt; omega
        have hcard : s₁.card + 1 ≤ s₂.card := by
          rw [← Finset.card_insert_of_notMem hk'_not]
          exact Finset.card_le_card hsub
        rw [countTrueBefore_def] at hk ⊢
        change n + 1 ≤ s₂.card
        change n ≤ s₁.card at hk
        omega
  have hle_pow : ∀ n : ℕ, μ A ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    intro n
    obtain ⟨k, hk⟩ := hcount_large n
    exact (hprefix k).trans (pow_le_pow_right_of_le_one (by norm_num) hk)
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ n) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_antisymm (ge_of_tendsto' htend hle_pow) bot_le

/-- Every normalized difference coefficient in `thinnedBernoulliSeries_sub_eq_factor` has absolute
value at most `1` (and vanishes whenever `P (k + m) = false`). -/
theorem abs_thinnedBernoulliDiffCoeff_le_one (P : ℕ → Bool) (ω₁ ω₂ : ℕ → Bool) (k m : ℕ) :
    |if P (k + m) then
      (if ω₁ k then (1 : ℝ) else -1) *
        ((if ω₁ (k + m) then (1 : ℝ) else -1) - (if ω₂ (k + m) then (1 : ℝ) else -1)) / 2
    else 0| ≤ 1 := by
  cases P (k + m) <;> cases ω₁ k <;> cases ω₁ (k + m) <;> cases ω₂ (k + m) <;> norm_num

/-- Factorization of the difference of two thinned Bernoulli series at their first `P`-active
disagreement index `k`: if `P k = true`, `ω₁` and `ω₂` agree on all `P`-active indices `< k`,
and `ω₁ k ≠ ω₂ k`, then `|thinnedBernoulliSeries P c ω₁ - thinnedBernoulliSeries P c ω₂|` factors
as `2 * |c| ^ (k + 1)` times the absolute value of a bounded-coefficient power series with
constant term `1`. -/
theorem thinnedBernoulliSeries_sub_eq_factor (P : ℕ → Bool) {c : ℝ} (hc : |c| < 1)
    (ω₁ ω₂ : ℕ → Bool) {k : ℕ} (hPk : P k = true)
    (hpre : ∀ j < k, P j = true → ω₁ j = ω₂ j) (hne : ω₁ k ≠ ω₂ k) :
    |thinnedBernoulliSeries P c ω₁ - thinnedBernoulliSeries P c ω₂| =
      2 * |c| ^ (k + 1) *
        |1 + ∑' n : ℕ,
          (if P (k + n + 1) then
            (if ω₁ k then (1 : ℝ) else -1) *
              ((if ω₁ (k + n + 1) then (1 : ℝ) else -1) -
                (if ω₂ (k + n + 1) then (1 : ℝ) else -1)) / 2
          else 0) * c ^ (n + 1)| := by
  rw [thinnedBernoulliSeries_of_abs_lt_one P hc, thinnedBernoulliSeries_of_abs_lt_one P hc]
  have hsum1 := summable_thinnedBernoulliTerm P hc ω₁
  have hsum2 := summable_thinnedBernoulliTerm P hc ω₂
  rw [← hsum1.tsum_sub hsum2]
  let d : ℕ → ℝ := fun j ↦
    (if P j then c ^ (j + 1) * (if ω₁ j then (1 : ℝ) else -1) else 0) -
      (if P j then c ^ (j + 1) * (if ω₂ j then (1 : ℝ) else -1) else 0)
  have hsum_d : Summable d := hsum1.sub hsum2
  rw [← hsum_d.sum_add_tsum_nat_add (k + 1)]
  have hsum_fin : ∑ j ∈ Finset.range (k + 1), d j =
      2 * (if ω₁ k then (1 : ℝ) else -1) * c ^ (k + 1) := by
    rw [Finset.sum_range_succ]
    have hzero : ∑ j ∈ Finset.range k, d j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      dsimp only [d]
      cases hPj : P j
      · simp
      · simp [hpre j hjk hPj]
    rw [hzero, zero_add]
    dsimp only [d]
    simp only [hPk, ↓reduceIte]
    cases h1 : ω₁ k <;> cases h2 : ω₂ k
    · exact absurd (h1.trans h2.symm) hne
    · simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · exact absurd (h1.trans h2.symm) hne
  have htail : ∑' n : ℕ, d (n + (k + 1)) =
      2 * (if ω₁ k then (1 : ℝ) else -1) * c ^ (k + 1) *
        ∑' n : ℕ,
          (if P (k + n + 1) then
            (if ω₁ k then (1 : ℝ) else -1) *
              ((if ω₁ (k + n + 1) then (1 : ℝ) else -1) -
                (if ω₂ (k + n + 1) then (1 : ℝ) else -1)) / 2
          else 0) * c ^ (n + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hidx : n + (k + 1) = k + n + 1 := by omega
    have hpow : c ^ (k + n + 1 + 1) = c ^ (k + 1) * c ^ (n + 1) := by
      rw [← pow_add]; congr 1; omega
    dsimp only [d]
    rw [hidx]
    cases hPn : P (k + n + 1)
    · simp
    · simp only [↓reduceIte, hpow]
      cases ω₁ k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [hsum_fin, htail]
  have hfac : ∀ A B : ℝ, A + A * B = A * (1 + B) := fun A B ↦ by ring
  rw [hfac, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
  have hs : |if ω₁ k then (1 : ℝ) else -1| = 1 := by cases ω₁ k <;> norm_num
  rw [hs, mul_one]

end ThinnedBernoulli

end ProbabilityTheory
