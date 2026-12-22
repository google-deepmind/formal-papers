module

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Topology.MetricSpace.HolderNorm

import PaperLib.Probability.GaussianCorrelation.Royen
import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Cdf
import TauCeti.Topology.MetricSpace.Holder

/-!
# Fractional Brownian Motion: Dyadic Chaining, Hölder Moments, and Small-Ball Bounds

This module develops deterministic dyadic chaining on `[0, 1]`, all-order `L^p` integrability of
the `[0, 1]` Hölder seminorm for fractional Brownian motion (fBM), and the Kuelbs–Li–Shao (1995)
Hölder small-ball probability lower bound proved via Royen's (2014) Gaussian correlation inequality:

1. **Deterministic dyadic chaining on `[0, 1]`**: controls `|x t - x s|` and the extended Hölder
   seminorm `eHolderNorm γ` of any function `x : ℝ → ℝ` continuous on `[0, 1]` by the dyadic
   increment maxima `dyadicStepMax x n` for `n ≥ 1`.
2. **Measurability, almost-sure Hölder regularity, and all `L^p` moments**: defines
   `fbmHolderNorm01 γ X ω`, proves its `P`-almost-everywhere measurability by reduction to a
   countable dyadic supremum, proves almost-sure finiteness (`ae_holderOn_Icc`), and establishes
   `Integrable (fun ω ↦ (fbmHolderNorm01 γ X ω).toReal ^ p) P` and `MemLp` of all finite orders
   for every `0 < γ < H`.
3. **Kuelbs–Li–Shao Hölder small-ball inequality**: for every fractional Brownian motion `X` with
   Hurst exponent `H` and every `0 < δ < H`, proves the existence of a constant `C > 0` such that
   `Real.exp (-C / x) ≤ P.real {ω | fbmHolderNorm01 (H - δ) X ω ≤ ENNReal.ofReal (x ^ δ)}` for all
   `0 < x ≤ 1` (together with its explicit pointwise increment form), via finite-dimensional
   applications of Royen's Gaussian correlation inequality and monotone continuity of measure.
4. **Canonical non-vacuity witness**: instantiates the moment and small-ball bounds on an actual
   everywhere-continuous fractional Brownian motion on `ℝ≥0 → ℝ`.

## Main declarations

* `ProbabilityTheory.dyadicStepMax`, `ProbabilityTheory.dyadicStepMax_def`,
  `ProbabilityTheory.dyadicStepMax_nonneg`, `ProbabilityTheory.abs_sub_dyadic_le_dyadicStepMax`,
  `ProbabilityTheory.dyadicStepMax_le_iff`,
  `ProbabilityTheory.abs_sub_le_of_dyadic_increment_bound`,
  `ProbabilityTheory.eHolderNorm_le_of_dyadic_increment_bound`,
  `ProbabilityTheory.eHolderNorm_le_iSup_dyadicStepMax`.
* `ProbabilityTheory.fbmHolderNorm01`, `ProbabilityTheory.fbmHolderNorm01_def`,
  `ProbabilityTheory.fbmHolderNorm01_le_ofReal_iff`,
  `ProbabilityTheory.IsFractionalBrownianMotion.aemeasurable_fbmHolderNorm01`,
  `ProbabilityTheory.IsFractionalBrownianMotion.lintegral_fbmHolderNorm01_rpow_lt_top`,
  `ProbabilityTheory.IsFractionalBrownianMotion.ae_fbmHolderNorm01_lt_top`,
  `ProbabilityTheory.IsFractionalBrownianMotion.ae_holderOn_Icc`,
  `ProbabilityTheory.IsFractionalBrownianMotion.integrable_holderNorm01_rpow`,
  `ProbabilityTheory.IsFractionalBrownianMotion.memLp_holderNorm01`.
* `ProbabilityTheory.IsFractionalBrownianMotion.smallBall_holder_pointwise`,
  `ProbabilityTheory.IsFractionalBrownianMotion.smallBall_holder`.
* `ProbabilityTheory.exists_fbm_smallBall_witness`.

## References

* Horatio Boedihardjo, Xi Geng, *On the lack of Gaussian tail for rough line integrals along
  fractional Brownian paths*, arXiv:2206.12161 (2023) (source licensed under CC0 1.0).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### Deterministic dyadic chaining on `[0, 1]` -/

section DyadicChaining

/-- Maximum absolute dyadic increment of `x : ℝ → ℝ` at dyadic level `n : ℕ` on `[0, 1]`:
`max_{0 ≤ k < 2 ^ n} |x ((k + 1) / 2 ^ n) - x (k / 2 ^ n)|`. -/
noncomputable def dyadicStepMax (x : ℝ → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (2 ^ n)).sup' (Finset.nonempty_range_iff.mpr (by positivity)) fun k ↦
    |x (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - x ((k : ℝ) / (2 : ℝ) ^ n)|

/-- Definitional expansion of `dyadicStepMax`. -/
theorem dyadicStepMax_def (x : ℝ → ℝ) (n : ℕ) :
    dyadicStepMax x n =
      (Finset.range (2 ^ n)).sup' (Finset.nonempty_range_iff.mpr (by positivity)) fun k ↦
        |x (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - x ((k : ℝ) / (2 : ℝ) ^ n)| := by rfl

/-- Every dyadic increment at level `n` is bounded by `dyadicStepMax x n`. -/
theorem abs_sub_dyadic_le_dyadicStepMax (x : ℝ → ℝ) {n k : ℕ} (hk : k < 2 ^ n) :
    |x (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - x ((k : ℝ) / (2 : ℝ) ^ n)| ≤ dyadicStepMax x n :=
  Finset.le_sup'
    (f := fun j ↦ |x (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - x ((j : ℝ) / (2 : ℝ) ^ n)|)
    (Finset.mem_range.mpr hk)

/-- `dyadicStepMax x n` is nonnegative for every `x` and `n`. -/
theorem dyadicStepMax_nonneg (x : ℝ → ℝ) (n : ℕ) : 0 ≤ dyadicStepMax x n :=
  (abs_nonneg _).trans (abs_sub_dyadic_le_dyadicStepMax x (pow_pos two_pos n))

/-- Upper-bound characterization of `dyadicStepMax`. -/
theorem dyadicStepMax_le_iff {x : ℝ → ℝ} {n : ℕ} {M : ℝ} :
    dyadicStepMax x n ≤ M ↔
      ∀ k < 2 ^ n, |x (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - x ((k : ℝ) / (2 : ℝ) ^ n)| ≤ M := by
  simp only [dyadicStepMax_def, Finset.sup'_le_iff, Finset.mem_range]

private noncomputable def dyadicIndex (u : ℝ) (n : ℕ) : ℕ := Nat.floor ((2 : ℝ) ^ n * u)

private noncomputable def dyadicFloor (u : ℝ) (n : ℕ) : ℝ := (dyadicIndex u n : ℝ) / (2 : ℝ) ^ n

private lemma dyadicIndex_le_pow {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dyadicIndex u n ≤ 2 ^ n :=
  Nat.floor_le_of_le <|
    (mul_le_mul_of_nonneg_left hu.2 (by positivity)).trans_eq (by norm_cast; rw [mul_one])

private lemma dyadicFloor_mem_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    dyadicFloor u n ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold dyadicFloor; positivity,
    by unfold dyadicFloor; rw [div_le_one (by positivity)]; exact_mod_cast dyadicIndex_le_pow hu n⟩

private lemma tendsto_dyadicFloor {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Tendsto (dyadicFloor u) atTop (𝓝 u) := by
  have hu0 : 0 ≤ u := hu.1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  have hle : dyadicFloor u n ≤ u := by
    unfold dyadicFloor dyadicIndex
    rw [div_le_iff₀ (by positivity), mul_comm]; exact Nat.floor_le (by positivity)
  have hlt : u - dyadicFloor u n < (1 / 2 : ℝ) ^ n := by
    have h1 : (2 : ℝ) ^ n * u < (dyadicIndex u n : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : u < ((dyadicIndex u n : ℝ) + 1) / (2 : ℝ) ^ n :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith)
    unfold dyadicFloor; rw [add_div, one_div] at h2; rw [one_div, inv_pow]; linarith
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hlt.le

private lemma abs_sub_dyadicFloor_succ_le {x : ℝ → ℝ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    |x (dyadicFloor u (n + 1)) - x (dyadicFloor u n)| ≤ dyadicStepMax x (n + 1) := by
  have hu0 : 0 ≤ u := hu.1; set k := dyadicIndex u n
  have hle : 2 * k ≤ dyadicIndex u (n + 1) := Nat.le_floor <| by
    have hk : (k : ℝ) ≤ (2 : ℝ) ^ n * u := Nat.floor_le (by positivity)
    push_cast; rw [pow_succ']; linarith
  have hlt : dyadicIndex u (n + 1) < 2 * k + 2 := (Nat.floor_lt (by positivity)).mpr <| by
    have hk : (2 : ℝ) ^ n * u < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    push_cast; rw [pow_succ']; linarith
  have h0 : dyadicFloor u n = ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
    unfold dyadicFloor
    rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ', mul_div_mul_left _ _ two_ne_zero]
  rcases (by omega : dyadicIndex u (n + 1) = 2 * k ∨ dyadicIndex u (n + 1) = 2 * k + 1) with h | h
  · rw [show dyadicFloor u (n + 1) = dyadicFloor u n by rw [h0]; unfold dyadicFloor; rw [h],
      sub_self, abs_zero]
    exact dyadicStepMax_nonneg x (n + 1)
  · rw [show dyadicFloor u (n + 1) = (((2 * k + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (n + 1) by
      unfold dyadicFloor; rw [h], h0]
    exact abs_sub_dyadic_le_dyadicStepMax x (by have := dyadicIndex_le_pow hu (n + 1); omega)

private lemma dyadic_tail_bound {x : ℝ → ℝ} {γ K : ℝ}
    (hγ : 0 < γ) (hx : ContinuousOn x (Icc (0 : ℝ) 1))
    (hdyad : ∀ n : ℕ, 1 ≤ n → dyadicStepMax x n ≤ K * ((2 : ℝ) ^ (-(n : ℝ))) ^ γ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    |x u - x (dyadicFloor u (m + 1))| ≤
      K * (2 : ℝ) ^ (-γ) * ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ))) ^ γ / (1 - (2 : ℝ) ^ (-γ)) := by
  set r : ℝ := (2 : ℝ) ^ (-γ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have h1r : 0 < 1 - r := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hK_nn : 0 ≤ K := nonneg_of_mul_nonneg_left
    ((dyadicStepMax_nonneg x 1).trans (hdyad 1 le_rfl))
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos two_pos _) _)
  set Q : ℝ := ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ))) ^ γ
  have hstep : ∀ L : ℕ, |x (dyadicFloor u (L + (m + 1))) - x (dyadicFloor u (m + 1))| ≤
      K * r * Q * ∑ j ∈ Finset.range L, r ^ j := fun L ↦ by
    induction L with
    | zero => simp
    | succ L ih =>
      have htri := abs_sub_le (x (dyadicFloor u (L + 1 + (m + 1))))
        (x (dyadicFloor u (L + (m + 1)))) (x (dyadicFloor u (m + 1)))
      have hlast : |x (dyadicFloor u (L + 1 + (m + 1))) - x (dyadicFloor u (L + (m + 1)))| ≤
          K * r * Q * r ^ L := by
        rw [show L + 1 + (m + 1) = L + (m + 1) + 1 by omega]
        refine (abs_sub_dyadicFloor_succ_le hu (L + (m + 1))).trans
          ((hdyad (L + (m + 1) + 1) (by omega)).trans_eq ?_)
        have hpow : ((2 : ℝ) ^ (-((L + (m + 1) + 1 : ℕ) : ℝ))) ^ γ = r * Q * r ^ L := by
          dsimp only [r, Q]
          rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) L, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 1; push_cast; ring
        rw [hpow]; ring
      rw [Finset.sum_range_succ, mul_add]; linarith
  have hbound : ∀ L : ℕ, |x (dyadicFloor u (L + (m + 1))) - x (dyadicFloor u (m + 1))| ≤
      K * r * Q / (1 - r) := fun L ↦ by
    have hgeom : ∑ j ∈ Finset.range L, r ^ j ≤ 1 / (1 - r) := by
      rw [le_div_iff₀ h1r]; linarith [geom_sum_mul r L, pow_nonneg hr_pos.le L]
    exact ((hstep L).trans (mul_le_mul_of_nonneg_left hgeom (by positivity))).trans_eq (by ring)
  have htend_u : Tendsto (fun L : ℕ ↦ dyadicFloor u (L + (m + 1))) atTop (𝓝[Icc (0 : ℝ) 1] u) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_dyadicFloor hu).comp (tendsto_add_atTop_nat (m + 1)))
      (.of_forall fun L ↦ dyadicFloor_mem_Icc hu (L + (m + 1)))
  exact le_of_tendsto ((((hx u hu).tendsto.comp htend_u).sub tendsto_const_nhds).abs)
    (.of_forall hbound)

private lemma exists_pow_two_sandwich {y : ℝ} (hy : 1 ≤ y) :
    ∃ n : ℕ, y ≤ (2 : ℝ) ^ n ∧ (2 : ℝ) ^ n < 2 * y := by
  classical
  have hex : ∃ n : ℕ, y ≤ (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt y
    exact ⟨n, hn.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero]; linarith
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hlt : (2 : ℝ) ^ m < y := not_le.mp (Nat.find_min hex (hm ▸ Nat.lt_succ_self m))
    rw [hm, pow_succ']; linarith

private lemma exists_dyadic_scale {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) :
    ∃ m : ℕ, (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) < d ∧ d ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
  classical
  have hex : ∃ n : ℕ, 1 / d < (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
    exact ⟨n, hn.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)⟩
  have hspec : 1 / d < (2 : ℝ) ^ Nat.find hex := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := fun h0 ↦ by
    rw [h0, pow_zero] at hspec; linarith [(one_le_div hd0).mpr hd1]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hmin : (2 : ℝ) ^ m ≤ 1 / d := not_lt.mp (Nat.find_min hex (hm ▸ Nat.lt_succ_self m))
  rw [hm] at hspec
  refine ⟨m, ?_, ?_⟩
  · rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_lt_comm₀ (by positivity) hd0, ← one_div]
    exact hspec
  · rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, le_inv_comm₀ hd0 (by positivity), ← one_div]
    exact hmin

/-- **Deterministic dyadic chaining inequality on `[0, 1]`**: if `x : ℝ → ℝ` is continuous on
`[0, 1]` and every dyadic increment at level `n ≥ 1` is bounded by `K * (2 ^ (-n)) ^ γ` for some
`γ > 0` and `K ≥ 0`, then `|x t - x s| ≤ (2 / (1 - 2 ^ (-γ))) * K * |t - s| ^ γ` for all
`s, t ∈ [0, 1]`. -/
theorem abs_sub_le_of_dyadic_increment_bound {x : ℝ → ℝ} {γ K : ℝ}
    (hγ : 0 < γ) (hx : ContinuousOn x (Set.Icc (0 : ℝ) 1)) (hK : 0 ≤ K)
    (hdyad : ∀ n : ℕ, 1 ≤ n → ∀ k < 2 ^ n,
      |x (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - x ((k : ℝ) / (2 : ℝ) ^ n)| ≤
        K * ((2 : ℝ) ^ (-(n : ℝ))) ^ γ)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |x t - x s| ≤ (2 / (1 - (2 : ℝ) ^ (-γ))) * K * |t - s| ^ γ := by
  have hmax : ∀ n : ℕ, 1 ≤ n → dyadicStepMax x n ≤ K * ((2 : ℝ) ^ (-(n : ℝ))) ^ γ :=
    fun n hn ↦ dyadicStepMax_le_iff.mpr (hdyad n hn)
  set r : ℝ := (2 : ℝ) ^ (-γ)
  have h1r : 0 < 1 - r := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hordered : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a < b →
      |x b - x a| ≤ (2 / (1 - r)) * K * |b - a| ^ γ := fun a b ha hb hab ↦ by
    obtain ⟨m, hmlt, hmle⟩ := exists_dyadic_scale (sub_pos.mpr hab) (by linarith [ha.1, hb.2])
    set Q : ℝ := ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ))) ^ γ
    have htail_a := dyadic_tail_bound hγ hx hmax ha m
    have htail_b := dyadic_tail_bound hγ hx hmax hb m
    have hbridge : |x (dyadicFloor b (m + 1)) - x (dyadicFloor a (m + 1))| ≤ 2 * (K * Q) := by
      set ka := dyadicIndex a (m + 1); set kb := dyadicIndex b (m + 1)
      have hka_le : ka ≤ kb := Nat.floor_mono (mul_le_mul_of_nonneg_left hab.le (by positivity))
      have hkb_le_pow : kb ≤ 2 ^ (m + 1) := dyadicIndex_le_pow hb (m + 1)
      have hba : (2 : ℝ) ^ (m + 1) * (b - a) ≤ 2 := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hmle
        exact (mul_le_mul_of_nonneg_left hmle (by positivity)).trans_eq
          (by rw [pow_succ', mul_assoc, mul_inv_cancel₀ (pow_ne_zero m two_ne_zero), mul_one])
      have hkb_lt : kb < ka + 3 := by
        have h1 : (kb : ℝ) ≤ (2 : ℝ) ^ (m + 1) * b := Nat.floor_le (mul_nonneg (by positivity) hb.1)
        have h2 : (2 : ℝ) ^ (m + 1) * a < (ka : ℝ) + 1 := Nat.lt_floor_add_one _
        exact_mod_cast (by linarith : (kb : ℝ) < (ka : ℝ) + 3)
      have hstep : dyadicStepMax x (m + 1) ≤ K * Q := hmax (m + 1) (Nat.succ_pos m)
      have hstep_nn : 0 ≤ K * Q := (dyadicStepMax_nonneg x (m + 1)).trans hstep
      have hinc : ∀ k < 2 ^ (m + 1),
          |x (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) - x ((k : ℝ) / (2 : ℝ) ^ (m + 1))| ≤ K * Q :=
        fun k hk ↦ (abs_sub_dyadic_le_dyadicStepMax x hk).trans hstep
      unfold dyadicFloor
      rcases (by omega : kb = ka ∨ kb = ka + 1 ∨ kb = ka + 2) with h | h | h
      · rw [show dyadicIndex b (m + 1) = ka from h, sub_self, abs_zero]; linarith
      · rw [show dyadicIndex b (m + 1) = ka + 1 from h]; linarith [hinc ka (by omega)]
      · rw [show dyadicIndex b (m + 1) = ka + 2 from h]
        have htri := abs_sub_le (x (((ka + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)))
          (x (((ka + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1))) (x ((ka : ℝ) / (2 : ℝ) ^ (m + 1)))
        linarith [hinc ka (by omega), hinc (ka + 1) (by omega)]
    have htri : |x b - x a| ≤ |x b - x (dyadicFloor b (m + 1))| +
        |x (dyadicFloor b (m + 1)) - x (dyadicFloor a (m + 1))| +
        |x a - x (dyadicFloor a (m + 1))| := by
      have h2 := abs_sub_le (x (dyadicFloor b (m + 1))) (x (dyadicFloor a (m + 1))) (x a)
      rw [abs_sub_comm (x (dyadicFloor a (m + 1))) (x a)] at h2
      linarith [abs_sub_le (x b) (x (dyadicFloor b (m + 1))) (x a)]
    have hcomb : K * r * Q / (1 - r) + 2 * (K * Q) + K * r * Q / (1 - r) =
        (2 / (1 - r)) * K * Q := by field_simp [h1r.ne']; ring
    have hQ_le : Q ≤ |b - a| ^ γ := by
      rw [abs_of_pos (sub_pos.mpr hab)]
      exact Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) hmlt.le hγ.le
    exact (by linarith : |x b - x a| ≤ (2 / (1 - r)) * K * Q).trans
      (mul_le_mul_of_nonneg_left hQ_le (by positivity))
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact hordered s t hs ht hst
  · simp [Real.zero_rpow hγ.ne']
  · rw [abs_sub_comm (x t) (x s), abs_sub_comm t s]; exact hordered t s ht hs hts

/-- Extended Hölder seminorm form of deterministic dyadic chaining on `[0, 1]`. -/
theorem eHolderNorm_le_of_dyadic_increment_bound {x : ℝ → ℝ} {γ K : ℝ}
    (hγ : 0 < γ) (hx : ContinuousOn x (Set.Icc (0 : ℝ) 1)) (hK : 0 ≤ K)
    (hdyad : ∀ n : ℕ, 1 ≤ n → ∀ k < 2 ^ n,
      |x (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - x ((k : ℝ) / (2 : ℝ) ^ n)| ≤
        K * ((2 : ℝ) ^ (-(n : ℝ))) ^ γ) :
    eHolderNorm ⟨γ, hγ.le⟩ (fun t : Set.Icc (0 : ℝ) 1 ↦ x t.val) ≤
      ENNReal.ofReal ((2 / (1 - (2 : ℝ) ^ (-γ))) * K) := by
  have h1r : 0 < 1 - (2 : ℝ) ^ (-γ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  set γnn : ℝ≥0 := ⟨γ, hγ.le⟩
  refine eHolderNorm_le_iff.mpr fun s t ↦ ?_
  rw [edist_dist, edist_dist, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) γnn.coe_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_sub_comm (x s.val) (x t.val), abs_sub_comm s.val t.val]
  exact abs_sub_le_of_dyadic_increment_bound hγ hx hK hdyad s.property t.property

/-- Unconditional `ℝ≥0∞`-valued dyadic chaining bound on `[0, 1]`: for any continuous function
`x` on `[0, 1]` and `γ > 0`, `eHolderNorm γ x` is controlled by the weighted supremum of
`dyadicStepMax x n` over `n ≥ 1`. -/
theorem eHolderNorm_le_iSup_dyadicStepMax {x : ℝ → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hx : ContinuousOn x (Set.Icc (0 : ℝ) 1)) :
    eHolderNorm ⟨γ, hγ.le⟩ (fun t : Set.Icc (0 : ℝ) 1 ↦ x t.val) ≤
      ENNReal.ofReal (2 / (1 - (2 : ℝ) ^ (-γ))) *
        ⨆ (n : ℕ) (_ : 1 ≤ n),
          ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * γ) * dyadicStepMax x n) := by
  set S : ℝ≥0∞ := ⨆ (n : ℕ) (_ : 1 ≤ n),
    ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * γ) * dyadicStepMax x n)
  have hC_pos : 0 < 2 / (1 - (2 : ℝ) ^ (-γ)) := div_pos two_pos
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)))
  by_cases hS : S = ∞
  · rw [hS, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']; exact le_top
  · have hdyad : ∀ n : ℕ, 1 ≤ n → ∀ k < 2 ^ n,
        |x (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - x ((k : ℝ) / (2 : ℝ) ^ n)| ≤
          S.toReal * ((2 : ℝ) ^ (-(n : ℝ))) ^ γ := fun n hn k hk ↦ by
      have hreal : (2 : ℝ) ^ ((n : ℝ) * γ) * dyadicStepMax x n ≤ S.toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hS).mp (le_iSup₂_of_le n hn le_rfl)
      rw [show ((2 : ℝ) ^ (-(n : ℝ))) ^ γ = ((2 : ℝ) ^ ((n : ℝ) * γ))⁻¹ by
        rw [← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two]; congr 1; ring,
        ← div_eq_mul_inv]
      refine (abs_sub_dyadic_le_dyadicStepMax x hk).trans ?_
      rw [le_div_iff₀ (Real.rpow_pos_of_pos two_pos _), mul_comm]; exact hreal
    have hb := eHolderNorm_le_of_dyadic_increment_bound hγ hx ENNReal.toReal_nonneg hdyad
    rwa [ENNReal.ofReal_mul hC_pos.le, ENNReal.ofReal_toReal hS] at hb

end DyadicChaining

/-! ### Hölder seminorm on `[0, 1]`, measurability, and all `L^p` moments of fBM -/

section HolderMoments

variable {Ω : Type*}

/-- The extended `γ`-Hölder seminorm of a process `X : ℝ≥0 → Ω → ℝ` restricted to `[0, 1]`. -/
noncomputable def fbmHolderNorm01 (γ : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  eHolderNorm γ (fun t : Set.Icc (0 : ℝ) 1 ↦ X t.val.toNNReal ω)

/-- Definitional expansion of `fbmHolderNorm01`. -/
theorem fbmHolderNorm01_def (γ : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    fbmHolderNorm01 γ X ω =
      eHolderNorm γ (fun t : Set.Icc (0 : ℝ) 1 ↦ X t.val.toNNReal ω) := by rfl

/-- Characterization of the finite sublevel set `fbmHolderNorm01 γ X ω ≤ ENNReal.ofReal M` for
nonnegative `M : ℝ`. -/
theorem fbmHolderNorm01_le_ofReal_iff {γ : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {M : ℝ} (hM : 0 ≤ M) :
    fbmHolderNorm01 γ X ω ≤ ENNReal.ofReal M ↔
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |X t.toNNReal ω - X s.toNNReal ω| ≤ M * |t - s| ^ (γ : ℝ) := by
  rw [fbmHolderNorm01_def, eHolderNorm_le_iff]
  constructor
  · intro h s hs t ht
    have hst := h ⟨t, ht⟩ ⟨s, hs⟩
    rw [edist_dist, edist_dist, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) γ.coe_nonneg, ← ENNReal.ofReal_mul hM] at hst
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (Real.rpow_nonneg (abs_nonneg _) _))).mp hst
  · intro h s t
    rw [edist_dist, edist_dist, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) γ.coe_nonneg, ← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal (h t.val t.property s.val s.property)

private lemma dyadic_nnreal_dist (n k : ℕ) :
    dist ((k : ℝ) / (2 : ℝ) ^ n).toNNReal (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n).toNNReal =
      (2 : ℝ) ^ (-(n : ℝ)) := by
  rw [NNReal.dist_eq, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.rpow_neg zero_le_two, Real.rpow_natCast,
    show ((k : ℝ) / (2 : ℝ) ^ n) - (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) = -((2 : ℝ) ^ n)⁻¹ by
      push_cast; field_simp; ring,
    abs_neg, abs_of_pos (by positivity)]

private lemma eHolderNorm_eq_iSup_dyadic {x : ℝ → ℝ} (hx : ContinuousOn x (Icc (0 : ℝ) 1))
    (γ : ℝ≥0) :
    eHolderNorm γ (fun t : Icc (0 : ℝ) 1 ↦ x t.val) =
      ⨆ (n : ℕ) (k₁ : Fin (2 ^ n + 1)) (k₂ : Fin (2 ^ n + 1)) (_ : k₁ ≠ k₂),
        ENNReal.ofReal (|x ((k₁.val : ℝ) / (2 : ℝ) ^ n) - x ((k₂.val : ℝ) / (2 : ℝ) ^ n)| /
          |(k₁.val : ℝ) / (2 : ℝ) ^ n - (k₂.val : ℝ) / (2 : ℝ) ^ n| ^ (γ : ℝ)) := by
  set D : ℝ≥0∞ := ⨆ (n : ℕ) (k₁ : Fin (2 ^ n + 1)) (k₂ : Fin (2 ^ n + 1)) (_ : k₁ ≠ k₂),
    ENNReal.ofReal (|x ((k₁.val : ℝ) / (2 : ℝ) ^ n) - x ((k₂.val : ℝ) / (2 : ℝ) ^ n)| /
      |(k₁.val : ℝ) / (2 : ℝ) ^ n - (k₂.val : ℝ) / (2 : ℝ) ^ n| ^ (γ : ℝ))
  refine le_antisymm (eHolderNorm_le_iff.mpr fun s t ↦ ?_)
    (iSup_le fun n ↦ iSup_le fun k₁ ↦ iSup_le fun k₂ ↦ iSup_le fun hne ↦ ?_)
  · rcases eq_or_ne s t with rfl | hst; · simp
    by_cases hD : D = ∞
    · rw [hD, ENNReal.top_mul (ENNReal.rpow_pos (edist_pos.mpr hst) (edist_ne_top s t)).ne']
      exact le_top
    · rw [edist_dist, edist_dist, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) γ.coe_nonneg,
        ← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdist_pos : 0 < |s.val - t.val| :=
          abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hst (Subtype.ext h))
      have hts := tendsto_dyadicFloor s.property; have htt := tendsto_dyadicFloor t.property
      have hlhs : Tendsto (fun n ↦ |x (dyadicFloor s.val n) - x (dyadicFloor t.val n)|) atTop
          (𝓝 |x s.val - x t.val|) :=
        (((hx s.val s.property).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hts
          (.of_forall (dyadicFloor_mem_Icc s.property)))).sub
        ((hx t.val t.property).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htt
          (.of_forall (dyadicFloor_mem_Icc t.property))))).abs
      have hrhs : Tendsto (fun n ↦ D.toReal * |dyadicFloor s.val n - dyadicFloor t.val n| ^ (γ : ℝ))
          atTop (𝓝 (D.toReal * |s.val - t.val| ^ (γ : ℝ))) :=
        tendsto_const_nhds.mul ((hts.sub htt).abs.rpow_const (Or.inl hdist_pos.ne'))
      refine le_of_tendsto_of_tendsto' hlhs hrhs fun n ↦ ?_
      by_cases hEq : dyadicIndex s.val n = dyadicIndex t.val n
      · rw [show dyadicFloor s.val n = dyadicFloor t.val n by unfold dyadicFloor; rw [hEq],
          sub_self, abs_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      · let k₁ : Fin (2 ^ n + 1) :=
          ⟨dyadicIndex s.val n, Nat.lt_succ_of_le (dyadicIndex_le_pow s.property n)⟩
        let k₂ : Fin (2 ^ n + 1) :=
          ⟨dyadicIndex t.val n, Nat.lt_succ_of_le (dyadicIndex_le_pow t.property n)⟩
        have hden : 0 < |dyadicFloor s.val n - dyadicFloor t.val n| ^ (γ : ℝ) :=
          Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hEq <| by
            unfold dyadicFloor at h
            exact_mod_cast (div_left_inj₀ (pow_ne_zero n two_ne_zero)).mp h)) _
        exact (div_le_iff₀ hden).mp <| (ENNReal.ofReal_le_iff_le_toReal hD).mp <|
          le_iSup_of_le n (le_iSup_of_le k₁ (le_iSup_of_le k₂
            (le_iSup_of_le (fun h ↦ hEq (congrArg Fin.val h)) le_rfl)))
  · let mk : Fin (2 ^ n + 1) → Icc (0 : ℝ) 1 := fun k ↦ ⟨(k.val : ℝ) / (2 : ℝ) ^ n,
      ⟨by positivity, (div_le_one (by positivity)).mpr
          (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩⟩
    have hs_ne : mk k₁ ≠ mk k₂ := fun h ↦ hne (Fin.ext <| by
      exact_mod_cast (div_left_inj₀ (pow_ne_zero n two_ne_zero)).mp (congrArg Subtype.val h))
    rw [eHolderNorm_eq_iSup_dist]
    exact le_iSup_of_le (mk k₁) (le_iSup_of_le (mk k₂) (le_iSup_of_le hs_ne
      (by simp only [mk, Subtype.dist_eq, Real.dist_eq, le_rfl])))

variable {mΩ : MeasurableSpace Ω} {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- The `[0, 1]` Hölder seminorm of a fractional Brownian motion is `P`-a.e. measurable for every
Hölder exponent `γ : ℝ≥0`. -/
theorem IsFractionalBrownianMotion.aemeasurable_fbmHolderNorm01
    (hX : IsFractionalBrownianMotion H X P) (γ : ℝ≥0) :
    AEMeasurable (fbmHolderNorm01 γ X) P := by
  have hG : AEMeasurable (fun ω ↦
      ⨆ (n : ℕ) (k₁ : Fin (2 ^ n + 1)) (k₂ : Fin (2 ^ n + 1)) (_ : k₁ ≠ k₂),
        ENNReal.ofReal
          (|X ((k₁.val : ℝ) / (2 : ℝ) ^ n).toNNReal ω - X ((k₂.val : ℝ) / (2 : ℝ) ^ n).toNNReal ω| /
            |(k₁.val : ℝ) / (2 : ℝ) ^ n - (k₂.val : ℝ) / (2 : ℝ) ^ n| ^ (γ : ℝ))) P :=
    AEMeasurable.iSup fun _ ↦ AEMeasurable.iSup fun _ ↦ AEMeasurable.iSup fun _ ↦
      AEMeasurable.iSup fun _ ↦ ((continuous_abs.measurable.comp_aemeasurable
        ((hX.aemeasurable _).sub (hX.aemeasurable _))).div_const _).ennreal_ofReal
  refine hG.congr ?_
  filter_upwards [hX.ae_continuous] with ω hω
  exact (eHolderNorm_eq_iSup_dyadic (hω.comp continuous_real_toNNReal).continuousOn γ).symm

private lemma fbm_lintegral_abs_sub_rpow (hX : IsFractionalBrownianMotion H X P) (hH : H ≠ 0)
    {q : ℝ} (hq : 0 < q) (s t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (|X t ω - X s ω| ^ q) ∂P =
      ENNReal.ofReal (stdGaussianAbsMoment q * dist s t ^ (q * H)) := by
  have hlaw := hX.hasLaw_sub hH s t
  set v : ℝ≥0 := (|(t : ℝ) - (s : ℝ)| ^ (2 * H)).toNNReal
  have hv_coe : (v : ℝ) = dist s t ^ (2 * H) := by
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _), NNReal.dist_eq, abs_sub_comm]
  have hint_real : ∫ ω, |X t ω - X s ω| ^ q ∂P = stdGaussianAbsMoment q * dist s t ^ (q * H) := by
    have hcomp : ∫ ω, |X t ω - X s ω| ^ q ∂P = ∫ z, |z| ^ q ∂gaussianReal 0 v :=
      hlaw.integral_comp (f := fun z : ℝ ↦ |z| ^ q) (by fun_prop)
    rw [hcomp]
    by_cases hv : v = 0
    · have hd0 : dist s t = 0 := (Real.rpow_eq_zero dist_nonneg (mul_ne_zero two_ne_zero hH)).mp
        (by rw [← hv_coe, hv, NNReal.coe_zero])
      rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow hq.ne',
        hd0, Real.zero_rpow (mul_ne_zero hq.ne' hH), mul_zero]
    · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
        rw [gaussianReal_map_const_mul]; congr 1
        · ring
        · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
      rw [hmap, integral_map (by fun_prop) (by fun_prop),
        show (fun x : ℝ ↦ |√(v : ℝ) * x| ^ q) = fun x : ℝ ↦ dist s t ^ (q * H) * |x| ^ q from
          funext fun x ↦ by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _)
              (abs_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg v), hv_coe,
              ← Real.rpow_mul dist_nonneg, show 2 * H * (1 / 2 * q) = q * H by ring],
        integral_const_mul, ← stdGaussianAbsMoment_def, mul_comm]
  have hg := hlaw.map_eq ▸ integrable_abs_rpow_gaussianReal v hq.le
  have hint_X : Integrable (fun ω ↦ |X t ω - X s ω| ^ q) P :=
    (integrable_map_measure hg.aestronglyMeasurable hlaw.aemeasurable).mp hg
  rw [← ofReal_integral_eq_lintegral_ofReal hint_X
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q), hint_real]

/-- All positive `p`-th `lintegral` moments of `fbmHolderNorm01 γ X` are finite for every
`0 < γ < H`. -/
theorem IsFractionalBrownianMotion.lintegral_fbmHolderNorm01_rpow_lt_top
    (hX : IsFractionalBrownianMotion H X P) {γ : ℝ≥0}
    (hγ0 : 0 < (γ : ℝ)) (hγH : (γ : ℝ) < H) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, (fbmHolderNorm01 γ X ω) ^ p ∂P < ∞ := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hH0 : 0 < H := hγ0.trans hγH
  set q : ℝ := max p (max 1 (2 / (H - (γ : ℝ))))
  have hpq : p ≤ q := le_max_left _ _
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_right _ _))
  have hqgap : 1 < q * (H - (γ : ℝ)) := by
    have h2 : 2 / (H - (γ : ℝ)) ≤ q := (le_max_right _ _).trans (le_max_right _ _)
    linarith [(div_le_iff₀ (sub_pos.mpr hγH)).mp h2]
  let inc : ℕ → ℕ → Ω → ℝ := fun n k ω ↦
    |X (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n).toNNReal ω - X ((k : ℝ) / (2 : ℝ) ^ n).toNNReal ω|
  let S : Ω → ℝ≥0∞ := fun ω ↦ ⨆ (n : ℕ) (_ : 1 ≤ n),
    ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * (γ : ℝ)) * dyadicStepMax (fun t ↦ X t.toNNReal ω) n)
  let T : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ if 1 ≤ n then
    ∑ k ∈ Finset.range (2 ^ n), ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * q * (γ : ℝ)) * inc n k ω ^ q)
    else 0
  have hTk_aem : ∀ (n k : ℕ), AEMeasurable
      (fun ω ↦ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * q * (γ : ℝ)) * inc n k ω ^ q)) P := fun _ _ ↦
    (((continuous_abs.measurable.comp_aemeasurable
      ((hX.aemeasurable _).sub (hX.aemeasurable _))).pow_const q).const_mul _).ennreal_ofReal
  have hT_aem : ∀ n, AEMeasurable (T n) P := fun n ↦ by
    dsimp only [T]; split_ifs
    · exact Finset.aemeasurable_fun_sum _ fun k _ ↦ hTk_aem n k
    · exact aemeasurable_const
  have hSq_le : ∀ ω, S ω ^ q ≤ ∑' n : ℕ, T n ω := fun ω ↦ by
    have hS_le : S ω ≤ (∑' m : ℕ, T m ω) ^ q⁻¹ := iSup₂_le fun n hn ↦ by
      rw [ENNReal.le_rpow_inv_iff hq0]
      have hd_nn := dyadicStepMax_nonneg (fun t ↦ X t.toNNReal ω) n
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) hd_nn) hq0.le,
        Real.mul_rpow (by positivity) hd_nn, ← Real.rpow_mul zero_le_two,
        show (n : ℝ) * (γ : ℝ) * q = (n : ℝ) * q * (γ : ℝ) by ring]
      obtain ⟨k₀, hk₀, hEq⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (2 ^ n))
        (Finset.nonempty_range_iff.mpr (by positivity)) (fun k ↦ inc n k ω)
      have hmax_le : dyadicStepMax (fun t ↦ X t.toNNReal ω) n ^ q ≤
          ∑ k ∈ Finset.range (2 ^ n), inc n k ω ^ q := by
        rw [dyadicStepMax_def, hEq]
        exact Finset.single_le_sum (f := fun k ↦ inc n k ω ^ q)
          (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q) hk₀
      refine le_trans ?_ (le_tsum (fun m ↦ T m ω) n)
      dsimp only [T]
      rw [ite_eq_left hn, ← ENNReal.ofReal_sum_of_nonneg
        (fun _ _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) q)),
        ← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmax_le (by positivity))
    exact (ENNReal.rpow_le_rpow hS_le hq0.le).trans_eq
      (by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one])
  set r : ℝ := (2 : ℝ) ^ (1 - q * (H - (γ : ℝ)))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hlint_T : ∀ n : ℕ, ∫⁻ ω, T n ω ∂P ≤
      ENNReal.ofReal (stdGaussianAbsMoment q) * ENNReal.ofReal (r ^ n) := fun n ↦ by
    dsimp only [T]; split_ifs with hn
    · rw [lintegral_finsetSum' _ fun k _ ↦ hTk_aem n k]
      have hterm_eq : ∀ k ∈ Finset.range (2 ^ n),
          ∫⁻ ω, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * q * (γ : ℝ)) * inc n k ω ^ q) ∂P =
            ENNReal.ofReal (stdGaussianAbsMoment q *
              (2 : ℝ) ^ (-(n : ℝ) * q * (H - (γ : ℝ)))) := fun k _ ↦ by
        simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * q * (γ : ℝ)))]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          fbm_lintegral_abs_sub_rpow hX hH0.ne' hq0, dyadic_nnreal_dist,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← Real.rpow_mul zero_le_two, ← mul_assoc,
          mul_comm ((2 : ℝ) ^ ((n : ℝ) * q * (γ : ℝ))), mul_assoc, ← Real.rpow_add two_pos]
        congr 2; ring
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (stdGaussianAbsMoment_nonneg q)]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      have hrn : r ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) * q * (H - (γ : ℝ))) := by
        dsimp only [r]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _) n, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add two_pos]; congr 1; ring
      rw [hrn, Nat.cast_pow, Nat.cast_ofNat]; ring
    · simp
  have hS_fin : ∫⁻ ω, S ω ^ q ∂P < ∞ :=
    calc ∫⁻ ω, S ω ^ q ∂P ≤ ∫⁻ ω, ∑' n : ℕ, T n ω ∂P := lintegral_mono hSq_le
      _ = ∑' n : ℕ, ∫⁻ ω, T n ω ∂P := lintegral_tsum hT_aem
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (stdGaussianAbsMoment q) * ENNReal.ofReal (r ^ n) :=
        tsum_le_tsum hlint_T
      _ = ENNReal.ofReal (stdGaussianAbsMoment q) * ∑' n : ℕ, ENNReal.ofReal (r ^ n) :=
        ENNReal.tsum_mul_left
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top <| by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg hr_pos.le n)
          (summable_geometric_of_lt_one hr_pos.le hr_lt)]
        exact ENNReal.ofReal_lt_top
  set C₀ : ℝ := 2 / (1 - (2 : ℝ) ^ (-(γ : ℝ)))
  have hq_fin : ∫⁻ ω, (fbmHolderNorm01 γ X ω) ^ q ∂P < ∞ := by
    have hae : ∀ᵐ ω ∂P, (fbmHolderNorm01 γ X ω) ^ q ≤ ENNReal.ofReal C₀ ^ q * S ω ^ q := by
      filter_upwards [hX.ae_continuous] with ω hω
      exact (ENNReal.rpow_le_rpow (eHolderNorm_le_iSup_dyadicStepMax (γ := (γ : ℝ)) hγ0
        (hω.comp continuous_real_toNNReal).continuousOn) hq0.le).trans_eq
        (ENNReal.mul_rpow_of_nonneg _ _ hq0.le)
    calc ∫⁻ ω, (fbmHolderNorm01 γ X ω) ^ q ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal C₀ ^ q * S ω ^ q ∂P := lintegral_mono_ae hae
      _ = ENNReal.ofReal C₀ ^ q * ∫⁻ ω, S ω ^ q ∂P :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
      _ < ∞ := ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top) hS_fin
  have hp_le : ∀ ω, (fbmHolderNorm01 γ X ω) ^ p ≤ 1 + (fbmHolderNorm01 γ X ω) ^ q := fun ω ↦ by
    rcases le_total (fbmHolderNorm01 γ X ω) 1 with hle | hge
    · exact (ENNReal.rpow_le_one hle hp.le).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le hge hpq).trans le_add_self
  calc ∫⁻ ω, (fbmHolderNorm01 γ X ω) ^ p ∂P
      ≤ ∫⁻ ω, (1 + (fbmHolderNorm01 γ X ω) ^ q) ∂P := lintegral_mono hp_le
    _ = 1 + ∫⁻ ω, (fbmHolderNorm01 γ X ω) ^ q ∂P := by
        rw [lintegral_add_left measurable_const]; simp
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hq_fin⟩

/-- For every `0 < γ < H`, the `[0, 1]` Hölder seminorm of a fractional Brownian motion is
`P`-almost surely finite. -/
theorem IsFractionalBrownianMotion.ae_fbmHolderNorm01_lt_top
    (hX : IsFractionalBrownianMotion H X P) {γ : ℝ≥0}
    (hγ0 : 0 < (γ : ℝ)) (hγH : (γ : ℝ) < H) :
    ∀ᵐ ω ∂P, fbmHolderNorm01 γ X ω < ∞ := by
  have h1 : ∫⁻ ω, fbmHolderNorm01 γ X ω ∂P < ∞ := by
    simpa only [ENNReal.rpow_one] using hX.lintegral_fbmHolderNorm01_rpow_lt_top hγ0 hγH zero_lt_one
  exact ae_lt_top' (hX.aemeasurable_fbmHolderNorm01 γ) h1.ne

/-- Almost-sure `γ`-Hölder continuity on `[0, 1]` of every fractional Brownian motion for
`0 < γ < H`. -/
theorem IsFractionalBrownianMotion.ae_holderOn_Icc
    (hX : IsFractionalBrownianMotion H X P) {γ : ℝ≥0}
    (hγ0 : 0 < (γ : ℝ)) (hγH : (γ : ℝ) < H) :
    ∀ᵐ ω ∂P, ∃ C : ℝ≥0, HolderOnWith C γ (fun t : ℝ ↦ X t.toNNReal ω) (Set.Icc (0 : ℝ) 1) := by
  filter_upwards [hX.ae_fbmHolderNorm01_lt_top hγ0 hγH] with ω hω
  obtain ⟨C, hC⟩ := eHolderNorm_lt_top.mp hω
  exact ⟨C, (HolderWith.restrict_iff (f := fun t : ℝ ↦ X t.toNNReal ω)).mp hC⟩

/-- All positive real moments of the `[0, 1]` Hölder seminorm of a fractional Brownian motion are
integrable for `0 < γ < H`. -/
theorem IsFractionalBrownianMotion.integrable_holderNorm01_rpow
    (hX : IsFractionalBrownianMotion H X P) {γ : ℝ≥0}
    (hγ0 : 0 < (γ : ℝ)) (hγH : (γ : ℝ) < H) {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω ↦ (fbmHolderNorm01 γ X ω).toReal ^ p) P := by
  refine ⟨((hX.aemeasurable_fbmHolderNorm01 γ).ennreal_toReal.pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine (lintegral_mono fun ω ↦ ?_).trans_lt (hX.lintegral_fbmHolderNorm01_rpow_lt_top hγ0 hγH hp)
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg p),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le]
  exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp.le

/-- The `[0, 1]` Hölder seminorm of a fractional Brownian motion belongs to `L^p(P)` for every
finite `p : ℝ≥0∞` (`p ≠ ∞`) and `0 < γ < H`. -/
theorem IsFractionalBrownianMotion.memLp_holderNorm01
    (hX : IsFractionalBrownianMotion H X P) {γ : ℝ≥0}
    (hγ0 : 0 < (γ : ℝ)) (hγH : (γ : ℝ) < H) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (fbmHolderNorm01 γ X ω).toReal) p P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmeas : AEStronglyMeasurable (fun ω ↦ (fbmHolderNorm01 γ X ω).toReal) P :=
    (hX.aemeasurable_fbmHolderNorm01 γ).ennreal_toReal.aestronglyMeasurable
  by_cases hp0 : p = 0
  · subst hp0; exact memLp_zero_iff.mpr ⟨hmeas, measure_lt_top P _⟩
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp0 hp hmeas]
    refine (lintegral_mono fun ω ↦ ?_).trans_lt
      (hX.lintegral_fbmHolderNorm01_rpow_lt_top hγ0 hγH hp_pos)
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp_pos.le

end HolderMoments

/-! ### Kuelbs–Li–Shao Hölder small-ball inequality via Royen's GCI -/

section SmallBall

private lemma one_sub_two_mul_gaussianQ_le_measureReal_Icc {r : ℝ} (hr : 0 ≤ r) :
    1 - 2 * gaussianQ r ≤ (gaussianReal 0 1).real (Icc (-r) r) := by
  have h1 : (gaussianReal 0 1).real (Ioc (-r) r) = 1 - 2 * gaussianQ r := by
    rw [Measure.measureReal_Ioc_eq_cdf_sub (gaussianReal 0 1) (by linarith),
      ← gaussianQ_eq_cdf_neg r]
    linarith [gaussianQ_eq_one_sub_cdf r]
  exact h1 ▸ measureReal_mono Ioc_subset_Icc_self (measure_ne_top _ _)

private lemma gaussianReal_Icc_small_lower {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) * r ≤
      (gaussianReal 0 1).real (Icc (-r) r) := by
  refine le_trans ?_ (one_sub_two_mul_gaussianQ_le_measureReal_Icc hr0.le)
  rw [gaussianQ_eq_half_sub_intervalIntegral r]
  have hint : r * Real.exp (-2) ≤ ∫ u in (0 : ℝ)..r, Real.exp (-u ^ 2 / 2) := by
    calc r * Real.exp (-2) = ∫ _ in (0 : ℝ)..r, Real.exp (-2) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ ∫ u in (0 : ℝ)..r, Real.exp (-u ^ 2 / 2) :=
          intervalIntegral.integral_mono_on hr0.le intervalIntegrable_const
            ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)).intervalIntegrable 0 r)
            fun u hu ↦ Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2, hr2])
  have hsp : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  nlinarith

private lemma neg_log_gaussianReal_Icc_large_upper {r : ℝ} (hr : 2 ≤ r) :
    -Real.log ((gaussianReal 0 1).real (Icc (-r) r)) ≤ 2 * Real.exp (-r ^ 2 / 2) := by
  set u : ℝ := Real.exp (-r ^ 2 / 2)
  have hu1 : u ≤ 1 / 2 := by
    have hexp : 3 ≤ Real.exp (r ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (r ^ 2 / 2), (by nlinarith : (2 : ℝ) ≤ r ^ 2 / 2)]
    dsimp only [u]
    rw [show -r ^ 2 / 2 = -(r ^ 2 / 2) by ring, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have h1u : 0 < 1 - u := by linarith
  have hlow : 1 - u ≤ (gaussianReal 0 1).real (Icc (-r) r) :=
    le_trans (by linarith [gaussianQ_le_half_mul_exp_neg_sq_div_two (by linarith : 0 ≤ r)])
      (one_sub_two_mul_gaussianQ_le_measureReal_Icc (by linarith))
  have hlog_u : -Real.log (1 - u) ≤ 2 * u := by
    rw [← Real.log_inv]
    refine (Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)).trans ?_
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1u]; nlinarith [Real.exp_pos (-r ^ 2 / 2)]
  linarith [Real.log_le_log h1u hlow]

private lemma sum_half_pow_le_two (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
  have heq : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j = 2 - (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq K]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]

private lemma sum_nat_mul_half_pow_le_two (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), (j : ℝ) * (1 / 2 : ℝ) ^ j ≤ 2 := by
  have heq : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (j : ℝ) * (1 / 2 : ℝ) ^ j =
      2 - ((n : ℝ) + 2) * (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
  rw [heq K]; linarith [(by positivity : 0 ≤ ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K)]

private lemma sum_comp_le_range {s : Finset ℕ} {φ : ℕ → ℕ} {f : ℕ → ℝ} {M : ℕ}
    (hmap : ∀ n ∈ s, φ n < M) (hinj : Set.InjOn φ s) (hf : ∀ j, 0 ≤ f j) :
    ∑ n ∈ s, f (φ n) ≤ ∑ j ∈ Finset.range M, f j := by
  classical
  rw [← Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj ↦ by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (hmap n hn))
    (fun j _ _ ↦ hf j)

private lemma fbm_dyadic_increment_measure {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : ℝ}
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFractionalBrownianMotion H X P) (hH : H ≠ 0)
    (n k : ℕ) (r₀ : ℝ) :
    P {ω | |X (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n).toNNReal ω -
        X ((k : ℝ) / (2 : ℝ) ^ n).toNNReal ω| ≤ r₀} =
      (gaussianReal 0 1)
        (Icc (-(r₀ * (2 : ℝ) ^ ((n : ℝ) * H))) (r₀ * (2 : ℝ) ^ ((n : ℝ) * H))) := by
  set s := ((k : ℝ) / (2 : ℝ) ^ n).toNNReal
  set u := (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n).toNNReal
  have hlaw := hX.hasLaw_sub hH s u
  have hdiff : |(u : ℝ) - (s : ℝ)| = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [abs_sub_comm, ← NNReal.dist_eq]; exact dyadic_nnreal_dist n k
  set σ : ℝ := (2 : ℝ) ^ (-(n : ℝ) * H)
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos two_pos _
  have hv : (|(u : ℝ) - (s : ℝ)| ^ (2 * H)).toNNReal = (σ ^ 2).toNNReal := by
    congr 1; rw [hdiff, ← Real.rpow_mul zero_le_two]
    dsimp only [σ]; rw [← Real.rpow_two, ← Real.rpow_mul zero_le_two]; congr 1; ring
  have hmap : gaussianReal 0 ((|(u : ℝ) - (s : ℝ)| ^ (2 * H)).toNNReal) =
      (gaussianReal 0 1).map (fun z : ℝ ↦ σ * z) := by
    rw [hv, gaussianReal_map_const_mul]; congr 1
    · ring
    · ext; simp [Real.coe_toNNReal _ (sq_nonneg σ)]
  have hset : {ω | |X u ω - X s ω| ≤ r₀} = (X u - X s) ⁻¹' Icc (-r₀) r₀ := by
    ext ω; simp [abs_le]
  rw [hset, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Icc,
    hlaw.map_eq, hmap, Measure.map_apply (by fun_prop) measurableSet_Icc]
  congr 1; ext z
  simp only [Set.mem_preimage, Set.mem_Icc, ← abs_le, abs_mul, abs_of_pos hσ_pos]
  rw [← le_div_iff₀' hσ_pos, div_eq_mul_inv,
    show σ⁻¹ = (2 : ℝ) ^ ((n : ℝ) * H) by
      dsimp only [σ]; rw [← Real.rpow_neg zero_le_two]; congr 1; ring]

private lemma fbm_dyadic_finite_royen {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : ℝ}
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsFractionalBrownianMotion H X P) (hH : H ≠ 0)
    (a : ℕ → ℝ) (N : ℕ) :
    (∏ n ∈ Finset.Icc 1 N,
        ((gaussianReal 0 1) (Icc (-(a n * (2 : ℝ) ^ ((n : ℝ) * H)))
          (a n * (2 : ℝ) ^ ((n : ℝ) * H)))) ^ (2 ^ n)) ≤
      P (⋂ n ∈ Finset.Icc 1 N, ⋂ k ∈ Finset.range (2 ^ n),
        {ω | |X (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n).toNNReal ω -
          X ((k : ℝ) / (2 : ℝ) ^ n).toNNReal ω| ≤ a n}) := by
  classical
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  set M : ℕ := 2 ^ N + 1
  let t : Fin M → ℝ≥0 := fun j ↦ ((j.val : ℝ) / (2 : ℝ) ^ N).toNNReal
  let I : Finset ℝ≥0 := Finset.univ.image t
  let Llin : (I → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin M) :=
    { toFun := fun y ↦ WithLp.toLp 2 fun j : Fin M ↦
        y ⟨t j, Finset.mem_image_of_mem t (Finset.mem_univ j)⟩
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
  let L : (I → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin M) := ⟨Llin, Llin.continuous_of_finiteDimensional⟩
  let V : Ω → EuclideanSpace ℝ (Fin M) := L ∘ fun ω ↦ I.restrict (X · ω)
  have hV_gauss : HasGaussianLaw V P := (hX.isGaussianProcess.hasGaussianLaw I).map L
  have hV_mean : ∫ ω, V ω ∂P = 0 := by
    ext j
    have hproj := ContinuousLinearMap.integral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) j) hV_gauss.integrable
    rw [show (fun ω ↦ EuclideanSpace.proj (𝕜 := ℝ) j (V ω)) = X (t j) from
      funext fun ω ↦ by simp [V, L, Llin, Finset.restrict_def], hX.integral_eval (t j)] at hproj
    simpa using hproj.symm
  let idx : ℕ → Fin M := fun i ↦ if h : i < M then ⟨i, h⟩ else ⟨0, Nat.succ_pos _⟩
  let S : Finset ((n : ℕ) × ℕ) := (Finset.Icc 1 N).sigma fun n ↦ Finset.range (2 ^ n)
  let K : ((n : ℕ) × ℕ) → Set (EuclideanSpace ℝ (Fin M)) := fun p ↦
    {v | |v (idx ((p.2 + 1) * 2 ^ (N - p.1))) - v (idx (p.2 * 2 ^ (N - p.1)))| ≤ a p.1}
  have hK_meas : ∀ p ∈ S, MeasurableSet (K p) := fun _ _ ↦
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hK_conv : ∀ p ∈ S, Convex ℝ (K p) := fun p _ u hu v hv c d hc hd hcd ↦ by
    set i₁ := idx ((p.2 + 1) * 2 ^ (N - p.1)); set i₂ := idx (p.2 * 2 ^ (N - p.1))
    change |(c * u i₁ + d * v i₁) - (c * u i₂ + d * v i₂)| ≤ a p.1
    rw [show (c * u i₁ + d * v i₁) - (c * u i₂ + d * v i₂) =
      c * (u i₁ - u i₂) + d * (v i₁ - v i₂) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu hc) (mul_le_mul_of_nonneg_left hv hd)).trans_eq
      (by linear_combination hcd * a p.1)
  have hK_sym : ∀ p ∈ S, ∀ v ∈ K p, -v ∈ K p := fun p _ v hv ↦ by
    set i₁ := idx ((p.2 + 1) * 2 ^ (N - p.1)); set i₂ := idx (p.2 * 2 ^ (N - p.1))
    change |-v i₁ - -v i₂| ≤ a p.1
    rw [show -v i₁ - -v i₂ = -(v i₁ - v i₂) by ring, abs_neg]; exact hv
  have hpre : ∀ p ∈ S, V ⁻¹' K p =
      {ω | |X (((p.2 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ p.1).toNNReal ω -
        X ((p.2 : ℝ) / (2 : ℝ) ^ p.1).toNNReal ω| ≤ a p.1} := by
    intro ⟨n, k⟩ hp
    simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
    have hpow : 2 ^ n * 2 ^ (N - n) = 2 ^ N := by rw [← pow_add, Nat.add_sub_of_le hp.1.2]
    have hpow_eq : (2 : ℝ) ^ N = (2 : ℝ) ^ n * (2 : ℝ) ^ (N - n) := by exact_mod_cast hpow.symm
    have hlt2 : (k + 1) * 2 ^ (N - n) < M := by
      have : (k + 1) * 2 ^ (N - n) ≤ 2 ^ n * 2 ^ (N - n) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hp.2)
      omega
    have hlt1 : k * 2 ^ (N - n) < M := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ k)) hlt2
    have hdiv : ∀ j : ℕ, j * 2 ^ (N - n) < M →
        t (idx (j * 2 ^ (N - n))) = ((j : ℝ) / (2 : ℝ) ^ n).toNNReal := fun j hj ↦ by
      dsimp only [t, idx]; rw [dite_eq_left hj]; congr 1
      rw [hpow_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        mul_div_mul_right _ _ (by positivity)]
    ext ω; simp [K, V, L, Llin, Finset.restrict_def, hdiv k hlt1, hdiv (k + 1) hlt2]
  have hroyen := hV_gauss.measure_finset_prod_le_iInter_of_convex_symmetric hV_mean S
    hK_meas hK_conv hK_sym
  have hpre_iInter : V ⁻¹' (⋂ p ∈ S, K p) =
      ⋂ n ∈ Finset.Icc 1 N, ⋂ k ∈ Finset.range (2 ^ n),
        {ω | |X (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n).toNNReal ω -
          X ((k : ℝ) / (2 : ℝ) ^ n).toNNReal ω| ≤ a n} := by
    rw [Set.preimage_iInter₂]; ext ω
    simp only [mem_iInter, S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
    exact ⟨fun h n hn k hk ↦ (hpre ⟨n, k⟩ (by simp [S, hn, hk])) ▸ h ⟨n, k⟩ ⟨hn, hk⟩,
      fun h ⟨n, k⟩ ⟨hn, hk⟩ ↦ (hpre ⟨n, k⟩ (by simp [S, hn, hk])).symm ▸ h n hn k hk⟩
  rw [hpre_iInter] at hroyen
  refine le_trans (le_of_eq ?_) hroyen
  rw [Finset.prod_sigma]
  refine Finset.prod_congr rfl fun n hn ↦ ?_
  have heq : ∀ k ∈ Finset.range (2 ^ n), P (V ⁻¹' K ⟨n, k⟩) =
      (gaussianReal 0 1)
        (Icc (-(a n * (2 : ℝ) ^ ((n : ℝ) * H))) (a n * (2 : ℝ) ^ ((n : ℝ) * H))) := fun k hk ↦ by
    rw [hpre ⟨n, k⟩ (by simp [S, hn, hk])]; exact fbm_dyadic_increment_measure hX hH n k (a n)
  rw [Finset.prod_congr rfl heq, Finset.prod_const, Finset.card_range]

private lemma smallBall_sum_bound {H δ : ℝ} (hδ0 : 0 < δ) (hδH : δ < H) :
    ∃ C > 0, ∀ x : ℝ, 0 < x → x ≤ 1 → ∀ N : ℕ,
      let r : ℕ → ℝ := fun n ↦ ((1 - (2 : ℝ) ^ (-(H - δ))) / 2) * (2 : ℝ) ^ ((n : ℝ) * δ) * x ^ δ
      ∑ n ∈ Finset.Icc 1 N,
        (2 : ℝ) ^ n * (-Real.log ((gaussianReal 0 1).real (Icc (-(r n)) (r n)))) ≤ C / x := by
  set c₀ : ℝ := (1 - (2 : ℝ) ^ (-(H - δ))) / 2
  have hc₀ : 0 < c₀ := div_pos
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))) two_pos
  set κ : ℝ := 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)
  set M₀ : ℝ := max 1 ((2 / c₀) ^ (1 / δ))
  have hM₀_ge : 1 ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_ge
  set A : ℝ := max (-Real.log (2 * κ)) 0; have hA_nn : 0 ≤ A := le_max_right _ _
  set B : ℝ := δ * Real.log 2; have hB_pos : 0 < B := mul_pos hδ0 (Real.log_pos one_lt_two)
  set b : ℝ := (4 : ℝ) ^ δ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (4 : ℝ) ≤ b ^ m :=
    ((tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) hδ0)).eventually
      (eventually_ge_atTop (4 : ℝ))).exists
  have hmf : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  set C₁ : ℝ := 4 * M₀ * (A + B)
  set C₂ : ℝ := 8 * M₀ * (m.factorial : ℝ) / (2 : ℝ) ^ m
  refine ⟨C₁ + C₂, add_pos (by positivity) (by positivity), fun x hx0 hx1 N ↦ ?_⟩
  dsimp only
  set r : ℕ → ℝ := fun n ↦ c₀ * (2 : ℝ) ^ ((n : ℝ) * δ) * x ^ δ
  obtain ⟨n₁, hn₁_lo, hn₁_hi⟩ := exists_pow_two_sandwich ((one_le_div hx0).mpr (hx1.trans hM₀_ge))
  have h2n₁_hi : (2 : ℝ) ^ n₁ ≤ 2 * M₀ / x := by linarith [mul_div_assoc (2 : ℝ) M₀ x]
  have hbase : 2 ≤ c₀ * ((2 : ℝ) ^ n₁ * x) ^ δ := by
    have hpow := Real.rpow_le_rpow (by positivity)
      ((le_max_right _ _).trans ((div_le_iff₀ hx0).mp hn₁_lo)) hδ0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ0.ne', Real.rpow_one] at hpow
    have h := mul_le_mul_of_nonneg_left hpow hc₀.le
    rwa [mul_div_cancel₀ _ hc₀.ne'] at h
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n ↦ n < n₁), add_div]
  refine add_le_add ?_ ?_
  · have hterm : ∀ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n < n₁),
        (2 : ℝ) ^ n * (-Real.log ((gaussianReal 0 1).real (Icc (-(r n)) (r n)))) ≤
          (2 : ℝ) ^ n₁ * ((1 / 2 : ℝ) ^ (n₁ - n) * (A + B * ((n₁ - n : ℕ) : ℝ))) := fun n hn ↦ by
      have hlt : n < n₁ := (Finset.mem_filter.mp hn).2
      set j : ℕ := n₁ - n; have hj_eq : n + j = n₁ := Nat.add_sub_of_le hlt.le
      set rt : ℝ := 2 * (2 : ℝ) ^ (-(j : ℝ) * δ)
      have hrt_le2 : rt ≤ 2 := by
        have := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg j)) hδ0.le)
        dsimp only [rt]; linarith
      have hrt_le_r : rt ≤ r n := by
        have hsp : c₀ * ((2 : ℝ) ^ n₁ * x) ^ δ = (2 : ℝ) ^ ((j : ℝ) * δ) * r n := by
          dsimp only [r]
          rw [Real.mul_rpow (by positivity) hx0.le, ← Real.rpow_natCast (2 : ℝ) n₁,
            ← Real.rpow_mul zero_le_two,
            show (n₁ : ℝ) * δ = (j : ℝ) * δ + (n : ℝ) * δ by
              have : (n₁ : ℝ) = (n : ℝ) + (j : ℝ) := by exact_mod_cast hj_eq.symm
              rw [this]; ring, Real.rpow_add two_pos]; ring
        have h2 := mul_le_mul_of_nonneg_left (hsp ▸ hbase)
          (Real.rpow_nonneg zero_le_two (-(j : ℝ) * δ))
        rw [← mul_assoc, ← Real.rpow_add two_pos,
          show -(j : ℝ) * δ + (j : ℝ) * δ = 0 by ring, Real.rpow_zero, one_mul, mul_comm] at h2
        exact h2
      have hp_ge : κ * rt ≤ (gaussianReal 0 1).real (Icc (-(r n)) (r n)) :=
        (gaussianReal_Icc_small_lower (by positivity) hrt_le2).trans
          (measureReal_mono (Icc_subset_Icc (neg_le_neg hrt_le_r) hrt_le_r) (measure_ne_top _ _))
      have hlog_le : -Real.log ((gaussianReal 0 1).real (Icc (-(r n)) (r n))) ≤
          A + B * (j : ℝ) := by
        have hlog := Real.log_le_log (by positivity) hp_ge
        have hexp : Real.log (κ * rt) = Real.log (2 * κ) - B * (j : ℝ) := by
          dsimp only [rt, B]
          rw [show κ * (2 * (2 : ℝ) ^ (-(j : ℝ) * δ)) =
              (2 * κ) * (2 : ℝ) ^ (-(j : ℝ) * δ) by ring,
            Real.log_mul (by positivity) (by positivity), Real.log_rpow two_pos]; ring
        linarith [le_max_left (-Real.log (2 * κ)) 0]
      have hpow_n : (2 : ℝ) ^ n = (2 : ℝ) ^ n₁ * (1 / 2 : ℝ) ^ j := by
        rw [← hj_eq, pow_add, one_div, inv_pow, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero j two_ne_zero), mul_one]
      rw [hpow_n, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by positivity))
        (by positivity)
    have hreidx := sum_comp_le_range (s := (Finset.Icc 1 N).filter (fun n ↦ n < n₁))
      (φ := fun n ↦ n₁ - n) (f := fun j ↦ (1 / 2 : ℝ) ^ j * (A + B * (j : ℝ))) (M := n₁ + 1)
      (fun n _ ↦ Nat.lt_succ_of_le (Nat.sub_le n₁ n))
      (fun a ha b hb h ↦ by
        dsimp only at h
        have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2; omega)
      (fun _ ↦ by positivity)
    have hsplit : ∑ j ∈ Finset.range (n₁ + 1),
        (1 / 2 : ℝ) ^ j * (A + B * (j : ℝ)) ≤ 2 * (A + B) := by
      have hd : ∑ j ∈ Finset.range (n₁ + 1), (1 / 2 : ℝ) ^ j * (A + B * (j : ℝ)) =
          A * ∑ j ∈ Finset.range (n₁ + 1), (1 / 2 : ℝ) ^ j +
            B * ∑ j ∈ Finset.range (n₁ + 1), (j : ℝ) * (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hd]; nlinarith [sum_half_pow_le_two n₁, sum_nat_mul_half_pow_le_two n₁]
    calc _ ≤ (2 : ℝ) ^ n₁ * ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n < n₁),
            (1 / 2 : ℝ) ^ (n₁ - n) * (A + B * ((n₁ - n : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (2 * M₀ / x) * (2 * (A + B)) :=
          mul_le_mul h2n₁_hi (hreidx.trans hsplit) (by positivity) (by positivity)
      _ = C₁ / x := by dsimp only [C₁]; ring
  · set K₂ : ℝ := 2 * (m.factorial : ℝ) / (2 : ℝ) ^ m
    have hterm : ∀ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n < n₁),
        (2 : ℝ) ^ n * (-Real.log ((gaussianReal 0 1).real (Icc (-(r n)) (r n)))) ≤
          (2 : ℝ) ^ n₁ * (K₂ * (1 / 2 : ℝ) ^ (n - n₁)) := fun n hn ↦ by
      have hge : n₁ ≤ n := not_lt.mp (Finset.mem_filter.mp hn).2
      set k : ℕ := n - n₁; have hk_eq : n₁ + k = n := Nat.add_sub_of_le hge
      have hr_ge : 2 * (2 : ℝ) ^ ((k : ℝ) * δ) ≤ r n := by
        have hsp : r n = (2 : ℝ) ^ ((k : ℝ) * δ) * (c₀ * ((2 : ℝ) ^ n₁ * x) ^ δ) := by
          dsimp only [r]
          rw [Real.mul_rpow (by positivity) hx0.le, ← Real.rpow_natCast (2 : ℝ) n₁,
            ← Real.rpow_mul zero_le_two,
            show (n : ℝ) * δ = (k : ℝ) * δ + (n₁ : ℝ) * δ by
              have : (n : ℝ) = (n₁ : ℝ) + (k : ℝ) := by exact_mod_cast hk_eq.symm
              rw [this]; ring, Real.rpow_add two_pos]; ring
        rw [hsp]; nlinarith [hbase, Real.rpow_nonneg zero_le_two ((k : ℝ) * δ)]
      have hr_ge2 : 2 ≤ r n := by
        linarith [Real.one_le_rpow one_le_two (by positivity : 0 ≤ (k : ℝ) * δ)]
      have hsq_ge : 2 * b ^ k ≤ r n ^ 2 / 2 := by
        have hbk : (2 * (2 : ℝ) ^ ((k : ℝ) * δ)) ^ 2 / 2 = 2 * b ^ k := by
          dsimp only [b]
          rw [mul_pow, ← Real.rpow_natCast ((4 : ℝ) ^ δ) k, ← Real.rpow_mul (by norm_num),
            show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_two ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]; ring_nf
        rw [← hbk]; nlinarith [hr_ge, Real.rpow_nonneg zero_le_two ((k : ℝ) * δ)]
      have hexp_le : Real.exp (-(r n) ^ 2 / 2) ≤
          ((m.factorial : ℝ) / (2 : ℝ) ^ m) * ((4 : ℝ) ^ k)⁻¹ := by
        refine (Real.exp_le_exp.mpr (by linarith : -(r n) ^ 2 / 2 ≤ -(2 * b ^ k))).trans ?_
        have hpow_ge : (2 : ℝ) ^ m * (4 : ℝ) ^ k ≤ (2 * b ^ k) ^ m := by
          rw [mul_pow, ← pow_mul, mul_comm k m, pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hm k) (by positivity)
        have hdiv := (div_le_div_of_nonneg_right hpow_ge hmf.le).trans
          (Real.pow_div_factorial_le_exp (2 * b ^ k) (by positivity) m)
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        have hprod : ((m.factorial : ℝ) / (2 : ℝ) ^ m) * ((4 : ℝ) ^ k)⁻¹ *
            ((2 : ℝ) ^ m * (4 : ℝ) ^ k / (m.factorial : ℝ)) = 1 := by
          field_simp [hmf.ne', (by positivity : (0 : ℝ) < (2 : ℝ) ^ m).ne',
            (by positivity : (0 : ℝ) < (4 : ℝ) ^ k).ne']
        nlinarith [mul_le_mul_of_nonneg_left hdiv (by positivity :
          0 ≤ ((m.factorial : ℝ) / (2 : ℝ) ^ m) * ((4 : ℝ) ^ k)⁻¹)]
      have hlog_le : -Real.log ((gaussianReal 0 1).real (Icc (-(r n)) (r n))) ≤
          K₂ * ((4 : ℝ) ^ k)⁻¹ :=
        (neg_log_gaussianReal_Icc_large_upper hr_ge2).trans <|
          (mul_le_mul_of_nonneg_left hexp_le zero_le_two).trans_eq (by dsimp only [K₂]; ring)
      have h24 : (2 : ℝ) ^ k * ((4 : ℝ) ^ k)⁻¹ = (1 / 2 : ℝ) ^ k := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero k two_ne_zero), one_mul, one_div, inv_pow]
      rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ n₁ * (2 : ℝ) ^ k by rw [← hk_eq, pow_add], mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (2 : ℝ) ^ k * (-Real.log ((gaussianReal 0 1).real (Icc (-(r n)) (r n))))
          ≤ (2 : ℝ) ^ k * (K₂ * ((4 : ℝ) ^ k)⁻¹) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = K₂ * (1 / 2 : ℝ) ^ k := by rw [← h24]; ring
    have hreidx := sum_comp_le_range (s := (Finset.Icc 1 N).filter (fun n ↦ ¬ n < n₁))
      (φ := fun n ↦ n - n₁) (f := fun k ↦ (1 / 2 : ℝ) ^ k) (M := N + 1)
      (fun n hn ↦ Nat.lt_succ_of_le
        ((Nat.sub_le n n₁).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2))
      (fun a ha b hb h ↦ by
        dsimp only at h
        have h1 := not_lt.mp (Finset.mem_filter.mp ha).2
        have h2 := not_lt.mp (Finset.mem_filter.mp hb).2; omega)
      (fun _ ↦ by positivity)
    calc _ ≤ (2 : ℝ) ^ n₁ * (K₂ * ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n < n₁),
            (1 / 2 : ℝ) ^ (n - n₁)) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (2 * M₀ / x) * (K₂ * 2) :=
          mul_le_mul h2n₁_hi (mul_le_mul_of_nonneg_left (hreidx.trans (sum_half_pow_le_two N))
            (by positivity)) (by positivity) (by positivity)
      _ = C₂ / x := by dsimp only [C₂, K₂]; ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Kuelbs–Li–Shao Hölder small-ball inequality (pointwise form)**: for every fractional
Brownian motion `X` with Hurst parameter `H` and every `0 < δ < H`, there exists `C > 0` such that
for every `0 < x ≤ 1`,
`Real.exp (-C / x) ≤ P.real {ω | ContinuousOn (fun t ↦ X t.toNNReal ω) [0, 1] ∧ ∀ s, t ∈ [0, 1],
|X t ω - X s ω| ≤ x ^ δ * |t - s| ^ (H - δ)}`. -/
theorem IsFractionalBrownianMotion.smallBall_holder_pointwise
    (hX : IsFractionalBrownianMotion H X P) {δ : ℝ} (hδ0 : 0 < δ) (hδH : δ < H) :
    ∃ C > 0, ∀ x : ℝ, 0 < x → x ≤ 1 →
      Real.exp (-C / x) ≤
        P.real {ω | ContinuousOn (fun t : ℝ ↦ X t.toNNReal ω) (Set.Icc (0 : ℝ) 1) ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |X t.toNNReal ω - X s.toNNReal ω| ≤ x ^ δ * |t - s| ^ (H - δ)} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hH0 : 0 < H := hδ0.trans hδH
  set γ : ℝ := H - δ; have hγ : 0 < γ := sub_pos.mpr hδH
  set c₀ : ℝ := (1 - (2 : ℝ) ^ (-γ)) / 2
  have hc₀ : 0 < c₀ :=
    div_pos (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))) two_pos
  obtain ⟨C, hC_pos, hsum_bound⟩ := smallBall_sum_bound hδ0 hδH
  refine ⟨C, hC_pos, fun x hx0 hx1 ↦ ?_⟩
  let a : ℕ → ℝ := fun n ↦ c₀ * x ^ δ * (2 : ℝ) ^ (-(n : ℝ) * γ)
  let A : ℕ → Set Ω := fun N ↦ ⋂ n ∈ Finset.Icc 1 N, ⋂ k ∈ Finset.range (2 ^ n),
    {ω | |X (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n).toNNReal ω -
      X ((k : ℝ) / (2 : ℝ) ^ n).toNNReal ω| ≤ a n}
  have hA_anti : Antitone A := fun _ _ hMN _ hω ↦ by
    simp only [A, mem_iInter] at hω ⊢
    exact fun n hn k hk ↦ hω n (Finset.Icc_subset_Icc_right hMN hn) k hk
  have hA_meas : ∀ N, NullMeasurableSet (A N) P := fun _ ↦
    NullMeasurableSet.iInter fun n ↦ NullMeasurableSet.iInter fun _ ↦
      NullMeasurableSet.iInter fun k ↦ NullMeasurableSet.iInter fun _ ↦ by
        rw [show {ω | |X (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n).toNNReal ω -
            X ((k : ℝ) / (2 : ℝ) ^ n).toNNReal ω| ≤ a n} =
            (fun ω ↦ X (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n).toNNReal ω -
              X ((k : ℝ) / (2 : ℝ) ^ n).toNNReal ω) ⁻¹' Icc (-a n) (a n) by ext ω; simp [abs_le]]
        exact ((hX.aemeasurable _).sub (hX.aemeasurable _)).nullMeasurable measurableSet_Icc
  have hA_bound : ∀ N : ℕ, ENNReal.ofReal (Real.exp (-C / x)) ≤ P (A N) := fun N ↦ by
    refine le_trans ?_ (fbm_dyadic_finite_royen hX hH0.ne' a N)
    let r : ℕ → ℝ := fun n ↦ c₀ * (2 : ℝ) ^ ((n : ℝ) * δ) * x ^ δ
    have hr_eq : ∀ n : ℕ, a n * (2 : ℝ) ^ ((n : ℝ) * H) = r n := fun n ↦ by
      dsimp only [a, r, γ]
      rw [mul_assoc, ← Real.rpow_add two_pos,
        show -(n : ℝ) * (H - δ) + (n : ℝ) * H = (n : ℝ) * δ by ring]; ring
    have hp_pos : ∀ n : ℕ, 0 < (gaussianReal 0 1).real (Icc (-(r n)) (r n)) := fun n ↦
      lt_of_lt_of_le (by positivity)
        ((gaussianReal_Icc_small_lower (lt_min (by positivity) two_pos) (min_le_right _ _)).trans
          (measureReal_mono (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
            (measure_ne_top _ _)))
    have hprod_eq : ∏ n ∈ Finset.Icc 1 N,
        ((gaussianReal 0 1) (Icc (-(a n * (2 : ℝ) ^ ((n : ℝ) * H)))
          (a n * (2 : ℝ) ^ ((n : ℝ) * H)))) ^ (2 ^ n) =
        ENNReal.ofReal (Real.exp (∑ n ∈ Finset.Icc 1 N,
          (2 : ℝ) ^ n * Real.log ((gaussianReal 0 1).real (Icc (-(r n)) (r n))))) := by
      rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      rw [hr_eq n, show (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) by norm_cast, mul_comm ((2 ^ n : ℕ) : ℝ),
        Real.exp_mul, Real.exp_log (hp_pos n), Real.rpow_natCast, ENNReal.ofReal_pow (hp_pos n).le]
      congr 1; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hprod_eq]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hs : ∑ n ∈ Finset.Icc 1 N,
        (2 : ℝ) ^ n * (-Real.log ((gaussianReal 0 1).real (Icc (-(r n)) (r n)))) ≤ C / x :=
      hsum_bound x hx0 hx1 N
    simp only [mul_neg, Finset.sum_neg_distrib] at hs
    rw [neg_div]; linarith
  have hinf : ENNReal.ofReal (Real.exp (-C / x)) ≤ P (⋂ N, A N) :=
    ge_of_tendsto (tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top P _⟩)
      (.of_forall hA_bound)
  set Target : Set Ω :=
    {ω | ContinuousOn (fun t : ℝ ↦ X t.toNNReal ω) (Set.Icc (0 : ℝ) 1) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |X t.toNNReal ω - X s.toNNReal ω| ≤ x ^ δ * |t - s| ^ (H - δ)}
  have hsub_ae : (⋂ N, A N) ∩ {ω | Continuous (X · ω)} ⊆ Target := by
    rintro ω ⟨hωA, hωC⟩
    have hcont : ContinuousOn (fun t : ℝ ↦ X t.toNNReal ω) (Icc (0 : ℝ) 1) :=
      (hωC.comp continuous_real_toNNReal).continuousOn
    refine ⟨hcont, fun s hs t ht ↦ ?_⟩
    have hdyad : ∀ n : ℕ, 1 ≤ n → ∀ k < 2 ^ n,
        |X (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n).toNNReal ω -
          X ((k : ℝ) / (2 : ℝ) ^ n).toNNReal ω| ≤
          (c₀ * x ^ δ) * ((2 : ℝ) ^ (-(n : ℝ))) ^ γ := fun n hn k hk ↦ by
      have hmem := (mem_iInter.mp hωA) n
      simp only [A, mem_iInter] at hmem
      refine (hmem n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) k (Finset.mem_range.mpr hk)).trans_eq ?_
      dsimp only [a]; rw [← Real.rpow_mul zero_le_two]
    have hchain := abs_sub_le_of_dyadic_increment_bound hγ hcont (by positivity) hdyad hs ht
    have hconst : (2 / (1 - (2 : ℝ) ^ (-γ))) * (c₀ * x ^ δ) = x ^ δ := by
      have h1r : 1 - (2 : ℝ) ^ (-γ) ≠ 0 :=
        (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).ne'
      dsimp only [c₀]; field_simp [h1r]
    rwa [hconst] at hchain
  have hinter_eq : P ((⋂ N, A N) ∩ {ω | Continuous (X · ω)}) = P (⋂ N, A N) := by
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    have hnull : P {ω | Continuous (X · ω)}ᶜ = 0 := ae_iff.mp hX.ae_continuous
    calc P (⋂ N, A N)
        ≤ P (((⋂ N, A N) ∩ {ω | Continuous (X · ω)}) ∪ {ω | Continuous (X · ω)}ᶜ) :=
          measure_mono fun ω hω ↦ by
            by_cases hc : Continuous (X · ω); · exact Or.inl ⟨hω, hc⟩
            · exact Or.inr hc
      _ ≤ P ((⋂ N, A N) ∩ {ω | Continuous (X · ω)}) + P {ω | Continuous (X · ω)}ᶜ :=
          measure_union_le _ _
      _ = P ((⋂ N, A N) ∩ {ω | Continuous (X · ω)}) := by rw [hnull, add_zero]
  rw [measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P Target)).mp
    (hinf.trans (hinter_eq.symm.trans_le (measure_mono hsub_ae)))

/-- **Kuelbs–Li–Shao Hölder small-ball inequality**: for every fractional Brownian motion `X`
with Hurst parameter `H` and every `0 < δ < H`, there exists `C > 0` such that for all
`0 < x ≤ 1`,
`Real.exp (-C / x) ≤ P.real {ω | fbmHolderNorm01 ⟨H - δ, _⟩ X ω ≤ ENNReal.ofReal (x ^ δ)}`. -/
theorem IsFractionalBrownianMotion.smallBall_holder
    (hX : IsFractionalBrownianMotion H X P) {δ : ℝ} (hδ0 : 0 < δ) (hδH : δ < H) :
    ∃ C > 0, ∀ x : ℝ, 0 < x → x ≤ 1 →
      Real.exp (-C / x) ≤
        P.real {ω | fbmHolderNorm01 ⟨H - δ, (sub_pos.mpr hδH).le⟩ X ω ≤
          ENNReal.ofReal (x ^ δ)} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨C, hC, hpt⟩ := hX.smallBall_holder_pointwise hδ0 hδH
  refine ⟨C, hC, fun x hx0 hx1 ↦ (hpt x hx0 hx1).trans ?_⟩
  exact measureReal_mono (fun _ hω ↦
    (fbmHolderNorm01_le_ofReal_iff (Real.rpow_nonneg hx0.le δ)).mpr hω.2) (measure_ne_top P _)

end SmallBall

/-! ### Non-degenerate intended-domain witness -/

section Witness

/-- **Canonical intended-domain witness**: for every Hurst exponent `H ≤ 1` and `0 < δ < H`, there
exist a probability measure `P` on `ℝ≥0 → ℝ`, a fractional Brownian motion `X` under `P`, and a
constant `C > 0` satisfying both all-order `L^p` integrability of `fbmHolderNorm01` and the
Kuelbs–Li–Shao Hölder small-ball lower bound for all `0 < x ≤ 1`. -/
theorem exists_fbm_smallBall_witness {H δ : ℝ} (hH1 : H ≤ 1) (hδ0 : 0 < δ) (hδH : δ < H) :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P)
      (X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ) (C : ℝ),
      IsFractionalBrownianMotion H X P ∧ 0 < C ∧
      (∀ p : ℝ, 0 < p →
        Integrable (fun ω ↦
          (fbmHolderNorm01 ⟨H - δ, (sub_pos.mpr hδH).le⟩ X ω).toReal ^ p) P) ∧
      (∀ x : ℝ, 0 < x → x ≤ 1 →
        Real.exp (-C / x) ≤
          P.real {ω | fbmHolderNorm01 ⟨H - δ, (sub_pos.mpr hδH).le⟩ X ω ≤
            ENNReal.ofReal (x ^ δ)}) := by
  obtain ⟨P, hP, X, hX, _, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion (hδ0.trans hδH) hH1
  obtain ⟨C, hC, hsb⟩ := hX.smallBall_holder hδ0 hδH
  refine ⟨P, hP, X, C, hX, hC, fun p hp ↦ ?_, hsb⟩
  exact hX.integrable_holderNorm01_rpow (γ := ⟨H - δ, (sub_pos.mpr hδH).le⟩)
    (sub_pos.mpr hδH) (by change H - δ < H; linarith) hp

end Witness

end ProbabilityTheory
