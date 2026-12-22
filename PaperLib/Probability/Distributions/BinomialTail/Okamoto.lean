/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.ChernoffKL
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Complement

/-!
# Okamoto's Binomial Tail Inequality

This module establishes Okamoto's (1958) variance-weighted exponential tail inequality for
binomial laws `Bin(n, p)` and mutually independent `[0, 1]`-valued random variables (also
Boucheron–Lugosi–Massart 2013, Exercise 2.12), derived via
`PaperLib.Probability.Concentration.ChernoffKL` and `InformationTheory.binaryKLDiv`:

- **Quadratic lower bounds for `InformationTheory.binaryKLDiv`**:
  - Left-half lower tail (`0 ≤ q ≤ p ≤ 1 / 2`):
    `(p - q) ^ 2 / (2 * p * (1 - p)) ≤ InformationTheory.binaryKLDiv q p`, including `p = q = 0`
    and `q = 0` (`p ∈ (0, 1 / 2]`).
  - Right-half upper tail (`1 / 2 ≤ p ≤ q ≤ 1`):
    `(q - p) ^ 2 / (2 * p * (1 - p)) ≤ InformationTheory.binaryKLDiv q p` by complement symmetry.
- **Okamoto tail bounds for independent `[0, 1]` sums and binomial laws**:
  - `ProbabilityTheory.iIndepFun.measureReal_sum_le_exp_okamoto` (`0 < p ≤ 1 / 2`,
    `s.card * p ≤ ∑ μ[X i]`, `t ≥ 0`) and
    `ProbabilityTheory.iIndepFun.measureReal_sum_ge_exp_okamoto` (`1 / 2 ≤ p < 1`,
    `∑ μ[X i] ≤ s.card * p`, `t ≥ 0`).
  - `ProbabilityTheory.binomial_real_le_sub_le_exp_okamoto` (`(p : ℝ) ≤ 1 / 2`, including
    `n = 0` and `p = 0`) and `ProbabilityTheory.binomial_real_ge_add_le_exp_okamoto`
    (`1 / 2 ≤ (p : ℝ)`, including `n = 0` and `p = 1`), together with `HasLaw` transfers for
    `Bin(n, p)` and `Bin(ℝ, n, p)`.
- **Non-vacuity, Hoeffding improvement, and hypothesis-sharpness witnesses**:
  - Concrete `[Nontrivial]` witness on `Fin 4 → ℕ` and `Bin(4, 1 / 4)` at `t = 1` (plus symmetric
    upper tail `Bin(4, 3 / 4)` at `t = 1`), verifying `0 < 81 / 256 ≤ exp (-2 / 3) < exp (-1 / 2)`,
    strictly improving Hoeffding's `exp (-2 * t ^ 2 / n)` bound.
  - Sharpness witness at `(n, p, t) = (1, 1 / 4, 3 / 4)` (`q = 1`) refuting the bound on the
    upper tail when `p < 1 / 2`.

## Main declarations

* `InformationTheory.sq_div_two_mul_le_binaryKLDiv_of_le_half`,
  `InformationTheory.sq_div_two_mul_le_binaryKLDiv_of_half_le`: quadratic lower bounds on
  `InformationTheory.binaryKLDiv`.
* `ProbabilityTheory.iIndepFun.measureReal_sum_le_exp_okamoto`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_ge_exp_okamoto`: Okamoto tail bounds for mutually
  independent `[0, 1]` sums.
* `ProbabilityTheory.binomial_real_le_sub_le_exp_okamoto`,
  `ProbabilityTheory.binomial_real_ge_add_le_exp_okamoto`,
  `ProbabilityTheory.measureReal_le_sub_le_exp_okamoto_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_ge_add_le_exp_okamoto_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_le_sub_le_exp_okamoto_of_hasLaw_map_cast_binomial`,
  `ProbabilityTheory.measureReal_ge_add_le_exp_okamoto_of_hasLaw_map_cast_binomial`: Okamoto's
  inequalities for `Bin(n, p)` and `HasLaw` binomial variables.
* `ProbabilityTheory.binomial_okamoto_strictly_lt_hoeffding_witness`,
  `ProbabilityTheory.okamoto_hypothesis_sharpness_witness`,
  `ProbabilityTheory.exists_nontrivial_okamoto_witness`: non-vacuity, Hoeffding comparison, and
  hypothesis-sharpness witnesses.

## References

* Louigi Addario-Berry, Pat Morin, Ralph Neininger, *Patricia's Bad Distributions*,
  arXiv:2403.05269 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

/-! ### Quadratic lower bounds for `InformationTheory.binaryKLDiv` -/

namespace InformationTheory

private lemma continuous_binaryKLDiv_left {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Continuous (fun x ↦ binaryKLDiv x p) :=
  continuousOn_binaryKLDiv_prod.comp_continuous (continuous_id.prodMk continuous_const)
    fun _ ↦ ⟨trivial, hp⟩

private lemma hasDerivAt_binaryKLDiv_left {x p : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (hp : p ∈ Set.Ioo 0 1) :
    HasDerivAt (fun y ↦ binaryKLDiv y p)
      (Real.log (x / p) - Real.log ((1 - x) / (1 - p))) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hp0 : p ≠ 0 := hp.1.ne'
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hdiv1 : HasDerivAt (fun y ↦ y / p) (1 / p) x := (hasDerivAt_id' x).div_const p
  have hlog1 : HasDerivAt (fun y ↦ Real.log (y / p)) (1 / x) x := by
    refine (hdiv1.log (div_pos hx.1 hp.1).ne').congr_deriv ?_
    field_simp [hx0, hp0]
  have hmul1 : HasDerivAt (fun y ↦ y * Real.log (y / p)) (Real.log (x / p) + 1) x := by
    refine ((hasDerivAt_id' x).mul hlog1).congr_deriv ?_
    field_simp [hx0]
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id' x).const_sub 1
  have hdiv2 : HasDerivAt (fun y ↦ (1 - y) / (1 - p)) (-1 / (1 - p)) x := hsub.div_const (1 - p)
  have hlog2 : HasDerivAt (fun y ↦ Real.log ((1 - y) / (1 - p))) (-1 / (1 - x)) x := by
    refine (hdiv2.log (div_pos (sub_pos.mpr hx.2) (sub_pos.mpr hp.2)).ne').congr_deriv ?_
    field_simp [h1x, h1p]
  have hmul2 : HasDerivAt (fun y ↦ (1 - y) * Real.log ((1 - y) / (1 - p)))
      (-Real.log ((1 - x) / (1 - p)) - 1) x := by
    refine (hsub.mul hlog2).congr_deriv ?_
    field_simp [h1x]
    ring
  have hsum : HasDerivAt (fun y ↦ binaryKLDiv y p)
      (Real.log (x / p) + 1 + (-Real.log ((1 - x) / (1 - p)) - 1)) x := by
    refine (hmul1.add hmul2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    exact (binaryKLDiv_def y p).symm
  refine hsum.congr_deriv ?_
  ring

/-- **Okamoto's quadratic lower bound on `binaryKLDiv` (left half)**: for `0 ≤ q ≤ p ≤ 1 / 2`,
`(p - q) ^ 2 / (2 * p * (1 - p)) ≤ binaryKLDiv q p`. Covers `p = q = 0` and `q = 0` cleanly. -/
theorem sq_div_two_mul_le_binaryKLDiv_of_le_half {q p : ℝ}
    (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1 / 2) :
    (p - q) ^ 2 / (2 * p * (1 - p)) ≤ binaryKLDiv q p := by
  rcases eq_or_lt_of_le (hq0.trans hqp) with hp0 | hp_pos
  · have hq_zero : q = 0 := le_antisymm (hqp.trans hp0.symm.le) hq0
    rw [← hp0, hq_zero]
    simp
  · have hp_lt1 : p < 1 := by linarith
    have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp_pos, hp_lt1⟩
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
    let f : ℝ → ℝ := fun x ↦ binaryKLDiv x p - (p - x) ^ 2 / (2 * p * (1 - p))
    let f' : ℝ → ℝ := fun x ↦
      Real.log (x / p) - Real.log ((1 - x) / (1 - p)) + (p - x) / (p * (1 - p))
    let f'' : ℝ → ℝ := fun x ↦ 1 / (x * (1 - x)) - 1 / (p * (1 - p))
    have hf'_cont : ContinuousOn f' (Set.Ioc 0 p) := fun x hx ↦ by
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2.trans_lt hp_lt1
      have h1 : ContinuousAt (fun y ↦ Real.log (y / p)) x :=
        (continuousAt_id.div_const p).log (div_pos hx0 hp_pos).ne'
      have h2 : ContinuousAt (fun y ↦ Real.log ((1 - y) / (1 - p))) x :=
        ((continuousAt_const.sub continuousAt_id).div_const (1 - p)).log
          (div_pos (sub_pos.mpr hx1) h1p_pos).ne'
      have h3 : ContinuousAt (fun y ↦ (p - y) / (p * (1 - p))) x :=
        (continuousAt_const.sub continuousAt_id).div_const _
      exact ((h1.sub h2).add h3).continuousWithinAt
    have hf'_deriv : ∀ x ∈ interior (Set.Ioc 0 p),
        HasDerivWithinAt f' (f'' x) (interior (Set.Ioc 0 p)) x := fun x hx ↦ by
      rw [interior_Ioc] at hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := lt_trans hx.2 hp_lt1
      have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
      have hd1 : HasDerivAt (fun y ↦ Real.log (y / p)) (1 / x) x := by
        refine (((hasDerivAt_id' x).div_const p).log (div_pos hx0 hp_pos).ne').congr_deriv ?_
        field_simp [hx0.ne', hp_pos.ne']
      have hd2 : HasDerivAt (fun y ↦ Real.log ((1 - y) / (1 - p))) (-1 / (1 - x)) x := by
        refine ((((hasDerivAt_id' x).const_sub 1).div_const (1 - p)).log
          (div_pos h1x_pos h1p_pos).ne').congr_deriv ?_
        field_simp [h1x_pos.ne', h1p_pos.ne']
      have hd3 : HasDerivAt (fun y ↦ (p - y) / (p * (1 - p))) (-1 / (p * (1 - p))) x :=
        ((hasDerivAt_id' x).const_sub p).div_const (p * (1 - p))
      have hd : HasDerivAt f' (f'' x) x := by
        refine ((hd1.sub hd2).add hd3).congr_deriv ?_
        dsimp only [f'']
        field_simp [hx0.ne', h1x_pos.ne', hp_pos.ne', h1p_pos.ne']
        ring
      exact hd.hasDerivWithinAt
    have hf''_nn : ∀ x ∈ interior (Set.Ioc 0 p), 0 ≤ f'' x := fun x hx ↦ by
      rw [interior_Ioc] at hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := lt_trans hx.2 hp_lt1
      have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
      have hprod_le : x * (1 - x) ≤ p * (1 - p) := by
        have hdiff : p * (1 - p) - x * (1 - x) = (p - x) * (1 - p - x) := by ring
        have h1px : 0 ≤ 1 - p - x := by linarith [hx.2]
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) h1px]
      dsimp only [f'']
      have hinv : 1 / (p * (1 - p)) ≤ 1 / (x * (1 - x)) :=
        one_div_le_one_div_of_le (mul_pos hx0 h1x_pos) hprod_le
      linarith
    have hf'_mono : MonotoneOn f' (Set.Ioc 0 p) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 p) hf'_cont hf'_deriv hf''_nn
    have hf'_p : f' p = 0 := by
      simp [f', div_self hp_pos.ne', div_self h1p_pos.ne']
    have hf_cont : ContinuousOn f (Set.Icc 0 p) :=
      ((continuous_binaryKLDiv_left hp_mem).sub
        (((continuous_const.sub continuous_id).pow 2).div_const _)).continuousOn
    have hf_deriv : ∀ x ∈ interior (Set.Icc 0 p),
        HasDerivWithinAt f (f' x) (interior (Set.Icc 0 p)) x := fun x hx ↦ by
      rw [interior_Icc] at hx
      have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hp_lt1⟩
      have hd_kl := hasDerivAt_binaryKLDiv_left hx_mem hp_mem
      have hd_sq : HasDerivAt (fun y ↦ (p - y) ^ 2 / (2 * p * (1 - p)))
          (-(p - x) / (p * (1 - p))) x := by
        refine ((((hasDerivAt_id' x).const_sub p).pow 2).div_const
          (2 * p * (1 - p))).congr_deriv ?_
        field_simp [hp_pos.ne', h1p_pos.ne']
        ring
      have hd : HasDerivAt f (f' x) x := by
        refine (hd_kl.sub hd_sq).congr_deriv ?_
        dsimp only [f']
        ring
      exact hd.hasDerivWithinAt
    have hf'_np : ∀ x ∈ interior (Set.Icc 0 p), f' x ≤ 0 := fun x hx ↦ by
      rw [interior_Icc] at hx
      have hle := hf'_mono ⟨hx.1, hx.2.le⟩ ⟨hp_pos, le_rfl⟩ hx.2.le
      linarith
    have hf_anti : AntitoneOn f (Set.Icc 0 p) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 p) hf_cont hf_deriv hf'_np
    have hfq : f p ≤ f q := hf_anti ⟨hq0, hqp⟩ ⟨hp_pos.le, le_rfl⟩ hqp
    have hfp : f p = 0 := by simp [f]
    dsimp only [f] at hfq
    linarith

/-- **Okamoto's quadratic lower bound on `binaryKLDiv` (right half)**: for `1 / 2 ≤ p ≤ q ≤ 1`,
`(q - p) ^ 2 / (2 * p * (1 - p)) ≤ binaryKLDiv q p`. Covers `p = q = 1` and `q = 1` cleanly. -/
theorem sq_div_two_mul_le_binaryKLDiv_of_half_le {p q : ℝ}
    (hp : 1 / 2 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    (q - p) ^ 2 / (2 * p * (1 - p)) ≤ binaryKLDiv q p := by
  have h := sq_div_two_mul_le_binaryKLDiv_of_le_half (sub_nonneg.mpr hq1)
    (sub_le_sub_left hpq 1) (by linarith)
  rw [binaryKLDiv_one_sub q p] at h
  have halg : ((1 - p) - (1 - q)) ^ 2 / (2 * (1 - p) * (1 - (1 - p))) =
      (q - p) ^ 2 / (2 * p * (1 - p)) := by
    ring
  rwa [halg] at h

end InformationTheory

/-! ### Okamoto's tail inequalities for independent `[0, 1]` sums and binomial laws -/

namespace ProbabilityTheory

namespace iIndepFun

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

/-- **Okamoto lower-tail inequality for mutually independent `[0, 1]` sums**: if `(X i)` is
mutually independent on `(Ω, μ)`, each `X i` (`i ∈ s`) is a.e. measurable with `X i ω ∈ [0, 1]`
a.e., `0 < p ≤ 1 / 2`, `s.card * p ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ`, and `0 ≤ t`, then
`μ.real {ω | ∑ i ∈ s, X i ω ≤ s.card * p - t} ≤ exp (-(t ^ 2) / (2 * s.card * p * (1 - p)))`. -/
theorem measureReal_sum_le_exp_okamoto (hIndep : iIndepFun X μ) {s : Finset ι} {p t : ℝ}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hmean : (s.card : ℝ) * p ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ) (ht : 0 ≤ t) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (s.card : ℝ) * p - t} ≤
      Real.exp (-(t ^ 2) / (2 * (s.card : ℝ) * p * (1 - p))) := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [measureReal_le_one]
  · have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hp_lt1 : p < 1 := by linarith
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
    rcases le_or_gt t ((s.card : ℝ) * p) with ht_le | ht_gt
    · set q : ℝ := p - t / (s.card : ℝ)
      have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_iff₀ hcard_pos).mpr (by linarith))
      have hqp : q ≤ p := sub_le_self p (div_nonneg ht hcard_pos.le)
      have hq_mul : q * (s.card : ℝ) = (s.card : ℝ) * p - t := by
        dsimp only [q]
        field_simp [hcard_pos.ne']
      have hkl :=
        PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_le_le_exp_neg_card_mul_binaryKLDiv
          hIndep hMeas hBdd hp0 hp_lt1 hmean hq0 hqp
      rw [hq_mul] at hkl
      refine hkl.trans (Real.exp_le_exp.mpr ?_)
      have hsq := InformationTheory.sq_div_two_mul_le_binaryKLDiv_of_le_half hq0 hqp hp1
      have hmul := mul_le_mul_of_nonneg_left hsq hcard_pos.le
      have halg : (s.card : ℝ) * ((p - q) ^ 2 / (2 * p * (1 - p))) =
          t ^ 2 / (2 * (s.card : ℝ) * p * (1 - p)) := by
        dsimp only [q]
        field_simp [hcard_pos.ne', hp0.ne', h1p_pos.ne']
        ring
      rw [neg_div]
      linarith
    · have hae_nn : ∀ᵐ ω ∂μ, 0 ≤ ∑ i ∈ s, X i ω := by
        filter_upwards [(eventually_all_finset s).2 hBdd] with ω hω
        exact Finset.sum_nonneg fun i hi ↦ (hω i hi).1
      have hnull : μ {ω | ∑ i ∈ s, X i ω ≤ (s.card : ℝ) * p - t} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae_nn)
        simp only [Set.mem_ofPred_eq] at hω ⊢
        linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le

/-- **Okamoto upper-tail inequality for mutually independent `[0, 1]` sums**: if `(X i)` is
mutually independent on `(Ω, μ)`, each `X i` (`i ∈ s`) is a.e. measurable with `X i ω ∈ [0, 1]`
a.e., `1 / 2 ≤ p < 1`, `∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ s.card * p`, and `0 ≤ t`, then
`μ.real {ω | s.card * p + t ≤ ∑ i ∈ s, X i ω} ≤ exp (-(t ^ 2) / (2 * s.card * p * (1 - p)))`. -/
theorem measureReal_sum_ge_exp_okamoto (hIndep : iIndepFun X μ) {s : Finset ι} {p t : ℝ}
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hp0 : 1 / 2 ≤ p) (hp1 : p < 1)
    (hmean : ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ (s.card : ℝ) * p) (ht : 0 ≤ t) :
    μ.real {ω | (s.card : ℝ) * p + t ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(t ^ 2) / (2 * (s.card : ℝ) * p * (1 - p))) := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [measureReal_le_one]
  · have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hp_pos : 0 < p := by linarith
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
    set q : ℝ := p + t / (s.card : ℝ)
    have hq_mul : q * (s.card : ℝ) = (s.card : ℝ) * p + t := by
      dsimp only [q]
      field_simp [hcard_pos.ne']
    rcases le_or_gt t ((s.card : ℝ) * (1 - p)) with ht_le | ht_gt
    · have hpq : p ≤ q := le_add_of_nonneg_right (div_nonneg ht hcard_pos.le)
      have hq1 : q ≤ 1 := by
        dsimp only [q]
        have hdiv : t / (s.card : ℝ) ≤ 1 - p := (div_le_iff₀ hcard_pos).mpr (by linarith)
        linarith
      have hkl :=
        PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_neg_card_mul_binaryKLDiv
          hIndep hMeas hBdd hp_pos hp1 hmean hpq hq1
      rw [hq_mul] at hkl
      refine hkl.trans (Real.exp_le_exp.mpr ?_)
      have hsq := InformationTheory.sq_div_two_mul_le_binaryKLDiv_of_half_le hp0 hpq hq1
      have hmul := mul_le_mul_of_nonneg_left hsq hcard_pos.le
      have halg : (s.card : ℝ) * ((q - p) ^ 2 / (2 * p * (1 - p))) =
          t ^ 2 / (2 * (s.card : ℝ) * p * (1 - p)) := by
        dsimp only [q]
        field_simp [hcard_pos.ne', hp_pos.ne', h1p_pos.ne']
        ring
      rw [neg_div]
      linarith
    · have h1_lt_q : 1 < q := by
        dsimp only [q]
        have hdiv : 1 - p < t / (s.card : ℝ) := (lt_div_iff₀ hcard_pos).mpr (by linarith)
        linarith
      rw [← hq_mul]
      rw [PaperLib.ProbabilityTheory.measureReal_sum_ge_eq_zero_of_one_lt hs h1_lt_q
        fun i hi ↦ (hBdd i hi).mono fun _ hω ↦ hω.2]
      exact (Real.exp_pos _).le

end iIndepFun

section BinomialOkamoto

private lemma aemeasurable_cast_eval_pi_bernoulli (n : ℕ) (p : unitInterval) :
    ∀ i ∈ (Finset.univ : Finset (Fin n)),
      AEMeasurable (fun ω : Fin n → ℕ ↦ (ω i : ℝ))
        (Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) :=
  fun i _ ↦
    (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin n ↦ p) i).aemeasurable

private lemma ae_mem_Icc_cast_eval_pi_bernoulli (n : ℕ) (p : unitInterval) :
    ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∀ᵐ ω ∂(Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)),
        (ω i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦ by
  have hlaw := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin n ↦ p) i
  have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
    measurableSet_setOfPred.mp isClosed_Icc.measurableSet
  rw [hlaw.ae_iff hm, ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem p isClosed_Icc.measurableSet.compl
    (by simp) (by simp)

/-- **Okamoto's binomial lower-tail inequality**: for `n : ℕ`, `p : unitInterval` with
`(p : ℝ) ≤ 1 / 2`, and `0 ≤ t`,
`Bin(n, p).real {k : ℕ | (k : ℝ) ≤ n * p - t} ≤ exp (-(t ^ 2) / (2 * n * p * (1 - p)))`.
Handles `n = 0` and `p = 0` cleanly. -/
theorem binomial_real_le_sub_le_exp_okamoto (n : ℕ) (p : unitInterval) {t : ℝ}
    (hp : (p : ℝ) ≤ 1 / 2) (ht : 0 ≤ t) :
    Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (n : ℝ) * (p : ℝ) - t} ≤
      Real.exp (-(t ^ 2) / (2 * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) := by
  rcases (unitInterval.nonneg p).eq_or_lt with hp0 | hp_pos
  · rw [← hp0]
    simp only [mul_zero, zero_mul, div_zero, Real.exp_zero]
    exact measureReal_le_one
  · let μ : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)
    let X : Fin n → (Fin n → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
    have hIndep : iIndepFun X μ := by
      simpa [X, μ, Function.comp_def] using
        (iIndepFun_eval_pi_bernoulliMeasure (Fin n) p).comp
          (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
    have hmean : (Finset.univ : Finset (Fin n)).card * (p : ℝ) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, X i ω ∂μ := by
      have hcoord : ∀ i : Fin n, ∫ ω, X i ω ∂μ = (p : ℝ) := fun i ↦
        TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
          (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin n ↦ p) i)
      simp [hcoord]
    have hok := hIndep.measureReal_sum_le_exp_okamoto (aemeasurable_cast_eval_pi_bernoulli n p)
      (ae_mem_Icc_cast_eval_pi_bernoulli n p) hp_pos hp hmean ht
    have hsum : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, ω i) Bin(n, p) μ := by
      simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin n) p
    have hcast_eq : ∀ ω : Fin n → ℕ, ∑ i : Fin n, X i ω = ((∑ i : Fin n, ω i : ℕ) : ℝ) := by
      intro ω
      simp [X]
    have hpred : {ω : Fin n → ℕ | ∑ i : Fin n, X i ω ≤
          ((Finset.univ : Finset (Fin n)).card : ℝ) * (p : ℝ) - t} =
        {ω : Fin n → ℕ | ((∑ i : Fin n, ω i : ℕ) : ℝ) ≤ (n : ℝ) * (p : ℝ) - t} := by
      ext ω
      simp [hcast_eq ω, Finset.card_univ, Fintype.card_fin]
    rw [hpred, hsum.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) ≤ (n : ℝ) * (p : ℝ) - t)
      .of_discrete] at hok
    simpa [Finset.card_univ, Fintype.card_fin] using hok

/-- **Okamoto's binomial lower-tail inequality for `HasLaw X Bin(n, p) P`**. -/
theorem measureReal_le_sub_le_exp_okamoto_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {t : ℝ}
    (hX : HasLaw X Bin(n, p) P) (hp : (p : ℝ) ≤ 1 / 2) (ht : 0 ≤ t) :
    P.real {ω | (X ω : ℝ) ≤ (n : ℝ) * (p : ℝ) - t} ≤
      Real.exp (-(t ^ 2) / (2 * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) ≤ (n : ℝ) * (p : ℝ) - t) .of_discrete]
  exact binomial_real_le_sub_le_exp_okamoto n p hp ht

/-- **Okamoto's binomial upper-tail inequality**: for `n : ℕ`, `p : unitInterval` with
`1 / 2 ≤ (p : ℝ)`, and `0 ≤ t`,
`Bin(n, p).real {k : ℕ | n * p + t ≤ (k : ℝ)} ≤ exp (-(t ^ 2) / (2 * n * p * (1 - p)))`.
Handles `n = 0` and `p = 1` cleanly via failure-count complementation. -/
theorem binomial_real_ge_add_le_exp_okamoto (n : ℕ) (p : unitInterval) {t : ℝ}
    (hp : 1 / 2 ≤ (p : ℝ)) (ht : 0 ≤ t) :
    Bin(n, p).real {k : ℕ | (n : ℝ) * (p : ℝ) + t ≤ (k : ℝ)} ≤
      Real.exp (-(t ^ 2) / (2 * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) := by
  have hsub : HasLaw (fun k : ℕ ↦ n - k) Bin(n, unitInterval.symm p) Bin(n, p) :=
    (HasLaw.id (μ := Bin(n, p))).sub_binomial
  have hae : ∀ᵐ k ∂Bin(n, p), k ≤ n := ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, p)))
  have hcongr : ({k : ℕ | (n : ℝ) * (p : ℝ) + t ≤ (k : ℝ)} : Set ℕ) =ᵐ[Bin(n, p)]
      {k : ℕ | ((n - k : ℕ) : ℝ) ≤ (n : ℝ) * ((unitInterval.symm p : unitInterval) : ℝ) - t} := by
    filter_upwards [hae] with k hk
    simp only [Nat.cast_sub hk, unitInterval.coe_symm_eq]
    constructor <;> intro h <;> linarith
  have hp_symm : ((unitInterval.symm p : unitInterval) : ℝ) ≤ 1 / 2 := by
    rw [unitInterval.coe_symm_eq]
    linarith
  have hbound := measureReal_le_sub_le_exp_okamoto_of_hasLaw_binomial hsub hp_symm ht
  rw [measureReal_congr hcongr]
  refine hbound.trans_eq ?_
  rw [unitInterval.coe_symm_eq]
  congr 1
  ring

/-- **Okamoto's binomial upper-tail inequality for `HasLaw X Bin(n, p) P`**. -/
theorem measureReal_ge_add_le_exp_okamoto_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {t : ℝ}
    (hX : HasLaw X Bin(n, p) P) (hp : 1 / 2 ≤ (p : ℝ)) (ht : 0 ≤ t) :
    P.real {ω | (n : ℝ) * (p : ℝ) + t ≤ (X ω : ℝ)} ≤
      Real.exp (-(t ^ 2) / (2 * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (n : ℝ) * (p : ℝ) + t ≤ (k : ℝ)) .of_discrete]
  exact binomial_real_ge_add_le_exp_okamoto n p hp ht

/-- **Okamoto's binomial lower-tail inequality for `HasLaw Y Bin(ℝ, n, p) P`**. -/
theorem measureReal_le_sub_le_exp_okamoto_of_hasLaw_map_cast_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ}
    {n : ℕ} {p : unitInterval} {t : ℝ}
    (hY : HasLaw Y Bin(ℝ, n, p) P) (hp : (p : ℝ) ≤ 1 / 2) (ht : 0 ≤ t) :
    P.real {ω | Y ω ≤ (n : ℝ) * (p : ℝ) - t} ≤
      Real.exp (-(t ^ 2) / (2 * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) := by
  rw [hY.measureReal_eq (p := fun x : ℝ ↦ x ≤ (n : ℝ) * (p : ℝ) - t) measurableSet_Iic,
    show {x : ℝ | x ≤ (n : ℝ) * (p : ℝ) - t} = Set.Iic ((n : ℝ) * (p : ℝ) - t) from rfl,
    map_measureReal_apply .of_discrete measurableSet_Iic]
  exact binomial_real_le_sub_le_exp_okamoto n p hp ht

/-- **Okamoto's binomial upper-tail inequality for `HasLaw Y Bin(ℝ, n, p) P`**. -/
theorem measureReal_ge_add_le_exp_okamoto_of_hasLaw_map_cast_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ}
    {n : ℕ} {p : unitInterval} {t : ℝ}
    (hY : HasLaw Y Bin(ℝ, n, p) P) (hp : 1 / 2 ≤ (p : ℝ)) (ht : 0 ≤ t) :
    P.real {ω | (n : ℝ) * (p : ℝ) + t ≤ Y ω} ≤
      Real.exp (-(t ^ 2) / (2 * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) := by
  rw [hY.measureReal_eq (p := fun x : ℝ ↦ (n : ℝ) * (p : ℝ) + t ≤ x) measurableSet_Ici,
    show {x : ℝ | (n : ℝ) * (p : ℝ) + t ≤ x} = Set.Ici ((n : ℝ) * (p : ℝ) + t) from rfl,
    map_measureReal_apply .of_discrete measurableSet_Ici]
  exact binomial_real_ge_add_le_exp_okamoto n p hp ht

end BinomialOkamoto

/-! ### Non-vacuity, Hoeffding comparison, and sharpness witnesses -/

section Witnesses

private lemma binomial_four_quarter_le_zero_eq (p : unitInterval) (hp : (p : ℝ) = 1 / 4) :
    Bin(4, p).real {k : ℕ | (k : ℝ) ≤ (4 : ℝ) * (p : ℝ) - 1} = 81 / 256 := by
  have hset : ({k : ℕ | (k : ℝ) ≤ (4 : ℝ) * (p : ℝ) - 1} : Set ℕ) = ({0} : Set ℕ) := by
    ext k
    simp only [Set.mem_singleton_iff, hp]
    constructor
    · intro h
      change (k : ℝ) ≤ 4 * (1 / 4 : ℝ) - 1 at h
      have h0 : (k : ℝ) ≤ 0 := by linarith
      exact_mod_cast le_antisymm h0 (Nat.cast_nonneg k)
    · intro h
      subst h
      norm_num
  rw [hset, binomial_real_zero, hp]
  norm_num

/-- **Non-vacuity and strict Hoeffding-improvement witness**: on `Bin(4, 1 / 4)` at `t = 1` (and
symmetrically on `Bin(4, 3 / 4)` at `t = 1`), the exact tail probability is `81 / 256 > 0` and
Okamoto's bound `exp (-2 / 3)` strictly improves Hoeffding's bound `exp (-2 * 1 ^ 2 / 4)`. -/
theorem binomial_okamoto_strictly_lt_hoeffding_witness :
    ∃ (p₁ p₂ : unitInterval),
      (p₁ : ℝ) = 1 / 4 ∧ (p₂ : ℝ) = 3 / 4 ∧
      Bin(4, p₁).real {k : ℕ | (k : ℝ) ≤ (4 : ℝ) * (p₁ : ℝ) - 1} = 81 / 256 ∧
      (0 : ℝ) < 81 / 256 ∧
      Bin(4, p₁).real {k : ℕ | (k : ℝ) ≤ (4 : ℝ) * (p₁ : ℝ) - 1} ≤
        Real.exp (-(1 : ℝ) ^ 2 / (2 * (4 : ℝ) * (p₁ : ℝ) * (1 - (p₁ : ℝ)))) ∧
      Real.exp (-(1 : ℝ) ^ 2 / (2 * (4 : ℝ) * (p₁ : ℝ) * (1 - (p₁ : ℝ)))) <
        Real.exp (-2 * (1 : ℝ) ^ 2 / 4) ∧
      Bin(4, p₂).real {k : ℕ | (4 : ℝ) * (p₂ : ℝ) + 1 ≤ (k : ℝ)} = 81 / 256 ∧
      Bin(4, p₂).real {k : ℕ | (4 : ℝ) * (p₂ : ℝ) + 1 ≤ (k : ℝ)} ≤
        Real.exp (-(1 : ℝ) ^ 2 / (2 * (4 : ℝ) * (p₂ : ℝ) * (1 - (p₂ : ℝ)))) ∧
      Real.exp (-(1 : ℝ) ^ 2 / (2 * (4 : ℝ) * (p₂ : ℝ) * (1 - (p₂ : ℝ)))) <
        Real.exp (-2 * (1 : ℝ) ^ 2 / 4) := by
  let p₁ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let p₂ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  have hp₁ : (p₁ : ℝ) = 1 / 4 := rfl
  have hp₂ : (p₂ : ℝ) = 3 / 4 := rfl
  have hlow_eq : Bin(4, p₁).real {k : ℕ | (k : ℝ) ≤ (4 : ℝ) * (p₁ : ℝ) - 1} = 81 / 256 :=
    binomial_four_quarter_le_zero_eq p₁ hp₁
  have hlow_ok := binomial_real_le_sub_le_exp_okamoto 4 p₁ (t := 1)
    (by rw [hp₁]; norm_num) zero_le_one
  have hup_eq : Bin(4, p₂).real {k : ℕ | (4 : ℝ) * (p₂ : ℝ) + 1 ≤ (k : ℝ)} = 81 / 256 := by
    have hae : ∀ᵐ k ∂Bin(4, p₂), k ≤ 4 := ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(4, p₂)))
    have hcongr : ({k : ℕ | (4 : ℝ) * (p₂ : ℝ) + 1 ≤ (k : ℝ)} : Set ℕ) =ᵐ[Bin(4, p₂)]
        ({4} : Set ℕ) := by
      filter_upwards [hae] with k hk
      simp only [Set.mem_singleton_iff, hp₂]
      constructor
      · intro h
        have hk4 : 4 ≤ k := by exact_mod_cast (by linarith : (4 : ℝ) ≤ (k : ℝ))
        omega
      · intro h
        subst h
        norm_num
    rw [measureReal_congr hcongr, binomial_real_self, hp₂]
    norm_num
  have hup_ok := binomial_real_ge_add_le_exp_okamoto 4 p₂ (t := 1)
    (by rw [hp₂]; norm_num) zero_le_one
  have hhoeff1 :
      Real.exp (-(1 : ℝ) ^ 2 / (2 * (4 : ℝ) * (p₁ : ℝ) * (1 - (p₁ : ℝ)))) <
        Real.exp (-2 * (1 : ℝ) ^ 2 / 4) := by
    rw [Real.exp_lt_exp, hp₁]
    norm_num
  have hhoeff2 :
      Real.exp (-(1 : ℝ) ^ 2 / (2 * (4 : ℝ) * (p₂ : ℝ) * (1 - (p₂ : ℝ)))) <
        Real.exp (-2 * (1 : ℝ) ^ 2 / 4) := by
    rw [Real.exp_lt_exp, hp₂]
    norm_num
  exact ⟨p₁, p₂, hp₁, hp₂, hlow_eq, by norm_num, hlow_ok, hhoeff1, hup_eq, hup_ok, hhoeff2⟩

/-- **Hypothesis-sharpness witness for `p ≤ 1 / 2`**: at `p = 1 / 4 < 1 / 2` and `q = 1`
(equivalently `n = 1`, `t = 3 / 4` on the upper tail), both the quadratic KL bound and Okamoto's
exponential bound strictly reverse. -/
theorem okamoto_hypothesis_sharpness_witness :
    ∃ p : unitInterval, (p : ℝ) = 1 / 4 ∧
      InformationTheory.binaryKLDiv 1 (p : ℝ) <
        (1 - (p : ℝ)) ^ 2 / (2 * (p : ℝ) * (1 - (p : ℝ))) ∧
      Real.exp (-(3 / 4 : ℝ) ^ 2 / (2 * (1 : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) <
        Bin(1, p).real {k : ℕ | (1 : ℝ) * (p : ℝ) + 3 / 4 ≤ (k : ℝ)} := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hp : (p : ℝ) = 1 / 4 := rfl
  have hexp3 : (16 : ℝ) < Real.exp 3 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have h4_lt : (4 : ℝ) < Real.exp (3 / 2) := by
    have hsq : (4 : ℝ) ^ 2 < Real.exp (3 / 2) ^ 2 := by
      have hpow : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by
        rw [← exp_natCast_mul]
        congr 1
        norm_num
      rw [hpow]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le hsq
  have hkl_lt : InformationTheory.binaryKLDiv 1 (p : ℝ) <
      (1 - (p : ℝ)) ^ 2 / (2 * (p : ℝ) * (1 - (p : ℝ))) := by
    rw [InformationTheory.binaryKLDiv_one_left, hp]
    have hval : (1 - (1 / 4 : ℝ)) ^ 2 / (2 * (1 / 4) * (1 - 1 / 4)) = 3 / 2 := by norm_num
    rw [hval, ← Real.log_inv, show ((1 / 4 : ℝ)⁻¹) = 4 by norm_num, Real.log_lt_iff_lt_exp
      (by norm_num)]
    exact h4_lt
  have hbin_eq : Bin(1, p).real {k : ℕ | (1 : ℝ) * (p : ℝ) + 3 / 4 ≤ (k : ℝ)} = 1 / 4 := by
    have hae : ∀ᵐ k ∂Bin(1, p), k ≤ 1 := ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(1, p)))
    have hcongr : ({k : ℕ | (1 : ℝ) * (p : ℝ) + 3 / 4 ≤ (k : ℝ)} : Set ℕ) =ᵐ[Bin(1, p)]
        ({1} : Set ℕ) := by
      filter_upwards [hae] with k hk
      simp only [Set.mem_singleton_iff, hp]
      constructor
      · intro h
        have hk1 : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
        omega
      · intro h
        subst h
        norm_num
    rw [measureReal_congr hcongr, binomial_real_self, hp]
    norm_num
  have hbin_lt : Real.exp (-(3 / 4 : ℝ) ^ 2 / (2 * (1 : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) <
      Bin(1, p).real {k : ℕ | (1 : ℝ) * (p : ℝ) + 3 / 4 ≤ (k : ℝ)} := by
    rw [hbin_eq, hp]
    have hval : -(3 / 4 : ℝ) ^ 2 / (2 * 1 * (1 / 4) * (1 - 1 / 4)) = -(3 / 2 : ℝ) := by norm_num
    rw [hval, Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  exact ⟨p, hp, hkl_lt, hbin_lt⟩

/-- **Active `[Nontrivial]` `iIndepFun` Okamoto witness**: on `Fin 4 → ℕ` equipped with
`μ = Measure.pi fun _ : Fin 4 ↦ Ber((1 : ℕ), 0, 1 / 4)` and coordinates `X i ω = (ω i : ℝ)`, the
hypotheses of `iIndepFun.measureReal_sum_le_exp_okamoto` hold with mean `1`, the lower tail at
`t = 1` achieves positive mass `81 / 256 ≤ exp (-2 / 3) < exp (-1 / 2) < 1`, and the sum has
binomial law `Bin(4, 1 / 4)`. -/
theorem exists_nontrivial_okamoto_witness :
    ∃ (p : unitInterval),
      let μ : Measure (Fin 4 → ℕ) := Measure.pi fun _ : Fin 4 ↦ Ber((1 : ℕ), 0, p)
      let X : Fin 4 → (Fin 4 → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
      Nontrivial (Fin 4 → ℕ) ∧
        iIndepFun X μ ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 4)), AEMeasurable (X i) μ) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 4)), ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) ∧
        (p : ℝ) = 1 / 4 ∧
        (∑ i ∈ (Finset.univ : Finset (Fin 4)), ∫ ω, X i ω ∂μ) = (4 : ℝ) * (p : ℝ) ∧
        HasLaw (fun ω : Fin 4 → ℕ ↦ ∑ i : Fin 4, ω i) Bin(4, p) μ ∧
        μ.real {ω | ∑ i : Fin 4, X i ω ≤ (4 : ℝ) * (p : ℝ) - 1} = 81 / 256 ∧
        0 < μ.real {ω | ∑ i : Fin 4, X i ω ≤ (4 : ℝ) * (p : ℝ) - 1} ∧
        μ.real {ω | ∑ i : Fin 4, X i ω ≤ (4 : ℝ) * (p : ℝ) - 1} ≤
          Real.exp (-(1 : ℝ) ^ 2 / (2 * (4 : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) ∧
        Real.exp (-(1 : ℝ) ^ 2 / (2 * (4 : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) <
          Real.exp (-2 * (1 : ℝ) ^ 2 / 4) ∧
        Real.exp (-2 * (1 : ℝ) ^ 2 / 4) < 1 := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let μ : Measure (Fin 4 → ℕ) := Measure.pi fun _ : Fin 4 ↦ Ber((1 : ℕ), 0, p)
  let X : Fin 4 → (Fin 4 → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
  have hp_val : (p : ℝ) = 1 / 4 := rfl
  have hindep : iIndepFun X μ := by
    simpa [X, μ, Function.comp_def] using
      (iIndepFun_eval_pi_bernoulliMeasure (Fin 4) p).comp
        (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hmeas := aemeasurable_cast_eval_pi_bernoulli 4 p
  have hbdd := ae_mem_Icc_cast_eval_pi_bernoulli 4 p
  have hmean : (∑ i ∈ (Finset.univ : Finset (Fin 4)), ∫ ω, X i ω ∂μ) = (4 : ℝ) * (p : ℝ) := by
    have hcoord : ∀ i : Fin 4, ∫ ω, X i ω ∂μ = (p : ℝ) := fun i ↦
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
        (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin 4 ↦ p) i)
    simp [hcoord]
  have hsum_law : HasLaw (fun ω : Fin 4 → ℕ ↦ ∑ i : Fin 4, ω i) Bin(4, p) μ := by
    simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin 4) p
  have htail_eq : μ.real {ω | ∑ i : Fin 4, X i ω ≤ (4 : ℝ) * (p : ℝ) - 1} = 81 / 256 := by
    have hpred : {ω : Fin 4 → ℕ | ∑ i : Fin 4, X i ω ≤ (4 : ℝ) * (p : ℝ) - 1} =
        {ω : Fin 4 → ℕ | ((∑ i : Fin 4, ω i : ℕ) : ℝ) ≤ (4 : ℝ) * (p : ℝ) - 1} := by
      ext ω
      simp [X]
    rw [hpred, hsum_law.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) ≤ (4 : ℝ) * (p : ℝ) - 1)
      .of_discrete]
    exact binomial_four_quarter_le_zero_eq p hp_val
  have hok_bound := hindep.measureReal_sum_le_exp_okamoto (s := Finset.univ)
    (p := (p : ℝ)) (t := 1) hmeas hbdd (by rw [hp_val]; norm_num)
    (by rw [hp_val]; norm_num) (by simpa [Finset.card_fin] using hmean.ge) zero_le_one
  have hhoeff :
      Real.exp (-(1 : ℝ) ^ 2 / (2 * (4 : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) <
        Real.exp (-2 * (1 : ℝ) ^ 2 / 4) := by
    rw [Real.exp_lt_exp, hp_val]
    norm_num
  have hlt1 : Real.exp (-2 * (1 : ℝ) ^ 2 / 4) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  refine ⟨p, inferInstance, hindep, hmeas, hbdd, hp_val, hmean, hsum_law, htail_eq,
    by rw [htail_eq]; norm_num, ?_, hhoeff, hlt1⟩
  simpa [Finset.card_fin] using hok_bound

end Witnesses

end ProbabilityTheory
