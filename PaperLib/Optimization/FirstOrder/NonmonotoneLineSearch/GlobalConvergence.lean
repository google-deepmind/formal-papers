/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import PaperLib.Optimization.FirstOrder.NonmonotoneLineSearch.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Global Convergence of Smooth Nonmonotone Armijo Line Search

Interval representation of truncated window maxima and finite-dimensional $C^1$ global convergence
for unconstrained steepest-descent methods with nonmonotone memory, following
Grippo–Lampariello–Lucidi (*SIAM J. Numer. Anal.* 23(4), 1986, 707–716) and Raydan
(*SIAM J. Optim.* 7(1), 1997, 26–33).

## Main declarations

- **Window-envelope properties**: `PaperLib.Optimization.windowMax_eq_sup'_Icc`,
  `PaperLib.Optimization.le_windowMax_of_mem`,
  `PaperLib.Optimization.windowMax_le_iff_forall_Icc`,
  `PaperLib.Optimization.exists_mem_Icc_eq_windowMax`,
  `PaperLib.Optimization.antitone_windowMax`,
  `PaperLib.Optimization.mem_sublevelSet_of_le_windowMax`.
- **Global convergence**: `PaperLib.Optimization.tendsto_norm_gradient_zero_of_tendsto_mul_sq`,
  `PaperLib.Optimization.tendsto_norm_gradient_zero_of_nonmonotoneArmijo`,
  `PaperLib.Optimization.tendsto_norm_gradient_zero_of_windowMaxArmijo`,
  `PaperLib.Optimization.tendsto_norm_gradient_zero_of_delayedRefArmijo`,
  `PaperLib.Optimization.exists_norm_gradient_le_mul_of_nonmonotoneArmijo`.
- **Witnesses**: `PaperLib.Optimization.not_tendsto_gradient_zero_neg_id` (plus private positive
  witness).

## References

- L. Grippo, F. Lampariello, and S. Lucidi, "A nonmonotone line search technique for Newton's
  method", *SIAM J. Numer. Anal.* 23(4), 1986, 707–716, DOI: 10.1137/0723046.
- M. Raydan, "The Barzilai and Borwein gradient method for the large scale unconstrained
  minimization problem", *SIAM J. Optim.* 7(1), 1997, 26–33, DOI: 10.1137/S1052623494266365.
* Giulia Ferrandi, Michiel E. Hochstenbach, *Limited memory gradient methods for unconstrained
  optimization*, arXiv:2308.15145 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Optimization
open scoped ContDiff Gradient InnerProductSpace Topology

namespace PaperLib.Optimization

section WindowEnvelope

/-! ### 1. Interval representation and envelope monotonicity of `windowMax` -/

variable {E : Type*}

/-- Equivalence of `PaperLib.Optimization.windowMax f x M k` with the supremum of `f ∘ x` over the
forward index interval `Finset.Icc (k - M) k`. -/
theorem windowMax_eq_sup'_Icc (f : E → ℝ) (x : ℕ → E) (M k : ℕ) :
    windowMax f x M k =
      (Finset.Icc (k - M) k).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le k M))
        (fun j ↦ f (x j)) := by
  refine le_antisymm (windowMax_le_iff.mpr fun j hj ↦ ?_) (Finset.sup'_le _ _ fun i hi ↦ ?_)
  · exact Finset.le_sup' (f := fun i ↦ f (x i)) (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le k j⟩)
  · rw [Finset.mem_Icc] at hi
    have hsub : k - (k - i) = i := by omega
    rw [← hsub]
    exact le_windowMax_of_le f x (by omega)

/-- Any iterate index `j` in the window `k - M ≤ j ≤ k` satisfies `f (x j) ≤ windowMax f x M k`. -/
theorem le_windowMax_of_mem {f : E → ℝ} {x : ℕ → E} {j k M : ℕ}
    (hj1 : k - M ≤ j) (hj2 : j ≤ k) :
    f (x j) ≤ windowMax f x M k := by
  rw [windowMax_eq_sup'_Icc]
  exact Finset.le_sup' (f := fun i ↦ f (x i)) (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)

/-- Forward-index upper-bound characterization of `windowMax f x M k` over `k - M ≤ j ≤ k`. -/
theorem windowMax_le_iff_forall_Icc {f : E → ℝ} {x : ℕ → E} {M k : ℕ} {b : ℝ} :
    windowMax f x M k ≤ b ↔ ∀ j, k - M ≤ j → j ≤ k → f (x j) ≤ b := by
  rw [windowMax_eq_sup'_Icc, Finset.sup'_le_iff]
  simp only [Finset.mem_Icc, and_imp]

/-- Attainment of `windowMax f x M k` at some iterate index `m ∈ Finset.Icc (k - M) k`. -/
theorem exists_mem_Icc_eq_windowMax (f : E → ℝ) (x : ℕ → E) (M k : ℕ) :
    ∃ m ∈ Finset.Icc (k - M) k, f (x m) = windowMax f x M k := by
  rw [windowMax_eq_sup'_Icc]
  obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_sup'
    (Finset.nonempty_Icc.mpr (Nat.sub_le k M)) (fun j ↦ f (x j))
  exact ⟨m, hm, heq.symm⟩

/-- **Envelope monotonicity**: whenever `f (x (k + 1)) ≤ windowMax f x M k` for every `k`, the
window-maximum sequence `k ↦ windowMax f x M k` is nonincreasing. -/
theorem antitone_windowMax {f : E → ℝ} {x : ℕ → E} {M : ℕ}
    (hstep : ∀ k, f (x (k + 1)) ≤ windowMax f x M k) :
    Antitone (windowMax f x M) :=
  antitone_nat_of_succ_le fun k ↦ (windowMax_succ_le f x M k).trans (max_le le_rfl (hstep k))

/-- **Initial sublevel-set invariance**: whenever `f (x (k + 1)) ≤ windowMax f x M k` for every
`k`, every iterate `x k` remains inside `sublevelSet f (x 0)`. -/
theorem mem_sublevelSet_of_le_windowMax {f : E → ℝ} {x : ℕ → E} {M : ℕ}
    (hstep : ∀ k, f (x (k + 1)) ≤ windowMax f x M k) (k : ℕ) :
    x k ∈ sublevelSet f (x 0) := by
  rw [mem_sublevelSet_iff]
  calc f (x k) ≤ windowMax f x M k := le_windowMax_self f x M k
    _ ≤ windowMax f x M 0 := antitone_windowMax hstep (Nat.zero_le k)
    _ = f (x 0) := windowMax_zero_right f x M

end WindowEnvelope

section GlobalConvergenceHelpers

private lemma exists_strictMono_of_forall_exists_ge {P : ℕ → Prop}
    (h : ∀ N, ∃ n ≥ N, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, P (φ j) := by
  classical
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (h 0))
    (fun _ prev ↦ Classical.choose (h (prev + 1)))
  refine ⟨φ, strictMono_nat_of_lt_succ fun j ↦ ?_, fun j ↦ ?_⟩
  · exact (Classical.choose_spec (h (φ j + 1))).1
  · cases j with
    | zero => exact (Classical.choose_spec (h 0)).2
    | succ j => exact (Classical.choose_spec (h (φ j + 1))).2

private lemma continuous_gradient_of_contDiff_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun x ↦ ∇ f x) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private lemma tendsto_sub_zero_of_uniformContinuousOn {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ} {K : Set E} (huc : UniformContinuousOn f K) {y z : ℕ → E}
    (hy : ∀ k, y k ∈ K) (hz : ∀ k, z k ∈ K)
    (hdist : Tendsto (fun k ↦ ‖y k - z k‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ f (y k) - f (z k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hdist ⊢
  rw [Metric.uniformContinuousOn_iff] at huc
  intro ε hε
  obtain ⟨δ, hδ, hK⟩ := huc ε hε
  obtain ⟨N, hN⟩ := hdist δ hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hd : dist (y k) (z k) < δ := by simpa [dist_eq_norm] using hN k hk
  simpa [Real.dist_eq] using hK (y k) (hy k) (z k) (hz k) hd

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι)
    {g : ι → ℕ → ℝ} (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, g i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : Tendsto (g a) atTop (𝓝 0) := hg a (Finset.mem_insert_self a s)
    have hs0 : Tendsto (fun k ↦ ∑ i ∈ s, g i k) atTop (𝓝 0) :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hadd : Tendsto (fun k ↦ g a k + ∑ i ∈ s, g i k) atTop (𝓝 (0 + 0)) := ha0.add hs0
    rw [add_zero] at hadd
    exact hadd.congr fun k ↦ (Finset.sum_insert ha).symm

end GlobalConvergenceHelpers

section GlobalConvergence

/-! ### 2. Grippo–Lampariello–Lucidi and Raydan global convergence theorem -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Backtracking subsequence gradient-vanishing lemma**: along any sub-index sequence `p : ℕ → ℕ`
contained in a bounded initial sublevel set `sublevelSet f (x 0)`, if `f` is `C¹` and the
step-decrease products `ν (p n) * ‖∇ f (x (p n))‖ ^ 2` tend to `0` under backtracking from trial
steps bounded below by `βMin > 0`, then `‖∇ f (x (p n))‖ → 0`. -/
theorem tendsto_norm_gradient_zero_of_tendsto_mul_sq {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {x : ℕ → E} {fRef ν ν₀ : ℕ → ℝ} {r p : ℕ → ℕ} {c σ βMin : ℝ}
    (hc1 : c < 1) (hσ0 : 0 < σ) (hβ0 : 0 < βMin)
    (hbdd : Bornology.IsBounded (sublevelSet f (x 0)))
    (hmem : ∀ n, x (p n) ∈ sublevelSet f (x 0))
    (href_lo : ∀ k, f (x k) ≤ fRef k)
    (hν₀ : ∀ k, βMin ≤ ν₀ k)
    (hν : ∀ k, ν k = σ ^ (r k) * ν₀ k)
    (hback : ∀ k, 0 < r k →
      fRef k - c * (σ ^ (r k - 1) * ν₀ k) * ‖∇ f (x k)‖ ^ 2 <
        f (x k - (σ ^ (r k - 1) * ν₀ k) • ∇ f (x k)))
    (htend : Tendsto (fun n ↦ ν (p n) * ‖∇ f (x (p n))‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖∇ f (x (p n))‖) atTop (𝓝 0) := by
  by_contra hnot
  have hfreq : ∃ ε > 0, ∀ N, ∃ n ≥ N, ε ≤ ‖∇ f (x (p n))‖ := by
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hN⟩ := hnot
    refine ⟨ε, hε, fun N ↦ ?_⟩
    obtain ⟨n, hn, hdist⟩ := hN N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact ⟨n, hn, hdist⟩
  obtain ⟨ε, hε, hN⟩ := hfreq
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := exists_strictMono_of_forall_exists_ge hN
  let q : ℕ → ℕ := fun j ↦ p (φ j)
  have hν_nonneg : ∀ k, 0 ≤ ν k := fun k ↦ by
    rw [hν k]; exact mul_nonneg (pow_nonneg hσ0.le _) (hβ0.le.trans (hν₀ k))
  have hν_q : Tendsto (fun j ↦ ν (q j)) atTop (𝓝 0) := by
    have hprod_q : Tendsto (fun j ↦ ν (q j) * ‖∇ f (x (q j))‖ ^ 2) atTop (𝓝 0) :=
      htend.comp hφ_mono.tendsto_atTop
    have hdiv : Tendsto (fun j ↦ ν (q j) * ‖∇ f (x (q j))‖ ^ 2 / ε ^ 2) atTop (𝓝 0) := by
      simpa only [zero_div] using hprod_q.div_const (ε ^ 2)
    refine squeeze_zero (fun j ↦ hν_nonneg (q j)) (fun j ↦ ?_) hdiv
    rw [le_div_iff₀ (sq_pos_of_pos hε)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le (hφ_ge j) 2) (hν_nonneg (q j))
  have hK : IsCompact (sublevelSet f (x 0)) :=
    isCompact_sublevelSet_of_isBounded_of_continuous hf.continuous hbdd
  obtain ⟨xStar, _, ψ, hψ_mono, hx_ψ⟩ := hK.tendsto_subseq fun j ↦ hmem (φ j)
  have hν_ψ : Tendsto (fun i ↦ ν (q (ψ i))) atTop (𝓝 0) := hν_q.comp hψ_mono.tendsto_atTop
  obtain ⟨I₀, hI₀⟩ := (hν_ψ.eventually (gt_mem_nhds hβ0)).exists_forall_of_atTop
  let w : ℕ → ℕ := fun i ↦ q (ψ (i + I₀))
  have hx_w : Tendsto (fun i ↦ x (w i)) atTop (𝓝 xStar) := hx_ψ.comp (tendsto_add_atTop_nat I₀)
  have hν_w : Tendsto (fun i ↦ ν (w i)) atTop (𝓝 0) := hν_ψ.comp (tendsto_add_atTop_nat I₀)
  have hr_pos : ∀ i, 0 < r (w i) := fun i ↦ by
    by_contra hr0
    have hr_eq : r (w i) = 0 := Nat.eq_zero_of_not_pos hr0
    have hlt : ν (w i) < βMin := hI₀ (i + I₀) (Nat.le_add_left I₀ i)
    have hge : βMin ≤ ν (w i) := by rw [hν (w i), hr_eq, pow_zero, one_mul]; exact hν₀ (w i)
    linarith
  let αPrev : ℕ → ℝ := fun i ↦ σ ^ (r (w i) - 1) * ν₀ (w i)
  have hαPrev_eq : ∀ i, αPrev i = ν (w i) / σ := fun i ↦ by
    have hr1 : r (w i) - 1 + 1 = r (w i) := Nat.sub_add_cancel (hr_pos i)
    rw [hν (w i), ← hr1, pow_succ', mul_assoc, mul_div_cancel_left₀ _ hσ0.ne']
  have hαPrev_pos : ∀ i, 0 < αPrev i := fun i ↦
    mul_pos (pow_pos hσ0 _) (hβ0.trans_le (hν₀ (w i)))
  have hαPrev_zero : Tendsto αPrev atTop (𝓝 0) := by
    simpa only [zero_div] using (hν_w.div_const σ).congr fun i ↦ (hαPrev_eq i).symm
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hmvt : ∀ i, ∃ t ∈ Ioo 0 (αPrev i),
      ⟪∇ f (x (w i) - t • ∇ f (x (w i))), ∇ f (x (w i))⟫_ℝ <
        c * ‖∇ f (x (w i))‖ ^ 2 := fun i ↦ by
    let g : ℝ → ℝ := fun t ↦ f (x (w i) - t • ∇ f (x (w i)))
    have hg_deriv : ∀ t, HasDerivAt g
        ⟪∇ f (x (w i) - t • ∇ f (x (w i))), -∇ f (x (w i))⟫_ℝ t := fun t ↦ by
      have hd := hasDerivAt_line_eq_inner_gradient (x := x (w i)) (d := -∇ f (x (w i))) (t := t)
        (hdiff (x (w i) + t • (-∇ f (x (w i)))))
      simpa only [g, smul_neg, ← sub_eq_add_neg] using hd
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope g _ (hαPrev_pos i)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
    have hrej : -c * αPrev i * ‖∇ f (x (w i))‖ ^ 2 < g (αPrev i) - g 0 := by
      have hb := hback (w i) (hr_pos i); have hlo := href_lo (w i)
      dsimp only [g]; simp only [zero_smul, sub_zero]; linarith
    have hdiv_lt : -c * ‖∇ f (x (w i))‖ ^ 2 < (g (αPrev i) - g 0) / αPrev i :=
      (lt_div_iff₀ (hαPrev_pos i)).mpr (by linarith)
    rw [sub_zero] at hslope
    rw [← hslope, inner_neg_right] at hdiv_lt
    exact ⟨t, ht, by linarith⟩
  classical
  let t : ℕ → ℝ := fun i ↦ Classical.choose (hmvt i)
  have ht_mem : ∀ i, t i ∈ Ioo 0 (αPrev i) := fun i ↦ (Classical.choose_spec (hmvt i)).1
  have ht_ineq : ∀ i, ⟪∇ f (x (w i) - t i • ∇ f (x (w i))), ∇ f (x (w i))⟫_ℝ <
      c * ‖∇ f (x (w i))‖ ^ 2 := fun i ↦ (Classical.choose_spec (hmvt i)).2
  have ht_zero : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun i ↦ (ht_mem i).1.le) (fun i ↦ (ht_mem i).2.le) hαPrev_zero
  have hgrad_cont : Continuous (fun z ↦ ∇ f z) := continuous_gradient_of_contDiff_one hf
  have hgrad_w : Tendsto (fun i ↦ ∇ f (x (w i))) atTop (𝓝 (∇ f xStar)) :=
    hgrad_cont.continuousAt.tendsto.comp hx_w
  have hy_w : Tendsto (fun i ↦ x (w i) - t i • ∇ f (x (w i))) atTop (𝓝 xStar) := by
    simpa only [zero_smul, sub_zero] using hx_w.sub (ht_zero.smul hgrad_w)
  have hgrad_y : Tendsto (fun i ↦ ∇ f (x (w i) - t i • ∇ f (x (w i)))) atTop (𝓝 (∇ f xStar)) :=
    hgrad_cont.continuousAt.tendsto.comp hy_w
  have hlhs_lim : Tendsto
      (fun i ↦ ⟪∇ f (x (w i) - t i • ∇ f (x (w i))), ∇ f (x (w i))⟫_ℝ)
      atTop (𝓝 (‖∇ f xStar‖ ^ 2)) := by
    simpa only [real_inner_self_eq_norm_sq] using Filter.Tendsto.inner (𝕜 := ℝ) hgrad_y hgrad_w
  have hrhs_lim : Tendsto (fun i ↦ c * ‖∇ f (x (w i))‖ ^ 2) atTop (𝓝 (c * ‖∇ f xStar‖ ^ 2)) :=
    (hgrad_w.norm.pow 2).const_mul c
  have hstar_le : ‖∇ f xStar‖ ^ 2 ≤ c * ‖∇ f xStar‖ ^ 2 :=
    le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall fun i ↦ (ht_ineq i).le)
  have hstar_sq_pos : 0 < ‖∇ f xStar‖ ^ 2 :=
    sq_pos_of_pos (hε.trans_le (ge_of_tendsto' hgrad_w.norm fun i ↦ hφ_ge (ψ (i + I₀))))
  nlinarith

/-- **Grippo–Lampariello–Lucidi / Raydan global convergence theorem**: in a finite-dimensional real
Hilbert space, suppose `f` is `C¹` with bounded initial sublevel set `sublevelSet f (x 0)`, and the
steepest-descent sequence `x (k + 1) = x k - ν k • ∇ f (x k)` uses backtracking steps
`ν k = σ ^ (r k) * ν₀ k` (`ν₀ k ∈ [βMin, βMax]`, `0 < βMin ≤ βMax`, `0 < c < 1`, `0 < σ < 1`)
against any nonmonotone reference sequence `fRef` satisfying
`f (x k) ≤ fRef k ≤ windowMax f x M k`. Then `‖∇ f (x k)‖ → 0` as `k → ∞`. -/
theorem tendsto_norm_gradient_zero_of_nonmonotoneArmijo {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {x : ℕ → E} {fRef ν ν₀ : ℕ → ℝ} {r : ℕ → ℕ} {M : ℕ} {c σ βMin βMax : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ0 : 0 < βMin) (hβ : βMin ≤ βMax)
    (hbdd : Bornology.IsBounded (sublevelSet f (x 0)))
    (hstep : ∀ k, x (k + 1) = x k - ν k • ∇ f (x k))
    (href_lo : ∀ k, f (x k) ≤ fRef k)
    (href_hi : ∀ k, fRef k ≤ windowMax f x M k)
    (hν₀ : ∀ k, ν₀ k ∈ Set.Icc βMin βMax)
    (hν : ∀ k, ν k = σ ^ (r k) * ν₀ k)
    (harm : ∀ k, f (x (k + 1)) ≤ fRef k - c * ν k * ‖∇ f (x k)‖ ^ 2)
    (hback : ∀ k, 0 < r k →
      fRef k - c * (σ ^ (r k - 1) * ν₀ k) * ‖∇ f (x k)‖ ^ 2 <
        f (x k - (σ ^ (r k - 1) * ν₀ k) • ∇ f (x k))) :
    Tendsto (fun k ↦ ‖∇ f (x k)‖) atTop (𝓝 0) := by
  have hβMax_nn : 0 ≤ βMax := (hβ0.trans_le hβ).le
  have hν_nonneg : ∀ k, 0 ≤ ν k := fun k ↦ by
    rw [hν k]; exact mul_nonneg (pow_nonneg hσ0.le _) (hβ0.le.trans (hν₀ k).1)
  have hν_le : ∀ k, ν k ≤ βMax := fun k ↦ by
    rw [hν k]
    calc σ ^ (r k) * ν₀ k ≤ 1 * βMax :=
        mul_le_mul (pow_le_one₀ hσ0.le hσ1.le) (hν₀ k).2 (hβ0.le.trans (hν₀ k).1) zero_le_one
      _ = βMax := one_mul βMax
  let u : ℕ → ℝ := windowMax f x M
  have hstep_u : ∀ k, f (x (k + 1)) ≤ u k := fun k ↦ by
    have hdec : 0 ≤ c * ν k * ‖∇ f (x k)‖ ^ 2 :=
      mul_nonneg (mul_nonneg hc0.le (hν_nonneg k)) (sq_nonneg _)
    linarith [harm k, href_hi k]
  have hu_anti : Antitone u := antitone_windowMax hstep_u
  have hmem : ∀ k, x k ∈ sublevelSet f (x 0) := mem_sublevelSet_of_le_windowMax hstep_u
  have hK : IsCompact (sublevelSet f (x 0)) :=
    isCompact_sublevelSet_of_isBounded_of_continuous hf.continuous hbdd
  have hbddBelow_K : BddBelow (f '' sublevelSet f (x 0)) :=
    bddBelow_sublevelSet_of_isBounded_of_continuous hf.continuous hbdd
  classical
  let m : ℕ → ℕ := fun k ↦ Classical.choose (exists_mem_Icc_eq_windowMax f x M k)
  have hm_mem : ∀ k, m k ∈ Finset.Icc (k - M) k :=
    fun k ↦ (Classical.choose_spec (exists_mem_Icc_eq_windowMax f x M k)).1
  have hm_eq : ∀ k, f (x (m k)) = u k :=
    fun k ↦ (Classical.choose_spec (exists_mem_Icc_eq_windowMax f x M k)).2
  have hu_bdd : BddBelow (Set.range u) := by
    obtain ⟨B, hB⟩ := hbddBelow_K
    refine ⟨B, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [← hm_eq k]; exact hB ⟨x (m k), hmem (m k), rfl⟩
  let uStar : ℝ := ⨅ k, u k
  have hu_lim : Tendsto u atTop (𝓝 uStar) := tendsto_atTop_ciInf hu_anti hu_bdd
  have huc : UniformContinuousOn f (sublevelSet f (x 0)) :=
    hK.uniformContinuousOn_of_continuous hf.continuous.continuousOn
  have hshift_lim : ∀ j : ℕ, Tendsto (fun k ↦ f (x (m k - j))) atTop (𝓝 uStar) := by
    intro j
    induction j with
    | zero => simpa only [Nat.sub_zero, hm_eq] using hu_lim
    | succ j ih =>
      let p : ℕ → ℕ := fun k ↦ m k - (j + 1)
      have hp_succ : ∀ k, M + j + 1 ≤ k → p k + 1 = m k - j := fun k hk ↦ by
        have hlo : k - M ≤ m k := (Finset.mem_Icc.mp (hm_mem k)).1
        dsimp only [p]; omega
      have hp_atTop : Tendsto p atTop atTop := by
        rw [tendsto_atTop_atTop]
        refine fun b ↦ ⟨b + M + j + 1, fun k hk ↦ ?_⟩
        have hlo : k - M ≤ m k := (Finset.mem_Icc.mp (hm_mem k)).1
        dsimp only [p]; omega
      have hup_lim : Tendsto (fun k ↦ u (p k)) atTop (𝓝 uStar) := hu_lim.comp hp_atTop
      have hdiff_lim : Tendsto (fun k ↦ (u (p k) - f (x (m k - j))) / c) atTop (𝓝 0) := by
        simpa only [sub_self, zero_div] using (hup_lim.sub ih).div_const c
      have hprod_p : Tendsto (fun k ↦ ν (p k) * ‖∇ f (x (p k))‖ ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero'
          (Eventually.of_forall fun k ↦ mul_nonneg (hν_nonneg (p k)) (sq_nonneg _))
          (eventually_atTop.mpr ⟨M + j + 1, fun k hk ↦ ?_⟩) hdiff_lim
        rw [le_div_iff₀ hc0]
        have ha := harm (p k); rw [hp_succ k hk] at ha; linarith [href_hi (p k)]
      have hgrad_p : Tendsto (fun k ↦ ‖∇ f (x (p k))‖) atTop (𝓝 0) :=
        tendsto_norm_gradient_zero_of_tendsto_mul_sq hf hc1 hσ0 hβ0 hbdd
          (fun k ↦ hmem (p k)) href_lo (fun k ↦ (hν₀ k).1) hν hback hprod_p
      have hstep_norm : Tendsto (fun k ↦ ‖x (m k - j) - x (p k)‖) atTop (𝓝 0) := by
        have hmul_zero : Tendsto (fun k ↦ βMax * ‖∇ f (x (p k))‖) atTop (𝓝 0) := by
          simpa only [mul_zero] using hgrad_p.const_mul βMax
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (eventually_atTop.mpr ⟨M + j + 1, fun k hk ↦ ?_⟩) hmul_zero
        rw [← hp_succ k hk, hstep (p k), sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (hν_nonneg (p k))]
        exact (mul_le_mul_of_nonneg_right (hν_le (p k)) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left le_rfl hβMax_nn)
      have hf_diff : Tendsto (fun k ↦ f (x (m k - j)) - f (x (p k))) atTop (𝓝 0) :=
        tendsto_sub_zero_of_uniformContinuousOn huc
          (fun k ↦ hmem (m k - j)) (fun k ↦ hmem (p k)) hstep_norm
      have hsub_lim : Tendsto (fun k ↦ f (x (m k - j)) - (f (x (m k - j)) - f (x (p k))))
          atTop (𝓝 (uStar - 0)) := ih.sub hf_diff
      rw [sub_zero] at hsub_lim; exact hsub_lim.congr fun k ↦ sub_sub_cancel _ _
  have hf_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 uStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsum_zero : Tendsto
        (fun k ↦ ∑ i ∈ Finset.range (M + 1), |f (x (m (k + M) - i)) - uStar|)
        atTop (𝓝 0) := by
      refine tendsto_finset_sum_zero (Finset.range (M + 1)) fun i _ ↦ ?_
      have hi : Tendsto (fun k ↦ f (x (m (k + M) - i))) atTop (𝓝 uStar) :=
        (hshift_lim i).comp (tendsto_add_atTop_nat M)
      simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hi
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_zero
    rw [Real.norm_eq_abs]
    have hm_kM := Finset.mem_Icc.mp (hm_mem (k + M))
    let j : ℕ := m (k + M) - k
    have hj_mem : j ∈ Finset.range (M + 1) := by rw [Finset.mem_range]; dsimp only [j]; omega
    have hj_eq : m (k + M) - j = k := by dsimp only [j]; omega
    conv_lhs => rw [← hj_eq]
    exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (f (x (m (k + M) - i)) - uStar)) hj_mem
  have hprod_zero : Tendsto (fun k ↦ ν k * ‖∇ f (x k)‖ ^ 2) atTop (𝓝 0) := by
    have hf1 : Tendsto (fun k ↦ f (x (k + 1))) atTop (𝓝 uStar) :=
      hf_lim.comp (tendsto_add_atTop_nat 1)
    have hdiff_u : Tendsto (fun k ↦ (u k - f (x (k + 1))) / c) atTop (𝓝 0) := by
      simpa only [sub_self, zero_div] using (hu_lim.sub hf1).div_const c
    refine squeeze_zero (fun k ↦ mul_nonneg (hν_nonneg k) (sq_nonneg _)) (fun k ↦ ?_) hdiff_u
    rw [le_div_iff₀ hc0]; linarith [harm k, href_hi k]
  exact tendsto_norm_gradient_zero_of_tendsto_mul_sq hf hc1 hσ0 hβ0 hbdd
    hmem href_lo (fun k ↦ (hν₀ k).1) hν hback hprod_zero

/-- **Grippo–Lampariello–Lucidi windowed steepest-descent theorem**: specialization of
`tendsto_norm_gradient_zero_of_nonmonotoneArmijo` to `fRef k = windowMax f x M k`. -/
theorem tendsto_norm_gradient_zero_of_windowMaxArmijo {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {x : ℕ → E} {ν ν₀ : ℕ → ℝ} {r : ℕ → ℕ} {M : ℕ} {c σ βMin βMax : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ0 : 0 < βMin) (hβ : βMin ≤ βMax)
    (hbdd : Bornology.IsBounded (sublevelSet f (x 0)))
    (hstep : ∀ k, x (k + 1) = x k - ν k • ∇ f (x k))
    (hν₀ : ∀ k, ν₀ k ∈ Set.Icc βMin βMax)
    (hν : ∀ k, ν k = σ ^ (r k) * ν₀ k)
    (harm : ∀ k, f (x (k + 1)) ≤ windowMax f x M k - c * ν k * ‖∇ f (x k)‖ ^ 2)
    (hback : ∀ k, 0 < r k →
      windowMax f x M k - c * (σ ^ (r k - 1) * ν₀ k) * ‖∇ f (x k)‖ ^ 2 <
        f (x k - (σ ^ (r k - 1) * ν₀ k) • ∇ f (x k))) :
    Tendsto (fun k ↦ ‖∇ f (x k)‖) atTop (𝓝 0) :=
  tendsto_norm_gradient_zero_of_nonmonotoneArmijo hf hc0 hc1 hσ0 hσ1 hβ0 hβ hbdd hstep
    (fun k ↦ le_windowMax_self f x M k) (fun _ ↦ le_rfl) hν₀ hν harm hback

/-- **Delayed / sweep-reset reference global convergence corollary**: specialization of
`tendsto_norm_gradient_zero_of_nonmonotoneArmijo` to `fRef k = f (x (ρ k))` for any reference index
map `ρ : ℕ → ℕ` with `k - M ≤ ρ k ≤ k` and `f (x k) ≤ f (x (ρ k))`. -/
theorem tendsto_norm_gradient_zero_of_delayedRefArmijo {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {x : ℕ → E} {ν ν₀ : ℕ → ℝ} {r ρ : ℕ → ℕ} {M : ℕ} {c σ βMin βMax : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ0 : 0 < βMin) (hβ : βMin ≤ βMax)
    (hbdd : Bornology.IsBounded (sublevelSet f (x 0)))
    (hstep : ∀ k, x (k + 1) = x k - ν k • ∇ f (x k))
    (hρ_lo : ∀ k, k - M ≤ ρ k) (hρ_hi : ∀ k, ρ k ≤ k)
    (href_lo : ∀ k, f (x k) ≤ f (x (ρ k)))
    (hν₀ : ∀ k, ν₀ k ∈ Set.Icc βMin βMax)
    (hν : ∀ k, ν k = σ ^ (r k) * ν₀ k)
    (harm : ∀ k, f (x (k + 1)) ≤ f (x (ρ k)) - c * ν k * ‖∇ f (x k)‖ ^ 2)
    (hback : ∀ k, 0 < r k →
      f (x (ρ k)) - c * (σ ^ (r k - 1) * ν₀ k) * ‖∇ f (x k)‖ ^ 2 <
        f (x k - (σ ^ (r k - 1) * ν₀ k) • ∇ f (x k))) :
    Tendsto (fun k ↦ ‖∇ f (x k)‖) atTop (𝓝 0) :=
  tendsto_norm_gradient_zero_of_nonmonotoneArmijo hf hc0 hc1 hσ0 hσ1 hβ0 hβ hbdd hstep
    href_lo (fun k ↦ le_windowMax_of_mem (hρ_lo k) (hρ_hi k)) hν₀ hν harm hback

/-- **Finite-tolerance termination**: under the hypotheses of
`tendsto_norm_gradient_zero_of_nonmonotoneArmijo`, for any relative tolerance `0 < tol` there
exists an iteration `k : ℕ` with `‖∇ f (x k)‖ ≤ tol * ‖∇ f (x 0)‖`. -/
theorem exists_norm_gradient_le_mul_of_nonmonotoneArmijo {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {x : ℕ → E} {fRef ν ν₀ : ℕ → ℝ} {r : ℕ → ℕ} {M : ℕ} {c σ βMin βMax tol : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ0 : 0 < βMin) (hβ : βMin ≤ βMax)
    (htol : 0 < tol)
    (hbdd : Bornology.IsBounded (sublevelSet f (x 0)))
    (hstep : ∀ k, x (k + 1) = x k - ν k • ∇ f (x k))
    (href_lo : ∀ k, f (x k) ≤ fRef k)
    (href_hi : ∀ k, fRef k ≤ windowMax f x M k)
    (hν₀ : ∀ k, ν₀ k ∈ Set.Icc βMin βMax)
    (hν : ∀ k, ν k = σ ^ (r k) * ν₀ k)
    (harm : ∀ k, f (x (k + 1)) ≤ fRef k - c * ν k * ‖∇ f (x k)‖ ^ 2)
    (hback : ∀ k, 0 < r k →
      fRef k - c * (σ ^ (r k - 1) * ν₀ k) * ‖∇ f (x k)‖ ^ 2 <
        f (x k - (σ ^ (r k - 1) * ν₀ k) • ∇ f (x k))) :
    ∃ k : ℕ, ‖∇ f (x k)‖ ≤ tol * ‖∇ f (x 0)‖ := by
  by_cases h0 : ∇ f (x 0) = 0
  · exact ⟨0, by simp [h0]⟩
  · have hpos : 0 < tol * ‖∇ f (x 0)‖ := mul_pos htol (norm_pos_iff.mpr h0)
    exact ((tendsto_norm_gradient_zero_of_nonmonotoneArmijo hf hc0 hc1 hσ0 hσ1 hβ0 hβ
      hbdd hstep href_lo href_hi hν₀ hν harm hback).eventually (Iic_mem_nhds hpos)).exists

end GlobalConvergence

section Witnesses

/-! ### 3. Non-vacuity and hypothesis-sharpness witnesses -/

private lemma hasGradientAt_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ)
  have hsmul : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x) = InnerProductSpace.toDual ℝ E x := by
    ext v; simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]; ring
  rw [hasGradientAt_iff_hasFDerivAt]; exact hsmul ▸ h1

/-- **Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: for `f z = (1 / 2) * ‖z‖ ^ 2`,
the oscillating steepest-descent trajectory `x k = ((-1 / 2) ^ k) • e₀` with window `M = 1`,
`c = 1 / 4`, `σ = 1 / 4`, initial step `ν₀ k = 6`, and active backtracking exponent `r k = 1 > 0`
(`ν k = 3 / 2`) satisfies every hypothesis of `tendsto_norm_gradient_zero_of_windowMaxArmijo`
non-vacuously and satisfies `‖∇ f (x k)‖ → 0`. -/
private theorem nonmonotoneArmijo_half_sq_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let e₀ : E := EuclideanSpace.single 0 1
    let x : ℕ → E := fun k ↦ ((-1 / 2 : ℝ) ^ k) • e₀
    let ν₀ : ℕ → ℝ := fun _ ↦ 6
    let r : ℕ → ℕ := fun _ ↦ 1
    let ν : ℕ → ℝ := fun _ ↦ 3 / 2
    ContDiff ℝ 1 f ∧
      Bornology.IsBounded (sublevelSet f (x 0)) ∧
      (∀ k, x (k + 1) = x k - ν k • ∇ f (x k)) ∧
      (∀ k, ν₀ k ∈ Set.Icc (6 : ℝ) 6) ∧
      (∀ k, ν k = (1 / 4 : ℝ) ^ (r k) * ν₀ k) ∧
      (∀ k, f (x (k + 1)) ≤ windowMax f x 1 k - (1 / 4 : ℝ) * ν k * ‖∇ f (x k)‖ ^ 2) ∧
      (∀ k, 0 < r k →
        windowMax f x 1 k - (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ (r k - 1) * ν₀ k) * ‖∇ f (x k)‖ ^ 2 <
          f (x k - ((1 / 4 : ℝ) ^ (r k - 1) * ν₀ k) • ∇ f (x k))) ∧
      Tendsto (fun k ↦ ‖∇ f (x k)‖) atTop (𝓝 0) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2); let f : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let e₀ : E := EuclideanSpace.single 0 1; let x : ℕ → E := fun k ↦ ((-1 / 2 : ℝ) ^ k) • e₀
  let ν₀ : ℕ → ℝ := fun _ ↦ 6; let r : ℕ → ℕ := fun _ ↦ 1; let ν : ℕ → ℝ := fun _ ↦ 3 / 2
  have hgrad : ∀ z : E, ∇ f z = z := fun z ↦ (hasGradientAt_half_norm_sq z).gradient
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  have hx_norm_sq : ∀ k, ‖x k‖ ^ 2 = (1 / 4 : ℝ) ^ k := fun k ↦ by
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have hf_val : ∀ k, f (x k) = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := fun k ↦ by
    dsimp only [f]; rw [hx_norm_sq]
  have hf_cd : ContDiff ℝ 1 f := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hbdd : Bornology.IsBounded (sublevelSet f (x 0)) := by
    rw [isBounded_iff_forall_norm_le]; refine ⟨1, fun z hz ↦ ?_⟩
    rw [mem_sublevelSet_iff, hf_val 0, pow_zero, mul_one] at hz
    have hsq : ‖z‖ ^ 2 ≤ 1 := by dsimp only [f] at hz; linarith
    nlinarith [norm_nonneg z]
  have hstep : ∀ k, x (k + 1) = x k - ν k • ∇ f (x k) := fun k ↦ by
    dsimp only [x, ν]; rw [hgrad, smul_smul, ← sub_smul]; congr 1; ring
  have hν₀ : ∀ k, ν₀ k ∈ Set.Icc (6 : ℝ) 6 := fun _ ↦ ⟨le_rfl, le_rfl⟩
  have hν : ∀ k, ν k = (1 / 4 : ℝ) ^ (r k) * ν₀ k := fun _ ↦ by norm_num [ν, r, ν₀]
  have harm : ∀ k, f (x (k + 1)) ≤
      windowMax f x 1 k - (1 / 4 : ℝ) * ν k * ‖∇ f (x k)‖ ^ 2 := fun k ↦ by
    have hlo : f (x k) ≤ windowMax f x 1 k := le_windowMax_self f x 1 k
    rw [hf_val (k + 1), hgrad, hx_norm_sq k]; rw [hf_val k] at hlo; dsimp only [ν]
    have hpow : (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := pow_succ' _ k
    linarith
  have hback : ∀ k, 0 < r k →
      windowMax f x 1 k - (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ (r k - 1) * ν₀ k) * ‖∇ f (x k)‖ ^ 2 <
        f (x k - ((1 / 4 : ℝ) ^ (r k - 1) * ν₀ k) • ∇ f (x k)) := fun k _ ↦ by
    have hsup_le : windowMax f x 1 k ≤ 2 * (1 / 4 : ℝ) ^ k := by
      rw [windowMax_le_iff_forall_Icc]; intro j hj1 hj2; rw [hf_val j]
      rcases k with _ | k
      · obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj2; norm_num
      · have hpow_le : (1 / 4 : ℝ) ^ j ≤ (1 / 4 : ℝ) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hpow_k1 : (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := pow_succ' _ k
        linarith
    have htrial : f (x k - ((1 / 4 : ℝ) ^ (r k - 1) * ν₀ k) • ∇ f (x k)) =
        (25 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
      dsimp only [r, ν₀, f]; rw [hgrad, Nat.sub_self, pow_zero, one_mul]
      have hvec : x k - (6 : ℝ) • x k = (-5 : ℝ) • x k := by
        calc x k - (6 : ℝ) • x k = (1 : ℝ) • x k - (6 : ℝ) • x k := by rw [one_smul]
          _ = ((1 : ℝ) - 6) • x k := (sub_smul (1 : ℝ) 6 (x k)).symm
          _ = (-5 : ℝ) • x k := by norm_num
      rw [hvec, norm_smul, Real.norm_eq_abs, show |(-5 : ℝ)| = 5 by norm_num, mul_pow,
        hx_norm_sq k]; ring
    rw [htrial, hgrad, hx_norm_sq k]; dsimp only [r, ν₀]
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    linarith
  have htend := tendsto_norm_gradient_zero_of_windowMaxArmijo hf_cd
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    hbdd hstep hν₀ hν harm hback
  exact ⟨hf_cd, hbdd, hstep, hν₀, hν, harm, hback, htend⟩

/-- **Sharpness counterexample (necessity of bounded initial sublevel set)**: on `ℝ`, the linear
objective `f t = -t` is `C¹` and the trajectory `x k = k` satisfies all step and nonmonotone Armijo
hypotheses with `M = 0`, `c = 1 / 2`, `σ = 1 / 2`, `βMin = βMax = 1`, and `r k = 0`, yet
`sublevelSet f (x 0)` is unbounded and `‖∇ f (x k)‖ = 1` does not converge to `0`. -/
theorem not_tendsto_gradient_zero_neg_id :
    let f : ℝ → ℝ := fun t ↦ -t
    let x : ℕ → ℝ := fun k ↦ (k : ℝ)
    let ν₀ : ℕ → ℝ := fun _ ↦ 1
    let r : ℕ → ℕ := fun _ ↦ 0
    let ν : ℕ → ℝ := fun _ ↦ 1
    ContDiff ℝ 1 f ∧
      ¬ Bornology.IsBounded (sublevelSet f (x 0)) ∧
      (∀ k, x (k + 1) = x k - ν k • ∇ f (x k)) ∧
      (∀ k, ν₀ k ∈ Set.Icc (1 : ℝ) 1) ∧
      (∀ k, ν k = (1 / 2 : ℝ) ^ (r k) * ν₀ k) ∧
      (∀ k, f (x (k + 1)) ≤ windowMax f x 0 k - (1 / 2 : ℝ) * ν k * ‖∇ f (x k)‖ ^ 2) ∧
      (∀ k, 0 < r k →
        windowMax f x 0 k - (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (r k - 1) * ν₀ k) * ‖∇ f (x k)‖ ^ 2 <
          f (x k - ((1 / 2 : ℝ) ^ (r k - 1) * ν₀ k) • ∇ f (x k))) ∧
      ¬ Tendsto (fun k ↦ ‖∇ f (x k)‖) atTop (𝓝 0) := by
  dsimp only
  let f : ℝ → ℝ := fun t ↦ -t; let x : ℕ → ℝ := fun k ↦ (k : ℝ)
  have hgrad : ∀ t : ℝ, ∇ f t = -1 := fun t ↦ by
    refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
    have hdual : -ContinuousLinearMap.id ℝ ℝ = InnerProductSpace.toDual ℝ ℝ (-1) :=
      ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply]
    exact hdual ▸ (hasFDerivAt_id t).neg
  have hf_cd : ContDiff ℝ 1 f := contDiff_id.neg
  have hunbdd : ¬ Bornology.IsBounded (sublevelSet f (x 0)) := by
    rw [isBounded_iff_forall_norm_le]; rintro ⟨R, hR⟩; let y : ℝ := max R 0 + 1
    have hy_pos : 0 < y := by positivity
    have hy_mem : y ∈ sublevelSet f (x 0) := by
      rw [mem_sublevelSet_iff]; dsimp only [f, x, y]; rw [Nat.cast_zero, neg_zero]
      linarith [le_max_right R 0]
    have hy_le := hR y hy_mem; rw [Real.norm_of_nonneg hy_pos.le] at hy_le
    linarith [le_max_left R 0]
  have hstep : ∀ k, x (k + 1) = x k - (1 : ℝ) • ∇ f (x k) := fun k ↦ by
    rw [hgrad]; dsimp only [x]; push_cast; ring
  have harm : ∀ k, f (x (k + 1)) ≤
      windowMax f x 0 k - (1 / 2 : ℝ) * 1 * ‖∇ f (x k)‖ ^ 2 := fun k ↦ by
    rw [windowMax_zero_left, hgrad]; dsimp only [f, x]; norm_num; linarith
  have hnot_tend : ¬ Tendsto (fun k ↦ ‖∇ f (x k)‖) atTop (𝓝 0) := fun htend ↦ by
    have hconst : Tendsto (fun k : ℕ ↦ ‖∇ f (x k)‖) atTop (𝓝 1) := by
      have heq : (fun k : ℕ ↦ ‖∇ f (x k)‖) = fun _ ↦ (1 : ℝ) := by ext k; rw [hgrad]; norm_num
      rw [heq]; exact tendsto_const_nhds
    linarith [tendsto_nhds_unique htend hconst]
  refine ⟨hf_cd, hunbdd, hstep, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ by norm_num, harm, ?_, hnot_tend⟩
  exact fun _ hk ↦ absurd hk (Nat.lt_irrefl 0)

end Witnesses

end PaperLib.Optimization
