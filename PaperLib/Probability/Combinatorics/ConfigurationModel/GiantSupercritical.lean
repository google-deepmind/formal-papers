module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.StubOrder
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import PaperLib.Probability.Combinatorics.ConfigurationModel.GiantSubcritical
import PaperLib.Probability.Combinatorics.ConfigurationModel.OrdMartingale
import PaperLib.Probability.Combinatorics.ConfigurationModel.OrdPairing
import PaperLib.Probability.Combinatorics.ConfigurationModel.OrdSurvival
import PaperLib.Probability.Combinatorics.ConfigurationModel.OrdUniformity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Finite-Sample Supercritical Giant-Component Profile for the Configuration Model

Finite-sample supercritical giant-component degree-profile and second-component vanishing bound for
the configuration model.

## Main results

- `supercritical_pgf_signs`: strict sign separation of the size-biased drift and exploration curve
  $\Phi(s) = \mu s^2 - \sum_j j p_j s^j$ around the extinction fixed point $\xi \in (0, 1)$.
- `configProb_supercritical_giant_profile`: finite-sample high-probability existence of a unique
  giant connected component with degree-`j₀` proportion near $p_{j_0}(1 - \xi^{j_0})$, total size
  at least $\frac{1}{2}(1 - g_p(\xi)) |V|$, and all remaining components of size $< \varepsilon
  |V|$.

## References

- S. Janson and M. J. Łuczak (2009), *A new approach to the giant component problem*,
  Random Structures & Algorithms **34**(2), 197–216, doi:10.1002/rsa.20231.
-/

public section

open Finset
open scoped ENNReal
open ProbabilityTheory.ConfigurationModel

namespace PaperLib.ProbabilityTheory.ConfigurationModel

/-! ### 1. Supercritical PGF Signs and Compact Margins -/

private theorem pmf_toReal_summable' (p : PMF ℕ) : Summable (fun j : ℕ ↦ (p j).toReal) :=
  ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)

private theorem pmf_toReal_tsum' (p : PMF ℕ) : (∑' j : ℕ, (p j).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun j ↦ p.apply_ne_top j), p.tsum_coe, ENNReal.toReal_one]

private theorem geom_sum_shift {s : ℝ} :
    ∀ k : ℕ, (1 - s) * (∑ i ∈ range k, s ^ (i + 1)) = s - s ^ (k + 1)
  | 0 => by simp
  | k + 1 => by rw [sum_range_succ, mul_add, geom_sum_shift k]; ring

private noncomputable def slopeAux (p : PMF ℕ) (s : ℝ) : ℝ :=
  ∑' j : ℕ, if 3 ≤ j then (j : ℝ) * (p j).toReal * ∑ i ∈ range (j - 2), s ^ (i + 1) else 0

private theorem summable_slopeAux (p : PMF ℕ)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Summable (fun j : ℕ ↦
      if 3 ≤ j then (j : ℝ) * (p j).toReal * ∑ i ∈ range (j - 2), s ^ (i + 1) else 0) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  refine (hmean.mul_right (1 - s)⁻¹).of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
  · split_ifs
    · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ pow_nonneg hs0 _)
    · exact le_rfl
  · split_ifs with hj
    · have hsum_le : ∑ i ∈ range (j - 2), s ^ (i + 1) ≤ (1 - s)⁻¹ := by
        rw [← one_div, le_div_iff₀' h1s, geom_sum_shift]
        linarith [pow_nonneg hs0 (j - 2 + 1)]
      exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    · positivity

private theorem deriv_sub_mean_eq (p : PMF ℕ)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ (j - 1)) -
        (∑' j : ℕ, (j : ℝ) * (p j).toReal) * s =
      (1 - s) * ((p 1).toReal - slopeAux p s) := by
  have ha : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal * s ^ (j - 1)) :=
    hmean.of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs0 hs1.le)
  have hb : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal * s) := hmean.mul_right s
  have hc1 : Summable (fun j : ℕ ↦ if j = 1 then (1 - s) * (p 1).toReal else 0) :=
    (hasSum_ite_eq 1 _).summable
  have hc2 := (summable_slopeAux p hmean hs0 hs1).mul_left (1 - s)
  have hpt : ∀ j : ℕ,
      (j : ℝ) * (p j).toReal * s ^ (j - 1) - (j : ℝ) * (p j).toReal * s =
        (if j = 1 then (1 - s) * (p 1).toReal else 0) -
          (1 - s) * (if 3 ≤ j then (j : ℝ) * (p j).toReal * ∑ i ∈ range (j - 2), s ^ (i + 1)
            else 0) := by
    intro j
    match j with
    | 0 | 2 => simp
    | 1 => simp; ring
    | j + 3 =>
      have hj3 : 3 ≤ j + 3 := by omega
      have hj1 : j + 3 ≠ 1 := by omega
      simp only [hj1, ↓reduceIte, hj3, zero_sub]
      rw [show j + 3 - 1 = j + 1 + 1 by omega, show j + 3 - 2 = j + 1 by omega]
      have hgeom := geom_sum_shift (s := s) (j + 1)
      have : ((j + 3 : ℕ) : ℝ) * (p (j + 3)).toReal * s ^ (j + 1 + 1) -
          ((j + 3 : ℕ) : ℝ) * (p (j + 3)).toReal * s =
          -((j + 3 : ℕ) : ℝ) * (p (j + 3)).toReal * (s - s ^ (j + 1 + 1)) := by ring
      rw [this, ← hgeom]; ring
  rw [← tsum_mul_right, ← ha.tsum_sub hb, tsum_congr hpt, hc1.tsum_sub hc2,
    (hasSum_ite_eq 1 _).tsum_eq, tsum_mul_left, slopeAux]
  ring

private theorem exists_ge_three_pos_of_sup (p : PMF ℕ) (hp1 : 0 < p 1)
    (hsup : (p 1 : ℝ≥0∞) <
      ∑' j : ℕ, if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * p j else 0) :
    ∃ j ≥ 3, 0 < (p j).toReal := by
  by_contra h; push Not at h
  have hpt : ∀ j : ℕ, (if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * p j else 0) = 0 := fun j ↦ by
    split_ifs with hj
    · have hpj : p j = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp
          (le_antisymm (h j hj) ENNReal.toReal_nonneg)).resolve_right (p.apply_ne_top j)
      simp [hpj]
    · rfl
  rw [tsum_congr hpt, tsum_zero] at hsup
  exact not_lt_of_ge bot_le (hp1.trans hsup)

private theorem strictMonoOn_slopeAux (p : PMF ℕ)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hp1 : 0 < p 1)
    (hsup : (p 1 : ℝ≥0∞) <
      ∑' j : ℕ, if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * p j else 0) :
    StrictMonoOn (slopeAux p) (Set.Ico 0 1) := by
  obtain ⟨j₃, hj₃, hpj₃⟩ := exists_ge_three_pos_of_sup p hp1 hsup
  intro s₁ hs₁ s₂ hs₂ hlt
  refine (summable_slopeAux p hmean hs₁.1 hs₁.2).tsum_lt_tsum (i := j₃) (fun j ↦ ?_) ?_
    (summable_slopeAux p hmean hs₂.1 hs₂.2)
  · split_ifs
    · exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun _ _ ↦ pow_le_pow_left₀ hs₁.1 hlt.le _) (by positivity)
    · exact le_rfl
  · simp only [hj₃, ↓reduceIte]
    exact mul_lt_mul_of_pos_left
      (sum_lt_sum (fun _ _ ↦ pow_le_pow_left₀ hs₁.1 hlt.le _)
        ⟨0, mem_range.mpr (by omega), by simpa using hlt⟩)
      (mul_pos (Nat.cast_pos.mpr (by omega)) hpj₃)

private theorem tsum_mul_pow_eq_mul_pred (p : PMF ℕ) (s : ℝ) :
    (∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ j) =
      s * ∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ (j - 1) := by
  rw [← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rcases j with _ | j <;> [simp; (simp only [Nat.add_sub_cancel, pow_succ]; ring)]

/-- For a supercritical degree distribution `p` with finite mean, `0 < p 1`, and fixed point
`ξ ∈ (0, 1)` of $\sum_{j \ge 1} j p_j \xi^{j - 1} = \mu \xi$, the size-biased drift satisfies
$\sum_{j \ge 1} j p_j s^{j - 1} < \mu s$ on $(\xi, 1)$ and the exploration curve
$\Phi(s) = \mu s^2 - \sum_j j p_j s^j$ is strictly positive on $(\xi, 1)$, strictly negative on
$(0, \xi)$, and nonnegative on $[\xi, 1]$. -/
theorem supercritical_pgf_signs (p : PMF ℕ)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hp1 : 0 < p 1)
    (hsup : (p 1 : ℝ≥0∞) <
      ∑' j : ℕ, if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * p j else 0)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1)
    (hfix : (∑' j : ℕ, (j : ℝ) * (p j).toReal * ξ ^ (j - 1)) =
      (∑' j : ℕ, (j : ℝ) * (p j).toReal) * ξ) :
    (∀ s ∈ Set.Ioo ξ 1,
      (∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ (j - 1)) <
        (∑' j : ℕ, (j : ℝ) * (p j).toReal) * s) ∧
    (∀ s ∈ Set.Ioo ξ 1,
      0 < (∑' j : ℕ, (j : ℝ) * (p j).toReal) * s ^ 2 -
        ∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ j) ∧
    (∀ s ∈ Set.Ioo (0 : ℝ) ξ,
      (∑' j : ℕ, (j : ℝ) * (p j).toReal) * s ^ 2 -
        ∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ j < 0) ∧
    (∀ s ∈ Set.Icc ξ 1,
      0 ≤ (∑' j : ℕ, (j : ℝ) * (p j).toReal) * s ^ 2 -
        ∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ j) := by
  have hmono := strictMonoOn_slopeAux p hmean hp1 hsup
  have hslope_eq : slopeAux p ξ = (p 1).toReal := by
    have hd := deriv_sub_mean_eq p hmean hξ.1.le hξ.2; rw [hfix, sub_self] at hd
    linarith [(mul_eq_zero.mp hd.symm).resolve_left (sub_ne_zero.mpr hξ.2.ne')]
  have h1 : ∀ s ∈ Set.Ioo ξ 1,
      (∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ (j - 1)) <
        (∑' j : ℕ, (j : ℝ) * (p j).toReal) * s := fun s hs ↦ by
    have hd := deriv_sub_mean_eq p hmean (hξ.1.trans hs.1).le hs.2
    have hsl := hmono ⟨hξ.1.le, hξ.2⟩ ⟨(hξ.1.trans hs.1).le, hs.2⟩ hs.1
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hs.2) (by linarith : (p 1).toReal -
      slopeAux p s < 0)]
  have h2 : ∀ s ∈ Set.Ioo ξ 1,
      0 < (∑' j : ℕ, (j : ℝ) * (p j).toReal) * s ^ 2 -
        ∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ j := fun s hs ↦ by
    rw [tsum_mul_pow_eq_mul_pred p s]; nlinarith [hξ.1.trans hs.1, h1 s hs]
  have h3 : ∀ s ∈ Set.Ioo (0 : ℝ) ξ,
      (∑' j : ℕ, (j : ℝ) * (p j).toReal) * s ^ 2 -
        ∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ j < 0 := fun s hs ↦ by
    rw [tsum_mul_pow_eq_mul_pred p s]
    have hd := deriv_sub_mean_eq p hmean hs.1.le (hs.2.trans hξ.2)
    have hsl := hmono ⟨hs.1.le, hs.2.trans hξ.2⟩ ⟨hξ.1.le, hξ.2⟩ hs.2
    have hpos := mul_pos (sub_pos.mpr (hs.2.trans hξ.2)) (by linarith : 0 < (p 1).toReal -
      slopeAux p s)
    nlinarith [hs.1]
  refine ⟨h1, h2, h3, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hξs
  · rw [tsum_mul_pow_eq_mul_pred p ξ, hfix]; linarith
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · simp
    · exact (h2 s ⟨hξs, hs1⟩).le

private theorem one_sub_pgf_pos (p : PMF ℕ) (hp1 : 0 < p 1) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - ∑' k : ℕ, (p k).toReal * ξ ^ k := by
  have hs1 : Summable (fun k : ℕ ↦ (p k).toReal * ξ ^ k) :=
    (pmf_toReal_summable' p).of_nonneg_of_le
      (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hξ.1.le k)) fun _ ↦
      mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hξ.1.le hξ.2.le)
  have hlt := hs1.tsum_lt_tsum (i := 1)
    (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hξ.1.le hξ.2.le))
    (by simpa using mul_lt_mul_of_pos_left hξ.2 (ENNReal.toReal_pos hp1.ne' (p.apply_ne_top 1)))
    (pmf_toReal_summable' p)
  rw [pmf_toReal_tsum' p] at hlt; linarith

private theorem continuousOn_pgf (p : PMF ℕ) :
    ContinuousOn (fun s : ℝ ↦ ∑' j : ℕ, (p j).toReal * s ^ j) (Set.Icc 0 1) :=
  continuousOn_tsum (u := fun j : ℕ ↦ (p j).toReal)
    (fun j ↦ (continuous_const.mul (continuous_pow j)).continuousOn) (pmf_toReal_summable' p)
    fun j _ hs ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs.1 j))]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hs.1 hs.2)

private theorem continuousOn_pgf_deriv (p : PMF ℕ)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) :
    ContinuousOn (fun s : ℝ ↦ ∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ j) (Set.Icc 0 1) :=
  continuousOn_tsum (u := fun j : ℕ ↦ (j : ℝ) * (p j).toReal)
    (fun j ↦ (continuous_const.mul (continuous_pow j)).continuousOn) hmean fun j _ hs ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hs.1 j))]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.1 hs.2)

private theorem exists_alpha_and_margins (p : PMF ℕ)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hp1 : 0 < p 1)
    (hsup : (p 1 : ℝ≥0∞) <
      ∑' j : ℕ, if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * p j else 0)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1)
    (hfix : (∑' j : ℕ, (j : ℝ) * (p j).toReal * ξ ^ (j - 1)) =
      (∑' j : ℕ, (j : ℝ) * (p j).toReal) * ξ)
    (M_star : ℕ) {θ c_α : ℝ} (hθ : 0 < θ) (hc_α : 0 < c_α) :
    ∃ α m_pos m_neg : ℝ, 0 < α ∧ 0 < m_pos ∧ 0 < m_neg ∧
      2 * α < min ξ (1 - ξ) ∧ α < c_α ∧
      (∀ s ∈ Set.Icc (ξ - 2 * α) (ξ + 2 * α),
        (∀ j < M_star, |(p j).toReal * s ^ j - (p j).toReal * ξ ^ j| < θ / 8) ∧
        |(∑' k : ℕ, (p k).toReal * s ^ k) - ∑' k : ℕ, (p k).toReal * ξ ^ k| < θ / 8 ∧
        |(∑' k : ℕ, (k : ℝ) * (p k).toReal * s ^ k) -
          (∑' k : ℕ, (k : ℝ) * (p k).toReal) * ξ ^ 2| < θ / 8) ∧
      (∀ s ∈ Set.Icc (ξ + α / 2) (1 - α / 2),
        m_pos ≤ (∑' j : ℕ, (j : ℝ) * (p j).toReal) * s ^ 2 -
          ∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ j) ∧
      (∀ s ∈ Set.Icc (ξ - 3 * α / 2) (ξ - α / 2),
        (∑' j : ℕ, (j : ℝ) * (p j).toReal) * s ^ 2 -
          ∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ j ≤ -m_neg) := by
  have hsigns := supercritical_pgf_signs p hmean hp1 hsup hξ hfix
  have hnhds : Set.Icc (0 : ℝ) 1 ∈ nhds ξ := Icc_mem_nhds hξ.1 hξ.2
  obtain ⟨δ_g, hδ_g, hmg⟩ := Metric.continuousAt_iff.mp
    ((continuousOn_pgf p).continuousAt hnhds) (θ / 8) (by linarith)
  obtain ⟨δ_d, hδ_d, hmd⟩ := Metric.continuousAt_iff.mp
    ((continuousOn_pgf_deriv p hmean).continuousAt hnhds) (θ / 8) (by linarith)
  have hex_fin : ∃ δ_f : ℝ, 0 < δ_f ∧ ∀ s : ℝ, |s - ξ| < δ_f →
      ∀ j < M_star, |(p j).toReal * s ^ j - (p j).toReal * ξ ^ j| < θ / 8 := by
    induction M_star with
    | zero => exact ⟨1, one_pos, fun _ _ _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨δ₁, hδ₁, h₁⟩ := ih
      have hc : ContinuousAt (fun s : ℝ ↦ (p k).toReal * s ^ k) ξ :=
        (continuous_const.mul (continuous_pow k)).continuousAt
      obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.mp hc (θ / 8) (by linarith)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact h₁ s (hs.trans_le (min_le_left _ _)) j hlt
      · simpa [Real.dist_eq] using h₂ (by simpa [Real.dist_eq] using hs.trans_le (min_le_right _ _))
  obtain ⟨δ_f, hδ_f, hmf⟩ := hex_fin
  let α : ℝ := min (min (ξ / 3) ((1 - ξ) / 3))
    (min (c_α / 2) (min (δ_f / 3) (min (δ_g / 3) (δ_d / 3))))
  have hα_pos : 0 < α := lt_min (lt_min (by linarith [hξ.1]) (by linarith [hξ.2]))
    (lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith))))
  have hα_ξ : α ≤ ξ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hα_1ξ : α ≤ (1 - ξ) / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hα_c : α ≤ c_α / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hα_f : α ≤ δ_f / 3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_g : α ≤ δ_g / 3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα_d : α ≤ δ_d / 3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  let Φ : ℝ → ℝ := fun s ↦ (∑' j : ℕ, (j : ℝ) * (p j).toReal) * s ^ 2 -
    ∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ j
  have hcontΦ : ContinuousOn Φ (Set.Icc 0 1) :=
    (continuous_const.mul (continuous_pow 2)).continuousOn.sub (continuousOn_pgf_deriv p hmean)
  obtain ⟨s_pos, hs_pos_mem, hs_pos_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨ξ + α / 2, le_rfl, by linarith⟩ : (Set.Icc (ξ + α / 2) (1 - α / 2)).Nonempty)
    (hcontΦ.mono fun s hs ↦ ⟨by linarith [hs.1, hξ.1], by linarith [hs.2]⟩)
  obtain ⟨s_neg, hs_neg_mem, hs_neg_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨ξ - α / 2, by linarith, le_rfl⟩ : (Set.Icc (ξ - 3 * α / 2) (ξ - α / 2)).Nonempty)
    (hcontΦ.mono fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2, hξ.2]⟩)
  refine ⟨α, Φ s_pos, -Φ s_neg, hα_pos,
    hsigns.2.1 s_pos ⟨by linarith [hs_pos_mem.1], by linarith [hs_pos_mem.2]⟩,
    by linarith [hsigns.2.2.1 s_neg ⟨by linarith [hs_neg_mem.1], by linarith [hs_neg_mem.2]⟩],
    lt_min (by linarith) (by linarith), by linarith, fun s hs ↦ ?_,
    fun s hs ↦ hs_pos_min hs, fun s hs ↦ by
      have hle : Φ s ≤ Φ s_neg := hs_neg_max hs; dsimp only [Φ] at hle ⊢; linarith⟩
  have hdist : |s - ξ| ≤ 2 * α := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hderiv_ξ : (∑' k : ℕ, (k : ℝ) * (p k).toReal * ξ ^ k) =
      (∑' k : ℕ, (k : ℝ) * (p k).toReal) * ξ ^ 2 := by
    rw [tsum_mul_pow_eq_mul_pred p ξ, hfix]; ring
  refine ⟨hmf s (by linarith), ?_, ?_⟩
  · simpa [Real.dist_eq] using hmg (by simpa [Real.dist_eq] using show |s - ξ| < δ_g by linarith)
  · rw [← hderiv_ξ]
    simpa [Real.dist_eq] using hmd (by simpa [Real.dist_eq] using show |s - ξ| < δ_d by linarith)

/-! ### 2. Deterministic Exploration Bridges at Component Completion -/

private theorem not_isCompEnd_of_activeCount_ge_three {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → ℕ} {m : ℕ} (hm : degreeSequenceSum d = 2 * m) (v₀ : V) (ord : StubOrder d m)
    {r : ℕ} (hr : r ≤ 2 * m) (hact : 3 ≤ activeCount (runExplore d v₀ ord r)) :
    (runExplore d v₀ ord r).inHand.isSome = true ∧ ¬ isCompEnd v₀ ord r := by
  set st := runExplore d v₀ ord r
  have hI := runExplore_invariants hm v₀ ord hr
  have hin : st.inHand.isSome = true := by
    by_contra hfalse
    have hL : st.living = ∅ := by
      by_contra hne; exact hfalse (hI.2.1 (ne_empty_iff_nonempty.mp hne))
    have h0 : activeCount st = 0 := by rw [activeCount_def, hL]; simp [hfalse]
    omega
  refine ⟨hin, fun hce ↦ ?_⟩
  obtain ⟨hr_lt, hs, hE⟩ := (isCompEnd_iff v₀ ord r).mp hce
  have hsub : st.living.filter (fun x ↦ x.1 ∈ st.awake) ⊆ {ord ⟨r, hr_lt⟩} := by
    intro x hx; rw [mem_singleton]; by_contra hne
    have hmem : x ∈ (st.living.erase (ord ⟨r, hr_lt⟩)).filter
        (fun y ↦ y.1 ∈ insert (ord ⟨r, hr_lt⟩).1 st.awake) := by
      rw [mem_filter] at hx ⊢; exact ⟨mem_erase.mpr ⟨hne, hx.1⟩, mem_insert_of_mem hx.2⟩
    rw [hE] at hmem; exact notMem_empty x hmem
  have hle1 : #(st.living.filter (fun x ↦ x.1 ∈ st.awake)) ≤ 1 :=
    (card_le_card hsub).trans_eq (card_singleton _)
  rw [activeCount_def] at hact; simp only [hin, ↓reduceIte] at hact; omega

private theorem excessStubs_antitone_of_no_compEnd {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → ℕ} {m : ℕ} (v₀ : V) (ord : StubOrder d m) {r₁ r₂ : ℕ}
    (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ ≤ 2 * m) (hno : ∀ u, r₁ ≤ u → u < r₂ → ¬ isCompEnd v₀ ord u) :
    excessStubs v₀ ord r₂ ≤ excessStubs v₀ ord r₁ := by
  induction h₁₂ with
  | refl => exact le_rfl
  | @step k hk ih =>
    have hk_lt : k < 2 * m := Nat.lt_of_succ_le h₂
    exact (excessStubs_step_le_of_not_isCompEnd v₀ ord hk_lt (hno k hk (Nat.lt_succ_self k))).trans
      (ih hk_lt.le fun u hu1 hu2 ↦ hno u hu1 (Nat.lt_succ_of_lt hu2))

private theorem awakeMid_subset_of_lt {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → ℕ} {m : ℕ} (hm : degreeSequenceSum d = 2 * m) (v₀ : V) (ord : StubOrder d m)
    {r₁ r₂ : ℕ} (hlt : r₁ < r₂) (hr₂ : r₂ ≤ 2 * m) :
    awakeMid v₀ ord r₁ ⊆ awakeMid v₀ ord r₂ := by
  have hsub_mid : ∀ r, (runExplore d v₀ ord r).awake ⊆ awakeMid v₀ ord r := fun r ↦ by
    rw [awakeMid_def]; split_ifs <;> [exact subset_insert _ _; exact Subset.rfl; exact Subset.rfl]
  have hmid_succ : ∀ r < 2 * m, awakeMid v₀ ord r ⊆ (runExplore d v₀ ord (r + 1)).awake :=
    fun r hr ↦ by
      rw [awakeMid_def, runExplore_succ_of_lt d v₀ ord hr]; simp only [hr, ↓reduceDIte]
      split_ifs with hs
      · obtain ⟨_, ha⟩ :=
        Option.isSome_iff_exists.mp ((runExplore_invariants hm v₀ ord hr.le).2.1 ⟨_, hs⟩)
        exact (stepState_of_mem _ hs ha).1
      · rw [stepState_of_notMem _ hs]
  have haw_mono : ∀ {a b}, a ≤ b → b ≤ 2 * m →
      (runExplore d v₀ ord a).awake ⊆ (runExplore d v₀ ord b).awake := by
    intro a b hab hb; induction hab with
    | refl => exact Subset.rfl
    | @step k _ ih =>
      have hk_lt := Nat.lt_of_succ_le hb
      exact (ih hk_lt.le).trans ((hsub_mid k).trans (hmid_succ k hk_lt))
  exact (hmid_succ r₁ (hlt.trans_le hr₂)).trans ((haw_mono hlt hr₂).trans (hsub_mid r₂))

private theorem card_awakeMid_le_two_mul_sub_nRem {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → ℕ} {m : ℕ} (hm : degreeSequenceSum d = 2 * m) (v₀ : V) (ord : StubOrder d m)
    {r : ℕ} (hce : isCompEnd v₀ ord r) :
    #(awakeMid v₀ ord r) ≤ 2 * m - nRem (runExplore d v₀ ord (r + 1)) := by
  obtain ⟨hr, hs, _⟩ := (isCompEnd_iff v₀ ord r).mp hce
  have hI := runExplore_invariants hm v₀ ord hr.le
  have hrem := (degreeSequenceSum_remDeg_eq hm v₀ ord (r := ⟨r, hr⟩) hce).1
  dsimp only at hrem; rw [degreeSequenceSum_def, sum_coe_sort (univ \ awakeMid v₀ ord r) d] at hrem
  have hnrem_eq : nRem (runExplore d v₀ ord (r + 1)) = #(livingMid v₀ ord r) := by
    have hin := hI.2.1 ⟨_, hs⟩
    rw [nRem_step v₀ ord hr, nRem_def, livingMid_def]
    simp only [hs, ↓reduceIte, hin, hr, ↓reduceDIte, card_erase_of_mem hs]
    have : 1 ≤ #(runExplore d v₀ ord r).living := card_pos.mpr ⟨_, hs⟩
    omega
  have hsum_total :
      ∑ v ∈ univ \ awakeMid v₀ ord r, d v + ∑ v ∈ awakeMid v₀ ord r, d v = 2 * m := by
    rw [sum_sdiff (subset_univ _), ← degreeSequenceSum_def, hm]
  have hcard_le : #(awakeMid v₀ ord r) ≤ ∑ v ∈ awakeMid v₀ ord r, d v := by
    refine (by simp : #(awakeMid v₀ ord r) = ∑ _v ∈ awakeMid v₀ ord r, 1).trans_le
      (sum_le_sum fun v hv ↦ ?_)
    rw [awakeMid_def] at hv; simp only [hr, ↓reduceDIte, hs, ↓reduceIte, mem_insert] at hv
    rcases hv with rfl | hv_aw
    · exact Nat.pos_of_ne_zero (Fin.pos (ord ⟨r, hr⟩).2).ne'
    · exact hI.2.2.2.2.1 v hv_aw
  omega

private theorem unpert_sdiff_remVerts {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → ℕ} {m : ℕ} (hm : degreeSequenceSum d = 2 * m) (v₀ : V) (ord : StubOrder d m)
    {r : ℕ} (hce : isCompEnd v₀ ord r) :
    let W := univ \ awakeMid v₀ ord r
    (∀ j : ℕ, unpertVertCount ord j (r + 1) =
      #(W.filter (fun v : V ↦ d v = j)) +
        #((excessAwakeMid v₀ ord r).filter (fun v : V ↦ d v = j))) ∧
    weightedSurv (fun _ ↦ (1 : ℝ)) (r + 1) ord =
      (#W : ℝ) + (#(excessAwakeMid v₀ ord r) : ℝ) ∧
    unpertStubCount ord (r + 1) = (∑ v ∈ W, d v) + excessStubsMid v₀ ord r := by
  obtain ⟨hr, hs, _⟩ := (isCompEnd_iff v₀ ord r).mp hce
  have hI := runExplore_invariants hm v₀ ord hr.le
  set W := univ \ awakeMid v₀ ord r
  set U := univ.filter (fun v : V ↦ ∀ i : Fin (d v), r + 1 ≤ (ord.symm ⟨v, i⟩).val)
  have hWU : W ⊆ U := fun v hv ↦ by
    have hv_not : v ∉ insert (ord ⟨r, hr⟩).1 (runExplore d v₀ ord r).awake := by
      have haw : awakeMid v₀ ord r = insert (ord ⟨r, hr⟩).1 (runExplore d v₀ ord r).awake := by
        rw [awakeMid_def]; simp only [hr, ↓reduceDIte, hs, ↓reduceIte]
      rw [← haw]; exact (mem_sdiff.mp hv).2
    refine mem_filter.mpr ⟨mem_univ v, fun i ↦ ?_⟩
    have hge := hI.2.2.1 ⟨v, i⟩ (hI.2.2.2.1 v (fun h ↦ hv_not (mem_insert_of_mem h)) i)
    have hne : (ord.symm ⟨v, i⟩).val ≠ r := fun heq ↦ by
      have hfin : ord.symm ⟨v, i⟩ = ⟨r, hr⟩ := Fin.ext heq
      have hstub : (⟨v, i⟩ : Stub d) = ord ⟨r, hr⟩ := by simpa using congrArg ord hfin
      exact hv_not ((congrArg Sigma.fst hstub) ▸ mem_insert_self _ _)
    omega
  have hsdiff : U \ W = excessAwakeMid v₀ ord r := by
    ext v; simp only [mem_sdiff, mem_filter, mem_univ, true_and, excessAwakeMid_def, W, U]; tauto
  have hdisj : Disjoint W (excessAwakeMid v₀ ord r) := by
    rw [← hsdiff]; exact disjoint_sdiff_self_right
  have hunion : W ∪ excessAwakeMid v₀ ord r = U := by rw [← hsdiff]; exact union_sdiff_of_subset hWU
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · have hEq :
        univ.filter (fun v : V ↦ d v = j ∧ ∀ i : Fin (d v), r + 1 ≤ (ord.symm ⟨v, i⟩).val) =
        U.filter (fun v : V ↦ d v = j) := by ext v; simp [U, and_comm]
    rw [unpertVertCount_def, hEq, ← hunion, filter_union,
      card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
  · have h1 : weightedSurv (fun _ ↦ (1 : ℝ)) (r + 1) ord = ∑ _v ∈ U, (1 : ℝ) := by
      rw [weightedSurv_def, ← sum_filter]
    rw [h1, ← hunion, sum_union hdisj]; simp
  · have h2 : unpertStubCount ord (r + 1) = ∑ v ∈ U, d v := by
      rw [unpertStubCount_def, ← sum_filter]
    rw [h2, ← hunion, sum_union hdisj, excessStubsMid_def]

private theorem weightedSurv_antitone_of_nonneg {V : Type*} [Fintype V] {d : V → ℕ} {m : ℕ}
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (ord : StubOrder d m) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    weightedSurv w r₂ ord ≤ weightedSurv w r₁ ord := by
  rw [weightedSurv_def, weightedSurv_def]
  refine sum_le_sum fun v _ ↦ ?_
  split_ifs with h2 h1
  · exact le_rfl
  · exact absurd (fun i ↦ h.trans (h2 i)) h1
  · exact hw v
  · exact le_rfl

private theorem ratio_approx_bound {a a₀ b b₀ θ C₁ : ℝ}
    (hb₀ : 0 < b₀) (hb : |b - b₀| < θ) (hθ : θ ≤ b₀ / 2)
    (ha : |a - a₀| < θ) (ha₀ : 0 ≤ a₀) (haC : a₀ ≤ C₁) :
    |a / b - a₀ / b₀| < (2 * (b₀ + C₁) / b₀ ^ 2) * θ := by
  have hb_lb : b₀ / 2 < b := by linarith [(abs_lt.mp hb).1]
  have hb_pos : 0 < b := by linarith
  have hprod_lb : b₀ ^ 2 / 2 ≤ b * b₀ := by nlinarith
  have hdiff : a / b - a₀ / b₀ = ((a - a₀) * b₀ - a₀ * (b - b₀)) / (b * b₀) := by
    field_simp [hb_pos.ne', hb₀.ne']; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hb_pos hb₀)]
  have hnum_lt : |(a - a₀) * b₀ - a₀ * (b - b₀)| < (b₀ + C₁) * θ := by
    have h1 : |(a - a₀) * b₀ - a₀ * (b - b₀)| ≤ |a - a₀| * b₀ + a₀ * |b - b₀| :=
      (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos hb₀, abs_of_nonneg ha₀])
    linarith [mul_lt_mul_of_pos_right ha hb₀, mul_le_mul haC hb.le (abs_nonneg _) (ha₀.trans haC)]
  have hdiv_le := div_le_div_of_nonneg_left (abs_nonneg ((a - a₀) * b₀ - a₀ * (b - b₀)))
    (by positivity : 0 < b₀ ^ 2 / 2) hprod_lb
  have hdiv_lt := div_lt_div_of_pos_right hnum_lt (by positivity : 0 < b₀ ^ 2 / 2)
  have heq : ((b₀ + C₁) * θ) / (b₀ ^ 2 / 2) = (2 * (b₀ + C₁) / b₀ ^ 2) * θ := by
    field_simp [hb₀.ne']
  linarith

private theorem sandwich_sub_bound {u_lo u_mid u_hi x e target θ : ℝ}
    (hlo : u_lo ≤ u_mid) (hhi : u_mid ≤ u_hi) (heq : u_mid = x + e)
    (he0 : 0 ≤ e) (he : e < θ / 4)
    (h1 : |u_lo - target| < 3 * θ / 8) (h2 : |u_hi - target| < 3 * θ / 8) :
    |x - target| < θ := by
  rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith

private theorem tri3_lt {a b c d e : ℝ}
    (h1 : |a - b| < e) (h2 : |b - c| < e) (h3 : |c - d| < e) : |a - d| < 3 * e := by
  linarith [abs_sub_le a b d, abs_sub_le b c d]

private def GoodW {V : Type*} (d : V → ℕ)
    (M_q N_q : ℕ) (η_q : ℝ) (q : PMF ℕ) (μ_q : ℝ) (W : Finset V) : Prop :=
  N_q ≤ #W ∧
  (∀ j < M_q, |(#(W.filter (fun v : V ↦ d v = j)) : ℝ) / (#W : ℝ) - (q j).toReal| < η_q) ∧
  |((∑ v ∈ W, d v : ℕ) : ℝ) / (#W : ℝ) - μ_q| < η_q ∧
  (maxDeg (remDeg d W) : ℝ) / (#W : ℝ) < η_q

private theorem goodW_prefix_dep {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → ℕ} {m : ℕ} (v₀ : V) (M_q N_q : ℕ) (η_q : ℝ) (q : PMF ℕ) (μ_q : ℝ)
    (ord₁ ord₂ : StubOrder d m) (r : Fin (2 * m))
    (h : ∀ i : Fin (2 * m), i.val ≤ r.val → ord₁ i = ord₂ i) :
    GoodW d M_q N_q η_q q μ_q (univ \ awakeMid v₀ ord₁ r.val) ↔
      GoodW d M_q N_q η_q q μ_q (univ \ awakeMid v₀ ord₂ r.val) := by
  have hst := runExplore_congr_prefix v₀ ord₁ ord₂ fun i hi ↦ h i hi.le
  have haw : awakeMid v₀ ord₁ r.val = awakeMid v₀ ord₂ r.val := by
    rw [awakeMid_def, awakeMid_def]; simp only [r.isLt, ↓reduceDIte, hst, h r le_rfl]
  rw [haw]

private theorem exists_approx_unpertVertMean_all (p : PMF ℕ) (M_star : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (N₀ : ℕ), 0 < η ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {m : ℕ},
        N₀ ≤ Fintype.card V → degreeSequenceSum d = 2 * m → 1 ≤ m →
        (∀ j < M_star,
          |(#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / (Fintype.card V : ℝ) -
            (p j).toReal| < η) →
        ∀ j < M_star, ∀ r ≤ 2 * m,
          |(#(univ.filter (fun v : V ↦ d v = j)) : ℝ) * fallingProb (2 * m) r j /
              (Fintype.card V : ℝ) -
            (p j).toReal * (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ j| < ε := by
  induction M_star with
  | zero => exact ⟨1, 1, one_pos, fun _ _ _ _ _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨η₁, N₁, hη₁, h₁⟩ := ih
    obtain ⟨η₂, N₂, hη₂, h₂⟩ := approx_unpertVertMean p k hε
    refine ⟨min η₁ η₂, max N₁ N₂, lt_min hη₁ hη₂, fun hN hm hm1 hdeg j hj r hr ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact h₁ ((le_max_left N₁ N₂).trans hN) hm hm1
        (fun i hi ↦ (hdeg i (Nat.lt_succ_of_lt hi)).trans_le (min_le_left _ _)) j hlt r hr
    · exact h₂ ((le_max_right N₁ N₂).trans hN) hm hm1
        ((hdeg j (Nat.lt_succ_self j)).trans_le (min_le_right _ _)) r hr

private theorem configProb_congr_dec {V : Type*} {f1 f2 : Fintype V}
    {i1 i2 : DecidableEq V} {d : V → ℕ} {P : Configuration d → Prop} {p1 p2 : DecidablePred P} :
    @configProb V f1 i1 d P p1 = @configProb V f2 i2 d P p2 := by
  cases Subsingleton.elim f1 f2; cases Subsingleton.elim i1 i2; cases Subsingleton.elim p1 p2; rfl

private theorem ordProb_congr_dec {V : Type*} {f1 f2 : Fintype V}
    {i1 i2 : DecidableEq V} {d : V → ℕ} {m : ℕ} {P : StubOrder d m → Prop}
    {p1 p2 : DecidablePred P} :
    @ordProb V f1 i1 d m P p1 = @ordProb V f2 i2 d m P p2 := by
  cases Subsingleton.elim f1 f2; cases Subsingleton.elim i1 i2; cases Subsingleton.elim p1 p2; rfl

private theorem goodW_cond_bound.{u} {V : Type u} [Fintype V] [LinearOrder V]
    {d : V → ℕ} {m : ℕ} (hm : degreeSequenceSum d = 2 * m) (v₀ : V)
    {M_q N_q : ℕ} {η_q ε δ_sub : ℝ} (hε : 0 < ε) (q : PMF ℕ)
    (hsub_q : ∀ {V' : Type u} [Fintype V'] [LinearOrder V'] {d' : V' → ℕ} {m' : ℕ},
      N_q ≤ Fintype.card V' → degreeSequenceSum d' = 2 * m' →
      (∀ j < M_q, |(#(univ.filter (fun v : V' ↦ d' v = j)) : ℝ) / (Fintype.card V' : ℝ) -
          (q j).toReal| < η_q) →
      |(degreeSequenceSum d' : ℝ) / (Fintype.card V' : ℝ) -
        ∑' j : ℕ, (j : ℝ) * (q j).toReal| < η_q →
      (maxDeg d' : ℝ) / (Fintype.card V' : ℝ) < η_q →
      @configProb V' _ _ d' (fun C ↦ ∃ K : C.toSimpleGraph.ConnectedComponent,
        ε * (Fintype.card V' : ℝ) ≤
          (#(@Finset.filter _ (· ∈ K.supp) (Classical.decPred _) univ) : ℝ))
        (Classical.decPred _) < δ_sub)
    {r_a : ℕ} (ord : StubOrder d m) (r : Fin (2 * m))
    (hfirst : firstCompEndFrom v₀ ord r_a = some r)
    (hgood : GoodW d M_q N_q η_q q (∑' j : ℕ, (j : ℝ) * (q j).toReal)
      (univ \ awakeMid v₀ ord r.val)) :
    @configProb _ _ _ (remDeg d (univ \ awakeMid v₀ ord r.val))
      (fun C ↦ ∃ K : C.toSimpleGraph.ConnectedComponent,
        ε * (Fintype.card V : ℝ) ≤
          (#(@Finset.filter _ (· ∈ K.supp) (Classical.decPred _) univ) : ℝ))
      (Classical.decPred _) ≤ δ_sub := by
  classical
  let W : Finset V := univ \ awakeMid v₀ ord r.val
  have hce := ((firstCompEndFrom_eq_some_iff v₀ ord r_a r).mp hfirst).2.1
  obtain ⟨_, k, hk⟩ := degreeSequenceSum_remDeg_eq hm v₀ ord hce
  have hcardW : Fintype.card {v : V // v ∈ W} = #W := Fintype.card_coe W
  have hdeg' : ∀ j < M_q, |(#(univ.filter (fun v : {v : V // v ∈ W} ↦ remDeg d W v = j)) : ℝ) /
      (Fintype.card {v : V // v ∈ W} : ℝ) - (q j).toReal| < η_q := fun j hj ↦ by
    have hcard_eq : #(univ.filter (fun v : {v : V // v ∈ W} ↦ remDeg d W v = j)) =
        #(W.filter (fun v : V ↦ d v = j)) :=
      card_bij (fun v _ ↦ v.val) (fun v hv ↦ mem_filter.mpr ⟨v.property, (mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, (mem_filter.mp hv).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩,
          rfl⟩)
    rw [hcard_eq, hcardW]; exact hgood.2.1 j hj
  have hsum' : |(degreeSequenceSum (remDeg d W) : ℝ) / (Fintype.card {v : V // v ∈ W} : ℝ) -
      ∑' j : ℕ, (j : ℝ) * (q j).toReal| < η_q := by
    rw [degreeSequenceSum_def, sum_coe_sort W d, hcardW]; exact hgood.2.2.1
  have hlt' : @configProb {v : V // v ∈ W} _ _ (remDeg d W)
      (fun C ↦ ∃ K : C.toSimpleGraph.ConnectedComponent,
        ε * (Fintype.card {v : V // v ∈ W} : ℝ) ≤ (#(univ.filter (· ∈ K.supp)) : ℝ))
      (Classical.decPred _) < δ_sub :=
    configProb_congr_dec.trans_lt (@hsub_q {v : V // v ∈ W} _ _ (remDeg d W) k
      (hcardW ▸ hgood.1) (hk.trans (two_mul k).symm) hdeg' hsum' (hcardW ▸ hgood.2.2.2))
  have hle : (Fintype.card {v : V // v ∈ W} : ℝ) ≤ (Fintype.card V : ℝ) := by
    rw [hcardW]; exact Nat.cast_le.mpr (card_le_univ W)
  have hmono : @configProb {v : V // v ∈ W} _ _ (remDeg d W)
      (fun C ↦ ∃ K : C.toSimpleGraph.ConnectedComponent,
        ε * (Fintype.card V : ℝ) ≤ (#(univ.filter (· ∈ K.supp)) : ℝ)) (Classical.decPred _) ≤
      @configProb {v : V // v ∈ W} _ _ (remDeg d W)
      (fun C ↦ ∃ K : C.toSimpleGraph.ConnectedComponent,
        ε * (Fintype.card {v : V // v ∈ W} : ℝ) ≤ (#(univ.filter (· ∈ K.supp)) : ℝ))
      (Classical.decPred _) := by
    rw [configProb_def, configProb_def]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun C hC ↦ ?_))
      (Nat.cast_nonneg _)
    obtain ⟨K, hK⟩ := (mem_filter.mp hC).2
    exact mem_filter.mpr ⟨mem_univ C, K, (mul_le_mul_of_nonneg_left hle hε.le).trans hK⟩
  exact hmono.trans hlt'.le

/-! ### 3. Supercritical Deterministic Assembly and Finite-Sample Theorem -/

private theorem supercritical_stopping_bounds {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → ℕ} {m : ℕ} (hm : degreeSequenceSum d = 2 * m) (v₀ : V) (ord : StubOrder d m)
    (Φ : ℝ → ℝ) {γ m_pos m_neg : ℝ} {r_a r_b r_c : ℕ}
    (hγ_pos : 0 < γ) (h4γ_pos : 4 * γ ≤ m_pos) (h4γ_neg : 4 * γ ≤ m_neg)
    (hV_pos : 0 < (Fintype.card V : ℝ)) (h3_lt : 3 / (Fintype.card V : ℝ) < γ)
    (hmax_lt : (maxDeg d : ℝ) / (Fintype.card V : ℝ) < γ)
    (hra_rb : r_a ≤ r_b) (hrb_rc : r_b ≤ r_c) (hrc_lt : r_c < 2 * m)
    (hΦ_nonneg : ∀ r ≤ r_b, 0 ≤ Φ (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)))
    (hΦ_pos : ∀ r, r_a ≤ r → r ≤ r_b → m_pos ≤ Φ (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)))
    (hΦ_neg : Φ (((2 * m - r_c : ℕ) : ℝ) / (2 * m : ℝ)) ≤ -m_neg)
    (hunif : ∀ r ≤ 2 * m,
      |(unpertActive v₀ ord r : ℝ) / (Fintype.card V : ℝ) -
        Φ (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ))| < γ) :
    ∃ (R₁ R₂ : ℕ) (hR₂_lt : R₂ < 2 * m), R₁ ≤ r_a ∧ r_b ≤ R₂ ∧ R₂ ≤ r_c ∧
      (R₁ = 0 ∨ isCompEnd v₀ ord (R₁ - 1)) ∧ isCompEnd v₀ ord R₂ ∧
      firstCompEndFrom v₀ ord r_a = some ⟨R₂, hR₂_lt⟩ ∧
      (excessStubsMid v₀ ord R₂ : ℝ) < 2 * γ * (Fintype.card V : ℝ) ∧
      let B := if R₁ = 0 then (∅ : Finset V) else awakeMid v₀ ord (R₁ - 1)
      let K_verts := awakeMid v₀ ord R₂ \ B
      let G := (configOfOrd hm v₀ ord).toSimpleGraph
      K_verts.Nonempty ∧ (∀ u ∈ K_verts, ∀ v ∈ K_verts, G.Reachable u v) ∧
      (∀ u ∈ K_verts, ∀ v, G.Adj u v → v ∈ K_verts) ∧
      ∀ w ∉ K_verts, ∃ K' : Finset V, (∀ v, v ∈ K' ↔ G.Reachable w v) ∧
        ((d w = 0 ∧ K' = {w}) ∨
        (0 < R₁ ∧ K' ⊆ awakeMid v₀ ord (R₁ - 1) ∧
          #K' ≤ 2 * m - nRem (runExplore d v₀ ord r_a)) ∨
        K' ⊆ univ \ awakeMid v₀ ord R₂) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hact_int : ∀ r, r_a ≤ r → r ≤ r_b →
      (runExplore d v₀ ord r).inHand.isSome = true ∧ ¬ isCompEnd v₀ ord r := fun r hr1 hr2 ↦ by
    have hr_le : r ≤ 2 * m := by omega
    have hunp : 3 * γ < (unpertActive v₀ ord r : ℝ) / n := by
      linarith [(abs_lt.mp (hunif r hr_le)).1, hΦ_pos r hr1 hr2]
    have hact_eq : (activeCount (runExplore d v₀ ord r) : ℝ) =
        (unpertActive v₀ ord r : ℝ) + (excessStubs v₀ ord r : ℝ) := by
      exact_mod_cast active_eq_unpertActive_add_excess v₀ ord hr_le
    have h3lt : (3 : ℝ) < (activeCount (runExplore d v₀ ord r) : ℝ) := by
      linarith [(div_lt_iff₀ hV_pos).mp h3_lt, (lt_div_iff₀ hV_pos).mp hunp,
        Nat.cast_nonneg (α := ℝ) (excessStubs v₀ ord r)]
    have hge3 : 3 ≤ activeCount (runExplore d v₀ ord r) := by
      have : 3 < activeCount (runExplore d v₀ ord r) := by exact_mod_cast h3lt
      omega
    exact not_isCompEnd_of_activeCount_ge_three hm v₀ ord hr_le hge3
  obtain ⟨R₁, R₂, hR₁_le, hR₂_ge, hR₂_lt, hR₁_st, hR₂_ce, hno, hKne, hKreach, hKclosed, _,
    htrich⟩ :=
    comp_of_active_interval hm v₀ ord hra_rb (by omega : r_b < 2 * m)
      (fun u hu1 hu2 ↦ (hact_int u hu1 hu2.le).2) (hact_int r_a le_rfl hra_rb).1
  have hfirst : firstCompEndFrom v₀ ord r_a = some ⟨R₂, hR₂_lt⟩ :=
    (firstCompEndFrom_eq_some_iff v₀ ord r_a ⟨R₂, hR₂_lt⟩).mpr
      ⟨hra_rb.trans hR₂_ge, hR₂_ce, fun u hu1 hu2 ↦ hno u (hR₁_le.trans hu1) hu2⟩
  have hex_rb : (excessStubs v₀ ord r_b : ℝ) < 2 * γ * n := by
    have href : (excessStubs v₀ ord r_b : ℝ) ≤
        (((range (r_b + 1)).sup (fun u ↦ (-unpertActive v₀ ord u).toNat) : ℕ) : ℝ) +
          (maxDeg d : ℝ) := by
      exact_mod_cast excessStubs_reflection v₀ ord (by omega : r_b ≤ 2 * m)
    obtain ⟨u₀, hu₀, hsup_eq⟩ := exists_mem_eq_sup (range (r_b + 1))
      ⟨0, mem_range.mpr (Nat.succ_pos r_b)⟩ (fun u ↦ (-unpertActive v₀ ord u).toNat)
    have hu₀_le : u₀ ≤ r_b := Nat.lt_succ_iff.mp (mem_range.mp hu₀)
    have hu₀_unp : -γ < (unpertActive v₀ ord u₀ : ℝ) / n := by
      linarith [(abs_lt.mp (hunif u₀ (by omega))).1, hΦ_nonneg u₀ hu₀_le]
    have hu₀_bound : (((-unpertActive v₀ ord u₀).toNat : ℕ) : ℝ) ≤ γ * n := by
      by_cases hneg : 0 ≤ -unpertActive v₀ ord u₀
      · have hcast : (((-unpertActive v₀ ord u₀).toNat : ℕ) : ℝ) =
        (-unpertActive v₀ ord u₀ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hneg
        rw [hcast]; linarith [(lt_div_iff₀ hV_pos).mp hu₀_unp]
      · rw [Int.toNat_eq_zero.mpr (by omega), Nat.cast_zero]; positivity
    rw [hsup_eq] at href; linarith [(div_lt_iff₀ hV_pos).mp hmax_lt]
  have hR₂_le_rc : R₂ ≤ r_c := by
    by_contra hgt
    have hex_rc : (excessStubs v₀ ord r_c : ℝ) < 2 * γ * n :=
      (Nat.cast_le.mpr (excessStubs_antitone_of_no_compEnd v₀ ord hrb_rc hrc_lt.le
        fun u hu1 hu2 ↦ hno u (hR₁_le.trans (hra_rb.trans hu1))
          (hu2.trans (Nat.lt_of_not_ge hgt)))).trans_lt hex_rb
    have hunp_rc : (unpertActive v₀ ord r_c : ℝ) / n < -3 * γ := by
      linarith [(abs_lt.mp (hunif r_c hrc_lt.le)).2, hΦ_neg]
    have hact_eq : (activeCount (runExplore d v₀ ord r_c) : ℝ) =
        (unpertActive v₀ ord r_c : ℝ) + (excessStubs v₀ ord r_c : ℝ) := by
      exact_mod_cast active_eq_unpertActive_add_excess v₀ ord hrc_lt.le
    linarith [(div_lt_iff₀ hV_pos).mp hunp_rc,
      Nat.cast_nonneg (α := ℝ) (activeCount (runExplore d v₀ ord r_c)), mul_pos hγ_pos hV_pos]
  have hex_mid : (excessStubsMid v₀ ord R₂ : ℝ) < 2 * γ * n :=
    (Nat.cast_le.mpr ((excessStubsMid_le v₀ ord R₂).trans
      (excessStubs_antitone_of_no_compEnd v₀ ord hR₂_ge hR₂_lt.le
        fun u hu1 hu2 ↦ hno u (hR₁_le.trans (hra_rb.trans hu1)) hu2))).trans_lt hex_rb
  exact ⟨R₁, R₂, hR₂_lt, hR₁_le, hR₂_ge, hR₂_le_rc, hR₁_st, hR₂_ce, hfirst, hex_mid,
    hKne, hKreach, hKclosed, htrich⟩

private theorem goodW_of_sandwich {V : Type*} [Fintype V] {d : V → ℕ} (W : Finset V)
    {p : PMF ℕ} {ξ : ℝ} (hp1 : 0 < p 1) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1)
    (hfix : (∑' j : ℕ, (j : ℝ) * (p j).toReal * ξ ^ (j - 1)) =
      (∑' j : ℕ, (j : ℝ) * (p j).toReal) * ξ)
    {M_q N_q : ℕ} {η_q θ : ℝ}
    (hθ_g : θ ≤ (∑' k : ℕ, (p k).toReal * ξ ^ k) / 2)
    (hθ_rat1 : (2 * ((∑' k : ℕ, (p k).toReal * ξ ^ k) + 1) /
      (∑' k : ℕ, (p k).toReal * ξ ^ k) ^ 2) * θ ≤ η_q)
    (hθ_rat2 : (2 * ((∑' k : ℕ, (p k).toReal * ξ ^ k) +
      ∑' k : ℕ, (k : ℝ) * (p k).toReal) /
      (∑' k : ℕ, (p k).toReal * ξ ^ k) ^ 2) * θ ≤ η_q)
    (hV_pos : 0 < (Fintype.card V : ℝ))
    (hNq_lt : (N_q : ℝ) < ((∑' k : ℕ, (p k).toReal * ξ ^ k) / 2) * (Fintype.card V : ℝ))
    (hmax_q : (maxDeg d : ℝ) / (Fintype.card V : ℝ) <
      η_q * ((∑' k : ℕ, (p k).toReal * ξ ^ k) / 2))
    (hW_vert : ∀ j < M_q, |(#(W.filter (fun v : V ↦ d v = j)) : ℝ) / (Fintype.card V : ℝ) -
      (p j).toReal * ξ ^ j| < θ)
    (hW_tot : |(#W : ℝ) / (Fintype.card V : ℝ) - ∑' k : ℕ, (p k).toReal * ξ ^ k| < θ)
    (hW_stub : |((∑ v ∈ W, d v : ℕ) : ℝ) / (Fintype.card V : ℝ) -
      (∑' k : ℕ, (k : ℝ) * (p k).toReal) * ξ ^ 2| < θ) :
    GoodW d M_q N_q η_q (tiltedPMF p ξ hp1 hξ)
      (∑' j : ℕ, (j : ℝ) * (tiltedPMF p ξ hp1 hξ j).toReal) W := by
  let n : ℝ := (Fintype.card V : ℝ)
  let μ : ℝ := ∑' k : ℕ, (k : ℝ) * (p k).toReal
  let g_ξ : ℝ := ∑' k : ℕ, (p k).toReal * ξ ^ k
  have hg_pos : 0 < g_ξ := pgf_pos_of_pos_one p hp1 hξ
  have hW_lb : g_ξ / 2 < (#W : ℝ) / n := by linarith [(abs_lt.mp hW_tot).1]
  have hW_pos : (0 : ℝ) < (#W : ℝ) :=
    (div_pos_iff_of_pos_right hV_pos).mp ((half_pos hg_pos).trans hW_lb)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (N_q : ℝ) < (#W : ℝ) := by linarith [(lt_div_iff₀ hV_pos).mp hW_lb]
    exact le_of_lt (by exact_mod_cast h1)
  · intro j hj
    have hpj_le1 : (p j).toReal ≤ 1 := by
      have hle : p j ≤ 1 := by
        rw [← p.tsum_coe]; exact CompleteLattice.summable.le_tsum j fun _ _ ↦ bot_le
      exact ((ENNReal.toReal_le_toReal (p.apply_ne_top j) ENNReal.one_ne_top).mpr hle).trans_eq
        ENNReal.toReal_one
    have hrat := ratio_approx_bound (a := (#(W.filter (fun v : V ↦ d v = j)) : ℝ) / n)
      (a₀ := (p j).toReal * ξ ^ j) (b := (#W : ℝ) / n) (b₀ := g_ξ) (θ := θ) (C₁ := 1)
      hg_pos hW_tot hθ_g (hW_vert j hj) (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hξ.1.le _))
      ((mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hξ.1.le hξ.2.le)).trans hpj_le1)
    rw [div_div_div_cancel_right₀ hV_pos.ne', ← tiltedPMF_apply_toReal p ξ hp1 hξ j] at hrat
    exact hrat.trans_le hθ_rat1
  · have hμ_nn : 0 ≤ μ := tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    have hrat := ratio_approx_bound (a := ((∑ v ∈ W, d v : ℕ) : ℝ) / n)
      (a₀ := μ * ξ ^ 2) (b := (#W : ℝ) / n) (b₀ := g_ξ) (θ := θ) (C₁ := μ)
      hg_pos hW_tot hθ_g hW_stub (mul_nonneg hμ_nn (sq_nonneg ξ))
      (mul_le_of_le_one_right hμ_nn (pow_le_one₀ hξ.1.le hξ.2.le))
    rw [div_div_div_cancel_right₀ hV_pos.ne', ← tiltedPMF_mean p ξ hp1 hξ hfix] at hrat
    exact hrat.trans_le hθ_rat2
  · have h1 : (maxDeg (remDeg d W) : ℝ) / (#W : ℝ) ≤ ((maxDeg d : ℝ) / n) / ((#W : ℝ) / n) := by
      rw [div_div_div_cancel_right₀ hV_pos.ne']
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr ((maxDeg_le_iff _ _).mpr fun v ↦ le_maxDeg d v.val)) hW_pos.le
    refine h1.trans_lt ((div_lt_iff₀ (div_pos hW_pos hV_pos)).mpr ?_)
    have hηq_nn : 0 ≤ η_q := by
      have h0 : 0 < η_q * (g_ξ / 2) := (div_nonneg (Nat.cast_nonneg _) hV_pos.le).trans_lt hmax_q
      nlinarith [half_pos hg_pos]
    nlinarith

private theorem supercritical_profile_of_good {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → ℕ} {m : ℕ} (hm : degreeSequenceSum d = 2 * m) (v₀ : V) (ord : StubOrder d m)
    {p : PMF ℕ} {ξ : ℝ} (hp1 : 0 < p 1) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1)
    (hfix : (∑' j : ℕ, (j : ℝ) * (p j).toReal * ξ ^ (j - 1)) =
      (∑' j : ℕ, (j : ℝ) * (p j).toReal) * ξ)
    {M_q N_q j₀ : ℕ} {η_q ε θ γ m_pos m_neg : ℝ} {r_a r_b r_c : ℕ}
    (hγ_pos : 0 < γ) (h4γ_pos : 4 * γ ≤ m_pos) (h4γ_neg : 4 * γ ≤ m_neg) (h8γ_θ : 8 * γ ≤ θ)
    (hθ_g : θ ≤ (∑' k : ℕ, (p k).toReal * ξ ^ k) / 2)
    (hθ_rat1 : (2 * ((∑' k : ℕ, (p k).toReal * ξ ^ k) + 1) /
      (∑' k : ℕ, (p k).toReal * ξ ^ k) ^ 2) * θ ≤ η_q)
    (hθ_rat2 : (2 * ((∑' k : ℕ, (p k).toReal * ξ ^ k) + ∑' k : ℕ, (k : ℝ) * (p k).toReal) /
      (∑' k : ℕ, (p k).toReal * ξ ^ k) ^ 2) * θ ≤ η_q)
    (hθ_eps : θ ≤ ε / 2) (hθ_size : θ ≤ (1 - ∑' k : ℕ, (p k).toReal * ξ ^ k) / 4)
    (hV_pos : 0 < (Fintype.card V : ℝ))
    (h3_lt : 3 / (Fintype.card V : ℝ) < γ) (h1_lt : 1 < ε * (Fintype.card V : ℝ))
    (hNq_lt : (N_q : ℝ) < ((∑' k : ℕ, (p k).toReal * ξ ^ k) / 2) * (Fintype.card V : ℝ))
    (hmax_γ : (maxDeg d : ℝ) / (Fintype.card V : ℝ) < γ)
    (hmax_q : (maxDeg d : ℝ) / (Fintype.card V : ℝ) <
      η_q * ((∑' k : ℕ, (p k).toReal * ξ ^ k) / 2))
    (hdeg_j₀ : |(#(univ.filter (fun v : V ↦ d v = j₀)) : ℝ) / (Fintype.card V : ℝ) -
      (p j₀).toReal| < ε / 4)
    (hra_rb : r_a ≤ r_b) (hrb_rc : r_b ≤ r_c) (hrc1_le : r_c + 1 ≤ 2 * m)
    (hΦ_nonneg : ∀ r ≤ r_b, 0 ≤ (∑' j : ℕ, (j : ℝ) * (p j).toReal) *
      (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2 -
      ∑' j : ℕ, (j : ℝ) * (p j).toReal * (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ j)
    (hΦ_pos : ∀ r, r_a ≤ r → r ≤ r_b → m_pos ≤ (∑' j : ℕ, (j : ℝ) * (p j).toReal) *
      (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2 -
      ∑' j : ℕ, (j : ℝ) * (p j).toReal * (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ j)
    (hΦ_neg : (∑' j : ℕ, (j : ℝ) * (p j).toReal) *
      (((2 * m - r_c : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2 -
      ∑' j : ℕ, (j : ℝ) * (p j).toReal * (((2 * m - r_c : ℕ) : ℝ) / (2 * m : ℝ)) ^ j ≤ -m_neg)
    (hunif : ∀ r ≤ 2 * m,
      |(unpertActive v₀ ord r : ℝ) / (Fintype.card V : ℝ) -
        ((∑' j : ℕ, (j : ℝ) * (p j).toReal) *
            (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2 -
          ∑' j : ℕ, (j : ℝ) * (p j).toReal *
            (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ j)| < γ)
    (hB_bound : ((2 * m - nRem (runExplore d v₀ ord r_a) : ℕ) : ℝ) / (Fintype.card V : ℝ) <
      min (ε / 4) ((1 - ∑' k : ℕ, (p k).toReal * ξ ^ k) / 8))
    (hvert : ∀ j < max M_q (j₀ + 1), ∀ r ∈ ({r_b, r_c + 1} : Finset ℕ),
      |(unpertVertCount ord j r : ℝ) / (Fintype.card V : ℝ) - (p j).toReal * ξ ^ j| < 3 * θ / 8)
    (htot : ∀ r ∈ ({r_b, r_c + 1} : Finset ℕ),
      |weightedSurv (fun _ ↦ (1 : ℝ)) r ord / (Fintype.card V : ℝ) -
        ∑' k : ℕ, (p k).toReal * ξ ^ k| < 3 * θ / 8)
    (hstub : ∀ r ∈ ({r_b, r_c + 1} : Finset ℕ),
      |(unpertStubCount ord r : ℝ) / (Fintype.card V : ℝ) -
        (∑' k : ℕ, (k : ℝ) * (p k).toReal) * ξ ^ 2| < 3 * θ / 8)
    (hcond : ¬ ∃ (r : Fin (2 * m)) (hce : isCompEnd v₀ ord r.val),
      firstCompEndFrom v₀ ord r_a = some r ∧
      GoodW d M_q N_q η_q (tiltedPMF p ξ hp1 hξ)
        (∑' j : ℕ, (j : ℝ) * (tiltedPMF p ξ hp1 hξ j).toReal) (univ \ awakeMid v₀ ord r.val) ∧
      ∃ K' : (restrictConfigOfCompEnd hm v₀ ord hce).toSimpleGraph.ConnectedComponent,
        ε * (Fintype.card V : ℝ) ≤
          (#(@Finset.filter _ (· ∈ K'.supp) (Classical.decPred _) univ) : ℝ)) :
    ∃ K : (configOfOrd hm v₀ ord).toSimpleGraph.ConnectedComponent,
      |(#((@Finset.filter _ (· ∈ K.supp) (Classical.decPred _) univ).filter
          (fun v ↦ d v = j₀)) : ℝ) / (Fintype.card V : ℝ) - (p j₀).toReal * (1 - ξ ^ j₀)| < ε ∧
      (1 - ∑' k : ℕ, (p k).toReal * ξ ^ k) / 2 * (Fintype.card V : ℝ) ≤
        (#(@Finset.filter _ (· ∈ K.supp) (Classical.decPred _) univ) : ℝ) ∧
      ∀ K' : (configOfOrd hm v₀ ord).toSimpleGraph.ConnectedComponent, K' ≠ K →
        (#(@Finset.filter _ (· ∈ K'.supp) (Classical.decPred _) univ) : ℝ) <
          ε * (Fintype.card V : ℝ) := by
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  let μ : ℝ := ∑' k : ℕ, (k : ℝ) * (p k).toReal
  let g_ξ : ℝ := ∑' k : ℕ, (p k).toReal * ξ ^ k
  obtain ⟨R₁, R₂, hR₂_lt, hR₁_le, hR₂_ge, hR₂_le_rc, hR₁_st, hR₂_ce, hfirst, hex_mid,
    hKne, hKreach, hKclosed, htrich⟩ :=
    supercritical_stopping_bounds hm v₀ ord
      (fun s ↦ μ * s ^ 2 - ∑' j : ℕ, (j : ℝ) * (p j).toReal * s ^ j)
      hγ_pos h4γ_pos h4γ_neg hV_pos h3_lt hmax_γ hra_rb hrb_rc (by omega)
      hΦ_nonneg hΦ_pos hΦ_neg hunif
  set B := if R₁ = 0 then (∅ : Finset V) else awakeMid v₀ ord (R₁ - 1)
  set K_verts := awakeMid v₀ ord R₂ \ B
  set W := univ \ awakeMid v₀ ord R₂
  set G := (configOfOrd hm v₀ ord).toSimpleGraph
  have hex_div : (excessStubsMid v₀ ord R₂ : ℝ) / n < θ / 4 := by rw [div_lt_iff₀ hV_pos]; nlinarith
  have hex_aw_div : (#(excessAwakeMid v₀ ord R₂) : ℝ) / n < θ / 4 :=
    (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_excessAwakeMid_le_excessStubsMid v₀ ord hR₂_lt.le)) hV_pos.le).trans_lt
      hex_div
  obtain ⟨hU_vert, hU_tot, hU_stub⟩ := unpert_sdiff_remVerts hm v₀ ord hR₂_ce
  have hrb_le_R21 : r_b ≤ R₂ + 1 := by omega
  have hR21_le_rc1 : R₂ + 1 ≤ r_c + 1 := by omega
  have hrb_mem : r_b ∈ ({r_b, r_c + 1} : Finset ℕ) := mem_insert_self _ _
  have hrc1_mem : r_c + 1 ∈ ({r_b, r_c + 1} : Finset ℕ) := mem_insert_of_mem (mem_singleton_self _)
  have hdiv : ∀ {a b : ℝ}, a ≤ b → a / n ≤ b / n :=
    fun h ↦ div_le_div_of_nonneg_right h hV_pos.le
  have hW_vert : ∀ j < max M_q (j₀ + 1),
      |(#(W.filter (fun v : V ↦ d v = j)) : ℝ) / n - (p j).toReal * ξ ^ j| < θ := fun j hj ↦
    sandwich_sub_bound (hdiv (Nat.cast_le.mpr (unpertVertCount_antitone ord j hR21_le_rc1)))
      (hdiv (Nat.cast_le.mpr (unpertVertCount_antitone ord j hrb_le_R21)))
      (by rw [hU_vert j, Nat.cast_add, add_div]) (div_nonneg (Nat.cast_nonneg _) hV_pos.le)
      ((hdiv (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))).trans_lt hex_aw_div)
      (hvert j hj (r_c + 1) hrc1_mem) (hvert j hj r_b hrb_mem)
  have hW_tot : |(#W : ℝ) / n - g_ξ| < θ :=
    sandwich_sub_bound
      (hdiv (weightedSurv_antitone_of_nonneg (fun _ ↦ zero_le_one) ord hR21_le_rc1))
      (hdiv (weightedSurv_antitone_of_nonneg (fun _ ↦ zero_le_one) ord hrb_le_R21))
      (by rw [hU_tot, add_div]) (div_nonneg (Nat.cast_nonneg _) hV_pos.le) hex_aw_div
      (htot (r_c + 1) hrc1_mem) (htot r_b hrb_mem)
  have hW_stub : |((∑ v ∈ W, d v : ℕ) : ℝ) / n - μ * ξ ^ 2| < θ :=
    sandwich_sub_bound (hdiv (Nat.cast_le.mpr (unpertStubCount_antitone ord hR21_le_rc1)))
      (hdiv (Nat.cast_le.mpr (unpertStubCount_antitone ord hrb_le_R21)))
      (by rw [hU_stub, Nat.cast_add, add_div]) (div_nonneg (Nat.cast_nonneg _) hV_pos.le) hex_div
      (hstub (r_c + 1) hrc1_mem) (hstub r_b hrb_mem)
  have hgoodW := goodW_of_sandwich W hp1 hξ hfix hθ_g hθ_rat1 hθ_rat2 hV_pos hNq_lt hmax_q
    (fun j hj ↦ hW_vert j (hj.trans_le (le_max_left _ _))) hW_tot hW_stub
  have hB_sub : B ⊆ awakeMid v₀ ord R₂ := by
    dsimp only [B]; split_ifs with h0
    · exact empty_subset _
    · exact awakeMid_subset_of_lt hm v₀ ord (by omega) hR₂_lt.le
  have hB_card : #B ≤ 2 * m - nRem (runExplore d v₀ ord r_a) := by
    dsimp only [B]; split_ifs with h0
    · simp
    · have h1 := card_awakeMid_le_two_mul_sub_nRem hm v₀ ord (hR₁_st.resolve_left h0)
      rw [show R₁ - 1 + 1 = R₁ by omega] at h1
      have h2 := nRem_antitone v₀ ord hR₁_le; omega
  have hB_div_lt : (#B : ℝ) / n < min (ε / 4) ((1 - g_ξ) / 8) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hB_card) hV_pos.le).trans_lt hB_bound
  have hpart_tot : #K_verts + #B + #W = Fintype.card V := by
    have h1 : #K_verts + #B = #(awakeMid v₀ ord R₂) := card_sdiff_add_card_eq_card hB_sub
    have h2 : #W + #(awakeMid v₀ ord R₂) = #univ := card_sdiff_add_card_eq_card (subset_univ _)
    rw [card_univ] at h2; omega
  have hpart_j₀ : #(K_verts.filter (fun v ↦ d v = j₀)) + #(B.filter (fun v ↦ d v = j₀)) +
      #(W.filter (fun v ↦ d v = j₀)) = #(univ.filter (fun v ↦ d v = j₀)) := by
    have h1 : #(K_verts.filter (fun v ↦ d v = j₀)) + #(B.filter (fun v ↦ d v = j₀)) =
        #((awakeMid v₀ ord R₂).filter (fun v ↦ d v = j₀)) := by
      rw [show K_verts.filter (fun v ↦ d v = j₀) =
        (awakeMid v₀ ord R₂).filter (fun v ↦ d v = j₀) \ B.filter (fun v ↦ d v = j₀) by
          ext v; simp only [K_verts, mem_filter, mem_sdiff]; tauto]
      exact card_sdiff_add_card_eq_card (filter_subset_filter _ hB_sub)
    have h2 : #(W.filter (fun v ↦ d v = j₀)) +
        #((awakeMid v₀ ord R₂).filter (fun v ↦ d v = j₀)) = #(univ.filter (fun v ↦ d v = j₀)) := by
      rw [show W.filter (fun v ↦ d v = j₀) =
        univ.filter (fun v ↦ d v = j₀) \ (awakeMid v₀ ord R₂).filter (fun v ↦ d v = j₀) by
          ext v; simp only [W, mem_filter, mem_sdiff, mem_univ, true_and]; tauto]
      exact card_sdiff_add_card_eq_card (filter_subset_filter _ (subset_univ _))
    omega
  obtain ⟨u₀, hu₀⟩ := hKne
  let K : G.ConnectedComponent := G.connectedComponentMk u₀
  have hK_supp : univ.filter (· ∈ K.supp) = K_verts := by
    ext v
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.ConnectedComponent.mem_supp_iff, K]
    refine ⟨fun hEq ↦ ?_,
      fun hv ↦ (SimpleGraph.ConnectedComponent.eq.mpr (hKreach u₀ hu₀ v hv)).symm⟩
    obtain ⟨walk⟩ := (SimpleGraph.ConnectedComponent.eq.mp hEq).symm
    clear hEq; induction walk with
    | nil => exact hu₀
    | @cons a b _ hadj _ ih => exact ih (hKclosed a hu₀ b hadj)
  refine ⟨K, ?_, ?_, ?_⟩
  · rw [hK_supp]
    have hcast : (#(K_verts.filter (fun v ↦ d v = j₀)) : ℝ) +
        (#(B.filter (fun v ↦ d v = j₀)) : ℝ) + (#(W.filter (fun v ↦ d v = j₀)) : ℝ) =
        (#(univ.filter (fun v ↦ d v = j₀)) : ℝ) := by exact_mod_cast hpart_j₀
    have hsum_j₀ : (#(K_verts.filter (fun v ↦ d v = j₀)) : ℝ) / n =
        (#(univ.filter (fun v ↦ d v = j₀)) : ℝ) / n - (#(W.filter (fun v ↦ d v = j₀)) : ℝ) / n -
          (#(B.filter (fun v ↦ d v = j₀)) : ℝ) / n := by
      rw [show (#(K_verts.filter (fun v ↦ d v = j₀)) : ℝ) =
        (#(univ.filter (fun v ↦ d v = j₀)) : ℝ) - (#(W.filter (fun v ↦ d v = j₀)) : ℝ) -
          (#(B.filter (fun v ↦ d v = j₀)) : ℝ) by linarith]; ring
    have hWj₀ := abs_lt.mp ((hW_vert j₀ (lt_of_lt_of_le (Nat.lt_succ_self j₀)
      (le_max_right _ _))).trans_le hθ_eps)
    have hBj₀_nn : 0 ≤ (#(B.filter (fun v ↦ d v = j₀)) : ℝ) / n :=
      div_nonneg (Nat.cast_nonneg _) hV_pos.le
    have hBj₀_lt : (#(B.filter (fun v ↦ d v = j₀)) : ℝ) / n < ε / 4 :=
      ((div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hV_pos.le).trans_lt hB_div_lt).trans_le
        (min_le_left _ _)
    rw [hsum_j₀, mul_sub, mul_one, abs_lt]
    constructor <;> linarith [(abs_lt.mp hdeg_j₀).1, (abs_lt.mp hdeg_j₀).2]
  · rw [hK_supp]
    have hcast : (#K_verts : ℝ) + (#B : ℝ) + (#W : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast hpart_tot
    have hdiv : (#K_verts : ℝ) / n = 1 - (#W : ℝ) / n - (#B : ℝ) / n := by
      rw [show (#K_verts : ℝ) = n - (#W : ℝ) - (#B : ℝ) by dsimp only [n]; linarith,
        sub_div, sub_div, div_self hV_pos.ne']
    exact (le_div_iff₀ hV_pos).mp
      (by linarith [(abs_lt.mp hW_tot).2, hθ_size, hB_div_lt.trans_le (min_le_right _ _)])
  · intro K' hne
    obtain ⟨w, hw⟩ := K'.exists_rep
    have hw' : G.connectedComponentMk w = K' := hw
    have hw_not_K : w ∉ K_verts := fun hwK ↦ hne <| by
      rw [← hw']
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp
        (mem_filter.mp (hK_supp.symm ▸ hwK)).2
    obtain ⟨S', hS'_iff, hcases⟩ := htrich w hw_not_K
    have hS'_eq : univ.filter (· ∈ K'.supp) = S' := by
      ext v
      rw [mem_filter, and_iff_right (mem_univ v), SimpleGraph.ConnectedComponent.mem_supp_iff,
        ← hw', SimpleGraph.ConnectedComponent.eq, hS'_iff]
      exact ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩
    rw [hS'_eq]
    rcases hcases with ⟨_, hsing⟩ | ⟨_, _, hleB⟩ | hsubW
    · rw [hsing, card_singleton, Nat.cast_one]; exact h1_lt
    · have h1 : (#S' : ℝ) / n < ε / 4 :=
        ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hleB) hV_pos.le).trans_lt hB_bound).trans_le
          (min_le_left _ _)
      nlinarith [(div_lt_iff₀ hV_pos).mp h1]
    · have hK'W : ∀ v ∈ K'.supp, v ∈ W := fun v hv ↦
        hsubW (hS'_eq ▸ mem_filter.mpr ⟨mem_univ v, hv⟩)
      obtain ⟨K'', hK''_eq⟩ := restrictConfigOfCompEnd_comp_card hm v₀ ord (r := ⟨R₂, hR₂_lt⟩)
        hR₂_ce K' hK'W
      by_contra hge; push Not at hge
      have hcard_eq : #(univ.filter (· ∈ K''.supp)) = #S' :=
        (by congr 1 : #(univ.filter (· ∈ K''.supp)) =
          #(@Finset.filter _ (· ∈ K''.supp) (Classical.decPred _) univ)).trans
        (hK''_eq.trans ((by congr 1 :
          #(@Finset.filter _ (· ∈ K'.supp) (Classical.decPred _) univ) =
            #(univ.filter (· ∈ K'.supp))).trans (congrArg Finset.card hS'_eq)))
      exact hcond ⟨⟨R₂, hR₂_lt⟩, hR₂_ce, hfirst, hgoodW, K'', by rwa [hcard_eq]⟩

private theorem ordProb_pair_lt {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {m : ℕ}
    {a b : ℕ} {c : ℝ} (hc : 0 ≤ c) {P : ℕ → StubOrder d m → Prop}
    (hP : ∀ r ∈ ({a, b} : Finset ℕ), @ordProb _ _ _ d m (P r) (Classical.decPred _) < c) :
    @ordProb _ _ _ d m (fun ord ↦ ∃ r ∈ ({a, b} : Finset ℕ), P r ord) (Classical.decPred _) <
      2 * c := by
  classical
  refine (ordProb_congr_dec.trans_le (ordProb_biUnion_le ({a, b} : Finset ℕ) P)).trans_lt
    ((sum_lt_sum_of_nonempty ⟨a, mem_insert_self _ _⟩ fun r hr ↦
      ordProb_congr_dec.trans_lt (hP r hr)).trans_le ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_two) hc

private theorem ordProb_chebyshev_pair_bounds {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → ℕ} {m : ℕ} (hm : degreeSequenceSum d = 2 * m) (hm1 : 1 ≤ m) (v₀ : V)
    (M_star r_a r_b r_c : ℕ) {α μ θ δ η_stub : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hθ : 0 < θ) (hδ : 0 < δ) (hV_pos : 0 < (Fintype.card V : ℝ))
    (h2m_ub : (2 * m : ℝ) < 2 * μ * (Fintype.card V : ℝ))
    (hmax_stub : (maxDeg d : ℝ) / (Fintype.card V : ℝ) < η_stub)
    (hη_stub_eq : η_stub = (δ / 64) * (θ / 8) ^ 2 / (2 * μ))
    (hN_nrem : (16 * μ) / ((α * μ) ^ 2 * (δ / 16)) < (Fintype.card V : ℝ))
    (hN_vert : (2 * (M_star : ℝ) + 1) / ((θ / 8) ^ 2 * (δ / 8)) < (Fintype.card V : ℝ))
    (hN_tot : 1 / ((θ / 8) ^ 2 * (δ / 32)) < (Fintype.card V : ℝ)) (hra_le : r_a ≤ 2 * m) :
    let n : ℝ := (Fintype.card V : ℝ)
    @ordProb _ _ _ d m (fun ord ↦
      α * μ + 3 / n ≤ |(nRem (runExplore d v₀ ord r_a) : ℝ) / n -
        ((degreeSequenceSum d : ℝ) / n) * (((2 * m - r_a : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2|)
      (Classical.decPred _) < δ / 16 ∧
    @ordProb _ _ _ d m (fun ord ↦ ∃ j ∈ range M_star, ∃ r ∈ ({r_b, r_c + 1} : Finset ℕ),
      (θ / 8) * n ≤ |(unpertVertCount ord j r : ℝ) -
        (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) * fallingProb (2 * m) r j|)
      (Classical.decPred _) < δ / 8 ∧
    @ordProb _ _ _ d m (fun ord ↦ ∃ r ∈ ({r_b, r_c + 1} : Finset ℕ),
      (θ / 8) * n ≤ |weightedSurv (fun _ ↦ (1 : ℝ)) r ord -
        ∑ v : V, (1 : ℝ) * fallingProb (2 * m) r (d v)|) (Classical.decPred _) < δ / 16 ∧
    @ordProb _ _ _ d m (fun ord ↦ ∃ r ∈ ({r_b, r_c + 1} : Finset ℕ),
      (θ / 8) * n ≤ |(unpertStubCount ord r : ℝ) -
        ∑ v : V, (d v : ℝ) * fallingProb (2 * m) r (d v)|) (Classical.decPred _) < δ / 16 := by
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  have hθn : 0 < (θ / 8) * n := mul_pos (by positivity) hV_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (ordProb_nRem_div_card_le hm hm1 v₀ hra_le (mul_pos hα hμ)).trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    have h2 : 16 * μ < n * ((α * μ) ^ 2 * (δ / 16)) := (div_lt_iff₀ (by positivity)).mp hN_nrem
    nlinarith
  · have hpair : ∀ j ∈ range M_star,
        ordProb (d := d) (m := m) (fun ord ↦ ∃ r ∈ ({r_b, r_c + 1} : Finset ℕ),
          (θ / 8) * n ≤ |(unpertVertCount ord j r : ℝ) -
            (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) * fallingProb (2 * m) r j|) ≤
        2 / ((θ / 8) ^ 2 * n) := fun j _ ↦ by
      have hpt : ∀ r ∈ ({r_b, r_c + 1} : Finset ℕ),
          ordProb (d := d) (m := m) (fun ord ↦
            (θ / 8) * n ≤ |(unpertVertCount ord j r : ℝ) -
              (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) * fallingProb (2 * m) r j|) ≤
          1 / ((θ / 8) ^ 2 * n) := fun r _ ↦
        (ordProb_unpertVertCount_chebyshev hm j r (ε := (θ / 8) * n) hθn).trans
          ((div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (sq_nonneg _)).trans_eq
            (by dsimp only [n]; field_simp [hV_pos.ne']))
      calc _ ≤ ∑ r ∈ ({r_b, r_c + 1} : Finset ℕ), _ := ordProb_biUnion_le _ _
        _ ≤ ∑ _r ∈ ({r_b, r_c + 1} : Finset ℕ), (1 / ((θ / 8) ^ 2 * n)) := sum_le_sum hpt
        _ ≤ 2 * (1 / ((θ / 8) ^ 2 * n)) := by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_two) (by positivity)
        _ = 2 / ((θ / 8) ^ 2 * n) := by ring
    have hsum_le : _ ≤ (2 * (M_star : ℝ)) / ((θ / 8) ^ 2 * n) :=
      (ordProb_biUnion_le (range M_star) _).trans
        ((sum_le_sum hpair).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul]; ring))
    refine (ordProb_congr_dec.trans_le hsum_le).trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
    linarith [(div_lt_iff₀ (by positivity)).mp hN_vert]
  · refine (ordProb_pair_lt (c := δ / 32) (by positivity) fun r _ ↦ ?_).trans_eq (by ring)
    have hch := ordProb_weightedSurv_chebyshev hm (w := fun _ ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) r (ε := (θ / 8) * n) hθn
    have hsum1 : (∑ _v : V, (1 : ℝ) ^ 2) / ((θ / 8) * n) ^ 2 = 1 / ((θ / 8) ^ 2 * n) := by
      simp only [one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one]
      dsimp only [n]; field_simp [hV_pos.ne']
    rw [hsum1] at hch
    refine hch.trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
    linarith [(div_lt_iff₀ (by positivity)).mp hN_tot]
  · refine (ordProb_pair_lt (c := δ / 32) (by positivity) fun r _ ↦ ?_).trans_eq (by ring)
    refine (ordProb_unpertStubCount_chebyshev hm r (ε := (θ / 8) * n) hθn).trans_lt ?_
    rw [show ((2 * m : ℝ) * (maxDeg d : ℝ)) / ((θ / 8) * n) ^ 2 =
      (((2 * m : ℝ) / n) * ((maxDeg d : ℝ) / n)) / (θ / 8) ^ 2 by field_simp [hV_pos.ne'],
      div_lt_iff₀ (by positivity)]
    have hprod := mul_lt_mul' ((div_lt_iff₀ hV_pos).mpr h2m_ub).le hmax_stub (by positivity)
      (by positivity)
    have hsimp : (2 * μ) * η_stub = (δ / 64) * (θ / 8) ^ 2 := by
      rw [hη_stub_eq]; field_simp [hμ.ne']
    nlinarith [sq_pos_of_pos (by positivity : 0 < θ / 8)]

private theorem rank_grid_bounds {ξ α : ℝ} {m : ℕ}
    (hα : 0 < α) (h2α_ξ : 2 * α < ξ) (h2α_1ξ : 2 * α < 1 - ξ)
    (hm1 : 1 ≤ m) (h2m_gt : 2 / α < (2 * m : ℝ)) :
    let r_a : ℕ := Nat.floor (α * (2 * m : ℝ))
    let r_b : ℕ := Nat.floor ((1 - ξ - α) * (2 * m : ℝ))
    let r_c : ℕ := Nat.floor ((1 - ξ + α) * (2 * m : ℝ))
    r_a ≤ r_b ∧ r_b ≤ r_c ∧ r_c + 1 ≤ 2 * m ∧
    1 - α ≤ ((2 * m - r_a : ℕ) : ℝ) / (2 * m : ℝ) ∧
    ((2 * m - r_a : ℕ) : ℝ) / (2 * m : ℝ) ≤ 1 - α / 2 ∧
    ξ + α ≤ ((2 * m - r_b : ℕ) : ℝ) / (2 * m : ℝ) ∧
    ((2 * m - r_b : ℕ) : ℝ) / (2 * m : ℝ) ≤ ξ + 2 * α ∧
    ξ - α ≤ ((2 * m - r_c : ℕ) : ℝ) / (2 * m : ℝ) ∧
    ((2 * m - r_c : ℕ) : ℝ) / (2 * m : ℝ) ≤ ξ - α / 2 ∧
    ξ - 2 * α ≤ ((2 * m - (r_c + 1) : ℕ) : ℝ) / (2 * m : ℝ) ∧
    ((2 * m - (r_c + 1) : ℕ) : ℝ) / (2 * m : ℝ) ≤ ξ + 2 * α := by
  have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  let r_a : ℕ := Nat.floor (α * (2 * m : ℝ))
  let r_b : ℕ := Nat.floor ((1 - ξ - α) * (2 * m : ℝ))
  let r_c : ℕ := Nat.floor ((1 - ξ + α) * (2 * m : ℝ))
  have hra_rb : r_a ≤ r_b := Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) h2m_pos.le)
  have hrb_rc : r_b ≤ r_c := Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) h2m_pos.le)
  have h1_lt : (1 : ℝ) < (α / 2) * (2 * m : ℝ) := by linarith [(div_lt_iff₀ hα).mp h2m_gt]
  have hrc_le_real : (r_c : ℝ) ≤ (1 - ξ + α) * (2 * m : ℝ) :=
    Nat.floor_le (mul_nonneg (by linarith : 0 ≤ 1 - ξ + α) h2m_pos.le)
  have hrc1_le : r_c + 1 ≤ 2 * m := by
    have h2 : ((r_c + 1 : ℕ) : ℝ) < ((2 * m : ℕ) : ℝ) := by
      have hmul : (1 - ξ + α) * (2 * m : ℝ) + (α / 2) * (2 * m : ℝ) < (2 * m : ℝ) := by
        have : 1 - ξ + 3 * α / 2 < 1 := by linarith
        nlinarith
      push_cast; linarith
    exact le_of_lt (by exact_mod_cast h2)
  have hs_eq : ∀ r ≤ 2 * m,
      ((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ) = 1 - (r : ℝ) / (2 * m : ℝ) := fun r hr ↦ by
    rw [Nat.cast_sub hr, Nat.cast_mul, Nat.cast_ofNat, sub_div, div_self h2m_pos.ne']
  have hs_rc_ub : ((2 * m - r_c : ℕ) : ℝ) / (2 * m : ℝ) ≤ ξ - α / 2 := by
    rw [hs_eq r_c (by omega)]
    have hgt : 1 - ξ + α / 2 < (r_c : ℝ) / (2 * m : ℝ) := by
      rw [lt_div_iff₀ h2m_pos]; linarith [Nat.sub_one_lt_floor ((1 - ξ + α) * (2 * m : ℝ))]
    linarith
  refine ⟨hra_rb, hrb_rc, hrc1_le, ?_, ?_, ?_, ?_, ?_, hs_rc_ub, ?_, ?_⟩
  · rw [hs_eq r_a (by omega)]
    linarith [(div_le_iff₀ h2m_pos).mpr (Nat.floor_le (mul_nonneg hα.le h2m_pos.le))]
  · rw [hs_eq r_a (by omega)]
    have hgt : α / 2 < (r_a : ℝ) / (2 * m : ℝ) := by
      rw [lt_div_iff₀ h2m_pos]; linarith [Nat.sub_one_lt_floor (α * (2 * m : ℝ))]
    linarith
  · rw [hs_eq r_b (by omega)]
    linarith [(div_le_iff₀ h2m_pos).mpr
      (Nat.floor_le (mul_nonneg (by linarith : 0 ≤ 1 - ξ - α) h2m_pos.le))]
  · rw [hs_eq r_b (by omega)]
    have hgt : 1 - ξ - 2 * α < (r_b : ℝ) / (2 * m : ℝ) := by
      rw [lt_div_iff₀ h2m_pos]
      have : (1 - ξ - 2 * α) * (2 * m : ℝ) = (1 - ξ - α) * (2 * m : ℝ) - α * (2 * m : ℝ) := by ring
      linarith [Nat.sub_one_lt_floor ((1 - ξ - α) * (2 * m : ℝ))]
    linarith
  · rw [hs_eq r_c (by omega)]; linarith [(div_le_iff₀ h2m_pos).mpr hrc_le_real]
  · rw [hs_eq (r_c + 1) hrc1_le]
    have hle : ((r_c + 1 : ℕ) : ℝ) / (2 * m : ℝ) ≤ 1 - ξ + 2 * α := by
      rw [div_le_iff₀ h2m_pos, Nat.cast_add, Nat.cast_one]
      have : (1 - ξ + 2 * α) * (2 * m : ℝ) = (1 - ξ + α) * (2 * m : ℝ) + α * (2 * m : ℝ) := by ring
      linarith
    linarith
  · linarith [div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (by omega : 2 * m - (r_c + 1) ≤ 2 * m - r_c)) h2m_pos.le]

/-- Finite-sample supercritical giant-component degree-profile and second-component bound:
for any supercritical `p` with finite mean, `0 < p 1`, fixed point `ξ ∈ (0, 1)`, target degree
`j₀`, and tolerances `ε > 0`, `δ > 0`, every sufficiently large regular finite degree sequence
`(V, d)` approximating `p` has configuration-model probability `< δ` of failing to contain a
connected component `K` with degree-`j₀` proportion within `ε` of `p(j₀)(1 - ξ^{j₀})`, total size
at least `(1 - g_p(ξ)) / 2 * |V|`, and every other connected component of size `< ε * |V|`. -/
theorem configProb_supercritical_giant_profile (p : PMF ℕ)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hp1 : 0 < p 1)
    (hsup : (p 1 : ℝ≥0∞) <
      ∑' j : ℕ, if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * p j else 0)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1)
    (hfix : (∑' j : ℕ, (j : ℝ) * (p j).toReal * ξ ^ (j - 1)) =
      (∑' j : ℕ, (j : ℝ) * (p j).toReal) * ξ)
    (j₀ : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (M : ℕ) (η : ℝ) (N₀ : ℕ), 0 < η ∧
      ∀ {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ} {m : ℕ},
        N₀ ≤ Fintype.card V → degreeSequenceSum d = 2 * m →
        (∀ j < M,
          |(#(univ.filter (fun v : V ↦ d v = j)) : ℝ) / (Fintype.card V : ℝ) -
            (p j).toReal| < η) →
        |(degreeSequenceSum d : ℝ) / (Fintype.card V : ℝ) -
          ∑' j : ℕ, (j : ℝ) * (p j).toReal| < η →
        (maxDeg d : ℝ) / (Fintype.card V : ℝ) < η →
        @configProb V _ _ d
          (fun C ↦ ¬ ∃ K : C.toSimpleGraph.ConnectedComponent,
            |(#((@Finset.filter _ (· ∈ K.supp) (Classical.decPred _) univ).filter
                (fun v ↦ d v = j₀)) : ℝ) /
                (Fintype.card V : ℝ) - (p j₀).toReal * (1 - ξ ^ j₀)| < ε ∧
            (1 - ∑' k : ℕ, (p k).toReal * ξ ^ k) / 2 * (Fintype.card V : ℝ) ≤
              (#(@Finset.filter _ (· ∈ K.supp) (Classical.decPred _) univ) : ℝ) ∧
            ∀ K' : C.toSimpleGraph.ConnectedComponent, K' ≠ K →
              (#(@Finset.filter _ (· ∈ K'.supp) (Classical.decPred _) univ) : ℝ) <
                ε * (Fintype.card V : ℝ))
          (Classical.decPred _) < δ := by
  classical
  let μ : ℝ := ∑' j : ℕ, (j : ℝ) * (p j).toReal
  let g_ξ : ℝ := ∑' k : ℕ, (p k).toReal * ξ ^ k
  have hμ_pos : 0 < μ :=
    (by simpa using ENNReal.toReal_pos hp1.ne' (p.apply_ne_top 1) :
      0 < (1 : ℕ) * (p 1).toReal).trans_le (hmean.le_tsum 1 fun _ _ ↦ by positivity)
  have hg_pos : 0 < g_ξ := pgf_pos_of_pos_one p hp1 hξ
  have h1mg_pos : 0 < 1 - g_ξ := one_sub_pgf_pos p hp1 hξ
  have hsigns := supercritical_pgf_signs p hmean hp1 hsup hξ hfix
  let q : PMF ℕ := tiltedPMF p ξ hp1 hξ
  obtain ⟨M_q, η_q, N_q, hη_q, hsub_q⟩ := configProb_largestComp_ge_le_of_not_supercritical q
    (tiltedPMF_summable_mean p ξ hp1 hξ) (tiltedPMF_one_pos p ξ hp1 hξ)
    (tiltedPMF_not_supercritical p ξ hp1 hξ hfix hsigns.1) hε (by linarith : 0 < δ / 4)
  let M_star : ℕ := max M_q (j₀ + 1); let C_rat : ℝ := max 1 μ
  have hC_rat_pos : 0 < C_rat := lt_of_lt_of_le zero_lt_one (le_max_left 1 μ)
  let θ : ℝ := min (g_ξ / 2)
    (min (η_q * g_ξ ^ 2 / (2 * (g_ξ + C_rat))) (min (ε / 2) ((1 - g_ξ) / 4)))
  have hθ_pos : 0 < θ :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hθ_g : θ ≤ g_ξ / 2 := min_le_left _ _
  have hθ_rat : θ ≤ η_q * g_ξ ^ 2 / (2 * (g_ξ + C_rat)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hθ_eps : θ ≤ ε / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθ_size : θ ≤ (1 - g_ξ) / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hθ_rat1 : (2 * (g_ξ + 1) / g_ξ ^ 2) * θ ≤ η_q := by
    calc (2 * (g_ξ + 1) / g_ξ ^ 2) * θ
        ≤ (2 * (g_ξ + C_rat) / g_ξ ^ 2) * (η_q * g_ξ ^ 2 / (2 * (g_ξ + C_rat))) :=
          mul_le_mul (div_le_div_of_nonneg_right (by linarith [le_max_left 1 μ]) (sq_nonneg _))
            hθ_rat hθ_pos.le (by positivity)
      _ = η_q := by field_simp [hg_pos.ne', (by positivity : 0 < g_ξ + C_rat).ne']
  have hθ_rat2 : (2 * (g_ξ + μ) / g_ξ ^ 2) * θ ≤ η_q := by
    calc (2 * (g_ξ + μ) / g_ξ ^ 2) * θ
        ≤ (2 * (g_ξ + C_rat) / g_ξ ^ 2) * (η_q * g_ξ ^ 2 / (2 * (g_ξ + C_rat))) :=
          mul_le_mul (div_le_div_of_nonneg_right (by linarith [le_max_right 1 μ]) (sq_nonneg _))
            hθ_rat hθ_pos.le (by positivity)
      _ = η_q := by field_simp [hg_pos.ne', (by positivity : 0 < g_ξ + C_rat).ne']
  obtain ⟨α, m_pos, m_neg, hα_pos, hm_pos, hm_neg, h2α_lt, hα_c, hcont_ξ, hm_pos_b, hm_neg_b⟩ :=
    exists_alpha_and_margins p hmean hp1 hsup hξ hfix M_star hθ_pos
      (lt_min (by positivity : 0 < ε / (32 * μ)) (by positivity : 0 < (1 - g_ξ) / (64 * μ)))
  have h8αμ : 8 * α * μ < min (ε / 4) ((1 - g_ξ) / 8) := lt_min
    (by linarith [(lt_div_iff₀ (by positivity : 0 < 32 * μ)).mp (hα_c.trans_le (min_le_left _ _))])
    (by linarith [(lt_div_iff₀ (by positivity : 0 < 64 * μ)).mp (hα_c.trans_le (min_le_right _ _))])
  let γ : ℝ := min (m_pos / 4) (min (m_neg / 4) (θ / 8))
  have hγ_pos : 0 < γ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h4γ_pos : 4 * γ ≤ m_pos := by linarith [min_le_left (m_pos / 4) (min (m_neg / 4) (θ / 8))]
  have h4γ_neg : 4 * γ ≤ m_neg := by
    linarith [(min_le_right (m_pos / 4) _).trans (min_le_left (m_neg / 4) (θ / 8))]
  have h8γ_θ : 8 * γ ≤ θ := by
    linarith [(min_le_right (m_pos / 4) _).trans (min_le_right (m_neg / 4) (θ / 8))]
  obtain ⟨M₁, η₁, N₁, hη₁, hunif_p⟩ :=
    ordProb_uniform_unpertActive p hmean hp1 hγ_pos (by linarith : 0 < δ / 4)
  obtain ⟨η₂, N₂, hη₂, happrox_v⟩ :=
    exists_approx_unpertVertMean_all p M_star (by linarith : 0 < θ / 8)
  obtain ⟨M₃, η₃, N₃, hη₃, happrox_tot⟩ := approx_unpertTotalVertMean p (by linarith : 0 < θ / 8)
  obtain ⟨M₄, η₄, N₄, hη₄, happrox_stub⟩ :=
    approx_unpertStubMean p hmean (by linarith : 0 < θ / 8)
  let M : ℕ := max M₁ (max M_star (max M₃ M₄))
  let η_stub : ℝ := (δ / 64) * (θ / 8) ^ 2 / (2 * μ)
  let η : ℝ := min (min η₁ η₂) (min (min η₃ η₄)
    (min (min (μ / 2) (ε / 4)) (min γ (min (η_q * (g_ξ / 2)) η_stub))))
  have hη_pos : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min (lt_min hη₃ hη₄)
    (lt_min (lt_min (by positivity) (by positivity))
      (lt_min hγ_pos (lt_min (by positivity) (by positivity)))))
  let N_a : ℕ := max (Nat.ceil (4 / (α * μ)) + 2) (Nat.ceil (3 / γ) + 2)
  let N_b : ℕ := max (Nat.ceil (3 / (α * μ)) + 2)
    (Nat.ceil ((16 * μ) / ((α * μ) ^ 2 * (δ / 16))) + 2)
  let N_c : ℕ := max (Nat.ceil ((2 * (M_star : ℝ) + 1) / ((θ / 8) ^ 2 * (δ / 8))) + 2)
    (Nat.ceil (1 / ((θ / 8) ^ 2 * (δ / 32))) + 2)
  let N_d : ℕ := max (Nat.ceil (2 * (N_q : ℝ) / g_ξ) + 2) (Nat.ceil (1 / ε) + 2)
  let N₀ : ℕ := max (max (max N₁ N₂) (max N₃ N₄)) (max (max N_a N_b) (max N_c N_d))
  refine ⟨M, η, N₀, hη_pos, fun {V} _ _ {d} {m} hN hm hdeg hsum hmax ↦ ?_⟩
  have hη_le1 : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hη_le2 : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hη_le3 : η ≤ η₃ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη_le4 : η ≤ η₄ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη_le_μ : η ≤ μ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hη_le_eps : η ≤ ε / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hη_le_γ : η ≤ γ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη_le_q : η ≤ η_q * (g_ξ / 2) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hη_le_stub : η ≤ η_stub := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hN_L : max (max N₁ N₂) (max N₃ N₄) ≤ Fintype.card V := (le_max_left _ _).trans hN
  have hN_R : max (max N_a N_b) (max N_c N_d) ≤ Fintype.card V := (le_max_right _ _).trans hN
  have hN1 : N₁ ≤ Fintype.card V := ((le_max_left _ _).trans (le_max_left _ _)).trans hN_L
  have hN2 : N₂ ≤ Fintype.card V := ((le_max_right _ _).trans (le_max_left _ _)).trans hN_L
  have hN3 : N₃ ≤ Fintype.card V := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_L
  have hN4 : N₄ ≤ Fintype.card V := ((le_max_right _ _).trans (le_max_right _ _)).trans hN_L
  have hNa : N_a ≤ Fintype.card V := ((le_max_left _ _).trans (le_max_left _ _)).trans hN_R
  have hNb : N_b ≤ Fintype.card V := ((le_max_right _ _).trans (le_max_left _ _)).trans hN_R
  have hNc : N_c ≤ Fintype.card V := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_R
  have hNd : N_d ≤ Fintype.card V := ((le_max_right _ _).trans (le_max_right _ _)).trans hN_R
  have hV_ge2 : 2 ≤ Fintype.card V := (Nat.le_add_left 2 _).trans ((le_max_left _ _).trans hNa)
  let n : ℝ := (Fintype.card V : ℝ)
  have hV_pos : 0 < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by decide) hV_ge2)
  have hceil_lt : ∀ {x : ℝ}, Nat.ceil x + 2 ≤ Fintype.card V → x < n := fun {x} h ↦
    (Nat.le_ceil x).trans_lt (Nat.cast_lt.mpr (Nat.lt_of_lt_of_le (by omega) h))
  have hhm : (degreeSequenceSum d : ℝ) = (2 * m : ℝ) := by exact_mod_cast hm
  have h2m_lb : (μ / 2) * n < (2 * m : ℝ) :=
    (lt_div_iff₀ hV_pos).mp (by rw [← hhm]; linarith [(abs_lt.mp (hsum.trans_le hη_le_μ)).1])
  have h2m_ub : (2 * m : ℝ) < 2 * μ * n :=
    (div_lt_iff₀ hV_pos).mp (by rw [← hhm]; linarith [(abs_lt.mp (hsum.trans_le hη_le_μ)).2])
  have h2m_gt_2α : 2 / α < (2 * m : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left (hceil_lt ((le_max_left _ _).trans hNa))
      (by positivity : 0 < μ / 2)
    have hsimp : (μ / 2) * (4 / (α * μ)) = 2 / α := by field_simp [hμ_pos.ne', hα_pos.ne']; ring
    linarith
  have h2α_ξ : 2 * α < ξ := h2α_lt.trans_le (min_le_left _ _)
  have h2α_1ξ : 2 * α < 1 - ξ := h2α_lt.trans_le (min_le_right _ _)
  have hm1 : 1 ≤ m := by
    have h4 : (4 : ℝ) < ((2 * m : ℕ) : ℝ) := by
      have : (4 : ℝ) < 2 / α := by rw [lt_div_iff₀ hα_pos]; linarith [hξ.2]
      push_cast; linarith
    have : 4 < 2 * m := by exact_mod_cast h4
    omega
  have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  have h3_lt_γ : 3 / n < γ := (div_lt_iff₀ hV_pos).mpr
    (by have := hceil_lt ((le_max_right _ _).trans hNa); rwa [div_lt_iff₀ hγ_pos, mul_comm] at this)
  have h3_lt_αμ : 3 / n < α * μ := (div_lt_iff₀ hV_pos).mpr
    (by have := hceil_lt ((le_max_left _ _).trans hNb)
        rwa [div_lt_iff₀ (mul_pos hα_pos hμ_pos), mul_comm] at this)
  have h1_lt_εn : 1 < ε * n := by
    have := hceil_lt ((le_max_right _ _).trans hNd); rwa [div_lt_iff₀ hε, mul_comm] at this
  have hNq_lt : (N_q : ℝ) < (g_ξ / 2) * n := by
    linarith [(div_lt_iff₀ hg_pos).mp (hceil_lt ((le_max_left _ _).trans hNd))]
  let r_a : ℕ := Nat.floor (α * (2 * m : ℝ))
  let r_b : ℕ := Nat.floor ((1 - ξ - α) * (2 * m : ℝ))
  let r_c : ℕ := Nat.floor ((1 - ξ + α) * (2 * m : ℝ))
  obtain ⟨hra_rb, hrb_rc, hrc1_le, hs_ra_lb, hs_ra_ub, hs_rb_lb, hs_rb_ub,
    hs_rc_lb, hs_rc_ub, hs_rc1_lb, hs_rc1_ub⟩ :=
    rank_grid_bounds hα_pos h2α_ξ h2α_1ξ hm1 h2m_gt_2α
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide) hV_ge2)
  let Bad1 : StubOrder d m → Prop := fun ord ↦ ∃ r ≤ 2 * m, γ ≤ |(unpertActive v₀ ord r : ℝ) / n -
    (μ * (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2 -
      ∑' j : ℕ, (j : ℝ) * (p j).toReal * (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ j)|
  let Bad2 : StubOrder d m → Prop := fun ord ↦ α * μ + 3 / n ≤
    |(nRem (runExplore d v₀ ord r_a) : ℝ) / n -
      ((degreeSequenceSum d : ℝ) / n) * (((2 * m - r_a : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2|
  let Bad3 : StubOrder d m → Prop := fun ord ↦ ∃ j ∈ range M_star,
    ∃ r ∈ ({r_b, r_c + 1} : Finset ℕ), (θ / 8) * n ≤ |(unpertVertCount ord j r : ℝ) -
      (#(univ.filter (fun v : V ↦ d v = j)) : ℝ) * fallingProb (2 * m) r j|
  let Bad4 : StubOrder d m → Prop := fun ord ↦ ∃ r ∈ ({r_b, r_c + 1} : Finset ℕ),
    (θ / 8) * n ≤ |weightedSurv (fun _ ↦ (1 : ℝ)) r ord -
      ∑ v : V, (1 : ℝ) * fallingProb (2 * m) r (d v)|
  let Bad5 : StubOrder d m → Prop := fun ord ↦ ∃ r ∈ ({r_b, r_c + 1} : Finset ℕ),
    (θ / 8) * n ≤ |(unpertStubCount ord r : ℝ) -
      ∑ v : V, (d v : ℝ) * fallingProb (2 * m) r (d v)|
  let Bad6 : StubOrder d m → Prop := fun ord ↦
    ∃ (r : Fin (2 * m)) (hce : isCompEnd v₀ ord r.val),
      firstCompEndFrom v₀ ord r_a = some r ∧
      GoodW d M_q N_q η_q q (∑' j : ℕ, (j : ℝ) * (q j).toReal) (univ \ awakeMid v₀ ord r.val) ∧
      ∃ K' : (restrictConfigOfCompEnd hm v₀ ord hce).toSimpleGraph.ConnectedComponent,
        ε * n ≤ (#(univ.filter (· ∈ K'.supp)) : ℝ)
  have hM1 : M₁ ≤ M := le_max_left _ _
  have hMs : M_star ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : M₃ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hM4 : M₄ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hP1 : ordProb (d := d) (m := m) Bad1 < δ / 4 :=
    hunif_p hN1 hm (fun j hj ↦ (hdeg j (hj.trans_le hM1)).trans_le hη_le1)
      (hsum.trans_le hη_le1) (hmax.trans_le hη_le1) v₀
  obtain ⟨hP2, hP3, hP4, hP5⟩ := ordProb_chebyshev_pair_bounds hm hm1 v₀ M_star r_a r_b r_c
    hα_pos hμ_pos hθ_pos hδ hV_pos h2m_ub (hmax.trans_le hη_le_stub) rfl
    (hceil_lt ((le_max_right _ _).trans hNb)) (hceil_lt ((le_max_left _ _).trans hNc))
    (hceil_lt ((le_max_right _ _).trans hNc))
      (hra_rb.trans (hrb_rc.trans (Nat.le_of_succ_le hrc1_le)))
  have hP6 : ordProb (d := d) (m := m) Bad6 ≤ δ / 4 := by
    rw [ordProb_congr_dec (p2 := Classical.decPred _)]
    exact ordProb_cond_compEnd_le hm v₀ r_a
      (fun ord r ↦ GoodW d M_q N_q η_q q (∑' j : ℕ, (j : ℝ) * (q j).toReal)
        (univ \ awakeMid v₀ ord r.val)) (goodW_prefix_dep v₀ M_q N_q η_q q _)
      (fun _ C ↦ ∃ K' : C.toSimpleGraph.ConnectedComponent,
        ε * n ≤ (#(univ.filter (· ∈ K'.supp)) : ℝ))
      (δ / 4) (by positivity)
      (fun ord r hfirst hgood ↦ goodW_cond_bound hm v₀ hε q hsub_q ord r hfirst hgood)
  let Target : Configuration d → Prop := fun C ↦ ¬ ∃ K : C.toSimpleGraph.ConnectedComponent,
    |(#((univ.filter (· ∈ K.supp)).filter (fun v ↦ d v = j₀)) : ℝ) / n -
        (p j₀).toReal * (1 - ξ ^ j₀)| < ε ∧
    (1 - g_ξ) / 2 * n ≤ (#(univ.filter (· ∈ K.supp)) : ℝ) ∧
    ∀ K' : C.toSimpleGraph.ConnectedComponent, K' ≠ K → (#(univ.filter (· ∈ K'.supp)) : ℝ) < ε * n
  have himp : ∀ ord : StubOrder d m, Target (configOfOrd hm v₀ ord) →
      Bad1 ord ∨ Bad2 ord ∨ Bad3 ord ∨ Bad4 ord ∨ Bad5 ord ∨ Bad6 ord := by
    intro ord hT; by_contra hnone; push Not at hnone
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hnone
    dsimp only [Bad1, Bad2, Bad3, Bad4, Bad5, Bad6] at h1 h2 h3 h4 h5 h6
    push Not at h1 h2 h3 h4 h5
    have hΦ_nonneg : ∀ r ≤ r_b, 0 ≤ μ * (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2 -
        ∑' j : ℕ, (j : ℝ) * (p j).toReal * (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ j := by
      intro r hr
      have hle := div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le_sub_left hr (2 * m))) h2m_pos.le
      exact hsigns.2.2.2 _
        ⟨by linarith, (div_le_one h2m_pos).mpr (by exact_mod_cast Nat.sub_le (2 * m) r)⟩
    have hΦ_pos : ∀ r, r_a ≤ r → r ≤ r_b → m_pos ≤
        μ * (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ 2 -
        ∑' j : ℕ, (j : ℝ) * (p j).toReal * (((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ)) ^ j := by
      intro r hr1 hr2
      have hlo := div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le_sub_left hr2 (2 * m))) h2m_pos.le
      have hhi := div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le_sub_left hr1 (2 * m))) h2m_pos.le
      exact hm_pos_b _ ⟨by linarith, by linarith⟩
    have hB_bound : ((2 * m - nRem (runExplore d v₀ ord r_a) : ℕ) : ℝ) / n <
        min (ε / 4) ((1 - g_ξ) / 8) := by
      have hnrem_le : nRem (runExplore d v₀ ord r_a) ≤ 2 * m :=
        (nRem_antitone v₀ ord (Nat.zero_le r_a)).trans_eq (nRem_zero hm v₀ ord)
      let s_a : ℝ := ((2 * m - r_a : ℕ) : ℝ) / (2 * m : ℝ)
      have hsa_le1 : s_a ≤ 1 := (div_le_one h2m_pos).mpr (by exact_mod_cast Nat.sub_le (2 * m) r_a)
      have h1_sub_sq : 1 - s_a ^ 2 ≤ 2 * α := by
        rw [show 1 - s_a ^ 2 = (1 - s_a) * (1 + s_a) by ring]
        exact (mul_le_mul (by linarith : 1 - s_a ≤ α) (by linarith : 1 + s_a ≤ 2)
          (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (2 * m - r_a)) h2m_pos.le])
          hα_pos.le).trans_eq (by ring)
      have hdiff1 : (2 * m : ℝ) / n - ((2 * m : ℝ) / n) * s_a ^ 2 < 4 * α * μ :=
        (show _ = ((2 * m : ℝ) / n) * (1 - s_a ^ 2) by ring).trans_lt
          ((mul_le_mul_of_nonneg_left h1_sub_sq (div_pos h2m_pos hV_pos).le).trans_lt
            ((mul_lt_mul_of_pos_right ((div_lt_iff₀ hV_pos).mpr h2m_ub) (by positivity)).trans_eq
              (by ring)))
      have h2' : |(nRem (runExplore d v₀ ord r_a) : ℝ) / n - ((2 * m : ℝ) / n) * s_a ^ 2| <
          α * μ + 3 / n := by simpa [hhm, s_a] using h2
      rw [Nat.cast_sub hnrem_le, sub_div, Nat.cast_mul, Nat.cast_ofNat]
      linarith [(abs_lt.mp h2').1, mul_pos hα_pos hμ_pos]
    have hs_mem : ∀ r ∈ ({r_b, r_c + 1} : Finset ℕ),
        ((2 * m - r : ℕ) : ℝ) / (2 * m : ℝ) ∈ Set.Icc (ξ - 2 * α) (ξ + 2 * α) := fun r hr ↦ by
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl <;> [exact ⟨by linarith, hs_rb_ub⟩; exact ⟨hs_rc1_lb, hs_rc1_ub⟩]
    have hr_le2m : ∀ r ∈ ({r_b, r_c + 1} : Finset ℕ), r ≤ 2 * m := fun r hr ↦ by
      simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl <;> omega
    have hvert : ∀ j < M_star, ∀ r ∈ ({r_b, r_c + 1} : Finset ℕ),
        |(unpertVertCount ord j r : ℝ) / n - (p j).toReal * ξ ^ j| < 3 * θ / 8 := fun j hj r hr ↦
      (tri3_lt (by rw [← sub_div, abs_div, abs_of_pos hV_pos, div_lt_iff₀ hV_pos]
                   exact h3 j (mem_range.mpr hj) r hr)
        (happrox_v hN2 hm hm1
          (fun i hi ↦ (hdeg i (hi.trans_le hMs)).trans_le hη_le2) j hj r (hr_le2m r hr))
        ((hcont_ξ _ (hs_mem r hr)).1 j hj)).trans_eq (by ring)
    have htot : ∀ r ∈ ({r_b, r_c + 1} : Finset ℕ),
        |weightedSurv (fun _ ↦ (1 : ℝ)) r ord / n - g_ξ| < 3 * θ / 8 := fun r hr ↦
      (tri3_lt (by rw [← sub_div, abs_div, abs_of_pos hV_pos, div_lt_iff₀ hV_pos]
                   simpa only [one_mul] using h4 r hr)
        (happrox_tot hN3 hm hm1
          (fun i hi ↦ (hdeg i (hi.trans_le hM3)).trans_le hη_le3) r (hr_le2m r hr))
        (hcont_ξ _ (hs_mem r hr)).2.1).trans_eq (by ring)
    have hstub : ∀ r ∈ ({r_b, r_c + 1} : Finset ℕ),
        |(unpertStubCount ord r : ℝ) / n - μ * ξ ^ 2| < 3 * θ / 8 := fun r hr ↦
      (tri3_lt (by rw [← sub_div, abs_div, abs_of_pos hV_pos, div_lt_iff₀ hV_pos]; exact h5 r hr)
        (happrox_stub hN4 hm hm1 (fun i hi ↦ (hdeg i (hi.trans_le hM4)).trans_le hη_le4)
          (hsum.trans_le hη_le4) r (hr_le2m r hr))
        (hcont_ξ _ (hs_mem r hr)).2.2).trans_eq (by ring)
    exact hT (supercritical_profile_of_good hm v₀ ord hp1 hξ hfix hγ_pos h4γ_pos h4γ_neg
      h8γ_θ hθ_g hθ_rat1 hθ_rat2 hθ_eps hθ_size hV_pos h3_lt_γ h1_lt_εn hNq_lt
      (hmax.trans_le hη_le_γ) (hmax.trans_le hη_le_q)
      ((hdeg j₀ ((Nat.lt_succ_self j₀).trans_le ((le_max_right _ _).trans hMs))).trans_le hη_le_eps)
      hra_rb hrb_rc hrc1_le hΦ_nonneg hΦ_pos (hm_neg_b _ ⟨by linarith, hs_rc_ub⟩) h1 hB_bound
      hvert htot hstub h6)
  have hprob_eq : @configProb V _ _ d Target (Classical.decPred _) =
      ordProb (d := d) (m := m) (fun ord ↦ Target (configOfOrd hm v₀ ord)) :=
    configProb_congr_dec.trans (ordProb_configOfOrd hm v₀ Target).symm
  have hunion : ordProb (d := d) (m := m)
      (fun ord ↦ Bad1 ord ∨ Bad2 ord ∨ Bad3 ord ∨ Bad4 ord ∨ Bad5 ord ∨ Bad6 ord) ≤
      ordProb (d := d) (m := m) Bad1 + ordProb (d := d) (m := m) Bad2 +
      ordProb (d := d) (m := m) Bad3 + ordProb (d := d) (m := m) Bad4 +
      ordProb (d := d) (m := m) Bad5 + ordProb (d := d) (m := m) Bad6 := by
    linarith [ordProb_union_le Bad1 (fun ord ↦ Bad2 ord ∨ Bad3 ord ∨ Bad4 ord ∨ Bad5 ord ∨
      Bad6 ord),
      ordProb_union_le Bad2 (fun ord ↦ Bad3 ord ∨ Bad4 ord ∨ Bad5 ord ∨ Bad6 ord),
      ordProb_union_le Bad3 (fun ord ↦ Bad4 ord ∨ Bad5 ord ∨ Bad6 ord),
      ordProb_union_le Bad4 (fun ord ↦ Bad5 ord ∨ Bad6 ord), ordProb_union_le Bad5 Bad6]
  have hfinal : @configProb V _ _ d Target (Classical.decPred _) < δ := by
    have hP2' : ordProb (d := d) (m := m) Bad2 < δ / 16 := ordProb_congr_dec.trans_lt hP2
    have hP3' : ordProb (d := d) (m := m) Bad3 < δ / 8 := ordProb_congr_dec.trans_lt hP3
    have hP4' : ordProb (d := d) (m := m) Bad4 < δ / 16 := ordProb_congr_dec.trans_lt hP4
    have hP5' : ordProb (d := d) (m := m) Bad5 < δ / 16 := ordProb_congr_dec.trans_lt hP5
    linarith [ordProb_mono himp]
  convert hfinal

end PaperLib.ProbabilityTheory.ConfigurationModel
