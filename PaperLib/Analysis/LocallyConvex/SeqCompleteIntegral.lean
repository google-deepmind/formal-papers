/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_4.QuasiComplete
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_3.WeakIntegral
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Order.Interval.Finite

/-!
# Countable Summability and Weak Integrals in Sequentially Complete Locally Convex Spaces

This module extends the weak Riemann, contour, and circle integral API of
`PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_3.WeakIntegral` from quasi-complete spaces
(`QuasiCompleteSpace ℂ E`) to arbitrary sequentially complete Hausdorff locally convex complex
spaces (`SeqCompleteSpace E`), and establishes countable seminorm summability together with
dominated term-by-term scalar circle integration.

## Main results

* `WithSeminorms.summable_of_countable_of_seminorm`: in a sequentially complete space defined by
  a family of seminorms, every countable series that is summable in every seminorm is
  unconditionally summable.
* `LocallyConvex.summable_of_countable_of_continuous_seminorm`: countable seminorm summability
  for sequentially complete locally convex complex vector spaces.
* `LocallyConvex.exists_weak_intervalIntegral_of_seqComplete`,
  `LocallyConvex.map_lcsIntervalIntegral_of_seqComplete`,
  `LocallyConvex.seminorm_lcsIntervalIntegral_le_of_seqComplete`: existence, weak
  characterization, linearity, and seminorm estimates for `LocallyConvex.lcsIntervalIntegral`
  under `[SeqCompleteSpace E]`.
* `LocallyConvex.exists_weak_contourIntegral_of_seqComplete`,
  `LocallyConvex.map_lcsContourIntegral_of_seqComplete`,
  `LocallyConvex.map_lcsContourIntegral_circleMap_of_seqComplete`,
  `LocallyConvex.seminorm_lcsContourIntegral_circleMap_le_of_seqComplete`,
  `LocallyConvex.lcsContourIntegral_circleMap_eq_lcsCircleIntegral`: existence, weak
  characterization, linearity, and seminorm estimates for `LocallyConvex.lcsContourIntegral` and
  circle contour integrals under `[SeqCompleteSpace E]`.
* `Complex.circleIntegral_tsum_of_norm_bound`: dominated term-by-term integration of countable
  series along circles in `ℂ`.

## References

* Marko Kostic, *Multidimensional vector-valued $Z$-transform and its applications*,
  arXiv:2602.13381 (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexOrder Interval Pointwise Uniformity

/-! ### Countable seminorm summability in sequentially complete spaces -/

namespace WithSeminorms

variable {𝕜 E ι β : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [SeqCompleteSpace E] [Countable β]
  {p : SeminormFamily 𝕜 E ι}

/-- In a sequentially complete uniform vector space whose topology is given by a seminorm family
`p`, every countable family `f : β → E` that is summable for each seminorm `p i` is
unconditionally summable in `E`. -/
theorem summable_of_countable_of_seminorm (hp : WithSeminorms p) {f : β → E}
    (hf : ∀ i, Summable fun b ↦ p i (f b)) : Summable f := by
  classical
  let e : Encodable β := Encodable.ofCountable β
  let g : ℕ → E := Function.extend e.encode f (fun _ ↦ 0)
  have hg_enc : ∀ b : β, g (e.encode b) = f b := fun b ↦
    e.encode_injective.extend_apply f (fun _ ↦ 0) b
  have hg_not_mem : ∀ n : ℕ, n ∉ Set.range e.encode → g n = 0 := fun n hn ↦
    Function.extend_apply' f (fun _ ↦ 0) n hn
  have hpi : ∀ i : ι, Summable fun n : ℕ ↦ p i (g n) := fun i ↦ by
    have h0 : ∀ n ∉ Set.range e.encode, p i (g n) = 0 := fun n hn ↦ by
      rw [hg_not_mem n hn, map_zero]
    rw [← Function.Injective.summable_iff e.encode_injective h0]
    simpa [Function.comp_def, hg_enc] using hf i
  let S : ℕ → E := fun N ↦ ∑ n ∈ Finset.range N, g n
  have hS_cauchy : CauchySeq S := by
    rw [_root_.cauchySeq_iff]
    intro U hU
    rw [uniformity_eq_comap_nhds_zero E] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨⟨s, r⟩, hr, hsub⟩ := hp.hasBasis_zero_ball.mem_iff.1 hV
    have hsum_s : Summable fun n : ℕ ↦ ∑ i ∈ s, p i (g n) :=
      summable_sum fun i _ ↦ hpi i
    obtain ⟨F₀, hF₀⟩ := summable_iff_vanishing_norm.1 hsum_s r hr
    let N : ℕ := F₀.sup id + 1
    have hsub_range : F₀ ⊆ Finset.range N := fun k hk ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    refine ⟨N, fun m hm n hn ↦ hVU (hsub ?_)⟩
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hr fun i hi ↦ ?_
    have hIco : ∀ a b : ℕ, a ≤ b → N ≤ a →
        p i (S b - S a) < r := fun a b hab ha ↦ by
      have hsub_sum : S b - S a = ∑ k ∈ Finset.Ico a b, g k := by
        dsimp [S]
        simp_rw [← Nat.Ico_zero_eq_range]
        rw [← Finset.sum_Ico_consecutive g (Nat.zero_le a) hab]
        abel
      have hdisj : Disjoint (Finset.Ico a b) F₀ := by
        rw [Finset.disjoint_left]
        intro k hk hkF
        rw [Finset.mem_Ico] at hk
        have hkN : k < N := Finset.mem_range.1 (hsub_range hkF)
        omega
      calc p i (S b - S a)
          = p i (∑ k ∈ Finset.Ico a b, g k) := by rw [hsub_sum]
        _ ≤ ∑ k ∈ Finset.Ico a b, p i (g k) :=
            Finset.le_sum_of_subadditive (p i) (map_zero _).le (map_add_le_add _) _ g
        _ ≤ ∑ k ∈ Finset.Ico a b, ∑ j ∈ s, p j (g k) := Finset.sum_le_sum fun k _ ↦
            Finset.single_le_sum (f := fun j ↦ p j (g k)) (fun j _ ↦ apply_nonneg _ _) hi
        _ ≤ ‖∑ k ∈ Finset.Ico a b, ∑ j ∈ s, p j (g k)‖ := Real.le_norm_self _
        _ < r := hF₀ (Finset.Ico a b) hdisj
    rcases le_total m n with hmn | hnm
    · exact hIco m n hmn hm
    · rw [← map_neg_eq_map (p i), neg_sub]
      exact hIco n m hnm hn
  obtain ⟨x, hx⟩ := SeqCompleteSpace.cauchySeq_tendsto S hS_cauchy
  have hg_sum : HasSum g x := by
    rw [HasSum, hp.tendsto_nhds]
    intro i ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
      ((hp.tendsto_nhds S x).1 hx i (ε / 2) (half_pos hε))
    obtain ⟨F₀, hF₀⟩ := summable_iff_vanishing_norm.1 (hpi i) (ε / 2) (half_pos hε)
    let N : ℕ := max N₁ (F₀.sup id + 1)
    refine Filter.eventually_atTop.2 ⟨Finset.range N, fun t ht ↦ ?_⟩
    have hsplit : ∑ n ∈ t, g n - x = (S N - x) + ∑ n ∈ t \ Finset.range N, g n := by
      rw [← Finset.sum_sdiff ht]
      dsimp [S]
      abel
    have hdisj : Disjoint (t \ Finset.range N) F₀ := by
      rw [Finset.disjoint_left]
      intro k hk hkF
      have hk_not : k ∉ Finset.range N := (Finset.mem_sdiff.1 hk).2
      have hk_lt : k < N :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hkF)) (le_max_right _ _)
      exact hk_not (Finset.mem_range.2 hk_lt)
    have h1 : p i (S N - x) < ε / 2 := hN₁ N (le_max_left _ _)
    have h2 : p i (∑ n ∈ t \ Finset.range N, g n) < ε / 2 := by
      calc p i (∑ n ∈ t \ Finset.range N, g n)
          ≤ ∑ n ∈ t \ Finset.range N, p i (g n) :=
            Finset.le_sum_of_subadditive (p i) (map_zero _).le (map_add_le_add _) _ g
        _ ≤ ‖∑ n ∈ t \ Finset.range N, p i (g n)‖ := Real.le_norm_self _
        _ < ε / 2 := hF₀ (t \ Finset.range N) hdisj
    calc p i (∑ n ∈ t, g n - x)
        = p i ((S N - x) + ∑ n ∈ t \ Finset.range N, g n) := by rw [hsplit]
      _ ≤ p i (S N - x) + p i (∑ n ∈ t \ Finset.range N, g n) := map_add_le_add (p i) _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have hcomp : g ∘ e.encode = f := funext hg_enc
  exact ⟨x, hcomp ▸ (Function.Injective.hasSum_iff e.encode_injective hg_not_mem).2 hg_sum⟩

end WithSeminorms

namespace LocallyConvex

section Summability

variable {E β : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [SeqCompleteSpace E] [Countable β]

/-- In a sequentially complete locally convex complex vector space, every countable family
`f : β → E` that is summable for every continuous `ℂ`-seminorm is unconditionally summable. -/
theorem summable_of_countable_of_continuous_seminorm {f : β → E}
    (hf : ∀ p : Seminorm ℂ E, Continuous p → Summable fun b ↦ p (f b)) : Summable f := by
  have : PolynormableSpace ℂ E := polynormableSpace_complex
  have hws : WithSeminorms (fun p : {p : Seminorm ℂ E // Continuous p} ↦ p.val) :=
    PolynormableSpace.withSeminorms ℂ E
  exact hws.summable_of_countable_of_seminorm fun p ↦ hf p.val p.property

end Summability

/-! ### Weak interval integral via dyadic Riemann sums in `SeqCompleteSpace` -/

section IntervalIntegral

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T2Space E]

/-- Left-endpoint dyadic Riemann sum of `g : ℝ → E` on `[a, b]`. -/
private def seqDyadicSum (g : ℝ → E) (a b : ℝ) (n : ℕ) : E :=
  (((b - a) / (2 : ℝ) ^ n) : ℝ) •
    ∑ j ∈ Finset.range (2 ^ n), g (a + ((j : ℝ) / (2 : ℝ) ^ n) * (b - a))

omit [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T2Space E] in
private lemma map_seqDyadicSum (ℓ : StrongDual ℂ E) (g : ℝ → E) (a b : ℝ) (n : ℕ) :
    ℓ (seqDyadicSum g a b n) = seqDyadicSum (fun t ↦ ℓ (g t)) a b n := by
  simp only [seqDyadicSum]
  rw [← algebraMap_smul ℂ (((b - a) / (2 : ℝ) ^ n) : ℝ), map_smul, map_sum, algebraMap_smul]

private lemma tendsto_seqDyadicSum_complex {φ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) :
    Tendsto (seqDyadicSum φ a b) atTop (𝓝 (∫ t in a..b, φ t)) := by
  have huc : UniformContinuousOn φ (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨0, fun n _ ↦ by simp [seqDyadicSum, hε]⟩
  have hba : 0 < b - a := sub_pos.2 hlt
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_bound⟩ := huc ((ε / 2) / (b - a)) (by positivity)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (b - a) / (2 : ℝ) ^ N < δ := by
    have hlim : Tendsto (fun n : ℕ ↦ (b - a) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := b - a)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1))
    exact ((tendsto_order.1 hlim).2 δ hδ).exists
  refine ⟨N, fun n hn ↦ ?_⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hstep_lt : (b - a) / (2 : ℝ) ^ n < δ := by
    refine lt_of_le_of_lt ?_ hN
    gcongr
    norm_num
  let x : ℕ → ℝ := fun j ↦ a + ((j : ℝ) / (2 : ℝ) ^ n) * (b - a)
  have hx_mem : ∀ j ≤ 2 ^ n, x j ∈ Icc a b := fun j hj ↦ by
    have hj0 : (0 : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ n := by positivity
    have hj1 : (j : ℝ) / (2 : ℝ) ^ n ≤ 1 := by rw [div_le_one h2pos]; exact_mod_cast hj
    exact ⟨by dsimp [x]; nlinarith, by dsimp [x]; nlinarith⟩
  have hx_step : ∀ j, x (j + 1) - x j = (b - a) / (2 : ℝ) ^ n := fun j ↦ by
    simp only [x, Nat.cast_add, Nat.cast_one]; field_simp; ring
  have hx_le : ∀ j, x j ≤ x (j + 1) := fun j ↦ by
    linarith [hx_step j, div_nonneg hba.le h2pos.le]
  have hint_sub : ∀ j < 2 ^ n, IntervalIntegrable φ volume (x j) (x (j + 1)) := fun j hj ↦ by
    refine (hφ.mono ?_).intervalIntegrable
    rw [uIcc_of_le (hx_le j)]
    exact Icc_subset_Icc (hx_mem j hj.le).1 (hx_mem (j + 1) hj).2
  have hsplit : ∫ t in a..b, φ t = ∑ j ∈ Finset.range (2 ^ n), ∫ t in x j..x (j + 1), φ t := by
    have h0 : x 0 = a := by simp [x]
    have h1 : x (2 ^ n) = b := by
      simp only [x, Nat.cast_pow, Nat.cast_ofNat, div_self h2pos.ne', one_mul, add_sub_cancel]
    rw [← h0, ← h1]
    exact (intervalIntegral.sum_integral_adjacent_intervals hint_sub).symm
  have hsum_eq :
      seqDyadicSum φ a b n =
        ∑ j ∈ Finset.range (2 ^ n), ∫ _ in x j..x (j + 1), φ (x j) := by
    rw [seqDyadicSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const, hx_step j]
  rw [dist_eq_norm, hsum_eq, hsplit, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range (2 ^ n),
      ‖(∫ _ in x j..x (j + 1), φ (x j)) - ∫ t in x j..x (j + 1), φ t‖ ≤
        ((ε / 2) / (b - a)) * ((b - a) / (2 : ℝ) ^ n) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub j hj)]
    have hle : ∀ t ∈ Icc (x j) (x (j + 1)), ‖φ (x j) - φ t‖ ≤ (ε / 2) / (b - a) := by
      intro t ht
      have ht_mem : t ∈ Icc a b := ⟨(hx_mem j hj.le).1.trans ht.1, ht.2.trans (hx_mem (j + 1) hj).2⟩
      have hdist : dist (x j) t < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 ht.1)]
        linarith [ht.2, hx_step j]
      rw [← dist_eq_norm]
      exact (hδ_bound (x j) (hx_mem j hj.le) t ht_mem hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := x j) (b := x (j + 1))
      (f := fun t ↦ φ (x j) - φ t) (C := (ε / 2) / (b - a)) (fun t ht ↦ by
        rw [uIoc_of_le (hx_le j)] at ht
        exact hle t ⟨ht.1.le, ht.2⟩)
    rwa [abs_of_nonneg (sub_nonneg.2 (hx_le j)), hx_step j] at hnorm
  calc
    ‖∑ j ∈ Finset.range (2 ^ n),
        ((∫ _ in x j..x (j + 1), φ (x j)) - ∫ t in x j..x (j + 1), φ t)‖
      ≤ ∑ j ∈ Finset.range (2 ^ n),
          ‖(∫ _ in x j..x (j + 1), φ (x j)) - ∫ t in x j..x (j + 1), φ t‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range (2 ^ n), ((ε / 2) / (b - a)) * ((b - a) / (2 : ℝ) ^ n) :=
        Finset.sum_le_sum hterm
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp
    _ < ε := half_lt_self hε

private lemma sum_range_mul_div {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m q : ℕ) (hq : 0 < q) :
    ∑ i ∈ Finset.range (m * q), f (i / q) = q • ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, smul_add]
    congr 1
    have hconst : ∀ r ∈ Finset.range q, f ((m * q + r) / q) = f m := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [Nat.mul_comm m q, Nat.mul_add_div hq, Nat.div_eq_of_lt hr, add_zero]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range]

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T2Space E] in
private lemma seq_seminorm_sum_le {ι : Type*} (p : Seminorm ℂ E) (s : Finset ι) (f : ι → E) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) :=
  Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) s f

omit [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T2Space E] in
private lemma seminorm_seqDyadicSum_sub_le {g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (p : Seminorm ℂ E) (n k : ℕ) {M : ℝ}
    (hdiff : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → |s - t| ≤ (b - a) / (2 : ℝ) ^ n →
      p (g s - g t) ≤ M) :
    p (seqDyadicSum g a b (n + k) - seqDyadicSum g a b n) ≤ (b - a) * M := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2nk : (0 : ℝ) < (2 : ℝ) ^ (n + k) := by positivity
  have hcoarse :
      seqDyadicSum g a b n =
        (((b - a) / (2 : ℝ) ^ (n + k)) : ℝ) •
          ∑ i ∈ Finset.range (2 ^ (n + k)),
            g (a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a)) := by
    have hblock :
        ∑ i ∈ Finset.range (2 ^ (n + k)),
            g (a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a)) =
          (2 ^ k) • ∑ j ∈ Finset.range (2 ^ n), g (a + ((j : ℝ) / (2 : ℝ) ^ n) * (b - a)) := by
      rw [Nat.pow_add]
      exact sum_range_mul_div (fun j ↦ g (a + ((j : ℝ) / (2 : ℝ) ^ n) * (b - a)))
        (2 ^ n) (2 ^ k) (Nat.two_pow_pos k)
    rw [hblock, seqDyadicSum, ← Nat.cast_smul_eq_nsmul ℝ (2 ^ k), smul_smul]
    congr 1
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add]
    field_simp
  rw [hcoarse, seqDyadicSum, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [← algebraMap_smul ℂ (((b - a) / (2 : ℝ) ^ (n + k)) : ℝ), map_smul_eq_mul,
    Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sub_nonneg.2 hab) h2nk.le)]
  have hsum_le :
      p (∑ i ∈ Finset.range (2 ^ (n + k)),
          (g (a + ((i : ℝ) / (2 : ℝ) ^ (n + k)) * (b - a)) -
            g (a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a)))) ≤
        ((2 : ℝ) ^ (n + k)) * M := by
    calc
      p (∑ i ∈ Finset.range (2 ^ (n + k)),
          (g (a + ((i : ℝ) / (2 : ℝ) ^ (n + k)) * (b - a)) -
            g (a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a))))
        ≤ ∑ i ∈ Finset.range (2 ^ (n + k)),
            p (g (a + ((i : ℝ) / (2 : ℝ) ^ (n + k)) * (b - a)) -
              g (a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a))) :=
          seq_seminorm_sum_le p _ _
      _ ≤ ∑ _ ∈ Finset.range (2 ^ (n + k)), M := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hi0 : (0 : ℝ) ≤ (i : ℝ) / (2 : ℝ) ^ (n + k) := by positivity
          have hi1 : (i : ℝ) / (2 : ℝ) ^ (n + k) ≤ 1 := by
            rw [div_le_one h2nk]; exact_mod_cast hi.le
          have hq_lt : i / 2 ^ k < 2 ^ n := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add]; exact hi
          have hq0 : (0 : ℝ) ≤ ((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n := by positivity
          have hq1 : ((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
            rw [div_le_one h2n]; exact_mod_cast hq_lt.le
          have hs_mem : a + ((i : ℝ) / (2 : ℝ) ^ (n + k)) * (b - a) ∈ Icc a b :=
            ⟨by nlinarith [sub_nonneg.2 hab], by nlinarith [sub_nonneg.2 hab]⟩
          have ht_mem : a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a) ∈ Icc a b :=
            ⟨by nlinarith [sub_nonneg.2 hab], by nlinarith [sub_nonneg.2 hab]⟩
          have hrem : (i % 2 ^ k : ℕ) < 2 ^ k := Nat.mod_lt i (Nat.two_pow_pos k)
          have hdiv_mod :
              (i : ℝ) = ((2 ^ k : ℕ) : ℝ) * ((i / 2 ^ k : ℕ) : ℝ) + (i % 2 ^ k : ℕ) := by
            exact_mod_cast (Nat.div_add_mod i (2 ^ k)).symm
          have hsub_eq :
              (a + ((i : ℝ) / (2 : ℝ) ^ (n + k)) * (b - a)) -
                (a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a)) =
                (((i % 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (n + k)) * (b - a) := by
            rw [hdiv_mod, Nat.cast_pow, Nat.cast_ofNat, pow_add]; field_simp; ring
          have hdist :
              |(a + ((i : ℝ) / (2 : ℝ) ^ (n + k)) * (b - a)) -
                (a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a))| ≤
                (b - a) / (2 : ℝ) ^ n := by
            rw [hsub_eq, abs_of_nonneg (by positivity), pow_add]
            have hr_le : ((i % 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ 1 := by
              rw [div_le_one h2k]; exact_mod_cast hrem.le
            calc
              ((i % 2 ^ k : ℕ) : ℝ) / ((2 : ℝ) ^ n * (2 : ℝ) ^ k) * (b - a)
                = (((i % 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k) * ((b - a) / (2 : ℝ) ^ n) := by ring
              _ ≤ 1 * ((b - a) / (2 : ℝ) ^ n) :=
                  mul_le_mul_of_nonneg_right hr_le (div_nonneg (sub_nonneg.2 hab) h2n.le)
              _ = (b - a) / (2 : ℝ) ^ n := one_mul _
          exact hdiff _ _ hs_mem ht_mem hdist
      _ = ((2 : ℝ) ^ (n + k)) * M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    (b - a) / (2 : ℝ) ^ (n + k) *
        p (∑ i ∈ Finset.range (2 ^ (n + k)),
          (g (a + ((i : ℝ) / (2 : ℝ) ^ (n + k)) * (b - a)) -
            g (a + (((i / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ n) * (b - a))))
      ≤ (b - a) / (2 : ℝ) ^ (n + k) * (((2 : ℝ) ^ (n + k)) * M) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg (sub_nonneg.2 hab) h2nk.le)
    _ = (b - a) * M := by field_simp

omit [T2Space E] in
private lemma cauchySeq_seqDyadicSum {g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    CauchySeq (seqDyadicSum g a b) := by
  have : PolynormableSpace ℂ E := polynormableSpace_complex
  have hws : WithSeminorms (fun p : {p : Seminorm ℂ E // Continuous p} ↦ p.val) :=
    PolynormableSpace.withSeminorms ℂ E
  have huc : UniformContinuousOn g (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  rw [cauchySeq_iff]
  intro U hU
  rw [uniformity_eq_comap_nhds_zero E] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨W, hW_basis, hWV⟩ := hws.hasBasis.mem_iff.1 hV
  rw [SeminormFamily.basisSets_iff] at hW_basis
  obtain ⟨s, r, hr, rfl⟩ := hW_basis
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨0, fun m _ n _ ↦ hVU ?_⟩
    simp [seqDyadicSum, mem_of_mem_nhds hV]
  have hba : 0 < b - a := sub_pos.2 hlt
  let P : Seminorm ℂ E := s.sup (fun p : {p : Seminorm ℂ E // Continuous p} ↦ p.val)
  have hP_ball : P.ball 0 (r / (3 * (b - a))) ∈ 𝓝 (0 : E) := by
    refine hws.hasBasis.mem_of_mem ?_
    rw [SeminormFamily.basisSets_iff]
    exact ⟨s, r / (3 * (b - a)), by positivity, rfl⟩
  have hP_ent : {q : E × E | q.2 - q.1 ∈ P.ball 0 (r / (3 * (b - a)))} ∈ 𝓤 E := by
    rw [uniformity_eq_comap_nhds_zero E]
    exact ⟨P.ball 0 (r / (3 * (b - a))), hP_ball, fun _ h ↦ h⟩
  have hpre : ∀ᶠ x : ℝ × ℝ in 𝓤 ℝ ⊓ 𝓟 (Icc a b ×ˢ Icc a b),
      (g x.1, g x.2) ∈ {q : E × E | q.2 - q.1 ∈ P.ball 0 (r / (3 * (b - a)))} := huc hP_ent
  rw [Filter.eventually_inf_principal, Filter.eventually_iff,
    Metric.uniformity_basis_dist.mem_iff] at hpre
  obtain ⟨δ, hδ, hδ_uc⟩ := hpre
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (b - a) / (2 : ℝ) ^ N < δ := by
    have hlim : Tendsto (fun n : ℕ ↦ (b - a) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := b - a)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1))
    exact ((tendsto_order.1 hlim).2 δ hδ).exists
  refine ⟨N, fun m hm n hn ↦ hVU (hWV ?_)⟩
  simp only [id_eq]
  rw [Seminorm.mem_ball_zero]
  change P (seqDyadicSum g a b n - seqDyadicSum g a b m) < r
  have hdiff : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → |s - t| ≤ (b - a) / (2 : ℝ) ^ N →
      P (g s - g t) ≤ r / (3 * (b - a)) := by
    intro s t hs ht hst
    have hdist : dist t s < δ := by
      rw [Real.dist_eq, abs_sub_comm]
      exact lt_of_le_of_lt hst hN
    have hmem : (g t, g s) ∈ {q : E × E | q.2 - q.1 ∈ P.ball 0 (r / (3 * (b - a)))} :=
      hδ_uc (a := (t, s)) hdist ⟨ht, hs⟩
    exact le_of_lt ((Seminorm.mem_ball_zero P).1 hmem)
  have hmN : P (seqDyadicSum g a b m - seqDyadicSum g a b N) ≤ r / 3 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    calc P (seqDyadicSum g a b (N + k) - seqDyadicSum g a b N)
        ≤ (b - a) * (r / (3 * (b - a))) := seminorm_seqDyadicSum_sub_le hab P N k hdiff
      _ = r / 3 := by field_simp
  have hnN : P (seqDyadicSum g a b n - seqDyadicSum g a b N) ≤ r / 3 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    calc P (seqDyadicSum g a b (N + k) - seqDyadicSum g a b N)
        ≤ (b - a) * (r / (3 * (b - a))) := seminorm_seqDyadicSum_sub_le hab P N k hdiff
      _ = r / 3 := by field_simp
  have htri :
      P (seqDyadicSum g a b n - seqDyadicSum g a b m) ≤
        P (seqDyadicSum g a b n - seqDyadicSum g a b N) +
          P (seqDyadicSum g a b m - seqDyadicSum g a b N) := by
    have hdecomp :
        seqDyadicSum g a b n - seqDyadicSum g a b m =
          (seqDyadicSum g a b n - seqDyadicSum g a b N) -
            (seqDyadicSum g a b m - seqDyadicSum g a b N) := by abel
    rw [hdecomp]
    exact map_sub_le_add P _ _
  linarith [htri, hmN, hnN]

omit [T2Space E] in
private lemma seqDyadicSum_tendsto_weak_of_le [SeqCompleteSpace E] {g : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    ∃ I : E, Tendsto (seqDyadicSum g a b) atTop (𝓝 I) ∧
      ∀ ℓ : StrongDual ℂ E, ℓ I = ∫ t in a..b, ℓ (g t) := by
  obtain ⟨I, hI⟩ := SeqCompleteSpace.cauchySeq_tendsto _ (cauchySeq_seqDyadicSum hab hg)
  refine ⟨I, hI, fun ℓ ↦ ?_⟩
  have h1 : Tendsto (fun n ↦ ℓ (seqDyadicSum g a b n)) atTop (𝓝 (ℓ I)) :=
    (ℓ.continuous.tendsto I).comp hI
  have h2 : Tendsto (fun n ↦ ℓ (seqDyadicSum g a b n)) atTop (𝓝 (∫ t in a..b, ℓ (g t))) := by
    simp_rw [map_seqDyadicSum]
    exact tendsto_seqDyadicSum_complex hab (ℓ.continuous.comp_continuousOn hg)
  exact tendsto_nhds_unique h1 h2

omit [T2Space E] in
/-- Existence of the weak interval integral of a continuous `E`-valued function on `[[a, b]]`
in a sequentially complete locally convex complex vector space. -/
theorem exists_weak_intervalIntegral_of_seqComplete [SeqCompleteSpace E] {g : ℝ → E} {a b : ℝ}
    (hg : ContinuousOn g (uIcc a b)) :
    ∃ I : E, ∀ ℓ : StrongDual ℂ E, ℓ I = ∫ t in a..b, ℓ (g t) := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hg
    obtain ⟨I, _, hI⟩ := seqDyadicSum_tendsto_weak_of_le hab hg
    exact ⟨I, hI⟩
  · rw [uIcc_of_ge hba] at hg
    obtain ⟨I, _, hI⟩ := seqDyadicSum_tendsto_weak_of_le hba hg
    refine ⟨-I, fun ℓ ↦ ?_⟩
    rw [map_neg, hI ℓ, intervalIntegral.integral_symm, neg_neg]

omit [T2Space E] in
/-- For a continuous function `g : ℝ → E` on `[[a, b]]` into a sequentially complete locally
convex complex space, every `ℓ : StrongDual ℂ E` commutes with
`LocallyConvex.lcsIntervalIntegral`. -/
theorem map_lcsIntervalIntegral_of_seqComplete [SeqCompleteSpace E] {g : ℝ → E} {a b : ℝ}
    (hg : ContinuousOn g (uIcc a b)) (ℓ : StrongDual ℂ E) :
    ℓ (lcsIntervalIntegral g a b) = ∫ t in a..b, ℓ (g t) :=
  map_lcsIntervalIntegral_of_exists (exists_weak_intervalIntegral_of_seqComplete hg) ℓ

/-- Endpoint reversal negates `lcsIntervalIntegral` in a sequentially complete space. -/
theorem lcsIntervalIntegral_symm_of_seqComplete [SeqCompleteSpace E] {g : ℝ → E} {a b : ℝ}
    (hg : ContinuousOn g (uIcc a b)) :
    lcsIntervalIntegral g b a = -lcsIntervalIntegral g a b := by
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsIntervalIntegral_of_seqComplete (uIcc_comm a b ▸ hg), map_neg,
    map_lcsIntervalIntegral_of_seqComplete hg, intervalIntegral.integral_symm]

/-- Additivity of `lcsIntervalIntegral` on continuous integrands in a sequentially complete
space. -/
theorem lcsIntervalIntegral_add_of_seqComplete [SeqCompleteSpace E] {g₁ g₂ : ℝ → E} {a b : ℝ}
    (hg₁ : ContinuousOn g₁ (uIcc a b)) (hg₂ : ContinuousOn g₂ (uIcc a b)) :
    lcsIntervalIntegral (fun t ↦ g₁ t + g₂ t) a b =
      lcsIntervalIntegral g₁ a b + lcsIntervalIntegral g₂ a b := by
  have hadd : ContinuousOn (fun t ↦ g₁ t + g₂ t) (uIcc a b) := hg₁.add hg₂
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsIntervalIntegral_of_seqComplete hadd, map_add,
    map_lcsIntervalIntegral_of_seqComplete hg₁, map_lcsIntervalIntegral_of_seqComplete hg₂]
  simp_rw [map_add]
  exact intervalIntegral.integral_add
    (ℓ.continuous.comp_continuousOn hg₁).intervalIntegrable
    (ℓ.continuous.comp_continuousOn hg₂).intervalIntegrable

/-- Complex scalar homogeneity of `lcsIntervalIntegral` in a sequentially complete space. -/
theorem lcsIntervalIntegral_const_smul_of_seqComplete [SeqCompleteSpace E] (c : ℂ)
    {g : ℝ → E} {a b : ℝ} (hg : ContinuousOn g (uIcc a b)) :
    lcsIntervalIntegral (fun t ↦ c • g t) a b = c • lcsIntervalIntegral g a b := by
  have hsmul : ContinuousOn (fun t ↦ c • g t) (uIcc a b) := hg.const_smul c
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsIntervalIntegral_of_seqComplete hsmul, map_smul,
    map_lcsIntervalIntegral_of_seqComplete hg]
  simp_rw [map_smul]
  exact intervalIntegral.integral_const_mul c (fun t ↦ ℓ (g t))

/-- Congruence of `lcsIntervalIntegral` for continuous functions agreeing on `[[a, b]]` in a
sequentially complete space. -/
theorem lcsIntervalIntegral_congr_of_seqComplete [SeqCompleteSpace E] {g₁ g₂ : ℝ → E} {a b : ℝ}
    (hg₁ : ContinuousOn g₁ (uIcc a b)) (heq : EqOn g₁ g₂ (uIcc a b)) :
    lcsIntervalIntegral g₁ a b = lcsIntervalIntegral g₂ a b := by
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsIntervalIntegral_of_seqComplete hg₁,
    map_lcsIntervalIntegral_of_seqComplete (hg₁.congr heq.symm)]
  exact intervalIntegral.integral_congr fun t ht ↦ congrArg ℓ (heq ht)

/-- Seminorm bound for `lcsIntervalIntegral` in a sequentially complete space: if `p (g t) ≤ C`
on `[[a, b]]` for a continuous seminorm `p`, then `p (lcsIntervalIntegral g a b) ≤ C * |b - a|`. -/
theorem seminorm_lcsIntervalIntegral_le_of_seqComplete [SeqCompleteSpace E] {g : ℝ → E} {a b : ℝ}
    (hg : ContinuousOn g (uIcc a b)) (p : Seminorm ℂ E) (hp : Continuous p) {C : ℝ}
    (hbound : ∀ t ∈ uIcc a b, p (g t) ≤ C) :
    p (lcsIntervalIntegral g a b) ≤ C * |b - a| := by
  have hle : ∀ {a b : ℝ}, a ≤ b → ContinuousOn g (Icc a b) → (∀ t ∈ Icc a b, p (g t) ≤ C) →
      p (lcsIntervalIntegral g a b) ≤ C * (b - a) := by
    intro a b hab hg' hb'
    obtain ⟨I, hI, hI_weak⟩ := seqDyadicSum_tendsto_weak_of_le hab hg'
    have hIeq : I = lcsIntervalIntegral g a b := eq_lcsIntervalIntegral_of_forall_dual hI_weak
    rw [← hIeq]
    refine le_of_tendsto ((hp.tendsto I).comp hI) (.of_forall fun n ↦ ?_)
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    dsimp only [Function.comp_apply, seqDyadicSum]
    rw [← algebraMap_smul ℂ (((b - a) / (2 : ℝ) ^ n) : ℝ), map_smul_eq_mul,
      Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (sub_nonneg.2 hab) h2n.le)]
    calc
      (b - a) / (2 : ℝ) ^ n *
          p (∑ j ∈ Finset.range (2 ^ n), g (a + ((j : ℝ) / (2 : ℝ) ^ n) * (b - a)))
        ≤ (b - a) / (2 : ℝ) ^ n *
            ∑ j ∈ Finset.range (2 ^ n), p (g (a + ((j : ℝ) / (2 : ℝ) ^ n) * (b - a))) :=
          mul_le_mul_of_nonneg_left (seq_seminorm_sum_le p _ _)
            (div_nonneg (sub_nonneg.2 hab) h2n.le)
      _ ≤ (b - a) / (2 : ℝ) ^ n * ∑ _ ∈ Finset.range (2 ^ n), C := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_)
            (div_nonneg (sub_nonneg.2 hab) h2n.le)
          rw [Finset.mem_range] at hj
          have hj0 : (0 : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ n := by positivity
          have hj1 : (j : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
            rw [div_le_one h2n]; exact_mod_cast hj.le
          exact hb' _ ⟨by nlinarith [sub_nonneg.2 hab], by nlinarith [sub_nonneg.2 hab]⟩
      _ = C * (b - a) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hg hbound
    rw [abs_of_nonneg (sub_nonneg.2 hab)]
    exact hle hab hg hbound
  · rw [uIcc_of_ge hba] at hg hbound
    rw [abs_of_nonpos (sub_nonpos.2 hba), neg_sub]
    have hsym : lcsIntervalIntegral g a b = -lcsIntervalIntegral g b a :=
      lcsIntervalIntegral_symm_of_seqComplete (uIcc_of_le hba ▸ hg)
    rw [hsym, map_neg_eq_map]
    exact hle hba hg hbound

omit [T2Space E] in
/-- Commutation of `lcsIntervalIntegral` with continuous `ℂ`-linear maps from a sequentially
complete locally convex complex space to a Hausdorff one. -/
theorem map_lcsIntervalIntegral_clm_of_seqComplete {E₂ : Type*} [AddCommGroup E₂] [Module ℂ E₂]
    [Module ℝ E₂] [IsScalarTower ℝ ℂ E₂] [UniformSpace E₂] [IsUniformAddGroup E₂]
    [ContinuousSMul ℂ E₂] [LocallyConvexSpace ℝ E₂] [T2Space E₂]
    [SeqCompleteSpace E] [SeqCompleteSpace E₂]
    (T : E →L[ℂ] E₂) {g : ℝ → E} {a b : ℝ} (hg : ContinuousOn g (uIcc a b)) :
    T (lcsIntervalIntegral g a b) = lcsIntervalIntegral (fun t ↦ T (g t)) a b := by
  have hTg : ContinuousOn (fun t ↦ T (g t)) (uIcc a b) := T.continuous.comp_continuousOn hg
  rw [eq_iff_forall_strongDual]
  intro ℓ
  change (ℓ.comp T) (lcsIntervalIntegral g a b) = ℓ (lcsIntervalIntegral (fun t ↦ T (g t)) a b)
  rw [map_lcsIntervalIntegral_of_seqComplete hg (ℓ.comp T),
    map_lcsIntervalIntegral_of_seqComplete hTg ℓ]
  rfl

end IntervalIntegral

/-! ### Vector-valued contour and circle integrals in `SeqCompleteSpace` -/

section ContourIntegral

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T2Space E]

omit [T2Space E] in
private lemma exists_weak_contourIntegral_of_contDiffOn_seqComplete [SeqCompleteSpace E]
    {f : ℂ → E} {γ : ℝ → ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hγ : ContDiffOn ℝ 1 γ (Icc c d)) (hf : ContinuousOn f (γ '' Icc c d)) :
    ∃ I : E, ∀ ℓ : StrongDual ℂ E, ℓ I = ∫ t in c..d, deriv γ t • ℓ (f (γ t)) := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · exact ⟨0, fun ℓ ↦ by simp⟩
  have hγ_cont : ContinuousOn γ (Icc c d) := hγ.continuousOn
  have hd_cont : ContinuousOn (derivWithin γ (Icc c d)) (Icc c d) :=
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hint_cont : ContinuousOn (fun t ↦ derivWithin γ (Icc c d) t • f (γ t)) (uIcc c d) := by
    rw [uIcc_of_le hcd]
    exact hd_cont.smul (hf.comp hγ_cont (mapsTo_image γ (Icc c d)))
  obtain ⟨I, hI⟩ := exists_weak_intervalIntegral_of_seqComplete hint_cont
  refine ⟨I, fun ℓ ↦ ?_⟩
  rw [hI ℓ]
  have hne : ∀ᵐ t ∂volume, t ≠ d := by rw [ae_iff]; simp
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hne] with t htd ht
  rw [uIoc_of_le hcd] at ht
  have ht_oo : t ∈ Ioo c d := ⟨ht.1, lt_of_le_of_ne ht.2 htd⟩
  have hdw : derivWithin γ (Icc c d) t = deriv γ t :=
    derivWithin_of_mem_nhds (Icc_mem_nhds ht_oo.1 ht_oo.2)
  rw [map_smul, hdw]

omit [T2Space E] in
/-- Existence of the weak contour integral of a continuous `E`-valued function along a
piecewise-`C¹` curve `γ` on `[[a, b]]` in a sequentially complete locally convex complex vector
space. -/
theorem exists_weak_contourIntegral_of_seqComplete [SeqCompleteSpace E] {f : ℂ → E} {γ : ℝ → ℂ}
    {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b) (hf : ContinuousOn f (γ '' uIcc a b)) :
    ∃ I : E, ∀ ℓ : StrongDual ℂ E, ℓ I = ∫ t in a..b, deriv γ t • ℓ (f (γ t)) := by
  have hle : ∀ {c d : ℝ}, c ≤ d → TauCeti.IsPiecewiseC1On γ c d → ContinuousOn f (γ '' Icc c d) →
      ∃ I : E, ∀ ℓ : StrongDual ℂ E, ℓ I = ∫ t in c..d, deriv γ t • ℓ (f (γ t)) := by
    intro c d hcd hγcd hfcd
    obtain ⟨p, -, hC1⟩ := hγcd.exists_breakpoints
    refine TauCeti.Icc_induction_of_disjoint_Ioo (p := p) (s := Icc c d)
      (Q := fun u v ↦ ∃ I : E, ∀ ℓ : StrongDual ℂ E,
        ℓ I = ∫ t in u..v, deriv γ t • ℓ (f (γ t)))
      (fun u v huv hsub hdisj ↦ ?_)
      (fun u m v hum hmv hsub ⟨I₁, hI₁⟩ ⟨I₂, hI₂⟩ ↦ ?_) hcd Subset.rfl
    · have hC1' : ContDiffOn ℝ 1 γ (Icc u v) :=
        hC1 u v (uIcc_of_le hcd ▸ hsub) hdisj
      exact exists_weak_contourIntegral_of_contDiffOn_seqComplete huv hC1'
        (hfcd.mono (image_mono hsub))
    · refine ⟨I₁ + I₂, fun ℓ ↦ ?_⟩
      rw [map_add, hI₁ ℓ, hI₂ ℓ]
      have hγ_um : TauCeti.IsPiecewiseC1On γ u m :=
        hγcd.mono (by
          rw [uIcc_of_le hum, uIcc_of_le hcd]
          exact (Icc_subset_Icc_right hmv).trans hsub)
      have hγ_mv : TauCeti.IsPiecewiseC1On γ m v :=
        hγcd.mono (by
          rw [uIcc_of_le hmv, uIcc_of_le hcd]
          exact (Icc_subset_Icc_left hum).trans hsub)
      have hint₁ : IntervalIntegrable (fun t ↦ deriv γ t • ℓ (f (γ t))) volume u m := by
        have hf_um : ContinuousOn (fun t ↦ ℓ (f (γ t))) (uIcc u m) := by
          rw [uIcc_of_le hum]
          exact (ℓ.continuous.comp_continuousOn
            (hfcd.mono (image_mono ((Icc_subset_Icc_right hmv).trans hsub)))).comp
            (uIcc_of_le hum ▸ hγ_um.continuousOn) (mapsTo_image γ (Icc u m))
        simpa only [smul_eq_mul, mul_comm] using
          hγ_um.intervalIntegrable_deriv.mul_continuousOn hf_um
      have hint₂ : IntervalIntegrable (fun t ↦ deriv γ t • ℓ (f (γ t))) volume m v := by
        have hf_mv : ContinuousOn (fun t ↦ ℓ (f (γ t))) (uIcc m v) := by
          rw [uIcc_of_le hmv]
          exact (ℓ.continuous.comp_continuousOn
            (hfcd.mono (image_mono ((Icc_subset_Icc_left hum).trans hsub)))).comp
            (uIcc_of_le hmv ▸ hγ_mv.continuousOn) (mapsTo_image γ (Icc m v))
        simpa only [smul_eq_mul, mul_comm] using
          hγ_mv.intervalIntegrable_deriv.mul_continuousOn hf_mv
      exact intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hf
    exact hle hab hγ hf
  · rw [uIcc_of_ge hba] at hf
    obtain ⟨I, hI⟩ := hle hba hγ.symm hf
    refine ⟨-I, fun ℓ ↦ ?_⟩
    rw [map_neg, hI ℓ, intervalIntegral.integral_symm, neg_neg]

omit [T2Space E] in
/-- Weak characterization of `LocallyConvex.lcsContourIntegral` for a continuous function along
a piecewise-`C¹` curve in a sequentially complete locally convex complex space. -/
theorem map_lcsContourIntegral_of_seqComplete [SeqCompleteSpace E] {f : ℂ → E} {γ : ℝ → ℂ}
    {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b) (hf : ContinuousOn f (γ '' uIcc a b))
    (ℓ : StrongDual ℂ E) :
    ℓ (lcsContourIntegral f γ a b) = ∫ t in a..b, deriv γ t • ℓ (f (γ t)) :=
  map_lcsContourIntegral_of_exists (exists_weak_contourIntegral_of_seqComplete hγ hf) ℓ

/-- Additivity of `lcsContourIntegral` in a sequentially complete space. -/
theorem lcsContourIntegral_add_of_seqComplete [SeqCompleteSpace E] {f₁ f₂ : ℂ → E} {γ : ℝ → ℂ}
    {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b) (hf₁ : ContinuousOn f₁ (γ '' uIcc a b))
    (hf₂ : ContinuousOn f₂ (γ '' uIcc a b)) :
    lcsContourIntegral (fun z ↦ f₁ z + f₂ z) γ a b =
      lcsContourIntegral f₁ γ a b + lcsContourIntegral f₂ γ a b := by
  have hadd : ContinuousOn (fun z ↦ f₁ z + f₂ z) (γ '' uIcc a b) := hf₁.add hf₂
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsContourIntegral_of_seqComplete hγ hadd, map_add,
    map_lcsContourIntegral_of_seqComplete hγ hf₁,
    map_lcsContourIntegral_of_seqComplete hγ hf₂]
  have hint₁ : IntervalIntegrable (fun t ↦ deriv γ t • ℓ (f₁ (γ t))) volume a b := by
    have hcont : ContinuousOn (fun t ↦ ℓ (f₁ (γ t))) (uIcc a b) :=
      (ℓ.continuous.comp_continuousOn hf₁).comp hγ.continuousOn (mapsTo_image γ _)
    simpa only [smul_eq_mul, mul_comm] using hγ.intervalIntegrable_deriv.mul_continuousOn hcont
  have hint₂ : IntervalIntegrable (fun t ↦ deriv γ t • ℓ (f₂ (γ t))) volume a b := by
    have hcont : ContinuousOn (fun t ↦ ℓ (f₂ (γ t))) (uIcc a b) :=
      (ℓ.continuous.comp_continuousOn hf₂).comp hγ.continuousOn (mapsTo_image γ _)
    simpa only [smul_eq_mul, mul_comm] using hγ.intervalIntegrable_deriv.mul_continuousOn hcont
  simp_rw [map_add, smul_add]
  exact intervalIntegral.integral_add hint₁ hint₂

/-- Scalar homogeneity of `lcsContourIntegral` in a sequentially complete space. -/
theorem lcsContourIntegral_const_smul_of_seqComplete [SeqCompleteSpace E] (c : ℂ) {f : ℂ → E}
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hf : ContinuousOn f (γ '' uIcc a b)) :
    lcsContourIntegral (fun z ↦ c • f z) γ a b = c • lcsContourIntegral f γ a b := by
  have hsmul : ContinuousOn (fun z ↦ c • f z) (γ '' uIcc a b) := hf.const_smul c
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsContourIntegral_of_seqComplete hγ hsmul, map_smul,
    map_lcsContourIntegral_of_seqComplete hγ hf]
  simp_rw [map_smul, smul_eq_mul]
  calc
    ∫ t in a..b, deriv γ t * (c * ℓ (f (γ t)))
      = ∫ t in a..b, c * (deriv γ t * ℓ (f (γ t))) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
    _ = c * ∫ t in a..b, deriv γ t * ℓ (f (γ t)) := intervalIntegral.integral_const_mul c _

/-- Congruence of `lcsContourIntegral` in a sequentially complete space. -/
theorem lcsContourIntegral_congr_of_seqComplete [SeqCompleteSpace E] {f₁ f₂ : ℂ → E} {γ : ℝ → ℂ}
    {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b) (hf₁ : ContinuousOn f₁ (γ '' uIcc a b))
    (heq : EqOn f₁ f₂ (γ '' uIcc a b)) :
    lcsContourIntegral f₁ γ a b = lcsContourIntegral f₂ γ a b := by
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsContourIntegral_of_seqComplete hγ hf₁,
    map_lcsContourIntegral_of_seqComplete hγ (hf₁.congr heq.symm)]
  exact intervalIntegral.integral_congr fun t ht ↦ by rw [heq (mem_image_of_mem γ ht)]

omit [T2Space E] in
/-- Commutation of `lcsContourIntegral` with continuous `ℂ`-linear maps from a sequentially
complete locally convex complex space to a Hausdorff one. -/
theorem map_lcsContourIntegral_clm_of_seqComplete {E₂ : Type*} [AddCommGroup E₂] [Module ℂ E₂]
    [Module ℝ E₂] [IsScalarTower ℝ ℂ E₂] [UniformSpace E₂] [IsUniformAddGroup E₂]
    [ContinuousSMul ℂ E₂] [LocallyConvexSpace ℝ E₂] [T2Space E₂]
    [SeqCompleteSpace E] [SeqCompleteSpace E₂]
    (T : E →L[ℂ] E₂) {f : ℂ → E} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hf : ContinuousOn f (γ '' uIcc a b)) :
    T (lcsContourIntegral f γ a b) = lcsContourIntegral (fun z ↦ T (f z)) γ a b := by
  have hTf : ContinuousOn (fun z ↦ T (f z)) (γ '' uIcc a b) := T.continuous.comp_continuousOn hf
  rw [eq_iff_forall_strongDual]
  intro ℓ
  change (ℓ.comp T) (lcsContourIntegral f γ a b) =
    ℓ (lcsContourIntegral (fun z ↦ T (f z)) γ a b)
  rw [map_lcsContourIntegral_of_seqComplete hγ hf (ℓ.comp T),
    map_lcsContourIntegral_of_seqComplete hγ hTf ℓ]
  rfl

/-- For `f` continuous on `Metric.sphere c |R|` into a sequentially complete space, the contour
integral along `circleMap c R` on `0..2π` equals the parametrized weak interval integral. -/
theorem lcsContourIntegral_circleMap_eq_lcsIntervalIntegral_of_seqComplete [SeqCompleteSpace E]
    {f : ℂ → E} {c : ℂ} {R : ℝ} (hf : ContinuousOn f (Metric.sphere c |R|)) :
    lcsContourIntegral f (circleMap c R) 0 (2 * Real.pi) =
      lcsIntervalIntegral (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
        0 (2 * Real.pi) := by
  have himg : circleMap c R '' uIcc 0 (2 * Real.pi) ⊆ Metric.sphere c |R| := by
    rintro _ ⟨θ, _, rfl⟩
    exact circleMap_mem_sphere' c R θ
  have hf_img : ContinuousOn f (circleMap c R '' uIcc 0 (2 * Real.pi)) := hf.mono himg
  have hd_cont : Continuous (deriv (circleMap c R)) := by
    have hfun : deriv (circleMap c R) = fun θ ↦ circleMap 0 R θ * Complex.I :=
      funext (deriv_circleMap c R)
    rw [hfun]
    fun_prop
  have hint_cont :
      ContinuousOn (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
        (uIcc 0 (2 * Real.pi)) :=
    hd_cont.continuousOn.smul (hf.comp (continuous_circleMap c R).continuousOn fun θ _ ↦
      circleMap_mem_sphere' c R θ)
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsContourIntegral_of_seqComplete (isPiecewiseC1On_circleMap c R) hf_img ℓ,
    map_lcsIntervalIntegral_of_seqComplete hint_cont ℓ]
  simp_rw [map_smul]

omit [T2Space E] in
/-- Weak characterization of the circle contour integral along `circleMap c R` in terms of
Mathlib's scalar `circleIntegral` in a sequentially complete space. -/
theorem map_lcsContourIntegral_circleMap_of_seqComplete [SeqCompleteSpace E] {f : ℂ → E}
    {c : ℂ} {R : ℝ} (hf : ContinuousOn f (Metric.sphere c |R|)) (ℓ : StrongDual ℂ E) :
    ℓ (lcsContourIntegral f (circleMap c R) 0 (2 * Real.pi)) = ∮ z in C(c, R), ℓ (f z) := by
  have himg : circleMap c R '' uIcc 0 (2 * Real.pi) ⊆ Metric.sphere c |R| := by
    rintro _ ⟨θ, _, rfl⟩
    exact circleMap_mem_sphere' c R θ
  rw [map_lcsContourIntegral_of_seqComplete (isPiecewiseC1On_circleMap c R) (hf.mono himg) ℓ,
    circleIntegral]

/-- Agreement between `lcsContourIntegral f (circleMap c R) 0 (2 * Real.pi)` and
`LocallyConvex.lcsCircleIntegral f c R` whenever `E` is quasi-complete. -/
theorem lcsContourIntegral_circleMap_eq_lcsCircleIntegral [QuasiCompleteSpace ℂ E] {f : ℂ → E}
    {c : ℂ} {R : ℝ} (hf : ContinuousOn f (Metric.sphere c |R|)) :
    lcsContourIntegral f (circleMap c R) 0 (2 * Real.pi) = lcsCircleIntegral f c R := by
  have : SeqCompleteSpace E := QuasiCompleteSpace.toSeqCompleteSpace (𝕜 := ℂ)
  rw [eq_iff_forall_strongDual]
  intro ℓ
  rw [map_lcsContourIntegral_circleMap_of_seqComplete hf ℓ, map_lcsCircleIntegral hf ℓ]

/-- Seminorm bound for the circle contour integral along `circleMap c R` in a sequentially
complete space: if `p (f z) ≤ M` on `Metric.sphere c |R|`, then the seminorm of the integral is
at most `2 * π * |R| * M`. -/
theorem seminorm_lcsContourIntegral_circleMap_le_of_seqComplete [SeqCompleteSpace E] {f : ℂ → E}
    {c : ℂ} {R : ℝ} (hf : ContinuousOn f (Metric.sphere c |R|)) (p : Seminorm ℂ E)
    (hp : Continuous p) {M : ℝ} (hbound : ∀ z ∈ Metric.sphere c |R|, p (f z) ≤ M) :
    p (lcsContourIntegral f (circleMap c R) 0 (2 * Real.pi)) ≤ 2 * Real.pi * |R| * M := by
  rw [lcsContourIntegral_circleMap_eq_lcsIntervalIntegral_of_seqComplete hf]
  have hd_cont : Continuous (deriv (circleMap c R)) := by
    have hfun : deriv (circleMap c R) = fun θ ↦ circleMap 0 R θ * Complex.I :=
      funext (deriv_circleMap c R)
    rw [hfun]
    fun_prop
  have hint_cont :
      ContinuousOn (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
        (uIcc 0 (2 * Real.pi)) :=
    hd_cont.continuousOn.smul (hf.comp (continuous_circleMap c R).continuousOn fun θ _ ↦
      circleMap_mem_sphere' c R θ)
  have hle := seminorm_lcsIntervalIntegral_le_of_seqComplete hint_cont p hp (C := |R| * M)
    (fun θ _ ↦ by
      rw [map_smul_eq_mul, deriv_circleMap, norm_mul, norm_I, mul_one, norm_circleMap_zero]
      exact mul_le_mul_of_nonneg_left (hbound _ (circleMap_mem_sphere' c R θ)) (abs_nonneg R))
  rw [sub_zero, abs_of_nonneg Real.two_pi_pos.le] at hle
  linarith

omit [T2Space E] in
/-- Commutation of the circle contour integral along `circleMap c R` with continuous `ℂ`-linear
maps from a sequentially complete locally convex complex space to a Hausdorff one. -/
theorem map_lcsContourIntegral_circleMap_clm_of_seqComplete {E₂ : Type*} [AddCommGroup E₂]
    [Module ℂ E₂] [Module ℝ E₂] [IsScalarTower ℝ ℂ E₂] [UniformSpace E₂] [IsUniformAddGroup E₂]
    [ContinuousSMul ℂ E₂] [LocallyConvexSpace ℝ E₂] [T2Space E₂]
    [SeqCompleteSpace E] [SeqCompleteSpace E₂]
    (T : E →L[ℂ] E₂) {f : ℂ → E} {c : ℂ} {R : ℝ} (hf : ContinuousOn f (Metric.sphere c |R|)) :
    T (lcsContourIntegral f (circleMap c R) 0 (2 * Real.pi)) =
      lcsContourIntegral (fun z ↦ T (f z)) (circleMap c R) 0 (2 * Real.pi) := by
  have himg : circleMap c R '' uIcc 0 (2 * Real.pi) ⊆ Metric.sphere c |R| := by
    rintro _ ⟨θ, _, rfl⟩
    exact circleMap_mem_sphere' c R θ
  exact map_lcsContourIntegral_clm_of_seqComplete T (isPiecewiseC1On_circleMap c R)
    (hf.mono himg)

end ContourIntegral

end LocallyConvex

/-! ### Dominated term-by-term circle integration of countable scalar series -/

namespace Complex

/-- Dominated term-by-term circle integration for a countable family of continuous complex-valued
functions on `Metric.sphere c |R|`. -/
theorem circleIntegral_tsum_of_norm_bound {ι : Type*} [Countable ι] {f : ι → ℂ → ℂ} {c : ℂ}
    {R : ℝ} {bound : ι → ℝ} (hf : ∀ i, ContinuousOn (f i) (Metric.sphere c |R|))
    (hbound : ∀ i, ∀ z ∈ Metric.sphere c |R|, ‖f i z‖ ≤ bound i) (hsumm : Summable bound) :
    (∮ z in C(c, R), ∑' i, f i z) = ∑' i, ∮ z in C(c, R), f i z := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have : IsFiniteMeasure μ := ⟨by simp [μ, ENNReal.mul_lt_top, ENNReal.ofReal_lt_top]⟩
  have hF_meas : ∀ i : ι,
      AEStronglyMeasurable (fun θ : ℝ ↦ deriv (circleMap c R) θ • f i (circleMap c R θ)) μ := by
    intro i
    have hd_cont : Continuous (deriv (circleMap c R)) := by
      have hfun : deriv (circleMap c R) = fun θ ↦ circleMap 0 R θ * Complex.I :=
        funext (deriv_circleMap c R)
      rw [hfun]
      fun_prop
    have hcont : Continuous fun θ : ℝ ↦ deriv (circleMap c R) θ • f i (circleMap c R θ) := by
      rw [continuous_iff_continuousAt]
      intro θ
      have hci : ContinuousAt (fun t ↦ f i (circleMap c R t)) θ := by
        have hcomp : ContinuousOn (fun t ↦ f i (circleMap c R t)) univ :=
          (hf i).comp (continuous_circleMap c R).continuousOn fun t _ ↦
            circleMap_mem_sphere' c R t
        exact (hcomp.continuousWithinAt (mem_univ θ)).continuousAt univ_mem
      exact hd_cont.continuousAt.smul hci
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ i : ι, ∀ᵐ θ ∂μ,
      ‖deriv (circleMap c R) θ • f i (circleMap c R θ)‖ ≤ |R| * bound i := by
    intro i
    refine Eventually.of_forall fun θ ↦ ?_
    rw [smul_eq_mul, norm_mul, deriv_circleMap, norm_mul, norm_I, mul_one, norm_circleMap_zero]
    exact mul_le_mul_of_nonneg_left (hbound i _ (circleMap_mem_sphere' c R θ)) (abs_nonneg R)
  have h_summ : ∀ᵐ _ : ℝ ∂μ, Summable fun i : ι ↦ |R| * bound i :=
    Eventually.of_forall fun _ ↦ hsumm.mul_left |R|
  have h_int : Integrable (fun _ : ℝ ↦ ∑' i : ι, |R| * bound i) μ := integrable_const _
  have h_sum : ∀ᵐ θ ∂μ,
      HasSum (fun i : ι ↦ deriv (circleMap c R) θ • f i (circleMap c R θ))
        (deriv (circleMap c R) θ • ∑' i : ι, f i (circleMap c R θ)) := by
    refine Eventually.of_forall fun θ ↦ ?_
    have hpt : Summable fun i : ι ↦ f i (circleMap c R θ) :=
      Summable.of_norm_bounded hsumm fun i ↦ hbound i _ (circleMap_mem_sphere' c R θ)
    simpa only [smul_eq_mul] using (hpt.hasSum.mul_left (deriv (circleMap c R) θ))
  have hhas := MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun i _ ↦ |R| * bound i) hF_meas h_bound h_summ h_int h_sum
  simp_rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact hhas.tsum_eq.symm

end Complex
